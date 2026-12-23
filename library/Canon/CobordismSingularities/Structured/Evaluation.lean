import Canon.Bordism.Higher.BoundaryTheory
import Canon.CobordismSingularities.Structured.LoopTheories
import Canon.CobordismSingularities.Structured.Product
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# The pairs of a functor on the shorter datum and an equivariant family of boundary theories

For a singularity datum `X` of length `k + 1` with deepest bundle `ζ` of rank `d`, a symmetric
monoidal functor out of the bordisms of `X` restricts to those of the shorter datum and takes, for
every frame of `ζ` with a smoothing of the link there, the products with that link to a theory
with free boundary in the `k`-fold looping, equivariantly for `O(d)`.  This gives a map to the
homotopy fibre product of the functors out of the shorter datum and the equivariant maps to the
theories with free boundary over those to the framed theories.

## Main definitions

* `CobordismSingularities.StructuredSingularityDatum.pairs X C`: the pairs over the frames.
* `CobordismSingularities.StructuredSingularityDatum.pairsSmooth X C`: those over smoothed frames.
* `CobordismSingularities.StructuredSingularityDatum.forgetPairs X C`: forgetting the smoothing.
* `CobordismSingularities.StructuredSingularityDatum.cone X s`: the cone on a smoothed fibre.
* `CobordismSingularities.StructuredSingularityDatum.evalPairs X C`: restriction together with
  the values at the products.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat

open CobordismLow (equivariantPostcomp equivariantVertex)

namespace CobordismSingularities

section Values

variable {n : ℕ} {P P' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {S : SSet.{0}}

/-- A pairing into the levels of a `Γ`-object, as one into their products with the walking cell of
the multi-index `(0, …, 0)`, a point. -/
noncomputable def pairingAtPoint (ι : ∀ d, P.obj d ⊗ S ⟶ (A.obj d.1).obj d.2)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    P.obj d ⊗ S ⟶ (Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))).obj d :=
  lift (ι d) (fst _ _ ≫ (toPointCell P).app d)

/-- A natural pairing stays natural with the point. -/
theorem pairingAtPoint_natural {ι : ∀ d, P.obj d ⊗ S ⟶ (A.obj d.1).obj d.2}
    (hι : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      P.map f ▷ S ≫ ι d' = ι d ≫ (Functor.uncurry.obj A).map f)
    (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    P.map f ▷ S ≫ pairingAtPoint ι d' =
      pairingAtPoint ι d ≫ (Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))).map f := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (hι d d' f) c) x :)
    (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _))

variable {G : SSet.{0}} [GrpObj G] [∀ d, ModObj G (P.obj d)]
  [∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
    IsModHom G (P.map f)]
  [ModObj G S]

/-- The values of symmetric monoidal functors along an invariant natural pairing: a functor `Z`
goes to the equivariant map that takes `s` to the coherent transformation `x ↦ Z (ι (x, s))`. -/
noncomputable def equivariantValues (ι : ∀ d, P.obj d ⊗ S ⟶ (A.obj d.1).obj d.2)
    (hι : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      P.map f ▷ S ≫ ι d' = ι d ≫ (Functor.uncurry.obj A).map f)
    (hinv : ∀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : (P.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp G (P.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    letI := coherentNat.modObj G P (Functor.uncurry.obj C)
    (symmMonoidalFun A C).core ⟶
      (equivariantHom G S (coherentNat P (Functor.uncurry.obj C))).toSSet :=
  letI := coherentNat.modObj G P (Functor.uncurry.obj C)
  equivariantHom.curry G
    (coherentNat.pair (pairingAtPoint ι) (pairingAtPoint_natural hι) (Functor.uncurry.obj C))
    (coherentNat.pair_smulApp G (pairingAtPoint ι) (pairingAtPoint_natural hι)
      (fun d c g x s => Prod.ext (hinv d c g x s)
        (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)))
      (Functor.uncurry.obj C))

/-- When two pairings agree along maps of both arguments, so do the values: restriction along
`j` followed by the values along `ι` is the values along `ι'` followed by restriction along `u`. -/
theorem equivariantValues_comm [∀ d, ModObj G (P'.obj d)]
    [∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom G (P'.map f)]
    {ι : ∀ d, P.obj d ⊗ S ⟶ (A.obj d.1).obj d.2}
    (hι : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      P.map f ▷ S ≫ ι d' = ι d ≫ (Functor.uncurry.obj A).map f)
    (hinv : ∀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : (P.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp G (P.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    {ι' : ∀ d, P'.obj d ⊗ S ⟶ (A'.obj d.1).obj d.2}
    (hι' : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      P'.map f ▷ S ≫ ι' d' = ι' d ≫ (Functor.uncurry.obj A').map f)
    (hinv' : ∀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : (P'.obj d).obj c) (s : S.obj c),
      (ι' d).app c (smulApp G (P'.obj d) g x, smulApp G S g s) = (ι' d).app c (x, s))
    (u : P ⟶ P') (j : A ⟶ A')
    (h : ∀ d, ι d ≫ (j.app d.1).app d.2 = u.app d ▷ S ≫ ι' d)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hu : letI := coherentNat.modObj G P (Functor.uncurry.obj C)
      letI := coherentNat.modObj G P' (Functor.uncurry.obj C)
      IsModHom G (coherentNat.precomp u (Functor.uncurry.obj C))) :
    letI := coherentNat.modObj G P (Functor.uncurry.obj C)
    letI := coherentNat.modObj G P' (Functor.uncurry.obj C)
    haveI := hu
    (symmMonoidalFun.precomp j C).app (op (zeroIndex n)) ≫ equivariantValues ι hι hinv C =
      equivariantValues ι' hι' hinv' C ≫
        CobordismLow.equivariantPostcomp S (coherentNat.precomp u (Functor.uncurry.obj C)) := by
  refine NatTrans.ext (funext fun c => ?_)
  ext Z
  refine Subtype.ext (Functor.HomObj.ext (funext fun e => funext fun b => ?_))
  ext s
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  refine NatTrans.ext (funext fun q => ?_)
  ext x
  refine congrArg (fun t => ((Z.1.comap (SSet.stdSimplex.map b.unop)) m σ).app q (t, x.2)) ?_
  exact Prod.ext (congrArg (fun φ => φ.app q (x.1, (SSet.yonedaEquiv.symm s).app q x.2.2))
    (h σ.left)) rfl

/-- The cell of multi-index `c` itself is not constant in a looped direction, nor at the start of
the arrow. -/
theorem not_mem_outOfUnit_id (i : Fin n) :
    ¬ (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem (𝟙 _) := by
  have key : ∀ j : Fin n, j.val ≤ i.val → ∀ a : Fin ((morphismIndex n (i.val + 1) j).len + 1),
      ∃ x, x ≠ a := fun j hj a => by
    have : (morphismIndex n (i.val + 1) j).len = 1 := by
      rw [morphismIndex_of_lt (Nat.lt_succ_of_le hj)]
    by_cases h : (a : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [← e] at h⟩
    · exact ⟨0, fun e => h (congrArg Fin.val e).symm⟩
  rintro (⟨j, hj, a, ha⟩ | h)
  · obtain ⟨x, hx⟩ := key j hj.le a
    exact hx (ha x)
  · obtain ⟨x, hx⟩ := key i le_rfl 0
    exact hx (h x)

end Values


namespace StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- Forgetting the smoothing of a frame, as an equivariant map. -/
noncomputable abbrev forgetVertex :
    (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames X.singularFrames).toSSet _⦋0⦌ :=
  haveI := X.isModHom_forgetSmoothing
  equivariantVertex X.forgetSmoothing

/-- The restriction of a functor out of the bordisms of the shorter datum to an equivariant family
of framed theories in the looping: a smoothed frame goes to the theory that takes a bordism to the
value at its product with the link.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the family x ↦ Z₀(E_x) behind the source's η_x : 1 → Z₀(E_x): for Z₀ on the shorter datum the equivariant map from smoothed frames to F taking s to N ↦ Z₀(N × E_s); F, theories in the looping, replaces its value at the point. -/
noncomputable def linkValues : (symmMonoidalFun X.below.bord C).core ⟶
    (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  equivariantValues (P := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
    (A := X.below.bord) X.product.1.app X.product_natural X.product_invariant C

/-- The values of a functor out of the bordisms of `X` at the products of the manifolds with free
boundary with the links: an equivariant family of theories with free boundary.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the η component of Z ↦ (Z₀, η) in 4.3.11; Z₀, the restriction, is evalPairs' other component, the equivalence the theorem's. s goes to N ↦ Z(N × E_s), cones filled in along ∂N; at the half-interval that is the arrow Z(cone) : 1 → Z₀(E_s) (coneValues_target). -/
noncomputable def coneValues : (symmMonoidalFun X.bord C).core ⟶
    (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  equivariantValues (P := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
    (A := X.bord) X.productBdry X.productBdry_natural X.productBdry_invariant C

/-- Restriction along forgetting of the equivariant families of framed theories on the frames to
those on the smoothed frames.

See more: standard textbooks
Convention: precomposition of equivariant maps with the equivariant map `forgetSmoothing` from smoothed frames to frames; frames and O(n − k − 1) enter by singular simplices on extended simplices. -/
noncomputable def forgetFramed :
    (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  equivariantHom.precomp X.forgetVertex

/-- Restriction along forgetting of the equivariant families of theories with free boundary on
the frames to those on the smoothed frames.

See more: standard textbooks
Convention: precomposition of equivariant maps with the equivariant map `forgetSmoothing` from smoothed frames to frames; frames and O(n − k − 1) enter by singular simplices on extended simplices. -/
noncomputable def forgetBoundary :
    (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  equivariantHom.precomp X.forgetVertex

/-- The cone on the smoothed fibre at a smoothed frame: the product of the half-interval, as a
cell of the suspended bordisms with free boundary, with that fibre, a `(k + 1)`-morphism of the
bordisms of `X` from the empty bordism.

See more: lurie-classification-tft-cobordism-hypothesis p.97
See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the cone C(E_x) as the k-morphism α : 1 → E_x, sent by a functor to η_x; its target is linkObject, E_x, included (target_cone_linkObject); written as half-interval × link, the cone point its free boundary, as removed cone neighbourhoods make it; at a smoothed frame, as E_x needs. -/
noncomputable def cone (s : X.smoothFrames _⦋0⦌) :
    ((X.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌ :=
  (X.productBdry ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
    (((halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq).app
      ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
        (ULift.up ⟨(𝟙 _, 1), fun h =>
          absurd h (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)⟩), s)

/-- The space of pairs `(Z₀, η)` of a symmetric monoidal functor `Z₀` out of the bordisms of the
shorter datum into `C` and an equivariant map `η` from the smoothed frames of the deepest bundle
to the theories with free boundary, with a path between the two maps to the framed theories: the
values of `Z₀` on the products with the links and the restriction of `η`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: auxiliary pairs with smoothed frames for X̃, as Z₀ needs smoothed links, the theorem asserting forgetPairs to `pairs` a weak equivalence; arrows with their O-action are theories with free boundary (Cor. 2.4.10), their identification by the half-interval claimed by the theorem; C any Γ-object. -/
noncomputable def pairsSmooth : SSet.{0} :=
  hoPullback (X.linkValues C)
    (equivariantPostcomp X.smoothFrames (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C))

/-- The functor on the shorter datum of a pair over the smoothed frames. -/
noncomputable abbrev pairsSmoothFst : X.pairsSmooth C ⟶ (symmMonoidalFun X.below.bord C).core :=
  hoPullback.fst _ _

/-- The path of a pair over the smoothed frames, among the families of framed theories. -/
noncomputable abbrev pairsSmoothPath : X.pairsSmooth C ⟶
    pathSpace (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  hoPullback.path _ _

/-- The space of pairs `(Z₀, η)` of a symmetric monoidal functor `Z₀` out of the bordisms of the
shorter datum into `C` and an equivariant map `η` from the orthonormal frames of the deepest
bundle to the theories with free boundary, with a path between the values of `Z₀` on the products
with the links and the restriction of `η`, both as maps out of the smoothed frames.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: arrows with their O-action are modelled by theories with free boundary, as C∼ with its action by framed theories (Cor. 2.4.10); that the half-interval identifies them is claimed by the theorem, not defined; path over smoothed frames, where Z₀ has values; C any Γ-object, a default; k = source k − 1. -/
noncomputable def pairs : SSet.{0} :=
  hoPullback (X.linkValues C)
    (equivariantPostcomp X.singularFrames (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫
      X.forgetFramed C)

/-- Restriction along forgetting and in the target commute. -/
theorem postcomp_precomp_forgetSmoothing :
    (equivariantPostcomp X.singularFrames (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫
        X.forgetFramed C) ≫ 𝟙 _ =
      X.forgetBoundary C ≫
        equivariantPostcomp X.smoothFrames
          (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) := by
  ext m a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Forgetting the smoothings: the map of pairs that restricts the equivariant map along the map
from the smoothed frames to the frames and keeps the rest.

See more: standard textbooks
Convention: the map of homotopy pullbacks given by the identity of the functors on the shorter datum, `forgetBoundary` on the equivariant maps and the identity at the common target, the equivariant maps from smoothed frames to the framed theories. -/
noncomputable def forgetPairs : X.pairs C ⟶ X.pairsSmooth C :=
  hoPullback.map (𝟙 _) (X.forgetBoundary C) (𝟙 _)
    rfl (X.postcomp_precomp_forgetSmoothing C)

/-- The square of restriction and the values at the products commutes. -/
theorem evalPairs_condition :
    (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫ X.linkValues C =
      X.coneValues C ≫ equivariantPostcomp X.smoothFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) :=
  equivariantValues_comm X.product_natural X.product_invariant X.productBdry_natural
    X.productBdry_invariant _ X.inclusion X.product_inclusion C
    (isModHom_loopTheoriesRestriction k (n - (k + 1)) X.length_eq C)

/-- The map that sends a symmetric monoidal functor `Z` out of the bordisms of `X` to its
restriction to those of the shorter datum together with its values at the products of manifolds
with free boundary with the links, with constant paths.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: Z ↦ (restriction, coneValues, constant path), over smoothed frames since products need smoothed link families; with forgetPairs, asserted a weak equivalence by the theorem, it forms the zigzag for the source's map; cones are half-interval products; C any Γ-object. -/
noncomputable def evalPairs : (symmMonoidalFun X.bord C).core ⟶ X.pairsSmooth C :=
  hoPullback.lift (a := (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)))
    (b := X.coneValues C) (X.evalPairs_condition C)

end StructuredSingularityDatum

end CobordismSingularities
