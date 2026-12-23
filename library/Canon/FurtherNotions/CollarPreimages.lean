import Canon.FactorizationHomology.GluedManifold
import Canon.FactorizationHomology.IntervalOperad
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FurtherNotions.GluedExcision.DiscFamilies

/-!
# The manifolds over the disks in an interval

Let `f` be a continuous function on a manifold `W` with values in an interval `J`.  The preimages
`f ⁻¹' U` of the disks `U` in `J`, the finite disjoint unions of intervals, are open subsets of `W`.
Disjoint disks have disjoint preimages and inclusions are kept, so `U ↦ f ⁻¹' U` is a monoidal
functor `f⁻¹` from the disks in `J` to the manifolds over `W`.  For a collar-gluing
`f : W → [-1, 1]` it sends the half-open intervals `[-1, 1)` and `(-1, 1]` to the two pieces that
are glued.  For the projection `Y × ℝ → ℝ` it sends an interval `U` to `Y × U`.

## Main definition

* `ComparisonTheorems.IntervalModules.IsPreimageFunctor n J f P c`: the map `P`, with the cocone `c` of
  embeddings in `W`, is the functor `f⁻¹` from the disks in `J` to the manifolds over `W`.
-/

universe u

open CategoryTheory Topology Simplicial MonoidalCategory InfinityCat FactorizationHomology
  FurtherTheory

noncomputable section

namespace ComparisonTheorems.IntervalModules

section Preimages

variable {n : ℕ} {J : Set ℝ} {W : Type u} [TopologicalSpace W] (f : C(W, ℝ))
  (hf : ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U))

/-- The functor that sends a disc-like open subset `U` of `J` to the manifold `f ⁻¹' U`, and an
inclusion `U ⊆ V` to the inclusion of `f ⁻¹' U` in `f ⁻¹' V`. -/
def preimages : IntervalOp.Disc.{u} J ⥤ GluedMfld.{u} n where
  obj U := ⟨TopCat.of (f ⁻¹' U.down.1), hf _ U.down.2⟩
  map a := ⟨⟨Set.inclusion (Set.preimage_mono a.down.down), continuous_inclusion _⟩,
    IsEmbedding.inclusion (Set.preimage_mono a.down.down)⟩

/-- Disjoint subsets have disjoint preimages. -/
theorem keepsDisjoint_preimages :
    FurtherNotions.GluedExcision.KeepsDisjoint (GluedMfld.forget n) (preimages f hf) where
  injective _ := GluedMfld.injective_forget_map _
  disjoint a a' h := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.1 (h.preimage f) x.2 (congrArg Subtype.val hy ▸ y.2)

/-- The functor that sends a finite family `(U_i)` of disc-like open subsets of `J` to the family of
the manifolds `f ⁻¹' U_i`.  A morphism of families discards some members `U_i` and includes each of
the others in a member `V_j` of the target, and its value discards the same `f ⁻¹' U_i` and includes
each of the others in `f ⁻¹' V_j`. -/
def preimageFamilies : IntervalOp.Fam.{u} J ⥤
    OperadicNerve.Fam (GluedMfld.forget.{u} n) GluedMfld.continuous_comp where
  obj X := ⟨X.card, fun i => (preimages f hf).obj ⟨X.down.2 i⟩⟩
  map a := ⟨fun i => (a.down.1 i).pelim (Sum.inl PUnit.unit) fun j h =>
      Sum.inr ⟨j, (preimages f hf).map ⟨⟨a.down.2.2 i j h⟩⟩⟩,
    FurtherNotions.GluedExcision.isHom_onComponent (keepsDisjoint_preimages f hf) a⟩
  map_id := (FurtherNotions.GluedExcision.onFamilies (keepsDisjoint_preimages f hf)).map_id
  map_comp := (FurtherNotions.GluedExcision.onFamilies (keepsDisjoint_preimages f hf)).map_comp

/-- The map of ∞-categories that the functor on finite families gives. -/
def preimageMap : (IntervalOp.{u} J).1 ⟶ (GluedMfldOp.{u} n).1 :=
  nerveMap (preimageFamilies f hf) ≫ CoherentNerve.ofNerve _

/-- The inclusions of the manifolds `f ⁻¹' U` in `W`, a cocone under `U ↦ f ⁻¹' U`, as morphisms of
families with one member. -/
def preimageInclusions (hW : IsGluedManifold n W) :
    Limits.Cocone (IntervalOp.Disc.single.{u} J ⋙ preimageFamilies f hf) where
  pt := ⟨1, fun _ => ⟨TopCat.of W, hW⟩⟩
  ι :=
    { app _ := ⟨fun _ => .inr ⟨(0 : Fin 1), ⟨⟨Subtype.val, continuous_subtype_val⟩, .subtypeVal⟩⟩,
        fun _ _ _ _ => GluedMfld.injective_forget_map _,
        fun i j _ _ _ h _ _ => (h (Subsingleton.elim (α := Fin 1) i j)).elim⟩ }

/-- The cocone of ∞-categories that the inclusions of the manifolds `f ⁻¹' U` in `W` give. -/
def preimageCocone (hW : IsGluedManifold n W) :
    nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1 :=
  nerveCocone (preimageInclusions f hf hW) ≫ CoherentNerve.ofNerve _

end Preimages

/-- Let `J` be an interval with more than one point, and let `f` be a continuous function on the
finitary manifold `W` of dimension `n`, with values in `J`, that restricts to a bundle of manifolds
of dimension `n - 1` over the interior of `J`.  The maps `P` and `c` *are the preimage functor*
`f⁻¹` from the disks in `J` to the manifolds over `W`.  There is exactly one if the preimages of the
disks in `J` are finitary (`ComparisonTheorems.IntervalModules.existsUnique_isPreimageFunctor_iff`).

Convention: the target is an interval, nothing asked over end points; `f` is regular if preimages of disks are finitary; a functor on localised disks is a locally constant one on disks (Remark 2.20), one to the slice has a cocone to `W`, given on single disks; finitary manifolds, without further structure. 

* The map `P`, from the finite families of disks in `J` to the finite families of finitary
  manifolds, sends `U` to `f ⁻¹' U`, and an inclusion of pairwise disjoint disks in a disk to the
  inclusion of their preimages.
* The cocone `c` under the restriction of `P` to single disks has the vertex `W`, and it consists of
  the inclusions of the manifolds `f ⁻¹' U` in `W`.

Since `f` is a bundle over the interior of `J`, the map `P` sends isotopy equivalences to
equivalences
(`ComparisonTheorems.IntervalModules.IsPreimageFunctor.isSymMonFunctor_and_isLocallyConstant`).  So it is
a functor on the ∞-category of disks in `J`, the localisation at the isotopy equivalences.

See more: ayala-francis-factorization-homology p.14 ; ayala-francis-factorization-homology p.18 -/
def IsPreimageFunctor (n : ℕ) (J : Set ℝ) {W : Type u} [TopologicalSpace W] (f : C(W, ℝ))
    (P : (IntervalOp.{u} J).1 ⟶ (GluedMfldOp.{u} n).1)
    (c : nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1) : Prop :=
  J.OrdConnected ∧
  J.Nontrivial ∧
  (∀ x, f x ∈ J) ∧
  (∀ t : interior J, ∃ (Y : Type u) (_ : TopologicalSpace Y)
    (e : Bundle.Trivialization Y ((interior J).restrictPreimage f)),
      IsCollarGluing.IsManifold (n - 1) Y ∧ t ∈ e.baseSet) ∧
  ∃ (hW : IsGluedManifold n W)
    (hf : ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U)),
      P = preimageMap f hf ∧ c = preimageCocone f hf hW

end ComparisonTheorems.IntervalModules
