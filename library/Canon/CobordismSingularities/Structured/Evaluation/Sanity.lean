import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Structured.Evaluation
import Canon.CobordismSingularities.Structured.LoopTheories.Sanity
import Canon.CobordismSingularities.Structured.Product.Sanity
import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.HigherCat.Gamma.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.CobordismSingularities.ConeStrata
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.BulkComponent
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.EmptyLinkForget
import Canon.Lemmas.CobordismSingularities.Structured.HalfCellStrata
import Canon.Lemmas.CobordismSingularities.Structured.LengthOneFrames
import Canon.Lemmas.CobordismSingularities.Structured.PointFibre
import Canon.Lemmas.CobordismSingularities.Structured.PointSmoothingContraction
import Canon.Lemmas.CobordismSingularities.Structured.ProductTop
import Canon.Lemmas.CobordismSingularities.Structured.RestrictedValues
import Canon.Lemmas.CobordismSingularities.Structured.SectionSplitting
import Canon.Lemmas.CobordismSingularities.Structured.SimpleSmoothing
import Canon.Lemmas.CobordismSingularities.Structured.SmoothFramesMapping
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingSection
import Canon.Lemmas.CobordismSingularities.Structured.WallPairs
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.CobordismSingularities.Structured.ForgetFrames

/-!
# Tests of the pairs and of their evaluation

The equivariant maps that a functor gives have at a point the value of the functor at the product;
the cone on a fibre has that fibre as its target and a vertex over the middle times; over the empty
link every pair over smoothed frames comes from one over frames; forgetting the smoothing reads the
value at the frame; over an empty space of labels of the greatest codimension the pairs are the
functors out of the shorter datum.  With a point as link, and at a domain wall, frames, cones and
values are exhibited that are not empty; the values at the two ends of the path of a pair lie in one
component.  The arrow of a pair ends at the value of its functor at the object of the link, on a
surface the two points of a domain wall, and in every degree the arrows form a family over the
frames whose targets are joined to those values by one homotopy natural in the pair; for a complete
target evaluation is a weak equivalence exactly when the square of restriction and values at cones
is a homotopy pullback.  Forgetting the smoothings loses nothing for framed data, is an isomorphism
over empty links and an equivalence in length one, where evaluation lifts to the pairs over the
frames in one way up to homotopy.  With a point as link a pair over the frames is exhibited that is
not trivial; at a wall the value at the link is the union of the two sides, and a pair with values
in an abelian group makes them dual; in the integers every two dual values on the sides are those of
such a pair.
-/

namespace CobordismSingularities

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Bundle
  HigherBord HigherCat

variable {n : ℕ} {P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {S : SSet.{0}} {G : SSet.{0}} [GrpObj G]
  [∀ d, ModObj G (P.obj d)]
  [∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'), IsModHom G (P.map f)]
  [ModObj G S]

/-- The equivariant map of a functor `Z` at a vertex `s`, evaluated at `x`, is the value of `Z` at
the product of `x` and `s`. -/
theorem evalAt_equivariantValues (ι : ∀ d, P.obj d ⊗ S ⟶ (A.obj d.1).obj d.2)
    (hι : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      P.map f ▷ S ≫ ι d' = ι d ≫ (Functor.uncurry.obj A).map f)
    (hinv : ∀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : (P.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp G (P.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (Z : (symmMonoidalFun A C).core _⦋0⦌)
    (s : S _⦋0⦌) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : P.obj d _⦋0⦌) :
    letI := coherentNat.modObj G P (Functor.uncurry.obj C)
    (coherentNat.evalAt d x).app (op ⦋0⦌)
        (((equivariantValues ι hι hinv C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) s) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((ι d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z := by
  refine Eq.trans ?_
    (coherentNat.evalAt_restrict (pairingAtPoint ι) (pairingAtPoint_natural hι) Z s d x)
  refine congrArg (fun w => (coherentNat.evalAt d x).app (op ⦋0⦌)
    ((coherentNat.pair (pairingAtPoint ι) (pairingAtPoint_natural hι)
      (Functor.uncurry.obj C)).app (op ⦋0⦌) (w, s))) ?_
  exact congrArg (fun f => (symmMonoidalFun A C).core.map f Z)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The cell `(1, …, 1, 0, …, 0)` itself is not on the boundary of the looping. -/
theorem not_mem_looped_id {n k : ℕ} :
    ¬ (UnitPart.looped k (morphismIndex n k)).Mem (𝟙 (morphismIndex n k)) := by
  rintro ⟨j, hj, a, ha⟩
  have hl : (morphismIndex n k j).len = 1 := by
    rw [morphismIndex_of_lt hj, SimplexCategory.len_mk]
  have h0 := congrArg Fin.val (ha ⟨0, Nat.succ_pos _⟩)
  have h1 := congrArg Fin.val (ha ⟨1, Nat.succ_lt_succ (hl ▸ Nat.one_pos)⟩)
  exact absurd (h0.trans h1.symm) Nat.zero_ne_one

/-- Evaluation after precomposition is evaluation at the image. -/
theorem evalAt_precomp_apply {D : Type} [SmallCategory D] {F F' H : D ⥤ SSet.{0}} (β : F' ⟶ F)
    (d : D) (x : F'.obj d _⦋0⦌) (η : (coherentNat F H) _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) ((coherentNat.precomp β H).app (op ⦋0⦌) η) =
      (coherentNat.evalAt d ((β.app d).app (op ⦋0⦌) x)).app (op ⦋0⦌) η :=
  congrArg (fun φ => φ.app (op ⦋0⦌) η) (coherentNat.precomp_evalAt β d x)

/-- The two ends of a path lie in one component. -/
theorem π₀_ev_eq {Z : SSet.{0}} (d : (pathSpace Z) _⦋0⦌) :
    SSet.π₀.mk ((pathSpace.ev Z 0).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((pathSpace.ev Z 1).app (op ⦋0⦌) d) := by
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i =>
    (yonedaEquiv_symm_comp d _).trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

namespace StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The first component of the evaluation is the restriction to the shorter datum. -/
theorem evalPairs_fst :
    X.evalPairs C ≫ hoPullback.fst _ _ =
      (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) :=
  hoPullback.lift_fst _

/-- The family of boundary theories of a functor `Z` has, at a smoothed frame `s` and a bordism
`x`, the value of `Z` at their product. -/
theorem evalAt_evalPairs_snd (Z : (symmMonoidalFun X.bord C).core _⦋0⦌) (s : X.smoothFrames _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj d) _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) (((hoPullback.snd _ _).app (op ⦋0⦌)
        ((X.evalPairs C).app (op ⦋0⦌) Z)).1.app (op ⦋0⦌) (𝟙 _) s) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.productBdry d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z := by
  have h : X.evalPairs C ≫ hoPullback.snd _ _ = X.coneValues C := hoPullback.lift_snd _
  have h' : (hoPullback.snd _ _).app (op ⦋0⦌) ((X.evalPairs C).app (op ⦋0⦌) Z) =
      (X.coneValues C).app (op ⦋0⦌) Z := congrArg (fun φ => φ.app (op ⦋0⦌) Z) h
  generalize (hoPullback.snd _ _).app (op ⦋0⦌) ((X.evalPairs C).app (op ⦋0⦌) Z) = t at h' ⊢
  subst h'
  exact evalAt_equivariantValues
    (P := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
    (A := X.bord) X.productBdry X.productBdry_natural
    X.productBdry_invariant C Z s d x

/-- At the half-interval the theory of a functor `Z` at a smoothed frame is the value of `Z` at the
cone on the smoothed fibre. -/
theorem evalAt_evalLoopHalfInterval_evalPairs (Z : (symmMonoidalFun X.bord C).core _⦋0⦌)
    (s : X.smoothFrames _⦋0⦌) :
    (coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.outOfUnit ⟨k, by have := X.length_le; omega⟩
          (morphismIndex n (k + 1))))
        (G := Functor.uncurry.obj C) ((1 : ℕ), op (morphismIndex n (k + 1)))
        (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id ⟨k, by
          have := X.length_le; omega⟩)⟩)).app (op ⦋0⦌)
      ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌)
          ((X.evalPairs C).app (op ⦋0⦌) Z)).1.app (op ⦋0⦌) (𝟙 _) s)) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex n (k + 1))) (X.cone s)).app (op ⦋0⦌) Z := by
  let β := halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq
  refine Eq.trans ?_ (X.evalAt_evalPairs_snd C Z s ((1 : ℕ), op (morphismIndex n (k + 1)))
    ((β.app ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id ⟨k, by
        have := X.length_le; omega⟩)⟩)))
  generalize ((hoPullback.snd _ _).app (op ⦋0⦌)
    ((X.evalPairs C).app (op ⦋0⦌) Z)).1.app (op ⦋0⦌) (𝟙 _) s = η
  exact evalAt_precomp_apply (halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq) _ _ η

/-- Forgetting on the families of framed theories reads a family at the frame. -/
theorem forgetFramed_apply
    (a : (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    ((X.forgetFramed C).app (op ⦋0⦌) a).1.app (op ⦋0⦌) (𝟙 _) s =
      a.1.app (op ⦋0⦌) (𝟙 _) (X.forgetSmoothing.app (op ⦋0⦌) s) :=
  congrArg (fun b => a.1.app (op ⦋0⦌) b _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Forgetting on the families of theories with free boundary reads a family at the frame. -/
theorem forgetBoundary_apply
    (a : (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet _⦋0⦌)
    (s : X.smoothFrames _⦋0⦌) :
    ((X.forgetBoundary C).app (op ⦋0⦌) a).1.app (op ⦋0⦌) (𝟙 _) s =
      a.1.app (op ⦋0⦌) (𝟙 _) (X.forgetSmoothing.app (op ⦋0⦌) s) :=
  congrArg (fun b => a.1.app (op ⦋0⦌) b _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Forgetting reads a simplex of families of framed theories, over each of its parameters `b`,
at the frames, in every dimension. -/
theorem forgetFramed_app_apply {m c : SimplexCategoryᵒᵖ}
    (a : (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet.obj m)
    (b : m ⟶ c) (s : X.smoothFrames.obj c) :
    ((X.forgetFramed C).app m a).1.app c b s = a.1.app c b (X.forgetSmoothing.app c s) :=
  congrArg (a.1.app c b) rfl

/-- Forgetting reads a simplex of families of theories with free boundary, over each of its
parameters `b`, at the frames, in every dimension. -/
theorem forgetBoundary_app_apply {m c : SimplexCategoryᵒᵖ}
    (a : (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet.obj m)
    (b : m ⟶ c) (s : X.smoothFrames.obj c) :
    ((X.forgetBoundary C).app m a).1.app c b s = a.1.app c b (X.forgetSmoothing.app c s) :=
  congrArg (a.1.app c b) rfl

/-- A restricted family takes a rotated smoothed frame to the rotated theory at the frame that
forgetting gives. -/
theorem forgetBoundary_app_smul {m c : SimplexCategoryᵒᵖ}
    (a : (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet.obj m)
    (b : m ⟶ c) (g : (orthogonalSing (n - (k + 1))).obj c) (s : X.smoothFrames.obj c) :
    ((X.forgetBoundary C).app m a).1.app c b
        (smulApp (orthogonalSing (n - (k + 1))) X.smoothFrames g s) =
      smulApp (orthogonalSing (n - (k + 1)))
        (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X g
        (a.1.app c b (X.forgetSmoothing.app c s)) :=
  (((X.forgetBoundary C).app m a).2 c b g s).trans
    (congrArg (smulApp _ _ g) (X.forgetBoundary_app_apply C a b s))

/-- Forgetting the smoothings reads the family of boundary theories at the frame. -/
theorem forgetPairs_snd_apply (p : X.pairs C _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    ((hoPullback.snd _ _).app (op ⦋0⦌) ((X.forgetPairs C).app (op ⦋0⦌) p)).1.app
        (op ⦋0⦌) (𝟙 _) s =
      ((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
        (X.forgetSmoothing.app (op ⦋0⦌) s) := by
  have h : X.forgetPairs C ≫ hoPullback.snd _ _ =
      hoPullback.snd _ _ ≫ equivariantHom.precomp X.forgetVertex := hoPullback.map_snd _ _ _ _ _
  have h' : (hoPullback.snd _ _).app (op ⦋0⦌) ((X.forgetPairs C).app (op ⦋0⦌) p) =
      (equivariantHom.precomp X.forgetVertex).app (op ⦋0⦌) ((hoPullback.snd _ _).app (op ⦋0⦌) p) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) p) h
  generalize (hoPullback.snd _ _).app (op ⦋0⦌) ((X.forgetPairs C).app (op ⦋0⦌) p) = t at h' ⊢
  subst h'
  exact congrArg (fun b => ((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) b _)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The second datum of a pair over the frames gives at every frame an arrow out of the unit in the
looping, its theory at the half-interval; forgetting the smoothings keeps that arrow. -/
theorem evalLoopHalfInterval_forgetPairs (p : X.pairs C _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌) ((X.forgetPairs C).app (op ⦋0⦌) p)).1.app
          (op ⦋0⦌) (𝟙 _) s) =
      (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
          (X.forgetSmoothing.app (op ⦋0⦌) s)) :=
  congrArg _ (X.forgetPairs_snd_apply C p s)

/-- Forgetting the smoothings keeps the functor on the shorter datum. -/
theorem forgetPairs_fst : X.forgetPairs C ≫ hoPullback.fst _ _ = hoPullback.fst _ _ :=
  (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- The path of a pair over the smoothed frames starts at the values of the functor on the shorter
datum. -/
theorem pairsSmooth_path_zero :
    X.pairsSmoothFst C ≫ X.linkValues C = X.pairsSmoothPath C ≫ pathSpace.ev _ 0 :=
  hoPullback.condition₀ _ _

/-- The path of a pair over the smoothed frames ends at the framed theories of its family of
theories with free boundary. -/
theorem pairsSmooth_path_one :
    (hoPullback.snd _ _ : X.pairsSmooth C ⟶ _) ≫ CobordismLow.equivariantPostcomp X.smoothFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) =
      hoPullback.path _ _ ≫ pathSpace.ev _ 1 :=
  hoPullback.condition₁ _ _

/-- The path of a pair starts at the values of the functor on the shorter datum. -/
theorem pairs_path_zero :
    (hoPullback.fst _ _ : X.pairs C ⟶ _) ≫ X.linkValues C =
      hoPullback.path _ _ ≫ pathSpace.ev _ 0 :=
  hoPullback.condition₀ _ _

/-- The path of a pair ends at the framed theories of its family over the frames, read at the
smoothed frames. -/
theorem pairs_path_one :
    (hoPullback.snd _ _ : X.pairs C ⟶ _) ≫ CobordismLow.equivariantPostcomp X.singularFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ X.forgetFramed C =
      hoPullback.path _ _ ≫ pathSpace.ev _ 1 :=
  hoPullback.condition₁ _ _

/-- A functor on the shorter datum and a family over the frames that agree make a pair, with the
constant path. -/
theorem exists_pairs_of_eq (Z : (symmMonoidalFun X.below.bord C).core _⦋0⦌)
    (η : (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet _⦋0⦌)
    (h : (X.linkValues C).app (op ⦋0⦌) Z = (CobordismLow.equivariantPostcomp X.singularFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ X.forgetFramed C).app _ η) :
    ∃ p : X.pairs C _⦋0⦌, (hoPullback.fst _ _).app (op ⦋0⦌) p = Z ∧
      (hoPullback.snd _ _).app (op ⦋0⦌) p = η := by
  have w : (SSet.const Z : Δ[0] ⟶ _) ≫ X.linkValues C = SSet.const η ≫
      CobordismLow.equivariantPostcomp X.singularFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ X.forgetFramed C :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const h).trans (SSet.const_comp _ _).symm)
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  refine ⟨(hoPullback.lift w).app (op ⦋0⦌) pt, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.lift_fst w) (op ⦋0⦌))
      pt).trans ?_
    simp [SSet.const]
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.lift_snd w) (op ⦋0⦌))
      pt).trans ?_
    simp [SSet.const]
    rfl

/-- The path of the evaluation is constant at the values of the restricted functor. -/
theorem evalPairs_path :
    X.evalPairs C ≫ X.pairsSmoothPath C =
      (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫ X.linkValues C ≫
        pathSpace.const _ :=
  hoPullback.lift_path _

/-- Without labels of the greatest codimension the pairs over the smoothed frames are the functors
out of the bordisms of the shorter datum. -/
theorem isIso_fst_pairsSmooth [IsEmpty X.topBundle.Base] :
    IsIso (hoPullback.fst _ _ : X.pairsSmooth C ⟶ _) := by
  have hS : ∀ c, IsEmpty (X.smoothFrames.obj c) := fun c =>
    ⟨fun p => IsEmpty.false (α := X.topBundle.Base) (p.1.1 ⟨Pi.single 0 1, by simp⟩).proj⟩
  have hsub : ∀ {Y : SSet.{0}} [ModObj (orthogonalSing (n - (k + 1))) Y] (c),
      Subsingleton
        ((equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames Y).toSSet.obj c) :=
    fun c => ⟨fun a b => Subtype.ext (Functor.HomObj.ext (funext fun e => funext fun _ => by
      ext p; exact (hS e).elim p))⟩
  have hpath : ∀ c, Subsingleton ((pathSpace (equivariantHom (orthogonalSing (n - (k + 1)))
      X.smoothFrames (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet).obj c) :=
    fun c => ⟨fun a b => Functor.HomObj.ext (funext fun e => funext fun _ => by
      ext p; exact (hsub e).elim _ _)⟩
  let y : (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet _⦋0⦌ :=
    ⟨{ app := fun c _ => ↾fun p => (hS c).elim p
       naturality := fun {c d} θ b => by ext p; exact (hS c).elim p },
      fun c _ _ p => (hS c).elim p⟩
  let inv : (symmMonoidalFun X.below.bord C).core ⟶ X.pairsSmooth C :=
    hoPullback.lift (a := 𝟙 _) (b := SSet.const y)
      (NatTrans.ext (funext fun c => by ext p; exact (hsub c).elim _ _))
  refine ⟨inv, ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ (NatTrans.ext (funext fun c => by ext p; exact (hsub c).elim _ _))
      (NatTrans.ext (funext fun c => by ext p; exact (hpath c).elim _ _))
    rw [Category.assoc, hoPullback.lift_fst]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact hoPullback.lift_fst _

/-- The values of a functor `Z₀` on the shorter datum, at a smoothed frame `s` and a framed
bordism `x`, are the values of `Z₀` at their product. -/
theorem evalAt_linkValues (Z : (symmMonoidalFun X.below.bord C).core _⦋0⦌)
    (s : X.smoothFrames _⦋0⦌) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj d) _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌)
        (((X.linkValues C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) s) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.product.1.app d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z :=
  evalAt_equivariantValues (P := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
    (A := X.below.bord) X.product.1.app X.product_natural X.product_invariant C Z s d x

/-- The values of a functor on the bordisms of the datum, at a smoothed frame `s` and a manifold
with free boundary `x`, are the values of the functor at their product. -/
theorem evalAt_coneValues (Z : (symmMonoidalFun X.bord C).core _⦋0⦌)
    (s : X.smoothFrames _⦋0⦌) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj d) _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌)
        (((X.coneValues C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) s) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.productBdry d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z :=
  evalAt_equivariantValues (P := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
    (A := X.bord) X.productBdry X.productBdry_natural X.productBdry_invariant C Z s d x

/-- The two families agree along restriction to the shorter datum. -/
theorem coneValues_restriction :
    (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫ X.linkValues C =
      X.coneValues C ≫ CobordismLow.equivariantPostcomp X.smoothFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) :=
  X.evalPairs_condition C

include X in
/-- The end of the half-interval as a closed cell of the suspension of the framed bordisms. -/
noncomputable def suspendedEnd :
    ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj
      ((1 : ℕ), op (morphismIndex n k))) _⦋0⦌ :=
  ⟨(𝟙 _, ((PBordFrGamma (n - (k + 1) + 1) (n - (k + 1) + 1)).obj (1 : ℕ)).map
      (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0) |>.app _
        (halfIntervalEnd (n - (k + 1))).object),
    fun h => (not_mem_looped_id h).elim⟩

/-- The target of the cone on a smoothed fibre is that fibre times the end of the half-interval,
included among the bordisms with empty deepest stratum. -/
theorem target_cone (s : X.smoothFrames _⦋0⦌) :
    ((X.bord.obj (1 : ℕ)).map (targetHom ⟨k, by have := X.length_le; omega⟩).op).app _ (X.cone s) =
      ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n k))).app _
        ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) (X.suspendedEnd, s)) := by
  let f : (((1 : ℕ), op (morphismIndex n (k + 1))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (morphismIndex n k)) :=
    Prod.mkHom (𝟙 _) (targetHom ⟨k, by have := X.length_le; omega⟩).op
  let e := ((halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq).app
    ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (ULift.up ⟨(𝟙 _, 1), fun h =>
        absurd h (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)⟩)
  have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) (e, s)) (X.productBdry_natural _ _ f)
  have h3 := congrArg (fun φ => φ.app (op ⦋0⦌) (X.suspendedEnd, s))
    (X.product_inclusion ((1 : ℕ), op (morphismIndex n k)))
  have h2 : ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).map f).app _ e =
      ((Functor.whiskerRight (cubeProductModMap (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.map (halfIntervalEndModInclusion (n - (k + 1))))) (Mod.forget _)).app
          ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) X.suspendedEnd := by
    have hi : targetHom (n := n) ⟨k, by have := X.length_le; omega⟩ ≫ toLooped n k = 𝟙 _ := by
      funext j
      ext x : 3
      apply Fin.ext
      have key : ∀ {a b : SimplexCategory} (p : a = b) (z : Fin (a.len + 1)),
          ((eqToHom p).toOrderHom z).val = z.val := by
        rintro a b rfl z
        rfl
      show ((toLooped n k j).toOrderHom ((targetHom _ j).toOrderHom x)).val = (x : ℕ)
      by_cases hj : (j : ℕ) < k
      · simp only [toLooped, dif_pos hj]
        rw [key]
        exact targetHom_ne_val (fun h => hj.ne (congrArg Fin.val h)) x
      · simp only [toLooped, dif_neg hj]
        have h0 : (morphismIndex n k j).len = 0 := by
          rw [morphismIndex_of_le (not_lt.1 hj), SimplexCategory.len_mk]
        have : (x : ℕ) < (morphismIndex n k j).len + 1 := x.isLt
        simp only [SimplexCategory.const, SimplexCategory.Hom.toOrderHom_mk]
        show (0 : ℕ) = x
        omega
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show targetHom (n := n) ⟨k, by have := X.length_le; omega⟩ ≫
        𝟙 (morphismIndex n (k + 1)) ≫ toLooped n k = 𝟙 (morphismIndex n k)
      rw [Category.id_comp, hi]
    · let d := n - (k + 1)
      let A := Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _
      let L := (lastDirections X.length_eq).obj (morphismIndex n k)
      let v : L ⟶ morphismIndex (d + 1) 0 := fun _ => SimplexCategory.const _ _ 0
      let t : morphismIndex n k ⟶ morphismIndex n (k + 1) :=
        targetHom ⟨k, by have := X.length_le; omega⟩
      let w : L ⟶ morphismIndex (d + 1) 1 :=
        (lastDirections X.length_eq).map t ≫
          eqToHom (lastDirections_morphismIndex X.length_eq)
      let c := (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel
      have hne : ¬ (UnitPart.looped k (morphismIndex n k)).Mem (t ≫ 𝟙 _ ≫ toLooped n k) := by
        rw [Category.id_comp, hi]
        exact not_mem_looped_id
      have hw : w = v ≫ targetHom 0 := by
        funext j
        ext x : 3
        apply Fin.ext
        have key : ∀ {a b : Fin (d + 1) → SimplexCategory} (q : a = b) (j : Fin (d + 1))
            (z : Fin ((a j).len + 1)), (((eqToHom q : a ⟶ b) j).toOrderHom z).val = z.val := by
          rintro a b rfl j z
          rfl
        show (((eqToHom (lastDirections_morphismIndex X.length_eq) :
            (lastDirections X.length_eq).obj (morphismIndex n (k + 1)) ⟶
              morphismIndex (d + 1) 1) j).toOrderHom
          ((t (lastDirection X.length_eq j)).toOrderHom x)).val =
            ((targetHom (0 : Fin (d + 1)) j).toOrderHom 0).val
        refine (key (lastDirections_morphismIndex X.length_eq) j _).trans ?_
        by_cases hj : j = 0
        · subst hj
          rw [targetHom_self_val]
          have h0 : lastDirection X.length_eq (0 : Fin (d + 1)) =
              (⟨k, by have := X.length_le; omega⟩ : Fin n) := Fin.ext (Nat.add_zero _)
          have : ∀ i, i = (⟨k, by have := X.length_le; omega⟩ : Fin n) → ∀ y,
              ((t i).toOrderHom y).val = 1 := by
            rintro i rfl y
            exact targetHom_self_val _ y
          exact this _ h0 x
        · rw [targetHom_ne_val hj]
          have hne' : lastDirection X.length_eq j ≠
              (⟨k, by have := X.length_le; omega⟩ : Fin n) := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h
            simp only [lastDirection] at this
            simp only [Fin.val_zero]
            omega))
          refine (targetHom_ne_val hne' _).trans ?_
          have : (x : ℕ) < (morphismIndex n k (lastDirection X.length_eq j)).len + 1 := x.isLt
          have hl : (morphismIndex n k (lastDirection X.length_eq j)).len = 0 := by
            rw [morphismIndex_of_le (by simp [lastDirection]), SimplexCategory.len_mk]
          show (x : ℕ) = 0
          omega
      have hA : ∀ {Y₁ Y₂ : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ} (g : Y₁ ⟶ Y₂)
          {Y₃} (h : Y₂ ⟶ Y₃) (z : (A.obj Y₁).obj (op ⦋0⦌)),
          (A.map h).app _ ((A.map g).app _ z) = (A.map (g ≫ h)).app _ z := fun g _ h z => by
        rw [A.map_comp]
        rfl
      refine Eq.trans (if_neg hne) ?_
      let L' := (lastDirections X.length_eq).obj (morphismIndex n (k + 1))
      let g₀ : (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶ ((1 : ℕ), op L') :=
        Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex X.length_eq)).op
      let g₁ : (((1 : ℕ), op L') : SegalGamma × _) ⟶ ((1 : ℕ), op L') :=
        Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => 1)
          ((lastDirections X.length_eq).map (𝟙 (morphismIndex n (k + 1)))).op
      let g₂ : (((1 : ℕ), op L') : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
        Prod.mkHom (𝟙 _) ((lastDirections X.length_eq).map t).op
      show (A.map g₂).app _ ((A.obj ((1 : ℕ), op L')).map (⦋0⦌.const ⦋0⦌ 0).op
          ((A.map g₁).app _ ((A.map g₀).app _ c))) = _
      rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op
        (Subsingleton.elim _ _), Functor.map_id_apply]
      have hT : (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map
            (targetHom (0 : Fin (d + 1))).op).app _ c =
          (((halfIntervalEnd d).frInclusion.app (1 : ℕ)).app
            (op (morphismIndex (d + 1) 0))).app _ (halfIntervalEnd d).object :=
        (halfIntervalEnd d).target_cone
      have hnat := congrArg (fun φ => φ.app (op ⦋0⦌) (halfIntervalEnd d).object)
        (((halfIntervalEnd d).frInclusion.app (1 : ℕ)).naturality v.op)
      refine Eq.trans ?_ ((congrArg (fun z =>
        (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map v.op).app (op ⦋0⦌) z) hT).trans
        (Eq.trans hnat.symm ?_))
      · refine ((congrArg (fun z => (A.map g₂).app (op ⦋0⦌) z) (hA g₀ g₁ c)).trans
          (hA (g₀ ≫ g₁) g₂ c)).trans ?_
        let gv : (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
          Prod.mkHom (𝟙 _) (v ≫ targetHom (0 : Fin (d + 1))).op
        have hg : (g₀ ≫ g₁) ≫ g₂ = gv := by
          refine Prod.ext ?_ ?_
          · show (𝟙 _ ≫ SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 1) ≫ 𝟙 _ = 𝟙 _
            rw [Category.id_comp, Category.comp_id]
            refine SegalGamma.hom_ext fun i => ?_
            fin_cases i <;> rfl
          · show (_ ≫ ((lastDirections X.length_eq).map (𝟙 _)).op) ≫
              ((lastDirections X.length_eq).map t).op = _
            rw [CategoryTheory.Functor.map_id, op_id, Category.comp_id, ← op_comp]
            exact congrArg Quiver.Hom.op hw
        rw [hg]
        show (((halfIntervalEndMod d).map (𝟙 _)).app _ ≫
          ((halfIntervalEndMod d).obj (1 : ℕ)).map (v ≫ targetHom (0 : Fin (d + 1))).op).hom.app _
            c = _
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
        exact congrArg (fun φ => φ.app (op ⦋0⦌) c)
          (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map_comp
            (targetHom (0 : Fin (d + 1))).op v.op)
      · rfl
  have hb : (Functor.uncurry.obj X.bord).map f =
      (X.bord.obj (1 : ℕ)).map (targetHom ⟨k, by have := X.length_le; omega⟩).op := by
    simp [f, Functor.uncurry]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun a => (X.productBdry _).app (op ⦋0⦌) (a, s)) h2) ?_)
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (X.cone s)) hb).symm.trans h1.symm
  · exact h3.symm

/-- The suspended end of the half-interval is the point at which the product is the object of the
fibre. -/
theorem suspendedEnd_eq : X.suspendedEnd = ProductSanity.endElement X := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have hu : (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0 :
      op (morphismIndex (n - (k + 1) + 1) 0) ⟶
        op ((lastDirections X.length_eq).obj (morphismIndex n k))) =
      (eqToHom (ProductSanity.lastDirections_zero X.length_eq)).op := by
    refine congrArg Quiver.Hom.op (funext fun j => ?_)
    ext x : 3
    exact Fin.ext (by
      have := (((eqToHom (ProductSanity.lastDirections_zero X.length_eq)) j).toOrderHom x).isLt
      have h0 : (morphismIndex (n - (k + 1) + 1) 0 j).len = 0 := by simp [morphismIndex]
      simp only [SimplexCategory.const, SimplexCategory.Hom.toOrderHom_mk]
      show (0 : ℕ) = _
      omega)
  have hc : (halfIntervalEnd (n - (k + 1))).object = (halfIntervalEnd (n - (k + 1))).cell := by
    refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    obtain rfl : β = (0 : Fin 1) := Fin.fin_one_eq_zero β
    have h0 : ∀ z ∈ (halfIntervalEnd (n - (k + 1))).cell.1.2 (0 : Fin 1), moveBody 0 z = z :=
      fun z hz => by
        obtain ⟨e1, -, e3, -⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
        simp only [moveBody, e1, e3]
        rw [show bodyEmb 0 (0 : ℕ → ℝ) = 0 from Function.extend_zero _, ← e1]
        exact Prod.ext (Prod.ext rfl (Prod.ext (e1.trans e3.symm) rfl)) rfl
    exact (Set.image_congr h0).trans (Set.image_id' _)
  refine Eq.trans ?_ (congrArg (fun φ => ((((PBordFrGamma (n - (k + 1) + 1)
    (n - (k + 1) + 1)).obj (1 : ℕ)).map φ).app (op ⦋0⦌)) (halfIntervalEnd (n - (k + 1))).cell) hu)
    |>.trans ?_
  · exact congrArg (fun e => ((((PBordFrGamma (n - (k + 1) + 1)
      (n - (k + 1) + 1)).obj (1 : ℕ)).map (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0 :
        op (morphismIndex (n - (k + 1) + 1) 0) ⟶
          op ((lastDirections X.length_eq).obj (morphismIndex n k)))).app (op ⦋0⦌)) e) hc
  · simp only [ProductSanity.endElement, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id]
    rfl

/-- **The cone runs to `E`.** The target of the cone on a smoothed fibre is the object of the
fibre, included among the bordisms with empty deepest stratum. -/
theorem target_cone_linkObject (s : X.smoothFrames _⦋0⦌) :
    ((X.bord.obj (1 : ℕ)).map (targetHom ⟨k, by have := X.length_le; omega⟩).op).app _ (X.cone s) =
      ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n k))).app _
        (X.linkObject.app (op ⦋0⦌) s) := by
  rw [target_cone, suspendedEnd_eq, ProductSanity.product_endElement_eq_linkObject]

/-- The cone on a smoothed fibre starts at the unit and has trivial looped boundary: it is an arrow
out of the empty bordism. -/
theorem isTrivialOn_cone (s : X.smoothFrames _⦋0⦌) :
    (UnitPart.outOfUnit ⟨k, by have := X.length_le; omega⟩
      (morphismIndex n (k + 1))).IsTrivialOn (A := X.bord) (X.cone s) := by
  let c : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (morphismIndex n (k + 1)))
  let B := UnitPart.outOfUnit (n := n) ⟨k, by have := X.length_le; omega⟩ (morphismIndex n (k + 1))
  let β := halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq
  let e₀ : (pointedCellDiagram.{0} B).obj c _⦋0⦌ := ULift.up ⟨(𝟙 _, 1), fun h =>
    absurd h (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)⟩
  have key : ∀ {Y} (f : c ⟶ Y), ((Functor.uncurry.obj X.bord).map f).app (op ⦋0⦌) (X.cone s) =
      (X.productBdry Y).app (op ⦋0⦌)
        ((β.app Y).app (op ⦋0⦌) (((pointedCellDiagram.{0} B).map f).app (op ⦋0⦌) e₀), s) := fun f =>
    ((congrArg (fun φ => φ.app (op ⦋0⦌) ((β.app c).app (op ⦋0⦌) e₀, s))
      (X.productBdry_natural _ _ f)).symm.trans
      (congrArg (fun a => (X.productBdry _).app (op ⦋0⦌) (a, s))
        (congrArg (fun φ => φ.app (op ⦋0⦌) e₀) (β.naturality f)).symm))
  intro l φ hφ
  let f₁ : c ⟶ ((1 : ℕ), op l) := Prod.mkHom (𝟙 _) φ.op
  let f₀ : c ⟶ ((1 : ℕ), op l) :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0) φ.op
  have h₁ : (Functor.uncurry.obj X.bord).map f₁ = (X.bord.obj (1 : ℕ)).map φ.op := by
    simp [f₁, c, Functor.uncurry]
  have h₀ : (Functor.uncurry.obj X.bord).map f₀ = (X.bord.obj (1 : ℕ)).map φ.op ≫
      (X.bord.map (SegalGamma.ofFun (m := 1) fun _ => 0)).app (op l) :=
    ((X.bord.map (SegalGamma.ofFun (m := 1) fun _ => 0)).naturality φ.op).symm
  have hB : B.Mem (φ ≫ 𝟙 _) := by rwa [Category.comp_id]
  have he : ((pointedCellDiagram.{0} B).map f₀).app (op ⦋0⦌) e₀ =
      ((pointedCellDiagram.{0} B).map f₁).app (op ⦋0⦌) e₀ := by
    classical
    exact ULift.ext _ _ (Subtype.ext (Prod.ext rfl ((if_pos hB).trans (if_pos hB).symm)))
  refine Eq.trans ?_ ((key f₁).symm.trans (congrArg (fun ψ => ψ.app (op ⦋0⦌) (X.cone s)) h₁))
  refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) (X.cone s)) h₀).symm.trans ((key f₀).trans ?_)
  exact congrArg (fun a => (X.productBdry _).app (op ⦋0⦌) ((β.app _).app (op ⦋0⦌) a, s)) he

/-- The cone on a smoothed fibre has a vertex: over the middle times a point of the stratum of the
greatest codimension, with the label of the frame. -/
theorem exists_mem_cone_top (s : X.smoothFrames _⦋0⦌) :
    ∃ z ∈ (X.cone s).1.2.1 (Fin.last (k + 1)) (0 : Fin 1),
      (∀ d : Fin n, z.1.1.2.1 d = 1 / 2) ∧
        z.2.proj = (s.1.1 (ExtSimplex.vertex 0)).proj := by
  let d := n - (k + 1)
  let A := Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _
  let c := (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel
  let L := (lastDirections X.length_eq).obj (morphismIndex n (k + 1))
  let g₀ : (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
    Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex X.length_eq)).op
  let g₁ : (((1 : ℕ), op L) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => 1)
      ((lastDirections X.length_eq).map (𝟙 (morphismIndex n (k + 1)))).op
  have hg : g₁ = 𝟙 _ := by
    refine Prod.ext (SegalGamma.hom_ext fun i => ?_) ?_
    · fin_cases i <;> rfl
    · exact congrArg Quiver.Hom.op ((lastDirections X.length_eq).map_id _)
  have hmap : ∀ {K K' : Fin (d + 1) → SimplexCategory} (h : K' = K)
      (p : (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      ((A.map (Prod.mkHom (𝟙 _) (eqToHom h).op : (((1 : ℕ), op K) : SegalGamma × _) ⟶
        ((1 : ℕ), op K'))).app (op ⦋0⦌) p).1.2 = p.1.2 := by
    intro K K' h p
    subst h
    rw [show (Prod.mkHom (𝟙 _) (eqToHom rfl).op : (((1 : ℕ), op K') : SegalGamma × _) ⟶ _) = 𝟙 _
      from rfl, CategoryTheory.Functor.map_id]
    rfl
  let x := ((halfIntervalSuspensionCell k d X.length_eq).app
    ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id ⟨k, by
        have := X.length_le; omega⟩)⟩)
  have e1 : x.1.2 = (A.map g₁).app (op ⦋0⦌) ((A.map g₀).app (op ⦋0⦌) c) := by
    show (A.obj ((1 : ℕ), op L)).map (⦋0⦌.const ⦋0⦌ 0).op
      ((A.map g₁).app _ ((A.map g₀).app _ c)) = _
    rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op
      (Subsingleton.elim _ _), Functor.map_id_apply]
  rw [hg, CategoryTheory.Functor.map_id] at e1
  let zS : (halfIntervalEnd d).datum.toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (d + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ (halfIntervalEnd d).singularLabel,
        vertexFrame (halfIntervalEnd d).datum.length_le 0⟩)
  have hc : zS ∈ c.1.2 (Fin.last 1) (0 : Fin 1) := by
    refine ((halfIntervalEnd d).datum.coneGraphs_last
      (halfIntervalEnd d).singularLabel (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
    norm_num [zS]
  have hS : zS ∈ x.1.2.1.2 (Fin.last 1) (0 : Fin 1) := by
    rw [e1]
    exact (congrFun (congrFun (hmap (lastDirections_morphismIndex X.length_eq) c) _) _).symm.subset
      hc
  refine ⟨(productVector (wallSlotEmb k) zS.1 0, _),
    (X.productBdryStrata_last _ _ _ _ (0 : Fin 1)).symm.subset ⟨zS, hS, rfl, rfl⟩,
    fun i => ?_, rfl⟩
  by_cases h : (i : ℕ) < k <;> simp [productVector, lastTimes, h, zS]

open SimpleData in
/-- Over the empty link in dimension one, where there is one frame and one smoothing of it, every
pair over the smoothed frames comes from a pair over the frames by forgetting. -/
theorem exists_forgetPairs_eq (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (q : (emptyDatum 0).pairsSmooth C _⦋0⦌) :
    ∃ p, ((emptyDatum 0).forgetPairs C).app (op ⦋0⦌) p = q := by
  obtain ⟨s, -⟩ := exists_smoothFrame 0
    (Bundle.OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ))
  let X := emptyDatum 0
  let η₀ := (hoPullback.snd _ _).app (op ⦋0⦌) q
  let T := η₀.1.app (op ⦋0⦌) (𝟙 _) s
  let η : (equivariantHom (orthogonalSing (1 - (0 + 1))) X.singularFrames
      (boundaryLoopTheories 0 (1 - (0 + 1)) X.length_eq C).X).toSSet _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans (SSet.const T), fun c b g p => by
      rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
        Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
      rw [oneApp_smulApp, oneApp_smulApp]⟩
  have hη : (X.forgetBoundary C).app (op ⦋0⦌) η = η₀ := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    obtain rfl : p = X.smoothFrames.map b s := smoothFrames_emptyDatum_subsingleton _ _
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (η₀.1.naturality b (𝟙 _)) s).symm.trans
      (congrArg (fun b' => (η₀.1.app c b') (X.smoothFrames.map b s))
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
    exact congrArg (fun f => (boundaryLoopTheories 0 (1 - (0 + 1)) X.length_eq C).X.map f T)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  let φ : Δ[0] ⟶ X.pairsSmooth C := SSet.yonedaEquiv.symm q
  have hφ : φ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) = q :=
    (SSet.yonedaEquiv_comp (𝟙 _) φ).symm.trans
      ((congrArg _ (Category.id_comp φ)).trans (Equiv.apply_symm_apply _ _))
  have hsnd : φ ≫ hoPullback.snd _ _ = SSet.const η₀ :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp φ _).trans
      ((congrArg (fun t => (hoPullback.snd _ _).app (op ⦋0⦌) t)
        (Equiv.apply_symm_apply _ q)).trans (SSet.yonedaEquiv_const η₀).symm))
  have h₀ : (φ ≫ hoPullback.fst _ _) ≫ X.linkValues C =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 0 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have h₁ : SSet.const η ≫ (CobordismLow.equivariantPostcomp X.singularFrames
      (loopTheoriesRestriction 0 (1 - (0 + 1)) X.length_eq C) ≫ X.forgetFramed C) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 1 := by
    refine Eq.trans ?_ ((congrArg (φ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) hsnd).symm.trans (Category.assoc _ _ _))
    refine (congrArg (SSet.const η ≫ ·) ((Category.comp_id _).symm.trans
      (X.postcomp_precomp_forgetSmoothing C))).trans ?_
    rw [← Category.assoc, SSet.const_comp, hη]
  let P : Δ[0] ⟶ X.pairs C := hoPullback.mk (φ ≫ hoPullback.fst _ _) (SSet.const η)
    (φ ≫ hoPullback.path _ _) h₀ h₁
  have hP : P ≫ X.forgetPairs C = φ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (X.forgetPairs_fst C)).trans
        (hoPullback.mk_fst _ _ _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans
          ((SSet.const_comp η _).trans ((congrArg SSet.const hη).trans hsnd.symm)))))
    · refine (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (hoPullback.map_path _ _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans
          ?_)))
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _
  exact ⟨P.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])),
    (congrArg (fun ψ => ψ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) hP).trans hφ⟩

/-- **An arrow to the value at the link.** For a pair over the smoothed frames, at every smoothed
frame `s` and framed bordism `x` the value of the functor at the product of `x` with the link lies
in the component of the value of the theory with free boundary, restricted. -/
theorem mk_evalAt_pairsSmooth (q : X.pairsSmooth C _⦋0⦌) (s : X.smoothFrames _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj d) _⦋0⦌) :
    SSet.π₀.mk ((coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.product.1.app d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌)
            ((X.pairsSmoothFst C).app (op ⦋0⦌) q)) =
      SSet.π₀.mk ((coherentNat.evalAt d x).app (op ⦋0⦌)
        ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
          (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) s))) := by
  unfold pairsSmooth at q
  let ev := (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).ι ≫ ihomEvalAt _ _ s ≫
        coherentNat.evalAt d x
  let p := (X.pairsSmoothPath C).app (op ⦋0⦌) q
  have h0 := congrArg (fun f => f.app (op ⦋0⦌) q) (hoPullback.condition₀ (X.linkValues C)
    (CobordismLow.equivariantPostcomp X.smoothFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C)))
  have h1 := congrArg (fun f => f.app (op ⦋0⦌) q) (hoPullback.condition₁ (X.linkValues C)
    (CobordismLow.equivariantPostcomp X.smoothFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C)))
  have hs : X.smoothFrames.map ((⦋0⦌).const ⦋0⦌ 0).op s = s := by
    rw [show ((⦋0⦌).const ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _, op_id, Functor.map_id_apply]
  have hev : SSet.π₀.mk (ev.app (op ⦋0⦌) ((pathSpace.ev _ 0).app (op ⦋0⦌) p)) =
      SSet.π₀.mk (ev.app (op ⦋0⦌) ((pathSpace.ev _ 1).app (op ⦋0⦌) p)) :=
    congrArg (SSet.mapπ₀ ev) (π₀_ev_eq p)
  have hL : ev.app (op ⦋0⦌) ((X.linkValues C).app (op ⦋0⦌) ((X.pairsSmoothFst C).app (op ⦋0⦌) q)) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.product.1.app d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌)
            ((X.pairsSmoothFst C).app (op ⦋0⦌) q) := by
    show (coherentNat.evalAt d x).app (op ⦋0⦌) (((X.linkValues C).app (op ⦋0⦌) _).1.app (op ⦋0⦌)
        (𝟙 _) (X.smoothFrames.map _ s)) = _
    rw [hs]
    exact X.evalAt_linkValues C _ s d x
  have hR : ev.app (op ⦋0⦌) ((CobordismLow.equivariantPostcomp X.smoothFrames
      (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C)).app (op ⦋0⦌)
      ((hoPullback.snd _ _).app (op ⦋0⦌) q)) =
      (coherentNat.evalAt d x).app (op ⦋0⦌)
        ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
          (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) s)) := by
    show (coherentNat.evalAt d x).app (op ⦋0⦌)
      ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) (X.smoothFrames.map _ s))) = _
    rw [hs]
  refine hL.symm ▸ hR ▸ ?_
  exact ((congrArg (fun t => SSet.π₀.mk (ev.app (op ⦋0⦌) t)) h0).trans hev).trans
    (congrArg (fun t => SSet.π₀.mk (ev.app (op ⦋0⦌) t)) h1).symm

/-- At every cell, the target of the value at the half-interval is the value of the restriction at
the suspended end of the half-interval. -/
theorem evalAt_loopTarget_evalLoopHalfInterval
    (η : (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (y : (pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k))).obj d _⦋0⦌) :
    (coherentNat.evalAt d y).app (op ⦋0⦌)
        ((loopTarget ⟨k, by have := X.length_le; omega⟩ C).app (op ⦋0⦌)
          ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η)) =
      (coherentNat.evalAt d (((cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
          (LoopTheoriesSanity.framedEnd (n - (k + 1)))).app d).app (op ⦋0⦌) y)).app (op ⦋0⦌)
        ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η) :=
  Eq.trans (b := (coherentNat.evalAt d y).app (op ⦋0⦌)
      ((coherentNat.precomp (cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
          (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C)).app (op ⦋0⦌)
        ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η)))
    (congrArg (fun u => (coherentNat.evalAt d y).app (op ⦋0⦌) u) (ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (LoopTheoriesSanity.evalLoopHalfInterval_comp_loopTarget k (n - (k + 1)) X.length_eq C)
          (op ⦋0⦌)) η))
    (congrArg (fun φ => φ.app (op ⦋0⦌)
      ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η))
      (coherentNat.precomp_evalAt (cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
          (LoopTheoriesSanity.framedEnd (n - (k + 1)))) d y))

/-- **The source's `η_x`.** For a pair over the smoothed frames the theory `η` at a smoothed frame
gives an arrow out of the unit whose target is, up to a path at every cell, the value of the
functor on the shorter datum at the link times the end of the half-interval. -/
theorem mk_arrow_target (q : X.pairsSmooth C _⦋0⦌) (s : X.smoothFrames _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (y : (pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k))).obj d _⦋0⦌)
    (η : (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X _⦋0⦌)
    (hη : ((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) s = η) :
    SSet.π₀.mk ((coherentNat.evalAt d y).app (op ⦋0⦌)
        ((loopTarget ⟨k, by have := X.length_le; omega⟩ C).app (op ⦋0⦌)
          ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η))) =
      SSet.π₀.mk ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.product.1.app d).app (op ⦋0⦌)
          (((cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
            (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
              (LoopTheoriesSanity.framedEnd (n - (k + 1)))).app d).app (op ⦋0⦌) y, s))).app
                (op ⦋0⦌) ((X.pairsSmoothFst C).app (op ⦋0⦌) q)) := by
  subst hη
  exact (congrArg SSet.π₀.mk (X.evalAt_loopTarget_evalLoopHalfInterval C _ d y)).trans
    (X.mk_evalAt_pairsSmooth C q s d _).symm

/-- The same for a pair over the frames, read at the frame under a smoothed one. -/
theorem mk_evalAt_pairs (p : X.pairs C _⦋0⦌) (s : X.smoothFrames _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj d) _⦋0⦌) :
    SSet.π₀.mk ((coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d
        ((X.product.1.app d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌)
            ((hoPullback.fst _ _).app (op ⦋0⦌) p)) =
      SSet.π₀.mk ((coherentNat.evalAt d x).app (op ⦋0⦌)
        ((loopTheoriesRestriction k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
          (((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
            (X.forgetSmoothing.app (op ⦋0⦌) s)))) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) p) (X.forgetPairs_fst C)
  refine ((congrArg (fun Z => SSet.π₀.mk ((coherentHom.evalAt _ d
    ((X.product.1.app d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z)) h).symm.trans
      (X.mk_evalAt_pairsSmooth C ((X.forgetPairs C).app (op ⦋0⦌) p) s d x)).trans ?_
  rw [X.forgetPairs_snd_apply C p s]

open SimpleData in
/-- **Example 4.3.10.** With a point as link, in every pair over the smoothed frames of the
restricted identity the theory with free boundary ends at a bordism that is not empty, so the
trivial theory is in no such pair. -/
theorem pairsSmooth_pointDatum_target (q : pointDatum.pairsSmooth pointDatum.bord _⦋0⦌)
    (hq : (pointDatum.pairsSmoothFst pointDatum.bord).app (op ⦋0⦌) q =
      ((symmMonoidalFun.precomp pointDatum.inclusion pointDatum.bord).app (op (zeroIndex 1))).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 pointDatum.bord))) :
    ((coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
      ((loopTheoriesRestriction 0 0 pointDatum.length_eq pointDatum.bord).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) restFrame)) :
          (pointDatum.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 0)) _⦋0⦌).1.2.1
            0 (0 : Fin 1) |>.Nonempty := by
  have h := pointDatum.mk_evalAt_pairsSmooth pointDatum.bord q restFrame
    ((1 : ℕ), op (morphismIndex 1 0)) pointCell
  rw [hq, pointDatum.evalAt_inclusion_id] at h
  obtain ⟨z, hz⟩ := nonempty_product_pointCell
  exact (pointDatum.toStructuredShape.nonempty_strata_iff_of_π₀_mk_eq Nat.one_pos rfl 0 0 h).1
    ⟨_, z, hz, rfl⟩

open SimpleData in
/-- With a point as link, the path of a pair of the restricted identity ends at the frame at framed
theories whose value at the point is not empty: the path compares the values themselves. -/
theorem pairsSmooth_pointDatum_path_end (q : pointDatum.pairsSmooth pointDatum.bord _⦋0⦌)
    (hq : (pointDatum.pairsSmoothFst pointDatum.bord).app (op ⦋0⦌) q =
      ((symmMonoidalFun.precomp pointDatum.inclusion pointDatum.bord).app (op (zeroIndex 1))).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 pointDatum.bord))) :
    ((coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
      ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
      (((pathSpace.ev _ 1).app (op ⦋0⦌)
        ((pointDatum.pairsSmoothPath pointDatum.bord).app (op ⦋0⦌) q)).1.app
          (op ⦋0⦌) (𝟙 _) restFrame) :
        (pointDatum.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 0)) _⦋0⦌).1.2.1
          0 (0 : Fin 1) |>.Nonempty := by
  have h1 := congrArg (fun f => f.app (op ⦋0⦌) q)
    (pointDatum.pairsSmooth_path_one pointDatum.bord)
  exact h1 ▸ pairsSmooth_pointDatum_target q hq

/-- Forgetting the smoothings keeps the path. -/
theorem forgetPairs_path :
    X.forgetPairs C ≫ X.pairsSmoothPath C = hoPullback.path _ _ := by
  refine (hoPullback.map_path _ _ _ _ _).trans ?_
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- At the vertex of the cone the structure is the frame: a vertical vector has as value the
combination of the frame with its last components as coefficients. -/
theorem cone_top_apply (s : X.smoothFrames _⦋0⦌)
    {z : X.toStructuredShape.Graph (Fin.last (k + 1)) 0}
    (hz : z ∈ (X.cone s).1.2.1 (Fin.last (k + 1)) (0 : Fin 1)) :
    z.2 = (⟨(s.1.1 (ExtSimplex.vertex 0)).proj, (s.1.1 (ExtSimplex.vertex 0)).basis.repr.symm
      (WithLp.toLp 2 fun p => z.1.2.2 ⟨k + 1 + p, by omega⟩)⟩ : X.topBundle.Total) := by
  obtain ⟨zS, hS, h1, h2⟩ := (X.productBdryStrata_last _ _ _ _ (0 : Fin 1)).subset hz
  rw [halfIntervalSuspensionCell_graphs X.length_eq
    (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)] at hS
  have hS' := ((halfIntervalEnd (n - (k + 1))).datum.coneGraphs_last _ (0 : Fin 1)).subset hS
  obtain ⟨-, -, -, -, -, h6⟩ := hS'
  have e : zS.2.snd = WithLp.toLp 2 fun p : Fin (n - (k + 1)) =>
      z.1.2.2 ⟨k + 1 + p, by omega⟩ := by
    rw [h1, h6]
    refine congrArg (WithLp.toLp 2) (funext fun p => ?_)
    show zS.1.2.2 _ = lastTimes n k 0 zS.1.2.2 _
    rw [lastTimes, if_neg (by show ¬ (k + 1 + (p : ℕ) < k); omega)]
    exact congrArg _ (Fin.ext (by show 1 + (p : ℕ) = k + 1 + p - k; omega))
  rw [h2, Subsingleton.elim zS.1.1.2.2 (ExtSimplex.vertex 0), e]

open SimpleData in
/-- **Example 4.3.10.** With a point as link the cone has a singular point and its target a point
of the open stratum. -/
theorem cone_pointDatum :
    ((pointDatum.cone restFrame).1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty ∧
      ((((pointDatum.bord.obj (1 : ℕ)).map (targetHom (0 : Fin 1)).op).app (op ⦋0⦌)
        (pointDatum.cone restFrame)).1.2.1 0 (0 : Fin 1)).Nonempty := by
  obtain ⟨z, hz, -⟩ := pointDatum.exists_mem_cone_top restFrame
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [show (((pointDatum.bord.obj (1 : ℕ)).map (targetHom (0 : Fin 1)).op).app (op ⦋0⦌)
    (pointDatum.cone restFrame)) = _ from pointDatum.target_cone restFrame]
  let y : GraphInf (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0 :=
    (((0, ((fun _ => 7 / 8), ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, 0⟩)
  have hy : y ∈ pointDatum.suspendedEnd.1.2.1.2 (0 : Fin 1) := by
    have h0 : y ∈ (halfIntervalEnd 0).object.1.2 (0 : Fin 1) := by
      refine ⟨(((0, ((fun _ => 7 / 8), ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, 0⟩),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun i => ?_, rfl, ?_⟩, ?_⟩
      · norm_num [linkIntervals, Fin.fin_one_eq_zero i, upperInterval]
      · simp
      · simp only [y, moveBody, bodyEmb]
        have he : Function.extend (linkBody 0) (0 : ℕ → ℝ) 0 = 0 := funext fun i => by
          classical
          rw [Function.extend_def]
          split <;> rfl
        ext <;> simp [he]
    refine ⟨h0, fun i => ?_⟩
    simp [y, IntSimplex.reindex, SimplexCategory.const, Fin.fin_one_eq_zero i, Link.object,
      halfIntervalEnd, halfIntervalEndCell, linkIntervals, upperInterval]
    norm_num
  exact ⟨_, (productVector (n := 1) (k := 0) (bodySlotEmb 0) y.1 0,
    (⟨PUnit.unit, WithLp.toLp 2 fun _ => (splitLast (d := 0) y.2.snd).1⟩ :
      (pointShape.bundle 0).Total)), ⟨y, hy, 0, 0, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

/-- **Example 4.3.23.** At a domain wall, in every dimension, the standard frame has a smoothing
that moves the two points, and the cone there has a singular point. -/
theorem cone_wallDatum (d : ℕ) :
    ∃ s : (wallDatum d).toStructured.smoothFrames _⦋0⦌,
      (s.1.2 0).Nonempty ∧
      (((wallDatum d).toStructured.cone s).1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty := by
  let s : (wallDatum d).toStructured.smoothFrames _⦋0⦌ :=
    ⟨(ContinuousMap.const _ ((wallDatum d).labelFrame PUnit.unit),
        (wallDatum d).linkSmoothing PUnit.unit),
      (wallDatum d).isSmoothing_linkSmoothing PUnit.unit⟩
  obtain ⟨z, hz, -⟩ := (wallDatum d).toStructured.exists_mem_cone_top s
  refine ⟨s, ?_, z, hz⟩
  obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (d + 1) 0
  obtain rfl : u = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨w, hw, -⟩ := wallDatum_exists_point true ht 0
  exact ⟨((ExtSimplex.vertex 0, (w.1.1.1, w.1.2.1)), (linkEmb 0 0 w.1.1.1, linkEmb 0 0 w.1.2.1)),
    ((wallDatum d).mem_linkVectors_toStructured PUnit.unit).2 ⟨w, hw, rfl⟩, rfl⟩

/-- Forgetting the smoothings commutes with restriction to the framed theories. -/
theorem forget_restriction (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    CobordismLow.equivariantPostcomp X.singularFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ X.forgetFramed C =
      X.forgetBoundary C ≫ CobordismLow.equivariantPostcomp X.smoothFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) :=
  (Category.comp_id _).symm.trans (X.postcomp_precomp_forgetSmoothing C)

open SimpleData in
/-- **Example 4.3.10.** With a point as link the identity goes to the pair of a functor whose value
at the link is not empty and of a family whose arrow at the frame is the cone, with its singular
point. -/
theorem evalPairs_pointDatum :
    let X := pointDatum
    let q : X.pairsSmooth X.bord _⦋0⦌ :=
      (X.evalPairs X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
    let u : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 0)) _⦋0⦌ :=
      (coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
        (((X.linkValues X.bord).app (op ⦋0⦌)
          ((X.pairsSmoothFst X.bord).app (op ⦋0⦌) q)).1.app (op ⦋0⦌) (𝟙 _) restFrame)
    let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1)) _⦋0⦌ :=
      (coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.outOfUnit (0 : Fin 1) (morphismIndex 1 1)))
        (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex 1 1))
        (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin 1))⟩)).app (op ⦋0⦌)
        ((evalLoopHalfInterval 0 0 X.length_eq X.bord).app (op ⦋0⦌)
          (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) restFrame))
    (u.1.2.1 0 (0 : Fin 1)).Nonempty ∧ v = X.cone restFrame ∧
      (v.1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty := by
  intro X q u v
  have hf : (X.pairsSmoothFst X.bord).app (op ⦋0⦌) q =
      ((symmMonoidalFun.precomp X.inclusion X.bord).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 X.bord)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (X.evalPairs_fst X.bord) (op ⦋0⦌))
      (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
  have hu : u = ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex 1 0))).app (op ⦋0⦌)
      ((X.product.1.app ((1 : ℕ), op (morphismIndex 1 0))).app (op ⦋0⦌)
        (pointCell, restFrame)) := by
    refine (X.evalAt_linkValues X.bord _ restFrame _ pointCell).trans ?_
    rw [hf]
    exact X.evalAt_inclusion_id _ _
  have hv : v = X.cone restFrame := by
    refine (X.evalAt_evalLoopHalfInterval_evalPairs X.bord _ restFrame).trans ?_
    exact symmMonoidalFun.evalAt_ofNatTrans_app _ _ _
  obtain ⟨w, hw⟩ := nonempty_product_pointCell
  obtain ⟨z, hz, -⟩ := X.exists_mem_cone_top restFrame
  refine ⟨?_, hv, ?_⟩
  · rw [hu]
    exact ⟨_, w, hw, rfl⟩
  · rw [hv]
    exact ⟨z, hz⟩

open SimpleData in
/-- A family of framed theories over the frame of a point, not all values empty, stays so when
the smoothings are forgotten. -/
theorem exists_forgetFramed_pointDatum :
    ∃ a : (equivariantHom (orthogonalSing (1 - (0 + 1))) pointDatum.singularFrames
        (framedLoopTheories 0 (1 - (0 + 1)) pointDatum.length_eq pointDatum.bord).X).toSSet _⦋0⦌,
      ((coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
        (((pointDatum.forgetFramed pointDatum.bord).app (op ⦋0⦌) a).1.app (op ⦋0⦌) (𝟙 _)
          restFrame) : (pointDatum.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 0)) _⦋0⦌).1.2.1
            0 (0 : Fin 1) |>.Nonempty := by
  let X := pointDatum
  let T := ((X.linkValues X.bord).app (op ⦋0⦌)
    (((symmMonoidalFun.precomp X.inclusion X.bord).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 X.bord)))).1.app (op ⦋0⦌) (𝟙 _) restFrame
  have hT : Functor.HomObj.ofNatTrans (SSet.const T) ∈ (equivariantHom
      (orthogonalSing (1 - (0 + 1))) X.singularFrames
      (framedLoopTheories 0 (1 - (0 + 1)) X.length_eq X.bord).X).obj (op ⦋0⦌) := fun c b g p => by
    rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
      Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
    rw [oneApp_smulApp, oneApp_smulApp]
  refine ⟨⟨_, hT⟩, ?_⟩
  obtain ⟨w, hw⟩ := nonempty_product_pointCell
  have key : (coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
      ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
      ((SSet.const T : X.singularFrames ⟶ _).app (op ⦋0⦌)
        (X.forgetSmoothing.app (op ⦋0⦌) restFrame)) =
      ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex 1 0))).app (op ⦋0⦌)
        ((X.product.1.app ((1 : ℕ), op (morphismIndex 1 0))).app (op ⦋0⦌)
          (pointCell, restFrame)) := by
    rw [const_app_vertex]
    exact (X.evalAt_linkValues X.bord _ restFrame _ pointCell).trans (X.evalAt_inclusion_id _ _)
  let a₀ : (equivariantHom (orthogonalSing (1 - (0 + 1))) X.singularFrames
      (framedLoopTheories 0 (1 - (0 + 1)) X.length_eq X.bord).X).toSSet _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans (SSet.const T), hT⟩
  refine Set.Nonempty.mono (le_of_eq (congrArg (fun t : (pointDatum.bord.obj (1 : ℕ)).obj
    (op (morphismIndex 1 0)) _⦋0⦌ => t.1.2.1 0 (0 : Fin 1))
      ((congrArg (fun t => (coherentNat.evalAt _ pointCell).app (op ⦋0⦌) t)
        (X.forgetFramed_apply X.bord a₀ restFrame)).trans key).symm)) ?_
  exact ⟨_, w, hw, rfl⟩

open SimpleData in
/-- A family of theories with free boundary over the frame of a point whose arrow has a singular
point keeps it when the smoothings are forgotten. -/
theorem exists_forgetBoundary_pointDatum :
    ∃ a : (equivariantHom (orthogonalSing (1 - (0 + 1))) pointDatum.singularFrames
        (boundaryLoopTheories 0 (1 - (0 + 1)) pointDatum.length_eq pointDatum.bord).X).toSSet _⦋0⦌,
      ((coherentNat.evalAt
          (F := pointedCellDiagram.{0} (UnitPart.outOfUnit (0 : Fin 1) (morphismIndex 1 1)))
          (G := Functor.uncurry.obj pointDatum.bord) ((1 : ℕ), op (morphismIndex 1 1))
          (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin 1))⟩)).app (op ⦋0⦌)
        ((evalLoopHalfInterval 0 (1 - (0 + 1)) pointDatum.length_eq pointDatum.bord).app (op ⦋0⦌)
          (((pointDatum.forgetBoundary pointDatum.bord).app (op ⦋0⦌) a).1.app (op ⦋0⦌) (𝟙 _)
            restFrame)) : (pointDatum.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1)) _⦋0⦌).1.2.1
              (Fin.last 1) (0 : Fin 1) |>.Nonempty := by
  let X := pointDatum
  let T := ((X.coneValues X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))).1.app
    (op ⦋0⦌) (𝟙 _) restFrame
  have hT : Functor.HomObj.ofNatTrans (SSet.const T) ∈ (equivariantHom
      (orthogonalSing (1 - (0 + 1))) X.singularFrames
      (boundaryLoopTheories 0 (1 - (0 + 1)) X.length_eq X.bord).X).obj (op ⦋0⦌) := fun c b g p => by
    rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
      Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
    rw [oneApp_smulApp, oneApp_smulApp]
  let a₀ : (equivariantHom (orthogonalSing (1 - (0 + 1))) X.singularFrames
      (boundaryLoopTheories 0 (1 - (0 + 1)) X.length_eq X.bord).X).toSSet _⦋0⦌ := ⟨_, hT⟩
  refine ⟨a₀, ?_⟩
  obtain ⟨z, hz, -⟩ := X.exists_mem_cone_top restFrame
  have hT' : ((X.forgetBoundary X.bord).app (op ⦋0⦌) a₀).1.app (op ⦋0⦌) (𝟙 _) restFrame = T :=
    (X.forgetBoundary_apply X.bord a₀ restFrame).trans (const_app_vertex T _)
  have key : (coherentNat.evalAt
      (F := pointedCellDiagram.{0} (UnitPart.outOfUnit (0 : Fin 1) (morphismIndex 1 1)))
      (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex 1 1))
      (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin 1))⟩)).app (op ⦋0⦌)
      ((evalLoopHalfInterval 0 (1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌) T) =
        X.cone restFrame :=
    (evalAt_precomp_apply (halfIntervalSuspensionCell 0 (1 - (0 + 1)) X.length_eq) _ _ T).trans
      ((X.evalAt_coneValues X.bord _ restFrame _ _).trans
        (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _))
  refine Set.Nonempty.mono (le_of_eq (congrArg (fun t : (pointDatum.bord.obj (1 : ℕ)).obj
    (op (morphismIndex 1 1)) _⦋0⦌ => t.1.2.1 (Fin.last 1) (0 : Fin 1))
      ((congrArg (fun t => (coherentNat.evalAt _ _).app (op ⦋0⦌)
        ((evalLoopHalfInterval 0 (1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌) t)) hT').trans
          key).symm)) ⟨z, hz⟩

/-- **Arrows of a pair.** The identity gives a pair over the smoothed frames whose arrow at every
smoothed frame has a singular point and goes from the empty bordism to the value at the fibre,
times the end of the half-interval, of the functor on the shorter datum. -/
theorem evalPairs_id_arrow (s : X.smoothFrames _⦋0⦌) :
    let q : X.pairsSmooth X.bord _⦋0⦌ :=
      (X.evalPairs X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
    let i : Fin n := ⟨k, by have := X.length_le; omega⟩
    let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) _⦋0⦌ :=
      (coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (k + 1))))
        (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex n (k + 1)))
        (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id i)⟩)).app (op ⦋0⦌)
        ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq X.bord).app (op ⦋0⦌)
          (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) s))
    (v.1.2.1 (Fin.last (k + 1)) (0 : Fin 1)).Nonempty ∧
      (UnitPart.outOfUnit i (morphismIndex n (k + 1))).IsTrivialOn (A := X.bord) v ∧
      ((X.bord.obj (1 : ℕ)).map (targetHom i).op).app _ v =
        (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          ((1 : ℕ), op (morphismIndex n k))
          ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌)
              (X.suspendedEnd, s))).app
            (op ⦋0⦌) ((X.pairsSmoothFst X.bord).app (op ⦋0⦌) q) := by
  intro q i v
  have hv : v = X.cone s :=
    (X.evalAt_evalLoopHalfInterval_evalPairs X.bord _ s).trans
      (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _)
  have hf : (X.pairsSmoothFst X.bord).app (op ⦋0⦌) q =
      ((symmMonoidalFun.precomp X.inclusion X.bord).app (op (zeroIndex n))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 X.bord)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (X.evalPairs_fst X.bord) (op ⦋0⦌))
      (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
  obtain ⟨z, hz, -⟩ := X.exists_mem_cone_top s
  rw [hv, hf]
  exact ⟨⟨z, hz⟩, X.isTrivialOn_cone s,
    (X.target_cone s).trans (X.evalAt_inclusion_id _ _).symm⟩

/-- **Example 4.3.23.** At a domain wall, in every dimension, a frame of the non-empty stratum of
the wall has a smoothing, at which the arrow of that pair has a singular point. -/
theorem exists_evalPairs_arrow_wallDatum (d : ℕ) :
    let X := (wallDatum d).toStructured
    ∃ s : X.smoothFrames _⦋0⦌,
      let q : X.pairsSmooth X.bord _⦋0⦌ :=
        (X.evalPairs X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
      let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex (d + 1) 1)) _⦋0⦌ :=
        (coherentNat.evalAt
          (F := pointedCellDiagram.{0}
            (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)))
          (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex (d + 1) 1))
          (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin (d + 1)))⟩)).app
            (op ⦋0⦌)
          ((evalLoopHalfInterval 0 (d + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌)
            (((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) s))
      (v.1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty :=
  let s : (wallDatum d).toStructured.smoothFrames _⦋0⦌ :=
    ⟨(ContinuousMap.const _ ((wallDatum d).labelFrame PUnit.unit),
      (wallDatum d).linkSmoothing PUnit.unit), (wallDatum d).isSmoothing_linkSmoothing PUnit.unit⟩
  ⟨s, ((wallDatum d).toStructured.evalPairs_id_arrow s).1⟩

open SimpleData in
/-- **Example 4.3.23.** For a point with empty link in dimension one there is a pair over the
frames, forgetting to that of the identity functor, whose arrow at a frame has a singular point. -/
theorem exists_pairs_arrow_emptyDatum :
    let X := emptyDatum 0
    ∃ (p : X.pairs X.bord _⦋0⦌) (a : X.singularFrames _⦋0⦌),
      (X.forgetPairs X.bord).app (op ⦋0⦌) p =
        (X.evalPairs X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord)) ∧
      let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex (0 + 1) 1)) _⦋0⦌ :=
        (coherentNat.evalAt
          (F := pointedCellDiagram.{0}
            (UnitPart.outOfUnit (0 : Fin (0 + 1)) (morphismIndex (0 + 1) 1)))
          (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex (0 + 1) 1))
          (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin (0 + 1)))⟩)).app
            (op ⦋0⦌)
          ((evalLoopHalfInterval 0 (0 + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌)
            (((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _) a))
      (v.1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty := by
  intro X
  obtain ⟨s, -⟩ := exists_smoothFrame 0
    (Bundle.OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ))
  obtain ⟨p, hp⟩ := exists_forgetPairs_eq X.bord
    ((X.evalPairs X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord)))
  refine ⟨p, X.forgetSmoothing.app (op ⦋0⦌) s, hp, ?_⟩
  have h := X.forgetPairs_snd_apply X.bord p s
  rw [hp] at h
  rw [← h]
  exact (X.evalPairs_id_arrow s).1

/-- **Example 4.3.23.** At a domain wall, in every dimension, forgetting reads a family of framed
theories at the standard frame, whatever the smoothing. -/
theorem forgetFramed_wallDatum (d : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
    (a : (equivariantHom (orthogonalSing (d + 1 - (0 + 1)))
        (wallDatum d).toStructured.singularFrames
      (framedLoopTheories 0 (d + 1 - (0 + 1))
        (wallDatum d).toStructured.length_eq C).X).toSSet _⦋0⦌) :
    ((((wallDatum d).toStructured.forgetFramed C).app (op ⦋0⦌) a).1.app (op ⦋0⦌) (𝟙 _)
        ⟨(ContinuousMap.const _ ((wallDatum d).labelFrame PUnit.unit),
          (wallDatum d).linkSmoothing PUnit.unit),
            (wallDatum d).isSmoothing_linkSmoothing PUnit.unit⟩) =
      a.1.app (op ⦋0⦌) (𝟙 _) (ContinuousMap.const _ ((wallDatum d).labelFrame PUnit.unit)) :=
  (wallDatum d).toStructured.forgetFramed_apply C a _

section EndValues

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The cell of the end of the half-interval carries the identity to that end. -/
theorem cubeProductCell_top :
    ((cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
          (LoopTheoriesSanity.framedEnd (n - (k + 1)))).app ((1 : ℕ), op (morphismIndex n k))).app
        (op ⦋0⦌) (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩) = X.suspendedEnd := by
  let d := n - (k + 1)
  let A := Functor.uncurry.obj (framedBlockMod d) ⋙ Mod.forget _
  let L := (lastDirections X.length_eq).obj (morphismIndex n k)
  let u : L ⟶ morphismIndex (d + 1) (0 : Fin (d+1)).val := fun _ => SimplexCategory.const _ _ 0
  refine Subtype.ext (Prod.ext (Category.id_comp _) ?_)
  let Φ := Functor.uncurry.obj (PBordFrGamma (d+1) (d+1))
  let z : zeroIndex (d + 1) ⟶ morphismIndex (d + 1) (0 : Fin (d + 1)).val := fun _ =>
      SimplexCategory.const _ _ 0
  let g1 : (((1 : ℕ), op (morphismIndex (d + 1) (0 : Fin (d + 1)).val)) : SegalGamma × _) ⟶
      ((1 : ℕ), op (zeroIndex (d + 1))) :=
    Prod.mkHom (𝟙 _) z.op
  let g2 : (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
    Prod.mkHom (𝟙 _) (toZero L).op
  let g3 : (((1 : ℕ), op L) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => 1)
        ((lastDirections X.length_eq).map (𝟙 (morphismIndex n k))).op
  let g : (((1 : ℕ), op (morphismIndex (d + 1) (0 : Fin (d + 1)).val)) : SegalGamma × _) ⟶
      ((1 : ℕ), op L) :=
    Prod.mkHom (𝟙 _) u.op
  have hg : g1 ≫ g2 ≫ g3 = g := by
    refine Prod.ext ?_ ?_
    · show 𝟙 _ ≫ 𝟙 _ ≫ (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 1) = 𝟙 _
      rw [Category.id_comp, Category.id_comp]
      refine SegalGamma.hom_ext fun i => ?_
      fin_cases i <;> rfl
    · show z.op ≫ (toZero L).op ≫ ((lastDirections X.length_eq).map (𝟙 _)).op = u.op
      rw [CategoryTheory.Functor.map_id, op_id, Category.comp_id, ← op_comp]
      exact congrArg Quiver.Hom.op (funext fun i => SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun x => rfl)))
  have hA : ∀ {Y₁ Y₂ : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ} (a : Y₁ ⟶ Y₂) {Y₃}
      (b : Y₂ ⟶ Y₃) (w : (A.obj Y₁).obj (op ⦋0⦌)),
      (A.map b).app _ ((A.map a).app _ w) = (A.map (a ≫ b)).app _ w := fun a _ b w => by
    rw [A.map_comp]; rfl
  have hm : ∀ (v : L ⟶ morphismIndex (d + 1) (0 : Fin (d + 1)).val) (w),
      (A.map (Prod.mkHom (𝟙 _) v.op : (((1:ℕ), op _) : SegalGamma × _) ⟶ ((1:ℕ), op L))).app
      (op ⦋0⦌) w
      = (((PBordFrGamma (d+1) (d+1)).obj (1 : ℕ)).map v.op).app _ w := fun v w => by
    simp [A, Functor.uncurry, framedBlockMod]
    rfl
  have hz : LoopTheoriesSanity.framedEnd d = (A.map g1).app _ (halfIntervalEnd d).object := by
    simp [LoopTheoriesSanity.framedEnd, A, g1, z, Functor.uncurry, framedBlockMod]
    rfl
  show (A.obj ((1 : ℕ), op L)).map (⦋0⦌.const ⦋0⦌ 0).op
    ((A.map g3).app _ ((A.map g2).app _ (LoopTheoriesSanity.framedEnd d))) = _
  rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op
    (Subsingleton.elim _ _), Functor.map_id_apply]
  rw [hz]
  refine ((congrArg (fun w => (A.map g3).app (op ⦋0⦌) w)
      (hA g1 g2 (halfIntervalEnd d).object)).trans
    (hA (g1 ≫ g2) g3 (halfIntervalEnd d).object)).trans ?_
  rw [Category.assoc, hg]
  exact hm u _

/-- **`η_x : 1 → Z₀(E_x)`.** At a smoothed frame the arrow of a pair over the smoothed frames ends
in the component of the value of its functor at the object `E` there. -/
theorem mk_arrow_target_end (q : X.pairsSmooth C _⦋0⦌) (s : X.smoothFrames _⦋0⦌)
    (η : (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X _⦋0⦌)
    (hη : ((hoPullback.snd _ _).app (op ⦋0⦌) q).1.app (op ⦋0⦌) (𝟙 _) s = η) :
    SSet.π₀.mk ((coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k)))
        (G := Functor.uncurry.obj C) ((1 : ℕ), op (morphismIndex n k))
        (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩)).app (op ⦋0⦌)
        ((loopTarget ⟨k, by have := X.length_le; omega⟩ C).app (op ⦋0⦌)
          ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η))) =
      SSet.π₀.mk ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex n k)) ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app
            (op ⦋0⦌) (X.suspendedEnd, s))).app (op ⦋0⦌)
          ((X.pairsSmoothFst C).app (op ⦋0⦌) q)) := by
  have h := X.mk_arrow_target C q s ((1 : ℕ), op (morphismIndex n k))
      (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩) η hη
  rw [X.cubeProductCell_top] at h
  exact h

/-- The same for a pair over the frames, read at the frame under a smoothed one: the functor is
that of the pair and the arrow the one at the frame. -/
theorem mk_pairs_arrow_target (p : X.pairs C _⦋0⦌) (s : X.smoothFrames _⦋0⦌)
    (η : (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X _⦋0⦌)
    (hη : ((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
      (X.forgetSmoothing.app (op ⦋0⦌) s) = η) :
    SSet.π₀.mk ((coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k)))
        (G := Functor.uncurry.obj C) ((1 : ℕ), op (morphismIndex n k))
        (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩)).app (op ⦋0⦌)
        ((loopTarget ⟨k, by have := X.length_le; omega⟩ C).app (op ⦋0⦌)
          ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌) η))) =
      SSet.π₀.mk ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex n k)) ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app
            (op ⦋0⦌) (X.suspendedEnd, s))).app (op ⦋0⦌)
          ((hoPullback.fst _ _).app (op ⦋0⦌) p)) := by
  have h := X.mk_arrow_target_end C ((X.forgetPairs C).app (op ⦋0⦌) p) s η
    ((X.forgetPairs_snd_apply C p s).trans hη)
  have hZ : (X.pairsSmoothFst C).app (op ⦋0⦌) ((X.forgetPairs C).app (op ⦋0⦌) p) =
      (hoPullback.fst _ _ : X.pairs C ⟶ _).app (op ⦋0⦌) p :=
    congrArg (fun f => f.app (op ⦋0⦌) p) (X.forgetPairs_fst C)
  rw [hZ] at h
  exact h

/-- The arrow of a functor `Z` at a smoothed frame ends exactly at the value of its restriction
at the object `E` there. -/
theorem coneValues_target (Z : (symmMonoidalFun X.bord C).core _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    (coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k)))
        (G := Functor.uncurry.obj C) ((1 : ℕ), op (morphismIndex n k))
        (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩)).app (op ⦋0⦌)
        ((loopTarget ⟨k, by have := X.length_le; omega⟩ C).app (op ⦋0⦌)
          ((evalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
            (((X.coneValues C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) s))) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex n k)) ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app
            (op ⦋0⦌) (X.suspendedEnd, s))).app (op ⦋0⦌)
          (((symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n))).app (op ⦋0⦌) Z) := by
  refine (X.evalAt_loopTarget_evalLoopHalfInterval C _ _ _).trans ?_
  rw [X.cubeProductCell_top]
  refine Eq.trans ?_ (X.evalAt_linkValues C _ s _ X.suspendedEnd)
  exact congrArg (fun t => (coherentNat.evalAt _ X.suspendedEnd).app (op ⦋0⦌)
    (t.1.app (op ⦋0⦌) (𝟙 _) s))
    (congrArg (fun f => f.app (op ⦋0⦌) Z) (X.coneValues_restriction C)).symm

/-- Equivariant maps followed by a composite are their composites with the first map, followed by
the second. -/
theorem equivariantHom_ι_map_comp {G P Y Y' : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G Y]
    [ModObj G Y'] {W : SSet.{0}} (f : Y ⟶ Y') [IsModHom G f] (g : Y' ⟶ W) (t : Y ⟶ W)
    (h : t = f ≫ g) :
    (equivariantHom G P Y).ι ≫ (ihom P).map t =
      CobordismLow.equivariantPostcomp P f ≫ (equivariantHom G P Y').ι ≫ (ihom P).map g := by
  subst h
  rw [Functor.map_comp]
  rfl

/-- **The arrows `η_x` as a family.** In every degree the family over the smoothed frames of the
arrows of a functor at the half-interval has as its family of targets the values of the restricted
functor at the objects `E` there. -/
theorem coneValues_arrows_target :
    X.coneValues C ≫ (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames _).ι ≫
        (ihom X.smoothFrames).map (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
          loopTarget ⟨k, by have := X.length_le; omega⟩ C) =
      (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫ X.linkValues C ≫
        (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames _).ι ≫
          (ihom X.smoothFrames).map (coherentNat.precomp (cubeProductCell
            (orthogonalSing (n - (k + 1))) k X.length_eq
              (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
                (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C)) := by
  rw [show (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
        (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).ι ≫
      (ihom X.smoothFrames).map (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
        loopTarget ⟨k, by have := X.length_le; omega⟩ C) = _ from
    equivariantHom_ι_map_comp (G := orthogonalSing (n - (k + 1))) (P := X.smoothFrames)
      (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C)
      (coherentNat.precomp (cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
          (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C))
      (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
        loopTarget ⟨k, by have := X.length_le; omega⟩ C)
      (LoopTheoriesSanity.evalLoopHalfInterval_comp_loopTarget k (n - (k + 1)) X.length_eq C)]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (X.coneValues_restriction C).symm).trans
    (Category.assoc _ _ _))

/-- **The source's datum (2) of a pair.** The arrows at the half-interval of a pair over the
smoothed frames form a family whose targets are joined, by one homotopy of families natural in
the pair, to the values of its functor on the shorter datum at the objects `E`. -/
theorem exists_homotopy_arrows_target :
    ∃ H : X.pairsSmooth C ⟶
        pathSpace ((ihom X.smoothFrames).obj (loopObjects ⟨k, by have := X.length_le; omega⟩ C)),
      H ≫ pathSpace.ev _ 0 = X.pairsSmoothFst C ≫ X.linkValues C ≫
        (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames _).ι ≫
          (ihom X.smoothFrames).map (coherentNat.precomp (cubeProductCell
            (orthogonalSing (n - (k + 1))) k X.length_eq
              (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
                (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C)) ∧
      H ≫ pathSpace.ev _ 1 = (hoPullback.snd _ _ : X.pairsSmooth C ⟶ _) ≫
        (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames _).ι ≫
          (ihom X.smoothFrames).map (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
            loopTarget ⟨k, by have := X.length_le; omega⟩ C) := by
  rw [show (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames
        (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).ι ≫
      (ihom X.smoothFrames).map (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
        loopTarget ⟨k, by have := X.length_le; omega⟩ C) = _ from
    equivariantHom_ι_map_comp (G := orthogonalSing (n - (k + 1))) (P := X.smoothFrames)
      (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C)
      (coherentNat.precomp (cubeProductCell (orthogonalSing (n - (k + 1))) k X.length_eq
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
          (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C))
      (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
        loopTarget ⟨k, by have := X.length_le; omega⟩ C)
      (LoopTheoriesSanity.evalLoopHalfInterval_comp_loopTarget k (n - (k + 1)) X.length_eq C)]
  refine ⟨X.pairsSmoothPath C ≫ (ihom Δ[1]).map
    ((equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames _).ι ≫
      (ihom X.smoothFrames).map (coherentNat.precomp (cubeProductCell
        (orthogonalSing (n - (k + 1))) k X.length_eq
          (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
            (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C))), ?_, ?_⟩
  · rw [Category.assoc, pathSpace.map_ev, ← Category.assoc]
    exact (congrArg (· ≫ _) (hoPullback.condition₀ _ _).symm).trans (Category.assoc _ _ _)
  · rw [Category.assoc, pathSpace.map_ev, ← Category.assoc]
    exact (congrArg (· ≫ _) (hoPullback.condition₁ _ _).symm).trans (Category.assoc _ _ _)

/-- The same over the frames: the arrows of a pair form a family over `X̃`, and read at the frames
under the smoothed ones their targets are joined to the values of its functor at the objects. -/
theorem exists_homotopy_pairs_arrows_target :
    ∃ H : X.pairs C ⟶
        pathSpace ((ihom X.smoothFrames).obj (loopObjects ⟨k, by have := X.length_le; omega⟩ C)),
      H ≫ pathSpace.ev _ 0 = hoPullback.fst _ _ ≫ X.linkValues C ≫
        (equivariantHom (orthogonalSing (n - (k + 1))) X.smoothFrames _).ι ≫
          (ihom X.smoothFrames).map (coherentNat.precomp (cubeProductCell
            (orthogonalSing (n - (k + 1))) k X.length_eq
              (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))
                (LoopTheoriesSanity.framedEnd (n - (k + 1)))) (Functor.uncurry.obj C)) ∧
      H ≫ pathSpace.ev _ 1 = (hoPullback.snd _ _ : X.pairs C ⟶ _) ≫
        (equivariantHom (orthogonalSing (n - (k + 1))) X.singularFrames _).ι ≫
          (ihom X.singularFrames).map (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫
            loopTarget ⟨k, by have := X.length_le; omega⟩ C) ≫
              ihomPrecomp X.forgetSmoothing _ := by
  obtain ⟨H, h0, h1⟩ := X.exists_homotopy_arrows_target C
  have hs : X.forgetPairs C ≫ (hoPullback.snd _ _ : X.pairsSmooth C ⟶ _) =
      (hoPullback.snd _ _ : X.pairs C ⟶ _) ≫ X.forgetBoundary C := hoPullback.map_snd ..
  refine ⟨X.forgetPairs C ≫ H, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (X.forgetPairs C ≫ ·) h0).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (X.forgetPairs_fst C))))
  · refine (Category.assoc _ _ _).trans ((congrArg (X.forgetPairs C ≫ ·) h1).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)).trans ?_
    rfl

/-- **The regime of the pairs.** For a symmetric monoidal complete target the pairs over the frames
and over the smoothed frames are Kan complexes, and evaluation onto the latter is a weak
equivalence exactly when restriction and the values at the cones make a homotopy pullback square
over the values at the links. -/
theorem pairs_complete (hC : IsSymmetricMonoidalComplete C) :
    SSet.KanComplex (X.pairs C) ∧ SSet.KanComplex (X.pairsSmooth C) ∧
      (IsWeakEquivalence (X.evalPairs C) ↔
        IsHomotopyPullback ((symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)))
          (X.coneValues C) (X.linkValues C)
          (CobordismLow.equivariantPostcomp X.smoothFrames
            (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C))) := by
  have : SSet.KanComplex (framedLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have : SSet.KanComplex (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have : SSet.KanComplex ((symmMonoidalFun X.below.bord C).obj (op (zeroIndex n))) :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have : SSet.KanComplex (symmMonoidalFun X.below.bord C).core :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have := X.kanComplex_equivariantHom_smoothFrames
    (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X
  have := X.kanComplex_equivariantHom_smoothFrames
    (framedLoopTheories k (n - (k + 1)) X.length_eq C).X
  have := X.kanComplex_equivariantHom_singularFrames
    (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X
  exact ⟨kanComplex_hoPullback _ _, kanComplex_hoPullback _ _,
    (isHomotopyPullback_iff (X.evalPairs_condition C)).symm⟩

end EndValues

/-- **Example 4.3.23.** On a surface, at the standard frame of a domain wall, the values of the
restricted identity at the end of the half-interval are the two points of the link: one of each
side, at each of which the vector along the frame has the first coordinate of the framing `1`. -/
theorem linkValues_wallDatum (side : Bool) :
    let X := (wallDatum 1).toStructured
    let Z : (symmMonoidalFun X.below.bord X.bord).core _⦋0⦌ :=
      ((symmMonoidalFun.precomp X.inclusion X.bord).app (op (zeroIndex (1 + 1)))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
    let u : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex (1 + 1) 0)) _⦋0⦌ :=
      (coherentNat.evalAt (D := SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
        ((1 : ℕ), op (morphismIndex (1 + 1) 0)) (ProductSanity.endElement X)).app (op ⦋0⦌)
        (((X.linkValues X.bord).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
          ⟨(ContinuousMap.const _ ((wallDatum 1).labelFrame PUnit.unit),
            (wallDatum 1).linkSmoothing PUnit.unit),
            (wallDatum 1).isSmoothing_linkSmoothing PUnit.unit⟩)
    ∃ z ∈ u.1.2.1 0 (0 : Fin 1), z.2.proj.ofTopology = side ∧ z.1.2.2 1 = 1 ∧
      (show EuclideanSpace ℝ (Fin 2) from z.2.snd) 0 = 1 := by
  intro X Z u
  have hu : u = ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex (1 + 1) 0))).app (op ⦋0⦌)
      ((X.product.1.app ((1 : ℕ), op (morphismIndex (1 + 1) 0))).app (op ⦋0⦌)
        (ProductSanity.endElement X, (wallDatum 1).linkFrame PUnit.unit)) :=
    (X.evalAt_linkValues X.bord Z _ _ _).trans (X.evalAt_inclusion_id _ _)
  obtain ⟨⟨t, q⟩, ht, -⟩ := exists_linkTime (1 + 1) 0
  obtain rfl : q = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  let v : Fin (1 + 1) → ℝ := ![0, 1]
  let β : Fin 2 := if side then 0 else 1
  have hs : wallPointSide β = side := by cases side <;> rfl
  let z₀ : StratumGraph (1 + 1) 0 Bool 0 :=
    (((shiftInf ((β : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, v)),
      ⟨WithTopology.toTopology ⊥ (wallPointSide β), wallFrame 1 (wallPointSide β) v⟩)
  have hz₀ : z₀ ∈ (wallDatum 1).link (Fin.last 0) PUnit.unit 0 :=
    Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩
  rw [hu]
  refine ⟨GraphInf.shift 1 (linkGraph 0 0 z₀), ⟨_,
      (ProductSanity.product_endElement X _ 0).symm.subset
    (((wallDatum 1).smoothedCylinder_linkSmoothing PUnit.unit 0).symm.subset ⟨z₀, hz₀, rfl⟩),
      rfl⟩, hs, rfl, ?_⟩
  show (CobordismProgram.halfIntervalFrame 1).repr.symm (WithLp.toLp 2 fun d =>
    (if wallPointSide β = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ) (v d))
      (0 : Fin (1 + 1)) = 1
  simp [CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex, finRotate_apply,
    EuclideanSpace.basisFun, Equiv.piCongrLeft'_apply, v]

/-- Over the middle times the vertex of the cone has every vertical vector, with value the vector
of the same coordinates in the frame. -/
theorem exists_mem_cone_vertical {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    (s : X.smoothFrames _⦋0⦌) (v : Fin (n - (k + 1)) → ℝ) :
    ∃ z ∈ (X.cone s).1.2.1 (Fin.last (k + 1)) (0 : Fin 1),
      (∀ q : Fin (n - (k + 1)), z.1.2.2 ⟨k + 1 + q, by omega⟩ = v q) ∧
        z.2 = (⟨(s.1.1 (ExtSimplex.vertex 0)).proj, (s.1.1 (ExtSimplex.vertex 0)).basis.repr.symm
          (WithLp.toLp 2 v)⟩ : X.topBundle.Total) := by
  let d := n - (k + 1)
  let zS : (halfIntervalEnd d).datum.toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (Fin.cons 0 v : Fin (d + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ (halfIntervalEnd d).singularLabel,
        vertexFrame (halfIntervalEnd d).datum.length_le (Fin.cons 0 v)⟩)
  have hS : zS ∈ (((halfIntervalSuspensionCell k d X.length_eq).app
      ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (ULift.up ⟨(𝟙 _, 1), fun h =>
        absurd h (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)⟩)).1.2.1.2
          (Fin.last 1) (0 : Fin 1) := by
    rw [halfIntervalSuspensionCell_graphs X.length_eq
      (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)]
    refine ((halfIntervalEnd d).datum.coneGraphs_last
      (halfIntervalEnd d).singularLabel (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun q hq => ?_, rfl⟩
    · rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
      norm_num [zS]
    · rw [show q = 0 from Fin.ext (Nat.lt_one_iff.1 hq)]
      rfl
  refine ⟨(productVector (wallSlotEmb k) zS.1 0, _),
    (X.productBdryStrata_last _ _ _ _ (0 : Fin 1)).symm.subset ⟨zS, hS, rfl, rfl⟩,
    fun q => ?_, ?_⟩
  · simp [productVector, lastTimes, zS, show ¬ (k + 1 + (q : ℕ) < k) by omega,
      show k + 1 + (q : ℕ) - k = q + 1 by omega, ← Fin.succ_mk]
  · refine congrArg (fun w : EuclideanSpace ℝ (Fin d) => (⟨(s.1.1 (ExtSimplex.vertex 0)).proj,
      (s.1.1 (ExtSimplex.vertex 0)).basis.repr.symm w⟩ : X.topBundle.Total))
        (congrArg (WithLp.toLp 2) (funext fun q => ?_))
    exact (congrArg (Fin.cons (α := fun _ => ℝ) 0 v) (Fin.ext (Nat.add_comm 1 q.val))).trans
      (Fin.cons_succ _ _ q)

/-- **The choice is harmless, for every datum.** Once forgetting the smoothings is a weak
equivalence of the smoothed frames, a Kan complex, onto the frames, so is forgetting on families
into every target and, for a complete one, on pairs: the pairs over smoothed frames are then those
over the frames up to weak equivalence. -/
theorem isWeakEquivalence_forget_of_forgetSmoothing {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) [SSet.KanComplex X.smoothFrames]
    (hX : IsWeakEquivalence X.forgetSmoothing) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (X.forgetBoundary C) ∧ IsWeakEquivalence (X.forgetFramed C) ∧
      (IsSymmetricMonoidalComplete C → IsWeakEquivalence (X.forgetPairs C)) := by
  have := X.isModHom_forgetSmoothing
  have : SSet.KanComplex X.singularFrames := extSing.kanComplex _
  have hfree := CobordismLow.smulApp_frames_injective (n := n - (k + 1))
    (E := (X.bundle (Fin.last (k + 1))).Fiber)
  have hb : IsWeakEquivalence (X.forgetBoundary C) :=
    Structured.isWeakEquivalence_precomp_of_free X.forgetSmoothing hfree hX _
  refine ⟨hb, Structured.isWeakEquivalence_precomp_of_free X.forgetSmoothing hfree hX _,
    fun hC => ?_⟩
  have : SSet.KanComplex (framedLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have : SSet.KanComplex (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have : SSet.KanComplex (symmMonoidalFun X.below.bord C).core :=
    kanComplex_coherentNat_of_isSymmetricMonoidalComplete hC _
  have := X.kanComplex_equivariantHom_smoothFrames
    (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X
  have := X.kanComplex_equivariantHom_smoothFrames
    (framedLoopTheories k (n - (k + 1)) X.length_eq C).X
  have := X.kanComplex_equivariantHom_singularFrames
    (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X
  exact isWeakEquivalence_hoPullback_map (isWeakEquivalence_id _) hb _ _

/-- **The choice is harmless in length one.** With isolated singular points, a wall or any other
finite covering as links, forgetting the smoothings is a weak equivalence on the families into
every target and, for a complete one, on the pairs. -/
theorem isWeakEquivalence_forget_length_one (X : StructuredSingularityDatum n 1)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (X.forgetBoundary C) ∧ IsWeakEquivalence (X.forgetFramed C) ∧
      (IsSymmetricMonoidalComplete C → IsWeakEquivalence (X.forgetPairs C)) :=
  have := X.kanComplex_smoothFrames_lengthOne
  X.isWeakEquivalence_forget_of_forgetSmoothing X.isWeakEquivalence_forgetSmoothing_lengthOne C

/-- **The map of the source in length one.** For a complete target evaluation lifts to the pairs
over the frames themselves, without smoothings, by a map unique up to homotopy. -/
theorem existsUnique_evalPairs_length_one (X : StructuredSingularityDatum n 1)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C) :
    ∃! e : HomotopyClass (symmMonoidalFun X.bord C).core (X.pairs C),
      HomotopyClass.postcomp _ (X.forgetPairs C) e = HomotopyClass.mk (X.evalPairs C) := by
  obtain ⟨_, _, -⟩ := X.pairs_complete C hC
  obtain ⟨g, h₁, h₂⟩ := ((X.isWeakEquivalence_forget_length_one C).2.2 hC).exists_homotopyInverse
  refine ⟨HomotopyClass.mk (X.evalPairs C ≫ g), ?_, fun e he => ?_⟩
  · have h := HomotopyClass.mk_comp_congr_right (X.evalPairs C) h₂
    rwa [Category.comp_id, ← Category.assoc] at h
  · obtain ⟨u, rfl⟩ := HomotopyClass.mk_surjective e
    have h := HomotopyClass.mk_comp_congr_right u h₁
    rw [Category.comp_id, ← Category.assoc] at h
    exact h.symm.trans (HomotopyClass.mk_comp_congr_left he g)

open SimpleData in
/-- **The map of the source over empty links.** There forgetting is an isomorphism of pairs, so
every functor gives exactly one pair over the frames. -/
theorem existsUnique_forgetPairs_emptyDatum (d : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
    (Z : (symmMonoidalFun (emptyDatum d).bord C).core _⦋0⦌) :
    IsIso ((emptyDatum d).forgetPairs C) ∧
      ∃! p, ((emptyDatum d).forgetPairs C).app (op ⦋0⦌) p =
        ((emptyDatum d).evalPairs C).app (op ⦋0⦌) Z := by
  have := (emptyDatum d).isModHom_forgetSmoothing
  have := isIso_forgetSmoothing_emptyDatum d
  have : IsIso ((emptyDatum d).forgetBoundary C) :=
    equivariantHom.isIso_precomp_equivariantVertex _
  have h : IsIso ((emptyDatum d).forgetPairs C) := hoPullback.isIso_map _ _ _ _ _
  exact ⟨h, ((isIso_iff_bijective _).1 inferInstance).existsUnique _⟩

open SimpleData in
/-- On the surface with an isolated point the pair over the frames of the identity has at the
standard frame an arrow with singular point whose upward vector has as value the vector of the
frame, not its reverse. -/
theorem exists_pairs_forgetPairs_emptyDatum :
    let X := emptyDatum 1
    ∃ p : X.pairs X.bord _⦋0⦌,
      (X.forgetPairs X.bord).app (op ⦋0⦌) p =
        (X.evalPairs X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord)) ∧
      let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex (1 + 1) 1)) _⦋0⦌ :=
        (coherentNat.evalAt
          (F := pointedCellDiagram.{0}
            (UnitPart.outOfUnit (0 : Fin (1 + 1)) (morphismIndex (1 + 1) 1)))
          (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex (1 + 1) 1))
          (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin (1 + 1)))⟩)).app
            (op ⦋0⦌)
          ((evalLoopHalfInterval 0 (1 + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌)
            (((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
              (ContinuousMap.const _
                (OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ)))))
      ∃ z ∈ v.1.2.1 (Fin.last 1) (0 : Fin 1), z.1.2.2 1 = 1 ∧
        (show EuclideanSpace ℝ (Fin 1) from z.2.snd) 0 = 1 := by
  intro X
  obtain ⟨p, hp, -⟩ :=
    (existsUnique_forgetPairs_emptyDatum 1 X.bord (symmMonoidalFun.ofNatTrans (𝟙 X.bord))).2
  refine ⟨p, hp, ?_⟩
  let β : C(ExtSimplex 0, X.TopFrame) := ContinuousMap.const _
    (OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ))
  let s : X.smoothFrames _⦋0⦌ := ⟨(β, fun _ => ∅), (isSmoothing_emptyDatum_iff 1 _ _ _).2 rfl⟩
  have h := X.forgetPairs_snd_apply X.bord p s
  rw [hp] at h
  intro v
  have hv : v = X.cone s :=
    (congrArg (fun t => (coherentNat.evalAt _ _).app (op ⦋0⦌)
      ((evalLoopHalfInterval 0 (1 + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌) t)) h.symm).trans
        ((X.evalAt_evalLoopHalfInterval_evalPairs X.bord _ s).trans
          (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _))
  rw [hv]
  obtain ⟨z, hz, hz1, hz2⟩ := X.exists_mem_cone_vertical s fun _ => 1
  exact ⟨z, hz, hz1 (0 : Fin 1), by rw [hz2]; simp [s, β]; rfl⟩

open SimpleData in
/-- **Example 4.3.10.** With a point as link the path of every pair over the frames whose functor
is the restricted identity ends at a family with a point at the frame: the functor and the family
of a pair are compared by their values, not merely as families. -/
theorem pairs_pointDatum_path_end (p : pointDatum.pairs pointDatum.bord _⦋0⦌)
    (hp : (pointDatum.pairsSmoothFst pointDatum.bord).app (op ⦋0⦌)
        ((pointDatum.forgetPairs pointDatum.bord).app (op ⦋0⦌) p) =
      ((symmMonoidalFun.precomp pointDatum.inclusion pointDatum.bord).app (op (zeroIndex 1))).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 pointDatum.bord))) :
    ((coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
      ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
      (((pathSpace.ev _ 1).app (op ⦋0⦌)
        ((pointDatum.pairsSmoothPath pointDatum.bord).app (op ⦋0⦌)
          ((pointDatum.forgetPairs pointDatum.bord).app (op ⦋0⦌) p))).1.app
            (op ⦋0⦌) (𝟙 _) restFrame) :
        (pointDatum.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 0)) _⦋0⦌).1.2.1
          0 (0 : Fin 1) |>.Nonempty :=
  pairsSmooth_pointDatum_path_end _ hp

end StructuredSingularityDatum

section Forget

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

open CobordismLow (equivariantVertex) in
/-- Reading at smoothed frames, then at an equivariant choice of smoothings, gives a family over
the frames back, of theories with free boundary and of framed ones. -/
theorem StructuredSingularityDatum.forget_section (X : StructuredSingularityDatum n (k + 1))
    (f : X.singularFrames ⟶ X.smoothFrames) [IsModHom (orthogonalSing (n - (k + 1))) f]
    (hf : f ≫ X.forgetSmoothing = 𝟙 _) :
    X.forgetBoundary C ≫ equivariantHom.precomp (equivariantVertex f) = 𝟙 _ ∧
      X.forgetFramed C ≫ equivariantHom.precomp (equivariantVertex f) = 𝟙 _ := by
  constructor <;>
  · ext m y
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (y.1.app c b) (ConcreteCategory.congr_hom (NatTrans.congr_app hf c) p)

/-- **Forgetting loses nothing.** For every framed datum forgetting is split mono on families and
mono on pairs, so a pair over smoothed frames comes from at most one pair over frames. -/
theorem SingularityDatum.forget_mono :
    IsSplitMono (X.toStructured.forgetBoundary C) ∧ IsSplitMono (X.toStructured.forgetFramed C) ∧
      Mono (X.toStructured.forgetPairs C) := by
  obtain ⟨f, hf, _⟩ := X.exists_section_forgetSmoothing
  have := X.toStructured.isModHom_forgetSmoothing
  have hb : IsSplitMono (X.toStructured.forgetBoundary C) :=
    equivariantHom.isSplitMono_precomp_equivariantVertex _ f hf
  exact ⟨hb, equivariantHom.isSplitMono_precomp_equivariantVertex _ f hf,
    hoPullback.mono_map _ _ _ _ _⟩

end Forget

/-- The graphs of the two points of the link of a wall, moved as the cone moves them. -/
noncomputable def wallSideGraphs (d : ℕ) : ∀ (j : Fin 1),
    Fin 2 → Set ((wallDatum d).below.toShape.Graph j 0) := fun j β => match j with
  | ⟨0, _⟩ => linkGraph 0 0 '' wallPoints d β

/-- The two points of the link of a wall, moved as the cone moves them, as a pair of objects of the
shorter datum: at `0` the positive side, at `1` the negative one. -/
noncomputable def wallSides (d : ℕ) :
    (((wallDatum d).toStructured.below.bord.obj (2 : ℕ)).obj (op (morphismIndex (d + 1) 0))) _⦋0⦌ :=
  (wallDatum d).below.toStructuredTuple ⟨(linkIntervals (d + 1) 0, wallSideGraphs d), by
    let G : ∀ (j : Fin 1), Fin 2 → Set ((wallDatum d).below.toShape.Graph j 0) := fun j =>
      match j with
      | ⟨0, _⟩ => wallPoints d
    have h := ((SingularityShape.isTuple_zero_iff (wallDatum d).below.toShape _ G).2
      (isStratum_wallPoints d)).move
    refine cast (congrArg (fun H => (wallDatum d).below.toShape.IsTuple _ H) ?_) h
    funext j β
    match j with
    | ⟨0, _⟩ => rfl⟩

/-- The fold of two. -/
abbrev wallFold : SegalGamma.ofNat 2 ⟶ SegalGamma.ofNat 1 := SegalGamma.ofFun fun _ => 1

/-- Each of the pair is a point of its side. -/
theorem wallSides_proj (d : ℕ) (β : Fin 2) {z} (hz : z ∈ (wallSides d).1.2.1 0 β) :
    z.2.proj.ofTopology = wallPointSide β := by
  obtain ⟨z₀, hz₀, rfl⟩ : z ∈ linkGraph 0 0 '' wallPoints d β := hz
  exact congrArg (fun t => t.proj.ofTopology) (mem_wallPoints.1 hz₀).2.2.2

/-- The end of the half-interval is its cell: the moved body coordinates are zero. -/
theorem halfIntervalEnd_object (d : ℕ) :
    (halfIntervalEnd d).object.1.2 = (halfIntervalEnd d).cell.1.2 := by
  funext β
  have hb : bodyEmb (0 : Fin (d + 1)).val 0 = 0 := Function.extend_zero _
  have key : ∀ z ∈ (halfIntervalEnd d).cell.1.2 β, moveBody (0 : Fin (d + 1)).val z = z := by
    intro z hz
    obtain ⟨h1, -, h3, -⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · exact (congrArg _ h1).trans (hb.trans h1.symm)
    · exact (congrArg _ h3).trans (hb.trans h3.symm)
  exact Set.ext fun z => ⟨fun ⟨y, hy, e⟩ => (e.symm.trans (key y hy)) ▸ hy,
    fun hz => ⟨z, hz, key z hz⟩⟩

namespace StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The graphs of the suspended end are those of the end of the half-interval. -/
theorem suspendedEnd_graphs :
    X.suspendedEnd.1.2.1.2 = (halfIntervalEnd (n - (k + 1))).cell.1.2 := by
  rw [← halfIntervalEnd_object]
  funext β
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hb : z.1.1.2 ∈ boxFamily (linkIntervals (n - (k + 1) + 1) 0) := by
    rw [halfIntervalEnd_object] at h
    exact ((StrSimplex.mem_graphInf_box _ _ _ z).1 h).2.1
  intro i
  have h' := hb i
  obtain ⟨h1, h2⟩ := h'
  refine ⟨h1, lt_of_lt_of_eq h2 ?_⟩
  refine congrArg (fun t => (linkIntervals (n - (k + 1) + 1) 0 i).b t z.1.1.2.2) (Fin.ext ?_)
  show (morphismIndex (n - (k + 1) + 1) 0 i).len = 0
  rw [morphismIndex_of_le (Nat.zero_le _), SimplexCategory.len_mk]

end StructuredSingularityDatum

/-- **`Z₀(E) = Z₀(C) ⊗ Z₀(D)`.** The value at the link of a wall times the end of the half-interval
is the union of the pair of the two sides. -/
theorem wallSides_fold (d : ℕ) :
    let X := (wallDatum d).toStructured
    ((X.below.bord.map wallFold).app (op (morphismIndex (d + 1) 0))).app (op ⦋0⦌) (wallSides d) =
      (X.product.1.app ((1 : ℕ), op (morphismIndex (d + 1) 0))).app (op ⦋0⦌) (X.suspendedEnd,
        ⟨(ContinuousMap.const _ ((wallDatum d).labelFrame PUnit.unit),
          (wallDatum d).linkSmoothing PUnit.unit),
          (wallDatum d).isSmoothing_linkSmoothing PUnit.unit⟩) := by
  intro X
  refine StructuredShape.Tuple.ext ?_ (fun j b => ?_) (fun i => i.elim0)
  · funext i
    show linkIntervals (d + 1) 0 i = productIntervals X.length_eq (𝟙 _) X.suspendedEnd.1.2.1.1 i
    unfold productIntervals
    split
    · exact absurd ‹_› (Nat.not_lt_zero _)
    have key : ∀ (i j : Fin (d + 1)), (i : ℕ) = j →
        ∀ (x : Fin ((morphismIndex (d + 1) 0 i).len + 1))
            (y : Fin ((morphismIndex (d + 1) 0 j).len + 1)),
          (linkIntervals (d + 1) 0 i).a x = (linkIntervals (d + 1) 0 j).a y ∧
            (linkIntervals (d + 1) 0 i).b x = (linkIntervals (d + 1) 0 j).b y := by
      intro i j h x y
      obtain rfl : i = j := Fin.ext h
      have : Subsingleton (Fin ((morphismIndex (d + 1) 0 i).len + 1)) := by
        rw [morphismIndex_of_le (Nat.zero_le _), SimplexCategory.len_mk]
        exact inferInstanceAs (Subsingleton (Fin 1))
      rw [Subsingleton.elim x y]
      exact ⟨rfl, rfl⟩
    refine IntSimplex.ext (funext fun x => (key i ⟨(i : ℕ) - 0, _⟩ rfl _ _).1)
      (funext fun x => (key i ⟨(i : ℕ) - 0, _⟩ rfl _ _).2)
  · obtain rfl : j = 0 := Fin.eq_zero j
    obtain rfl : b = (0 : Fin 1) := Fin.eq_zero b
    refine Eq.trans ?_
      (Eq.trans ((wallDatum d).smoothedCylinder_linkSmoothing PUnit.unit 0).symm ?_)
    · show (⋃ β : Fin 2, ⋃ (_ : _), linkGraph 0 0 '' wallPoints d β) =
        linkGraph 0 0 '' ⋃ β : Fin 2, wallPoints d β
      rw [Set.image_iUnion]
      refine Set.iUnion_congr fun β => ?_
      exact Set.ext fun z => ⟨fun h => (Set.mem_iUnion.1 h).2, fun h => Set.mem_iUnion.2 ⟨rfl, h⟩⟩
    · refine ((ProductSanity.productStrata_point X _ _ 0).symm.trans ?_)
      show X.productStratum _ _ _ _ _ 0 = X.productStratum _ _ _ _
          (X.suspendedEnd.1.2.1.2 (0 : Fin 1)) 0
      rw [X.suspendedEnd_graphs]
      rfl

namespace StructuredSingularityDatum

/-- A coherent map from the pointed cell of the arrows out of the unit to a monoid has the value
`0` at the target: an arrow of a discrete target ends where it starts. -/
theorem loopTarget_monoidGamma {M : Type} [AddCommMonoid M] {n : ℕ}
    (θ : (loopUnitArrows (0 : Fin (n + 1)) (monoidGamma (n + 1) M)) _⦋0⦌) :
    (show Fin 1 → M from (coherentNat.evalAt
        (F := pointedCellDiagram.{0} (UnitPart.looped 0 (morphismIndex (n + 1) 0)))
        (G := Functor.uncurry.obj (monoidGamma (n + 1) M)) ((1 : ℕ), op (morphismIndex (n + 1) 0))
        (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩)).app (op ⦋0⦌)
        ((loopTarget (0 : Fin (n + 1)) (monoidGamma (n + 1) M)).app (op ⦋0⦌) θ)) 0 = 0 := by
  let F := pointedCellDiagram.{0} (UnitPart.outOfUnit (0 : Fin (n + 1)) (morphismIndex (n + 1) 1))
  let G := Functor.uncurry.obj (monoidGamma (n + 1) M)
  let D₀ : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (morphismIndex (n + 1) 0))
  let D₁ : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (morphismIndex (n + 1) 1))
  let v : morphismIndex (n + 1) 0 ⟶ morphismIndex (n + 1) 1 := targetHom (0 : Fin (n + 1))
  let σ : morphismIndex (n + 1) 0 ⟶ morphismIndex (n + 1) 1 := fun _ => SimplexCategory.const _ _ 0
  have hσ : (UnitPart.outOfUnit (0 : Fin (n + 1)) (morphismIndex (n + 1) 1)).Mem σ :=
    Or.inr fun _ => rfl
  let e₁ : F.obj D₁ _⦋0⦌ := ULift.up ⟨(𝟙 _, 1), fun h => absurd h
      (not_mem_outOfUnit_id (0 : Fin (n + 1)))⟩
  let z₀ : F.obj D₀ _⦋0⦌ := ULift.up ⟨(σ, 0), fun _ => rfl⟩
  let val : ∀ d, F.obj d _⦋0⦌ → G.obj d _⦋0⦌ := fun d x => (coherentNat.evalAt d x).app (op ⦋0⦌) θ
  have nat : ∀ {d d'} (g : d ⟶ d') (x : F.obj d _⦋0⦌),
      val d' ((F.map g).app _ x) = (G.map g).app _ (val d x) := fun g x =>
    congrArg (fun φ => φ.app (op ⦋0⦌) θ)
      (coherentNat.evalAt_map (F := F) (G := G) g (hasConstantPaths_discrete _) x)
  have hconst : ∀ (u : morphismIndex (n + 1) 0 ⟶ morphismIndex (n + 1) 1) (z : G.obj D₁ _⦋0⦌),
      (G.map (Prod.mkHom (𝟙 _) u.op : D₁ ⟶ D₀)).app (op ⦋0⦌) z = z := fun u z => by
    simp [G, D₁, Functor.uncurry, monoidGamma]
    rfl
  have hσ' : (F.map (Prod.mkHom (𝟙 _) σ.op : D₁ ⟶ D₀)).app (op ⦋0⦌) e₁ = z₀ :=
    ULift.ext _ _ (Subtype.ext (Prod.ext (Category.comp_id _) (if_pos (by
      rw [show (Prod.mkHom (𝟙 _) σ.op : D₁ ⟶ D₀).2.unop ≫ e₁.down.1.1 = σ from Category.comp_id _]
      exact hσ))))
  have hz₀ : (F.map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) : D₀ ⟶ D₀)).app (op ⦋0⦌) z₀ = z₀ :=
    ULift.ext _ _ (Subtype.ext (Prod.ext (Category.id_comp _) (if_pos (by
      rw [show (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) : D₀ ⟶ D₀).2.unop ≫ z₀.down.1.1 = σ from
        Category.id_comp _]
      exact hσ))))
  have h0 : (show Fin 1 → M from val D₀ z₀) 0 = 0 := by
    have h := nat (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) : D₀ ⟶ D₀) z₀
    rw [hz₀] at h
    rw [h]
    simp [G, Functor.uncurry, monoidGamma]
    show (∑ i : Fin 1,
      if (toBasePoint (1 : ℕ)).hom.toFun i.succ = (0 : Fin 1).succ then _ else _) = 0
    exact Finset.sum_eq_zero fun i _ => if_neg (by
      rw [toBasePoint_toFun]
      exact (Fin.succ_ne_zero _).symm)
  have hv : (F.map (Prod.mkHom (𝟙 _) v.op : D₁ ⟶ D₀)).app (op ⦋0⦌) e₁ =
      ((Functor.whiskerRight (pointedCellMap (targetHom (0 : Fin (n + 1)))
        (outOfUnit_comp_targetHom (0 : Fin (n + 1))))
          (uliftFunctor.{0, 0} ⋙ SimplicialObject.const Type)).app D₀).app (op ⦋0⦌)
        (ULift.up ⟨(𝟙 _, 1), fun h => (not_mem_looped_id h).elim⟩) :=
    ULift.ext _ _ (Subtype.ext (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (if_neg fun h => not_mem_looped_id ((outOfUnit_comp_targetHom (0 : Fin (n + 1)) _).1
        ((congrArg (fun ψ : morphismIndex (n + 1) 0 ⟶ morphismIndex (n + 1) 1 =>
            (UnitPart.outOfUnit (0 : Fin (n + 1)) (morphismIndex (n + 1) 1)).Mem ψ)
          ((Category.comp_id v).trans (Category.id_comp (targetHom (0 : Fin (n + 1)))).symm)).mp
              h)))))
  refine Eq.trans ?_ h0
  have e : val D₀ ((F.map (Prod.mkHom (𝟙 _) v.op : D₁ ⟶ D₀)).app (op ⦋0⦌) e₁) = val D₀ z₀ := by
    rw [nat, hconst, ← hσ', nat, hconst]
  rw [hv] at e
  refine congrArg (fun w : Fin 1 → M => w 0) (Eq.trans ?_ e)
  exact evalAt_precomp_apply (H := G) (Functor.whiskerRight (pointedCellMap
    (targetHom (0 : Fin (n + 1))) (outOfUnit_comp_targetHom (0 : Fin (n + 1))))
      (uliftFunctor.{0, 0} ⋙ SimplicialObject.const Type)) D₀ _ θ

/-- **Example 4.3.23: `1 → C ⊗ D` is `C → D` for duals.** At a domain wall, in every dimension,
for a pair with values in the integers, in which every object has its negative as dual, the values
`a 0` and `a 1` on the two sides add up to nothing: the side `1` is the dual of the side `0`, so
the arrow out of the unit is one from one side to the dual of the other.  This is a law on every
pair; a pair whose values are not empty is exhibited in `exists_pairs_pointDatum`. -/
theorem pairs_wallDatum_duals (d : ℕ)
    (p : (wallDatum d).toStructured.pairs (monoidGamma (d + 1) ℤ) _⦋0⦌) :
    let X := (wallDatum d).toStructured
    let Z₀ := (hoPullback.fst _ _ : X.pairs (monoidGamma (d + 1) ℤ) ⟶ _).app (op ⦋0⦌) p
    let a : Fin 2 → ℤ := (coherentHom.evalAt
      (CategoryTheory.Prod.snd SegalGamma (Fin (d + 1) → SimplexCategory)ᵒᵖ)
      ((2 : ℕ), op (morphismIndex (d + 1) 0)) (wallSides d)).app (op ⦋0⦌) Z₀
    (∀ β : Fin 2, (show Fin 1 → ℤ from (coherentHom.evalAt
      (CategoryTheory.Prod.snd SegalGamma (Fin (d + 1) → SimplexCategory)ᵒᵖ)
      ((1 : ℕ), op (morphismIndex (d + 1) 0))
      (((X.below.bord.map (SegalGamma.segalMorphism 2 β)).app (op (morphismIndex (d + 1) 0))).app
        (op ⦋0⦌) (wallSides d))).app (op ⦋0⦌) Z₀) 0 = a β) ∧ a 0 + a 1 = 0 := by
  intro X Z₀ a
  have hP : HasConstantPaths (((monoidGamma (d + 1) ℤ).obj (1 : ℕ)).obj
      (op (morphismIndex (d + 1) 0))) := hasConstantPaths_discrete _
  refine ⟨fun β => ?_, ?_⟩
  · refine Eq.trans ?_ (gammaOfMonoid_map_segalMorphism ℤ 2 β a 0)
    exact congrArg (fun f => (show Fin 1 → ℤ from f.app (op ⦋0⦌) Z₀) 0)
      (MonoidalFunSanity.coherentHom_evalAt_map (SegalGamma.segalMorphism 2 β) _ hP (wallSides d))
  · let s₀ : X.smoothFrames _⦋0⦌ := ⟨(ContinuousMap.const _ ((wallDatum d).labelFrame PUnit.unit),
      (wallDatum d).linkSmoothing PUnit.unit), (wallDatum d).isSmoothing_linkSmoothing PUnit.unit⟩
    let η := ((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
      (X.forgetSmoothing.app (op ⦋0⦌) s₀)
    let θ := (evalLoopHalfInterval 0 (d + 1 - (0 + 1)) X.length_eq (monoidGamma (d + 1) ℤ)).app
      (op ⦋0⦌) η
    have h := congrArg (π₀DiscreteEquiv (Fin 1 → ℤ))
      (X.mk_pairs_arrow_target (monoidGamma (d + 1) ℤ) p s₀ η rfl)
    rw [← wallSides_fold d] at h
    have h1 := (congrFun h 0).symm.trans (loopTarget_monoidGamma (n := d) θ)
    have h2 := congrArg (fun f => (show Fin 1 → ℤ from f.app (op ⦋0⦌) Z₀) 0)
      (MonoidalFunSanity.coherentHom_evalAt_map wallFold (op (morphismIndex (d + 1) 0)) hP
          (wallSides d))
    exact (gammaOfMonoid_map_fold ℤ wallFold (fun _ => rfl) a 0).symm.trans (h2.symm.trans h1)

/-- Restrictions of one family along the ends of an edge of equivariant maps are joined by an
edge. -/
theorem nonempty_edge_precomp {G P P' Y : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G P']
    [ModObj G Y] {v v' : (equivariantHom G P' P).toSSet _⦋0⦌} (e : SSet.Edge v v')
    (y : (equivariantHom G P Y).toSSet _⦋0⦌) :
    Nonempty (SSet.Edge ((equivariantHom.precomp (Y := Y) v).app (op ⦋0⦌) y)
      ((equivariantHom.precomp (Y := Y) v').app (op ⦋0⦌) y)) := by
  refine ⟨SSet.Edge.mk ⟨e.edge.1.comp
    ((equivariantHom G P Y).toSSet.map (⦋1⦌.const ⦋0⦌ 0).op y).1, fun c b g p =>
      (congrArg (((equivariantHom G P Y).toSSet.map (⦋1⦌.const ⦋0⦌ 0).op y).1.app c b)
        (e.edge.2 c b g p)).trans
          (((equivariantHom G P Y).toSSet.map (⦋1⦌.const ⦋0⦌ 0).op y).2 c b g _)⟩ ?_ ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (congrArg (fun w => y.1.app c b (w.1.app c b p)) e.src_eq |>.trans ?_)
    · exact congrArg (fun t => y.1.app c t _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    · exact congrArg (fun t => y.1.app c b (v.1.app c t p))
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (congrArg (fun w => y.1.app c b (w.1.app c b p)) e.tgt_eq |>.trans ?_)
    · exact congrArg (fun t => y.1.app c t _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    · exact congrArg (fun t => y.1.app c b (v'.1.app c t p))
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

open SimpleData in
/-- Moving to rest is an edge of equivariant maps of the smoothed frames of a point. -/
theorem nonempty_edge_rest :
    haveI : IsModHom (orthogonalSing (1 - (0 + 1))) (pointDatum.forgetSmoothing ≫ restSection) :=
      (isModHom_iff_smulApp _ _ _ _).2 fun c g p => by
        rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
          Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
        rw [oneApp_smulApp, oneApp_smulApp]
    Nonempty (SSet.Edge (equivariantHom.idVertex (orthogonalSing (1 - (0 + 1)))
        pointDatum.smoothFrames)
      (CobordismLow.equivariantVertex (G := orthogonalSing (1 - (0 + 1)))
        (pointDatum.forgetSmoothing ≫ restSection))) := by
  refine ⟨SSet.Edge.mk ⟨
    { app := fun c b => ↾fun p => contraction.app c (p, SSet.stdSimplex.objEquiv.symm b.unop)
      naturality := fun {c d} f b => by
        ext p
        exact congrArg (fun φ => φ (p, SSet.stdSimplex.objEquiv.symm b.unop))
          (contraction.naturality f) },
      fun c b g p => by
        rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
          Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
        rw [oneApp_smulApp, oneApp_smulApp]⟩ ?_ ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine contraction_app_zero c p _ fun i => ?_
    exact congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (Subsingleton.elim (α := Fin 1) _ (0 : Fin 1))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine contraction_app_one c p _ fun i => ?_
    exact congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (Subsingleton.elim (α := Fin 1) _ (0 : Fin 1))

/-- The values on the links read at chosen smoothings are those of the family chosen there. -/
theorem linkValues_precomp_section {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (Z : (symmMonoidalFun X.bord C).core _⦋0⦌)
    (f : X.singularFrames ⟶ X.smoothFrames) [IsModHom (orthogonalSing (n - (k + 1))) f]
    [IsModHom (orthogonalSing (n - (k + 1))) (X.forgetSmoothing ≫ f)] :
    (equivariantHom.precomp (CobordismLow.equivariantVertex (G := orthogonalSing (n - (k + 1)))
        (X.forgetSmoothing ≫ f))).app (op ⦋0⦌)
      ((X.linkValues C).app (op ⦋0⦌)
        (((symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n))).app (op ⦋0⦌) Z)) =
      (CobordismLow.equivariantPostcomp X.singularFrames
        (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ X.forgetFramed C).app (op ⦋0⦌)
          ((equivariantHom.precomp (CobordismLow.equivariantVertex
            (G := orthogonalSing (n - (k + 1))) f)).app (op ⦋0⦌)
          ((X.coneValues C).app (op ⦋0⦌) Z)) := by
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (X.evalPairs_condition C) (op ⦋0⦌)) Z
  refine (congrArg ((equivariantHom.precomp (CobordismLow.equivariantVertex
    (G := orthogonalSing (n - (k + 1))) (X.forgetSmoothing ≫ f))).app (op ⦋0⦌)) hc).trans ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

open SimpleData in
/-- At a point the moved values are joined to those of the family at rest. -/
theorem exists_pairs_rest (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (Z : (symmMonoidalFun pointDatum.bord C).core _⦋0⦌) :
    ∃ p : pointDatum.pairs C _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌) p =
        ((symmMonoidalFun.precomp pointDatum.inclusion C).app (op (zeroIndex 1))).app (op ⦋0⦌) Z ∧
      ((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
          (pointDatum.forgetSmoothing.app (op ⦋0⦌) restFrame) =
        ((pointDatum.coneValues C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) restFrame := by
  have hw : IsModHom (orthogonalSing (1 - (0 + 1))) restSection :=
    (isModHom_iff_smulApp _ _ _ _).2 fun c g p => by
      rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
        Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
      rw [oneApp_smulApp, oneApp_smulApp]
  have hv : IsModHom (orthogonalSing (1 - (0 + 1))) (pointDatum.forgetSmoothing ≫ restSection) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun c g p => by
      rw [show g = oneApp (orthogonalSing (1 - (0 + 1))) c from ContinuousMap.ext fun s =>
        Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))]
      rw [oneApp_smulApp, oneApp_smulApp]
  let η := (equivariantHom.precomp (CobordismLow.equivariantVertex
    (G := orthogonalSing (1 - (0 + 1))) restSection)).app (op ⦋0⦌)
      ((pointDatum.coneValues C).app (op ⦋0⦌) Z)
  let L := (pointDatum.linkValues C).app (op ⦋0⦌)
    (((symmMonoidalFun.precomp pointDatum.inclusion C).app (op (zeroIndex 1))).app (op ⦋0⦌) Z)
  obtain ⟨e⟩ := nonempty_edge_rest
  have hedge := nonempty_edge_precomp e L
  rw [equivariantHom.precomp_idVertex] at hedge
  rw [linkValues_precomp_section pointDatum C Z restSection] at hedge
  obtain ⟨γ₀, h0, h1⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 hedge
  let P : Δ[0] ⟶ hoPullback (pointDatum.linkValues C)
      (CobordismLow.equivariantPostcomp pointDatum.singularFrames
        (loopTheoriesRestriction 0 (1 - (0 + 1)) pointDatum.length_eq C) ≫
          pointDatum.forgetFramed C) := hoPullback.mk (SSet.const _) (SSet.const η) γ₀
    ((SSet.const_comp _ _).trans h0.symm) ((SSet.const_comp _ _).trans h1.symm)
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have e₀ : P ≫ hoPullback.fst _ _ = SSet.const
      (((symmMonoidalFun.precomp pointDatum.inclusion C).app (op (zeroIndex 1))).app (op ⦋0⦌) Z) :=
    hoPullback.mk_fst _ _ _ _ _
  have e₁ : P ≫ hoPullback.snd _ _ = SSet.const η := hoPullback.mk_snd _ _ _ _ _
  refine ⟨P.app (op ⦋0⦌) pt, ?_, ?_⟩
  · exact (congrArg (fun f => f.app (op ⦋0⦌) pt) e₀).trans (const_app_vertex _ pt)
  · have hsnd : (hoPullback.snd _ _).app (op ⦋0⦌) (P.app (op ⦋0⦌) pt) = η :=
      (congrArg (fun f => f.app (op ⦋0⦌) pt) e₁).trans (const_app_vertex _ pt)
    refine (congrArg (fun a => a.1.app (op ⦋0⦌) (𝟙 _)
      (pointDatum.forgetSmoothing.app (op ⦋0⦌) restFrame)) hsnd).trans ?_
    refine congrArg (((pointDatum.coneValues C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)) ?_
    exact const_app_vertex restFrame _

open SimpleData in
/-- **Example 4.3.10: a pair that is not trivial.** With a point as link a pair over the frames has
the restricted identity as functor, whose value at the link times the framed point is not empty,
and at the frame an arrow with a singular point, the cone at rest; the path moves the smoothings
to rest. -/
theorem exists_pairs_pointDatum :
    let X := pointDatum
    let Z₀ := ((symmMonoidalFun.precomp X.inclusion X.bord).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
    ∃ p : X.pairs X.bord _⦋0⦌, (hoPullback.fst _ _).app (op ⦋0⦌) p = Z₀ ∧
      (((coherentNat.evalAt (D := SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
          ((1 : ℕ), op (morphismIndex 1 0)) pointCell).app (op ⦋0⦌)
        (((X.linkValues X.bord).app (op ⦋0⦌) Z₀).1.app (op ⦋0⦌) (𝟙 _) restFrame) :
          (X.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 0)) _⦋0⦌).1.2.1 0 (0 : Fin 1)).Nonempty ∧
      let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1)) _⦋0⦌ :=
        (coherentNat.evalAt
          (F := pointedCellDiagram.{0} (UnitPart.outOfUnit (0 : Fin 1) (morphismIndex 1 1)))
          (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex 1 1))
          (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin 1))⟩)).app (op ⦋0⦌)
          ((evalLoopHalfInterval 0 0 X.length_eq X.bord).app (op ⦋0⦌)
            (((hoPullback.snd _ _).app (op ⦋0⦌) p).1.app (op ⦋0⦌) (𝟙 _)
              (X.forgetSmoothing.app (op ⦋0⦌) restFrame)))
      v = X.cone restFrame ∧ (v.1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty := by
  intro X Z₀
  obtain ⟨p, hp, hη⟩ := exists_pairs_rest X.bord (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := nonempty_product_pointCell
    rw [(X.evalAt_linkValues X.bord _ restFrame _ pointCell).trans (X.evalAt_inclusion_id _ _)]
    exact ⟨_, w, hw, rfl⟩
  · intro v
    have hv : v = X.cone restFrame :=
      (congrArg (fun a => (coherentNat.evalAt _ _).app (op ⦋0⦌)
        ((evalLoopHalfInterval 0 0 X.length_eq X.bord).app (op ⦋0⦌) a)) hη).trans
        ((evalAt_precomp_apply (halfIntervalSuspensionCell 0 0 X.length_eq) _ _ _).trans
          ((X.evalAt_coneValues X.bord _ restFrame _ _).trans
            (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _)))
    obtain ⟨z, hz, -⟩ := X.exists_mem_cone_top restFrame
    exact ⟨hv, hv ▸ ⟨z, hz⟩⟩

/-- **Example 4.3.23: `η : 1 → C ⊗ D` itself.** On a surface the family of the identity has at the
standard frame of a wall an arrow out of the empty bordism with the singular vertex, where the
upward vector has as value the vector of the frame. -/
theorem coneValues_wallDatum :
    let X := (wallDatum 1).toStructured
    let s : X.smoothFrames _⦋0⦌ := ⟨(ContinuousMap.const _ ((wallDatum 1).labelFrame PUnit.unit),
      (wallDatum 1).linkSmoothing PUnit.unit), (wallDatum 1).isSmoothing_linkSmoothing PUnit.unit⟩
    let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex (1 + 1) 1)) _⦋0⦌ :=
      (coherentNat.evalAt
        (F := pointedCellDiagram.{0}
          (UnitPart.outOfUnit (0 : Fin (1 + 1)) (morphismIndex (1 + 1) 1)))
        (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex (1 + 1) 1))
        (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin (1 + 1)))⟩)).app
          (op ⦋0⦌)
        ((evalLoopHalfInterval 0 (1 + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌)
          (((X.coneValues X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))).1.app
            (op ⦋0⦌) (𝟙 _) s))
    (UnitPart.outOfUnit (0 : Fin (1 + 1)) (morphismIndex (1 + 1) 1)).IsTrivialOn (A := X.bord) v ∧
      ∃ z ∈ v.1.2.1 (Fin.last 1) (0 : Fin 1), z.1.2.2 1 = 1 ∧
        (show EuclideanSpace ℝ (Fin 1) from z.2.snd) 0 = 1 := by
  intro X s v
  have hv : v = X.cone s :=
    (evalAt_precomp_apply (halfIntervalSuspensionCell 0 1 X.length_eq) _ _ _).trans
      ((X.evalAt_coneValues X.bord _ s _ _).trans (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _))
  rw [hv]
  obtain ⟨z, hz, h1, h2⟩ := X.exists_mem_cone_vertical s fun _ => 1
  refine ⟨X.isTrivialOn_cone s, z, hz, h1 (0 : Fin 1), ?_⟩
  rw [h2]
  simp [s, SingularityDatum.labelFrame]
  rfl

/-- **Example 4.3.23: `η : 1 → C ⊗ D` has that target.** On a surface the arrow of the family of
the identity at the standard frame of a wall ends at the union of the two sides. -/
theorem coneValues_wallDatum_target :
    let X := (wallDatum 1).toStructured
    let s : X.smoothFrames _⦋0⦌ := ⟨(ContinuousMap.const _ ((wallDatum 1).labelFrame PUnit.unit),
      (wallDatum 1).linkSmoothing PUnit.unit), (wallDatum 1).isSmoothing_linkSmoothing PUnit.unit⟩
    let v : (X.bord.obj (1 : ℕ)).obj (op (morphismIndex (1 + 1) 1)) _⦋0⦌ :=
      (coherentNat.evalAt
        (F := pointedCellDiagram.{0}
          (UnitPart.outOfUnit (0 : Fin (1 + 1)) (morphismIndex (1 + 1) 1)))
        (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex (1 + 1) 1))
        (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin (1 + 1)))⟩)).app
          (op ⦋0⦌)
        ((evalLoopHalfInterval 0 (1 + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌)
          (((X.coneValues X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))).1.app
            (op ⦋0⦌) (𝟙 _) s))
    ((X.bord.obj (1 : ℕ)).map (targetHom (0 : Fin (1 + 1))).op).app _ v =
      ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex (1 + 1) 0))).app (op ⦋0⦌)
        (((X.below.bord.map wallFold).app (op (morphismIndex (1 + 1) 0))).app (op ⦋0⦌)
          (wallSides 1)) := by
  intro X s v
  have hv : v = X.cone s :=
    (evalAt_precomp_apply (halfIntervalSuspensionCell 0 1 X.length_eq) _ _ _).trans
      ((X.evalAt_coneValues X.bord _ s _ _).trans (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _))
  rw [hv]
  exact (X.target_cone s).trans (congrArg
    (((X.inclusion.app (1 : ℕ)).app (op (morphismIndex (1 + 1) 0))).app (op ⦋0⦌))
      (wallSides_fold 1).symm)

/-- The signed count of the positive side of a wall is one. -/
theorem signedCount_wallSides :
    PBordFrGamma.signedCount (k := fun i => (morphismIndex (0 + 1) 0 i).len)
      (SignedCount.entry (WallPairs.framedTuple (wallSides 0)) (0 : Fin 2)) = 1 := by
  let T := SignedCount.entry (k := fun i => (morphismIndex (0 + 1) 0 i).len)
    (WallPairs.framedTuple (wallSides 0)) (0 : Fin 2)
  let t := PBordFrGamma.middle T (ExtSimplex.vertex 0)
  let y₀ : TotalInf 1 0 := (linkEmb 0 0 (shiftInf 0 0), fun _ => t, ExtSimplex.vertex 0)
  have hbox : ((fun _ => t, ExtSimplex.vertex 0) : (Fin (0 + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (0 + 1) 0) := fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact ⟨(PBordFrGamma.middle_mem T (ExtSimplex.vertex 0)).1,
      (PBordFrGamma.middle_mem T (ExtSimplex.vertex 0)).2⟩
  have hset : ∀ b : Bool, GraphInf.signedPoints (T.1.2 0) t (ExtSimplex.vertex 0) b =
      if b then {y₀} else ∅ := fun b => by
    ext y
    constructor
    · rintro ⟨hy, -, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl, hsign⟩
      obtain ⟨h1, -, -, h4⟩ := mem_wallPoints.1 hz
      have hsign' : HasSign b (z.1.2.2 0 * z.1.2.2 0) := by
        refine cast (congrArg (HasSign b) ?_) hsign
        show z.1.2.2 0 * (z.2.snd : EuclideanSpace ℝ (Fin (0 + 1))) 0 = _
        rw [h4]
        exact congrArg (z.1.2.2 0 * ·) (WallPairs.wallFrame_zero true _)
      cases b
      · exact absurd hsign' (not_lt.2 (mul_self_nonneg _))
      · refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
        · show linkEmb 0 0 z.1.1.1 = linkEmb 0 0 (shiftInf 0 0)
          rw [h1]
          simp
        · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          exact hy
    · cases b
      · simp
      · rintro rfl
        let z : StratumGraph (0 + 1) 0 Bool 0 :=
          (((shiftInf (((0 : Fin 2) : ℕ) : ℝ) 0, (fun _ => t, ExtSimplex.vertex 0)),
            (shiftInf 0 0, fun _ => 1)),
            ⟨WithTopology.toTopology ⊥ (wallPointSide 0), wallFrame 0 (wallPointSide 0) fun _ => 1⟩)
        refine ⟨rfl, rfl, _, ⟨_, ⟨z, mem_wallPoints.2 ⟨rfl, hbox, rfl, rfl⟩, rfl⟩, rfl⟩, ?_, ?_⟩
        · simp [z, y₀, linkGraph, WallPairs.forgetSide]
        · show 0 < (1 : ℝ) * wallFrame 0 true (fun _ => 1) 0
          rw [WallPairs.wallFrame_zero]
          norm_num
  show (GraphInf.signedPoints (T.1.2 0) t _ true).ncard -
    ((GraphInf.signedPoints (T.1.2 0) t _ false).ncard : ℤ) = 1
  simp [hset]

/-- The count takes the value one at the positive side of a wall. -/
theorem sidesCount_wallSides :
    (((WallPairs.sidesCount.app (2 : ℕ)).app (op (morphismIndex (0 + 1) 0))).app (op ⦋0⦌)
      (wallSides 0) : Fin 2 → ℤ) (0 : Fin 2) = (1 : ℤ) := by
  have hi : (fun _ : Fin (0 + 1) => (0 : Fin (0 + 1))) = id :=
    funext fun i => Subsingleton.elim (α := Fin 1) _ i
  exact (congrArg PBordFrGamma.signedCount
    ((congrArg (StableStrTuple.spatial · (SignedCount.entry (WallPairs.framedTuple (wallSides 0))
      (0 : Fin 2))) hi).trans (StableStrTuple.spatial_id _))).trans signedCount_wallSides

/-- The value at a cell of a functor that is the functor of a natural transformation. -/
theorem evalAt_of_eq_ofNatTrans {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (α : X.below.bord ⟶ C)
    {Z : (symmMonoidalFun X.below.bord C).core _⦋0⦌} (hZ : Z = symmMonoidalFun.ofNatTrans α)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (b : ((X.below.bord.obj d.1).obj d.2) _⦋0⦌) :
    (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) d b).app
      (op ⦋0⦌) Z = ((α.app d.1).app d.2).app (op ⦋0⦌) b := by
  subst hZ
  exact symmMonoidalFun.evalAt_ofNatTrans_app α d b

/-- **Example 4.3.23 in the case with duals.**  In the integers, a symmetric monoidal complete
category with duals, every two dual objects `c` and `-c` are the sides of a pair at a wall.  With
`pairs_wallDatum_duals` these are all: as only identities are arrows here, `1 → C ⊗ D` is there
exactly when `D` is the dual of `C`. -/
theorem exists_pairs_wallDatum_duals :
    IsSymmetricMonoidalComplete (monoidGamma (0 + 1) ℤ) ∧ HasDuals (monoidGamma (0 + 1) ℤ) ∧
    ∀ c : ℤ, ∃ p : (wallDatum 0).toStructured.pairs (monoidGamma (0 + 1) ℤ) _⦋0⦌,
      let X := (wallDatum 0).toStructured
      let Z₀ := (hoPullback.fst _ _ : X.pairs (monoidGamma (0 + 1) ℤ) ⟶ _).app (op ⦋0⦌) p
      let a : Fin 2 → ℤ := (coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin (0 + 1) → SimplexCategory)ᵒᵖ)
        ((2 : ℕ), op (morphismIndex (0 + 1) 0)) (wallSides 0)).app (op ⦋0⦌) Z₀
      a = ![c, -c] := by
  refine ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma _ ℤ,
    hasDuals_monoidGamma_int _, fun c => ?_⟩
  obtain ⟨p, hp, -⟩ := exists_pairs_of_eq WallPairs.datum WallPairs.integers
    (symmMonoidalFun.ofNatTrans (WallPairs.multipleCount c)) WallPairs.zeroFamily
    (WallPairs.linkValues_multipleCount c)
  refine ⟨p, ?_⟩
  intro X Z₀ a
  have h : a = (((WallPairs.multipleCount c).app (2 : ℕ)).app (op (morphismIndex (0 + 1) 0))).app
      (op ⦋0⦌) (wallSides 0) :=
    evalAt_of_eq_ofNatTrans WallPairs.datum (C := monoidGamma (0 + 1) ℤ)
      (WallPairs.multipleCount c) hp
      ((2 : ℕ), op (morphismIndex (0 + 1) 0)) (wallSides 0)
  have h0 : a 0 = c := (congrFun h (0 : Fin 2)).trans
    ((congrArg (c * ·) sidesCount_wallSides).trans (mul_one c))
  have h1 := (pairs_wallDatum_duals 0 p).2
  funext β
  fin_cases β
  · exact h0
  · show a 1 = -c
    have h1' : a 0 + a 1 = 0 := h1
    omega

open SimpleData in
/-- **Example 4.3.10.** With a point as link the restriction of the identity is the functor of a
pair over the frames, also after forgetting the smoothings. -/
theorem exists_forgetPairs_functor_pointDatum :
    ∃ p : pointDatum.pairs pointDatum.bord _⦋0⦌,
      (pointDatum.pairsSmoothFst pointDatum.bord).app (op ⦋0⦌)
          ((pointDatum.forgetPairs pointDatum.bord).app (op ⦋0⦌) p) =
        ((symmMonoidalFun.precomp pointDatum.inclusion pointDatum.bord).app (op (zeroIndex 1))).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 pointDatum.bord)) := by
  obtain ⟨p, hp, -⟩ := exists_pairs_rest pointDatum.bord (symmMonoidalFun.ofNatTrans (𝟙 _))
  exact ⟨p, (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pointDatum.forgetPairs_fst pointDatum.bord) (op ⦋0⦌)) p).trans hp⟩

/-- **Example 4.3.23.** An equivariant family takes the standard frame of a wall to the arrow of
the identity at a smoothing of it, and after forgetting the smoothings it gives there the cone, not
the cone along the reversed frame. -/
theorem forgetBoundary_wallDatum_cone :
    let X := (wallDatum 1).toStructured
    let β : X.singularFrames _⦋0⦌ := ContinuousMap.const _ ((wallDatum 1).labelFrame PUnit.unit)
    ∃ (s : X.smoothFrames _⦋0⦌) (a : (equivariantHom (orthogonalSing (1 + 1 - (0 + 1)))
        X.singularFrames
        (boundaryLoopTheories 0 (1 + 1 - (0 + 1)) X.length_eq X.bord).X).toSSet _⦋0⦌),
      X.forgetSmoothing.app (op ⦋0⦌) s = β ∧
      a.1.app (op ⦋0⦌) (𝟙 _) β = ((X.coneValues X.bord).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 X.bord))).1.app (op ⦋0⦌) (𝟙 _) s ∧
      (coherentNat.evalAt
        (F := pointedCellDiagram.{0}
          (UnitPart.outOfUnit (0 : Fin (1 + 1)) (morphismIndex (1 + 1) 1)))
        (G := Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex (1 + 1) 1))
        (ULift.up ⟨(𝟙 _, 1), fun h => absurd h (not_mem_outOfUnit_id (0 : Fin (1 + 1)))⟩)).app
          (op ⦋0⦌)
        ((evalLoopHalfInterval 0 (1 + 1 - (0 + 1)) X.length_eq X.bord).app (op ⦋0⦌)
          (((X.forgetBoundary X.bord).app (op ⦋0⦌) a).1.app (op ⦋0⦌) (𝟙 _) s)) = X.cone s := by
  intro X β
  obtain ⟨f, hf, hm⟩ := (wallDatum 1).exists_section_forgetSmoothing
  let ζ := (X.coneValues X.bord).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 X.bord))
  let a := (equivariantHom.precomp (Y := (boundaryLoopTheories 0 (1 + 1 - (0 + 1)) X.length_eq
    X.bord).X) (CobordismLow.equivariantVertex f)).app (op ⦋0⦌) ζ
  have hs : X.forgetSmoothing.app (op ⦋0⦌) (f.app (op ⦋0⦌) β) = β :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) β
  refine ⟨f.app (op ⦋0⦌) β, a, hs, rfl, ?_⟩
  rw [X.forgetBoundary_apply X.bord a, hs]
  exact (evalAt_precomp_apply (halfIntervalSuspensionCell 0 1 X.length_eq) _ _ _).trans
    ((X.evalAt_coneValues X.bord _ _ _ _).trans (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _))

end StructuredSingularityDatum

end CobordismSingularities
