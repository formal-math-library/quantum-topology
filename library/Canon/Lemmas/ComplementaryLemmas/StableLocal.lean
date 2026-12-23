import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.ComplementaryLemmas.ContractibleOrth
import Canon.Lemmas.InfinityCat.PrRLimits.OrthHom
import Canon.Lemmas.SatakeTheory.MainEquivalence.StableEquivalence
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Objects of a stable infinity-category local for all shifts

In a stable infinity-category let `S` be a set of edges.  All shifts of an object `Z` are `S`-local
exactly when composition with each edge of `S` is bijective on the homotopy classes of maps to the
shifts of `Z`.  These objects span a stable full subcategory with exact inclusion.

## Main results

* `ComplementaryLemmas.bijective_shift_iff_eq_zero`: the criterion by the third object of a triangle.
* `ComplementaryLemmas.forall_isShift_isLocalObject_iff`: locality of all shifts by homotopy classes.
* `ComplementaryLemmas.isStableCategory_forall_isShift_isLocalObject`: stability.
-/

universe u

open CategoryTheory Limits Pretriangulated SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory Opposite InfinityCat InfinityFoundations SatakeTheory

noncomputable section

namespace ComplementaryLemmas

section Triangle

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Composition with the first map of a triangle is bijective on the maps to all shifts of `Z`
exactly when the third object has no nonzero map to a shift of `Z`. -/
theorem bijective_shift_iff_eq_zero {T : Triangle D} (hT : T ∈ distTriang D) (Z : D) :
    (∀ n : ℤ, Function.Bijective fun g : T.obj₂ ⟶ (shiftFunctor D n).obj Z => T.mor₁ ≫ g) ↔
      ∀ (n : ℤ) (u : T.obj₃ ⟶ (shiftFunctor D n).obj Z), u = 0 := by
  constructor
  · intro h n u
    have h₀ : T.mor₂ ≫ u = 0 := (h n).1 (by simp [comp_distTriang_mor_zero₁₂_assoc _ hT])
    obtain ⟨v, rfl⟩ := Triangle.yoneda_exact₃ T hT u h₀
    obtain ⟨v', hv'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
      (v ≫ (shiftFunctorAdd' D (n - 1) 1 n (by omega)).hom.app Z)
    obtain ⟨g, hg⟩ := (h (n - 1)).2 v'
    rw [← cancel_mono ((shiftFunctorAdd' D (n - 1) 1 n (by omega)).hom.app Z), Category.assoc,
      ← hv', ← hg, Functor.map_comp, comp_distTriang_mor_zero₃₁_assoc _ hT]
    simp
  · intro h n
    refine ⟨fun g g' hg => ?_, fun g => ?_⟩
    · obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ T hT (g - g') (by
        rw [Preadditive.comp_sub]; exact sub_eq_zero.2 hg)
      rw [h n u, comp_zero] at hu
      exact sub_eq_zero.1 hu
    · obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g (by
        suffices ∀ k : (shiftFunctor D (-1 : ℤ)).obj T.obj₃ ⟶ (shiftFunctor D n).obj Z, k = 0 from
          this _
        intro k
        refine (shiftFunctor D (1 : ℤ)).map_injective ?_
        rw [Functor.map_zero, ← cancel_epi (shiftNegShift T.obj₃ (1 : ℤ)).inv, comp_zero,
          ← cancel_mono ((shiftFunctorAdd' D n 1 (n + 1) rfl).inv.app Z), zero_comp]
        exact h (n + 1) _)
      exact ⟨u, hu.symm⟩

omit [HasZeroObject D] [Pretriangulated D] in
/-- If the suspension of `V` has no nonzero map to `Z⟦m + 1⟧`, there is at most one map from `V` to
an object isomorphic to `Z⟦m⟧`. -/
theorem subsingleton_hom_of_shift {V Y Z : D} {m : ℤ}
    (h : ∀ u : (shiftFunctor D (1 : ℤ)).obj V ⟶ (shiftFunctor D (m + 1)).obj Z, u = 0)
    (e : (shiftFunctor D m).obj Z ≅ Y) : Subsingleton (V ⟶ Y) :=
  subsingleton_of_forall_eq 0 fun u => by
    refine (shiftFunctor D (1 : ℤ)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono ((shiftFunctor D (1 : ℤ)).map e.inv), zero_comp,
      ← cancel_mono ((shiftFunctorAdd' D m 1 (m + 1) rfl).inv.app _), zero_comp]
    exact h _

omit [HasZeroObject D] [Pretriangulated D] in
/-- Every map from a shift of `W` to `Z` is zero exactly when every map from `W` to a shift of `Z`
is. -/
theorem forall_shift_eq_zero_iff (W Z : D) :
    (∀ (n : ℤ) (f : (shiftFunctor D n).obj W ⟶ Z), f = 0) ↔
      ∀ (n : ℤ) (u : W ⟶ (shiftFunctor D n).obj Z), u = 0 := by
  constructor
  · intro h n u
    refine (shiftFunctor D (-n)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId D n (-n) (by omega)).hom.app Z),
      zero_comp]
    exact h _ _
  · intro h n f
    refine (shiftFunctor D (-n)).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi ((shiftFunctorCompIsoId D n (-n) (by omega)).inv.app W),
      comp_zero]
    exact h _ _

end Triangle

variable {C : SSet.{u}} (hC : IsStableCategory C)

include hC in
/-- In a stable infinity-category every edge is the middle vertical edge of a cofibre diagram. -/
theorem exists_cofiberDiagram_middle (s : C _⦋1⦌) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberDiagram D ∧
      ((cofiberShapeEdge 1 0 1 1).map D).edge = s := by
  have := hC.quasicategory
  obtain ⟨a, z, f'', g, g'', h, τ₁, τ₂, hz, hp⟩ :=
    hC.exists_fiber (Edge.mk s rfl rfl : Edge (C.δ 1 s) (C.δ 0 s))
  obtain ⟨q, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) h₁ h₂
  obtain ⟨D, hD, hDq⟩ := exists_cofibreDiagram_of_square hC q (hv.symm ▸ hz)
    (hiff.2 ((hC.pullback_iff_pushout τ₁ τ₂ hz).1 hp))
  refine ⟨D, hD, ?_⟩
  have e : ((unitSquareEdge 1 0 1 1).map q).edge = s :=
    (((unitSquareTriangle 1 0).map q).d₀.symm.trans (congrArg (C.δ 0) h₂)).trans τ₂.d₀
  refine Eq.trans ?_ e
  rw [← hDq]
  exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- Composition with an edge does not depend on the names of its ends. -/
theorem bijective_homMk_mk'_iff {a b z : C _⦋0⦌} (e : Edge a b) :
    (Function.Bijective fun g : hoObj (C.δ 0 e.edge) ⟶ hoObj z =>
        Truncated.HomotopyCategory.homMk (Edge.mk' e.edge).toTruncated ≫ g) ↔
      Function.Bijective fun g : hoObj b ⟶ hoObj z =>
        Truncated.HomotopyCategory.homMk e.toTruncated ≫ g := by
  obtain ⟨e, he₀, he₁⟩ := e
  subst he₀ he₁
  exact Iff.rfl

/-- For every edge `s` there is an object `w` of the homotopy category such that the following are
equivalent for all objects `Z`: all shifts of `Z` are local for `s`; composition with `s` is
bijective on the homotopy classes of maps to the shifts of `Z`; and `w` has no nonzero map to a
shift of `Z`. -/
theorem exists_tfae_forall_isShift_isLocalObject (s : C _⦋1⦌) :
    ∃ w : StableHomotopy hC, ∀ Z : C _⦋0⦌, List.TFAE
      [∀ (n : ℤ) (Z' : C _⦋0⦌), IsShift C n Z Z' → IsLocalObject {s} Z',
        ∀ (n : ℤ) (Z' : C _⦋0⦌), IsShift C n Z Z' → Function.Bijective
          fun g : hoObj (C.δ 0 s) ⟶ hoObj Z' =>
            Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated ≫ g,
        ∀ (n : ℤ) (u : w ⟶ (shiftFunctor (StableHomotopy hC) n).obj (hoObj Z)), u = 0] := by
  have := hC.quasicategory
  obtain ⟨D, hD, hs⟩ := exists_cofiberDiagram_middle hC s
  let := suspensionHasShift hC
  let φ := suspensionShiftIso hC
  let T : Triangle (StableHomotopy hC) := hD.triangle φ
  have hT : T ∈ distTriang (StableHomotopy hC) := ⟨D, hD, ⟨Iso.refl (hD.triangle φ)⟩⟩
  refine ⟨T.rotate.obj₃, fun Z => ?_⟩
  tfae_have 1 → 2 := fun h n Z' hZ' =>
    IsOrth.bijective_homMk_comp _ ((isLocalObject_iff_isOrth _ _).1 (h n Z' hZ') s rfl)
  tfae_have 2 → 3 := fun h => (bijective_shift_iff_eq_zero (rot_of_distTriang T hT) _).1 fun n => by
    have h' := h n ((shiftFunctor (StableHomotopy hC) n).obj (hoObj Z)).as.as
      ((isShift_iff φ hC n _ _).2 ⟨Iso.refl _⟩)
    rw [← hs] at h'
    exact (bijective_homMk_mk'_iff _).1 h'
  tfae_have 3 → 1 := by
    intro hw n Z' hZ'
    refine (isLocalObject_iff_isOrth _ _).2 ?_
    rintro _ rfl
    let q := cofiberShapeSquare D 2
    have hq : ∀ i j, q.app _ (unitSquareVertex i j) = D.app _ (cofiberShapeVertex i.castSucc j) :=
      fun i j => congrArg (D.app _)
        (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases i <;> rfl) rfl)
    let N : Set (C _⦋0⦌) := {y | ∃ m, IsShift C m Z y}
    have hv : ∀ y ∈ N, Subsingleton (hoObj (q.app _ (unitSquareVertex 0 0)) ⟶ hoObj y) := by
      rintro y ⟨m, hm⟩
      obtain ⟨e⟩ := StableHomotopy.nonempty_shift_iso hC hm
      rw [hq]
      exact subsingleton_hom_of_shift (V := T.obj₁) (hw (m + 1)) e
    have hfill := arrowsFill_of_orthogonal hC (N := N) (fun y hy w h => by
      obtain ⟨m, hm⟩ := hy
      obtain ⟨e⟩ := (isShift_iff φ hC m _ _).1 hm
      obtain ⟨e'⟩ := nonempty_shift_iso_of_isSuspension φ h
      refine ⟨m - 1, (isShift_iff φ hC _ _ _).2 ⟨(shiftFunctor _ (1 : ℤ)).preimageIso ?_⟩⟩
      exact ((shiftFunctorAdd' _ (m - 1) 1 m (by omega)).app _).symm ≪≫ e ≪≫ e'.symm)
      (exists_isSuspension_to hC) hv ⟨n, hZ'⟩
    have h₀₁ : IsZeroVertex C (q.app _ (unitSquareVertex 0 1)) := by
      rw [hq]
      exact hD.isZero_lower
    have hs' : ((unitSquareEdge 1 0 1 1).map q).edge = ((cofiberShapeEdge 1 0 1 1).map D).edge :=
      congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    rw [← hs, ← hs']
    exact isOrth_of_isPushoutSquare q Z' hD.isPushout_left (isOrth_of_arrowsFill _ hfill
      ((FurtherNotions.Generation.trivialFibrations_toUnit_homSpace_iff _ _).1 (h₀₁.1 Z')))
  tfae_finish

include hC in
/-- In a stable infinity-category all shifts of `Z` are `S`-local exactly when composition with each
member of `S` is bijective on the homotopy classes of maps to the shifts of `Z`. -/
theorem forall_isShift_isLocalObject_iff (S : Set (C _⦋1⦌)) (Z : C _⦋0⦌) :
    (∀ (n : ℤ) (Z' : C _⦋0⦌), IsShift C n Z Z' → IsLocalObject S Z') ↔
      ∀ s ∈ S, ∀ (n : ℤ) (Z' : C _⦋0⦌), IsShift C n Z Z' → Function.Bijective
        fun g : hoObj (C.δ 0 s) ⟶ hoObj Z' =>
          Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated ≫ g := by
  refine ⟨fun h s hs => ?_, fun h n Z' hZ' s hs => ?_⟩ <;>
    obtain ⟨w, hw⟩ := exists_tfae_forall_isShift_isLocalObject hC s
  · have h₁ := ((hw Z).out 0 1 rfl rfl).1 fun n Z' hZ' t ht => h n Z' hZ' t (ht ▸ hs)
    exact h₁
  · have h₀ := ((hw Z).out 0 1 rfl rfl).2 (h s hs)
    exact h₀ n Z' hZ' s rfl

include hC in
/-- The objects of a stable infinity-category all of whose shifts are local for a set of edges span
a stable full subcategory, with exact inclusion. -/
theorem isStableCategory_forall_isShift_isLocalObject (S : Set (C _⦋1⦌)) :
    IsStableCategory (InfinityCat.fullSubcomplex C {Z | ∀ (n : ℤ) (Z' : C _⦋0⦌),
        IsShift C n Z Z' → IsLocalObject S Z'} : SSet.{u}) ∧
      SSet.IsRightExact (InfinityCat.fullSubcomplex C {Z | ∀ (n : ℤ) (Z' : C _⦋0⦌),
        IsShift C n Z Z' → IsLocalObject S Z'}).ι := by
  choose w hw using exists_tfae_forall_isShift_isLocalObject hC
  let P : ObjectProperty (StableHomotopy hC) := fun X =>
    ∃ s ∈ S, ∃ n : ℤ, Nonempty (X ≅ (shiftFunctor (StableHomotopy hC) n).obj (w s))
  have : P.IsStableUnderShift ℤ := ⟨fun m => ⟨fun X ⟨s, hs, n, ⟨e⟩⟩ => ⟨s, hs, n + m,
    ⟨(shiftFunctor _ m).mapIso e ≪≫ ((shiftFunctorAdd' _ n m (n + m) rfl).app _).symm⟩⟩⟩⟩
  refine StableHomotopy.isStableCategory_fullSubcomplex P.rightOrthogonal fun Z => ?_
  constructor
  · rintro hZ X f ⟨s, hs, n, ⟨e⟩⟩
    refine (cancel_epi e.inv).1 (Eq.trans ?_ comp_zero.symm)
    exact (forall_shift_eq_zero_iff _ _).2
      (((hw s Z).out 0 2 rfl rfl).1 fun m Z' hZ' t ht => hZ m Z' hZ' t (ht ▸ hs)) n _
  · intro hZ n Z' hZ' s hs
    have h := ((hw s Z).out 0 2 rfl rfl).2 ((forall_shift_eq_zero_iff _ _).1 fun m f =>
      hZ f ⟨s, hs, m, ⟨Iso.refl _⟩⟩)
    exact h n Z' hZ' s rfl

end ComplementaryLemmas
