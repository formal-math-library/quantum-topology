/-
Orientations of bundles of rank zero.
-/
import Canon.Lemmas.Bordism.Higher.OrientationStructures.OrientedFrames
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Orientations of bundles of rank zero

An orientation of a bundle of rank zero is a locally constant sign. So it is a map to the space with
the two orientations of a point.

## Main results

* `HigherBord.exists_orientation_of_card_eq_two`: the discrete space with two points carries both
  orientations of a point.
* `HigherBord.exists_isomorphism_of_rank_zero`: an oriented bundle of rank zero is its pullback in
  exactly one way.
-/

open Bundle Module Set Topology

noncomputable section

namespace HigherBord

/-- A real vector space has two orientations. -/
theorem card_orientation {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    Nat.card (Orientation ℝ W (Fin (finrank ℝ W))) = 2 := by
  let o : Orientation ℝ W (Fin (finrank ℝ W)) := (finBasis ℝ W).orientation
  exact Nat.card_eq_two_iff.2 ⟨o, -o, Module.Ray.ne_neg_self o, eq_univ_of_forall fun o' =>
    Orientation.eq_or_eq_neg o' o (Fintype.card_fin _)⟩

variable {X : Type*} [TopologicalSpace X] {E : X → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin 0)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]

/-- The discrete space with two points carries the two orientations of a point. -/
theorem exists_orientation_of_card_eq_two [DiscreteTopology X] (hX : Nat.card X = 2) :
    ∃ (u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x))))
      (β : X ≃ Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))),
      IsContinuousOrientation (EuclideanSpace ℝ (Fin 0)) u ∧
        ∀ x (T : EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] E x), Orientation.congr T (β x) = u x := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :=
    Nat.finite_of_card_ne_zero (by rw [card_orientation]; omega)
  obtain ⟨β⟩ : Nonempty (X ≃ Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :=
    Finite.card_eq.1 (hX.trans card_orientation.symm)
  let T : ∀ x, EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] E x := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin 0)) E x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm
  have hT : ∀ x (T' : EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] E x), T' = T x := fun x T' =>
    LinearEquiv.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]
  refine ⟨fun x => Orientation.congr (T x) (β x), β, fun x => ⟨β x, {x}, T, isOpen_discrete _, rfl,
    ?_, fun v => continuousOn_singleton _ _⟩, fun x T' => by rw [hT x T']⟩
  rintro _ rfl
  rfl

variable {B F₁ : Type*} {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F₁ V)] [∀ b, TopologicalSpace (V b)] [FiberBundle F₁ V]
  [VectorBundle ℝ F₁ V] {w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))}

/-- An oriented bundle of rank zero has exactly one oriented isomorphism with a pullback from the
space of the two orientations of a point. -/
theorem exists_isomorphism_of_rank_zero [DiscreteTopology X] [Subsingleton F₁]
    (hw : IsContinuousOrientation F₁ w) {u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x)))}
    {β : X ≃ Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))}
    (hβ : ∀ x (T : EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] E x), Orientation.congr T (β x) = u x) :
    ∃ (f : B → X) (L : ∀ b, V b ≃ₗ[ℝ] E (f b)),
      Continuous (fun ξ : TotalSpace F₁ V =>
        (⟨f ξ.proj, L ξ.proj ξ.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin 0)) E)) ∧
      (∀ b, Orientation.congr (L b) (w b) = u (f b)) ∧
      ∀ b x (L' : V b ≃ₗ[ℝ] E x), Orientation.congr L' (w b) = u x →
        ∀ v, (⟨f b, L b v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 0)) E) = ⟨x, L' v⟩ := by
  have hV : ∀ b, Subsingleton (V b) := fun b => ((trivializationAt F₁ V b).linearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)).injective.subsingleton
  let T : ∀ x, EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] E x := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin 0)) E x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm
  have hE : ∀ x, Subsingleton (E x) := fun x => (T x).symm.injective.subsingleton
  let K : ∀ b, EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] V b := fun b => 0
  let f : B → X := fun b => β.symm (Orientation.congr (K b).symm (w b))
  have hf : ∀ b x, f b = x ↔ Orientation.congr (K b) (β x) = w b := fun b x => by
    rw [Equiv.symm_apply_eq, ← Orientation.congr_symm, Equiv.symm_apply_eq, eq_comm]
  have hzero : ∀ {Y : Type _} [TopologicalSpace Y] {g : Y → B}, Continuous g →
      Continuous fun y => (⟨g y, 0⟩ : TotalSpace F₁ V) := fun hg => by
    simpa using continuous_totalSpace_sum_smul (F := F₁) (E := V) (∅ : Finset ℕ) hg
      (c := fun _ _ => 0) (v := fun _ _ => 0) (by simp) (by simp)
  have hfc : Continuous f := continuous_discrete_rng.2 fun x => by
    have h1 := (hw.isClopen_setOf_congr_eq (x := id) (T := K) (fun v => ?_) (β x)).isOpen
    · convert h1 using 1
      ext b
      exact hf b x
    · exact (hzero continuous_id).congr fun b => congrArg (TotalSpace.mk b) (Subsingleton.elim _ _)
  refine ⟨f, fun b => (K b).symm.trans (T (f b)), ?_, fun b => ?_, fun b x L' hL' v => ?_⟩
  · refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 0)) (E := E) (∅ : Finset ℕ)
      (hfc.comp (FiberBundle.continuous_proj F₁ V)) (c := fun _ _ => 0) (v := fun _ _ => 0)
      (by simp) (by simp)).congr fun ξ => congrArg (TotalSpace.mk _) (Subsingleton.elim _ _)
  · rw [Orientation.congr_trans_apply, ← hβ, ← Orientation.congr_symm]
    exact congrArg _ (β.apply_symm_apply _).symm
  · obtain rfl : f b = x := (hf b x).2 ((Orientation.congr L').injective (by
      rw [← Orientation.congr_trans_apply, hβ, hL']))
    exact congrArg (TotalSpace.mk _) (Subsingleton.elim _ _)

end HigherBord
