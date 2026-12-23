/-
The maps of the diffeomorphisms of `n` circles which permute the circles.
-/
import Canon.Lemmas.Bordism.PureTensor
import Canon.Lemmas.Bordism.SumSplit
import Mathlib.GroupTheory.Perm.Sign

/-!
# Diffeomorphisms which permute the circles

Let `T` be a unitary topological quantum field theory in two dimensions.  A diffeomorphism `f`
of the disjoint union `(S¹)^{⊗n}` of `n` standard circles carries each circle onto a circle, so
it permutes the circles.  If `f` preserves orientation, its map `T.U f` permutes the factors of
the pure tensors in the same way.

## Main definitions and results

* `BordismB.circleIncl n i`: the `i`-th circle of `(S¹)^{⊗n}`.
* `BordismB.exists_perm_forall_circleIncl_mem_range`: every diffeomorphism of `(S¹)^{⊗n}`
  carries the `i`-th circle into the `σ i`-th circle, for a permutation `σ`, which is unique
  (`BordismB.perm_eq_of_forall_circleIncl_mem_range`).
* `BordismB.UnitarySurfaceTheory.U_pureTensor_of_forall_mem_range`: if `f` carries every circle
  into itself, then `T.U f` fixes the pure tensors.
* `BordismB.UnitarySurfaceTheory.exists_U_pureTensor_perm`: every permutation `σ` of the circles
  is realised by an orientation-preserving diffeomorphism whose map carries `x₁ ⊗ ⋯ ⊗ xₙ` to the
  pure tensor of `x ∘ σ⁻¹`.
* `BordismB.UnitarySurfaceTheory.U_pureTensor_of_perm`: if `f` carries the `i`-th circle into
  the `σ i`-th circle for all `i`, then `T.U f` carries the pure tensor of `x` to the pure tensor
  of `x ∘ σ⁻¹`.
* `BordismB.UnitarySurfaceTheory.exists_perm_U_pureTensor`: so the map of every
  orientation-preserving diffeomorphism of `(S¹)^{⊗n}` permutes the factors of the pure tensors.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The `i`-th circle of the disjoint union `(S¹)^{⊗n} = S¹ ⊔ (S¹ ⊔ (⋯ ⊔ ∅))` of `n` standard
circles. -/
def circleIncl : (n : ℕ) → Fin n → circle.carrier → (BraidRep.tensorPow circle n).carrier
  | 0 => fun i _ => i.elim0
  | n + 1 => fun i z =>
    Fin.cases (motive := fun _ => (BraidRep.tensorPow circle (n + 1)).carrier) (Sum.inl z)
      (fun j => Sum.inr (circleIncl n j z)) i

/-- The first circle of `n + 1` circles is the left summand of `S¹ ⊔ (S¹)^{⊗n}`. -/
theorem circleIncl_zero (n : ℕ) (z : circle.carrier) :
    circleIncl (n + 1) 0 z =
      (Sum.inl z : circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier) :=
  rfl

/-- The later circles of `n + 1` circles are the circles of the right summand of
`S¹ ⊔ (S¹)^{⊗n}`. -/
theorem circleIncl_succ (n : ℕ) (j : Fin n) (z : circle.carrier) :
    circleIncl (n + 1) j.succ z =
      (Sum.inr (circleIncl n j z) : circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier) :=
  rfl

/-- The inclusions of the circles of `n` circles are continuous. -/
theorem continuous_circleIncl : ∀ (n : ℕ) (i : Fin n), Continuous (circleIncl n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      exact continuous_inl (X := circle.carrier) (Y := (BraidRep.tensorPow circle n).carrier)
    | succ j =>
      exact (continuous_inr (X := circle.carrier)
        (Y := (BraidRep.tensorPow circle n).carrier)).comp (continuous_circleIncl n j)

/-- Different circles of `n` circles are disjoint. -/
theorem eq_of_circleIncl_eq : ∀ {n : ℕ} {i j : Fin n} {z w : circle.carrier},
    circleIncl n i z = circleIncl n j w → i = j
  | 0, i, _, _, _, _ => i.elim0
  | n + 1, i, j, z, w, h => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (Sum.inl_ne_inr h).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Sum.inr_ne_inl h).elim
      | succ j => exact congrArg Fin.succ (eq_of_circleIncl_eq (Sum.inr_injective h))

/-- Every point of `n` circles lies on one of the circles. -/
theorem exists_circleIncl_eq : ∀ {n : ℕ} (p : (BraidRep.tensorPow circle n).carrier),
    ∃ i z, circleIncl n i z = p
  | 0, p => (IsEmpty.false (α := (empty 1).carrier) p).elim
  | n + 1, p => by
    obtain z | q : circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier := p
    · exact ⟨0, z, rfl⟩
    · obtain ⟨j, z, rfl⟩ := exists_circleIncl_eq q
      exact ⟨j.succ, z, rfl⟩

/-- Each circle of `n` circles is an open subset. -/
theorem isOpen_range_circleIncl : ∀ (n : ℕ) (i : Fin n), IsOpen (range (circleIncl n i))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      exact isOpen_range_inl (X := circle.carrier) (Y := (BraidRep.tensorPow circle n).carrier)
    | succ j =>
      have e : range (circleIncl (n + 1) j.succ) =
          (Sum.inr : (BraidRep.tensorPow circle n).carrier →
            circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier) '' range (circleIncl n j) := by
        rw [← range_comp]
        rfl
      rw [e]
      exact isOpenMap_inr _ (isOpen_range_circleIncl n j)

/-- Each circle of `n` circles is an open and closed subset. -/
theorem isClopen_range_circleIncl (n : ℕ) (i : Fin n) : IsClopen (range (circleIncl n i)) := by
  refine ⟨⟨?_⟩, isOpen_range_circleIncl n i⟩
  have e : (range (circleIncl n i))ᶜ = ⋃ j, ⋃ (_ : j ≠ i), range (circleIncl n j) := by
    ext p
    simp only [mem_compl_iff, mem_range, not_exists, mem_iUnion, exists_prop]
    constructor
    · intro hp
      obtain ⟨j, z, rfl⟩ := exists_circleIncl_eq p
      exact ⟨j, fun hji => hp z (hji ▸ rfl), z, rfl⟩
    · rintro ⟨j, hji, z, rfl⟩ w hw
      exact hji (eq_of_circleIncl_eq hw).symm
  rw [e]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_range_circleIncl n j

/-- A continuous map from `n` circles to themselves carries each circle into one circle. -/
theorem exists_forall_circleIncl_mem_range {n : ℕ}
    {f : (BraidRep.tensorPow circle n).carrier → (BraidRep.tensorPow circle n).carrier}
    (hf : Continuous f) (i : Fin n) : ∃ j, ∀ z, f (circleIncl n i z) ∈ range (circleIncl n j) := by
  have hc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨z₀⟩ := hc.toNonempty
  obtain ⟨j, w, hw⟩ := exists_circleIncl_eq (f (circleIncl n i z₀))
  exact ⟨j, fun z => (isPreconnected_range (hf.comp (continuous_circleIncl n i))).subset_isClopen
    (isClopen_range_circleIncl n j) ⟨_, mem_range_self z₀, w, hw⟩ (mem_range_self z)⟩

/-- **Every diffeomorphism of `n` circles permutes the circles**: there is a permutation `σ`
such that it carries the `i`-th circle into the `σ i`-th circle for all `i`. -/
theorem exists_perm_forall_circleIncl_mem_range {n : ℕ}
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i z, f (circleIncl n i z) ∈ range (circleIncl n (σ i)) := by
  have hc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨z₀⟩ := hc.toNonempty
  choose σ hσ using exists_forall_circleIncl_mem_range f.continuous
  choose τ hτ using exists_forall_circleIncl_mem_range f.symm.continuous
  have hτσ : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨w, hw⟩ := hσ i z₀
    obtain ⟨w', hw'⟩ := hτ (σ i) w
    rw [hw, f.symm_apply_apply] at hw'
    exact eq_of_circleIncl_eq hw'
  have hστ : ∀ j, σ (τ j) = j := fun j => by
    obtain ⟨w, hw⟩ := hτ j z₀
    obtain ⟨w', hw'⟩ := hσ (τ j) w
    rw [hw, f.apply_symm_apply] at hw'
    exact eq_of_circleIncl_eq hw'
  exact ⟨⟨σ, τ, hτσ, hστ⟩, hσ⟩

/-- The permutation of the circles of a map of `n` circles is unique. -/
theorem perm_eq_of_forall_circleIncl_mem_range {n : ℕ}
    {f : (BraidRep.tensorPow circle n).carrier → (BraidRep.tensorPow circle n).carrier}
    {σ τ : Equiv.Perm (Fin n)} (hσ : ∀ i z, f (circleIncl n i z) ∈ range (circleIncl n (σ i)))
    (hτ : ∀ i z, f (circleIncl n i z) ∈ range (circleIncl n (τ i))) : σ = τ := by
  have hc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨z₀⟩ := hc.toNonempty
  ext i
  obtain ⟨w, hw⟩ := hσ i z₀
  obtain ⟨w', hw'⟩ := hτ i z₀
  rw [eq_of_circleIncl_eq (hw.trans hw'.symm)]

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- The map of an orientation-preserving diffeomorphism of `n` circles which carries every
circle into itself fixes the pure tensors. -/
theorem U_pureTensor_of_forall_mem_range : ∀ {n : ℕ}
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f)
    (_ : ∀ i z, f (circleIncl n i z) ∈ range (circleIncl n i)) (x : Fin n → T.H circle),
    T.U f hf (T.pureTensor x) = T.pureTensor x
  | 0, f, hf, _, x => by
    have e : f = Diffeomorph.refl (𝓡 1) (BraidRep.tensorPow circle 0).carrier ∞ := by
      ext a
      exact (IsEmpty.false (α := (empty 1).carrier) a).elim
    rw [T.U_congr hf (preserves_refl _) e, T.U_refl]
  | n + 1, f, hf, h, x => by
    have hc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
    obtain ⟨z₀⟩ := hc.toNonempty
    have h₀ : f (Sum.inl z₀) ∈ range (Sum.inl :
        circle.carrier → circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier) := by
      obtain ⟨w, hw⟩ := h 0 z₀
      rw [circleIncl_zero, circleIncl_zero] at hw
      exact ⟨w, hw⟩
    obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := exists_sumCongr_of_mem_range_inl (M := circle)
      (N := BraidRep.tensorPow circle n) (M' := circle) (N' := BraidRep.tensorPow circle n) f hf h₀
    have h₂ : ∀ j z, f₂ (circleIncl n j z) ∈ range (circleIncl n j) := by
      intro j z
      obtain ⟨w, hw⟩ := h j.succ z
      rw [circleIncl_succ, circleIncl_succ] at hw
      exact ⟨w, Sum.inr_injective hw⟩
    change T.U (sumCongr f₁ f₂) (preserves_sumCongr hf₁ hf₂)
      (T.tensor circle (BraidRep.tensorPow circle n) (x 0 ⊗ₜ[ℂ] T.pureTensor (Fin.tail x))) =
      T.tensor circle (BraidRep.tensorPow circle n) (x 0 ⊗ₜ[ℂ] T.pureTensor (Fin.tail x))
    rw [T.U_sumCongr f₁ hf₁ f₂ hf₂, T.U_circle, U_pureTensor_of_forall_mem_range f₂ hf₂ h₂]

/-- The exchange of two neighbouring circles of `n + 1` circles is realised by an
orientation-preserving diffeomorphism whose map exchanges the corresponding factors of the pure
tensors. -/
theorem exists_U_pureTensor_swap : ∀ (n : ℕ) (i : Fin n),
    ∃ (g : (BraidRep.tensorPow circle (n + 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle (n + 1)).carrier)
      (hg : (BraidRep.tensorPow circle (n + 1)).orientation.Preserves
        (BraidRep.tensorPow circle (n + 1)).orientation g),
      (∀ j z, g (circleIncl (n + 1) j z) ∈
        range (circleIncl (n + 1) (Equiv.swap i.castSucc i.succ j))) ∧
      ∀ x : Fin (n + 1) → T.H circle,
        T.U g hg (T.pureTensor x) = T.pureTensor (x ∘ Equiv.swap i.castSucc i.succ)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨sumSwapFirst circle (BraidRep.tensorPow circle n),
        preserves_sumSwapFirst circle (BraidRep.tensorPow circle n), fun j z => ?_, fun x => ?_⟩
      · induction j using Fin.cases with
        | zero =>
          exact ⟨z, by
            rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Equiv.swap_apply_left]
            rfl⟩
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            exact ⟨z, by
              rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
              rfl⟩
          | succ j =>
            exact ⟨z, by
              rw [Fin.castSucc_zero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
                (fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e))]
              rfl⟩
      · have e₀ : (x ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) 0 = x 1 := by
          rw [Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
            Equiv.swap_apply_left]
        have e₁ : (x ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) 1 = x 0 := by
          rw [Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
            Equiv.swap_apply_right]
        have e₂ : Fin.tail (Fin.tail
            (x ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ)) =
            Fin.tail (Fin.tail x) := by
          funext k
          change x (Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ k.succ.succ) =
            x k.succ.succ
          rw [Fin.castSucc_zero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e))]
        change T.U (sumSwapFirst circle (BraidRep.tensorPow circle n))
            (preserves_sumSwapFirst circle (BraidRep.tensorPow circle n))
            (T.tensor circle (circle.sum (BraidRep.tensorPow circle n)) (x 0 ⊗ₜ[ℂ]
              T.tensor circle (BraidRep.tensorPow circle n)
                (x 1 ⊗ₜ[ℂ] T.pureTensor (Fin.tail (Fin.tail x))))) =
          T.tensor circle (circle.sum (BraidRep.tensorPow circle n))
            ((x ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) 0 ⊗ₜ[ℂ]
              T.tensor circle (BraidRep.tensorPow circle n)
                ((x ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) 1 ⊗ₜ[ℂ]
                  T.pureTensor (Fin.tail (Fin.tail
                    (x ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ)))))
        rw [T.U_sumSwapFirst, e₀, e₁, e₂]
    | succ i =>
      obtain ⟨g, hg, hg₁, hg₂⟩ := exists_U_pureTensor_swap n i
      have es : ∀ k : Fin (n + 1), Equiv.swap i.succ.castSucc i.succ.succ k.succ =
          (Equiv.swap i.castSucc i.succ k).succ := fun k => by
        rw [← Fin.succ_castSucc]
        exact (Fin.succ_injective _).swap_apply _ _ _
      have e0 : Equiv.swap i.succ.castSucc i.succ.succ 0 = 0 := by
        rw [← Fin.succ_castSucc]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      refine ⟨sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) g,
        preserves_sumCongr (preserves_refl circle) hg, fun j z => ?_, fun x => ?_⟩
      · induction j using Fin.cases with
        | zero =>
          exact ⟨z, by
            rw [e0]
            rfl⟩
        | succ j =>
          obtain ⟨w, hw⟩ := hg₁ j z
          exact ⟨w, by
            rw [es]
            exact congrArg Sum.inr hw⟩
      · have e₀ : (x ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = x 0 := by
          rw [Function.comp_apply, e0]
        have e₁ : Fin.tail (x ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
            Fin.tail x ∘ Equiv.swap i.castSucc i.succ := by
          funext k
          change x (Equiv.swap i.succ.castSucc i.succ.succ k.succ) =
            x (Equiv.swap i.castSucc i.succ k).succ
          rw [es]
        change T.U (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) g)
            (preserves_sumCongr (preserves_refl circle) hg)
            (T.tensor circle (BraidRep.tensorPow circle (n + 1))
              (x 0 ⊗ₜ[ℂ] T.pureTensor (Fin.tail x))) =
          T.tensor circle (BraidRep.tensorPow circle (n + 1))
            ((x ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 ⊗ₜ[ℂ]
              T.pureTensor (Fin.tail (x ∘ Equiv.swap i.succ.castSucc i.succ.succ)))
        rw [T.U_sumCongr _ (preserves_refl circle) g hg, T.U_refl, hg₂, e₀, e₁]

/-- Every permutation `σ` of the circles of `n` circles is realised by an orientation-preserving
diffeomorphism, whose map carries the pure tensor of `x` to the pure tensor of `x ∘ σ⁻¹`. -/
theorem exists_U_pureTensor_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∃ (g : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle n).carrier)
      (hg : (BraidRep.tensorPow circle n).orientation.Preserves
        (BraidRep.tensorPow circle n).orientation g),
      (∀ j z, g (circleIncl n j z) ∈ range (circleIncl n (σ j))) ∧
      ∀ x : Fin n → T.H circle, T.U g hg (T.pureTensor x) = T.pureTensor (x ∘ σ.symm) := by
  have one : ∃ (g : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle n).carrier)
      (hg : (BraidRep.tensorPow circle n).orientation.Preserves
        (BraidRep.tensorPow circle n).orientation g),
      (∀ j z, g (circleIncl n j z) ∈ range (circleIncl n ((1 : Equiv.Perm (Fin n)) j))) ∧
      ∀ x : Fin n → T.H circle,
        T.U g hg (T.pureTensor x) = T.pureTensor (x ∘ (1 : Equiv.Perm (Fin n)).symm) :=
    ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, fun j z => ⟨z, rfl⟩, fun x => T.U_refl _ _⟩
  cases n with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact one
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      rw [Equiv.symm_swap]
      exact T.exists_U_pureTensor_swap n i
    | one => exact one
    | mul a b _ _ iha ihb =>
      obtain ⟨ga, hga, ha₁, ha₂⟩ := iha
      obtain ⟨gb, hgb, hb₁, hb₂⟩ := ihb
      refine ⟨gb.trans ga, preserves_trans hgb hga, fun j z => ?_, fun x => ?_⟩
      · obtain ⟨w, hw⟩ := hb₁ j z
        obtain ⟨w', hw'⟩ := ha₁ (b j) w
        exact ⟨w', by
          rw [Equiv.Perm.mul_apply, hw', hw]
          rfl⟩
      · rw [T.U_trans gb hgb ga hga, hb₂, ha₂]
        rfl

/-- **The map of a diffeomorphism which permutes the circles permutes the factors.**  If an
orientation-preserving diffeomorphism `f` of `n` standard circles carries the `i`-th circle into
the `σ i`-th circle for every `i`, then its map carries the pure tensor `x₁ ⊗ ⋯ ⊗ xₙ` to the pure
tensor of `x ∘ σ⁻¹`. -/
theorem U_pureTensor_of_perm {n : ℕ}
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i z, f (circleIncl n i z) ∈ range (circleIncl n (σ i)))
    (x : Fin n → T.H circle) : T.U f hf (T.pureTensor x) = T.pureTensor (x ∘ σ.symm) := by
  obtain ⟨g, hg, hg₁, hg₂⟩ := T.exists_U_pureTensor_perm n σ⁻¹
  have key := T.U_pureTensor_of_forall_mem_range (f.trans g) (preserves_trans hf hg)
    (fun i z => by
      obtain ⟨w, hw⟩ := h i z
      obtain ⟨w', hw'⟩ := hg₁ (σ i) w
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hw'
      exact ⟨w', by
        rw [hw', hw]
        rfl⟩) x
  rw [T.U_trans f hf g hg] at key
  refine (T.U g hg).injective (key.trans ?_)
  rw [hg₂]
  congr 1
  funext k
  change x k = x (σ.symm (σ⁻¹.symm k))
  rw [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- **The map of every orientation-preserving diffeomorphism of `n` circles permutes the
factors of the pure tensors**, by the permutation by which the diffeomorphism permutes the
circles. -/
theorem exists_perm_U_pureTensor {n : ℕ}
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i z, f (circleIncl n i z) ∈ range (circleIncl n (σ i))) ∧
      ∀ x : Fin n → T.H circle, T.U f hf (T.pureTensor x) = T.pureTensor (x ∘ σ.symm) := by
  obtain ⟨σ, hσ⟩ := exists_perm_forall_circleIncl_mem_range f
  exact ⟨σ, hσ, T.U_pureTensor_of_perm f hf σ hσ⟩

end UnitarySurfaceTheory

end BordismB
