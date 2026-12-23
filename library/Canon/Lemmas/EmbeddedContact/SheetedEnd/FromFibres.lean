/-
Functions with several values from their sets of values.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Fibres

/-!
# Functions with several values from sets

Finite subsets of the plane over the points of a cylinder that consist of smooth sheets near each
point, off this point, are the sets of values of a function with several values.

## Main definition

* `EmbeddedContact.Ends.slopes A x z`: the possible derivatives at a value.

## Main result

* `EmbeddedContact.Ends.exists_isSheetedOn_of_isSheetsAt`
-/

open Filter Topology Function Set

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {A : ℝ × ℝ → Set ℂ} {x : ℝ × ℝ}

/-- The derivatives at `x` of the functions with values in the sets `A` that take the value `z`. -/
def slopes (A : ℝ × ℝ → Set ℂ) (x : ℝ × ℝ) (z : ℂ) : Set (ℝ × ℝ →L[ℝ] ℂ) :=
  {L | ∃ g : ℝ × ℝ → ℂ, HasFDerivAt g L x ∧ g x = z ∧ ∀ᶠ x' in 𝓝 x, g x' ∈ A x'}

/-- The derivatives do not change under translations that keep the sets. -/
theorem slopes_add_subset {v : ℝ × ℝ} (h : ∀ x, A (x + v) = A x) (z : ℂ) :
    slopes A (x + v) z ⊆ slopes A x z := by
  rintro L ⟨g, h1, h2, h3⟩
  refine ⟨fun x => g (x + v), (hasFDerivAt_comp_add_right v).2 h1, h2, ?_⟩
  have h4 : Tendsto (fun x => x + v) (𝓝 x) (𝓝 (x + v)) := (continuous_add_const v).tendsto x
  exact (h4.eventually h3).mono fun x' h5 => h x' ▸ h5

/-- **The derivative at a value** of different sheets. -/
theorem slopes_eq {ι : Type*} [Finite ι] {f : ι → ℝ × ℝ → ℂ} (h1 : Injective fun i => f i x)
    (h2 : ∀ i, DifferentiableAt ℝ (f i) x) (h3 : ∀ᶠ x' in 𝓝 x, A x' = range fun i => f i x')
    (i : ι) : slopes A x (f i x) = {fderiv ℝ (f i) x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨f i, (h2 i).hasFDerivAt, rfl,
    h3.mono fun x' h4 => h4 ▸ mem_range_self i⟩)
  rintro L ⟨g, h4, h5, h6⟩
  have h7 : ∀ᶠ x' in 𝓝 x, ∀ j, j ≠ i → f j x' ≠ g x' := by
    refine eventually_all.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact .of_forall fun _ h => absurd rfl h
    · have h8 : f j x - g x ≠ 0 := sub_ne_zero.2 (by rw [h5]; exact fun h => hj (h1 h))
      exact (((h2 j).continuousAt.sub h4.continuousAt).eventually_ne h8).mono fun x' h9 _ =>
        sub_ne_zero.1 h9
  have h8 : g =ᶠ[𝓝 x] f i := by
    filter_upwards [h3, h6, h7] with x' h9 h10 h11
    rw [h9] at h10
    obtain ⟨j, h12⟩ := h10
    obtain rfl : j = i := by_contra fun h => h11 j h h12
    exact h12.symm
  rw [mem_singleton_iff, ← h8.fderiv_eq, h4.fderiv]

/-- Different sheets are different nearby. -/
theorem eventually_injective_of_continuousAt {ι : Type*} [Finite ι] {f : ι → ℝ × ℝ → ℂ}
    (h1 : Injective fun i => f i x) (h2 : ∀ i, ContinuousAt (f i) x) :
    ∀ᶠ x' in 𝓝 x, Injective fun i => f i x' := by
  have h3 : ∀ᶠ x' in 𝓝 x, ∀ i j, i ≠ j → f i x' ≠ f j x' := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact .of_forall fun _ h => absurd rfl h
    · exact (((h2 i).sub (h2 j)).eventually_ne (sub_ne_zero.2 fun h => hij (h1 h))).mono
        fun x' h4 _ => sub_ne_zero.1 h4
  exact h3.mono fun x' h4 i j h5 => by_contra fun h6 => h4 i j h6 h5

/-- The number of values near a point with different sheets. -/
theorem IsSheetsAt.eventually_ncard {l : ℕ} {f : Fin l → ℝ × ℝ → ℂ} (h : IsSheetsAt K A x f) :
    ∀ᶠ x' in 𝓝 x, (A x').ncard = l := by
  filter_upwards [h.eventually_eq, eventually_injective_of_continuousAt h.injective
    fun i => (h.contDiffAt i).continuousAt] with x' h1 h2
  rw [h1, ← image_univ, ncard_image_of_injective _ h2, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable {S : Set ℝ} {l : ℝ × ℝ → ℕ} {B : ℝ × ℝ → ℝ}

/-- **The number of sheets** is constant. -/
theorem exists_eq_of_isSheetsAt (hS : IsOpen S) (hSc : IsPreconnected S)
    (hs : ∀ x₀ : ℝ × ℝ, x₀.1 ∈ S → ∀ᶠ x in 𝓝 x₀, x ≠ x₀ →
      ∃ f : Fin (l x₀) → ℝ × ℝ → ℂ, IsSheetsAt K A x f) :
    ∃ n, ∀ x : ℝ × ℝ, x.1 ∈ S → l x = n := by
  have h1 (x₀ : ℝ × ℝ) (hx : x₀.1 ∈ S) : ∀ᶠ x in 𝓝 x₀, l x = l x₀ := by
    filter_upwards [hs x₀ hx, (hS.preimage continuous_fst).mem_nhds hx] with x h2 h3
    rcases eq_or_ne x x₀ with rfl | hxx
    · rfl
    obtain ⟨f, hf⟩ := h2 hxx
    obtain ⟨x', ⟨h4, h5⟩, h6⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      ((hs x h3).and hf.eventually_ncard.eventually_nhds)).and self_mem_nhdsWithin).exists
        (f := 𝓝[≠] x)
    obtain ⟨g, hg⟩ := h4 h6
    rw [← hg.eventually_ncard.self_of_nhds, h5.self_of_nhds]
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  · refine ⟨l (s, 0), fun x hx => (hSc.prod isPreconnected_univ).constant (f := l)
      (fun x₀ hx₀ => ?_) (show x ∈ S ×ˢ (univ : Set ℝ) from ⟨hx, trivial⟩) ⟨hs, trivial⟩⟩
    exact ((tendsto_const_nhds (x := l x₀)).congr' ((h1 x₀ hx₀.1).mono fun _ h => h.symm)).mono_left
      nhdsWithin_le_nhds

/-- A finite set is the range of a function on any number of points that is large enough. -/
theorem exists_range_eq {F : Set ℂ} {n : ℕ} (h1 : F.Finite) (h2 : F.ncard ≤ n)
    (h3 : F = ∅ → n = 0) : ∃ g : Fin n → ℂ, range g = F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · obtain rfl := h3 rfl
    exact ⟨Fin.elim0, range_eq_empty _⟩
  · have := h1.fintype
    have := hF.to_subtype
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := F) (β := Fin n) (by
      rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    exact ⟨Subtype.val ∘ invFun e, by
      rw [range_comp, (invFun_surjective e.injective).range_eq, image_univ, Subtype.range_coe]⟩

/-- **Functions with several values** from their sets of values. -/
theorem exists_isSheetedOn_of_isSheetsAt (hS : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ s t, A (s, t + 1) = A (s, t))
    (hfin : ∀ x : ℝ × ℝ, x.1 ∈ S → (A x).Finite ∧ (A x).ncard ≤ l x ∧ (A x = ∅ → l x = 0))
    (hε : ∀ (x : ℝ × ℝ) (ε : ℝ), x.1 ∈ S → 0 < ε →
      ∀ᶠ x' in 𝓝 x, ∀ z' ∈ A x', ∃ z ∈ A x, ‖z' - z‖ < ε)
    (hs : ∀ x₀ : ℝ × ℝ, x₀.1 ∈ S → ∀ᶠ x in 𝓝 x₀, x ≠ x₀ ∨ (A x₀).ncard = l x₀ →
      ∃ f : Fin (l x₀) → ℝ × ℝ → ℂ, IsSheetsAt K A x f ∧
        (x ≠ x₀ → ∀ i, ‖fderiv ℝ (f i) x‖ ≤ B x₀ * ‖x - x₀‖ ^ ((l x₀ : ℝ)⁻¹ - 1))) :
    ∃ (n : ℕ) (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ),
      IsSheetedOn K S y y' ∧ ∀ x : ℝ × ℝ, x.1 ∈ S → A x = range (y x) ∧ l x = n := by
  obtain ⟨n, hn⟩ := exists_eq_of_isSheetsAt (l := l) (A := A) (K := K) hS hSc fun x₀ hx₀ =>
    (hs x₀ hx₀).mono fun x hx hxx => (hx (Or.inl hxx)).imp fun f hf => hf.1
  have hs' (x₀ : ℝ × ℝ) (hx₀ : x₀.1 ∈ S) : ∀ᶠ x in 𝓝 x₀, x ≠ x₀ ∨ (A x₀).ncard = n →
      ∃ f : Fin n → ℝ × ℝ → ℂ, IsSheetsAt K A x f ∧
        (x ≠ x₀ → ∀ i, ‖fderiv ℝ (f i) x‖ ≤ B x₀ * ‖x - x₀‖ ^ ((n : ℝ)⁻¹ - 1)) := by
    have h1 := hs x₀ hx₀
    rwa [hn x₀ hx₀] at h1
  -- the values and the derivatives
  let G (F : Set ℂ) : Fin n → ℂ := open Classical in
    if h : ∃ g : Fin n → ℂ, range g = F then h.choose else 0
  let y (x : ℝ × ℝ) : Fin n → ℂ := G (A x)
  have hy {x : ℝ × ℝ} (hx : x.1 ∈ S) : range (y x) = A x := by
    obtain ⟨h1, h2, h3⟩ := hfin x hx
    rw [hn x hx] at h2 h3
    have h4 := exists_range_eq h1 h2 h3
    simp only [y, G, dif_pos h4]
    exact h4.choose_spec
  let D (L : Set (ℝ × ℝ →L[ℝ] ℂ)) : ℝ × ℝ →L[ℝ] ℂ := open Classical in
    if h : L.Nonempty then h.some else 0
  let y' (x : ℝ × ℝ) (i : Fin n) : ℝ × ℝ →L[ℝ] ℂ := D (slopes A x (y x i))
  have hy' {x : ℝ × ℝ} {f : Fin n → ℝ × ℝ → ℂ} (h1 : Injective fun i => f i x)
      (h2 : ∀ i, DifferentiableAt ℝ (f i) x) (h3 : ∀ᶠ x' in 𝓝 x, A x' = range fun i => f i x')
      {i j : Fin n} (h : f j x = y x i) : y' x i = fderiv ℝ (f j) x := by
    have h4 : slopes A x (y x i) = {fderiv ℝ (f j) x} := h ▸ slopes_eq h1 h2 h3 j
    have h5 : (slopes A x (y x i)).Nonempty := h4 ▸ singleton_nonempty _
    simp only [y', D, dif_pos h5]
    exact h4.subset h5.some_mem
  have hinj {x : ℝ × ℝ} (hx : x.1 ∈ S) : Injective (y x) ↔ (A x).ncard = n := by
    rw [← hy hx, ← image_univ, ← injOn_univ, ← ncard_image_iff finite_univ, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨n, y, y', ⟨fun s t => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx h => ?_, fun x i hx h => ?_,
    fun x ε hx h => ?_, fun x hx => ⟨B x, ?_⟩⟩, fun x hx => ⟨(hy hx).symm, hn x hx⟩⟩
  · simp only [y, hA]
  · have h1 (x : ℝ × ℝ) : A (x + (0, 1)) = A x := by
      rw [show x + (0, 1) = (x.1, x.2 + 1) from Prod.ext (add_zero _) rfl, hA]
    have h2 (x : ℝ × ℝ) : A (x + (0, -1)) = A x := by
      rw [← h1 (x + (0, -1)), add_assoc]
      simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    have h3 (z : ℂ) : slopes A (s, t + 1) z = slopes A (s, t) z := by
      refine Subset.antisymm ?_ ?_
      · simpa using slopes_add_subset (x := (s, t)) h1 z
      · simpa using slopes_add_subset (x := (s, t + 1)) h2 z
    funext i
    simp only [y', y, hA, h3]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hs' x hx), self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hS.preimage continuous_fst).mem_nhds hx)] with x' h1 h2 h3
    obtain ⟨f, hf, -⟩ := h1 (Or.inl h2)
    exact (hinj h3).2 hf.eventually_ncard.self_of_nhds
  · obtain ⟨f, hf, -⟩ := (hs' x hx).self_of_nhds (Or.inr ((hinj hx).1 h))
    refine ⟨f, hf.contDiffAt, ?_⟩
    have h1 : ∀ᶠ x' in 𝓝 x, ∀ i, DifferentiableAt ℝ (f i) x' := eventually_all.2 fun i =>
      (((hf.contDiffAt i).of_le (m := 1) (by simp)).eventually (by simp)).mono fun x' h2 =>
        h2.differentiableAt one_ne_zero
    filter_upwards [h1, hf.eventually_eq.eventually_nhds, (hS.preimage continuous_fst).mem_nhds hx,
      eventually_injective_of_continuousAt hf.injective fun i => (hf.contDiffAt i).continuousAt]
      with x' h2 h3 h4 h5
    have h6 : Injective (y x') := (hinj h4).2 (by
      rw [h3.self_of_nhds, ← image_univ, ncard_image_of_injective _ h5, ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin])
    have h7 : range (fun i => f i x') = range (y x') := by rw [hy h4, h3.self_of_nhds]
    let σ : Equiv.Perm (Fin n) := (Equiv.ofInjective _ h5).trans
      ((Equiv.setCongr h7).trans (Equiv.ofInjective _ h6).symm)
    have h8 (i : Fin n) : y x' (σ i) = f i x' := by
      simp [σ, Equiv.apply_ofInjective_symm h6]
    exact ⟨σ, fun i => ⟨h8 i, hy' h5 h2 h3 (h8 i).symm⟩⟩
  · obtain ⟨f, hf, -⟩ := (hs' x hx).self_of_nhds (Or.inr ((hinj hx).1 h))
    obtain ⟨j, hj⟩ : y x i ∈ range fun i => f i x := by
      rw [← hf.eventually_eq.self_of_nhds, ← hy hx]
      exact mem_range_self i
    rw [hy' hf.injective (fun i => (hf.contDiffAt i).differentiableAt (by simp))
      hf.eventually_eq hj, ← hj]
    exact hf.isComplexSlope j
  · filter_upwards [hε x ε hx h, (hS.preimage continuous_fst).mem_nhds hx] with x' h1 h2 i
    obtain ⟨z, hz, h3⟩ := h1 (y x' i) (hy h2 ▸ mem_range_self i)
    rw [← hy hx] at hz
    obtain ⟨j, rfl⟩ := hz
    exact ⟨j, h3⟩
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hs' x hx), self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hS.preimage continuous_fst).mem_nhds hx)] with x' h1 h2 h3 i
    obtain ⟨f, hf, h4⟩ := h1 (Or.inl h2)
    obtain ⟨j, hj⟩ : y x' i ∈ range fun i => f i x' := by
      rw [← hf.eventually_eq.self_of_nhds, ← hy h3]
      exact mem_range_self i
    rw [hy' hf.injective (fun i => (hf.contDiffAt i).differentiableAt (by simp))
      hf.eventually_eq hj]
    exact h4 h2 j

end EmbeddedContact.Ends
