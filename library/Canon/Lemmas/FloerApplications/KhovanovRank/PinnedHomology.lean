/-
Lemmas only: free homology passes to the quotient by a regular element.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CliffordKoszul
import Mathlib.RingTheory.Ideal.Maps

/-!
# Free homology modulo a regular element

Let `π : R → R'` be surjective with kernel the multiples of `y`, where `y` is regular on `R` and
modulo `P`.  If a square-zero matrix has free homology over `R ⧸ P`, its image has free homology
over `R' ⧸ π P`, on the images of the cycles (`FarFloer.KhovanovRank.HasFreeHomology.map`).
-/

open Matrix

namespace FarFloer.KhovanovRank

variable {R R' : Type*} [CommRing R] [CommRing R'] {α ι : Type*} [Fintype α] [Fintype ι]
  {M : Matrix α α R} {P : Ideal R} {g : ι → α → R} (π : R →+* R') {y : R}

/-- **Free homology modulo a regular element.** -/
theorem HasFreeHomology.map (h : HasFreeHomology M.vecMulLinear P g) (hM : M * M = 0)
    (hπ : Function.Surjective π) (hker : ∀ r, π r = 0 ↔ y ∣ r) (hy : ∀ r, y * r = 0 → r = 0)
    (hP : ∀ r, y * r ∈ P → r ∈ P) :
    HasFreeHomology (M.map π).vecMulLinear (P.map π) fun i => π ∘ g i := by
  have hπM : ∀ v : α → R, (M.map π).vecMulLinear (π ∘ v) = π ∘ M.vecMulLinear v := fun v =>
    funext fun a => by simpa using (RingHom.map_vecMul π M v a).symm
  have hπv : ∀ v : α → R, π ∘ v = 0 ↔ ∃ u, v = y • u := fun v => by
    refine ⟨fun hv => ?_, ?_⟩
    · choose u hu using fun a => (hker (v a)).1 (congrFun hv a)
      exact ⟨u, funext fun a => by simp [hu a]⟩
    · rintro ⟨u, rfl⟩
      exact funext fun a => by simp [(hker y).2 dvd_rfl]
  have hreg : ∀ v : α → R, y • v = 0 → v = 0 := fun v hv =>
    funext fun a => hy _ (by simpa using congrFun hv a)
  have hdd : ∀ v : α → R, M.vecMulLinear (M.vecMulLinear v) = 0 := fun v => by
    simp [Matrix.vecMul_vecMul, hM]
  have hcomb : ∀ r : ι → R, π ∘ (∑ i, r i • g i) = ∑ i, π (r i) • (π ∘ g i) := fun r =>
    funext fun a => by simp [Finset.sum_apply, map_sum]
  refine ⟨fun i => by rw [hπM, h.cycle]; exact funext fun _ => map_zero π, fun v' hv' => ?_,
    fun r' => ?_⟩
  · obtain ⟨v, rfl⟩ : ∃ v : α → R, π ∘ v = v' := hπ.comp_left v'
    rw [hπM, hπv] at hv'
    obtain ⟨u, hu⟩ := hv'
    obtain ⟨r, x, hx⟩ := h.gen u (hreg _ (by rw [← map_smul, ← hu, hdd]))
    -- a multiple by `y` of the class of `u` is zero
    have hr : ∀ i, r i ∈ P := by
      refine fun i => hP _ ((h.boundary_iff fun i => y * r i).1 ⟨v - y • x, ?_⟩ i)
      rw [map_sub, map_smul, hu, hx, smul_sub, sub_sub_cancel, Finset.smul_sum]
      simp_rw [mul_smul]
    obtain ⟨b, hb⟩ := (h.boundary_iff r).2 hr
    obtain ⟨s, c, hc⟩ := h.gen (v - y • (x + b))
      (by rw [map_sub, map_smul, map_add, hu, hx, hb, sub_add_cancel, sub_self])
    refine ⟨π ∘ s, π ∘ c, ?_⟩
    rw [hπM, hc]
    simp only [Function.comp_apply, ← hcomb]
    exact funext fun a => by simp [(hker y).2 dvd_rfl]
  · constructor
    · rintro ⟨c', hc'⟩
      obtain ⟨c, rfl⟩ : ∃ c : α → R, π ∘ c = c' := hπ.comp_left c'
      choose r hr using fun i => hπ (r' i)
      simp_rw [← hr] at hc' ⊢
      rw [hπM, ← hcomb] at hc'
      obtain ⟨u, hu⟩ := (hπv (M.vecMulLinear c - ∑ i, r i • g i)).1
        (funext fun a => by simpa [sub_eq_zero] using congrFun hc' a)
      obtain ⟨s, x, hx⟩ := h.gen u (hreg _ (by
        rw [← map_smul, ← hu, map_sub, hdd, map_sum]
        simp [h.cycle]))
      intro i
      have key : r i + y * s i ∈ P := by
        refine (h.boundary_iff fun i => r i + y * s i).1 ⟨c - y • x, ?_⟩ i
        rw [map_sub, map_smul, hx]
        simp_rw [add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub, ← hu]
        abel
      have hmem := Ideal.mem_map_of_mem π key
      rwa [map_add, map_mul, (hker y).2 dvd_rfl, zero_mul, add_zero] at hmem
    · intro hr
      choose p hp hpr using fun i => (Ideal.mem_map_iff_of_surjective π hπ).1 (hr i)
      obtain ⟨c, hc⟩ := (h.boundary_iff p).2 hp
      exact ⟨π ∘ c, by rw [hπM, hc, hcomb]; simp [hpr]⟩

end FarFloer.KhovanovRank
