import Canon.CobordismProgram.CobordismCategory.Proofs.DimensionZero.Points
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.NerveStrings
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SplitTime

/-!
# Families of strings in dimension zero

A string of bordisms of dimension zero is a finite set of points with labels, at times between the
cuts.  Families of such strings are families of finitely many points that move continuously.

## Main definitions

* `ComparisonTheorems.DimensionZero.IsPointFamily N x`: families of finite sets of points of `ℝ^(N+1)`.

## Main results

* `ComparisonTheorems.DimensionZero.exists_isPointFamily`: families of strings are such families.
* `ComparisonTheorems.DimensionZero.IsPointFamily.isMember`: such families are families of strings.
-/

open Set Filter Function CobordismProgram.Submanifolds CobordismProgram.Topological
open CobordismProgram.Stages CobordismProgram.CutsResolution TopologicalSpace
open TopCat (infiniteGrassmannian finiteCoordinates)
open FurtherTheorems.TangentialFibration Canon.Bordism ComparisonTheorems.StringFamilies
open scoped Topology

noncomputable section

namespace ComparisonTheorems.DimensionZero

variable {p N : ℕ} {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P]
  {η : C(Y, infiniteGrassmannian 0)} {x : P → StringGraph Y p}

/-- The graphs consist, near each parameter, of finitely many points of `ℝ^(N+1)` with labels in `Y`
that move continuously, at times between the outer cuts that are no cuts. -/
structure IsPointFamily (N : ℕ) (x : P → StringGraph Y p) : Prop where
  continuous_time : Continuous fun s ↦ (x s).1
  isOpen_eq : ∀ i j, IsOpen {s | (x s).1 i = (x s).1 j}
  monotone : ∀ s, Monotone (x s).1
  time_mem : ∀ s, ∀ z ∈ (x s).2, z.1 0 ∈ Ioo ((x s).1 0) ((x s).1 (Fin.last p))
  time_ne : ∀ s, ∀ z ∈ (x s).2, ∀ i, z.1 0 ≠ (x s).1 i
  exists_points : ∀ s₀, ∃ (W : Type) (_ : Finite W) (U : Opens P)
    (e : W → C(U, EuclideanSpace ℝ (Fin (N + 1)))) (y : W → C(U, Y)), s₀ ∈ U ∧ ∀ s : U,
      Injective (fun w ↦ e w s) ∧
        (x s).2 = range fun w ↦ (finiteCoordinates (N + 1) (e w s), y w s)

/-- Families of strings of bordisms of dimension zero are families of finite sets of points. -/
theorem exists_isPointFamily (hx : (freeClass η p).IsMember x) : ∃ N, IsPointFamily N x := by
  obtain ⟨⟨N, h⟩, hinj, hcl⟩ := hx
  obtain ⟨v, ⟨⟨⟨ht, hop, hreg, hfam, hconf⟩, -⟩, hstr⟩, hcut⟩ := h N le_rfl
  have hv : ∀ s, (v s).1 = (x s).1 := fun s ↦ congrArg Prod.fst (hcut s)
  -- the carriers have no points at the cuts and beyond the outer ones
  have hne : ∀ s, ∀ e ∈ carrier (v s).2, ∀ i, e 0 ≠ (v s).1 i := fun s e he i hi ↦ by
    obtain ⟨w, hw, h0⟩ := (hreg s).2 i e he hi
    have h := hfam.isSubmanifold.finrank_span_tangentConeAt (p := (e, s)) he
    exact h0 (by rw [(Submodule.mem_bot ℝ).1 ((Submodule.finrank_eq_zero.1 h).le hw)]; rfl)
  have hIoo : ∀ s, ∀ e ∈ carrier (v s).2, e 0 ∈ Ioo ((v s).1 0) ((v s).1 (Fin.last p)) := by
    intro s e he
    have key : ∀ i, (e 0 ≤ (v s).1 0 ∧ (v s).1 i ≤ (v s).1 0) ∨
        ((v s).1 (Fin.last p) ≤ e 0 ∧ (v s).1 (Fin.last p) ≤ (v s).1 i) → False := fun i hi ↦ by
      have h := hstr s e ((v s).1 i - e 0) (by simpa using hi)
      exact hne s (e + EuclideanSpace.single 0 ((v s).1 i - e 0))
        (by show ((v s).2 _).isSome = true; rw [h]; exact he) i (by simp)
    exact ⟨lt_of_not_ge fun h ↦ key 0 (.inl ⟨h, le_rfl⟩),
      lt_of_not_ge fun h ↦ key (Fin.last p) (.inr ⟨h, le_rfl⟩)⟩
  -- the points of the graphs are the points of the carriers
  have hpt : ∀ s, ∀ z ∈ (x s).2, ∃ e ∈ carrier (v s).2, z.1 = finiteCoordinates (N + 1) e := by
    intro s z hz
    obtain ⟨e, he, h⟩ := (mem_memberGraph_iff hfam).1
      ((congrArg Prod.snd (hcut s)).ge (mem_image_of_mem _ hz)).1
    exact ⟨e, he, congrArg Prod.fst h⟩
  have hcar : ∀ s, ∀ e ∈ carrier (v s).2, ∃ y, (finiteCoordinates (N + 1) e, y) ∈ (x s).2 := by
    intro s e he
    obtain ⟨z, hz, h⟩ := (congrArg Prod.snd (hcut s)).le
      ⟨(mem_memberGraph_iff hfam).2 ⟨e, he, rfl⟩, by
        rw [mem_ofPred_eq, time_finiteCoordinates]
        exact Ioo_subset_Icc_self (hIoo s e he)⟩
    have h' : z.1 = finiteCoordinates (N + 1) e := congrArg Prod.fst h
    exact ⟨z.2, h' ▸ hz⟩
  have htime : ∀ s, ∀ z ∈ (x s).2, ∃ e ∈ carrier (v s).2, z.1 0 = e 0 := fun s z hz ↦ by
    obtain ⟨e, he, h⟩ := hpt s z hz
    exact ⟨e, he, h ▸ time_finiteCoordinates e⟩
  refine ⟨N, funext hv ▸ ht, by simpa only [hv] using hop, fun s ↦ hv s ▸ (hreg s).1,
    fun s z hz ↦ ?_, fun s z hz i ↦ ?_, fun s₀ ↦ ?_⟩
  · obtain ⟨e, he, h⟩ := htime s z hz
    exact h ▸ hv s ▸ hIoo s e he
  · obtain ⟨e, he, h⟩ := htime s z hz
    exact h ▸ hv s ▸ hne s e he i
  -- near a parameter the carriers are bounded
  obtain ⟨c, hc⟩ := norm_le_of_forall_abs_le (N + 1)
  set R := max |(v s₀).1 0| |(v s₀).1 (Fin.last p)| + 1
  obtain ⟨C, hC⟩ := hconf s₀ R
  have hlt : ∀ i, |(v s₀).1 i| < R → ∀ᶠ s in 𝓝 s₀, |(v s).1 i| < R := fun i h ↦
    (((continuous_apply i).comp ht).abs.continuousAt (x := s₀)).eventually_lt_const h
  have hbd : ∀ᶠ s in 𝓝 s₀, ∀ e, (e, s) ∈ familyGraph (fun s ↦ (v s).2) → ‖e‖ ≤ c * max R C := by
    filter_upwards [hC, hlt 0 (lt_add_of_le_of_pos (le_max_left _ _) one_pos),
      hlt (Fin.last p) (lt_add_of_le_of_pos (le_max_right _ _) one_pos)] with s hs h₁ h₂ e he
    have h0 : |e 0| ≤ R := by
      have h := hIoo s e he
      rw [abs_lt] at h₁ h₂
      exact abs_le.2 ⟨(h₁.1.trans h.1).le, (h.2.trans h₂.2).le⟩
    refine hc e _ (((abs_nonneg _).trans h0).trans (le_max_left _ _)) fun i ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi
    · exact h0.trans (le_max_left _ _)
    · refine (hs e he (fun j hj ↦ ?_) i (Nat.one_le_iff_ne_zero.2 fun h ↦ hi (Fin.ext h))).trans
        (le_max_right _ _)
      rwa [Fin.ext (Nat.lt_one_iff.1 hj) (b := 0)]
  obtain ⟨hfin, U, F, hs₀, hU⟩ := exists_points hfam.isSubmanifold
    (isClosed_of_closure_subset fun q hq ↦ hfam.isClosed q hq trivial) hbd
  have hF : ∀ (s : U) w, F w s ∈ carrier (v s).2 := fun s w ↦ (hU s).2.ge ⟨w, rfl⟩
  choose y hy using fun w (s : U) ↦ hcar s _ (hF s w)
  refine ⟨_, hfin, U, F, fun w ↦ ⟨y w, continuous_iff_isClosed.2 fun C hC ↦ ?_⟩, hs₀, fun s ↦
    ⟨(hU s).1, subset_antisymm (fun z hz ↦ ?_) (range_subset_iff.2 fun w ↦ hy w s)⟩⟩
  · convert (hcl (N + 1) C hC).preimage ((F w).continuous.prodMk continuous_subtype_val) using 1
    ext s
    refine ⟨fun h ↦ ⟨_, h, hy w s⟩, fun ⟨y', h, h'⟩ ↦ ?_⟩
    have e : y w s = y' := congrArg Prod.snd (hinj s (hy w s) h' rfl)
    exact mem_preimage.2 (e ▸ h)
  · obtain ⟨e, he, h⟩ := hpt s z hz
    obtain ⟨w, rfl⟩ := (hU s).2.le he
    exact ⟨w, hinj s (hy w s) hz h.symm⟩

end ComparisonTheorems.DimensionZero
