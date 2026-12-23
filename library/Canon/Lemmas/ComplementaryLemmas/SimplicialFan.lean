import Canon.AlgebraicGeometry.Toric.Basic

/-!
# Fans from lattice simplices

Finitely many lattice simplices with apex at the origin, any two of which are separated by a linear
form that vanishes on common vertices only, span a fan: its cones are the cones over the faces of
the simplices.
-/

open TensorProduct

universe u

namespace ComplementaryLemmas.SimplicialFan

open PointedCone

section Face

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear form that is non-negative on generators is non-negative on their cone, and a point of
the cone where it vanishes is spanned by the generators where it vanishes. -/
theorem nonneg_and_mem_hull (L : E →ₗ[ℝ] ℝ) {S : Set E} (hS : ∀ v ∈ S, 0 ≤ L v) {x : E}
    (hx : x ∈ hull ℝ S) : 0 ≤ L x ∧ (L x = 0 → x ∈ hull ℝ {v ∈ S | L v = 0}) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hS x hx, fun h => subset_hull ⟨hx, h⟩⟩
  | zero => exact ⟨(map_zero L).ge, fun _ => zero_mem _⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact ⟨add_nonneg hx.1 hy.1, fun h => add_mem (hx.2 (by linarith [hx.1, hy.1]))
      (hy.2 (by linarith [hx.1, hy.1]))⟩
  | smul c x _ hx =>
    have e : L (c • x) = c * L x := map_smul L (c : ℝ) x
    rw [e]
    refine ⟨mul_nonneg c.2 hx.1, fun h => ?_⟩
    rcases mul_eq_zero.1 h with h | h
    · rw [show c = 0 from Subtype.ext h, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ c (hx.2 h)

/-- The generators where a non-negative linear form vanishes span a face. -/
theorem isFaceOf_hull (L : E →ₗ[ℝ] ℝ) {S : Set E} (hS : ∀ v ∈ S, 0 ≤ L v) :
    (hull ℝ {v ∈ S | L v = 0}).IsFaceOf (hull ℝ S) where
  le := Submodule.span_mono (Set.sep_subset _ _)
  mem_of_smul_add_mem {x y a} hx hy ha h := by
    have hz : ∀ z ∈ hull ℝ {v ∈ S | L v = 0}, L z = 0 := fun z hz =>
      le_antisymm (by simpa using (nonneg_and_mem_hull (-L) (by simp +contextual) hz).1)
        (nonneg_and_mem_hull L (by simp +contextual) hz).1
    have h0 := hz _ h
    have h1 := (nonneg_and_mem_hull L hS hx).1
    rw [map_add, map_smul, smul_eq_mul] at h0
    refine (nonneg_and_mem_hull L hS hx).2 (le_antisymm ?_ h1)
    by_contra! h2
    linarith [mul_pos ha h2, (nonneg_and_mem_hull L hS hy).1]

/-- A face of a cone is spanned by the generators that it contains. -/
theorem eq_hull_of_isFaceOf {S : Set E} {F : PointedCone ℝ E} (hF : F.IsFaceOf (hull ℝ S)) :
    F = hull ℝ {v ∈ S | v ∈ F} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 fun v hv => hv.2)
  have key : ∀ x ∈ hull ℝ S, x ∈ F → x ∈ hull ℝ {v ∈ S | v ∈ F} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun h => subset_hull ⟨hx, h⟩
    | zero => exact fun _ => zero_mem _
    | add x y hx hy ix iy =>
      exact fun h => add_mem (ix (hF.mem_of_add_mem_left hx hy h))
        (iy (hF.mem_of_add_mem_right hx hy h))
    | smul c x hx ix =>
      intro h
      rcases eq_or_lt_of_le c.2 with hc | hc
      · rw [show c = 0 from Subtype.ext hc.symm, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ c (ix (hF.mem_of_smul_add_mem hx (zero_mem _) hc (by
          rw [add_zero]; exact h)))
  exact key x (hF.le hx) hx

end Face

variable {N : Type u} [AddCommGroup N]

/-- The value of the pairing at a lattice point. -/
theorem dualPairing_one_tmul [Module.Free ℤ N] [Module.Finite ℤ N] (m : Module.Dual ℤ N) (x : N) :
    dualPairing m ((1 : ℝ) ⊗ₜ[ℤ] x) = m x := by
  simp [dualPairing]

/-- **The fan of lattice simplices.** Let finitely many finite sets of lattice points be given, such
that each subset of one of them is cut out of it by a linear form that is non-negative on it, and
that two of them are separated by a linear form which vanishes on the first at common points only.
Then the cones over the subsets form a fan. -/
theorem exists_fan [Module.Free ℤ N] [Module.Finite ℤ N] {ι : Type*} [Finite ι] [Nonempty ι]
    (K : ι → Set N) (hK : ∀ σ, (K σ).Finite)
    (hface : ∀ σ, ∀ t ⊆ K σ, ∃ m : Module.Dual ℤ N, ∀ x ∈ K σ, 0 ≤ m x ∧ (m x = 0 ↔ x ∈ t))
    (hsep : ∀ σ τ, ∃ m : Module.Dual ℤ N,
      (∀ x ∈ K σ, 0 ≤ m x ∧ (m x = 0 → x ∈ K τ)) ∧ ∀ x ∈ K τ, m x ≤ 0) :
    ∃ F : Fan N, ∀ c, c ∈ F.cones ↔
      ∃ σ, ∃ s ⊆ K σ, c = hull ℝ ((fun x : N ↦ (1 : ℝ) ⊗ₜ[ℤ] x) '' s) := by
  set g : N → ℝ ⊗[ℤ] N := fun x ↦ (1 : ℝ) ⊗ₜ[ℤ] x
  have hm (m : Module.Dual ℤ N) (x : N) : dualPairing m (g x) = m x := dualPairing_one_tmul m x
  have hfin : {c | ∃ σ, ∃ s ⊆ K σ, c = hull ℝ (g '' s)}.Finite :=
    (Set.finite_iUnion fun σ => ((hK σ).finite_subsets.image fun s => hull ℝ (g '' s))).subset
      fun c ⟨σ, s, hs, hc⟩ => Set.mem_iUnion.2 ⟨σ, s, hs, hc.symm⟩
  -- the points of a cone at which a linear form vanishes
  have cut (m : Module.Dual ℤ N) (s t : Set N) (h0 : ∀ x ∈ s, 0 ≤ m x)
      (ht : ∀ x ∈ s, m x = 0 → x ∈ t) {v : ℝ ⊗[ℤ] N} (hv : v ∈ hull ℝ (g '' s)) :
      0 ≤ dualPairing m v ∧ (dualPairing m v = 0 → v ∈ hull ℝ (g '' (s ∩ t))) := by
    have := nonneg_and_mem_hull (dualPairing m) (S := g '' s) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hm]
      exact_mod_cast h0 x hx) hv
    refine ⟨this.1, fun h => Submodule.span_mono ?_ (this.2 h)⟩
    rintro _ ⟨⟨x, hx, rfl⟩, h'⟩
    rw [hm] at h'
    exact ⟨x, ⟨hx, ht x hx (by exact_mod_cast h')⟩, rfl⟩
  have zero (m : Module.Dual ℤ N) (s : Set N) (h0 : ∀ x ∈ s, m x = 0) {v : ℝ ⊗[ℤ] N}
      (hv : v ∈ hull ℝ (g '' s)) : dualPairing m v = 0 := by
    refine le_antisymm ?_ (cut m s s (fun x hx => (h0 x hx).ge) (fun x hx _ => hx) hv).1
    have := nonneg_and_mem_hull (-dualPairing m) (S := g '' s) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.neg_apply, hm, h0 x hx]
      simp) hv
    simpa using this.1
  have face (σ : ι) (s t : Set N) (hs : s ⊆ K σ) (ht : t ⊆ s) :
      (hull ℝ (g '' t)).IsFaceOf (hull ℝ (g '' s)) := by
    obtain ⟨m, h⟩ := hface σ t (ht.trans hs)
    have e : g '' t = {v ∈ g '' s | dualPairing m v = 0} := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, ht hx, rfl⟩, by rw [hm, (h x (hs (ht hx))).2.2 hx, Int.cast_zero]⟩
      · rintro ⟨⟨x, hx, rfl⟩, h'⟩
        rw [hm, Int.cast_eq_zero] at h'
        exact ⟨x, (h x (hs hx)).2.1 h', rfl⟩
    rw [e]
    refine isFaceOf_hull _ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hm]
    exact_mod_cast (h x (hs hx)).1
  have inter (σ τ : ι) (s t : Set N) (hs : s ⊆ K σ) (ht : t ⊆ K τ) :
      hull ℝ (g '' s) ⊓ hull ℝ (g '' t) = hull ℝ (g '' (s ∩ t)) := by
    refine le_antisymm (fun v hv => ?_) (le_inf
      (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right)))
    obtain ⟨hv, hv'⟩ := Submodule.mem_inf.1 hv
    obtain ⟨m, h, h'⟩ := hsep σ τ
    obtain ⟨m', k⟩ := hface τ t ht
    have c := cut m s (K τ) (fun x hx => (h x (hs hx)).1) (fun x hx => (h x (hs hx)).2) hv
    have c' := (cut (-m) t t (fun x hx => by simpa using h' x (ht hx)) (fun x hx _ => hx) hv').1
    have d := c.2 (le_antisymm (by simpa [dualPairing, LinearMap.baseChange_neg] using c') c.1)
    have e := (cut m' (s ∩ K τ) t (fun x hx => (k x hx.2).1) (fun x hx => (k x hx.2).2.1) d).2
      (zero m' t (fun x hx => (k x (ht hx)).2.2 hx) hv')
    exact Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left _
      Set.inter_subset_left)) e
  refine ⟨⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩, fun c => hfin.mem_toFinset⟩
  · obtain ⟨σ⟩ := ‹Nonempty ι›
    exact ⟨_, hfin.mem_toFinset.2 ⟨σ, ∅, Set.empty_subset _, rfl⟩⟩
  · intro c hc
    obtain ⟨σ, s, hs, rfl⟩ := hfin.mem_toFinset.1 hc
    refine ⟨⟨((hK σ).subset hs).toFinset, by rw [Set.Finite.coe_toFinset]⟩, ?_⟩
    obtain ⟨m, h⟩ := hface σ ∅ (Set.empty_subset _)
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have c := cut m s ∅ (fun x hx => (h x (hs hx)).1) (fun x hx => (h x (hs hx)).2.1) hv.1
    have c' := cut m s ∅ (fun x hx => (h x (hs hx)).1) (fun x hx => (h x (hs hx)).2.1) hv.2
    have d := c.2 (le_antisymm (by simpa using c'.1) c.1)
    simpa using d
  · intro c hc τ hτ
    obtain ⟨σ, s, hs, rfl⟩ := hfin.mem_toFinset.1 hc
    refine hfin.mem_toFinset.2 ⟨σ, {x ∈ s | g x ∈ τ}, (Set.sep_subset _ _).trans hs, ?_⟩
    conv_lhs => rw [eq_hull_of_isFaceOf hτ]
    congr 1
    ext v
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, ⟨hx, h⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, h⟩
  · intro c hc c' hc'
    obtain ⟨σ, s, hs, rfl⟩ := hfin.mem_toFinset.1 hc
    obtain ⟨τ, t, ht, rfl⟩ := hfin.mem_toFinset.1 hc'
    rw [inter σ τ s t hs ht]
    exact ⟨face σ s _ hs Set.inter_subset_left, face τ t _ ht Set.inter_subset_right⟩

end ComplementaryLemmas.SimplicialFan
