/-
The centre of the even part of a simple metrized Lie superalgebra with zero Killing form.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.StableOddPart
import Canon.Lemmas.ComparisonTheorems.BasicClassical.EvenTorus
import Canon.Lemmas.LieSuper.Kac.GenWeight
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Central elements of the even part act nilpotently

Let `g` be a finite-dimensional simple Lie superalgebra over an algebraically closed field of
characteristic zero, metrized by `B`, whose Killing form is zero.  Then every element `c` of the
centre of the even part acts nilpotently on `g`.

Indeed, the sum of the generalised eigenspaces of `ad c` for the eigenvalues `μ` and `-μ`, with
`μ ≠ 0`, lies in the odd part and is stable under the even part, and `B` is non-degenerate on it.
If it is not zero it is the whole odd part, and the supertrace of `(ad c)²` is `-μ²` times the
dimension of the odd part.

## Main results

* `ComparisonTheorems.BasicClassical.isNilpotent_bracket_of_mem_evenCenter`: the statement above.
-/

open LieSuperalgebraB

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- An element of the centre of the even part commutes with the action of the even part. -/
theorem bracket_bracket_comm_of_mem_evenCenter {c a : L} (hc : c ∈ evenCenter g)
    (ha : a ∈ g.part 0) (x : L) :
    g.bracket c (g.bracket a x) = g.bracket a (g.bracket c x) := by
  rw [g.bracket_bracket_of_mem_part_zero hc.1, hc.2 a ha, map_zero, LinearMap.zero_apply, zero_add]

/-- The generalised eigenvectors of an element of the centre of the even part for a non-zero
eigenvalue are odd. -/
theorem maxGenEigenspace_le_part_one {c : L} (hc : c ∈ evenCenter g) {μ : K} (hμ : μ ≠ 0) :
    Module.End.maxGenEigenspace (g.bracket c) μ ≤ g.part 1 := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g 0 x
  obtain ⟨hu', -⟩ := g.mem_maxGenEigenspace_of_add_mem ⟨c, hc.1⟩ hu hv hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hu'
  have h1 : ∀ k : ℕ, ((g.bracket c - μ • 1) ^ k) u = (-μ) ^ k • u := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, hc.2 u hu,
        LinearMap.smul_apply, Module.End.one_apply, zero_sub, pow_succ, mul_smul, neg_smul]
  rw [h1] at hk
  have hu0 : u = 0 := (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hμ))
  rw [hu0, zero_add]
  exact hv

variable [IsAlgClosed K] [FiniteDimensional K L]

/-- If an element `c` of the centre of the even part has the eigenvalue `μ ≠ 0`, the odd part is
the sum of the generalised eigenspaces for `μ` and `-μ`. -/
theorem maxGenEigenspace_sup_eq_part_one (h : g.IsMetrized B) (hs : g.IsSimple) {c : L}
    (hc : c ∈ evenCenter g) {μ : K} (hμ : μ ≠ 0)
    (hne : Module.End.maxGenEigenspace (g.bracket c) μ ≠ ⊥) :
    Module.End.maxGenEigenspace (g.bracket c) μ ⊔
      Module.End.maxGenEigenspace (g.bracket c) (-μ) = g.part 1 := by
  have hskew : ∀ x y, B (g.bracket c x) y = -B x (g.bracket c y) :=
    form_bracket_left_of_mem_part_zero h hc.1
  refine eq_part_one_of_stable h hs (sup_le (maxGenEigenspace_le_part_one hc hμ)
    (maxGenEigenspace_le_part_one hc (neg_ne_zero.mpr hμ))) (fun a ha x hx => ?_)
    (fun x hx h0 => ?_) (fun hbot => hne (eq_bot_iff.mpr (hbot ▸ le_sup_left)))
  · have hcomm : Commute (g.bracket c) (g.bracket a) :=
      LinearMap.ext fun x => bracket_bracket_comm_of_mem_evenCenter hc ha x
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (Module.End.mapsTo_maxGenEigenspace_of_comm hcomm μ hy)
      (Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (-μ) hz)
  · refine h.nondegenerate.1 x fun z => ?_
    have hz : z ∈ ⨆ ν : K, Module.End.maxGenEigenspace (g.bracket c) ν :=
      Module.End.iSup_maxGenEigenspace_eq_top (g.bracket c) ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun z => B x z = 0) hz (fun ν w hw => ?_)
      (map_zero _) fun y z hy hz => by rw [map_add, hy, hz, add_zero]
    by_cases h1 : μ + ν = 0
    · rw [← neg_eq_of_add_eq_zero_right h1] at hw
      exact h0 w (Submodule.mem_sup_right hw)
    by_cases h2 : -μ + ν = 0
    · rw [neg_add_eq_zero] at h2
      exact h0 w (Submodule.mem_sup_left (h2 ▸ hw))
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, LinearMap.add_apply,
        B.apply_eq_zero_of_mem_maxGenEigenspace (g.bracket c) hskew h1 hu hw,
        B.apply_eq_zero_of_mem_maxGenEigenspace (g.bracket c) hskew h2 hv hw, add_zero]

omit [IsAlgClosed K] [FiniteDimensional K L] in
/-- Let `N` be an endomorphism that agrees with `T² - μ²` on the generalised eigenspace of `T` for
the eigenvalue `μ`.  Then every vector of this eigenspace is killed by a power of `N`. -/
theorem maxGenEigenspace_le_of_eq {T N : Module.End K L} {μ : K}
    (hN : ∀ x ∈ T.maxGenEigenspace μ, N x = T (T x) - (μ * μ) • x) :
    T.maxGenEigenspace μ ≤ N.maxGenEigenspace 0 := by
  have key : ∀ (k : ℕ) (x : L), ((T - μ • 1) ^ k) x = 0 → x ∈ N.maxGenEigenspace 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [pow_zero, Module.End.one_apply] at hx
      rw [hx]
      exact zero_mem _
    | succ k ih =>
      intro x hx
      have h1 : N x = (T + μ • 1) ((T - μ • 1) x) := by
        rw [hN x ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨_, hx⟩)]
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Module.End.one_apply, map_sub, map_smul]
        module
      have hcomm : Commute ((T - μ • 1) ^ k) (T + μ • 1) := by
        refine Commute.pow_left ?_ k
        refine Commute.sub_left (Commute.add_right (Commute.refl T) ?_)
          (Commute.add_right ?_ (Commute.refl _))
        · exact (Commute.one_right T).smul_right μ
        · exact (Commute.one_left T).smul_left μ
      have h3 : ((T - μ • 1) ^ k) ((T - μ • 1) x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ, hx]
      have h2 : N x ∈ N.maxGenEigenspace 0 := by
        refine ih _ ?_
        rw [h1, ← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, h3, map_zero]
      rw [Module.End.mem_maxGenEigenspace] at h2 ⊢
      obtain ⟨n, hn⟩ := h2
      refine ⟨n + 1, ?_⟩
      rw [zero_smul, sub_zero] at hn ⊢
      rw [pow_succ, Module.End.mul_apply, hn]
  intro x hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  exact key k x hk

/-- The elements of the centre of the even part of a simple metrized Lie superalgebra with zero
Killing form act nilpotently. -/
theorem isNilpotent_bracket_of_mem_evenCenter [CharZero K] (h : g.IsMetrized B) (hs : g.IsSimple)
    (hK : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) {c : L}
    (hc : c ∈ evenCenter g) : IsNilpotent (g.bracket c) := by
  -- it is enough that zero is the only eigenvalue
  have hev : ∀ μ : K, μ ≠ 0 → Module.End.maxGenEigenspace (g.bracket c) μ = ⊥ := by
    intro μ hμ
    by_contra hne
    have h1 := maxGenEigenspace_sup_eq_part_one h hs hc hμ hne
    obtain ⟨P, hP⟩ : ∃ P : Module.End K L, P = LieSuper.parityOperator g.part g.isCompl := ⟨_, rfl⟩
    have hP0 : ∀ x ∈ g.part 0, P x = x := fun x hx => by
      rw [hP, LieSuper.parityOperator_apply_of_mem_zero g.part g.isCompl hx]
    have hP1 : ∀ x ∈ g.part 1, P x = -x := fun x hx => by
      rw [hP, LieSuper.parityOperator_apply_of_mem_one g.part g.isCompl hx]
    -- the projection onto the odd part
    let π : Module.End K L := (2 : K)⁻¹ • (1 - P)
    have hπ0 : ∀ x ∈ g.part 0, π x = 0 := fun x hx => by
      simp only [π, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, hP0 x hx,
        sub_self, smul_zero]
    have hπ1 : ∀ x ∈ g.part 1, π x = x := fun x hx => by
      simp only [π, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, hP1 x hx,
        sub_neg_eq_add]
      rw [← two_smul K x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hproj : LinearMap.IsProj (g.part 1) π := by
      refine ⟨fun x => ?_, hπ1⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g 0 x
      rw [map_add, hπ0 u hu, hπ1 v hv, zero_add]
      exact hv
    -- the square of `ad c` is `μ²` times this projection up to a nilpotent endomorphism
    have hodd : ∀ x : L, g.bracket c x ∈ g.part 1 := by
      intro x
      obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g 0 x
      rw [map_add, hc.2 u hu, zero_add]
      simpa using g.bracket_mem 0 1 c v hc.1 hv
    have hnil : IsNilpotent (g.bracket c * g.bracket c - (μ * μ) • π) := by
      have hle : ∀ x : L, x ∈ Module.End.maxGenEigenspace
          (g.bracket c * g.bracket c - (μ * μ) • π) 0 := by
        have h2 : ∀ x ∈ g.part 1, (g.bracket c * g.bracket c - (μ * μ) • π) x =
            g.bracket c (g.bracket c x) - (μ * μ) • x := fun x hx => by
          rw [LinearMap.sub_apply, LinearMap.smul_apply, hπ1 x hx, Module.End.mul_apply]
        intro x
        obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g 0 x
        refine add_mem ?_ ?_
        · refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
          rw [zero_smul, sub_zero, pow_one, LinearMap.sub_apply, LinearMap.smul_apply, hπ0 u hu,
            smul_zero, sub_zero, Module.End.mul_apply, hc.2 u hu, map_zero]
        · rw [zero_add, ← h1] at hv
          refine (sup_le ?_ ?_ : Module.End.maxGenEigenspace (g.bracket c) μ ⊔
            Module.End.maxGenEigenspace (g.bracket c) (-μ) ≤ _) hv
          · exact maxGenEigenspace_le_of_eq fun x hx =>
              h2 x (maxGenEigenspace_le_part_one hc hμ hx)
          · refine maxGenEigenspace_le_of_eq fun x hx => ?_
            rw [h2 x (maxGenEigenspace_le_part_one hc (neg_ne_zero.mpr hμ) hx), neg_mul_neg]
      rw [Module.End.isNilpotent_iff_of_finite]
      intro x
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hle x)
      rw [zero_smul, sub_zero] at hk
      exact ⟨k, hk⟩
    have htr : LinearMap.trace K L (g.bracket c * g.bracket c) = 0 := by
      have h2 := hK c c
      have h3 : P * (g.bracket c * g.bracket c) = -(g.bracket c * g.bracket c) :=
        LinearMap.ext fun x => hP1 _ (hodd _)
      rw [supertrace, LieSuper.supertrace_apply, ← hP] at h2
      change LinearMap.trace K L (P * (g.bracket c * g.bracket c)) = 0 at h2
      rwa [h3, map_neg, neg_eq_zero] at h2
    have h4 := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [map_sub, htr, map_smul, hproj.trace, zero_sub, neg_eq_zero, smul_eq_mul] at h4
    have h5 : Module.finrank K (g.part 1) = 0 := by
      exact_mod_cast (mul_eq_zero.mp h4).resolve_left (mul_ne_zero hμ hμ)
    have h6 : g.part 1 = ⊥ := Submodule.finrank_eq_zero.mp h5
    exact hne (eq_bot_iff.mpr (h6 ▸ maxGenEigenspace_le_part_one hc hμ))
  rw [Module.End.isNilpotent_iff_of_finite]
  intro x
  have hx : x ∈ ⨆ ν : K, Module.End.maxGenEigenspace (g.bracket c) ν :=
    Module.End.iSup_maxGenEigenspace_eq_top (g.bracket c) ▸ Submodule.mem_top
  have hle : ⨆ ν : K, Module.End.maxGenEigenspace (g.bracket c) ν ≤
      Module.End.maxGenEigenspace (g.bracket c) 0 := by
    refine iSup_le fun ν => ?_
    by_cases hν : ν = 0
    · rw [hν]
    · rw [hev ν hν]
      exact bot_le
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hle hx)
  rw [zero_smul, sub_zero] at hk
  exact ⟨k, hk⟩

end ComparisonTheorems.BasicClassical
