import Canon.CharacterStack.Points
import Canon.Lemmas.AffineGroupScheme.Connected
import Canon.Lemmas.Hopf.ReductivePoints.Matrices

/-!
# Connected groups of matrices and connected spectra

Let `c` be a matrix of functions whose values at the points of a complex affine group multiply as
matrices and that generates its algebra of functions `H`. For an ideal `J` of `H` with reduced
quotient, the spectrum of `H ⧸ J` is connected exactly when the matrices of the zeros of `J` form a
connected set in the Zariski topology.

## Main results

* `Checks.ReductivePoints.connectedSpace_iff`
-/

open WithConv HopfPoint AffineGroup LinearAlgebraicGroup

noncomputable section

namespace Checks.ReductivePoints

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {n : ℕ} {c : Matrix (Fin n) (Fin n) H}

/-- The matrix of a complex point. -/
def matrixHom (hc : IsPointMatrix c) : Points ℂ H ℂ →* GL (Fin n) ℂ :=
  hc.pointHom

/-- A regular function of matrices gives a function on the group of points. -/
theorem exists_hom_apply_eq (hc : IsPointMatrix c) {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ regularFunctions (Fin n) ℂ) :
    ∃ a : H, ∀ g : Points ℂ H ℂ, g.hom a = f (matrixHom hc g) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ | rfl := hf
    · exact ⟨c i j, fun g => rfl⟩
    · refine ⟨HopfAlgebra.antipode ℂ c.det, fun g => ?_⟩
      have h₁ (g : Points ℂ H ℂ) : g.hom c.det = (matrixHom hc g : Matrix (Fin n) (Fin n) ℂ).det :=
        AlgHom.map_det g.hom c
      rw [← Points.inv_hom_apply, h₁, map_inv, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
  | algebraMap z => exact ⟨algebraMap ℂ H z, fun g => g.hom.commutes z⟩
  | add f f' _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨a', ha'⟩ := h'
    exact ⟨a + a', fun g => by rw [map_add, ha, ha']; rfl⟩
  | mul f f' _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨a', ha'⟩ := h'
    exact ⟨a * a', fun g => by rw [map_mul, ha, ha']; rfl⟩

/-- A proper ideal of functions vanishes at a point. -/
theorem exists_forall_mem_hom_eq_zero [Algebra.FiniteType ℂ H] {J : Ideal H} (hJ : J ≠ ⊤) :
    ∃ g : Points ℂ H ℂ, ∀ a ∈ J, g.hom a = 0 := by
  by_contra! h
  have : Nontrivial (H ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  have : IsNilpotent (1 : H ⧸ J) := isNilpotent_of_forall_algHom_eq_zero ℂ fun φ => by
    obtain ⟨a, ha, h⟩ := h (.of (φ.comp (Ideal.Quotient.mkₐ ℂ J)))
    exact absurd ((congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero φ)) h
  exact not_isNilpotent_one this

/-- **Connected groups.**  Let `N` be a set of complex points, the zeros of the functions in an
ideal `J` with reduced quotient.  The spectrum of the quotient is connected exactly when the
matrices of the points of `N` form a connected set in the Zariski topology. -/
theorem connectedSpace_iff [Algebra.FiniteType ℂ H] (hc : IsPointMatrix c) (J : Ideal H)
    [IsReduced (H ⧸ J)] :
    ConnectedSpace (PrimeSpectrum (H ⧸ J)) ↔ @IsConnected _ (zariskiTopology (Fin n) ℂ)
      (matrixHom hc '' {g | ∀ a ∈ J, g.hom a = 0}) := by
  -- functions that vanish at the points of `J`
  have hJ {a : H} (ha : ∀ g : Points ℂ H ℂ, (∀ b ∈ J, g.hom b = 0) → g.hom a = 0) : a ∈ J := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 (isNilpotent_of_forall_algHom_eq_zero ℂ fun φ =>
      ha (.of (φ.comp (Ideal.Quotient.mkₐ ℂ J))) fun b hb => ?_).eq_zero
    exact (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans (map_zero φ)
  rw [AlgebraicGeometry.AffineGroupScheme.ConnectedExample.connectedSpace_primeSpectrum_iff]
  let _ := zariskiTopology (Fin n) ℂ
  constructor
  · rintro ⟨hnt, hid⟩
    obtain ⟨g₀, hg₀⟩ := exists_forall_mem_hom_eq_zero (Ideal.Quotient.nontrivial_iff.1 hnt)
    refine ⟨⟨_, g₀, hg₀, rfl⟩, isPreconnected_closed_iff.2 fun Z₁ Z₂ h₁ h₂ hsub hne₁ hne₂ => ?_⟩
    by_contra hemp
    -- the functions that vanish on the part of the set in `Z`
    let K (Z : Set (GL (Fin n) ℂ)) : Ideal H :=
      { carrier := {a | ∀ g : Points ℂ H ℂ, (∀ b ∈ J, g.hom b = 0) → matrixHom hc g ∈ Z →
          g.hom a = 0}
        add_mem' := fun ha hb g hg hZ => by rw [map_add, ha g hg hZ, hb g hg hZ, add_zero]
        zero_mem' := fun g _ _ => map_zero _
        smul_mem' := fun r a ha g hg hZ => by rw [smul_eq_mul, map_mul, ha g hg hZ, mul_zero] }
    have hK {Z : Set (GL (Fin n) ℂ)} (hZ : IsClosed Z) {g : Points ℂ H ℂ}
        (hg : ∀ a ∈ K Z, g.hom a = 0) : matrixHom hc g ∈ Z := by
      obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff (regularFunctions (Fin n) ℂ) Z).1 hZ
      intro f hf
      obtain ⟨a, ha⟩ := exists_hom_apply_eq hc f.2
      exact (ha g).symm.trans (hg a fun g' _ hZ => (ha g').trans (hZ f hf))
    have htop : K Z₁ ⊔ K Z₂ = ⊤ := by
      by_contra h
      obtain ⟨g, hg⟩ := exists_forall_mem_hom_eq_zero h
      exact hemp ⟨_, ⟨g, fun a ha => hg a (Ideal.mem_sup_left fun g' hg' _ => hg' a ha), rfl⟩,
        hK h₁ fun a ha => hg a (Ideal.mem_sup_left ha),
        hK h₂ fun a ha => hg a (Ideal.mem_sup_right ha)⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
    have hmul : a₁ * a₂ ∈ J := hJ fun g hg => by
      rw [map_mul]
      rcases hsub ⟨g, hg, rfl⟩ with h | h
      · rw [ha₁ g hg h, zero_mul]
      · rw [ha₂ g hg h, mul_zero]
    have hidem : IsIdempotentElem (Ideal.Quotient.mk J a₁) := by
      have h := Ideal.Quotient.eq_zero_iff_mem.2 hmul
      rw [← sub_eq_of_eq_add' ha.symm, map_mul, map_sub, map_one, mul_sub, mul_one,
        sub_eq_zero] at h
      exact h.symm
    rcases hid _ hidem with h | h
    · obtain ⟨_, ⟨g, hg, rfl⟩, hgZ⟩ := hne₂
      have := congrArg g.hom ha
      rw [map_add, hg _ (Ideal.Quotient.eq_zero_iff_mem.1 h), ha₂ g hg hgZ, map_one,
        add_zero] at this
      exact zero_ne_one this
    · obtain ⟨_, ⟨g, hg, rfl⟩, hgZ⟩ := hne₁
      have := hg _ (Ideal.Quotient.eq.1 (h.trans (map_one _).symm))
      rw [map_sub, ha₁ g hg hgZ, map_one, zero_sub, neg_eq_zero] at this
      exact one_ne_zero this
  · rintro ⟨⟨_, g₀, hg₀, -⟩, hpre⟩
    refine ⟨Ideal.Quotient.nontrivial_iff.2 fun h => one_ne_zero (α := ℂ)
      ((map_one g₀.hom).symm.trans (hg₀ 1 (h ▸ Submodule.mem_top))), fun e he => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨f, hf, hfa⟩ := hc.exists_regular a
    replace hfa (g : Points ℂ H ℂ) : g.hom a = f (matrixHom hc g) := hfa g
    have h01 (g : Points ℂ H ℂ) (hg : ∀ b ∈ J, g.hom b = 0) : g.hom a = 0 ∨ g.hom a = 1 := by
      have h := hg (a * a - a) (Ideal.Quotient.eq.1 ((map_mul _ a a).trans he))
      rw [map_sub, map_mul, sub_eq_zero] at h
      exact IsIdempotentElem.iff_eq_zero_or_one.1 h
    by_contra! hne
    have hex {b : H} (hb : Ideal.Quotient.mk J b ≠ 0) :
        ∃ g : Points ℂ H ℂ, (∀ b ∈ J, g.hom b = 0) ∧ g.hom b ≠ 0 := by
      by_contra! h
      exact hb (Ideal.Quotient.eq_zero_iff_mem.2 (hJ h))
    obtain ⟨g₁, hg₁, h₁⟩ := hex hne.1
    obtain ⟨g₂, hg₂, h₂⟩ := hex (b := a - 1) (by rw [map_sub, map_one]; exact sub_ne_zero.2 hne.2)
    rw [map_sub, map_one, sub_ne_zero] at h₂
    obtain ⟨x, -, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 hpre {x | f x = 0} {x | (f - 1) x = 0}
      (isClosed_zariskiTopology_setOf_eq_zero ℂ hf)
      (isClosed_zariskiTopology_setOf_eq_zero ℂ (sub_mem hf (one_mem _)))
      (by
        rintro _ ⟨g, hg, rfl⟩
        exact (h01 g hg).imp (fun h => (hfa g).symm.trans h)
          fun h => sub_eq_zero.2 ((hfa g).symm.trans h))
      ⟨_, ⟨g₂, hg₂, rfl⟩, (hfa g₂).symm.trans ((h01 g₂ hg₂).resolve_right h₂)⟩
      ⟨_, ⟨g₁, hg₁, rfl⟩, sub_eq_zero.2 ((hfa g₁).symm.trans ((h01 g₁ hg₁).resolve_left h₁))⟩
    exact zero_ne_one (hx₁.symm.trans (sub_eq_zero.1 hx₂))


end Checks.ReductivePoints
