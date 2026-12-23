/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/Semisimple.lean
  Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash
-/
import Canon.Lemmas.ComplementaryLemmas.SplitReductive.Connected
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation

/-!
# Central points of split reductive groups are semisimple

Some positive power of a central point of a split reductive group lies in the big cell, and it
commutes with the torus, so it lies in the torus. A torus acts on functions by characters. So a
homomorphism of algebraic groups maps central points of a split reductive group to semisimple
points.
-/

open HopfAlgebra LanglandsDual Module Polynomial WithConv
open scoped Coalgebra

noncomputable section

namespace ComplementaryLemmas.SplitReductive

section Semisimple

variable {K V : Type*} [Field K]

/-- A module over polynomials that is killed by a squarefree polynomial is semisimple. -/
theorem isSemisimpleModule_of_isTorsionBy [AddCommGroup V] [Module K[X] V] {p : K[X]}
    (hp : Squarefree p) (h : IsTorsionBy K[X] V p) : IsSemisimpleModule K[X] V := by
  rw [← isTorsionBySet_singleton_iff, isTorsionBySet_iff_is_torsion_by_span] at h
  let R := K[X] ⧸ Ideal.span {p}
  have : IsReduced R :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hp.isRadical)
  have : FiniteDimensional K R := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have : IsArtinianRing R := .of_finite K R
  have : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  let : Module R V := IsTorsionBySet.module h
  let e : V →ₛₗ[Ideal.Quotient.mk (Ideal.span {p})] V :=
    { AddMonoidHom.id _ with map_smul' := fun _ _ ↦ rfl }
  exact (e.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

/-- An endomorphism is semisimple if the kernels of squarefree polynomials in it span. -/
theorem isSemisimple_of_iSup_ker_eq_top {ι : Type*} [AddCommGroup V] [Module K V]
    {f : Module.End K V} {p : ι → K[X]} (hp : ∀ i, Squarefree (p i))
    (h : ⨆ i, LinearMap.ker (aeval f (p i)) = ⊤) : f.IsSemisimple := by
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i => Submodule.torsionBy K[X] (AEval' f) (p i))
    (fun i => isSemisimpleModule_of_isTorsionBy (hp i) (Submodule.torsionBy_isTorsionBy _)) ?_
  have hx (v : V) (hv : v ∈ ⨆ i, LinearMap.ker (aeval f (p i))) :
      AEval'.of f v ∈ ⨆ i, Submodule.torsionBy K[X] (AEval' f) (p i) := by
    induction hv using Submodule.iSup_induction' with
    | mem i v hv =>
      refine Submodule.mem_iSup_of_mem i ?_
      rw [Submodule.mem_torsionBy_iff, ← AEval.of_aeval_smul]
      exact (congrArg _ hv).trans (map_zero _)
    | zero => exact (map_zero (AEval'.of f)).symm ▸ Submodule.zero_mem _
    | add v w _ _ hv hw => exact (map_add (AEval'.of f) v w).symm ▸ Submodule.add_mem _ hv hw
  exact eq_top_iff.2 fun x _ => (AEval'.of f).apply_symm_apply x ▸ hx _ (h ▸ trivial)

/-- In characteristic zero an injective endomorphism is semisimple if the eigenspaces of a positive
power of it span. -/
theorem isSemisimple_of_iSup_eigenspace_pow [CharZero K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : Function.Injective f) {n : ℕ} (hn : 0 < n)
    (h : ⨆ μ, (f ^ n).eigenspace μ = ⊤) : f.IsSemisimple := by
  refine isSemisimple_of_iSup_ker_eq_top (ι := Kˣ) (p := fun μ => X ^ n - C (μ : K))
    (fun μ => ?_) (eq_top_iff.2 (h.ge.trans (iSup_le fun μ => ?_)))
  · exact (separable_X_pow_sub_C _ (Nat.cast_ne_zero.2 hn.ne') μ.ne_zero).squarefree
  · intro v hv
    have hv : (f ^ n) v = μ • v := Module.End.mem_eigenspace_iff.1 hv
    by_cases hμ : μ = 0
    · have h0 : v = 0 :=
        (Module.End.coe_pow f n ▸ hf.iterate n) (by rw [hv, hμ, zero_smul, map_zero])
      exact h0 ▸ Submodule.zero_mem _
    · refine Submodule.mem_iSup_of_mem (Units.mk0 μ hμ) ?_
      simp [hv]

end Semisimple

section Torus

variable {k X : Type*} [Field k] [AddCommGroup X]

/-- The coefficient of a character in a function on a torus. -/
def coefficient (x : X) : AddMonoidAlgebra k X →ₗ[k] k where
  toFun p := p.coeff x
  map_add' p q := by simp
  map_smul' c p := by simp

/-- The convolution with the value at a point of a torus multiplies the coefficient of a character
by the value of the character. -/
theorem lift_mul_coefficient (t : Multiplicative X →* k) (x : X) :
    toConv (AddMonoidAlgebra.lift k k X t).toLinearMap * toConv (coefficient x) =
      t (.ofAdd x) • toConv (coefficient x) := by
  classical
  refine ofConv_injective (AddMonoidAlgebra.lhom_ext' fun y => LinearMap.ext_ring ?_)
  have h1 : (toConv (AddMonoidAlgebra.lift k k X t).toLinearMap * toConv (coefficient x)).ofConv
      (AddMonoidAlgebra.single y 1) =
        t (.ofAdd y) * coefficient x (AddMonoidAlgebra.single y 1) := by
    simp [LinearMap.convMul_def]
  refine h1.trans ?_
  change _ = t (.ofAdd x) * coefficient x (AddMonoidAlgebra.single y 1)
  have h2 : coefficient x (AddMonoidAlgebra.single y (1 : k)) = if y = x then 1 else 0 :=
    Finsupp.single_apply
  rw [h2]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- A torus acts on the functions on a group through its characters: the eigenspaces of the right
translation by a point of the torus span. -/
theorem iSup_eigenspace_torusPoint {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
    (τ : H →ₐc[k] AddMonoidAlgebra k X) (t : Multiplicative X →* k) :
    ⨆ μ, (rightTranslation
      (torusPoint (τ : H →ₐ[k] AddMonoidAlgebra k X) t)).eigenspace μ = ⊤ := by
  set g := torusPoint (τ : H →ₐ[k] AddMonoidAlgebra k X) t
  refine eq_top_iff.2 fun h _ => by_contra fun hh => ?_
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem hh
  let c (x : X) : WithConv (H →ₗ[k] k) := toConv (coefficient x ∘ₗ (τ : H →ₗc[k] _).toLinearMap)
  have hc (x : X) : g.toConvForm * c x = t (.ofAdd x) • c x := by
    have := LinearMap.convMul_comp_coalgHom_distrib
      (toConv (AddMonoidAlgebra.lift k k X t).toLinearMap) (toConv (coefficient x)) (τ : H →ₗc[k] _)
    rw [lift_mul_coefficient] at this
    exact (congrArg toConv this).symm
  have hx (x : X) : φ (formTranslateLinear k H (c x) h) = 0 := by
    refine hle (Submodule.mem_iSup_of_mem (t (.ofAdd x)) ?_)
    rw [Module.End.mem_eigenspace_iff]
    have := congrArg (fun a => formTranslateLinear k H a h) (hc x)
    simp only [formTranslateLinear_mul, map_smul] at this
    exact this
  have hq : ∑ i ∈ (ℛ k h).index, φ ((ℛ k h).left i) • τ ((ℛ k h).right i) = 0 := by
    ext x
    have h1 := ((ℛ k h).convMul_apply (toConv φ) (c x)).symm.trans
      ((apply_formTranslateLinear (toConv φ) (c x) h).symm.trans (hx x))
    have h2 := map_sum (coefficient (k := k) x)
      (fun i => φ ((ℛ k h).left i) • τ ((ℛ k h).right i)) (ℛ k h).index
    simp only [map_smul] at h2
    exact h2.trans h1
  have h1 := (ℛ k h).convMul_apply (toConv φ) 1
  rw [mul_one] at h1
  have h2 := congrArg (Coalgebra.counit (R := k)) hq
  rw [map_sum, map_zero] at h2
  refine hφ (h1.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2))
  rw [map_smul]
  exact congrArg _ (CoalgHomClass.counit_comp_apply τ ((ℛ k h).right i)).symm

end Torus

section Central

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A function that does not vanish at `1` does not vanish at some positive power of any point. -/
theorem exists_pow_toAlgHom_ne_zero (g : Points k H k) {f : H}
    (hf : (1 : Points k H k).toAlgHom f ≠ 0) : ∃ n, 0 < n ∧ (g ^ n).toAlgHom f ≠ 0 := by
  by_contra hn
  push Not at hn
  let w (n : ℕ) (i : (ℛ k f).index) : k := (g ^ n).toAlgHom ((ℛ k f).right i)
  have hw : ¬ LinearIndependent k w := fun h => not_finite_iff_infinite.2 inferInstance h.finite
  obtain ⟨s, c, hc, hex⟩ := not_linearIndependent_iff.1 hw
  obtain ⟨m, ⟨hm, hcm⟩, hmin⟩ := WellFounded.has_min Nat.lt_wfRel.wf {n | n ∈ s ∧ c n ≠ 0} hex
  have hi (i) (hi : i ∈ (ℛ k f).index) :
      ∑ n ∈ s, c n * (g ^ n).toAlgHom ((ℛ k f).right i) = 0 := by
    have := congrFun hc ⟨i, hi⟩
    rw [Finset.sum_apply] at this
    exact this
  have h0 : ∑ n ∈ s, c n * ((g ^ m)⁻¹ * g ^ n).toAlgHom f = 0 := by
    calc
      _ = ∑ i ∈ (ℛ k f).index, (g ^ m)⁻¹.toAlgHom ((ℛ k f).left i) *
          ∑ n ∈ s, c n * (g ^ n).toAlgHom ((ℛ k f).right i) := by
        simp only [toAlgHom_mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by ring
      _ = 0 := Finset.sum_eq_zero fun i hi' => by rw [hi i hi', mul_zero]
  rw [Finset.sum_eq_single_of_mem m hm, inv_mul_cancel] at h0
  · exact mul_ne_zero hcm hf h0
  · intro n hns hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · rw [not_not.1 fun h' => hmin n ⟨hns, h'⟩ h, zero_mul]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [add_assoc, pow_add, inv_mul_cancel_left, hn _ l.succ_pos, mul_zero]

variable [CharZero k] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- Some positive power of a central point of a split reductive group lies in the torus. -/
theorem exists_pow_eq_torusPoint (G : SplitReductiveGroup k H ι X Y) {z : Points k H k}
    (hz : z ∈ Subgroup.center (Points k H k)) : ∃ n, 0 < n ∧ ∃ t : Multiplicative X →* k,
      z ^ n = torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t := by
  obtain ⟨D, hP, hT⟩ := G.exists_cellDatum
  obtain ⟨f, hf, hcell⟩ := D.exists_cellFunction
  obtain ⟨n, hn, hne⟩ := exists_pow_toAlgHom_ne_zero z (f := f) hf
  obtain ⟨t, a, hta⟩ := hcell (z ^ n) (IsUnit.mk0 _ hne)
  refine ⟨n, hn, t, ?_⟩
  have ha : a = 0 := by
    funext i
    let s : Multiplicative X →* k :=
      cocharacterPoint (D.P.coroot' i) (Units.mk0 (2 : k) two_ne_zero)
    have hs : s (.ofAdd (D.P.root i)) = 4 := by
      simp [s, cocharacterPoint]
      norm_num
    have h1 := D.tor_cellPt s t a
    rw [hta, Subgroup.mem_center_iff.1 (Subgroup.pow_mem _ hz n), mul_inv_cancel_right, ← hta] at h1
    have h2 := congrFun (D.cellPoint_inj h1).2 i
    simp only [hs] at h2
    have h3 : 3 * a i = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_left three_ne_zero
  rw [← hta, ha, ← hT]
  exact cellPoint_zero D.isRootHom t

/-- A homomorphism of algebraic groups maps the central points of a split reductive group to
semisimple points. -/
theorem isSemisimplePoint_of_mem_center (G : SplitReductiveGroup k H ι X Y) {z : Points k H k}
    (hz : z ∈ Subgroup.center (Points k H k)) {H' : Type} [CommRing H'] [HopfAlgebra k H']
    (η : H' →ₐc[k] H) (f : Points k H k →* Points k H' k)
    (hf : ∀ g, (f g).toAlgHom = g.toAlgHom.comp (η : H' →ₐ[k] H)) : IsSemisimplePoint (f z) := by
  obtain ⟨n, hn, t, ht⟩ := exists_pow_eq_torusPoint G hz
  have hfn : f z ^ n =
      torusPoint ((G.torus.comp η : H' →ₐc[k] AddMonoidAlgebra k X) : H' →ₐ[k] _) t := by
    refine Points.toAlgHom_injective ?_
    rw [← map_pow, hf, ht]
    rfl
  let ρ : Points k H' k →* Module.End k H' :=
    { toFun g := rightTranslation g
      map_one' := formTranslateLinear_one
      map_mul' g g' := formTranslateLinear_mul g.toConvForm g'.toConvForm }
  have hinj : Function.Injective (ρ (f z)) := Function.LeftInverse.injective
    (g := ρ (f z)⁻¹) fun v => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h := iSup_eigenspace_torusPoint (G.torus.comp η) t
  rw [← hfn, show rightTranslation (f z ^ n) = rightTranslation (f z) ^ n from map_pow ρ _ n] at h
  exact isSemisimple_of_iSup_eigenspace_pow hinj hn h

end Central

end ComplementaryLemmas.SplitReductive
