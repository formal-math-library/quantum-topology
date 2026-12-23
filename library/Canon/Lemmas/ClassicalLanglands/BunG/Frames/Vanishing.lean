/-
Openness of the vanishing of the first cohomology of a twisted bundle, with local frames.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Support

/-!
# The open set where a twisted bundle has no first cohomology

Surjectivity of the twisted Čech map of a family of torsors persists when the twist grows.  If it
holds after base change to the residue field of a prime it holds on a basic open around the
prime, and on a smaller one both the twist and the next one have frames of sections.

* `ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_mono`: monotonicity in the twist.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_frames_of_surjective_residue`: local frames for
  two successive twists around a point with surjective Čech map.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u

/-- A map whose cokernel is killed by a unit of an algebra is surjective over that algebra. -/
theorem LinearMap.surjective_baseChange_of_isUnit {R R' L L' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] (D : L →ₗ[R] L')
    {g : R} (hg : ∀ v, g • v ∈ LinearMap.range D) (hu : IsUnit (algebraMap R R' g)) :
    Function.Surjective (D.baseChange R') := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact ⟨x + y, map_add _ x y⟩
  | tmul s v =>
    obtain ⟨x, hx⟩ := hg v
    obtain ⟨u, hu⟩ := hu
    refine ⟨((↑u⁻¹ : R') * s) ⊗ₜ x, ?_⟩
    rw [LinearMap.baseChange_tmul, hx, ← TensorProduct.smul_tmul, Algebra.smul_def, ← hu,
      Units.mul_inv_cancel_left]

namespace ClassicalLanglands.BunG

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

namespace TwoChartTorsor

variable {T : TwoChartTorsor H C R} {m : ℤ}

/-- Surjectivity of the twisted Čech map persists when the twist grows. -/
theorem surjective_cech_mono (hT : Function.Surjective (T.cech c m)) {m' : ℤ} (hm : m ≤ m') :
    Function.Surjective (T.cech c m') := by
  induction m', hm using Int.leInduction with
  | base => exact hT
  | succ j _ ih =>
    intro y
    obtain ⟨x, hx⟩ := ih ((↑(C.coord R)⁻¹ : R ⊗[k] C.A) • y)
    refine ⟨(((1 : R) ⊗ₜ[k] C.t) • x.1, x.2), ?_⟩
    have ht : (C.res₀ R).restrictScalars k (1 ⊗ₜ[k] C.t) = (C.coord R : R ⊗[k] C.A) :=
      C.res₀_tmul_t R
    have hy := congrArg ((C.coord R : R ⊗[k] C.A) • ·) hx
    simp only [smul_smul, Units.mul_inv, one_smul] at hy
    rw [← hy]
    simp only [cech, LinearMap.coe_mk, AddHom.coe_mk, AffineTorsor.Hom.mapRows_smul, ht, smul_sub,
      smul_smul]
    rw [zpow_add, zpow_one, mul_comm (C.coord R ^ j), Units.val_mul]

/-- A finite module vanishing at a residue field is killed by an element off the prime. -/
theorem _root_.Module.exists_notMem_forall_smul_eq_zero {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] (p : PrimeSpectrum A)
    (h : Subsingleton (p.asIdeal.ResidueField ⊗[A] M)) :
    ∃ g, g ∉ p.asIdeal ∧ ∀ x : M, g • x = 0 := by
  have hp : p ∉ Module.support A M := fun hs ↦ not_nontrivial_iff_subsingleton.2 h
    ((Module.mem_support_iff_nontrivial_residueField_tensorProduct p).1 hs)
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hp
  obtain ⟨g, hg, hgp⟩ := hp
  exact ⟨g, hgp, Module.mem_annihilator.1 hg⟩

/-- Around a prime at whose residue field the Čech map is surjective it is surjective. -/
theorem exists_surjective_of_surjective_residue (hc : FDComod.IsComatrix (k := k) c)
    (p : Ideal R) [p.IsPrime] {T₀ : TwoChartTorsor H C p.ResidueField}
    (h₀ : Hom (IsScalarTower.toAlgHom k R p.ResidueField) T T₀)
    (hs : Function.Surjective (T₀.cech c m)) :
    ∃ g, g ∉ p ∧ ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R'), Hom f T T' → IsUnit (f g) →
        Function.Surjective (T'.cech c m) := by
  let D := T.cechBase c m
  let Q := T.P.rows c ⧸ LinearMap.range D
  have : Module.Finite R Q := by
    obtain ⟨N, ψ, hψ⟩ := T.exists_surjective_coprod hc m
    refine Module.Finite.of_surjective ((LinearMap.range D).mkQ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨-x, by simp [D]⟩⟩
  obtain ⟨e, e', -, he⟩ := Hom.exists_cechEquiv (m := m) h₀ hc
  have hsurj : Function.Surjective (D.baseChange p.ResidueField) := fun y ↦ by
    obtain ⟨x, hx⟩ := T₀.surjective_cechBase_iff.2 hs (e' y)
    exact ⟨e.symm x, e'.injective (by rw [← he, e.apply_symm_apply, hx])⟩
  have hQ : Subsingleton (p.ResidueField ⊗[R] Q) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective p.ResidueField
      (Submodule.mkQ_surjective (LinearMap.range D)) z
    obtain ⟨x, rfl⟩ := hsurj y
    rw [LinearMap.baseChange_eq_ltensor, ← LinearMap.lTensor_comp_apply,
      LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  obtain ⟨g, hgp, hg⟩ := Module.exists_notMem_forall_smul_eq_zero ⟨p, inferInstance⟩ hQ
  refine ⟨g, hgp, fun R' _ _ f T' h hunit ↦ T'.surjective_cechBase_iff.1 fun y ↦ ?_⟩
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨e, e', -, he⟩ :=
    Hom.exists_cechEquiv (m := m) (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc
  obtain ⟨x, hx⟩ := D.surjective_baseChange_of_isUnit
    (fun v ↦ (Submodule.Quotient.mk_eq_zero _).1
      ((Submodule.Quotient.mk_smul _ _ _).trans (hg _))) hunit (e'.symm y)
  exact ⟨e x, (he x).trans (by rw [hx, e'.apply_symm_apply])⟩

/-- Around a prime at whose residue field the Čech map of a twist is surjective there are frames
of sections of the twist and of the next one. -/
theorem exists_frames_of_surjective_residue (hc : FDComod.IsComatrix (k := k) c)
    (p : Ideal R) [p.IsPrime] {T₀ : TwoChartTorsor H C p.ResidueField}
    (h₀ : Hom (IsScalarTower.toAlgHom k R p.ResidueField) T T₀)
    (hs : Function.Surjective (T₀.cech c (m - 1))) :
    ∃ g, g ∉ p ∧ ∃ a b : ℕ, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R'), Hom f T T' → IsUnit (f g) →
        Function.Surjective (T'.cech c (m - 1)) ∧
          (∃ v : Fin a → _, T'.IsFrame c m v) ∧ ∃ w : Fin b → _, T'.IsFrame c (m - 1) w := by
  obtain ⟨g₁, hg₁, hsurj⟩ := exists_surjective_of_surjective_residue hc p h₀ hs
  let L := Localization.Away g₁
  obtain ⟨T₁, ⟨h₁⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R L)
  have hT₁ := hsurj L _ T₁ h₁ (IsLocalization.Away.algebraMap_isUnit g₁)
  obtain ⟨s, hs₁, hfr⟩ := T₁.exists_localFrame hc (surjective_cech_mono hT₁ (sub_le_self m one_pos.le))
  obtain ⟨s', hs₁', hfr'⟩ := T₁.exists_localFrame hc hT₁
  let q := p.map (algebraMap R L)
  have hdisj : Disjoint (Submonoid.powers g₁ : Set R) p :=
    (Ideal.disjoint_powers_iff_notMem g₁ (Ideal.IsPrime.isRadical ‹_›)).2 hg₁
  have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ p ‹_› hdisj
  have hpick : ∀ (t : Set L), Ideal.span t = ⊤ → ∃ x ∈ t, x ∉ q := fun t ht ↦ by
    by_contra hne
    push Not at hne
    exact hq.ne_top (top_le_iff.1 (ht ▸ Ideal.span_le.2 hne))
  obtain ⟨x, hx, hxq⟩ := hpick s hs₁
  obtain ⟨x', hx', hxq'⟩ := hpick s' hs₁'
  obtain ⟨a, ha⟩ := hfr x hx
  obtain ⟨b, hb⟩ := hfr' x' hx'
  obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj g₁ (x * x')
  refine ⟨g₁ * r, ?_, a, b, fun R' _ _ f T' h hunit ↦ ?_⟩
  · refine fun hmem ↦ (‹p.IsPrime›.mem_or_mem hmem).elim hg₁ fun hr' ↦ ?_
    have : algebraMap R L r ∈ q := Ideal.mem_map_of_mem _ hr'
    rw [← hr] at this
    refine (hq.mem_or_mem this).elim (fun h ↦ (hq.mem_or_mem h).elim hxq hxq') fun h ↦ ?_
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      ((IsLocalization.Away.algebraMap_isUnit g₁).pow j))
  rw [map_mul] at hunit
  obtain ⟨hu₁, hur⟩ := IsUnit.mul_iff.1 hunit
  let ψ : L →ₐ[k] R' := IsLocalization.liftAlgHom (M := Submonoid.powers g₁) (f := f)
    (fun y ↦ by
      obtain ⟨i, hi⟩ := y.2
      rw [← hi, map_pow]
      exact hu₁.pow i)
  have hψ : ∀ z, ψ (algebraMap R L z) = f z := fun z ↦ by
    simp [ψ, IsLocalization.liftAlgHom_apply]
  obtain ⟨h', -⟩ := h₁.existsUnique_factor (χ := ψ) (fun z ↦ (hψ z).symm) h
  have hux : IsUnit (ψ x) ∧ IsUnit (ψ x') := by
    have := congrArg ψ hr
    rw [map_mul, map_mul, map_pow, hψ, hψ] at this
    exact IsUnit.mul_iff.1 (IsUnit.mul_iff.1 (this ▸ hur)).1
  exact ⟨h'.surjective_cech hc hT₁, ha R' ψ T' h' hux.1, hb R' ψ T' h' hux.2⟩

end TwoChartTorsor

end ClassicalLanglands.BunG
