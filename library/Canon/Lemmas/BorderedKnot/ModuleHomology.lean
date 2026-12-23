import Canon.BorderedKnot.VHomology
import Canon.Lemmas.BorderedKnot.BigradedModule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of a bigraded complex as homology of modules

## Main results

* `BorderedKnot.BigradedVComplex.exists_homology_equiv`
-/

open CategoryTheory Polynomial

namespace BorderedKnot.BigradedVComplex

set_option maxSynthPendingDepth 3

variable {w : ℚ} {C : BigradedVComplex w}

/-- The differential of a bigraded complex over `F[v]`, applied twice, as a short complex of modules
over `F[v]`. -/
noncomputable abbrev IsComplex.shortComplex (h : C.IsComplex) :
    ShortComplex (ModuleCat (ZMod 2)[X]) :=
  ModuleCat.shortComplexOfCompEqZero C.differential C.differential
    (C.isComplex_iff_differential.1 h).1

/-- Sums of homogeneous elements of one bidegree are homogeneous. -/
private theorem isHomogeneous_add_aux {d : ℤ} {s : ℚ} {y z : C.Gen →₀ (ZMod 2)[X]}
    (hy : C.IsHomogeneous d s y) (hz : C.IsHomogeneous d s z) : C.IsHomogeneous d s (y + z) := by
  intro g n h
  by_cases h0 : (y g).coeff n = 0
  · refine hz g n fun h1 => h ?_
    rw [Finsupp.add_apply, Polynomial.coeff_add, h0, h1, add_zero]
  · exact hy g n h0

/-- Every element is a sum of homogeneous elements of different bidegrees. -/
private theorem exists_sum_isHomogeneous_aux (z : C.Gen →₀ (ZMod 2)[X]) :
    ∃ f : ℤ × ℚ →₀ (C.Gen →₀ (ZMod 2)[X]), (∀ p, C.IsHomogeneous p.1 p.2 (f p)) ∧
      (f.sum fun _ y => y) = z := by
  classical
  let S : AddSubmonoid (C.Gen →₀ (ZMod 2)[X]) :=
    { carrier := {z | ∃ f : ℤ × ℚ →₀ (C.Gen →₀ (ZMod 2)[X]),
        (∀ p, C.IsHomogeneous p.1 p.2 (f p)) ∧ (f.sum fun _ y => y) = z}
      zero_mem' := ⟨0, fun _ _ _ h => (h (by simp)).elim, Finsupp.sum_zero_index⟩
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
        refine ⟨f + f', fun p => ?_, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl⟩
        rw [Finsupp.add_apply]
        exact isHomogeneous_add_aux (hf p) (hf' p) }
  change z ∈ S
  refine Finsupp.induction_linear z S.zero_mem (fun _ _ hy hz => S.add_mem hy hz) fun g q => ?_
  refine Polynomial.induction_on' q (fun p r hp hr => ?_) fun n a => ?_
  · rw [Finsupp.single_add]
    exact S.add_mem hp hr
  · refine ⟨Finsupp.single (C.maslov g, C.alexander g + n * w)
      (Finsupp.single g (Polynomial.monomial n a)), ?_, Finsupp.sum_single_index rfl⟩
    intro p k m h
    by_cases hp : (C.maslov g, C.alexander g + n * w) = p
    · subst hp
      rw [Finsupp.single_eq_same] at h
      by_cases hg : g = k
      · subst hg
        rw [Finsupp.single_eq_same] at h
        by_cases hn : n = m
        · subst hn
          exact ⟨rfl, rfl⟩
        · exact (h (by rw [Polynomial.coeff_monomial, if_neg hn])).elim
      · exact (h (by rw [Finsupp.single_apply, if_neg hg, Polynomial.coeff_zero])).elim
    · exact (h (by rw [Finsupp.single_apply, if_neg hp, Finsupp.zero_apply,
        Polynomial.coeff_zero])).elim

/-- The differential of a complex has bidegree `(-1, 0)`. -/
private theorem isHomogeneous_differential_aux (h : C.IsComplex) {d : ℤ} {s : ℚ}
    {z : C.Gen →₀ (ZMod 2)[X]} (hz : C.IsHomogeneous d s z) :
    C.IsHomogeneous (d - 1) s (C.differential z) := by
  have h2 := (C.isComplex_iff_differential.1 h).2
  first
  | apply h2
    exact hz
  | have hs : C.differential z =
        ∑ g ∈ z.support, z g • C.differential (Finsupp.single g 1) := by
      conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs]
    refine Finset.sum_induction _ (C.IsHomogeneous (d - 1) s)
      (fun _ _ => isHomogeneous_add_aux)
      (fun _ n h0 => (h0 (Polynomial.coeff_zero n)).elim) fun g _ k m hm => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, Polynomial.coeff_mul] at hm
    obtain ⟨x, hx, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have a := hz g x.1 (left_ne_zero_of_mul h0)
    have b := h2 g k x.2 (right_ne_zero_of_mul h0)
    rw [← Finset.mem_antidiagonal.1 hx, Nat.cast_add, add_mul]
    exact ⟨by rw [b.1, a.1], by linarith [a.2, b.2]⟩

/-- In a complex the homogeneous cycles generate the kernel of the differential. -/
private theorem cycles_eq_ker_aux (h : C.IsComplex) :
    C.cycles = LinearMap.ker C.differential := by
  refine le_antisymm (Submodule.span_le.2 fun z hz => hz.1) fun z hz => ?_
  obtain ⟨f, hf, rfl⟩ := exists_sum_isHomogeneous_aux z
  have hz' : ∑ q ∈ f.support, C.differential (f q) = 0 :=
    (map_sum C.differential (fun q => f q) f.support).symm.trans (LinearMap.mem_ker.1 hz)
  have hD : ∀ q, C.IsHomogeneous (q.1 - 1) q.2 (C.differential (f q)) :=
    fun q => isHomogeneous_differential_aux h (hf q)
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun p hp => Submodule.subset_span ⟨?_, p.1, p.2, hf p⟩
  refine LinearMap.mem_ker.2 (Finsupp.ext fun g => Polynomial.ext fun n => ?_)
  let φ : (C.Gen →₀ (ZMod 2)[X]) →+ ZMod 2 :=
    { toFun := fun y => (y g).coeff n
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  have hs : ∑ q ∈ f.support, φ (C.differential (f q)) = 0 :=
    (map_sum φ (fun q => C.differential (f q)) f.support).symm.trans
      ((congrArg (fun y => φ y) hz').trans (map_zero φ))
  by_contra hn
  have hn' : φ (C.differential (f p)) ≠ 0 :=
    fun h0 => hn (h0.trans (Polynomial.coeff_zero n).symm)
  have hs' : ∑ q ∈ f.support, φ (C.differential (f q)) = φ (C.differential (f p)) := by
    refine Finset.sum_eq_single_of_mem p hp fun q _ hq => ?_
    by_contra hq0
    have a := hD q g n hq0
    have b := hD p g n hn'
    exact hq (Prod.ext (sub_left_inj.1 (a.1.symm.trans b.1)) (a.2.symm.trans b.2))
  exact hn' (hs'.symm.trans hs)

/-- In a complex the homogeneous boundaries generate the image of the differential. -/
private theorem boundaries_eq_range_aux (h : C.IsComplex) :
    C.boundaries = LinearMap.range C.differential := by
  refine le_antisymm (Submodule.span_le.2 fun z hz => hz.1) ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨f, hf, rfl⟩ := exists_sum_isHomogeneous_aux z
  rw [Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun p _ => Submodule.subset_span
    ⟨LinearMap.mem_range_self _ _, p.1 - 1, p.2, isHomogeneous_differential_aux h (hf p)⟩

/-- Equal submodules have the same subquotients. -/
private theorem exists_subquotient_equiv_aux {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {K K' B B' : Submodule R M} (hK : K = K') (hB : B = B') :
    ∃ e : (K ⧸ B.comap K.subtype) ≃ₗ[R] (K' ⧸ B'.comap K'.subtype),
      ∀ z : K, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨z.1, hK.le z.2⟩ := by
  subst hK
  subst hB
  exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩

/-- **The homology of a bigraded complex over `F[v]`** is the homology of the complex of modules
over `F[v]` that its differential makes of the free module on the basis.  The elements of bidegree
`(d, s)` are the classes of the cycles of this bidegree. -/
theorem exists_homology_equiv (h : C.IsComplex) :
    ∃ e : C.homology ≃ₗ[(ZMod 2)[X]] h.shortComplex.homology, ∀ d s, e '' C.homologyPiece d s =
      {x | ∃ z : h.shortComplex.cycles,
        C.IsHomogeneous d s (h.shortComplex.iCycles z) ∧ h.shortComplex.homologyπ z = x} := by
  let S := h.shortComplex
  have hr : (LinearMap.range C.differential).comap (LinearMap.ker C.differential).subtype =
      LinearMap.range S.moduleCatToCycles := (LinearMap.range_codRestrict _ _ _).symm
  let e₁ : (LinearMap.ker C.differential ⧸
      (LinearMap.range C.differential).comap (LinearMap.ker C.differential).subtype)
      ≃ₗ[(ZMod 2)[X]] S.homology :=
    (Submodule.quotEquivOfEq _ _ hr).trans S.moduleCatHomologyIso.toLinearEquiv.symm
  have he : ∀ z : LinearMap.ker C.differential, e₁ (Submodule.Quotient.mk z) =
      S.homologyπ (S.moduleCatCyclesIso.inv z) := fun z =>
    (ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π z).symm
  have hi : ∀ z : LinearMap.ker C.differential, S.iCycles (S.moduleCatCyclesIso.inv z) = z.1 :=
    fun z => ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles z
  have hs : ∀ z : S.cycles, ∃ y : LinearMap.ker C.differential, S.moduleCatCyclesIso.inv y = z :=
    fun z => ⟨S.moduleCatCyclesIso.hom z,
      ConcreteCategory.congr_hom S.moduleCatCyclesIso.hom_inv_id z⟩
  have hc := cycles_eq_ker_aux h
  obtain ⟨e₀, he₀⟩ := exists_subquotient_equiv_aux hc (boundaries_eq_range_aux h)
  let e : C.homology ≃ₗ[(ZMod 2)[X]] S.homology := e₀.trans e₁
  let i : C.cycles → LinearMap.ker C.differential := fun z => ⟨z.1, hc.le z.2⟩
  have he' : ∀ z : C.cycles, e (Submodule.Quotient.mk z) =
      S.homologyπ (S.moduleCatCyclesIso.inv (i z)) := fun z =>
    (congrArg (fun x => e₁ x) (he₀ z)).trans (he (i z))
  refine ⟨e, fun d s => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : C.IsHomogeneous d s (i z).1 := hz
    exact ⟨S.moduleCatCyclesIso.inv (i z), (hi (i z)).symm ▸ hz', (he' z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := hs z
    have hy : C.IsHomogeneous d s y.1 := hi y ▸ hz
    let y' : C.cycles := ⟨y.1, hc.symm.le y.2⟩
    exact ⟨_, ⟨y', hy, rfl⟩, he' y'⟩

end BorderedKnot.BigradedVComplex
