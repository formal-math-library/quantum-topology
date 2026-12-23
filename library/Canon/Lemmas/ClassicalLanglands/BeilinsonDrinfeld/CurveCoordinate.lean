import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GraphIdeal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Uniformisers at finitely many points of an affine curve

Let `A` be a domain of finite type over an algebraically closed field.  An element of `A` is a
coordinate near a rational point with maximal ideal principal modulo its square when it is not in
the square up to a constant; `A` is then flat and, near the point, unramified over the polynomials
in it.  Finitely many discrete valuation rings of a field containing `k` have a common element
that is a uniformiser at each, up to a constant.
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Polynomial

variable {k : Type*} [Field k]

/-- A subspace family with a point outside each member has a common point outside all, over an
infinite field. -/
theorem exists_forall_notMem_of_forall_exists_notMem [Infinite k] {E : Type*} [AddCommGroup E]
    [Module k E] {ι : Type*} [Finite ι] (p : ι → Submodule k E) (h : ∀ i, ∃ x, x ∉ p i) :
    ∃ x, ∀ i, x ∉ p i := by
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p)
    (Set.eq_univ_of_forall fun x => by simpa using hne x)
  obtain ⟨x, hx⟩ := h i
  exact hx (hi ▸ Submodule.mem_top)

variable {A : Type*} [CommRing A] [Algebra k A]

/-- If `y - s y` generates `ker s` modulo its square, the differentials over `k[y]` are killed
by an element that does not vanish at `s`. -/
theorem exists_smul_kaehler_eq_zero [Algebra.FiniteType k A] [Algebra k[X] A]
    [IsScalarTower k k[X] A] (s : A →ₐ[k] k)
    (hgen : RingHom.ker s ≤ RingHom.ker s * RingHom.ker s ⊔
      Ideal.span {algebraMap k[X] A X - algebraMap k A (s (algebraMap k[X] A X))}) :
    ∃ r : A, r ∉ RingHom.ker s ∧ ∀ ω : KaehlerDifferential k[X] A, r • ω = 0 := by
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  set J : Ideal A := RingHom.ker s with hJ
  set Ω := KaehlerDifferential k[X] A
  set d := KaehlerDifferential.D k[X] A
  set y := algebraMap k[X] A X
  have hdy : d y = 0 := d.map_algebraMap X
  have hdk : ∀ c : k, d (algebraMap k A c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] A]
    exact d.map_algebraMap _
  have hdJ : ∀ j ∈ J, d j ∈ J • (⊤ : Submodule A Ω) := by
    intro j hj
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hgen hj)
    rw [map_add]
    refine add_mem ?_ ?_
    · refine Submodule.mul_induction_on ha (fun u hu v hv => ?_) fun u v hu hv => ?_
      · rw [Derivation.leibniz]
        exact add_mem (Submodule.smul_mem_smul hu trivial) (Submodule.smul_mem_smul hv trivial)
      · rw [map_add]
        exact add_mem hu hv
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      rw [Derivation.leibniz, map_sub, hdy, hdk, sub_zero, smul_zero, zero_add]
      exact Submodule.smul_mem_smul (by simp [hJ]) trivial
  have htop : (⊤ : Submodule A Ω) ≤ J • ⊤ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have := hdJ (a - algebraMap k A (s a)) (by simp [hJ])
    rw [map_sub, hdk, sub_zero] at this
    rwa [KaehlerDifferential.span_range_derivation]
  obtain ⟨r, hr, hrz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J ⊤
    Module.Finite.fg_top htop
  refine ⟨r, fun h => ?_, fun ω => hrz ω trivial⟩
  rw [hJ, RingHom.mem_ker, map_sub, map_one] at hr
  rw [RingHom.mem_ker.1 h, zero_sub, neg_eq_zero] at hr
  exact one_ne_zero hr

omit [Algebra k A] in
/-- An element killing the differentials over `k[y]` can be inverted to reach an unramified
algebra. -/
theorem formallyUnramified_of_smul_kaehler_eq_zero [Algebra k[X] A] {g : A}
    (hg : ∀ ω : KaehlerDifferential k[X] A, g • ω = 0) (A' : Type*) [CommRing A'] [Algebra A A']
    [Algebra k[X] A'] [IsScalarTower k[X] A A'] [IsLocalization.Away g A'] :
    Algebra.FormallyUnramified k[X] A' := by
  rw [Algebra.formallyUnramified_iff]
  refine subsingleton_of_forall_eq 0 fun ω => ?_
  obtain ⟨⟨m, r⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers g)
    (KaehlerDifferential.map k[X] k[X] A A') ω
  have : g • ω = 0 := by
    obtain ⟨n, hn⟩ := r.2
    have hu : IsUnit (algebraMap A A' (r : A)) := IsLocalization.map_units A' r
    have h0 : (r : A) • (g • ω) = 0 := by
      rw [smul_comm, show (r : A) • ω = _ from hm, ← map_smul, hg, map_zero]
    rw [← algebraMap_smul A' (r : A)] at h0
    exact hu.smul_eq_zero.1 h0
  rw [← algebraMap_smul A' g] at this
  exact (IsLocalization.Away.algebraMap_isUnit (S := A') g).smul_eq_zero.1 this

variable [IsAlgClosed k] [IsDomain A]

/-- A non-constant element of a domain over an algebraically closed field makes it a flat
`k[X]`-algebra. -/
theorem flat_aeval_of_forall_ne_algebraMap (y : A) (hy : ∀ c : k, y ≠ algebraMap k A c) :
    (Polynomial.aeval y : k[X] →ₐ[k] A).toRingHom.Flat := by
  have hinj : Function.Injective (Polynomial.aeval y : k[X] →ₐ[k] A) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C, map_multiset_prod] at hp
    rcases mul_eq_zero.1 hp with h | h
    · rw [map_eq_zero, leadingCoeff_eq_zero] at h
      exact hp0 h
    · obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hq0
      exact hy c hq0
  let _ : Algebra k[X] A := (Polynomial.aeval y : k[X] →ₐ[k] A).toRingHom.toAlgebra
  have : FaithfulSMul k[X] A := (faithfulSMul_iff_algebraMap_injective k[X] A).2 hinj
  show Module.Flat k[X] A
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

omit [IsAlgClosed k] [IsDomain A] in
/-- An element that is not constant modulo the square of the ideal of a point generates that
ideal modulo its square, when one element does. -/
theorem le_sq_sup_of_sub_notMem_sq (s : A →ₐ[k] k) {t : A} (ht : t ∈ RingHom.ker s)
    (hle : RingHom.ker s ≤ RingHom.ker s * RingHom.ker s ⊔ Ideal.span {t}) {y : A}
    (hy : y - algebraMap k A (s y) ∉ RingHom.ker s * RingHom.ker s) :
    RingHom.ker s ≤
      RingHom.ker s * RingHom.ker s ⊔ Ideal.span {y - algebraMap k A (s y)} := by
  have hsub : ∀ a : A, a - algebraMap k A (s a) ∈ RingHom.ker s := fun a => by simp
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hle (hsub y))
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hv : s v ≠ 0 := fun h => hy (by
    rw [← hab]; exact add_mem ha (Ideal.mul_mem_mul (RingHom.mem_ker.2 h) ht))
  refine hle.trans (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 ?_))
  have key : t = algebraMap k A (s v)⁻¹ * (y - algebraMap k A (s y)) -
      algebraMap k A (s v)⁻¹ * (a + (v - algebraMap k A (s v)) * t) := by
    rw [← hab, ← mul_sub]
    ring_nf
    rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]
  rw [key]
  exact sub_mem (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (add_mem ha (Ideal.mul_mem_mul (hsub v) ht))))

/-- **A common uniformiser up to constants**: finitely many valuation subrings of a field
containing an infinite field `k`, each with residue field `k` and a generator of its maximal
ideal, have a common element `f` with `f - f(i)` a generator of the `i`th maximal ideal. -/
theorem exists_common_uniformizer {k K : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
    {ι : Type*} [Finite ι] (O : ι → ValuationSubring K) 
    (hk : ∀ i x, algebraMap k K x ∈ O i)
    (ev : ∀ i, O i →+* k) (hev : ∀ i x, ev i ⟨algebraMap k K x, hk i x⟩ = x)
    (t : ∀ i, O i) (ht : ∀ i, RingHom.ker (ev i) = Ideal.span {t i}) (ht0 : ∀ i, t i ≠ 0) :
    ∃ (f : K) (hf : ∀ i, f ∈ O i), ∀ i,
      RingHom.ker (ev i) = Ideal.span {(⟨f, hf i⟩ - ⟨algebraMap k K (ev i ⟨f, hf i⟩), hk i _⟩ : O i)} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hlocal : ∀ i (u : O i), ev i u ≠ 0 → IsUnit u := by
    intro i u hu
    by_contra hnu
    refine hu ?_
    have hker : RingHom.ker (ev i) = IsLocalRing.maximalIdeal (O i) :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun x => ⟨_, hev i x⟩)
    rw [← RingHom.mem_ker, hker]
    exact hnu
  let L : Submodule k K :=
    { carrier := {x | ∀ i, x ∈ O i}
      add_mem' := fun ha hb i => add_mem (ha i) (hb i)
      zero_mem' := fun i => zero_mem _
      smul_mem' := fun r a ha i => by rw [Algebra.smul_def]; exact mul_mem (hk i r) (ha i) }
  let δ : ∀ i, L → O i := fun i x =>
    ⟨x, x.2 i⟩ - ⟨algebraMap k K (ev i ⟨x, x.2 i⟩), hk i _⟩
  have hδadd : ∀ i x y, δ i (x + y) = δ i x + δ i y := by
    intro i x y
    have he : (⟨((x + y : L) : K), (x + y).2 i⟩ : O i) = ⟨x, x.2 i⟩ + ⟨y, y.2 i⟩ := rfl
    apply Subtype.ext
    change ((x + y : L) : K) - algebraMap k K (ev i _) =
      ((x : K) - algebraMap k K (ev i _)) + ((y : K) - algebraMap k K (ev i _))
    rw [he, map_add, map_add]
    push_cast
    ring
  have hδsmul : ∀ i (r : k) x, δ i (r • x) = ⟨algebraMap k K r, hk i r⟩ * δ i x := by
    intro i r x
    have he : (⟨((r • x : L) : K), (r • x).2 i⟩ : O i) = ⟨algebraMap k K r, hk i r⟩ * ⟨x, x.2 i⟩ :=
      Subtype.ext (Algebra.smul_def r (x : K))
    apply Subtype.ext
    change ((r • x : L) : K) - algebraMap k K (ev i _) =
      algebraMap k K r * ((x : K) - algebraMap k K (ev i _))
    rw [he, map_mul, hev, map_mul, mul_sub]
    congr 1
    exact Algebra.smul_def r (x : K)
  let N : ι → Submodule k L := fun i =>
    { carrier := {x | δ i x ∈ Ideal.span {t i * t i}}
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, hδadd]; exact add_mem ha hb
      zero_mem' := by
        have : δ i 0 = 0 := by simpa using hδadd i 0 0
        rw [Set.mem_ofPred_eq, this]; exact zero_mem _
      smul_mem' := fun r a ha => by
        rw [Set.mem_ofPred_eq, hδsmul]; exact Ideal.mul_mem_left _ _ ha }
  have hN : ∀ i, ∃ x, x ∉ N i := by
    intro i
    -- the values to avoid
    let bad : ι → k := fun j => if h : (t i : K) ∈ O j then ev j ⟨t i, h⟩ else 0
    obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (Finset.univ.image bad ∪ {0})
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_or, not_exists] at hd
    obtain ⟨hbad, hd0⟩ := hd
    set u : K := (t i : K) with hu
    have hne : u - algebraMap k K d ≠ 0 := by
      intro h
      have he : t i = ⟨algebraMap k K d, hk i d⟩ := Subtype.ext (sub_eq_zero.1 h)
      have h0 : ev i (t i) = 0 := by rw [← RingHom.mem_ker, ht]; exact Ideal.subset_span rfl
      rw [he, hev] at h0
      exact hd0 h0
    have hmem : ∀ j, (u - algebraMap k K d)⁻¹ ∈ O j := by
      intro j
      by_cases h : u ∈ O j
      · have hunit : IsUnit (⟨u, h⟩ - ⟨algebraMap k K d, hk j d⟩ : O j) := by
          refine hlocal j _ ?_
          rw [map_sub, hev, sub_ne_zero]
          have := hbad j
          rwa [show bad j = ev j ⟨u, h⟩ from dif_pos h] at this
        obtain ⟨v, hv⟩ := hunit
        have hv' : (((v⁻¹ : (O j)ˣ) : O j) : K) * (u - algebraMap k K d) = 1 := by
          have := congrArg (fun w : O j => (w : K)) v.inv_mul
          rw [hv] at this
          exact this
        rw [← eq_inv_of_mul_eq_one_left hv']
        exact SetLike.coe_mem _
      · have hu' : u⁻¹ ∈ O j := ((O j).mem_or_inv_mem u).resolve_left h
        have hu0 : ev j ⟨u⁻¹, hu'⟩ = 0 := by
          by_contra hcon
          obtain ⟨v, hv⟩ := hlocal j _ hcon
          have hv' : (((v⁻¹ : (O j)ˣ) : O j) : K) * u⁻¹ = 1 := by
            have := congrArg (fun w : O j => (w : K)) v.inv_mul
            rw [hv] at this
            exact this
          exact h (by rw [← inv_inv u, ← eq_inv_of_mul_eq_one_left hv']; exact SetLike.coe_mem _)
        have hunit : IsUnit (1 - ⟨algebraMap k K d, hk j d⟩ * ⟨u⁻¹, hu'⟩ : O j) :=
          hlocal j _ (by rw [map_sub, map_one, map_mul, hu0, mul_zero, sub_zero]; exact one_ne_zero)
        obtain ⟨v, hv⟩ := hunit
        have hv' : (((v⁻¹ : (O j)ˣ) : O j) : K) * (1 - algebraMap k K d * u⁻¹) = 1 := by
          have := congrArg (fun w : O j => (w : K)) v.inv_mul
          rw [hv] at this
          exact this
        have hu00 : u ≠ 0 := fun h' => h (h' ▸ zero_mem _)
        have hprod : (u⁻¹ * (((v⁻¹ : (O j)ˣ) : O j) : K)) * (u - algebraMap k K d) = 1 := by
          rw [← hv']
          field_simp
        rw [← eq_inv_of_mul_eq_one_left hprod]
        exact mul_mem hu' (SetLike.coe_mem _)
    refine ⟨⟨_, hmem⟩, fun h => ?_⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (show δ i ⟨_, hmem⟩ ∈ Ideal.span {t i * t i} from h)
    set z : O i := ⟨(u - algebraMap k K d)⁻¹, hmem i⟩
    set D : O i := ⟨algebraMap k K d, hk i d⟩
    have ht' : ev i (t i) = 0 := by rw [← RingHom.mem_ker, ht]; exact Ideal.subset_span rfl
    have hz : z * (t i - D) = 1 := Subtype.ext (inv_mul_cancel₀ hne)
    have hevz : ev i z = -d⁻¹ := by
      have := congrArg (ev i) hz
      rw [map_mul, map_sub, ht', hev, zero_sub, map_one] at this
      rw [← inv_neg]
      exact eq_inv_of_mul_eq_one_left this
    have hδz : δ i ⟨_, hmem⟩ = z - ⟨algebraMap k K (-d⁻¹), hk i _⟩ := by
      rw [← hevz]
    have hkey : (z - ⟨algebraMap k K (-d⁻¹), hk i _⟩) * (t i - D) * D = t i := by
      rw [sub_mul, hz, sub_mul, one_mul]
      apply Subtype.ext
      change algebraMap k K d - algebraMap k K (-d⁻¹) * ((t i : K) - algebraMap k K d) *
        algebraMap k K d = t i
      rw [mul_right_comm, ← map_mul, neg_mul, inv_mul_cancel₀ hd0]
      simp
    rw [← hδz, ← hw] at hkey
    have h1 : w * (t i - D) * D * t i = 1 :=
      mul_right_cancel₀ (ht0 i) (by rw [one_mul]; exact Eq.trans (by ring) hkey)
    have := congrArg (ev i) h1
    simp [ht'] at this
  obtain ⟨f, hf⟩ := exists_forall_notMem_of_forall_exists_notMem N hN
  refine ⟨f, f.2, fun i => ?_⟩
  have hmem : δ i f ∈ RingHom.ker (ev i) := by
    simp only [RingHom.mem_ker, δ, map_sub, hev, sub_self]
  rw [ht i] at hmem ⊢
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hmem
  have hvu : IsUnit v := hlocal i v fun h0 => hf i (by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 (show v ∈ Ideal.span {t i} by
      rw [← ht]; exact h0)
    exact Ideal.mem_span_singleton'.2 ⟨w, by rw [← hv]; ring⟩)
  exact Ideal.span_singleton_eq_span_singleton.2 ⟨hvu.unit, by rw [IsUnit.unit_spec, mul_comm]; exact hv⟩

end BeilinsonDrinfeldGrassmannian
