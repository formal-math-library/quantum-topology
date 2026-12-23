/-
Tate's residue of two elements acting on a space with a nearly stable subspace.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.FiniteRankTrace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tate's residue

A commutative algebra `R` acts on a space `V` and `A` is a subspace with `(r • A + A) / A` finite
dimensional for every `r`.  Compressing two commuting multiplications to `A` by a projection gives
endomorphisms with a commutator of finite rank; its trace is the residue of `f dg` at `A`.  It does
not depend on the projection, it is a derivation in `g`, it vanishes on a stable subspace, it adds
up over a decomposition of `A`, and it is natural in equivariant embeddings.

## Main definitions

* `CurveField.IsNearlyStable`, `CurveField.residue`.

## Main results

* `CurveField.residue_congr`, `CurveField.residue_mul_right`, `CurveField.residue_add_of_disjoint`,
  `CurveField.residue_eq_zero_of_stable`, `CurveField.residue_map`, `CurveField.residue_inv_self`.
-/

open LinearMap
open scoped LinearMap.FiniteRangeSetoid

namespace CurveField

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {V : Type*} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]

variable (V) in
/-- Multiplication by an element, as a `k`-linear map. -/
abbrev mulOp (r : R) : V →ₗ[k] V :=
  Algebra.lsmul k k V r

variable (R) in
/-- `(r • A + A) / A` is finite dimensional for every `r`. -/
def IsNearlyStable (A : Submodule k V) : Prop :=
  ∀ r : R, (A.mkQ ∘ₗ mulOp V r ∘ₗ A.subtype).HasFiniteRange

/-- A chosen projection onto a subspace. -/
noncomputable def proj (A : Submodule k V) : V →ₗ[k] A :=
  A.subtype.leftInverse

omit [Module R V] in
/-- The projection is the identity on the subspace. -/
theorem proj_comp_subtype (A : Submodule k V) : proj A ∘ₗ A.subtype = LinearMap.id :=
  LinearMap.leftInverse_comp_of_inj (Submodule.ker_subtype A)

omit [Module R V] in
/-- The projection is the identity on the subspace. -/
theorem proj_coe (A : Submodule k V) (a : A) : proj A a = a :=
  LinearMap.congr_fun (proj_comp_subtype A) a

/-- The compression of a multiplication to the subspace. -/
noncomputable def compress (A : Submodule k V) (r : R) : A →ₗ[k] A :=
  proj A ∘ₗ mulOp V r ∘ₗ A.subtype

/-- **Tate's residue** of `f dg` at a subspace. -/
noncomputable def residue (A : Submodule k V) (f g : R) : k :=
  (compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f).finiteRankTrace

omit [Module R V] in
/-- Maps killing a subspace agree up to finite rank on any map nearly into it. -/
theorem comp_equiv_zero_of_ker {W U : Type*} [AddCommGroup W] [Module k W] [AddCommGroup U]
    [Module k U] (A : Submodule k V) {φ : V →ₗ[k] U} (hφ : A ≤ LinearMap.ker φ)
    {ψ : W →ₗ[k] V} (hψ : (A.mkQ ∘ₗ ψ).HasFiniteRange) : φ ∘ₗ ψ ≈ 0 := by
  rw [FiniteRangeSetoid.equiv_zero_iff_hasFiniteRange,
    show φ ∘ₗ ψ = A.liftQ φ hφ ∘ₗ (A.mkQ ∘ₗ ψ) by rw [← comp_assoc, Submodule.liftQ_mkQ]]
  exact hψ.comp_left _

/-- Any projection gives the same compressions up to finite rank. -/
theorem compress_equiv {A : Submodule k V} (hA : IsNearlyStable R A) {π : V →ₗ[k] A}
    (hπ : ∀ a : A, π a = a) (r : R) : π ∘ₗ mulOp V r ∘ₗ A.subtype ≈ compress A r := by
  rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange, compress, ← LinearMap.sub_comp,
    ← FiniteRangeSetoid.equiv_zero_iff_hasFiniteRange]
  exact comp_equiv_zero_of_ker A (fun a ha => by
    simp [show π a = ⟨a, ha⟩ from hπ ⟨a, ha⟩, show proj A a = ⟨a, ha⟩ from proj_coe A ⟨a, ha⟩])
    (hA r)

/-- The compression of a product. -/
theorem compress_mul_equiv {A : Submodule k V} (hA : IsNearlyStable R A) (f g : R) :
    compress A (f * g) ≈ compress A f ∘ₗ compress A g := by
  rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange,
    ← FiniteRangeSetoid.equiv_zero_iff_hasFiniteRange]
  have h : compress A (f * g) - compress A f ∘ₗ compress A g =
      ((proj A ∘ₗ mulOp V f) ∘ₗ (LinearMap.id - A.subtype ∘ₗ proj A)) ∘ₗ
        (mulOp V g ∘ₗ A.subtype) := by
    ext a
    simp [compress, sub_eq_add_neg]
  rw [h]
  exact comp_equiv_zero_of_ker A (fun a ha => by simp [show proj A a = ⟨a, ha⟩ from proj_coe A ⟨a, ha⟩])
    (hA g)

/-- A commutator of compressions has finite rank. -/
theorem hasFiniteRange_commutator {A : Submodule k V} (hA : IsNearlyStable R A) (f g : R) :
    (compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f).HasFiniteRange := by
  rw [← FiniteRangeSetoid.equiv_iff_hasFiniteRange]
  exact Setoid.trans (Setoid.symm (compress_mul_equiv hA f g))
    (mul_comm f g ▸ compress_mul_equiv hA g f)

omit [Module R V] in
/-- The trace of a commutator does not change when the maps change by finite rank. -/
theorem commutator_congr {f f' g g' : V →ₗ[k] V} (hf : f ≈ f') (hg : g ≈ g')
    (h : (f ∘ₗ g - g ∘ₗ f).HasFiniteRange) :
    (f' ∘ₗ g' - g' ∘ₗ f').HasFiniteRange ∧
      (f' ∘ₗ g' - g' ∘ₗ f').finiteRankTrace = (f ∘ₗ g - g ∘ₗ f).finiteRankTrace := by
  rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hf hg
  have hsplit : f' ∘ₗ g' - g' ∘ₗ f' = (f ∘ₗ g - g ∘ₗ f) -
      ((f - f') ∘ₗ g' - g' ∘ₗ (f - f')) - (f ∘ₗ (g - g') - (g - g') ∘ₗ f) := by
    simp only [sub_comp, comp_sub]
    abel
  have h1 := (hf.comp_right g').sub (hf.comp_left g')
  have h2 := (hg.comp_left f).sub (hg.comp_right f)
  refine ⟨hsplit ▸ (h.sub h1).sub h2, ?_⟩
  rw [hsplit, finiteRankTrace_sub (h.sub h1) h2, finiteRankTrace_sub h h1,
    finiteRankTrace_sub (hf.comp_right g') (hf.comp_left g'),
    finiteRankTrace_sub (hg.comp_left f) (hg.comp_right f),
    finiteRankTrace_comp_comm' hf, finiteRankTrace_comp_comm f hg]
  simp

/-- The residue may be computed with any maps equal to the compressions up to finite rank. -/
theorem residue_congr {A : Submodule k V} (hA : IsNearlyStable R A) {f g : R} {a b : A →ₗ[k] A}
    (ha : compress A f ≈ a) (hb : compress A g ≈ b) :
    residue A f g = (a ∘ₗ b - b ∘ₗ a).finiteRankTrace :=
  (commutator_congr ha hb (hasFiniteRange_commutator hA f g)).2.symm

/-- The residue is additive in the first variable. -/
theorem residue_add_left {A : Submodule k V} (hA : IsNearlyStable R A) (f f' g : R) :
    residue A (f + f') g = residue A f g + residue A f' g := by
  rw [residue, residue, residue, ← finiteRankTrace_add (hasFiniteRange_commutator hA f g)
    (hasFiniteRange_commutator hA f' g)]
  congr 1
  simp only [compress, mulOp, map_add, add_comp, comp_add]
  abel

/-- The residue commutes with scalars in the first variable. -/
theorem residue_smul_left {A : Submodule k V} (hA : IsNearlyStable R A) (c : k) (f g : R) :
    residue A (c • f) g = c * residue A f g := by
  rw [residue, residue, ← finiteRankTrace_smul (hasFiniteRange_commutator hA f g)]
  congr 1
  simp only [compress, mulOp, map_smul, smul_comp, comp_smul, smul_sub]

/-- The residue is alternating. -/
theorem residue_swap {A : Submodule k V} (hA : IsNearlyStable R A) (f g : R) :
    residue A f g = -residue A g f := by
  have h := finiteRankTrace_add (hasFiniteRange_commutator hA f g) (hasFiniteRange_commutator hA g f)
  rw [sub_add_sub_cancel, sub_self, finiteRankTrace_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **The residue is a derivation in the second variable.** -/
theorem residue_mul_right {A : Submodule k V} (hA : IsNearlyStable R A) (a g h : R) :
    residue A a (g * h) = residue A (a * g) h + residue A (h * a) g := by
  set α := compress A a
  set β := compress A g
  set γ := compress A h
  have h1 := residue_congr hA (Setoid.refl α) (compress_mul_equiv hA g h)
  have h2 := residue_congr hA (compress_mul_equiv hA a g) (Setoid.refl γ)
  have h3 := residue_congr hA (compress_mul_equiv hA h a) (Setoid.refl β)
  have f2 := (commutator_congr (compress_mul_equiv hA a g) (Setoid.refl γ)
    (hasFiniteRange_commutator hA (a * g) h)).1
  have f3 := (commutator_congr (compress_mul_equiv hA h a) (Setoid.refl β)
    (hasFiniteRange_commutator hA (h * a) g)).1
  rw [h1, h2, h3, ← finiteRankTrace_add f2 f3]
  congr 1
  simp only [comp_assoc]
  abel

/-- A subspace stable under an element is nearly stable under it. -/
theorem isNearlyStable_of_stable {A : Submodule k V} (h : ∀ r : R, ∀ v ∈ A, r • v ∈ A) :
    IsNearlyStable R A := fun r => by
  rw [show A.mkQ ∘ₗ mulOp V r ∘ₗ A.subtype = 0 from
    LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero A).2 (h r a a.2)]
  exact HasFiniteRange.zero

/-- The residue is zero when both elements keep the subspace. -/
theorem residue_eq_zero_of_stable {A : Submodule k V} {f g : R} (hf : ∀ v ∈ A, f • v ∈ A)
    (hg : ∀ v ∈ A, g • v ∈ A) : residue A f g = 0 := by
  have h : ∀ {r : R} (hr : ∀ v ∈ A, r • v ∈ A) (a : A), compress A r a = ⟨r • (a : V), hr a a.2⟩ :=
    fun hr a => proj_coe A ⟨_, hr a a.2⟩
  rw [residue, show compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f = 0 from
    LinearMap.ext fun a => Subtype.ext (by simp [h hf, h hg, smul_comm f g])]
  exact finiteRankTrace_zero

/-- The residue on a finite-dimensional subspace is zero. -/
theorem residue_eq_zero_of_finiteDimensional {A : Submodule k V} [FiniteDimensional k A]
    (f g : R) : residue A f g = 0 := by
  rw [residue, finiteRankTrace_sub (HasFiniteRange.of_finite_dom) (HasFiniteRange.of_finite_dom),
    finiteRankTrace_comp_comm _ (HasFiniteRange.of_finite_dom), sub_self]

/-- Every finite-dimensional subspace is nearly stable. -/
theorem isNearlyStable_of_finiteDimensional (A : Submodule k V) [FiniteDimensional k A] :
    IsNearlyStable R A := fun _ => HasFiniteRange.of_finite_dom

/-- **The residue adds up over a decomposition.** -/
theorem residue_add_of_disjoint {A C B : Submodule k V} (hsup : A ⊔ C = B) (hdisj : Disjoint A C)
    (hA : IsNearlyStable R A) (hC : IsNearlyStable R C) (f g : R) :
    IsNearlyStable R B ∧ residue B f g = residue A f g + residue C f g := by
  have hAB : A ≤ B := hsup ▸ le_sup_left
  have hCB : C ≤ B := hsup ▸ le_sup_right
  let i : A →ₗ[k] B := Submodule.inclusion hAB
  let j : C →ₗ[k] B := Submodule.inclusion hCB
  have hbij : Function.Bijective (i.coprod j) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun b => ?_⟩
    · rintro ⟨a, c⟩ h
      have h' : (a : V) + (c : V) = 0 := congrArg Subtype.val h
      have hc : (c : V) = 0 :=
        Submodule.disjoint_def.1 hdisj _ (by simp [eq_neg_of_add_eq_zero_right h']) c.2
      have ha : (a : V) = 0 := by simpa [hc] using h'
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hc)
    · obtain ⟨a, ha, c, hc, hac⟩ :=
        Submodule.mem_sup.1 (hsup.symm ▸ b.2 : (b : V) ∈ A ⊔ C)
      exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), Subtype.ext hac⟩
  let e := LinearEquiv.ofBijective _ hbij
  let q : B →ₗ[k] A := LinearMap.fst k A C ∘ₗ e.symm.toLinearMap
  let s : B →ₗ[k] C := LinearMap.snd k A C ∘ₗ e.symm.toLinearMap
  have hea : ∀ a : A, e.symm (i a) = (a, 0) := fun a => e.symm_apply_eq.2 (by simp [e])
  have hec : ∀ c : C, e.symm (j c) = (0, c) := fun c => e.symm_apply_eq.2 (by simp [e])
  have hqi : q ∘ₗ i = LinearMap.id := LinearMap.ext fun a => by simp [q, hea]
  have hsj : s ∘ₗ j = LinearMap.id := LinearMap.ext fun c => by simp [s, hec]
  have hqj : q ∘ₗ j = 0 := LinearMap.ext fun c => by simp [q, hec]
  have hsi : s ∘ₗ i = 0 := LinearMap.ext fun a => by simp [s, hea]
  have hid : i ∘ₗ q + j ∘ₗ s = LinearMap.id := LinearMap.ext fun b => e.apply_symm_apply b
  have hB : IsNearlyStable R B := fun r => by
    have h : B.mkQ ∘ₗ mulOp V r ∘ₗ B.subtype =
        (Submodule.mapQ A B LinearMap.id hAB ∘ₗ (A.mkQ ∘ₗ mulOp V r ∘ₗ A.subtype)) ∘ₗ q +
          (Submodule.mapQ C B LinearMap.id hCB ∘ₗ (C.mkQ ∘ₗ mulOp V r ∘ₗ C.subtype)) ∘ₗ s := by
      refine LinearMap.ext fun b => ?_
      have hb : (b : V) = q b + s b := congrArg Subtype.val (LinearMap.congr_fun hid b).symm
      simp [hb]
    rw [h]
    exact (((hA r).comp_left _).comp_right q).add (((hC r).comp_left _).comp_right s)
  refine ⟨hB, ?_⟩
  have hstep : ∀ r : R, compress B r ≈ i ∘ₗ compress A r ∘ₗ q + j ∘ₗ compress C r ∘ₗ s := by
    intro r
    have h1 : compress B r ∘ₗ i ≈ i ∘ₗ compress A r := by
      rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange,
        ← FiniteRangeSetoid.equiv_zero_iff_hasFiniteRange,
        show compress B r ∘ₗ i - i ∘ₗ compress A r =
          (proj B - i ∘ₗ proj A) ∘ₗ (mulOp V r ∘ₗ A.subtype) from LinearMap.ext fun a => rfl]
      exact comp_equiv_zero_of_ker A (fun a ha => by
        simp [show proj A a = ⟨a, ha⟩ from proj_coe A ⟨a, ha⟩,
          show proj B a = ⟨a, hAB ha⟩ from proj_coe B ⟨a, hAB ha⟩, i,
          Submodule.inclusion_apply]) (hA r)
    have h2 : compress B r ∘ₗ j ≈ j ∘ₗ compress C r := by
      rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange,
        ← FiniteRangeSetoid.equiv_zero_iff_hasFiniteRange,
        show compress B r ∘ₗ j - j ∘ₗ compress C r =
          (proj B - j ∘ₗ proj C) ∘ₗ (mulOp V r ∘ₗ C.subtype) from LinearMap.ext fun c => rfl]
      exact comp_equiv_zero_of_ker C (fun c hc => by
        simp [show proj C c = ⟨c, hc⟩ from proj_coe C ⟨c, hc⟩,
          show proj B c = ⟨c, hCB hc⟩ from proj_coe B ⟨c, hCB hc⟩, j,
          Submodule.inclusion_apply]) (hC r)
    have h3 : compress B r = (compress B r ∘ₗ i) ∘ₗ q + (compress B r ∘ₗ j) ∘ₗ s := by
      rw [comp_assoc, comp_assoc, ← comp_add, hid, comp_id]
    rw [h3, FiniteRangeSetoid.equiv_iff_hasFiniteRange, ← comp_assoc q (compress A r) i,
      ← comp_assoc s (compress C r) j,
      add_sub_add_comm, ← sub_comp, ← sub_comp]
    rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange] at h1 h2
    exact (h1.comp_right q).add (h2.comp_right s)
  have hqi' : ∀ a, q (i a) = a := LinearMap.congr_fun hqi
  have hsj' : ∀ a, s (j a) = a := LinearMap.congr_fun hsj
  have hqj' : ∀ a, q (j a) = 0 := LinearMap.congr_fun hqj
  have hsi' : ∀ a, s (i a) = 0 := LinearMap.congr_fun hsi
  have hA' := hasFiniteRange_commutator hA f g
  have hC' := hasFiniteRange_commutator hC f g
  rw [residue_congr hB (hstep f) (hstep g), residue, residue]
  set u := compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f
  set v := compress C f ∘ₗ compress C g - compress C g ∘ₗ compress C f
  rw [show (i ∘ₗ compress A f ∘ₗ q + j ∘ₗ compress C f ∘ₗ s) ∘ₗ
      (i ∘ₗ compress A g ∘ₗ q + j ∘ₗ compress C g ∘ₗ s) -
      (i ∘ₗ compress A g ∘ₗ q + j ∘ₗ compress C g ∘ₗ s) ∘ₗ
      (i ∘ₗ compress A f ∘ₗ q + j ∘ₗ compress C f ∘ₗ s) = i ∘ₗ (u ∘ₗ q) + j ∘ₗ (v ∘ₗ s) from
    LinearMap.ext fun b => by simp [u, v, hqi', hsj', hqj', hsi']; abel,
    finiteRankTrace_add ((hA'.comp_right q).comp_left i) ((hC'.comp_right s).comp_left j),
    finiteRankTrace_comp_comm i (hA'.comp_right q), finiteRankTrace_comp_comm j (hC'.comp_right s),
    comp_assoc i q u, comp_assoc j s v, hqi, hsj, comp_id, comp_id]

/-- **The residue does not change on a subspace of finite codimension.** -/
theorem residue_eq_of_le {A B : Submodule k V} (hAB : A ≤ B)
    [FiniteDimensional k (B ⧸ A.comap B.subtype)] (hA : IsNearlyStable R A) (f g : R) :
    IsNearlyStable R B ∧ residue B f g = residue A f g := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  let C : Submodule k V := C₀.map B.subtype
  have hfin : FiniteDimensional k C₀ :=
    (Submodule.quotientEquivOfIsCompl _ _ hC₀).finiteDimensional
  have : FiniteDimensional k C :=
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype B) C₀).finiteDimensional
  have hsup : A ⊔ C = B := by
    rw [show A = (A.comap B.subtype).map B.subtype by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hAB],
      ← Submodule.map_sup, hC₀.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hdisj : Disjoint A C := Submodule.disjoint_def.2 fun v hv hvC => by
    obtain ⟨c, hc, rfl⟩ := hvC
    have := Submodule.disjoint_def.1 hC₀.disjoint c hv hc
    simp [this]
  obtain ⟨h1, h2⟩ := residue_add_of_disjoint hsup hdisj hA
    (isNearlyStable_of_finiteDimensional C) f g
  exact ⟨h1, by rw [h2, residue_eq_zero_of_finiteDimensional (A := C), add_zero]⟩

/-- Near stability moves along an equivariant map. -/
theorem IsNearlyStable.map {V' : Type*} [AddCommGroup V'] [Module k V'] [Module R V']
    [IsScalarTower k R V'] (e : V →ₗ[R] V') {A : Submodule k V} (hA : IsNearlyStable R A) :
    IsNearlyStable R (A.map (e.restrictScalars k)) := fun r => by
  set e' := e.restrictScalars k
  set A' := A.map e'
  let eA : A →ₗ[k] A' := e'.submoduleMap A
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective eA
    (LinearMap.range_eq_top.2 (e'.submoduleMap_surjective A))
  have h : (A'.mkQ ∘ₗ mulOp V' r ∘ₗ A'.subtype) = (Submodule.mapQ A A' e'
      (Submodule.map_le_iff_le_comap.1 le_rfl) ∘ₗ (A.mkQ ∘ₗ mulOp V r ∘ₗ A.subtype)) ∘ₗ σ := by
    refine LinearMap.ext fun a => ?_
    conv_lhs => rw [← LinearMap.id_apply (R := k) a, ← hσ]
    simp [eA, e']
    rfl
  rw [h]
  exact ((hA r).comp_left _).comp_right σ

/-- **The residue is natural in equivariant embeddings.** -/
theorem residue_map {V' : Type*} [AddCommGroup V'] [Module k V'] [Module R V']
    [IsScalarTower k R V'] (e : V →ₗ[R] V') (he : Function.Injective e) {A : Submodule k V}
    (hA : IsNearlyStable R A) (f g : R) :
    residue (A.map (e.restrictScalars k)) f g = residue A f g := by
  set e' := e.restrictScalars k
  set A' := A.map e'
  let eA : A ≃ₗ[k] A' := Submodule.equivMapOfInjective e' he A
  let π : V →ₗ[k] A := eA.symm.toLinearMap ∘ₗ proj A' ∘ₗ e'
  have hπ : ∀ a : A, π a = a := fun a => by
    simp [π, show proj A' (e' (a : V)) = eA a from proj_coe A' (eA a)]
  have hc : ∀ r, compress A' r =
      (eA.toLinearMap ∘ₗ (π ∘ₗ mulOp V r ∘ₗ A.subtype)) ∘ₗ eA.symm.toLinearMap := fun r =>
    LinearMap.ext fun a => by
      obtain ⟨a, rfl⟩ := eA.surjective a
      simp [compress, π, eA, e']
      exact congrArg _ (by rw [map_smul]; rfl)
  have hfr : (((π ∘ₗ mulOp V f ∘ₗ A.subtype) ∘ₗ (π ∘ₗ mulOp V g ∘ₗ A.subtype) -
      (π ∘ₗ mulOp V g ∘ₗ A.subtype) ∘ₗ (π ∘ₗ mulOp V f ∘ₗ A.subtype))).HasFiniteRange :=
    (commutator_congr (Setoid.symm (compress_equiv hA hπ f)) (Setoid.symm (compress_equiv hA hπ g))
      (hasFiniteRange_commutator hA f g)).1
  rw [residue, hc, hc, residue_congr hA (Setoid.symm (compress_equiv hA hπ f))
    (Setoid.symm (compress_equiv hA hπ g))]
  set a := π ∘ₗ mulOp V f ∘ₗ A.subtype
  set b := π ∘ₗ mulOp V g ∘ₗ A.subtype
  rw [show ((eA.toLinearMap ∘ₗ a) ∘ₗ eA.symm.toLinearMap) ∘ₗ
      ((eA.toLinearMap ∘ₗ b) ∘ₗ eA.symm.toLinearMap) -
      ((eA.toLinearMap ∘ₗ b) ∘ₗ eA.symm.toLinearMap) ∘ₗ
      ((eA.toLinearMap ∘ₗ a) ∘ₗ eA.symm.toLinearMap) =
      eA.toLinearMap ∘ₗ ((a ∘ₗ b - b ∘ₗ a) ∘ₗ eA.symm.toLinearMap) from
    LinearMap.ext fun x => by simp,
    finiteRankTrace_comp_comm _ (hfr.comp_right _), comp_assoc, LinearEquiv.comp_coe]
  simp

/-- **The residue of `f dg` for `f g = 1`, `g` generating a hyperplane of the subspace.** -/
theorem residue_inv_self {A : Submodule k V} {f g : R} (hfg : f * g = 1)
    (hg : ∀ v ∈ A, g • v ∈ A) {e : A} (l : A →ₗ[k] k) (hle : l e = 1)
    (hl : ∀ a : A, l a = 0 ↔ ∃ b ∈ A, (a : V) = g • b) : residue A f g = 1 := by
  have hcg : ∀ a : A, compress A g a = ⟨g • (a : V), hg a a.2⟩ := fun a =>
    proj_coe A ⟨_, hg a a.2⟩
  let v : A := e - compress A g (compress A f e)
  have h1 : ∀ a : A, compress A f (compress A g a) = a := fun a => by
    rw [hcg]
    simp [compress, smul_smul, hfg, proj_coe]
  have hrk : compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f =
      (LinearMap.toSpanSingleton k A v) ∘ₗ l := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨b, hb, hab⟩ := (hl (a - l a • e)).1 (by simp [hle])
    have ha : a = compress A g ⟨b, hb⟩ + l a • e := by
      refine Subtype.ext ?_
      rw [hcg]
      simpa [sub_eq_iff_eq_add] using hab
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, h1, toSpanSingleton_apply]
    conv_lhs => rw [ha]
    simp [h1, v, smul_sub]
  rw [residue, hrk, finiteRankTrace_comp_comm _ HasFiniteRange.of_isNoetherian_rng]
  have hlv : l v = 1 := by
    have h0 : l (compress A g (compress A f e)) = 0 :=
      (hl _).2 ⟨_, (compress A f e).2, by rw [hcg]⟩
    simp [v, hle, h0]
  rw [show l ∘ₗ toSpanSingleton k A v = LinearMap.id from LinearMap.ext_ring (by simp [hlv]),
    finiteRankTrace_eq_trace_restrict LinearMap.id ⊤ fun _ => Submodule.mem_top]
  rw [show (LinearMap.id : k →ₗ[k] k).restrict (fun v (_ : v ∈ (⊤ : Submodule k k)) =>
    Submodule.mem_top) = LinearMap.id from rfl, LinearMap.trace_id, finrank_top, Module.finrank_self,
    Nat.cast_one]

end CurveField
