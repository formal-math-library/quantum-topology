import Canon.AlgebraicGeometry.FarguesFontaine.PhiModule
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Canon.Models.Given_84de73a8

universe u v

open CategoryTheory Limits

namespace FarguesFontaine

/-- `|a| = 0` forces `|aⁿ| = 0` for `n > 0`. -/
theorem vle_zero_pow {R : Type*} [CommRing R] (v : ValuativeRel R) {a : R} (h : v.vle a 0)
    {n : ℕ} (hn : 0 < n) : v.vle (a ^ n) 0 := by
  let _ : ValuativeRel R := v
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := ValuativeRel.mul_vle_mul_right h (a ^ k)
  rwa [mul_zero, ← pow_succ] at this

/-- `adicCompletionMap` on the image of `x ∈ A` is the image of `f x`. -/
theorem adicCompletionMap_algebraMap {A B : Type u} [CommRing A] [CommRing B] {a : A} {b : B}
    (f : A →+* B) (k : ℕ → ℕ) (hk : Monotone k) (h : ∀ n, f (a ^ k n) ∈ Ideal.span {b} ^ n)
    (x : A) : adicCompletionMap f k hk h (algebraMap _ _ x) = algebraMap _ _ (f x) :=
  AdicCompletion.ext_evalₐ fun n => by
    simp only [adicCompletionMap]
    generalize_proofs
    rw [AdicCompletion.evalₐ_liftRingHom]
    exacts [rfl, ‹_›]

/-- `completedAwayMap` on the image of `x ∈ A` is the image of `f x`. -/
theorem completedAwayMap_algebraMap {A B : Type u} [CommRing A] [CommRing B] {a : A} {b : B}
    (f : A →+* B) (k : ℕ → ℕ) (hk : Monotone k) (h : ∀ n, f (a ^ k n) ∈ Ideal.span {b} ^ n)
    (hu : ∃ (n : ℕ) (c : B), f a * c = b ^ n) (x : A) :
    completedAwayMap f k hk h hu (algebraMap _ (CompletedAway a)
      (algebraMap A (AdicCompletion (Ideal.span {a}) A) x)) = algebraMap _ (CompletedAway b)
        (algebraMap B (AdicCompletion (Ideal.span {b}) B) (f x)) := by
  simp only [completedAwayMap]
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, adicCompletionMap_algebraMap]

/-- If `f a ^ n = a`, then `completedAwayMap f` sends `a ∈ Â[1/a]` to an `n`-th root. -/
theorem completedAwayMap_pow_eq {A : Type u} [CommRing A] {a : A} (f : A →+* A) (k : ℕ → ℕ)
    (hk : Monotone k) (h : ∀ n, f (a ^ k n) ∈ Ideal.span {a} ^ n)
    (hu : ∃ (n : ℕ) (c : A), f a * c = a ^ n) (n : ℕ) (hfa : f a ^ n = a) :
    completedAwayMap f k hk h hu (algebraMap _ (CompletedAway a)
      (algebraMap A (AdicCompletion (Ideal.span {a}) A) a)) ^ n =
        algebraMap _ (CompletedAway a) (algebraMap A (AdicCompletion (Ideal.span {a}) A) a) := by
  rw [completedAwayMap_algebraMap, ← map_pow, ← map_pow, hfa]

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O)

/-- `|[ϖ]ⁿ| ≠ 0` on `Y_[0,∞)`. -/
theorem YIci.teichmuller_pow_not_vle (x : YIci p ϖ) (n : ℕ) :
    ¬ x.1.vle (WittVector.teichmuller p ϖ ^ n) 0 := by
  let _ : ValuativeRel (WittVector p O) := x.1
  intro h
  rw [← ValuativeRel.valuation_eq_zero_iff, map_pow] at h
  exact x.2.2.2 (ValuativeRel.valuation_eq_zero_iff.1 (eq_zero_of_pow_eq_zero h))

variable (p) in
/-- `ϖ = 0`: `Y_[0,∞)(S)` is empty (`|[0]| ≠ 0` is impossible).
Catalogue: nt-not-relative-y-intervals-y-0-r-s-y-0-r-s-y-r-s-over-an-affinoid. -/
theorem YIci.isEmpty_zero : IsEmpty (YIci p (0 : O)) :=
  ⟨fun x => x.2.2.2 (by
    convert (x.1.vle_total 0 0).elim id id using 2; simp only [WittVector.teichmuller_zero])⟩

/-- A characteristic-`p` point (`|p| = 0`) lies in `Y_[0,r]` but not in `Y_(0,r]`.
Catalogue: nt-not-relative-y-intervals-y-0-r-s-y-0-r-s-y-r-s-over-an-affinoid. -/
theorem YIci.charP_mem_Icc_not_mem_Ioc (r : Set.Ioi (0 : ℚ)) (x : YIci p ϖ)
    (hx : x.1.vle (p : WittVector p O) 0) : x ∈ YIci.Icc p ϖ r ∧ x ∉ YIci.Ioc p ϖ r :=
  ⟨⟨x.1.vle_trans (vle_zero_pow x.1 hx (Int.lt_toNat.2 (Rat.num_pos.2 r.2)))
    (by let _ := x.1; exact ValuativeRel.zero_vle _), YIci.teichmuller_pow_not_vle ϖ x _⟩,
    fun h => h.2.2 hx⟩

/-- `Y_[r,∞) ⊆ Y_(0,∞)` for every `r > 0`: points of `Y_[r,∞)` have `|p| ≠ 0`.
Catalogue: nt-not-relative-y-intervals-y-0-r-s-y-0-r-s-y-r-s-over-an-affinoid. -/
theorem YIci.not_vle_zero_of_mem_Ici (r : Set.Ioi (0 : ℚ)) (x : YIci p ϖ)
    (h : x ∈ YIci.Ici p ϖ r) : ¬ x.1.vle (p : WittVector p O) 0 :=
  fun hp => h.2 (vle_zero_pow x.1 hp (Int.lt_toNat.2 (Rat.num_pos.2 r.2)))

/-- `Y_[0,1/2] = {|p| ≤ |[ϖ]|² ≠ 0}` (`|p|^{1/2} ≤ |[ϖ]|`).
Catalogue: nt-not-relative-y-intervals-y-0-r-s-y-0-r-s-y-r-s-over-an-affinoid. -/
theorem YIci.mem_Icc_half (x : YIci p ϖ) :
    x ∈ YIci.Icc p ϖ ⟨((2 : ℕ) : ℚ)⁻¹, Set.mem_Ioi.2 (by norm_num)⟩ ↔
      x.1.vle (p : WittVector p O) (WittVector.teichmuller p ϖ ^ 2) ∧
        ¬ x.1.vle (WittVector.teichmuller p ϖ ^ 2) 0 := by
  show x.1.vle _ _ ∧ _ ↔ _
  rw [Rat.inv_natCast_num_of_pos two_pos, Rat.inv_natCast_den_of_pos two_pos]
  simp only [Int.toNat_one, pow_one, ValuativeRel.not_vle]

variable (p) in
/-- `φ⁻¹` maps `Y_[0,r]` into `Y_[0,r/p]`: `|p|^r ≤ |[ϖ]|` at `x` gives `|p|^{r/p} ≤ |[ϖ]|` at
`φ⁻¹(x)`, where `|[ϖ]|_{φ⁻¹(x)} = |[ϖ]|_x^{1/p}`.
Catalogue: nt-not-relative-y-intervals-y-0-r-s-y-0-r-s-y-r-s-over-an-affinoid. -/
theorem YIci.frobeniusHomeomorph_symm_mem_Icc [CharP O p] [PerfectRing O p]
    (r : Set.Ioi (0 : ℚ)) (x : YIci p ϖ) (hx : x ∈ YIci.Icc p ϖ r) :
    (YIci.frobeniusHomeomorph p ϖ).symm x ∈ YIci.Icc p ϖ
      ⟨r.1 / p, Set.mem_Ioi.2 (div_pos r.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos))⟩ := by
  let _ : ValuativeRel (WittVector p O) := x.1
  set F := WittVector.frobeniusEquiv p O
  set t := WittVector.teichmuller p ϖ
  have hψp : F.symm t ^ p = t := by
    have hψ : F.symm t = WittVector.teichmuller p ((_root_.frobeniusEquiv O p).symm ϖ) := by
      rw [F.symm_apply_eq, WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
        WittVector.map_teichmuller, frobenius_apply_frobeniusEquiv_symm]
    rw [hψ, ← map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  set q : ℚ := r.1 / p
  have hr : 0 < r.1 := r.2
  have hq : 0 < q := div_pos hr (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have key : r.1.num.toNat * q.den = q.num.toNat * (p * r.1.den) := by
    apply Nat.cast_injective (R := ℚ)
    have hc : ∀ z : ℚ, 0 ≤ z → ((z.num.toNat : ℕ) : ℚ) = z.num := fun z hz => by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hz)]
    push_cast
    rw [hc _ hr.le, hc _ hq.le, ← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num q]
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [q]
    field_simp
  have hx1 := (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation (WittVector p O))
    _ _).1 hx.1
  have hT : ValuativeRel.valuation (WittVector p O) t ≠ 0 := fun h =>
    x.2.2.2 (ValuativeRel.valuation_eq_zero_iff.1 h)
  change x.1.vle (F.symm ((p : WittVector p O) ^ q.num.toNat)) (F.symm (t ^ q.den)) ∧
    ¬ x.1.vle (F.symm (t ^ q.den)) (F.symm 0)
  rw [map_pow, map_pow, map_natCast, map_zero]
  simp only [map_pow] at hx1
  refine ⟨(Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation (WittVector p O))
    _ _).2 ?_, fun h => hT ?_⟩
  · set V := ValuativeRel.valuation (WittVector p O)
    have hS : V (F.symm t) ^ p = V t := by rw [← map_pow, hψp]
    rw [map_pow, map_pow]
    have hpb : p * r.1.den ≠ 0 := Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero r.1.den_nz
    refine (pow_le_pow_iff_left₀ zero_le zero_le hpb).1 ?_
    calc (V p ^ q.num.toNat) ^ (p * r.1.den) = (V p ^ r.1.num.toNat) ^ q.den := by
          rw [← pow_mul, ← pow_mul, key]
      _ ≤ (V t ^ r.1.den) ^ q.den := pow_le_pow_left₀ zero_le hx1 _
      _ = (V (F.symm t) ^ q.den) ^ (p * r.1.den) := by
          rw [← hS, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          ring
  · rw [← hψp, map_pow]
    have h0 := ValuativeRel.valuation_eq_zero_iff.2 h
    rw [map_pow] at h0
    rw [eq_zero_of_pow_eq_zero h0, zero_pow (Fact.out : p.Prime).ne_zero]

variable (p) in
/-- `ϖ = 0`: `H⁰(Y_[0,r], O)` is the zero ring (`H⁰` of the empty space).
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.subsingleton_sections_zero (r : Set.Ioi (0 : ℚ)) :
    Subsingleton (YIci.sections p (0 : O) r) := by
  have h0 : algebraMap _ (AdicCompletion (Ideal.span {algebraMap (WittVector p O)
      (YIci.sectionsInt p (0 : O) r) (WittVector.teichmuller p 0)})
        (YIci.sectionsInt p (0 : O) r)) (algebraMap (WittVector p O)
        (YIci.sectionsInt p (0 : O) r) (WittVector.teichmuller p 0)) = 0 := by
    simp only [WittVector.teichmuller_zero, map_zero]
  exact IsLocalization.subsingleton (M := Submonoid.powers _) ⟨1, (pow_one _).trans h0⟩

variable (p) in
/-- `ϖ = 0`: `R̃^{int}_R` is the zero ring.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem integralRobbaRing_subsingleton_zero : Subsingleton (integralRobbaRing p (0 : O)) := by
  have h := congrArg (colimit.ι (YIci.sectionsSeq p (0 : O)) 0).hom
    (@Subsingleton.elim _ (YIci.subsingleton_sections_zero p (YIci.radiusSeq 0)) 0 1)
  exact subsingleton_of_zero_eq_one ((map_zero _).symm.trans (h.trans (map_one _)))

/-- Every `H⁰(Y_[0,1/(m+1)], O)` maps to `R̃^{int}_R`, compatibly with restriction.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem integralRobbaRing_cocone : ∃ f : ∀ m, (YIci.sectionsSeq p ϖ).obj m ⟶ integralRobbaRing p ϖ,
    ∀ m, (YIci.sectionsSeq p ϖ).map (homOfLE (Nat.le_succ m)) ≫ f (m + 1) = f m :=
  ⟨colimit.ι _, fun _ => colimit.w _ _⟩

/-- `R̃^{int}_R` is not the zero ring when every `H⁰(Y_[0,1/(m+1)], O)` is nonzero: `0 = 1` in the
filtered colimit forces `0 = 1` at some stage.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem integralRobbaRing_nontrivial (h : ∀ m, Nontrivial ((YIci.sectionsSeq p ϖ).obj m)) :
    Nontrivial (integralRobbaRing p ϖ) := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget CommRingCat.{u})
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  have h' : colimit.ι (YIci.sectionsSeq p ϖ) 0 (0 : (YIci.sectionsSeq p ϖ).obj 0) =
      colimit.ι (YIci.sectionsSeq p ϖ) 0 1 := by
    rw [map_zero, map_one]
    exact h01
  obtain ⟨k, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq _ _ _ h'
  rw [map_zero, map_one] at hfg
  exact zero_ne_one hfg

/-- `pᵃ/[ϖ]ᵇ` is a function on `Y_[0,r]`: `pᵃ = [ϖ]ᵇ · y` with `y` in the ring of definition.
Catalogue: nt-def-integral-robba-ring-2. -/
theorem YIci.exists_ratio_mem (r : Set.Ioi (0 : ℚ)) : ∃ y ∈ YIci.sectionsInt p ϖ r,
    algebraMap _ _ ((p : WittVector p O) ^ r.1.num.toNat) =
      algebraMap _ _ (WittVector.teichmuller p ϖ) ^ r.1.den * y :=
  ⟨YIci.ratio p ϖ r.1, Algebra.subset_adjoin rfl, by
    rw [YIci.ratio, mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]⟩

variable (p) in
/-- `φ⁻¹([ϖ])ᵖ = [ϖ]` in `H⁰(Y_[0,r], O)`: `φ⁻¹` sends `[ϖ]` to a `p`-th root of `[ϖ]`.
Catalogue: nt-def-module-5. -/
theorem YIci.frobInv_teichmuller_pow [CharP O p] [PerfectRing O p] (r : Set.Ioi (0 : ℚ)) :
    let t0 := algebraMap (WittVector p O) (YIci.sectionsInt p ϖ r) (WittVector.teichmuller p ϖ)
    let t : YIci.sections p ϖ r := algebraMap (AdicCompletion (Ideal.span {t0})
      (YIci.sectionsInt p ϖ r)) _ (algebraMap (YIci.sectionsInt p ϖ r)
        (AdicCompletion (Ideal.span {t0}) (YIci.sectionsInt p ϖ r)) t0)
    YIci.frobInv p ϖ r t ^ p = t := by
  intro t0 t
  unfold YIci.frobInv
  extract_lets F t' hψp ψL hψL hinv hmem ψD hψD
  have h1 : ψD (algebraMap _ _ t') ^ p = algebraMap _ _ t' := by rw [hψD, ← map_pow, hψp]
  exact completedAwayMap_pow_eq ψD _ _ _ _ p h1

variable (p) in
/-- The unit `φ⁻¹`-module `O_{Y_[0,r]}`: `H⁰(Y_[0,r], O)` itself, with `(φ⁻¹)^*O ≅ O`.
Catalogue: nt-def-module-5. -/
theorem YIci.nonempty_phiInvModule [CharP O p] [PerfectRing O p] (r : Set.Ioi (0 : ℚ)) :
    Nonempty (PhiInvModule (YIci.frobInv p ϖ r)) :=
  ⟨⟨ModuleCat.of _ (YIci.sections p ϖ r), inferInstance, inferInstance,
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (YIci.frobInv p ϖ r))).symm⟩⟩

/-- The linearization `ψ^*E → E` of a `φ⁻¹`-module is bijective.
Catalogue: nt-def-module-5. -/
theorem PhiInvModule.bijective_iso {A : Type u} [CommRing A] {ψ : A →+* A} (E : PhiInvModule ψ) :
    Function.Bijective E.iso.hom.hom :=
  E.iso.toLinearEquiv.bijective

variable (p) in
/-- The unit `φ⁻¹`-module `O_{Y_[0,r]}` is a `φ⁻¹`-module on `Y_[0,r](S)`.
Catalogue: nt-def-module-5. -/
theorem YIci.nonempty_phiInvModuleOn [CharP O p] [PerfectRing O p] (r : Set.Ioi (0 : ℚ)) :
    Nonempty (YIci.PhiInvModuleOn p ϖ r) :=
  ⟨⟨ModuleCat.of _ (YIci.sections p ϖ r), inferInstance, inferInstance,
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (YIci.frobInv p ϖ r))).symm⟩⟩

/-- The structure map of a `φ⁻¹`-module on `Y_[0,r](S)` is `φ⁻¹`-semilinear: `x ↦ e(1 ⊗ x)`
sends `a • x` to `φ⁻¹(a) • e(1 ⊗ x)`, with `φ⁻¹ = YIci.frobInv p ϖ r`.
Catalogue: nt-def-module-5. -/
theorem YIci.phiInvModuleOn_semilinear :
    ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [PerfectRing O p] (ϖ : O)
      (r : Set.Ioi (0 : ℚ)) (E : YIci.PhiInvModuleOn p ϖ r) (a : YIci.sections p ϖ r)
      (x : E.carrier),
      ((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _ E.iso.hom).hom
          (E.carrier.isModule.toSMul.smul a x) =
        E.carrier.isModule.toSMul.smul (YIci.frobInv p ϖ r a)
          (((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _ E.iso.hom).hom x) :=
  fun _ _ _ _ _ _ _ _ E a x =>
    ((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _ E.iso.hom).hom.map_smul a x

end FarguesFontaine

namespace Given_84de73a8

namespace GivenExample

def target : Prop :=
    ∃ (A : Type)
      (inst1 : CommRing.{0} A)
      (ψ : RingHom.{0, 0} A A),
      Nontrivial.{0} A ∧
      ∃ (s : FarguesFontaine.PhiInvModule.{0} ψ),
      ψ ≠ RingHom.id A ∧ IsDomain A ∧ Nontrivial s.carrier ∧ ¬ Module.Free A s.carrier

end GivenExample

open CategoryTheory

namespace PhiEx

namespace R

end R

namespace E

end E

end PhiEx

namespace GivenExample

theorem solution : GivenExample.target := by
  refine ⟨PhiEx.R, inferInstance, PhiEx.R.conj.toRingHom, inferInstance, ?_⟩
  refine ⟨{ carrier := ModuleCat.of PhiEx.R PhiEx.E
            finite := PhiEx.E.finite
            projective := PhiEx.E.projective
            iso := PhiEx.isoOfEquiv PhiEx.R.conj (ModuleCat.of PhiEx.R PhiEx.E) PhiEx.E.sigma
              PhiEx.E.sigma_smul }, PhiEx.R.conj_ne_id, inferInstance, ?_, ?_⟩
  · exact (inferInstance : Nontrivial PhiEx.E)
  · exact PhiEx.E.not_free

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for
`PhiInvModule`, read off its proof term and written out. The compiler checks it. -/
noncomputable def example_PhiInvModule :=
  Exists.choose (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))

end Given_84de73a8

