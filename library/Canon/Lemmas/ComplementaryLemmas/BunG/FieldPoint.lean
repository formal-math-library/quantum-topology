import Canon.AlgebraicGeometry.Perfectoid.Space
import Canon.Lemmas.ComplementaryLemmas.AdicShtuka.PointSpace
import Canon.Lemmas.HuberRing.NonarchimedeanField
import Canon.Lemmas.HuberRing.RationalCompletion

/-!
# The adic spectrum of a nonarchimedean field

Let `K` be a complete nonarchimedean field and `K°` its closed unit ball. The adic spectrum
`Spa(K, K°)` has one point, the norm, and has the functions `K`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry NonarchimedeanField
noncomputable section

namespace ComplementaryLemmas.FieldPoint

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

theorem valuation_le_iff {a b : K} :
    NormedField.valuation a ≤ NormedField.valuation b ↔ ‖a‖ ≤ ‖b‖ := Iff.rfl

/-- The norm of `K`, as a point of `Spa(K, K°)`. -/
def point : Spa (huberPair K) :=
  ⟨.ofValuation NormedField.valuation, fun b => by
    have h : {a : K | ¬ NormedField.valuation b ≤ NormedField.valuation a} = {a | ‖a‖ < ‖b‖} :=
      Set.ext fun a => not_le
    exact (h ▸ isOpen_lt continuous_norm continuous_const :),
    fun a ha => show ‖a‖ ≤ ‖(1 : K)‖ from (norm_one (α := K)).symm ▸ ha⟩

variable {K}

/-- Every point of `Spa(K, K°)` is the norm. -/
theorem vle_iff (x : Spa (huberPair K)) (a b : K) : x.1.vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt (not_le.1 hlt))
    have h1 (n : ℕ) : x.1.vle 1 ((b / a) ^ n) := by
      induction n with
      | zero => rw [pow_zero]; exact (x.1.vle_total 1 1).elim id id
      | succ n ih =>
        have h2 := x.1.mul_vle_mul_left h a⁻¹
        rw [mul_inv_cancel₀ ha, ← div_eq_mul_inv] at h2
        have h3 := x.1.mul_vle_mul_left ih (b / a)
        rw [one_mul, ← pow_succ] at h3
        exact x.1.vle_trans h2 h3
    have hb : ‖b / a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
      exact not_le.1 hlt
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hb).eventually
      ((x.2.1 1).mem_nhds x.1.not_vle_one_zero)).exists
    exact hn (h1 n)
  · obtain rfl | hb := eq_or_ne b 0
    · rw [norm_zero, norm_le_zero_iff] at h
      rw [h]
      exact (x.1.vle_total 0 0).elim id id
    · have h1 := x.1.mul_vle_mul_left (x.2.2 (a / b) (by
        change ‖a / b‖ ≤ 1
        rw [norm_div]
        exact div_le_one_of_le₀ h (norm_nonneg b))) b
      rwa [div_mul_cancel₀ a hb, one_mul] at h1

instance : Subsingleton (Spa (huberPair K)) :=
  ⟨fun x y => Subtype.ext <| ValuativeRel.ext <| funext fun a => funext fun b =>
    propext ((vle_iff x a b).trans (vle_iff y a b).symm)⟩

theorem mem_rationalOpen_iff (x : Spa (huberPair K)) (T : Finset K) (s : K) :
    x ∈ Spa.rationalOpen (huberPair K) T s ↔ s ≠ 0 ∧ ∀ t ∈ T, ‖t‖ ≤ ‖s‖ := by
  have h : x.1.vle s 0 ↔ s = 0 := by rw [vle_iff, norm_zero, norm_le_zero_iff]
  exact and_comm.trans (and_congr (not_congr h) (forall₂_congr fun t _ => vle_iff x t s))

/-- On a rational subset that contains the point, the functions are `K`. -/
theorem exists_ringEquiv [CompleteSpace K] {T : Finset K} {s : K}
    (h : s ≠ 0 ∧ ∀ t ∈ T, ‖t‖ ≤ ‖s‖) : ∃ e : K ≃+* Spa.RationalCompletion T s,
      Continuous e ∧ Continuous e.symm ∧ ∀ a, e a = Spa.toRationalCompletion T s a :=
  Spa.exists_ringEquiv_rationalCompletion T _
    (Spa.rationalLocalizationTopology_eq_unitRingTopology
      (fun _ hU => isHuberRing.exists_addSubgroup_subset hU) T (mul_inv_cancel₀ h.1) fun t ht =>
        mem_powerBounded_iff.2 <| by
          rw [norm_mul, norm_inv, ← div_eq_mul_inv]
          exact div_le_one_of_le₀ (h.2 t ht) (norm_nonneg s))

omit [IsUltrametricDist K] in
/-- On an empty rational subset the only function is zero. -/
theorem subsingleton_rationalCompletion {T : Finset K} {s : K}
    (h : ¬ (s ≠ 0 ∧ ∀ t ∈ T, ‖t‖ ≤ ‖s‖)) : Subsingleton (Spa.RationalCompletion T s) := by
  obtain rfl | hs := eq_or_ne s 0
  · have := Spa.subsingleton_away_of_isNilpotent (IsNilpotent.zero (R := K))
    exact Spa.subsingleton_rationalCompletion T 0
  · obtain ⟨t, ht⟩ := not_forall.1 fun h' => h ⟨hs, h'⟩
    obtain ⟨ht, hst⟩ := Classical.not_imp.1 ht
    have ht0 : t ≠ 0 := norm_pos_iff.1 ((norm_nonneg s).trans_lt (not_le.1 hst))
    refine Spa.subsingleton_rationalCompletion_of_eq_top T s
      (Spa.rationalLocalizationTopology_eq_top_of_mul_eq_one T (mul_inv_cancel₀ hs) ht
        (y := s / t) (by field_simp) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_))
    rw [norm_div, div_lt_one (norm_pos_iff.2 ht0)]
    exact not_le.1 hst

theorem toRationalCompletion_surjective [CompleteSpace K] (T : Finset K) (s : K) :
    Function.Surjective (Spa.toRationalCompletion T s) := by
  by_cases h : s ≠ 0 ∧ ∀ t ∈ T, ‖t‖ ≤ ‖s‖
  · obtain ⟨e, -, -, he⟩ := exists_ringEquiv h
    exact (funext he : ⇑e = Spa.toRationalCompletion T s) ▸ e.surjective
  · have := subsingleton_rationalCompletion h
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

section Space

open PointSpace

variable (K)

/-- The spectrum of `K` with the norm on its stalk. -/
abbrev normedSpec : ValuedLocallyRingedSpace.{u} where
  toLocallyRingedSpace := Spec.locallyRingedSpaceObj (CommRingCat.of K)
  valuation x := .ofValuation
    (NormedField.valuation.comap (stalkEquiv (unitOrNil_field K) x).symm.toRingHom)
  vle_zero_iff x f := by
    obtain ⟨a, rfl⟩ := (stalkEquiv (unitOrNil_field K) x).surjective f
    change ‖(stalkEquiv _ x).symm (stalkEquiv _ x a)‖ ≤ ‖(stalkEquiv _ x).symm 0‖ ↔ _
    rw [RingEquiv.symm_apply_apply, map_zero, norm_zero, norm_le_zero_iff, MulEquiv.isUnit_map,
      isUnit_iff_ne_zero, not_not]

/-- The functions of `K` on an open subset. -/
abbrev sec (U : Opens (normedSpec K).carrier) : K →+* (normedSpec K).presheaf.obj (op U) :=
  section' (unitOrNil_field K) U

theorem germ_sec (U : Opens (normedSpec K).carrier) (x : (normedSpec K).carrier) (hx : x ∈ U)
    (a : K) :
    (normedSpec K).presheaf.germ U x hx (sec K U a) = stalkEquiv (unitOrNil_field K) x a :=
  germ_section' (unitOrNil_field K) U x hx a

theorem valuation_vle_iff (x : (normedSpec K).carrier) (a b : K) :
    ((normedSpec K).valuation x).vle (stalkEquiv (unitOrNil_field K) x a)
      (stalkEquiv (unitOrNil_field K) x b) ↔ ‖a‖ ≤ ‖b‖ := by
  change ‖(stalkEquiv _ x).symm (stalkEquiv _ x a)‖ ≤ ‖(stalkEquiv _ x).symm (stalkEquiv _ x b)‖ ↔ _
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

instance : Subsingleton (normedSpec K).carrier := subsingleton_primeSpectrum (unitOrNil_field K)

theorem sec_bijective {U : Opens (normedSpec K).carrier} {x : (normedSpec K).carrier}
    (hx : x ∈ U) : Function.Bijective (sec K U) := by
  refine ⟨fun a b h => (stalkEquiv (unitOrNil_field K) x).injective ?_, fun f => ?_⟩
  · rw [← germ_sec K U x hx, ← germ_sec K U x hx, h]
  · refine ⟨(stalkEquiv (unitOrNil_field K) x).symm ((normedSpec K).presheaf.germ U x hx f), ?_⟩
    refine TopCat.Presheaf.section_ext (normedSpec K).toSheafedSpace.sheaf U _ _ fun y hy => ?_
    obtain rfl := Subsingleton.elim x y
    exact (germ_sec K U x hx _).trans (RingEquiv.apply_symm_apply _ _)

/-- The spectrum of `K` and `Spa(K, K°)` are points. -/
def homeomorph : (⊤ : Opens (normedSpec K).carrier) ≃ₜ Spa (huberPair K) where
  toFun _ := point K
  invFun _ := ⟨pt, trivial⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

variable {K}

theorem mem_iff (W : RationalPreimage (homeomorph K)) (x : (normedSpec K).carrier) :
    x ∈ W.V ↔ W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖ :=
  (W.mem_iff ⟨x, trivial⟩).trans (mem_rationalOpen_iff _ _ _)

theorem subsingleton_obj (W : RationalPreimage (homeomorph K))
    (h : ¬ (W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖)) :
    Subsingleton ((normedSpec K).presheaf.obj (op W.V)) :=
  CommRingCat.subsingleton_of_isTerminal <|
    (normedSpec K).toSheafedSpace.sheaf.isTerminalOfEqEmpty <|
      eq_bot_iff.2 fun x hx => h ((mem_iff W x).1 hx)

variable [CompleteSpace K]

/-- The functions on a rational subset as functions on the space. -/
def toSec (W : RationalPreimage (homeomorph K)) :
    Spa.RationalCompletion W.T W.s →+* (normedSpec K).presheaf.obj (op W.V) :=
  RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
    (Function.rightInverse_surjInv (toRationalCompletion_surjective W.T W.s))
    ⟨sec K W.V, fun a ha => by
      by_cases h : W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖
      · obtain ⟨e, -, -, he⟩ := exists_ringEquiv h
        rw [RingHom.mem_ker, ← he, map_eq_zero_iff e e.injective] at ha
        rw [ha]
        exact zero_mem _
      · exact @Subsingleton.elim _ (subsingleton_obj W h) _ _⟩

theorem toSec_apply (W : RationalPreimage (homeomorph K)) (a : K) :
    toSec W (Spa.toRationalCompletion W.T W.s a) = sec K W.V a :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ a

theorem toSec_bijective (W : RationalPreimage (homeomorph K)) : Function.Bijective (toSec W) := by
  by_cases h : W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖
  · obtain ⟨e, -, -, he⟩ := exists_ringEquiv h
    have h' : ⇑(toSec W) ∘ e = sec K W.V := funext fun a => by
      rw [Function.comp_apply, he, toSec_apply]
    exact (Function.Bijective.of_comp_iff _ e.bijective).1
      (h' ▸ sec_bijective K ((mem_iff W pt).2 h))
  · have := subsingleton_obj W h
    have := subsingleton_rationalCompletion h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The functions restrict along an inclusion of rational subsets. -/
theorem exists_restrict (W W' : RationalPreimage (homeomorph K)) (h : W'.V ≤ W.V) :
    ∃ ρ : Spa.RationalCompletion W.T W.s →+* Spa.RationalCompletion W'.T W'.s, Continuous ρ ∧
      ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s := by
  by_cases h' : W'.s ≠ 0 ∧ ∀ t ∈ W'.T, ‖t‖ ≤ ‖W'.s‖
  · obtain ⟨e, -, hc, he⟩ := exists_ringEquiv ((mem_iff W pt).1 (h ((mem_iff W' pt).2 h')))
    obtain ⟨e', hc', -, he'⟩ := exists_ringEquiv h'
    refine ⟨e'.toRingHom.comp e.symm.toRingHom, hc'.comp hc, RingHom.ext fun a => ?_⟩
    change e' (e.symm (Spa.toRationalCompletion W.T W.s a)) = _
    rw [← he, e.symm_apply_apply, he']
  · have := subsingleton_rationalCompletion h'
    exact ⟨{ toFun := fun _ => 0
             map_one' := Subsingleton.elim _ _
             map_mul' := fun _ _ => Subsingleton.elim _ _
             map_zero' := rfl
             map_add' := fun _ _ => Subsingleton.elim _ _ },
      continuous_const, RingHom.ext fun _ => Subsingleton.elim _ _⟩

variable (K)

/-- The isomorphism of the spectrum of `K` with `Spa(K, K°)`. -/
def chart : (normedSpec K).AffinoidChart where
  U := ⊤
  A := K
  P := huberPair K
  t2Space := inferInstance
  complete := exists_le_nhds_of_cauchy
  e := homeomorph K
  φ := sec K ⊤
  vle_iff y a b := by
    rw [germ_sec, germ_sec, valuation_vle_iff, vle_iff]
  ψ := toSec
  ψ_comp W := RingHom.ext fun a => toSec_apply W a
  exists_restrict W W' h := by
    obtain ⟨ρ, hρ, hρW⟩ := exists_restrict W W' h
    refine ⟨ρ, hρ, hρW, (RingHom.cancel_right
      (toRationalCompletion_surjective W.T W.s)).1 (RingHom.ext fun a => ?_)⟩
    have ha := RingHom.congr_fun hρW a
    simp only [RingHom.comp_apply] at ha ⊢
    rw [toSec_apply, ha, toSec_apply]
    rfl
  exists_germ_eq y f := by
    let W : RationalPreimage (homeomorph K) :=
      ⟨{1}, 1, by
        rw [Finset.coe_singleton, Ideal.span_singleton_one]
        exact isOpen_univ, ⊤, le_rfl, fun z => iff_of_true trivial
          ((mem_rationalOpen_iff _ _ _).2 ⟨one_ne_zero, fun t ht => by
            rw [Finset.mem_singleton.1 ht]⟩)⟩
    refine ⟨W, trivial, Spa.toRationalCompletion W.T W.s
      ((stalkEquiv (unitOrNil_field K) y.1).symm f), ?_⟩
    rw [toSec_apply]
    exact (germ_sec K W.V y.1 trivial _).trans (RingEquiv.apply_symm_apply _ f)
  exists_restrict_eq_zero y W hy g h0 := by
    obtain ⟨a, rfl⟩ := toRationalCompletion_surjective W.T W.s g
    refine ⟨W, le_rfl, hy, RingHom.id _, continuous_id, RingHom.id_comp _, ?_⟩
    rw [toSec_apply, germ_sec] at h0
    rw [RingHom.id_apply, (stalkEquiv (unitOrNil_field K) y.1).map_eq_zero_iff.1 h0, map_zero]
  isOpen_not_vle W y hy b := by
    obtain ⟨e, he, hc, hea⟩ := exists_ringEquiv ((mem_iff W y.1).1 hy)
    have h (g : Spa.RationalCompletion W.T W.s) : (normedSpec K).presheaf.germ W.V y.1 hy
        (toSec W g) = stalkEquiv (unitOrNil_field K) y.1 (e.symm g) := by
      obtain ⟨a, rfl⟩ := e.surjective g
      rw [e.symm_apply_apply, hea, toSec_apply, germ_sec]
    have h' : {g : Spa.RationalCompletion W.T W.s | ¬ ((normedSpec K).valuation y.1).vle
        ((normedSpec K).presheaf.germ W.V y.1 hy (toSec W b))
        ((normedSpec K).presheaf.germ W.V y.1 hy (toSec W g))} =
        {g | ‖e.symm g‖ < ‖e.symm b‖} := Set.ext fun g => by
      rw [Set.mem_ofPred_eq, h, h, valuation_vle_iff, not_le, Set.mem_ofPred_eq]
    exact h' ▸ isOpen_lt (continuous_norm.comp hc) continuous_const

end Space

end ComplementaryLemmas.FieldPoint
