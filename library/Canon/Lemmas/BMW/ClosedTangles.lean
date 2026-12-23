import Canon.Lemmas.BMW.TangleEquiv

/-!
# Tangles without end points

Kauffman's relations make each tangle without end points a multiple of the empty one: up to regular
moves a diagram without end points is empty or the closure of a diagram on two strands, and there
the generators act on a cup by scalars.  The multiple is unique when `λ⁻¹ - λ = z (δ - 1)`.  For `δ`
a unit this comes from the generic ring, for `δ - 1` a unit from a domain in which `δ` is not zero,
and these two cases cover every ring.

## Main results

* `KauffmanTangleAlgebra.algebraMap_surjective`: each tangle without end points is a multiple of the
  empty one, for all parameters.
* `KauffmanTangleAlgebra.algebraMap_bijective`: the multiple is unique.
-/

open Diagram Diagram.Sliced

namespace KauffmanTangleAlgebra

/-- A diagram without end points is empty or has a maximum on top. -/
theorem regularEq_nil_or_capRow : ∀ {w : List (List Elementary)}, IsSliced w 0 0 →
    RegularEq 0 0 w [] ∨ ∃ v, RegularEq 0 0 w ([capRow 0] ++ v)
  | [], h => .inl (.refl h)
  | [] :: w, h => by
    have h' := (regularEq_strands 0).append h.2
    exact (regularEq_nil_or_capRow h.2).imp (h'.trans ·) fun ⟨v, hv⟩ => ⟨v, h'.trans hv⟩
  | (a :: s) :: w, h => by
    have ha : a.ends true + simpleEnds s true = 0 := by simpa [simpleEnds] using h.1
    obtain rfl : a = .max := by cases a <;> simp_all [Elementary.ends]
    have hs : simpleEnds s true = 0 := by omega
    have h' := regularEq_split 0 0 [.max] s
    simp only [List.singleton_append, h.1, hs, List.replicate_zero, pad, List.nil_append,
      List.append_nil, zero_add, add_zero] at h'
    exact .inr ⟨_, h'.append h.2⟩

/-- A diagram without end points is empty or the closure of a diagram on two strands. -/
theorem regularEq_nil_or_closeWord {w : List (List Elementary)} (h : IsSliced w 0 0) :
    RegularEq 0 0 w [] ∨ ∃ v, IsSliced v 2 2 ∧ RegularEq 0 0 w (closeWord 0 v) := by
  refine (regularEq_nil_or_capRow h).imp id fun ⟨v, hv⟩ => ?_
  have hv' : IsSliced v 0 2 := hv.right.2
  obtain ⟨-, B, hB⟩ := isPushable_word v 0 2 hv'
  obtain ⟨X, hX, hr⟩ := hB (2 + 2 * B) (B + 1) B (by omega) (by omega) rfl
  obtain ⟨Z, hZ, hr'⟩ := exists_letterWord_sandwich B 1
  refine ⟨caps 2 B ++ (Z ++ (X ++ cups 2 B)), isSliced_stack (isSliced_caps 2 B)
    (isSliced_stack hZ.isSliced (isSliced_stack hX.isSliced (isSliced_cups 2 B))), hv.trans ?_⟩
  have h₁ := (hr'.append hv').prepend (isSliced_capRow 0)
  have h₂ := ((hr.prepend hZ.isSliced).prepend (isSliced_caps 2 B)).prepend (isSliced_capRow 0)
  simpa [closeWord, cups] using h₁.symm.trans (by simpa [cups] using h₂)

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- An element on two strands acts on the cup of a closure by a scalar. -/
theorem exists_closeLast_mul (y : BWMAlgebra R lam δ z 2) :
    ∃ c : R, ∀ u, closeLast lam δ z 0 (u * BWMAlgebra.toTangle lam δ z 2 y) =
      c • closeLast lam δ z 0 u := by
  have hG : ∀ u, closeLast lam δ z 0 (u * G lam δ z (0 : Fin (2 - 1))) =
      ((lam⁻¹ : Rˣ) : R) • closeLast lam δ z 0 u := fun u => by
    suffices H : (closeLast lam δ z 0).comp (LinearMap.mulRight R (G lam δ z (0 : Fin (2 - 1)))) =
        ((lam⁻¹ : Rˣ) : R) • closeLast lam δ z 0 from LinearMap.congr_fun H u
    refine linearMap_ext lam δ z fun w hw => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, G,
      mk_mul_mk, closeLast_mk]
    exact mk_curl_pos ([capRow 0] ++ w) [] 0 0 (by simp [closeWord, inContext, place, pad])
      (by simp [closeWord, inContext, pad]) _ _
  have hE : ∀ u, closeLast lam δ z 0 (u * E lam δ z (0 : Fin (2 - 1))) =
      δ • closeLast lam δ z 0 u := fun u => by
    suffices H : (closeLast lam δ z 0).comp (LinearMap.mulRight R (E lam δ z (0 : Fin (2 - 1)))) =
        δ • closeLast lam δ z 0 from LinearMap.congr_fun H u
    refine linearMap_ext lam δ z fun w hw => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, E,
      mk_mul_mk, closeLast_mk]
    exact mk_loop ([capRow 0] ++ w ++ [[.min]]) [] 0 0
      (by simp [closeWord, inContext, place, pad]) (by simp [closeWord, inContext, pad]) _ _
  induction y using BWMAlgebra.induction with
  | halg r => exact ⟨r, fun u => by rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def,
      map_smul]⟩
  | hg i =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨_, fun u => by rw [BWMAlgebra.toTangle_g]; exact hG u⟩
  | hginv i =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨((lam⁻¹ : Rˣ) : R) - z * (δ - 1), fun u => ?_⟩
    rw [BWMAlgebra.g_inv_eq, map_sub, map_smul, map_sub, map_one, BWMAlgebra.toTangle_g,
      BWMAlgebra.toTangle_e, mul_sub, mul_smul_comm, mul_sub, mul_one, map_sub, map_smul, map_sub,
      hG, hE]
    module
  | he i =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨_, fun u => by rw [BWMAlgebra.toTangle_e]; exact hE u⟩
  | hadd a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, fun u => by rw [map_add, mul_add, map_add, hc, hd, add_smul]⟩
  | hmul a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨d * c, fun u => by rw [map_mul (BWMAlgebra.toTangle _ _ _ _), ← mul_assoc, hd, hc,
      mul_smul]⟩

/-- Kauffman's relations make each combination of tangles without end points a multiple of the
empty one. -/
theorem algebraMap_surjective :
    Function.Surjective (algebraMap R (KauffmanTangleAlgebra R lam δ z 0)) := by
  refine Algebra.surjective_algebraMap_iff.2 (eq_bot_iff.2 fun x _ => ?_)
  obtain ⟨y, rfl⟩ := proj_surjective lam δ z 0 x
  induction y using MonoidAlgebra.induction_on with
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | smul c p hp => rw [map_smul]; exact Subalgebra.smul_mem _ (hp trivial) c
  | of T =>
    induction T using Quotient.inductionOn with
    | _ a =>
      change mk lam δ z (StripTangle.mk a.1 a.2) ∈ ⊥
      rcases regularEq_nil_or_closeWord a.2 with h | ⟨v, hv, h⟩
      · rw [mk_eq_of_regularEq lam δ z h, mk_nil]
        exact one_mem _
      · obtain ⟨y, hy⟩ := BWMAlgebra.toTangle_surjective_of_pos lam δ z one_le_two
          (mk lam δ z (StripTangle.mk v hv))
        obtain ⟨c, hc⟩ := exists_closeLast_mul lam δ z y
        have h₁ := hc 1
        rw [one_mul, hy, closeLast_mk, closeLast_one] at h₁
        rw [mk_eq_of_regularEq lam δ z h, h₁]
        exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (one_mem _) _) _

variable {lam δ z}

/-- If the scalars over a ring are different classes, then a scalar that is zero as a class is zero
wherever the parameters come from that ring. -/
theorem algebraMap_eq_zero_of_ringHom {S A : Type*} [CommRing S] [CommRing A] [Algebra R A]
    {lam' : Sˣ} {δ' z' : S}
    (hS : Function.Injective (algebraMap S (KauffmanTangleAlgebra S lam' δ' z' 0)))
    (f : S →+* A) (hlam : f lam' = algebraMap R A lam) (hδ : f δ' = algebraMap R A δ)
    (hz : f z' = algebraMap R A z) {x : R}
    (hx : algebraMap R (KauffmanTangleAlgebra R lam δ z 0) x = 0) : algebraMap R A x = 0 := by
  let E := RingEquiv.ofBijective (algebraMap S _) ⟨hS, algebraMap_surjective lam' δ' z'⟩
  have hE : ∀ s, f.comp E.symm.toRingHom (algebraMap S _ s) = f s := fun s =>
    congrArg f (E.symm_apply_apply s)
  obtain ⟨Ψ, -⟩ := exists_algHom (lam := lam) (δ := δ) (z := z) (f.comp E.symm.toRingHom)
    ((hE _).trans hlam) ((hE _).trans hδ) ((hE _).trans hz)
  rw [← Ψ.commutes, hx, map_zero]

open BWMAlgebra in
/-- Over the generic ring the scalars are different classes. -/
theorem algebraMap_injective_generic : Function.Injective (algebraMap GenericRing
    (KauffmanTangleAlgebra GenericRing GenericRing.lam GenericRing.delta GenericRing.z 0)) := by
  have h : Relations GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z (n := 0)
      (fun _ => (1 : GenericRingˣ)) (fun _ => 1) := by
    constructor <;> exact fun i => i.elim0
  have h₁ := (toTangle_injective 0).comp
    (Function.LeftInverse.injective (g := lift h) (lift h).commutes)
  exact fun a b hab => h₁ (by simpa only [Function.comp_apply, AlgHom.commutes] using hab)

/-- For `δ` a unit the scalars are different classes. -/
theorem algebraMap_injective_of_isUnit (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1))
    (hδ : IsUnit δ) : Function.Injective (algebraMap R (KauffmanTangleAlgebra R lam δ z 0)) := by
  obtain ⟨d, rfl⟩ := hδ
  obtain ⟨f, hl, hd, hz⟩ := BWMAlgebra.GenericRing.exists_ringHom lam d z h
  exact (injective_iff_map_eq_zero _).2 fun x =>
    algebraMap_eq_zero_of_ringHom (A := R) algebraMap_injective_generic f hl hd hz

/-- For `δ - 1` a unit the scalars are different classes. -/
theorem algebraMap_injective_of_isUnit_sub_one (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1))
    (hδ : IsUnit (δ - 1)) :
    Function.Injective (algebraMap R (KauffmanTangleAlgebra R lam δ z 0)) := by
  obtain ⟨s, hs⟩ := hδ
  obtain ⟨D, _, _, l, x, d, hd, -, hD⟩ := BWMAlgebra.exists_generic_domain (R × ℤ)
  obtain ⟨e, hl, hx⟩ := hD (MulEquiv.prodUnits.symm (lam, 1)) (MulEquiv.prodUnits.symm (s, 1))
  let p : D →+* R := (RingHom.fst R ℤ).comp e
  have hpx : p x = s := congrArg (fun u : (R × ℤ)ˣ => (u : R × ℤ).1) hx
  obtain rfl : Units.map (p : D →* R) l = lam :=
    Units.ext (congrArg (fun u : (R × ℤ)ˣ => (u : R × ℤ).1) hl)
  have h0 : (x : D) + 1 ≠ 0 := fun h0 => by
    have h1 := congrArg (RingHom.snd R ℤ) (congrArg e h0)
    rw [map_add, map_add, map_one, map_one, map_zero, map_zero,
      show RingHom.snd R ℤ (e x) = 1 from congrArg (fun u : (R × ℤ)ˣ => (u : R × ℤ).2) hx] at h1
    exact absurd h1 (by decide)
  have hK := algebraMap_injective_of_isUnit (R := FractionRing D)
    (lam := Units.map (algebraMap D (FractionRing D) : D →* FractionRing D) l)
    (δ := algebraMap D _ (x + 1)) (z := algebraMap D _ (d - 1)) (by
      rw [← map_inv, Units.coe_map, Units.coe_map, MonoidHom.coe_coe, ← map_sub, hd,
        map_add, map_one, add_sub_cancel_right, ← map_mul, mul_comm])
    (Ne.isUnit fun h1 => h0 (IsFractionRing.injective D _ (h1.trans (map_zero _).symm)))
  have hD' : Function.Injective (algebraMap D (KauffmanTangleAlgebra D l (x + 1) (d - 1) 0)) :=
    (injective_iff_map_eq_zero _).2 fun y hy => IsFractionRing.injective D (FractionRing D)
      ((algebraMap_eq_zero_of_ringHom (R := D) hK (RingHom.id _) rfl rfl rfl hy).trans
        (map_zero _).symm)
  refine (injective_iff_map_eq_zero _).2 fun y =>
    algebraMap_eq_zero_of_ringHom (R := R) (A := R) hD' p rfl ?_ (s.isUnit.mul_left_cancel ?_)
  · rw [map_add, hpx, map_one, hs]
    exact sub_add_cancel δ 1
  · rw [← hpx, ← map_mul, ← hd, map_sub, hpx, hs, mul_comm]
    exact h

/-- **The class of a tangle without end points is a multiple of the empty one in exactly one way**,
over every commutative ring in which `λ⁻¹ - λ = z (δ - 1)`. -/
theorem algebraMap_bijective (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) :
    Function.Bijective (algebraMap R (KauffmanTangleAlgebra R lam δ z 0)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, algebraMap_surjective lam δ z⟩
  have key : ∀ a : R, a = δ ∨ a = δ - 1 → ∃ n : ℕ, a ^ n * x = 0 := fun a ha => by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    have h' := congrArg (algebraMap R (Localization.Away a)) h
    rw [map_sub, map_mul, map_sub, map_one] at h'
    have hS : Function.Injective (algebraMap (Localization.Away a) (KauffmanTangleAlgebra _
        (Units.map (algebraMap R (Localization.Away a) : R →* Localization.Away a) lam)
        (algebraMap R _ δ) (algebraMap R _ z) 0)) := by
      rcases ha with rfl | rfl
      · exact algebraMap_injective_of_isUnit h' hu
      · exact algebraMap_injective_of_isUnit_sub_one h' (by simpa using hu)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a) _ x).1
      (algebraMap_eq_zero_of_ringHom (R := R) hS (RingHom.id _) rfl rfl rfl hx)
    exact ⟨n, hn⟩
  obtain ⟨m, hm⟩ := key δ (.inl rfl)
  obtain ⟨n, hn⟩ := key (δ - 1) (.inr rfl)
  obtain ⟨u, v, huv⟩ := IsCoprime.pow (m := m) (n := n)
    (show IsCoprime δ (δ - 1) from ⟨1, -1, by ring⟩)
  linear_combination u * hm + v * hn - x * huv

end KauffmanTangleAlgebra
