import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.MoveCut
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# Vacuum sectors are faithful beyond the upper half

A diffeomorphism supported inside a black (white) interval is implemented on every sector by the
unitary that inner covariance gives. By strong additivity it carries an interval around the upper
defect point into the upper half, on which a vacuum sector is faithful. So a vacuum sector is
faithful on intervals that reach further to one side.

## Main results

* `FieldTheoryResults.ConformalNets.injective_upper_of_black`: faithfulness moves along the black side.
* `FieldTheoryResults.ConformalNets.injective_upper_of_lo`: intervals longer on the black side.
* `FieldTheoryResults.ConformalNets.injective_upper_of_hi`: intervals longer on the white side.
* `FieldTheoryResults.ConformalNets.injective_upper_of_both`: intervals longer on both sides.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E : BicolouredNet A B}

/-- **A sector that is faithful on an interval is faithful on those reaching further to the black
side only.** -/
theorem injective_upper_of_black {H : Sector D E} (hB : B.IsConformal) (hD : D.IsDefect)
    {I I' : BiInterval} (hI : I.IsUpper) (hI' : I'.IsUpper) (hlo : I'.lo ≤ I.lo)
    (hinj : Function.Injective (H.upper I' hI')) : Function.Injective (H.upper I hI) := by
  obtain ⟨k₀, hk₀, hk₀'⟩ := exists_between (lt_min I.hi_pos I'.hi_pos)
  obtain ⟨k₁, hk₁, hk₁'⟩ := exists_between (max_lt hI.2.2 hI'.2.2)
  obtain ⟨hk₀I, hk₀one⟩ := lt_min_iff.1 hk₀'
  obtain ⟨hk₁I, hk₁one⟩ := max_lt_iff.1 hk₁
  let K : Interval := ⟨k₀, k₁, by linarith⟩
  obtain ⟨G, hG, hGd, hGp, ε, hε, hfix⟩ :=
    Interval.Emb.exists_moving_fun (a := k₀) (b := k₁) (p := I.hi) (q := I'.hi)
      ⟨hk₀I, hk₁I⟩ ⟨hk₀one, hk₁one⟩
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hlow : ∀ t, t ≤ k₀ → G t = t := fun t ht => hfix t (.inl (by linarith))
  have hGlo : G I.lo = I.lo := hlow _ (by linarith [I.lo_neg])
  have hm : ∀ t ∈ I.toInterval.carrier, G t ∈ I'.toInterval.carrier := fun t ht =>
    ⟨hlo.trans (hGlo ▸ hmono.monotone ht.1), (hmono.monotone ht.2).trans_eq hGp⟩
  let f : Emb I I' :=
    ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hm, k₀, hk₀,
      fun x hx => hlow _ (abs_lt.1 hx).2.le⟩
  have hf : f.IsPreserving := hI.1.trans hI'.1.symm
  have hmK : ∀ t ∈ K.carrier, G t ∈ K.carrier := fun t ht =>
    ⟨(hlow k₀ le_rfl).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq (hfix k₁ (.inr (sub_le_self _ hε.le)))⟩
  let g : Interval.Emb K K := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmK
  have hgr : g.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (g x).2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le hG.continuous.continuousOn
      (show y ∈ Icc (G k₀) (G k₁) by
        rw [hlow k₀ le_rfl, hfix k₁ (.inr (sub_le_self _ hε.le))]; exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, hgu⟩ := hB.innerCovariance g hgr
    ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
  have hK : K.IsBlack := ⟨hk₀, hk₁'⟩
  let J : BiInterval := ⟨⟨I.lo, k₀, I.lo_neg.trans hk₀⟩, I.lo_neg, hk₀, I.positive⟩
  let L : Interval := ⟨k₀, I.hi, hk₀I⟩
  let L' : Interval := ⟨k₀, I'.hi, hk₀one⟩
  have hJ : J.IsUpper := ⟨hI.1, hI.2.1, show k₀ < 2 by linarith⟩
  have hL : L.IsBlack := ⟨hk₀, hI.2.2⟩
  have hL' : L'.IsBlack := ⟨hk₀, hI'.2.2⟩
  let j : Emb J I := Emb.incl le_rfl hk₀I.le
  let l : BlackEmb L I := BlackEmb.incl hk₀ le_rfl
  have hgen := hD.additivity_black j l <| by
    rw [show j.toEmb.range = Icc I.lo k₀ from Subtype.range_coe,
      show l.toEmb.range = Icc k₀ I.hi from Subtype.range_coe]
    exact Icc_union_Icc_eq_Icc (by linarith [I.lo_neg]) hk₀I.le
  let V : H.space →L[ℂ] H.space := H.black K hK u
  let π : (D.alg I).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
    compHom (H.upper I' hI') (D.map f) (D.map_oriented f) hf
  have hstar : ∀ x, star (D.map j x) = D.map j (star x) :=
    fun x => ((D.map_oriented j).map_star x).symm
  have hstarl : ∀ x, star (D.black l x) = D.black l (star x) :=
    fun x => ((D.black_oriented l).map_star x).symm
  have hj : ∀ y, V ∘L H.upper I hI (D.map j y) = π (D.map j y) ∘L V := fun y => by
    have hJst : k₀ ≤ I'.hi := hk₀one.le
    show V ∘L H.upper I hI (D.map j y) = H.upper I' _ (D.map f (D.map j y)) ∘L V
    rw [← D.map_comp, show f.comp j =
      Emb.incl (I := J) (J := I') hlo hJst from
        Emb.ext (funext fun t => Subtype.ext (hlow _ t.2.2)),
      H.upper_incl hJ hI]
    exact (H.black_upper_comm hK hJ le_rfl u y).trans
      (congrArg (fun T => T ∘L V) (H.upper_incl hJ hI' _ _ y).symm)
  have hl : ∀ a, V ∘L H.upper I hI (D.black l a) = π (D.black l a) ∘L V := fun a => by
    have hmL : ∀ t ∈ L.carrier, G t ∈ L'.carrier := fun t ht =>
      ⟨(hlow k₀ le_rfl).ge.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans_eq hGp⟩
    let gL : Interval.Emb L L' := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmL
    show V ∘L H.upper I hI (D.black l a) = H.upper I' _ (D.map f (D.black l a)) ∘L V
    rw [← D.map_black, show f.compBlack l =
      (BlackEmb.incl (J := L') (I := I') hk₀ le_rfl).comp gL from
        BlackEmb.ext (funext fun t => Subtype.ext rfl), D.black_comp,
      H.upper_black hL hI le_rfl, H.upper_black hL' hI' le_rfl,
      ← H.black_incl hL hK (le_refl k₀) hk₁I.le, ← H.black_incl hL' hK (le_refl k₀) hk₁one.le,
      ← B.map_comp, show (Interval.Emb.incl (I := L') (J := K) (le_refl k₀) hk₁one.le).comp gL =
        g.comp (Interval.Emb.incl (I := L) (J := K) (le_refl k₀) hk₁I.le) from
          Interval.Emb.ext rfl, B.map_comp, hgu]
    show H.black K hK u * _ = _ * H.black K hK u
    rw [← map_mul, ← map_mul, mul_assoc, hu.1, mul_one]
  have key : ∀ z, V ∘L H.upper I hI z = π z ∘L V := by
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := (D.alg I).alg)
      (hgen.2 (subset_generated _)) (H.upper I hI) π (H.upper_normal I hI)
      (isNormalMap_comp (φ := fun x => D.map f x) (π := fun z => H.upper I' _ z)
        (D.map_oriented f).normal (H.upper_normal _ _)) V ?_ z
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨D.map j x, rfl, hj x, (hstar x).symm ▸ hj (star x)⟩
    · exact ⟨D.black l a, rfl, hl a, (hstarl a).symm ▸ hl (star a)⟩
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h := key z
  rw [hz, ContinuousLinearMap.comp_zero] at h
  have h1 : π z * (V * H.black K hK (star u)) = 0 := by
    rw [← mul_assoc, ContinuousLinearMap.mul_def (π z), ← h, zero_mul]
  rw [show V * H.black K hK (star u) = 1 by rw [← map_mul, hu.2, map_one], mul_one] at h1
  have h2 : D.map f z = 0 := hinj (h1.trans (map_zero _).symm)
  exact D.map_injective f (h2.trans (map_zero _).symm)

/-- **A vacuum sector is faithful on intervals reaching further to the black side.** -/
theorem injective_upper_of_lo {H : Sector D D} (hH : H.IsVacuum) (hB : B.IsConformal)
    (hD : D.IsDefect) {I : BiInterval} (hI : I.IsUpper) (hlo : -1 ≤ I.lo) :
    Function.Injective (H.upper I hI) :=
  injective_upper_of_black hB hD hI isUpper_standard hlo hH.left_injective

/-- **A vacuum sector is faithful on intervals reaching further to the white side.** -/
theorem injective_upper_of_hi {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hD : D.IsDefect) {I : BiInterval} (hI : I.IsUpper) (hhi : I.hi ≤ 1) :
    Function.Injective (H.upper I hI) := by
  obtain ⟨k₁, hk₁', hk₁⟩ := exists_between (max_lt I.lo_neg (neg_neg_iff_pos.2 one_pos : (-1 : ℝ) < 0))
  obtain ⟨k₀, hk₀', hk₀⟩ := exists_between (lt_min hI.2.1 (by norm_num : (-2 : ℝ) < -1))
  obtain ⟨hk₁I, hk₁one⟩ := max_lt_iff.1 hk₁'
  obtain ⟨hk₀I, hk₀one⟩ := lt_min_iff.1 hk₀
  let K : Interval := ⟨k₀, k₁, by linarith⟩
  obtain ⟨G, hG, hGd, hGp, ε, hε, hfix⟩ :=
    Interval.Emb.exists_moving_fun (a := k₀) (b := k₁) (p := I.lo) (q := -1)
      ⟨hk₀I, hk₁I⟩ ⟨hk₀one, hk₁one⟩
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hup : ∀ t, k₁ ≤ t → G t = t := fun t ht => hfix t (.inr (by linarith))
  have hGhi : G I.hi = I.hi := hup _ (by linarith [I.hi_pos])
  have hm : ∀ t ∈ I.toInterval.carrier, G t ∈ standard.toInterval.carrier := fun t ht =>
    ⟨hGp.ge.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans (hGhi.le.trans hhi)⟩
  let f : Emb I standard :=
    ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hm, -k₁, neg_pos.2 hk₁,
      fun x hx => hup _ (by linarith [(abs_lt.1 hx).1])⟩
  have hf : f.IsPreserving := hI.1
  have hmK : ∀ t ∈ K.carrier, G t ∈ K.carrier := fun t ht =>
    ⟨(hfix k₀ (.inl (le_add_of_nonneg_right hε.le))).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq (hup k₁ le_rfl)⟩
  let g : Interval.Emb K K := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmK
  have hgr : g.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (g x).2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le hG.continuous.continuousOn
      (show y ∈ Icc (G k₀) (G k₁) by
        rw [hup k₁ le_rfl, hfix k₀ (.inl (le_add_of_nonneg_right hε.le))]; exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, hgu⟩ := hA.innerCovariance g hgr
    ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
  have hK : K.IsWhite := ⟨hk₀', hk₁⟩
  let J : BiInterval := ⟨⟨k₁, I.hi, hk₁.trans I.hi_pos⟩, hk₁, I.hi_pos, I.positive⟩
  let L : Interval := ⟨I.lo, k₁, hk₁I⟩
  let L' : Interval := ⟨-1, k₁, hk₁one⟩
  have hJ : J.IsUpper := ⟨hI.1, show -2 < k₁ by linarith, hI.2.2⟩
  have hL : L.IsWhite := ⟨hI.2.1, hk₁⟩
  have hL' : L'.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, hk₁⟩
  let j : Emb J I := Emb.incl hk₁I.le le_rfl
  let l : WhiteEmb L I := WhiteEmb.incl le_rfl hk₁
  have hgen := hD.additivity_white j l <| by
    rw [show j.toEmb.range = Icc k₁ I.hi from Subtype.range_coe,
      show l.toEmb.range = Icc I.lo k₁ from Subtype.range_coe, union_comm]
    exact Icc_union_Icc_eq_Icc hk₁I.le (by linarith [I.hi_pos])
  let V : H.space →L[ℂ] H.space := H.white K hK u
  let π : (D.alg I).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
    compHom (H.upper standard isUpper_standard) (D.map f) (D.map_oriented f) hf
  have hstar : ∀ x, star (D.map j x) = D.map j (star x) :=
    fun x => ((D.map_oriented j).map_star x).symm
  have hstarl : ∀ x, star (D.white l x) = D.white l (star x) :=
    fun x => ((D.white_oriented l).map_star x).symm
  have hj : ∀ y, V ∘L H.upper I hI (D.map j y) = π (D.map j y) ∘L V := fun y => by
    have hJst : (-1 : ℝ) ≤ k₁ := hk₁one.le
    show V ∘L H.upper I hI (D.map j y) = H.upper standard _ (D.map f (D.map j y)) ∘L V
    rw [← D.map_comp, show f.comp j =
      Emb.incl (I := J) (J := standard) hJst hhi from
        Emb.ext (funext fun t => Subtype.ext (hup _ t.2.1)),
      H.upper_incl hJ hI]
    exact (H.white_upper_comm hK hJ le_rfl u y).trans
      (congrArg (fun T => T ∘L V) (H.upper_incl hJ isUpper_standard _ _ y).symm)
  have hl : ∀ a, V ∘L H.upper I hI (D.white l a) = π (D.white l a) ∘L V := fun a => by
    have hmL : ∀ t ∈ L.carrier, G t ∈ L'.carrier := fun t ht =>
      ⟨hGp.ge.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans_eq (hup k₁ le_rfl)⟩
    let gL : Interval.Emb L L' := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmL
    show V ∘L H.upper I hI (D.white l a) = H.upper standard _ (D.map f (D.white l a)) ∘L V
    rw [← D.map_white, show f.compWhite l =
      (WhiteEmb.incl (J := L') (I := standard) le_rfl hk₁).comp gL from
        WhiteEmb.ext (funext fun t => Subtype.ext rfl), D.white_comp,
      H.upper_white hL hI le_rfl, H.upper_white hL' isUpper_standard le_rfl,
      ← H.white_incl hL hK hk₀I.le (le_refl k₁), ← H.white_incl hL' hK hk₀one.le (le_refl k₁),
      ← A.map_comp, show (Interval.Emb.incl (I := L') (J := K) hk₀one.le (le_refl k₁)).comp gL =
        g.comp (Interval.Emb.incl (I := L) (J := K) hk₀I.le (le_refl k₁)) from
          Interval.Emb.ext rfl, A.map_comp, hgu]
    show H.white K hK u * _ = _ * H.white K hK u
    rw [← map_mul, ← map_mul, mul_assoc, hu.1, mul_one]
  have key : ∀ z, V ∘L H.upper I hI z = π z ∘L V := by
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := (D.alg I).alg)
      (hgen.2 (subset_generated _)) (H.upper I hI) π (H.upper_normal I hI)
      (isNormalMap_comp (φ := fun x => D.map f x) (π := fun z => H.upper standard _ z)
        (D.map_oriented f).normal (H.upper_normal _ _)) V ?_ z
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨D.map j x, rfl, hj x, (hstar x).symm ▸ hj (star x)⟩
    · exact ⟨D.white l a, rfl, hl a, (hstarl a).symm ▸ hl (star a)⟩
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h := key z
  rw [hz, ContinuousLinearMap.comp_zero] at h
  have h1 : π z * (V * H.white K hK (star u)) = 0 := by
    rw [← mul_assoc, ContinuousLinearMap.mul_def (π z), ← h, zero_mul]
  rw [show V * H.white K hK (star u) = 1 by rw [← map_mul, hu.2, map_one], mul_one] at h1
  have h2 : D.map f z = 0 := hH.left_injective (h1.trans (map_zero _).symm)
  exact D.map_injective f (h2.trans (map_zero _).symm)

/-- **A vacuum sector is faithful on intervals reaching further to both sides.** -/
theorem injective_upper_of_both {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect) {I : BiInterval} (hI : I.IsUpper) :
    Function.Injective (H.upper I hI) := by
  let I' : BiInterval := ⟨⟨I.lo, 1, I.lo_neg.trans one_pos⟩, I.lo_neg, one_pos, I.positive⟩
  have hI' : I'.IsUpper := ⟨hI.1, hI.2.1, show (1 : ℝ) < 2 by norm_num⟩
  exact injective_upper_of_black hB hD hI hI' le_rfl
    (injective_upper_of_hi hH hA hD hI' le_rfl)

end FieldTheoryResults.ConformalNets
