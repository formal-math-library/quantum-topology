/-
Fibre circles of tubes are meridians, and links with such circles are determined by their framings.
-/
import Canon.Bridge.Proofs.Kirby.MeridianSwitch
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Knot.MeridianCircle
import Canon.Lemmas.FurtherTheory.MeridianCircle.Disks

/-!
# Fibre circles as meridians

The disc over a parameter of a tube is a meridian disc; a link of period `2π` can be enlarged by
its boundary circle; and two framed links that consist of the same framed link and a meridian of
the same component with the same framing are isotopic.

## Main results

* `Knot.Link.IsMeridianCircle.isMeridian`
* `Knot.Link.exists_isMeridianCircle_snoc`
* `Kirby.isotopicB_of_ringed`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Metric

namespace Knot

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E n}

/-- The disc of a tube over a parameter is a meridian disc of the link of period one. -/
theorem Tube.isMeridianDisc_fibre (T : Tube L) (a : Fin n) (t : ℝ) :
    L.toPeriodOne.IsMeridianDisc a fun z => T a (t, z) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hT : ∀ q, HasFDerivAt (T a) (fderiv ℝ (T a) q) q := fun q =>
    ((T.contDiff_apply a).differentiable (by simp) q).hasFDerivAt
  have hfd : ∀ z v : ℂ, fderiv ℝ (fun z => T a (t, z)) z v = fderiv ℝ (T a) (t, z) (0, v) :=
    fun z v => by
      have : HasFDerivAt (fun z => T a (t, z)) _ z :=
        (hT (t, z)).comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
      rw [this.fderiv]
      rfl
  refine ⟨(T.contDiff_apply a).comp (contDiff_const.prodMk contDiff_id), fun z _ v w h => ?_,
    fun z _ w _ h => T.disc_eq_of_apply_eq h, ⟨t / (2 * π), ?_, fun z h => ?_⟩,
    fun z _ hz0 hm => ?_⟩
  · rw [hfd, hfd] at h
    exact congrArg Prod.snd ((T.fderiv_bijective a _).injective h)
  · show T a (t, 0) = L a (2 * π * (t / (2 * π)))
    rw [mul_div_cancel₀ t hp.ne', T.core]
  · have hd : deriv (L a) t = fderiv ℝ (T a) (t, 0) (1, 0) := by
      have h1 : HasDerivAt (fun s => T a (s, (0 : ℂ))) (fderiv ℝ (T a) (t, 0) (1, 0)) t :=
        (hT (t, 0)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [← h1.deriv, funext fun s => T.core a s]
    have hcd : deriv (L.toPeriodOne.curve a) (t / (2 * π)) =
        fderiv ℝ (T a) (t, 0) ((2 * π) • ((1 : ℝ), (0 : ℂ))) := by
      show deriv (fun s => L a (2 * π * s)) _ = _
      rw [Link.deriv_curve_comp_const_mul, mul_div_cancel₀ t hp.ne', hd, map_smul]
    rw [hfd, hcd] at h
    have := congrArg Prod.fst ((T.fderiv_bijective a _).injective h)
    simp at this
  · rw [Link.image_toPeriodOne] at hm
    obtain ⟨k, x, hx⟩ := mem_iUnion.1 hm
    rw [← T.core] at hx
    exact hz0 (T.injective hx).2.1.symm

/-- A periodic reparametrisation of a meridian circle is a meridian. -/
theorem Link.IsMeridianCircle.isMeridian {a : Fin n} {γ : ℝ → E}
    (h : L.IsMeridianCircle a (range γ)) :
    L.toPeriodOne.IsMeridian a fun u => γ (2 * π * u) := by
  obtain ⟨t, v, D, hc⟩ := h
  obtain ⟨T, hT⟩ := FurtherTheory.exists_tube_circle D
  refine ⟨_, T.isMeridianDisc_fibre a t, ?_⟩
  have hsurj : Function.Surjective fun u : ℝ => 2 * π * u := fun y =>
    ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  exact (hsurj.range_comp γ).trans
    (hc.trans (image_congr fun w hw => (hT w (mem_sphere_zero_iff_norm.1 hw)).symm))

/-- A link of period `2π` and the fibre circle of a tube make a link with one more component. -/
theorem Link.exists_isMeridianCircle_snoc (L : Link (𝓡 3) E n) (a : Fin n) :
    ∃ K : Link (𝓡 3) E (n + 1), (∀ (k : Fin n) (u : ℝ), K k.castSucc u = L k u) ∧
      L.IsMeridianCircle a (range (K (Fin.last n))) := by
  obtain ⟨T⟩ := Tube.nonempty L
  set c : ℝ → E := fun u => T a (0, (1 : ℝ) • Canon.rimPoint u) with hc
  have hx : L.toPeriodOne.IsExtraCurve c :=
    (T.isMeridianDisc_fibre a 0).isExtraCurve (s := 1) ⟨one_pos, le_rfl⟩
  let K : Link (𝓡 3) E (n + 1) := Link.ofPeriodOne (Canon.Link.snoc hx) (Equiv.refl (Fin (n + 1)))
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨K, fun k u => ?_, 0, _, FurtherTheory.fibreDisk T a 0, ?_⟩
  · refine (congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → E) c L.toPeriodOne.curve k)
      ((2 * π)⁻¹ * u)).trans ?_
    show L k (2 * π * ((2 * π)⁻¹ * u)) = _
    rw [mul_inv_cancel_left₀ hp.ne']
  · have hsurj : Function.Surjective fun u : ℝ => (2 * π)⁻¹ * u := fun y =>
      ⟨2 * π * y, inv_mul_cancel_left₀ hp.ne' y⟩
    have : ∀ u, K (Fin.last n) u = c ((2 * π)⁻¹ * u) := fun u =>
      congrFun (Fin.snoc_last (α := fun _ => ℝ → E) c L.toPeriodOne.curve) _
    rw [← Canon.range_rimPoint, ← range_comp, funext this]
    refine (hsurj.range_comp c).trans (congrArg range (funext fun u => ?_))
    simp [hc]

end Knot

namespace Kirby

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A framed link read off one of period one that consists of a framed link and a meridian of one
of its components is ringed in period one. -/
theorem isRinged_of_ofPeriodOne {n m : ℕ} {L : Knot.Link (𝓡 3) E n} {a : Fin n}
    {F : Canon.SpatialFramedLink} {e₀ : Fin m ≃ Fin F.numComponents} {g : Fin n → ℤ}
    {K : Knot.IntFramedLink (𝓡 3) E m} (hF : Knot.IntFramedLink.ofPeriodOne F e₀ = K)
    (e : Option (Fin n) ≃ Fin m)
    (hK : ∀ k, range (K.toLink (e (some k))) = range (L k) ∧ K.framing (e (some k)) = g k)
    (hmer : L.toPeriodOne.IsMeridian a fun u => K.toLink (e none) (2 * π * u))
    (hK0 : K.framing (e none) = 0) : F.IsRinged L.toPeriodOne a g 0 := by
  subst hF
  have hp : (2 * π) ≠ 0 := by positivity
  have hcurve : ∀ j, F.curve (e₀ j) =
      (Knot.IntFramedLink.ofPeriodOne F e₀).toLink j ∘ fun u => 2 * π * u := fun j =>
    funext fun u => (congrArg (F.curve (e₀ j)) (inv_mul_cancel_left₀ hp u)).symm
  have hsurj : Function.Surjective fun u : ℝ => 2 * π * u := fun y =>
    ⟨y / (2 * π), mul_div_cancel₀ y hp⟩
  refine ⟨e.trans e₀, fun k => ⟨?_, (hK k).2⟩, ?_, hK0⟩
  · exact (congrArg range (hcurve _)).trans ((hsurj.range_comp _).trans
      ((hK k).1.trans (hsurj.range_comp (L k)).symm))
  · exact (congrArg (L.toPeriodOne.IsMeridian a) (hcurve _)).mpr hmer

/-- Two framed links made of the same framed link and a zero-framed meridian of the same component
are isotopic. -/
theorem isotopicB_of_ringed {n m m' : ℕ} {L : Knot.Link (𝓡 3) E n} {a : Fin n} {g : Fin n → ℤ}
    {K : Knot.IntFramedLink (𝓡 3) E m} {K' : Knot.IntFramedLink (𝓡 3) E m'}
    (e : Option (Fin n) ≃ Fin m) (e' : Option (Fin n) ≃ Fin m')
    (hK : ∀ k, range (K.toLink (e (some k))) = range (L k) ∧ K.framing (e (some k)) = g k)
    (hmer : L.toPeriodOne.IsMeridian a fun u => K.toLink (e none) (2 * π * u))
    (hK0 : K.framing (e none) = 0)
    (hK' : ∀ k, range (K'.toLink (e' (some k))) = range (L k) ∧ K'.framing (e' (some k)) = g k)
    (hmer' : L.toPeriodOne.IsMeridian a fun u => K'.toLink (e' none) (2 * π * u))
    (hK0' : K'.framing (e' none) = 0) : K.IsotopicB K' := by
  obtain ⟨F, e₀, hF⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne K
  obtain ⟨F', e₀', hF'⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne K'
  have h := (isRinged_of_ofPeriodOne hF e hK hmer hK0).isIsotopicUnoriented
    (isRinged_of_ofPeriodOne hF' e' hK' hmer' hK0')
  subst hF hF'
  exact Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented h e₀ e₀'

end Kirby

end
