/-
Twists about two curves crossing once reach every essential curve of a one-holed torus piece.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Model
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.TorusIsotopy
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.PeripheralAroundLoop

/-!
# The orbit of a curve under two twists in a piece of type `(1, 0, 1)`

Let the open set `U` of interior points be a torus less a point.  An essential curve of `U` is
not null-homotopic on the torus, for a disc there would make it trivial or peripheral in `U`.
In the coordinates of such a curve a twist supported near it is a horizontal shear, so it adds to
the class of a loop its wedge with the class of the curve times that class, up to one sign.  Two
curves crossing once have unimodular classes, so by Euclid's algorithm the group of their twists
carries the first to a curve of any primitive class; curves of one class differ by an isotopy
supported in `U`.

## Main result

* `BordismPresentation.Markings.exists_twists_orbit_oneHoled`: the orbit.
-/

noncomputable section

open Set Function Filter Topology Surface
open scoped Manifold ContDiff ComplexConjugate
open Torus (loopClass)

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [T2Space S] in
/-- A piece of type `(1, 0, 1)` is a torus less a point. -/
private theorem exists_torus_coordinates {U : Set S} (hT : IsOfType U 1 0 1) :
    ∃ p : Circle × Circle, Nonempty (↥U ≃ₜ {w : Circle × Circle // w ≠ p}) := by
  obtain ⟨ι, -, hι, -, hcard⟩ := hT.exists_isPuncturedSurface
  obtain ⟨e⟩ := isOfType_torus.nonempty_homeomorph_standard
  obtain ⟨q, hq⟩ := ncard_eq_one.1 hcard
  refine ⟨e.symm q, ⟨hι.isEmbedding.toHomeomorph.trans (e.symm.subtype fun x => ?_)⟩⟩
  rw [← not_iff_not, ← mem_compl_iff, hq, mem_singleton_iff, not_not, e.symm.injective.eq_iff]

omit [T2Space S] in
/-- A homeomorphism fixing the complement of a set acts on it. -/
private theorem exists_restrict {U : Set S} {W : Type*} [TopologicalSpace W] (e : ↥U ≃ₜ W)
    (g : S ≃ₜ S) (hg : ∀ x ∉ U, g x = x) :
    ∃ gW : W ≃ₜ W, ∀ w, g (e.symm w : S) = (e.symm (gW w) : S) := by
  have h : ∀ x, x ∈ U ↔ g x ∈ U := fun x => by
    refine ⟨fun hx => by_contra fun hn => hn ?_, fun hx => by_contra fun hn => hn ?_⟩
    · rw [g.injective (hg _ hn)]
      exact hx
    · rwa [hg x hn] at hx
  exact ⟨e.symm.trans ((g.subtype h).trans e), fun w => by simp⟩

/-- A loop of the torus less a point, as a loop of the torus. -/
private def toTorus {p : Circle × Circle} (α : C(Circle, {w : Circle × Circle // w ≠ p})) :
    C(Circle, Circle × Circle) :=
  ⟨fun z => (α z).1, continuous_subtype_val.comp α.continuous⟩

/-- An injective loop of the torus less a point is injective on the torus. -/
private theorem injective_toTorus {p : Circle × Circle}
    {α : C(Circle, {w : Circle × Circle // w ≠ p})} (hα : Injective α) : Injective (toTorus α) :=
  Subtype.val_injective.comp hα

/-- The map of degree one which turns once across a band around `1` and is `1` off it. -/
private theorem exists_windMap {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < Real.pi / 2) :
    ∃ m : C(Circle, Circle), Circle.degree m = 1 ∧ ∀ y : Circle, m y =
      Circle.exp (-2 * Real.pi * Planar.profile 1 3 (2 + Complex.arg y / κ)) := by
  set f : ℝ → Circle := fun a => Circle.exp (-2 * Real.pi * Planar.profile 1 3 (2 + a / κ))
  have hf : Continuous f := by
    unfold f Planar.profile
    fun_prop
  have hout : ∀ a : ℝ, κ ≤ |a| → f a = 1 := fun a ha => by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h] at ha
      have : 1 ≤ a / κ := (one_le_div hκ).2 ha
      have h0 : Planar.profile 1 3 (2 + a / κ) = 0 :=
        max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by norm_num)))
      simp [f, h0]
    · rw [abs_of_nonpos h] at ha
      have : a / κ ≤ -1 := by rw [div_le_iff₀ hκ]; linarith
      have h1 : Planar.profile 1 3 (2 + a / κ) = 1 := by
        rw [Planar.profile, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith),
          max_eq_right zero_le_one]
      show Circle.exp _ = 1
      rw [h1, mul_one, neg_mul, Circle.exp_neg, Circle.exp_two_pi, inv_one]
  have hm : Continuous fun y : Circle => f (Complex.arg y) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : (y : ℂ) ∈ Complex.slitPlane
    · exact hf.continuousAt.comp
        ((Complex.continuousAt_arg hy).comp continuous_subtype_val.continuousAt)
    · have hneg : (y : ℂ).re < 0 := by
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hy
        refine hy.1.lt_of_ne fun h0 => Circle.coe_ne_zero y (Complex.ext h0 hy.2)
      refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
      filter_upwards [(Complex.continuous_re.comp continuous_subtype_val).continuousAt
        (Iio_mem_nhds hneg)] with z hz
      refine (hout _ (hκ'.le.trans (le_of_lt (lt_of_not_ge fun h => ?_)))).symm
      exact absurd (Complex.abs_arg_le_pi_div_two_iff.1 h) (not_le.2 hz)
  refine ⟨⟨_, hm⟩, ?_, fun y => rfl⟩
  have hπ := Real.pi_pos
  obtain ⟨G, hG⟩ := Circle.exists_lift ⟨_, hm⟩
  set F : ℝ → ℝ := fun a => -2 * Real.pi * Planar.profile 1 3 (2 + a / κ)
  have hF : Continuous F := by
    unfold F Planar.profile
    fun_prop
  have : PreconnectedSpace (Icc (-Real.pi) Real.pi) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc (-Real.pi) Real.pi) := ⟨⟨0, by constructor <;> linarith⟩⟩
  have hagree : ∀ a : Icc (-Real.pi) Real.pi, Circle.exp (G a) = Circle.exp (F a) := fun a => by
    rw [hG]
    show f (Complex.arg (Circle.exp a)) = f a
    rcases a.2.1.lt_or_eq with h | h
    · rw [Circle.arg_exp h a.2.2]
    · rw [← h, show Circle.exp (-Real.pi) = Circle.exp Real.pi from
          Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩, Circle.arg_exp (by linarith) le_rfl,
        hout Real.pi (by rw [abs_of_pos hπ]; linarith),
        hout (-Real.pi) (by rw [abs_neg, abs_of_pos hπ]; linarith)]
  obtain ⟨c, hc⟩ := Circle.exists_int_of_exp_eq (F := fun a : Icc (-Real.pi) Real.pi => G a)
    (G := fun a : Icc (-Real.pi) Real.pi => F a) (by fun_prop) (by fun_prop) hagree
  have h1 : G Real.pi = _ := hc ⟨Real.pi, by constructor <;> linarith⟩
  have h2 : G (-Real.pi) = _ := hc ⟨-Real.pi, by constructor <;> linarith⟩
  have h3 := Circle.lift_add_two_pi G.continuous hG (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, h1, h2] at h3
  have hFp : F Real.pi = 0 := by
    have : 1 ≤ Real.pi / κ := (one_le_div hκ).2 (by linarith)
    have h0 : Planar.profile 1 3 (2 + Real.pi / κ) = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by norm_num)))
    simp [F, h0]
  have hFm : F (-Real.pi) = -(2 * Real.pi) := by
    have : -Real.pi / κ ≤ -1 := by rw [div_le_iff₀ hκ]; linarith
    have h0 : Planar.profile 1 3 (2 + -Real.pi / κ) = 1 := by
      rw [Planar.profile, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith),
        max_eq_right zero_le_one]
    simp [F, h0]
  have h4 : ((Circle.degree ⟨_, hm⟩ : ℤ) : ℝ) * (2 * Real.pi) = 1 * (2 * Real.pi) := by
    simp only [hFp, hFm] at h3
    linarith
  exact_mod_cast mul_right_cancel₀ (by positivity) h4

variable (X : ESurface I S) {U : Set S} {p : Circle × Circle}
  (e : ↥U ≃ₜ {w : Circle × Circle // w ≠ p})

/-- **The twist about a curve of a torus less a point** is supported in it and adds to the class of
a loop the wedge with the class of the curve times that class, up to one sign. -/
private theorem exists_twist (hUb : Disjoint U (I.boundary S))
    {α : C(Circle, {w : Circle × Circle // w ≠ p})} (hα : Injective α)
    (hne : ¬ (toTorus α).Nullhomotopic) :
    ∃ t : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation (range fun z => (e.symm (α z) : S)) (HomeoMod.mk t) ∧
      (∀ x ∉ U, (t : S ≃ₜ S) x = x) ∧ ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
        ∀ β β' : C(Circle, {w : Circle × Circle // w ≠ p}),
          (∀ z, (t : S ≃ₜ S) (e.symm (β z) : S) = (e.symm (β' z) : S)) →
          loopClass (toTorus β') = loopClass (toTorus β) + (k * (loopClass (toTorus α) 0 *
            loopClass (toTorus β) 1 - loopClass (toTorus α) 1 * loopClass (toTorus β) 0)) •
              loopClass (toTorus α) := by
  obtain ⟨H', A, hd, hH, hA, hv⟩ := TorusCurves.exists_straighten (injective_toTorus hα) hne
  set y₀ : Circle := (H'.symm p).2
  set θ₀ : ℝ := Complex.arg y₀
  have hθ₀ : θ₀ ≠ 0 := fun h0 => by
    have h1 : y₀ = 1 := by
      rw [← Circle.exp_arg y₀]
      show Circle.exp θ₀ = 1
      rw [h0, Circle.exp_zero]
    have h2 : H'.symm p = ((H'.symm p).1, 1) := Prod.ext rfl h1
    refine (α (H'.symm p).1).2 ?_
    show toTorus α _ = p
    rw [← hH, ← h2, H'.apply_symm_apply]
  set κ : ℝ := |θ₀| / 3
  have hπ := Real.pi_pos
  have hκ : 0 < κ := by positivity
  have hκ' : κ ≤ Real.pi / 3 := by
    have := Complex.abs_arg_le_pi (y₀ : ℂ)
    simp only [κ, θ₀]
    linarith
  obtain ⟨m, hdeg, hm⟩ := exists_windMap hκ (by linarith)
  -- the band around the curve, run either way
  set W : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 7 / 2}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hW0 : ∀ z ∈ W, z ≠ 0 := fun z hz h0 => by
    have := hz.1
    rw [h0, norm_zero] at this
    linarith
  have hWs : ∀ z ∈ W, |κ * (‖z‖ - 2)| < |θ₀| := fun z hz => by
    have h1 : |‖z‖ - 2| < 3 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    calc |κ * (‖z‖ - 2)| = κ * |‖z‖ - 2| := by rw [abs_mul, abs_of_pos hκ]
      _ < κ * 3 := mul_lt_mul_of_pos_left h1 hκ
      _ = |θ₀| := by simp [κ]
  have harg : ∀ z ∈ W, Complex.arg (Circle.exp (κ * (‖z‖ - 2))) = κ * (‖z‖ - 2) := fun z hz => by
    have := abs_lt.1 ((hWs z hz).trans_le (Complex.abs_arg_le_pi _))
    exact Circle.arg_exp this.1 this.2.le
  let φ : ℤ → ℂ → Circle × Circle := fun ε z =>
    H' (Jordan.dir z ^ ε, Circle.exp (κ * (‖z‖ - 2)))
  have hφp : ∀ ε, ∀ z ∈ W, φ ε z ≠ p := fun ε z hz h => by
    have h1 : y₀ = Circle.exp (κ * (‖z‖ - 2)) := by simp [y₀, ← h, φ]
    have h2 := hWs z hz
    rw [show θ₀ = κ * (‖z‖ - 2) by rw [← harg z hz, ← h1]] at h2
    exact lt_irrefl _ h2
  have hφc : ∀ ε, ContinuousOn (φ ε) W := fun ε =>
    H'.continuous.comp_continuousOn ((((continuous_zpow ε).comp_continuousOn
      (Jordan.continuousOn_dir.mono hW0))).prodMk (by fun_prop))
  have hφi : ∀ ε, (ε = 1 ∨ ε = -1) → InjOn (φ ε) W := fun ε hε z hz z' hz' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (H'.injective h)
    have h3 : ‖z‖ = ‖z'‖ := by
      have := congrArg (fun y : Circle => Complex.arg y) h2
      simp only [harg z hz, harg z' hz', mul_eq_mul_left_iff, hκ.ne', or_false] at this
      linarith
    have h4 : Jordan.dir z = Jordan.dir z' := by
      rcases hε with rfl | rfl <;> simpa using h1
    rw [← Jordan.norm_mul_dir (hW0 z hz), ← Jordan.norm_mul_dir (hW0 z' hz'), h3, h4]
  classical
  let ψ : ℤ → ℂ → S := fun ε z =>
    if h : φ ε z ≠ p then (e.symm ⟨φ ε z, h⟩ : S) else (e.symm (α 1) : S)
  have hψ : ∀ ε, ∀ z ∈ W, ∀ h, ψ ε z = (e.symm ⟨φ ε z, h⟩ : S) := fun ε z _ h => dif_pos h
  have hψc : ∀ ε, ContinuousOn (ψ ε) W := fun ε => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (e.symm.continuous.comp
      ((hφc ε).domRestrict.subtype_mk fun z => hφp ε z z.2))).congr fun z => ?_
    exact (hψ ε z z.2 _).symm
  have hψi : ∀ ε, (ε = 1 ∨ ε = -1) → InjOn (ψ ε) W := fun ε hε z hz z' hz' h => by
    rw [hψ ε z hz (hφp ε z hz), hψ ε z' hz' (hφp ε z' hz')] at h
    exact hφi ε hε hz hz' (congrArg Subtype.val (e.symm.injective (Subtype.val_injective h)))
  have hint : ∀ x ∈ U, I.IsInteriorPoint x := fun x hx =>
    (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right (disjoint_left.1 hUb hx)
  have hWc : IsPreconnected W := by
    have e1 : W = (fun q : ℝ × ℝ => (q.1 : ℂ) * Circle.exp q.2) ''
        (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ (univ : Set ℝ)) := by
      ext z
      refine ⟨fun hz => ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, ?_⟩, ?_⟩
      · simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩
        show _ < ‖(r : ℂ) * _‖ ∧ ‖(r : ℂ) * _‖ < _
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
          (by linarith [hr.1])]
        exact hr
    rw [e1]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  -- the run which preserves the orientation
  obtain ⟨ε, hε, hor⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ z ∈ W, PreservesOrientationAt X.orientation (ψ ε) z := by
    have h2 : (2 : ℂ) ∈ W := by constructor <;> norm_num
    have hconj : ∀ z, conj z ∈ W ↔ z ∈ W := fun z => by simp [W]
    rcases preservesOrientationAt_or_conj X.finrank_eq_two X.orientation hW (hψc 1)
      (hψi 1 (.inl rfl)) h2 with h | h
    · exact ⟨1, .inl rfl, fun z hz => preservesOrientationAt_of_isPreconnected X.finrank_eq_two hW
        (hψc 1) (hψi 1 (.inl rfl)) hWc Subset.rfl h2 h hz⟩
    · refine ⟨-1, .inr rfl, fun z hz => preservesOrientationAt_of_isPreconnected X.finrank_eq_two hW
        (hψc (-1)) (hψi (-1) (.inr rfl)) hWc Subset.rfl h2 ?_ hz⟩
      rw [show conj (2 : ℂ) = 2 from Complex.conj_ofNat 2] at h
      refine h.congr (eventually_of_mem (hW.mem_nhds h2) fun z hz => ?_)
      have hd' : Jordan.dir (conj z) = (Jordan.dir z)⁻¹ := Circle.ext <| by
        rw [Jordan.coe_dir (by simpa using hW0 z hz), Circle.coe_inv_eq_conj,
          Jordan.coe_dir (hW0 z hz), map_div₀, Complex.conj_ofReal, RCLike.norm_conj]
      have e1 : φ 1 (conj z) = φ (-1) z := by simp [φ, hd']
      simp only [comp_apply, ψ, e1]
  obtain ⟨t, ht, hturn, hfix⟩ := Twist.exists_isLeftDehnTwist_turn X 0 one_pos
    (by norm_num : (1 : ℝ) < 3) hW (fun z hz => ⟨by linarith [hz.1, sub_zero z ▸ hz.1],
      by linarith [hz.2, sub_zero z ▸ hz.2]⟩)
    (hψc ε) (hψi ε hε) (fun z hz => hψ ε z hz (hφp ε z hz) ▸ hint _ (e.symm _).2) hor
  have hann : ∀ z, z ∈ Twist.annulus 0 1 3 ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := fun z => by
    simp [Twist.annulus]
  have hannW : ∀ z ∈ Twist.annulus 0 1 3, z ∈ W := fun z hz => by
    obtain ⟨h1, h2⟩ := (hann z).1 hz
    exact ⟨by linarith, by linarith⟩
  refine ⟨t, ?_, fun x hx => hfix x ?_, ε * A.det, ?_, fun β β' hβ => ?_⟩
  · convert ht using 1
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hn : ‖(2 : ℂ) * ((z ^ ε : Circle) : ℂ)‖ = 2 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_ofNat]
      refine ⟨2 * ((z ^ ε : Circle) : ℂ),
        mem_sphere_zero_iff_norm.2 (by rw [hn]; norm_num), ?_⟩
      have hw : (2 : ℂ) * ((z ^ ε : Circle) : ℂ) ∈ W := ⟨by rw [hn]; norm_num, by rw [hn]; norm_num⟩
      rw [hψ ε _ hw (hφp ε _ hw)]
      refine congrArg Subtype.val (congrArg e.symm (Subtype.ext ?_))
      have hdir : Jordan.dir ((2 : ℂ) * ((z ^ ε : Circle) : ℂ)) = z ^ ε := by
        exact_mod_cast Jordan.dir_ofReal_mul two_pos (z ^ ε)
      show H' _ = toTorus α z
      rw [← hH, hdir, ← zpow_mul, hn]
      rcases hε with rfl | rfl <;> simp
    · rintro ⟨z, hz, rfl⟩
      have hn : ‖z‖ = 2 := by
        rw [mem_sphere_zero_iff_norm] at hz
        rw [hz]
        norm_num
      have hw : z ∈ W := ⟨by rw [hn]; norm_num, by rw [hn]; norm_num⟩
      refine ⟨Jordan.dir z ^ ε, ?_⟩
      rw [hψ ε _ hw (hφp ε _ hw)]
      refine congrArg Subtype.val (congrArg e.symm (Subtype.ext ?_))
      show toTorus α _ = H' _
      rw [← hH, hn, sub_self, mul_zero, Circle.exp_zero]
  · rintro ⟨z, hz, rfl⟩
    exact hx (hψ ε z (hannW z hz) (hφp ε z (hannW z hz)) ▸ (e.symm _).2)
  · rcases hε with rfl | rfl <;> rcases hd with hd | hd <;> simp [hd]
  -- in the coordinates of the curve the twist is a shear
  let f : C(Circle × Circle, Circle × Circle) :=
    ⟨fun w => (w.1 * m w.2 ^ ε, w.2), by fun_prop⟩
  have key : ∀ w : {w : Circle × Circle // w ≠ p},
      (t : S ≃ₜ S) (e.symm w : S) = (e.symm w : S) ∧ f (H'.symm w) = H'.symm w ∨
      ∃ w' : {w : Circle × Circle // w ≠ p}, (t : S ≃ₜ S) (e.symm w : S) = (e.symm w' : S) ∧
        f (H'.symm w) = H'.symm w' := by
    intro w
    set x : Circle := (H'.symm w).1
    set y : Circle := (H'.symm w).2
    have hy : Circle.exp (Complex.arg y) = y := Circle.exp_arg y
    by_cases hc : |Complex.arg y| ≤ κ
    · obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      set ρ : ℝ := 2 + Complex.arg y / κ with hρ
      have hρ1 : 1 ≤ ρ := by
        have : -1 ≤ Complex.arg y / κ := by rw [le_div_iff₀ hκ]; linarith
        linarith
      have hρ2 : ρ ≤ 3 := by
        have : Complex.arg y / κ ≤ 1 := by rw [div_le_iff₀ hκ]; linarith
        linarith
      set z : ℂ := (ρ : ℂ) * ((x ^ ε : Circle) : ℂ) with hz
      have hnz : ‖z‖ = ρ := by
        rw [hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hzK : z ∈ Twist.annulus 0 1 3 := (hann z).2 (by rw [hnz]; exact ⟨hρ1, hρ2⟩)
      have hκρ : κ * (ρ - 2) = Complex.arg y := by
        rw [hρ]; field_simp; ring
      have hdz : Jordan.dir z = x ^ ε := Jordan.dir_ofReal_mul (by linarith) _
      have hzw : φ ε z = w := by
        show H' _ = _
        rw [hdz, hnz, hκρ, hy, ← zpow_mul]
        rcases hε with rfl | rfl <;> simp [x, y]
      set z' := Planar.turn 0 (-2 * Real.pi) 1 3 z with hz'
      set θ : ℝ := -2 * Real.pi * Planar.profile 1 3 ρ
      have hz'e : z' = (ρ : ℂ) * ((x ^ ε * Circle.exp θ : Circle) : ℂ) := by
        rw [hz', Planar.turn, sub_zero, zero_add, hnz, hz, Circle.coe_mul, Circle.coe_exp,
          mul_assoc]
      have hnz' : ‖z'‖ = ρ := by
        rw [hz'e, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hz'W : z' ∈ W := ⟨by rw [hnz']; linarith, by rw [hnz']; linarith⟩
      refine .inr ⟨⟨φ ε z', hφp ε z' hz'W⟩, ?_, ?_⟩
      · have h1 : ψ ε z = (e.symm w : S) := by
          rw [hψ ε z (hannW z hzK) (hφp ε z (hannW z hzK))]
          exact congrArg Subtype.val (congrArg e.symm (Subtype.ext hzw))
        rw [← h1, hturn z hzK, hψ ε z' hz'W (hφp ε z' hz'W)]
      · show (x * m y ^ ε, y) = H'.symm (φ ε z')
        simp only [φ, Homeomorph.symm_apply_apply, hnz', hκρ, hy]
        rw [hz'e, Jordan.dir_ofReal_mul (by linarith : 0 < ρ), hm y, mul_zpow, ← zpow_mul]
        rcases hε with rfl | rfl <;> simp [θ, ρ]
    · refine .inl ⟨hfix _ ?_, ?_⟩
      · rintro ⟨z, hz, hzw⟩
        rw [hψ ε z (hannW z hz) (hφp ε z (hannW z hz))] at hzw
        have h1 : φ ε z = w :=
          congrArg Subtype.val (e.symm.injective (Subtype.val_injective hzw))
        refine hc ?_
        obtain ⟨h2, h3⟩ := (hann z).1 hz
        have : y = Circle.exp (κ * (‖z‖ - 2)) := by simp [y, ← h1, φ]
        rw [this, harg z (hannW z hz), abs_mul, abs_of_pos hκ]
        exact mul_le_of_le_one_right hκ.le (abs_le.2 ⟨by linarith, by linarith⟩)
      · show (x * m y ^ ε, y) = (x, y)
        have h1 : m y = 1 := by
          rw [hm]
          rcases le_total 0 (Complex.arg y) with h | h
          · rw [abs_of_nonneg h, not_le] at hc
            have : 1 ≤ Complex.arg y / κ := (one_le_div hκ).2 hc.le
            rw [Planar.profile, max_eq_left ((min_le_right _ _).trans
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))), mul_zero,
              Circle.exp_zero]
          · rw [abs_of_nonpos h, not_le] at hc
            have : Complex.arg y / κ ≤ -1 := by rw [div_le_iff₀ hκ]; linarith
            rw [Planar.profile, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith),
              max_eq_right zero_le_one, mul_one, neg_mul, Circle.exp_neg, Circle.exp_two_pi,
              inv_one]
        rw [h1, one_zpow, mul_one]
  have hβ' : ∀ z, (β' z : Circle × Circle) = H' (f (H'.symm (β z))) := fun z => by
    rcases key (β z) with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
    · rw [h2, H'.apply_symm_apply]
      exact congrArg Subtype.val (e.symm.injective (Subtype.val_injective ((hβ z).symm.trans h1)))
    · rw [h2, H'.apply_symm_apply]
      exact congrArg Subtype.val (e.symm.injective (Subtype.val_injective ((hβ z).symm.trans h1)))
  let γ : C(Circle, Circle × Circle) :=
    (H'.symm : C(Circle × Circle, Circle × Circle)).comp (toTorus β)
  have hβγ : (H' : C(Circle × Circle, Circle × Circle)).comp γ = toTorus β :=
    ContinuousMap.ext fun z => H'.apply_symm_apply _
  have hβ'γ : (H' : C(Circle × Circle, Circle × Circle)).comp (f.comp γ) = toTorus β' :=
    ContinuousMap.ext fun z => (hβ' z).symm
  let mε : C(Circle, Circle) :=
    (⟨fun z => z ^ ε, continuous_zpow ε⟩ : C(Circle, Circle)).comp m
  have hshear := TorusCurves.loopClass_shear (f := f) (m := mε) (fun w => rfl) γ
  have hmε : Circle.degree mε = ε := by rw [Circle.degree_comp, Circle.degree_zpow, hdeg, mul_one]
  have hw := TorusCurves.wedge_mulVec A (loopClass γ)
  rw [← hA, hβγ] at hw
  rw [← hβ'γ, hA, hshear, hmε, hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hβγ, hA] at hw ⊢
  have hdd : A.det * A.det = 1 := by rcases hd with hd | hd <;> simp [hd]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hw ⊢
  · linear_combination (-(ε * A 0 0 * A.det)) * hw - ε * A 0 0 * loopClass γ 1 * hdd
  · linear_combination (-(ε * A 1 0 * A.det)) * hw - ε * A 1 0 * loopClass γ 1 * hdd

omit [T2Space S] in
/-- An essential curve of a torus less a point is not null-homotopic on the torus. -/
private theorem not_nullhomotopic_of_isEssentialCurve
    {α : C(Circle, {w : Circle × Circle // w ≠ p})} (hα : Injective α) {C : Set ↥U}
    (hC : e '' C = range α) (h : IsEssentialCurve C) : ¬ (toTorus α).Nullhomotopic := by
  intro hnull
  have hi := injective_toTorus hα
  obtain ⟨f, hf, hfC⟩ := IsContractibleCurve.boundsDisk_torus
    (C := range (toTorus α)) ⟨toTorus α, ((toTorus α).continuous.isClosedEmbedding hi).isEmbedding,
      rfl, hnull⟩
  have hCα : (fun x => (e x : Circle × Circle)) '' C = range (toTorus α) := by
    rw [← image_image Subtype.val, hC, ← range_comp]
    rfl
  by_cases hp : p ∈ range f
  · refine h.2.2 (IsPeripheralLoopAround.isPeripheralLoop (v := p)
      (IsEmbedding.subtypeVal.comp e.isEmbedding) ?_)
    have hr : (range fun x => (e x : Circle × Circle))ᶜ = {p} := by
      ext w
      refine ⟨fun hw => by_contra fun hn => hw ⟨e.symm ⟨w, hn⟩, by simp⟩, ?_⟩
      rintro rfl ⟨x, hx⟩
      exact (e x).2 hx
    obtain ⟨z, rfl⟩ := hp
    show IsPeripheralLoopAround (range fun x => (e x : Circle × Circle))ᶜ (f z) _
    rw [hr, show (Subtype.val ∘ e) '' C = range (toTorus α) from hCα]
    refine ⟨rfl, f, hf, hfC, ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => ?_, rfl⟩,
      fun _ hw => hw.2⟩
    obtain ⟨u, hu⟩ : f z ∈ range (toTorus α) := hfC ▸ ⟨z, h1, rfl⟩
    exact (α u).2 hu
  · have hne : ∀ z, f z ≠ p := fun z hz => hp ⟨z, hz⟩
    refine h.2.1 ⟨fun z => e.symm ⟨f z, hne z⟩,
      e.symm.isEmbedding.comp (hf.codRestrict _ hne), ?_⟩
    refine (e.injective.image_injective).eq_iff.1 ?_
    refine Subtype.val_injective.image_injective ?_
    rw [← image_comp, ← image_comp, hC, ← range_comp]
    show (fun z => ((e (e.symm ⟨f z, hne z⟩)) : Circle × Circle)) '' _ = _
    simp only [Homeomorph.apply_symm_apply]
    exact hfC

/-- An isotopy of the torus fixing a neighbourhood of the added point is an isotopy of the
surface supported in the piece. -/
private theorem exists_isotopy_extend (hU : IsOpen U) (hUb : Disjoint U (I.boundary S))
    {G : unitInterval → Circle × Circle ≃ₜ Circle × Circle}
    (hG : Continuous fun w : unitInterval × (Circle × Circle) => G w.1 w.2)
    (hG0 : G 0 = Homeomorph.refl _)
    {N : Set (Circle × Circle)} (hN : N ∈ 𝓝 p) (hfix : ∀ t, ∀ z ∈ N, G t z = z) :
    ∃ k : homeoGroup X.orientation (∅ : Set S), IsIsotopy k ∧ (∀ x ∉ U, (k : S ≃ₜ S) x = x) ∧
      ∀ w : {w : Circle × Circle // w ≠ p}, ∀ h : G 1 w ≠ p,
        (k : S ≃ₜ S) (e.symm w : S) = (e.symm ⟨G 1 w, h⟩ : S) := by
  have : CompactSpace S := X.compactSpace
  have hne : ∀ t (w : {w : Circle × Circle // w ≠ p}), G t w ≠ p := fun t w h =>
    w.2 ((G t).injective (h.trans (hfix t p (mem_of_mem_nhds hN)).symm))
  let j : {w : Circle × Circle // w ≠ p} → S := fun w => (e.symm w : S)
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.1 hN
  set K : Set {w : Circle × Circle // w ≠ p} := Subtype.val ⁻¹' Oᶜ
  have hK : IsCompact K := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype,
      inter_eq_left.2 (show Oᶜ ⊆ {x | x ≠ p} from fun w hw h => absurd (h ▸ hpO : w ∈ O) hw)]
    exact hO.isClosed_compl.isCompact
  have hne' : ∀ t (w : {w : Circle × Circle // w ≠ p}), (G t).symm w ≠ p := fun t w h =>
    w.2 ((((G t).symm_apply_eq).1 h).trans (hfix t p (mem_of_mem_nhds hN)))
  let g : unitInterval → {w : Circle × Circle // w ≠ p} → {w : Circle × Circle // w ≠ p} :=
    fun t w =>
    ⟨G t w, hne t w⟩
  have hgS : ∀ t, ∀ w ∉ K, g t w = w := fun t w hw =>
    Subtype.ext (hfix t _ (hON (not_not.1 hw)))
  have hgc : Continuous fun q : unitInterval × {w : Circle × Circle // w ≠ p} => g q.1 q.2 :=
    (hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hbij : ∀ t, Bijective (extendThrough j (g t)) := fun t => by
    refine bijective_iff_has_inverse.2 ⟨extendThrough j fun w => ⟨(G t).symm w, hne' t w⟩,
      fun x => ?_, fun x => ?_⟩ <;>
    · by_cases hx : x ∈ range j
      · obtain ⟨w, rfl⟩ := hx
        simp [extendThrough_apply hj.injective, g]
      · simp [extendThrough_of_notMem _ hx]
  let J : unitInterval → S ≃ₜ S := fun t => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hbij t))
    ((continuous_extendThrough hj hgc hK hgS).comp (Continuous.prodMk_right t))
  have hJ : Continuous fun q : unitInterval × S => J q.1 q.2 :=
    continuous_extendThrough hj hgc hK hgS
  have hJ0 : J 0 = 1 := Homeomorph.ext fun x => by
    show extendThrough j (g 0) x = x
    by_cases hx : x ∈ range j
    · obtain ⟨w, rfl⟩ := hx
      simp [extendThrough_apply hj.injective, g, hG0]
    · exact extendThrough_of_notMem _ hx
  have hout : ∀ t, ∀ x ∉ U, J t x = x := fun t x hx =>
    extendThrough_of_notMem _ fun ⟨w, hw⟩ => hx (hw ▸ (e.symm w).2)
  have hJb : ∀ t, ∀ x ∈ I.boundary S, J t x = x := fun t x hx =>
    hout t x fun h => disjoint_left.1 hUb h hx
  refine ⟨⟨J 1, Surface.mem_homeoGroup_of_isotopy hJ hJ0 hJb 1⟩, ?_, hout 1,
    fun w h => extendThrough_apply hj.injective _ w⟩
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => J (unitInterval.symm q.1) q.2,
      hJ.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => ?_, fun x => ?_,
      fun t => ⟨J (unitInterval.symm t), hJb (unitInterval.symm t), fun x => rfl⟩⟩
  · show J (unitInterval.symm 0) x = J 1 x
    rw [unitInterval.symm_zero]
  · show J (unitInterval.symm 1) x = x
    rw [unitInterval.symm_one, hJ0]
    rfl

omit [T2Space S] in
/-- A simple closed curve of the piece is a simple loop of the torus less a point. -/
private theorem exists_loop {c : Set S} (hc : IsSimpleClosedCurve c) (hcU : c ⊆ U) :
    ∃ α : C(Circle, {w : Circle × Circle // w ≠ p}), Injective α ∧
      (range fun z => (e.symm (α z) : S)) = c ∧
      e '' (Subtype.val ⁻¹' c) = range α := by
  obtain ⟨η, hη, rfl⟩ := hc
  refine ⟨⟨fun z => e ⟨η z, hcU ⟨z, rfl⟩⟩, by fun_prop⟩,
    fun z z' h => hη.injective (congrArg Subtype.val (e.injective h)), by simp, ?_⟩
  ext w
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨η z, hcU ⟨z, rfl⟩⟩, ⟨z, rfl⟩, rfl⟩

/-- **The orbit of a curve in a torus piece.**  Let `c` and `b` be curves crossing once in an
open set `U` of interior points of type `(1, 0, 1)`.  There are twists about them supported in
`U` such that every essential curve of `U` is the image of `c` by a product of these twists
followed by an isotopy supported in `U`. -/
theorem exists_twists_orbit_oneHoled {U c b : Set S} (hU : IsOpen U)
    (hUb : Disjoint U (I.boundary S)) (hT : IsOfType ↥U 1 0 1) (hc : IsSimpleClosedCurve c)
    (hb : IsSimpleClosedCurve b) (hcU : c ⊆ U) (hbU : b ⊆ U) (hcb : CrossOnce c b) :
    ∃ tc tb : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation c (HomeoMod.mk tc) ∧
      IsLeftDehnTwist X.orientation b (HomeoMod.mk tb) ∧
      (∀ x ∉ U, (tc : S ≃ₜ S) x = x) ∧ (∀ x ∉ U, (tb : S ≃ₜ S) x = x) ∧
      ∀ d ⊆ U, IsEssentialCurve (Subtype.val ⁻¹' d : Set ↥U) →
        ∃ k w : homeoGroup X.orientation (∅ : Set S),
          w ∈ Subgroup.closure {tc, tb} ∧ IsIsotopy k ∧ (∀ x ∉ U, (k : S ≃ₜ S) x = x) ∧
            ((k * w : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' c = d := by
  obtain ⟨p, ⟨e⟩⟩ := exists_torus_coordinates hT
  obtain ⟨α, hα, hαc, hαe⟩ := exists_loop e hc hcU
  obtain ⟨β, hβ, hβb, hβe⟩ := exists_loop e hb hbU
  have hcb' : CrossOnce (range (toTorus α)) (range (toTorus β)) := by
    have hemb : IsOpenEmbedding fun x : ↥U => (e x : Circle × Circle) :=
      (isOpen_ne.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding
    have h0 : CrossOnce (Subtype.val ⁻¹' c : Set ↥U) (Subtype.val ⁻¹' b) :=
      CrossOnce.of_image hU.isOpenEmbedding_subtypeVal (by
        rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, Subtype.range_coe,
          inter_eq_left.2 hcU, inter_eq_left.2 hbU]
        exact hcb)
    have h1 := h0.image hemb
    have hA : ∀ (s : Set ↥U) (γ : C(Circle, {w : Circle × Circle // w ≠ p})),
        e '' s = range γ → (fun x => (e x : Circle × Circle)) '' s = range (toTorus γ) :=
      fun s γ hs => by rw [← image_image Subtype.val e, hs, ← range_comp]; rfl
    rwa [hA _ _ hαe, hA _ _ hβe] at h1
  have hαn :=
    Torus.not_nullhomotopic_of_crossOnce (injective_toTorus hα) (injective_toTorus hβ) hcb'
  have hwedge := TorusCurves.wedge_eq_one_or_neg_one_of_crossOnce (injective_toTorus hα)
    (injective_toTorus hβ) hcb'
  have hβn : ¬ (toTorus β).Nullhomotopic := fun h => by
    rw [← Torus.loopClass_eq_zero_iff] at h
    simp [h] at hwedge
  obtain ⟨tc, htc, hfc, kc, hkc, hactc⟩ := exists_twist X e hUb hα hαn
  obtain ⟨tb, htb, hfb, kb, hkb, hactb⟩ := exists_twist X e hUb hβ hβn
  rw [hαc] at htc
  rw [hβb] at htb
  refine ⟨tc, tb, htc, htb, hfc, hfb, fun d hdU hd => ?_⟩
  have hds : IsSimpleClosedCurve d := by
    have := hd.1.image hU.isOpenEmbedding_subtypeVal.isEmbedding
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hdU] at this
  obtain ⟨δ, hδ, hδd, hδe⟩ := exists_loop e hds hdU
  have hδn := not_nullhomotopic_of_isEssentialCurve e hδ hδe hd
  -- the classes reached from `c`
  let P : (Fin 2 → ℤ) → Prop := fun x => ∃ w ∈ Subgroup.closure {tc, tb},
    ∃ γ : C(Circle, {w : Circle × Circle // w ≠ p}), Injective γ ∧
      (range fun z => (e.symm (γ z) : S)) = (w : S ≃ₜ S) '' c ∧
      (loopClass (toTorus γ) = x ∨ loopClass (toTorus γ) = -x)
  have hstep : ∀ (t : homeoGroup X.orientation (∅ : Set S)) (k : ℤ) (u : Fin 2 → ℤ),
      t ∈ Subgroup.closure {tc, tb} → (∀ x ∉ U, (t : S ≃ₜ S) x = x) → (k = 1 ∨ k = -1) →
      (∀ γ γ' : C(Circle, {w : Circle × Circle // w ≠ p}),
        (∀ z, (t : S ≃ₜ S) (e.symm (γ z) : S) = (e.symm (γ' z) : S)) →
        loopClass (toTorus γ') = loopClass (toTorus γ) +
          (k * (u 0 * loopClass (toTorus γ) 1 - u 1 * loopClass (toTorus γ) 0)) • u) →
      ∀ x, P x →
        P (x + (u 0 * x 1 - u 1 * x 0) • u) ∧ P (x - (u 0 * x 1 - u 1 * x 0) • u) := by
    intro t k u ht hfix hk hact x ⟨w, hw, γ, hγ, hγr, hγx⟩
    obtain ⟨g, hg⟩ := exists_restrict e (t : S ≃ₜ S) hfix
    let γ₁ : C(Circle, {w : Circle × Circle // w ≠ p}) := (g : C(_, _)).comp γ
    let γ₂ : C(Circle, {w : Circle × Circle // w ≠ p}) := (g.symm : C(_, _)).comp γ
    have h₂ : ∀ z, (t : S ≃ₜ S) (e.symm (γ₂ z) : S) = (e.symm (γ z) : S) := fun z => by
      rw [hg]
      simp [γ₂]
    have c1 := hact γ γ₁ fun z => hg _
    have c2 := hact γ₂ γ h₂
    have hw1 : t * w ∈ Subgroup.closure {tc, tb} := mul_mem ht hw
    have hw2 : t⁻¹ * w ∈ Subgroup.closure {tc, tb} := mul_mem (inv_mem ht) hw
    have r1 : (range fun z => (e.symm (γ₁ z) : S)) =
        ((t * w : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' c := by
      show _ = (fun x => (t : S ≃ₜ S) ((w : S ≃ₜ S) x)) '' c
      rw [← image_image, ← hγr, ← range_comp]
      exact congrArg range (funext fun z => (hg (γ z)).symm)
    have r2 : (range fun z => (e.symm (γ₂ z) : S)) =
        ((t⁻¹ * w : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' c := by
      show _ = (fun x => (t : S ≃ₜ S).symm ((w : S ≃ₜ S) x)) '' c
      rw [← image_image, ← hγr, ← range_comp]
      exact congrArg range (funext fun z => ((Homeomorph.symm_apply_eq _).2 (h₂ z).symm).symm)
    set v := u 0 * x 1 - u 1 * x 0 with hv
    have e1 : loopClass (toTorus γ₁) = x + (k * v) • u ∨
        loopClass (toTorus γ₁) = -(x + (k * v) • u) := by
      rcases hγx with h | h <;> rw [h] at c1
      · exact .inl (by rw [c1, hv])
      · refine .inr ?_
        rw [c1]
        ext i
        simp only [hv, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have e2 : loopClass (toTorus γ₂) = x - (k * v) • u ∨
        loopClass (toTorus γ₂) = -(x - (k * v) • u) := by
      have hi : ∀ i, loopClass (toTorus γ) i = loopClass (toTorus γ₂) i +
          k * (u 0 * loopClass (toTorus γ₂) 1 - u 1 * loopClass (toTorus γ₂) 0) * u i := fun i => by
        rw [c2]
        simp
      rcases hγx with h | h <;> [left; right] <;>
      · ext i
        have h0 := hi 0
        have h1 := hi 1
        have hii := hi i
        simp only [h, hv, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 hii ⊢
        linear_combination -hii + (k * u i * u 0) * h1 - (k * u i * u 1) * h0
    have P1 : P (x + (k * v) • u) := ⟨_, hw1, γ₁, g.injective.comp hγ, r1, e1⟩
    have P2 : P (x - (k * v) • u) := ⟨_, hw2, γ₂, g.symm.injective.comp hγ, r2, e2⟩
    rcases hk with rfl | rfl
    · rw [one_mul] at P1 P2
      exact ⟨P1, P2⟩
    · rw [neg_one_mul, neg_smul, sub_neg_eq_add] at P2
      rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at P1
      exact ⟨P2, P1⟩
  have hPδ : P (loopClass (toTorus δ)) := by
    refine TorusCurves.induction_of_shears hwedge ?_ ?_
      (hstep tc kc _ (Subgroup.subset_closure (by simp)) hfc hkc hactc)
      (hstep tb kb _ (Subgroup.subset_closure (by simp)) hfb hkb hactb)
      (Surface.SimpleLoop.isCoprime_loopClass_of_injective _ (injective_toTorus hδ)
        fun h => hδn (Torus.loopClass_eq_zero_iff.1 h))
    · exact ⟨1, one_mem _, α, hα, hαc.trans (image_id c).symm, .inl rfl⟩
    · exact ⟨1, one_mem _, α, hα, hαc.trans (image_id c).symm, .inr (neg_neg _).symm⟩
  obtain ⟨w, hw, γ, hγ, hγr, hγc⟩ := hPδ
  have hγn : ¬ (toTorus γ).Nullhomotopic := fun h => by
    rw [← Torus.loopClass_eq_zero_iff] at h
    refine hδn (Torus.loopClass_eq_zero_iff.1 ?_)
    rcases hγc with h' | h' <;> simpa [h, eq_comm] using h'
  obtain ⟨G, hG, hG0, ⟨N, hN, hfix⟩, hG1⟩ := exists_family_image_eq_of_loopClass (p := p)
    (injective_toTorus hγ) (injective_toTorus hδ) (fun ⟨z, hz⟩ => (γ z).2 hz)
    (fun ⟨z, hz⟩ => (δ z).2 hz) hγn
    (hγc.imp Eq.symm fun h => by rw [h, neg_neg])
  obtain ⟨k, hk, hkU, hkG⟩ := exists_isotopy_extend X e hU hUb hG hG0 hN hfix
  refine ⟨k, w, hw, hk, hkU, ?_⟩
  show (fun x => (k : S ≃ₜ S) ((w : S ≃ₜ S) x)) '' c = d
  rw [← image_image, ← hγr, ← hδd, ← range_comp]
  have hne : ∀ z, G 1 (γ z : Circle × Circle) ≠ p := fun z h =>
    (γ z).2 ((G 1).injective (h.trans (hfix 1 p (mem_of_mem_nhds hN)).symm))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨u, hu⟩ : G 1 (γ z : Circle × Circle) ∈ range (toTorus δ) :=
      hG1 ▸ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨u, ?_⟩
    show _ = (k : S ≃ₜ S) (e.symm (γ z) : S)
    rw [hkG _ (hne z)]
    exact congrArg Subtype.val (congrArg e.symm (Subtype.ext hu))
  · rintro _ ⟨u, rfl⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ : toTorus δ u ∈ G 1 '' range (toTorus γ) := hG1 ▸ ⟨u, rfl⟩
    refine ⟨z, ?_⟩
    show (k : S ≃ₜ S) (e.symm (γ z) : S) = _
    rw [hkG _ (hne z)]
    exact congrArg Subtype.val (congrArg e.symm (Subtype.ext hz))

end BordismPresentation.Markings

end
