import Canon.Bridge.Proofs.SpinModular.Pair.Motion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KinkBundle

/-!
# Loops on the unit cylinder beside a coloured graph

A graph off the wall of the unit cylinder does not see how a loop of increasing angle on the wall
is moved on it, and a change of the turns of its framing is a full twist of a bundle of one strand.

## Main results

* `Canon.RibbonValue.withLoops_isIsotopic_of_framings`
* `Canon.RibbonValue.withLoops_isIsotopic_cylinder`
* `Canon.RibbonValue.exists_kink_bundle`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Real Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel CylinderProfile
open Skein.Encircled (side side_mul_self)
open Skein.RibbonExamples (Space framedPoint)

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A deformation of the framings of loops off a graph is an isotopy of the graph with the loops. -/
theorem withLoops_isIsotopic_of_framings (G : ClosedGraph C) (L : SpatialFramedLink)
    (w : Fin L.numComponents → ℝ → E3) (hw : ∀ i, IsFraming (L.curve i) (w i))
    (H : ∀ i, AreFramingsHomotopic (L.curve i) (L.framing i) (w i))
    (c : Fin L.numComponents → C)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (⟨L.toLink, w, hw⟩ : SpatialFramedLink).toFramedLink.image G.1.image) :
    (withLoops G L.toFramedLink c hd).IsIsotopic
      (withLoops G (⟨L.toLink, w, hw⟩ : SpatialFramedLink).toFramedLink c hd') := by
  choose F hF hFr h0 h1 using H
  let β : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) E3 :=
    fun i p => framedPoint (L.curve i p.2) (F i p.1 p.2)
  refine withLoops_isIsotopic_of_family G (L := L.toFramedLink)
    (L' := (⟨L.toLink, w, hw⟩ : SpatialFramedLink).toFramedLink) β (Equiv.refl _) (fun i => ?_)
    (fun s => (⟨L.toLink, fun i => F i s, fun i => hFr i s⟩ :
      SpatialFramedLink).toFramedLink.isFramedLinkBand) (fun i t => ?_) (fun i t => ?_)
    (fun s i t hm => ?_) c hd hd'
  · have h := ((L.smooth i).comp contDiff_snd).contMDiff.prodMk (hF i).contMDiff
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp h
  · exact congrArg (fun v => framedPoint (L.curve i t) (v t)) (h0 i)
  · exact congrArg (fun v => framedPoint (L.curve i t) (v t)) (h1 i)
  · exact disjoint_left.1 hd ⟨L.toFramedLink.band i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩ hm

/-- A loop on the wall misses a graph that avoids it. -/
lemma disjoint_of_wall (o : Bool) (P : CylinderProfile) (hP : ∀ t, |P.height t| ≤ 1)
    {G : ClosedGraph C} (hG : Disjoint G.1.image twistWall) :
    Disjoint (P.toLink o).toFramedLink.image G.1.image := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hm
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
  refine disjoint_left.1 hG hm ⟨?_, ?_⟩
  · show (P.curve o t) 0 ^ 2 + (P.curve o t) 1 ^ 2 = 1
    simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination sin (P.angle t) ^ 2 * side_mul_self o + cos_sq_add_sin_sq (P.angle t)
  · show |(P.curve o t) 2| ≤ 1
    simpa [curve, point] using hP t

/-- **Loops on the wall.** A loop of increasing angle moves to every loop of the same degree, off
a graph that avoids the wall. -/
theorem withLoops_isIsotopic_cylinder (o : Bool) (G : ClosedGraph C)
    (hG : Disjoint G.1.image twistWall) (P Q : CylinderProfile) (hP : ∀ t, 0 < deriv P.angle t)
    (hdeg : P.degree = Q.degree) (hPh : ∀ t, |P.height t| ≤ 1) (hQh : ∀ t, |Q.height t| ≤ 1)
    (U : C) (hd : Disjoint (P.toLink o).toFramedLink.image G.1.image)
    (hd' : Disjoint (Q.toLink o).toFramedLink.image G.1.image) :
    (withLoops G (P.toLink o).toFramedLink (fun _ => U) hd).IsIsotopic
      (withLoops G (Q.toLink o).toFramedLink (fun _ => U) hd') := by
  set R := interp P Q hP hdeg
  refine withLoops_isIsotopic_of_family G (L := (P.toLink o).toFramedLink)
    (L' := (Q.toLink o).toFramedLink)
    (fun _ p => framedPoint ((R p.1).curve o p.2) ((R p.1).field o p.2)) (Equiv.refl (Fin 1))
    (fun _ => ?_) (fun s => ((R s).toLink o).toFramedLink.isFramedLinkBand) (fun i t => ?_)
    (fun i t => ?_) (fun s i t => ?_) _ hd hd'
  · have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hlin : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - smoothTransition p.1) * f p.2 + smoothTransition p.1 * g p.2 := fun f g hf hg =>
      ((contDiff_const.sub hw).mul (hf.comp contDiff_snd)).add (hw.mul (hg.comp contDiff_snd))
    have hd1 : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ p : ℝ × ℝ,
        deriv (fun t => (1 - smoothTransition p.1) * f t + smoothTransition p.1 * g t) p.2 =
          (1 - smoothTransition p.1) * deriv f p.2 + smoothTransition p.1 * deriv g p.2 :=
      fun f g hf hg p => by
        rw [deriv_fun_add ((hf.differentiable (by simp) _).const_mul _)
          ((hg.differentiable (by simp) _).const_mul _),
          deriv_const_mul _ (hf.differentiable (by simp) _),
          deriv_const_mul _ (hg.differentiable (by simp) _)]
    have ha := hlin _ _ P.smooth_angle Q.smooth_angle
    have hz := hlin _ _ P.smooth_height Q.smooth_height
    have ht := hlin _ _ P.smooth_turn Q.smooth_turn
    have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (R p.1).angle p.2 := by
      simpa only [R, interp, hd1 _ _ P.smooth_angle Q.smooth_angle] using
        hlin _ _ (contDiff_infty_iff_deriv.mp P.smooth_angle).2
          (contDiff_infty_iff_deriv.mp Q.smooth_angle).2
    have hz' : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (R p.1).height p.2 := by
      simpa only [R, interp, hd1 _ _ P.smooth_height Q.smooth_height] using
        hlin _ _ (contDiff_infty_iff_deriv.mp P.smooth_height).2
          (contDiff_infty_iff_deriv.mp Q.smooth_height).2
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((R p.1).speed p.2)⁻¹ :=
      (((ha'.pow 2).add (hz'.pow 2)).sqrt fun p =>
        (Real.sqrt_pos.1 ((R p.1).speed_pos p.2)).ne').inv fun p => ((R p.1).speed_pos p.2).ne'
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).angle p.2 := ha
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).height p.2 := hz
    have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).turn p.2 := ht
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).curve o p.2 :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [curve, point] <;> fun_prop
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).field o p.2 :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [field, normal, radial] <;> fun_prop
    have h := hc.contMDiff.prodMk hf.contMDiff
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp h
  · have e1 : (R 0).angle = P.angle := funext fun t => by simp [R, interp]
    have e2 : (R 0).height = P.height := funext fun t => by simp [R, interp]
    have e3 : (R 0).turn = P.turn := funext fun t => by simp [R, interp]
    show framedPoint _ _ = framedPoint (P.curve o t) (P.field o t)
    simp only [field_congr o e1 e2 e3, curve, e1, e2]
  · have e1 : (R 1).angle = Q.angle := funext fun t => by simp [R, interp]
    have e2 : (R 1).height = Q.height := funext fun t => by simp [R, interp]
    have e3 : (R 1).turn = Q.turn := funext fun t => by simp [R, interp]
    show framedPoint _ _ = framedPoint (Q.curve o t) (Q.field o t)
    simp only [field_congr o e1 e2 e3, curve, e1, e2]
  · refine fun hm => disjoint_left.1 hG hm ⟨?_, ?_⟩
    · show ((R s).curve o t) 0 ^ 2 + ((R s).curve o t) 1 ^ 2 = 1
      simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin ((R s).angle t) ^ 2 * side_mul_self o +
        cos_sq_add_sin_sq ((R s).angle t)
    · show |((R s).curve o t) 2| ≤ 1
      have h0 := smoothTransition.nonneg s
      have h1 := sub_nonneg.2 (smoothTransition.le_one s)
      simp [curve, point, R, interp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
      nlinarith [hPh t, hQh t]

/-- The graph in stretched space. -/
def stretched (G : ClosedGraph C) (ε : ℝ) (hε : 0 < ε) : ClosedGraph C :=
  G.map (contDiff_kinkStretch ε).contMDiff (kinkStretch_injective hε.ne')
    (injective_mfderiv_kinkStretch hε.ne')

lemma disjoint_stretch (G : ClosedGraph C) (ε : ℝ) (hε : 0 < ε) (K : SpatialFramedLink)
    (hd : Disjoint K.toFramedLink.image G.1.image) :
    Disjoint (K.stretch ε hε).toFramedLink.image (stretched G ε hε).1.image := by
  rw [K.image_stretch, show (stretched G ε hε).1.image = kinkStretch ε '' G.1.image from
    G.1.image_map (contDiff_kinkStretch ε).contMDiff (kinkStretch_injective hε.ne')
      (injective_mfderiv_kinkStretch hε.ne')]
  exact (disjoint_image_iff (kinkStretch_injective hε.ne')).2 hd

/-- Stretching a graph and loops gives an isotopic graph with loops. -/
theorem withLoops_isIsotopic_stretched (G : ClosedGraph C) (ε : ℝ) (hε : 0 < ε)
    (K : SpatialFramedLink) (c : Fin K.numComponents → C)
    (hd : Disjoint K.toFramedLink.image G.1.image) :
    (withLoops G K.toFramedLink c hd).IsIsotopic
      (withLoops (stretched G ε hε) (K.stretch ε hε).toFramedLink c
        (disjoint_stretch G ε hε K hd)) := by
  refine withLoops_isIsotopic_of_motion K (K.stretch ε hε) (Equiv.refl _) (kinkIsotopy ε hε)
    (fun i => ⟨.id, fun t => congrFun (kinkIsotopy_one ε hε) _, ?_⟩) ?_ c hd _
  · rw [kinkIsotopy_one]
    refine ⟨fun u t => (1 - smoothTransition u + smoothTransition u * ε) •
      kinkLinear ε (K.framing i t), ?_, fun u => ?_, ?_, ?_⟩
    · exact ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).smul
        (((kinkLinear ε).contDiff.comp (K.isFraming i).smooth).comp contDiff_snd)
    · have hpos : 0 < 1 - smoothTransition u + smoothTransition u * ε := by
        rcases (smoothTransition.le_one u).lt_or_eq with h | h
        · exact add_pos_of_pos_of_nonneg (sub_pos.2 h)
            (mul_nonneg (smoothTransition.nonneg u) hε.le)
        · rw [h]; simpa using hε
      refine ⟨((kinkLinear ε).contDiff.comp (K.isFraming i).smooth).const_smul _,
        fun t => ?_, fun t a h => ?_⟩
      · show _ • kinkLinear ε (K.framing i (t + 1)) = _
        rw [(K.isFraming i).periodic t]
      · refine (K.isFraming i).ne_smul_deriv t
          ((1 - smoothTransition u + smoothTransition u * ε)⁻¹ * a)
          (kinkLinear_injective hε.ne' ?_)
        replace h : _ • kinkLinear ε (K.framing i t) = a • deriv ((K.stretch ε hε).curve i) t := h
        rw [K.deriv_curve_stretch] at h
        rw [map_smul, mul_smul, ← h, inv_smul_smul₀ hpos.ne']
    · funext t
      simp [(hasFDerivAt_kinkStretch ε _).fderiv]
    · funext t
      simp [SpatialFramedLink.stretch]
      rfl
  · rw [kinkIsotopy_one]
    exact .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- A stretched thin cylinder round the vertical piece misses a graph off the wall and the rest of
the loop. -/
lemma exists_clear_stretch (o : Bool) (G : ClosedGraph C)
    (hG : Disjoint G.1.image twistWall) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x, kinkStretch ε x ∈ bundleCylinder 2 → x ∉ G.1.image) ∧
      ∀ t, kinkStretch ε ((kink 0).curve o t) ∈ bundleCylinder 2 → ∃ n : ℤ, |t - n| < 1 / 6 := by
  set S : Set Space := (fun z : ℝ => !₂[1, 0, z]) '' Icc (-(2 / 3)) (2 / 3)
  set Z : Set Space := G.1.image ∪ (kink 0).curve o '' Icc (1 / 6) (5 / 6)
  have hS : IsCompact S := isCompact_Icc.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
  have hZ : IsClosed Z := G.1.isCompact_image.isClosed.union
    (isCompact_Icc.image ((kink 0).contDiff_curve o).continuous).isClosed
  have hSZ : S ⊆ Zᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hx | ⟨t, ht, e⟩)
    · exact disjoint_left.1 hG hx ⟨by simp, abs_le.2
        ⟨by simp; linarith [hz.1], by simp; linarith [hz.2]⟩⟩
    · have e0 := congrArg (fun x : Space => x 0) e
      have e2 := congrArg (fun x : Space => x 2) e
      simp [curve, point] at e0 e2
      obtain ⟨n, hn⟩ := kink_piece_of_mem 0 (by rw [e2]; exact abs_le.2 hz) e0
      obtain ⟨h1, h2⟩ := abs_lt.1 hn
      have a : (0 : ℤ) < n := Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < n by push_cast; linarith [ht.1])
      have b : n < 1 := Int.cast_lt.1 (show (n : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [ht.2])
      omega
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hZ.isOpen_compl hSZ
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have key : ∀ x, kinkStretch (δ / 2) x ∈ bundleCylinder 2 → x ∉ Z := fun x hx => by
    obtain ⟨h0, h2⟩ := hx
    simp [kinkStretch, kinkLinear_apply, kinkCentre] at h0 h2
    have hz : |x 2| ≤ 2 / 3 := by
      linarith
    refine fun hxZ => hsub (Metric.mem_cthickening_of_dist_le x _ δ S
      ⟨x 2, abs_le.1 hz, rfl⟩ ?_) hxZ
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
    simp [Real.dist_eq]
    have e : (2 / δ * (x 0 - 1)) ^ 2 + (2 / δ * x 1) ^ 2 =
        (2 / δ) ^ 2 * ((x 0 - 1) ^ 2 + x 1 ^ 2) := by ring
    rw [e] at h0
    field_simp at h0
    nlinarith
  refine ⟨fun x hx hm => key x hx (.inl hm), fun t ht => ?_⟩
  by_contra! h
  have hfr : Int.fract t ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    have hf := Int.fract_add_floor t
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    constructor
    · have := h ⌊t⌋
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · have := h (⌊t⌋ + 1)
      push_cast at this
      rw [abs_of_nonpos (by linarith)] at this
      linarith
  refine key _ ht (.inr ⟨Int.fract t, hfr, ?_⟩)
  have e := (show Periodic ((kink 0).curve o) 1 from
    ((kink 0).toLink o).periodic ⟨0, Nat.one_pos⟩).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at e
  exact e

/-- **A change of framing is a twist.** Off the wall, a loop of degree zero with a graph is
isotopic to a bundle of one strand, and the loop of degree `-σ k`, `σ` the sign of its direction,
with the graph to that bundle given `k` full twists. -/
theorem exists_kink_bundle (o : Bool) (G : ClosedGraph C) (hG : Disjoint G.1.image twistWall)
    (U : C) (k : ℤ) (P Q : CylinderProfile)
    (hP : ∀ t, 0 < deriv P.angle t) (hQ : ∀ t, 0 < deriv Q.angle t) (hPd : P.degree = 0)
    (hQd : Q.degree = bif o then -k else k) (hPh : ∀ t, |P.height t| ≤ 1)
    (hQh : ∀ t, |Q.height t| ≤ 1) :
    ∃ T T' : ClosedGraph C, T.1.IsDiscBundle 2 [(U, true)] ∧
      (∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
        ∃ b : ℝ, |b| = 1 ∧ ((T.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1) ∧
      EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T'.1 ∧
      (withLoops G (P.toLink o).toFramedLink (fun _ => U)
        (disjoint_of_wall o P hPh hG)).IsIsotopic T ∧
      (withLoops G (Q.toLink o).toFramedLink (fun _ => U)
        (disjoint_of_wall o Q hQh hG)).IsIsotopic T' := by
  obtain ⟨ε, hε, hclear, hpiece⟩ := exists_clear_stretch o G hG
  set m : ℤ := bif o then -k else k
  have hd := fun j : ℤ => disjoint_of_wall o (kink j) (abs_height_kink j) hG
  set L := fun j : ℤ => ((kink j).toLink o).stretch ε hε
  let T := fun j : ℤ => withLoops (stretched G ε hε) (L j).toFramedLink (fun _ => U)
    (disjoint_stretch G ε hε _ (hd j))
  have hiso : ∀ (j : ℤ) (R : CylinderProfile) (hR : ∀ t, 0 < deriv R.angle t)
      (hRh : ∀ t, |R.height t| ≤ 1), R.degree = j →
      (withLoops G (R.toLink o).toFramedLink (fun _ => U)
        (disjoint_of_wall o R hRh hG)).IsIsotopic (T j) := fun j R hR hRh hRd =>
    Relation.EqvGen.trans _ _ _
      (withLoops_isIsotopic_cylinder o G hG R (kink j) hR hRd hRh (abs_height_kink j) U _ (hd j))
      (withLoops_isIsotopic_stretched G ε hε _ _ _)
  -- where the stretched loop is in the cylinder, and where the stretched graph is
  have hGout : ∀ y ∈ (stretched G ε hε).1.image, y ∉ bundleCylinder 2 := fun y hy hc => by
    rw [show (stretched G ε hε).1.image = kinkStretch ε '' G.1.image from
      G.1.image_map (contDiff_kinkStretch ε).contMDiff (kinkStretch_injective hε.ne')
        (injective_mfderiv_kinkStretch hε.ne')] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hclear x hc hx
  have hloop : ∀ (j : ℤ) {u : ℝ} (n : ℤ), |u - n| ≤ 1 / 6 →
      kinkStretch ε ((kink j).curve o u) = !₂[0, 0, 3 * sin (2 * π * u)] ∧
      deriv (fun t => kinkStretch ε ((kink j).curve o t)) u =
        !₂[0, 0, 3 * deriv (kink j).height u] ∧
      ε • kinkLinear ε ((kink j).field o u) =
        !₂[-cos (j * (2 * π) * smoothTransition ((3 * sin (2 * π * u) + 1) / 2)),
          side o * sin (j * (2 * π) * smoothTransition ((3 * sin (2 * π * u) + 1) / 2)), 0] :=
    fun j u n hn => by
      obtain ⟨hc, hv⟩ := curve_kink_piece j o n hn
      refine ⟨?_, ?_, ?_⟩
      · rw [hc]; ext i; fin_cases i <;> simp [kinkStretch, kinkLinear_apply, kinkCentre]
      · refine (((kink j).toLink o).deriv_curve_stretch ε hε ⟨0, Nat.one_pos⟩ u).trans ?_
        show kinkLinear ε (deriv ((kink j).curve o) u) = _
        rw [hv]; ext i; fin_cases i <;> simp [kinkLinear_apply]
      · rw [field_kink_piece j o n hn]
        ext i; fin_cases i <;> simp [kinkLinear_apply, hε.ne']
  refine ⟨T 0, T m, ⟨one_lt_two, ?_, ?_, ?_⟩, ?_, ?_, hiso 0 P hP hPh hPd, hiso m Q hQ hQh hQd⟩
  · intro c p hp hc
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    rcases c with c | c
    · exact c.elim0
    · refine hGout _ ((stretched G ε hε).1.coupon_mem_image c hp) ?_
      simpa [T, withLoops, EmbeddedRibbonGraph.union] using hc
  · rintro (a | a) u hu hc
    · induction a using Fin.addCases with
      | left a =>
        have hc' : kinkStretch ε ((kink 0).curve o u) ∈ bundleCylinder 2 := by
          rwa [show (T 0).1.curve (.inl (Fin.castAdd _ a)) u = kinkStretch ε ((kink 0).curve o u)
            from congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj)
              (Fin.append_left _ _ a)] at hc
        obtain ⟨n, hn⟩ := hpiece u hc'
        obtain ⟨hcu, hv, hf⟩ := hloop 0 n hn.le
        have hcurve : (T 0).1.curve (.inl (Fin.castAdd _ a)) =
            fun t => kinkStretch ε ((kink 0).curve o t) := funext fun t =>
          congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b t).proj) (Fin.append_left _ _ a)
        refine ⟨0, ?_, ?_, ?_, 3 * deriv (kink 0).height u, -1, ?_, ?_, ?_, ?_⟩
        · rw [congrFun hcurve u, hcu]; norm_num [Skein.lanePlace]
        · rw [congrFun hcurve u, hcu]; simp
        · exact Fin.append_left _ _ a
        · nlinarith [(kink_piece 0 n hn.le).2.2.2]
        · simpa using (kink_piece 0 n hn.le).2.2.2
        · show mfderivWithin 𝓘(ℝ) (𝓡 3) ((T 0).1.curve _) univ u (1 : ℝ) = _
          rw [mfderivWithin_univ, mfderiv_eq_fderiv, hcurve]
          show fderiv ℝ (fun t => kinkStretch ε ((kink 0).curve o t)) u 1 = _
          rw [fderiv_apply_one_eq_deriv, hv]
          ext i; fin_cases i <;> simp
        · refine (congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => ((b u).2 : Space))
            (Fin.append_left _ _ a)).trans (hf.trans ?_)
          show _ = ((-1 : ℝ) • EuclideanSpace.single 0 1 : Space)
          ext i; fin_cases i <;> simp
      | right a =>
        refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inl (Fin.natAdd _ a)) u = (stretched G ε hε).1.curve (.inl a) u :=
          congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj) (Fin.append_right _ _ a)
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inl a, u, hu, rfl⟩)
    · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      rcases a with a | a
      · exact a.elim0
      · refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inr (finSumFinEquiv (.inr a))) u =
            (stretched G ε hε).1.curve (.inr a) u := by
          simp [T, withLoops, EmbeddedRibbonGraph.union,
            EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band]
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inr a, u, hu, rfl⟩)
  · intro j z hz
    obtain ⟨a⟩ : Nonempty (Fin ((L 0).toFramedLink.toRibbonGraph fun _ => U :
        ClosedGraph C).1.numLoops) := ⟨⟨0, Nat.one_pos⟩⟩
    refine ⟨.inl (Fin.castAdd _ a), arcsin (z / 3) / (2 * π), mem_univ _, ?_⟩
    have h3 : (2 : ℝ) / 3 ≤ sin (π / 3) := by
      rw [sin_pi_div_three]
      have : (4 : ℝ) / 3 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      linarith
    have hp := pi_pos
    have hb : |arcsin (z / 3) / (2 * π) - ((0 : ℤ) : ℝ)| ≤ 1 / 6 := by
      rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos two_pi_pos, div_le_iff₀ two_pi_pos, abs_le]
      have hlo : -(π / 3) ≤ arcsin (z / 3) := by
        refine (le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩
          ⟨by linarith [hz.1], by linarith [hz.2]⟩).2 ?_
        rw [sin_neg]; linarith [hz.1]
      have hhi : arcsin (z / 3) ≤ π / 3 := by
        refine (arcsin_le_iff_le_sin ⟨by linarith [hz.1], by linarith [hz.2]⟩
          ⟨by linarith, by linarith⟩).2 ?_
        linarith [hz.2]
      constructor <;> linarith
    have e : (T 0).1.curve (.inl (Fin.castAdd _ a)) (arcsin (z / 3) / (2 * π)) =
        kinkStretch ε ((kink 0).curve o (arcsin (z / 3) / (2 * π))) :=
      congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b (arcsin (z / 3) / (2 * π))).proj)
        (Fin.append_left _ _ a)
    rw [e, (hloop 0 0 hb).1]
    have hj : j = 0 := Fin.ext (by have := j.2; simp at this ⊢)
    subst hj
    have hs : sin (2 * π * (arcsin (z / 3) / (2 * π))) = z / 3 := by
      rw [mul_div_cancel₀ _ two_pi_pos.ne',
        sin_arcsin (by linarith [hz.1]) (by linarith [hz.2])]
    rw [hs]
    ext i
    fin_cases i <;> simp [Skein.lanePlace] <;> ring
  · rintro (a | a) u hu hc
    · induction a using Fin.addCases with
      | left a =>
        have hc' : kinkStretch ε ((kink 0).curve o u) ∈ bundleCylinder 2 := by
          rwa [show (T 0).1.curve (.inl (Fin.castAdd _ a)) u = kinkStretch ε ((kink 0).curve o u)
            from congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj)
              (Fin.append_left _ _ a)] at hc
        obtain ⟨n, hn⟩ := hpiece u hc'
        refine ⟨-1, by simp, (congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space =>
          ((b u).2 : Space)) (Fin.append_left _ _ a)).trans ((hloop 0 n hn.le).2.2.trans ?_)⟩
        show _ = ((-1 : ℝ) • EuclideanSpace.single 0 1 : Space)
        ext i; fin_cases i <;> simp
      | right a =>
        refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inl (Fin.natAdd _ a)) u = (stretched G ε hε).1.curve (.inl a) u :=
          congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj) (Fin.append_right _ _ a)
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inl a, u, hu, rfl⟩)
    · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      rcases a with a | a
      · exact a.elim0
      · refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inr (finSumFinEquiv (.inr a))) u =
            (stretched G ε hε).1.curve (.inr a) u := by
          simp [T, withLoops, EmbeddedRibbonGraph.union,
            EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band]
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inr a, u, hu, rfl⟩)
  · -- the twist carries the one onto the other
    have hev : ∀ y, y ∉ bundleCylinder 2 → fullTwist k =ᶠ[𝓝 y] id := fun y hy =>
      fullTwist_eventuallyEq_id_of_lt k (by
        by_contra! hn
        exact hy ⟨hn.1.trans (by norm_num), hn.2.trans one_le_two⟩)
    have hfix : ∀ y ∈ (stretched G ε hε).1.image, ∀ b : TangentBundle (𝓡 3) Space, b.proj = y →
        tangentMap (𝓡 3) (𝓡 3) (fullTwist k) b = b := fun y hy b hb => by
      have e := hev b.proj (hb ▸ hGout y hy)
      refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) (fullTwist k) b.proj b.2 = b.2
      rw [e.mfderiv_eq, mfderiv_id]
      rfl
    refine EmbeddedRibbonGraph.IsCarriedBy.union
      ((L 0).isCarriedBy_toRibbonGraph (L m) (Equiv.refl _) (fullTwist k)
        (fun i => ⟨.id, fun t => ?_, ?_⟩) _)
      (.of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)
        (fun i t => hfix _ ((stretched G ε hε).1.loop_mem_image i t) _ rfl)
        (fun i t ht => hfix _ ((stretched G ε hε).1.edge_mem_image i ht) _ rfl)
        fun c p hp => (hev _ (hGout _ ((stretched G ε hε).1.coupon_mem_image c hp))).self_of_nhds)
      ((disjoint_stretch G ε hε _ (hd 0)).mono_left
        (FramedLink.image_toRibbonGraph (L 0).toFramedLink _).le)
      ((disjoint_stretch G ε hε _ (hd m)).mono_left
        (FramedLink.image_toRibbonGraph (L m).toFramedLink _).le)
    · show fullTwist k (kinkStretch ε ((kink 0).curve o t)) =
        kinkStretch ε ((kink 0).curve o t)
      by_cases hc : kinkStretch ε ((kink 0).curve o t) ∈ bundleCylinder 2
      · obtain ⟨n, hn⟩ := hpiece t hc
        rw [(hloop 0 n hn.le).1, fullTwist, if_pos (by simp)]
        ext i
        fin_cases i <;> simp [rotateVertical]
      · exact (hev _ hc).self_of_nhds
    · have e : (fun t => fderiv ℝ (fullTwist k) ((L 0).curve i t) ((L 0).framing i t)) =
          fun t => (L m).framing i (CircleReparam.id.toFun t) := funext fun t => by
        show fderiv ℝ (fullTwist k) (kinkStretch ε ((kink 0).curve o t))
          (ε • kinkLinear ε ((kink 0).field o t)) = ε • kinkLinear ε ((kink m).field o t)
        by_cases hn : ∃ n : ℤ, |t - n| < 1 / 6
        · obtain ⟨n, hn⟩ := hn
          rw [(hloop 0 n hn.le).1, (hloop 0 n hn.le).2.2, (hloop m n hn.le).2.2,
            fderiv_fullTwist_axis k _ (by simp)]
          ext i
          cases o <;> fin_cases i <;> simp [rotateVertical, m, side] <;> ring_nf
        · rw [(hev _ fun hc => hn (hpiece t hc)).fderiv_eq]
          push Not at hn
          simp [field_kink_off m o hn]
      rw [e]
      exact ((L m).isFraming i).homotopic_refl

end Canon.RibbonValue

end
