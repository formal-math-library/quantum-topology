/-
Diagrams with one equation of a pane in the place of another.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Sandwich
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Moves

/-!
# Replacing and moving the sheet of a pane

Some curves of a plane picture of depth `2` and the sheet of an equation in the box of a pair make
up diagrams.  Another equation which agrees with the first at the edges of the pane gives a diagram
with the same ball.  A family of equations which is stationary outside the box moves the sheet by
a supported family of the space which rests on the curves, so the two diagrams at the ends are
isotopic, whatever the turns of their fields, and a dot off the box stays where it is.

## Main results

* `FoamCat.KirbyColour.exists_replaced`: another equation in a pane.
* `FoamCat.KirbyColour.exists_paneMove`: the family and the fields of a family of equations.
* `FoamCat.KirbyColour.isIsotopicRel_of_stages`, `FoamCat.KirbyColour.totalMap_eq_of_stages`:
  the ends are isotopic and have one map.
* `FoamCat.KirbyColour.dotMap_eq_of_stages`: equally dotted, they have one map.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift levelFrames levelPiece liftVec)

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {i : Fin n}
  {j : ℕ} {h : ℝ} {m m' : Fin n → ℕ} {κ κ' : Type} [Finite κ'] {comp : κ → Fin n}
  {c : κ → ℝ → ℝ × ℝ} {ι : κ' → κ} {K K' : Lasagna.SphereLink}

/-- **The surface of some curves of a plane picture**, with its boundary on the two spheres. -/
theorem IsPlanar.exists_restSurface {d : ℝ} (T : Knot.Tube L) (hP : IsPlanar d m m' comp c)
    (hι : Injective ι) :
    ∃ S : Lasagna.Surface (𝓡 4) E4,
      S.HasShape T.toSphere (planarShape d (comp ∘ ι) (c ∘ ι)) ∧
        (∀ x ∈ S.carrier, ‖x‖ ∈ Icc (levelRadius d 0) 1) ∧
        S.boundary = {x ∈ S.carrier | ‖x‖ = 1 ∨ ‖x‖ = levelRadius d 0} := by
  cases nonempty_fintype κ'
  have hd : ∀ α, Differentiable ℝ (radialCurve d (c α)) := fun α =>
    (contDiff_radialCurve (hP.contDiff α)).differentiable (by simp)
  have hs := hP.isStrip
  obtain ⟨S, hS, hbd⟩ := Lasagna.Shape.exists_surface (T := T.toSphere) (comp := comp ∘ ι)
    (curve := fun a => stripCurve (radialCurve d (c (ι a))) 0)
    (fun a => contDiff_stripCurve (contDiff_radialCurve (hP.contDiff _)) contDiff_const)
    (fun a u _ => levelRadius_pos d _)
    (fun a u hu => re_deriv_stripCurve_ne_zero (hd _) (differentiable_const _)
      (hs.deriv_ne_zero _ u hu))
    (fun a b u hu v hv hc e => (hs.injective _ _ u hu v hv hc (stripCurve_inj e).1).imp_left
      fun e => hι e)
  have hnorm : ∀ a u (t : ℝ), ‖sweptPoint T d (comp (ι a)) (c (ι a)) (u, t)‖ =
      levelRadius d (c (ι a) u).1 := fun a u t => norm_sweptPoint _ _ _ _
  refine ⟨S, hS, fun x hx => ?_, ?_⟩
  · rw [hS.carrier_eq] at hx
    obtain ⟨a, u, hu, t, rfl⟩ := mem_carrier_planarShape.1 hx
    have h' := hs.mem_Icc (ι a) u hu
    exact (hnorm a u t).symm ▸ h'
  have hpt : ∀ a u (t : ℝ), sweptPoint T d (comp (ι a)) (c (ι a)) (u, t) =
      Lasagna.shellMap T.toSphere ((comp ∘ ι) a) ((stripCurve (radialCurve d (c (ι a))) 0 u).1, t,
        (stripCurve (radialCurve d (c (ι a))) 0 u).2) := fun a u t => by
    simp [sweptPoint, stripCurve, radialCurve]
  rw [hbd, hS.carrier_eq]
  ext x
  constructor
  · rintro ⟨a, u, t, hu, rfl⟩
    rw [← hpt]
    refine ⟨mem_carrier_planarShape.2 ⟨a, u, by rcases hu with rfl | rfl <;> simp, t, rfl⟩, ?_⟩
    rw [hnorm]
    rcases hP.exists_end (ι a) u hu with ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩
    · exact .inr (by rw [e])
    · exact .inl (by rw [e, levelRadius_self])
  · rintro ⟨hx, hn⟩
    obtain ⟨a, u, hu, t, rfl⟩ := mem_carrier_planarShape.1 hx
    refine ⟨a, u, t, ?_, hpt a u t⟩
    by_contra h0
    push Not at h0
    have h' := hs.mem_Ioo (ι a) u ⟨lt_of_le_of_ne hu.1 h0.1.symm, lt_of_le_of_ne hu.2 h0.2⟩
    rw [show (comp ∘ ι) a = comp (ι a) from rfl, hnorm] at hn
    rcases hn with e | e
    · exact h'.2.ne e
    · exact h'.1.ne' e

/-- **A surface of the shell in the place of that of a diagram**: it has the points of the
diagram on the two spheres, as its boundary, and there the positive bases and the framing of the
diagram. -/
theorem exists_diagram_of_eq_on_spheres {r : ℝ} (hr : 0 < r)
    (D : Lasagna.Diagram (fun _ : Unit => K) K') (hb : ∀ q, (D.ball ()).toFun q = r • q)
    (S : Lasagna.Surface (𝓡 4) E4) (hS : ∀ x ∈ S.carrier, ‖x‖ ∈ Icc r 1)
    (hbd : S.boundary = {x ∈ S.carrier | ‖x‖ = 1 ∨ ‖x‖ = r})
    (hc : ∀ x : E4, (‖x‖ = 1 ∨ ‖x‖ = r) → (x ∈ S.carrier ↔ x ∈ D.surface.carrier))
    (hf : ∀ p ∈ D.surface.frames, (‖p.1.proj‖ = 1 ∨ ‖p.1.proj‖ = r) → p ∈ S.frames)
    (hn : ∀ v ∈ D.surface.normal, (‖v.proj‖ = 1 ∨ ‖v.proj‖ = r) → v ∈ S.normal) :
    ∃ D' : Lasagna.Diagram (fun _ : Unit => K) K', D'.ball = D.ball ∧ D'.surface = S := by
  have hstd : ∀ p : sphere (0 : E4) 1, ‖Lasagna.Ball.standard.sphereMap p‖ = 1 :=
    fun p => norm_eq_of_mem_sphere p
  have hball : ∀ u, ∀ p : sphere (0 : E4) 1, ‖(D.ball u).sphereMap p‖ = r := fun u p => by
    rw [show (D.ball u).sphereMap p = r • (p : E4) from hb p, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hcross : ∀ {φ : Lasagna.Ball (Manifold.Orientation.euclidean 4)} {M : Lasagna.SphereLink},
      (∀ p, ‖φ.sphereMap p‖ = 1 ∨ ‖φ.sphereMap p‖ = r) → D.surface.Crosses φ M →
        S.Crosses φ M := by
    intro φ M hφ hC
    obtain ⟨h1, h2, h3⟩ := hC
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · rw [← h1]
      ext x
      constructor <;> rintro ⟨hx, p, rfl⟩
      · exact ⟨(hc _ (hφ p)).1 hx, p, rfl⟩
      · exact ⟨(hc _ (hφ p)).2 hx, p, rfl⟩
    · obtain ⟨a, ha, hm⟩ := h2 v hv
      exact ⟨a, ha, hf _ hm (hφ v.proj)⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hn _ (h3 (mem_image_of_mem _ hv)) (hφ v.proj)
  refine ⟨{ ball := D.ball
            surface := S
            disjoint' := D.disjoint'
            inter_image' := fun u => ?_
            crosses' := fun u => hcross (fun p => .inr (hball u p)) (D.crosses' u)
            image_subset' := D.image_subset'
            carrier_subset' := fun x hx => mem_closedBall_zero_iff.2 (hS x hx).2
            crosses_standard' := hcross (fun p => .inl (hstd p)) D.crosses_standard'
            boundary_eq' := ?_ }, rfl, rfl⟩
  · refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hx, p, hp, rfl⟩ := hx
      rw [← D.inter_image' u]
      refine ⟨(hc _ (.inr ?_)).1 hx, p, hp, rfl⟩
      refine le_antisymm ?_ (hS _ hx).1
      rw [show (D.ball u).toFun p = r • p from hb p, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hp)
    · obtain ⟨p, -, rfl⟩ := id hx
      have hx' := (D.inter_image' u).superset hx
      exact ⟨(hc _ (.inr (hball u p))).2 hx'.1, hx'.2⟩
  · rw [hbd]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hn1⟩
      have hxD := (hc x hn1).1 hx
      rcases hn1 with e | e
      · exact Or.inl (D.crosses_standard'.1.subset
          ⟨hxD, ⟨x, mem_sphere_zero_iff_norm.2 e⟩, rfl⟩)
      · refine Or.inr (mem_iUnion.2 ⟨(), (D.inter_image' ()).subset ⟨hxD, r⁻¹ • x, ?_, ?_⟩⟩)
        · rw [mem_closedBall_zero_iff, norm_smul, e, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
        · rw [hb, smul_inv_smul₀ hr.ne']
    · rintro x (hx | hx)
      · have hx' := D.crosses_standard'.1.superset hx
        obtain ⟨p, -, rfl⟩ := hx
        exact ⟨(hc _ (.inl (hstd p))).2 hx'.1, .inl (hstd p)⟩
      · obtain ⟨u, hx⟩ := mem_iUnion.1 hx
        have hx' := (D.inter_image' u).superset hx
        obtain ⟨p, -, rfl⟩ := hx
        exact ⟨(hc _ (.inr (hball u p))).2 hx'.1, .inr (hball u p)⟩

/-- A point with a nonzero turn is in every box beyond `√12`. -/
theorem lift_mem_paneBox_of_sq_le (hh : 7 / 2 ≤ h) {q : Slice}
    (hV : paneHeight q.1 ^ 2 ≤ 12) (hU : pairPlace j q.2 ^ 2 ≤ 12) : lift q ∈ paneBox j h := by
  obtain ⟨h1, h2, h3⟩ := lift_mem_paneBox (j := j) (h := 7 / 2) (by norm_num) (q := q)
    (abs_lt_of_sq_lt_sq (by linarith) (by norm_num))
    (abs_lt_of_sq_lt_sq (by linarith) (by norm_num))
  exact ⟨h1, h2.trans_le hh, h3⟩

/-- The box is in the domain of the coordinates. -/
theorem paneBox_subset_radialDomain : paneBox j h ⊆ Lasagna.radialDomain := fun p hp =>
  ⟨fun e => by
    have := hp.1.1
    rw [show p.1 = 0 from e, norm_zero] at this
    norm_num at this,
    show ‖p.1‖ < 2 by linarith [hp.1.2]⟩

/-- The box is strictly between the two spheres. -/
theorem norm_mem_of_mem_image_paneBox {x : E4} (hx : x ∈ paneMap T i '' paneBox j h) :
    ‖x‖ ∈ Ioo (1 / 4 : ℝ) 1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [norm_paneMap (by linarith [hp.1.2])]
  constructor <;> linarith [hp.1.1, hp.1.2]

/-- A sheet which leaves the box only at zeros of the first is off the points off the box and off
the first sheet. -/
theorem disjoint_paneCarrier {X : Set E4} {G G' : Slice → ℝ}
    (hX : Disjoint X (paneMap T i '' paneBox j h)) (hdis : Disjoint X (paneCarrier T i G))
    (hin : ∀ q ∈ paneSheet G', lift q ∈ paneBox j h ∨ G q = 0) :
    Disjoint X (paneCarrier T i G') := by
  refine disjoint_left.2 ?_
  rintro _ hx ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rcases hin q hq with e | e
  · exact disjoint_left.1 hX hx (mem_image_of_mem _ e)
  · exact disjoint_left.1 hdis hx (mem_image_of_mem _ (mem_image_of_mem _ ⟨e, hq.2⟩))

/-- **Another equation in a pane**: it gives a diagram with the same ball and curves, if it
agrees with the first, field included, at the zeros on the edges and has no zero outside the box
where the first has none. -/
theorem exists_replaced (hP : IsPlanar 2 m m' comp c) (hι : Injective ι)
    (D : Lasagna.Diagram (fun _ : Unit => K) K')
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q) {G G' : Slice → ℝ}
    {N N' : Slice → ℂ × ℂ}
    (hD : HasPane T i D.surface (planarShape 2 (comp ∘ ι) (c ∘ ι)) G N) (hG' : IsPaneSheet G')
    (hN' : ContDiff ℝ ∞ N') (hNt : IsPaneField G' N')
    (hR : Disjoint (Lasagna.Shape.carrier T.toSphere (planarShape 2 (comp ∘ ι) (c ∘ ι)))
      (paneMap T i '' paneBox j h))
    (hdis : Disjoint (Lasagna.Shape.carrier T.toSphere (planarShape 2 (comp ∘ ι) (c ∘ ι)))
      (paneCarrier T i G))
    (hin : ∀ q ∈ paneSheet G', lift q ∈ paneBox j h ∨ G q = 0)
    (hedge : ∀ q, paneWindow q = 0 → (G q = 0 ∨ G' q = 0) → G' =ᶠ[𝓝 q] G ∧ N' q = N q) :
    ∃ D' : Lasagna.Diagram (fun _ : Unit => K) K', D'.ball = D.ball ∧
      HasPane T i D'.surface (planarShape 2 (comp ∘ ι) (c ∘ ι)) G' N' := by
  obtain ⟨S₁, hS₁, hn₁, hb₁⟩ := hP.exists_restSurface T hι
  obtain ⟨S₂, hc₂, hb₂, hf₂, hN₂⟩ := exists_paneSurface (T := T) (i := i) hG' hN' hNt
  obtain ⟨S, hcS, hbS, hfS, hnS⟩ := S₁.exists_union S₂ (by
    rw [hS₁.carrier_eq, hc₂]
    exact disjoint_paneCarrier hR hdis hin)
  have hedge' : ∀ q, 0 ≤ paneWindow q →
      (‖paneMap T i (lift q)‖ = 1 ∨ ‖paneMap T i (lift q)‖ = levelRadius 2 0) →
        paneWindow q = 0 := fun q hq hn => by
    rw [norm_paneMap (show ‖(lift q).1‖ ≤ 2 from (lift_mem_radialDomain hq).2.le),
      levelRadius_two_zero, show (lift q).1 = q.1 from rfl] at hn
    rcases hn with e | e
    · simp [paneWindow, show ‖q.1‖ = 1 by linarith]
    · norm_num [paneWindow, show ‖q.1‖ = 7 / 4 by linarith]
  refine Exists.imp (fun D' hD'S => ⟨hD'S.1, ⟨?_, ?_, ?_⟩⟩)
    (exists_diagram_of_eq_on_spheres (levelRadius_pos 2 0) D hb S ?_ ?_ ?_ ?_ ?_)
  · rw [hD'S.2, hcS, hS₁.carrier_eq, hc₂]
  · rw [hD'S.2, hfS, hS₁.frames_eq, hf₂]
  · rw [hD'S.2, hnS, hS₁.normal_eq, hN₂]
  · rw [hcS]
    rintro x (hx | hx)
    · exact hn₁ x hx
    · rw [levelRadius_two_zero]
      exact norm_mem_of_mem_paneCarrier (hc₂ ▸ hx)
  · rw [hbS, hb₁, hb₂, hcS, hc₂]
    ext x
    constructor
    · rintro (⟨hx, hn⟩ | ⟨_, ⟨q, ⟨hG, hw⟩, rfl⟩, rfl⟩)
      · exact ⟨.inl hx, hn⟩
      · refine ⟨.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨hG, hw.ge⟩)), ?_⟩
        rw [norm_paneMap (show ‖(lift q).1‖ ≤ 2 from (lift_mem_radialDomain hw.ge).2.le),
          levelRadius_two_zero, show (lift q).1 = q.1 from rfl]
        obtain ⟨h1, h2⟩ := paneWindow_nonneg_iff.1 hw.ge
        rcases mul_eq_zero.1 hw with e | e
        · exact .inl (by nlinarith)
        · exact .inr (by nlinarith)
    · rintro ⟨hx | ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hn⟩
      · exact .inl ⟨hx, hn⟩
      · exact .inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨hq.1, hedge' q hq.2 hn⟩))
  · intro x hn
    rw [hcS, hD.carrier_eq, hS₁.carrier_eq, hc₂]
    refine or_congr_right ⟨?_, ?_⟩ <;> rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩ <;>
      refine mem_image_of_mem _ (mem_image_of_mem _ ⟨?_, hq.2⟩)
    · rw [← (hedge q (hedge' q hq.2 hn) (.inr hq.1)).1.self_of_nhds, hq.1]
    · rw [(hedge q (hedge' q hq.2 hn) (.inl hq.1)).1.self_of_nhds, hq.1]
  · intro p hp hn
    rw [hfS, hS₁.frames_eq, hf₂]
    rw [hD.frames_eq] at hp
    refine hp.imp_right ?_
    rintro ⟨_, ⟨q, u, v, hq, h0, hu, hv, hpos, rfl⟩, rfl⟩
    obtain ⟨e, -⟩ := hedge q (hedge' q hq.2 hn) (.inl h0)
    refine mem_image_of_mem _ ⟨q, u, v, ⟨e.self_of_nhds.trans h0, hq.2⟩, e.self_of_nhds.trans h0,
      ?_, ?_, ?_, rfl⟩ <;> rwa [e.fderiv_eq]
  · intro v hv hn
    rw [hnS, hS₁.normal_eq, hN₂]
    rw [hD.normal_eq] at hv
    refine hv.imp_right ?_
    rintro ⟨q, hq, rfl⟩
    obtain ⟨e, e'⟩ := hedge q (hedge' q hq.2 hn) (.inl hq.1)
    exact ⟨q, ⟨e.self_of_nhds.trans hq.1, hq.2⟩,
      congrArg (fun w : ℂ × ℂ => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) ⟨lift q, w⟩) e'⟩

/-- The framing of a surface which is the graph of a field is nowhere in the tangent planes. -/
theorem notMem_span_of_normal_eq {S : Lasagna.Surface (𝓡 4) E4} {N : E4 → E4}
    (hN : S.normal = (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 4) E4)) '' S.carrier)
    {p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hp : p ∈ S.frames) :
    N p.1.proj ∉ Submodule.span ℝ ({p.1.snd, p.2.snd} : Set E4) := by
  obtain ⟨M, -, hM, hMn, hMt⟩ := S.exists_continuousOn_field
  have hx := (S.proj_mem_carrier_of_mem_frames hp).1
  obtain ⟨y, hy, e⟩ := hN.le (hMn.superset (mem_image_of_mem M hx))
  obtain rfl : y = p.1.proj :=
    (congrArg Bundle.TotalSpace.proj e).trans (hM _ hx)
  have h' := hMt p hp
  rw [← e] at h'
  exact h'

section Stages

variable {G : ℝ × Slice → ℝ} {G₀ G₁ : Slice → ℝ} {θ θ' : ℝ}
  {D D' : Lasagna.Diagram (fun _ : Unit => K) K'}
  (hP : IsPlanar 2 m m' comp c) (hι : Injective ι) (hh : 7 / 2 ≤ h)
  (hR : Disjoint (Lasagna.Shape.carrier T.toSphere (planarShape 2 (comp ∘ ι) (c ∘ ι)))
    (paneMap T i '' paneBox j h))
  (hdis : Disjoint (Lasagna.Shape.carrier T.toSphere (planarShape 2 (comp ∘ ι) (c ∘ ι)))
    (paneCarrier T i G₀))
  (hG : ContDiff ℝ ∞ G) (hG0 : (fun q => G (0, q)) = G₀) (hG1 : (fun q => G (1, q)) = G₁)
  (hsheet : ∀ s ∈ Icc (0 : ℝ) 1, IsPaneSheet fun q => G (s, q))
  (hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ paneSheet (fun q => G (s, q)),
    lift q ∈ paneBox j h ∨ ∀ᶠ x in 𝓝 q, ∀ t, G (t, x) = G (s, x))
  (hD : HasPane T i D.surface (planarShape 2 (comp ∘ ι) (c ∘ ι)) G₀ (turnedField j θ G₀))
  (hD' : HasPane T i D'.surface (planarShape 2 (comp ∘ ι) (c ∘ ι)) G₁ (turnedField j θ' G₁))

include hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD' in
/-- **The move of a family of equations**: a family of the space with compact support in the box
carries the first surface to the last, and fields nowhere tangent to the moving surface join the
framings at the ends and rest off that compact set. -/
theorem exists_paneMove : ∃ (C : Set E4) (Θ : ℝ → E4 → E4) (N : ℝ → E4 → E4),
    IsCompact C ∧ C ⊆ paneMap T i '' paneBox j h ∧ Manifold.IsSupportedFamily C Θ ∧
      Θ 1 '' D.surface.carrier = D'.surface.carrier ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) ''
        D.surface.frames = D'.surface.frames ∧
      ContinuousOn (uncurry N)
        {q : ℝ × E4 | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Θ q.1 '' D.surface.carrier} ∧
      D.surface.normal =
        (fun x => (⟨x, N 0 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier ∧
      D'.surface.normal =
        (fun x => (⟨x, N 1 x⟩ : TangentBundle (𝓡 4) E4)) '' D'.surface.carrier ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.surface.frames, N t (Θ t p.1.proj) ∉ Submodule.span ℝ
        ({fderiv ℝ (Θ t) p.1.proj p.1.snd, fderiv ℝ (Θ t) p.1.proj p.2.snd} : Set E4)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.carrier, x ∉ C → N t x = N 0 x := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  set R := planarShape 2 (comp ∘ ι) (c ∘ ι)
  set Gs : ℝ → Slice → ℝ := fun s q => G (s, q)
  change Gs 0 = G₀ at hG0
  change Gs 1 = G₁ at hG1
  subst hG0 hG1
  set ψ : ℂ × ℂ → E4 := paneMap T i
  -- the stages stay in one compact set
  have hsame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ paneSheet (Gs s),
      lift q ∈ paneBox j h ∨ Gs 0 q = 0 := fun s hs q hq =>
    (hmove s hs q hq).imp_right fun e => (e.self_of_nhds 0).trans hq.1
  have hsheet0 : IsCompact (paneSheet (Gs 0)) := (hsheet 0 h0).isCompact
  set Q : Set Slice := closedBall (0 : ℂ) (7 / 4) ×ˢ
    closedBall (pairMiddle j) (4 / 3 * pairHalf j) ∪ paneSheet (Gs 0)
  have hQ : IsCompact Q :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).union hsheet0
  have hGQ : ∀ s ∈ Icc (0 : ℝ) 1, levelPiece G paneWindow s ⊆ Q := by
    intro s hs q hq
    refine (hsame s hs q hq).imp (fun e => ?_) fun e => ⟨e, hq.2⟩
    refine ⟨mem_closedBall_zero_iff.2 e.1.2.le, ?_⟩
    have h8 : |pairPlace j q.2| < 8 := by
      have h' := e.2.2
      rwa [show (lift q).2.re = q.2 from Complex.ofReal_re _] at h'
    rw [pairPlace, abs_div, abs_of_pos (pairHalf_pos j), div_lt_iff₀ (pairHalf_pos j), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h8
    rw [mem_closedBall, Real.dist_eq]
    linarith
  -- the family
  obtain ⟨Φ, hΦ, -, hlev⟩ := Lasagna.LevelSheet.exists_levelFamily (H := paneWindow) hG
    contDiff_paneWindow.continuous (isOpen_paneBox j h)
    (fun q hq => paneWindow_nonneg_iff.2 ⟨hq.1.1.le, hq.1.2.le⟩) hQ hGQ
    (fun s hs q hq => (hsheet s hs).regular q hq.1) fun s hs q hq =>
    (hmove s hs q hq).imp_right fun e => by
      have hev : ∀ᶠ x : ℝ × Slice in 𝓝 (s, q), ∀ᶠ y in 𝓝 x.2, ∀ t, G (t, y) = G (s, y) :=
        (continuous_snd.continuousAt (x := (s, q))).eventually e.eventually_nhds
      filter_upwards [hev] with x hx
      have e' : G =ᶠ[𝓝 x] (fun y : ℝ × Slice => G (s, y.2)) :=
        (continuous_snd.continuousAt.eventually hx).mono fun y hy => hy y.1
      rw [e'.fderiv_eq, show (fun y : ℝ × Slice => G (s, y.2)) = Gs s ∘ Prod.snd from rfl,
        fderiv_comp x ((hsheet s hs).contDiff.differentiable (by simp) _) differentiableAt_snd,
        fderiv_snd]
      simp
  obtain ⟨Θ, hΘ, hΘψ⟩ := Lasagna.TwistModel.exists_sheetFamily (T := T.toSphere) (i := i)
    (.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) contDiff_id injective_id
    (fun z => by simp [ContinuousLinearMap.det]) (isOpen_paneBox j h)
    paneBox_subset_radialDomain hΦ
  obtain ⟨C₀, hC₀, hC₀O, hfix⟩ := id hΘ.2.2.2
  set Q₁ : Set Slice := (Q ∩ {q | 0 ≤ paneWindow q}) ∩
    {q | paneHeight q.1 ^ 2 ≤ 12 ∧ pairPlace j q.2 ^ 2 ≤ 12}
  have hQ₁ : IsCompact Q₁ :=
    (hQ.inter_right (isClosed_le continuous_const contDiff_paneWindow.continuous)).inter_right
      ((isClosed_le ((contDiff_paneHeight.continuous.comp continuous_fst).pow 2)
        continuous_const).inter (isClosed_le (((contDiff_pairPlace j).continuous.comp
          continuous_snd).pow 2) continuous_const))
  set C : Set E4 := C₀ ∪ ψ '' (lift '' Q₁)
  have hdom : lift '' Q₁ ⊆ Lasagna.radialDomain := by
    rintro _ ⟨q, hq, rfl⟩
    exact lift_mem_radialDomain hq.1.2
  have hψc : ∀ p ∈ Lasagna.radialDomain, ContinuousAt ψ p := fun p hp =>
    (contDiffAt_paneMap hp).continuousAt
  have hC : IsCompact C := hC₀.union ((hQ₁.image lift.continuous).image_of_continuousOn
    fun p hp => (hψc p (hdom hp)).continuousWithinAt)
  have hCO : C ⊆ paneMap T i '' paneBox j h := union_subset hC₀O (image_mono (by
    rintro _ ⟨q, hq, rfl⟩
    exact lift_mem_paneBox_of_sq_le hh hq.2.1 hq.2.2))
  have hΘC : Manifold.IsSupportedFamily C Θ :=
    ⟨hΘ.1, hΘ.2.1, hΘ.2.2.1, C, hC, subset_rfl,
      fun t x hx => hfix t x fun h' => hx (.inl h')⟩
  -- the curves rest
  have hstill : ∀ t, ∀ x ∉ C, Θ t =ᶠ[𝓝 x] id := fun t x hx => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hΘC.eq_of_notMem t hy
  have hRC : ∀ x ∈ Lasagna.Shape.carrier T.toSphere R, x ∉ C := fun x hx hxC =>
    disjoint_left.1 hR hx (hCO hxC)
  have hRs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ paneSheet (Gs s),
      ψ (lift q) ∉ Lasagna.Shape.carrier T.toSphere R := fun s hs q hq hx =>
    disjoint_left.1 (disjoint_paneCarrier hR hdis (hsame s hs)) hx
      (mem_image_of_mem _ (mem_image_of_mem _ hq))
  have hpts : ∀ s ∈ Icc (0 : ℝ) 1, Θ s '' D.surface.carrier =
      Lasagna.Shape.carrier T.toSphere R ∪ paneCarrier T i (Gs s) := fun s hs => by
    rw [hD.carrier_eq, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · conv_rhs => rw [← image_id (Lasagna.Shape.carrier T.toSphere R)]
      exact image_congr fun x hx => (hstill s x (hRC x hx)).self_of_nhds
    · change _ = ψ '' (lift '' levelPiece G paneWindow s)
      rw [← (hlev s hs).1, paneCarrier, ← image_comp, ← image_comp, ← image_comp]
      simp only [image_image]
      exact image_congr fun q hq => (hΘψ s _ (lift_mem_radialDomain hq.2)).self_of_nhds
  have hfrm : ∀ s ∈ Icc (0 : ℝ) 1,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ s)) (tangentMap (𝓡 4) (𝓡 4) (Θ s)) ''
        paneFrames T i (Gs 0) = paneFrames T i (Gs s) := fun s hs => by
    change _ = Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ψ) (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ψ) ''
      levelFrames (Gs s) (levelPiece G paneWindow s)
    rw [← (hlev s hs).2.1, paneFrames, image_image, image_image]
    refine image_congr ?_
    rintro _ ⟨q, u, v, hq, -, -, -, -, rfl⟩
    simp only [Prod.map_apply, liftVec, tangentMap, mfderiv_eq_fderiv]
    have hq' := lift_mem_radialDomain hq.2
    have e1 : Θ s (ψ (lift q)) = ψ (Φ s (lift q)) := (hΘψ s _ hq').self_of_nhds
    have e2 : ∀ w : ℂ × ℂ, fderiv ℝ (Θ s) (ψ (lift q)) (fderiv ℝ ψ (lift q) w) =
        fderiv ℝ ψ (Φ s (lift q)) (fderiv ℝ (Φ s) (lift q) w) := fun w => by
      have hd1 : DifferentiableAt ℝ ψ (lift q) :=
        (contDiffAt_paneMap hq').differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ ψ (Φ s (lift q)) := by
        by_cases hb' : lift q ∈ paneBox j h
        · exact (contDiffAt_paneMap
            (paneBox_subset_radialDomain (hΦ.mapsTo s hb'))).differentiableAt (by simp)
        · rw [hΦ.eq_of_notMem s hb']
          exact hd1
      have h' : fderiv ℝ (Θ s ∘ ψ) (lift q) = fderiv ℝ (ψ ∘ Φ s) (lift q) :=
        (hΘψ s _ hq').fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ ((hΘ.contDiff s).differentiable (by simp) _) hd1,
        fderiv_comp _ hd2 ((hΦ.contDiff s).differentiable (by simp) _)] at h'
      exact DFunLike.congr_fun h' w
    exact Prod.ext (Bundle.TotalSpace.ext e1 (heq_of_eq (e2 _)))
      (Bundle.TotalSpace.ext e1 (heq_of_eq (e2 _)))
  have hframes : Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) ''
      D.surface.frames = D'.surface.frames := by
    rw [hD.frames_eq, hD'.frames_eq, image_union, hfrm 1 h1]
    refine congrArg (· ∪ _) ?_
    conv_rhs => rw [← image_id (Lasagna.Shape.frames T.toSphere R)]
    refine image_congr ?_
    rintro _ ⟨k, p, w, hS, t, a, b, a', b', -, rfl⟩
    have hx := hstill 1 _ (hRC _ ⟨k, p, w, hS, t, rfl⟩)
    simp only [Prod.map_apply, Lasagna.tangentMap_euclidean_apply, Lasagna.shellVector,
      hx.fderiv_eq, fderiv_id, id_eq]
    exact Prod.ext (Bundle.TotalSpace.ext hx.self_of_nhds HEq.rfl)
      (Bundle.TotalSpace.ext hx.self_of_nhds HEq.rfl)
  -- the fields
  let ang : ℝ → ℝ := fun s => (1 - s) * θ + s * θ'
  let N : ℝ → E4 → E4 := fun s x =>
    if x ∈ Lasagna.Shape.carrier T.toSphere R then Lasagna.shellField T.toSphere x
    else if hx : ∃ q ∈ paneSheet (Gs s), ψ (lift q) = x then
      fderiv ℝ ψ (lift hx.choose) (turnedField j (ang s) (Gs s) hx.choose)
    else 0
  have hNq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ paneSheet (Gs s),
      N s (ψ (lift q)) = fderiv ℝ ψ (lift q) (turnedField j (ang s) (Gs s) q) := by
    intro s hs q hq
    have hex : ∃ r ∈ paneSheet (Gs s), ψ (lift r) = ψ (lift q) := ⟨q, hq, rfl⟩
    obtain ⟨h2, e⟩ := hex.choose_spec
    have eq' : hex.choose = q := Lasagna.LevelSheet.lift_injective (injOn_paneMap
      (lift_mem_radialDomain h2.2) (lift_mem_radialDomain hq.2) e)
    simp only [N, if_neg (hRs s hs q hq), dif_pos hex, eq']
  have hNR : ∀ s, ∀ x ∈ Lasagna.Shape.carrier T.toSphere R,
      N s x = Lasagna.shellField T.toSphere x := fun s x hx => if_pos hx
  have hposR : ∀ k p v, (k, p, v) ∈ R → 0 < p.1 := by
    rintro _ _ _ ⟨a, u, -, b, -, e⟩
    cases e
    exact levelRadius_pos 2 _
  have hnormal : ∀ s ∈ Icc (0 : ℝ) 1,
      Lasagna.Shape.normal T.toSphere R ∪ paneNormal T i (Gs s) (turnedField j (ang s) (Gs s)) =
        (fun x => (⟨x, N s x⟩ : TangentBundle (𝓡 4) E4)) ''
          (Lasagna.Shape.carrier T.toSphere R ∪ paneCarrier T i (Gs s)) := fun s hs => by
    rw [image_union, Lasagna.Shape.normal_eq_image hposR, paneCarrier, image_image, image_image]
    refine congrArg₂ (· ∪ ·) (image_congr fun x hx => by rw [hNR s x hx])
      (image_congr fun q hq => ?_)
    simp only [tangentMap, mfderiv_eq_fderiv]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (hNq s hs q hq).symm)
  have hN0 : D.surface.normal =
      (fun x => (⟨x, N 0 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier := by
    rw [hD.normal_eq, hD.carrier_eq, ← hnormal 0 h0]
    simp [ang]
  refine ⟨C, Θ, N, hC, hCO, hΘC, by rw [hpts 1 h1, hD'.carrier_eq], hframes, ?_, hN0, ?_, ?_, ?_⟩
  · obtain ⟨S₁, hS₁, -, -⟩ := hP.exists_restSurface T hι
    have hclR : IsClosed (Lasagna.Shape.carrier T.toSphere R) := by
      rw [← hS₁.carrier_eq]
      obtain ⟨X, _, _, _, _, _, oX, f, ν, hf, -, -, -, -, -, hc, -⟩ := S₁.exists_parametrization'
      rw [hc]
      exact (isCompact_range hf.continuous).isClosed
    let A : Set (ℝ × Slice) := Icc (0 : ℝ) 1 ×ˢ Q ∩ {p | G p = 0 ∧ 0 ≤ paneWindow p.2}
    have hA : IsCompact A := (isCompact_Icc.prod hQ).inter_right
      ((isClosed_eq hG.continuous continuous_const).inter
        (isClosed_le continuous_const (contDiff_paneWindow.continuous.comp continuous_snd)))
    let F : ℝ × Slice → ℝ × E4 := fun p => (p.1, ψ (lift p.2))
    have hd : ∀ p ∈ A, ContDiffAt ℝ ∞ ψ (lift p.2) := fun p hp =>
      contDiffAt_paneMap (lift_mem_radialDomain hp.2.2)
    have hF : ContinuousOn F A := fun p hp =>
      (continuousAt_fst.prodMk (((hd p hp).continuousAt).comp (f := fun p : ℝ × Slice => lift p.2)
        (lift.continuous.comp continuous_snd).continuousAt)).continuousWithinAt
    have hfield : Continuous fun p : ℝ × Slice => turnedField j (ang p.1) (Gs p.1) p.2 := by
      have hd' : ∀ v, Continuous fun p : ℝ × Slice => fderiv ℝ G p (0, v) := fun v =>
        (hG.continuous_fderiv (by simp)).clm_apply continuous_const
      have hw : Continuous fun p : ℝ × Slice => ang p.1 * Real.pi * turnWeight j p.2 := by
        refine ((by fun_prop : Continuous fun p : ℝ × Slice => ang p.1 * Real.pi)).mul ?_
        exact ((contDiff_heightCutoff.continuous.comp
          (contDiff_paneHeight.continuous.comp continuous_fst)).mul
          (contDiff_heightCutoff.continuous.comp
            ((contDiff_pairPlace j).continuous.comp continuous_snd))).comp continuous_snd
      have hg : Continuous fun p : ℝ × Slice => Lasagna.LevelSheet.gradient (Gs p.1) p.2 := by
        simp only [Lasagna.LevelSheet.gradient, Gs, Lasagna.LevelSheet.fderiv_stage hGd]
        exact (Complex.equivRealProdCLM.symm.continuous.comp ((hd' _).prodMk (hd' _))).prodMk
          (hd' _)
      exact ((Real.continuous_cos.comp hw).smul continuous_const).add
        ((Real.continuous_sin.comp hw).smul (lift.continuous.comp hg))
    have hg : ContinuousOn (uncurry N ∘ F) A := by
      refine ContinuousOn.congr (f := fun p : ℝ × Slice =>
        fderiv ℝ ψ (lift p.2) (turnedField j (ang p.1) (Gs p.1) p.2)) ?_
        fun p hp => hNq p.1 hp.1.1 p.2 hp.2
      refine ContinuousOn.clm_apply (fun p hp => ?_) hfield.continuousOn
      exact (((hd p hp).continuousAt_fderiv (by simp)).comp
        (f := fun p : ℝ × Slice => lift p.2)
        (lift.continuous.comp continuous_snd).continuousAt).continuousWithinAt
    have hRc : ContinuousOn (uncurry N) (univ ×ˢ Lasagna.Shape.carrier T.toSphere R) := by
      refine ContinuousOn.congr (f := fun q : ℝ × E4 => Lasagna.shellField T.toSphere q.2) ?_
        fun q hq => hNR q.1 q.2 hq.2
      rintro ⟨s, x⟩ ⟨-, hx⟩
      obtain ⟨k, p, v, hS, t, rfl⟩ := hx
      exact (ContinuousAt.comp (g := Lasagna.shellField T.toSphere) (f := fun q : ℝ × E4 => q.2)
        (x := (s, Lasagna.shellMap T.toSphere k (p.1, t, p.2)))
        (Lasagna.continuousAt_shellField T.toSphere k (q := (p.1, t, p.2)) (hposR k p v hS))
        continuousAt_snd).continuousWithinAt
    refine (hRc.union_of_isClosed (Lasagna.TwistModel.continuousOn_image_of_isCompact hA hF hg)
      (isClosed_univ.prod hclR) (hA.image_of_continuousOn hF).isClosed).mono ?_
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [hpts s hs] at hx
    rcases hx with hx | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    · exact .inl ⟨trivial, hx⟩
    · exact .inr ⟨(s, q), ⟨⟨hs, hGQ s hs hq⟩, hq⟩, rfl⟩
  · rw [hD'.normal_eq, hD'.carrier_eq, ← hnormal 1 h1]
    simp [ang]
  · intro s hs p hp hmem
    have hpp : p.2.proj = p.1.proj := by
      obtain ⟨X, _, _, _, _, _, oX, f, ν, -, -, -, -, -, -, -, -, hfr, -⟩ :=
        D.surface.exists_parametrization'
      rw [hfr] at hp
      obtain ⟨a, b, -, rfl⟩ := hp
      rfl
    by_cases hpR : p.1.proj ∈ Lasagna.Shape.carrier T.toSphere R
    · have hx := hstill s _ (hRC _ hpR)
      refine notMem_span_of_normal_eq hN0 hp ?_
      rw [hx.fderiv_eq, fderiv_id, hx.self_of_nhds, id_eq, hNR s _ hpR] at hmem
      rw [hNR 0 _ hpR]
      exact hmem
    rw [hD.frames_eq] at hp
    obtain ⟨k, q', w, hS, t, a, b, a', b', -, e⟩ | hp := hp
    · exact hpR ⟨k, q', w, hS, t, congrArg (fun z => z.1.proj) e⟩
    have hm := (hfrm s hs).le (mem_image_of_mem _ hp)
    obtain ⟨_, ⟨q, u, v, hq, -, hu, hv, -, rfl⟩, e⟩ := hm
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.map_fst, Prod.map_snd, tangentMap, mfderiv_eq_fderiv, liftVec] at e1 e2
    have a1 : ψ (lift q) = Θ s p.1.proj := congrArg Bundle.TotalSpace.proj e1
    have a2 : fderiv ℝ ψ (lift q) (lift u) = fderiv ℝ (Θ s) p.1.proj p.1.snd :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2
    have a3 : fderiv ℝ ψ (lift q) (lift v) = fderiv ℝ (Θ s) p.2.proj p.2.snd :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e2).2
    rw [← a1, hNq s hs q hq, ← a2, show fderiv ℝ (Θ s) p.1.proj p.2.snd =
      fderiv ℝ ψ (lift q) (lift v) by rw [a3, hpp]] at hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
    refine isPaneField_turnedField j (ang s) (hsheet s hs) q hq (a • u + b • v)
      (by rw [map_add, map_smul, map_smul, hu, hv]; simp) ?_
    refine (bijective_fderiv_paneMap (T := T) (i := i) (lift_mem_radialDomain hq.2)).1 ?_
    simp only [map_add, map_smul]
    exact hab.symm
  · intro s hs x hx hxC
    by_cases hxR : x ∈ Lasagna.Shape.carrier T.toSphere R
    · rw [hNR s x hxR, hNR 0 x hxR]
    have hxs : x ∈ Θ s '' D.surface.carrier := ⟨x, hx, hΘC.eq_of_notMem s hxC⟩
    rw [hD.carrier_eq] at hx
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx.resolve_left hxR
    rw [hpts s hs] at hxs
    obtain ⟨_, ⟨q', hq', rfl⟩, e⟩ := hxs.resolve_left hxR
    obtain rfl : q' = q := Lasagna.LevelSheet.lift_injective (injOn_paneMap
      (lift_mem_radialDomain hq'.2) (lift_mem_radialDomain hq.2) e)
    have hw : turnWeight j q' = 0 := by
      by_contra hw
      refine hxC (.inr (mem_image_of_mem _ (mem_image_of_mem _
        ⟨⟨hGQ 0 h0 hq, hq.2⟩, ?_, ?_⟩))) <;> by_contra hlt <;> refine hw ?_
      · rw [turnWeight, heightCutoff_eq_zero (not_le.1 hlt).le, zero_mul]
      · rw [turnWeight, heightCutoff_eq_zero (not_le.1 hlt).le, mul_zero]
    change N s (ψ (lift q')) = N 0 (ψ (lift q'))
    rw [hNq s hs q' hq', hNq 0 h0 q' hq]
    simp [turnedField, hw]

include hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD' in
/-- **The ends of a family of equations are isotopic**, whatever the turns of their fields. -/
theorem isIsotopicRel_of_stages (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = levelRadius 2 0 • q) : D.IsIsotopicRel D' := by
  obtain ⟨C, Θ, N, -, hCO, hΘ, hc, hf, hN, hN0, hN1, hNt, hNC⟩ :=
    exists_paneMove hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD'
  refine D.isIsotopicRel_of_family D' (fun _ p _ => (hb p).trans (hb' p).symm) hΘ
    (fun x hx => mem_ball_zero_iff.2 (norm_mem_of_mem_image_paneBox (hCO hx)).2)
    (fun _ => disjoint_left.2 fun x hx ⟨p, hp, e⟩ => ?_) hc hf N hN hN0 hN1 hNt
    fun t ht x hx => ?_
  · have h1 := (norm_mem_of_mem_image_paneBox (hCO hx)).1
    rw [← e, hb, levelRadius_two_zero, norm_smul] at h1
    have := mem_closedBall_zero_iff.1 hp
    norm_num at *
    linarith
  · obtain ⟨X, _, _, _, _, _, oX, f, ν, -, -, -, -, -, -, hcar, hbd, -⟩ :=
      D.surface.exists_parametrization'
    refine hNC t ht x (hcar ▸ image_subset_range f _ (hbd ▸ hx)) fun hxC => ?_
    have hn := norm_mem_of_mem_image_paneBox (hCO hxC)
    rw [D.boundary_eq'] at hx
    rcases hx with ⟨p, -, rfl⟩ | hx
    · rw [show ‖Lasagna.Ball.standard.sphereMap p‖ = 1 from norm_eq_of_mem_sphere p] at hn
      exact hn.2.false
    · obtain ⟨⟨⟩, p, -, rfl⟩ := mem_iUnion.1 hx
      rw [show (D.ball ()).sphereMap p = levelRadius 2 0 • (p : E4) from hb p,
        levelRadius_two_zero, norm_smul, norm_eq_of_mem_sphere] at hn
      norm_num at hn

include hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD' in
/-- The ends of a family of equations have one map. -/
theorem totalMap_eq_of_stages (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = levelRadius 2 0 • q) {S : Type} [CommRing S] {M : ℕ}
    (A : Lasagna.Theory.{0} S M) : A.totalMap D = A.totalMap D' := by
  have key := isIsotopicRel_of_stages hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD' hb hb'
  refine DirectSum.linearMap_ext S fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Lasagna.Theory.totalMap_of]
  exact (A.evaluate_isotopic' D D' key _ _).symm

include hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD' in
/-- **A dot off the box stays**: dotted at one point off the box, the ends of a family of
equations have one map. -/
theorem dotMap_eq_of_stages (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = levelRadius 2 0 • q) {S : Type} [CommRing S] {M : ℕ}
    (A : Lasagna.Theory.{0} S M)
    {F F' : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ => K) K'}
    (hF : D.IsDottedOn F) (hF' : D'.IsDottedOn F')
    (hcentre : (F.ball none).toFun 0 = (F'.ball none).toFun 0)
    (hoff : (F.ball none).toFun 0 ∉ paneMap T i '' paneBox j h)
    {p : ℤ × ℤ} (x : A.space Lasagna.roundUnknot p) : A.dotMap F x = A.dotMap F' x := by
  obtain ⟨C, Θ, N, hC, hCO, hΘ, hc, hf, hN, hN0, hN1, hNt, hNC⟩ :=
    exists_paneMove hP hι hh hR hdis hG hG0 hG1 hsheet hmove hD hD'
  have hx : (F.ball none).toFun 0 ∈ D.surface.carrier \ D.surface.boundary :=
    Lasagna.DotSlide.centre_mem hF
  obtain ⟨F₁, hF₁, hF₁C, hF₁0, -⟩ :=
    D.exists_isDottedOn hx.1 hx.2 hC.isClosed.isOpen_compl fun h' => hoff (hCO h')
  set dot := F₁.ball none
  -- off the support the two surfaces are one
  have hfixed : ∀ t, ∀ y ∉ C, Θ t y = y := fun t y hy => hΘ.eq_of_notMem t hy
  have hoff' : ∀ t y, Θ t y ∉ C → Θ t y = y := fun t y hy =>
    (hΘ.bijective t).1 (hfixed t _ hy)
  have hd1 : ∀ y ∉ C, fderiv ℝ (Θ 1) y = ContinuousLinearMap.id ℝ E4 := fun y hy => by
    rw [Filter.EventuallyEq.fderiv_eq (f := id) ((hC.isClosed.isOpen_compl.mem_nhds hy :
      Cᶜ ∈ 𝓝 y) |> fun hn => eventually_of_mem hn fun z hz => hfixed 1 z hz), fderiv_id]
  have hcar : ∀ y ∉ C, y ∈ D'.surface.carrier ↔ y ∈ D.surface.carrier := fun y hy => by
    rw [← hc]
    exact ⟨fun ⟨z, hz, e⟩ => (hoff' 1 z (e ▸ hy)).symm.trans e ▸ hz,
      fun hy' => ⟨y, hy', hfixed 1 y hy⟩⟩
  have hfr : ∀ q ∈ D.surface.frames, q.1.proj ∉ C → q ∈ D'.surface.frames := fun q hq hy => by
    refine hf.subset ⟨q, hq, ?_⟩
    have hpp : q.2.proj = q.1.proj := by
      obtain ⟨X, _, _, _, _, _, oX, f, ν, -, -, -, -, -, -, -, -, hfr, -⟩ :=
        D.surface.exists_parametrization'
      rw [hfr] at hq
      obtain ⟨a, b, -, rfl⟩ := hq
      rfl
    simp only [Prod.map, Lasagna.tangentMap_euclidean_apply, hpp, hd1 _ hy]
    exact Prod.ext (Bundle.TotalSpace.ext (hfixed 1 _ hy) HEq.rfl)
      (Bundle.TotalSpace.ext
        (show Θ 1 q.2.proj = q.2.proj from hpp.symm ▸ hfixed 1 _ hy) HEq.rfl)
  have hnor : ∀ v ∈ D.surface.normal, v.proj ∉ C → v ∈ D'.surface.normal := by
    rw [hN0, hN1]
    rintro _ ⟨y, hy, rfl⟩ hyC
    refine ⟨y, (hcar y hyC).2 hy, ?_⟩
    simp only [hNC 1 (by simp) y hy hyC]
  -- the same dot on the last surface
  have hballs : ∀ u, (D'.ball u).image = (D.ball u).image := fun u =>
    image_congr fun q _ => (hb' q).trans (hb q).symm
  have hfree : dot.image ⊆ Lasagna.DotSlide.freeRegion D' := fun y hy => by
    refine ⟨F₁.image_subset' none hy, fun h' => ?_⟩
    obtain ⟨u, hu⟩ := mem_iUnion.1 h'
    rw [hballs] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact disjoint_left.1 (F₁.disjoint' (by simp : (none : Option Unit) ≠ some u)) hy
      ⟨q, hq, hF₁.ball_eq u hq⟩
  have hdotC : ∀ q : sphere (0 : E4) 1, dot.sphereMap q ∉ C := fun q =>
    hF₁C (mem_image_of_mem _ (sphere_subset_closedBall q.2))
  obtain ⟨h1, h2, h3⟩ := F₁.crosses' none
  have hcross : D'.surface.Crosses dot Lasagna.roundUnknot := by
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · refine Eq.trans ?_ h1
      ext y
      constructor <;> rintro ⟨hy, q, rfl⟩
      · exact ⟨hF₁.carrier.superset ⟨(hcar _ (hdotC q)).1 hy,
          dot.sphereMap_notMem_image_ball q⟩, q, rfl⟩
      · exact ⟨(hcar _ (hdotC q)).2 (hF₁.carrier.subset hy).1, q, rfl⟩
    · obtain ⟨a, ha, hm⟩ := h2 v hv
      exact ⟨a, ha, hfr _ (hF₁.frames.subset hm).1 (hdotC v.proj)⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hnor _ (hF₁.normal.subset (h3 (mem_image_of_mem _ hv))).1 (hdotC v.proj)
  obtain ⟨F₂, hF₂, hF₂0, hF₂s⟩ := D'.exists_isDottedOn_of_crosses dot hfree (by
    rw [← hF₁.inter]
    ext y
    exact ⟨fun ⟨hy, hy'⟩ => ⟨hy, (hcar y (hF₁C hy)).1 hy'⟩,
      fun ⟨hy, hy'⟩ => ⟨hy, (hcar y (hF₁C hy)).2 hy'⟩⟩) hcross
  -- the dotted diagrams are isotopic
  rw [← A.dotMap_eq_of_slide hF hF₁ isPreconnected_singleton (singleton_subset_iff.2 hx) rfl
      hF₁0 x,
    ← A.dotMap_eq_of_slide hF' hF₂ isPreconnected_singleton
      (singleton_subset_iff.2 (Lasagna.DotSlide.centre_mem hF')) rfl
      (show (F₂.ball none).toFun 0 ∈ _ by
        rw [hF₂0, mem_singleton_iff, ← hcentre]; exact hF₁0) x]
  have hopen : ∀ {y}, y ∈ C → y ∉ dot.toFun '' Metric.ball 0 1 := fun hy h' =>
    hF₁C (image_mono ball_subset_closedBall h') hy
  have hstay : ∀ t y, Θ t y ∈ dot.toFun '' Metric.ball 0 1 ↔
      y ∈ dot.toFun '' Metric.ball 0 1 := fun t y => by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rwa [hoff' t y fun hC' => hopen hC' h'] at h'
    · rwa [hfixed t y fun hC' => hopen hC' h']
  have key : F₁.IsIsotopicRel F₂ := by
    refine F₁.isIsotopicRel_of_family F₂ ?_ hΘ
      (fun y hy => mem_ball_zero_iff.2 (norm_mem_of_mem_image_paneBox (hCO hy)).2) ?_ ?_ ?_ N
      (hN.mono fun q hq => ⟨hq.1, image_mono (hF₁.carrier.le.trans sdiff_subset) hq.2⟩) ?_ ?_
      (fun t ht q hq => hNt t ht q (hF₁.frames.subset hq).1) ?_
    · rintro (_ | ⟨⟩) q hq
      · rw [hF₂0]
      · rw [hF₂s, hF₁.ball_eq () hq, hb, hb']
    · rintro (_ | ⟨⟩) <;> refine disjoint_left.2 fun y hy hy' => ?_
      · exact hF₁C hy' hy
      · obtain ⟨q, hq, rfl⟩ := hy'
        have h1 := (norm_mem_of_mem_image_paneBox (hCO hy)).1
        rw [hF₁.ball_eq () hq, hb, levelRadius_two_zero, norm_smul] at h1
        have := mem_closedBall_zero_iff.1 hq
        norm_num at *
        linarith
    · rw [hF₁.carrier, hF₂.carrier, hF₂0, ← hc]
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hz, fun h' => hzb ((hstay 1 z).1 h')⟩
      · rintro ⟨⟨z, hz, rfl⟩, hzb⟩
        exact mem_image_of_mem _ ⟨hz, fun h' => hzb ((hstay 1 z).2 h')⟩
    · rw [hF₁.frames, hF₂.frames, hF₂0, ← hf]
      ext y
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h' => hzb ((hstay 1 _).1 h')⟩
      · rintro ⟨⟨z, hz, rfl⟩, hzb⟩
        exact ⟨z, ⟨hz, fun h' => hzb ((hstay 1 _).2 h')⟩, rfl⟩
    · rw [hF₁.normal, hF₁.carrier, hN0]
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hzb⟩
        exact ⟨z, ⟨hz, hzb⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, hzb⟩
    · rw [hF₂.normal, hF₂.carrier, hF₂0, hN1]
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hzb⟩
        exact ⟨z, ⟨hz, hzb⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, hzb⟩
    · intro t ht y hy
      rw [F₁.boundary_eq'] at hy
      rcases hy with ⟨q, hq, rfl⟩ | hy
      · have hm := (F₁.crosses_standard'.1.superset (mem_image_of_mem _ hq)).1
        refine hNC t ht _ (hF₁.carrier.subset hm).1 fun h' => ?_
        have := (norm_mem_of_mem_image_paneBox (hCO h')).2
        rw [show ‖Lasagna.Ball.standard.sphereMap q‖ = 1 from norm_eq_of_mem_sphere q] at this
        exact lt_irrefl _ this
      · obtain ⟨b, hy⟩ := mem_iUnion.1 hy
        obtain ⟨hm, -⟩ := (F₁.inter_image' b).superset hy
        refine hNC t ht y (hF₁.carrier.subset hm).1 fun h' => ?_
        obtain ⟨q, -, rfl⟩ := hy
        rcases b with _ | ⟨⟩
        · exact hdotC q h'
        · have h1 := (norm_mem_of_mem_image_paneBox (hCO h')).1
          rw [show (F₁.ball (some ())).sphereMap q = levelRadius 2 0 • (q : E4) from
            (hF₁.ball_eq () (sphere_subset_closedBall q.2)).trans (hb q),
            levelRadius_two_zero, norm_smul, norm_eq_of_mem_sphere] at h1
          norm_num at h1
  refine DirectSum.linearMap_ext S fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Lasagna.Theory.dotMap_of]
  exact (A.evaluate_isotopic' F₁ F₂ key _ _).symm

end Stages

end FoamCat.KirbyColour

end
