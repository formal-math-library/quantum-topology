import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerExits
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerLoops
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerGeometry
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueShift
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualFace
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Recolour
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Outside
import Canon.Lemmas.CombinatorialMap.Homology

/-!
# The exits of a dual graph with a loop round a vertex

A small loop round a vertex, cut at the darts there into arcs, leaves a polygon straight at the
two ends of every arc.  So the dual graph with the loop has straight exits at the sides: on every
side the old one, before it the start of an arc where the side starts at the vertex and behind it
the end of an arc where it ends there.

## Main definitions and results

* `BordismPresentation.StringNets.cornerExits`: the exits at a side.
* `BordismPresentation.StringNets.IsCornerHeight`: shrunk polygons that hold the graph.
* `BordismPresentation.StringNets.exists_cornerFamily`: the exits of a dual graph with a loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The exits `g` of the sides with the exits `s` before them at sides from `p` and the exits `e`
after them at sides to `p`. -/
noncomputable def cornerExits (p : V) {n : ℕ} (s g e : D → RimExit n) (d : D) :
    List (RimExit n) :=
  (bif startsAt (M := M) p d then [s d] else []) ++
    ([g d] ++ (bif startsAt (M := M) p ((M.rot⁻¹ * M.flip) d) then [e d] else []))

/-- The members of the exits at a side. -/
theorem mem_cornerExits {p : V} {n : ℕ} {s g e : D → RimExit n} {d : D} {c : RimExit n} :
    c ∈ cornerExits (M := M) p s g e d ↔
      (M.vert d = p ∧ c = s d) ∨ c = g d ∨ (M.vert (M.flip d) = p ∧ c = e d) := by
  rw [_root_.StringNet.vert_flip_eq_vert_next]
  by_cases h : M.vert d = p <;> by_cases h' : M.vert ((M.rot⁻¹ * M.flip) d) = p <;>
    simp only [cornerExits, startsAt, h, h', decide_true, decide_false, cond_true, cond_false,
      true_and, false_and, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
      false_or]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}

/-- The high points of a cone are in the shrunk polygon. -/
theorem cell_sideCone_mem_faceDisc {d : D} {z : ℂ} (hz : z ∈ coneTriangle) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (h : η ≤ z.im) :
    Δ.cell (M.face d) (sideCone base d z) ∈ faceDisc Δ η (M.face d) '' unitSquare := by
  obtain ⟨w, hw, e⟩ := (sideCone_mem_shrunk_iff (base := base) (d := d) hz hη).1.2 h
  exact ⟨w, hw, congrArg (Δ.cell (M.face d)) e⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {p : V} {h : ℂ → S} {time place span : D → ℝ} {arc : D → ℝ → ℂ}

/-- **An edge along an arc of a loop round a vertex leaves straight at both ends**, also when the
edge starts and ends inside the arc. -/
theorem IsCornerLoop.exists_arc_exits (H : IsCornerLoop Δ p h time place span arc)
    (G : GraphData C S) (i : Fin G.numEdges) {x : D} (hx : M.vert x = p) {α β : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (hβ : β ∈ Ioc (0 : ℝ) 1)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, α + u * span x ≤ 1 →
      G.edge i (α + u * span x) = Δ.cell (M.face x) (arc x u))
    (hi' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ β - u * span x →
      G.edge i (β - u * span x) = Δ.cell (M.face x) (arc x (1 - u))) :
    ∃ s e : RimExit G.numEdges,
      IsRimExit Δ G x s ∧ IsRimExit Δ G (M.flip (M.rot x)) e ∧
      (s.germ = (i, false) ∧ s.place = place x ∧ s.time = 1 - α) ∧
      (e.germ = (i, true) ∧ e.place = 1 - place (M.rot x) ∧ e.time = β) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (∀ u ∈ Icc (0 : ℝ) 1,
          arc x u ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare ∨
            (∃ r ∈ Icc (0 : ℝ) s.len,
              arc x u = sideCone base x ((s.place : ℂ) + r • s.dir)) ∨
            ∃ r ∈ Icc (0 : ℝ) e.len,
              arc x u = sideCone base (M.flip (M.rot x)) ((e.place : ℂ) + r • e.dir)) ∧
        (β = α + span x → 1 - (s.time - η / s.dir.im) < e.time - η / e.dir.im ∧
          G.edge i '' Icc (1 - (s.time - η / s.dir.im)) (e.time - η / e.dir.im) ⊆
            faceDisc Δ η (M.face x) '' unitSquare ∩ Δ.cell (M.face x) '' (arc x '' Icc 0 1)) ∧
        (β = α + span x - 1 →
          G.germ s.germ '' Icc 0 (s.time - η / s.dir.im) ⊆
            faceDisc Δ η (M.face x) '' unitSquare ∩ Δ.cell (M.face x) '' (arc x '' Icc 0 1) ∧
          G.germ e.germ '' Icc 0 (e.time - η / e.dir.im) ⊆
            faceDisc Δ η (M.face x) '' unitSquare ∩
              Δ.cell (M.face x) '' (arc x '' Icc 0 1)) := by
  obtain ⟨δ₁, hδ₁, v, hv, hstart⟩ := H.arc_start x hx
  obtain ⟨δ₂, hδ₂, w, hw, hend⟩ := H.arc_end x hx
  obtain ⟨hs0, hs1⟩ := H.span_mem x hx
  obtain ⟨δ, hδ, hδle, hδα, hδβ⟩ : ∃ δ > 0, (δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 / 4) ∧
      δ * span x ≤ 1 - α ∧ δ * span x ≤ β := by
    have hαβ : 0 < min (1 - α) β / span x := div_pos (lt_min (by linarith [hα.2]) hβ.1) hs0
    refine ⟨min (min δ₁ δ₂) (min (1 / 4) (min (1 - α) β / span x)),
      lt_min (lt_min hδ₁ hδ₂) (lt_min (by norm_num) hαβ),
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _)⟩, ?_⟩
    have := (le_div_iff₀ hs0).1 ((min_le_right (min δ₁ δ₂) _).trans
      (min_le_right (1 / 4) (min (1 - α) β / span x)))
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  have := Fintype.ofFinite D
  have hface : M.face (M.flip (M.rot x)) = M.face x := CombinatorialMapB.face_flip_rot M x
  have hrot : M.vert (M.rot x) = p := (CombinatorialMapB.vert_rot_eq M x).trans hx
  have hdiv : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) (δ * span x) → r / span x ∈ Icc (0 : ℝ) δ := fun hr =>
    ⟨div_nonneg hr.1 hs0.le, (div_le_iff₀ hs0).2 hr.2⟩
  have hsmul : ∀ (r : ℝ) (z : ℂ), r • ((span x)⁻¹ • z) = (r / span x) • z := fun r z => by
    rw [smul_smul, div_eq_mul_inv]
  have him : ∀ {z : ℂ}, 0 < z.im → 0 < ((span x)⁻¹ • z).im := fun hz => by
    simpa using mul_pos (inv_pos.2 hs0) hz
  have hle : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) (δ * span x) → r / span x * span x ≤ δ * span x :=
    fun hr => by rw [div_mul_cancel₀ _ hs0.ne']; exact hr.2
  set s : RimExit G.numEdges :=
    ⟨(i, false), place x, 1 - α, δ * span x, (span x)⁻¹ • v⟩ with hsdef
  set e : RimExit G.numEdges :=
    ⟨(i, true), 1 - place (M.rot x), β, δ * span x, (span x)⁻¹ • w⟩ with hedef
  have hS : IsRimExit Δ G x s :=
    { pos := mul_pos hδ hs0
      le_time := hδα
      time_le := by show 1 - α ≤ 1; linarith [hα.1]
      place_mem := ⟨(H.place_mem x hx).1, (H.place_mem x hx).2.trans (by norm_num)⟩
      im_pos := him hv
      mem_triangle := fun r hr => by
        rw [hsmul]
        exact (hstart _ ⟨(hdiv hr).1, (hdiv hr).2.trans hδle.1⟩).1
      germ_eq := fun r hr => by
        obtain ⟨h1, h2⟩ := hdiv hr
        rw [hsmul, ← (hstart _ ⟨h1, h2.trans hδle.1⟩).2, ← hi _ ⟨h1, by linarith [hδle.2.2]⟩
          (by linarith [hle hr])]
        simp only [hsdef, GraphData.germ, cond_false, div_mul_cancel₀ _ hs0.ne']
        congr 1
        ring }
  have hE : IsRimExit Δ G (M.flip (M.rot x)) e :=
    { pos := mul_pos hδ hs0
      le_time := hδβ
      time_le := hβ.2
      place_mem := by
        obtain ⟨a, b⟩ := H.place_mem _ hrot
        constructor <;> simp only [hedef] <;> linarith
      im_pos := him hw
      mem_triangle := fun r hr => by
        rw [hsmul]
        exact (hend _ ⟨(hdiv hr).1, (hdiv hr).2.trans hδle.2.1⟩).1
      germ_eq := fun r hr => by
        obtain ⟨h1, h2⟩ := hdiv hr
        rw [hsmul, hface, ← (hend _ ⟨h1, h2.trans hδle.2.1⟩).2,
          ← hi' _ ⟨h1, by linarith [hδle.2.2]⟩ (by linarith [hle hr])]
        simp only [hedef, GraphData.germ, cond_true, div_mul_cancel₀ _ hs0.ne'] }
  refine ⟨s, e, hS, hE, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  -- the middle of the arc keeps away from the rim
  have hK : IsCompact (arc x '' Icc δ (1 - δ)) := isCompact_Icc.image_of_continuousOn
    ((H.continuousOn_arc x hx).mono (Icc_subset_Icc hδ.le (by linarith)))
  have hKo : arc x '' Icc δ (1 - δ) ⊆ openUnitSquare :=
    image_subset_iff.2 fun u hu => H.arc_mem x hx u ⟨hδ.trans_le hu.1, by linarith [hu.2]⟩
  have hsmall : ∀ z : ℂ, 0 < z.im → ∀ᶠ η in 𝓝[>] (0 : ℝ), η / z.im < δ := fun z _ =>
    nhdsWithin_le_nhds ((show Continuous fun η : ℝ => η / z.im by fun_prop).continuousAt
      |>.preimage_mem_nhds (Iio_mem_nhds (by simpa using hδ)))
  filter_upwards [eventually_inner Δ (M.face x) hK hKo, hsmall v hv, hsmall w hw,
    self_mem_nhdsWithin] with η ⟨hη4, hin, _, _⟩ hηv hηw (hη : 0 < η)
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη, by linarith [hη4.2]⟩
  have hmid : ∀ u ∈ Icc δ (1 - δ),
      arc x u ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare := fun u hu => by
    obtain ⟨z, hz, hze⟩ := hin ⟨_, mem_image_of_mem _ hu, rfl⟩
    exact ⟨z, hz, Δ.cell_injOn _
      (homothety_mem_openUnitSquare ⟨by linarith [hη4.2], by linarith⟩
        (openUnitSquare_subset hz)) (hKo (mem_image_of_mem _ hu)) hze⟩
  have hzv : η / s.dir.im = η / v.im * span x := by simp [hsdef]; field_simp
  have hzw : η / e.dir.im = η / w.im * span x := by simp [hedef]; field_simp
  have hin : ∀ u, η / v.im ≤ u → η / w.im ≤ 1 - u →
      Δ.cell (M.face x) (arc x u) ∈ faceDisc Δ η (M.face x) '' unitSquare ∩
        Δ.cell (M.face x) '' (arc x '' Icc 0 1) := fun u hu1 hu2 => by
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_nonneg hη.le hv.le).trans hu1, by linarith [div_nonneg hη.le hw.le]⟩
    refine ⟨?_, mem_image_of_mem _ (mem_image_of_mem _ hu)⟩
    rcases le_total u δ with h1 | h1
    · obtain ⟨ht, he⟩ := hstart u ⟨hu.1, h1.trans hδle.1⟩
      rw [he]
      exact cell_sideCone_mem_faceDisc ht hη2 (by simpa using (div_le_iff₀ hv).1 hu1)
    rcases le_total u (1 - δ) with h2 | h2
    · obtain ⟨z, hz, hze⟩ := hmid u ⟨h1, h2⟩
      exact ⟨z, openUnitSquare_subset hz, congrArg (Δ.cell (M.face x)) hze⟩
    · obtain ⟨ht, he⟩ := hend (1 - u) ⟨by linarith [hu.2], by linarith [hδle.2.1]⟩
      rw [sub_sub_cancel] at he
      rw [he, ← hface]
      exact cell_sideCone_mem_faceDisc ht hη2 (by simpa using (div_le_iff₀ hw).1 hu2)
  refine ⟨fun u hu => ?_, fun hαβ => ⟨?_, ?_⟩, fun hαβ => ⟨?_, ?_⟩⟩
  · rcases le_total u δ with h1 | h1
    · refine .inr (.inl ⟨u * span x, ⟨mul_nonneg hu.1 hs0.le, ?_⟩, ?_⟩)
      · exact mul_le_mul_of_nonneg_right h1 hs0.le
      · rw [(hstart u ⟨hu.1, h1.trans hδle.1⟩).2, hsdef]
        simp only [hsmul, mul_div_cancel_right₀ _ hs0.ne']
    rcases le_total u (1 - δ) with h2 | h2
    · exact .inl (hmid u ⟨h1, h2⟩)
    · refine .inr (.inr ⟨(1 - u) * span x, ⟨mul_nonneg (by linarith [hu.2]) hs0.le,
        mul_le_mul_of_nonneg_right (by linarith) hs0.le⟩, ?_⟩)
      have := (hend (1 - u) ⟨by linarith [hu.2], by linarith [hδle.2.1]⟩).2
      rw [sub_sub_cancel] at this
      rw [this, hedef]
      simp only [hsmul, mul_div_cancel_right₀ _ hs0.ne']
  · show 1 - (1 - α - η / s.dir.im) < β - η / e.dir.im
    rw [hzv, hzw, hαβ]
    nlinarith [hδle.2.2]
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    replace ht1 : 1 - (1 - α - η / v.im * span x) ≤ t := hzv ▸ ht1
    replace ht2 : t ≤ α + span x - η / w.im * span x := hαβ ▸ hzw ▸ ht2
    obtain ⟨u, rfl⟩ : ∃ u, t = α + u * span x :=
      ⟨(t - α) / span x, by rw [div_mul_cancel₀ _ hs0.ne']; ring⟩
    have hu1 : η / v.im ≤ u := le_of_mul_le_mul_right (by linarith) hs0
    have hu2 : η / w.im ≤ 1 - u :=
      le_of_mul_le_mul_right (by rw [sub_mul, one_mul]; linarith) hs0
    have hu : u ≤ 1 := by linarith [div_nonneg hη.le hw.le]
    rw [hi u ⟨(div_nonneg hη.le hv.le).trans hu1, hu⟩ (by nlinarith [hβ.2])]
    exact hin u hu1 hu2
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    replace ht2 : t ≤ 1 - α - η / v.im * span x := hzv ▸ ht2
    obtain ⟨u, hu⟩ : ∃ u, 1 - t = α + u * span x :=
      ⟨(1 - t - α) / span x, by rw [div_mul_cancel₀ _ hs0.ne']; ring⟩
    have hu1 : η / v.im ≤ u := le_of_mul_le_mul_right (by linarith) hs0
    have hu2 : η / w.im ≤ 1 - u := le_of_mul_le_mul_right
      (by rw [sub_mul, one_mul]; nlinarith [mul_le_mul_of_nonneg_right hηw.le hs0.le]) hs0
    show G.edge i (1 - t) ∈ _
    rw [hu, hi u ⟨(div_nonneg hη.le hv.le).trans hu1, by linarith [div_nonneg hη.le hw.le]⟩
      (by linarith)]
    exact hin u hu1 hu2
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    replace ht2 : t ≤ β - η / w.im * span x := hzw ▸ ht2
    obtain ⟨u, rfl⟩ : ∃ u, t = β - u * span x :=
      ⟨(β - t) / span x, by rw [div_mul_cancel₀ _ hs0.ne']; ring⟩
    have hu2 : η / w.im ≤ u := le_of_mul_le_mul_right (by linarith) hs0
    have hu1 : η / v.im ≤ 1 - u := le_of_mul_le_mul_right
      (by rw [sub_mul, one_mul]; nlinarith [mul_le_mul_of_nonneg_right hηv.le hs0.le]) hs0
    show G.edge i (β - u * span x) ∈ _
    rw [hi' u ⟨(div_nonneg hη.le hw.le).trans hu2, by linarith [div_nonneg hη.le hv.le]⟩ ht1]
    exact hin (1 - u) hu1 (by linarith)

/-- The polygons shrunk by the height `η` hold a graph with a loop round `p`, which starts at the
time `t₀`, up to its exits `s`, `g` and `e`: the other edges from their vertices, the arcs on which
the loop does not start, and both ways from its start on the arc on which it starts. -/
structure IsCornerHeight (Δ : CellDecomposition σ M base) (p : V) (time span : D → ℝ)
    (arc : D → ℝ → ℂ) (t₀ : ℝ) (G : GraphData C S) (s g e : D → RimExit G.numEdges) (η : ℝ) :
    Prop where
  germ_subset : ∀ d, G.germ (g d).germ '' Icc 0 ((g d).time - η / (g d).dir.im) ⊆
    faceDisc Δ η (M.face d) '' unitSquare
  arc_subset : ∀ d x, (M.rot⁻¹ * M.flip) d = x → M.vert x = p →
    (∀ t ∈ Ioo (0 : ℝ) (span x), Int.fract (time x + t) ≠ t₀) →
      1 - ((s x).time - η / (s x).dir.im) < (e d).time - η / (e d).dir.im ∧
      G.edge (s x).germ.1 '' Icc (1 - ((s x).time - η / (s x).dir.im))
        ((e d).time - η / (e d).dir.im) ⊆
          faceDisc Δ η (M.face d) '' unitSquare ∩ Δ.cell (M.face d) '' (arc x '' Icc 0 1)
  start_subset : ∀ d x, (M.rot⁻¹ * M.flip) d = x → M.vert x = p →
    (∃ t ∈ Ioo (0 : ℝ) (span x), Int.fract (time x + t) = t₀) →
      G.germ (s x).germ '' Icc 0 ((s x).time - η / (s x).dir.im) ⊆
        faceDisc Δ η (M.face d) '' unitSquare ∩ Δ.cell (M.face d) '' (arc x '' Icc 0 1) ∧
      G.germ (e d).germ '' Icc 0 ((e d).time - η / (e d).dir.im) ⊆
        faceDisc Δ η (M.face d) '' unitSquare ∩ Δ.cell (M.face d) '' (arc x '' Icc 0 1)

variable [PivotalCategoryB C] [T2Space S] {o : _root_.StringNet.Orientation M} {U : Set S}
  {G : ColouredGraph C σ U} {vf : F ≃ Fin G.numVertices} {ve : E ≃ Fin G.numEdges}
  {pl tm ln : D → ℝ} {dr : D → ℂ}

omit [PivotalCategoryB C] [T2Space S] in
/-- **Shrunk polygons hold the half-edges of a dual graph up to their exits.** -/
theorem IsExitFamily.eventually_germ_subset
    (H : IsExitFamily Δ o G.toGraphData vf ve pl tm ln dr) (d : D) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      G.germ (ve (M.edge d), o.1 d) '' Icc 0 (tm d - η / (dr d).im) ⊆
        faceDisc Δ η (M.face d) '' unitSquare := by
  have h1 := H.exit d
  set a := (ve (M.edge d), o.1 d)
  set Y := G.germ a '' Icc 0 (tm d - ln d) with hY
  have hYc : IsCompact Y := by
    refine isCompact_Icc.image_of_continuousOn ?_
    have hI : Icc (0 : ℝ) (tm d - ln d) ⊆ Icc 0 1 :=
      Icc_subset_Icc le_rfl (by linarith [h1.pos, h1.time_lt])
    unfold GraphData.germ
    refine (continuousOn_graph_edge G a.1).comp ?_ fun x hx => ?_
    · cases a.2 <;> simp <;> fun_prop
    · cases a.2 <;> simp <;> constructor <;> linarith [(hI hx).1, (hI hx).2]
  have hYo : Y ⊆ Δ.cell (M.face d) '' openUnitSquare :=
    image_subset_iff.2 fun x hx => h1.mem_cell x ⟨hx.1, by linarith [hx.2, h1.pos]⟩
  set K := invFunOn (Δ.cell (M.face d)) openUnitSquare '' Y with hK
  have hKc : IsCompact K := hYc.image_of_continuousOn
    ((continuousOn_invFunOn_isPlaneChart (isPlaneChart_cell Δ _)).mono hYo)
  have hKo : K ⊆ openUnitSquare := image_subset_iff.2 fun y hy => invFunOn_mem (hYo hy)
  filter_upwards [eventually_inner Δ (M.face d) hKc hKo] with η ⟨hη4, hin, _, _⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x (tm d - ln d) with h2 | h2
  · have hy : G.germ a x ∈ Y := ⟨x, ⟨hx.1, h2⟩, rfl⟩
    refine image_mono openUnitSquare_subset (hin ⟨_, mem_image_of_mem _ hy, ?_⟩)
    exact invFunOn_eq (hYo hy)
  · have hr : tm d - x ∈ Icc (0 : ℝ) (ln d) :=
      ⟨by linarith [hx.2, div_nonneg hη4.1.le h1.im_pos.le], by linarith⟩
    have hg := h1.germ_eq _ hr
    rw [sub_sub_cancel] at hg
    rw [hg]
    refine cell_sideCone_mem_faceDisc (h1.mem_triangle _ hr) ⟨hη4.1, by linarith [hη4.2]⟩ ?_
    simpa using (div_le_iff₀ h1.im_pos).1 (by linarith [hx.2] : η / (dr d).im ≤ tm d - x)

/-- **The exits of a dual graph with a loop round a vertex**, which may start anywhere on its
circle. -/
theorem exists_cornerFamily (H : IsExitFamily Δ o G.toGraphData vf ve pl tm ln dr)
    (Hc : IsCornerLoop Δ p h time place span arc) (hG : Disjoint G.support (h '' unitSquare))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (A : C) :
    ∃ (s g e : D → RimExit (G.numEdges + 1)) (η₀ : ℝ),
      IsRimFamily Δ (loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A)
        (cornerExits (M := M) p s g e) η₀ ∧
      (∀ d, (s d).germ = (Fin.last _, false) ∧
        (g d).germ = ((ve (M.edge d)).castSucc, o.1 d) ∧ (e d).germ = (Fin.last _, true)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), IsCornerHeight Δ p time span arc t₀
        (loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A) s g e η := by
  classical
  have := Fintype.ofFinite D
  set γ := shiftPath (h ∘ rim) t₀ with hγ
  set G' := loopData G.toGraphData γ A with hG'
  set α : D → ℝ := fun x => Int.fract (time x - t₀) with hαdef
  -- the time of the end of an arc
  set β : D → ℝ := fun x => if α x + span x ≤ 1 then α x + span x else α x + span x - 1 with hβdef
  have hα : ∀ x, α x ∈ Ico (0 : ℝ) 1 := fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hβ : ∀ x, M.vert x = p → β x ∈ Ioc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := Hc.span_mem x hx
    simp only [hβdef]
    split_ifs with h
    · exact ⟨by linarith [(hα x).1], h⟩
    · exact ⟨by linarith, by linarith [(hα x).2]⟩
  have hβα : ∀ x, M.vert x = p →
      (∀ t ∈ Ioo (0 : ℝ) (span x), Int.fract (time x + t) ≠ t₀) → β x = α x + span x :=
    fun x hx hne => if_pos (by
      by_contra hlt
      refine hne (1 - α x) ⟨by linarith [(hα x).2], by linarith⟩ ?_
      rw [fract_add_one_sub_fract, Int.fract_eq_self.2 ht₀])
  have hβα' : ∀ x, M.vert x = p → ∀ t ∈ Ioo (0 : ℝ) (span x), Int.fract (time x + t) = t₀ →
      β x = α x + span x - 1 := fun x hx t ht e => if_neg (by
    have h1 : α x = Int.fract (1 - t) := Int.fract_eq_fract.2 ⟨⌊time x + t⌋ - 1, by
      rw [← e, Int.fract]; push_cast; ring⟩
    rw [h1, Int.fract_eq_self.2 ⟨by linarith [ht.2, (Hc.span_mem x hx).2], by linarith [ht.1]⟩]
    linarith [ht.2])
  have hγarc : ∀ x, M.vert x = p → ∀ u ∈ Icc (0 : ℝ) 1,
      γ (α x + u * span x) = Δ.cell (M.face x) (arc x u) := fun x hx u hu => by
    rw [Hc.cell_arc x hx u hu, hγ, shiftPath, comp_apply,
      show α x + u * span x + t₀ = time x + u * span x +
        ((-⌊time x - t₀⌋ : ℤ) : ℝ) by simp only [hαdef, Int.fract]; push_cast; ring,
      Int.fract_add_intCast]
  have hγarc' : ∀ x, M.vert x = p → ∀ u ∈ Icc (0 : ℝ) 1,
      γ (β x - u * span x) = Δ.cell (M.face x) (arc x (1 - u)) := fun x hx u hu => by
    rw [← hγarc x hx _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    simp only [hβdef]
    split_ifs with h
    · congr 1
      ring
    · simp only [hγ, shiftPath]
      rw [← Int.fract_add_one]
      congr 2
      ring
  have hαrot : ∀ x, M.vert x = p →
      α (M.rot x) = β x ∨ (β x = 1 ∧ α (M.rot x) = 0) := fun x hx => by
    have e : α (M.rot x) = Int.fract (α x + span x) := by
      refine Int.fract_eq_fract.2
        ⟨⌊time x - t₀⌋ - ⌊time x + span x⌋, ?_⟩
      rw [← Hc.time_rot x hx]
      simp only [hαdef, Int.fract]
      push_cast
      ring
    have e' : Int.fract (α x + span x) = Int.fract (β x) := by
      simp only [hβdef]
      split_ifs
      · rfl
      · rw [Int.fract_sub_one]
    rcases (hβ x hx).2.lt_or_eq with h1 | h1
    · exact .inl ((e.trans e').trans (Int.fract_eq_self.2 ⟨(hβ x hx).1.le, h1⟩))
    · exact .inr ⟨h1, by rw [e, e', h1, Int.fract_one]⟩
  -- the arcs
  have hloop : ∀ t, G'.edge (Fin.last _) t = γ t := fun t => by simp [G']
  let P : D → RimExit (G.numEdges + 1) → RimExit (G.numEdges + 1) → ℝ → Prop := fun x s e η =>
    (∀ u ∈ Icc (0 : ℝ) 1,
      arc x u ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare ∨
        (∃ r ∈ Icc (0 : ℝ) s.len, arc x u = sideCone base x ((s.place : ℂ) + r • s.dir)) ∨
        ∃ r ∈ Icc (0 : ℝ) e.len,
          arc x u = sideCone base (M.flip (M.rot x)) ((e.place : ℂ) + r • e.dir)) ∧
    (β x = α x + span x → 1 - (s.time - η / s.dir.im) < e.time - η / e.dir.im ∧
      γ '' Icc (1 - (s.time - η / s.dir.im)) (e.time - η / e.dir.im) ⊆
        faceDisc Δ η (M.face x) '' unitSquare ∩ Δ.cell (M.face x) '' (arc x '' Icc 0 1)) ∧
    (β x = α x + span x - 1 →
      G'.germ s.germ '' Icc 0 (s.time - η / s.dir.im) ⊆
        faceDisc Δ η (M.face x) '' unitSquare ∩ Δ.cell (M.face x) '' (arc x '' Icc 0 1) ∧
      G'.germ e.germ '' Icc 0 (e.time - η / e.dir.im) ⊆
        faceDisc Δ η (M.face x) '' unitSquare ∩ Δ.cell (M.face x) '' (arc x '' Icc 0 1))
  have harcs : ∀ x, ∃ s e : RimExit (G.numEdges + 1),
      (s.germ = (Fin.last _, false) ∧ e.germ = (Fin.last _, true)) ∧ (M.vert x = p →
        IsRimExit Δ G' x s ∧ IsRimExit Δ G' (M.flip (M.rot x)) e ∧
        (s.place = place x ∧ s.time = 1 - α x) ∧
        (e.place = 1 - place (M.rot x) ∧ e.time = β x) ∧
        ∀ᶠ η in 𝓝[>] (0 : ℝ), P x s e η) := fun x => by
    by_cases hx : M.vert x = p
    · obtain ⟨s, e, hS, hE, ⟨s1, s2, s3⟩, ⟨e1, e2, e3⟩, hev⟩ :=
        Hc.exists_arc_exits G' (Fin.last _) hx (hα x) (hβ x hx)
          (fun u hu _ => (hloop _).trans (hγarc x hx u hu))
          fun u hu _ => (hloop _).trans (hγarc' x hx u hu)
      refine ⟨s, e, ⟨s1, e1⟩, fun _ => ⟨hS, hE, ⟨s2, s3⟩, ⟨e2, e3⟩, ?_⟩⟩
      rwa [show G'.edge (Fin.last _) = γ from funext hloop] at hev
    · exact ⟨⟨(Fin.last _, false), 0, 0, 0, 0⟩, ⟨(Fin.last _, true), 0, 0, 0, 0⟩, ⟨rfl, rfl⟩,
        fun h => absurd h hx⟩
  choose s e' hgerm harcs using harcs
  obtain ⟨η₁, hη₁, ln', H', hmargin⟩ := exists_margin H
  set g : D → RimExit (G.numEdges + 1) :=
    fun d => ⟨((ve (M.edge d)).castSucc, o.1 d), pl d, tm d, ln' d, dr d⟩ with hgdef
  set e : D → RimExit (G.numEdges + 1) := fun d => e' ((M.rot⁻¹ * M.flip) d) with hedef
  have hggerm : ∀ d, G'.germ (g d).germ = G.germ (ve (M.edge d), o.1 d) := fun d =>
    germ_castSucc G.toGraphData γ A (ve (M.edge d), o.1 d)
  have hnext : ∀ d, M.vert (M.flip d) = p → M.vert ((M.rot⁻¹ * M.flip) d) = p ∧
      M.flip (M.rot ((M.rot⁻¹ * M.flip) d)) = d ∧ M.rot ((M.rot⁻¹ * M.flip) d) = M.flip d :=
    fun d hd => ⟨(_root_.StringNet.vert_flip_eq_vert_next M d).symm.trans hd,
      by simp [M.flip_flip], by simp⟩
  -- the loop stays nearer to the vertex
  have hray : ∀ d, M.vert d = p → place d < pl d := fun d hd => by
    have h1 := H'.exit d
    by_contra hle
    rw [not_lt] at hle
    have hr0 := (Hc.place_mem d hd).1
    set r := pl d / place d with hrdef
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h1.place_mem.1.le hr0.le, (div_le_one hr0).2 hle⟩
    have hray := Hc.ray d hd r ⟨hr.1, hr.2.trans (by norm_num)⟩
    rw [hrdef, mul_div_cancel₀ _ hr0.ne'] at hray
    have hin : Δ.arc d (pl d) ∈ h '' unitSquare := by
      rw [hray]
      refine mem_image_of_mem h (isPiece_unitSquare.convex.lineMap_mem
        (interior_subset squareCentre_mem_interior)
        (RimLoop.rim_mem (Ioo_subset_Icc_self (Hc.time_mem_Ioo hd))) hr)
    have hsupp : Δ.arc d (pl d) ∈ G.support := by
      rw [← cell_sideCone_real Δ d (Ioo_subset_Icc_self h1.place_mem)]
      have e0 := h1.germ_eq 0 ⟨le_rfl, h1.pos.le⟩
      rw [zero_smul, add_zero, sub_zero] at e0
      rw [← e0]
      refine .inr (mem_iUnion.2 ⟨ve (M.edge d), cond (o.1 d) (tm d) (1 - tm d), ?_, rfl⟩)
      cases o.1 d <;> simp <;> constructor <;> linarith [h1.pos, h1.le_time, h1.time_lt]
    exact disjoint_left.1 hG hsupp hin
  have hflip : ∀ d, M.vert (M.flip d) = p → pl d < 1 - place (M.flip d) := fun d hd => by
    linarith [hray _ hd, (H'.flip d).2.1]
  have harcη : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, M.vert x = p → P x (s x) (e' x) η :=
    eventually_all.2 fun x => by
      by_cases hx : M.vert x = p
      · exact ((harcs x hx).2.2.2.2).mono fun η h _ => h
      · exact Eventually.of_forall fun η h => absurd h hx
  obtain ⟨η₀, hη₀, hη₀1, hη₀arc⟩ : ∃ η₀, η₀ ∈ Ioo (0 : ℝ) (1 / 4) ∧ η₀ < η₁ ∧ _ := by
    obtain ⟨η₀, ha, hb⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT hη₁.1) harcη).exists
    exact ⟨η₀, ⟨ha.1, ha.2.trans hη₁.2⟩, ha.2, hb⟩
  refine ⟨s, g, e, η₀, ⟨hη₀, fun d c hc => ?_, fun d => ?_, fun d c hc => ?_,
      fun f z hz hzs => ?_⟩, fun d => ⟨(hgerm d).1, rfl, (hgerm _).2⟩, ?_⟩
  · rcases mem_cornerExits.1 hc with ⟨hd, rfl⟩ | rfl | ⟨hd, rfl⟩
    · exact (harcs d hd).1
    · have h1 := H'.exit d
      exact ⟨h1.pos, h1.le_time, h1.time_lt.le, h1.place_mem, h1.im_pos, h1.mem_triangle,
        fun r hr => by rw [hggerm]; exact h1.germ_eq r hr⟩
    · obtain ⟨hx, hfl, -⟩ := hnext d hd
      have := (harcs _ hx).2.1
      rwa [hfl] at this
  · have hb : ∀ b : Bool, ∀ c : RimExit (G.numEdges + 1), ∀ a ∈ (bif b then [c] else []),
        b = true ∧ a = c := fun b c a ha => by cases b <;> simp_all
    have hst : ∀ d, startsAt (M := M) p d = true → M.vert d = p := fun d h => by
      simpa [startsAt] using h
    have hs : ∀ d, M.vert d = p → (s d).place = place d := fun d hd => (harcs d hd).2.2.1.1
    have he : ∀ d, M.vert (M.flip d) = p → (e d).place = 1 - place (M.flip d) := fun d hd => by
      obtain ⟨hx, -, hr⟩ := hnext d hd
      rw [← hr]
      exact (harcs _ hx).2.2.2.1.1
    have hend : ∀ a ∈ (bif startsAt (M := M) p ((M.rot⁻¹ * M.flip) d) then [e d] else []),
        pl d < a.place := fun a ha => by
      obtain ⟨h1, rfl⟩ := hb _ _ a ha
      have h2 := (_root_.StringNet.vert_flip_eq_vert_next M d).trans (hst _ h1)
      rw [he d h2]
      exact hflip d h2
    refine List.pairwise_append.2 ⟨by cases startsAt (M := M) p d <;> simp,
      List.pairwise_append.2 ⟨by simp, by
        cases startsAt (M := M) p ((M.rot⁻¹ * M.flip) d) <;> simp,
        fun a ha b hb' => ?_⟩, fun a ha b hb' => ?_⟩
    · obtain rfl := List.mem_singleton.1 ha
      exact hend b hb'
    · obtain ⟨h1, rfl⟩ := hb _ _ a ha
      have h2 := hray d (hst _ h1)
      rw [hs d (hst _ h1)]
      rcases List.mem_append.1 hb' with hb' | hb'
      · obtain rfl := List.mem_singleton.1 hb'
        exact h2
      · exact h2.trans (hend b hb')
  · have hEnd : IsLoopEnd G' (Fin.last G.numEdges, true) ∧
        IsLoopEnd G' (Fin.last G.numEdges, false) := by
      have key : ∀ b : Bool, IsLoopEnd G' (Fin.last G.numEdges, b) := fun b =>
        ⟨Fin.last _, by simp [G', GraphData.ends], by simp [G'], by simp [G', castLine]⟩
      exact ⟨key _, key _⟩
    rcases mem_cornerExits.1 hc with ⟨hd, rfl⟩ | rfl | ⟨hd, rfl⟩
    · have hd' : M.vert (M.flip (M.flip d)) = p := by rwa [M.flip_flip]
      obtain ⟨hx, -, hr⟩ := hnext (M.flip d) hd'
      rw [M.flip_flip] at hr
      obtain ⟨-, -, -, ⟨e2, e3⟩, -⟩ := harcs _ hx
      obtain ⟨-, -, ⟨s2, s3⟩, -, -⟩ := harcs d hd
      refine ⟨e (M.flip d), mem_cornerExits.2 (.inr (.inr ⟨hd', rfl⟩)), ?_, ?_, ?_⟩
      · show (e' _).place = _
        rw [e2, hr, s2]
      · show (e' _).germ = _
        rw [(hgerm _).2, (hgerm d).1]
        rfl
      · show (e' _).time = _ ∨ _ ∧ (e' _).time = _ ∧ _
        rcases hαrot _ hx with hrot | ⟨hone, hrot⟩ <;> rw [hr] at hrot
        · exact .inl (by rw [e3, s3, hrot]; ring)
        · exact .inr ⟨by rw [s3, hrot]; ring, by rw [e3, hone],
            by rw [(hgerm d).1]; exact hEnd.2⟩
    · obtain ⟨h1, h2, -⟩ := H'.flip d
      refine ⟨g (M.flip d), mem_cornerExits.2 (.inr (.inl rfl)), h2, ?_, .inl h1⟩
      have he : M.edge (M.flip d) = M.edge d := (M.edge_eq_iff _ _).2 (.inr (by rw [M.flip_flip]))
      simp [hgdef, he, o.2]
    · obtain ⟨hx, -, hr⟩ := hnext d hd
      obtain ⟨-, -, -, ⟨e2, e3⟩, -⟩ := harcs _ hx
      obtain ⟨-, -, ⟨s2, s3⟩, -, -⟩ := harcs (M.flip d) hd
      refine ⟨s (M.flip d), mem_cornerExits.2 (.inl ⟨hd, rfl⟩), ?_, ?_, ?_⟩
      · show _ = 1 - (e' _).place
        rw [e2, hr, s2, sub_sub_cancel]
      · show _ = ((e' _).germ.1, !(e' _).germ.2)
        rw [(hgerm _).2, (hgerm (M.flip d)).1]
        rfl
      · show _ = 1 - (e' _).time ∨ (e' _).time = 1 ∧ _ ∧ IsLoopEnd G' (e' _).germ
        rcases hαrot _ hx with hrot | ⟨hone, hrot⟩ <;> rw [hr] at hrot
        · exact .inl (by rw [e3, s3, hrot])
        · exact .inr ⟨by rw [e3, hone], by rw [s3, hrot]; ring,
            by rw [(hgerm _).2]; exact hEnd.1⟩
  · rw [support_loopData] at hzs
    rcases hzs with hzs | ⟨t, ht, hte⟩
    · rcases hmargin f z hz hzs with ⟨y, hy, rfl⟩ | ⟨d, hd, r, hr, he⟩
      · exact .inl (shrunk_subset hη₀.1 hη₀1 (by linarith [hη₁.2])
          (mem_image_of_mem _ (openUnitSquare_subset hy)))
      · exact .inr ⟨d, hd, g d, mem_cornerExits.2 (.inr (.inl rfl)), r, hr, he⟩
    · obtain ⟨x, hx, hfx, u, hu, rfl⟩ := Hc.cover f z hz (by
        rw [← hte, hγ, shiftPath, comp_apply]
        exact mem_image_of_mem h (mem_image_of_mem rim
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
      rcases (hη₀arc x hx).1 u hu with hu' | ⟨r, hr, he⟩ | ⟨r, hr, he⟩
      · exact .inl hu'
      · exact .inr ⟨x, hfx, s x, mem_cornerExits.2 (.inl ⟨hx, rfl⟩), r, hr, he⟩
      · have hx' : (M.rot⁻¹ * M.flip) (M.flip (M.rot x)) = x := by simp [M.flip_flip]
        have hv : M.vert (M.flip (M.flip (M.rot x))) = p := by
          rw [M.flip_flip]; exact (CombinatorialMapB.vert_rot_eq M x).trans hx
        refine .inr ⟨M.flip (M.rot x), ?_, e (M.flip (M.rot x)),
          mem_cornerExits.2 (.inr (.inr ⟨hv, rfl⟩)), r, ?_⟩
        · rw [CombinatorialMapB.face_flip_rot, hfx]
        · simp only [hedef, hx']
          exact ⟨hr, he⟩
  · filter_upwards [eventually_all.2 fun d => H'.eventually_germ_subset d, harcη] with η hg ha
    have hfl : ∀ {d x}, (M.rot⁻¹ * M.flip) d = x → M.flip (M.rot x) = d ∧ M.face x = M.face d := by
      rintro d _ rfl
      have h1 : M.flip (M.rot ((M.rot⁻¹ * M.flip) d)) = d := by simp [M.flip_flip]
      exact ⟨h1, by rw [← CombinatorialMapB.face_flip_rot M ((M.rot⁻¹ * M.flip) d), h1]⟩
    refine ⟨fun d => by rw [hggerm]; exact hg d, fun d x hd hx hne => ?_,
      fun d x hd hx ⟨t, ht, e⟩ => ?_⟩
    · have := (ha x hx).2.1 (hβα x hx hne)
      rw [← (hfl hd).2, (hgerm x).1, show G'.edge (Fin.last _, false).1 = γ from funext hloop]
      subst hd
      exact this
    · have := (ha x hx).2.2 (hβα' x hx t ht e)
      rw [← (hfl hd).2]
      subst hd
      exact this

end BordismPresentation.StringNets
