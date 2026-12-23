import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerBand
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualBand

/-!
# Graphs with straight exits at the sides

A graph that near the rims of the polygons consists of finitely many straight exits, several on a
side, each running through the side or meeting its partner in the vertex of a loop, is parallel
strands in every band of small height.

## Main definitions and results

* `BordismPresentation.StringNets.RimExit`, `IsRimFamily`: the exits of a graph.
* `BordismPresentation.StringNets.IsRimFamily.eventually_isBandValue`: the bands.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- A straight end of a half-edge at a side, read in the cone over the side. -/
structure RimExit (n : ℕ) where
  /-- The half-edge, running to the side. -/
  germ : Fin n × Bool
  /-- The place on the side. -/
  place : ℝ
  /-- The time of the half-edge on the side. -/
  time : ℝ
  /-- The time the straight piece takes. -/
  len : ℝ
  /-- The direction back from the side. -/
  dir : ℂ

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The exit `c` lies at the side of `d`. -/
structure IsRimExit (Δ : CellDecomposition σ M base) (G : GraphData C S) (d : D)
    (c : RimExit G.numEdges) : Prop where
  pos : 0 < c.len
  le_time : c.len ≤ c.time
  time_le : c.time ≤ 1
  place_mem : c.place ∈ Ioo (0 : ℝ) 1
  im_pos : 0 < c.dir.im
  mem_triangle : ∀ x ∈ Icc (0 : ℝ) c.len, (c.place : ℂ) + x • c.dir ∈ coneTriangle
  germ_eq : ∀ x ∈ Icc (0 : ℝ) c.len, G.germ c.germ (c.time - x) =
    Δ.cell (M.face d) (sideCone base d ((c.place : ℂ) + x • c.dir))

variable [PivotalCategoryB C]

/-- The half-edge `a` of a loop ends at its vertex, which is coloured by the coevaluation. -/
def IsLoopEnd (G : GraphData C S) (a : Fin G.numEdges × Bool) : Prop :=
  ∃ (v : Fin G.numVertices) (he : G.ends v = [(G.colour a.1, true), (G.colour a.1, false)]),
    G.halfEdges v = [(a.1, true), (a.1, false)] ∧
      G.vertexColour v ≫ castLine he = turnOn (G.colour a.1, true)

/-- Near the rims of the polygons the graph consists of the exits `K`, listed along the sides;
each runs on through the side or ends there at the vertex of a loop. -/
structure IsRimFamily (Δ : CellDecomposition σ M base) (G : GraphData C S)
    (K : D → List (RimExit G.numEdges)) (η₀ : ℝ) : Prop where
  mem : η₀ ∈ Ioo (0 : ℝ) (1 / 4)
  exit : ∀ d, ∀ c ∈ K d, IsRimExit Δ G d c
  sorted : ∀ d, (K d).Pairwise fun c c' => c.place < c'.place
  flip : ∀ d, ∀ c ∈ K d, ∃ c' ∈ K (M.flip d), c'.place = 1 - c.place ∧
    c'.germ = (c.germ.1, !c.germ.2) ∧
      (c'.time = 1 - c.time ∨ (c.time = 1 ∧ c'.time = 1 ∧ IsLoopEnd G c.germ))
  margin : ∀ f, ∀ z ∈ unitSquare, Δ.cell f z ∈ G.support →
    z ∈ AffineMap.homothety squareCentre (1 - 2 * η₀) '' openUnitSquare ∨
      ∃ d, M.face d = f ∧ ∃ c ∈ K d, ∃ x ∈ Icc (0 : ℝ) c.len,
        z = sideCone base d ((c.place : ℂ) + x • c.dir)

/-- Members of a list sorted by place with the same place are equal. -/
theorem rimExit_ext {n : ℕ} {l : List (RimExit n)}
    (hl : l.Pairwise fun c c' => c.place < c'.place) {c c' : RimExit n} (hc : c ∈ l) (hc' : c' ∈ l)
    (h : c.place = c'.place) : c = c' := by
  by_contra hne
  exact (List.Pairwise.forall_of_forall_of_flip
    (R := fun a b : RimExit n => a ≠ b → a.place ≠ b.place) (fun x _ hx => absurd rfl hx)
    (hl.imp fun hab _ => hab.ne) (hl.imp fun hab _ => hab.ne') hc hc') hne h

/-- The abscissa in the square of the band of height `η` of the abscissa `u`. -/
noncomputable def bandAbscissa (η u : ℝ) : ℝ :=
  (u - 2 * η) / (1 - 4 * η)

/-- The two straight pieces of the exit `c` and its partner `c'` in the band of height `η` stay
strictly between the abscissae `a` and `b`. -/
structure IsInSlab {n : ℕ} (c c' : RimExit n) (η a b : ℝ) : Prop where
  place : bandAbscissa η c.place ∈ Ioo a b
  top : bandAbscissa η (c.place + η / c.dir.im * c.dir.re) ∈ Ioo a b
  bottom : bandAbscissa η (c.place - η / c'.dir.im * c'.dir.re) ∈ Ioo a b

/-- The point at the abscissa `u` of a band in the square of the slab from `a` to `b`. -/
noncomputable def slabPoint (η a b u y : ℝ) : ℂ :=
  ⟨(bandAbscissa η u - a) / (b - a), y⟩

/-- In the band the segments from the middle point to the top and to the bottom are the two
straight pieces. -/
theorem bandAffine_slab {η a b : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hab : a < b) (p : ℝ) {v : ℂ}
    (hv : v.im ≠ 0) (r : ℝ) :
    bandAffine η (stretchRe (b - a) a (((1 - r : ℝ) : ℂ) * slabPoint η a b p (1 / 2) +
        (r : ℂ) * slabPoint η a b (p + η / v.im * v.re) 1)) = (p : ℂ) + (r * (η / v.im)) • v ∧
      bandAffine η (stretchRe (b - a) a (((1 - r : ℝ) : ℂ) * slabPoint η a b p (1 / 2) +
        (r : ℂ) * slabPoint η a b (p - η / v.im * v.re) 0)) = (p : ℂ) - (r * (η / v.im)) • v := by
  have h4 : 1 - 4 * η ≠ 0 := by linarith [hη.2]
  have hab' : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have key : ∀ x y : ℝ, a + (b - a) * ((1 - r) * ((bandAbscissa η x - a) / (b - a)) +
      r * ((bandAbscissa η y - a) / (b - a))) =
        (1 - r) * bandAbscissa η x + r * bandAbscissa η y := fun x y => by
    field_simp
    ring
  have key' : ∀ x y : ℝ, 2 * η + (1 - 4 * η) *
      ((1 - r) * bandAbscissa η x + r * bandAbscissa η y) = (1 - r) * x + r * y := fun x y => by
    simp only [bandAbscissa, div_eq_mul_inv]
    linear_combination ((1 - r) * (x - 2 * η) + r * (y - 2 * η)) * mul_inv_cancel₀ h4
  simp only [slabPoint, stretchRe_apply, bandAffine_apply]
  constructor <;> apply Complex.ext <;> simp [key, key'] <;>
    first | ring1 | (field_simp; ring1)

variable [T2Space S] {U : Set S} {Δ : CellDecomposition σ M base} {G : ColouredGraph C σ U}
  {K : D → List (RimExit G.numEdges)} {η₀ η : ℝ}

omit [T2Space S] in
/-- In a slab with one exit the graph consists of its two straight pieces. -/
theorem IsRimFamily.slab_cover (H : IsRimFamily Δ G.toGraphData K η₀)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hη₀ : η < η₀) {d : D} {c c' : RimExit G.numEdges}
    (hc : c ∈ K d) (hc' : c' ∈ K (M.flip d)) (hp : c'.place = 1 - c.place) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hin : IsInSlab c c' η a b)
    (hother : ∀ e ∈ K d, ∀ e' ∈ K (M.flip d), e'.place = 1 - e.place → e ≠ c →
      IsInSlab e e' η 0 a ∨ IsInSlab e e' η b 1)
    {z : ℂ} (hz : z ∈ unitSquare)
    (hzs : bandDisc Δ η d (stretchRe (b - a) a z) ∈ G.support) :
    (z ∈ segment ℝ (slabPoint η a b c.place (1 / 2))
        (slabPoint η a b (c.place + η / c.dir.im * c.dir.re) 1) ∧
      ∃ x ∈ Icc (0 : ℝ) (η / c.dir.im),
        bandAffine η (stretchRe (b - a) a z) = (c.place : ℂ) + x • c.dir) ∨
    (z ∈ segment ℝ (slabPoint η a b c.place (1 / 2))
        (slabPoint η a b (c.place - η / c'.dir.im * c'.dir.re) 0) ∧
      ∃ x ∈ Icc (0 : ℝ) (η / c'.dir.im),
        bandAffine η (stretchRe (b - a) a z) = (c.place : ℂ) - x • c'.dir) := by
  have hab : a < b := hin.place.1.trans hin.place.2
  have h4 : 1 - 4 * η ≠ 0 := by linarith [hη.2]
  have hzS : stretchRe (b - a) a z ∈ unitSquare := by
    rw [stretchRe_apply]
    refine ⟨⟨?_, ?_⟩, hz.2⟩ <;> simp <;> nlinarith [hz.1.1, hz.1.2]
  have hinj : Injective fun z : ℂ => bandAffine η (stretchRe (b - a) a z) := fun x y e => by
    simp only [stretchRe_apply, bandAffine_apply, Complex.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    apply Complex.ext
    · exact mul_left_cancel₀ (sub_pos.2 hab).ne' (by
        simpa using mul_left_cancel₀ h4 (add_left_cancel e1))
    · have := mul_left_cancel₀ hη.1.ne' e2
      linarith
  have hseg : ∀ {r : ℝ} {q : ℂ}, r ∈ Icc (0 : ℝ) 1 →
      bandAffine η (stretchRe (b - a) a (((1 - r : ℝ) : ℂ) * slabPoint η a b c.place (1 / 2) +
        (r : ℂ) * q)) = bandAffine η (stretchRe (b - a) a z) →
      z ∈ segment ℝ (slabPoint η a b c.place (1 / 2)) q := fun {r q} hr e =>
    mem_segment_iff_exists.2 ⟨r, hr, hinj e⟩
  set w := bandAffine η (stretchRe (b - a) a z) with hwdef
  have hw : w ∈ edgeRhombus := bandAffine_mem hη hzS
  have hwre : bandAbscissa η w.re = a + (b - a) * z.re := by
    simp [hwdef, stretchRe_apply, bandAffine_apply, bandAbscissa, h4]
  have hwabs : |w.im| ≤ η := by
    rw [show w.im = η * (2 * z.im - 1) by simp [hwdef, stretchRe_apply, bandAffine_apply],
      abs_mul, abs_of_pos hη.1]
    exact mul_le_of_le_one_right hη.1.le (abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  -- an exit with a point here is `c`
  have honly : ∀ e ∈ K d, ∀ e' ∈ K (M.flip d), e'.place = 1 - e.place → ∀ r ∈ Icc (0 : ℝ) 1,
      (w.re = e.place + r * (η / e.dir.im * e.dir.re) ∨
        w.re = e.place - r * (η / e'.dir.im * e'.dir.re)) → e = c := by
    intro e he e' he' hee r hr hwe
    by_contra hne
    have hconv : ∀ {u u' lo hi : ℝ}, bandAbscissa η u ∈ Ioo lo hi →
        bandAbscissa η u' ∈ Ioo lo hi → bandAbscissa η (u + r * (u' - u)) ∈ Ioo lo hi := by
      intro u u' lo hi hu hu'
      have := (convex_Ioo lo hi).add_smul_sub_mem hu hu' hr
      convert this using 1
      simp only [bandAbscissa, smul_eq_mul]
      ring
    have key : ∀ {lo hi : ℝ}, IsInSlab e e' η lo hi → a + (b - a) * z.re ∈ Ioo lo hi := by
      intro lo hi hs
      rw [← hwre]
      rcases hwe with hwe | hwe <;> rw [hwe]
      · have := hconv hs.place hs.top
        rwa [add_sub_cancel_left] at this
      · have := hconv hs.place hs.bottom
        rwa [sub_sub_cancel_left, mul_neg, ← sub_eq_add_neg] at this
    rcases hother e he e' he' hee hne with hs | hs
    · nlinarith [(key hs).2, hz.1.1]
    · nlinarith [(key hs).1, hz.1.2]
  rcases le_total 0 w.im with h0 | h0
  · have htri := mem_coneTriangle hw h0
    rw [abs_of_nonneg h0] at hwabs
    have hs : Δ.cell (M.face d) (sideCone base d w) ∈ G.support := by
      rw [← edgeKite_eq_sideCone Δ d h0]; exact hzs
    rcases H.margin _ _ (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1
      (sideStart_mem d).2.2 htri).1 hs with hin' | ⟨d', hf, e, he, x, hx, hwe⟩
    · exact absurd hin' (sideCone_notMem_shrunk htri ⟨H.mem.1, by linarith [H.mem.2]⟩
        (by linarith))
    obtain ⟨rfl, hwz⟩ := eq_of_sideCone_eq hf.symm htri ((H.exit _ e he).mem_triangle x hx) hwe
    obtain ⟨e', he', hee, -, -⟩ := H.flip _ e he
    have hxe : x ≤ η / e.dir.im := by
      rw [le_div_iff₀ (H.exit _ e he).im_pos]
      simpa [hwz] using hwabs
    have hη' : 0 < η / e.dir.im := div_pos hη.1 (H.exit _ e he).im_pos
    obtain rfl := honly e he e' he' hee (x / (η / e.dir.im))
      ⟨div_nonneg hx.1 hη'.le, (div_le_one hη').2 hxe⟩
      (.inl (by simp [hwz]; rw [← mul_assoc, div_mul_cancel₀ _ hη'.ne']))
    refine .inl ⟨hseg (r := x / (η / e.dir.im)) ⟨div_nonneg hx.1 hη'.le,
      (div_le_one hη').2 hxe⟩ ?_, x, ⟨hx.1, hxe⟩, hwz⟩
    rw [(bandAffine_slab hη hab _ (H.exit _ e he).im_pos.ne' _).1,
      div_mul_cancel₀ _ hη'.ne', ← hwz]
  · have htri : 1 - w ∈ coneTriangle := by
      obtain ⟨a', b'⟩ := hw
      rw [abs_of_nonpos h0] at a' b'
      exact ⟨by simpa using h0, by simp; linarith, by simp; linarith⟩
    rw [abs_of_nonpos h0] at hwabs
    have hs : Δ.cell (M.face (M.flip d)) (sideCone base (M.flip d) (1 - w)) ∈ G.support := by
      rw [← edgeKite_eq_sideCone_flip Δ d hw h0]; exact hzs
    rcases H.margin _ _ (rimCone_mem squareCentre_mem (sideStart_mem _).1 (sideStart_mem _).2.1
      (sideStart_mem _).2.2 htri).1 hs with hin' | ⟨d', hf, e', he', x, hx, hwe⟩
    · exact absurd hin' (sideCone_notMem_shrunk htri ⟨H.mem.1, by linarith [H.mem.2]⟩
        (by simp; linarith))
    obtain ⟨rfl, hwz⟩ := eq_of_sideCone_eq hf.symm htri ((H.exit _ e' he').mem_triangle x hx) hwe
    obtain ⟨e, he, hee, -, -⟩ := H.flip _ e' he'
    rw [M.flip_flip] at he
    have hee' : e'.place = 1 - e.place := by linarith
    have hwe' : w = (e.place : ℂ) - x • e'.dir := by
      rw [hee'] at hwz
      push_cast at hwz
      linear_combination -hwz
    have hxe : x ≤ η / e'.dir.im := by
      rw [le_div_iff₀ (H.exit _ e' he').im_pos]
      simpa [hwe'] using hwabs
    have hη' : 0 < η / e'.dir.im := div_pos hη.1 (H.exit _ e' he').im_pos
    obtain rfl := honly e he e' he' hee' (x / (η / e'.dir.im))
      ⟨div_nonneg hx.1 hη'.le, (div_le_one hη').2 hxe⟩
      (.inr (by simp [hwe']; rw [← mul_assoc, div_mul_cancel₀ _ hη'.ne']))
    obtain rfl := rimExit_ext (H.sorted _) he' hc' (by rw [hee', hp])
    refine .inr ⟨hseg (r := x / (η / e'.dir.im)) ⟨div_nonneg hx.1 hη'.le,
      (div_le_one hη').2 hxe⟩ ?_, x, ⟨hx.1, hxe⟩, hwe'⟩
    rw [(bandAffine_slab hη hab _ (H.exit _ e' he').im_pos.ne' _).2,
      div_mul_cancel₀ _ hη'.ne', ← hwe']

omit [T2Space S] in
/-- **A slab of a band with one exit is a parallel strand.** -/
theorem IsRimFamily.isParallel_slab (H : IsRimFamily Δ G.toGraphData K η₀)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hη₀ : η < η₀) {d : D} {c c' : RimExit G.numEdges}
    (hc : c ∈ K d) (hc' : c' ∈ K (M.flip d)) (hp : c'.place = 1 - c.place)
    (hgerm : c'.germ = (c.germ.1, !c.germ.2))
    (ht : c'.time = 1 - c.time ∨ (c.time = 1 ∧ c'.time = 1 ∧ IsLoopEnd G.toGraphData c.germ))
    (hsl : η / c.dir.im < c.len) (hsr : η / c'.dir.im < c'.len) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hin : IsInSlab c c' η a b)
    (hother : ∀ e ∈ K d, ∀ e' ∈ K (M.flip d), e'.place = 1 - e.place → e ≠ c →
      IsInSlab e e' η 0 a ∨ IsInSlab e e' η b 1) :
    IsParallel G.toGraphData (bandDisc Δ η d ∘ stretchRe (b - a) a)
      [(G.colour c.germ.1, c.germ.2)] := by
  have h1 := H.exit d c hc
  have h2 := H.exit _ c' hc'
  have hab : a < b := hin.place.1.trans hin.place.2
  set h := bandDisc Δ η d ∘ stretchRe (b - a) a with hh
  set sl := η / c.dir.im with hsl'
  set sr := η / c'.dir.im with hsr'
  have hsl0 : 0 < sl := div_pos hη.1 h1.im_pos
  have hsr0 : 0 < sr := div_pos hη.1 h2.im_pos
  set m := slabPoint η a b c.place (1 / 2) with hm
  set q := slabPoint η a b (c.place + sl * c.dir.re) 1 with hq
  set q' := slabPoint η a b (c.place - sr * c'.dir.re) 0 with hq'
  have hhtop : ∀ r : ℝ, h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * q) =
      edgeKite Δ d ((c.place : ℂ) + (r * sl) • c.dir) := fun r =>
    congrArg (edgeKite Δ d) (bandAffine_slab hη hab _ h1.im_pos.ne' r).1
  have hhbot : ∀ r : ℝ, h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * q') =
      edgeKite Δ d ((c.place : ℂ) - (r * sr) • c'.dir) := fun r =>
    congrArg (edgeKite Δ d) (bandAffine_slab hη hab _ h2.im_pos.ne' r).2
  -- the two halves
  have hup : ∀ x ∈ Icc (0 : ℝ) c.len,
      G.germ c.germ (c.time - x) = edgeKite Δ d ((c.place : ℂ) + x • c.dir) := fun x hx => by
    rw [edgeKite_eq_sideCone Δ d (h1.mem_triangle x hx).1, h1.germ_eq x hx]
  have hdown : ∀ x ∈ Icc (0 : ℝ) c'.len,
      G.germ c'.germ (c'.time - x) = edgeKite Δ d ((c.place : ℂ) - x • c'.dir) := fun x hx => by
    have htri := h2.mem_triangle x hx
    have he : (c'.place : ℂ) + x • c'.dir = 1 - ((c.place : ℂ) - x • c'.dir) := by
      rw [hp]; push_cast; ring
    rw [he] at htri
    obtain ⟨t1, t2, t3⟩ := htri
    simp only [Complex.sub_im, Complex.one_im, Complex.sub_re, Complex.one_re] at t1 t2 t3
    have him : ((c.place : ℂ) - x • c'.dir).im ≤ 0 := by
      linarith [t1, Complex.sub_im (c.place : ℂ) (x • c'.dir)]
    have hrh : (c.place : ℂ) - x • c'.dir ∈ edgeRhombus := by
      simp only [edgeRhombus, mem_ofPred_eq, abs_of_nonpos him]
      simp only [Complex.sub_im, Complex.sub_re]
      constructor <;> linarith
    rw [edgeKite_eq_sideCone_flip Δ d hrh him, ← he, ← h2.germ_eq x hx]
  have hI : ∀ {u : ℝ}, bandAbscissa η u ∈ Ioo a b →
      (bandAbscissa η u - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := fun hu =>
    ⟨div_pos (by linarith [hu.1]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [hu.2])⟩
  have hmi : m ∈ interior unitSquare := by
    rw [interior_unitSquare]
    exact ⟨hI hin.place, by norm_num [hm, slabPoint]⟩
  have hfr : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y = 0 ∨ y = 1 →
      (⟨x, y⟩ : ℂ) ∈ frontier unitSquare := fun {x y} hx hy => by
    refine ⟨subset_closure ⟨Ioo_subset_Icc_self hx, by rcases hy with rfl | rfl <;> simp⟩, ?_⟩
    rw [interior_unitSquare]
    rintro ⟨-, c1, c2⟩
    rcases hy with rfl | rfl <;> simp at c1 c2
  have hφI : ∀ r ∈ Icc (0 : ℝ) 1, r * sl ∈ Icc (0 : ℝ) c.len ∧ r * sr ∈ Icc (0 : ℝ) c'.len :=
    fun r hr => ⟨⟨mul_nonneg hr.1 hsl0.le, (mul_le_of_le_one_left hsl0.le hr.2).trans hsl.le⟩,
      mul_nonneg hr.1 hsr0.le, (mul_le_of_le_one_left hsr0.le hr.2).trans hsr.le⟩
  have hcover : ∀ z ∈ unitSquare, h z ∈ G.support →
      (z ∈ segment ℝ m q ∧ ∃ x ∈ Icc (0 : ℝ) sl, h z = G.germ c.germ (c.time - x)) ∨
      (z ∈ segment ℝ m q' ∧ ∃ x ∈ Icc (0 : ℝ) sr, h z = G.germ c'.germ (c'.time - x)) := by
    intro z hz hzs
    rcases H.slab_cover hη hη₀ hc hc' hp ha hb hin hother hz hzs with
      ⟨hs, x, hx, hw⟩ | ⟨hs, x, hx, hw⟩
    · exact .inl ⟨hs, x, hx, (congrArg (edgeKite Δ d) hw).trans
        (hup x ⟨hx.1, hx.2.trans hsl.le⟩).symm⟩
    · exact .inr ⟨hs, x, hx, (congrArg (edgeKite Δ d) hw).trans
        (hdown x ⟨hx.1, hx.2.trans hsr.le⟩).symm⟩
  have hinner : ∀ (e : Fin G.numEdges × Bool) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      ∀ w, G.vertex w ≠ G.germ e t := by
    rintro ⟨i, _ | _⟩ t ht' w e
    · exact (G.edge_mem i (1 - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).2 ⟨w, e⟩
    · exact (G.edge_mem i t ht').2 ⟨w, e⟩
  refine IsParallel.of_turnOn (hI hin.bottom) (hI hin.top) ?_
  rcases ht with ht | ⟨hτ, hτ', v, he, hhe, hcol⟩
  · -- one strand
    have hτ1 : c.time < 1 := by linarith [h2.pos, h2.le_time]
    have hτ0 : 0 < c.time := h1.pos.trans_le h1.le_time
    have hflip : ∀ x, G.germ c'.germ (c'.time - x) = G.germ c.germ (c.time + x) := fun x => by
      rw [hgerm, ht, germ_not]; congr 1; ring
    have hsupp : G.support ∩ h '' unitSquare ⊆ h '' (segment ℝ m q ∪ segment ℝ m q') := by
      rintro _ ⟨hy, z, hz, rfl⟩
      exact mem_image_of_mem _ ((hcover z hz hy).imp And.left And.left)
    have hdis : Disjoint (range G.vertex) (h '' unitSquare) :=
      disjoint_left.2 fun y ⟨w, hw⟩ ⟨z, hz, hzy⟩ => by
        have hy : h z ∈ G.support := hzy.symm ▸ .inl ⟨w, hw⟩
        rcases hcover z hz hy with ⟨-, x, hx, e⟩ | ⟨-, x, hx, e⟩
        · refine hinner c.germ ?_ w (hw.trans (hzy.symm.trans e))
          exact ⟨by linarith [hx.2, h1.le_time], by linarith [hx.1]⟩
        · rw [hflip] at e
          refine hinner c.germ ?_ w (hw.trans (hzy.symm.trans e))
          exact ⟨by linarith [hx.1], by linarith [hx.2, h2.le_time]⟩
    cases hb' : c.germ.2
    · -- the edge runs upwards
      refine HasValue.strand c.germ.1 q' m q (fun r => 1 - c.time - (1 - r) * sr)
        (fun r => 1 - c.time + r * sl) hmi (hfr (hI hin.bottom) (.inl rfl))
        (hfr (hI hin.top) (.inr rfl)) (by simp)
        (fun x _ y _ hxy => by nlinarith) (by fun_prop) (fun r hr => ?_)
        (fun x _ y _ hxy => by nlinarith) (by fun_prop) (fun r hr => ?_)
        (fun r hr => ⟨?_, ?_⟩) (hsupp.trans (image_mono ?_)) hdis
      · have := (hφI (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2
        exact ⟨by linarith [this.2, h2.le_time], by linarith [this.1]⟩
      · have := (hφI r hr).1
        exact ⟨by linarith [this.1], by linarith [this.2, h1.le_time]⟩
      · have := hdown _ (hφI (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2
        rw [hflip] at this
        simp only [GraphData.germ, hb', cond_false] at this
        rw [show 1 - c.time - (1 - r) * sr = 1 - (c.time + (1 - r) * sr) by ring, this,
          ← hhbot (1 - r), sub_sub_cancel, add_comm]
      · have := hup _ (hφI r hr).1
        simp only [GraphData.germ, hb', cond_false] at this
        rw [show 1 - c.time + r * sl = 1 - (c.time - r * sl) by ring, this, ← hhtop r]
      · rw [segment_symm ℝ m q', union_comm]
    · -- the edge runs downwards
      refine HasValue.strand c.germ.1 q m q' (fun r => c.time - (1 - r) * sl)
        (fun r => c.time + r * sr) hmi (hfr (hI hin.top) (.inr rfl))
        (hfr (hI hin.bottom) (.inl rfl)) (by simp)
        (fun x _ y _ hxy => by nlinarith) (by fun_prop) (fun r hr => ?_)
        (fun x _ y _ hxy => by nlinarith) (by fun_prop) (fun r hr => ?_)
        (fun r hr => ⟨?_, ?_⟩) (hsupp.trans (image_mono ?_)) hdis
      · have := (hφI (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).1
        exact ⟨by linarith [this.2, h1.le_time], by linarith [this.1]⟩
      · have := (hφI r hr).2
        exact ⟨by linarith [this.1], by linarith [this.2, h2.le_time]⟩
      · have := hup _ (hφI (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).1
        simp only [GraphData.germ, hb', cond_true] at this
        rw [this, ← hhtop (1 - r), sub_sub_cancel, add_comm]
      · have := hdown _ (hφI r hr).2
        rw [hflip] at this
        simp only [GraphData.germ, hb', cond_true] at this
        rw [this, ← hhbot r]
      · rw [segment_symm ℝ m q]
  · -- the vertex of a loop
    obtain ⟨hsrc, htgt⟩ : G.source c.germ.1 = v ∧ G.target c.germ.1 = v :=
      ⟨by simpa using (G.mem_halfEdges v (c.germ.1, true)).1 (by simp [hhe]),
        by simpa using (G.mem_halfEdges v (c.germ.1, false)).1 (by simp [hhe])⟩
    have hend : ∀ bb : Bool, G.germ (c.germ.1, bb) 1 = G.vertex v := fun bb => by
      cases bb
      · simp [GraphData.germ, G.edge_zero, hsrc]
      · simp [GraphData.germ, G.edge_one, htgt]
    have hstart : ∀ bb : Bool, G.germ (c.germ.1, bb) 0 = G.vertex v := fun bb => by
      rw [← hend (!bb), germ_not]; simp
    have hvm : G.vertex v = h m := by
      have := hhtop 0
      simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero] at this
      have e0 := hup 0 ⟨le_rfl, h1.pos.le⟩
      rw [sub_zero, hτ] at e0
      rw [this, ← e0]
      exact (hend c.germ.2).symm
    -- a half-edge leaving the vertex is one of the two pieces
    have htop : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 → G.germ (c.germ.1, !c.germ.2) (r * sl) =
        h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * q) := fun r hr => by
      rw [hhtop, ← hup _ (hφI r hr).1, hτ, germ_not]
    have hbot : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 → G.germ (c.germ.1, c.germ.2) (r * sr) =
        h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * q') := fun r hr => by
      rw [hhbot, ← hdown _ (hφI r hr).2, hτ', hgerm, germ_not, sub_sub_cancel]
    have hψ : ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {bb : Bool} {z : ℂ},
        (∀ r ∈ Icc (0 : ℝ) 1, G.germ (c.germ.1, bb) (r * s) =
          h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * z)) →
        ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
          MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
            G.germ (c.germ.1, bb) (ψ r) = h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * z) :=
      fun {s} hs hs1 {bb z} hg => ⟨fun r => r * s, zero_mul _,
        fun x _ y _ hxy => mul_lt_mul_of_pos_right hxy hs, by fun_prop,
        fun r hr => ⟨mul_nonneg hr.1 hs.le, mul_le_one₀ hr.2 hs.le hs1⟩, hg⟩
    have hsl1 : sl ≤ 1 := hsl.le.trans (h1.le_time.trans h1.time_le)
    have hsr1 : sr ≤ 1 := hsr.le.trans (h2.le_time.trans h2.time_le)
    have hvone : ∀ w, G.vertex w ∈ h '' unitSquare → w = v := by
      rintro w ⟨z, hz, hzw⟩
      refine G.vertex_injective ?_
      have key : ∀ {e : Fin G.numEdges × Bool} {x : ℝ}, e.1 = c.germ.1 → x < 1 → 0 ≤ x →
          h z = G.germ e (1 - x) → G.vertex w = G.vertex v := fun {e x} he1 hx1 hx0 hze => by
        obtain ⟨i, bb⟩ := e
        dsimp only at he1
        subst he1
        rcases hx0.eq_or_lt with rfl | hx0
        · rw [← hzw, hze, sub_zero, hend]
        · exact absurd (hzw.symm.trans hze) (hinner _ ⟨by linarith, by linarith⟩ w)
      rcases hcover z hz (hzw ▸ .inl ⟨w, rfl⟩) with ⟨-, x, hx, e⟩ | ⟨-, x, hx, e⟩
      · exact key rfl (by linarith [hx.2, h1.le_time, h1.time_le]) hx.1 (hτ ▸ e)
      · exact key (by rw [hgerm]) (by linarith [hx.2, h2.le_time, h2.time_le]) hx.1 (hτ' ▸ e)
    have hedge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G.edge i t ∈ h '' unitSquare →
        G.edge i t ∈ h '' segment ℝ m q ∨ G.edge i t ∈ h '' segment ℝ m q' := by
      rintro i t ht' ⟨z, hz, hze⟩
      rw [← hze]
      exact (hcover z hz (hze ▸ .inr (mem_iUnion.2 ⟨i, t, ht', rfl⟩))).imp
        (fun hs => mem_image_of_mem _ hs.1) fun hs => mem_image_of_mem _ hs.1
    set qs : Bool → ℂ := fun bb => cond (bb == c.germ.2) q' q with hqs
    have hstar : G.IsStar h unitSquare v m [qs true, qs false] := by
      refine ⟨hmi, fun z hz => ?_, by simp [hhe], hvm, fun i e z hi hiz => ?_, hvone,
        fun i t ht' hmem => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, hqs] at hz
        rcases hz with rfl | rfl <;> cases c.germ.2 <;> simp <;>
          first | exact hfr (hI hin.top) (.inr rfl) | exact hfr (hI hin.bottom) (.inl rfl)
      · rw [hhe] at hi
        have hval : ∀ bb : Bool, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧
            ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
              G.germ (c.germ.1, bb) (ψ r) =
                h (((1 - r : ℝ) : ℂ) * m + (r : ℂ) * qs bb) := fun bb => by
          rcases eq_or_ne bb c.germ.2 with rfl | hne
          · simp only [hqs, beq_self_eq_true, cond_true]
            exact hψ hsr0 hsr1 hbot
          · obtain rfl : bb = !c.germ.2 := by
              revert hne; cases bb <;> cases c.germ.2 <;> simp
            simp only [hqs, Bool.not_beq_self, cond_false]
            exact hψ hsl0 hsl1 htop
        match i, hi, hiz with
        | 0, hi, hiz =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hiz
          subst hi hiz
          exact hval true
        | 1, hi, hiz =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi hiz
          subst hi hiz
          exact hval false
      · rcases hedge i t ht' hmem with hs | hs
        · exact ⟨qs (!c.germ.2), by cases c.germ.2 <;> simp, by simpa [hqs] using hs⟩
        · exact ⟨qs c.germ.2, by cases c.germ.2 <;> simp, by simpa [hqs] using hs⟩
    have hv' := HasValue.vertex (L := [⟨qs true, (G.colour c.germ.1, true)⟩,
      ⟨qs false, (G.colour c.germ.1, false)⟩]) v m he hstar
    rw [hcol] at hv'
    revert hv'
    rw [hqs]
    cases c.germ.2 <;> exact id

/-- **Two neighbouring slabs.** -/
theorem IsParallel.glue {U' : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U' h) {a c b : ℝ}
    (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) {T₁ T₂ : List (C × Bool)}
    (H₁ : IsParallel G.toGraphData (h ∘ stretchRe (c - a) a) T₁)
    (H₂ : IsParallel G.toGraphData (h ∘ stretchRe (b - c) c) T₂) :
    IsParallel G.toGraphData (h ∘ stretchRe (b - a) a) (T₁ ++ T₂) := by
  have hba : 0 < b - a := by linarith
  have hd' : IsEmbeddedDisc σ U' (h ∘ stretchRe (b - a) a) :=
    isEmbeddedDisc_comp_affine hd _ (by rwa [det_stretchRe]) fun z hz => by
      rw [stretchRe_apply]
      refine ⟨⟨?_, ?_⟩, hz.2⟩ <;> simp <;> nlinarith [hz.1.1, hz.1.2]
  have hx1 : (c - a) / (b - a) < 1 := (div_lt_one hba).2 (by linarith)
  have e₁ : (stretchRe (b - a) a : ℂ → ℂ) ∘ stretchRe ((c - a) / (b - a)) 0 =
      stretchRe (c - a) a := funext fun z => by
    simp only [comp_apply, stretchRe_apply]
    apply Complex.ext <;> simp
    field_simp
  have e₂ : (stretchRe (b - a) a : ℂ → ℂ) ∘
      stretchRe (1 - (c - a) / (b - a)) ((c - a) / (b - a)) = stretchRe (b - c) c :=
    funext fun z => by
      simp only [comp_apply, stretchRe_apply]
      apply Complex.ext <;> simp
      field_simp
      ring
  exact IsParallel.hcomp G hd' (div_pos (by linarith) hba) hx1
    (by rwa [comp_assoc, e₁]) (by rwa [comp_assoc, e₂])

/-- **In a low band a graph with straight exits is parallel strands.** -/
theorem IsRimFamily.eventually_isBandValue (H : IsRimFamily Δ G.toGraphData K η₀) (d : D)
    (hne : K d ≠ []) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsBandValue G.toGraphData (bandDisc Δ η d)
      (oppositeLine ((K d).map fun c => (G.colour c.germ.1, c.germ.2)))
      ((K d).map fun c => (G.colour c.germ.1, c.germ.2))
      (linePairing.cup (oppositeLine ((K d).map fun c => (G.colour c.germ.1, c.germ.2)))) := by
  classical
  let Z : Finset ℝ := insert 0 (insert 1 (((K d).toFinset ×ˢ (K d).toFinset).image
    fun q => (q.1.place + q.2.place) / 2))
  have hlen : ∀ e, ∀ c ∈ K e, ∀ᶠ η in 𝓝[>] (0 : ℝ), η / c.dir.im < c.len := fun e c hc =>
    nhdsWithin_le_nhds ((show Continuous fun η : ℝ => η / c.dir.im by fun_prop).continuousAt
      |>.preimage_mem_nhds (Iio_mem_nhds (by simpa using (H.exit e c hc).pos)))
  have hslab : ∀ e ∈ (K d).toFinset, ∀ e' ∈ (K (M.flip d)).toFinset, ∀ lo ∈ Z, ∀ hi ∈ Z,
      ∀ᶠ η in 𝓝[>] (0 : ℝ), lo < e.place → e.place < hi → IsInSlab e e' η lo hi := by
    intro e _ e' _ lo _ hi _
    by_cases h : lo < e.place ∧ e.place < hi
    · have key : ∀ f : ℝ → ℝ, Continuous f → f 0 = e.place →
          ∀ᶠ η in 𝓝[>] (0 : ℝ), bandAbscissa η (f η) ∈ Ioo lo hi := fun f hf h0 =>
        nhdsWithin_le_nhds ((((hf.sub (continuous_const.mul continuous_id)).continuousAt).div
          (g := fun η => 1 - 4 * η) (by fun_prop) (by norm_num)).preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by simpa [h0] using h)))
      filter_upwards [key (fun _ => e.place) continuous_const rfl,
        key (fun η => e.place + η / e.dir.im * e.dir.re) (by fun_prop) (by simp),
        key (fun η => e.place - η / e'.dir.im * e'.dir.re) (by fun_prop) (by simp)]
        with η h1 h2 h3 _ _
      exact ⟨h1, h2, h3⟩
    · exact Eventually.of_forall fun η h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [(Finset.eventually_all _).2 fun e he => (Finset.eventually_all _).2 fun e' he' =>
      (Finset.eventually_all _).2 fun lo hlo => (Finset.eventually_all _).2 fun hi hhi =>
        hslab e he e' he' lo hlo hi hhi,
    (Finset.eventually_all (K d).toFinset).2 fun c hc => hlen d c (List.mem_toFinset.1 hc),
    (Finset.eventually_all (K (M.flip d)).toFinset).2 fun c hc =>
      hlen _ c (List.mem_toFinset.1 hc),
    Ioo_mem_nhdsGT H.mem.1] with η hS hl hl' hη
  have hη4 : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη.1, hη.2.trans H.mem.2⟩
  have hp : ∀ c ∈ K d, c.place ∈ Ioo (0 : ℝ) 1 := fun c hc => (H.exit d c hc).place_mem
  have h0Z : (0 : ℝ) ∈ Z := by simp [Z]
  have h1Z : (1 : ℝ) ∈ Z := by simp [Z]
  have hSlab : ∀ e ∈ K d, ∀ e' ∈ K (M.flip d), ∀ {lo hi}, lo ∈ Z → hi ∈ Z → lo < e.place →
      e.place < hi → IsInSlab e e' η lo hi := fun e he e' he' _ _ hlo hhi =>
    hS e (List.mem_toFinset.2 he) e' (List.mem_toFinset.2 he') _ hlo _ hhi
  have main : ∀ l : List (RimExit G.numEdges), l ≠ [] → (∀ c ∈ l, c ∈ K d) →
      l.Pairwise (fun c c' => c.place < c'.place) → ∀ a ∈ Z, 0 ≤ a → (∀ c ∈ l, a < c.place) →
      (∀ e ∈ K d, e ∉ l → e.place < a) →
        IsParallel G.toGraphData (bandDisc Δ η d ∘ stretchRe (1 - a) a)
          (l.map fun c => (G.colour c.germ.1, c.germ.2)) := by
    intro l
    induction l with
    | nil => exact fun h => absurd rfl h
    | cons c l ih =>
      intro _ hmem hsort a haZ ha hlo hout
      have hc := hmem c List.mem_cons_self
      obtain ⟨c', hc', hpl, hgerm, ht⟩ := H.flip d c hc
      have hsl := hl c (List.mem_toFinset.2 hc)
      have hsr := hl' c' (List.mem_toFinset.2 hc')
      cases l with
      | nil =>
        refine H.isParallel_slab hη4 hη.2 hc hc' hpl hgerm ht hsl hsr ha le_rfl
          (hSlab c hc c' hc' haZ h1Z (hlo c List.mem_cons_self) (hp c hc).2)
          fun e he e' he' _ hne => .inl (hSlab e he e' he' h0Z haZ (hp e he).1
            (hout e he (by simpa using hne)))
      | cons c₂ r =>
        obtain ⟨hcl, hl2⟩ := List.pairwise_cons.1 hsort
        have hcc₂ := hcl c₂ List.mem_cons_self
        set b := (c.place + c₂.place) / 2 with hbdef
        have hbZ : b ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨(c, c₂), Finset.mem_product.2 ⟨List.mem_toFinset.2 hc,
            List.mem_toFinset.2 (hmem c₂ (by simp))⟩, rfl⟩))
        have hb1 : b < 1 := by linarith [(hp c hc).2, (hp c₂ (hmem c₂ (by simp))).2]
        have hac := hlo c List.mem_cons_self
        have hcb : c.place < b := by linarith
        have htail : ∀ e ∈ c₂ :: r, b < e.place := fun e he => by
          rcases List.mem_cons.1 he with rfl | he'
          · linarith
          · linarith [(List.pairwise_cons.1 hl2).1 e he']
        have h₁ := H.isParallel_slab hη4 hη.2 hc hc' hpl hgerm ht hsl hsr ha hb1.le
          (hSlab c hc c' hc' haZ hbZ hac hcb) fun e he e' he' _ hne => by
            by_cases hel : e ∈ c₂ :: r
            · exact .inr (hSlab e he e' he' hbZ h1Z (htail e hel) (hp e he).2)
            · exact .inl (hSlab e he e' he' h0Z haZ (hp e he).1
                (hout e he fun h => (List.mem_cons.1 h).elim hne hel))
        have h₂ := ih (by simp) (fun e he => hmem e (List.mem_cons_of_mem _ he)) hl2 b hbZ
          (by linarith) htail fun e he hel => by
            by_cases hec : e = c
            · rw [hec]; exact hcb
            · linarith [hout e he fun h => (List.mem_cons.1 h).elim hec hel]
        exact IsParallel.glue (isEmbeddedDisc_bandDisc Δ hη4 d) ha (hac.trans hcb) hb1 le_rfl h₁ h₂
  have hall := main (K d) hne (fun c hc => hc) (H.sorted d) 0 h0Z le_rfl
    (fun c hc => (hp c hc).1) fun e he hn => absurd he hn
  have hid : bandDisc Δ η d ∘ stretchRe (1 - 0) 0 = bandDisc Δ η d := funext fun z => by
    simp [stretchRe_apply]
  rw [hid] at hall
  exact hall.isBandValue

end BordismPresentation.StringNets
