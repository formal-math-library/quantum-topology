import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Code

/-!
# Two tori side by side

Beside the diagram of the solid torus a second torus is drawn with a meridian and a longitude.  Each
of the four crossings has a chart and each arc its strip, but nothing joins the charts on one torus
to those on the other.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus
open Set Topology

/-- Two copies of the torus. -/
abbrev twoTori : Set (Space × Fin 2) := surface ×ˢ univ

/-- The meridian of the second torus. -/
def twoLower (_ : Fin 1) (u : Circle) : Space × Fin 2 := (solidLoop 0 u, 1)

/-- The β-circle of the first torus and the longitude of the second one. -/
def twoUpper (j : Fin (1 + 1)) (u : Circle) : Space × Fin 2 :=
  ((![solidBeta 0, solidLoop 1] : Fin 2 → Circle → Space) j u, j)

/-- The loops of the first torus. -/
def twoLoop (s : Fin 2) (u : Circle) : Space × Fin 2 := (solidLoop s u, 0)

/-- The α-circle and the loops of the two tori. -/
abbrev twoA : Set (Space × Fin 2) := (⋃ i, range (twoLower i)) ∪ ⋃ s, range (twoLoop s)

/-- The β-circles of the two tori. -/
abbrev twoB : Set (Space × Fin 2) := ⋃ j, range (twoUpper j)

theorem mem_range_of_eq {f : Circle → Space} {k : Fin 2} {F : Circle → Space × Fin 2}
    (hF : ∀ u, F u = (f u, k)) (x : Space) (i : Fin 2) : (x, i) ∈ range F ↔ x ∈ range f ∧ i = k :=
  ⟨fun ⟨u, hu⟩ => ⟨⟨u, congrArg Prod.fst ((hF u).symm.trans hu)⟩,
      (congrArg Prod.snd ((hF u).symm.trans hu)).symm⟩,
    fun ⟨⟨u, hu⟩, hi⟩ => ⟨u, (hF u).trans (Prod.ext hu hi.symm)⟩⟩

theorem mem_twoLoop (s : Fin 2) (x : Space) (i : Fin 2) :
    (x, i) ∈ range (twoLoop s) ↔ x ∈ range (solidLoop s) ∧ i = 0 :=
  mem_range_of_eq (fun _ => rfl) x i

theorem mem_twoA (x : Space) :
    ((x, 0) ∈ twoA ↔ x ∈ solidA) ∧ ((x, 1) ∈ twoA ↔ x ∈ range (solidLoop 0)) := by
  have h : ∀ i : Fin 2, (x, i) ∈ range (twoLower 0) ↔ x ∈ range (solidLoop 0) ∧ i = 1 :=
    mem_range_of_eq (fun _ => rfl) x
  have h' : x ∈ solidA ↔ x ∈ range (solidLoop 0) ∨ x ∈ range (solidLoop 1) := by
    simp [solidA, Fin.exists_fin_two]
  rw [h']
  constructor <;> rw [mem_union, mem_iUnion, mem_iUnion, Fin.exists_fin_one, Fin.exists_fin_two, h,
    mem_twoLoop, mem_twoLoop] <;> simp only [and_true, one_ne_zero, zero_ne_one, and_false,
    false_or, or_false]

theorem mem_twoB (x : Space) :
    ((x, 0) ∈ twoB ↔ x ∈ solidB) ∧ ((x, 1) ∈ twoB ↔ x ∈ range (solidLoop 1)) := by
  have h : ∀ i : Fin 2, (x, i) ∈ range (twoUpper 0) ↔ x ∈ range (solidBeta 0) ∧ i = 0 :=
    mem_range_of_eq (fun _ => rfl) x
  have h1 : ∀ i : Fin 2, (x, i) ∈ range (twoUpper 1) ↔ x ∈ range (solidLoop 1) ∧ i = 1 :=
    mem_range_of_eq (fun _ => rfl) x
  have h' : x ∈ solidB ↔ x ∈ range (solidBeta 0) := by simp [solidB]
  rw [h']
  constructor <;> rw [mem_iUnion, Fin.exists_fin_two, h, h1] <;>
    simp only [and_true, one_ne_zero, zero_ne_one, and_false, false_or, or_false]

/-! ### Crossings and charts -/

/-- The crossing of the solid torus at which a crossing sits. -/
def under : Fin 4 → Fin 3 := ![0, 1, 2, 0]

/-- The torus of a crossing. -/
def side : Fin 4 → Fin 2 := ![0, 0, 0, 1]

/-- The inclusion of the torus as one of the two. -/
def incl (i : Fin 2) (x : surface) : twoTori := ⟨(x, i), x.2, mem_univ i⟩

theorem isOpenEmbedding_incl (i : Fin 2) : IsOpenEmbedding (incl i) := by
  refine .of_continuous_injective_isOpenMap
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
    (fun x y h => Subtype.ext (congrArg (fun z : twoTori => (z : Space × Fin 2).1) h))
    fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have : incl i '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (V ×ˢ ({i} : Set (Fin 2))) := by
    ext ⟨⟨x, k⟩, hx⟩
    constructor
    · rintro ⟨y, hy, h⟩
      have h' := congrArg Subtype.val h
      exact ⟨by rw [← congrArg Prod.fst h']; exact hy, (congrArg Prod.snd h').symm⟩
    · rintro ⟨hy, rfl⟩
      exact ⟨⟨x, hx.1⟩, hy, rfl⟩
  rw [this]
  exact (hV.prod (isOpen_discrete _)).preimage continuous_subtype_val

/-- The charts of the four crossings. -/
def twoChart (p : Fin 4) : OpenPartialHomeomorph twoTori ℂ :=
  have : Nonempty surface := ⟨torusMap 0⟩
  ((isOpenEmbedding_incl (side p)).toOpenPartialHomeomorph (incl (side p))).symm.trans
    (chart (under p))

theorem twoChart_symm (p : Fin 4) (z : ℂ) :
    (((twoChart p).symm z : twoTori) : Space × Fin 2) =
      ((((chart (under p)).symm z : surface) : Space), side p) := rfl

theorem twoChart_target (p : Fin 4) : (twoChart p).target = Metric.ball 0 1 := by
  have : (chart (under p)).target = Metric.ball 0 1 := rfl
  simp [twoChart, this]

/-- The four crossings. -/
def twoCrossing (p : Fin 4) : Space × Fin 2 := (crossing (under p), side p)

theorem mem_twoCrossing (x : Space) : ((x, 0) ∈ range twoCrossing ↔ x ∈ range crossing) ∧
    ((x, 1) ∈ range twoCrossing ↔ x = crossing 0) := by
  refine ⟨⟨fun ⟨p, hp⟩ => ⟨under p, congrArg Prod.fst hp⟩, fun ⟨p, hp⟩ => ?_⟩, fun ⟨p, hp⟩ => ?_,
    fun h => ⟨3, Prod.ext h.symm rfl⟩⟩
  · obtain ⟨q, hq⟩ := (by decide : ∀ p, ∃ q, under q = p ∧ side q = 0) p
    exact ⟨q, Prod.ext (by rw [← hp, ← hq.1]; rfl) hq.2⟩
  · obtain rfl := (by decide : ∀ p, side p = 1 → p = 3) p (congrArg Prod.snd hp)
    exact (congrArg Prod.fst hp).symm

theorem two_points : Function.Injective twoCrossing ∧ twoCrossing 0 = twoLoop 0 1 ∧
    twoCrossing 0 ∉ twoB ∧
    ∀ y, y ∈ range twoCrossing ↔ y = twoLoop 0 1 ∨ y ∈ twoA ∩ twoB := by
  obtain ⟨h1, h2, h3, h4⟩ := solid_points
  refine ⟨fun p q h => (by decide : ∀ p q, under p = under q → side p = side q → p = q) p q
    (h1 (congrArg Prod.fst h)) (congrArg Prod.snd h), Prod.ext h2 rfl,
    fun h => h3 ((mem_twoB _).1.1 h), fun ⟨x, i⟩ => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, (mem_twoCrossing x).1, h4, mem_inter_iff, (mem_twoA x).1,
      (mem_twoB x).1, twoLoop, Prod.mk.injEq, and_true]
  · simp only [Fin.mk_one, (mem_twoCrossing x).2, mem_inter_iff, (mem_twoA x).2, (mem_twoB x).2,
      twoLoop, Prod.mk.injEq, one_ne_zero, and_false, false_or, h2]
    rw [← mem_inter_iff, solidLoop_spec.2.1, mem_singleton_iff]

/-- The crossing of the second torus is named after its own curves, the others after those of the
solid torus. -/
def twoLow : Fin 4 → Fin 1 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 1, Sum.inr 0, Sum.inl 0]

/-- The β-circle through a crossing. -/
def twoUp : Fin 4 → Fin (1 + 1) := ![0, 0, 0, 1]

theorem two_curves {p : Fin 4} (hp : p ≠ 0) :
    (∃ u, Sum.elim twoLower twoLoop (twoLow p) u = twoCrossing p) ∧
      ∃ u, twoUpper (twoUp p) u = twoCrossing p := by
  by_cases h3 : p = 3
  · subst h3
    have h : crossing 0 ∈ range (solidLoop 0) ∩ range (solidLoop 1) := by
      rw [solidLoop_spec.2.1, solid_points.2.1]
      rfl
    obtain ⟨⟨u, hu⟩, v, hv⟩ := h
    exact ⟨⟨u, Prod.ext hu rfl⟩, v, Prod.ext hv rfl⟩
  · obtain ⟨h, h', h''⟩ := (by decide : ∀ p, p ≠ 0 → p ≠ 3 → under p ≠ 0 ∧ side p = 0 ∧
      twoUp p = 0) p hp h3
    obtain ⟨⟨u, hu⟩, v, hv⟩ := solid_curves h
    refine ⟨⟨u, ?_⟩, v, Prod.ext (by rw [h'']; exact hv) (by rw [h'']; exact h'.symm)⟩
    fin_cases p
    · exact absurd rfl hp
    · exact Prod.ext hu rfl
    · exact Prod.ext hu rfl
    · exact absurd rfl h3

theorem two_charts (p : Fin 4) : (twoChart p).target = Metric.ball 0 1 ∧
    (((twoChart p).symm 0 : twoTori) : Space × Fin 2) = twoCrossing p ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((twoChart p).symm z : twoTori) : Space × Fin 2) ∈
        (if p = 0 then range (twoLoop 0) else twoA) ↔ z.im = 0) ∧
      ((((twoChart p).symm z : twoTori) : Space × Fin 2) ∈
        (if p = 0 then range (twoLoop 1) else twoB) ↔ z.re = 0) ∧
      (p = 0 → (((twoChart p).symm z : twoTori) : Space × Fin 2) ∈ twoA → z.im = 0 ∨ z.re = 0) ∧
      (p = 0 → (((twoChart p).symm z : twoTori) : Space × Fin 2) ∉ twoB) := by
  refine ⟨twoChart_target p, Prod.ext (solid_charts areCharts_chart (under p)).2.1 rfl,
    fun z hz => ?_⟩
  rw [twoChart_symm]
  by_cases hp : side p = 0
  · have h := (solid_charts areCharts_chart (under p)).2.2 z hz
    rw [hp, (mem_twoA _).1, (mem_twoB _).1]
    rcases (by decide : ∀ p, side p = 0 → p = 0 ∧ under p = 0 ∨ p ≠ 0 ∧ under p ≠ 0) p hp with
      ⟨rfl, h0⟩ | ⟨h0, h1⟩
    · rw [h0] at h
      simp only [if_true, mem_twoLoop, and_true, h0] at h ⊢
      exact h
    · simpa [h0, h1, (mem_twoA _).1, (mem_twoB _).1] using h
  · obtain rfl := (by decide : ∀ p, side p ≠ 0 → p = 3) p hp
    have h := isCrossingChart_zero.2.2 z hz
    simp only [show (3 : Fin 4) ≠ 0 by decide, if_false, show side 3 = 1 from rfl,
      show under 3 = 0 from rfl, (mem_twoA _).2, (mem_twoB _).2]
    exact ⟨h.1, h.2, fun h' => h'.elim, fun h' => h'.elim⟩

/-! ### Arcs -/

/-- The arcs of the two tori. -/
def twoEdge (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  (![![(2, 2), (1, 0), (2, 0), (1, 2)], ![(0, 1), (2, 3), (0, 3), (2, 1)],
    ![(0, 2), (1, 3), (0, 0), (1, 1)], ![(3, 2), (3, 3), (3, 0), (3, 1)]] :
    Fin 4 → Fin 4 → Fin 4 × ZMod 4) d.1 d.2

/-- The point at time `t` and height `s` of the strip along a side of the square. -/
def sideStrip (j : ZMod 4) (t s : ℝ) : ℂ :=
  (1 - t) • (spot (0, j) + (s / 64) • lin 0 (diag j)) +
    t • (spot (0, j + 1) + (s / 64) • lin 0 (diag (j + 1)))

theorem spot_add_one (j : ZMod 4) : spot (0, j + 1) = spot (0, j) + lin 0 (ray j) ∧
    ray (j + 2) = -ray j := by
  have h : (j = 0 ∧ j + 1 = 1 ∧ j + 2 = 2) ∨ (j = 1 ∧ j + 1 = 2 ∧ j + 2 = 3) ∨
      (j = 2 ∧ j + 1 = 3 ∧ j + 2 = 0) ∨ (j = 3 ∧ j + 1 = 0 ∧ j + 2 = 1) := by
    revert j; decide
  rcases h with ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ <;> rw [h, h'] <;>
    simp [spot, spotInt, lin_apply, axis₁, axis₂, ray, Complex.ext_iff]

theorem sideStrip_zero (j : ZMod 4) (t : ℝ) : sideStrip j t 0 = spot (0, j) + t • lin 0 (ray j) ∧
    sideStrip j t 0 = spot (0, j + 1) + (1 - t) • lin 0 (ray (j + 2)) := by
  obtain ⟨h, h'⟩ := spot_add_one j
  rw [sideStrip, h, h', map_neg]
  constructor <;> simp only [zero_div, zero_smul, add_zero] <;> module

/-- Off its side of the square, the strip stays in the open square. -/
theorem sideStrip_mem (j : ZMod 4) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    (torusMap (sideStrip j t s) : Space) ∉ solidA := by
  have hm : ∀ j : ZMod 4, (spot (0, j) + (s / 64) • lin 0 (diag j)).re ∈ Ioo (0 : ℝ) 1 ∧
      (spot (0, j) + (s / 64) • lin 0 (diag j)).im ∈ Ioo (0 : ℝ) 1 := fun j => by
    obtain ⟨h0, h1⟩ := hs
    fin_cases j <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [spot, spotInt, lin_apply, axis₁, axis₂, diag] <;> linarith
  have h1 : (sideStrip j t s).re ∈ Ioo (0 : ℝ) 1 :=
    (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm (hm j).1 (hm (j + 1)).1
      (sub_nonneg.2 ht.2) ht.1 (by ring)
  have h2 : (sideStrip j t s).im ∈ Ioo (0 : ℝ) 1 :=
    (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm (hm j).2 (hm (j + 1)).2
      (sub_nonneg.2 ht.2) ht.1 (by ring)
  rw [mem_solidA, not_or]
  exact ⟨not_int_of_between 0 (by simpa using h1.1) (by simpa using h1.2),
    not_int_of_between 0 (by simpa using h2.1) (by simpa using h2.2)⟩

/-- A side of the square lies on the curves and, inside, avoids the corners. -/
theorem side_mem (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (torusMap (sideStrip j t 0) : Space) ∈ solidA ∧
      (torusMap (sideStrip j t 0) : Space) ≠ crossing 0 := by
  obtain ⟨t0, t1⟩ := ht
  rw [(sideStrip_zero j t).1]
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_solidA]
    fin_cases j
    · exact Or.inl ⟨1, by simp [spot, spotInt, lin_apply, axis₁, ray]⟩
    · exact Or.inr ⟨0, by simp [spot, spotInt, lin_apply, axis₂, ray]⟩
    · exact Or.inl ⟨0, by simp [spot, spotInt, lin_apply, axis₁, ray]⟩
    · exact Or.inr ⟨1, by simp [spot, spotInt, lin_apply, axis₂, ray]⟩
  · obtain ⟨i, k, h1, h2⟩ := torusMap_eq_iff.1 (Subtype.ext h)
    fin_cases j <;> simp [spot, spotInt, lin_apply, axis₁, axis₂, ray, centre] at h1 h2 <;>
      first
        | exact not_int_of_between 0 (by push_cast; linarith) (by push_cast; linarith) ⟨k, h2⟩
        | exact not_int_of_between 0 (by push_cast; linarith) (by push_cast; linarith) ⟨i, h1⟩

theorem sideStrip_corner (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (torusMap (spot (0, j) + (s / 64) • lin 0 (diag j)) : Space) ∈ cornerSet (chart 0) j := by
  have hm := diag_mem_sector j hs.1 hs.2
  refine ⟨_, hm, congrArg Subtype.val ?_⟩
  rw [torusMap_spot (0, j), chart_symm, planeChart, map_smul, smul_smul,
    show (1 / 16 : ℝ) * (s / 4) = s / 64 by ring]

/-- Near a corner a side of the square runs along an axis of the chart. -/
theorem torusMap_side (k j : ZMod 4) (r : ℝ) :
    torusMap (spot (0, k) + r • lin 0 (ray j)) =
      (chart 0).symm (((16 * r : ℝ) : ℂ) * Complex.I ^ j.val) := by
  rw [torusMap_spot (0, k), chart_symm, planeChart, ray_eq, ← Complex.real_smul, map_smul,
    smul_smul, show (1 / 16 : ℝ) * (16 * r) = r by ring]

theorem mem_cornerSet_twoChart (p : Fin 4) (j : ZMod 4) (x : Space) (i : Fin 2) :
    (x, i) ∈ cornerSet (twoChart p) j ↔ x ∈ cornerSet (chart (under p)) j ∧ i = side p :=
  ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hz, congrArg Prod.fst h⟩, (congrArg Prod.snd h).symm⟩,
    fun ⟨⟨z, hz, h⟩, hi⟩ => ⟨z, hz, Prod.ext h hi.symm⟩⟩

/-- Each arc of the two tori bounds a strip that runs from corner to corner. -/
theorem two_arcs (d : Fin 4 × ZMod 4) :
    twoEdge (twoEdge d) = d ∧ twoEdge d ≠ d ∧ ∃ h : ℝ → ℝ → Space × Fin 2,
      ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      h 0 0 = twoCrossing d.1 ∧ h 1 0 = twoCrossing (twoEdge d).1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ twoA ∪ twoB ∧ h t 0 ∉ range twoCrossing) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((twoChart d.1).symm (r * Complex.I ^ d.2.val) : twoTori) : Space × Fin 2)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((twoChart (twoEdge d).1).symm (r * Complex.I ^ (twoEdge d).2.val) : twoTori) :
          Space × Fin 2)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (twoChart d.1) d.2 ∧
        h 1 s ∈ cornerSet (twoChart (faceNext twoEdge d).1) (faceNext twoEdge d).2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ twoTori \ (twoA ∪ twoB) := by
  refine ⟨(by decide : ∀ d, twoEdge (twoEdge d) = d) d, (by decide : ∀ d, twoEdge d ≠ d) d, ?_⟩
  by_cases hd : side d.1 = 0
  · obtain ⟨hs, he1, he2⟩ := (by decide : ∀ d, side d.1 = 0 → side (twoEdge d).1 = 0 ∧
      (solidEdge (under d.1, d.2)).1 = under (twoEdge d).1 ∧
      (solidEdge (under d.1, d.2)).2 = (twoEdge d).2) d hd
    obtain ⟨-, -, h, hc, h0, h1, harc, ⟨ε, hε, hstart⟩, ⟨ε', hε', hend⟩, hstrip⟩ :=
      solid_arcs isAlmostAll_surface areCharts_chart (under d.1, d.2)
    simp only [faceNext, he1, he2] at h1 hend hstrip
    refine ⟨fun t s => (h t s, 0), hc.prodMk continuousOn_const, Prod.ext h0 hd.symm,
      Prod.ext h1 hs.symm, fun t ht => ?_, ⟨ε, hε, fun t ht => ?_⟩, ⟨ε', hε', fun t ht => ?_⟩,
      fun s hs' => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · obtain ⟨h2, h3⟩ := harc t ht
      exact ⟨h2.imp (mem_twoA _).1.2 (mem_twoB _).1.2, fun h4 => h3 ((mem_twoCrossing _).1.1 h4)⟩
    · obtain ⟨r, hr, e⟩ := hstart t ht
      exact ⟨r, hr, Prod.ext e hd.symm⟩
    · obtain ⟨r, hr, e⟩ := hend t ht
      exact ⟨r, hr, Prod.ext e hs.symm⟩
    · exact (mem_cornerSet_twoChart _ _ _ _).2 ⟨(hstrip s hs').1, hd.symm⟩
    · exact (mem_cornerSet_twoChart _ _ _ _).2 ⟨(hstrip s hs').2.1, hs.symm⟩
    · obtain ⟨h2, h3⟩ := (hstrip s hs').2.2 t ht
      exact ⟨⟨h2, mem_univ _⟩, fun h4 => h3 (h4.imp (mem_twoA _).1.1 (mem_twoB _).1.1)⟩
  · obtain ⟨p, j⟩ := d
    obtain rfl := (by decide : ∀ p, side p ≠ 0 → p = 3) p hd
    have he : twoEdge (3, j) = (3, j + 2) := (by decide : ∀ j, twoEdge (3, j) = (3, j + 2)) j
    have hn : faceNext twoEdge (3, j) = (3, j + 1) :=
      (by decide : ∀ j, faceNext twoEdge (3, j) = (3, j + 1)) j
    have h0 : ∀ j, (torusMap (spot (0, j)) : Space) = crossing 0 := fun j =>
      congrArg Subtype.val (by simpa using torusMap_spot (0, j) 0)
    rw [he, hn]
    refine ⟨fun t s => (torusMap (sideStrip j t s), 1), ?_, ?_, ?_, fun t ht => ?_,
      ⟨1 / 16, by norm_num, fun t ht => ?_⟩, ⟨1 / 16, by norm_num, fun t ht => ?_⟩,
      fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · refine ((continuous_torusMap.comp ?_).prodMk continuous_const).continuousOn
      unfold sideStrip
      fun_prop
    · beta_reduce
      rw [(sideStrip_zero j 0).1, zero_smul, add_zero, h0]
      rfl
    · beta_reduce
      rw [(sideStrip_zero j 1).2, sub_self, zero_smul, add_zero, h0]
      rfl
    · obtain ⟨h1, h2⟩ := side_mem j ht
      have h3 : (torusMap (sideStrip j t 0) : Space) ∈ range (solidLoop 0) ∨
          (torusMap (sideStrip j t 0) : Space) ∈ range (solidLoop 1) := by
        simpa [solidA, Fin.exists_fin_two] using h1
      exact ⟨h3.imp (mem_twoA _).2.2 (mem_twoB _).2.2, fun h4 => h2 ((mem_twoCrossing _).2.1 h4)⟩
    · refine ⟨16 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      beta_reduce
      rw [twoChart_symm, (sideStrip_zero j t).1, torusMap_side]
      rfl
    · refine ⟨16 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      beta_reduce
      rw [twoChart_symm, (sideStrip_zero j t).2, torusMap_side]
      rfl
    · have := sideStrip_corner j hs
      exact (mem_cornerSet_twoChart _ _ _ _).2
        ⟨by rwa [sideStrip, sub_zero, one_smul, zero_smul, add_zero], rfl⟩
    · have := sideStrip_corner (j + 1) hs
      exact (mem_cornerSet_twoChart _ _ _ _).2
        ⟨by rwa [sideStrip, sub_self, one_smul, zero_smul, zero_add], rfl⟩
    · refine ⟨⟨(torusMap _).2, mem_univ _⟩, fun h4 => sideStrip_mem j ht hs ?_⟩
      have h5 := h4.imp (mem_twoA _).2.1 (mem_twoB _).2.1
      simpa [solidA, Fin.exists_fin_two] using h5

theorem two_ends : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1, twoLoop 0 (Circle.exp (2 * Real.pi * -t)) =
      (((twoChart 0).symm (r : ℂ) : twoTori) : Space × Fin 2)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, twoLoop 1 (Circle.exp (2 * Real.pi * -t)) =
      (((twoChart 0).symm (r * Complex.I) : twoTori) : Space × Fin 2) := by
  obtain ⟨ε, hε, h⟩ := solid_ends areCharts_chart
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h t ht
  exact ⟨⟨r, hr, Prod.ext e rfl⟩, r', hr', Prod.ext e' rfl⟩

/-- The corners in the region of the base point, which is on the first torus. -/
def twoBase : Finset (Fin 4 × ZMod 4) := {(0, 0), (2, 1), (1, 2), (0, 2), (2, 3), (1, 0)}

/-- The region of a point of the first torus. -/
theorem region_twoTori (w x : Space) (i : Fin 2) (hw : w ∈ offCurves) :
    (x, i) ∈ region twoTori (twoA ∪ twoB) (w, 0) ↔
      x ∈ region surface (solidA ∪ solidB) w ∧ i = 0 := by
  have hw' : (w, (0 : Fin 2)) ∈ twoTori \ (twoA ∪ twoB) :=
    ⟨⟨hw.1, mem_univ _⟩, fun h => hw.2 (h.imp (mem_twoA _).1.1 (mem_twoB _).1.1)⟩
  have h0 : ∀ y ∈ region twoTori (twoA ∪ twoB) (w, 0), y.2 = 0 := fun y hy =>
    isPreconnected_connectedComponentIn.constant continuous_snd.continuousOn hy
      (mem_connectedComponentIn hw')
  constructor
  · intro h
    refine ⟨(isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn)
      |>.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hw', rfl⟩ ?_ ⟨_, h, rfl⟩, h0 _ h⟩
    rintro _ ⟨⟨y, k⟩, hy, rfl⟩
    obtain rfl : k = 0 := h0 _ hy
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hy
    exact ⟨h1.1, fun h3 => h2 (h3.imp (mem_twoA _).1.2 (mem_twoB _).1.2)⟩
  · rintro ⟨h, rfl⟩
    refine (isPreconnected_connectedComponentIn.image (fun y : Space => (y, (0 : Fin 2)))
      (by fun_prop)).subset_connectedComponentIn ⟨w, mem_connectedComponentIn hw, rfl⟩ ?_
      ⟨x, h, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hy
    exact ⟨⟨h1, mem_univ _⟩, fun h3 => h2 (h3.imp (mem_twoA _).1.1 (mem_twoB _).1.1)⟩

theorem two_corners {w : Space} (hw : w ∈ face 0) (d : Fin 4 × ZMod 4) : d ∈ twoBase ↔
    cornerSet (twoChart d.1) d.2 ⊆ region twoTori (twoA ∪ twoB) (w, 0) := by
  have h := (solid_corners subset_rfl areCharts_chart hw
    ((face_subset 0).trans sdiff_subset)).2 (under d.1, d.2)
  have hne : (cornerSet (chart (under d.1)) d.2).Nonempty :=
    ⟨_, _, diag_mem_sector d.2 one_pos le_rfl, rfl⟩
  rw [(by decide : ∀ d, d ∈ twoBase ↔ pieceOf (under d.1, d.2) = 0 ∧ side d.1 = 0) d, ← h]
  constructor
  · rintro ⟨h1, h2⟩ ⟨x, i⟩ hx
    obtain ⟨h3, h4⟩ := (mem_cornerSet_twoChart _ _ _ _).1 hx
    exact (region_twoTori _ _ _ (face_subset 0 hw)).2 ⟨h1 h3, h4.trans h2⟩
  · intro h1
    have h2 : ∀ x ∈ cornerSet (chart (under d.1)) d.2, x ∈ region surface (solidA ∪ solidB) w ∧
        side d.1 = 0 := fun x hx => (region_twoTori _ _ _ (face_subset 0 hw)).1
      (h1 ((mem_cornerSet_twoChart _ _ _ _).2 ⟨hx, rfl⟩))
    exact ⟨fun x hx => (h2 x hx).1, (h2 _ hne.some_mem).2⟩

end

end BorderedFloer.BorderedDiagramTest
