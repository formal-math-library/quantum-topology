/-
String diagrams as moving lists of strata.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Slice
import Canon.Lemmas.Tricategory.ProgressiveGraph
import Canon.Lemmas.Tricategory.ProgressiveSquare

/-!
# String diagrams as moving lists

A string diagram is the same as the list of the lines and vertices on its vertical segments, as a
function of the horizontal coordinate. Here the diagram is drawn from such lists.

* `StringDiagram.IsSweep f g P`: the conditions on the lists.
* `StringDiagram.IsSweep.isStringDiagram`: the diagram they draw is a string diagram.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- The lists `P` are those of the vertical segments of a string diagram from `f` to `g`: to the
right of a stratum are the lines that reach it, to the left those that leave it, lines are smooth,
no two vertices are on one segment, and near the sides the diagram is constant. -/
structure IsSweep (f g : SurfaceWord D a b) (P : ℝ → List (ℝ × StratumLabel G)) : Prop where
  slice (y : ℝ) : IsSegment a b (P y)
  near_right (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[>] y, Near ε StratumLabel.source (P y) (P z)
  near_left (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[<] y, Near ε StratumLabel.target (P y) (P z)
  smooth {y x : ℝ} {c : D.D2 × ℤˣ} (h : (x, .line c) ∈ P y) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ γ y = x ∧ ∀ᶠ z in 𝓝 y, (γ z, .line c) ∈ P z
  vertex_unique (y : ℝ) : ∀ p ∈ P y, ∀ q ∈ P y, p.2.dim = 0 → q.2.dim = 0 → p = q
  ends : ∃ δ > 0, (∀ y, 1 - δ < y → P y = P 1) ∧ ∀ y < δ, P y = P 0
  right : (P 1).map Prod.snd = f.letters.map .line
  left : (P 0).map Prod.snd = g.letters.map .line

namespace IsSweep

variable {f g : SurfaceWord D a b} {P : ℝ → List (ℝ × StratumLabel G)} (H : IsSweep f g P)
include H

/-- Around a point the diagram looks as its label says. -/
theorem exists_window (y x : ℝ) : ∃ η > 0, ∀ ε ∈ Ioc 0 η, ∀ᶠ z in 𝓝 y,
    ∃ B : List (ℝ × StratumLabel G), (B.Pairwise fun p q => p.1 < q.1) ∧
      (z = y ∧ B = (paint a (P y) x).pointList x ∨
        y < z ∧ B.map Prod.snd = (paint a (P y) x).source.map .line ∨
        z < y ∧ B.map Prod.snd = (paint a (P y) x).target.map .line) ∧
      (∀ q ∈ B, |q.1 - x| < ε) ∧
      ∀ t, |t - x| < η → paint a (P z) t = paint (paint a (P y) x).start B t := by
  obtain ⟨η, hη, h0, h⟩ := (H.slice y).exists_window x
  refine ⟨η, hη, fun ε hε => ?_⟩
  rw [← nhdsLT_sup_nhdsGE, ← Ioi_insert, nhdsWithin_insert, sup_comm, sup_assoc]
  simp only [eventually_sup, eventually_pure]
  refine ⟨⟨_, ?_, .inl ⟨trivial, rfl⟩, ?_, h0⟩, ?_, ?_⟩
  · rcases paint a (P y) x with _ | _ | _ <;> simp [StratumLabel.pointList]
  · rcases paint a (P y) x with _ | _ | _ <;> simp [StratumLabel.pointList, hε.1]
  · filter_upwards [H.near_right y hε.1, self_mem_nhdsWithin] with z hz hyz
    obtain ⟨B, hB, h, h'⟩ := h _ StratumLabel.joins_source (fun _ => rfl) ε hε.2 _ hz
    exact ⟨B, (H.slice z).sorted.sublist hB, .inr (.inl ⟨hyz, h⟩), h'⟩
  · filter_upwards [H.near_left y hε.1, self_mem_nhdsWithin] with z hz hyz
    obtain ⟨B, hB, h, h'⟩ := h _ StratumLabel.joins_target (fun _ => rfl) ε hε.2 _ hz
    exact ⟨B, (H.slice z).sorted.sublist hB, .inr (.inr ⟨hyz, h⟩), h'⟩

omit H in
theorem eventually_abs_sub_lt (x : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ t in 𝓝 x, |t - x| < η := by
  have : Continuous fun t => |t - x| := by fun_prop
  exact (this.tendsto' x 0 (by simp)).eventually (gt_mem_nhds hη)

/-- Regions are open. -/
theorem eventually_region {y x : ℝ} {c : D.D3} (h : paint a (P y) x = .region c) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (y, x), paint a (P q.1) q.2 = .region c := by
  obtain ⟨η, hη, h'⟩ := H.exists_window y x
  have h1 := h' η ⟨hη, le_rfl⟩
  rw [h] at h1
  filter_upwards [h1.prod_nhds (eventually_abs_sub_lt x hη)] with q ⟨⟨B, _, hB, _, hz⟩, hq⟩
  obtain rfl : B = [] := by
    rcases hB with ⟨-, hB⟩ | ⟨-, hB⟩ | ⟨-, hB⟩
    exacts [hB, List.map_eq_nil_iff.1 hB, List.map_eq_nil_iff.1 hB]
  exact hz _ hq

/-- Near a point of a line the diagram is this smooth line and the regions beside it. -/
theorem eventually_line {y x : ℝ} {c : D.D2 × ℤˣ} (h : paint a (P y) x = .line c) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ γ y = x ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 (y, x), paint a (P q.1) q.2 =
      paint (StratumLabel.line (G := G) c).start [(γ q.1, .line c)] q.2 := by
  obtain ⟨η, hη, h'⟩ := H.exists_window y x
  have h1 := h' η ⟨hη, le_rfl⟩
  rw [h] at h1
  have hm : (x, .line c) ∈ P y := (H.slice y).mem_iff.2 ⟨h, one_lt_two⟩
  obtain ⟨γ, hγ, hγx, hγP⟩ := H.smooth hm
  refine ⟨γ, hγ, hγx, ?_⟩
  have h2 := (hγ.continuous.tendsto' y x hγx).eventually (eventually_abs_sub_lt x hη)
  filter_upwards [(h1.and (hγP.and h2)).prod_nhds (eventually_abs_sub_lt x hη)]
    with q ⟨⟨⟨B, _, hB, _, hz⟩, hq, hq'⟩, hqx⟩
  obtain ⟨t, rfl⟩ : ∃ t, B = [(t, .line c)] := by
    have : B.map Prod.snd = [.line c] := by
      rcases hB with ⟨-, hB⟩ | ⟨-, hB⟩ | ⟨-, hB⟩
      exacts [by rw [hB]; rfl, hB, hB]
    match B with
    | [(t, k)] => exact ⟨t, by simpa using this⟩
  have := mem_of_dim_paint (l := [(t, .line c)]) (c := (StratumLabel.line (G := G) c).start)
    (x := γ q.1) (by rw [← hz _ hq', paint_of_mem (H.slice q.1).sorted hq]; exact one_lt_two)
  rw [← hz _ hq', paint_of_mem (H.slice q.1).sorted hq, List.mem_singleton] at this
  rw [hz _ hqx, this]

/-- Vertices are isolated. -/
theorem eventually_vertex {y x : ℝ} (h : (paint a (P y) x).dim = 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (y, x), (paint a (P q.1) q.2).dim = 0 → q = (y, x) := by
  obtain ⟨η, hη, h'⟩ := H.exists_window y x
  filter_upwards [(h' η ⟨hη, le_rfl⟩).prod_nhds (eventually_abs_sub_lt x hη)]
    with q ⟨⟨B, _, hB, _, hz⟩, hqx⟩ hq
  have hm := mem_of_dim_paint (l := B) (c := (paint a (P y) x).start) (x := q.2)
    (by rw [← hz _ hqx, hq]; exact two_pos)
  rw [← hz _ hqx] at hm
  have key : ∀ w : List (D.D2 × ℤˣ), B.map Prod.snd = w.map StratumLabel.line → False :=
    fun w hw => absurd ((dim_eq_one_of_map hw hm).symm.trans hq) one_ne_zero
  rcases hB with ⟨hq1, hB⟩ | ⟨-, hB⟩ | ⟨-, hB⟩
  · rcases hk : paint a (P y) x with _ | _ | v
    · rw [hk] at h; exact absurd h two_ne_zero
    · rw [hk] at h; exact absurd h one_ne_zero
    · rw [hB, hk] at hm
      exact Prod.ext hq1 (congrArg Prod.fst (List.mem_singleton.1 hm))
  · exact (key _ hB).elim
  · exact (key _ hB).elim

omit H in
theorem dim_le_two (k : StratumLabel G) : k.dim ≤ 2 := by
  rcases k with _ | _ | _ <;> simp [StratumLabel.dim]

/-- Vertices are inside the square. -/
theorem mem_Ioo_of_vertex {y : ℝ} {p : ℝ × StratumLabel G} (hp : p ∈ P y) (h : p.2.dim = 0) :
    y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, h1, h0⟩ := H.ends
  constructor <;> by_contra hy
  · rw [h0 y (by linarith)] at hp
    exact absurd ((dim_eq_one_of_map H.left hp).symm.trans h) one_ne_zero
  · rw [h1 y (by linarith)] at hp
    exact absurd ((dim_eq_one_of_map H.right hp).symm.trans h) one_ne_zero

end IsSweep

/-- The diagram drawn from the lists of its vertical segments. -/
noncomputable def sweepDiagram (a : D.D3) (P : ℝ → List (ℝ × StratumLabel G)) (q : Fin 2 → I) :
    StratumLabel G :=
  paint a (P (q 1)) (q 0)

namespace IsSweep

variable {f g : SurfaceWord D a b} {P : ℝ → List (ℝ × StratumLabel G)} (H : IsSweep f g P)
include H

theorem mem_Ioo_of_dim {q : Fin 2 → I} (hq : (sweepDiagram a P q).dim = 0) :
    (q 1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  H.mem_Ioo_of_vertex (p := (↑(q 0), _))
    ((H.slice _).mem_iff.2 ⟨rfl, hq.trans_lt two_pos⟩) hq

omit H in
theorem tendsto_coords (p : Fin 2 → I) :
    Tendsto (fun q : Fin 2 → I => ((q 1 : ℝ), (q 0 : ℝ))) (𝓝 p) (𝓝 ((p 1 : ℝ), (p 0 : ℝ))) :=
  Continuous.tendsto (by fun_prop) p

omit H in
theorem dim_paint_line {c : D.D2 × ℤˣ} {x t : ℝ} {d : D.D3} :
    (paint (G := G) d [(x, .line c)] t).dim ≠ 0 ∧
      ((paint (G := G) d [(x, .line c)] t).dim = 1 ↔ t = x) := by
  simp only [paint]
  split_ifs with h h' <;> simp_all [StratumLabel.dim, ne_of_lt]

/-- The strata are those of a progressive stratification. -/
theorem isLocallyProgressiveSquare :
    IsLocallyProgressiveSquare fun q => (sweepDiagram a P q).dim where
  dim_le _ := dim_le_two _
  isClosed_skeleton j := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2
      fun p (hp : ¬ (sweepDiagram a P p).dim ≤ j) => ?_)
    change ∀ᶠ q in 𝓝 p, ¬ (sweepDiagram a P q).dim ≤ j
    rcases hk : sweepDiagram a P p with c | c | v <;> rw [hk] at hp
    · exact ((tendsto_coords p).eventually (H.eventually_region hk)).mono fun q hq => by
        rwa [sweepDiagram, hq]
    · obtain ⟨γ, -, -, hγ⟩ := H.eventually_line hk
      refine ((tendsto_coords p).eventually hγ).mono fun q hq => ?_
      have := (dim_paint_line (G := G) (c := c) (x := γ (q 1)) (t := q 0)
        (d := (StratumLabel.line (G := G) c).start)).1
      rw [sweepDiagram, hq]
      exact fun h => hp ((Nat.one_le_iff_ne_zero.2 this).trans h)
    · exact absurd (Nat.zero_le j) hp
  exists_graph p := by
    rcases hk : sweepDiagram a P p with c | c | v
    · refine ⟨0, contDiff_const, fun _ _ _ => rfl, ?_⟩
      refine ((tendsto_coords p).eventually (H.eventually_region hk)).mono fun q hq => ?_
      rw [sweepDiagram, hq]
      exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
    · obtain ⟨γ, hγ, -, hγ'⟩ := H.eventually_line hk
      refine ⟨fun x _ => γ (x 1), contDiff_pi.2 fun _ => hγ.comp (contDiff_apply ℝ ℝ 1),
        fun x y h => ?_, ((tendsto_coords p).eventually hγ').mono fun q hq => ?_⟩
      · exact funext fun _ => congrArg γ (h 1 le_rfl)
      · rw [sweepDiagram, hq]
        refine dim_paint_line.2.trans ⟨fun h i hi => ?_, fun h => h 0 one_pos⟩
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
        exact h
    · refine ⟨fun _ i => p i, contDiff_const, fun _ _ _ => rfl, ?_⟩
      refine ((tendsto_coords p).eventually (H.eventually_vertex (congrArg _ hk))).mono
        fun q hq => ?_
      refine ⟨fun h i _ => ?_, fun h => ?_⟩
      · have := hq h
        fin_cases i
        exacts [congrArg Prod.snd this, congrArg Prod.fst this]
      · rw [show q = p from funext fun i => Subtype.ext (h i i.2), hk]
  boundary p i hi := by
    have hd : (sweepDiagram a P p).dim < 2 := by omega
    have hm : ((p 0 : ℝ), sweepDiagram a P p) ∈ P (p 1) := (H.slice _).mem_iff.2 ⟨rfl, hd⟩
    fin_cases i
    · exact ((H.slice _).mem _ hm).1
    · refine H.mem_Ioo_of_vertex hm ?_
      change 1 < 2 - (sweepDiagram a P p).dim at hi
      change (sweepDiagram a P p).dim = 0
      omega

omit H in
/-- A segment that is given by a list of lines crosses them. -/
theorem crosses_of_paint {φ : I → StratumLabel G} {s : I} :
    ∀ {B : List (ℝ × StratumLabel G)} {w : List (D.D2 × ℤˣ)} {c : D.D3} {r : I},
      (B.Pairwise fun p q => p.1 < q.1) → B.map Prod.snd = w.map .line →
      (∀ q ∈ B, (r : ℝ) < q.1 ∧ q.1 < s) → (∀ x ∈ Ioo r s, φ x = paint c B x) →
      Crosses φ c w r s
  | [], [], _, _, _, _, _, h => h
  | p :: B, z :: w, c, r, hs, hB, hr, h => by
    rw [List.pairwise_cons] at hs
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hB
    have hp := hr p List.mem_cons_self
    lift p.1 to I using ⟨r.2.1.trans hp.1.le, hp.2.le.trans s.2.2⟩ with t ht
    refine ⟨t, hp, fun x hx => (h x ⟨hx.1, hx.2.trans hp.2⟩).trans ?_, (h t hp).trans ?_,
      crosses_of_paint hs.2 hB.2 (fun q hq => ⟨?_, (hr q (List.mem_cons_of_mem p hq)).2⟩)
      fun x hx => (h x ⟨hp.1.trans hx.1, hx.2⟩).trans ?_⟩
    · exact if_pos (ht ▸ hx.2)
    · simp [paint, ht, hB.1]
    · exact hs.1 q hq
    · have : p.1 < x := ht ▸ hx.1
      rw [← hB.1]
      simp only [paint, if_neg this.not_gt, if_neg this.ne']

/-- **Moving lists draw string diagrams.** -/
theorem isStringDiagram : IsStringDiagram f g (sweepDiagram a P) where
  stratified := by
    have h := H.isLocallyProgressiveSquare.isProgressiveStratification
    refine ⟨.ofDimFun _ h, CubeStratification.isProgressive_ofDimFun h, ?_⟩
    rintro ⟨_, r, rfl⟩ p (hp : p ∈ dimStratum _ r)
    refine ⟨IsGraphStratification.dim_eq_of_mem_dimStratum hp, fun q hq => ?_⟩
    refine isPreconnected_connectedComponentIn.induction₂ (fun p q => sweepDiagram a P q =
      sweepDiagram a P p) (fun t ht => ?_) (fun x y z _ _ _ h h' => h'.trans h)
      (fun x y _ _ h => h.symm) hp hq
    have hd := IsGraphStratification.dim_eq_of_mem_dimStratum ht
    suffices ∀ᶠ q in 𝓝 t, (sweepDiagram a P q).dim = (sweepDiagram a P t).dim →
        sweepDiagram a P q = sweepDiagram a P t by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with q hq h
      exact h ((IsGraphStratification.dim_eq_of_mem_dimStratum hq).trans hd.symm)
    rcases hk : sweepDiagram a P t with c | c | v
    · exact ((tendsto_coords t).eventually (H.eventually_region hk)).mono fun q hq _ => hq
    · obtain ⟨γ, -, -, hγ⟩ := H.eventually_line hk
      refine ((tendsto_coords t).eventually hγ).mono fun q hq h => ?_
      rw [sweepDiagram, hq] at h ⊢
      rw [dim_paint_line.2.1 h]
      simp [paint]
    · exact ((tendsto_coords t).eventually (H.eventually_vertex (congrArg _ hk))).mono fun q hq h =>
        (congrArg (sweepDiagram a P) (funext fun i => Subtype.ext (by
          have := hq h
          fin_cases i
          exacts [congrArg Prod.snd this, congrArg Prod.fst this]))).trans hk
  relations p := by
    obtain ⟨η, hη, h⟩ := H.exists_window (p 1) (p 0)
    have h1 := (continuous_subtype_val.tendsto (p 0)).eventually (eventually_abs_sub_lt (p 0) hη)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with r hr hr'
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs'
    replace hr' : (r : ℝ) < p 0 := hr'
    replace hs' : (p 0 : ℝ) < s := hs'
    rw [abs_lt] at hr hs
    have hε : 0 < min ((p 0 : ℝ) - r) (s - p 0) := lt_min (by linarith) (by linarith)
    have key : ∀ (y : I) (w : List (D.D2 × ℤˣ)) (B : List (ℝ × StratumLabel G)),
        (B.Pairwise fun p q => p.1 < q.1) → B.map Prod.snd = w.map .line →
        (∀ q ∈ B, |q.1 - p 0| < min ((p 0 : ℝ) - r) (s - p 0)) →
        (∀ t : ℝ, |t - p 0| < η → paint a (P y) t = paint (sweepDiagram a P p).start B t) →
        Crosses (fun x => sweepDiagram a P ![x, y]) (sweepDiagram a P p).start w r s := by
      refine fun y w B hB hw hq hy => crosses_of_paint hB hw (fun q h => ?_) fun x hx => hy x ?_
      · have := abs_lt.1 (hq q h)
        constructor
        · linarith [min_le_left ((p 0 : ℝ) - r) (s - p 0)]
        · linarith [min_le_right ((p 0 : ℝ) - r) (s - p 0)]
      · have h1 : (r : ℝ) < x := hx.1
        have h2 : (x : ℝ) < s := hx.2
        rw [abs_lt]
        constructor <;> linarith
    have h3 := (continuous_subtype_val.tendsto (p 1)).eventually
      (h _ ⟨hε, (min_le_left _ _).trans (by linarith)⟩)
    constructor <;> filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with y hy hy'
    · obtain ⟨B, hB, h | h | h, hq, ht⟩ := hy
      · exact absurd h.1 (Subtype.coe_lt_coe.2 hy').ne'
      · exact key y _ B hB h.2 hq ht
      · exact absurd h.1 (Subtype.coe_lt_coe.2 hy').not_gt
    · obtain ⟨B, hB, h | h | h, hq, ht⟩ := hy
      · exact absurd h.1 (Subtype.coe_lt_coe.2 hy').ne
      · exact absurd h.1 (Subtype.coe_lt_coe.2 hy').not_gt
      · exact key y _ B hB h.2 hq ht
  right := by
    obtain ⟨δ, hδ, h1, -⟩ := H.ends
    refine ⟨?_, crosses_of_paint (H.slice 1).sorted H.right (fun q hq => ((H.slice 1).mem q hq).1)
      fun x _ => rfl⟩
    filter_upwards [(continuous_subtype_val.tendsto (1 : I)).eventually
      (lt_mem_nhds (show 1 - δ < ((1 : I) : ℝ) by simpa using hδ))] with y hy x
    exact congrArg (paint a · x) (h1 y hy)
  left := by
    obtain ⟨δ, hδ, -, h0⟩ := H.ends
    refine ⟨?_, crosses_of_paint (H.slice 0).sorted H.left (fun q hq => ((H.slice 0).mem q hq).1)
      fun x _ => rfl⟩
    filter_upwards [(continuous_subtype_val.tendsto (0 : I)).eventually
      (gt_mem_nhds (show ((0 : I) : ℝ) < δ from hδ))] with y hy x
    exact congrArg (paint a · x) (h0 y hy)
  injOn p hp q hq h := by
    have hp' : ((p 0 : ℝ), sweepDiagram a P p) ∈ P (p 1) :=
      (H.slice _).mem_iff.2 ⟨rfl, hp.trans_lt two_pos⟩
    have hq' : ((q 0 : ℝ), sweepDiagram a P q) ∈ P (q 1) :=
      (H.slice _).mem_iff.2 ⟨rfl, hq.trans_lt two_pos⟩
    have h' : p 1 = q 1 := h
    rw [← h'] at hq'
    have := congrArg Prod.fst (H.vertex_unique _ _ hp' _ hq' hp hq)
    funext i
    fin_cases i
    exacts [Subtype.ext this, h']

end IsSweep

end DefectTQFT.StringDiagram
