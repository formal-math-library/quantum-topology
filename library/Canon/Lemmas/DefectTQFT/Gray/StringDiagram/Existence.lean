/-
Every sequence of steps is read from a string diagram.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Reading

/-!
# String diagrams of sequences of steps

A sequence of steps is drawn step by step from the right to the left: in a short piece of the
diagram the lines of the block run into the new vertex and those of the new block leave it.

* `StringDiagram.IsSweep.glue`: diagrams next to each other.
* `StringDiagram.IsSweep.whisker`: a diagram between parallel lines.
* `StringDiagram.exists_isSweep`: the diagram of a sequence of steps.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

namespace IsSweep

variable {f g h : SurfaceWord D a b} {P Q : ℝ → List (ℝ × StratumLabel G)}

/-- **Two diagrams next to each other**, the second one to the left of `d`. -/
theorem glue (H : IsSweep f g P) (K : IsSweep g h Q) {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (he : ∀ᶠ y in 𝓝 d, Q y = P y) : IsSweep f h fun y => if y < d then Q y else P y := by
  set R : ℝ → List (ℝ × StratumLabel G) := fun y => if y < d then Q y else P y
  have hP : ∀ {y}, d ≤ y → ∀ᶠ z in 𝓝 y, R z = P z := fun {y} hy => by
    rcases hy.eq_or_lt with rfl | hy
    · exact he.mono fun z hz => by simp only [R, hz, ite_self]
    · exact (lt_mem_nhds hy).mono fun z hz => if_neg (not_lt.2 hz.le)
  have hQ : ∀ {y}, y < d → ∀ᶠ z in 𝓝 y, R z = Q z := fun hy => (gt_mem_nhds hy).mono fun z hz =>
    if_pos hz
  have key : ∀ y, (∃ f' g' : SurfaceWord D a b, ∃ S, IsSweep f' g' S ∧ ∀ᶠ z in 𝓝 y, R z = S z) :=
    fun y => (lt_or_ge y d).elim (fun h => ⟨_, _, _, K, hQ h⟩) fun h => ⟨_, _, _, H, hP h⟩
  refine ⟨fun y => ?_, fun y ε hε => ?_, fun y ε hε => ?_, fun {y x c} h => ?_, fun y => ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨_, _, S, hS, e⟩ := key y
    rw [e.self_of_nhds]
    exact hS.slice y
  · obtain ⟨_, _, S, hS, e⟩ := key y
    filter_upwards [hS.near_right y hε, nhdsWithin_le_nhds e] with z h1 h2
    rwa [e.self_of_nhds, h2]
  · obtain ⟨_, _, S, hS, e⟩ := key y
    filter_upwards [hS.near_left y hε, nhdsWithin_le_nhds e] with z h1 h2
    rwa [e.self_of_nhds, h2]
  · obtain ⟨_, _, S, hS, e⟩ := key y
    rw [e.self_of_nhds] at h
    obtain ⟨γ, hγ, hγx, h⟩ := hS.smooth h
    refine ⟨γ, hγ, hγx, ?_⟩
    filter_upwards [h, e] with z h1 h2
    rwa [h2]
  · obtain ⟨_, _, S, hS, e⟩ := key y
    rw [e.self_of_nhds]
    exact hS.vertex_unique y
  · obtain ⟨δ, hδ, h1, -⟩ := H.ends
    obtain ⟨δ', hδ', -, h0⟩ := K.ends
    have e1 : R 1 = P 1 := if_neg (not_lt.2 hd.2.le)
    have e0 : R 0 = Q 0 := if_pos hd.1
    refine ⟨min (min δ (1 - d)) (min δ' d), lt_min (lt_min hδ (sub_pos.2 hd.2)) (lt_min hδ' hd.1),
      fun y hy => ?_, fun y hy => ?_⟩
    · have h2 := (min_le_left (min δ (1 - d)) (min δ' d)).trans (min_le_left _ _)
      have h3 := (min_le_left (min δ (1 - d)) (min δ' d)).trans (min_le_right _ _)
      rw [e1, ← h1 y (by linarith)]
      exact if_neg (by linarith)
    · have h2 := (min_le_right (min δ (1 - d)) (min δ' d)).trans (min_le_left _ _)
      have h3 := (min_le_right (min δ (1 - d)) (min δ' d)).trans (min_le_right _ _)
      rw [e0, ← h0 y (by linarith)]
      exact if_pos (by linarith)
  · rw [show R 1 = P 1 from if_neg (not_lt.2 hd.2.le)]
    exact H.right
  · rw [show R 0 = Q 0 from if_pos hd.1]
    exact K.left

/-- **A diagram between parallel lines.** -/
theorem whisker {c d : D.D3} {v w : SurfaceWord D c d} {M : ℝ → List (ℝ × StratumLabel G)}
    (H : IsSweep v w M) {l : SurfaceWord D a c} {r : SurfaceWord D d b}
    {A C : List (ℝ × StratumLabel G)} (hA : A.map Prod.snd = l.letters.map .line)
    (hC : C.map Prod.snd = r.letters.map .line)
    (hs : ∀ y, (A ++ (M y ++ C)).Pairwise fun p q => p.1 < q.1)
    (hA' : ∀ p ∈ A, p.1 ∈ Ioo (0 : ℝ) 1) (hC' : ∀ p ∈ C, p.1 ∈ Ioo (0 : ℝ) 1) :
    IsSweep (l.comp (v.comp r)) (l.comp (w.comp r)) fun y => A ++ (M y ++ C) where
  slice y := by
    refine ⟨hs y, ?_, fun p hp => ?_⟩
    · rw [List.map_append, List.map_append, hA, hC]
      exact (joins_line_iff.2 l.isChain).append
        ((H.slice y).joins.append (joins_line_iff.2 r.isChain))
    · have hd : ∀ {B : List (ℝ × StratumLabel G)} {u : List (D.D2 × ℤˣ)},
          B.map Prod.snd = u.map .line → ∀ p ∈ B, p.2.dim < 2 := fun hB p hp =>
        (dim_eq_one_of_map hB hp).trans_lt one_lt_two
      rcases List.mem_append.1 hp with hp | hp
      · exact ⟨hA' p hp, hd hA p hp⟩
      rcases List.mem_append.1 hp with hp | hp
      exacts [(H.slice y).mem p hp, ⟨hC' p hp, hd hC p hp⟩]
  near_right y ε hε := (H.near_right y hε).mono fun z hz =>
    (Near.refl hε (fun _ => rfl) hA).append (hz.append (Near.refl hε (fun _ => rfl) hC))
  near_left y ε hε := (H.near_left y hε).mono fun z hz =>
    (Near.refl hε (fun _ => rfl) hA).append (hz.append (Near.refl hε (fun _ => rfl) hC))
  smooth {y x z} h := by
    rcases List.mem_append.1 h with h | h
    · exact ⟨fun _ => x, contDiff_const, rfl, .of_forall fun _ => List.mem_append_left _ h⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨γ, hγ, hγx, h⟩ := H.smooth h
      exact ⟨γ, hγ, hγx, h.mono fun _ h => List.mem_append_right _ (List.mem_append_left _ h)⟩
    · exact ⟨fun _ => x, contDiff_const, rfl,
        .of_forall fun _ => List.mem_append_right _ (List.mem_append_right _ h)⟩
  vertex_unique y p hp q hq hpd hqd := by
    have key : ∀ p ∈ A ++ (M y ++ C), p.2.dim = 0 → p ∈ M y := fun p hp h => by
      rcases List.mem_append.1 hp with hp | hp
      · exact absurd ((dim_eq_one_of_map hA hp).symm.trans h) one_ne_zero
      rcases List.mem_append.1 hp with hp | hp
      exacts [hp, absurd ((dim_eq_one_of_map hC hp).symm.trans h) one_ne_zero]
    exact H.vertex_unique y p (key p hp hpd) q (key q hq hqd) hpd hqd
  ends := by
    obtain ⟨δ, hδ, h1, h0⟩ := H.ends
    exact ⟨δ, hδ, fun y hy => by rw [h1 y hy], fun y hy => by rw [h0 y hy]⟩
  right := by
    rw [List.map_append, List.map_append, hA, hC, H.right, ← List.map_append, ← List.map_append]
    rfl
  left := by
    rw [List.map_append, List.map_append, hA, hC, H.left, ← List.map_append, ← List.map_append]
    rfl

end IsSweep

/-- Lines that move a little. -/
theorem Near.of_map {ε : ℝ} {w : StratumLabel G → List (D.D2 × ℤˣ)} (hw : ∀ z, w (.line z) = [z])
    {F F' : ℝ → ℝ} : ∀ {B : List (ℝ × StratumLabel G)} {v : List (D.D2 × ℤˣ)},
      B.map Prod.snd = v.map .line → (∀ p ∈ B, dist (F' p.1) (F p.1) < ε) →
      Near ε w (B.map (Prod.map F id)) (B.map (Prod.map F' id))
  | [], _, _, _ => .nil
  | p :: B, z :: v, h, hε => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    refine .cons (B := [Prod.map F' id p]) ?_ (fun q hq => ?_)
      (of_map hw h.2 fun q hq => hε q (List.mem_cons_of_mem _ hq))
    · simp only [Prod.map_apply', List.map_singleton, id, h.1, hw]
    · rw [List.mem_singleton.1 hq]
      exact hε p List.mem_cons_self

theorem contract_mem {r s t x m : ℝ} (ht : t ∈ Ioo r s) (hx : x ∈ Ioo r s)
    (hm : m ∈ Icc (0 : ℝ) 1) : t + m * (x - t) ∈ Ioo r s := by
  convert convex_Ioo r s ht hx (sub_nonneg.2 hm.2) hm.1 (sub_add_cancel _ _) using 1
  simp only [smul_eq_mul]
  ring

/-- The lists of a diagram with one vertex `k`, at the height `c` and the position `t`. The lines
`B` run into it, and the lines `B'` leave it. -/
noncomputable def vertexList (k : StratumLabel G) (t c : ℝ) (ρ : ℝ → ℝ)
    (B B' : List (ℝ × StratumLabel G)) (y : ℝ) : List (ℝ × StratumLabel G) :=
  if y < c then B'.map (Prod.map (fun x => t + ρ y * (x - t)) id) else
    if y = c then [(t, k)] else B.map (Prod.map (fun x => t + ρ y * (x - t)) id)

/-- The lines and the vertex stay in the interval of their ends. -/
theorem mem_Ioo_of_mem_vertexList {k : StratumLabel G} {r s t c : ℝ} {ρ : ℝ → ℝ}
    {B B' : List (ℝ × StratumLabel G)} (ht : t ∈ Ioo r s) (hB : ∀ p ∈ B, p.1 ∈ Ioo r s)
    (hB' : ∀ p ∈ B', p.1 ∈ Ioo r s) (hρ : ∀ y, ρ y ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    ∀ p ∈ vertexList k t c ρ B B' y, p.1 ∈ Ioo r s := by
  unfold vertexList
  split_ifs
  · exact List.forall_mem_map.2 fun p hp => contract_mem ht (hB' p hp) (hρ y)
  · exact fun p hp => by rwa [List.mem_singleton.1 hp]
  · exact List.forall_mem_map.2 fun p hp => contract_mem ht (hB p hp) (hρ y)

/-- There is only one vertex. -/
theorem eq_of_mem_vertexList {k : StratumLabel G} {t c : ℝ} {ρ : ℝ → ℝ}
    {B B' : List (ℝ × StratumLabel G)} (hB : ∀ p ∈ B, p.2.dim = 1) (hB' : ∀ p ∈ B', p.2.dim = 1)
    {y : ℝ} {p : ℝ × StratumLabel G} (hp : p ∈ vertexList k t c ρ B B' y) (hd : p.2.dim = 0) :
    y = c ∧ p = (t, k) := by
  unfold vertexList at hp
  split_ifs at hp with h1 h2
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact absurd ((hB' q hq).symm.trans hd) one_ne_zero
  · exact ⟨h2, List.mem_singleton.1 hp⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact absurd ((hB q hq).symm.trans hd) one_ne_zero

/-- The lines of a word, moved towards a point. -/
theorem isSegment_lines {v : SurfaceWord D a b} {B : List (ℝ × StratumLabel G)}
    (hB : B.map Prod.snd = v.letters.map .line) (hs : B.Pairwise fun p q => p.1 < q.1)
    (hm : ∀ p ∈ B, p.1 ∈ Ioo (0 : ℝ) 1) {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsSegment a b (B.map (Prod.map (fun x => t + r * (x - t)) id)) := by
  refine ⟨List.pairwise_map.2 (hs.imp fun {p q} h => ?_), ?_,
    List.forall_mem_map.2 fun p hp => ⟨?_, ?_⟩⟩
  · have := mul_lt_mul_of_pos_left (sub_lt_sub_right h t) hr.1
    simpa using this
  · rw [List.map_map]
    exact (congrArg (Joins a · b) hB).mpr (joins_line_iff.2 v.isChain)
  · exact contract_mem ht (hm p hp) ⟨hr.1.le, hr.2⟩
  · exact (dim_eq_one_of_map hB hp).trans_lt one_lt_two

/-- **A diagram with one vertex.** -/
theorem isSweep_vertexList {v w : SurfaceWord D a b} (x : G v w) {t c e : ℝ} {ρ : ℝ → ℝ}
    {B B' : List (ℝ × StratumLabel G)} (hB : B.map Prod.snd = v.letters.map .line)
    (hB' : B'.map Prod.snd = w.letters.map .line) (hs : B.Pairwise fun p q => p.1 < q.1)
    (hs' : B'.Pairwise fun p q => p.1 < q.1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ p ∈ B, p.1 ∈ Ioo (0 : ℝ) 1) (hm' : ∀ p ∈ B', p.1 ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hce : e < c) (hce' : c + e < 1) (hρ : ContDiff ℝ ∞ ρ) (hρc : ρ c = 0)
    (hρ0 : ∀ y, y ≠ c → ρ y ∈ Ioc (0 : ℝ) 1) (hρ1 : ∀ y, e ≤ |y - c| → ρ y = 1) :
    IsSweep v w (vertexList (.vertex x) t c ρ B B') := by
  set M := vertexList (.vertex x) t c ρ B B'
  have hlt : ∀ {y}, y < c → M y = B'.map (Prod.map (fun x => t + ρ y * (x - t)) id) :=
    fun h => if_pos h
  have heq : M c = [(t, .vertex x)] := (if_neg (lt_irrefl c)).trans (if_pos rfl)
  have hgt : ∀ {y}, c < y → M y = B.map (Prod.map (fun x => t + ρ y * (x - t)) id) := fun h =>
    (if_neg h.not_gt).trans (if_neg h.ne')
  have hnear : ∀ {B : List (ℝ × StratumLabel G)} {y ε : ℝ}, 0 < ε → ∀ᶠ z in 𝓝 y,
      ∀ p ∈ B, dist (t + ρ z * (p.1 - t)) (t + ρ y * (p.1 - t)) < ε := fun {B y ε} hε =>
    (eventually_all_finite (List.finite_toSet B)).2 fun p _ => by
      have : Continuous fun z => t + ρ z * (p.1 - t) := by
        have := hρ.continuous
        fun_prop
      exact Metric.tendsto_nhds.1 (this.tendsto y) ε hε
  have hmap : ∀ (B : List (ℝ × StratumLabel G)) (r : ℝ),
      (B.map (Prod.map (fun x => t + r * (x - t)) id)).map Prod.snd = B.map Prod.snd := by
    intro B r
    rw [List.map_map]
    rfl
  have hne : ∀ {y}, y ≠ c → ∃ (B : List (ℝ × StratumLabel G)) (u : List (D.D2 × ℤˣ)),
      B.map Prod.snd = u.map .line ∧
        ∀ᶠ z in 𝓝 y, M z = B.map (Prod.map (fun x => t + ρ z * (x - t)) id) := fun {y} h => by
    rcases h.lt_or_gt with h | h
    · exact ⟨B', _, hB', (gt_mem_nhds h).mono fun _ => hlt⟩
    · exact ⟨B, _, hB, (lt_mem_nhds h).mono fun _ => hgt⟩
  have hnear' : ∀ {y ε : ℝ} {u : StratumLabel G → List (D.D2 × ℤˣ)}, y ≠ c → 0 < ε →
      (∀ z, u (.line z) = [z]) → ∀ᶠ z in 𝓝 y, Near ε u (M y) (M z) := fun {y ε u} hy hε hu => by
    obtain ⟨B, _, hB, h⟩ := hne hy
    rw [h.self_of_nhds]
    filter_upwards [h, hnear (B := B) hε] with z hz hz'
    rw [hz]
    exact .of_map hu hB hz'
  have hnearc : ∀ {z ε : ℝ} {u : StratumLabel G → List (D.D2 × ℤˣ)} {B : List (ℝ × StratumLabel G)},
      B.map Prod.snd = (u (.vertex x)).map .line →
      (∀ p ∈ B, dist (t + ρ z * (p.1 - t)) (t + ρ c * (p.1 - t)) < ε) →
      Near ε u [(t, .vertex x)] (B.map (Prod.map (fun x => t + ρ z * (x - t)) id)) :=
    fun {z ε u B} hB h => by
      rw [← List.append_nil (B.map _)]
      refine .cons ((hmap B _).trans hB) (List.forall_mem_map.2 fun p hp => ?_) .nil
      have := h p hp
      rwa [hρc, zero_mul, add_zero] at this
  refine ⟨fun y => ?_, fun y ε hε => ?_, fun y ε hε => ?_, fun {y r z} h => ?_, fun y => ?_, ?_,
    ?_, ?_⟩
  · rcases lt_trichotomy y c with h | rfl | h
    · rw [hlt h]
      exact isSegment_lines hB' hs' hm' ht (hρ0 y h.ne)
    · rw [heq]
      exact ⟨List.pairwise_singleton _ _, ⟨rfl, rfl⟩, fun p hp => by
        rw [List.mem_singleton.1 hp]
        exact ⟨ht, two_pos⟩⟩
    · rw [hgt h]
      exact isSegment_lines hB hs hm ht (hρ0 y h.ne')
  · by_cases hy : y = c
    · rw [hy, heq]
      filter_upwards [nhdsWithin_le_nhds (hnear hε), self_mem_nhdsWithin] with z hz hcz
      rw [hgt hcz]
      exact hnearc hB hz
    · exact nhdsWithin_le_nhds (hnear' hy hε fun _ => rfl)
  · by_cases hy : y = c
    · rw [hy, heq]
      filter_upwards [nhdsWithin_le_nhds (hnear hε), self_mem_nhdsWithin] with z hz hcz
      rw [hlt hcz]
      exact hnearc hB' hz
    · exact nhdsWithin_le_nhds (hnear' hy hε fun _ => rfl)
  · by_cases hy : y = c
    · rw [hy, heq, List.mem_singleton] at h
      exact absurd (Prod.mk.inj h).2 (by simp)
    · obtain ⟨B, _, -, hM⟩ := hne hy
      rw [hM.self_of_nhds, List.mem_map] at h
      obtain ⟨p, hp, hpr⟩ := h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hpr
      refine ⟨fun z => t + ρ z * (p.1 - t), contDiff_const.add (hρ.mul contDiff_const), rfl, ?_⟩
      filter_upwards [hM] with z hz
      rw [hz, ← h2]
      exact List.mem_map_of_mem (f := Prod.map (fun x => t + ρ z * (x - t)) id) hp
  · by_cases hy : y = c
    · rw [hy, heq]
      exact fun p hp q hq _ _ => (List.mem_singleton.1 hp).trans (List.mem_singleton.1 hq).symm
    · obtain ⟨B, _, hB, hM⟩ := hne hy
      rw [hM.self_of_nhds]
      exact fun p hp _ _ h _ =>
        absurd ((dim_eq_one_of_map ((hmap B _).trans hB) hp).symm.trans h) one_ne_zero
  · refine ⟨min (c - e) (1 - (c + e)), lt_min (sub_pos.2 hce) (sub_pos.2 hce'), fun y hy => ?_,
      fun y hy => ?_⟩
    · have h1 := min_le_right (c - e) (1 - (c + e))
      rw [hgt (by linarith), hgt (by linarith), hρ1 y (le_abs.2 (.inl (by linarith))),
        hρ1 1 (le_abs.2 (.inl (by linarith)))]
    · have h1 := min_le_left (c - e) (1 - (c + e))
      rw [hlt (by linarith), hlt (by linarith), hρ1 y (le_abs.2 (.inr (by linarith))),
        hρ1 0 (le_abs.2 (.inr (by linarith)))]
  · rw [hgt (by linarith), hmap, hB]
  · rw [hlt (by linarith), hmap, hB']

/-- The lines of a word can be put into any interval. -/
theorem exists_lines_between : ∀ (u : List (D.D2 × ℤˣ)) {r s : ℝ}, r < s →
    ∃ B : List (ℝ × StratumLabel G), (B.Pairwise fun p q => p.1 < q.1) ∧
      B.map Prod.snd = u.map .line ∧ ∀ p ∈ B, p.1 ∈ Ioo r s
  | [], _, _, _ => ⟨[], .nil, rfl, by simp⟩
  | z :: u, r, s, h => by
    obtain ⟨m, hm⟩ := exists_between h
    obtain ⟨B, hs, hB, hBm⟩ := exists_lines_between u hm.2
    refine ⟨(m, .line z) :: B, List.pairwise_cons.2 ⟨fun p hp => (hBm p hp).1, hs⟩, congrArg _ hB,
      fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [hm, ⟨hm.1.trans (hBm p hp).1, (hBm p hp).2⟩]

/-- Parallel lines. -/
theorem isSweep_const {f : SurfaceWord D a b} {B : List (ℝ × StratumLabel G)}
    (hB : B.map Prod.snd = f.letters.map .line) (hs : B.Pairwise fun p q => p.1 < q.1)
    (hm : ∀ p ∈ B, p.1 ∈ Ioo (0 : ℝ) 1) : IsSweep f f fun _ => B where
  slice _ := ⟨hs, hB ▸ joins_line_iff.2 f.isChain, fun p hp =>
    ⟨hm p hp, (dim_eq_one_of_map hB hp).trans_lt one_lt_two⟩⟩
  near_right _ _ hε := .of_forall fun _ => .refl hε (fun _ => rfl) hB
  near_left _ _ hε := .of_forall fun _ => .refl hε (fun _ => rfl) hB
  smooth {_ x _} h := ⟨fun _ => x, contDiff_const, rfl, .of_forall fun _ => h⟩
  vertex_unique _ _ hp _ _ h := absurd ((dim_eq_one_of_map hB hp).symm.trans h) one_ne_zero
  ends := ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
  right := hB
  left := hB

/-- There is an interval that contains the middle part of a list of points only. -/
theorem exists_interval {A B C : List (ℝ × StratumLabel G)}
    (h : (A ++ (B ++ C)).Pairwise fun p q => p.1 < q.1)
    (hm : ∀ p ∈ A ++ (B ++ C), p.1 ∈ Ioo (0 : ℝ) 1) :
    ∃ r s : ℝ, r < s ∧ 0 ≤ r ∧ s ≤ 1 ∧ (∀ p ∈ A, p.1 ≤ r) ∧ (∀ p ∈ C, s ≤ p.1) ∧
      ∀ p ∈ B, p.1 ∈ Ioo r s := by
  obtain ⟨r, hr, hr'⟩ := exists_max_image (insert 0 (Prod.fst '' {p | p ∈ A})) id
    (((List.finite_toSet A).image _).insert 0) (insert_nonempty _ _)
  obtain ⟨s, hs, hs'⟩ := exists_min_image (insert 1 (Prod.fst '' {p | p ∈ C})) id
    (((List.finite_toSet C).image _).insert 1) (insert_nonempty _ _)
  rw [List.pairwise_append, List.pairwise_append] at h
  simp only [List.mem_append] at h hm
  have h1 : ∀ p, p ∈ B ∨ p ∈ C → r < p.1 := fun p hp => by
    rcases hr with rfl | ⟨q, hq, rfl⟩
    exacts [(hm p (.inr hp)).1, h.2.2 q hq p hp]
  have h2 : ∀ p, p ∈ A ∨ p ∈ B → p.1 < s := fun p hp => by
    rcases hs with rfl | ⟨q, hq, rfl⟩
    · exact (hm p (hp.imp_right .inl)).2
    · exact hp.elim (fun hp => h.2.2 p hp q (.inr hq)) fun hp => h.2.1.2.2 p hp q hq
  refine ⟨r, s, ?_, hr' 0 (.inl rfl), hs' 1 (.inl rfl), fun p hp => hr' _ (.inr ⟨p, hp, rfl⟩),
    fun p hp => hs' _ (.inr ⟨p, hp, rfl⟩), fun p hp => ⟨h1 p (.inl hp), h2 p (.inr hp)⟩⟩
  rcases hs with rfl | ⟨q, hq, rfl⟩
  · rcases hr with rfl | ⟨q, hq, rfl⟩
    exacts [one_pos, (hm q (.inl hq)).2]
  · exact h1 q (.inr hq)

/-- **One more vertex** at the left side of a diagram. -/
theorem IsSweep.exists_cons {f g h : SurfaceWord D a b} {P : ℝ → List (ℝ × StratumLabel G)}
    (H : IsSweep f g P) {X : StepSequence G f g} (hX : IsReading X (sweepDiagram a P))
    (s : Step G g h) : ∃ Q, IsSweep f h Q ∧ IsReading (X.cons s) (sweepDiagram a Q) := by
  obtain ⟨c, d, l, v, w, r, x, rfl, rfl⟩ := s
  obtain ⟨L, hL, hLP, hXL⟩ := hX
  obtain ⟨δ, hδ, -, h0⟩ := H.ends
  obtain ⟨A, E, e, hA, hE⟩ := List.map_eq_append_iff.1 (H.left.trans List.map_append)
  obtain ⟨B, C, rfl, hB, hC⟩ := List.map_eq_append_iff.1 (hE.trans List.map_append)
  have hs := (H.slice 0).sorted
  have hm := fun p hp => ((H.slice 0).mem p hp).1
  rw [e] at hs hm
  obtain ⟨r₀, s₀, hrs, hr₀, hs₀, hAr, hCs, hBrs⟩ := exists_interval hs hm
  obtain ⟨t, ht⟩ := exists_between hrs
  obtain ⟨B', hs', hB', hBrs'⟩ := exists_lines_between (G := G) w.letters hrs
  have hsub : Ioo r₀ s₀ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hr₀ hs₀
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η > 0, 8 * η ≤ δ ∧ 8 * η ≤ 1 :=
    ⟨min δ 1 / 8, by positivity, by linarith [min_le_left δ 1], by linarith [min_le_right δ 1]⟩
  set ρ : ℝ → ℝ := fun y => Real.smoothTransition (((y - 2 * η) / η) ^ 2)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const _).pow 2)
  have hρ1 : ∀ y, η ≤ |y - 2 * η| → ρ y = 1 := fun y hy => by
    refine Real.smoothTransition.one_of_one_le ((one_le_sq_iff_one_le_abs _).2 ?_)
    rwa [abs_div, abs_of_pos hη, one_le_div hη]
  have hsA := List.pairwise_append.1 hs
  have hsC := List.pairwise_append.1 hsA.2.1
  have hM := isSweep_vertexList x hB hB' hsC.1 hs' (hsub ht) (fun p hp => hsub (hBrs p hp))
    (fun p hp => hsub (hBrs' p hp)) hη (show η < 2 * η by linarith) (by linarith) hρ
    (Real.smoothTransition.zero_of_nonpos (by simp))
    (fun y hy => ⟨Real.smoothTransition.pos_of_pos (sq_pos_iff.2 (div_ne_zero (sub_ne_zero.2 hy)
      hη.ne')), Real.smoothTransition.le_one _⟩) hρ1
  set M := vertexList (.vertex x) t (2 * η) ρ B B'
  have hMm : ∀ y, ∀ p ∈ M y, p.1 ∈ Ioo r₀ s₀ := mem_Ioo_of_mem_vertexList ht hBrs hBrs' fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hMc : M (2 * η) = [(t, .vertex x)] := (if_neg (lt_irrefl _)).trans (if_pos rfl)
  have hMB : ∀ y, 3 * η < y → M y = B := fun y hy => by
    refine (if_neg (by linarith)).trans ((if_neg (by linarith)).trans ?_)
    have e1 : (fun x : ℝ => t + ρ y * (x - t)) = id := funext fun x => by
      rw [hρ1 y (le_abs.2 (.inl (by linarith))), one_mul, add_sub_cancel, id]
    rw [e1, Prod.map_id, List.map_id]
  have K := hM.whisker hA hC (fun y => List.pairwise_append.2 ⟨hsA.1, List.pairwise_append.2
      ⟨(hM.slice y).sorted, hsC.2.1, fun p hp q hq => (hMm y p hp).2.trans_le (hCs q hq)⟩,
        fun p hp q hq => (hAr p hp).trans_lt ((List.mem_append.1 hq).elim (fun hq => (hMm y q hq).1)
          fun hq => hrs.trans_le (hCs q hq))⟩)
    (fun p hp => hm p (List.mem_append_left _ hp))
    (fun p hp => hm p (List.mem_append_right _ (List.mem_append_right _ hp)))
  have hglue : ∀ᶠ y in 𝓝 (4 * η), A ++ (M y ++ C) = P y := by
    filter_upwards [Ioo_mem_nhds (show 3 * η < 4 * η by linarith) (show 4 * η < 8 * η by linarith)]
      with y hy
    rw [hMB y hy.1, ← e, h0 y (hy.2.trans_le hηδ)]
  have H' := H.glue K (d := 4 * η) ⟨by linarith, by linarith⟩ hglue
  set R : ℝ → List (ℝ × StratumLabel G) := fun y => if y < 4 * η then A ++ (M y ++ C) else P y
  set q₀ : Fin 2 → I := ![⟨t, Ioo_subset_Icc_self (hsub ht)⟩, ⟨2 * η, by linarith, by linarith⟩]
  have hLη : ∀ p ∈ L, 8 * η ≤ p 1 := fun p hp => by
    by_contra hpη
    have h1 := (hLP p).1 hp
    have h2 : (↑(p 0), sweepDiagram a P p) ∈ P (p 1) :=
      (H.slice _).mem_iff.2 ⟨rfl, h1.trans_lt two_pos⟩
    rw [h0 _ ((not_le.1 hpη).trans_le hηδ)] at h2
    exact absurd ((dim_eq_one_of_map H.left h2).symm.trans h1) one_ne_zero
  have hRP : ∀ y, 4 * η ≤ y → R y = P y := fun y hy => if_neg hy.not_gt
  obtain ⟨hq₀, -, -, hqA, hqC⟩ := H'.counts_of_vertex (q := q₀) (k := .vertex x) rfl (A := A)
    (R := C) ((if_pos (show 2 * η < 4 * η by linarith)).trans
      (congrArg (fun m => A ++ (m ++ C)) hMc))
  refine ⟨R, H', q₀ :: L, List.pairwise_cons.2 ⟨fun p hp => ?_, hL⟩, fun p => ?_, ?_⟩
  · have := hLη p hp
    exact Subtype.coe_lt_coe.1 (show 2 * η < p 1 by linarith)
  · rw [List.mem_cons]
    rcases lt_or_ge (p 1 : ℝ) (4 * η) with hp | hp
    · constructor
      · rintro (rfl | hpL)
        · rw [hq₀]
          rfl
        · linarith [hLη p hpL]
      · intro h
        have hm : (↑(p 0), sweepDiagram a R p) ∈ R (p 1) :=
          (H'.slice _).mem_iff.2 ⟨rfl, h.trans_lt two_pos⟩
        rw [show R (p 1) = A ++ (M (p 1) ++ C) from if_pos hp, List.mem_append,
          List.mem_append] at hm
        rcases hm with hm | hm | hm
        · exact absurd ((dim_eq_one_of_map hA hm).symm.trans h) one_ne_zero
        · obtain ⟨h1, h2⟩ := eq_of_mem_vertexList (fun _ => dim_eq_one_of_map hB)
            (fun _ => dim_eq_one_of_map hB') hm h
          refine .inl (funext fun i => Subtype.ext ?_)
          fin_cases i
          exacts [(Prod.mk.inj h2).1, h1]
        · exact absurd ((dim_eq_one_of_map hC hm).symm.trans h) one_ne_zero
    · rw [show sweepDiagram a R p = sweepDiagram a P p from
        congrArg (paint a · (p 0)) (hRP _ hp), ← hLP]
      refine or_iff_right ?_
      rintro rfl
      exact absurd hp (by change ¬ 4 * η ≤ 2 * η; linarith)
  · have hlA := congrArg List.length hA
    have hlC := congrArg List.length hC
    rw [List.length_map, List.length_map] at hlA hlC
    rw [List.map_cons, hq₀, hqA, hqC, hlA, hlC]
    refine congrArg _ (hXL.trans (List.map_congr_left fun p hp => ?_))
    have hp : R (p 1) = P (p 1) := hRP _ (by linarith [hLη p hp])
    have hp' : ∀ y : Fin 2 → I, y 1 = p 1 → sweepDiagram a P y = sweepDiagram a R y := by
      intro y hy
      rw [sweepDiagram, sweepDiagram, hy, hp]
    rw [hp' p rfl]
    simp only [fun z => hp' ![z, p 1] rfl]

/-- **Every sequence of steps is read from a string diagram.** -/
theorem exists_isSweep {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    ∃ P, IsSweep f g P ∧ IsReading X (sweepDiagram a P) := by
  induction X with
  | nil =>
    obtain ⟨B, hs, hB, hm⟩ := exists_lines_between (G := G) f.letters zero_lt_one
    have H := isSweep_const hB hs hm
    refine ⟨_, H, [], .nil, fun p => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, rfl⟩
    have hm : (↑(p 0), sweepDiagram a (fun _ => B) p) ∈ B :=
      (H.slice (p 1)).mem_iff.2 ⟨rfl, h.trans_lt two_pos⟩
    exact absurd ((dim_eq_one_of_map hB hm).symm.trans h) one_ne_zero
  | cons X s ih =>
    obtain ⟨P, H, hX⟩ := ih
    exact H.exists_cons hX s

end DefectTQFT.StringDiagram
