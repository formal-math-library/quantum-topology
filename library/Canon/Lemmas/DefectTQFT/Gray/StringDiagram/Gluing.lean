/-
The two compositions of 2-morphisms by gluing string diagrams.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Existence
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Interpolation
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Lists

/-!
# Gluing string diagrams

The 2-morphisms of the free pre-2-category on a family of generators are composed in two ways. On
progressive string diagrams this is done by compressing each to a half of the square and putting
them side by side, or above each other after moving one to the right and the other to the left. On
the sequences of steps that are read from the diagrams these are `StepSequence.comp` and
`StepSequence.box`.

* `StringDiagram.IsStringDiagram.isReading_beside`: composition.
* `StringDiagram.IsStringDiagram.isReading_grayDiagram`: the Gray product.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b c : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- The diagram `ψ` to the left of the diagram `φ`, each compressed to a half of the square. -/
noncomputable def beside (φ ψ : (Fin 2 → I) → StratumLabel G) (q : Fin 2 → I) : StratumLabel G :=
  if (q 1 : ℝ) < 1 / 2 then ψ ![q 0, projIcc 0 1 zero_le_one (2 * (q 1 : ℝ))]
  else φ ![q 0, projIcc 0 1 zero_le_one (2 * (q 1 : ℝ) - 1)]

/-- The diagram `ψ` above the diagram `φ`, each compressed to a half of the square. -/
noncomputable def above (φ ψ : (Fin 2 → I) → StratumLabel G) (q : Fin 2 → I) : StratumLabel G :=
  if (q 0 : ℝ) < 1 / 2 then φ ![projIcc 0 1 zero_le_one (2 * (q 0 : ℝ)), q 1]
  else ψ ![projIcc 0 1 zero_le_one (2 * (q 0 : ℝ) - 1), q 1]

namespace IsSweep

variable {f g h : SurfaceWord D a b} {P Q : ℝ → List (ℝ × StratumLabel G)}

/-- A diagram stretched in the horizontal direction. -/
theorem rescale (H : IsSweep f g P) {m t : ℝ} (hm : 0 < m) (h0 : t ≤ 0) (h1 : 1 ≤ m + t) :
    IsSweep f g fun y => P (m * y + t) := by
  have hc : Continuous fun y : ℝ => m * y + t := by fun_prop
  obtain ⟨δ, hδ, hδ1, hδ0⟩ := H.ends
  have e1 : P (m * 1 + t) = P 1 := hδ1 _ (by linarith)
  have e0 : P (m * 0 + t) = P 0 := hδ0 _ (by linarith)
  refine ⟨fun y => H.slice _, fun y ε hε => ?_, fun y ε hε => ?_, fun {y x c} h => ?_,
    fun y => H.vertex_unique _, ⟨δ / m, div_pos hδ hm, fun y hy => ?_, fun y hy => ?_⟩, ?_, ?_⟩
  · have : Tendsto (fun y => m * y + t) (𝓝[>] y) (𝓝[>] (m * y + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => add_lt_add_left (mul_lt_mul_of_pos_left hz hm) t⟩
    exact this.eventually (H.near_right _ hε)
  · have : Tendsto (fun y => m * y + t) (𝓝[<] y) (𝓝[<] (m * y + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => add_lt_add_left (mul_lt_mul_of_pos_left hz hm) t⟩
    exact this.eventually (H.near_left _ hε)
  · obtain ⟨γ, hγ, hγx, h⟩ := H.smooth h
    exact ⟨fun y => γ (m * y + t), hγ.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
      hγx, (hc.tendsto y).eventually h⟩
  · rw [e1]
    refine hδ1 _ ?_
    have := (sub_lt_comm.1 hy)
    rw [lt_div_iff₀ hm] at this
    linarith
  · rw [e0]
    refine hδ0 _ ?_
    rw [lt_div_iff₀ hm] at hy
    linarith
  · rw [e1]
    exact H.right
  · rw [e0]
    exact H.left

/-- Two diagrams next to each other, each compressed to a half of the square. -/
theorem beside (H : IsSweep f g P) (K : IsSweep g h Q) (e : P 0 = Q 1) :
    IsSweep f h fun y => if y < 1 / 2 then Q (2 * y + 0) else P (2 * y + -1) := by
  refine (H.rescale two_pos (by norm_num) (by norm_num)).glue
    (K.rescale two_pos le_rfl (by norm_num)) ⟨by norm_num, by norm_num⟩ ?_
  obtain ⟨δ, hδ, -, h0⟩ := H.ends
  obtain ⟨δ', hδ', h1, -⟩ := K.ends
  filter_upwards [Ioo_mem_nhds (show 1 / 2 - δ' / 2 < (1 / 2 : ℝ) by linarith)
    (show (1 / 2 : ℝ) < 1 / 2 + δ / 2 by linarith)] with y hy
  rw [h1 _ (by linarith [hy.1]), h0 _ (by linarith [hy.2]), e]

end IsSweep

/-- A segment whose points are moved, keeping their order. -/
theorem paint_map {F : ℝ → ℝ} (hF : StrictMono F) (x : ℝ) :
    ∀ (l : List (ℝ × StratumLabel G)) (c : D.D3),
      paint c (l.map (Prod.map F id)) (F x) = paint c l x
  | [], _ => rfl
  | p :: l, c => by
    simp only [List.map_cons, paint, Prod.map_fst, Prod.map_snd, hF.lt_iff_lt, hF.injective.eq_iff,
      id, paint_map hF x l]

namespace IsSweep

variable {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c}
  {P Q : ℝ → List (ℝ × StratumLabel G)}

/-- Two diagrams above each other, each compressed to a half of the square, without vertices on the
same vertical segment. -/
theorem above (H : IsSweep f f' P) (K : IsSweep g g' Q)
    (hv : ∀ y, ∀ p ∈ P y, ∀ q ∈ Q y, p.2.dim = 0 → q.2.dim ≠ 0) :
    IsSweep (f.comp g) (f'.comp g') fun y => (P y).map (Prod.map (fun x => x / 2) id) ++
      (Q y).map (Prod.map (fun x => (x + 1) / 2) id) := by
  have hmap (F : ℝ → ℝ) (l : List (ℝ × StratumLabel G)) :
      (l.map (Prod.map F id)).map Prod.snd = l.map Prod.snd := by
    rw [List.map_map]
    rfl
  have hF {ε : ℝ} (x y : ℝ) (h : dist x y < ε) : dist (x / 2) (y / 2) < ε := by
    rw [Real.dist_eq] at h
    rw [Real.dist_eq, ← sub_div, abs_div, abs_two]
    linarith [abs_nonneg (x - y)]
  have hF' {ε : ℝ} (x y : ℝ) (h : dist x y < ε) : dist ((x + 1) / 2) ((y + 1) / 2) < ε :=
    hF _ _ (by simpa using h)
  refine ⟨fun y => ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_, fun p hp => ?_⟩, fun y ε hε => ?_,
    fun y ε hε => ?_, fun {y x c} h => ?_, fun y p hp q hq hpd hqd => ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_map.2 ((H.slice y).sorted.imp fun h => div_lt_div_of_pos_right h two_pos)
  · exact List.pairwise_map.2 ((K.slice y).sorted.imp fun h =>
      div_lt_div_of_pos_right (add_lt_add_left h 1) two_pos)
  · refine List.forall_mem_map.2 fun p hp => List.forall_mem_map.2 fun q hq => ?_
    have h1 := ((H.slice y).mem p hp).1.2
    have h2 := ((K.slice y).mem q hq).1.1
    change p.1 / 2 < (q.1 + 1) / 2
    linarith
  · rw [List.map_append, hmap, hmap]
    exact (H.slice y).joins.append (K.slice y).joins
  · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    · have h := (H.slice y).mem q hq
      exact ⟨⟨by simpa using h.1.1, by change q.1 / 2 < 1; linarith [h.1.2]⟩, h.2⟩
    · have h := (K.slice y).mem q hq
      exact ⟨⟨by change 0 < (q.1 + 1) / 2; linarith [h.1.1], by
        change (q.1 + 1) / 2 < 1; linarith [h.1.2]⟩, h.2⟩
  · filter_upwards [H.near_right y hε, K.near_right y hε] with z h h'
    exact (h.map hF).append (h'.map hF')
  · filter_upwards [H.near_left y hε, K.near_left y hε] with z h h'
    exact (h.map hF).append (h'.map hF')
  · rcases List.mem_append.1 h with h | h <;> obtain ⟨⟨x', k⟩, hq, hqx⟩ := List.mem_map.1 h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqx
    · obtain ⟨γ, hγ, hγx, h⟩ := H.smooth hq
      exact ⟨fun z => γ z / 2, hγ.div_const 2, congrArg (· / 2) hγx, h.mono fun z hz =>
        List.mem_append_left _ (List.mem_map_of_mem (f := Prod.map (fun x : ℝ => x / 2) id) hz)⟩
    · obtain ⟨γ, hγ, hγx, h⟩ := K.smooth hq
      exact ⟨fun z => (γ z + 1) / 2, (hγ.add contDiff_const).div_const 2,
        congrArg (fun x => (x + 1) / 2) hγx, h.mono fun z hz => List.mem_append_right _
          (List.mem_map_of_mem (f := Prod.map (fun x : ℝ => (x + 1) / 2) id) hz)⟩
  · rcases List.mem_append.1 hp with hp | hp <;> rcases List.mem_append.1 hq with hq | hq <;>
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp <;> obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    · rw [H.vertex_unique y p hp' q hq' hpd hqd]
    · exact absurd hqd (hv y p hp' q hq' hpd)
    · exact absurd hpd (hv y q hq' p hp' hqd)
    · rw [K.vertex_unique y p hp' q hq' hpd hqd]
  · obtain ⟨δ, hδ, h1, h0⟩ := H.ends
    obtain ⟨δ', hδ', h1', h0'⟩ := K.ends
    refine ⟨min δ δ', lt_min hδ hδ', fun y hy => ?_, fun y hy => ?_⟩
    · rw [h1 y (by linarith [min_le_left δ δ']), h1' y (by linarith [min_le_right δ δ'])]
    · rw [h0 y (by linarith [min_le_left δ δ']), h0' y (by linarith [min_le_right δ δ'])]
  · rw [List.map_append, hmap, hmap, H.right, K.right, ← List.map_append]
    rfl
  · rw [List.map_append, hmap, hmap, H.left, K.left, ← List.map_append]
    rfl

end IsSweep

/-- A number of the unit interval is its own projection to it. -/
theorem coe_projIcc_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) :
    (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

/-- The diagram of two lists next to each other. -/
theorem sweepDiagram_beside (a : D.D3) (P Q : ℝ → List (ℝ × StratumLabel G)) :
    sweepDiagram a (fun y => if y < 1 / 2 then Q (2 * y + 0) else P (2 * y + -1)) =
      beside (sweepDiagram a P) (sweepDiagram a Q) := by
  funext q
  obtain ⟨h0, h1⟩ := (q 1).2
  simp only [sweepDiagram, beside, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs with hq
  · rw [coe_projIcc_of_mem ⟨by linarith, by linarith⟩, add_zero]
  · rw [coe_projIcc_of_mem ⟨by linarith, by linarith⟩, sub_eq_add_neg]

/-- The diagram of two lists above each other. -/
theorem IsSweep.sweepDiagram_above {f f' : SurfaceWord D a b} {P Q : ℝ → List (ℝ × StratumLabel G)}
    (H : IsSweep f f' P) {g g' : SurfaceWord D b c} (K : IsSweep g g' Q) :
    sweepDiagram a (fun y => (P y).map (Prod.map (fun x => x / 2) id) ++
        (Q y).map (Prod.map (fun x => (x + 1) / 2) id)) =
      StringDiagram.above (sweepDiagram a P) (sweepDiagram b Q) := by
  funext q
  obtain ⟨h0, h1⟩ := (q 0).2
  have hF : StrictMono fun x : ℝ => x / 2 := fun x y h => div_lt_div_of_pos_right h two_pos
  have hF' : StrictMono fun x : ℝ => (x + 1) / 2 := fun x y h => hF (add_lt_add_left h 1)
  simp only [sweepDiagram, StringDiagram.above, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs with hq
  · rw [coe_projIcc_of_mem ⟨by linarith, by linarith⟩]
    refine (paint_append_of_lt (List.forall_mem_map.2 fun p hp => ?_)).trans ?_
    · have := ((K.slice (q 1)).mem p hp).1.1
      change (q 0 : ℝ) < (p.1 + 1) / 2
      linarith
    · have := paint_map hF (2 * q 0) (P (q 1)) a
      rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
  · rw [coe_projIcc_of_mem ⟨by linarith, by linarith⟩]
    refine (paint_append_of_gt (d := b) (List.forall_mem_map.2 fun p hp => ?_) ?_).trans ?_
    · have := ((H.slice (q 1)).mem p hp).1.2
      change p.1 / 2 < (q 0 : ℝ)
      linarith
    · rw [List.map_map]
      exact (H.slice (q 1)).joins
    · have := paint_map hF' (2 * q 0 - 1) (Q (q 1)) b
      rwa [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero] at this

/-! ### Readings -/

/-- The steps of a composite are those of its factors. -/
theorem counts_comp {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    ∀ {h : SurfaceWord D a b} (Y : StepSequence G g h), counts (X.comp Y) = counts Y ++ counts X
  | _, .nil => rfl
  | _, .cons Y _ => congrArg (_ :: ·) (counts_comp X Y)

/-- Further surfaces behind a sequence are counted in each of its steps. -/
theorem counts_whiskerRight {f : SurfaceWord D a b} (e : SurfaceWord D b c) :
    ∀ {g : SurfaceWord D a b} (X : StepSequence G f g), counts (X.whiskerRight e) =
      (counts X).map fun t => (t.1, t.2.1, t.2.2 + e.letters.length)
  | _, .nil => rfl
  | _, .cons X s => by
    rw [StepSequence.whiskerRight, counts, counts, counts_whiskerRight e X, List.map_cons]
    simp [Step.whiskerRight, SurfaceWord.comp]

/-- Further surfaces in front of a sequence are counted in each of its steps. -/
theorem counts_whiskerLeft (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g), counts (X.whiskerLeft e) =
      (counts X).map fun t => (e.letters.length + t.1, t.2.1, t.2.2)
  | _, .nil => rfl
  | _, .cons X s => by
    rw [StepSequence.whiskerLeft, counts, counts, counts_whiskerLeft e X, List.map_cons]
    simp [Step.whiskerLeft, SurfaceWord.comp]

/-- The first half of the interval. -/
noncomputable def lower (x : I) : I :=
  ⟨x / 2, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- The second half of the interval. -/
noncomputable def upper (x : I) : I :=
  ⟨(x + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- The left half of two diagrams next to each other. -/
theorem beside_lower (φ ψ : (Fin 2 → I) → StratumLabel G) (x : I) {y : I} (hy : y < 1) :
    beside φ ψ ![x, lower y] = ψ ![x, y] := by
  have hy' : (y : ℝ) < 1 := hy
  have h : (lower y : ℝ) < 1 / 2 := by
    change (y : ℝ) / 2 < 1 / 2
    linarith
  have e : projIcc (0 : ℝ) 1 zero_le_one (2 * (lower y : ℝ)) = y := by
    rw [show 2 * (lower y : ℝ) = y from mul_div_cancel₀ _ two_ne_zero, projIcc_val]
  simp only [beside, Matrix.cons_val_one, Matrix.cons_val_zero, if_pos h, e]

/-- The right half of two diagrams next to each other. -/
theorem beside_upper (φ ψ : (Fin 2 → I) → StratumLabel G) (x y : I) :
    beside φ ψ ![x, upper y] = φ ![x, y] := by
  have h : ¬ (upper y : ℝ) < 1 / 2 := by
    change ¬ ((y : ℝ) + 1) / 2 < 1 / 2
    linarith [y.2.1]
  have e : projIcc (0 : ℝ) 1 zero_le_one (2 * (upper y : ℝ) - 1) = y := by
    rw [show 2 * (upper y : ℝ) - 1 = y by change 2 * (((y : ℝ) + 1) / 2) - 1 = y; ring, projIcc_val]
  simp only [beside, Matrix.cons_val_one, Matrix.cons_val_zero, if_neg h, e]

/-- Every number of the interval is in one of its halves. -/
theorem exists_lower_or_upper (x : I) : (∃ y < 1, x = lower y) ∨ ∃ y, x = upper y := by
  obtain ⟨h0, h1⟩ := x.2
  rcases lt_or_ge (x : ℝ) (1 / 2) with h | h
  · exact .inl ⟨⟨2 * x, by linarith, by linarith⟩, show 2 * (x : ℝ) < 1 by linarith,
      Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero).symm⟩
  · exact .inr ⟨⟨2 * x - 1, by linarith, by linarith⟩, Subtype.ext (show (x : ℝ) =
      (2 * x - 1 + 1) / 2 by ring)⟩

/-- **The reading of two diagrams next to each other** is the composite of their readings. -/
theorem IsReading.beside {f g h : SurfaceWord D a b} {X : StepSequence G f g}
    {Y : StepSequence G g h} {φ ψ : (Fin 2 → I) → StratumLabel G} (hX : IsReading X φ)
    (hY : IsReading Y ψ) (h1 : ∀ q, (ψ q).dim = 0 → q 1 < 1) :
    IsReading (X.comp Y) (beside φ ψ) := by
  obtain ⟨L, hL, hLφ, hX⟩ := hX
  obtain ⟨M, hM, hMψ, hY⟩ := hY
  have eta (q : Fin 2 → I) : ![q 0, q 1] = q := by
    funext i
    fin_cases i <;> rfl
  refine ⟨M.map (fun q => ![q 0, lower (q 1)]) ++ L.map fun q => ![q 0, upper (q 1)],
    List.pairwise_append.2 ⟨List.pairwise_map.2 (hM.imp fun h => ?_),
      List.pairwise_map.2 (hL.imp fun h => ?_), List.forall_mem_map.2 fun p hp =>
        List.forall_mem_map.2 fun q hq => ?_⟩, fun p => ?_, ?_⟩
  · exact div_lt_div_of_pos_right (Subtype.coe_lt_coe.2 h) two_pos
  · exact div_lt_div_of_pos_right (add_lt_add_left (Subtype.coe_lt_coe.2 h) 1) two_pos
  · have h2 : (p 1 : ℝ) < 1 := h1 p ((hMψ p).1 hp)
    change (p 1 : ℝ) / 2 < (q 1 + 1) / 2
    linarith [(q 1).2.1]
  · rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · rw [beside_lower _ _ _ (h1 q ((hMψ q).1 hq)), eta]
        exact (hMψ q).1 hq
      · rw [beside_upper, eta]
        exact (hLφ q).1 hq
    · intro h
      rw [← eta p] at h
      rcases exists_lower_or_upper (p 1) with ⟨y, hy, e⟩ | ⟨y, e⟩
      · rw [e, beside_lower _ _ _ hy] at h
        exact .inl ⟨_, (hMψ _).2 h, (congrArg (fun y => ![p 0, y]) e.symm).trans (eta p)⟩
      · rw [e, beside_upper] at h
        exact .inr ⟨_, (hLφ _).2 h, (congrArg (fun y => ![p 0, y]) e.symm).trans (eta p)⟩
  · rw [counts_comp, hX, hY, List.map_append, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun q hq => ?_)
      (List.map_congr_left fun q hq => ?_)
    · have h2 := fun x => beside_lower φ ψ x (h1 q ((hMψ q).1 hq))
      simp only [Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, h2, eta]
    · simp only [Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, beside_upper, eta]

/-- **The reading of a diagram between parallel lines**: the lines of `A` below it and those of `C`
above it are added to each of its steps. -/
theorem IsSweep.isReading_between {a' b' : D.D3} {f g : SurfaceWord D a b}
    {v w : SurfaceWord D a' b'} {P S : ℝ → List (ℝ × StratumLabel G)} (H : IsSweep v w P)
    (H' : IsSweep f g S) {F : ℝ → ℝ} {F' : I → I} (hF : ∀ x, (F' x : ℝ) = F x)
    {A C : List (ℝ × StratumLabel G)} (hA : ∀ p ∈ A, p.2.dim = 1) (hC : ∀ p ∈ C, p.2.dim = 1)
    (hS : ∀ y, S y = A ++ ((P y).map (Prod.map F id) ++ C))
    {X : StepSequence G v w} (hX : IsReading X (sweepDiagram a' P)) {Z : StepSequence G f g}
    (hZ : counts Z = (counts X).map fun t => (A.length + t.1, t.2.1, t.2.2 + C.length)) :
    IsReading Z (sweepDiagram a S) := by
  obtain ⟨L, hL, hLP, hX⟩ := hX
  have key : ∀ p, (sweepDiagram a' P p).dim = 0 →
      sweepDiagram a S ![F' (p 0), p 1] = sweepDiagram a' P p ∧
      {x | x < F' (p 0) ∧ (sweepDiagram a S ![x, p 1]).dim = 1}.ncard =
        A.length + {x | x < p 0 ∧ (sweepDiagram a' P ![x, p 1]).dim = 1}.ncard ∧
      {x | F' (p 0) < x ∧ (sweepDiagram a S ![x, p 1]).dim = 1}.ncard =
        {x | p 0 < x ∧ (sweepDiagram a' P ![x, p 1]).dim = 1}.ncard + C.length := by
    intro p hp
    obtain ⟨B, R, e, -, -, hB, hR⟩ := H.exists_of_vertex hp
    have e' : S (p 1) = A ++ B.map (Prod.map F id) ++
        (↑(F' (p 0)), sweepDiagram a' P p) :: (R.map (Prod.map F id) ++ C) := by
      rw [hS, e, hF]
      simp
    obtain ⟨h1, -, -, h2, h3⟩ := H'.counts_of_vertex (q := ![F' (p 0), p 1]) hp e'
    refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
    · rw [hB, List.length_append, List.length_map]
    · rw [hR, List.length_append, List.length_map]
  refine ⟨L.map fun p => ![F' (p 0), p 1], List.pairwise_map.2 ?_, fun p => ?_, ?_⟩
  · exact hL
  · rw [List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [(key q ((hLP q).1 hq)).1]
      exact (hLP q).1 hq
    · intro h
      have hm : (↑(p 0), sweepDiagram a S p) ∈ S (p 1) :=
        (H'.slice (p 1)).mem_iff.2 ⟨rfl, h.trans_lt two_pos⟩
      rw [hS, List.mem_append, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact absurd ((hA _ hm).symm.trans h) one_ne_zero
      · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have h2 := (H.slice (p 1)).mem_iff.1 hq
        refine ⟨![⟨q.1, Ioo_subset_Icc_self ((H.slice (p 1)).mem q hq).1⟩, p 1], (hLP _).2 ?_, ?_⟩
        · exact (congrArg _ (h2.1.trans e2)).trans h
        · funext i
          fin_cases i
          exacts [Subtype.ext ((hF _).trans e1), rfl]
      · exact absurd ((hC _ hm).symm.trans h) one_ne_zero
  · rw [hZ, hX, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := key p ((hLP p).1 hp)
    simp only [Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, h3]

/-- The diagram of the **Gray product**: `φ` below the lines on the right side of `ψ`, and to the
left of this `ψ` above the lines on the left side of `φ`. -/
noncomputable def grayDiagram (φ ψ : (Fin 2 → I) → StratumLabel G) : (Fin 2 → I) → StratumLabel G :=
  beside (above φ fun q => ψ ![q 0, 1]) (above (fun q => φ ![q 0, 0]) ψ)

/-- **Composition of 2-morphisms is gluing side by side.**  If two string diagrams have the same
lines on a common side, the diagram that shows both, each compressed to a half of the square, is a
string diagram, and its reading is the composite of theirs. -/
theorem IsStringDiagram.isReading_beside {f g h : SurfaceWord D a b}
    {φ ψ : (Fin 2 → I) → StratumLabel G} (hφ : IsStringDiagram f g φ) (hψ : IsStringDiagram g h ψ)
    (e : ∀ x, φ ![x, 0] = ψ ![x, 1]) :
    IsStringDiagram f h (beside φ ψ) ∧ ∀ (X : StepSequence G f g) (Y : StepSequence G g h),
      IsReading X φ → IsReading Y ψ → IsReading (X.comp Y) (beside φ ψ) := by
  obtain ⟨P, H, rfl⟩ := hφ.exists_isSweep
  obtain ⟨Q, K, rfl⟩ := hψ.exists_isSweep
  refine ⟨?_, fun X Y hX hY => hX.beside hY fun q hq => (K.mem_Ioo_of_dim hq).2⟩
  rw [← sweepDiagram_beside]
  exact (H.beside K ((H.slice 0).eq_of_eqOn (K.slice 1) fun x hx =>
    e ⟨x, Ioo_subset_Icc_self hx⟩)).isStringDiagram

/-- **The Gray product of 2-morphisms is gluing above each other**, the first diagram being moved to
the right half and the second one to the left half of the square: this is a string diagram, and its
reading is the Gray product of their readings. -/
theorem IsStringDiagram.isReading_grayDiagram {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c}
    {φ ψ : (Fin 2 → I) → StratumLabel G} (hφ : IsStringDiagram f f' φ)
    (hψ : IsStringDiagram g g' ψ) :
    IsStringDiagram (f.comp g) (f'.comp g') (grayDiagram φ ψ) ∧
      ∀ (X : StepSequence G f f') (Y : StepSequence G g g'),
        IsReading X φ → IsReading Y ψ → IsReading (X.box Y) (grayDiagram φ ψ) := by
  obtain ⟨P, H, rfl⟩ := hφ.exists_isSweep
  obtain ⟨Q, K, rfl⟩ := hψ.exists_isSweep
  have hP : ∀ p ∈ P 0, p.2.dim = 1 := fun p => dim_eq_one_of_map H.left
  have hQ : ∀ p ∈ Q 1, p.2.dim = 1 := fun p => dim_eq_one_of_map K.right
  have H₀ : IsSweep f' f' fun _ => P 0 := isSweep_const H.left (H.slice 0).sorted fun p hp =>
    ((H.slice 0).mem p hp).1
  have K₁ : IsSweep g g fun _ => Q 1 := isSweep_const K.right (K.slice 1).sorted fun p hp =>
    ((K.slice 1).mem p hp).1
  have HR := H.above K₁ fun y p _ q hq _ => by
    rw [hQ q hq]
    exact one_ne_zero
  have HL := H₀.above K fun y p hp q _ h => absurd ((hP p hp).symm.trans h) one_ne_zero
  have eR : StringDiagram.above (sweepDiagram a P) (fun q => sweepDiagram b Q ![q 0, 1]) = _ :=
    (H.sweepDiagram_above K₁).symm
  have eL : StringDiagram.above (fun q => sweepDiagram a P ![q 0, 0]) (sweepDiagram b Q) = _ :=
    (H₀.sweepDiagram_above K).symm
  have hg := congrArg List.length K.right
  have hf := congrArg List.length H.left
  rw [List.length_map, List.length_map] at hg hf
  rw [grayDiagram, eR, eL]
  have h := HR.isStringDiagram.isReading_beside HL.isStringDiagram fun _ => rfl
  refine ⟨h.1, fun X Y hX hY => h.2 (X.whiskerRight g) (Y.whiskerLeft f') ?_ ?_⟩
  · refine H.isReading_between HR (F := fun x => x / 2) (F' := lower) (fun _ => rfl) (A := [])
      (C := (Q 1).map (Prod.map (fun x => (x + 1) / 2) id)) (by simp) (List.forall_mem_map.2 hQ)
      (fun _ => rfl) hX ((counts_whiskerRight g X).trans ?_)
    simp [hg]
  · refine K.isReading_between HL (F := fun x => (x + 1) / 2) (F' := upper) (fun _ => rfl)
      (A := (P 0).map (Prod.map (fun x => x / 2) id)) (C := []) (List.forall_mem_map.2 hP) (by simp)
      (fun _ => by rw [List.append_nil]) hY ((counts_whiskerLeft f' Y).trans ?_)
    simp [hf]

end DefectTQFT.StringDiagram
