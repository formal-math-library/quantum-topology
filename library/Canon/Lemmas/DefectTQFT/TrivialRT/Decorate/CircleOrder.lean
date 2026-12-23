/-
The cyclic order of the walls on a complex isomorphic to the circle around a line.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Mathlib.Logic.Relation

/-!
# The order of the walls on a circle

If a complex is isomorphic to the circle around a line with `n` walls, its wall vertices are
numbered by the walls, and positive steps along its edges that start at the wall `i` and pass no
other wall can reach the wall after it and no other.

## Main results

* `DefectTQFT.StratifiedComplex.IsPosStep A a b`: a step along a positive edge.
* `DefectTQFT.StratifiedComplex.exists_circleOrder`: the numbering of the walls and their order.
-/

open Finset Filter Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {n : ℕ} {wall : Fin n → L 2 × ℤˣ} {region : ℕ → L 3}

/-- The step from `a` to `b` runs along an edge in its positive direction. -/
def IsPosStep {m c : ℕ} {L : Fin (m + 1) → Type u} (A : StratifiedComplex L c) (a b : ℕ) : Prop :=
  a ≠ b ∧ ({a, b} : Finset ℕ) ∈ A.faces ∧ A.orient {a, b} * (if a < b then 1 else -1) = 1

/-- The vertex lies on a wall. -/
def IsWallVertex {m c : ℕ} {L : Fin (m + 1) → Type u} (A : StratifiedComplex L c) (a : ℕ) : Prop :=
  ∃ σ : Σ i, L i, A.label {a} = some σ ∧ (σ.1 : ℕ) = c

variable {A : StratifiedComplex L 2} (e : Iso A (circleSphere wall region))

/-- The vertex `a` is carried to the coordinates `y`. -/
def VertexMapsTo {Q : StratifiedComplex L 2} (e : Iso A Q) (a : ℕ) (y : ℕ → ℝ) : Prop :=
  ∃ x : A.Space, x.1 = Pi.single a 1 ∧ (e.toHomeomorph x).1 = y

theorem labelAt_of_single {c : ℕ} {P : StratifiedComplex L c} {x : P.Space} {a : ℕ}
    (hx : x.1 = Pi.single a 1) : P.labelAt x = P.label {a} := by
  have : P.support x.1 = {a} := by
    ext v
    rw [← P.ne_zero_iff_mem_support x v, hx]
    simp [Pi.single_apply]
  rw [labelAt, this]

theorem exists_wall_vertex (i : Fin n) :
    ∃ a, A.label {a} = some ⟨2, (wall i).1⟩ ∧ A.orient {a} = (wall i).2 ∧
      VertexMapsTo e a (Pi.single (3 * (i : ℕ)) 1) := by
  have hi := i.isLt
  have hcs := circleSize_eq i.pos
  have hv : 3 * (i : ℕ) ∈ (circleSphere wall region).vertices :=
    mem_faces.2 ((isSome_circleLabel wall region _).2 ⟨3 * i, by omega, Or.inl rfl⟩)
  let x : A.Space := e.toHomeomorph.symm ⟨_, single_mem_points hv⟩
  have hex : e.toHomeomorph x = ⟨_, single_mem_points hv⟩ := e.toHomeomorph.apply_symm_apply _
  have hl : A.labelAt x = some ⟨2, (wall i).1⟩ := by
    rw [← e.labelAt_eq x, hex]
    exact labelAt_single_wall i _ rfl
  obtain ⟨a, b, hxa, hyb, hla, -, ho⟩ := e.exists_top_vertex x hl rfl
  rw [hex] at hyb
  have hb : b = 3 * (i : ℕ) := by
    by_contra hne
    have := congrFun hyb b
    simp [hne] at this
  subst hb
  refine ⟨a, hla, ?_, x, hxa, by rw [hex]⟩
  rw [ho, isTop_circleSphere_wall wall region (by omega) ⟨by omega, by omega⟩]
  simp

theorem vertexMapsTo_inj {a a' : ℕ} {y : ℕ → ℝ} (h : VertexMapsTo e a y)
    (h' : VertexMapsTo e a' y) : a = a' := by
  obtain ⟨x, hx, hy⟩ := h
  obtain ⟨x', hx', hy'⟩ := h'
  obtain rfl := e.toHomeomorph.injective (Subtype.ext (hy.trans hy'.symm))
  by_contra hne
  have := congrFun (hx.symm.trans hx') a
  simp [hne] at this

/-- A wall vertex goes to one of the walls. -/
theorem exists_mapsTo_of_isWallVertex {a : ℕ} (ha : IsWallVertex A a) :
    ∃ i : Fin n, VertexMapsTo e a (Pi.single (3 * (i : ℕ)) 1) := by
  obtain ⟨⟨σi, z⟩, hσ, hσ2⟩ := ha
  obtain rfl : σi = 2 := Fin.ext hσ2
  have hav : a ∈ A.vertices := mem_faces.2 (by rw [hσ]; rfl)
  let x : A.Space := ⟨_, single_mem_points hav⟩
  obtain ⟨a', b, -, hyb, -, hlb, -⟩ := e.exists_top_vertex x
    ((labelAt_of_single (x := x) rfl).trans hσ) rfl
  have hlb' : circleLabel wall region {b} = some ⟨2, z⟩ := hlb
  have hb : b < circleSize n := by
    obtain ⟨j, hj, hs | hs⟩ := (isSome_circleLabel wall region {b}).1 (by rw [hlb']; rfl)
    · rwa [singleton_injective hs]
    · have := congrArg Finset.card hs
      rw [card_singleton, card_pair] at this
      · omega
      · have h3 := three_le_circleSize n
        rcases lt_or_ge (j + 1) (circleSize n) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show j + 1 = circleSize n by omega, Nat.mod_self]; omega
  rw [circleLabel_singleton wall region hb, circleVertexLabel] at hlb'
  split_ifs at hlb' with hd
  · exact ⟨⟨b / 3, hd.1⟩, x, rfl, hyb.trans (by rw [show 3 * (b / 3) = b by omega])⟩
  · exact absurd (congrArg (fun o => o.map Sigma.fst) hlb') (by simp)

/-- A vertex is one of a wall or lies on an arc. -/
theorem vertex_cases (hn : 0 < n) {a : ℕ} (ha : a ∈ A.vertices) :
    (∃ i : Fin n, VertexMapsTo e a (Pi.single (3 * (i : ℕ)) 1) ∧ IsWallVertex A a) ∨
      ∃ i y, InArc n i y ∧ VertexMapsTo e a y ∧ ¬ IsWallVertex A a := by
  let x : A.Space := ⟨_, single_mem_points ha⟩
  by_cases h : ∃ i : Fin n, (e.toHomeomorph x).1 = Pi.single (3 * (i : ℕ)) 1
  · obtain ⟨i, hi⟩ := h
    refine Or.inl ⟨i, ⟨x, rfl, hi⟩, ⟨2, (wall i).1⟩, ?_, rfl⟩
    rw [← labelAt_of_single (x := x) rfl, ← e.labelAt_eq x]
    exact labelAt_single_wall i _ hi
  · obtain ⟨i, hi⟩ := exists_inArc hn _ fun i hi => h ⟨i, hi⟩
    refine Or.inr ⟨i, _, hi, ⟨x, rfl, rfl⟩, fun ha => h ?_⟩
    obtain ⟨l, x', hx', hy⟩ := exists_mapsTo_of_isWallVertex e ha
    obtain rfl : x' = x := Subtype.ext hx'
    exact ⟨l, hy⟩

/-- A positive edge lies on an arc and the coordinate increases along it, from the tail, which is
the wall before the arc or a point of it, to the head. -/
theorem step_arc {a b : ℕ} (hn : 0 < n) (hab : IsPosStep A a b) :
    ∃ j : Fin n, (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        InArc n j (e.toHomeomorph (edgePoint hab.1 hab.2.1 t)).1) ∧
      StrictMonoOn (fun t => arcParam n j (e.toHomeomorph (edgePoint hab.1 hab.2.1 t)).1)
        (Set.Ioo 0 1) ∧
      (∀ i y, InArc n i y → VertexMapsTo e a y → i = j ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        arcParam n j y < arcParam n j (e.toHomeomorph (edgePoint hab.1 hab.2.1 t)).1) ∧
      (∀ i y, InArc n i y → VertexMapsTo e b y → i = j ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        arcParam n j (e.toHomeomorph (edgePoint hab.1 hab.2.1 t)).1 < arcParam n j y) ∧
      (∀ l : Fin n, VertexMapsTo e a (Pi.single (3 * (l : ℕ)) 1) → l = j) ∧
      ∀ l : Fin n, VertexMapsTo e b (Pi.single (3 * (l : ℕ)) 1) → l = finRotate n j := by
  obtain ⟨j, hj, hmono⟩ :=
    exists_strictMonoOn_arcParam e (hab := hab.1) (h := hab.2.1) hn hab.2.2
  refine ⟨j, hj, hmono, ?_⟩
  let γ : ℝ → ℕ → ℝ := fun t => (e.toHomeomorph (edgePoint hab.1 hab.2.1 t)).1
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (e.toHomeomorph.continuous.comp continuous_edgePoint)
  have h0 : ∀ y, VertexMapsTo e a y → γ 0 = y := fun y ⟨x, hx, hy⟩ => by
    have hx0 : edgePoint hab.1 hab.2.1 0 = x := Subtype.ext (edgePoint_zero.trans hx.symm)
    simp only [γ, hx0, hy]
  have h1 : ∀ y, VertexMapsTo e b y → γ 1 = y := fun y ⟨x, hx, hy⟩ => by
    have hx1 : edgePoint hab.1 hab.2.1 1 = x := Subtype.ext (edgePoint_one.trans hx.symm)
    simp only [γ, hx1, hy]
  have hnear0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hnear1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun i y hy hm => ?_, fun i y hy hm => ?_, fun l hm => ?_, fun l hm => ?_⟩
  · obtain rfl : i = j := by
      have := ((hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
        ((isOpen_setOf_inArc i).mem_nhds (show InArc n i (γ 0) by rwa [h0 y hm]))
      obtain ⟨t, hti, ht⟩ := (this.and hnear0).exists
      exact eq_of_inArc _ hti (hj t ht)
    refine ⟨rfl, fun t ht => ?_⟩
    have hc : Tendsto (fun t => arcParam n i (γ t)) (𝓝[>] 0) (𝓝 (arcParam n i y)) := by
      rw [← h0 y hm]
      refine (((continuousOn_arcParam i).continuousAt ((isOpen_setOf_inArc i).mem_nhds
        ?_)).comp hγ.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      rwa [Set.mem_ofPred_eq, h0 y hm]
    have ht2 : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, ht.1]⟩
    refine lt_of_le_of_lt (le_of_tendsto hc ?_) (hmono ht2 ht (by linarith [ht.1]))
    filter_upwards [Ioo_mem_nhdsGT ht2.1] with s hs
    exact (hmono ⟨hs.1, hs.2.trans ht2.2⟩ ht2 hs.2).le
  · obtain rfl : i = j := by
      have := ((hγ.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).eventually
        ((isOpen_setOf_inArc i).mem_nhds (show InArc n i (γ 1) by rwa [h1 y hm]))
      obtain ⟨t, hti, ht⟩ := (this.and hnear1).exists
      exact eq_of_inArc _ hti (hj t ht)
    refine ⟨rfl, fun t ht => ?_⟩
    have hc : Tendsto (fun t => arcParam n i (γ t)) (𝓝[<] 1) (𝓝 (arcParam n i y)) := by
      rw [← h1 y hm]
      refine (((continuousOn_arcParam i).continuousAt ((isOpen_setOf_inArc i).mem_nhds
        ?_)).comp hγ.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      rwa [Set.mem_ofPred_eq, h1 y hm]
    have ht2 : (t + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine lt_of_lt_of_le (hmono ht ht2 (by linarith [ht.2])) (ge_of_tendsto hc ?_)
    filter_upwards [Ioo_mem_nhdsLT ht2.2] with s hs
    exact (hmono ht2 ⟨ht2.1.trans hs.1, hs.2⟩ hs.1).le
  · set c := arcParam n j (γ (1 / 2)) with hc
    have hc3 : c < 3 := (arcPoint_arcParam _ (hj _ hhalf)).2.1
    have hlim : Tendsto (fun t => γ t (3 * l)) (𝓝[>] 0) (𝓝 1) := by
      have := (((continuous_apply (3 * (l : ℕ))).comp hγ).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Function.comp_def, h0 _ hm] using this
    obtain ⟨t, ⟨htl, htl'⟩, ht⟩ := ((((hlim.eventually (lt_mem_nhds zero_lt_one)).and
      (hlim.eventually (lt_mem_nhds (show c - 2 < 1 by linarith)))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists)
    have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    rcases arcParam_near_wall _ (hj t ht1) htl with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · have := hmono ht1 hhalf ht.2
      change arcParam n j (γ t) < c at this
      change arcParam n j (γ t) = _ at h
      linarith
  · set c := arcParam n j (γ (1 / 2)) with hc
    have hc0 : 0 < c := (arcPoint_arcParam _ (hj _ hhalf)).1
    have hlim : Tendsto (fun t => γ t (3 * l)) (𝓝[<] 1) (𝓝 1) := by
      have := (((continuous_apply (3 * (l : ℕ))).comp hγ).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa [Function.comp_def, h1 _ hm] using this
    obtain ⟨t, ⟨htl, htl'⟩, ht⟩ := ((((hlim.eventually (lt_mem_nhds zero_lt_one)).and
      (hlim.eventually (lt_mem_nhds (show 1 - c < 1 by linarith)))).and
      (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists)
    have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rcases arcParam_near_wall _ (hj t ht1) htl with ⟨-, h⟩ | ⟨h, -⟩
    · have := hmono hhalf ht1 ht.1
      change c < arcParam n j (γ t) at this
      change arcParam n j (γ t) = _ at h
      linarith
    · exact h

/-- The vertex `a` is the wall before the arc `i` and `θ` is `0`, or it lies on that arc and `θ`
is its coordinate. -/
def StartsAt (i : Fin n) (a : ℕ) (θ : ℝ) : Prop :=
  (VertexMapsTo e a (Pi.single (3 * (i : ℕ)) 1) ∧ θ = 0) ∨
    ∃ y, InArc n i y ∧ VertexMapsTo e a y ∧ θ = arcParam n i y

/-- A positive step from the closure of the arc `i` stays on it, advancing, or reaches the next
wall. -/
theorem step_cases {i : Fin n} {a b : ℕ} {θ : ℝ} (ha : StartsAt e i a θ) (hab : IsPosStep A a b) :
    (VertexMapsTo e b (Pi.single (3 * (finRotate n i : ℕ)) 1) ∧ IsWallVertex A b) ∨
      (∃ θ', StartsAt e i b θ' ∧ θ < θ') ∧ ¬ IsWallVertex A b := by
  obtain ⟨j, hj, -, htail, hhead, hwtail, hwhead⟩ := step_arc e i.pos hab
  have hij : i = j ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      θ < arcParam n j (e.toHomeomorph (edgePoint hab.1 hab.2.1 t)).1 := by
    rcases ha with ⟨hw, rfl⟩ | ⟨y, hy, hm, rfl⟩
    · exact ⟨hwtail i hw, fun t ht => (arcPoint_arcParam _ (hj t ht)).1⟩
    · obtain ⟨rfl, h⟩ := htail i y hy hm
      exact ⟨rfl, h⟩
  obtain ⟨rfl, hlt⟩ := hij
  rcases vertex_cases e i.pos (mem_vertices_of_mem hab.2.1 (by simp : b ∈ ({a, b} : Finset ℕ)))
    with ⟨l, hl, hw⟩ | ⟨l, y, hy, hm, hw⟩
  · obtain rfl := hwhead l hl
    exact Or.inl ⟨hl, hw⟩
  · obtain ⟨rfl, h⟩ := hhead l y hy hm
    refine Or.inr ⟨⟨_, Or.inr ⟨y, hy, hm, rfl⟩, ?_⟩, hw⟩
    exact (hlt _ ⟨by norm_num, by norm_num⟩).trans (h (1 / 2) ⟨by norm_num, by norm_num⟩)

/-- From the closure of an arc some positive step leads on. -/
theorem exists_step {i : Fin n} {a : ℕ} {θ : ℝ} (ha : StartsAt e i a θ) :
    ∃ b, IsPosStep A a b := by
  classical
  by_contra hnone
  have hθ : 0 ≤ θ ∧ θ < 3 ∧ ∃ x : A.Space, x.1 = Pi.single a 1 ∧
      (e.toHomeomorph x).1 = arcPoint n i θ := by
    rcases ha with ⟨⟨x, hx, hy⟩, rfl⟩ | ⟨_, hy', ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨le_rfl, by norm_num, x, hx, by rw [hy, arcPoint_zero]⟩
    · obtain ⟨h0, h3, h⟩ := arcPoint_arcParam _ hy'
      exact ⟨h0.le, h3, x, hx, h.symm⟩
  obtain ⟨h0, h3, x, hxa, hex⟩ := hθ
  let Q : ℝ → (circleSphere wall region).Space := fun s =>
    ⟨arcPoint n i (Set.projIcc (0 : ℝ) 3 (by norm_num) s : ℝ),
      arcPoint_mem_points i (Set.projIcc (0 : ℝ) 3 (by norm_num) s).2.1
        (Set.projIcc (0 : ℝ) 3 (by norm_num) s).2.2⟩
  have hQ : Continuous Q := Continuous.subtype_mk
    ((continuous_arcPoint i).comp (continuous_subtype_val.comp continuous_projIcc)) _
  have hQs : ∀ s, 0 ≤ s → s ≤ 3 → (Q s).1 = arcPoint n i s := fun s hs hs' => by
    simp [Q, Set.projIcc_of_mem _ (show s ∈ Set.Icc (0 : ℝ) 3 from ⟨hs, hs'⟩)]
  have hQθ : e.toHomeomorph.symm (Q θ) = x := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext ((hQs θ h0 h3.le).trans hex.symm)
  let δ : ℝ → A.Space := fun s => e.toHomeomorph.symm (Q s)
  have hδ : Continuous δ := e.toHomeomorph.symm.continuous.comp hQ
  have h1 : ∀ᶠ s in 𝓝[>] θ, 1 / 2 < (δ s).1 a := by
    refine ((((continuous_apply a).comp (continuous_subtype_val.comp hδ)).tendsto θ).mono_left
      nhdsWithin_le_nhds).eventually (lt_mem_nhds ?_)
    simp [δ, hQθ, hxa]
    norm_num
  have h2 : ∀ᶠ s in 𝓝[>] θ, ∀ b ∈ A.vertexFinset, ∀ hb : IsPosStep A b a, θ = 0 →
      s < arcParam n i (e.toHomeomorph (edgePoint hb.1 hb.2.1 (1 / 2))).1 ∨
        ¬ InArc n i (e.toHomeomorph (edgePoint hb.1 hb.2.1 (1 / 2))).1 := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hb : IsPosStep A b a
    · by_cases hin : InArc n i (e.toHomeomorph (edgePoint hb.1 hb.2.1 (1 / 2))).1
      · by_cases hθ0 : θ = 0
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
            (hθ0.trans_lt (arcPoint_arcParam _ hin).1))] with s hs hb' _
          exact Or.inl hs
        · exact Filter.Eventually.of_forall fun s hb' h => absurd h hθ0
      · exact Filter.Eventually.of_forall fun s hb' _ => Or.inr hin
    · exact Filter.Eventually.of_forall fun s hb' => absurd hb' hb
  obtain ⟨s, ⟨hs, hs2⟩, hsθ⟩ := ((h1.and h2).and (Ioo_mem_nhdsGT h3)).exists
  have hs0 : 0 < s := lt_of_le_of_lt h0 hsθ.1
  have hQs' := hQs s hs0.le hsθ.2.le
  have hes : e.toHomeomorph (δ s) = Q s := e.toHomeomorph.apply_symm_apply _
  obtain ⟨hin, hval⟩ : InArc n i (Q s).1 ∧ arcParam n i (Q s).1 = s := by
    rw [hQs']; exact arcParam_arcPoint hs0 hsθ.2
  have hne : δ s ≠ x := fun h => by
    rw [h] at hes
    rcases ha with ⟨⟨x', hx', hy'⟩, -⟩ | ⟨_, hy', ⟨x', hx', rfl⟩, rfl⟩
    · obtain rfl : x' = x := Subtype.ext (hx'.trans hxa.symm)
      rw [hes] at hy'
      rw [hy'] at hin
      simp [InArc] at hin
    · obtain rfl : x' = x := Subtype.ext (hx'.trans hxa.symm)
      rw [hes] at hsθ
      exact absurd hval (ne_of_lt hsθ.1)
  have hamem : a ∈ A.support (δ s).1 := (A.ne_zero_iff_mem_support _ _).1 (by linarith)
  have hcard : (A.support (δ s).1).card ≤ 2 := by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (δ s).2.2.2.1
    have := A.card_le hσ
    have := σ.1.is_le
    omega
  obtain ⟨b, hbs, hba⟩ : ∃ b ∈ A.support (δ s).1, b ≠ a := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext ((eq_single_of_support_subset_singleton _
      fun v hv => mem_singleton.2 (hall v hv)).trans hxa.symm))
  have hsupp : A.support (δ s).1 = {b, a} := by
    refine (eq_of_subset_of_card_le ?_ (hcard.trans_eq (card_pair hba).symm)).symm
    simp [insert_subset_iff, hbs, hamem]
  have hface : ({b, a} : Finset ℕ) ∈ A.faces := hsupp ▸ (δ s).2.2.2.1
  have hstep : IsPosStep A b a := by
    refine ⟨hba, hface, ?_⟩
    by_contra hno
    refine hnone ⟨b, hba.symm, pair_comm b a ▸ hface, ?_⟩
    rw [pair_comm a b]
    rcases Int.units_eq_one_or (A.orient {b, a}) with h | h <;> rw [h] at hno ⊢ <;>
      split_ifs at hno ⊢ <;> first | omega | simp at hno ⊢
  obtain ⟨j, hj, hmono, -, hhead, -, -⟩ := step_arc e i.pos hstep
  have hδs : δ s = edgePoint hstep.1 hstep.2.1 ((δ s).1 a) :=
    eq_edgePoint (δ s) hsupp.le
  have hlt1 : (δ s).1 a < 1 := by
    have := sum_eq_one A (δ s) (subset_vertexFinset hface) hsupp.le
    rw [sum_pair hba] at this
    have : (δ s).1 b ≠ 0 := (A.ne_zero_iff_mem_support _ _).2 hbs
    have := lt_of_le_of_ne ((δ s).2.1 b) (Ne.symm this)
    linarith
  have ht : (δ s).1 a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hlt1⟩
  have hjarc := hj _ ht
  rw [← hδs, hes] at hjarc
  obtain rfl : i = j := eq_of_inArc _ hin hjarc
  rcases ha with ⟨-, rfl⟩ | ⟨y, hy, hm, rfl⟩
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases hs2 b (subset_vertexFinset hface (by simp)) hstep rfl with h | h
    · have := hmono hhalf ht hs
      simp only [← hδs, hes, hval] at this
      linarith
    · exact h (hj _ hhalf)
  · have := (hhead i y hy hm).2 _ ht
    rw [← hδs, hes, hval] at this
    exact absurd hsθ.1 (not_lt.2 this.le)

open Classical in
/-- The walls of a complex isomorphic to the circle around a line are numbered, and positive steps
lead from each to the next. -/
theorem exists_circleOrder : ∃ v : Fin n → ℕ, Function.Injective v ∧
    (∀ i, A.label {v i} = some ⟨2, (wall i).1⟩ ∧ A.orient {v i} = (wall i).2 ∧
      VertexMapsTo e (v i) (Pi.single (3 * (i : ℕ)) 1)) ∧
    (∀ a, IsWallVertex A a → ∃ i, v i = a) ∧
    (∀ i r q, Relation.ReflTransGen (fun a b => IsPosStep A a b ∧ ¬ IsWallVertex A b) (v i) r →
      IsPosStep A r q → IsWallVertex A q → q = v (finRotate n i)) ∧
    ∀ i, ∃ r q, Relation.ReflTransGen (fun a b => IsPosStep A a b ∧ ¬ IsWallVertex A b) (v i) r ∧
      IsPosStep A r q ∧ IsWallVertex A q := by
  choose v hl ho hm using exists_wall_vertex e
  have hinj : Function.Injective v := fun i i' h => by
    obtain ⟨x, hx, hy⟩ := hm i
    obtain ⟨x', hx', hy'⟩ := hm i'
    obtain rfl : x = x' := Subtype.ext (hx.trans
      ((congrArg (fun a => (Pi.single a 1 : ℕ → ℝ)) h).trans hx'.symm))
    by_contra hne
    have hne' : (i : ℕ) ≠ i' := fun h' => hne (Fin.ext h')
    have := congrFun (hy.symm.trans hy') (3 * (i : ℕ))
    simp [hne'] at this
  refine ⟨v, hinj, fun i => ⟨hl i, ho i, hm i⟩, fun a ha => ?_, fun i r q hr hq hw => ?_,
    fun i => ?_⟩
  · obtain ⟨i, hi⟩ := exists_mapsTo_of_isWallVertex e ha
    exact ⟨i, vertexMapsTo_inj e (hm i) hi⟩
  · have key : ∀ r, Relation.ReflTransGen (fun a b => IsPosStep A a b ∧ ¬ IsWallVertex A b)
          (v i) r →
        ∃ θ, StartsAt e i r θ := fun r hr => by
      induction hr with
      | refl => exact ⟨0, Or.inl ⟨hm i, rfl⟩⟩
      | tail _ hbc ih =>
        obtain ⟨θ, hθ⟩ := ih
        rcases step_cases e hθ hbc.1 with h | ⟨⟨θ', h, -⟩, -⟩
        · exact absurd h.2 hbc.2
        · exact ⟨θ', h⟩
    obtain ⟨θ, hθ⟩ := key r hr
    rcases step_cases e hθ hq with h | ⟨-, h⟩
    · exact vertexMapsTo_inj e h.1 (hm _)
    · exact absurd hw h
  · let ahead : ℝ → Finset ℕ := fun θ =>
      A.vertexFinset.filter fun b => ∃ θ', StartsAt e i b θ' ∧ θ < θ'
    suffices key : ∀ m a θ, StartsAt e i a θ → (ahead θ).card < m →
        ∃ r q, Relation.ReflTransGen (fun a b => IsPosStep A a b ∧ ¬ IsWallVertex A b) a r ∧
          IsPosStep A r q ∧ IsWallVertex A q from
      key _ (v i) 0 (Or.inl ⟨hm i, rfl⟩) (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => exact fun a θ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro a θ ha hcard
      obtain ⟨b, hb⟩ := exists_step e ha
      rcases step_cases e ha hb with ⟨-, h⟩ | ⟨⟨θ', hθ', hlt⟩, hw⟩
      · exact ⟨a, b, .refl, hb, h⟩
      · have hsub : ahead θ' ⊂ ahead θ := by
          refine (ssubset_iff_of_subset ?_).2 ⟨b, ?_, ?_⟩
          · exact monotone_filter_right _ fun c _ ⟨t, ht, ht'⟩ => ⟨t, ht, hlt.trans ht'⟩
          · exact mem_filter.2 ⟨subset_vertexFinset hb.2.1 (by simp), θ', hθ', hlt⟩
          · intro hmem
            obtain ⟨t, ht, ht'⟩ := (mem_filter.1 hmem).2
            rcases hθ' with ⟨-, rfl⟩ | ⟨y, -, ⟨x, hx, rfl⟩, rfl⟩
            · rcases ha with ⟨-, rfl⟩ | ⟨y, hy, ⟨x, hx, rfl⟩, rfl⟩
              · exact lt_irrefl _ hlt
              · exact absurd (arcPoint_arcParam _ hy).1 (not_lt.2 hlt.le)
            · rcases ht with ⟨-, rfl⟩ | ⟨y', -, ⟨x', hx', rfl⟩, rfl⟩
              · rcases ha with ⟨-, rfl⟩ | ⟨z, hz, ⟨_, _, rfl⟩, rfl⟩
                · exact lt_asymm hlt ht'
                · exact absurd (arcPoint_arcParam _ hz).1 (not_lt.2 (hlt.trans ht').le)
              · obtain rfl : x = x' := Subtype.ext (hx.trans hx'.symm)
                exact lt_irrefl _ ht'
        obtain ⟨r, q, hr, hq⟩ := ih b θ' hθ' (lt_of_lt_of_le (card_lt_card hsub)
          (Nat.lt_succ_iff.1 hcard))
        exact ⟨r, q, .head ⟨hb, hw⟩ hr, hq⟩

end DefectTQFT.StratifiedComplex
