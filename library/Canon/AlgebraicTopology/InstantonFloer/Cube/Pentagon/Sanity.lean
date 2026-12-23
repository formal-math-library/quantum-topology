import Canon.AlgebraicTopology.InstantonFloer.Cube.Pentagon

open Set DirectSum Metric

namespace InstantonFloer

variable {M : OrientedThreeManifold} {n : ℕ}

/-- `δ((1, 1), (1, 0)) = v₀ = 1`: the coordinate before the changing one is counted. -/
theorem cubeEdgeSign_second : cubeEdgeSign (N := 2) ![1, 1] ![1, 0] = 1 := by
  decide

/-- `δ((1, 1), (0, 1)) = 0`: nothing precedes the first coordinate. -/
theorem cubeEdgeSign_first : cubeEdgeSign (N := 2) ![1, 1] ![0, 1] = 0 := by
  decide

/-- (40), additively: on the face `(1,1,1) > (1,1,0), (1,0,1) > (1,0,0)` the two paths differ by one
(`2 + 1` against `1 + 1`; the product form `δδ = 1 + δδ` also holds here, `2·1 ≡ 0 ≡ 1 + 1·1`). -/
theorem cubeEdgeSign_face :
    cubeEdgeSign (N := 3) ![1, 1, 1] ![1, 1, 0] + cubeEdgeSign (N := 3) ![1, 1, 0] ![1, 0, 0] -
      (cubeEdgeSign (N := 3) ![1, 1, 1] ![1, 0, 1] + cubeEdgeSign (N := 3) ![1, 0, 1] ![1, 0, 0]) =
      1 := by
  decide

/-- (40) in our formal reading, as a product, has a counterexample in Lean on the 2-cube face `(1,1) > (1,0), (0,1) > (0,0)`
(`1·0 ≢ 1 + 0·0`), while the additive form holds there (`1 + 0 ≡ 1 + 0 + 0`). -/
theorem cubeEdgeSign_face_two :
    (cubeEdgeSign (N := 2) ![1, 1] ![1, 0] * cubeEdgeSign (N := 2) ![1, 0] ![0, 0]) % 2 ≠
        (1 + cubeEdgeSign (N := 2) ![1, 1] ![0, 1] * cubeEdgeSign (N := 2) ![0, 1] ![0, 0]) % 2 ∧
      (cubeEdgeSign (N := 2) ![1, 1] ![1, 0] + cubeEdgeSign (N := 2) ![1, 0] ![0, 0]) % 2 =
        (1 + cubeEdgeSign (N := 2) ![1, 1] ![0, 1] + cubeEdgeSign (N := 2) ![0, 1] ![0, 0]) %
          2 := by
  decide

/-- The corner `Q(Y₂) ∩ Q(Y₁)` (the slices are disjoint) is the single point `(1, 1)`. -/
theorem pentagonFace_slice₂_inter_slice₁ :
    pentagonFace .slice₂ ∩ pentagonFace .slice₁ = {(1, 1)} := by
  ext ⟨x, y⟩
  simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
    mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨h.1.2, h.2.2⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- `Q(S₃₁) ∩ Q(S₂₀) = ∅`: `S₃₁` and `S₂₀` intersect, so the pentagon has no corner there. -/
theorem disjoint_pentagonFace_sphere₃₁_sphere₂₀ :
    Disjoint (pentagonFace .sphere₃₁) (pentagonFace .sphere₂₀) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨-, h⟩, rfl⟩ ⟨-, rfl⟩
  simp only [mem_ofPred_eq] at h
  norm_num at h

/-- The metric of `G'₃₀` with critical times `0, 1, 2` (minimal spacing) goes to `(0, 0)`. -/
theorem pentagonChart_minimal : pentagonChart ![0, 1, 2] = (0, 0) := by
  norm_num [pentagonChart, Matrix.cons_val_two]

/-- `S₃₁`, `S₂₀` are not adjacent (they meet), while `S₃₁ ⊆ int B₃₀` is adjacent to `S₃₀`. -/
theorem PentagonCut.adjacent_sphere₃₁ :
    ¬ PentagonCut.Adjacent .sphere₃₁ .sphere₂₀ ∧ PentagonCut.Adjacent .sphere₃₁ .sphere₃₀ := by
  simp only [PentagonCut.Adjacent]
  decide

/-- The corner `(1, 1)` lies on the closed edge `pentagonFace .slice₂`, but not on the face
`Q(Y₂)`: its cut `Y₂ ∪ Y₁` is not a single one of the five. -/
theorem pentagonOpenFace_slice₂_corner :
    ((1 : ℝ), (1 : ℝ)) ∈ pentagonFace .slice₂ ∧ ((1 : ℝ), (1 : ℝ)) ∉ pentagonOpenFace .slice₂ := by
  have h₁ : ((1 : ℝ), (1 : ℝ)) ∈ pentagonFace .slice₁ :=
    ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩
  refine ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩, ?_⟩
  rintro ⟨-, h⟩
  exact h (mem_iUnion₂.2 ⟨.slice₁, fun h => PentagonCut.noConfusion h, h₁⟩)

/-- The midpoint `(1, 0)` of the closed edge `pentagonFace .slice₂` lies on the face `Q(Y₂)`. -/
theorem mem_pentagonOpenFace_slice₂ : ((1 : ℝ), (0 : ℝ)) ∈ pentagonOpenFace .slice₂ := by
  refine ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩, ?_⟩
  simp only [mem_iUnion₂, not_exists]
  intro T hT
  cases T
  · exact (hT rfl).elim
  all_goals
    rintro ⟨-, h⟩
    simp only [mem_ofPred_eq] at h
    norm_num at h

/-- Distinct faces `Q(S)`, `Q(S')` do not meet: a broken metric has one cut. -/
theorem pentagonOpenFace_inter_pentagonOpenFace :
    ∀ S S' : PentagonCut, S ≠ S' → pentagonOpenFace S ∩ pentagonOpenFace S' = ∅ := by
  intro S S' hS
  ext p
  simp only [pentagonOpenFace, mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, h⟩, h', -⟩
  exact h (mem_iUnion₂.2 ⟨S', Ne.symm hS, h'⟩)

/-- Helper of `PentagonCut.pentagonFace_inter_pentagonFace_of_ne`: adjacent cuts, one corner. -/
theorem PentagonCut.pentagonFace_inter_of_adjacent {S S' : PentagonCut} (hA : S.Adjacent S')
    (p : ℝ × ℝ) (hp : pentagonFace S ∩ pentagonFace S' = {p}) :
    ((∃ p, pentagonFace S ∩ pentagonFace S' = {p}) ↔ S.Adjacent S') ∧
      (¬ S.Adjacent S' → pentagonFace S ∩ pentagonFace S' = ∅) :=
  ⟨⟨fun _ => hA, fun _ => ⟨p, hp⟩⟩, fun h => (h hA).elim⟩

/-- Helper of `PentagonCut.pentagonFace_inter_pentagonFace_of_ne`: other cuts, no corner. -/
theorem PentagonCut.pentagonFace_inter_of_not_adjacent {S S' : PentagonCut}
    (hA : ¬ S.Adjacent S') (hp : pentagonFace S ∩ pentagonFace S' = ∅) :
    ((∃ p, pentagonFace S ∩ pentagonFace S' = {p}) ↔ S.Adjacent S') ∧
      (¬ S.Adjacent S' → pentagonFace S ∩ pentagonFace S' = ∅) := by
  refine ⟨⟨fun ⟨p, h⟩ => ?_, fun h => (hA h).elim⟩, fun _ => hp⟩
  rw [h] at hp
  exact (singleton_ne_empty p hp).elim

/-- Two distinct closed edges meet in a single corner exactly when their cuts are neighbours in
the cycle `Y₂ Y₁ S₃₁ S₃₀ S₂₀` (`PentagonCut.Adjacent`: the five disjoint pairs), and otherwise do
not meet. -/
theorem PentagonCut.pentagonFace_inter_pentagonFace_of_ne {S S' : PentagonCut} (h : S ≠ S') :
    ((∃ p, pentagonFace S ∩ pentagonFace S' = {p}) ↔ S.Adjacent S') ∧
      (¬ S.Adjacent S' → pentagonFace S ∩ pentagonFace S' = ∅) := by
  cases S <;> cases S' <;> first
    | exact absurd rfl h
    | refine PentagonCut.pentagonFace_inter_of_not_adjacent
        (by simp only [PentagonCut.Adjacent]; decide) ?_
      ext ⟨x, y⟩
      simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9, h10⟩, h11⟩, h12⟩⟩
      linarith
    | refine PentagonCut.pentagonFace_inter_of_adjacent
        (by simp only [PentagonCut.Adjacent]; decide) (1, 1) ?_
      ext ⟨x, y⟩
      simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
        mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9, h10⟩, h11⟩, h12⟩⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    | refine PentagonCut.pentagonFace_inter_of_adjacent
        (by simp only [PentagonCut.Adjacent]; decide) (-1, 1) ?_
      ext ⟨x, y⟩
      simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
        mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9, h10⟩, h11⟩, h12⟩⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    | refine PentagonCut.pentagonFace_inter_of_adjacent
        (by simp only [PentagonCut.Adjacent]; decide) (-1, -1 / 2) ?_
      ext ⟨x, y⟩
      simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
        mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9, h10⟩, h11⟩, h12⟩⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    | refine PentagonCut.pentagonFace_inter_of_adjacent
        (by simp only [PentagonCut.Adjacent]; decide) (-1 / 2, -1) ?_
      ext ⟨x, y⟩
      simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
        mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9, h10⟩, h11⟩, h12⟩⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    | refine PentagonCut.pentagonFace_inter_of_adjacent
        (by simp only [PentagonCut.Adjacent]; decide) (1, -1) ?_
      ext ⟨x, y⟩
      simp only [pentagonFace, brokenPentagon, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq,
        mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9, h10⟩, h11⟩, h12⟩⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        norm_num

open Filter Topology in
/-- Breaking at `Y₂`: as `τ₁ - τ₀ → ∞` (here `τ = (0, d, d + 2)`), `pentagonChart` tends to the
point `(1, 1/2)` of the face `Q(Y₂)`. -/
theorem tendsto_pentagonChart_slice₂ :
    Tendsto (fun d : ℝ => pentagonChart ![0, d, d + 2]) atTop (𝓝 ((1 : ℝ), (1 / 2 : ℝ))) ∧
      ((1 : ℝ), (1 / 2 : ℝ)) ∈ pentagonOpenFace .slice₂ := by
  refine ⟨?_, ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩, ?_⟩⟩
  · have h : (fun d : ℝ => pentagonChart ![0, d, d + 2]) =ᶠ[atTop] fun d => (1 - d⁻¹, 1 / 2) := by
      filter_upwards [eventually_gt_atTop 0] with d hd
      simp only [pentagonChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_zero, Prod.mk.injEq]
      constructor
      · field_simp
      · norm_num
    have hl : Tendsto (fun d : ℝ => 1 - d⁻¹) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      rwa [sub_zero] at this
    exact (hl.prodMk_nhds tendsto_const_nhds).congr' h.symm
  · simp only [mem_iUnion₂, not_exists]
    intro T hT
    cases T
    · exact (hT rfl).elim
    all_goals
      rintro ⟨-, h⟩
      simp only [mem_ofPred_eq] at h
      norm_num at h

open Filter Topology in
/-- Breaking at `Y₁`: as `τ₂ - τ₁ → ∞` (here `τ = (0, 2, 2 + d)`), `pentagonChart` tends to the
point `(1/2, 1)` of the face `Q(Y₁)`. -/
theorem tendsto_pentagonChart_slice₁ :
    Tendsto (fun d : ℝ => pentagonChart ![0, 2, 2 + d]) atTop (𝓝 ((1 / 2 : ℝ), (1 : ℝ))) ∧
      ((1 / 2 : ℝ), (1 : ℝ)) ∈ pentagonOpenFace .slice₁ := by
  refine ⟨?_, ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩, ?_⟩⟩
  · have h : (fun d : ℝ => pentagonChart ![0, 2, 2 + d]) =ᶠ[atTop] fun d => (1 / 2, 1 - d⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with d hd
      simp only [pentagonChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_zero, add_sub_cancel_left, Prod.mk.injEq]
      constructor
      · norm_num
      · field_simp
    have hl : Tendsto (fun d : ℝ => 1 - d⁻¹) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      rwa [sub_zero] at this
    exact (tendsto_const_nhds.prodMk_nhds hl).congr' h.symm
  · simp only [mem_iUnion₂, not_exists]
    intro T hT
    cases T
    · rintro ⟨-, h⟩
      simp only [mem_ofPred_eq] at h
      norm_num at h
    · exact (hT rfl).elim
    all_goals
      rintro ⟨-, h⟩
      simp only [mem_ofPred_eq] at h
      norm_num at h

/-- A last gap of `2` is not a pentagon family: `Ğ_{(2)(0)}` is empty here. -/
theorem pentagonCubeParameters_two_zero : pentagonCubeParameters (n := 0) ![2] ![0] = ∅ := by
  ext p
  simp only [pentagonCubeParameters, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  revert h
  decide

/-- `w' - u' ≤ 1` is required: `Ğ_{(2,3)(0,0)}` is empty. -/
theorem pentagonCubeParameters_init : pentagonCubeParameters (n := 1) ![2, 3] ![0, 0] = ∅ := by
  ext p
  simp only [pentagonCubeParameters, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨-, -, h, -⟩
  have := h 0
  norm_num [Fin.init] at this

/-- The centre `(0, 0)` of the pentagon is a metric of `Ğ_{(3)(0)}`. -/
theorem mem_pentagonCubeParameters :
    ∀ x, (x, ((0 : ℝ), (0 : ℝ))) ∈ pentagonCubeParameters (n := 0) ![3] ![0] := by
  intro x
  refine ⟨by decide, fun i => i.elim0, fun i => i.elim0, ?_⟩
  have ho : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∩ {p : ℝ × ℝ | -3 / 2 < p.1 + p.2}) :=
    (isOpen_Ioo.prod isOpen_Ioo).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  have hsub : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∩ {p : ℝ × ℝ | -3 / 2 < p.1 + p.2} ⊆
      brokenPentagon := fun p hp => ⟨⟨⟨le_of_lt hp.1.1.1, le_of_lt hp.1.1.2⟩,
        le_of_lt hp.1.2.1, le_of_lt hp.1.2.2⟩,
        (le_of_lt (show -3 / 2 < p.1 + p.2 from hp.2) : -3 / 2 ≤ p.1 + p.2)⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈
      Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∩ {p : ℝ × ℝ | -3 / 2 < p.1 + p.2} := by
    norm_num
  exact interior_maximal hsub ho h0

/-- Out of range (`w = u`), `Ğ_wu` is empty, and so is its set of faces. -/
theorem isEmpty_pentagonBoundaryFace_zero_zero :
    IsEmpty (PentagonBoundaryFace (n := 0) ![0] ![0]) := by
  constructor
  rintro (⟨⟨v, h, -⟩, -⟩ | ⟨⟨-, h⟩, -⟩) <;> exact absurd h.1 (by decide)

/-- The faces (a) of `Ğ⁺_{(3)(0)}` are broken at `(1)` (`Ğ_{(3)(1)}` of §7.2 × `Ğ_{(1)(0)}` of
§6.1) and at `(2)` (`Ğ_{(3)(2)}` of §6.1 × `Ğ_{(2)(0)}` of §7.2): `Q(Y₁)` and `Q(Y₂)`. -/
theorem pentagonBoundaryFace_inl_three_zero (v : Fin 1 → ℤ) :
    (∃ f : PentagonBoundaryFace (n := 0) ![3] ![0], ∃ y, f = .inl y ∧ y.1.1 = v) ↔
      v = ![1] ∨ v = ![2] := by
  have hR : (![3] : Fin 1 → ℤ) (Fin.last 0) - (![0] : Fin 1 → ℤ) (Fin.last 0) = 3 ∧
      Fin.init (![0] : Fin 1 → ℤ) ≤ Fin.init ![3] ∧
      Fin.init (![3] : Fin 1 → ℤ) ≤ Fin.init ![0] + 1 :=
    ⟨by decide, fun i => i.elim0, fun i => i.elim0⟩
  have hlt : ∀ a b : ℤ, a < b → (![a] : Fin 1 → ℤ) < ![b] := fun a b h =>
    Pi.lt_def.2 ⟨fun i => by fin_cases i; exact h.le, 0, h⟩
  have e₂ : ∀ a : ℤ, ↥(normalizedExtendedCubeParameters (n := 0) ![a + 2] ![a]) := fun a =>
    ⟨(fun k => if (k.2 : ℕ) = 0 then -1 / 2 else 1 / 2, 0), ⟨fun i m m' h => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      obtain ⟨m, hm⟩ := m; obtain ⟨m', hm'⟩ := m'
      simp only at h ⊢
      subst h
      obtain rfl : m = 0 := by simp at hm'; omega
      norm_num, Or.inl rfl⟩, by
      rw [Fintype.sum_sigma, Fin.sum_univ_one]
      have : ((![a + 2] : Fin 1 → ℤ) 0 - (![a] : Fin 1 → ℤ) 0).toNat = 2 := by simp
      rw [Fin.sum_univ_eq_sum_range (fun m => if m = 0 then (-1 / 2 : ℝ) else 1 / 2), this]
      norm_num [Finset.sum_range_succ]⟩
  have e₁ : ∀ a : ℤ, ↥(normalizedCubeParameters (N := 1) ![a + 1] ![a]) := fun a =>
    ⟨0, by simp [normalizedCubeParameters]⟩
  constructor
  · rintro ⟨-, ⟨⟨v, -, h₁, h₂⟩, -⟩, -, rfl⟩
    have a : 0 < v 0 := by
      obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h₁; fin_cases i; simpa using hi
    have b : v 0 < 3 := by
      obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h₂; fin_cases i; simpa using hi
    rcases (by omega : v 0 = 1 ∨ v 0 = 2) with h | h
    · left; ext i; fin_cases i; simpa using h
    · right; ext i; fin_cases i; simpa using h
  · rintro (rfl | rfl)
    · refine ⟨.inl ⟨⟨![1], hR, hlt 0 1 (by norm_num), hlt 1 3 (by norm_num)⟩, ?_, ?_⟩, _, rfl, rfl⟩
      · simp only [show ![(3 : ℤ)] = ![1 + 2] by norm_num]
        exact cast (by simp) (e₂ 1)
      · simp only [show ![(1 : ℤ)] = ![0 + 1] by norm_num]
        exact cast (by simp) (e₁ 0)
    · refine ⟨.inl ⟨⟨![2], hR, hlt 0 2 (by norm_num), hlt 2 3 (by norm_num)⟩, ?_, ?_⟩, _, rfl, rfl⟩
      · simp only [show ![(3 : ℤ)] = ![2 + 1] by norm_num]
        exact cast (by simp) (e₁ 2)
      · simp only [show ![(2 : ℤ)] = ![0 + 2] by norm_num]
        exact cast (by simp) (e₂ 0)

/-- The faces (b) are the open edges: the corner `(-1, -1/2) = Q(S₃₁) ∩ Q(S₃₀)`, of codimension 2,
is not a face. -/
theorem pentagonBoundaryFace_inr_ne_corner (f : PentagonBoundaryFace (n := 0) ![3] ![0]) (y)
    (hf : f = .inr y) : (y.2.2 : ℝ × ℝ) ≠ (-1, -1 / 2) := by
  obtain ⟨-, ⟨S, -⟩, ⟨p, -, hp⟩⟩ := y
  rintro rfl
  have h₃₁ : ((-1 : ℝ), (-1 / 2 : ℝ)) ∈ pentagonFace .sphere₃₁ :=
    ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩
  have h₃₀ : ((-1 : ℝ), (-1 / 2 : ℝ)) ∈ pentagonFace .sphere₃₀ :=
    ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  apply hp
  by_cases hS : S = .sphere₃₀
  · subst hS
    exact mem_iUnion₂.2 ⟨.sphere₃₁, fun h => PentagonCut.noConfusion h, h₃₁⟩
  · exact mem_iUnion₂.2 ⟨.sphere₃₀, Ne.symm hS, h₃₀⟩

section Components

variable {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
  {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ α, InvolutiveNeg (Λ₀ α)]
  (pts : Cr₁ → Cr₀ → Type) [Fintype (Σ β α, pts β α)] (e : ∀ β α, pts β α → Λ₁ β ≃ Λ₀ α)
  (he : ∀ β α p o, e β α p (-o) = -e β α p o)

/-- `k_{(3)(0)} = +m̆`: `s((3), (0)) = 3 + 3 = 6`. -/
theorem pentagonComponent_three_zero :
    pentagonComponent (n := 0) ![3] ![0] pts e he = cubeMap pts e he := by
  rw [pentagonComponent, if_pos (by decide), cubeHomotopyComponent]
  have hs : signFunction (N := 0 + 1) ![3] ![0] = 6 := by norm_num [signFunction]
  rw [hs, Int.negOnePow_even 6 ⟨3, rfl⟩]
  simp

/-- `k_{(1,3)(1,0)} = -m̆`: `s = 3 + 4 = 7`. -/
theorem pentagonComponent_edge :
    pentagonComponent (n := 1) ![1, 3] ![1, 0] pts e he = -cubeMap pts e he := by
  rw [pentagonComponent, if_pos (by decide), cubeHomotopyComponent]
  have hs : signFunction (N := 1 + 1) ![1, 3] ![1, 0] = 7 := by
    norm_num [signFunction, Fin.sum_univ_succ]
  rw [hs, Int.negOnePow_odd 7 ⟨3, rfl⟩]
  simp

/-- `k_vu = 0` off the pentagon range: `v_N - u_N = 2`. -/
theorem pentagonComponent_two_zero : pentagonComponent (n := 0) ![2] ![0] pts e he = 0 := by
  rw [pentagonComponent, if_neg (by decide)]

/-- If every solution is asymptotic to an irreducible critical point, `n⁰` is the full count. -/
theorem auxiliaryComponent_of_irreducible (r : ∀ γ α, pts γ α → UnlinkCriticalPoint)
    (hr : ∀ γ α p, (r γ α p).angle ∈ Ioo 0 Real.pi) :
    auxiliaryComponent pts r e he = cubeMap pts e he := by
  let : DecidablePred fun p : Σ γ α, pts γ α => (r p.1 p.2.1 p.2.2).angle ∈ Ioo 0 Real.pi :=
    fun _ => Classical.propDecidable _
  simp only [auxiliaryComponent, filteredCubeMap, cubeMap, Cobordism.OrientedPoints.count]
  exact Fintype.sum_equiv (M := FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀)
    (Equiv.subtypeUnivEquiv fun p : Σ γ α, pts γ α => hr _ _ p.2.2) _ _ fun _ => rfl

omit [DecidableEq Cr₁] in
/-- Solutions asymptotic to the reducible endpoint `θ = 0` are not counted. -/
theorem auxiliaryComponent_of_reducible (r : ∀ γ α, pts γ α → UnlinkCriticalPoint)
    (hr : ∀ γ α p, (r γ α p).angle = 0) : auxiliaryComponent pts r e he = 0 := by
  simp only [auxiliaryComponent, filteredCubeMap, Cobordism.OrientedPoints.count]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : 0 < (r _ _ p.1.2.2).angle := p.2.1
  rw [hr] at h
  exact (lt_irrefl _ h).elim

end Components

/-- `diag(i, -i)`, the element (24) of `SU(2)`. -/
def quatI : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]),
      by simp [Matrix.det_fin_two]⟩⟩

/-- `j = [[0, 1], [-1, 0]]`, traceless in `SU(2)`, at distance `π/2` from `i`. -/
def quatJ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]),
      by simp [Matrix.det_fin_two]⟩⟩

/-- Both meridians to `i`: the reducible endpoint `θ = 0` of `C(S₃₀, ∂Δ)`. -/
theorem UnlinkCriticalPoint.angle_quatI_quatI :
    UnlinkCriticalPoint.angle (Quot.mk _ ⟨FreeGroup.lift ![quatI, quatI], fun k => by
      fin_cases k <;> simp [quatI, FreeGroup.lift_apply_of, Matrix.trace_fin_two]⟩) = 0 := by
  show Real.arccos _ = 0
  norm_num [quatI, FreeGroup.lift_apply_of, Matrix.trace_fin_two, Matrix.mul_fin_two]

/-- Meridians to `i`, `j`: the irreducible point `θ = π/2`. -/
theorem UnlinkCriticalPoint.angle_quatI_quatJ :
    UnlinkCriticalPoint.angle (Quot.mk _ ⟨FreeGroup.lift ![quatI, quatJ], fun k => by
      fin_cases k <;> simp [quatI, quatJ, FreeGroup.lift_apply_of, Matrix.trace_fin_two]⟩) =
      Real.pi / 2 := by
  show Real.arccos _ = _
  norm_num [quatI, quatJ, FreeGroup.lift_apply_of, Matrix.trace_fin_two, Matrix.mul_fin_two,
    Real.arccos_zero]

/-- The component of `K₃₀` from `C_{(a,3)}` to `C_{(b,0)}` is `k_{(a3)(b0)}` if `b ≤ a`, else 0. -/
theorem pentagonBlockMap_of_apply (Cc : (Fin (n + 1) → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (k : ∀ v u, Cc v →+ Cc u) (a b : Finset.Icc (0 : Fin n → ℤ) 1)
    (x : Cc (Fin.snoc (α := fun _ => ℤ) a.1 3)) :
    pentagonBlockMap Cc k (of _ a x) b = if ∀ i, b.1 i ≤ a.1 i then k _ _ x else 0 := by
  simp [pentagonBlockMap, cubeBlockMap, DirectSum.sum_apply, DirectSum.of_apply]

/-- `K₃₀` on `C_{(a,3)}` has `k_{(a3)(a0)}` as its component at `a`. -/
theorem pentagonBlockMap_diag (Cc : (Fin (n + 1) → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (k : ∀ v u, Cc v →+ Cc u) (a : Finset.Icc (0 : Fin n → ℤ) 1)
    (x : Cc (Fin.snoc (α := fun _ => ℤ) a.1 3)) : pentagonBlockMap Cc k (of _ a x) a = k _ _ x := by
  rw [pentagonBlockMap_of_apply, if_pos fun _ => le_rfl]

section Remainder

variable {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
  {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ α, InvolutiveNeg (Λ₀ α)]
  (w u : Fin (n + 1) → ℤ) (ends : Cr₁ → Cr₀ → Type) [Fintype (Σ γ α, ends γ α)]
  (face : ∀ γ α, ends γ α → PentagonBoundaryFace w u) (e : ∀ γ α, ends γ α → Λ₁ γ ≃ Λ₀ α)
  (he : ∀ γ α p o, e γ α p (-o) = -e γ α p o)

omit [DecidableEq Cr₁] in
/-- Ends over the faces (a) `Ğ_wv × Ğ_vu` contribute nothing to `n_wu`. -/
theorem remainderComponent_of_inl (hf : ∀ γ α p, ∃ y, face γ α p = .inl y) :
    remainderComponent w u ends face e he = 0 := by
  simp only [remainderComponent, filteredCubeMap, Cobordism.OrientedPoints.count]
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨q, hq, -⟩ := p.2
  obtain ⟨y, hy⟩ := hf _ _ p.1.2.2
  exact (Sum.inl_ne_inr (hy.symm.trans hq)).elim

/-- If every end lies over `G_{w'u'} × Q(S₃₀)`, `n_wu` is the full signed count of the ends. -/
theorem remainderComponent_of_sphere₃₀
    (hf : ∀ γ α p, ∃ q, face γ α p = .inr q ∧ q.2.1.1 = .sphere₃₀) :
    remainderComponent w u ends face e he = cubeMap ends e he := by
  classical
  simp only [remainderComponent, filteredCubeMap, cubeMap, Cobordism.OrientedPoints.count]
  exact Fintype.sum_equiv (M := FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀)
    (Equiv.subtypeUnivEquiv fun p : Σ γ α, ends γ α => hf _ _ p.2.2) _ _ fun _ => rfl

omit [DecidableEq Cr₁] in
/-- Ends over `G_{w'u'} × Q(S₃₁)` (a summand `(S⁴, RP²)` split off) are not counted. -/
theorem remainderComponent_of_sphere₃₁
    (hf : ∀ γ α p, ∃ q, face γ α p = .inr q ∧ q.2.1.1 = .sphere₃₁) :
    remainderComponent w u ends face e he = 0 := by
  simp only [remainderComponent, filteredCubeMap, Cobordism.OrientedPoints.count]
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨q, hq, hS⟩ := p.2
  obtain ⟨q', hq', hS'⟩ := hf _ _ p.1.2.2
  obtain rfl := Sum.inr_injective (hq.symm.trans hq')
  cases hS.symm.trans hS'

end Remainder

/-- The model discs avoid the centre of `B⁴`: two discs, not one through `0`. -/
theorem zero_not_mem_doubleDiskModel : (0 : EuclideanSpace ℝ (Fin 4)) ∉ doubleDiskModel := by
  rintro ⟨-, h, -⟩
  norm_num at h

/-- Both discs are present: `(0, 0, 0, ±1/2) ∈ Δ₀`. -/
theorem mem_doubleDiskModel :
    EuclideanSpace.single 3 (1 / 2 : ℝ) ∈ doubleDiskModel ∧
      EuclideanSpace.single 3 (-1 / 2 : ℝ) ∈ doubleDiskModel := by
  have h₀ : (0 : Fin 4) ≠ 3 := by decide
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  refine ⟨⟨?_, Or.inl ?_, ?_⟩, ⟨?_, Or.inr ?_, ?_⟩⟩ <;> norm_num [PiLp.single_apply, h₀, h₁, h₂]

end InstantonFloer
