/-
The rectangles into which discs and spanning arcs cut the parabolic part of the balls.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalDisc
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalRim
import Canon.Lemmas.Surface.AnnulusRectangles

/-!
# Rectangles of the parabolic part

In a prime system the two ends of a gap lie on different circles of their parabolic annulus:
otherwise the gap could be pushed into `P` without a crossing, and two edges of one side would
have one face.  Every annulus meets a slab, as its core bounds no disc in a ball.  So the gaps
beside the discs, with any further disjoint spanning arcs in the balls, cut the parabolic part of
the balls into rectangles, and the two faces at the ends of a rectangle differ.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsPrime.not_joinedIn_gap`.
* `SkeinStructure.Guts.DiscSystem.IsPrime.exists_parabolic_rectangles`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A connected set in finitely many disjoint closed sets lies in one of them. -/
private theorem exists_subset_of_iUnion {ι : Type*} [Finite ι] {F : ι → Set X}
    (hF : ∀ a, IsClosed (F a)) (hd : Pairwise fun a b => Disjoint (F a) (F b)) {S : Set X}
    (hS : IsPreconnected S) (hne : S.Nonempty) (hsub : S ⊆ ⋃ a, F a) : ∃ a, S ⊆ F a := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hsub hx)
  let U : Set X := ⋃ b ∈ {b | b ≠ a}, F b
  have hU : IsClosed U := (toFinite _).isClosed_biUnion fun b _ => hF b
  have hdU : Disjoint (F a) U := by
    simp only [U, disjoint_iUnion₂_right]
    exact fun b hb => hd (Ne.symm hb)
  refine ⟨a, (isPreconnected_iff_subset_of_disjoint_closed.1 hS (F a) U (hF a) hU
    (fun y hy => ?_) (by rw [hdU.inter_eq, inter_empty])).resolve_right
      fun h => disjoint_left.1 hdU ha (h hx)⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hsub hy)
  by_cases e : b = a
  · exact Or.inl (e ▸ hb)
  · exact Or.inr (mem_biUnion e hb)

/-- The point of a gap depends continuously on its parameter. -/
theorem continuous_gapArc (i : Fin m) (j : Fin (D.sides i)) : Continuous (D.gapArc i j) :=
  (continuous_subtype_val.comp (Circle.exp.continuous.comp ((continuous_const.mul
    (continuous_const.add continuous_subtype_val)).div_const _))).subtype_mk _

/-- The sine at a gap. -/
theorem sin_gapArc (i : Fin m) (j : Fin (D.sides i)) (u : I) :
    Real.sin (D.sides i * (π * (2 * (j : ℕ) + 1 + (u : ℝ)) / D.sides i)) =
      -Real.sin (π * u) := by
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  rw [mul_div_cancel₀ _ hk, show π * (2 * ((j : ℕ) : ℝ) + 1 + (u : ℝ)) =
    π * u + π + (j : ℕ) * (2 * π) by ring, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]

/-- A gap lies on the parabolic part at every height of the slab, with exactly its ends in
`P`. -/
theorem slab_gapArc_mem (i : Fin m) (j : Fin (D.sides i)) (u : I) (t : ℝ) :
    D.slab i (D.gapArc i j u, t) ∈ parabolic P ∧
      (D.slab i (D.gapArc i j u, t) ∈ P ↔ u = 0 ∨ u = 1) := by
  set θ := π * (2 * (j : ℕ) + 1 + (u : ℝ)) / D.sides i with hθ
  have he : D.gapArc i j u = rimPoint θ := rfl
  have hs : Real.sin (D.sides i * θ) = -Real.sin (π * u) := sin_gapArc i j u
  have hpos : 0 ≤ Real.sin (π * (u : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le u.2.2)
  refine ⟨?_, ?_⟩
  · rw [he]
    by_contra hn
    have hb : D.slab i (rimPoint θ, t) ∈ TopManifold.boundary 3 X :=
      (D.slab_mem_boundary_iff i _).2 (Circle.norm_coe _)
    have hP : D.slab i (rimPoint θ, t) ∈ P :=
      by_contra fun h => hn (subset_closure ⟨hb, h⟩)
    have := (slab_rimPoint_mem_iff j.pos.ne' θ t).1 ⟨hP, hn⟩
    linarith
  · rw [he, D.slab_mem_iff, im_pow_rimPoint, hs]
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨Circle.norm_coe _, ?_⟩⟩
    · by_contra! hu
      have h0 : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu.1
      have h1 : (u : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hu.2
      have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
        (mul_lt_of_lt_one_right Real.pi_pos h1)
      linarith
    · rcases h with rfl | rfl <;> simp

/-- A parabolic point of a slab lies over a gap. -/
theorem exists_eq_gapArc {i : Fin m} (hk : D.sides i ≠ 0) {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (h : D.slab i (z, t) ∈ parabolic P) : ∃ j u, z = D.gapArc i j u := by
  have hb : D.slab i (z, t) ∈ TopManifold.boundary 3 X → ‖(z : ℂ)‖ = 1 :=
    (D.slab_mem_boundary_iff i _).1
  have hz : ‖(z : ℂ)‖ = 1 := by
    have hc : IsClosed {p : closedBall (0 : ℂ) 1 × ℝ | ‖(p.1 : ℂ)‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h' : (z, t) ∈ closure (D.slab i ⁻¹' (TopManifold.boundary 3 X \ P)) := by
      rwa [← (D.isOpenEmbedding_slab i).isOpenMap.preimage_closure_eq_closure_preimage
        (D.isOpenEmbedding_slab i).continuous]
    exact closure_minimal (fun p hp => (D.slab_mem_boundary_iff i p).1 hp.1) hc h'
  obtain ⟨θ, rfl⟩ := exists_eq_rimPoint hz
  have hs : Real.sin (D.sides i * θ) ≤ 0 :=
    le_of_not_gt fun hs => ((slab_rimPoint_mem_iff hk θ t).2 hs).2 h
  have hπ := Real.pi_pos
  have hk' : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  set x := toIcoMod Real.two_pi_pos π (D.sides i * θ) with hx
  set l := toIcoDiv Real.two_pi_pos π (D.sides i * θ) with hl
  have hxe : x = D.sides i * θ - (l : ℝ) * (2 * π) := by
    rw [hx, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  have hxr : x ∈ Ico π (π + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hx2 : x ≤ 2 * π := by
    by_contra! h2
    have h3 : 0 < Real.sin (x - 2 * π) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hxr.2])
    rw [Real.sin_sub_two_pi, hxe, Real.sin_sub_int_mul_two_pi] at h3
    linarith
  have hk0 : (0 : ℤ) < D.sides i := by exact_mod_cast Nat.pos_of_ne_zero hk
  refine ⟨⟨(l % (D.sides i : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos l hk0
    have h2 := Int.emod_nonneg l hk0.ne'
    omega⟩, ⟨x / π - 1, by rw [le_sub_iff_add_le, zero_add, one_le_div hπ]; exact hxr.1,
      by rw [sub_le_iff_le_add, div_le_iff₀ hπ]; linarith⟩, Subtype.ext ?_⟩
  show (Circle.exp θ : ℂ) = Circle.exp _
  refine congrArg _ (Circle.exp_eq_exp.2 ⟨l / (D.sides i : ℤ), ?_⟩)
  have e : (((l % (D.sides i : ℤ)).toNat : ℕ) : ℝ) =
      (l : ℝ) - (D.sides i : ℝ) * ((l / (D.sides i : ℤ) : ℤ) : ℝ) := by
    have h2 := Int.emod_nonneg l hk0.ne'
    have : (((l % (D.sides i : ℤ)).toNat : ℕ) : ℤ) =
        l - (D.sides i : ℤ) * (l / (D.sides i : ℤ)) := by
      rw [Int.toNat_of_nonneg h2, Int.emod_def]
    exact_mod_cast this
  simp only [e]
  rw [hxe]
  field_simp
  ring

/-- A point of the gaps determines its gap and its parameter. -/
theorem eq_of_gapArc_eq {i : Fin m} {j j' : Fin (D.sides i)} {u u' : I}
    (h : D.gapArc i j u = D.gapArc i j' u') : j = j' ∧ u = u' := by
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1
    (Circle.coe_injective (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h))
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have e : 2 * ((j : ℕ) : ℝ) + 1 + u = 2 * ((j' : ℕ) : ℝ) + 1 + u' + l * (2 * D.sides i) := by
    field_simp at hl
    linear_combination hl
  have hj : ((j : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast j.2
  have hj' : ((j' : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast j'.2
  have n0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ ((j' : ℕ) : ℝ) := Nat.cast_nonneg _
  have hl0 : l = 0 := by
    rcases lt_trichotomy l 0 with hlt | hlt | hlt
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
    · exact hlt
    · have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlt
      nlinarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
  subst hl0
  simp only [Int.cast_zero, zero_mul, add_zero] at e
  have hjj : (j : ℕ) = j' := by
    rcases lt_trichotomy (j : ℕ) j' with hlt | hlt | hlt
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [u.2.2, u'.2.1]
    · exact hlt
    · have : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [u.2.1, u'.2.2]
  refine ⟨Fin.ext hjj, Subtype.ext ?_⟩
  rw [hjj] at e
  linarith

/-- The two ends of a gap lie on different faces beside a disc of a prime system. -/
theorem IsPrime.face_gapArc_ne (hD : D.IsPrime) (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    D.face (D.side i b (D.gapArc i j 0)) ≠ D.face (D.side i b (D.gapArc i j 1)) := by
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hk2 : (2 : ℝ) ≤ D.sides i := by exact_mod_cast hD.two_le_sides i
  have hmem : ∀ u : I, u = 0 ∨ u = 1 → D.gapArc i j u ∈ D.edges i := fun u hu =>
    (D.slab_mem_iff i (D.gapArc i j u, 0)).1 ((slab_gapArc_mem i j u 0).2.2 hu)
  have h0 : D.gapArc i j 0 ∈ D.edgeArc i j :=
    ⟨π * (2 * (j : ℕ) + 1) / D.sides i, ⟨by gcongr; linarith, le_rfl⟩,
      Subtype.ext (congrArg (fun θ : ℝ => (Circle.exp θ : ℂ)) (by simp))⟩
  intro h
  have h1 := hD.edge_eq i b _ (hmem 0 (Or.inl rfl)) _ (hmem 1 (Or.inr rfl)) h
  rw [← connectedComponentIn_edgePoint] at h0
  rw [← connectedComponentIn_eq h0, connectedComponentIn_edgePoint] at h1
  obtain ⟨θ, ⟨g0, g1⟩, e⟩ := h1
  have e' : Circle.exp θ = Circle.exp (π * (2 * (j : ℕ) + 1 + ((1 : I) : ℝ)) / D.sides i) :=
    Circle.coe_injective (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) e)
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 e'
  simp only [Icc.coe_one] at hl
  rw [div_le_iff₀ hk] at g0
  rw [le_div_iff₀ hk] at g1
  have e2 : θ * D.sides i = π * (2 * (j : ℕ) + 1 + 1) + l * (2 * π) * D.sides i := by
    rw [hl]
    field_simp
  have hπ := Real.pi_pos
  rcases lt_trichotomy l 0 with hlt | hlt | hlt
  · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith [mul_pos hπ hk]
  · subst hlt
    simp at e2
    nlinarith
  · have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlt
    nlinarith [mul_pos hπ hk]

/-- A point of the balls beside no disc has a neighbourhood in the balls. -/
theorem cut_mem_nhds_of_forall_ne_side [T2Space X] {x : X} (hx : x ∈ D.cut)
    (h : ∀ i b z, x ≠ D.side i b z) : D.cut ∈ 𝓝 x := by
  let C : Set X := ⋃ i, D.slab i '' (univ ×ˢ Icc (-1) 1)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (D.isOpenEmbedding_slab i).continuous).isClosed
  have hxC : x ∉ C := by
    simp only [C, mem_iUnion, not_exists]
    rintro i ⟨⟨z, t⟩, ⟨-, ht⟩, e⟩
    have ht' : t ∉ Ioo (-1 : ℝ) 1 := (slab_mem_cut_iff i (z, t)).1 (e ▸ hx)
    simp only [mem_Ioo, not_and, not_lt] at ht'
    rcases eq_or_ne t (-1) with rfl | hne
    · exact h i false z (by simpa [side, height] using e.symm)
    · obtain rfl : t = 1 := le_antisymm ht.2 (ht' (lt_of_le_of_ne ht.1 hne.symm))
      exact h i true z (by simpa [side, height] using e.symm)
  filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy i ⟨p, hp, e⟩
  exact hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, e⟩)

/-- **The two ends of a gap are not joined in the circles bounding the parabolic part.** -/
theorem IsPrime.not_joinedIn_gap (hX : IsPared P) (hD : D.IsPrime) (i : Fin m)
    (j : Fin (D.sides i)) (t : ℝ) :
    ¬ JoinedIn (P ∩ parabolic P) (D.slab i (rimPoint (π * (2 * j + 1) / D.sides i), t))
      (D.slab i (rimPoint (π * (2 * j + 2) / D.sides i), t)) := by
  have := hX.t2Space
  have e0 : rimPoint (π * (2 * j + 1) / D.sides i) = D.gapArc i j 0 :=
    Subtype.ext (congrArg (fun θ : ℝ => (Circle.exp θ : ℂ)) (by simp))
  have e1 : rimPoint (π * (2 * j + 2) / D.sides i) = D.gapArc i j 1 :=
    Subtype.ext (congrArg (fun θ : ℝ => (Circle.exp θ : ℂ)) (by simp; ring))
  rw [e0, e1]
  intro h
  have hvert : ∀ (u : I) (s s' : ℝ), u = 0 ∨ u = 1 → JoinedIn (P ∩ parabolic P)
      (D.slab i (D.gapArc i j u, s)) (D.slab i (D.gapArc i j u, s')) := fun u s s' hu =>
    ((((convex_univ (𝕜 := ℝ) (E := ℝ)).isPathConnected univ_nonempty).image
      ((D.isOpenEmbedding_slab i).continuous.comp (continuous_const.prodMk continuous_id))).joinedIn
      _ ⟨s, mem_univ _, rfl⟩ _ ⟨s', mem_univ _, rfl⟩).mono (by
        rintro _ ⟨r, -, rfl⟩
        exact ⟨(slab_gapArc_mem i j u r).2.2 hu, (slab_gapArc_mem i j u r).1⟩)
  have h' := ((hvert 0 1 t (Or.inl rfl)).trans h).trans (hvert 1 t 1 (Or.inr rfl))
  obtain ⟨k, A, hA, hAd, hpar, hAP, -⟩ := hX.exists_annuli
  let g : I → X := fun u => D.slab i (D.gapArc i j u, 1)
  have hg : Continuous g :=
    (D.isOpenEmbedding_slab i).continuous.comp
      ((continuous_gapArc i j).prodMk continuous_const)
  have hcl : ∀ a, IsClosed (range (A a)) := fun a =>
    (isCompact_range (A a).continuous).isClosed
  obtain ⟨a, ha⟩ := exists_subset_of_iUnion hcl hAd (isPreconnected_range hg) (range_nonempty g)
    (by rintro _ ⟨u, rfl⟩; exact hpar.subset (slab_gapArc_mem i j u 1).1)
  set δ := h'.somePath
  obtain ⟨a', ha'⟩ := exists_subset_of_iUnion hcl hAd (isPreconnected_range δ.continuous)
    (range_nonempty δ) (by rintro _ ⟨u, rfl⟩; exact hpar.subset (h'.somePath_mem u).2)
  obtain rfl : a' = a := by
    by_contra hne
    exact disjoint_left.1 (hAd hne) (ha' ⟨0, rfl⟩)
      (ha ⟨0, (show g 0 = δ 0 by rw [δ.source])⟩)
  let q : I → Circle × I := fun u => (hA a').toHomeomorph.symm ⟨g u, ha (mem_range_self u)⟩
  have hqc : Continuous q :=
    (hA a').toHomeomorph.symm.continuous.comp (hg.subtype_mk _)
  have hq : ∀ u, A a' (q u) = g u := fun u =>
    congrArg Subtype.val ((hA a').toHomeomorph.apply_symm_apply ⟨g u, ha (mem_range_self u)⟩)
  let r : I → Circle × I := fun u => (hA a').toHomeomorph.symm ⟨δ u, ha' (mem_range_self u)⟩
  have hrc : Continuous r :=
    (hA a').toHomeomorph.symm.continuous.comp (δ.continuous.subtype_mk _)
  have hr : ∀ u, A a' (r u) = δ u := fun u =>
    congrArg Subtype.val ((hA a').toHomeomorph.apply_symm_apply ⟨δ u, ha' (mem_range_self u)⟩)
  -- the joining path stays at one height
  have hr01 : ∀ u, (r u).2 = 0 ∨ (r u).2 = 1 := fun u =>
    (hAP a' _).1 (by rw [hr]; exact (h'.somePath_mem u).1)
  have hconst : (r 0).2 = (r 1).2 :=
    Subtype.ext (isPreconnected_univ.constant_of_mapsTo
      (toFinite ({0, 1} : Set ℝ)).isDiscrete (f := fun u => ((r u).2 : ℝ))
      (continuous_subtype_val.comp (continuous_snd.comp hrc)).continuousOn
      (fun u _ => (hr01 u).imp (fun e => by simp [e]) fun e => by simp [e]) trivial trivial)
  have hq0 : q 0 = r 0 := (hA a').injective (by rw [hq, hr, δ.source])
  have hq1 : q 1 = r 1 := (hA a').injective (by rw [hq, hr, δ.target])
  -- pushed along the annulus to that height the gap is a path of `P`
  set e := (r 0).2
  let ε : Path (g 0) (g 1) :=
    { toFun := fun u => A a' ((q u).1, e)
      continuous_toFun := (A a').continuous.comp ((continuous_fst.comp hqc).prodMk continuous_const)
      source' := by rw [← hq 0]; exact congrArg (A a') (Prod.ext rfl (by rw [hq0]))
      target' := by rw [← hq 1]; exact congrArg (A a') (Prod.ext rfl (by rw [hq1]; exact hconst)) }
  let γ : Path (g 0) (g 1) := ⟨⟨g, hg⟩, rfl, rfl⟩
  have hgcut : ∀ u, g u ∈ D.cut := fun u => (slab_mem_cut_iff i _).2 (by simp)
  have hw : D.word ε = 1 := by
    rw [← word_eq_one_of_forall_mem_cut γ hgcut]
    let mixI : I × I → I := fun p => ⟨(1 - (p.1 : ℝ)) * (e : ℝ) + p.1 * ((q p.2).2 : ℝ),
      by nlinarith [p.1.2.1, p.1.2.2, e.2.1, (q p.2).2.2.1],
      by nlinarith [p.1.2.1, p.1.2.2, e.2.2, (q p.2).2.2.2]⟩
    have hmix : Continuous mixI := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_snd.comp (hqc.comp continuous_snd))))) _
    refine D.word_eq_of_homotopic ⟨{
      toFun := fun p => A a' ((q p.2).1, mixI p)
      continuous_toFun := (A a').continuous.comp
        ((continuous_fst.comp (hqc.comp continuous_snd)).prodMk hmix)
      map_zero_left := fun u => congrArg (A a') (Prod.ext rfl (Subtype.ext (by simp [mixI])))
      map_one_left := fun u => by
        show A a' _ = g u
        rw [← hq u]
        exact congrArg (A a') (Prod.ext rfl (Subtype.ext (by simp [mixI])))
      prop' := fun s u hu => congrArg (A a') (Prod.ext rfl (Subtype.ext ?_)) }⟩
    show (1 - (s : ℝ)) * (e : ℝ) + s * ((q u).2 : ℝ) = e
    have he : (q u).2 = e := by
      rcases hu with rfl | rfl
      · rw [hq0]
      · rw [hq1]; exact hconst.symm
    rw [he]
    ring
  exact hD.face_gapArc_ne i true j (hD.face_eq_of_word_eq_one (hgcut 0) (hgcut 1) ε
    (fun u => (hAP a' _).2 (hr01 0)) hw)

/-- The core of an annulus of the parabolic part lies in no ball, so the annulus meets an open
slab. -/
theorem exists_notMem_cut [T2Space X] {A : C(Circle × I, X)} (hA : IsEmbedding A)
    (hinj : Manifold3.IsPi1Injective (range A)) : ∃ q, A q ∉ D.cut := by
  by_contra! hcut
  set B := connectedComponentIn D.cut (A (1, 0))
  obtain ⟨β⟩ := D.nonempty_homeomorph_ball (A (1, 0)) (hcut _)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : ContractibleSpace ↥B := β.contractibleSpace
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hcore : Continuous fun u : Circle => A (u, 0) :=
    A.continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : range (fun u : Circle => A (u, 0)) ⊆ B :=
    (isPreconnected_range hcore).subset_connectedComponentIn ⟨1, rfl⟩
      (range_subset_iff.2 fun u => hcut _)
  let γ : C(Circle, ↥B) := ⟨fun u => ⟨A (u, 0), hsub ⟨u, rfl⟩⟩, hcore.subtype_mk _⟩
  obtain ⟨f, hf, -, hfe⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic γ
    ((id_nullhomotopic ↥B).comp_left γ)
  exact not_exists_disc_core hA hinj 0
    ⟨⟨fun z => f z, hf.comp_continuous continuous_subtype_val fun z => z.2⟩, fun u => hfe u⟩

/-- **Spanning arcs and gaps cut the parabolic part of the balls into rectangles**, whose sides
on the parabolic circles lie on different faces. -/
theorem IsPrime.exists_parabolic_rectangles (hX : IsPared P) (hD : D.IsPrime) {κ : Type*}
    [Finite κ] (γ : κ → C(I, X)) (hγ : ∀ k, IsEmbedding (γ k))
    (hγA : ∀ k u, γ k u ∈ parabolic P) (hγP : ∀ k u, γ k u ∈ P ↔ u = 0 ∨ u = 1)
    (hγc : ∀ k u, γ k u ∈ D.cut ∧ ∀ i b z, γ k u ≠ D.side i b z)
    (hspan : ∀ k, ¬ JoinedIn (P ∩ parabolic P) (γ k 0) (γ k 1))
    (hd : Pairwise fun k l => Disjoint (range (γ k)) (range (γ l))) :
    ∃ (n : ℕ) (R : Fin n → C(I × I, X)),
      (∀ r, IsEmbedding (R r) ∧ range (R r) ⊆ parabolic P ∩ D.cut ∧
        (∀ p, R r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
        (∀ p, ((∃ i b z, R r p = D.side i b z) ∨ ∃ k, R r p ∈ range (γ k)) →
          p.1 = 0 ∨ p.1 = 1) ∧
        D.face (R r (0, 0)) ≠ D.face (R r (0, 1)) ∧
        ∀ a : I, (a = 0 ∨ a = 1) → ∃ L : C(I, X), ((∃ k, L = γ k) ∨
            ∃ i b, ∃ j : Fin (D.sides i), ∀ u : I,
              L u = D.side i b (rimPoint (π * (2 * j + 1 + u) / D.sides i))) ∧
          ((∀ u, R r (a, u) = L u) ∨ ∀ u, R r (a, u) = L (unitInterval.symm u))) ∧
      (⋃ r, range (R r)) = parabolic P ∩ D.cut ∧
      ∀ r r' p p', R r p = R r' p' →
        (r = r' ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)) := by
  classical
  have := hX.t2Space
  obtain ⟨N, A, hA, hAd, hpar, hAP, hAinj, -⟩ := hX.exists_annuli
  have := Fintype.ofFinite κ
  have hcl : ∀ a, IsClosed (range (A a)) := fun a => (isCompact_range (A a).continuous).isClosed
  -- the arcs
  let W := κ ⊕ (Σ i : Fin m, Fin (D.sides i)) × Bool
  let G : W → C(I, X) := Sum.elim γ fun w =>
    ⟨fun u => D.side w.1.1 w.2 (D.gapArc w.1.1 w.1.2 u),
      (continuous_side _ _).comp (continuous_gapArc _ _)⟩
  have hside_eq : ∀ i i' b b' z z', D.side i b z = D.side i' b' z' → i = i' ∧ b = b' := by
    intro i i' b b' z z' h
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
    refine ⟨rfl, ?_⟩
    have := congrArg Prod.snd ((D.isOpenEmbedding_slab i).injective h)
    revert this
    cases b <;> cases b' <;> norm_num [height]
  have hGA : ∀ w u, G w u ∈ parabolic P := by
    rintro (k | w) u
    exacts [hγA k u, (slab_gapArc_mem _ _ u _).1]
  have hGP : ∀ w u, G w u ∈ P ↔ u = 0 ∨ u = 1 := by
    rintro (k | w) u
    exacts [hγP k u, (slab_gapArc_mem _ _ u _).2]
  have hGc : ∀ w u, G w u ∈ D.cut := by
    rintro (k | ⟨w, b⟩) u
    exacts [(hγc k u).1, (slab_mem_cut_iff _ _).2 (by cases b <;> simp [height])]
  have hGi : ∀ w, Function.Injective (G w) := by
    rintro (k | ⟨⟨i, j⟩, b⟩) u v h
    · exact (hγ k).injective h
    · exact (eq_of_gapArc_eq (congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective h))).2
  have hGs : ∀ w, ¬ JoinedIn (P ∩ parabolic P) (G w 0) (G w 1) := by
    rintro (k | ⟨⟨i, j⟩, b⟩) h
    · exact hspan k h
    · refine hD.not_joinedIn_gap hX i j (height b) ?_
      convert h using 1 <;>
        exact congrArg (fun z => D.slab i (z, height b))
          (Subtype.ext (congrArg (fun θ : ℝ => (Circle.exp θ : ℂ)) (by simp; try ring)))
  have hGd : Pairwise fun w w' => Disjoint (range (G w)) (range (G w')) := by
    intro w w' hne
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨u', h⟩
    rcases w with k | ⟨⟨i, j⟩, b⟩ <;> rcases w' with k' | ⟨⟨i', j'⟩, b'⟩
    · exact disjoint_left.1 (hd fun e => hne (congrArg Sum.inl e)) ⟨u, rfl⟩ ⟨u', h⟩
    · exact (hγc k u).2 i' b' _ h.symm
    · exact (hγc k' u').2 i b _ h
    · obtain ⟨rfl, rfl⟩ := hside_eq _ _ _ _ _ _ h
      obtain ⟨rfl, -⟩ := eq_of_gapArc_eq
        (congrArg Prod.fst ((D.isOpenEmbedding_slab i').injective h))
      exact hne rfl
  have hGann : ∀ w, ∃ a, range (G w) ⊆ range (A a) := fun w =>
    exists_subset_of_iUnion hcl hAd (isPreconnected_range (G w).continuous) (range_nonempty _)
      (range_subset_iff.2 fun u => hpar.subset (hGA w u))
  have hGmeet : ∀ w a, (∃ u, G w u ∈ range (A a)) → range (G w) ⊆ range (A a) := by
    rintro w a ⟨u, hu⟩
    obtain ⟨a', ha'⟩ := hGann w
    obtain rfl : a' = a := by
      by_contra hne
      exact disjoint_left.1 (hAd hne) (ha' (mem_range_self u)) hu
    exact ha'
  have hsideW : ∀ i b z, D.side i b z ∈ parabolic P → ∃ w, D.side i b z ∈ range (G w) :=
    fun i b z h => by
      obtain ⟨j, u, rfl⟩ := exists_eq_gapArc (by have := hD.two_le_sides i; omega) h
      exact ⟨Sum.inr (⟨i, j⟩, b), u, rfl⟩
  -- the arcs of one annulus
  have key : ∀ a, ∃ (n : ℕ) (ord : Fin n → W) (R : Fin n → C(I × I, Circle × I)),
      (∀ w, range (G w) ⊆ range (A a) → ∃ r, ord r = w) ∧
      (∃ w, range (G w) ⊆ range (A a) ∧ ∀ k, w ≠ Sum.inl k) ∧
      (∀ r, range (G (ord r)) ⊆ range (A a)) ∧
      (∀ r, IsEmbedding (R r) ∧
        ((∀ u, A a (R r (0, u)) = G (ord r) u) ∨
          ∀ u, A a (R r (0, u)) = G (ord r) (unitInterval.symm u)) ∧
        ((∀ u, A a (R r (1, u)) = G (ord (finRotate n r)) u) ∨
          ∀ u, A a (R r (1, u)) = G (ord (finRotate n r)) (unitInterval.symm u)) ∧
        (∀ p, A a (R r p) ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
        ∀ p w, A a (R r p) ∈ range (G w) → p.1 = 0 ∨ p.1 = 1) ∧
      (⋃ r, range (R r)) = univ ∧
      ∀ r r' p p', R r p = R r' p' →
        (r = r' ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)) := by
    intro a
    obtain ⟨q, hq⟩ := exists_notMem_cut (D := D) (hA a) (hAinj a)
    simp only [cut, mem_ofPred_eq, not_forall, not_not] at hq
    obtain ⟨i, ⟨z, t⟩, -, hzt⟩ := hq
    have hzp : D.slab i (z, t) ∈ parabolic P :=
      hzt ▸ hpar.superset (mem_iUnion.2 ⟨a, mem_range_self q⟩)
    obtain ⟨j, u, rfl⟩ := exists_eq_gapArc (by have := hD.two_le_sides i; omega) hzp
    have hgap : ∀ b, range (G (Sum.inr (⟨i, j⟩, b))) ⊆ range (A a) := fun b => by
      refine hGmeet _ a ⟨u, ?_⟩
      have hline : Continuous fun s : ℝ => D.slab i (D.gapArc i j u, s) :=
        (D.isOpenEmbedding_slab i).continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨a', ha'⟩ := exists_subset_of_iUnion hcl hAd (isPreconnected_range hline)
        (range_nonempty _) (range_subset_iff.2 fun s => hpar.subset (slab_gapArc_mem i j u s).1)
      obtain rfl : a' = a := by
        by_contra hne
        exact disjoint_left.1 (hAd hne) (ha' ⟨t, rfl⟩) ⟨q, hzt.symm⟩
      exact ha' ⟨height b, rfl⟩
    let S := {w : W // range (G w) ⊆ range (A a)}
    let e := (Fintype.equivFin S).symm
    set n := Fintype.card S
    have hn : 2 ≤ n := Fintype.one_lt_card_iff.2
      ⟨⟨_, hgap true⟩, ⟨_, hgap false⟩, fun h => by cases congrArg Subtype.val h⟩
    let β : Fin n → C(I, Circle × I) := fun r =>
      ⟨fun u => (hA a).toHomeomorph.symm ⟨G (e r).1 u, (e r).2 (mem_range_self u)⟩,
        (hA a).toHomeomorph.symm.continuous.comp ((G _).continuous.subtype_mk _)⟩
    have hβ : ∀ r u, A a (β r u) = G (e r).1 u := fun r u =>
      congrArg Subtype.val ((hA a).toHomeomorph.apply_symm_apply
        ⟨G (e r).1 u, (e r).2 (mem_range_self u)⟩)
    have hβ01 : ∀ r u, (β r u).2 = 0 ∨ (β r u).2 = 1 ↔ u = 0 ∨ u = 1 := fun r u => by
      rw [← hAP a, hβ, hGP]
    have hβne : ∀ r, (β r 0).2 ≠ (β r 1).2 := fun r h => by
      have hcirc : Continuous fun ζ : Circle => A a (ζ, (β r 0).2) :=
        (A a).continuous.comp (continuous_id.prodMk continuous_const)
      have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace
        Circle.exp.continuous
      have hsub : range (fun ζ : Circle => A a (ζ, (β r 0).2)) ⊆ P ∩ parabolic P :=
        range_subset_iff.2 fun ζ => ⟨(hAP a _).2 ((hβ01 r 0).2 (Or.inl rfl)),
          hpar.superset (mem_iUnion.2 ⟨a, mem_range_self _⟩)⟩
      have h' := ((isPathConnected_range hcirc).joinedIn _ ⟨(β r 0).1, rfl⟩ _
        ⟨(β r 1).1, rfl⟩).mono hsub
      refine hGs (e r).1 ?_
      rw [← hβ, ← hβ, show β r 1 = ((β r 1).1, (β r 0).2) from Prod.ext rfl h.symm]
      exact h'
    let α : Fin n → C(I, Circle × I) := fun r =>
      if (β r 0).2 = 0 then β r else (β r).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    have hαr : ∀ r, (∀ u, A a (α r u) = G (e r).1 u) ∨
        ∀ u, A a (α r u) = G (e r).1 (unitInterval.symm u) := fun r => by
      simp only [α]
      split_ifs
      exacts [Or.inl (hβ r), Or.inr fun u => hβ r _]
    have hα : ∀ r, Function.Injective (α r) ∧ (α r 0).2 = 0 ∧ (α r 1).2 = 1 ∧
        ∀ u, (α r u).2 = 0 ∨ (α r u).2 = 1 → u = 0 ∨ u = 1 := fun r => by
      have hi : Function.Injective (β r) := fun u v h =>
        hGi (e r).1 (by rw [← hβ, ← hβ, h])
      have h0 := (hβ01 r 0).2 (Or.inl rfl)
      have h1 := (hβ01 r 1).2 (Or.inr rfl)
      simp only [α]
      split_ifs with h
      · refine ⟨hi, h, h1.resolve_left fun e => hβne r (h.trans e.symm), fun u hu => ?_⟩
        exact (hβ01 r u).1 hu
      · refine ⟨hi.comp unitInterval.symm_bijective.injective, ?_, ?_, fun u hu => ?_⟩
        · show (β r (unitInterval.symm 0)).2 = 0
          rw [unitInterval.symm_zero]
          exact h1.resolve_right fun e => hβne r ((h0.resolve_left h).trans e.symm)
        · show (β r (unitInterval.symm 1)).2 = 1
          rw [unitInterval.symm_one]
          exact h0.resolve_left h
        · rcases (hβ01 r _).1 hu with h' | h'
          · exact Or.inr (unitInterval.symm_bijective.injective
              (h'.trans unitInterval.symm_one.symm))
          · exact Or.inl (unitInterval.symm_bijective.injective
              (h'.trans unitInterval.symm_zero.symm))
    have hrange : ∀ r x, A a x ∈ range (G (e r).1) ↔ x ∈ range (α r) := fun r x => by
      constructor
      · rintro ⟨u, hu⟩
        rcases hαr r with h | h
        · exact ⟨u, (hA a).injective ((h u).trans hu)⟩
        · exact ⟨unitInterval.symm u, (hA a).injective
            ((h _).trans (by rw [unitInterval.symm_symm]; exact hu))⟩
      · rintro ⟨u, rfl⟩
        rcases hαr r with h | h
        exacts [⟨u, (h u).symm⟩, ⟨_, (h u).symm⟩]
    obtain ⟨ord, R, hR, hcov, hmeet⟩ := Surface.exists_rectangles_of_spanning_arcs hn α
      (fun r => (hα r).1)
      (fun r u => ⟨fun h => ((hα r).2.2.2 u (Or.inl h)).resolve_right fun hu => by
          subst hu; rw [(hα r).2.2.1] at h; exact one_ne_zero h,
        fun h => h ▸ (hα r).2.1⟩)
      (fun r u => ⟨fun h => ((hα r).2.2.2 u (Or.inr h)).resolve_left fun hu => by
          subst hu; rw [(hα r).2.1] at h; exact zero_ne_one h,
        fun h => h ▸ (hα r).2.2.1⟩)
      (fun r r' hne => disjoint_left.2 fun x hx hx' => disjoint_left.1
        (hGd fun h => hne (e.injective (Subtype.ext h))) ((hrange r x).2 hx) ((hrange r' x).2 hx'))
    refine ⟨n, fun r => (e (ord r)).1, R, fun w hw => ⟨ord.symm (e.symm ⟨w, hw⟩), by simp⟩,
      ⟨_, hgap true, fun k => by simp⟩, fun r => (e (ord r)).2,
      fun r => ⟨(hR r).1, ?_, ?_, fun p => ?_, fun p w hw => ?_⟩, hcov, hmeet⟩
    · exact (hαr (ord r)).imp (fun h u => by rw [((hR r).2.1 u).1, h])
        fun h u => by rw [((hR r).2.1 u).1, h]
    · exact (hαr (ord (finRotate n r))).imp (fun h u => by rw [((hR r).2.1 u).2, h])
        fun h u => by rw [((hR r).2.1 u).2, h]
    · rw [hAP, (hR r).2.2.1, (hR r).2.2.2.1]
    · have hw' : range (G w) ⊆ range (A a) := by
        obtain ⟨u, hu⟩ := hw
        exact hGmeet w a ⟨u, hu ▸ mem_range_self _⟩
      refine (hR r).2.2.2.2 p (e.symm ⟨w, hw'⟩) ((hrange _ _).1 ?_)
      rwa [e.apply_symm_apply]
  choose n ord R hordsurj hgapmem hord hR hcov hmeet using key
  let inner : Set (I × I) := {p | p.1 ≠ 0 ∧ p.1 ≠ 1}
  have hinner : closure inner = univ := by
    have e : inner = Ioo (0 : I) 1 ×ˢ (univ : Set I) := by
      ext p
      simp [inner, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
    rw [e, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact eq_univ_of_forall fun p => ⟨⟨bot_le, le_top⟩, mem_univ _⟩
  have hinnerc : IsPreconnected inner := by
    rw [show inner = Ioo (0 : I) 1 ×ˢ (univ : Set I) by
      ext p; simp [inner, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]]
    exact isPreconnected_Ioo.prod isPreconnected_univ
  have hARpar : ∀ a r p, A a (R a r p) ∈ parabolic P := fun a r p =>
    hpar.superset (mem_iUnion.2 ⟨a, mem_range_self _⟩)
  -- an interior point in the balls puts a rectangle into them
  have hkept : ∀ a r, (∃ p ∈ inner, A a (R a r p) ∈ D.cut) →
      ∀ p, A a (R a r p) ∈ D.cut := by
    rintro a r ⟨p₀, hp₀, hc₀⟩ p
    have hc : IsClosed {p | A a (R a r p) ∈ D.cut} :=
      isClosed_cut.preimage ((A a).continuous.comp (R a r).continuous)
    let V : Set (I × I) := {p | D.cut ∈ 𝓝 (A a (R a r p))}
    have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun p hp => by
      filter_upwards [((A a).continuous.comp (R a r).continuous).continuousAt.preimage_mem_nhds
        (eventually_mem_nhds_iff.2 hp)] with q hq
      exact hq
    have hVeq : ∀ p ∈ inner, A a (R a r p) ∈ D.cut → p ∈ V := fun p hp hpc => by
      refine cut_mem_nhds_of_forall_ne_side hpc fun i b z e => ?_
      obtain ⟨w, hw⟩ := hsideW i b z (e ▸ hARpar a r p)
      rcases (hR a r).2.2.2.2 p w (e ▸ hw) with h | h
      exacts [hp.1 h, hp.2 h]
    have hin : inner ⊆ {p | A a (R a r p) ∈ D.cut} := by
      intro q hq
      by_contra hqc
      obtain ⟨x, hx, hxV, hxc⟩ := hinnerc V {p | A a (R a r p) ∈ D.cut}ᶜ hV hc.isOpen_compl
        (fun x hx => by
          by_cases h : A a (R a r x) ∈ D.cut
          exacts [Or.inl (hVeq x hx h), Or.inr h])
        ⟨p₀, hp₀, hVeq p₀ hp₀ hc₀⟩ ⟨q, hq, hqc⟩
      exact hxc (mem_of_mem_nhds hxV :)
    exact hc.closure_subset_iff.2 hin (hinner.symm.subset (mem_univ p))
  have hkept' : ∀ a r p, D.cut ∈ 𝓝 (A a (R a r p)) → ∀ q, A a (R a r q) ∈ D.cut := by
    intro a r p hp
    obtain ⟨q, hq, hqi⟩ := mem_closure_iff_nhds.1 (hinner.symm.subset (mem_univ p)) _
      (((A a).continuous.comp (R a r).continuous).continuousAt.preimage_mem_nhds hp)
    exact hkept a r ⟨q, hqi, hq⟩
  let T := {x : Σ a, Fin (n a) // ∀ p, A x.1 (R x.1 x.2 p) ∈ D.cut}
  let E := (Fintype.equivFin T).symm
  let R' : Fin (Fintype.card T) → C(I × I, X) := fun r => (A (E r).1.1).comp (R _ (E r).1.2)
  refine ⟨_, R', fun r => ?_, Subset.antisymm ?_ ?_, fun r r' p p' h => ?_⟩
  · obtain ⟨⟨a, s⟩, hs⟩ : ∃ x : T, E r = x := ⟨_, rfl⟩
    obtain ⟨hemb, hL, hR1, hP, hmeetG⟩ := hR (E r).1.1 (E r).1.2
    refine ⟨(hA _).comp hemb, range_subset_iff.2 fun p => ⟨hARpar _ _ p, (E r).2 p⟩, hP,
      fun p hp => ?_, ?_, ?_⟩
    · rcases hp with ⟨i, b, z, e⟩ | ⟨k, hk⟩
      · obtain ⟨w, hw⟩ := hsideW i b z (e ▸ hARpar _ _ p)
        exact hmeetG p w (e ▸ hw)
      · exact hmeetG p (Sum.inl k) hk
    · -- the faces differ
      set a := (E r).1.1
      set s₀ := (E r).1.2
      have hbot : ∀ (s : Fin (n a)) (v : I), v = 0 ∨ v = 1 → (∀ p, A a (R a s p) ∈ D.cut) →
          D.face (A a (R a s (0, v))) = D.face (A a (R a s (1, v))) := by
        intro s v hv hc
        have hcont : Continuous fun x : I => A a (R a s (x, v)) :=
          (A a).continuous.comp ((R a s).continuous.comp
            (continuous_id.prodMk continuous_const))
        exact connectedComponentIn_eq ((isPreconnected_range hcont).subset_connectedComponentIn
          ⟨0, rfl⟩ (range_subset_iff.2 fun x =>
            (⟨((hR a s).2.2.2.1 (x, v)).2 hv, hc _⟩ : _ ∈ P ∩ D.cut)) ⟨1, rfl⟩)
      intro heq
      -- equal faces pass on to every later arc, and no arc is then a gap
      have hall : ∀ l : ℕ, ∃ s, s = (finRotate (n a))^[l] s₀ ∧
          (∀ p, A a (R a s p) ∈ D.cut) ∧
          D.face (A a (R a s (0, 0))) = D.face (A a (R a s (0, 1))) ∧
          ∃ k, ord a (finRotate (n a) s) = Sum.inl k := by
        have step : ∀ s, (∀ p, A a (R a s p) ∈ D.cut) →
            D.face (A a (R a s (0, 0))) = D.face (A a (R a s (0, 1))) →
            (∃ k, ord a (finRotate (n a) s) = Sum.inl k) ∧
              (∀ p, A a (R a (finRotate (n a) s) p) ∈ D.cut) ∧
              D.face (A a (R a (finRotate (n a) s) (0, 0))) =
                D.face (A a (R a (finRotate (n a) s) (0, 1))) := by
          intro s hc he
          have he1 : D.face (A a (R a s (1, 0))) = D.face (A a (R a s (1, 1))) := by
            rw [← hbot s 0 (Or.inl rfl) hc, ← hbot s 1 (Or.inr rfl) hc, he]
          have hG' : D.face (G (ord a (finRotate (n a) s)) 0) =
              D.face (G (ord a (finRotate (n a) s)) 1) := by
            rcases (hR a s).2.2.1 with h | h
            · rw [← h, ← h, he1]
            · rw [h, h, unitInterval.symm_zero, unitInterval.symm_one] at he1
              exact he1.symm
          obtain ⟨k, hk⟩ : ∃ k, ord a (finRotate (n a) s) = Sum.inl k := by
            match hw : ord a (finRotate (n a) s) with
            | Sum.inl k => exact ⟨k, rfl⟩
            | Sum.inr (⟨i, j⟩, b) =>
              rw [hw] at hG'
              exact absurd hG' (hD.face_gapArc_ne i b j)
          refine ⟨⟨k, hk⟩, ?_, ?_⟩
          · rcases (hR a (finRotate (n a) s)).2.1 with h | h
            · refine hkept' _ _ (0, 0) ?_
              rw [h, hk]
              exact cut_mem_nhds_of_forall_ne_side (hγc k 0).1 (hγc k 0).2
            · refine hkept' _ _ (0, 0) ?_
              rw [h, hk]
              exact cut_mem_nhds_of_forall_ne_side (hγc k _).1 (hγc k _).2
          · rcases (hR a (finRotate (n a) s)).2.1 with h | h
            · rw [h, h, hG']
            · rw [h, h, unitInterval.symm_zero, unitInterval.symm_one, hG']
        intro l
        induction l with
        | zero => exact ⟨_, rfl, (E r).2, heq, (step _ (E r).2 heq).1⟩
        | succ l ih =>
          obtain ⟨s, rfl, hc, he, -⟩ := ih
          obtain ⟨-, hc', he'⟩ := step _ hc he
          exact ⟨_, (Function.iterate_succ_apply' _ _ _).symm, hc', he', (step _ hc' he').1⟩
      obtain ⟨w, hw, hwγ⟩ := hgapmem a
      obtain ⟨t, rfl⟩ := hordsurj a w hw
      have hs₀ : (s₀ : ℕ) < n a := s₀.2
      have hiter : ∀ l, (((finRotate (n a))^[l] s₀ : Fin (n a)) : ℕ) = (s₀ + l) % n a := by
        intro l
        have : NeZero (n a) := ⟨s₀.pos.ne'⟩
        induction l with
        | zero => simp [Nat.mod_eq_of_lt hs₀]
        | succ l ih =>
          rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one',
            Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
      obtain ⟨s, hs, -, -, k, hk⟩ := hall (n a + t - s₀ + (n a - 1))
      have : finRotate (n a) s = t := by
        have : NeZero (n a) := ⟨s₀.pos.ne'⟩
        refine Fin.ext ?_
        rw [hs, ← Function.iterate_succ_apply' (finRotate (n a)), hiter,
          show (s₀ : ℕ) + (n a + t - s₀ + (n a - 1)).succ = (t : ℕ) + n a * 2 by
            omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
      exact hwγ k (this ▸ hk)
    · intro x hx
      have arc : ∀ w (F : I → X), (∀ u, F u = G w u) ∨ (∀ u, F u = G w (unitInterval.symm u)) →
          ∃ L : C(I, X), ((∃ k, L = γ k) ∨ ∃ i b, ∃ j : Fin (D.sides i), ∀ u : I,
              L u = D.side i b (rimPoint (π * (2 * j + 1 + u) / D.sides i))) ∧
            ((∀ u, F u = L u) ∨ ∀ u, F u = L (unitInterval.symm u)) := by
        intro w F hF
        refine ⟨G w, ?_, hF⟩
        rcases w with k | ⟨⟨i, j⟩, b⟩
        exacts [Or.inl ⟨k, rfl⟩, Or.inr ⟨i, b, j, fun u => rfl⟩]
      rcases hx with rfl | rfl
      · exact arc _ _ hL
      · exact arc _ _ hR1
  · exact iUnion_subset fun r => range_subset_iff.2 fun p => ⟨hARpar _ _ p, (E r).2 p⟩
  · have hclosed : IsClosed (⋃ r, range (R' r)) := isClosed_iUnion_of_finite fun r =>
      (isCompact_range (R' r).continuous).isClosed
    have hoff : ∀ x ∈ parabolic P, D.cut ∈ 𝓝 x → x ∈ ⋃ r, range (R' r) := by
      intro x hx hxc
      obtain ⟨a, q, rfl⟩ := mem_iUnion.1 (hpar.subset hx)
      obtain ⟨s, p, rfl⟩ := mem_iUnion.1 ((hcov a).symm.subset (mem_univ q))
      exact mem_iUnion.2 ⟨E.symm ⟨⟨a, s⟩, hkept' a s p hxc⟩, p, DFunLike.congr_fun
        (congrArg (fun y : T => (A y.1.1).comp (R _ y.1.2)) (E.apply_symm_apply _)) p⟩
    rintro x ⟨hx, hxc⟩
    by_cases hs : ∀ i b z, x ≠ D.side i b z
    · exact hoff x hx (cut_mem_nhds_of_forall_ne_side hxc hs)
    push Not at hs
    obtain ⟨i, b, z, rfl⟩ := hs
    obtain ⟨j, u, rfl⟩ := exists_eq_gapArc (by have := hD.two_le_sides i; omega) hx
    let f : ℝ → X := fun s => D.slab i (D.gapArc i j u, height b * s)
    have hf : Continuous f := (D.isOpenEmbedding_slab i).continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
    rw [show D.side i b (D.gapArc i j u) = f 1 by simp [f, side]]
    refine hclosed.closure_subset_iff.2 subset_rfl
      (map_mem_closure hf (show (1 : ℝ) ∈ closure (Ioi 1) by rw [closure_Ioi]; exact self_mem_Ici)
        fun s hs => ?_)
    have habs : height b * s ∉ Icc (-1 : ℝ) 1 := by
      have h1 : (1 : ℝ) < s := hs
      cases b <;> simp [height] <;> intro <;> linarith
    refine hoff _ (slab_gapArc_mem i j u _).1 (cut_mem_nhds_of_forall_ne_side
      ((slab_mem_cut_iff i _).2 fun h => habs (Ioo_subset_Icc_self h)) fun i' b' z' e => ?_)
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, e⟩
    have e2 : height b * s = height b' :=
      congrArg Prod.snd ((D.isOpenEmbedding_slab i').injective e)
    exact habs (e2 ▸ by cases b' <;> simp [height])
  · have ha : (E r).1.1 = (E r').1.1 := by
      by_contra hne
      exact disjoint_left.1 (hAd hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
    obtain ⟨⟨⟨a, s⟩, hs⟩, he⟩ : ∃ x, E r = x := ⟨_, rfl⟩
    obtain ⟨⟨⟨a', s'⟩, hs'⟩, he'⟩ : ∃ x, E r' = x := ⟨_, rfl⟩
    rw [he, he'] at ha
    cases ha
    change (A (E r).1.1).comp (R _ (E r).1.2) p = (A (E r').1.1).comp (R _ (E r').1.2) p' at h
    rw [he, he'] at h
    refine (hmeet a s s' p p' ((hA a).injective h)).imp_left fun ⟨h1, h2⟩ => ⟨?_, h2⟩
    subst h1
    exact E.injective (he.trans he'.symm)

end SkeinStructure.Guts.DiscSystem

end
