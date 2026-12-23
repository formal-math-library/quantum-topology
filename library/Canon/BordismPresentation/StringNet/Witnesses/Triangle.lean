/-
A coloured triangle in the plane.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.BordismPresentation.StringNet.Witnesses.Plane

/-!
# A coloured circle in the plane

The circle with one vertex and the colour `X`: the triangle with corners `(1/2, 1/4)`,
`(3/4, 3/4)`, `(1/4, 3/4)`, run counterclockwise from the first corner, whose vertex carries the
coevaluation of `X`.
-/

universe v u

namespace BordismPresentation.StringNet.Triangle

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The first corner, the vertex. -/
noncomputable def cornerA : ℂ := ⟨1 / 2, 1 / 4⟩

/-- The side from the first corner to the second, with parameters in `[0, 1/3]`. -/
noncomputable def sideAB (t : ℝ) : ℂ := ⟨1 / 2 + 3 / 4 * t, 1 / 4 + 3 / 2 * t⟩

/-- The side from the second corner to the third, with parameters in `[1/3, 2/3]`. -/
noncomputable def sideBC (t : ℝ) : ℂ := ⟨5 / 4 - 3 / 2 * t, 3 / 4⟩

/-- The side from the third corner back, with parameters in `[2/3, 1]`. -/
noncomputable def sideCA (t : ℝ) : ℂ := ⟨-(1 / 4) + 3 / 4 * t, 7 / 4 - 3 / 2 * t⟩

/-- The triangle, parametrised by `[0, 1]`. -/
noncomputable def loop (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then sideAB t else if t ≤ 2 / 3 then sideBC t else sideCA t

/-- The loop is continuous. -/
theorem continuous_loop : Continuous loop := by
  have hmk : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      Continuous fun t => (⟨f t, g t⟩ : ℂ) := fun f g hf hg => by
    have : (fun t => (⟨f t, g t⟩ : ℂ)) = fun t => (f t : ℂ) + (g t : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp
    rw [this]
    fun_prop
  have h1 : Continuous sideAB := hmk _ _ (by fun_prop) (by fun_prop)
  have h2 : Continuous sideBC := hmk _ _ (by fun_prop) (by fun_prop)
  have h3 : Continuous sideCA := hmk _ _ (by fun_prop) (by fun_prop)
  refine Continuous.if_le h1 (Continuous.if_le h2 h3 continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro t (ht : t = _)
    subst ht
    apply Complex.ext <;> norm_num [sideBC, sideCA]
  · intro t (ht : t = _)
    subst ht
    rw [if_pos (by norm_num)]
    apply Complex.ext <;> norm_num [sideAB, sideBC]

/-- The affine map `t ↦ p + t • v`. -/
noncomputable def lineMap (p v : ℂ) : ℝ →ᵃ[ℝ] ℂ :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap + AffineMap.const ℝ ℝ p

/-- The loop is a piecewise-linear path. -/
theorem isPLPath_loop : IsPLPath loop := by
  classical
  refine PL.isPLMap_model_iff.2 ⟨continuous_loop.comp continuous_subtype_val, fun p => ?_⟩
  refine ⟨univ, Filter.univ_mem, {lineMap (sideAB 0) ⟨3 / 4, 3 / 2⟩,
    lineMap (sideBC 0) ⟨-(3 / 2), 0⟩, lineMap (sideCA 0) ⟨3 / 4, -(3 / 2)⟩}, fun y _ => ?_⟩
  have hy : ((Icc (0 : ℝ) 1).domRestrict loop) y = loop y.1 := rfl
  simp only [modelWithCornersSelf_coe, id, hy, loop]
  split_ifs
  · exact ⟨lineMap (sideAB 0) ⟨3 / 4, 3 / 2⟩, by simp, by apply Complex.ext <;> simp [lineMap, sideAB] <;> ring⟩
  · exact ⟨lineMap (sideBC 0) ⟨-(3 / 2), 0⟩, by simp, by apply Complex.ext <;> simp [lineMap, sideBC] <;> ring⟩
  · exact ⟨lineMap (sideCA 0) ⟨3 / 4, -(3 / 2)⟩, by simp, by apply Complex.ext <;> simp [lineMap, sideCA] <;> ring⟩

/-- The loop at parameter `0` is the vertex. -/
theorem loop_zero : loop 0 = cornerA := by
  rw [loop, if_pos (by norm_num)]
  apply Complex.ext <;> norm_num [sideAB, cornerA]

/-- The loop at parameter `1` is the vertex. -/
theorem loop_one : loop 1 = cornerA := by
  rw [loop, if_neg (by norm_num), if_neg (by norm_num)]
  apply Complex.ext <;> norm_num [sideCA, cornerA]

/-- The loop lies in the square between `1/4` and `3/4`. -/
theorem loop_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (loop t).re ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ (loop t).im ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h0, h1⟩ := ht
  rw [loop]
  split_ifs with h h' <;>
    simp only [sideAB, sideBC, sideCA, mem_Icc] <;> (repeat' constructor) <;> linarith

/-- The loop is injective between its ends. -/
theorem injOn_loop : InjOn loop (Ioo 0 1) := by
  intro a ha b hb h
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [loop] at hr hi
  split_ifs at hr hi <;> simp only [sideAB, sideBC, sideCA] at hr hi <;> linarith

/-- The loop meets the vertex at its ends alone. -/
theorem loop_ne {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : loop t ≠ cornerA := by
  obtain ⟨t0, t1⟩ := ht
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [loop, cornerA] at hr hi
  split_ifs at hr hi <;> simp only [sideAB, sideBC, sideCA] at hr hi <;> linarith

/-- The linear part of the star disc at the vertex. -/
noncomputable def starLinear : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨-(z.re / 4), -(z.im / 6)⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' c z := by apply Complex.ext <;> simp <;> ring

/-- The star disc at the vertex: the square turned upside down, shrunk and moved there. -/
noncomputable def starDisc : ℂ →ᵃ[ℝ] ℂ :=
  starLinear.toAffineMap + AffineMap.const ℝ ℂ (cornerA - starLinear ⟨1 / 2, 1 / 2⟩)

/-- The coordinates of the star disc. -/
theorem starDisc_apply (z : ℂ) :
    starDisc z = ⟨5 / 8 - z.re / 4, 1 / 3 - z.im / 6⟩ := by
  apply Complex.ext <;> simp [starDisc, starLinear, cornerA] <;> ring

/-- The star disc keeps the orientation. -/
theorem det_starDisc : 0 < LinearMap.det starDisc.linear := by
  have h : starDisc.linear = starLinear := by simp [starDisc]
  rw [h, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, starLinear]

/-- The star disc is a disc of every part that contains the square. -/
theorem isEmbeddedDisc_starDisc {U : Set ℂ} (hU : unitSquare ⊆ U) :
    IsEmbeddedDisc planeOrientation U starDisc := by
  refine isEmbeddedDisc_affine starDisc det_starDisc fun z hz => hU ?_
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hz
  rw [starDisc_apply]
  exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩

/-- The points at which the two half-edges at the vertex leave the star disc. -/
noncomputable def starLegs : List ℂ := [⟨1 / 3, 0⟩, ⟨2 / 3, 0⟩]

variable [PivotalCategoryB C]

/-- The data of the triangle with colour `X`. -/
noncomputable def data (X : C) : GraphData C ℂ where
  numVertices := 1
  numEdges := 1
  vertex _ := cornerA
  edge _ := loop
  source _ := 0
  target _ := 0
  colour _ := X
  halfEdges _ := [(0, true), (0, false)]
  vertexColour _ := turnOn (X, true)

/-- In the star disc the triangle is a star. -/
theorem isStar_data (X : C) :
    (data X).IsStar starDisc unitSquare (0 : Fin 1) ⟨1 / 2, 1 / 2⟩ starLegs := by
  refine ⟨?_, ?_, rfl, ?_, ?_, fun w _ => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
  · rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · intro z hz
    rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
    left
    simp only [starLegs, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;>
      exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩
  · simp only [data, starDisc_apply, cornerA]
    apply Complex.ext <;> norm_num
  · intro i a z hi hz
    simp only [data] at hi
    simp only [starLegs] at hz
    match i with
    | 0 =>
      obtain rfl : ((0 : Fin 1), true) = a := Option.some.inj hi
      obtain rfl : (⟨1 / 3, 0⟩ : ℂ) = z := Option.some.inj hz
      refine ⟨fun t => t / 18, by norm_num, ?_, by fun_prop, ?_, fun t ht => ?_⟩
      · exact fun x _ y _ h => by linarith
      · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [GraphData.germ, data, cond_true, starDisc_apply]
        rw [loop, if_pos (by linarith [ht.2])]
        apply Complex.ext <;> simp [sideAB] <;> ring
    | 1 =>
      obtain rfl : ((0 : Fin 1), false) = a := Option.some.inj hi
      obtain rfl : (⟨2 / 3, 0⟩ : ℂ) = z := Option.some.inj hz
      refine ⟨fun t => t / 18, by norm_num, ?_, by fun_prop, ?_, fun t ht => ?_⟩
      · exact fun x _ y _ h => by linarith
      · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [GraphData.germ, data, cond_false, starDisc_apply]
        rw [loop, if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2])]
        apply Complex.ext <;> simp [sideCA] <;> ring
    | n + 2 => simp at hz
  · rintro e t ⟨t0, t1⟩ ⟨z, ⟨⟨x0, x1⟩, y0, y1⟩, hz⟩
    rw [starDisc_apply] at hz
    change _ = loop t at hz
    change ∃ w ∈ starLegs, loop t ∈ _
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [loop] at hr hi ⊢
    split_ifs at hr hi ⊢ with h h'
    · simp only [sideAB] at hr hi
      refine ⟨⟨1 / 3, 0⟩, by simp [starLegs], ?_⟩
      have ht : 18 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨_, ⟨1 - 18 * t, 18 * t, by linarith [ht.2], ht.1, by ring, rfl⟩, ?_⟩
      apply Complex.ext <;> simp [starDisc_apply, sideAB] <;> ring
    · simp only [sideBC] at hr hi
      exfalso
      linarith
    · simp only [sideCA] at hr hi
      refine ⟨⟨2 / 3, 0⟩, by simp [starLegs], ?_⟩
      have ht : 18 * (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨_, ⟨1 - 18 * (1 - t), 18 * (1 - t), by linarith [ht.2], ht.1, by ring, rfl⟩, ?_⟩
      apply Complex.ext <;> simp [starDisc_apply, sideCA] <;> ring

/-- The triangle with colour `X` as a coloured graph in a part that contains the square. -/
noncomputable def graph (X : C) {U : Set ℂ} (hU : unitSquare ⊆ U) :
    ColouredGraph C planeOrientation U where
  toGraphData := data X
  vertex_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  vertex_mem _ := by
    change cornerA ∈ U
    exact hU ⟨⟨by norm_num [cornerA], by norm_num [cornerA]⟩,
      by norm_num [cornerA], by norm_num [cornerA]⟩
  isPLPath _ := isPLPath_loop
  edge_zero _ := loop_zero
  edge_one _ := loop_one
  edge_injOn _ := injOn_loop
  edge_mem _ t ht := by
    refine ⟨hU ?_, ?_⟩
    · obtain ⟨⟨x0, x1⟩, y0, y1⟩ := loop_mem (Ioo_subset_Icc_self ht)
      exact ⟨⟨show 0 ≤ (loop t).re by linarith, show (loop t).re ≤ 1 by linarith⟩,
        ⟨show 0 ≤ (loop t).im by linarith, show (loop t).im ≤ 1 by linarith⟩⟩
    · rintro ⟨_, h⟩
      exact loop_ne ht h.symm
  edge_disjoint e e' h := absurd (Subsingleton.elim (α := Fin 1) e e') h
  nodup_halfEdges _ := by simp [data]
  mem_halfEdges v a := by
    obtain ⟨e, b⟩ := a
    have he : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hv : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst he hv
    cases b <;> exact ⟨fun _ => rfl, fun _ => by first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  star v := by
    have hv : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hv
    refine ⟨starDisc, isEmbeddedDisc_starDisc hU, ?_⟩
    have hl : (List.range ((data X).halfEdges (0 : Fin 1)).length).map (fun i =>
        (⟨(i + 1 : ℝ) / (((data X).halfEdges (0 : Fin 1)).length + 1), 0⟩ : ℂ)) = starLegs := by
      simp only [data, List.length_cons, List.length_nil, starLegs]
      norm_num [List.range_succ]
    rw [hl]
    exact isStar_data X

end BordismPresentation.StringNet.Triangle
