/-
The square loop on the rim of the standard square.
-/
import Canon.BordismPresentation.StringNet.Decomposition
import Canon.BordismPresentation.StringNet.Witnesses.Plane
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath

/-!
# The loop on the rim of the square

The rim of the unit square as a coloured circle of the plane without the centre of the square,
run counterclockwise, with its vertex at the corner `0`.
-/

universe v u

namespace BordismPresentation.StringNet.RimLoop

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Between its ends the rim is injective and misses the corner `0`. -/
theorem rim_spec {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    rim a ≠ 0 ∧ ∀ b ∈ Ioo (0 : ℝ) 1, rim a = rim b → a = b := by
  obtain ⟨a0, a1⟩ := ha
  refine ⟨fun h => ?_, fun b ⟨b0, b1⟩ h => ?_⟩
  · have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [rim] at hr hi
    split_ifs at hr hi <;> simp at hr hi <;> linarith
  · have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [rim] at hr hi
    split_ifs at hr hi <;> simp at hr hi <;> linarith

/-- The linear part of the star disc at the corner: it takes the two lower legs to the two axes. -/
noncomputable def starLinear : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨-(3 * z.re + z.im) / 8, (3 * z.re - z.im) / 8⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' c z := by apply Complex.ext <;> simp <;> ring

/-- The star disc at the corner. -/
noncomputable def starDisc : ℂ →ᵃ[ℝ] ℂ :=
  starLinear.toAffineMap + AffineMap.const ℝ ℂ (-starLinear centre)

/-- The coordinates of the star disc. -/
theorem starDisc_apply (z : ℂ) :
    starDisc z = ⟨(2 - 3 * z.re - z.im) / 8, (3 * z.re - z.im - 1) / 8⟩ := by
  apply Complex.ext <;> simp [starDisc, starLinear, centre] <;> ring

/-- The star disc keeps the orientation. -/
theorem det_starDisc : 0 < LinearMap.det starDisc.linear := by
  have h : starDisc.linear = starLinear := by simp [starDisc]
  rw [h, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, starLinear]
  norm_num

/-- The star disc is a disc of every part that contains the plane without the centre. -/
theorem isEmbeddedDisc_starDisc {U : Set ℂ} (hU : {centre}ᶜ ⊆ U) :
    IsEmbeddedDisc planeOrientation U starDisc := by
  refine isEmbeddedDisc_affine starDisc det_starDisc fun z hz => hU fun h => ?_
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hz
  rw [starDisc_apply] at h
  have hr := congrArg Complex.re (mem_singleton_iff.1 h)
  simp only [centre] at hr
  linarith

/-- The points at which the two half-edges leave the star disc. -/
noncomputable def starLegs : List ℂ := [⟨1 / 3, 0⟩, ⟨2 / 3, 0⟩]

/-- The data of the loop with colour `X`. -/
noncomputable def data (X : C) : GraphData C ℂ where
  numVertices := 1
  numEdges := 1
  vertex _ := 0
  edge _ := rim
  source _ := 0
  target _ := 0
  colour _ := X
  halfEdges _ := [(0, true), (0, false)]
  vertexColour _ := turnOn (X, true)

/-- In the star disc the loop is a star. -/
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
  · change (0 : ℂ) = starDisc _
    rw [starDisc_apply]
    apply Complex.ext <;> norm_num
  · intro i a z hi hz
    simp only [data] at hi
    simp only [starLegs] at hz
    match i with
    | 0 =>
      obtain rfl : ((0 : Fin 1), true) = a := Option.some.inj hi
      obtain rfl : (⟨1 / 3, 0⟩ : ℂ) = z := Option.some.inj hz
      refine ⟨fun t => t / 32, by norm_num, fun x _ y _ h => by linarith, by fun_prop,
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
      simp only [GraphData.germ, data, cond_true, starDisc_apply]
      rw [rim, if_pos (by linarith [ht.2])]
      apply Complex.ext <;> simp <;> ring
    | 1 =>
      obtain rfl : ((0 : Fin 1), false) = a := Option.some.inj hi
      obtain rfl : (⟨2 / 3, 0⟩ : ℂ) = z := Option.some.inj hz
      refine ⟨fun t => t / 32, by norm_num, fun x _ y _ h => by linarith, by fun_prop,
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
      simp only [GraphData.germ, data, cond_false, starDisc_apply]
      rw [rim, if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2])]
      apply Complex.ext <;> simp <;> ring
    | n + 2 => simp at hz
  · rintro e t ⟨t0, t1⟩ ⟨z, ⟨⟨x0, x1⟩, y0, y1⟩, hz⟩
    rw [starDisc_apply] at hz
    change _ = rim t at hz
    change ∃ w ∈ starLegs, rim t ∈ _
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [rim] at hr hi ⊢
    split_ifs at hr hi ⊢ with h h' h'' <;> simp at hr hi
    · refine ⟨⟨1 / 3, 0⟩, by simp [starLegs], ?_⟩
      refine ⟨_, ⟨1 - 32 * t, 32 * t, by linarith, by linarith, by ring, rfl⟩, ?_⟩
      apply Complex.ext <;> simp [starDisc_apply] <;> ring
    all_goals first
      | (exfalso; linarith)
      | (refine ⟨⟨2 / 3, 0⟩, by simp [starLegs], ?_⟩
         refine ⟨_, ⟨1 - 32 * (1 - t), 32 * (1 - t), by linarith, by linarith, by ring, rfl⟩, ?_⟩
         apply Complex.ext <;> simp [starDisc_apply] <;> ring)

/-- The loop with colour `X` as a coloured graph in a part that contains the plane without the
centre. -/
noncomputable def graph (X : C) {U : Set ℂ} (hU : {centre}ᶜ ⊆ U) :
    ColouredGraph C planeOrientation U where
  toGraphData := data X
  vertex_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  vertex_mem _ := by
    change (0 : ℂ) ∈ U
    refine hU fun h => ?_
    have := congrArg Complex.re (mem_singleton_iff.1 h)
    norm_num [centre] at this
  isPLPath _ := isPLPath_rim
  edge_zero _ := rim_zero
  edge_one _ := rim_one
  edge_injOn _ a ha b hb h := (rim_spec ha).2 b hb h
  edge_mem _ t ht := ⟨hU (rim_ne_centre t), fun ⟨_, h⟩ => (rim_spec ht).1 h.symm⟩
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

end BordismPresentation.StringNet.RimLoop
