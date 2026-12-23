import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Faces of simplices

The inclusions of the faces of a simplex, and maps back from the simplex to its faces.
-/

noncomputable section

namespace ComplementaryLemmas.SimplexFace

/-- A map of vertices that fixes all vertices with non-zero weight does not move the point. -/
theorem map_eq_self {X : Type} [Fintype X] {g : X → X} {z : stdSimplex ℝ X}
    (h : ∀ x, z x ≠ 0 → g x = x) : stdSimplex.map g z = z := by
  classical
  refine stdSimplex.ext (funext fun x => ?_)
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Finset.sum_eq_single x]
  · refine ite_eq_left_iff.2 fun hx => ?_
    by_contra hz
    exact hx (h x fun h0 => hz h0.symm)
  · intro y _ hy
    refine ite_eq_right_iff.2 fun hg => ?_
    by_contra hz
    exact hy ((h y hz).symm.trans hg)
  · exact fun hx => (hx (Finset.mem_univ x)).elim

variable {m : ℕ}

/-- The inclusion of the face of `Δᵐ⁺¹` opposite to the vertex `i`. -/
def face (i : Fin (m + 2)) : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

/-- A point of the face opposite to the vertex `i` has weight `0` at that vertex. -/
theorem face_apply_self (i : Fin (m + 2)) (y : stdSimplex ℝ (Fin (m + 1))) : face i y i = 0 := by
  refine (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans (Finset.sum_eq_zero fun j hj => ?_)
  exact (Fin.succAbove_ne i j (Finset.mem_filter.1 hj).2).elim

/-- A map of vertices gives the weight of a vertex with one preimage to its image. -/
theorem map_apply_of_unique {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y} {x : X}
    (h : ∀ x', g x' = g x → x' = x) (z : stdSimplex ℝ X) : stdSimplex.map g z (g x) = z x := by
  classical
  refine (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans
    (Finset.sum_eq_single x (fun x' hx' hne => ?_) fun hx => ?_)
  · exact (hne (h x' (Finset.mem_filter.1 hx').2)).elim
  · exact (hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩)).elim

/-- The weights of a point of a face at the vertices of the face. -/
theorem face_apply_succAbove (i : Fin (m + 2)) (j : Fin (m + 1)) (y : stdSimplex ℝ (Fin (m + 1))) :
    face i y (i.succAbove j) = y j :=
  map_apply_of_unique (fun _ h => Fin.succAbove_right_injective h) y

/-- A map from `Δᵐ⁺¹` onto its face opposite to the vertex `i`, which sends that vertex to the first
vertex of the face. -/
def collapse (i : Fin (m + 2)) : C(stdSimplex ℝ (Fin (m + 2)), stdSimplex ℝ (Fin (m + 1))) :=
  ⟨stdSimplex.map fun k => (finSuccEquiv' i k).getD 0, stdSimplex.continuous_map _⟩

/-- The map onto a face is the identity on the face. -/
theorem collapse_face (i : Fin (m + 2)) (y : stdSimplex ℝ (Fin (m + 1))) :
    collapse i (face i y) = y := by
  refine (stdSimplex.map_comp_apply _ _ y).trans (map_eq_self fun j _ => ?_)
  exact congrArg (Option.getD · 0) (finSuccEquiv'_succAbove i j)

/-- A point with weight `0` at the vertex `i` lies on the opposite face. -/
theorem face_collapse {i : Fin (m + 2)} {z : stdSimplex ℝ (Fin (m + 2))} (h : z i = 0) :
    face i (collapse i z) = z := by
  refine (stdSimplex.map_comp_apply _ _ z).trans (map_eq_self fun k hk => ?_)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := k) (y := i) fun e => hk (e ▸ h)
  exact congrArg i.succAbove (congrArg (Option.getD · 0) (finSuccEquiv'_succAbove i j))

/-- The inclusion of a face is injective. -/
theorem face_injective (i : Fin (m + 2)) : Function.Injective (face i) :=
  Function.LeftInverse.injective (collapse_face i)

/-- The map `Δᵐ⁺¹ → Δᵐ` that identifies the vertices `i` and `i + 1`. -/
def degenerate (i : Fin (m + 1)) : C(stdSimplex ℝ (Fin (m + 2)), stdSimplex ℝ (Fin (m + 1))) :=
  ⟨stdSimplex.map i.predAbove, stdSimplex.continuous_map _⟩

/-- The identification of the vertices `i` and `i + 1` is the identity on the face opposite to
`i`. -/
theorem degenerate_face_castSucc (i : Fin (m + 1)) (y : stdSimplex ℝ (Fin (m + 1))) :
    degenerate i (face i.castSucc y) = y :=
  (stdSimplex.map_comp_apply _ _ y).trans (map_eq_self fun j _ => Fin.predAbove_succAbove i j)

/-- The identification of the vertices `i` and `i + 1` is the identity on the face opposite to
`i + 1`. -/
theorem degenerate_face_succ (i : Fin (m + 1)) (y : stdSimplex ℝ (Fin (m + 1))) :
    degenerate i (face i.succ y) = y := by
  refine (stdSimplex.map_comp_apply _ _ y).trans (map_eq_self fun j _ => ?_)
  change i.predAbove (i.succ.succAbove j) = j
  rcases le_or_gt j i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
      Fin.predAbove_castSucc_of_le _ _ h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
      Fin.predAbove_succ_of_le _ _ h.le]

/-- The identification of the vertices `i` and `i + 1` sends all other faces to the boundary. -/
theorem degenerate_face_apply {i : Fin (m + 1)} {j : Fin (m + 2)} (h : j ≠ i.castSucc)
    (h' : j ≠ i.succ) (y : stdSimplex ℝ (Fin (m + 1))) :
    degenerate i (face j y) (i.predAbove j) = 0 := by
  refine (map_apply_of_unique (fun l hl => ?_) (face j y)).trans (face_apply_self j y)
  rw [Ne, Fin.ext_iff] at h h'
  rw [Fin.ext_iff] at hl ⊢
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hl h h'
  split_ifs at hl <;> simp only [Fin.val_pred, Fin.coe_castPred] at hl <;> omega

/-- The contraction of `Δᵐ` to its first vertex. -/
def slide : C(stdSimplex ℝ (Fin (m + 1)) × unitInterval, stdSimplex ℝ (Fin (m + 1))) :=
  ⟨fun x => ⟨(1 - x.2 : ℝ) • x.1.1 + (x.2 : ℝ) • Pi.single 0 1, convex_stdSimplex ℝ _ x.1.2
      (single_mem_stdSimplex ℝ 0) (sub_nonneg.2 x.2.2.2) x.2.2.1 (sub_add_cancel 1 _)⟩,
    Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const)) _⟩

/-- The contraction starts at the identity. -/
theorem slide_zero (z : stdSimplex ℝ (Fin (m + 1))) : slide (z, 0) = z := by
  refine Subtype.ext ?_
  change (1 - 0 : ℝ) • z.1 + (0 : ℝ) • Pi.single 0 1 = z.1
  rw [sub_zero, one_smul, zero_smul, add_zero]

/-- The contraction does not leave the faces that contain the first vertex. -/
theorem slide_apply_eq_zero {z : stdSimplex ℝ (Fin (m + 2))} {i : Fin (m + 1)} (h : z i.succ = 0)
    (u : unitInterval) : slide (z, u) i.succ = 0 := by
  change (1 - u : ℝ) * z i.succ + (u : ℝ) * (Pi.single 0 1 : Fin (m + 2) → ℝ) i.succ = 0
  rw [h, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, mul_zero, add_zero]

/-- The contraction ends at the first vertex. -/
theorem slide_one_apply (z : stdSimplex ℝ (Fin (m + 2))) (i : Fin (m + 1)) :
    slide (z, 1) i.succ = 0 := by
  change (1 - 1 : ℝ) * z i.succ + (1 : ℝ) * (Pi.single 0 1 : Fin (m + 2) → ℝ) i.succ = 0
  rw [sub_self, zero_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, add_zero]

end ComplementaryLemmas.SimplexFace
