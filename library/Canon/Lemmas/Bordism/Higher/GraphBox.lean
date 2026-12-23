import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# The graph of an affine function over a box

For intervals `I` in the `d` directions of `ℝ^d`, a linear form `L` and a real number `c`, the
graph of the function `t ↦ L t - c` over the open box spanned by `I` is a `d`-dimensional
submanifold of `ℝ × ℝ^d`.  It is submersed onto every group of the last box coordinates, its
vertical tangent vectors are those whose coordinate in `ℝ` is the value of `L` at their
component in `ℝ^d`, and it is bounded in the direction of `ℝ`.

## Main results

* `HigherBord.isSubmersiveOnAt_graphBox_simplexProj`,
  `HigherBord.isSubmersiveOnAt_graphBox_cutProj`: the two submersions.
* `HigherBord.mem_verticalSpace_graphBox`: the vertical tangent vectors.
* `HigherBord.isBounded_fst_graphBox`, `HigherBord.mem_graphBox_of_mem_closure`: the graph is
  bounded in the direction of `ℝ` and closed over the box.
-/

open scoped ContDiff Topology

namespace HigherBord

variable {d : ℕ} {k : Fin d → ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)

/-- The two linear functions whose levels cut out the graph in the ambient vector space: the
difference of the coordinate in `ℝ` and the value of `L` at the box coordinates, and the
coordinate of the extended `0`-simplex. -/
noncomputable def graphBoxLinear : Ambient 1 d 0 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![coordV 1 d 0 0 - L.comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _)), coordS 1 d 0 0]

/-- The values of the two linear functions. -/
theorem graphBoxLinear_apply (e : Ambient 1 d 0) :
    graphBoxLinear L e = ![e.1 0 - L e.2.1, e.2.2 0] := by
  ext i
  fin_cases i <;> simp [graphBoxLinear]

/-- The two linear functions are onto. -/
theorem surjective_graphBoxLinear : Function.Surjective (graphBoxLinear L) := fun y =>
  ⟨(fun _ => y 0, 0, fun _ => y 1), by
    rw [graphBoxLinear_apply]
    ext i
    fin_cases i <;> simp⟩

/-- Over an open set that cuts out the family of boxes, the image of the graph in the ambient
space is a level set of the two linear functions. -/
theorem image_graphBox_inter (I : ∀ i, IntSimplex (k i) 0) (c : ℝ)
    {W : Set (Ambient 1 d 0)}
    (hW : ∀ x : Total 1 d 0, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I) :
    Total.toAmbient '' {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c} ∩ W =
      {e | graphBoxLinear L e = ![-c, 1]} ∩ W := by
  ext e
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, graphBoxLinear_apply]
  refine and_congr_left fun heW => ⟨?_, fun h => ?_⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    have hs : x.2.2.1 0 = 1 := (Fin.sum_univ_one _).symm.trans x.2.2.2
    show ![x.1 0 - L x.2.1, x.2.2.1 0] = _
    rw [hx, hs, sub_sub_cancel_left]
  · have h0 : e.1 0 - L e.2.1 = -c := congrFun h 0
    have h1 : e.2.2 0 = 1 := congrFun h 1
    refine ⟨(e.1, e.2.1, ⟨e.2.2, (Fin.sum_univ_one _).trans h1⟩), ⟨(hW _).1 heW, ?_⟩, rfl⟩
    show e.1 0 = L e.2.1 - c
    linarith

/-- The projection of the graph to the extended `0`-simplex is a submersion. -/
theorem isSubmersiveOnAt_graphBox_simplexProj (I : ∀ i, IntSimplex (k i) 0) (c : ℝ)
    (x : Total 1 d 0) (hx : x.2 ∈ boxFamily I) (hxc : x.1 0 = L x.2.1 - c) :
    IsSubmersiveOnAt (d + 0)
      (Total.toAmbient '' {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c})
      (simplexProj 1 d 0) (simplexDirection 0) x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine isSubmersiveOnAt_affine (graphBoxLinear L) ![-c, 1] (surjective_graphBoxLinear L)
    (by rw [finrank_coords]; omega) hWo ((hW x).2 hx) (image_graphBox_inter L I c hW) _ _
    ((Set.ext_iff.1 (image_graphBox_inter L I c hW) _).1
      ⟨⟨x, ⟨hx, hxc⟩, rfl⟩, (hW x).2 hx⟩).1
    (fun e he => (mem_simplexDirection _).2 (by
      rw [graphBoxLinear_apply] at he
      simpa [simplexProj, Fin.sum_univ_one] using congrFun he 1))
    fun w hw => ⟨0, map_zero _, ?_⟩
  rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]

/-- The projection of the graph to the box coordinates from the `i`-th on and the extended
`0`-simplex is a submersion: over every value of the coordinates from the `i`-th on, the
coordinate in `ℝ` follows the value of `L`. -/
theorem isSubmersiveOnAt_graphBox_cutProj (I : ∀ i, IntSimplex (k i) 0) (c : ℝ)
    (i : Fin d) (x : Total 1 d 0) (hx : x.2 ∈ boxFamily I) (hxc : x.1 0 = L x.2.1 - c) :
    IsSubmersiveOnAt (d + 0)
      (Total.toAmbient '' {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c})
      (cutProj 1 d 0 i) (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine isSubmersiveOnAt_affine (graphBoxLinear L) ![-c, 1] (surjective_graphBoxLinear L)
    (by rw [finrank_coords]; omega) hWo ((hW x).2 hx) (image_graphBox_inter L I c hW) _ _
    ((Set.ext_iff.1 (image_graphBox_inter L I c hW) _).1
      ⟨⟨x, ⟨hx, hxc⟩, rfl⟩, (hW x).2 hx⟩).1
    (fun e he => ⟨trivial, (mem_simplexDirection _).2 (by
      rw [graphBoxLinear_apply] at he
      simpa [cutProj, Fin.sum_univ_one] using congrFun he 1)⟩)
    fun w hw => ?_
  let t : Fin d → ℝ := fun j => if h : i ≤ j then w.1 ⟨j, h⟩ else 0
  refine ⟨(fun _ => L t, t, 0), ?_, ?_⟩
  · rw [graphBoxLinear_apply]
    ext m
    fin_cases m <;> simp
  · have hw0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
    refine Prod.ext (funext fun j => ?_) hw0.symm
    show (if h : i ≤ j.1 then w.1 ⟨j.1, h⟩ else 0) = w.1 j
    rw [dif_pos j.2]

/-- A vector is vertical at a point of the graph exactly when its coordinate in `ℝ` is the
value of `L` at its component in `ℝ^d`. -/
theorem mem_verticalSpace_graphBox (I : ∀ i, IntSimplex (k i) 0) (c : ℝ)
    {x : Total 1 d 0}
    (hx : x ∈ {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c})
    (u : (Fin 1 → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c} x ↔
      u.1 0 = L u.2 := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  have hF := isLocalEquation_affine (graphBoxLinear L) ![-c, 1] (surjective_graphBoxLinear L)
    hWo (x := x.toAmbient) ((hW x).2 hx.1) (image_graphBox_inter L I c hW)
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈ tangentSpace
    (Total.toAmbient '' {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c})
    x.toAmbient ↔ _
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_clm_sub_const, graphBoxLinear_apply]
  constructor
  · intro h
    exact sub_eq_zero.1 (congrFun h 0)
  · intro h
    funext i
    fin_cases i
    · exact sub_eq_zero.2 h
    · rfl

/-- The graph is bounded in the direction of `ℝ`: it lies over a compact box, on which `L` is
bounded. -/
theorem isBounded_fst_graphBox (I : ∀ i, IntSimplex (k i) 0) (c : ℝ) :
    Bornology.IsBounded (Prod.fst ''
      {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c}) := by
  have hK : IsCompact (Set.univ.pi fun i : Fin d =>
      Set.Icc ((I i).a 0 (ExtSimplex.vertex 0))
        ((I i).b (Fin.last (k i)) (ExtSimplex.vertex 0))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hf : Continuous fun (t : Fin d → ℝ) (_ : Fin 1) => L t - c :=
    continuous_pi fun _ => L.continuous.sub continuous_const
  refine ((hK.image hf).isBounded).subset ?_
  rintro v ⟨x, ⟨hbox, hv⟩, rfl⟩
  refine ⟨x.2.1, fun i _ => ?_, funext fun i => ?_⟩
  · have h := hbox i
    rw [Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)] at h
    exact ⟨h.1.le, h.2.le⟩
  · rw [Fin.fin_one_eq_zero i]
    exact hv.symm

/-- The graph is closed over the family of boxes. -/
theorem mem_graphBox_of_mem_closure (I : ∀ i, IntSimplex (k i) 0) (c : ℝ)
    {x : Total 1 d 0}
    (hx : x ∈ closure {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c})
    (hbox : x.2 ∈ boxFamily I) :
    x ∈ {x : Total 1 d 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c} :=
  ⟨hbox, (closure_minimal (t := {y : Total 1 d 0 | y.1 0 = L y.2.1 - c})
    (fun _ hy => hy.2)
    (isClosed_eq (by unfold Total; fun_prop) (by unfold Total; fun_prop))) hx⟩

end HigherBord
