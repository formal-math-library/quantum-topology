import Canon.Lemmas.DerivedGeometry.LinearColimit.FormTimes
import Canon.Lemmas.DerivedGeometry.LinearColimit.WhitneyForms

/-!
# The classes of the forms that vanish on all faces

The Whitney form of the whole simplex vanishes on all faces and is closed. Its products with the
cycles of a module represent, once and only once, the classes of the forms on the simplex with
coefficients in the module that vanish on all faces.

* `DerivedGeometry.topWhitney`, `DerivedGeometry.topWhitneyLift`.
* `DerivedGeometry.exists_topWhitney_add_boundary`: every class is represented.
* `DerivedGeometry.exists_primitive_of_topWhitney`: only boundaries give boundaries.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

open DGModule

section Top

variable (k : Type u) [CommRing k]

/-- The Whitney form of the whole simplex. -/
abbrev topWhitney (n : ℕ) : PolynomialForm k n :=
  PolynomialForm.whitneyForm k (id : Fin (n + 1) → Fin (n + 1))

/-- The Whitney form of the face opposite the vertex `0`. -/
abbrev topWhitneyLift (n : ℕ) : PolynomialForm k (n + 1) :=
  PolynomialForm.whitneyForm k (Fin.succ : Fin (n + 1) → Fin (n + 2))

theorem topWhitney_zero : topWhitney k 0 = 1 := by
  rw [topWhitney, PolynomialForm.whitneyForm, Nat.factorial_zero, one_smul,
    ← Fin.cons_self_tail (PolynomialForm.vertexCoordinate ∘ (id : Fin 1 → Fin 1)),
    PolynomialForm.alternatingSum_cons, PolynomialForm.alternatingSum_zero,
    PolynomialForm.wedgeGradients_zero, mul_zero, sub_zero, mul_one]
  show PolynomialForm.function (PolynomialForm.vertexCoordinate 0) = 1
  simp [PolynomialForm.vertexCoordinate]

theorem d_topWhitneyLift (n : ℕ) :
    PolynomialForm.d (topWhitneyLift k n) = topWhitney k (n + 1) := by
  rw [PolynomialForm.d_whitneyForm, Finset.sum_eq_single (0 : Fin (n + 2))]
  · refine congrArg _ (funext fun i => ?_)
    cases i using Fin.cases <;> rfl
  · intro v _ hv
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hv
    exact PolynomialForm.whitneyForm_eq_zero ⟨a, rfl⟩
  · exact fun h => absurd (Finset.mem_univ _) h

theorem pullback_topWhitneyLift_of_ne (n : ℕ) {j : Fin (n + 2)} (hj : j ≠ 0) :
    PolynomialForm.pullback j.succAbove (topWhitneyLift k n) = 0 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
  rw [PolynomialForm.pullback_whitneyForm, Fintype.piFinset_eq_empty.2 ⟨i, ?_⟩, Finset.sum_empty]
  exact Finset.filter_false_of_mem fun a _ => Fin.succAbove_ne i.succ a

theorem pullback_zero_topWhitneyLift (n : ℕ) :
    PolynomialForm.pullback (Fin.succAbove (0 : Fin (n + 2))) (topWhitneyLift k n) =
      topWhitney k n := by
  rw [PolynomialForm.pullback_whitneyForm, show (Fintype.piFinset fun i : Fin (n + 1) =>
    Finset.univ.filter fun a => Fin.succAbove 0 a = i.succ) = {id} from ?_, Finset.sum_singleton]
  ext J
  simp [Fintype.mem_piFinset, funext_iff]

end Top

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (N : SemifreeModule R.obj)

theorem formTimes_one {d : SimplexCategoryᵒᵖ} (x : N.toDGModule.carrier) :
    formTimes N (1 : PolynomialForm k d.unop.len) x = toLevel N d x := by
  show formScalar R d 1 • toLevel N d x = toLevel N d x
  rw [formScalar]
  exact (congrArg (· • toLevel N d x) (map_one _)).trans (one_smul _ _)

/-- On a point every element comes from the module, with its degree. -/
theorem exists_toLevel_eq {j : ℤ} {x : (levelModule N (op ⦋0⦌)).carrier}
    (hx : x ∈ (levelModule N (op ⦋0⦌)).deg j) :
    ∃ z ∈ N.toDGModule.deg j, toLevel N (op ⦋0⦌) z = x := by
  have hφ := constIncl_zero_bijective (R := R)
  choose g hg using fun a : (levelAlg R (op ⦋0⦌)).carrier => hφ.2 a
  have hg0 : g 0 = 0 := hφ.1 ((hg 0).trans (map_zero _).symm)
  let c : N.basis →₀ (levelAlg R (op ⦋0⦌)).carrier := x
  let z : N.toDGModule.carrier := (c.mapRange g hg0 : N.basis →₀ R.obj.carrier)
  have hz : toLevel N (op ⦋0⦌) z = x := Finsupp.ext fun i => hg (c i)
  have key : ∀ y : N.toDGModule.carrier, toLevel N (op ⦋0⦌) (N.toDGModule.component j y) =
      (levelModule N (op ⦋0⦌)).component j (toLevel N (op ⦋0⦌) y) := by
    intro y
    induction y using DGModule.induction_on with
    | h₀ => simp only [map_zero]; exact (map_zero ((levelModule N (op ⦋0⦌)).component j)).symm
    | hadd y w hy hw =>
      simp only [map_add, hy, hw]
      exact (map_add ((levelModule N (op ⦋0⦌)).component j) _ _).symm
    | hmem l y hy =>
      have hy' : toLevel N (op ⦋0⦌) y ∈ (levelModule N (op ⦋0⦌)).deg l := toLevel_mem hy
      rcases eq_or_ne l j with rfl | hl
      · rw [component_of_mem hy]
        exact (component_of_mem hy').symm
      · rw [component_of_mem_ne hy hl, map_zero]
        exact (component_of_mem_ne hy' hl).symm
  exact ⟨_, component_mem _ j z, (key z).trans ((congrArg _ hz).trans (component_of_mem hx))⟩

theorem toLevel_injective : Function.Injective (toLevel N (op ⦋0⦌)) :=
  Finsupp.mapRange_injective _ (map_zero _) (constIncl_zero_bijective (R := R)).1

variable [Algebra ℚ k]

/-- A cycle vanishing on the faces other than the face `0` bounds such an element. -/
theorem exists_horn_primitive_zero {m : ℕ} {j : ℤ}
    {x : (levelModule N (op ⦋m + 1⦌)).carrier} (hx : x ∈ (levelModule N (op ⦋m + 1⦌)).deg j)
    (hx₀ : ∀ q : Fin (m + 2), q ≠ 0 → restrictModule N (SimplexCategory.δ q).op x = 0)
    (hdx : (levelModule N (op ⦋m + 1⦌)).d x = 0) :
    ∃ y ∈ (levelModule N (op ⦋m + 1⦌)).deg (j + 1), (levelModule N (op ⦋m + 1⦌)).d y = x ∧
      ∀ q : Fin (m + 2), q ≠ 0 → restrictModule N (SimplexCategory.δ q).op y = 0 := by
  obtain ⟨y, hy, hy₀, hdy⟩ := (levelMod N (op ⦋m + 1⦌)).exists_kernel_primitive
    (fun q : {q : Fin (m + 2) // q ≠ 0} => levelAlgMap R (SimplexCategory.δ q.1).op)
    (fun l a ha ha₀ hda => by
      obtain ⟨c, hc, hc₀, hdc⟩ :=
        exists_horn_primitive R 0 ha (fun q hq => ha₀ ⟨q, hq⟩) hda
      exact ⟨c, hc, fun q => hc₀ q.1 q.2, hdc⟩)
    (n := j + 1) (x := x) (by rw [add_sub_cancel_right]; exact hx)
    (fun i q => congrArg (fun z : N.basis →₀ (levelAlg R (op ⦋m⦌)).carrier => z i) (hx₀ q.1 q.2))
    hdx
  exact ⟨y, hy, hdy, fun q hq => Finsupp.ext fun i => hy₀ i ⟨q, hq⟩⟩

omit [Algebra ℚ k] in
/-- The face `0` of an element vanishing on the other faces has no faces. -/
theorem face_zero_mem_faceless {m : ℕ} {y : (levelModule N (op ⦋m + 1⦌)).carrier}
    (hy : ∀ q : Fin (m + 2), q ≠ 0 → restrictModule N (SimplexCategory.δ q).op y = 0) :
    restrictModule N (SimplexCategory.δ 0).op y ∈ facelessSubmodule N m := by
  cases m with
  | zero => trivial
  | succ m =>
    intro l
    have hθ : (SimplexCategory.δ (0 : Fin (m + 3))).op ≫ (SimplexCategory.δ l).op =
        (SimplexCategory.δ l.succ).op ≫ (SimplexCategory.δ (0 : Fin (m + 2))).op := by
      rw [← op_comp, ← op_comp, SimplexCategory.δ_comp_δ (Fin.zero_le l), Fin.castSucc_zero]
    refine (restrictModule_restrictModule _ _ y).trans
      ((congrArg (fun θ => restrictModule N θ y) hθ).trans
        ((restrictModule_restrictModule _ _ y).symm.trans ?_))
    rw [hy _ (Fin.succ_ne_zero l), map_zero]

omit [Algebra ℚ k] in
theorem restrictModule_δ_lift {m : ℕ} (z : N.toDGModule.carrier) (q : Fin (m + 2)) :
    restrictModule N (SimplexCategory.δ q).op
        (formTimes N (d := op ⦋m + 1⦌) (topWhitneyLift k m) z) =
      if q = 0 then formTimes N (d := op ⦋m⦌) (topWhitney k m) z else 0 := by
  refine (restrictModule_formTimes N (SimplexCategory.δ q).op _ z).trans ?_
  split_ifs with h
  · subst h
    exact congrArg (fun w => formTimes N (d := op ⦋m⦌) w z) (pullback_zero_topWhitneyLift k m)
  · refine (congrArg (fun w => formTimes N (d := op ⦋m⦌) w z)
      (pullback_topWhitneyLift_of_ne k m h)).trans ?_
    exact map_zero (formTimesAt N (op ⦋m⦌) z)

/-- Every class of the forms without faces is the product of the top form and a cycle. -/
theorem exists_topWhitney_add_boundary (m : ℕ) {j : ℤ}
    {g : (levelModule N (op ⦋m⦌)).carrier} (hg : g ∈ facelessSubmodule N m)
    (hgj : g ∈ (levelModule N (op ⦋m⦌)).deg j) (hdg : (levelModule N (op ⦋m⦌)).d g = 0) :
    ∃ z ∈ N.toDGModule.deg (j + m), N.toDGModule.d z = 0 ∧
      ∃ v ∈ (levelModule N (op ⦋m⦌)).deg (j + 1), v ∈ facelessSubmodule N m ∧
        g = formTimes N (d := op ⦋m⦌) (topWhitney k m) z + (levelModule N (op ⦋m⦌)).d v := by
  induction m generalizing j with
  | zero =>
    obtain ⟨z, hz, rfl⟩ := exists_toLevel_eq N hgj
    refine ⟨z, by simpa using hz, toLevel_injective N ?_, 0, zero_mem _, trivial, ?_⟩
    · exact (toLevel_d z).trans (hdg.trans (map_zero _).symm)
    · rw [map_zero, add_zero, topWhitney_zero, formTimes_one]
  | succ m ih =>
    obtain ⟨y, hy, hdy, hy₀⟩ := exists_horn_primitive_zero N hgj (fun q _ => hg q) hdg
    obtain ⟨z, hz, hdz, v, hv, hvf, e⟩ := ih (face_zero_mem_faceless N hy₀)
      (N.baseChangeMap_mem _ hy)
      ((restrictLevel_d _ y).symm.trans ((congrArg _ hdy).trans (hg 0)))
    obtain ⟨V, hV, hV₀, hV₁⟩ := exists_faceZero_preimage hv hvf
    let L : (levelModule N (op ⦋m + 1⦌)).carrier :=
      formTimes N (d := op ⦋m + 1⦌) (topWhitneyLift k m) z
    refine ⟨z, by rwa [show j + ((m + 1 : ℕ) : ℤ) = j + 1 + m by push_cast; ring], hdz,
      y - L - (levelModule N (op ⦋m + 1⦌)).d V, ?_, ?_, ?_⟩
    · refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hy ?_) ?_
      · have h := formTimes_mem N (d := op ⦋m + 1⦌)
          (PolynomialForm.whitneyForm_mem (k := k) (Fin.succ : Fin (m + 1) → Fin (m + 2))) hz
        rwa [show -(m : ℤ) + (j + 1 + m) = j + 1 by ring] at h
      · have h := (levelModule N (op ⦋m + 1⦌)).d_mem hV
        rwa [show j + 1 + 1 - 1 = j + 1 by ring] at h
    · intro q
      have hVd : restrictModule N (SimplexCategory.δ q).op ((levelModule N (op ⦋m + 1⦌)).d V) =
          (levelModule N (op ⦋m⦌)).d (restrictModule N (SimplexCategory.δ q).op V) :=
        restrictLevel_d _ V
      rw [map_sub, map_sub, restrictModule_δ_lift, hVd]
      rcases eq_or_ne q 0 with rfl | hq
      · rw [if_pos rfl, show restrictModule N (SimplexCategory.δ 0).op V = v from hV₀]
        exact sub_eq_zero.2 (sub_eq_iff_eq_add'.2 e)
      · rw [if_neg hq, hy₀ q hq,
          show restrictModule N (SimplexCategory.δ q).op V = 0 from hV₁ q hq, map_zero, sub_zero,
          sub_zero]
    · have hdL : (levelModule N (op ⦋m + 1⦌)).d L =
          formTimes N (d := op ⦋m + 1⦌) (topWhitney k (m + 1)) z := by
        refine (d_formTimes N (PolynomialForm.whitneyForm_mem _) z).trans ?_
        rw [hdz, map_zero, smul_zero, add_zero]
        exact congrArg (fun w => formTimes N (d := op ⦋m + 1⦌) w z) (d_topWhitneyLift k m)
      rw [map_sub, map_sub, hdy, hdL, (levelModule N (op ⦋m + 1⦌)).d_d, sub_zero, add_sub_cancel]

/-- If the product of the top form and a cycle bounds, so does the cycle. -/
theorem exists_primitive_of_topWhitney (m : ℕ) {l : ℤ} {z : N.toDGModule.carrier}
    (hz : z ∈ N.toDGModule.deg l) (hdz : N.toDGModule.d z = 0)
    {v : (levelModule N (op ⦋m⦌)).carrier} (hv : v ∈ (levelModule N (op ⦋m⦌)).deg (l - m + 1))
    (hvf : v ∈ facelessSubmodule N m)
    (e : (levelModule N (op ⦋m⦌)).d v = formTimes N (d := op ⦋m⦌) (topWhitney k m) z) :
    ∃ w ∈ N.toDGModule.deg (l + 1), N.toDGModule.d w = z := by
  induction m with
  | zero =>
    obtain ⟨w, hw, rfl⟩ := exists_toLevel_eq N hv
    refine ⟨w, by simpa using hw, toLevel_injective N ((toLevel_d w).trans ?_)⟩
    rw [topWhitney_zero, formTimes_one] at e
    exact e
  | succ m ih =>
    let L : (levelModule N (op ⦋m + 1⦌)).carrier :=
      formTimes N (d := op ⦋m + 1⦌) (topWhitneyLift k m) z
    have hL : L ∈ (levelModule N (op ⦋m + 1⦌)).deg (l - m) := by
      have h := formTimes_mem N (d := op ⦋m + 1⦌)
        (PolynomialForm.whitneyForm_mem (k := k) (Fin.succ : Fin (m + 1) → Fin (m + 2))) hz
      rwa [show -(m : ℤ) + l = l - m by ring] at h
    have hdL : (levelModule N (op ⦋m + 1⦌)).d L =
        formTimes N (d := op ⦋m + 1⦌) (topWhitney k (m + 1)) z := by
      refine (d_formTimes N (PolynomialForm.whitneyForm_mem _) z).trans ?_
      rw [hdz, map_zero, smul_zero, add_zero]
      exact congrArg (fun w => formTimes N (d := op ⦋m + 1⦌) w z) (d_topWhitneyLift k m)
    rw [show l - ((m + 1 : ℕ) : ℤ) + 1 = l - m by push_cast; ring] at hv
    obtain ⟨U, hU, hdU, hU₀⟩ := exists_horn_primitive_zero N
      (AddSubgroup.sub_mem _ hL hv)
      (fun q hq => by
        rw [map_sub, restrictModule_δ_lift, if_neg hq, hvf q]
        exact sub_zero _)
      (by rw [map_sub, hdL, e, sub_self])
    refine ih (N.baseChangeMap_mem _ hU) (face_zero_mem_faceless N hU₀) ?_
    refine (restrictLevel_d _ U).symm.trans ((congrArg _ hdU).trans ?_)
    refine (map_sub (restrictModule N (SimplexCategory.δ 0).op) L v).trans ?_
    rw [restrictModule_δ_lift, if_pos rfl, hvf 0, sub_zero]

end DerivedGeometry
