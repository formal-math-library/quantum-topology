/-
Algebra and regularity of wedge products of lists of forms.
-/
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Wedge products of lists of forms

The value of a product of factors on a list of vectors, as used in fibre integrals.

## Main definitions

* `BVBFV.wedgeForm N l`: the product of a list of forms as a form of degree `N`.
* `BVBFV.frameContraction f`: filling the last arguments of a form by the vectors `f`.

## Main results

* `BVBFV.wedgeValue_map_comp`: naturality.
* `BVBFV.contDiffOn_wedgeForm`: regularity in parameters, the continuous case included.
* `BVBFV.apply_append_congr`: the first arguments matter only modulo the span of a top frame.
* `BVBFV.apply_append_eq_det_mul`: a linear change of the frame multiplies by its determinant.
-/

open Module Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A homogeneous form pulled back by a linear map. -/
def HomForm.comp (a : HomForm V) (A : W →L[ℝ] V) : HomForm W :=
  ⟨a.1, a.2.compContinuousLinearMap A⟩

/-- The product of a list of forms as a form of degree `N`, zero unless the degrees add up. -/
def wedgeForm (N : ℕ) (l : List (HomForm V)) : V [⋀^Fin N]→L[ℝ] ℝ :=
  if h : degreeSum l = N then h ▸ wedgeList l else 0

theorem wedgeForm_apply {N : ℕ} (l : List (HomForm V)) (w : Fin N → V) :
    wedgeForm N l w = wedgeValue l w := by
  unfold wedgeForm wedgeValue
  split
  · next h => subst h; rfl
  · rfl

/-- **Naturality** of the product of a list of forms. -/
theorem wedgeValue_map_comp (l : List (HomForm V)) (A : W →L[ℝ] V) {N : ℕ} (w : Fin N → W) :
    wedgeValue (l.map (·.comp A)) w = wedgeValue l (A ∘ w) := by
  have h := wedgeValue_map_congr l Sigma.fst (fun i => i.2.compContinuousLinearMap A)
    (fun i => i.2) id A (fun i _ u => rfl) w
  rwa [Function.id_comp, show (fun i : HomForm V => (⟨i.1, i.2⟩ : HomForm V)) = id from rfl,
    List.map_id] at h

/-- The product of forms depending regularly on a parameter does so. -/
theorem contDiffOn_wedgeForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {m : WithTop ℕ∞} {J : Type*} (q : J → ℕ) (a : ∀ j, X → V [⋀^Fin (q j)]→L[ℝ] ℝ) {N : ℕ}
    (L : List J) (ha : ∀ j ∈ L, ContDiffOn ℝ m (a j) s) :
    ContDiffOn ℝ m (fun x => wedgeForm N (L.map fun j => (⟨q j, a j x⟩ : HomForm V))) s := by
  induction L generalizing N with
  | nil => simp only [List.map_nil]; exact contDiffOn_const
  | cons j L ih =>
    have hd : ∀ x, degreeSum (L.map fun i => (⟨q i, a i x⟩ : HomForm V)) = (L.map q).sum := by
      intro x
      exact degreeSum_map L q (fun i => a i x)
    have hrest : ContDiffOn ℝ m
        (fun x => wedgeForm (L.map q).sum (L.map fun i => (⟨q i, a i x⟩ : HomForm V))) s :=
      ih fun i hi => ha i (List.mem_cons_of_mem j hi)
    by_cases hN : q j + (L.map q).sum = N
    · subst hN
      obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := V) (A := ℝ)
        (p := q j) (q := (L.map q).sum)
      refine ((B.contDiff.comp_contDiffOn (ha j List.mem_cons_self)).clm_apply hrest).congr
        fun x _ => ?_
      have key : ∀ (c : ℕ) (hc : c = (L.map q).sum) (β : V [⋀^Fin c]→L[ℝ] ℝ)
          (hh : q j + c = q j + (L.map q).sum),
          hh ▸ Manifold.wedgeAt (a j x) β = Manifold.wedgeAt (a j x) (hc ▸ β) := by
        rintro c rfl β hh
        rfl
      simp only [Function.comp_apply, hB]
      rw [List.map_cons, wedgeForm, wedgeForm, dif_pos (hd x), dif_pos (by
        show q j + _ = _
        rw [hd x])]
      exact key _ (hd x) _ _
    · refine contDiffOn_const.congr fun x _ => dif_neg ?_
      show ¬ q j + _ = N
      rwa [hd x]

section Frame

variable {q N : ℕ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem append_update_castAdd [DecidableEq (Fin q)] (v : Fin q → V) (f : Fin N → V) (i : Fin q)
    (x : V) :
    Fin.append (Function.update v i x) f =
      Function.update (Fin.append v f) (Fin.castAdd N i) x := by
  funext l
  refine Fin.addCases (fun k => ?_) (fun k => ?_) l
  · rw [Fin.append_left]
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne (by simpa using hk), Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_right]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem append_update_natAdd [DecidableEq (Fin N)] (v : Fin q → V) (f : Fin N → V) (i : Fin N)
    (x : V) :
    Fin.append v (Function.update f i x) =
      Function.update (Fin.append v f) (Fin.natAdd q i) x := by
  funext l
  refine Fin.addCases (fun k => ?_) (fun k => ?_) l
  · rw [Fin.append_left, Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left]
  · rw [Fin.append_right]
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne (by simpa using hk), Fin.append_right]

/-- The first arguments of a form whose last ones are filled by the vectors `f`. -/
def appendContraction (f : Fin N → V) (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) :
    V [⋀^Fin q]→ₗ[ℝ] ℝ where
  toFun v := Θ (Fin.append v f)
  map_update_add' v i x y := by
    simp only [append_update_castAdd]
    exact Θ.map_update_add _ _ x y
  map_update_smul' v i c x := by
    simp only [append_update_castAdd]
    exact Θ.map_update_smul _ _ c x
  map_eq_zero_of_eq' v i j h hij :=
    Θ.map_eq_zero_of_eq _ (i := Fin.castAdd N i) (j := Fin.castAdd N j) (by simpa using h)
      (by simpa using hij)

theorem norm_appendContraction_le (f : Fin N → V) (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ)
    (v : Fin q → V) :
    ‖appendContraction f Θ v‖ ≤ ‖Θ‖ * (∏ i, ‖f i‖) * ∏ i, ‖v i‖ := by
  refine (Θ.le_opNorm _).trans_eq ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- Filling the last arguments of a form by the vectors `f`. -/
def frameContraction (f : Fin N → V) :
    (V [⋀^Fin (q + N)]→L[ℝ] ℝ) →L[ℝ] V [⋀^Fin q]→L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Θ => (appendContraction f Θ).mkContinuous (‖Θ‖ * ∏ i, ‖f i‖)
        (norm_appendContraction_le f Θ)
      map_add' := fun _ _ => ContinuousAlternatingMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousAlternatingMap.ext fun _ => rfl }
    (∏ i, ‖f i‖) fun Θ => ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v =>
      (norm_appendContraction_le f Θ v).trans_eq (by ring)

@[simp] theorem frameContraction_apply (f : Fin N → V) (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ)
    (v : Fin q → V) : frameContraction f Θ v = Θ (Fin.append v f) :=
  rfl

/-- With `N` vectors in a subspace of dimension at most `N`, the other arguments matter only
modulo that subspace. -/
theorem apply_append_congr (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (S : Submodule ℝ V)
    [FiniteDimensional ℝ S] (hS : finrank ℝ S ≤ N) {f : Fin N → V} (hf : ∀ i, f i ∈ S)
    {v v' : Fin q → V} (h : ∀ i, v i - v' i ∈ S) :
    Θ (Fin.append v f) = Θ (Fin.append v' f) := by
  classical
  have hzero : ∀ (u : Fin q → V) (i : Fin q), u i ∈ S → Θ (Fin.append u f) = 0 := fun u i hu =>
    Θ.toAlternatingMap.map_linearDependent _ fun hli => by
      let g : Fin (N + 1) → Fin (q + N) := Fin.cons (Fin.castAdd N i) (Fin.natAdd q)
      have hg : Function.Injective g := Fin.cons_injective_iff.2
        ⟨fun ⟨k, hk⟩ => by simp [Fin.ext_iff] at hk; omega, Fin.natAdd_injective N q⟩
      have hmem : ∀ l, Fin.append u f (g l) ∈ S := fun l => by
        refine Fin.cases ?_ (fun k => ?_) l <;> simp [g, hu, hf]
      have hli' : LinearIndependent ℝ fun l => (⟨_, hmem l⟩ : S) :=
        LinearIndependent.of_comp S.subtype (hli.comp g hg)
      have := hli'.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      omega
  have h1 : v = v' + (v - v') := (add_sub_cancel v' v).symm
  rw [← frameContraction_apply, ← frameContraction_apply, h1, ContinuousAlternatingMap.map_add_univ,
    Finset.sum_eq_single Finset.univ]
  · rw [Finset.piecewise_univ]
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hc
      exact hs (Finset.eq_univ_iff_forall.2 (not_exists_not.1 hc))
    rw [frameContraction_apply]
    exact hzero _ i (by simpa [Finset.piecewise_eq_of_notMem _ _ _ hi] using h i)
  · simp

/-- A linear change of a frame of a subspace multiplies the value by its determinant. -/
theorem apply_append_eq_det_mul {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (v : Fin q → V) (emb : Z →ₗ[ℝ] V)
    (e : Basis (Fin N) ℝ Z) (M : Z →ₗ[ℝ] Z) :
    Θ (Fin.append v (emb ∘ M ∘ e)) = LinearMap.det M * Θ (Fin.append v (emb ∘ e)) := by
  let g : Z [⋀^Fin N]→ₗ[ℝ] ℝ :=
    { toFun := fun b => Θ (Fin.append v (emb ∘ b))
      map_update_add' := fun b i x y => by
        simp only [Function.comp_update, append_update_natAdd, map_add]
        exact Θ.map_update_add _ _ _ _
      map_update_smul' := fun b i c x => by
        simp only [Function.comp_update, append_update_natAdd, map_smul]
        exact Θ.map_update_smul _ _ _ _
      map_eq_zero_of_eq' := fun b i j h hij =>
        Θ.map_eq_zero_of_eq _ (i := Fin.natAdd q i) (j := Fin.natAdd q j) (by simp [h])
          (by simpa using hij) }
  have h1 := congrArg (fun a : Z [⋀^Fin N]→ₗ[ℝ] ℝ => a (M ∘ e)) (g.eq_smul_basis_det e)
  simp only [AlternatingMap.smul_apply, e.det_comp, e.det_self, mul_one, smul_eq_mul] at h1
  rw [mul_comm] at h1
  exact h1

end Frame

end BVBFV
