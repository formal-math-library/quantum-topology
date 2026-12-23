/-
Changes of coordinates on the residual fields compose and keep the BV Laplacian.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.ResidualMatrix
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Changes of coordinates on the residual fields

A function of the residual fields is pulled back along a change of dual bases by substituting the
matrices of the change, one for each of the two kinds of coordinates.  Changes compose, and as the
two matrices are contragredient, the BV Laplacian is the same in all coordinates.

## Main results

* `BVBFV.comap_transition_inl`: the substitution of a residual coordinate.
* `BVBFV.comap_transition_transition`: changes of coordinates compose.
* `BVBFV.residualLaplacian_comap_transition`: they keep the BV Laplacian.
* `BVBFV.comap_transition_sheared`: the substitution for a shear of the bases.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' gf'' : GaugeFixing P} {ι : Type}
  {c : ResidualBases gf} {c' : ResidualBases gf'} {c'' : ResidualBases gf''}

/-- The residual vectors that are substituted for one. -/
theorem apply_transition_inl (inA : Bool) (i : ι) (p : Fin (n + 2)) (j : Fin (c.rank p)) (v : ℝ) :
    (ResidualBases.transition ι c c').apply ⟨Sum.inl (inA, i, ⟨p, j⟩), v⟩ =
      List.ofFn fun k => ⟨Sum.inl (inA, i, ⟨p, k⟩), (c.matrix c' inA p j k * v : ℝ)⟩ := by
  cases inA <;> exact List.map_ofFn

/-- A multiple of a residual vector put in front. -/
theorem comap_insertion_smul {W : GradedSpace} (L : GradedMap W (c'.gaugeData.variables ι) 0)
    {F : List (c'.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c'.gaugeData.variables ι) StateRing)
    (r : Bool × ι × c'.gaugeData.Res) (a v : ℝ) :
    comap L (insertion ⟨Sum.inl r, (a * v : ℝ)⟩ F) = a • comap L (insertion ⟨Sum.inl r, v⟩ F) := by
  have h : insertion ⟨Sum.inl r, (a * v : ℝ)⟩ F =
      algebraMap ℝ StateRing a • insertion ⟨Sum.inl r, v⟩ F :=
    funext fun l => (hF.2.1 [] l (Sum.inl r) a v).trans (Algebra.smul_def _ _)
  rw [h, comap_smul]
  exact funext fun l => (Algebra.smul_def _ _).symm

/-- **The substitution of a residual coordinate.** -/
theorem comap_transition_inl {F : List (c'.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c'.gaugeData.variables ι) StateRing) (inA : Bool) (i : ι)
    (p : Fin (n + 2)) (j : Fin (c.rank p)) (v : ℝ) (l : List (c.gaugeData.variables ι).Point) :
    comap (ResidualBases.transition ι c c') F (⟨Sum.inl (inA, i, ⟨p, j⟩), v⟩ :: l) =
      ∑ k, c.matrix c' inA p j k • comap (ResidualBases.transition ι c c')
        (insertion ⟨Sum.inl (inA, i, ⟨p, k⟩), v⟩ F) l := by
  rw [comap_cons, apply_transition_inl, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun k _ => congrFun (comap_insertion_smul _ hF _ _ v) l

/-- A composite field stays. -/
theorem comap_transition_inr {F : List (c'.gaugeData.variables ι).Point → StateRing}
    (a : Bool × {I : List ι // I ≠ []} × ℕ)
    (α : (c.gaugeData.variables ι).space (Sum.inr a)) (l : List (c.gaugeData.variables ι).Point) :
    comap (ResidualBases.transition ι c c') F (⟨Sum.inr a, α⟩ :: l) =
      comap (ResidualBases.transition ι c c') (insertion ⟨Sum.inr a, α⟩ F) l := by
  rw [comap_cons]
  exact add_zero _

/-- Pulling back is linear. -/
theorem comap_sum_smul {W W' : GradedSpace} (L : GradedMap W W' 0) {κ : Type*} [Fintype κ]
    (a : κ → ℝ) (f : κ → List W'.Point → StateRing) (l : List W.Point) :
    comap L (fun m => ∑ k, a k • f k m) l = ∑ k, a k • comap L (f k) l := by
  unfold comap
  induction L.choices l with
  | nil => simp
  | cons y ys ih => simp [ih, Finset.sum_add_distrib, smul_add]

/-- **Changes of coordinates compose.** -/
theorem comap_transition_transition {F : List (c''.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c''.gaugeData.variables ι) StateRing) :
    comap (ResidualBases.transition ι c c') (comap (ResidualBases.transition ι c' c'') F) =
      comap (ResidualBases.transition ι c c'') F := by
  funext l
  induction l generalizing F with
  | nil => rw [comap_nil, comap_nil, comap_nil]
  | cons x l ih =>
    obtain ⟨⟨inA, i, p, j⟩ | a, v⟩ := x
    · have h : ∀ k, insertion ⟨Sum.inl (inA, i, ⟨p, k⟩), v⟩
          (comap (ResidualBases.transition ι c' c'') F) = fun l => ∑ m, c'.matrix c'' inA p k m •
            comap (ResidualBases.transition ι c' c'')
              (insertion ⟨Sum.inl (inA, i, ⟨p, m⟩), v⟩ F) l := fun k =>
        funext fun l => comap_transition_inl hF inA i p k v l
      refine (comap_transition_inl (comap_mem _ hF) inA i p j v l).trans
        (Eq.trans ?_ (comap_transition_inl hF inA i p j v l).symm)
      simp only [h, comap_sum_smul, ih (insertion_mem hF _), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => by
        rw [← Finset.sum_smul, ResidualBases.sum_matrix_mul_matrix]
    · rw [comap_transition_inr, comap_transition_inr]
      exact (congrArg (fun f => comap (ResidualBases.transition ι c c') f l)
        (funext fun l => comap_transition_inr (c := c') (c' := c'') a v l)).trans
          (ih (insertion_mem hF _))

/-- **Changes of coordinates keep the BV Laplacian.** -/
theorem residualLaplacian_comap_transition [Fintype ι]
    {F : List (c'.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c'.gaugeData.variables ι) StateRing) :
    residualLaplacian c.gaugeData (comap (ResidualBases.transition ι c c') F) =
      comap (ResidualBases.transition ι c c') (residualLaplacian c'.gaugeData F) := by
  set τ := ResidualBases.transition ι c c'
  let φ := AddMonoidHom.mk' (comap (R := StateRing) τ) (comap_add τ)
  have hΔ : residualLaplacian c'.gaugeData F = ∑ i : ι, ∑ r : c'.gaugeData.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (c'.gaugeData.deg r : ℤ))) •
        insertion (residualPoint c'.gaugeData true i r)
          (insertion (residualPoint c'.gaugeData false i r) F) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hΔ]
  refine Eq.trans ?_ (map_sum φ _ _).symm
  funext l
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (congrFun (map_sum φ _ _).symm l)
  rw [Finset.sum_apply]
  refine (Fintype.sum_sigma _).trans (Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
    (Fintype.sum_sigma _).symm)
  have h1 : ∀ j, comap τ F (residualPoint c.gaugeData false i ⟨p, j⟩ ::
      residualPoint c.gaugeData true i ⟨p, j⟩ :: l) = ∑ k, ∑ m,
        (c.matrix c' false p j k * c.matrix c' true p j m) •
          comap τ (insertion (residualPoint c'.gaugeData true i ⟨p, m⟩)
            (insertion (residualPoint c'.gaugeData false i ⟨p, k⟩) F)) l := fun j => by
    refine (comap_transition_inl hF false i p j 1 _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (congrArg _ (comap_transition_inl (insertion_mem hF _) true i p j 1 l)).trans ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_smul _ _ _
  have h2 : ∑ j, comap τ F (residualPoint c.gaugeData false i ⟨p, j⟩ ::
      residualPoint c.gaugeData true i ⟨p, j⟩ :: l) = ∑ k,
        comap τ (insertion (residualPoint c'.gaugeData true i ⟨p, k⟩)
          (insertion (residualPoint c'.gaugeData false i ⟨p, k⟩) F)) l := by
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ResidualBases.sum_matrix_mul_matrix_true, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  obtain ⟨S, hS⟩ : ∃ S : StateRing, S = koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (p : ℤ))) :=
    ⟨_, rfl⟩
  have h3 : ∀ k, φ (S • insertion (residualPoint c'.gaugeData true i ⟨p, k⟩)
      (insertion (residualPoint c'.gaugeData false i ⟨p, k⟩) F)) l =
        S * comap τ (insertion (residualPoint c'.gaugeData true i ⟨p, k⟩)
          (insertion (residualPoint c'.gaugeData false i ⟨p, k⟩) F)) l :=
    fun k => congrFun (comap_smul τ S _) l
  have h4 := congrArg (S * ·) h2
  simp only [Finset.mul_sum, ← h3] at h4
  rw [hS] at h4
  exact h4

/-- **The substitution for a shear**: of the coordinates of the first kind only the `i`-th argument
changes, and of the second only the `j`-th, with the other sign. -/
theorem comap_transition_sheared {p : Fin (n + 2)} {i j : Fin (c.rank p)} (h : i ≠ j) (t : ℝ)
    {F : List ((c.sheared h t).gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((c.sheared h t).gaugeData.variables ι) StateRing) (k : ι)
    (a : Fin (c.rank p)) :
    comap (ResidualBases.transition ι c (c.sheared h t)) F
        [residualPoint c.gaugeData true k ⟨p, a⟩] =
      F [residualPoint (c.sheared h t).gaugeData true k ⟨p, a⟩] -
        (if a = i then t else 0) • F [residualPoint (c.sheared h t).gaugeData true k ⟨p, j⟩] ∧
    comap (ResidualBases.transition ι c (c.sheared h t)) F
        [residualPoint c.gaugeData false k ⟨p, a⟩] =
      F [residualPoint (c.sheared h t).gaugeData false k ⟨p, a⟩] +
        (if a = j then t else 0) • F [residualPoint (c.sheared h t).gaugeData false k ⟨p, i⟩] := by
  have e : ∀ (b : Bool) (m : Fin (c.rank p)), comap (ResidualBases.transition ι c (c.sheared h t))
      (insertion (residualPoint (c.sheared h t).gaugeData b k ⟨p, m⟩) F) [] =
        F [residualPoint (c.sheared h t).gaugeData b k ⟨p, m⟩] := fun b m => comap_nil _ _
  constructor
  · refine ((comap_transition_inl hF true k p a 1 []).trans (Finset.sum_congr rfl fun m _ =>
      congrArg₂ (· • ·) (ResidualBases.matrix_sheared_true h t a m) (e true m))).trans ?_
    change ∑ m : Fin (c.rank p), ((if a = m then (1 : ℝ) else 0) - if a = i ∧ m = j then t else 0) •
      F [residualPoint (c.sheared h t).gaugeData true k ⟨p, m⟩] = _
    rcases eq_or_ne a i with rfl | ha
    · simp [sub_smul, Finset.sum_sub_distrib, ite_smul]
    · simp [ha, ite_smul]
  · refine ((comap_transition_inl hF false k p a 1 []).trans (Finset.sum_congr rfl fun m _ =>
      congrArg₂ (· • ·) (ResidualBases.matrix_sheared_false h t a m) (e false m))).trans ?_
    change ∑ m : Fin (c.rank p), ((if a = m then (1 : ℝ) else 0) + if m = i ∧ a = j then t else 0) •
      F [residualPoint (c.sheared h t).gaugeData false k ⟨p, m⟩] = _
    rcases eq_or_ne a j with rfl | ha
    · simp [add_smul, Finset.sum_add_distrib, ite_smul]
    · simp [ha, ite_smul]

end BVBFV
