/-
Linear equations with finitely many parameters on the right side, over every algebra.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Solution

/-!
# Linear equations with parameters

If vectors `w i` and the image of `D` span the space, the equation `D x + ∑ i, b i • w i = c` in the
unknowns `x` and `b` has solutions for all `c`. Over every algebra they form an affine space.

## Main results

* `BunUnipotent.finrank_ker_coprod`: the dimension of the space of solutions.
* `BunUnipotent.exists_linearSolver_coprod`: the equation can be solved.
* `BunUnipotent.LinearSolver.exists_universal_parameters`: the universal solution.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

variable {k : Type u} [Field k] {U V : Type u} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] {D : U →ₗ[k] V} {n h : ℕ}

/-- If the vectors `w` span the cokernel, the kernel with these parameters has the dimension of the
kernel, plus the number of the vectors, minus the dimension of the cokernel. -/
theorem finrank_ker_coprod [FiniteDimensional k (LinearMap.ker D)] (w : Fin h → V)
    (hw : LinearMap.range D ⊔ Submodule.span k (Set.range w) = ⊤) :
    ∃ _ : FiniteDimensional k (LinearMap.ker (D.coprod (Fintype.linearCombination k w))),
      Module.finrank k (LinearMap.ker (D.coprod (Fintype.linearCombination k w))) +
        Module.finrank k (V ⧸ LinearMap.range D) = Module.finrank k (LinearMap.ker D) + h := by
  set L := Fintype.linearCombination k w
  let f := (LinearMap.snd k U (Fin h → k)).domRestrict (LinearMap.ker (D.coprod L))
  let e : LinearMap.ker D ≃ₗ[k] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨⟨(x, 0), by simp⟩, rfl⟩
      invFun := fun x ↦ ⟨x.1.1.1, by
        have h2 := x.1.2
        have h3 : x.1.1.2 = 0 := x.2
        rwa [LinearMap.mem_ker, LinearMap.coprod_apply, h3, map_zero, add_zero] at h2⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (zero_add _).symm))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero _).symm))
      left_inv := fun x ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm x.2))) }
  have h2 : LinearMap.range f = LinearMap.ker ((LinearMap.range D).mkQ ∘ₗ L) := by
    ext b
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨-x.1.1, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right x.2⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨(-x, b), by simp [hx]⟩, rfl⟩
  have h3 : LinearMap.range ((LinearMap.range D).mkQ ∘ₗ L) = ⊤ := by
    rw [LinearMap.range_comp, Fintype.range_linearCombination, Submodule.map_mkQ_eq_top, hw]
  have := Module.Finite.equiv e
  have := Module.Finite.equiv f.quotKerEquivRange.symm
  have := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  have h4 := f.finrank_range_add_finrank_ker
  have h5 := ((LinearMap.range D).mkQ ∘ₗ L).finrank_range_add_finrank_ker
  rw [h2, ← e.finrank_eq] at h4
  rw [h3, finrank_top, Module.finrank_fin_fun] at h5
  exact ⟨this, by omega⟩

/-- If the vectors `w` span the cokernel, the equation with these parameters can be solved. The
dimension of the space of solutions is that of the kernel, plus the number of the vectors, minus the
dimension of the cokernel. -/
theorem exists_linearSolver_coprod [FiniteDimensional k (LinearMap.ker D)] (w : Fin h → V)
    (hw : LinearMap.range D ⊔ Submodule.span k (Set.range w) = ⊤) :
    ∃ n, n + Module.finrank k (V ⧸ LinearMap.range D) = Module.finrank k (LinearMap.ker D) + h ∧
      Nonempty (LinearSolver (D.coprod (Fintype.linearCombination k w)) n 0) := by
  obtain ⟨_, h1⟩ := finrank_ker_coprod w hw
  have : Subsingleton (V ⧸ LinearMap.range (D.coprod (Fintype.linearCombination k w))) :=
    Submodule.Quotient.subsingleton_iff.2
      (by rw [LinearMap.range_coprod, Fintype.range_linearCombination, hw])
  have h2 := exists_linearSolver (D.coprod (Fintype.linearCombination k w))
  rw [Module.finrank_zero_of_subsingleton (M := V ⧸ _)] at h2
  exact ⟨_, h1, h2⟩

namespace LinearSolver

/-- Vectors that span a complement of the image, as further unknowns of the equation: then it has a
solution for every right side. -/
def coprod (S : LinearSolver D n h) :
    LinearSolver (D.coprod (Fintype.linearCombination k S.coker)) n 0 where
  ker i := (S.ker i, 0)
  kerCoord i := S.kerCoord i ∘ₗ LinearMap.fst k U (Fin h → k)
  inv := (S.inv ∘ₗ (LinearMap.id - ∑ i, (S.cokerCoord i).smulRight (S.coker i))).prod
    (LinearMap.pi S.cokerCoord)
  coker := Fin.elim0
  cokerCoord := Fin.elim0
  kerCoord_ker := S.kerCoord_ker
  map_ker j := by simp [S.map_ker]
  eq_inv_add x := by
    have h1 (i : Fin h) : S.cokerCoord i (D x.1 + ∑ j, x.2 j • S.coker j) = x.2 i := by
      simp [S.cokerCoord_map, S.cokerCoord_coker]
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · have h2 := S.eq_inv_add x.1
      simpa [Fintype.linearCombination_apply, h1, Prod.fst_sum] using h2
    · have h2 := (h1 i).symm
      simpa [Fintype.linearCombination_apply, Prod.snd_sum] using h2
  cokerCoord_coker i := i.elim0
  cokerCoord_map i := i.elim0
  eq_map_inv_add v := by
    have h1 := S.eq_map_inv_add (v - ∑ i, S.cokerCoord i v • S.coker i)
    have h2 (i : Fin h) : S.cokerCoord i (v - ∑ i, S.cokerCoord i v • S.coker i) = 0 := by
      simp [S.cokerCoord_coker]
    simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at h1
    have h3 : (LinearMap.id - ∑ i, (S.cokerCoord i).smulRight (S.coker i) : V →ₗ[k] V) v =
        v - ∑ i, S.cokerCoord i v • S.coker i := by simp
    refine Eq.trans ?_ (add_zero _).symm
    rw [LinearMap.coprod_apply, Fintype.linearCombination_apply]
    exact (sub_add_cancel v (∑ i, S.cokerCoord i v • S.coker i)).symm.trans
      (congrArg (· + _) (h1.trans (congrArg (fun x ↦ D (S.inv x)) h3.symm)))

/-- An equation with further unknowns, over every algebra. -/
private theorem lTensor_coprod (w : Fin h → V) {A : CommAlgCat.{u} k}
    (u : A ⊗[k] (U × (Fin h → k))) :
    (D.coprod (Fintype.linearCombination k w)).lTensor A u =
      D.lTensor A ((LinearMap.fst k U (Fin h → k)).lTensor A u) +
        combine w fun t ↦ coord (LinearMap.proj t ∘ₗ LinearMap.snd k U (Fin h → k)) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [combine]
  | tmul a v =>
    simp [combine, tmul_add, tmul_sum, Fintype.linearCombination_apply, smul_tmul]
  | add x y hx hy =>
    rw [map_add, hx, hy]
    simp only [combine, map_add, add_tmul, Finset.sum_add_distrib]
    abel

/-- Elements with further unknowns are determined by their parts. -/
private theorem eq_add_combine {A : CommAlgCat.{u} k} (u : A ⊗[k] (U × (Fin h → k))) :
    u = (LinearMap.inl k U (Fin h → k)).lTensor A ((LinearMap.fst k U (Fin h → k)).lTensor A u) +
      combine (fun t ↦ (0, Pi.single t 1)) fun t ↦
        coord (LinearMap.proj t ∘ₗ LinearMap.snd k U (Fin h → k)) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [combine]
  | tmul a v =>
    have h1 : v = (v.1, 0) + ∑ t, v.2 t • ((0, Pi.single t 1) : U × (Fin h → k)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (funext fun t ↦ ?_)
      simp [Prod.snd_sum, Pi.single_apply]
    conv_lhs => rw [h1]
    simp [combine, tmul_add, tmul_sum, smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [combine, map_add, add_tmul, Finset.sum_add_distrib]
    abel

/-- The universal solution of an equation with further unknowns. -/
theorem exists_universal_parameters {w : Fin h → V}
    (S : LinearSolver (D.coprod (Fintype.linearCombination k w)) n 0) (B : CommAlgCat.{u} k)
    (c : B ⊗[k] V) :
    ∃ (B' : CommAlgCat.{u} k) (q : B ⟶ B') (y : Fin n → B') (u : B' ⊗[k] U) (b : Fin h → B'),
      IsFreeExtension q y ∧ D.lTensor B' u + combine w b = tensorMap V q c ∧
      ∀ (C : CommAlgCat.{u} k) (f : B ⟶ C) (u' : C ⊗[k] U) (b' : Fin h → C),
        D.lTensor C u' + combine w b' = tensorMap V f c →
          ∃! g : B' ⟶ C, q ≫ g = f ∧ tensorMap U g u = u' ∧ ∀ t, g (b t) = b' t := by
  obtain ⟨B', q, y, u, hfree, -, hu, huniv⟩ := S.exists_universal_solution B c fun i ↦ i.elim0
  refine ⟨B', q, y, _, _, hfree, (lTensor_coprod w u).symm.trans hu, fun C f u' b' h' ↦ ?_⟩
  let v : C ⊗[k] (U × (Fin h → k)) := (LinearMap.inl k U (Fin h → k)).lTensor C u' +
    combine (fun t ↦ (0, Pi.single t 1)) b'
  have hv₁ : (LinearMap.fst k U (Fin h → k)).lTensor C v = u' := by
    simp [v, combine, ← LinearMap.lTensor_comp_apply]
  have hv₂ (t : Fin h) : coord (LinearMap.proj t ∘ₗ LinearMap.snd k U (Fin h → k)) v = b' t := by
    have h1 : (LinearMap.proj t ∘ₗ LinearMap.snd k U (Fin h → k)) ∘ₗ LinearMap.inl k U _ = 0 :=
      LinearMap.ext fun x ↦ rfl
    rw [map_add, coord_combine (e := fun t ↦ LinearMap.proj t ∘ₗ LinearMap.snd k U (Fin h → k))
      fun i j ↦ Pi.single_apply j 1 i, coord, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply,
      h1, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero, zero_add]
  obtain ⟨g, ⟨hq, hg⟩, huniq⟩ := huniv C f v (by rw [lTensor_coprod, hv₁, funext hv₂, h'])
  refine ⟨g, ⟨hq, ?_, fun t ↦ ?_⟩, fun g' hg' ↦ huniq g' ⟨hg'.1, ?_⟩⟩
  · rw [tensorMap_lTensor, hg, hv₁]
  · rw [← coord_tensorMap, hg, hv₂]
  · rw [eq_add_combine (tensorMap _ g' u), ← tensorMap_lTensor, hg'.2.1]
    simp only [coord_tensorMap, hg'.2.2]
    rfl

end LinearSolver

end BunUnipotent
