import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationPathObject

/-!
# Homotopy inverses of quasi-isomorphisms of semifree modules

A quasi-isomorphism of semifree modules has an inverse up to chain homotopy, and a chain homotopy
gives a one-simplex of maps: a map into the forms on the interval with coefficients.

## Main definitions and results

* `DerivedGeometry.DGModule.exists_homotopy_inverse`: the inverse.
* `DerivedGeometry.DGModule.exists_interval_of_homotopy`: the one-simplex of a chain homotopy.
* `DerivedGeometry.DGModule.exists_interval_inverse`: the two together.
-/

universe u v

open CategoryTheory Opposite Simplicial DirectSum

namespace DerivedGeometry.DGModule

section Inverse

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}

/-- A map of modules, as a cycle of degree zero in the complex of maps. -/
def toHomCycle (f : M ⟶ N) : homCycles M N 0 :=
  ⟨f.toLinearMap.toAddMonoidHom, ⟨fun hx => by rw [add_zero]; exact f.map_mem hx,
    fun _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact f.toLinearMap.map_smul _ x⟩, AddMonoidHom.ext fun x => by
        show N.d (f.toLinearMap x) -
          ((0 : ℤ).negOnePow : ℤ) • f.toLinearMap (M.d x) = 0
        rw [Int.negOnePow_zero, Units.val_one, one_smul, f.map_d, sub_self]⟩

/-- A cycle of degree zero comes from a map of modules. -/
theorem exists_toHomCycle {g : M.carrier →+ N.carrier} (hg : g ∈ gradedHom M N 0)
    (hd : homD M N 0 g = 0) : ∃ f : M ⟶ N, ∀ x, f.toLinearMap x = g x := by
  refine ⟨{ toLinearMap := { toFun := g, map_add' := map_add g, map_smul' := fun a x => ?_ }
            map_mem := fun {n x} hx => by simpa using hg.1 hx
            map_d := fun x => ?_ }, fun _ => rfl⟩
  · induction a using DirectSum.Decomposition.inductionOn A.deg with
    | zero => rw [map_zero, zero_smul, zero_smul, map_zero]
    | add a b ha hb =>
      rw [map_add, add_smul, add_smul, map_add]
      exact congrArg₂ (· + ·) ha hb
    | @homogeneous n a =>
      have h := hg.2 a.2 x
      rwa [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  · have h : N.d (g x) - ((0 : ℤ).negOnePow : ℤ) • g (M.d x) = 0 := DFunLike.congr_fun hd x
    rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
    exact h.symm

end Inverse

section Semifree

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}

/-- A quasi-isomorphism of semifree modules has an inverse up to chain homotopy. -/
theorem exists_homotopy_inverse {f : M.toDGModule ⟶ N.toDGModule}
    (hf : quasiIsomorphisms A f) :
    ∃ g : N.toDGModule ⟶ M.toDGModule,
      (∃ h ∈ gradedHom M.toDGModule M.toDGModule 1, ∀ x,
        (f ≫ g).toLinearMap x - x = M.toDGModule.d (h x) + h (M.toDGModule.d x)) ∧
      ∃ h ∈ gradedHom N.toDGModule N.toDGModule 1, ∀ x,
        (g ≫ f).toLinearMap x - x = N.toDGModule.d (h x) + h (N.toDGModule.d x) := by
  have hp : IsQuasiIsoMap (toHomCycle f) :=
    isQuasiIsoMap_of_homology _ (fun n => (hf n).1) fun n => (hf n).2
  let p : homCycles M.toDGModule N.toDGModule 0 := toHomCycle f
  obtain ⟨g₀, hg₀, h₁, hh₁, hdg₀, hdh₁⟩ := N.exists_lift_homotopy (n := -1) (p := p) (a := 0)
    (b := (toHomCycle (𝟙 N.toDGModule)).1) (fun i => hp _)
    (by rw [show (-1 : ℤ) + 1 = 0 by norm_num]; exact (toHomCycle (𝟙 N.toDGModule)).2.1)
    (by
      rw [show (-1 : ℤ) + 1 = 0 by norm_num,
        show homD N.toDGModule N.toDGModule 0 (toHomCycle (𝟙 N.toDGModule)).1 = 0 from
          (toHomCycle (𝟙 N.toDGModule)).2.2]
      exact (AddMonoidHom.comp_zero _).symm)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at hg₀ hh₁ hdg₀ hdh₁
  rw [zero_add] at hh₁ hdh₁
  obtain ⟨g, hg⟩ := exists_toHomCycle hg₀ hdg₀
  have e₁ : ∀ x, (g ≫ f).toLinearMap x - x = N.toDGModule.d (h₁ x) + h₁ (N.toDGModule.d x) := by
    intro x
    have h : N.toDGModule.d (h₁ x) - ((1 : ℤ).negOnePow : ℤ) • h₁ (N.toDGModule.d x) =
        f.toLinearMap (g₀ x) - x := DFunLike.congr_fun hdh₁ x
    rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add] at h
    rw [h, comp_apply, hg]
  let b : M.toDGModule.carrier →+ N.toDGModule.carrier := h₁.comp f.toLinearMap.toAddMonoidHom
  have hb : b ∈ gradedHom M.toDGModule N.toDGModule 1 := by
    have := comp_mem_gradedHom hh₁ (toHomCycle f).2.1
    rwa [zero_add] at this
  obtain ⟨h₂, hh₂, -, -, hdh₂, -⟩ := M.exists_lift_homotopy (n := 0) (p := p)
    (a := toHomCycle (f ≫ g - 𝟙 M.toDGModule)) (b := b) (fun i => hp _)
    (by rw [zero_add]; exact hb)
    (by
      rw [zero_add]
      refine AddMonoidHom.ext fun x => ?_
      show N.toDGModule.d (h₁ (f.toLinearMap x)) -
        ((1 : ℤ).negOnePow : ℤ) • h₁ (f.toLinearMap (M.toDGModule.d x)) =
          f.toLinearMap ((f ≫ g - 𝟙 M.toDGModule).toLinearMap x)
      rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add,
        f.map_d, ← e₁, sub_apply, map_sub]
      rfl)
  rw [zero_add] at hh₂ hdh₂
  refine ⟨g, ⟨h₂, hh₂, fun x => ?_⟩, h₁, hh₁, e₁⟩
  have h : M.toDGModule.d (h₂ x) - ((1 : ℤ).negOnePow : ℤ) • h₂ (M.toDGModule.d x) =
      (f ≫ g - 𝟙 M.toDGModule).toLinearMap x := DFunLike.congr_fun hdh₂ x
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add] at h
  rw [h, sub_apply, id_apply]

end Semifree

section Interval

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The coordinate of the second vertex of the interval, in `R ⊗ Ω(Δ¹)`. -/
noncomputable def intervalCoordinate (R : CommDGAlgCat.{u} k) : (levelAlg R (op ⦋1⦌)).carrier :=
  ((formsIncl R).app (op ⦋1⦌)).hom.toAlgHom
    (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (PolynomialForm.vertexCoordinate 1))

/-- The coordinate has degree zero. -/
theorem intervalCoordinate_mem : intervalCoordinate R ∈ (levelAlg R (op ⦋1⦌)).deg 0 := by
  refine ((formsIncl R).app (op ⦋1⦌)).hom.map_mem ?_
  have h := PolynomialForm.coordinateMul_mem_deg (k := k) (m := 1) 1
    (PolynomialForm.deg_one_mem (k := k) (m := 1))
  rwa [PolynomialForm.coordinateMul_apply, mul_one] at h

/-- The coordinate at a face. -/
theorem intervalCoordinate_face (j : Fin 2) :
    (levelAlgMap R (SimplexCategory.δ j).op).toAlgHom (intervalCoordinate R) =
      if j = 0 then 1 else 0 := by
  refine (congrArg (fun q : (polynomialForms k).obj (op ⦋1⦌) ⟶ (tensorForms R).obj (op ⦋0⦌) =>
    q.hom.toAlgHom (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
      (PolynomialForm.vertexCoordinate 1))) ((formsIncl R).naturality (SimplexCategory.δ j).op)).symm.trans ?_
  show ((formsIncl R).app (op ⦋0⦌)).hom.toAlgHom (PolynomialForm.pullback (k := k) j.succAbove
    (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
      (PolynomialForm.vertexCoordinate 1))) = _
  rw [PolynomialForm.pullback_algebraMap]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [if_pos rfl]
    have h : (1 : Fin 2) = (0 : Fin 2).succAbove (0 : Fin 1) := rfl
    rw [h]
    have h₂ := PolynomialForm.coordinateMap_succAbove (k := k) (m := 0) (0 : Fin 2) (0 : Fin 1)
    have h₀ : PolynomialForm.vertexCoordinate (k := k) (0 : Fin 1) = 1 := by
      have := PolynomialForm.sum_vertexCoordinate (k := k) (m := 0)
      rwa [Fin.sum_univ_one] at this
    refine (congrArg (fun z : PolynomialForm k 0 => ((formsIncl R).app (op ⦋0⦌)).hom.toAlgHom z)
      ((congrArg (algebraMap (MvPolynomial (Fin 0) k) (PolynomialForm k 0))
        (h₂.trans h₀)).trans (map_one _))).trans (map_one _)
  · rw [if_neg (by decide)]
    refine (congrArg (fun z : PolynomialForm k 0 => ((formsIncl R).app (op ⦋0⦌)).hom.toAlgHom z)
      ((congrArg (algebraMap (MvPolynomial (Fin 0) k) (PolynomialForm k 0))
        (PolynomialForm.coordinateMap_succAbove_self (k := k) (m := 0) (1 : Fin 2))).trans
          (map_zero _))).trans (map_zero _)

variable {M : DGModule R.obj} {N : SemifreeModule R.obj}

/-- A chain homotopy gives a map into the forms on the interval with coefficients, with the two
maps at the ends. -/
theorem exists_interval_of_homotopy (f₀ f₁ : M ⟶ N.toDGModule)
    {h : M.carrier →+ N.toDGModule.carrier} (hh : h ∈ gradedHom M N.toDGModule 1)
    (hd : ∀ x, f₁.toLinearMap x - f₀.toLinearMap x = N.toDGModule.d (h x) + h (M.d x)) :
    ∃ H : M ⟶ levelModule N (op ⦋1⦌),
      H ≫ levelModuleMap N (SimplexCategory.δ (1 : Fin 2)).op = f₀ ≫ constantsMap N (op ⦋0⦌) ∧
      H ≫ levelModuleMap N (SimplexCategory.δ (0 : Fin 2)).op = f₁ ≫ constantsMap N (op ⦋0⦌) := by
  let L := (levelMod N (op ⦋1⦌)).toDGModule
  let c := ((constIncl R).app (op ⦋1⦌)).hom
  let I : N.toDGModule.carrier →+ L.carrier :=
    (constantsMap N (op ⦋1⦌)).toLinearMap.toAddMonoidHom
  let T := intervalCoordinate R
  have hT : T ∈ (levelAlg R (op ⦋1⦌)).deg 0 := intervalCoordinate_mem
  have hdT : (levelAlg R (op ⦋1⦌)).d T ∈ (levelAlg R (op ⦋1⦌)).deg (-1) := by
    simpa using (levelAlg R (op ⦋1⦌)).d_mem hT
  let u := f₁ - f₀
  have hI : ∀ (a : R.obj.carrier) y, I (a • y) = c.toAlgHom a • I y := fun a y =>
    N.toBaseChange_smul _ a y
  have hId : ∀ y, I (N.toDGModule.d y) = L.d (I y) := fun y => N.toBaseChange_d _ y
  let H₀ : M.carrier →+ L.carrier :=
    I.comp f₀.toLinearMap.toAddMonoidHom +
      (smulAddHom _ L.carrier T).comp (I.comp u.toLinearMap.toAddMonoidHom) +
      (smulAddHom _ L.carrier ((levelAlg R (op ⦋1⦌)).d T)).comp (I.comp h)
  have hH₀ : ∀ x, H₀ x = I (f₀.toLinearMap x) + T • I (u.toLinearMap x) +
      (levelAlg R (op ⦋1⦌)).d T • I (h x) := fun _ => rfl
  have hsmul : ∀ (a : R.obj.carrier) x, H₀ (a • x) = c.toAlgHom a • H₀ x := by
    intro a x
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
    | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
    | @homogeneous n a =>
      rw [hH₀, hH₀, f₀.toLinearMap.map_smul, u.toLinearMap.map_smul, hI, hI, hh.2 a.2 x, map_zsmul, hI, smul_add, smul_add,
        smul_comm _ (((1 : ℤ) * n).negOnePow : ℤ), smul_smul, smul_smul, smul_smul, smul_smul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (· • I (u.toLinearMap x)) ?_)) ?_
      · have hc := ((tensorForms R).obj (op ⦋1⦌)).property hT (c.map_mem a.2)
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hc
        exact hc
      · have hc := ((tensorForms R).obj (op ⦋1⦌)).property (c.map_mem a.2) hdT
        rw [hc, smul_assoc, show (n * -1).negOnePow = ((1 : ℤ) * n).negOnePow by
          rw [mul_neg_one, Int.negOnePow_neg, one_mul]]
  have hmem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → H₀ x ∈ L.deg n := by
    intro n x hx
    rw [hH₀]
    refine add_mem (add_mem ((constantsMap N _).map_mem (f₀.map_mem hx)) ?_) ?_
    · have := L.smul_mem hT ((constantsMap N (op ⦋1⦌)).map_mem (u.map_mem hx))
      rwa [zero_add] at this
    · have := L.smul_mem hdT ((constantsMap N (op ⦋1⦌)).map_mem (hh.1 hx))
      rwa [show (-1 : ℤ) + (n + 1) = n by ring] at this
  have hcomm : ∀ x, H₀ (M.d x) = L.d (H₀ x) := by
    intro x
    rw [hH₀, hH₀, map_add, map_add, ← hId, L.d_smul _ hT, L.d_smul _ hdT, ← hId, ← hId,
      (levelAlg R (op ⦋1⦌)).d_d, zero_smul, zero_add, ← u.map_d, ← f₀.map_d,
      Int.negOnePow_zero, Units.val_one, one_smul, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_neg, Units.val_one, neg_smul, one_smul]
    have hu : u.toLinearMap x = N.toDGModule.d (h x) + h (M.d x) := hd x
    rw [hu, map_add, smul_add]
    abel
  refine ⟨{ toLinearMap := { toFun := H₀, map_add' := map_add H₀, map_smul' := hsmul }
            map_mem := hmem
            map_d := hcomm }, ?_, ?_⟩
  all_goals
    refine hom_ext fun x => ?_
  · show restrictLevel _ N (H₀ x) = (constantsMap N (op ⦋0⦌)).toLinearMap (f₀.toLinearMap x)
    rw [hH₀, map_add, map_add, N.baseChangeMap_smul, N.baseChangeMap_smul,
      DGAlgCat.Hom.map_d, intervalCoordinate_face, if_neg (by decide), map_zero, zero_smul,
      zero_smul, add_zero, add_zero]
    exact congrArg (fun g : N.toDGModule ⟶ _ => g.toLinearMap (f₀.toLinearMap x))
      (constantsMap_levelModuleMap N _)
  · show restrictLevel _ N (H₀ x) = (constantsMap N (op ⦋0⦌)).toLinearMap (f₁.toLinearMap x)
    rw [hH₀, map_add, map_add, N.baseChangeMap_smul, N.baseChangeMap_smul,
      DGAlgCat.Hom.map_d, intervalCoordinate_face, if_pos rfl, DGAlgCat.d_unit, one_smul,
      zero_smul, add_zero, ← map_add, ← map_add]
    refine (congrArg (fun y => restrictLevel _ N (I y)) ?_).trans
      (congrArg (fun g : N.toDGModule ⟶ _ => g.toLinearMap (f₁.toLinearMap x))
        (constantsMap_levelModuleMap N _))
    exact add_sub_cancel _ _

/-- A quasi-isomorphism of semifree modules has an inverse up to one-simplices of maps. -/
theorem exists_interval_inverse {M N : SemifreeModule R.obj} {f : M.toDGModule ⟶ N.toDGModule}
    (hf : quasiIsomorphisms R.obj f) :
    ∃ g : N.toDGModule ⟶ M.toDGModule,
      (∃ H : M.toDGModule ⟶ levelModule M (op ⦋1⦌),
        H ≫ levelModuleMap M (SimplexCategory.δ (1 : Fin 2)).op = constantsMap M (op ⦋0⦌) ∧
        H ≫ levelModuleMap M (SimplexCategory.δ (0 : Fin 2)).op =
          (f ≫ g) ≫ constantsMap M (op ⦋0⦌)) ∧
      ∃ H : N.toDGModule ⟶ levelModule N (op ⦋1⦌),
        H ≫ levelModuleMap N (SimplexCategory.δ (1 : Fin 2)).op = constantsMap N (op ⦋0⦌) ∧
        H ≫ levelModuleMap N (SimplexCategory.δ (0 : Fin 2)).op =
          (g ≫ f) ≫ constantsMap N (op ⦋0⦌) := by
  obtain ⟨g, ⟨h₁, hh₁, e₁⟩, h₂, hh₂, e₂⟩ := exists_homotopy_inverse hf
  obtain ⟨H₁, a₁, b₁⟩ := exists_interval_of_homotopy (𝟙 _) (f ≫ g) hh₁ e₁
  obtain ⟨H₂, a₂, b₂⟩ := exists_interval_of_homotopy (𝟙 _) (g ≫ f) hh₂ e₂
  exact ⟨g, ⟨H₁, a₁.trans (Category.id_comp _), b₁⟩, H₂, a₂.trans (Category.id_comp _), b₂⟩

end Interval

end DerivedGeometry.DGModule
