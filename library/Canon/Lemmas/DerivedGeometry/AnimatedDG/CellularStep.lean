import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellularStage

/-!
# The next stage of a lift along a cellular family

At a nondegenerate simplex and a variable the prescribed faces have a filler; the defect of its
face `0` is a multiple of the class plus a boundary, and these correct the value on the generator
and the filler. So a lift below a dimension extends to the next one.

* `DerivedGeometry.CellularPoints.exists_cellValue`: the values at one cell.
* `DerivedGeometry.CellularPoints.exists_succ`: the next stage.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum MvPolynomial
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  {p : K ⟶ nerve (PolynomialAlgebraCat k)} {R S : CommDGAlgCat.{u} k} {m : ℕ}
  {c : PointsFamily p (cycleAlgebra R)}
  {g : ∀ (r : ℕ) (_ : op ⦋m⦌ ⟶ op ⦋r⦌), r < m → (R ⟶ (tensorForms S).obj (op ⦋r⦌))}
  {s : (strictPoints p S).obj (op ⦋m + 1⦌)}

/-- The faces of a strict family. -/
abbrev familyFaces (s : (strictPoints p S).obj (op ⦋m + 1⦌)) :
    Fin (m + 2) → PointsFamily p (cycleAlgebra ((tensorForms S).obj (op ⦋m⦌))) :=
  fun j => (strictPoints p S).map (SimplexCategory.δ j).op s

omit [Algebra ℚ k] in
theorem isHorn_familyFaces {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (z : (diagramSource p σ).Ring)
    (v : Fin (m + 2)) :
    IsHorn (A := fstCyclesGroup S e) v fun j => (familyFaces s j).point σ z :=
  (isSphere_faces (A := fstCyclesGroup S e) (n := m)
    (DFunLike.coe (F := (diagramSource p σ).Ring →ₐ[k] biCycles S (op ⦋m + 1⦌) e)
      (PointsFamily.point s σ) z)).isHorn v

namespace CellularPoints

variable {hc : CellularPoints c} {N : ℕ}

/-- The correction of the value on a generator and the value at its simplex and variable. -/
theorem exists_cellValue (hs : ∀ (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m),
      (strictPoints p S).map θ (familyFaces s 0) = c.postcomp (cycleAlgebraMap (g r θ hr)))
    (A : PartialLift hc g (familyFaces s) N) (τ : K.nonDegenerate N)
    (i : Fin (diagramSource p τ.1).arity) :
    ∃ (b : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier)
      (v : biCycles S (op ⦋m + 1⦌) (op ⦋N⦌)),
      b ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (N : ℤ) ∧ boundaryRestriction S m b = 0 ∧
      ((tensorForms S).obj (op ⦋m⦌)).obj.d (A.y (hc.cell.symm ⟨N, τ, i⟩) - b) =
        hc.gens.extend A.y (R.obj.d (hc.gens.gen (hc.cell.symm ⟨N, τ, i⟩))) ∧
      (∀ j, j ≠ 0 → restrictFst (SimplexCategory.δ j).op (op ⦋N⦌) v =
        (familyFaces s j).point τ.1 (X i)) ∧
      (∀ (M : ℕ) (hM : M + 1 = N) (l : Fin (M + 2)),
        let θ : op ⦋N⦌ ⟶ op ⦋M⦌ := (SimplexCategory.δ l ≫ eqToHom (by rw [hM])).op
        restrictSnd (op ⦋m + 1⦌) θ v =
          ((A.family.value (K.map θ τ.1) (SSet.mem_skeleton _ _ (by omega))).comp
            (diagramTransition p θ τ.1)) (X i)) ∧
      (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋N⦌) v).1 =
        hc.gens.valuesHom A.y_mem (op ⦋N⦌) (c.point τ.1 (X i)).1 +
          classTerm ((tensorForms S).obj (op ⦋m⦌)) N b := by
  let T := (tensorForms S).obj (op ⦋m⦌)
  obtain ⟨γ, hγY, hγf⟩ := exists_point_horn_boundary (fun σ z => isHorn_familyFaces σ z 0)
    A.family A.horn τ
  have hy := A.y_mem
  have hd := A.d_y
  let y := A.y
  have hagree := fun {l : SimplexCategoryᵒᵖ} (σ : K.obj l) (hσ : σ ∈ (K.skeleton N).obj l) z =>
    hc.agree_of_variables A.y_mem A.family A.top σ hσ z
  let x := hc.cell.symm ⟨N, τ, i⟩
  have hx : hc.gens.degree x = N := by
    show hc.gens.degree _ = N
    rw [hc.degree_eq, Equiv.apply_symm_apply]
  let P := c.point τ.1 (X i)
  let v₀ := γ (X i)
  let e := restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋N⦌) v₀
  let D := e.1 - hc.gens.valuesHom hy (op ⦋N⦌) P.1
  let β := T.obj.d (y x) - hc.gens.extend y (R.obj.d (hc.gens.gen x))
  have hxd : R.obj.d (hc.gens.gen x) ∈ R.obj.deg ((N : ℤ) - 1) := by
    have := R.obj.d_mem (hc.gens.gen_mem x)
    rwa [hx] at this
  have hβ : β ∈ T.obj.deg ((N : ℤ) - 1) := by
    refine sub_mem ?_ (hc.gens.extend_mem_deg hy hxd)
    have := T.obj.d_mem (hy x)
    rwa [hx] at this
  have hdβ : T.obj.d β = 0 := by
    rw [map_sub, T.obj.d_d, zero_sub, ← hc.gens.extend_d hy (fun j hj => hd j (by omega)) hxd,
      R.obj.d_d, map_zero, neg_zero]
  have hfβ : boundaryRestriction S m β = 0 := by
    cases m with
    | zero => rfl
    | succ r =>
      refine funext fun j => ?_
      show ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom β = 0
      have hext : ∀ a, ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom
          (hc.gens.extend y a) = (g r (SimplexCategory.δ j).op r.lt_succ_self).hom.toAlgHom a :=
        fun a => by
          induction a using hc.gens.induction_on with
          | hone => rw [hc.gens.extend_one, map_one, map_one]
          | hzero => simp
          | hadd a a' e e' => simp [e, e']
          | hsmul t a e => simp [e]
          | hgen l a e => rw [hc.gens.extend_gen_mul hy, map_mul, map_mul, A.y_map r _ _ l, e]
      rw [map_sub, hext, ((tensorForms S).map (SimplexCategory.δ j).op).hom.map_d,
        A.y_map r _ r.lt_succ_self x,
        (g r (SimplexCategory.δ j).op r.lt_succ_self).hom.map_d, sub_self]
  have hD : D ∈ (biForms S (op ⦋m⦌) (op ⦋N⦌)).obj.deg 0 :=
    sub_mem e.2.1 (hc.gens.valuesHom_mem hy P.2.1)
  let w := P.1 + classTerm R N (hc.gens.gen x)
  have hw : formsCoefficients R N w ∈ LinearMap.range
      (LinearMap.rTensor (PolynomialForm k N) (hc.gens.below N).toSubmodule.subtype) := by
    rw [map_add, formsCoefficients_classTerm]
    exact hc.point_X_add_gen N τ i
  have hAP : hc.gens.valuesHom hy (op ⦋N⦌) P.1 =
      hc.gens.valuesHom hy (op ⦋N⦌) w - classTerm T N (y x) := by
    rw [map_add, hc.gens.valuesHom_classTerm, hc.gens.extend_gen hy, add_sub_cancel_right]
  have hdD : (biForms S (op ⦋m⦌) (op ⦋N⦌)).obj.d D = classTerm T N β := by
    rw [map_sub, e.2.2, hAP, map_sub, d_classTerm, ← hc.gens.valuesHom_d hy hd hw, map_add,
      P.2.2, zero_add, d_classTerm, hc.gens.valuesHom_classTerm, zero_sub, neg_sub, map_sub]
  have hrel : IsRelative D := by
    constructor
    · cases m with
      | zero => simp [boundaryRestriction]
      | succ r =>
        refine rTensor_boundaryRestriction_eq_zero_iff.2 fun j => ?_
        let δj := (SimplexCategory.δ j : ⦋r⦌ ⟶ ⦋r + 1⦌).op
        let δ₀ := (SimplexCategory.δ (0 : Fin (r + 2))).op
        have e₁ : restrictFst δj (op ⦋N⦌) e =
            restrictFst δ₀ (op ⦋N⦌)
              (restrictFst (SimplexCategory.δ j.succ).op (op ⦋N⦌) v₀) := by
          rw [← restrictFst_comp, ← restrictFst_comp]
          exact congrArg (fun θ => restrictFst θ (op ⦋N⦌) v₀)
            (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (Fin.zero_le j))).symm
        have e₂ : (strictPoints p S).map δ₀ (familyFaces s j.succ) =
            c.postcomp (cycleAlgebraMap (g r δj r.lt_succ_self)) := by
          refine Eq.trans ?_ (hs r δj r.lt_succ_self)
          rw [familyFaces, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
          exact congrArg (fun θ => (strictPoints p S).map θ s)
            (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (Fin.zero_le j)))
        have e₃ := congrArg (fun d : PointsFamily p
            (cycleAlgebra ((tensorForms S).obj (op ⦋r⦌))) => (d.point τ.1 (X i)).1) e₂
        rw [map_sub, sub_eq_zero]
        refine (congrArg Subtype.val e₁).trans ((congrArg
          (fun v => (restrictFst δ₀ (op ⦋N⦌) v).1)
          (AlgHom.congr_fun (hγY j.succ (Fin.succ_ne_zero j)) (X i))).trans (e₃.trans ?_))
        exact (hc.gens.tensorFormsHom_valuesHom hy (A.y_map r δj r.lt_succ_self) P.1).symm
    · cases N with
      | zero => trivial
      | succ M =>
        refine hasNoFaces_biForms_iff.2 fun l => ?_
        let θ := (SimplexCategory.δ l : ⦋M⦌ ⟶ ⦋M + 1⦌).op
        have hmem : K.map θ τ.1 ∈ (K.skeleton (M + 1)).obj _ :=
          SSet.mem_skeleton _ _ (Nat.lt_succ_self M)
        have e₁ : restrictSnd (op ⦋m⦌) θ e =
            restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋M⦌)
              ((A.family.value (K.map θ τ.1) hmem).comp (diagramTransition p θ τ.1) (X i)) :=
          (restrictFst_restrictSnd _ θ v₀).symm.trans (congrArg _
            (AlgHom.congr_fun (hγf θ hmem) (X i)))
        rw [map_sub, sub_eq_zero]
        refine (congrArg Subtype.val e₁).trans ((hagree _ hmem _).trans ?_)
        refine (congrArg (fun v : (cycleAlgebra R).obj (op ⦋M⦌) =>
          hc.gens.valuesHom hy (op ⦋M⦌) v.1)
            (AlgHom.congr_fun (c.map_point θ τ.1) (X i))).symm.trans ?_
        exact (hc.gens.valuesHom_map hy θ P.1).symm
  obtain ⟨b, v, hb, hfb, hdb, hv, hvrel, hDv⟩ :=
    exists_class_correction hβ hfβ hdβ hD hrel hdD
  obtain ⟨V, hV, hVfst, hVsnd⟩ := exists_relative_extension hv hvrel
  let B' := biForms S (op ⦋m + 1⦌) (op ⦋N⦌)
  let dV : biCycles S (op ⦋m + 1⦌) (op ⦋N⦌) :=
    ⟨B'.obj.d V, by simpa using B'.obj.d_mem hV, B'.obj.d_d V⟩
  refine ⟨b, v₀ - dV, hb, hfb, ?_, fun j hj => ?_, fun M hM l => ?_, ?_⟩
  · rw [map_sub, hdb]
    exact sub_sub_cancel _ _
  · refine (map_sub _ _ _).trans ?_
    rw [show restrictFst (SimplexCategory.δ j).op (op ⦋N⦌) dV = 0 from Subtype.ext (by
      show ((tensorFormsHom _).app _).hom.toAlgHom (B'.obj.d V) = 0
      rw [((tensorFormsHom _).app _).hom.map_d, hVfst j, if_neg hj, map_zero]), sub_zero]
    exact AlgHom.congr_fun (hγY j hj) (X i)
  · subst hM
    refine (map_sub _ _ _).trans ?_
    simp only [eqToHom_refl, Category.comp_id]
    rw [show restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ l).op dV = 0 from Subtype.ext (by
      show ((tensorForms _).map _).hom.toAlgHom (B'.obj.d V) = 0
      rw [((tensorForms _).map _).hom.map_d, hasNoFaces_biForms_iff.1 hVsnd l,
        map_zero]), sub_zero]
    exact AlgHom.congr_fun (hγf _ _) (X i)
  · refine (congrArg Subtype.val
      (map_sub (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋N⦌)) v₀ dV)).trans ?_
    show e.1 - ((tensorFormsHom _).app _).hom.toAlgHom (B'.obj.d V) = _
    rw [((tensorFormsHom _).app _).hom.map_d, hVfst 0, if_pos rfl,
      ← sub_add_cancel e.1 (hc.gens.valuesHom hy (op ⦋N⦌) P.1), show e.1 - _ = _ from hDv]
    abel

/-- **A lift below a dimension extends to the next one.** -/
theorem exists_succ (hs : ∀ (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m),
      (strictPoints p S).map θ (familyFaces s 0) = c.postcomp (cycleAlgebraMap (g r θ hr)))
    (A : PartialLift hc g (familyFaces s) N) :
    ∃ A' : PartialLift hc g (familyFaces s) (N + 1),
      (∀ i, hc.gens.degree i < N → A'.y i = A.y i) ∧
      PointsFamilyOn.mono (K.skeleton.monotone (Nat.le_succ N)) A'.family = A.family := by
  classical
  let T := (tensorForms S).obj (op ⦋m⦌)
  let y := A.y
  let f := A.family
  have hy := A.y_mem
  choose b v hb hfb hdb hvY hvγ hv₀ using
    fun q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity =>
      exists_cellValue hs A q.1 q.2
  let shift : hc.gens.Index → T.obj.carrier := fun x =>
    Function.extend (fun q => (⟨N, q⟩ : Σ n : ℕ, Σ τ : K.nonDegenerate n,
      Fin (diagramSource p τ.1).arity)) b 0 (hc.cell x)
  let y' : hc.gens.Index → T.obj.carrier := fun x => y x - shift x
  have hshift : ∀ q, shift (hc.cell.symm ⟨N, q⟩) = b q := fun q => by
    simp only [shift, Equiv.apply_symm_apply]
    exact Function.Injective.extend_apply
      (f := fun q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity =>
        (⟨N, q⟩ : Σ n : ℕ, Σ τ : K.nonDegenerate n, Fin (diagramSource p τ.1).arity))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2) b 0 q
  have hcases : ∀ x, shift x = 0 ∧ hc.gens.degree x ≠ N ∨
      ∃ q, x = hc.cell.symm ⟨N, q⟩ ∧ hc.gens.degree x = N := fun x => by
    obtain ⟨⟨n, q⟩, rfl⟩ := hc.cell.symm.surjective x
    have hn : hc.gens.degree (hc.cell.symm ⟨n, q⟩) = n := by
      show hc.gens.degree _ = n
      rw [hc.degree_eq, Equiv.apply_symm_apply]
    by_cases h : n = N
    · subst h
      exact .inr ⟨q, rfl, hn⟩
    · refine .inl ⟨?_, by omega⟩
      simp only [shift, Equiv.apply_symm_apply]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨q', hq'⟩
      exact h (congrArg Sigma.fst hq').symm
  have hlow : ∀ x, hc.gens.degree x < N → y' x = y x := fun x hx => by
    rcases hcases x with ⟨h, -⟩ | ⟨q, -, h⟩
    · simp [y', h]
    · omega
  have hy' : ∀ x, y' x ∈ T.obj.deg (hc.gens.degree x : ℤ) := fun x => by
    refine sub_mem (hy x) ?_
    rcases hcases x with ⟨h, -⟩ | ⟨q, rfl, h⟩
    · rw [h]; exact zero_mem _
    · rw [hshift, h]; exact hb q
  let val (τ : K.nonDegenerate N) : (diagramSource p τ.1).Ring →ₐ[k]
      biCycles S (op ⦋m + 1⦌) (op ⦋N⦌) := aeval fun i => v ⟨τ, i⟩
  obtain ⟨f', hf', hval⟩ := PointsFamilyOn.exists_extension f val fun τ {l} θ h => by
    refine f.map_comp_of_faces τ _ (fun M hM l => algHom_ext fun i => ?_) θ h
    exact (congrArg (restrictSnd _ _) (aeval_X _ i)).trans (hvγ ⟨τ, i⟩ M hM l)
  refine ⟨⟨y', hy', fun r θ hr x => ?_, fun x hx => ?_, f', fun j hj => ?_,
    fun n hn τ i => ?_⟩, hlow, hf'⟩
  · rcases hcases x with ⟨h, -⟩ | ⟨q, rfl, -⟩
    · simp only [y', h, sub_zero]; exact A.y_map r θ hr x
    · rw [map_sub, hshift, map_eq_zero_of_boundaryRestriction (hfb q) θ hr, sub_zero]
      exact A.y_map r θ hr _
  · have hcongr : hc.gens.extend y' (R.obj.d (hc.gens.gen x)) =
        hc.gens.extend y (R.obj.d (hc.gens.gen x)) :=
      hc.gens.extend_congr hy' hy (fun j hj => hlow j (by omega)) (R.obj.d_mem (hc.gens.gen_mem x))
    rw [hcongr]
    rcases hcases x with ⟨h, hne⟩ | ⟨q, rfl, -⟩
    · simp only [y', h, sub_zero]; exact A.d_y x (by omega)
    · show T.obj.d (y _ - shift _) = _
      rw [hshift]; exact hdb q
  · refine PointsFamilyOn.ext_skeleton ?_ fun τ => algHom_ext fun i => ?_
    · exact (congrArg (PointsFamily.postcomp (facesCycleMap S j)) hf').trans (A.horn j hj)
    · show restrictFst (SimplexCategory.δ j).op (op ⦋N⦌) (f'.value τ.1 _ (X i)) = _
      rw [hval τ]
      exact (congrArg _ (aeval_X _ i)).trans (hvY ⟨τ, i⟩ j hj)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
    · rw [show f'.value τ.1 (SSet.mem_skeleton _ _ hn) = f.value τ.1 (SSet.mem_skeleton _ _ h)
        from congrArg (fun d => PointsFamilyOn.value d τ.1 (SSet.mem_skeleton _ _ h)) hf',
        A.top n h]
      exact hc.gens.valuesHom_congr hy hy' (fun j hj => (hlow j (by omega)).symm)
        (hc.point_X_mem_below n τ i)
    · rw [hval τ]
      refine (congrArg (fun z => (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op _ z).1)
        (aeval_X _ i)).trans ((hv₀ ⟨τ, i⟩).trans ?_)
      have hw : formsCoefficients R n ((c.point τ.1 (X i)).1 +
          classTerm R n (hc.gens.gen (hc.cell.symm ⟨n, τ, i⟩))) ∈ LinearMap.range
            (LinearMap.rTensor (PolynomialForm k n) (hc.gens.below n).toSubmodule.subtype) := by
        rw [map_add, formsCoefficients_classTerm]
        exact hc.point_X_add_gen n τ i
      have e := hc.gens.valuesHom_congr hy hy' (fun j hj => (hlow j hj).symm) hw
      rw [map_add, map_add, hc.gens.valuesHom_classTerm, hc.gens.valuesHom_classTerm,
        hc.gens.extend_gen hy, hc.gens.extend_gen hy', map_sub, hshift] at e
      linear_combination (norm := abel) e

end CellularPoints

end DerivedGeometry
