/-
Sections of underived pullbacks.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.TensorValues
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpen

/-!
# Sections of underived pullbacks

For an equivariant morphism `φ` the sections of a module on `φ.base U` pull back to sections on
`U` of its underived pullback, semilinearly and compatibly with restriction.  With the functions
they give all sections: a section `x` and a function `y` of the bimodule make `x ⊗ y`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.pullTot`, `smul_pullTot_totRes`
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

variable (φ : Map X Y) (M : Y.Modules)

/-- The underived pullback. -/
abbrev pullModule : X.Modules :=
  (tensorWith φ.bimodule).obj M

theorem map_tensorMk (A : Y.Site) {B B' : X.Site} (g : B ⟶ B') (x : M.obj.obj A)
    (y : φ.homTo A B) :
    (pullModule φ M).obj.map g (tensorMk φ.bimodule M A B (x ⊗ₜ y)) =
      tensorMk φ.bimodule M A B' (x ⊗ₜ (φ.bimodule.obj (Opposite.op A)).obj.map g y) := by
  refine (ConcreteCategory.congr_hom (((tensorProj φ.bimodule).app M).hom.naturality g)
    (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A B (x ⊗ₜ y))).symm.trans ?_
  exact congrArg (((tensorProj φ.bimodule).app M).hom.app B')
    (familySum_map_incl (fun A => φ.bimodule.obj (Opposite.op A)) M A g x y)

open scoped Classical in
/-- Sections on `φ.base U` pulled back to `U`. -/
def pullTot (U : P) : Tot M (φ.base U) →ₗ[ℂ] Tot (pullModule φ M) U :=
  DirectSum.toModule ℂ ℤ _ fun e => totOf (pullModule φ M) U e ∘ₗ
    (((tensorProj φ.bimodule).app M).hom.app (⟨U, e⟩ : X.Site)).hom ∘ₗ BarOpen.gen φ U M e

theorem pullTot_totOf (U : P) (e : ℤ) (x : M.obj.obj (⟨φ.base U, e⟩ : Y.Site)) :
    pullTot φ M U (totOf M (φ.base U) e x) = totOf (pullModule φ M) U e
      (tensorMk φ.bimodule M ⟨φ.base U, e⟩ ⟨U, e⟩ (x ⊗ₜ BarOpen.one φ U e)) := by
  classical
  exact DirectSum.toModule_lof _ _ _

variable {U : P}

/-- **A function times a pulled back section is their tensor.** -/
theorem smul_pullTot_totRes {A : Y.Site} (h : A.pos ≤ φ.base U) {i : ℤ}
    (y : φ.homTo A (⟨U, i⟩ : X.Site)) (x : M.obj.obj A) :
    y.1 • pullTot φ M U (totRes M h (totOf M A.pos A.wt x)) =
      totOf (pullModule φ M) U i (tensorMk φ.bimodule M A ⟨U, i⟩ (x ⊗ₜ y)) := by
  have e₁ := BarOpen.totRes_totOf M h A.wt (show M.obj.obj (⟨A.pos, A.wt⟩ : Y.Site) from x)
  refine (congrArg (fun t => y.1 • pullTot φ M U t) e₁).trans ?_
  refine (congrArg (y.1 • ·) (pullTot_totOf φ M U A.wt _)).trans ?_
  refine (smul_totOf (show A.wt + (i - A.wt) = i by ring) y.2.1 _).trans ?_
  refine congrArg (totOf (pullModule φ M) U i) ?_
  refine (map_tensorMk φ M _ _ _ _).trans ?_
  refine (tensorMk_balanced φ.bimodule M (homComponent h A.wt A.wt 1) _ x _).symm.trans ?_
  refine congrArg (fun w : φ.homTo A (⟨U, i⟩ : X.Site) =>
    tensorMk φ.bimodule M A ⟨U, i⟩ (x ⊗ₜ w)) (Subtype.ext ?_)
  show φ.pullFun (homComponent h A.wt A.wt 1) U *
    Map.resMul (B := (⟨U, A.wt⟩ : X.Site)) (B' := (⟨U, i⟩ : X.Site)) _
      (BarOpen.one φ U A.wt).1 = y.1
  rw [φ.pullFun_of_le _ le_rfl, Y.res_self, BarOpen.one_res h, map_one, one_mul]
  refine (Map.resMul_apply (B := (⟨U, A.wt⟩ : X.Site)) (B' := (⟨U, i⟩ : X.Site)) _
    (le_refl U) _).trans ?_
  rw [X.res_self]
  exact one_mul _

theorem pullTot_smul (f : Y.ring (φ.base U)) (z : Tot M (φ.base U)) :
    pullTot φ M U (f • z) = φ.app U f • pullTot φ M U z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  | of e x =>
    induction f using piece_induction with
    | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
    | hpiece i a ha =>
      show pullTot φ M U (a • totOf M (φ.base U) e x) =
        φ.app U a • pullTot φ M U (totOf M (φ.base U) e x)
      let y : φ.homTo (⟨φ.base U, e⟩ : Y.Site) (⟨U, e + i⟩ : X.Site) :=
        ⟨φ.app U a, by rw [add_sub_cancel_left]; exact φ.app_mem_piece ha,
          fun hn => absurd le_rfl hn⟩
      have key := smul_pullTot_totRes φ M (A := (⟨φ.base U, e⟩ : Y.Site)) le_rfl y x
      rw [totRes_self] at key
      refine Eq.trans ?_ key.symm
      rw [smul_totOf rfl ha, pullTot_totOf]
      refine congrArg (totOf (pullModule φ M) U (e + i)) ?_
      refine (tensorMk_balanced φ.bimodule M _ _ x _).symm.trans ?_
      refine congrArg (fun w : φ.homTo (⟨φ.base U, e⟩ : Y.Site) (⟨U, e + i⟩ : X.Site) =>
        tensorMk φ.bimodule M _ ⟨U, e + i⟩ (x ⊗ₜ w)) (Subtype.ext ?_)
      show φ.pullFun _ U * 1 = φ.app U a
      rw [mul_one, φ.pullFun_of_le _ le_rfl, Y.res_self]
      rfl

theorem pullTot_totRes {U' : P} (h : U ≤ U') (z : Tot M (φ.base U)) :
    pullTot φ M U' (totRes M (φ.base_monotone h) z) =
      totRes (pullModule φ M) h (pullTot φ M U z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of e x =>
    let y : φ.homTo (⟨φ.base U, e⟩ : Y.Site) (⟨U', e⟩ : X.Site) :=
      ⟨1, by rw [sub_self]; exact one_mem_piece U', fun hn => absurd (φ.base_monotone h) hn⟩
    have key := smul_pullTot_totRes φ M (A := (⟨φ.base U, e⟩ : Y.Site)) (φ.base_monotone h) y x
    rw [show y.1 = 1 from rfl, one_smul] at key
    refine key.trans ?_
    show _ = totRes _ h (pullTot φ M U (totOf M (φ.base U) e x))
    rw [pullTot_totOf, BarOpen.totRes_totOf]
    refine congrArg (totOf (pullModule φ M) U' e) ?_
    refine Eq.trans ?_ (map_tensorMk φ M _ _ _ _).symm
    refine congrArg (fun w : φ.homTo (⟨φ.base U, e⟩ : Y.Site) (⟨U', e⟩ : X.Site) =>
      tensorMk φ.bimodule M _ ⟨U', e⟩ (x ⊗ₜ w)) (Subtype.ext ?_)
    show (1 : X.ring U') = Map.resMul (B := (⟨U, e⟩ : X.Site)) (B' := (⟨U', e⟩ : X.Site)) _ 1
    rw [Map.resMul_apply _ h, map_one, one_mul, BarOpen.one_res h]

theorem totMapLin_pullTot {M N : Y.Modules} (χ : M ⟶ N) (z : Tot M (φ.base U)) :
    totMapLin U ((tensorWith φ.bimodule).map χ) (pullTot φ M U z) =
      pullTot φ N U (totMapLin (φ.base U) χ z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of e x =>
    show totMapLin U _ (pullTot φ M U (totOf M (φ.base U) e x)) =
      pullTot φ N U (totMapLin (φ.base U) χ (totOf M (φ.base U) e x))
    rw [pullTot_totOf, totMapLin_totOf, totMapLin_totOf, pullTot_totOf]
    exact congrArg (totOf (pullModule φ N) U e) (tensorMk_map φ.bimodule χ _ _ x _)

end AlgebraicGeometry.GradedRingDiagram

end
