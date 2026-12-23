/-
Cells whose boundary is moved along a homotopy.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.Detection
import Canon.Lemmas.FusionFieldTheory.RotationSphere.FibreFamily

/-!
# Evaluation on cells with a homotopy of their boundaries

An evaluation `e : W × S ⟶ E` on cells whose boundaries are only homotopic, along values
`h : W × (S × I) ⟶ B`, to those of a restriction gives an evaluation on cells with a moving
boundary, for which the boundaries agree exactly. A point of the homotopy fibre evaluated at one
parameter is then a cell with fixed end.

* `FusionFieldTheory.RotationSphere.whiskerLeft_pair`: evaluation at moved parameters.
* `FusionFieldTheory.RotationSphere.rimCell`: the evaluation with moving boundary.
* `FusionFieldTheory.RotationSphere.rimCell_app_eq`: it follows exchanges of cells.
* `FusionFieldTheory.RotationSphere.fixedEndEvaluation`: the fibre at one parameter.
* `FusionFieldTheory.RotationSphere.fixedEndEvaluation_incl`: its cells in the family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.RotationSphere

section Pairing

variable {D : Type} [SmallCategory D] {F F' C : D ⥤ SSet.{u}} {S S' : SSet.{u}}

/-- Evaluation along a pairing at moved parameters is evaluation along the moved pairing. -/
theorem whiskerLeft_pair (κ : S' ⟶ S) (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (ι' : ∀ d, F.obj d ⊗ S' ⟶ F'.obj d)
    (hι' : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S' ≫ ι' d' = ι' d ≫ F'.map f)
    (h : ∀ d, F.obj d ◁ κ ≫ ι d = ι' d) :
    coherentNat F' C ◁ κ ≫ coherentNat.pair ι hι C = coherentNat.pair ι' hι' C := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  have t : pairTwist S Δ[n] (ι σ.left) (SSet.yonedaEquiv.symm (κ.app c x.2)) =
      pairTwist S' Δ[n] (ι' σ.left) (SSet.yonedaEquiv.symm x.2) := by
    refine NatTrans.ext (funext fun k => ?_)
    ext y
    refine Prod.ext ?_ rfl
    refine Eq.trans (congrArg (fun v => (ι σ.left).app k (y.1, v))
      (NatTrans.naturality_apply κ (SSet.stdSimplex.objEquiv y.2.2).op x.2).symm) ?_
    exact congrArg (fun ψ : _ ⊗ S' ⟶ F'.obj σ.left =>
      ψ.app k (y.1, (SSet.yonedaEquiv.symm x.2).app k y.2.2)) (h σ.left)
  exact congrArg (· ≫ x.1.1 n σ) t

end Pairing

variable {W R E B S : SSet.{u}}

section Rim

variable (h : W ⊗ (S ⊗ Δ[1]) ⟶ B)

/-- The paths of values along a homotopy of parameters. -/
def rimPath : W ⊗ S ⟶ pathSpace B :=
  MonoidalClosed.curry
    (lift (snd Δ[1] (W ⊗ S) ≫ fst W S) (lift (snd Δ[1] (W ⊗ S) ≫ snd W S) (fst Δ[1] _)) ≫ h)

/-- The ends of the paths are the values at the ends. -/
theorem rimPath_ev (i : Fin 2) :
    rimPath h ≫ pathSpace.ev B i =
      W ◁ lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h := by
  rw [pathSpace.comp_ev, rimPath, MonoidalClosed.uncurry_curry, ← Category.assoc]
  congr 1

/-- The value of a path at a time is the value there. -/
theorem rimPath_app_app {n c : SimplexCategoryᵒᵖ} (w : W.obj n) (s : S.obj n) (b : n ⟶ c)
    (t : (Δ[1] : SSet.{u}).obj c) :
    ((rimPath h).app n (w, s)).app c b t = h.app c (W.map b w, (S.map b s, t)) :=
  rfl

variable (q : W ⟶ R) (e : W ⊗ S ⟶ E) (p : R ⊗ S ⟶ B) (bd : E ⟶ B)
  (h₀ : W ◁ SSet.ι₀ ≫ h = e ≫ bd) (h₁ : W ◁ SSet.ι₁ ≫ h = q ▷ S ≫ p)

/-- **The evaluation with moving boundary.** -/
def rimCell : W ⊗ S ⟶ hoPullback bd (𝟙 B) :=
  hoPullback.mk e (q ▷ S ≫ p) (rimPath h)
    (by rw [rimPath_ev]; exact h₀.symm) (by rw [Category.comp_id, rimPath_ev]; exact h₁.symm)

/-- Its boundary is exactly that of the restriction. -/
theorem rimCell_snd :
    rimCell h q e p bd h₀ h₁ ≫ hoPullback.snd bd (𝟙 B) = q ▷ S ≫ p :=
  hoPullback.mk_snd _ _ _ _ _

/-- The evaluation with moving boundary agrees at two parameters when its three parts do. -/
theorem rimCell_app_eq {c : SimplexCategoryᵒᵖ} (w w' : W.obj c) (s s' : S.obj c)
    (he : e.app c (w, s) = e.app c (w', s'))
    (hp : p.app c (q.app c w, s) = p.app c (q.app c w', s'))
    (hh : ∀ (c' : SimplexCategoryᵒᵖ) (b : c ⟶ c') (t : (Δ[1] : SSet.{u}).obj c'),
      h.app c' (W.map b w, (S.map b s, t)) = h.app c' (W.map b w', (S.map b s', t))) :
    (rimCell h q e p bd h₀ h₁).app c (w, s) = (rimCell h q e p bd h₀ h₁).app c (w', s') := by
  refine CobordismLow.pullback_app_ext _ _ (n := c.unop) (Prod.ext ?_ ?_) ?_
  · have e₁ := hoPullback.mk_fst e (q ▷ S ≫ p) (rimPath h)
      (show e ≫ bd = _ by rw [rimPath_ev]; exact h₀.symm)
      (show (q ▷ S ≫ p) ≫ 𝟙 B = _ by rw [Category.comp_id, rimPath_ev]; exact h₁.symm)
    exact (congrArg (fun ψ => ψ.app c (w, s)) e₁).trans
      (he.trans (congrArg (fun ψ => ψ.app c (w', s')) e₁).symm)
  · exact (congrArg (fun ψ => ψ.app c (w, s)) (rimCell_snd h q e p bd h₀ h₁)).trans
      (hp.trans (congrArg (fun ψ => ψ.app c (w', s')) (rimCell_snd h q e p bd h₀ h₁)).symm)
  · have e₃ : rimCell h q e p bd h₀ h₁ ≫ hoPullback.path bd (𝟙 B) = rimPath h :=
      hoPullback.mk_path _ _ _ _ _
    refine (congrArg (fun ψ => ψ.app c (w, s)) e₃).trans
      (Eq.trans ?_ (congrArg (fun ψ => ψ.app c (w', s')) e₃).symm)
    refine Functor.HomObj.ext (funext fun c' => funext fun b => ?_)
    ext t
    exact (rimPath_app_app h _ _ b t).trans ((hh c' b t).trans (rimPath_app_app h _ _ b t).symm)

end Rim

section FixedEnd

variable (q : W ⟶ R) (r : R _⦋0⦌) (e : W ⊗ S ⟶ E) (p : R ⊗ S ⟶ B) (bd : E ⟶ B)
  (h : e ≫ bd = q ▷ S ≫ p) (s₀ : S _⦋0⦌)

/-- **The fibre evaluated at one parameter**, as cells with fixed end. -/
def fixedEndEvaluation : hoPullback q (SSet.const r : Δ[0] ⟶ R) ⟶
    hoPullback bd (SSet.const ((boundaryFamily r p).app (op ⦋0⦌) s₀) : Δ[0] ⟶ B) :=
  hoPullback.mk (lift (𝟙 _) (SSet.const s₀) ≫ fibreFamily q r e p bd h ≫ hoPullback.fst _ _)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (lift (𝟙 _) (SSet.const s₀) ≫ fibreFamily q r e p bd h ≫ hoPullback.path _ _)
    (by rw [Category.assoc, Category.assoc, hoPullback.condition₀, Category.assoc, Category.assoc])
    (by
      rw [Category.assoc, Category.assoc, ← hoPullback.condition₁, Category.comp_id,
        fibreFamily_snd, lift_snd_assoc, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply])

/-- Its cells are those of the family. -/
theorem fixedEndEvaluation_incl :
    fixedEndEvaluation q r e p bd h s₀ ≫ fixedEndIncl bd _ =
      lift (𝟙 _) (SSet.const s₀) ≫ fibreFamily q r e p bd h := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fixedEndIncl, hoPullback.map_fst, Category.comp_id, fixedEndEvaluation,
      hoPullback.mk_fst, Category.assoc]
  · rw [Category.assoc, fixedEndIncl_snd, SSet.comp_const, Category.assoc, fibreFamily_snd,
      lift_snd_assoc, SSet.const_comp]
  · rw [Category.assoc, fixedEndIncl, hoPullback.map_path, fixedEndEvaluation,
      hoPullback.mk_path_assoc, Category.assoc]
    simp

end FixedEnd

end FusionFieldTheory.RotationSphere
