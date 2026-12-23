import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback

/-!
# Homotopy fibre products in the two constructions

`Canon.homotopyFiberProduct f g` and `HigherCat.hoPullback f g` are both the path-space model
of the homotopy fibre product, with families of paths written as maps out of `Δ[l] ⊗ Δ[1]` in
the first and as simplices of the internal hom out of `Δ[1]` in the second. The braiding
identifies them, compatibly with the comparison maps of commutative squares.

## Main results

* `HigherCat.Bridge.fibreProductComparison`: the comparison of the two models, an isomorphism.
* `HigherCat.Bridge.isHomotopyPullback_of_canon`: homotopy pullback squares of Kan complexes
  in the first definition are ones in the second.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace HigherCat.Bridge

variable {X Y Z W : SSet.{u}}

/-- The inclusion at an end of the interval, followed by the exchange of the factors, is the
inclusion of the cylinder at that end. -/
theorem pathSpace_incl_braiding (K : SSet.{u}) :
    pathSpace.incl K 0 ≫ (β_ Δ[1] K).hom = (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ∧
      pathSpace.incl K 1 ≫ (β_ Δ[1] K).hom = (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) := by
  constructor <;> (apply CartesianMonoidalCategory.hom_ext <;> simp [pathSpace.incl])

/-- Evaluation of the simplex of the path space given by a family of paths. -/
theorem pathSpace_ev_app_yonedaEquiv_curry {l : SimplexCategory}
    (P : SSet.stdSimplex.obj l ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    (pathSpace.ev Z i).app (op l) (SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ P))) =
      SSet.yonedaEquiv ((pathSpace.incl _ i ≫ (β_ Δ[1] _).hom) ≫ P) := by
  rw [← SSet.yonedaEquiv_comp, pathSpace.comp_ev, uncurry_curry, Category.assoc]

variable [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The component in the first factor, as a map. -/
def fibreProductFst : Canon.homotopyFiberProduct f g ⟶ X where
  app _ := ↾fun s => s.fst
  naturality _ _ _ := rfl

/-- The component in the second factor, as a map. -/
def fibreProductSnd : Canon.homotopyFiberProduct f g ⟶ Y where
  app _ := ↾fun s => s.snd
  naturality _ _ _ := rfl

/-- The family of paths, as a map to the path space. -/
noncomputable def fibreProductPath : Canon.homotopyFiberProduct f g ⟶ pathSpace Z where
  app _ := ↾fun s => SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ s.path))
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ s.path)) =
      (pathSpace Z).map a (SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ s.path)))
    refine Eq.trans ?_ (SSet.yonedaEquiv_naturality (X := pathSpace Z) a.unop _).symm
    refine congrArg SSet.yonedaEquiv ?_
    rw [← curry_natural_left]
    refine congrArg curry ?_
    exact (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm

/-- The comparison between the two models of the homotopy fibre product. -/
noncomputable def fibreProductComparison :
    Canon.homotopyFiberProduct f g ⟶ hoPullback f g :=
  hoPullback.mk (fibreProductFst f g) (fibreProductSnd f g) (fibreProductPath f g)
    (by
      apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun s => ?_
      change f.app l s.fst =
        (pathSpace.ev Z 0).app l (SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ s.path)))
      refine Eq.trans ?_ (pathSpace_ev_app_yonedaEquiv_curry (l := l.unop) s.path 0).symm
      rw [(pathSpace_incl_braiding _).1, s.path_zero, Equiv.apply_symm_apply])
    (by
      apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun s => ?_
      change g.app l s.snd =
        (pathSpace.ev Z 1).app l (SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ s.path)))
      refine Eq.trans ?_ (pathSpace_ev_app_yonedaEquiv_curry (l := l.unop) s.path 1).symm
      rw [(pathSpace_incl_braiding _).2, s.path_one, Equiv.apply_symm_apply])

/-- The first component of the comparison. -/
theorem fibreProductComparison_fst :
    fibreProductComparison f g ≫ hoPullback.fst f g = fibreProductFst f g :=
  hoPullback.mk_fst _ _ _ _ _

/-- The second component of the comparison. -/
theorem fibreProductComparison_snd :
    fibreProductComparison f g ≫ hoPullback.snd f g = fibreProductSnd f g :=
  hoPullback.mk_snd _ _ _ _ _

/-- The path component of the comparison. -/
theorem fibreProductComparison_path :
    fibreProductComparison f g ≫ hoPullback.path f g = fibreProductPath f g :=
  hoPullback.mk_path _ _ _ _ _

omit [SSet.KanComplex Z] in
/-- A simplex of the homotopy fibre product is determined by its three components. -/
theorem hoPullback_simplex_ext {l : SimplexCategoryᵒᵖ} {p q : (hoPullback f g).obj l}
    (h₁ : (hoPullback.fst f g).app l p = (hoPullback.fst f g).app l q)
    (h₂ : (hoPullback.snd f g).app l p = (hoPullback.snd f g).app l q)
    (h₃ : (hoPullback.path f g).app l p = (hoPullback.path f g).app l q) : p = q := by
  have key : ∀ {T : SSet.{u}} (φ : hoPullback f g ⟶ T), φ.app l p = φ.app l q →
      (SSet.yonedaEquiv (n := l.unop)).symm p ≫ φ =
        (SSet.yonedaEquiv (n := l.unop)).symm q ≫ φ := by
    intro T φ h
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  exact (SSet.yonedaEquiv (n := l.unop)).symm.injective
    (hoPullback.hom_ext (key _ h₁) (key _ h₂) (key _ h₃))

/-- The comparison of the two models is bijective on simplices of each dimension. -/
theorem fibreProductComparison_app_bijective (l : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fibreProductComparison f g).app l) := by
  have h₁ := fun s => ConcreteCategory.congr_hom
    (congr_app (fibreProductComparison_fst f g) l) s
  have h₂ := fun s => ConcreteCategory.congr_hom
    (congr_app (fibreProductComparison_snd f g) l) s
  have h₃ := fun s => ConcreteCategory.congr_hom
    (congr_app (fibreProductComparison_path f g) l) s
  constructor
  · intro s t h
    refine Canon.HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact (h₁ s).symm.trans ((congrArg ((hoPullback.fst f g).app l) h).trans (h₁ t))
    · exact (h₂ s).symm.trans ((congrArg ((hoPullback.snd f g).app l) h).trans (h₂ t))
    · have e := (h₃ s).symm.trans ((congrArg ((hoPullback.path f g).app l) h).trans (h₃ t))
      exact (cancel_epi (β_ (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj l.unop)).hom).1
        (curry_injective ((SSet.yonedaEquiv (n := l.unop)).injective e))
  · intro p
    let q := (SSet.yonedaEquiv (n := l.unop)).symm p
    let P : SSet.stdSimplex.obj l.unop ⊗ Δ[1] ⟶ Z :=
      (β_ _ _).inv ≫ uncurry (q ≫ hoPullback.path f g)
    have hP₀ : SSet.ι₀ ≫ P =
        SSet.yonedaEquiv.symm (f.app l ((hoPullback.fst f g).app l p)) := by
      rw [← (pathSpace_incl_braiding _).1, Category.assoc, Iso.hom_inv_id_assoc,
        ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have hP₁ : SSet.ι₁ ≫ P =
        SSet.yonedaEquiv.symm (g.app l ((hoPullback.snd f g).app l p)) := by
      rw [← (pathSpace_incl_braiding _).2, Category.assoc, Iso.hom_inv_id_assoc,
        ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    refine ⟨⟨(hoPullback.fst f g).app l p, (hoPullback.snd f g).app l p, P, hP₀, hP₁⟩,
      hoPullback_simplex_ext f g (h₁ _) (h₂ _) ((h₃ _).trans ?_)⟩
    change SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ P)) = _
    rw [Iso.hom_inv_id_assoc, curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The comparison of the two models of the homotopy fibre product is an isomorphism. -/
theorem isIso_fibreProductComparison : IsIso (fibreProductComparison f g) := by
  have : ∀ l, IsIso ((fibreProductComparison f g).app l) := fun l =>
    (isIso_iff_bijective _).2 (fibreProductComparison_app_bijective f g l)
  exact NatIso.isIso_of_isIso_app _

variable {f g}

/-- The comparison maps of a commutative square into the two models correspond. -/
theorem lift_fibreProductComparison (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) :
    Canon.homotopyFiberProduct.lift a b w ≫ fibreProductComparison f g = hoPullback.lift w := by
  apply hoPullback.hom_ext
  · rw [Category.assoc, fibreProductComparison_fst, hoPullback.lift_fst]
    rfl
  · rw [Category.assoc, fibreProductComparison_snd, hoPullback.lift_snd]
    rfl
  · rw [Category.assoc, fibreProductComparison_path, hoPullback.lift_path, pathSpace.const]
    apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ fst _ _ ≫
        SSet.yonedaEquiv.symm ((a ≫ f).app l x))) =
      (curry (snd Δ[1] Z)).app l ((a ≫ f).app l x)
    rw [← Category.assoc (β_ _ _).hom, braiding_hom_fst]
    conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply ((a ≫ f).app l x)]
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [← curry_natural_left, whiskerLeft_snd]

/-- A homotopy pullback square of Kan complexes under the first definition is one under the second. -/
theorem isHomotopyPullback_of_canon [SSet.KanComplex X] [SSet.KanComplex Y] {a : W ⟶ X}
    {b : W ⟶ Y} {w : a ≫ f = b ≫ g} (h : Canon.IsHomotopyPullback a b w) :
    IsHomotopyPullback a b f g := by
  refine IsHomotopyPullback.of_isWeakEquivalence_lift w ?_
  rw [← lift_fibreProductComparison a b w]
  have := isIso_fibreProductComparison f g
  exact ((isWeakEquivalence_iff _).1 h).comp (isWeakEquivalence_of_isIso _)

end HigherCat.Bridge
