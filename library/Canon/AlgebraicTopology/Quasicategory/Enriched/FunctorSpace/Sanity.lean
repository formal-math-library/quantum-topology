import Canon.AlgebraicTopology.Quasicategory.Enriched.FunctorSpace
import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic.Sanity

namespace ComplementaryLemmas.FunctorSpaceSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

variable {K S : SSet.{u}} {C D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})}

/-- For the terminal monoidal ∞-category a family of V-functors is determined by its family of maps
of spaces of objects. -/
theorem family_ext {F G : FunctorFamily C D K} (h : F.map = G.map) : F = G :=
  FunctorFamily.ext h ((Category.comp_id _).symm.trans (F.trans_over.trans (G.trans_over.symm.trans
    (Category.comp_id _))))

/-- For the terminal monoidal ∞-category every family of maps of spaces of objects is a family of
V-functors. -/
noncomputable def familyOf (C D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}))
    (F : C.obj ⊗ K ⟶ D.obj) : FunctorFamily C D K where
  map := F
  trans := fst _ _ ≫ fst _ _ ≫ operatorsOnSpace C.obj
  trans_zero := by
    rw [ι₀_fst_assoc, (Category.comp_id _).symm.trans C.toHom_comp_proj]
  trans_one := by
    rw [ι₁_fst_assoc, (Category.comp_id _).symm.trans D.toHom_comp_proj]
    rfl
  trans_over := Category.comp_id _

/-- For the terminal monoidal ∞-category the mapping space to `D` from a V-∞-category with one
object is the space of objects of `D`, with its paths and higher cells. Fails if the points of the
mapping space are kept and its higher simplices are left out or made contractible. -/
theorem nonempty_functorSpace_iso_obj {P : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})}
    (hP : Limits.IsTerminal P.obj) (D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    Nonempty (functorSpace P D ≅ D.obj) := by
  have h (X : SSet.{u}) : snd P.obj X ≫ lift (hP.from X) (𝟙 X) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) (by simp)
  refine ⟨NatIso.ofComponents (fun m => Equiv.toIso
    { toFun := fun F => yonedaEquiv (n := m.unop) (lift (hP.from _) (𝟙 _) ≫ FunctorFamily.map F)
      invFun := fun x => familyOf _ D (snd _ _ ≫ (yonedaEquiv (n := m.unop)).symm x)
      left_inv := fun F => family_ext ?_
      right_inv := fun x => ?_ }) fun {m m'} θ => ConcreteCategory.hom_ext _ _ fun F => ?_⟩
  · change snd P.obj _ ≫ (yonedaEquiv (n := m.unop)).symm (yonedaEquiv (n := m.unop) _) = F.map
    rw [Equiv.symm_apply_apply]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map) (h _)).trans
      (Category.id_comp _))
  · change yonedaEquiv (n := m.unop) (lift _ (𝟙 _) ≫ snd P.obj _ ≫ _) = x
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · change yonedaEquiv (n := m'.unop) (lift _ (𝟙 _) ≫ (P.obj ◁ SSet.stdSimplex.map θ.unop) ≫
      FunctorFamily.map F) = D.obj.map θ (yonedaEquiv (n := m.unop) (lift _ (𝟙 _) ≫ F.map))
    refine Eq.trans ?_ (yonedaEquiv_naturality θ.unop _).symm
    refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.map) ?_).trans (Category.assoc _ _ _)))
    refine CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (lift _ (𝟙 _) ≫ ·)
      (whiskerLeft_snd P.obj _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans
      (Category.id_comp _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (Category.comp_id _))).symm

/-- The families of V-functors parametrised by a point are the V-functors. -/
theorem existsUnique_const_eq {N : SSet.{u}} {ρ : N ⟶ deltaOpNerve.{u}}
    {C D : CategoricalAlgebraOnSpace ρ} (F : FunctorFamily C D Δ[0]) :
    ∃! G : C.Hom D, FunctorFamily.const Δ[0] G = F :=
  ⟨_, FunctorFamily.const_eval F (stdSimplex.obj₀Equiv.symm 0), fun G hG =>
    (FunctorFamily.eval_const _ G).symm.trans (congrArg (FunctorFamily.eval _) hG)⟩

/-- The case of the V-∞-category on the point `Δ[0]`. -/
theorem nonempty_functorSpace_point_iso (D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    Nonempty (functorSpace pointCategoricalAlgebra D ≅ D.obj) :=
  nonempty_functorSpace_iso_obj stdSimplex.isTerminalObj₀ D

end ComplementaryLemmas.FunctorSpaceSanity
