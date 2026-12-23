import Canon.CobordismLow.Structured.Proofs.Semiadditive.MappingSpace

/-!
# Maps out of finite products of pointed diagrams

A finite family of diagrams on `Γ × K` with base points, whose values at the point of `Γ` are
weakly contractible, has for maps into a special injectively fibrant diagram out of its levelwise
product the products of the maps out of the factors, by restriction along the axes.

## Main definitions

* `CobordismLow.Semiadditive.prodDiagram X`: the levelwise product, with `prodProj`.
* `CobordismLow.Semiadditive.axisIncl X b i`: the axis at a factor.

## Main results

* `CobordismLow.Semiadditive.isWeakEquivalence_lift_precomp_axisIncl`: the equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (toUnit)

namespace CobordismLow.Semiadditive

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [SmallCategory K]
  (X : ι → SegalGamma × K ⥤ SSet.{0})

/-- The product of the values of a family of diagrams at a family of indices. -/
noncomputable def boxProd : (ι → SegalGamma) × K ⥤ SSet.{0} where
  obj S := ∏ᶜ fun i ↦ (X i).obj (S.1 i, S.2)
  map f := Limits.Pi.map fun i ↦ (X i).map (f.1 i, f.2)
  map_id S := Pi.hom_ext _ _ fun i ↦ by
    rw [Limits.Pi.map_π, Category.id_comp]
    exact (congrArg (Pi.π _ i ≫ ·) ((X i).map_id _)).trans (Category.comp_id _)
  map_comp f g := Pi.hom_ext _ _ fun i ↦ by
    rw [Limits.Pi.map_π, Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
      ← Functor.map_comp]
    rfl

/-- The levelwise product of a finite family of diagrams. -/
noncomputable def prodDiagram : SegalGamma × K ⥤ SSet.{0} :=
  diag ι K ⋙ boxProd X

/-- The projection of a product onto a factor. -/
noncomputable def prodProj (i : ι) : prodDiagram X ⟶ X i where
  app U := Pi.π (fun j ↦ (X j).obj U) i
  naturality _ _ f := Limits.Pi.map_π (fun j ↦ (X j).map f) i

omit [Fintype ι] [DecidableEq ι] in
/-- Maps into a product are equal when their projections are. -/
theorem prodDiagram_hom_ext {W : SegalGamma × K ⥤ SSet.{0}} {f g : W ⟶ prodDiagram X}
    (h : ∀ i, f ≫ prodProj X i = g ≫ prodProj X i) : f = g :=
  NatTrans.ext (funext fun U ↦ Pi.hom_ext _ _ fun i ↦ congrArg (NatTrans.app · U) (h i))

variable (b : ∀ i, (Functor.const (SegalGamma × K)).obj (𝟙_ SSet.{0}) ⟶ X i)

omit [Fintype ι] in
/-- The axis moves the member as the given morphism. -/
theorem axisFunctor_map_self (i : ι) {U V : SegalGamma} (g : U ⟶ V) :
    (eqToHom (if_pos rfl).symm : U ⟶ axisObj i U i) ≫ (axisFunctor i).map g i =
      g ≫ eqToHom (if_pos rfl).symm := by
  refine (cancel_mono (eqToHom (if_pos rfl : axisObj i V i = V))).1 ?_
  have e := (axisAdjunction i).counit.naturality g
  erw [axisAdjunction_counit, axisAdjunction_counit] at e
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
  simp only [Functor.id_map, Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, eqToHom_refl, Category.id_comp]

omit [Fintype ι] [DecidableEq ι] in
/-- The maps of products of values act factor by factor. -/
theorem boxProd_map_π {S T : (ι → SegalGamma) × K} (f : S ⟶ T) (i : ι) :
    (boxProd X).map f ≫ Pi.π (fun j ↦ (X j).obj (T.1 j, T.2)) i =
      Pi.π (fun j ↦ (X j).obj (S.1 j, S.2)) i ≫ (X i).map (f.1 i, f.2) :=
  Limits.Pi.map_π (fun j ↦ (X j).map
    ((f.1 j, f.2) : ((S.1 j, S.2) : SegalGamma × K) ⟶ (T.1 j, T.2))) i

/-- The component of the inclusion of a factor into the values on its axis. -/
noncomputable def toAxisComp (i j : ι) (U : SegalGamma × K) :
    (X i).obj U ⟶ (X j).obj (axisObj i U.1 j, U.2) :=
  if h : j = i then eqToHom (congrArg (fun t ↦ (X t).obj U) h.symm) ≫
    (X j).map (eqToHom (if_pos h).symm, 𝟙 U.2)
  else toUnit _ ≫ (b j).app _

omit [Fintype ι] in
/-- At the member the component is the identification. -/
theorem toAxisComp_self (i : ι) (U : SegalGamma × K) :
    toAxisComp X b i i U = (X i).map
      ((eqToHom (if_pos rfl).symm, 𝟙 U.2) : U ⟶ (axisObj i U.1 i, U.2)) := by
  rw [toAxisComp, dif_pos rfl, eqToHom_refl, Category.id_comp]

omit [Fintype ι] in
/-- Off the member the component is the base point. -/
theorem toAxisComp_of_ne {i j : ι} (h : j ≠ i) (U : SegalGamma × K) :
    toAxisComp X b i j U = toUnit _ ≫ (b j).app _ :=
  dif_neg h

omit [Fintype ι] [DecidableEq ι] in
/-- The base point is carried to the base point. -/
theorem toUnit_base_map {A : SSet.{0}} (j : ι) {U V : SegalGamma × K} (f : U ⟶ V) :
    (toUnit A ≫ (b j).app U) ≫ (X j).map f = toUnit A ≫ (b j).app V :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((b j).naturality f).symm.trans (Category.id_comp _)))

/-- The inclusion of a factor into the values on its axis. -/
noncomputable def toAxis (i : ι) : X i ⟶ axis i K ⋙ boxProd X where
  app U := Pi.lift fun j ↦ toAxisComp X b i j U
  naturality U V f := Pi.hom_ext _ _ fun j ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ j)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (boxProd_map_π X _ j)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ j))))).symm))
    by_cases h : j = i
    · subst h
      rw [toAxisComp_self, toAxisComp_self]
      refine ((X j).map_comp _ _).symm.trans (Eq.trans ?_ ((X j).map_comp _ _))
      exact congrArg (X j).map (Prod.ext (axisFunctor_map_self j f.1).symm
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · rw [toAxisComp_of_ne X b h, toAxisComp_of_ne X b h]
      exact (Eq.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ _)))
        (toUnit_base_map X b j _).symm)

/-- The inclusion of a factor into a product, by the base points of the other factors. -/
noncomputable def axisIncl (i : ι) : X i ⟶ prodDiagram X :=
  toAxis X b i ≫ Functor.whiskerRight (axisToDiag i K) (boxProd X)

/-- The projections of an axis, index by index. -/
theorem axisIncl_prodProj_app (i j : ι) (U : SegalGamma × K) :
    (axisIncl X b i ≫ prodProj X j).app U =
      toAxisComp X b i j U ≫ (X j).map ((gammaAxisToDiag i).app U.1 j, 𝟙 U.2) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (boxProd_map_π X _ j)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ j))))

/-- An axis projects to its factor identically. -/
theorem axisIncl_prodProj (i : ι) : axisIncl X b i ≫ prodProj X i = 𝟙 (X i) := by
  refine NatTrans.ext (funext fun U ↦ ?_)
  rw [axisIncl_prodProj_app, toAxisComp_self, gammaAxisToDiag_app, dif_pos rfl]
  refine ((X i).map_comp _ _).symm.trans ((congrArg (X i).map ?_).trans ((X i).map_id U))
  refine Prod.ext ?_ (Category.id_comp _)
  show (eqToHom (if_pos rfl : axisObj i U.1 i = U.1).symm : U.1 ⟶ axisObj i U.1 i) ≫
    eqToHom (if_pos rfl : axisObj i U.1 i = U.1) = _
  rw [eqToHom_trans]
  rfl

/-- An axis projects to the base point of every other factor. -/
theorem axisIncl_prodProj_of_ne {i j : ι} (h : j ≠ i) (U : SegalGamma × K) :
    (axisIncl X b i ≫ prodProj X j).app U = toUnit ((X i).obj U) ≫ (b j).app U := by
  rw [axisIncl_prodProj_app, toAxisComp_of_ne X b h]
  exact toUnit_base_map X b j _

/-- A projection from a finite product with the other factors weakly contractible is a weak
equivalence. -/
theorem isWeakEquivalence_pi_π (W : ι → SSet.{0}) (i : ι)
    (h : ∀ j, j ≠ i → Canon.IsWeakEquivalence (toUnit (W j))) :
    Canon.IsWeakEquivalence (Pi.π W i) := by
  let T : ι → SSet.{0} := fun j ↦ if j = i then W j else 𝟙_ _
  let f : ∀ j, W j ⟶ T j := fun j ↦
    if hj : j = i then eqToHom (if_pos hj).symm else toUnit _ ≫ eqToHom (if_neg hj).symm
  have hf : ∀ j, Canon.IsWeakEquivalence (f j) := fun j ↦ by
    by_cases hj : j = i
    · simp only [f, dif_pos hj]
      exact Canon.IsWeakEquivalence.of_isIso _
    · simp only [f, dif_neg hj]
      exact (h j hj).comp (Canon.IsWeakEquivalence.of_isIso _)
  have hT : ∀ j, j ≠ i → ∀ (V : SSet.{0}) (u v : V ⟶ T j), u = v := fun j hj V u v ↦
    (cancel_mono (eqToHom (if_neg hj))).1 (CartesianMonoidalCategory.toUnit_unique _ _)
  let s : T i ⟶ ∏ᶜ T := Pi.lift fun j ↦
    if hj : j = i then eqToHom (congrArg T hj.symm) else toUnit _ ≫ eqToHom (if_neg hj).symm
  have : IsIso (Pi.π T i) := ⟨s, Pi.hom_ext _ _ fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp [s]
    · exact hT j hj _ _ _, by simp [s]⟩
  have hi : f i = eqToHom (if_pos rfl).symm := dif_pos rfl
  have : IsIso (f i) := hi ▸ inferInstance
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso (f i))).1 ?_
  rw [← Limits.Pi.map_π f i]
  exact (Canon.isWeakEquivalence_piMap f hf).comp (Canon.IsWeakEquivalence.of_isIso _)

variable {X} {G : SegalGamma × K ⥤ SSet.{0}}

/-- Each factor is weakly equivalent to the values on its axis. -/
theorem isWeakEquivalence_toAxis_app
    (h₀ : ∀ i (k : K), Canon.IsWeakEquivalence (toUnit ((X i).obj (origin, k)))) (i : ι)
    (U : SegalGamma × K) : Canon.IsWeakEquivalence ((toAxis X b i).app U) := by
  let W : ι → SSet.{0} := fun j ↦ (X j).obj (axisObj i U.1 j, U.2)
  have hπ := isWeakEquivalence_pi_π W i fun j hj ↦ by
    have e : W j = (X j).obj (origin, U.2) := by simp only [W, axisObj, if_neg hj]
    exact e ▸ h₀ j U.2
  refine (Canon.IsWeakEquivalence.comp_iff_left hπ).1 ?_
  have e : (toAxis X b i).app U ≫ Pi.π W i = toAxisComp X b i i U := Pi.lift_π _ i
  refine (congrArg Canon.IsWeakEquivalence (e.trans (toAxisComp_self X b i U))).mpr ?_
  have hU : axisObj i U.1 i = U.1 := if_pos rfl
  let u : U ⟶ ((axisObj i U.1 i, U.2) : SegalGamma × K) := (eqToHom hU.symm, 𝟙 U.2)
  have : IsIso u := ⟨(eqToHom hU, 𝟙 U.2),
    Prod.ext ((eqToHom_trans hU.symm hU).trans (eqToHom_refl U.1 rfl)) (Category.id_comp _),
    Prod.ext ((eqToHom_trans hU hU.symm).trans (eqToHom_refl _ rfl)) (Category.id_comp _)⟩
  show Canon.IsWeakEquivalence ((X i).map u)
  exact Canon.IsWeakEquivalence.of_isIso _

/-- **Maps out of a finite product of pointed diagrams.** Restriction along the axes identifies
them with the products of maps out of the factors. -/
theorem isWeakEquivalence_lift_precomp_axisIncl (hG : Canon.IsInjectivelyFibrant G)
    (hs : IsSpecial ι G)
    (h₀ : ∀ i (k : K), Canon.IsWeakEquivalence (toUnit ((X i).obj (origin, k)))) :
    Canon.IsWeakEquivalence (Pi.lift fun i ↦ Canon.mapSpace.precomp (axisIncl X b i) G) := by
  have e : (Pi.lift fun i ↦ Canon.mapSpace.precomp (axisIncl X b i) G) =
      (Pi.lift fun i ↦ Canon.mapSpace.precomp
        (Functor.whiskerRight (axisToDiag i K) (boxProd X)) G) ≫
        Limits.Pi.map fun i ↦ Canon.mapSpace.precomp (toAxis X b i) G :=
    Pi.hom_ext _ _ fun i ↦ by
      refine (Pi.lift_π (fun j ↦ Canon.mapSpace.precomp (axisIncl X b j) G) i).trans
        ((Canon.mapSpace.precomp_comp (toAxis X b i) _ G).trans ?_)
      let P : ∀ j, Canon.mapSpace (prodDiagram X) G ⟶ Canon.mapSpace (axis j K ⋙ boxProd X) G :=
        fun j ↦ Canon.mapSpace.precomp (Functor.whiskerRight (axisToDiag j K) (boxProd X)) G
      let Q : ∀ j, Canon.mapSpace (axis j K ⋙ boxProd X) G ⟶ Canon.mapSpace (X j) G :=
        fun j ↦ Canon.mapSpace.precomp (toAxis X b j) G
      show P i ≫ Q i = (Pi.lift P ≫ Limits.Pi.map Q) ≫ Pi.π _ i
      rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
  rw [e]
  exact (isWeakEquivalence_lift_precomp_axisToDiag hG hs (boxProd X)).comp
    (Canon.isWeakEquivalence_piMap _ fun i ↦ Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (isWeakEquivalence_toAxis_app b h₀ i) hG)

end CobordismLow.Semiadditive
