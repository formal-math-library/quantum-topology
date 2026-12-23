import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Finite wedges in Segal's category

In Segal's category the wedge of a finite family of pointed finite sets is left adjoint to the
diagonal, and the projection to one member of a family is left adjoint to the axis which puts
the point in all the other places. The same holds with a category of parameters beside them.

## Main definitions

* `CobordismLow.Semiadditive.wedge`, `wedgeAdjunction`: the wedge and its adjunction.
* `CobordismLow.Semiadditive.axisFunctor`, `axisAdjunction`: the axes and their adjunctions.
* `CobordismLow.Semiadditive.diag`, `axis`, `axisToDiag`: with parameters, the axes and their
  maps to the diagonal.
-/

open CategoryTheory HigherCat

namespace CobordismLow.Semiadditive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of elements other than the base point. -/
abbrev rank (U : SegalGamma) : ℕ := U

/-- The point `⟨0⟩` of `Γ`. -/
abbrev origin : SegalGamma := (0 : ℕ)

/-- A morphism of `Γ` is given by its values at the elements other than the base point. -/
def valuesEquiv (U V : SegalGamma) : (U ⟶ V) ≃ (Fin (rank U) → Fin (rank V + 1)) where
  toFun f β := f.hom.toFun β.succ
  invFun g := SegalGamma.ofFun g
  left_inv f := SegalGamma.hom_ext fun j ↦ by
    cases j using Fin.cases
    · exact f.hom.map_point.symm
    · rfl
  right_inv g := rfl

/-- Morphisms of `Γ` into or out of the point are equal. -/
instance (U : SegalGamma) : Subsingleton (U ⟶ origin) :=
  ⟨fun _ _ ↦ (valuesEquiv _ _).injective (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)⟩

/-- Morphisms of `Γ` into or out of the point are equal. -/
instance (U : SegalGamma) : Subsingleton (origin ⟶ U) :=
  ⟨fun f g ↦ SegalGamma.hom_ext fun j ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact f.hom.map_point.trans g.hom.map_point.symm⟩

/-- The morphism through the base point. -/
def zeroMap (U V : SegalGamma) : U ⟶ V :=
  (valuesEquiv U V).symm fun _ ↦ 0

/-- A morphism after one through the base point is one. -/
theorem zeroMap_comp {U V W : SegalGamma} (f : V ⟶ W) : zeroMap U V ≫ f = zeroMap U W :=
  (valuesEquiv _ _).injective (funext fun _ ↦ f.hom.map_point)

/-- A morphism before one through the base point is one. -/
theorem comp_zeroMap {U V W : SegalGamma} (f : U ⟶ V) : f ≫ zeroMap V W = zeroMap U W :=
  (valuesEquiv _ _).injective (funext fun β ↦ by
    show (zeroMap V W).hom.toFun (f.hom.toFun β.succ) = 0
    cases f.hom.toFun β.succ using Fin.cases
    · exact (zeroMap V W).hom.map_point
    · rfl)

/-! ### The wedge -/

variable (ι) in
/-- The diagonal of `Γ`. -/
abbrev gammaDiag : SegalGamma ⥤ (ι → SegalGamma) :=
  Functor.pi' fun _ ↦ 𝟭 SegalGamma

/-- The wedge of a family, as an object. -/
abbrev wedgeObj (S : ι → SegalGamma) : SegalGamma :=
  ((∑ i, rank (S i) : ℕ) : SegalGamma)

/-- The elements of a wedge other than the base point. -/
noncomputable def summand (S : ι → SegalGamma) :
    Fin (rank (wedgeObj S)) ≃ Σ i, Fin (rank (S i)) :=
  (Fintype.equivFinOfCardEq (by simp [wedgeObj, rank])).symm

/-- Morphisms out of a wedge are families of morphisms. -/
noncomputable def wedgeHomEquiv (S : ι → SegalGamma) (U : SegalGamma) :
    (wedgeObj S ⟶ U) ≃ (S ⟶ (gammaDiag ι).obj U) :=
  ((valuesEquiv _ _).trans (((summand S).arrowCongr (Equiv.refl _)).trans
    (Equiv.piCurry fun i (_ : Fin (rank (S i))) ↦ Fin (rank U + 1)))).trans
      (Equiv.piCongrRight fun i ↦ (valuesEquiv (S i) U).symm)

omit [DecidableEq ι] in
/-- The values of the components of a morphism out of a wedge. -/
theorem wedgeHomEquiv_apply (S : ι → SegalGamma) (U : SegalGamma) (f : wedgeObj S ⟶ U) (i : ι)
    (β : Fin (rank (S i))) :
    (wedgeHomEquiv S U f i).hom.toFun β.succ = f.hom.toFun ((summand S).symm ⟨i, β⟩).succ :=
  rfl

omit [DecidableEq ι] in
/-- The components of a composite. -/
theorem wedgeHomEquiv_comp (S : ι → SegalGamma) (U U' : SegalGamma) (g : U ⟶ U')
    (h : wedgeObj S ⟶ U) :
    wedgeHomEquiv S U' (h ≫ g) = wedgeHomEquiv S U h ≫ (gammaDiag ι).map g :=
  funext fun _ ↦ (valuesEquiv _ _).injective (funext fun _ ↦ rfl)

variable (ι) in
/-- The wedge of families. -/
noncomputable def wedge : (ι → SegalGamma) ⥤ SegalGamma :=
  Adjunction.leftAdjointOfEquiv wedgeHomEquiv wedgeHomEquiv_comp

variable (ι) in
/-- The wedge is left adjoint to the diagonal. -/
noncomputable def wedgeAdjunction : wedge ι ⊣ gammaDiag ι :=
  Adjunction.adjunctionOfEquivLeft wedgeHomEquiv wedgeHomEquiv_comp

omit [DecidableEq ι] in
/-- The adjunction is the bijection on morphisms. -/
theorem wedgeAdjunction_homEquiv (S : ι → SegalGamma) (U : SegalGamma) :
    (wedgeAdjunction ι).homEquiv S U = wedgeHomEquiv S U := by
  refine Equiv.ext fun f ↦ ?_
  rw [Adjunction.homEquiv_unit]
  exact (wedgeHomEquiv_comp S _ U f (𝟙 _)).symm.trans (congrArg _ (Category.id_comp f))

/-! ### The axes -/

/-- The family with one given member and the point in the other places. -/
abbrev axisObj (i : ι) (U : SegalGamma) : ι → SegalGamma :=
  fun j ↦ if j = i then U else origin

omit [Fintype ι] in
/-- A morphism into a place off the axis is the one to the point. -/
theorem subsingleton_axis {i j : ι} (h : j ≠ i) (V U : SegalGamma) :
    Subsingleton (V ⟶ axisObj i U j) := by
  simp only [axisObj, if_neg h]
  infer_instance

/-- Morphisms into an axis are morphisms out of the member. -/
def axisHomEquiv (i : ι) (S : ι → SegalGamma) (U : SegalGamma) :
    ((Pi.eval (fun _ : ι ↦ SegalGamma) i).obj S ⟶ U) ≃ (S ⟶ axisObj i U) where
  toFun f j :=
    if h : j = i then eqToHom (congrArg S h) ≫ f ≫ eqToHom (if_pos h).symm else zeroMap _ _
  invFun g := g i ≫ eqToHom (if_pos rfl)
  left_inv f := by simp; erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv g := funext fun j ↦ by
    by_cases h : j = i
    · subst h
      simp
      erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · exact (subsingleton_axis h _ _).elim _ _

omit [Fintype ι] in
/-- Morphisms into an axis restrict. -/
theorem axisHomEquiv_comp (i : ι) (S' S : ι → SegalGamma) (U : SegalGamma) (f : S' ⟶ S)
    (g : (Pi.eval (fun _ : ι ↦ SegalGamma) i).obj S ⟶ U) :
    axisHomEquiv i S' U ((Pi.eval _ i).map f ≫ g) = f ≫ axisHomEquiv i S U g :=
  (axisHomEquiv i S' U).symm.injective (by
    simp [axisHomEquiv]
    rfl)

/-- The axis at a member. -/
noncomputable def axisFunctor (i : ι) : SegalGamma ⥤ (ι → SegalGamma) :=
  Adjunction.rightAdjointOfEquiv (axisHomEquiv i) (axisHomEquiv_comp i)

/-- The projection to a member is left adjoint to its axis. -/
noncomputable def axisAdjunction (i : ι) :
    Pi.eval (fun _ : ι ↦ SegalGamma) i ⊣ axisFunctor i :=
  Adjunction.adjunctionOfEquivRight (axisHomEquiv i) (axisHomEquiv_comp i)

omit [Fintype ι] in
/-- The counit of an axis is the identification of the member. -/
theorem axisAdjunction_counit (i : ι) (U : SegalGamma) :
    (axisAdjunction i).counit.app U = eqToHom (if_pos rfl) := by
  simp [axisAdjunction, Adjunction.adjunctionOfEquivRight, axisHomEquiv]
  exact Category.id_comp _

/-! ### The projections of a wedge -/

/-- The morphisms of a family to one of its members. -/
def toMember (i : ι) (S : ι → SegalGamma) : S ⟶ (gammaDiag ι).obj (S i) :=
  fun j ↦ if h : j = i then eqToHom (congrArg S h) else zeroMap _ _

omit [Fintype ι] in
/-- The morphisms to a member are natural. -/
theorem toMember_naturality (i : ι) {S S' : ι → SegalGamma} (f : S ⟶ S') :
    f ≫ toMember i S' = toMember i S ≫ (gammaDiag ι).map (f i) :=
  funext fun j ↦ by
    by_cases h : j = i
    · subst h
      simp [toMember]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp [toMember, h, comp_zeroMap]
      exact (zeroMap_comp _).symm

/-- The projection of a wedge onto a member. -/
noncomputable def wedgeProj (i : ι) : wedge ι ⟶ Pi.eval (fun _ : ι ↦ SegalGamma) i where
  app S := ((wedgeAdjunction ι).homEquiv S _).symm (toMember i S)
  naturality S S' f := by
    erw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ (toMember_naturality i f)

/-- The value of a projection at an element of a summand. -/
theorem wedgeProj_apply (i : ι) (S : ι → SegalGamma) (j : ι) (β : Fin (rank (S j))) :
    ((wedgeProj i).app S).hom.toFun ((summand S).symm ⟨j, β⟩).succ =
      (toMember i S j).hom.toFun β.succ := by
  have h : wedgeHomEquiv S _ ((wedgeProj i).app S) = toMember i S := by
    rw [← wedgeAdjunction_homEquiv]
    exact Equiv.apply_symm_apply _ _
  exact (wedgeHomEquiv_apply S _ _ j β).symm.trans (by rw [h])

/-! ### With parameters -/

variable (ι) in
/-- The diagonal, with parameters. -/
abbrev diag (K : Type) [SmallCategory K] : SegalGamma × K ⥤ (ι → SegalGamma) × K :=
  (gammaDiag ι).prod (𝟭 K)

/-- An adjunction beside the identity of a category of parameters. -/
@[simps counit_app]
def prodId {A B : Type*} [Category A] [Category B] {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (K : Type*) [Category K] : F.prod (𝟭 K) ⊣ G.prod (𝟭 K) where
  unit := { app := fun X ↦ (adj.unit.app X.1, 𝟙 X.2) }
  counit := { app := fun Y ↦ (adj.counit.app Y.1, 𝟙 Y.2) }

variable {K : Type} [SmallCategory K]

/-- The axis at a member, with parameters. -/
noncomputable abbrev axis (i : ι) (K : Type) [SmallCategory K] :
    SegalGamma × K ⥤ (ι → SegalGamma) × K :=
  (axisFunctor i).prod (𝟭 K)

/-- The projection to a member, with parameters. -/
abbrev member (i : ι) (K : Type) [SmallCategory K] : (ι → SegalGamma) × K ⥤ SegalGamma × K :=
  (Pi.eval (fun _ : ι ↦ SegalGamma) i).prod (𝟭 K)

variable (ι) in
/-- The wedge, with parameters. -/
noncomputable abbrev wedgeAt (K : Type) [SmallCategory K] :
    (ι → SegalGamma) × K ⥤ SegalGamma × K :=
  (wedge ι).prod (𝟭 K)

/-- The map of an axis to the diagonal: the transpose of the projection of its wedge. -/
noncomputable def gammaAxisToDiag (i : ι) : axisFunctor i ⟶ gammaDiag ι where
  app U := (wedgeAdjunction ι).homEquiv _ _
    ((wedgeProj i).app ((axisFunctor i).obj U) ≫ (axisAdjunction i).counit.app U)
  naturality U U' g := by
    erw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    refine congrArg _ ?_
    erw [(wedgeProj i).naturality_assoc, Category.assoc,
      (axisAdjunction i).counit.naturality]
    rfl

/-- The components of the map of an axis to the diagonal. -/
theorem gammaAxisToDiag_app (i : ι) (U : SegalGamma) (j : ι) :
    (gammaAxisToDiag i).app U j = if h : j = i then eqToHom (if_pos h) else zeroMap _ _ := by
  have e : (gammaAxisToDiag i).app U =
      toMember i (axisObj i U) ≫ (gammaDiag ι).map (eqToHom (if_pos rfl)) := by
    show (wedgeAdjunction ι).homEquiv _ _ (_ ≫ _) = _
    rw [Adjunction.homEquiv_naturality_right, axisAdjunction_counit]
    exact congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)
  rw [e]
  show toMember i (axisObj i U) j ≫ _ = _
  by_cases h : j = i
  · subst h
    simp [toMember]
    erw [eqToHom_trans]
    rfl
  · simp [toMember, h]
    exact zeroMap_comp _

/-- The map of an axis to the diagonal, with parameters. -/
noncomputable def axisToDiag (i : ι) (K : Type) [SmallCategory K] : axis i K ⟶ diag ι K :=
  NatTrans.prod (gammaAxisToDiag i) (𝟙 (𝟭 K))

/-- The projection of a wedge onto a member, with parameters. -/
noncomputable def wedgeProjAt (i : ι) (K : Type) [SmallCategory K] : wedgeAt ι K ⟶ member i K :=
  NatTrans.prod (wedgeProj i) (𝟙 (𝟭 K))

end CobordismLow.Semiadditive
