import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramTensor
import Canon.Lemmas.InfinityCat.FiniteStages.Singles
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Points of a diagram of polynomial algebras at a polynomial algebra

A diagram `p` of polynomial algebras of shape `K` and a polynomial algebra `a` give the simplicial
set of pairs of a simplex and a map from `a` to the algebra of its first vertex. It maps to the
points at `a` of the simplicial algebra of the diagram. Both are values, at the members and at
the whole, of the finitary functor of points at `a` on formal coproducts of polynomial algebras.

* `DerivedGeometry.diagramPointsTotal p a`, `DerivedGeometry.diagramAlgebraPoints p a`,
  `DerivedGeometry.diagramPointsTotalMap p a`.
* `DerivedGeometry.coproductPoints a`: the functor of points, with
  `DerivedGeometry.isFinitary_coproductPoints`.
* `DerivedGeometry.diagramCoproducts p`: the simplicial formal coproduct of a diagram.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MvPolynomial InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The points at `a` of the polynomial algebras on all variables of formal coproducts. -/
def coproductPoints (a : PolynomialAlgebraCat k) :
    FormalCoproduct.{u} (PolynomialAlgebraCat k) ⥤ Type u where
  obj X := a.Ring →ₐ[k] jointRing X.obj
  map f := ↾fun φ => (jointMap f.f f.φ).comp φ
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change (jointMap id fun i => 𝟙 (X.obj i)).comp φ = φ
    rw [jointMap_id, AlgHom.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change (jointMap (g.f ∘ f.f) fun i => f.φ i ≫ g.φ (f.f i)).comp φ = _
    rw [← jointMap_jointMap, AlgHom.comp_assoc]
    rfl

/-- The variables along a family of indices. -/
def restrictVariable (X : FormalCoproduct.{u} (PolynomialAlgebraCat k)) {ι : Type u}
    (s : ι → X.I) (x : Σ i, Fin ((FiniteStages.restrict X s).obj i).arity) :
    Σ i, Fin (X.obj i).arity :=
  ⟨s x.1, x.2⟩

theorem jointMap_restrictι (X : FormalCoproduct.{u} (PolynomialAlgebraCat k)) {ι : Type u}
    (s : ι → X.I) :
    jointMap (FiniteStages.restrictι X s).f (FiniteStages.restrictι X s).φ =
      rename (restrictVariable X s) :=
  jointRing_hom_ext fun i => (jointMap_comp_jointIncl _ _ i).trans
    (algHom_ext fun j => (rename_X _ _).trans
      ((congrArg (rename (restrictVariable X s)) (jointIncl_X i j)).trans (rename_X _ _)).symm)

theorem injective_restrictVariable (X : FormalCoproduct.{u} (PolynomialAlgebraCat k)) {ι : Type u}
    {s : ι → X.I} (hs : Function.Injective s) : Function.Injective (restrictVariable X s) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain rfl : i = i' := hs (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)

open Classical in
/-- Points at a polynomial algebra involve finitely many indices. -/
theorem isFinitary_coproductPoints (a : PolynomialAlgebraCat k) :
    FiniteStages.IsFinitary (coproductPoints a) where
  exists_stage {X} φ₀ := by
    obtain ⟨φ, rfl⟩ : ∃ φ : a.Ring →ₐ[k] jointRing X.obj, φ = φ₀ :=
      ⟨φ₀, rfl⟩
    let F : Finset X.I := Finset.univ.biUnion fun i => (φ (MvPolynomial.X i)).vars.image Sigma.fst
    let s := FiniteStages.finsetLabel F
    have hsub : ∀ i, ↑(φ (MvPolynomial.X i)).vars ⊆ Set.range (restrictVariable X s) := by
      rintro i ⟨t, j⟩ hx
      have ht : t ∈ F := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image.2 ⟨⟨t, j⟩, hx, rfl⟩⟩
      obtain ⟨l, hl⟩ : t ∈ Set.range s := (FiniteStages.range_finsetLabel F).symm.subset ht
      subst hl
      exact ⟨⟨l, j⟩, rfl⟩
    choose q hq using fun i => exists_rename_eq_of_vars_subset_range (φ (MvPolynomial.X i))
      (restrictVariable X s)
      (injective_restrictVariable X (FiniteStages.injective_finsetLabel F)) (hsub i)
    refine ⟨⟨F.card, s, aeval q⟩, ?_⟩
    change (jointMap (FiniteStages.restrictι X s).f (FiniteStages.restrictι X s).φ).comp (aeval q) =
      φ
    rw [jointMap_restrictι]
    exact algHom_ext fun i => by rw [AlgHom.comp_apply, aeval_X, hq]
  injective {X m} s hs φ ψ h := by
    change (jointMap (FiniteStages.restrictι X s).f (FiniteStages.restrictι X s).φ).comp φ =
      (jointMap (FiniteStages.restrictι X s).f (FiniteStages.restrictι X s).φ).comp ψ at h
    rw [jointMap_restrictι] at h
    exact AlgHom.ext fun x => rename_injective _ (injective_restrictVariable X hs)
      (AlgHom.congr_fun h x)

variable {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

/-- The simplicial formal coproduct of a diagram: the algebras of the first vertices. -/
def diagramCoproducts : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} (PolynomialAlgebraCat k) where
  obj n := ⟨K.obj n, fun σ => diagramSource p σ⟩
  map θ := ⟨fun σ => K.map θ σ, fun σ => diagramTransition p θ σ⟩
  map_id n := FormalCoproduct.hom_ext (funext fun σ => Functor.map_id_apply K n σ) fun σ => by
    change diagramTransition p (𝟙 n) σ ≫ eqToHom _ = 𝟙 _
    rw [diagramTransition_id, eqToHom_trans, eqToHom_refl]
  map_comp θ θ' := FormalCoproduct.hom_ext (funext fun σ => Functor.map_comp_apply K θ θ' σ)
    fun σ => by
      change diagramTransition p (θ ≫ θ') σ ≫ eqToHom _ =
        diagramTransition p θ σ ≫ diagramTransition p θ' (K.map θ σ)
      rw [diagramTransition_comp]
      refine (Category.assoc _ _ _).trans (congrArg (diagramTransition p θ σ ≫ ·) ?_)
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)

theorem preservesStart_diagramCoproducts : FiniteStages.PreservesStart (diagramCoproducts p) :=
  fun θ h σ => by
    change IsIso (diagramTransition p θ σ)
    rw [diagramTransition_of_zero p θ σ h]
    infer_instance

theorem indexSet_diagramCoproducts : FiniteStages.indexSet (diagramCoproducts p) = K :=
  rfl

variable (a : PolynomialAlgebraCat k)

omit p in
theorem comp_eqToHom_heq {b c : PolynomialAlgebraCat k} (e : b = c) (g : a ⟶ b) :
    g ≫ eqToHom e ≍ g := by
  subst e
  exact heq_of_eq (Category.comp_id g)

/-- The pairs of a simplex and a map from `a` to the algebra of its first vertex. -/
def diagramPointsTotal : SSet.{u} where
  obj n := Σ σ : K.obj n, (a ⟶ diagramSource p σ)
  map θ := ↾fun d => ⟨K.map θ d.1, d.2 ≫ diagramTransition p θ d.1⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    obtain ⟨σ, f⟩ := d
    refine Sigma.ext (Functor.map_id_apply K n σ) ?_
    change f ≫ diagramTransition p (𝟙 n) σ ≍ f
    rw [diagramTransition_id]
    exact comp_eqToHom_heq a _ f
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    obtain ⟨σ, f⟩ := d
    refine Sigma.ext (Functor.map_comp_apply K θ θ' σ) ?_
    change f ≫ diagramTransition p (θ ≫ θ') σ ≍
      (f ≫ diagramTransition p θ σ) ≫ diagramTransition p θ' (K.map θ σ)
    rw [diagramTransition_comp, ← Category.assoc, ← Category.assoc]
    exact comp_eqToHom_heq a _ _

/-- The points at `a` of the simplicial algebra of a diagram. -/
abbrev diagramAlgebraPoints : SSet.{u} :=
  FiniteStages.values (coproductPoints a) (diagramCoproducts p)

theorem diagramAlgebraPoints_map {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (φ : a.Ring →ₐ[k] jointRing (diagramSource p (n := n))) :
    (diagramAlgebraPoints p a).map θ φ = (diagramOperator p θ).comp φ :=
  rfl

/-- A map to the algebra of a simplex is a point of the simplicial algebra of the diagram. -/
def diagramPointsTotalMap : diagramPointsTotal p a ⟶ diagramAlgebraPoints p a where
  app n := ↾fun d => (jointIncl (diagramSource p (n := n)) d.1).comp d.2
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    refine Eq.trans ?_ (diagramAlgebraPoints_map p a θ _).symm
    change (jointIncl (diagramSource p (n := l)) (K.map θ d.1)).comp
      ((diagramTransition p θ d.1).comp d.2) = _
    exact ((AlgHom.comp_assoc _ _ _).symm.trans (congrArg (AlgHom.comp · d.2)
      ((diagramAlgebra.points p).map_point θ d.1).symm)).trans (AlgHom.comp_assoc _ _ _)

/-- The variables of one member are its variables. -/
theorem bijective_jointIncl_single (X : FormalCoproduct.{u} (PolynomialAlgebraCat k)) (σ : X.I) :
    Function.Bijective (jointIncl (FiniteStages.single X σ).obj PUnit.unit) :=
  (renameEquiv k
    (Equiv.uniqueSigma fun i : PUnit.{u + 1} =>
      Fin ((FiniteStages.single X σ).obj i).arity).symm).bijective

/-- The pairs are the values of the functor of points at the members. -/
def singleValuesMap : diagramPointsTotal p a ⟶
    FiniteStages.singleValues (coproductPoints a) (diagramCoproducts p) where
  app n := ↾fun d =>
    ⟨d.1,
      (jointIncl (FiniteStages.single ((diagramCoproducts p).obj n) d.1).obj PUnit.unit).comp d.2⟩
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => congrArg (Sigma.mk (K.map θ d.1)) ?_
    exact ((AlgHom.comp_assoc _ _ _).symm.trans
      (congrArg (AlgHom.comp · d.2) (jointMap_comp_jointIncl
        (FiniteStages.restrictHom ((diagramCoproducts p).map θ) fun _ : PUnit.{u + 1} => d.1).f
        (FiniteStages.restrictHom ((diagramCoproducts p).map θ) fun _ : PUnit.{u + 1} => d.1).φ
        PUnit.unit).symm)).trans (AlgHom.comp_assoc _ _ _)

instance isIso_singleValuesMap : IsIso (singleValuesMap p a) := by
  have : ∀ n, IsIso ((singleValuesMap p a).app n) := fun n =>
    (CategoryTheory.isIso_iff_bijective _).2
      (Equiv.sigmaCongrRight fun σ => Equiv.ofBijective
        (fun f => (jointIncl (FiniteStages.single ((diagramCoproducts p).obj n) σ).obj
          PUnit.unit).comp f) (by
        let e := AlgEquiv.ofBijective _ (bijective_jointIncl_single ((diagramCoproducts p).obj n) σ)
        exact Function.bijective_iff_has_inverse.2 ⟨fun φ => e.symm.toAlgHom.comp φ,
          fun f => AlgHom.ext fun x => e.symm_apply_apply (f x),
          fun φ => AlgHom.ext fun x => e.apply_symm_apply (φ x)⟩)).bijective
  exact NatIso.isIso_of_isIso_app _

theorem singleValuesMap_ι :
    singleValuesMap p a ≫ FiniteStages.singleValuesι (coproductPoints a) (diagramCoproducts p) =
      diagramPointsTotalMap p a := by
  ext n d
  exact (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (AlgHom.comp · d.2)
    (jointMap_comp_jointIncl
      (FiniteStages.restrictι ((diagramCoproducts p).obj n) fun _ : PUnit.{u + 1} => d.1).f
      (FiniteStages.restrictι ((diagramCoproducts p).obj n) fun _ : PUnit.{u + 1} => d.1).φ
      PUnit.unit))

end DerivedGeometry
