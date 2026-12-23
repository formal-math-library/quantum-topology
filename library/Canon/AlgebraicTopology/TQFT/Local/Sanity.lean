import Canon.AlgebraicTopology.TQFT.Local
import Canon.Lemmas.SimplicialPresheaf.SmoothGammaDay
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Sanity
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

open CategoryTheory Limits Opposite MonoidalCategory Simplicial SmoothMultisimplicialPresheaf

noncomputable section

namespace CategoryTheory.GammaObject

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- The hocolim formula: the `n`-simplices of `B∫X` at `⟨k⟩` are those of `X(Δ^n, ⟨k⟩)`. -/
theorem shape_obj_obj_obj (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) (k : FinPointed)
    (n : ℕ) : ((shape.obj X).obj k).obj (op ⦋n⦌) =
      (X.obj (op (ExtendedSimplex.cartesianSpace n), k)).obj (op ⦋n⦌) := rfl

/-- The vertices of `B∫X` are the vertices of `X(ℝ⁰)`. -/
theorem shape_vertices (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) (k : FinPointed) :
    ((shape.obj X).obj k).obj (op ⦋0⦌) =
      (X.obj (op (ExtendedSimplex.cartesianSpace 0), k)).obj (op ⦋0⦌) := rfl

/-- A Γ-space constant in `Cart` is its own shape. -/
def shapeConstIso (A : FinPointed ⥤ SSet.{0}) :
    shape.obj (Prod.snd _ _ ⋙ A) ≅ A :=
  NatIso.ofComponents (fun k => NatIso.ofComponents (fun _ => Iso.refl _) (fun θ => by
    ext x
    change ((A.map (𝟙 k)).app _ ≫ (A.obj k).map θ) x = (A.obj k).map θ x
    rw [A.map_id]
    rfl)) (fun f => by
    ext n x
    change (A.map f).app n x = (A.map f).app n x
    rfl)

/-- The degenerate case: a Γ-space constant in `Cart` is its own shape. -/
theorem nonempty_shape_const_iso (A : FinPointed ⥤ SSet.{0}) :
    Nonempty (shape.obj (Prod.snd _ _ ⋙ A) ≅ A) := ⟨shapeConstIso A⟩

variable (X Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})

/-- The target of `ι` at `⟨k⟩` is `Map(B∫X, (B∫Y)(− ∧ ⟨k⟩))` on simplices:
`B∫(Y(−, − ∧ ⟨k⟩))(⟨l⟩)_n = B∫Y(⟨l⟩ ∧ ⟨k⟩)_n`. -/
theorem shape_cartSmashShift_obj_obj (k l : FinPointed) (n : SimplexCategoryᵒᵖ) :
    ((shape.obj (((cartSmashShift SSet.{0}).obj Y).obj k)).obj l).obj n =
      ((shape.obj Y).obj (FinPointed.smash.obj (l, k))).obj n := rfl

/-- The evaluation formula of `ι`: `B∫σ` evaluated at `⟨k⟩` is `σ` evaluated at `(Δ^n, ⟨k⟩)`. -/
theorem mappingSpaceEval_mappingSpaceShape {n : SimplexCategoryᵒᵖ}
    (σ : (SimplicialPresheaf.mappingSpace X Y).obj n) (k : FinPointed) :
    SimplicialPresheaf.mappingSpaceEval _ _ ((mappingSpaceShape X Y).app n σ) k =
      SimplicialPresheaf.mappingSpaceEval X Y σ
        (op (ExtendedSimplex.cosimplicial.obj n.unop), k) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun g => NatTrans.app g n)
    (show mappingSpaceShape X Y ≫ end_.π _ k =
      (Functor.functorHomEquiv _ _ _).symm (mappingSpaceShapeApp X Y k) from end_.lift_π _ _ k)) σ
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  unfold SimplicialPresheaf.mappingSpaceEval
  erw [h]
  change SimplicialPresheaf.mappingSpaceEval X Y ((SimplicialPresheaf.mappingSpace X Y).map (𝟙 n) σ)
    _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- `ι` is natural in the target at the level of mapping spaces: `ι ∘ (h ∘ −) = (B∫h ∘ −) ∘ ι`. -/
theorem mappingSpaceShape_naturality {Y' : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}}
    (h : Y ⟶ Y') : mappingSpaceShape X Y ≫
      ((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op (shape.obj X))).map (shape.map h) =
      ((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).obj (op X)).map h ≫
        mappingSpaceShape X Y' := by
  apply end_.hom_ext
  intro k
  apply (Functor.functorHomEquiv _ _ _).injective
  refine Functor.HomObj.ext (funext fun n => funext fun σ => ?_)
  change SimplicialPresheaf.mappingSpaceEval _ _
      ((((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op (shape.obj X))).map
        (shape.map h)).app n ((mappingSpaceShape X Y).app n σ)) k =
    SimplicialPresheaf.mappingSpaceEval _ _ ((mappingSpaceShape X Y').app n
      ((((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).obj (op X)).map h).app
        n σ)) k
  rw [SimplicialPresheaf.mappingSpaceEval_postcomp, mappingSpaceEval_mappingSpaceShape]
  erw [mappingSpaceEval_mappingSpaceShape, SimplicialPresheaf.mappingSpaceEval_postcomp]
  rfl

/-- `ι` is objectwise composition: `ι(σ)` at `⟨l⟩` on `n`-simplices is `σ` at `(Δ^n, ⟨l⟩ ∧ ⟨k⟩)`. -/
theorem mappingSpaceEval_shapeComparison (k l : FinPointed) {n : SimplexCategoryᵒᵖ}
    (σ : (((cartInternalHom X).obj Y).obj k).obj n) :
    SimplicialPresheaf.mappingSpaceEval _ _ (((shapeComparison X Y).app k).app n σ) l =
      SimplicialPresheaf.mappingSpaceEval X (((cartSmashShift SSet.{0}).obj Y).obj k) σ
        (op (ExtendedSimplex.cosimplicial.obj n.unop), l) :=
  mappingSpaceEval_mappingSpaceShape X _ σ l

/-- `ι` is natural in the target `Y`: `ι ≫ (B∫h ∘ −) = (h ∘ −) ≫ ι`, as maps of Γ-spaces. -/
theorem shapeComparison_naturality {Y' : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}} (h : Y ⟶ Y') :
    shapeComparison X Y ≫ Functor.whiskerRight ((cartSmashShift SSet.{0}).map h)
      (shape ⋙ (eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op (shape.obj X))) =
      (cartInternalHom X).map h ≫ shapeComparison X Y' := by
  ext k : 2
  exact mappingSpaceShape_naturality X _ (((cartSmashShift SSet.{0}).map h).app k)

/-- Precomposition `Map(X, Y) ⟶ Map(X', Y)` with `g` is `− ∘ g(j)` at every `j`. -/
theorem precomp_π {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{0}} (g : X' ⟶ X)
    (Y : J ⥤ SSet.{0}) (j : J) :
    ((eHomFunctor SSet.{0} (J ⥤ SSet.{0})).map g.op).app Y ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X' Y j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j ≫
        eHomWhiskerRight SSet.{0} (g.app j) (Y.obj j) := by
  change ((λ_ _).inv ≫ Enriched.FunctorCategory.homEquiv SSet.{0} g ▷ _ ≫
    Enriched.FunctorCategory.enrichedComp SSet.{0} X' X Y) ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X' Y j = _
  rw [Category.assoc, Category.assoc]
  erw [Enriched.FunctorCategory.enrichedComp_π]
  erw [MonoidalCategory.whiskerRight_comp_tensorHom_assoc]
  erw [Enriched.FunctorCategory.homEquiv_apply_π]
  erw [MonoidalCategory.tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]
  rfl

/-- Evaluation of a precomposite: `(σ ∘ g)(j) = σ(j) ∘ g(j)`. -/
theorem mappingSpaceEval_precomp {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{0}} (g : X' ⟶ X)
    (Y : J ⥤ SSet.{0}) {n : SimplexCategoryᵒᵖ} (σ : (SimplicialPresheaf.mappingSpace X Y).obj n)
    (j : J) : SimplicialPresheaf.mappingSpaceEval X' Y
      ((((eHomFunctor SSet.{0} (J ⥤ SSet.{0})).map g.op).app Y).app n σ) j =
      (g.app j).app n ≫ SimplicialPresheaf.mappingSpaceEval X Y σ j := by
  have h3 := Functor.HomObj.congr_app (ConcreteCategory.congr_hom
    (congrArg (fun f => NatTrans.app f n) (precomp_π g Y j)) σ) n (𝟙 _)
  exact h3

/-- `ι` is natural in the source `X`: for `g : X' ⟶ X`, `ι ∘ (− ∘ g) = (− ∘ B∫g) ∘ ι`. -/
theorem mappingSpaceShape_naturality_left {X' : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}}
    (g : X' ⟶ X) :
    ((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).map g.op).app Y ≫
      mappingSpaceShape X' Y =
      mappingSpaceShape X Y ≫
        ((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).map (shape.map g).op).app
          (shape.obj Y) := by
  apply end_.hom_ext
  intro k
  apply (Functor.functorHomEquiv _ _ _).injective
  refine Functor.HomObj.ext (funext fun n => funext fun σ => ?_)
  change SimplicialPresheaf.mappingSpaceEval _ _ ((mappingSpaceShape X' Y).app n
      ((((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).map g.op).app Y).app
        n σ)) k =
    SimplicialPresheaf.mappingSpaceEval _ _
      ((((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).map (shape.map g).op).app
        (shape.obj Y)).app n ((mappingSpaceShape X Y).app n σ)) k
  erw [mappingSpaceEval_mappingSpaceShape, mappingSpaceEval_precomp, mappingSpaceEval_precomp,
    mappingSpaceEval_mappingSpaceShape]
  rfl

/-- `m_n` is postcomposition with `W(id ∧ φ_⟨n⟩)`. -/
theorem mappingSpaceEval_foldMultiplication (A W : FinPointed ⥤ SSet.{0}) (n : ℕ)
    (k l : FinPointed) {m : SimplexCategoryᵒᵖ}
    (σ : (((internalHom A).obj (((smashShift SSet.{0}).obj W).obj (FinPointed.of n))).obj k).obj
      m) :
    SimplicialPresheaf.mappingSpaceEval _ _ (((foldMultiplication A W n).app k).app m σ) l =
      SimplicialPresheaf.mappingSpaceEval _ _ σ l ≫
        (W.map (FinPointed.smash.map ((𝟙 _, FinPointed.fold n) :
          (FinPointed.smash.obj (l, k), FinPointed.of n) ⟶
            (FinPointed.smash.obj (l, k), FinPointed.of 1)))).app m :=
  SimplicialPresheaf.mappingSpaceEval_postcomp _ _ σ _ l

/-- `m_1` is the identity: the `1`-fold product is trivial. -/
theorem foldMultiplication_one (A W : FinPointed ⥤ SSet.{0}) :
    foldMultiplication A W 1 = 𝟙 _ := by
  simp only [foldMultiplication, FinPointed.fold_one, CategoryTheory.Functor.map_id]

/-- The pointed permutation `⟨n⟩ → ⟨n⟩` of `e`. -/
def permHom {n : ℕ} (e : Equiv.Perm (Fin n)) : FinPointed.of n ⟶ FinPointed.of n :=
  FinPointed.ofPartial fun i => some (e i)

/-- `φ_⟨n⟩ ∘ σ = φ_⟨n⟩` for a permutation `σ` of `⟨n⟩`. -/
theorem permHom_comp_fold {n : ℕ} (e : Equiv.Perm (Fin n)) :
    permHom e ≫ FinPointed.fold n = FinPointed.fold n :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by rcases o with _ | i <;> rfl))

/-- `m_n` is `Σ_n`-invariant: precomposing with `W(id ∧ σ)` for a permutation `σ` of `⟨n⟩`
leaves it unchanged (commutativity of the `n`-fold product). -/
theorem foldMultiplication_perm (A W : FinPointed ⥤ SSet.{0}) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (internalHom A).map (((smashShift SSet.{0}).obj W).map (permHom e)) ≫
      foldMultiplication A W n = foldMultiplication A W n := by
  rw [foldMultiplication, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    permHom_comp_fold]

end CategoryTheory.GammaObject

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}
  (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d) {j₀ : S.CartesianEmbedding}
  (Bord : S.SmoothBordismCategory d j₀) (C : SmoothMultisimplicialPresheaf (Fin d))

/-- `FFT_{d,T}(Z)` is the library's globular functor object `Fun⊗(Bord^Z_d, C)`. -/
theorem fieldTheoryFunctor_obj (Z : S.GeometricStructure d) :
    (fieldTheoryFunctor R Bord C).obj (op Z) =
      globularFunctorObject R (Bord.toFunctor.obj Z) C := rfl

/-- `FFT×_{d,T}(Z)` is the library's core of `Fun⊗(Bord^Z_d, C)`. -/
theorem fieldTheoryCoreFunctor_obj (Z : S.GeometricStructure d) :
    (fieldTheoryCoreFunctor R Bord C).obj (op Z) =
      SmoothMultisimplicialPresheaf.core R
        (globularFunctorObject R (Bord.toFunctor.obj Z) C) :=
  rfl

/-- A field theory is a vertex of the core at `(ℝ⁰, ⟨1⟩)`, not at the trivial level `⟨0⟩`. -/
theorem functorialFieldTheory_eq (Z : S.GeometricStructure d) :
    FunctorialFieldTheory R Bord C Z =
      ((SmoothMultisimplicialPresheaf.core R (globularFunctorObject R
        (Bord.toFunctor.obj Z) C)).obj (op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1)).obj
          (op ⦋0⦌) := rfl

/-- `FFT×_{d,T,F}(X) = FFT×_{d,T}(F(X))`. -/
theorem cosheafFieldTheoryFunctor_obj (F : SmallSmoothManifoldCat ⥤ S.GeometricStructure d)
    (M : SmallSmoothManifoldCat) : (cosheafFieldTheoryFunctor R Bord C F).obj (op M) =
      (fieldTheoryCoreFunctor R Bord C).obj (op (F.obj M)) := rfl

/-- A constant `F` (the untwisted case `F(X) = S` for every `X`) gives a constant functor. -/
theorem cosheafFieldTheoryFunctor_const_map (Z : S.GeometricStructure d)
    {M N : SmallSmoothManifoldCat} (f : M ⟶ N) :
    (cosheafFieldTheoryFunctor R Bord C ((Functor.const _).obj Z)).map f.op = 𝟙 _ := by
  change (fieldTheoryCoreFunctor R Bord C).map (𝟙 Z).op = 𝟙 _
  rw [op_id, CategoryTheory.Functor.map_id]

/-- The `n`-simplices of `B∫FFT×_{d,T,F}` at `⟨k⟩` are those of `FFT×_{d,T,F}(Δ^n)(ℝ⁰, ⟨k⟩)`. -/
theorem classifyingGammaSpace_obj_obj (F : SmallSmoothManifoldCat ⥤ S.GeometricStructure d)
    (j : S.CartesianEmbedding) (k : FinPointed) (n : ℕ) :
    ((classifyingGammaSpace R Bord C F j).obj k).obj (op ⦋n⦌) =
      (((cosheafFieldTheoryFunctor R Bord C F).obj
        (op (j.realise.obj (ExtendedSimplex.cartesianSpace n)))).obj
          (op (ExtendedSimplex.cartesianSpace 0), k)).obj (op ⦋n⦌) := rfl

/-- For constant `F = Z`, the vertices of `B∫FFT×` at `⟨1⟩` are the field theories with
structure `Z`. -/
theorem classifyingGammaSpace_const_vertices (Z : S.GeometricStructure d)
    (j : S.CartesianEmbedding) :
    ((classifyingGammaSpace R Bord C ((Functor.const _).obj Z) j).obj
      (FinPointed.of 1)).obj (op ⦋0⦌) = FunctorialFieldTheory R Bord C Z := rfl

/-- `C×_d(W → U)` is `FFT×_{d,C}` of the representable structure `W → U`. -/
theorem corePresheaf_obj (W : S.FEmb d) : (corePresheaf R Bord C).obj (op W) =
    (fieldTheoryCoreFunctor R Bord C).obj (op ((representableStructure S d).obj W)) := rfl

/-- The same on morphisms: `C×_d(φ)` is precomposition with `Bord^φ`. -/
theorem corePresheaf_map {W W' : S.FEmb d} (φ : W ⟶ W') : (corePresheaf R Bord C).map φ.op =
    (fieldTheoryCoreFunctor R Bord C).map ((representableStructure S d).map φ).op := rfl

/-- The same on morphisms: `FFT_{d,T}(f)` is `Fun⊗(Bord(f), C)`. -/
theorem fieldTheoryFunctor_map {Z Z' : S.GeometricStructure d} (f : Z ⟶ Z') :
    (fieldTheoryFunctor R Bord C).map f.op =
      (globularFunctorObjectFunctor R C).map (Bord.toFunctor.map f).op := rfl

/-- With terminal target, `Fun⊗(Y, ⊤)` has a global point: `Hom_Θ(A, g̃_*R⊤)` receives one from
`⊤ → R⊤` through the adjunctions `g̃^* ⊣ g̃_*` and `A ⊗ − ⊣ Hom_Θ(A, −)`. -/
def terminalPoint (Y : SmoothMultisimplicialPresheaf (Fin d)) :
    (Functor.const _).obj Δ[0] ⟶ globularFunctorObject R Y (⊤_ _) :=
  Functor.whiskerLeft thetaComparison
    ((SmoothGammaPresheaf.dayAdjunction (thetaPushforward.obj (R.obj.obj Y))).homEquiv
      ((Functor.const _).obj Δ[0]) _ ((thetaComparison.ranAdjunction _).homEquiv
        (((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj
          (thetaPushforward.obj (R.obj.obj Y))).obj ((Functor.const _).obj Δ[0])) _
          (terminal.from _ ≫ R.unit.app (⊤_ _))))

/-- Degenerate case: with terminal target every stage of `FFT×_{d,T}(Z)` has a vertex. -/
theorem nonempty_fieldTheoryCoreFunctor_terminal (Z : S.GeometricStructure d)
    (U : CartesianSpaceᵒᵖ) (k : FinPointed) :
    Nonempty ((((fieldTheoryCoreFunctor R Bord (⊤_ _)).obj (op Z)).obj (U, k)).obj
      (op ⦋0⦌)) :=
  ⟨((terminalPoint R (Bord.toFunctor.obj Z) ≫ R.unit.app _).app _).app _
    (SSet.yonedaEquiv (𝟙 Δ[0]))⟩

/-- Degenerate case: with terminal target a field theory exists (the trivial theory). -/
theorem nonempty_functorialFieldTheory_terminal (Z : S.GeometricStructure d) :
    Nonempty (FunctorialFieldTheory R Bord (⊤_ _) Z) :=
  nonempty_fieldTheoryCoreFunctor_terminal R Bord Z _ _

/-- `X ↦ X × Z`: maps from the reduced total space to `X`, times the structure `Z`. -/
def timesStructure (Z : S.GeometricStructure d) :
    SmallSmoothManifoldCat ⥤ S.GeometricStructure d :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (StructuredManifoldSite.FEmb.total S d ⋙
      S.reduction).op ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ) ⋙
    prod.functor.obj Z

/-- For `F(X) = X × Z` the functor is the untwisted `FFT×_{d,T}(X × Z)`. -/
theorem cosheafFieldTheoryFunctor_timesStructure_obj (Z : S.GeometricStructure d)
    (M : SmallSmoothManifoldCat) :
    (cosheafFieldTheoryFunctor R Bord C (timesStructure Z)).obj (op M) =
      (fieldTheoryCoreFunctor R Bord C).obj (op ((timesStructure Z).obj M)) := rfl

/-- Degenerate case: with terminal target every stage of `C×_d(W)` has a vertex. -/
theorem nonempty_corePresheaf_terminal (W : S.FEmb d) (U : CartesianSpaceᵒᵖ) (k : FinPointed) :
    Nonempty ((((corePresheaf R Bord (⊤_ _)).obj (op W)).obj (U, k)).obj (op ⦋0⦌)) :=
  nonempty_fieldTheoryCoreFunctor_terminal R Bord _ U k

/-- On a family `W`, the vertices of `C×_d` at `(ℝ⁰, ⟨1⟩)` are the field theories with the
representable structure `y(W)`. -/
theorem corePresheaf_vertices (W : S.FEmb d) :
    (((corePresheaf R Bord C).obj (op W)).obj
      (op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1)).obj (op ⦋0⦌) =
      FunctorialFieldTheory R Bord C ((representableStructure S d).obj W) :=
  rfl

end StructuredManifoldSite
