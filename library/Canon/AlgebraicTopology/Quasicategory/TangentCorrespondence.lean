import Canon.AlgebraicTopology.Quasicategory.TangentBundle
import Canon.AlgebraicTopology.Quasicategory.Correspondence
import Canon.AlgebraicTopology.Quasicategory.Operad.Correspondence
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
/-!
# The fundamental correspondence and the tangent correspondence

The fundamental correspondence of a simplicial set `C`, with its maps to `Δ¹` and to `C`, and the
tangent correspondence of an ∞-category `C` with a tangent bundle, with its map to the fundamental
correspondence.
-/

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace SSet

/-- The simplicial set over `B` whose `n`-simplices are the pairs `(σ, x)` of a simplex
`σ : Δⁿ ⟶ B` and an element `x` of `P(σ)`, for a presheaf `P` on `SSet/B`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def ofOverPresheaf {B : SSet.{u}} (P : (Over B)ᵒᵖ ⥤ Type u) : SSet.{u} where
  obj n := Σ σ : stdSimplex.obj n.unop ⟶ B, P.obj (op (Over.mk σ))
  map θ := ↾fun x => ⟨(SSet.stdSimplex.{u}).map θ.unop ≫ x.1,
    P.map (Over.homMk (U := Over.mk ((SSet.stdSimplex.{u}).map θ.unop ≫ x.1)) (V := Over.mk x.1)
      ((SSet.stdSimplex.{u}).map θ.unop) rfl).op x.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun ⟨σ, x⟩ => by
    have key : ∀ (σ' : stdSimplex.obj n.unop ⟶ B) (_ : σ' = σ) (g : Over.mk σ' ⟶ Over.mk σ),
        g.left = 𝟙 _ → (⟨σ', P.map g.op x⟩ : Σ σ : stdSimplex.obj n.unop ⟶ B,
          P.obj (op (Over.mk σ))) = ⟨σ, x⟩ := by
      rintro σ' rfl g hg
      obtain rfl : g = 𝟙 _ := Over.OverMorphism.ext hg
      rw [op_id, Functor.map_id_apply]
    exact key _ ((congrArg (· ≫ σ) ((SSet.stdSimplex.{u}).map_id _)).trans (Category.id_comp σ)) _
      ((SSet.stdSimplex.{u}).map_id _)
  map_comp {a b c} θ₁ θ₂ := ConcreteCategory.hom_ext _ _ fun ⟨σ, x⟩ => by
    have key : ∀ (g₁ : stdSimplex.obj b.unop ⟶ stdSimplex.obj a.unop)
        (g₂ : stdSimplex.obj c.unop ⟶ stdSimplex.obj b.unop) (σ' : stdSimplex.obj c.unop ⟶ B)
        (_ : σ' = g₂ ≫ g₁ ≫ σ) (g : Over.mk σ' ⟶ Over.mk σ), g.left = g₂ ≫ g₁ →
        (⟨σ', P.map g.op x⟩ : Σ σ : stdSimplex.obj c.unop ⟶ B, P.obj (op (Over.mk σ))) =
          ⟨g₂ ≫ g₁ ≫ σ, P.map (Over.homMk (U := Over.mk (g₂ ≫ g₁ ≫ σ))
            (V := Over.mk (g₁ ≫ σ)) g₂ rfl).op
              (P.map (Over.homMk (U := Over.mk (g₁ ≫ σ)) (V := Over.mk σ) g₁ rfl).op x)⟩ := by
      rintro g₁ g₂ σ' rfl g hg
      obtain rfl : g = Over.homMk (V := Over.mk (g₁ ≫ σ)) g₂ rfl ≫
          Over.homMk (U := Over.mk (g₁ ≫ σ)) (V := Over.mk σ) g₁ rfl := Over.OverMorphism.ext hg
      rw [op_comp, Functor.map_comp_apply]
    exact key _ _ _ ((congrArg (· ≫ σ) ((SSet.stdSimplex.{u}).map_comp θ₂.unop θ₁.unop)).trans
      (Category.assoc _ _ _)) _ ((SSet.stdSimplex.{u}).map_comp θ₂.unop θ₁.unop)

/-- The projection `(σ, x) ↦ σ` of `ofOverPresheaf P` to `B`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def ofOverPresheaf.proj {B : SSet.{u}} (P : (Over B)ᵒᵖ ⥤ Type u) : ofOverPresheaf P ⟶ B where
  app _ := ↾fun x => yonedaEquiv x.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    (yonedaEquiv_naturality θ.unop x.1).symm

/-- The map `(σ, x) ↦ (σ, α x)` induced by a map of presheaves `α : P ⟶ Q`.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def ofOverPresheaf.map {B : SSet.{u}} {P Q : (Over B)ᵒᵖ ⥤ Type u} (α : P ⟶ Q) :
    ofOverPresheaf P ⟶ ofOverPresheaf Q where
  app _ := ↾fun x => ⟨x.1, α.app _ x.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (Sigma.mk (β := fun σ : stdSimplex.obj _ ⟶ B => Q.obj (op (Over.mk σ))) _)
      (NatTrans.naturality_apply α _ x.2)

/-- The evaluation `(σ, c) ↦ c` of the simplicial set of pairs `(σ, c : Δⁿ ⟶ C)` to `C`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def ofOverPresheaf.eval {B C : SSet.{u}} :
    ofOverPresheaf ((Over.forget B).op ⋙ yoneda.obj C) ⟶ C where
  app _ := ↾fun x => yonedaEquiv x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    (yonedaEquiv_naturality θ.unop x.2).symm

/-- `A ↦ Ā` (`SSet.deltaOneBar`) as a functor on `SSet/Δ¹`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
Catalogue: ht-not-the-bar-construction-a-bar-and-inclusion-a-for-a-simplicial. -/
@[simps]
def barOverFunctor : Over (Δ[1] : SSet.{u}) ⥤ SSet.{u} where
  obj X := deltaOneBar X.hom
  map {X Y} g := Subcomplex.lift ((deltaOneBar X.hom).ι ≫ Δ[1] ◁ g.left) (by
    rintro m _ ⟨x, rfl⟩
    have e : Δ[1] ◁ g.left ≫ Δ[1] ◁ Y.hom = Δ[1] ◁ X.hom := by
      rw [← whiskerLeft_comp, Over.w]
    exact (congrArg (fun φ => φ.app m x.1 ∈ upperTriangle.obj m) e).mpr x.2)
  map_id _ := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Over.id_left, whiskerLeft_id, Category.comp_id, Subcomplex.lift_ι, Category.id_comp]
  map_comp _ _ := by rw [← cancel_mono (Subcomplex.ι _)]; rfl

/-- The *fundamental correspondence* `M₀(C)`: the simplicial set over `Δ¹` with
`Hom_{Δ¹}(A, M₀(C)) ≃ Hom(Ā, C)`; its `n`-simplices are the pairs `(σ : Δⁿ ⟶ Δ¹, τ : Δⁿ‾ ⟶ C)`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def fundamentalCorrespondence (C : SSet.{u}) : SSet.{u} :=
  ofOverPresheaf (barOverFunctor.op ⋙ yoneda.obj C)

/-- The structure map `p : M₀(C) ⟶ Δ¹`, `(σ, τ) ↦ σ`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def fundamentalCorrespondence.toDeltaOne (C : SSet.{u}) : fundamentalCorrespondence C ⟶ Δ[1] :=
  ofOverPresheaf.proj _

/-- `ψ` (`SSet.deltaOneBarIncl`) as a natural transformation from the forgetful functor
`SSet/Δ¹ ⥤ SSet` to `A ↦ Ā`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
Catalogue: ht-not-the-bar-construction-a-bar-and-inclusion-a-for-a-simplicial. -/
@[simps]
def toBarOverNatTrans : Over.forget (Δ[1] : SSet.{u}) ⟶ barOverFunctor where
  app X := deltaOneBarIncl X.hom
  naturality X Y g := by
    refine (cancel_mono (Subcomplex.ι _)).1 ?_
    change g.left ≫ lift _ (𝟙 _) = lift _ (𝟙 _) ≫ Δ[1] ◁ g.left
    rw [comp_lift, lift_whiskerLeft, Category.comp_id, Category.id_comp]
    congr 1
    all_goals first | rfl | exact Over.w g

/-- The map `q : M₀(C) ⟶ C` induced by the inclusions `ψ_A`, `(σ, τ) ↦ τ ∘ ψ`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def fundamentalCorrespondence.toBase (C : SSet.{u}) : fundamentalCorrespondence C ⟶ C :=
  ofOverPresheaf.map (Functor.whiskerRight (NatTrans.op toBarOverNatTrans) (yoneda.obj C)) ≫
    ofOverPresheaf.eval

/-- The *fundamental projection* `M₀(C) ⟶ C × Δ¹`, `(q, p)`.
See more: Lurie, Higher Algebra, Notation 7.3.6.4.
See more: Lurie, Higher Algebra, Notation 7.3.6.4, continued.
Catalogue: ht-def-fundamental-correspondence-of-an-category. -/
def fundamentalProjection (C : SSet.{u}) : fundamentalCorrespondence C ⟶ C ⊗ Δ[1] :=
  lift (fundamentalCorrespondence.toBase C) (fundamentalCorrespondence.toDeltaOne C)

/-- `A₁ = A ×_{Δ¹} {1}`, the inverse image of the vertex `{1}` under `f : A ⟶ Δ¹`.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def fiberOverOne {A : SSet.{u}} (f : A ⟶ Δ[1]) : A.Subcomplex :=
  (stdSimplex.face {1}).preimage f

/-- `A ↦ A₁` as a functor on `SSet/Δ¹`.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
@[simps]
def fiberOverOneFunctor : Over (Δ[1] : SSet.{u}) ⥤ SSet.{u} where
  obj X := fiberOverOne X.hom
  map {X Y} g := Subcomplex.lift ((fiberOverOne X.hom).ι ≫ g.left) (by
    rintro m _ ⟨x, rfl⟩
    exact (congrArg (fun φ => φ.app m x.1 ∈ (stdSimplex.face.{u} (n := 1) {1}).obj m)
      (Over.w g)).mpr x.2)
  map_id _ := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Over.id_left, Category.comp_id, Subcomplex.lift_ι, Category.id_comp]
  map_comp _ _ := by rw [← cancel_mono (Subcomplex.ι _)]; rfl

/-- The inclusion `Δ¹ × A₁ ⟶ Ā` (over `1` every `t ∈ Δ¹` satisfies `t ≤ 1`).
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def fiberOverOneToBar {A : SSet.{u}} (f : A ⟶ Δ[1]) :
    Δ[1] ⊗ (fiberOverOne f : SSet.{u}) ⟶ deltaOneBar f :=
  Subcomplex.lift (Δ[1] ◁ (fiberOverOne f).ι) (by
    rintro m _ ⟨⟨t, a, ha⟩, rfl⟩
    refine le_sSup (s := {B | ∀ s ∈ B.obj (op ⦋0⦌), _})
      (a := (stdSimplex.face {1}).preimage (snd Δ[1] Δ[1])) (fun s hs => ?_) m ha
    have h : stdSimplex.obj₀Equiv s.2 = 1 := Finset.mem_singleton.1
      ((stdSimplex.obj₀Equiv_symm_mem_face_iff {1} _).1 (by rwa [Equiv.symm_apply_apply]))
    exact (Fin.le_last _).trans_eq h.symm)

/-- The presheaf `A ↦ Hom(Ā, C) ×_{Hom(Δ¹ × A₁, C)} Hom(A₁, T)` on `SSet/Δ¹` of HA
Proposition 7.3.6.3: pairs `(τ, y)` agreeing on `Δ¹ × A₁`, `y` through `G` and uncurried.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def tangentCorrespondencePresheaf (C : SSet.{u}) {T : SSet.{u}} (G : T ⟶ (ihom Δ[1]).obj C) :
    Subfunctor (FunctorToTypes.prod (barOverFunctor.op ⋙ yoneda.obj C)
      (fiberOverOneFunctor.op ⋙ yoneda.obj T)) where
  obj X := {z | fiberOverOneToBar X.unop.hom ≫ (show (deltaOneBar X.unop.hom : SSet) ⟶ C from z.1) =
    uncurry ((show (fiberOverOne X.unop.hom : SSet) ⟶ T from z.2) ≫ G)}
  map {X Y} g := by
    intro z h
    have key : fiberOverOneToBar Y.unop.hom ≫ barOverFunctor.map g.unop =
        Δ[1] ◁ fiberOverOneFunctor.map g.unop ≫ fiberOverOneToBar X.unop.hom := by
      rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z.1) key).trans
      ((Category.assoc _ _ _).trans ((congrArg _ h).trans ((uncurry_natural_left _ _).symm.trans
        (congrArg uncurry (Category.assoc _ _ _).symm)))))

/-- The *tangent correspondence* `MT(C)` of a presentable ∞-category `C` with tangent bundle
`G : T_C ⟶ Fun(Δ¹, C)`: HA Proposition 7.3.6.3 applied to `M₀(C)` and `G`, with
`Hom_{Δ¹}(A, MT(C)) = Hom(Ā, C) ×_{Hom(A₁, Fun(Δ¹, C))} Hom(A₁, T_C)`.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def tangentCorrespondence (C : SSet.{u}) {T : SSet.{u}} (G : T ⟶ (ihom Δ[1]).obj C)
    (_ : IsTangentBundle.{w} C G) : SSet.{u} :=
  ofOverPresheaf (tangentCorrespondencePresheaf C G).toFunctor

/-- The map `MT(C) ⟶ M₀(C)` forgetting the `T_C`-component.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def tangentCorrespondence.toFundamental (C : SSet.{u}) {T : SSet.{u}}
    (G : T ⟶ (ihom Δ[1]).obj C) (hG : IsTangentBundle.{w} C G) :
    tangentCorrespondence C G hG ⟶ fundamentalCorrespondence C :=
  ofOverPresheaf.map ((tangentCorrespondencePresheaf C G).ι ≫ FunctorToTypes.prod.fst)

/-- The projection `π : MT(C) ⟶ Δ¹ × C`, through `M₀(C) ⟶ C × Δ¹`.
See more: Lurie, Higher Algebra, Definition 7.3.6.9.
Catalogue: ht-def-tangent-correspondence. -/
def tangentCorrespondence.proj (C : SSet.{u}) {T : SSet.{u}} (G : T ⟶ (ihom Δ[1]).obj C)
    (hG : IsTangentBundle.{w} C G) : tangentCorrespondence C G hG ⟶ Δ[1] ⊗ C :=
  lift (toFundamental C G hG ≫ fundamentalCorrespondence.toDeltaOne C)
    (toFundamental C G hG ≫ fundamentalCorrespondence.toBase C)

end SSet
