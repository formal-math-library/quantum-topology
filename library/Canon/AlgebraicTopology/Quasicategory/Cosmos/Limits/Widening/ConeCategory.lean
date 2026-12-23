import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits

universe v u

namespace ConeCategoryWidening

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite InfinityCosmos

section Point

/-- The transpose of the left unitor `1 ⊗ X ⟶ X` is an isomorphism `X ⟶ [1, X]`. -/
theorem isIso_curry_leftUnitor (X : SSet.{v}) : IsIso (MonoidalClosed.curry (λ_ X).hom) :=
  ⟨(λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{v})).app X,
    by rw [leftUnitor_inv_naturality_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      Iso.inv_hom_id],
    by rw [← MonoidalClosed.curry_natural_left, leftUnitor_naturality, Iso.hom_inv_id_assoc,
      ← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry]⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The cotensor `A^1 = A` of an object `A` by the point, whose counit `1 ⟶ Fun(A, A)` names
the automorphism `σ` of `A`. -/
noncomputable def pointCotensor (A : C) (σ : A ≅ A) : Cotensor (𝟙_ SSet.{v}) A where
  obj := A
  counit := eHomEquiv SSet σ.hom
  isIso_comparison m := by
    have e : cotensorComparison SSet (eHomEquiv SSet σ.hom) m = MonoidalClosed.curry (λ_ _).hom ≫
        (ihom (𝟙_ SSet.{v})).map (eHomWhiskerLeft SSet m σ.hom) := by
      rw [← MonoidalClosed.curry_natural_right, cotensorComparison, eHomWhiskerLeft,
        ← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc]
    have : IsIso (eHomWhiskerLeft SSet m σ.hom) :=
      ⟨eHomWhiskerLeft SSet m σ.inv,
        by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id],
        by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id]⟩
    have := isIso_curry_leftUnitor (sHom m A)
    rw [e]
    infer_instance

/-- Over the point cotensor whose counit names the identity, `𝟙 A` is the constant diagram
functor, in every simplicial category. -/
theorem isConstantDiagram_pointCotensor (A : C) :
    IsConstantDiagram (pointCotensor A (Iso.refl A)) (𝟙 A) := by
  change eHomEquiv SSet (𝟙 A) ≫ eHomWhiskerRight SSet (𝟙 A) A =
    SSet.const (homEquiv' A A (𝟙 A))
  rw [eHomWhiskerRight_id, Category.comp_id]
  exact ((SSet.unitHomEquiv _).symm_apply_apply _).symm

end Point

section Horn

open SSet

/-- The width, first fact: in the simplicial category `sSet` (not an ∞-cosmos), `𝟙` is the
constant diagram functor of the point cotensor of the inner horn `Λ[2, 1]` (not an
∞-category). Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem isConstantDiagram_pointCotensor_horn :
    IsConstantDiagram (C := SSet.{0}) (pointCotensor (Λ[2, 1] : SSet.{0}) (Iso.refl _)) (𝟙 _) :=
  isConstantDiagram_pointCotensor _

/-- The constant map `B ⟶ Fun(Δ⁰, B)`, sending an `n`-simplex `b` to the family whose component at
`f : n ⟶ m` is the constant map at `B.map f b`. -/
noncomputable def toSHomPoint (B : SSet.{u}) : B ⟶ sHom (Δ[0] : SSet.{u}) B :=
  (Functor.functorHomEquiv Δ[0] B B).symm
    { app _ b := TypeCat.ofHom fun _ ↦ b }

/-- The constant map `B ⟶ Fun(Δ⁰, B)` is an isomorphism. -/
theorem isIso_toSHomPoint (B : SSet.{u}) : IsIso (toSHomPoint B) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((toSHomPoint B).app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun b b' h ↦ ?_, fun φ ↦ ⟨φ.app n (𝟙 n) (SSet.stdSimplex.const 0 0 n), ?_⟩⟩
    · have h' := ConcreteCategory.congr_hom
        (Functor.HomObj.congr_app h n (𝟙 n)) (SSet.stdSimplex.const 0 0 n)
      have h'' : B.map (𝟙 n) b = B.map (𝟙 n) b' := h'
      simpa only [CategoryTheory.Functor.map_id, id_apply] using h''
    · refine Functor.functorHom_ext fun m f ↦ ?_
      ext x
      have h' := ConcreteCategory.congr_hom (φ.naturality f (𝟙 n))
        (SSet.stdSimplex.const 0 0 n)
      have h'' : φ.app m f ((Δ[0] : SSet.{u}).map f (SSet.stdSimplex.const 0 0 n)) =
          B.map f (φ.app n (𝟙 n) (SSet.stdSimplex.const 0 0 n)) := by
        simpa only [Functor.rightOp_obj, Fin.isValue, Functor.flip_obj_map, yoneda_map_app,
          Functor.flip_obj_obj, yoneda_obj_obj, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Category.id_comp, comp_apply] using h'
      have hx : x = (Δ[0] : SSet.{u}).map f (SSet.stdSimplex.const 0 0 n) :=
        SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
      rw [hx]
      exact h''.symm
  exact NatIso.isIso_of_isIso_app _

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend to
`Δ[2]`, and the image of the top simplex would have all three vertices. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The width, second fact: `sSet` is not quasi-categorically enriched, as `Fun(Δ⁰, Λ[2, 1])`,
isomorphic to `Λ[2, 1]`, is not a quasi-category. An ∞-cosmos is quasi-categorically enriched,
so the simplicial category of the first fact is excluded by the source's standing assumption.
Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem not_isQuasicategoricallyEnriched_sSet : ¬ IsQuasicategoricallyEnriched SSet.{0} := by
  intro h
  have hq := h.quasicategory (Δ[0] : SSet.{0}) (Λ[2, 1] : SSet.{0})
  have := isIso_toSHomPoint (Λ[2, 1] : SSet.{0})
  refine not_quasicategory_horn ⟨?_⟩
  intro n i σ₀ h0 hn
  obtain ⟨σ, hσ⟩ := hq.hornFilling' (σ₀ ≫ toSHomPoint _) h0 hn
  exact ⟨σ ≫ inv (toSHomPoint _), by
    rw [← Category.assoc, ← hσ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

end Horn

end ConeCategoryWidening
