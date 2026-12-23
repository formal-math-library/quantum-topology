import Canon.Bridge.Proofs.InfinityCat.NerveCone.CofinalChange
import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinToCocone
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.FunctorChainClasses
import Canon.Lemmas.InfinityCat.KanExtension.JoinCocone
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Cocones induced from a discrete category

Let a functor `G` on the stage of the identities of `J` carry a cocone.  If at every object the
cocone of the discrete category over it is a colimit cocone in a quasicategory, and so is the
cocone on the discrete part, then the cocone on `J` is one: `G` is then the left Kan extension of
its discrete part (Lurie, *Higher topos theory*, Lemma 4.3.2.7).

## Main results

* `InfinityCat.NerveCone.cylinder_diagramChains`: cones and cocones of strict diagrams.
* `InfinityCat.NerveCone.isColimitCocone_of_identities`: the induced cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type (u + 1)} [Category.{0} K] {A : Type (u + 1)} [Category.{u} A]

/-- The folded prism in terms of the cocone. -/
theorem topIncl_foldFirst_comp (Γ : Join K (Fin 1) ⥤ A) :
    (Cyl.topIncl (K := K) (r := 0) ⋙ Cyl.foldFirst) ⋙ Γ =
      Functor.prod' (CategoryTheory.Prod.snd (K × Fin 1) (Fin 2))
          (CategoryTheory.Prod.fst (K × Fin 1) (Fin 2) ⋙ CategoryTheory.Prod.fst K (Fin 1)) ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ (coconeOfJoin Γ) : Fin 2 ⥤ K ⥤ A) := by
  have hr : ∀ i : Fin 1, (Join.right i : Join K (Fin 1)) = Join.right 0 := fun i =>
    congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨⟨k, i⟩, e⟩
    match e with
    | 0 => rfl
    | 1 => exact congrArg Γ.obj (hr i)
  · rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i' = 0 := Subsingleton.elim (α := Fin 1) _ _
    have h := leOfHom f.2
    match e, e' with
    | 0, 0 => exact heq_of_eq (Category.id_comp _).symm
    | 0, 1 => exact heq_of_eq (Category.comp_id _).symm
    | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
    | 1, 1 => exact heq_of_eq ((congrArg Γ.map (ULift.ext _ (𝟙 (Join.right 0 : Join K (Fin 1)))
        (Subsingleton.elim _ _))).trans ((Γ.map_id _).trans (Category.id_comp _).symm))

/-- The cocone of a strict cone is the homotopy of its transformation. -/
theorem cylinder_diagramChains {C : SSet.{u + 1}} (Φ : (nerve A : SSet.{u + 1}) ⟶ C)
    (Γ : Join K (Fin 1) ⥤ A) :
    cylinder K ≫ diagramChains Γ ≫ Φ = transformationHomotopy Φ (coconeOfJoin Γ) := by
  have e : cylinder K ≫ diagramChains Γ =
      (nerve K ◁ SSet.yonedaEquiv.symm (nerve.edgeMk (coconeOfJoin Γ)).edge) ≫
        evalChains K A := by
    ext ⟨⟨d⟩⟩ ⟨σ, e⟩
    exact congrArg (fun Ψ : (K × Fin (0 + 1)) × Fin 2 ⥤ A =>
      (((σ : ComposableArrows K d).prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ))).toFunctor).prod'
          (SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor ⋙ Ψ :
            ComposableArrows A d)) (topIncl_foldFirst_comp Γ)
  rw [← Category.assoc, e, transformationHomotopy, Category.assoc]

variable {C : SSet.{u + 1}} [Quasicategory C] (Φ : (nerve A : SSet.{u + 1}) ⟶ C)

/-- A strict cone is a colimit cone over a point exactly when its cocone is a colimit cocone. -/
theorem isColimitOver_diagramChains_iff (Γ : Join K (Fin 1) ⥤ A) :
    IsColimitOver (terminal.from C) (diagramChains Γ ≫ Φ) ↔
      IsColimitCocone (transformationHomotopy Φ (coconeOfJoin Γ))
        (Φ.app _ (nerveEquiv.symm (Γ.obj (Join.right 0)))) := by
  rw [isColimitOver_iff_isColimitCocone terminalIsTerminal, cylinder_diagramChains]
  exact iff_of_eq (congrArg (IsColimitCocone _) (congrArg (Φ.app _)
    (ComposableArrows.ext₀ rfl : (diagramChains Γ).app _ (rightVertex K 0 0) =
      nerveEquiv.symm (Γ.obj (Join.right 0)))))

open SectionKan in
/-- **The cocone induced from a discrete category is a colimit cocone.** -/
theorem isColimitCocone_of_identities {J : Type (u + 1)} [Category.{0} J]
    {G : Stage (fun _ : J => True) (identities J) ⥤ A} {Y : A}
    (c : G ⟶ (Functor.const _).obj Y)
    (hpoint : ∀ w, ¬ Stage.IsBottom (fun _ : J => True) (identities J) w →
      IsColimitCocone (transformationHomotopy Φ (coconeOfJoin
        (KanExtension.cone (Stage.IsBottom (fun _ : J => True) (identities J))
          (ComposableArrows.mk₀ w) ⋙ G))) (Φ.app _ (nerveEquiv.symm (G.obj w))))
    (hbottom : IsColimitCocone (transformationHomotopy Φ (coconeOfJoin
      (JoinChains.part 0 (Stage.IsBottom (fun _ : J => True) (identities J)) ⋙
        coneOfCocone c))) (Φ.app _ (nerveEquiv.symm Y))) :
    IsColimitCocone (transformationHomotopy Φ (Functor.whiskerLeft (Stage.top _ _) c :
      Stage.top (fun _ : J => True) (identities J) ⋙ G ⟶ (Functor.const J).obj Y))
      (Φ.app _ (nerveEquiv.symm Y)) := by
  let T := Stage (fun _ : J => True) (identities J)
  let P := Stage.IsBottom (fun _ : J => True) (identities J)
  let Γ : Join T (Fin 1) ⥤ A := coneOfCocone c
  let q : C ⟶ _ := terminal.from C
  have : InnerFibration q := (quasicategory_iff_innerFibration C).1 inferInstance
  have hΓ : IsColimitOver q (diagramChains Γ ≫ Φ) := by
    refine KanExtension.isColimitOver_of_restriction.{0, u + 1} (K := T) (P := P) (q := q)
      (diagramChains Γ ≫ Φ) (fun w hw => ?_) ?_
    · refine Eq.mp (congrArg (IsColimitOver q) ?_)
        ((isColimitOver_diagramChains_iff Φ (KanExtension.cone P (ComposableArrows.mk₀ w) ⋙ G)).2
          (hpoint w hw))
      ext d x
      rfl
    · exact Eq.mp (congrArg (IsColimitOver q) (by ext d x; rfl))
        ((isColimitOver_diagramChains_iff Φ (JoinChains.part 0 P ⋙ Γ)).2 hbottom)
  have hcof : IsCofinal (nerveMap (Stage.top (fun _ : J => True) (identities J))) :=
    isCofinal_nerveMap_of_adjunction (Adjunction.mkOfUnitCounit
      { unit := Stage.toTop _ _
        counit := eqToHom (Stage.top_proj _ _)
        left_triangle := by
          ext
          simp
          exact Category.id_comp _
        right_triangle := by
          ext
          simp
          exact Subtype.ext (Category.id_comp _) })
  have h := (isColimitCocone_cylinder_restrictIndex_iff hcof (diagramChains Γ ≫ Φ)).2
    (isColimitCocone_of_isColimitOver terminalIsTerminal q hΓ)
  let top := Stage.top (fun _ : J => True) (identities J)
  have e₁ : restrictIndex top ≫ diagramChains Γ =
      diagramChains (Join.mapPair top (𝟭 (Fin 1)) ⋙ Γ) := by
    ext d x
    rfl
  rw [← Category.assoc (restrictIndex _), e₁, cylinder_diagramChains] at h
  have e₂ : coconeOfJoin (Join.mapPair top (𝟭 (Fin 1)) ⋙ Γ) =
      (Functor.whiskerLeft top c : top ⋙ G ⟶ (Functor.const J).obj Y) := by
    ext a
    rfl
  exact (congrArg₂ IsColimitCocone (congrArg (transformationHomotopy Φ) e₂)
    (congrArg (Φ.app _) (ComposableArrows.ext₀ rfl))).mp h

end InfinityCat.NerveCone
