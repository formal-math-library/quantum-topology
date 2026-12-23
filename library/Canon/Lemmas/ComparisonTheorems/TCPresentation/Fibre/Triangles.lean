/-
Triangles of transformations of diagrams, read from maps on a product with a triangle.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.Criterion
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus

/-!
# Triangles of transformations of diagrams

* `ComparisonTheorems.TCPresentation.exists_triangles_of_square`: a square of maps as two triangles.
* `ComparisonTheorems.TCPresentation.exists_isReadAs_comp`: the third face of a triangle is read as the
  composite of the transformations of the other two.
* `ComparisonTheorems.TCPresentation.exists_comp_iso_of_isCoCartesianEdge`: 1-cells over the same map as a
  coCartesian 1-cell factor through it.
-/

universe v

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComparisonTheorems.TCPresentation

open Diagrams

section

variable {X K : SSet.{v}}

/-- The two triangles of a square of maps, with the same diagonal. -/
theorem exists_triangles_of_square [Quasicategory X] (S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) :
    ∃ T T' : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 2 ≫ T = ι₀ ≫ S ∧
      K ◁ stdSimplex.δ 0 ≫ T = ι₁ ▷ Δ[1] ≫ S ∧ K ◁ stdSimplex.δ 2 ≫ T' = ι₀ ▷ Δ[1] ≫ S ∧
        K ◁ stdSimplex.δ 0 ≫ T' = ι₁ ≫ S ∧
          K ◁ stdSimplex.δ 1 ≫ T = K ◁ stdSimplex.δ 1 ≫ T' := by
  let f : Monadicity.FamilyArrow (ι₀ ≫ ι₀ ≫ S) (ι₁ ≫ ι₀ ≫ S) := ⟨ι₀ ≫ S, rfl, rfl⟩
  let g : Monadicity.FamilyArrow (ι₁ ≫ ι₀ ≫ S) (ι₁ ≫ ι₁ ≫ S) :=
    ⟨ι₁ ▷ Δ[1] ≫ S, ι₀_comp_assoc _ _, ι₁_comp_assoc _ _⟩
  let f' : Monadicity.FamilyArrow (ι₀ ≫ ι₀ ≫ S) (ι₀ ≫ ι₁ ≫ S) :=
    ⟨ι₀ ▷ Δ[1] ≫ S, ι₀_comp_assoc _ _, ι₁_comp_assoc _ _⟩
  let g' : Monadicity.FamilyArrow (ι₀ ≫ ι₁ ≫ S) (ι₁ ≫ ι₁ ≫ S) := ⟨ι₁ ≫ S, rfl, rfl⟩
  obtain ⟨k, hk⟩ := f.exists_comp g
  obtain ⟨T, h₂, h₀, h₁⟩ := Monadicity.FamilyArrow.exists_triangle f g k hk
  obtain ⟨T', h₂', h₀', h₁'⟩ := Monadicity.FamilyArrow.exists_triangle f' g' k
    ((Monadicity.FamilyArrow.hom_comp_eq_of_square S f g f' g' rfl rfl rfl rfl).symm.trans hk)
  exact ⟨T, T', h₂, h₀, h₂', h₀', h₁.trans h₁'.symm⟩

end

section

variable {B : Type (v + 1)} [Bicategory.{v, v} B] {K : SSet.{v + 1}}

/-- A map on the product with a triangle is read as a triangle of transformations, if two of its
faces are read as given composable transformations. -/
theorem exists_isReadAs_comp {G : K ⊗ Δ[2] ⟶ duskinNerve B} {X Y Z : Diagrams K B} {Λ : X ⟶ Y}
    {F : Y ⟶ Z} (h₂ : IsReadAs (K ◁ stdSimplex.δ 2 ≫ G) Λ)
    (h₀ : IsReadAs (K ◁ stdSimplex.δ 0 ≫ G) F) :
    ∃ F' : X ⟶ Z, IsReadAs (K ◁ stdSimplex.δ 1 ≫ G) F' ∧ Nonempty (Λ ≫ F ≅ F') := by
  have h₂ := (δ_curry G 2).trans h₂
  have h₀ := (δ_curry G 0).trans h₀
  obtain ⟨F', hF'⟩ := exists_cellEdge_eq (x := X) (y := Z)
    (E := (duskinNerve (Diagrams K B)).δ 1 (curry (Diagram.homEquiv.symm G)))
    ((δ_comp_δ_apply (i := 1) (j := 1) le_rfl _).symm.trans
      ((congrArg ((duskinNerve (Diagrams K B)).δ 1) h₂).trans (δ_one_cellEdge Λ)))
    ((δ_comp_δ_apply (i := 0) (j := 0) le_rfl _).trans
      ((congrArg ((duskinNerve (Diagrams K B)).δ 0) h₀).trans (δ_zero_cellEdge F)))
  obtain ⟨θ, -⟩ := exists_cellTriangle_eq h₂ h₀ hF'.symm
  exact ⟨F', (δ_curry G 1).symm.trans hF'.symm, ⟨θ⟩⟩

/-- A constant homotopy on an edge is read as a constant transformation. -/
theorem isReadAs_constMap {x y : B} (f : x ⟶ y) :
    IsReadAs (snd K Δ[1] ≫ SSet.yonedaEquiv.symm (cellEdge f)) (constMap K f) := by
  have h : SSet.yonedaEquiv.symm (cellEdge f) = Diagram.homEquiv (cellEdge f) :=
    (Equiv.symm_apply_eq _).2 ((toHom_app_id _).symm.trans (SSet.yonedaEquiv_comp (𝟙 Δ[1]) _).symm)
  rw [IsReadAs, homEquiv_symm_comp, h]
  exact (congrArg (fun S : Diagram Δ[1] B => curry (S.comap (snd K Δ[1])))
    (Diagram.homEquiv.symm_apply_apply (cellEdge f))).trans
      ((constRead_app K _).symm.trans (constRead_cellEdge K f))

end

section

universe w w'

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {p : duskinNerve B ⟶ nerve D} {x y z : B} {e : x ⟶ y}

/-- A 1-cell over the same map as a coCartesian 1-cell factors through it. -/
theorem exists_comp_iso_of_isCoCartesianEdge (he : IsCoCartesianEdge p (cellEdge e)) {h : x ⟶ z}
    (hh : p.app _ (cellEdge h) = p.app _ (cellEdge e)) :
    ∃ g : y ⟶ z, p.app _ (cellEdge g) = (nerve D).σ 0 (p.app _ (cellVertex y)) ∧
      Nonempty (e ≫ g ≅ h) := by
  obtain ⟨S, hS, hpS⟩ := he.exists_simplex (m := 0) ![cellEdge e, cellEdge h, cellEdge e] (by
      intro a b hab ha hb
      fin_cases a <;> fin_cases b <;>
        first | (exact absurd hab (by decide)) | (exact absurd rfl ha) | skip
      · exact (δ_one_cellEdge e).trans (δ_one_cellEdge h).symm)
    ((nerve D).σ 1 (p.app _ (cellEdge e))) (by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact (δ_comp_σ_self_apply 1 _).trans hh.symm
      · exact δ_comp_σ_succ_apply 1 _) (by
      refine (congrArg (fun φ => (duskinNerve B).map φ (cellEdge e)) (Quiver.Hom.unop_inj ?_)).trans
        (ConcreteCategory.congr_hom ((duskinNerve B).map_id _) _)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
  obtain ⟨g, hg⟩ := exists_cellEdge_eq (x := y) (y := z) (E := (duskinNerve B).δ 0 S)
    ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) (hS 2 (by decide))).trans (δ_zero_cellEdge e)))
    ((δ_comp_δ_apply (i := 0) (j := 0) le_rfl S).symm.trans
      ((congrArg ((duskinNerve B).δ 0) (hS 1 (by decide))).trans (δ_zero_cellEdge h)))
  obtain ⟨θ, -⟩ := exists_cellTriangle_eq (hS 2 (by decide)) hg.symm (hS 1 (by decide))
  refine ⟨g, (congrArg (p.app _) hg).trans ((SSet.δ_naturality_apply p 0 S).trans
    ((congrArg ((nerve D).δ 0) hpS).trans ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
      (congrArg ((nerve D).σ 0) ?_)))), ⟨θ⟩⟩
  exact (SSet.δ_naturality_apply p 0 _).symm.trans (congrArg (p.app _) (δ_zero_cellEdge e))

end

section

variable {B C : Type (v + 1)} [Bicategory.{v, v} B] [Bicategory.{v, v} C]
  {J : StrictlyUnitaryPseudofunctor C B} {K : SSet.{v + 1}} {q : duskinNerve B ⟶ NFin.{v + 1}}

/-- Universality among some cocones passes along isomorphisms. -/
theorem Diagrams.IsUniversalAmong.of_iso {X : Diagrams K B} {Z : C}
    {P : ∀ (x : K _⦋0⦌) {W : C}, (X.as.obj x ⟶ J.obj W) → Prop} {F F' : X ⟶ const K (J.obj Z)}
    (hF : IsUniversalAmong J P F) (α : F ≅ F') : IsUniversalAmong J P F' where
  exists_iso G hG := by
    obtain ⟨g, ⟨β⟩⟩ := hF.exists_iso G hG
    exact ⟨g, ⟨(whiskerRightIso α (constMap K (J.map g))).symm ≪≫ β⟩⟩
  bijective {W} g g' := by
    have h : (fun θ : g ≅ g' => whiskerLeftIso F' ((constPseudofunctor K B).map₂Iso
        (J.map₂Iso θ))) = Iso.isoCongr (whiskerRightIso α (constMap K (J.map g)))
          (whiskerRightIso α (constMap K (J.map g'))) ∘ fun θ =>
            whiskerLeftIso F ((constPseudofunctor K B).map₂Iso (J.map₂Iso θ)) :=
      funext fun θ => Iso.ext ((Iso.eq_inv_comp _).2 (Bicategory.whisker_exchange _ _).symm)
    rw [h]
    exact (Equiv.bijective _).comp (hF.bijective g g')

end

end ComparisonTheorems.TCPresentation
