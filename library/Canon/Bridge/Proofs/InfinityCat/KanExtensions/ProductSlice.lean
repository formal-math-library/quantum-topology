import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Extension
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer

/-!
# Colimit cocones in families

If a property of the vertices of `M ⊗ Z` agrees, on the vertices lying over a vertex `z` of `Z`,
with a property of the vertices of `M`, then the slice of `M ⊗ Z` over `(x, z)` is the product of
the slices, and the slice over `z` contracts onto its identity.  So the colimit cocones over
`(x, z)` are those over `x` in the fibre, and a map given on the full part with such colimits
extends to a family of pointwise left Kan extensions.

## Main definitions

* `InfinityCat.KanExtensions.IsExtendedAt`: the colimit cocone at a vertex
* `InfinityCat.KanExtensions.fibreIncl`, `InfinityCat.KanExtensions.fibreSlice`

## Main results

* `InfinityCat.KanExtensions.isExtendedAt_fibre_iff`
* `InfinityCat.KanExtensions.exists_family_extension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open Canon.RelativeExtension (slice)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {M Z E : SSet.{u}}

/-- A map is extended at a vertex from the full part on a property if the slice over the vertex on
this part goes to a colimit cocone with point the value at the vertex. -/
def IsExtendedAt [SSet.Quasicategory E] (P : M _⦋0⦌ → Prop) (G : M ⟶ E) (x : M _⦋0⦌) : Prop :=
  SSet.IsColimitCylinder (sliceCylinder P x ≫ G) (G.app _ x)

/-- The fibre of a product over a vertex of the second factor. -/
def fibreIncl (z : Z _⦋0⦌) : M ⟶ M ⊗ Z :=
  lift (𝟙 M) (SSet.const z)

theorem fibreIncl_app (z : Z _⦋0⦌) (x : M _⦋0⦌) : (fibreIncl (M := M) z).app _ x = (x, z) :=
  Prod.ext rfl ((congrArg (fun g ↦ Z.map g z)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
      (Z.map_id_apply _ z))

variable (P₁ : M _⦋0⦌ → Prop) (P : (M ⊗ Z) _⦋0⦌ → Prop) (x : M _⦋0⦌) (z : Z _⦋0⦌)
  (hP : ∀ (v : M _⦋0⦌) (w : (SSet.overVertex z) _⦋0⦌),
    P (v, (SSet.overVertex.forget z).app _ w) ↔ P₁ v)

/-- The product of slices as the slice over the pair. -/
def prodSliceIso :
    (slice P ((x, z) : (M ⊗ Z) _⦋0⦌) : SSet.{u}) ≅ (slice P₁ x : SSet.{u}) ⊗ SSet.overVertex z where
  hom :=
    { app := fun m ↦ ↾fun σ ↦ (⟨⟨σ.1.1.1, congrArg Prod.fst σ.1.2⟩, fun i ↦
          (hP _ ((SSet.overVertex z).map (SimplexCategory.const ⦋0⦌ m.unop i).op
            ⟨σ.1.1.2, congrArg Prod.snd σ.1.2⟩)).1 (σ.2 i)⟩,
        ⟨σ.1.1.2, congrArg Prod.snd σ.1.2⟩) }
  inv :=
    { app := fun m ↦ ↾fun σ ↦ ⟨⟨(σ.1.1.1, σ.2.1), Prod.ext σ.1.1.2 σ.2.2⟩, fun i ↦
          (hP _ ((SSet.overVertex z).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ.2)).2
            (σ.1.2 i)⟩ }

/-- The slice over a vertex in the fibre, inside the slice over the pair. -/
def fibreSlice : (slice P₁ x : SSet.{u}) ⟶ (slice P ((x, z) : (M ⊗ Z) _⦋0⦌) : SSet.{u}) :=
  lift (𝟙 _) (SSet.const (SSet.overVertex.idVertex z)) ≫ (prodSliceIso P₁ P x z hP).inv

theorem rightAnodyne_fibreSlice : SSet.rightAnodyne (fibreSlice P₁ P x z hP) := by
  refine (SSet.rightAnodyne.cancel_right_of_respectsIso _ _).2 ?_
  have e : lift (𝟙 (slice P₁ x : SSet.{u})) (SSet.const (SSet.overVertex.idVertex z)) =
      lift (𝟙 (slice P₁ x : SSet.{u})) (SSet.toPt_o _) ≫
        (𝟙 (slice P₁ x : SSet.{u}) ⊗ₘ SSet.overVertex.idAt z) := by
    rw [CartesianMonoidalCategory.lift_map]
    rfl
  rw [e]
  have : IsIso (lift (𝟙 (slice P₁ x : SSet.{u})) (SSet.toPt_o _)) :=
    ⟨fst _ _, CartesianMonoidalCategory.lift_fst _ _,
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  refine (SSet.rightAnodyne.cancel_left_of_respectsIso _ _).2 ?_
  exact SSet.rightAnodyne_tensorHom (SSet.rightAnodyne.id_mem _)
    (SSet.overVertex.rightAnodyne_idAt z)

instance mono_fibreSlice : Mono (fibreSlice P₁ P x z hP) :=
  SSet.rightAnodyne_le_monomorphisms _ (rightAnodyne_fibreSlice P₁ P x z hP)

/-- The tautological cylinder over the pair restricts to that over the vertex in the fibre. -/
theorem fibreSlice_sliceCylinder :
    fibreSlice P₁ P x z hP ▷ Δ[1] ≫ sliceCylinder P ((x, z) : (M ⊗ Z) _⦋0⦌) =
      sliceCylinder P₁ x ≫ fibreIncl z := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine Prod.ext ?_ ?_
  · rfl
  show Z.map _ (Z.map _ (Z.map (SimplexCategory.σ 0).op z)) = _
  rw [← Z.map_comp_apply, ← Z.map_comp_apply]
  exact congrArg (fun g ↦ Z.map g z)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

variable [SSet.Quasicategory E]

include hP in
/-- The colimit cocones over a pair are those over the vertex in the fibre. -/
theorem isExtendedAt_fibre_iff (G : M ⊗ Z ⟶ E) :
    IsExtendedAt P G (x, z) ↔ IsExtendedAt P₁ (fibreIncl z ≫ G) x := by
  have h₁ : SSet.ι₁ ≫ sliceCylinder P ((x, z) : (M ⊗ Z) _⦋0⦌) ≫ G =
      SSet.const (G.app _ (x, z)) := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ G) (ι₁_sliceCylinder P _)).trans (SSet.const_comp _ _)
  refine (SSet.IsColimitCylinder.precomp_iff_rightAnodyne h₁ (fibreSlice P₁ P x z hP)
    (rightAnodyne_fibreSlice P₁ P x z hP)).symm.trans ?_
  rw [← Category.assoc, fibreSlice_sliceCylinder, Category.assoc]
  show _ ↔ SSet.IsColimitCylinder _ (G.app _ ((fibreIncl z).app _ x))
  rw [fibreIncl_app]

include hP in
/-- A colimit of the diagram on the slice in the fibre gives one on the slice over the pair. -/
theorem exists_colimit_of_fibre (u : ((M ⊗ Z).fullSubcomplex_o P : SSet.{u}) ⟶ E)
    {k : (slice P₁ x : SSet.{u}) ⊗ Δ[1] ⟶ E} {e : E _⦋0⦌}
    (hk₀ : SSet.ι₀ ≫ k = fibreSlice P₁ P x z hP ≫ sliceProj P _ ≫ u)
    (hk : SSet.IsColimitCylinder k e) :
    ∃ (k' : (slice P ((x, z) : (M ⊗ Z) _⦋0⦌) : SSet.{u}) ⊗ Δ[1] ⟶ E) (e' : E _⦋0⦌),
      SSet.ι₀ ≫ k' = sliceProj P _ ≫ u ∧ SSet.IsColimitCylinder k' e' := by
  have hk₁ : SSet.ι₁ ≫ k = SSet.const e := by
    obtain ⟨_, H, hH, -⟩ := hk
    rw [← hH]
    exact H.h₁
  obtain ⟨k', h₀, h₁, he⟩ := SSet.exists_cylinder_extension_rightAnodyne
    (fibreSlice P₁ P x z hP) (rightAnodyne_fibreSlice P₁ P x z hP) (sliceProj P _ ≫ u) hk₀ hk₁
  refine ⟨k', e, h₀,
    (SSet.IsColimitCylinder.precomp_iff_rightAnodyne h₁ _
      (rightAnodyne_fibreSlice P₁ P x z hP)).1 ?_⟩
  rwa [he]

omit x z hP

/-- A map on the full part whose diagrams on the slices in the fibres have colimits extends to
a family extended at each vertex of each fibre. -/
theorem exists_family_extension [SSet.Quasicategory M] [SSet.Quasicategory Z]
    (hP' : ∀ (x : M _⦋0⦌) (z : Z _⦋0⦌), ¬ P (x, z) → ∀ (v : M _⦋0⦌)
      (w : (SSet.overVertex z) _⦋0⦌), P (v, (SSet.overVertex.forget z).app _ w) ↔ P₁ v)
    (u : ((M ⊗ Z).fullSubcomplex_o P : SSet.{u}) ⟶ E)
    (hcol : ∀ (x : M _⦋0⦌) (z : Z _⦋0⦌) (h : ¬ P (x, z)),
      ∃ (k : (slice P₁ x : SSet.{u}) ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
        SSet.ι₀ ≫ k = fibreSlice P₁ P x z (hP' x z h) ≫ sliceProj P _ ≫ u ∧
          SSet.IsColimitCylinder k e) :
    ∃ G : M ⊗ Z ⟶ E, ((M ⊗ Z).fullSubcomplex_o P).ι ≫ G = u ∧
      ∀ (x : M _⦋0⦌) (z : Z _⦋0⦌), ¬ P (x, z) → IsExtendedAt P₁ (fibreIncl z ≫ G) x := by
  have : SSet.Quasicategory (M ⊗ Z) := SSet.quasicategory_tensor
  obtain ⟨G, hG, hGc⟩ := exists_extension u fun ⟨x, z⟩ h ↦ by
    obtain ⟨k, e, hk₀, hk⟩ := hcol x z h
    exact exists_colimit_of_fibre P₁ P x z (hP' x z h) u hk₀ hk
  exact ⟨G, hG, fun x z h ↦ (isExtendedAt_fibre_iff P₁ P x z (hP' x z h) G).1 (hGc (x, z) h)⟩

end InfinityCat.KanExtensions
