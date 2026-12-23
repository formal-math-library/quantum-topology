import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtendedColimits
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Extension from a full part and the slices of its inclusion

For the inclusion of the full part of a quasicategory on a property the slices `C ×_D D_{/d}` are
the slices on the vertices with the property.  So the pointwise extensions along the inclusion,
read on the collage, are the maps extended from the part, and every map is extended at the
vertices of the part.

See more: Lurie, *Higher topos theory*, Definition 4.3.2.2 and Proposition 4.3.2.15.

## Main results

* `InfinityCat.FullPart.isExtendedAt_of_mem`
* `InfinityCat.FullPart.isExtendedAt_iff_commaCone`
* `InfinityCat.FullPart.isExtendedAt_collage_iff`
* `InfinityCat.FullPart.hasColimitsAlong_iff`
* `InfinityCat.FullPart.exists_isCofinal_sliceToArrows`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet.mapCollage (IsSource inclBase proj)
open InfinityCat.KanExtensions (IsExtendedAt HasColimitsAlong sliceProj sliceCylinder comma
  commaProj commaCone)
open Canon.RelativeExtension (slice)

universe u

noncomputable section

namespace InfinityCat.FullPart

variable {X E : SSet.{u}} (P : X _⦋0⦌ → Prop)

/-- The two descriptions of a full part agree. -/
theorem fullSubcomplex_o_eq : X.fullSubcomplex_o P = fullSubcomplex X {v | P v} := by
  ext m x
  refine ⟨fun h v ↦ ?_, fun h i ↦ h _⟩
  rw [show v = SimplexCategory.const ⦋0⦌ m.unop (v.toOrderHom 0) by
    ext i; exact congrArg (fun k ↦ (v.toOrderHom k : ℕ)) (Subsingleton.elim (α := Fin 1) i 0)]
  exact h _

/-- A full part of a quasicategory is one. -/
instance quasicategory [Quasicategory X] : Quasicategory (X.fullSubcomplex_o P : SSet.{u}) := by
  rw [fullSubcomplex_o_eq P]
  infer_instance

/-- The inclusion of a full part of a quasicategory is fully faithful. -/
theorem isFullyFaithful_ι [Quasicategory X] : IsFullyFaithful (X.fullSubcomplex_o P).ι :=
  (fun A (hA : A = fullSubcomplex X {v | P v}) ↦ by
    subst hA
    exact isFullyFaithful_fullSubcomplex_ι _ : ∀ A : X.Subcomplex, A = fullSubcomplex X {v | P v} →
      IsFullyFaithful A.ι) _ (fullSubcomplex_o_eq P)

/-- The slice on the vertices with a property as the slice along the inclusion of the part. -/
def sliceToComma (x : X _⦋0⦌) :
    (slice P x : SSet.{u}) ⟶ comma (X.fullSubcomplex_o P).ι x :=
  SSet.Subcomplex.lift (lift (slice P x).ι (sliceProj P x)) (by
    rintro m - ⟨σ, rfl⟩
    rfl)

theorem sliceToComma_commaProj (x : X _⦋0⦌) :
    sliceToComma P x ≫ commaProj (X.fullSubcomplex_o P).ι x = sliceProj P x :=
  rfl

theorem sliceToComma_commaCone (x : X _⦋0⦌) :
    sliceToComma P x ▷ Δ[1] ≫ commaCone (X.fullSubcomplex_o P).ι x = sliceCylinder P x :=
  rfl

instance isIso_sliceToComma (x : X _⦋0⦌) : IsIso (sliceToComma P x) :=
  have : ∀ m, IsIso ((sliceToComma P x).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h), fun ⟨⟨σ, y⟩, hy⟩ ↦
      ⟨⟨σ, fun i ↦ (congrArg P ((congrArg (X.map _) hy).symm.trans
        (NatTrans.naturality_apply (overVertex.forget x) _ σ).symm)).mp (y.2 i)⟩,
        Subtype.ext (Prod.ext rfl (Subtype.ext hy))⟩⟩
  NatIso.isIso_of_isIso_app _

variable [Quasicategory E]

/-- Every map is extended at the vertices of the part. -/
theorem isExtendedAt_of_mem (G : X ⟶ E) {x : X _⦋0⦌} (hx : P x) : IsExtendedAt P G x := by
  have h₁ : ι₁ ≫ sliceCylinder P x ≫ G = SSet.const (G.app _ x) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (KanExtensions.ι₁_sliceCylinder P x)).trans
      (SSet.const_comp _ _))
  refine overVertex.isColimitCylinder_fullSlice hx h₁ (isEquivalenceEdge_of_edge_eq
    (e := Edge.mk' (E.σ 0 (G.app _ x))) ?_ (isEquivalenceEdge_σ _))
  show E.σ 0 (G.app _ x) = G.app _ (X.map _ (X.map _ (X.map _ x)))
  rw [← σ_naturality_apply]
  refine congrArg (G.app _) ?_
  show X.map _ x = _
  simp only [← Functor.map_comp_apply]
  exact congrArg (fun g ↦ X.map g x)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A map is extended from the part at a vertex exactly when it carries the cone on the slice
along the inclusion to a colimit cone. -/
theorem isExtendedAt_iff_commaCone (G : X ⟶ E) (x : X _⦋0⦌) :
    IsExtendedAt P G x ↔
      SSet.IsColimitCylinder (commaCone (X.fullSubcomplex_o P).ι x ≫ G) (G.app _ x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv (sliceToComma P x)) h
    rwa [← Category.assoc, ← sliceToComma_commaCone, ← comp_whiskerRight_assoc,
      IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at this
  · have := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (sliceToComma P x) h
    rwa [← Category.assoc, sliceToComma_commaCone] at this

/-- The diagrams on the slices along the inclusion have colimits exactly when those on the slices
on the vertices with the property have. -/
theorem hasColimitsAlong_iff (F : (X.fullSubcomplex_o P : SSet.{u}) ⟶ E) :
    HasColimitsAlong (X.fullSubcomplex_o P).ι F ↔ ∀ x : X _⦋0⦌,
      ∃ (k : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
        ι₀ ≫ k = sliceProj P x ≫ F ∧ SSet.IsColimitCylinder k e := by
  refine forall_congr' fun x ↦ ⟨fun ⟨k, e, hk₀, hk⟩ ↦ ?_, fun ⟨k, e, hk₀, hk⟩ ↦ ?_⟩
  · refine ⟨sliceToComma P x ▷ Δ[1] ≫ k, e, ?_,
      Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ hk⟩
    rw [SSet.ι₀_comp_assoc, hk₀]
    rfl
  · refine ⟨inv (sliceToComma P x) ▷ Δ[1] ≫ k, e, ?_,
      Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ hk⟩
    rw [SSet.ι₀_comp_assoc, hk₀, IsIso.inv_comp_eq]
    rfl

/-- A map is extended from the part at a vertex exactly when its composite with the projection
of the collage of the inclusion is extended there. -/
theorem isExtendedAt_collage_iff (G : X ⟶ E) (x : X _⦋0⦌) :
    IsExtendedAt (IsSource (X.fullSubcomplex_o P).ι) (proj _ ≫ G)
      ((inclBase (X.fullSubcomplex_o P).ι).app _ x) ↔ IsExtendedAt P G x := by
  refine Iff.trans ?_ (isExtendedAt_iff_commaCone P G x).symm
  let j := (X.fullSubcomplex_o P).ι
  let τ := SSet.mapCollage.toSlice j x
  refine ⟨fun h ↦ Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso τ h, fun h ↦ ?_⟩
  have := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv τ) h
  rwa [← KanExtensions.collageCone_proj, KanExtensions.collageCone, Category.assoc,
    Category.assoc, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
    Category.id_comp] at this

omit [Quasicategory E] in
/-- The slice maps cofinally to the arrows from the part into the vertex. -/
theorem exists_isCofinal_sliceToArrows [Quasicategory X] (x : X _⦋0⦌) :
    ∃ v : (slice P x : SSet.{u}) ⟶
        (arrowsInto (X.fullSubcomplex_o P).ι (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) : SSet.{u}),
      v ≫ arrowsInto.src _ _ = sliceProj P x ∧
        v ▷ Δ[1] ≫ arrowsInto.cyl _ _ = sliceCylinder P x ∧ SSet.IsCofinal v := by
  obtain ⟨v, hv, hvc, hcof⟩ :=
    KanExtensions.exists_isCofinal_commaToArrows (X.fullSubcomplex_o P).ι x
  have hiso : SSet.IsCofinal (sliceToComma P x) :=
    isCofinal_of_rightAnodyne (rightAnodyne.of_isIso (sliceToComma P x))
  exact ⟨sliceToComma P x ≫ v, by rw [Category.assoc, hv, sliceToComma_commaProj],
    by rw [comp_whiskerRight_assoc, hvc, sliceToComma_commaCone], hiso.comp hcof⟩

end InfinityCat.FullPart
