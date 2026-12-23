import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# Extensions by colimit cocones from a full part

For a property of the vertices of a quasicategory `X`, the slice over a vertex on the vertices
with the property carries a tautological cylinder into `X`.  A map to a quasicategory given on
the full part spanned by the property, whose diagrams on the slices over the other vertices have
colimits, extends to all of `X` so that these cylinders go to colimit cocones.  This is the
existence theorem for relative left Kan extensions over the category with one object.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.

## Main definitions

* `InfinityCat.KanExtensions.sliceProj`, `InfinityCat.KanExtensions.sliceCylinder`

## Main results

* `InfinityCat.KanExtensions.exists_extension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open Canon.RelativeExtension (slice)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {X E : SSet.{u}} (P : X _⦋0⦌ → Prop)

/-- The projection of a slice on the vertices with a property to the full part on them. -/
def sliceProj (x : X _⦋0⦌) :
    (slice P x : SSet.{u}) ⟶ (X.fullSubcomplex_o P : SSet.{u}) :=
  SSet.Subcomplex.lift ((slice P x).ι ≫ SSet.overVertex.forget x) (by
    rintro m - ⟨σ, rfl⟩
    exact Canon.RelativeExtension.forget_mem P σ)

/-- The tautological cylinder of a slice on the vertices with a property, ending at the vertex. -/
def sliceCylinder (x : X _⦋0⦌) : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  (slice P x).ι ▷ Δ[1] ≫ (SSet.overVertex.toConst x).h

/-- The tautological cylinder starts at the projection. -/
theorem ι₀_sliceCylinder (x : X _⦋0⦌) :
    SSet.ι₀ ≫ sliceCylinder P x = sliceProj P x ≫ (X.fullSubcomplex_o P).ι := by
  rw [sliceCylinder, SSet.ι₀_comp_assoc, (SSet.overVertex.toConst x).h₀]
  rfl

/-- The tautological cylinder ends at the vertex. -/
theorem ι₁_sliceCylinder (x : X _⦋0⦌) :
    SSet.ι₁ ≫ sliceCylinder P x = SSet.const x := by
  rw [sliceCylinder, SSet.ι₁_comp_assoc, (SSet.overVertex.toConst x).h₁, SSet.comp_const]

variable {P}

open Canon.RelativeExtension in
/-- A map on the full part spanned by a property, with colimits of its diagrams on the slices over
the other vertices, extends so that the cylinders of these slices go to colimit cocones. -/
theorem exists_extension [SSet.Quasicategory X] [SSet.Quasicategory E]
    (u : (X.fullSubcomplex_o P : SSet.{u}) ⟶ E)
    (hcol : ∀ x : X _⦋0⦌, ¬ P x → ∃ (k : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶ E) (z : E _⦋0⦌),
      SSet.ι₀ ≫ k = sliceProj P x ≫ u ∧ SSet.IsColimitCylinder k z) :
    ∃ G : X ⟶ E, (X.fullSubcomplex_o P).ι ≫ G = u ∧
      ∀ x : X _⦋0⦌, ¬ P x →
        SSet.IsColimitCylinder (KanExtensions.sliceCylinder P x ≫ G) (G.app _ x) := by
  let I := Discrete PUnit.{1}
  let star : I := ⟨⟨⟩⟩
  let p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I) :=
    SSet.const (ULift.up.{u} ((ComposableArrows.mk₀ star : ComposableArrows I 0)))
  let F : I ⥤ SSet.{u} := (Functor.const I).obj E
  have : ∀ c, SSet.Quasicategory (F.obj c) := fun _ ↦ inferInstanceAs (SSet.Quasicategory E)
  have hext : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (a b : (over p c : SSet.{u}).obj m),
      under a = under b → a = b := fun {c m} a b h ↦ by
    obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, a = Canon.RelativeExtension.mk p σ φ := ⟨_, _, eq_mk a⟩
    obtain ⟨τ, ψ, rfl⟩ : ∃ σ φ, b = Canon.RelativeExtension.mk p σ φ := ⟨_, _, eq_mk b⟩
    obtain rfl : σ = τ := h
    rw [Subsingleton.elim φ ψ]
  let Φ₀ : PartialSection p F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m :=
    { val := fun _ {m} x h ↦ u.app m ⟨under x, h⟩
      val_map := fun g x h _ ↦
        (congrArg (u.app _) (Subtype.ext rfl)).trans (NatTrans.naturality_apply u g ⟨under x, h⟩)
      val_push := fun _ _ _ _ ↦ rfl }
  have hΦ₀ : ∀ x (h : vertexObj p x ⟶ vertexObj p x),
      sliceDiagram p Φ₀ x h = KanExtensions.sliceProj P x ≫ u := fun x h ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
      congrArg (u.app m) (Subtype.ext rfl)
  obtain ⟨Φ, hΦ, hΦc⟩ := Canon.RelativeExtension.exists_extension Φ₀ fun x hx ↦ by
    obtain ⟨k, z, hk₀, hk⟩ := hcol x hx
    refine ⟨k, z, hk₀.trans (hΦ₀ x _).symm, fun c h ↦ ?_⟩
    exact (congrArg (SSet.IsColimitCylinder · _) (Category.comp_id k)).mpr hk
  let pt : ∀ {m : SimplexCategoryᵒᵖ} (σ : X.obj m), (over p star : SSet.{u}).obj m :=
    fun σ ↦ Canon.RelativeExtension.mk p σ (eqToHom (Subsingleton.elim _ _))
  let G : X ⟶ E :=
    { app := fun m ↦ ↾fun σ ↦ Φ.val star (pt σ) trivial
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (Φ.val_congr (hext _ ((over p star : SSet.{u}).map g (pt σ)) rfl) trivial trivial).trans
          (Φ.val_map g (pt σ) trivial trivial) }
  refine ⟨G, ?_, fun x hx ↦ ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    exact (hΦ star (pt σ.1) σ.2).trans (congrArg (u.app m) (Subtype.ext rfl))
  · have hh : vertexObj p x ⟶ star := eqToHom (Subsingleton.elim _ _)
    have h := hΦc x hx star hh
    have e₁ : Canon.RelativeExtension.sliceCocone p (P := P) Φ x hh =
        KanExtensions.sliceCylinder P x ≫ G :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Φ.val_congr (hext _ _ rfl) trivial trivial
    have e₂ : vertexValue p Φ x hh = G.app _ x := Φ.val_congr (hext _ _ rfl) trivial trivial
    rwa [e₁, e₂] at h

end InfinityCat.KanExtensions
