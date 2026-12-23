import Canon.Lemmas.EtaleDuality.Engine.AffinePush
import Canon.Lemmas.EtaleDuality.StalkCriterion
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.StrictLocalization

/-!
# Stalks as values at rings of germs

Let `P` be a presheaf on the schemes over the spectrum of a ring `A` that commutes with filtered
colimits of `A`-algebras. Its stalk at a geometric point of the spectrum of `A` is the value at the
strict localisation `germs` of `A` at this point.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open StatementNotions.EtaleCohomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

variable (A : Type u) [CommRing A]

/-- The spectra of algebras over `A`, as schemes over the spectrum of `A`. -/
def specOver : CommAlgCat.{u} A ⥤ (Over (Spec (.of A)))ᵒᵖ where
  obj E := op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A E))))
  map {E E'} f := (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A E'))))
    (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A E))))
    (Spec.map (CommRingCat.ofHom f.hom.toRingHom)) (by
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      ext x
      exact f.hom.commutes x)).op
  map_id E := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Spec.map_id (.of E)))
  map_comp f g := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Spec.map_comp
    (CommRingCat.ofHom f.hom.toRingHom) (CommRingCat.ofHom g.hom.toRingHom)))

variable {A} {E E' : Type u} [CommRing E] [Algebra A E] [Algebra.Etale A E] [CommRing E']
  [Algebra A E'] [Algebra.Etale A E']

variable (A E) in
/-- The spectrum of an étale algebra over `A`, as an étale scheme over the spectrum of `A`. -/
def etaleSpec : (Spec (.of A)).Etale :=
  have := AffineEtale.etale_specMap (R := A) (S := E)
  Etale.mk (specMap A E)

/-- The morphism of spectra for a homomorphism of étale algebras. -/
def etaleSpecMap (f : E →ₐ[A] E') : etaleSpec A E' ⟶ etaleSpec A E :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom))
    (Over.w ((specOver A).map (CommAlgCat.ofHom f)).unop)

section Stalk

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]

/-- The geometric point of an étale neighbourhood. -/
def neighbourhoodPoint (N : Neighbourhood (CommAlgCat.of A Ω)) :
    (pointSmallEtale (specMap A Ω)).fiber.obj (etaleSpec A N.left.obj) :=
  ((specOver A).map N.hom).unop

/-- Every geometric point of an étale scheme over an affine scheme has a neighbourhood that is the
spectrum of an étale algebra. -/
theorem exists_neighbourhood {V : (Spec (.of A)).Etale}
    (v : (pointSmallEtale (specMap A Ω)).fiber.obj V) :
    ∃ (N : Neighbourhood (CommAlgCat.of A Ω)) (k : etaleSpec A N.left.obj ⟶ V),
      (pointSmallEtale (specMap A Ω)).fiber.map k (neighbourhoodPoint N) = v := by
  let v' : Spec (.of Ω) ⟶ V.left := v.left
  obtain ⟨B, hB, hv, -⟩ := exists_isAffineOpen_mem_and_subset (X := V.left) (x := v' default)
    (U := ⊤) trivial
  let l : Spec (.of Ω) ⟶ Spec Γ(V.left, B) := IsOpenImmersion.lift hB.fromSpec v' (by
    rintro _ ⟨x, rfl⟩
    rw [hB.range_fromSpec, Subsingleton.elim x default]
    exact hv)
  have hl : l ≫ hB.fromSpec = v' := IsOpenImmersion.lift_fac _ _ _
  let ψ : CommRingCat.of A ⟶ Γ(V.left, B) := Spec.preimage (hB.fromSpec ≫ V.hom)
  have hψ : Spec.map ψ = hB.fromSpec ≫ V.hom := Spec.map_preimage _
  let χ : Γ(V.left, B) ⟶ CommRingCat.of Ω := Spec.preimage l
  have hχ : Spec.map χ = l := Spec.map_preimage _
  let := ψ.hom.toAlgebra
  have : Etale (Spec.map ψ) := by
    rw [hψ]
    infer_instance
  have : Algebra.Etale A Γ(V.left, B) := (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
  have h : ψ ≫ χ = CommRingCat.ofHom (algebraMap A Ω) := Spec.map_injective (by
    rw [Spec.map_comp, hψ, hχ, ← Category.assoc, hl]
    exact Over.w v)
  let N : Neighbourhood (CommAlgCat.of A Ω) :=
    .of (E := Γ(V.left, B)) ⟨χ.hom, fun a ↦ congr(($h).hom a)⟩
  exact ⟨N, MorphismProperty.Over.homMk hB.fromSpec hψ.symm, Over.OverMorphism.ext
    ((congrArg (· ≫ hB.fromSpec) hχ).trans hl)⟩

/-- Morphisms of spectra that keep the geometric points are morphisms of neighbourhoods. -/
theorem exists_hom_neighbourhood {N N' : Neighbourhood (CommAlgCat.of A Ω)}
    (f : etaleSpec A N'.left.obj ⟶ etaleSpec A N.left.obj)
    (h : (pointSmallEtale (specMap A Ω)).fiber.map f (neighbourhoodPoint N') =
      neighbourhoodPoint N) : ∃ g : N ⟶ N', etaleSpecMap g.left.hom.hom = f := by
  let φ : CommRingCat.of N.left.obj ⟶ CommRingCat.of N'.left.obj := Spec.preimage f.left
  have hφ : Spec.map φ = f.left := Spec.map_preimage _
  have h₁ : CommRingCat.ofHom (algebraMap A N.left.obj) ≫ φ =
      CommRingCat.ofHom (algebraMap A N'.left.obj) := Spec.map_injective (by
    rw [Spec.map_comp, hφ]
    exact MorphismProperty.Over.w f)
  have h₂ : φ ≫ CommRingCat.ofHom N'.hom.hom.toRingHom = CommRingCat.ofHom N.hom.hom.toRingHom :=
    Spec.map_injective (by
      rw [Spec.map_comp, hφ]
      exact congrArg CommaMorphism.left h)
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (CommAlgCat.ofHom
    ⟨φ.hom, fun a ↦ congr(($h₁).hom a)⟩)) ?_, MorphismProperty.Over.Hom.ext hφ⟩
  ext x
  exact congr(($h₂).hom x)

/-- Morphisms of neighbourhoods keep the geometric points. -/
theorem map_point {N N' : Neighbourhood (CommAlgCat.of A Ω)} (f : N ⟶ N') :
    (pointSmallEtale (specMap A Ω)).fiber.map (etaleSpecMap f.left.hom.hom)
      (neighbourhoodPoint N') = neighbourhoodPoint N :=
  Quiver.Hom.op_inj (((specOver A).map_comp _ _).symm.trans
    (congrArg (specOver A).map (CostructuredArrow.w f)))

variable {κ : Type u} [CommRing κ] (P : (Over (Spec (.of A)))ᵒᵖ ⥤ ModuleCat.{u} κ)
  [PreservesFilteredColimitsOfSize.{u, u} (specOver A ⋙ P)]

variable (Ω) in
/-- The value at the ring of germs maps to the stalk. -/
def germsToStalk : (specOver A ⋙ P).obj (germs (CommAlgCat.of A Ω)) ⟶
    (pointSmallEtale (specMap A Ω)).presheafFiber.obj ((Etale.forget _).op ⋙ P) :=
  (isColimitOfPreserves (specOver A ⋙ P)
    (colimit.isColimit (Neighbourhood.diagram (CommAlgCat.of A Ω)))).desc
      { pt := _
        ι :=
          { app N := (pointSmallEtale (specMap A Ω)).toPresheafFiber (etaleSpec A N.left.obj)
              (neighbourhoodPoint N) ((Etale.forget _).op ⋙ P)
            naturality N N' f := by
              have h := (pointSmallEtale (specMap A Ω)).toPresheafFiber_w
                (etaleSpecMap f.left.hom.hom) (neighbourhoodPoint N') ((Etale.forget _).op ⋙ P)
              rw [map_point] at h
              exact h.trans (Category.comp_id _).symm } }

/-- The germ of a section over a neighbourhood. -/
theorem map_ι_comp_germsToStalk (N : Neighbourhood (CommAlgCat.of A Ω)) :
    (specOver A ⋙ P).map (colimit.ι (Neighbourhood.diagram (CommAlgCat.of A Ω)) N) ≫
      germsToStalk Ω P = (pointSmallEtale (specMap A Ω)).toPresheafFiber
        (etaleSpec A N.left.obj) (neighbourhoodPoint N) ((Etale.forget _).op ⋙ P) :=
  (isColimitOfPreserves (specOver A ⋙ P)
    (colimit.isColimit (Neighbourhood.diagram (CommAlgCat.of A Ω)))).fac _ N

/-- The stalk is the value at the ring of germs. -/
theorem bijective_germsToStalk : Function.Bijective (germsToStalk Ω P) := by
  have hc := isColimitOfPreserves (specOver A ⋙ P)
    (colimit.isColimit (Neighbourhood.diagram (CommAlgCat.of A Ω)))
  constructor
  · refine (injective_iff_map_eq_zero (germsToStalk Ω P).hom).2 fun x hx ↦ ?_
    obtain ⟨N, y, rfl⟩ := Concrete.isColimit_exists_rep _ hc x
    let t := (pointSmallEtale (specMap A Ω)).toPresheafFiber
      (etaleSpec A N.left.obj) (neighbourhoodPoint N) ((Etale.forget _).op ⋙ P)
    have h : t y = t 0 := by
      rw [map_zero, ← hx]
      exact congr(($(map_ι_comp_germsToStalk P N)).hom y).symm
    obtain ⟨V, f, v, hv, h⟩ :=
      ((pointSmallEtale (specMap A Ω)).toPresheafFiber_eq_iff' _ _ _ _).1 h
    obtain ⟨N', k, rfl⟩ := exists_neighbourhood v
    obtain ⟨g, hg⟩ := exists_hom_neighbourhood (k ≫ f) (by rw [Functor.map_comp_apply, hv])
    have h' : (specOver A ⋙ P).map g.left.hom y = 0 := by
      change ((Etale.forget _).op ⋙ P).map (etaleSpecMap g.left.hom.hom).op y = 0
      rw [hg, op_comp, Functor.map_comp, ModuleCat.comp_apply, h, map_zero, map_zero]
    change (specOver A ⋙ P).map (colimit.ι (Neighbourhood.diagram (CommAlgCat.of A Ω)) N) y = 0
    rw [← colimit.w (Neighbourhood.diagram (CommAlgCat.of A Ω)) g, Functor.map_comp,
      ModuleCat.comp_apply]
    exact (congrArg _ h').trans (map_zero _)
  · intro p
    obtain ⟨V, v, x, rfl⟩ :=
      (pointSmallEtale (specMap A Ω)).toPresheafFiber_jointly_surjective p
    obtain ⟨N, k, rfl⟩ := exists_neighbourhood v
    refine ⟨(specOver A ⋙ P).map (colimit.ι (Neighbourhood.diagram (CommAlgCat.of A Ω)) N)
      (((Etale.forget _).op ⋙ P).map k.op x), ?_⟩
    rw [← GrothendieckTopology.Point.toPresheafFiber_w]
    exact congr(($(map_ι_comp_germsToStalk P N)).hom (((Etale.forget _).op ⋙ P).map k.op x))

end Stalk

end EtaleDuality
