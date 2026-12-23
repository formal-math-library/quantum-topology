import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.Sieves.InitialTransfer
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# Affine opens and base change to affines

The part of the base change of a map over a part of its source is the base change of the
restricted map.  The base change of a prestack to the affine of an initial algebra is a trivial
fibration over the prestack, so affine opens that cover it give affine opens of the prestack.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_preimage`
* `DerivedGeometry.Prestack.trivialFibrations_fst_pointFibreProduct`
* `DerivedGeometry.Prestack.isAffineOpenPoint_of_pointFibreProduct`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

/-- The part of the base change of `f` over a part of its source is affine, with a map of algebras
in `S`, if the base change of the restriction of `f` is. -/
theorem exists_isStronglyInitial_preimage {X Y : SSet.{u}} {f : X ⟶ Y} {y : Y _⦋0⦌}
    {P : Set (X _⦋0⦌)} {S : Set (Y _⦋1⦌)}
    (h : ∃ c : (pointFibreProduct ((fullSubcomplex X P).ι ≫ f) y : SSet.{u}) _⦋0⦌,
      IsStronglyInitial c ∧ pointFibreProduct.edge c ∈ S) :
    ∃ c : (fullSubcomplex (pointFibreProduct f y : SSet.{u}) {v | v.1.1 ∈ P} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial c ∧ pointFibreProduct.edge c.1 ∈ S := by
  obtain ⟨c, hc, hs⟩ := h
  let F : SSet.{u} := pointFibreProduct f y
  let t : F ⟶ X := (pointFibreProduct f y).ι ≫ fst _ _
  have e : (fullSubcomplex X P).preimage t = fullSubcomplex F {v | v.1.1 ∈ P} :=
    (preimage_fullSubcomplex_eq t (𝟙 F) (P := P) (Q := {v | v.1.1 ∈ P}) fun _ => Iff.rfl).trans
      (Subfunctor.ext rfl)
  rw [← e]
  have sq := isPullback_fibreProduct ((fullSubcomplex X P).ι ≫ f)
    (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))
  have sq' := (LeftLocalization.isPullback_fromPreimage t (fullSubcomplex X P)).flip.paste_vert
    (isPullback_fibreProduct f (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)))
  let i := sq.isoIsPullback _ _ sq'
  have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (sq.isoIsPullback_hom_snd _ _ sq')
    (op ⦋0⦌)) c
  exact ⟨i.hom.app _ c, (isStronglyInitial_app_iff_of_isIso i.hom c).2 hc,
    (congrArg (fun s => (slicePointEdge s).edge ∈ S) hi).mpr hs⟩

namespace Prestack

variable {k : Type u} [CommRing k] {V : Prestack k} {a : (animatedAlgebras k) _⦋0⦌}

/-- The base change of a prestack to the affine of an initial algebra is the prestack. -/
theorem trivialFibrations_fst_pointFibreProduct (ha : IsStronglyInitial a) :
    SSet.trivialFibrations ((pointFibreProduct V.proj a).ι ≫ fst _ _) :=
  have := animatedAlgebras.quasicategory k
  SSet.trivialFibrations_of_isPullback (isPullback_fibreProduct V.proj _).flip
    (HomInitial.trivialFibrations_forget ha.isHomInitial)

/-- Affine opens that cover the base change of a prestack to the affine of an initial algebra are
affine opens that cover the prestack. -/
theorem isAffineOpenPoint_of_pointFibreProduct (ha : IsStronglyInitial a) {ι : Sort*}
    {P : ι → Set ((pointFibreProduct V.proj a : SSet.{u + 1}) _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k)
      ((pointFibreProduct V.proj a).ι ≫ fst _ _ ≫ V.proj) (P i))
    (c : ∀ i, (fullSubcomplex (pointFibreProduct V.proj a : SSet.{u + 1}) (P i) :
      SSet.{u + 1}) _⦋0⦌) (hc : ∀ i, IsStronglyInitial (c i))
    (hcov : ∀ v, IsField (pointRing (animatedAlgebras.piZero k)
      ((pointFibreProduct V.proj a).ι ≫ fst _ _ ≫ V.proj) v) → ∃ i, v ∈ P i) :
    (∀ i, IsAffineOpenPoint V (c i).1.1.1) ∧
      ∀ x, IsField (pointRing (animatedAlgebras.piZero k) V.proj x) →
        ∃ i, Nonempty (SSet.Edge (c i).1.1.1 x) := by
  let t := (pointFibreProduct V.proj a).ι ≫ fst _ _
  have ht : SSet.trivialFibrations t := trivialFibrations_fst_pointFibreProduct ha
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht
  have hts : ∀ x, t.app _ (s.app _ x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x
  have hsV : s ≫ (pointFibreProduct V.proj a).ι ≫ fst _ _ ≫ V.proj = V.proj :=
    (congrArg (s ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.proj) hs).trans (Category.id_comp _)))
  have hPQ : ∀ i z, t.app _ z ∈ s.app (op ⦋0⦌) ⁻¹' P i ↔ z ∈ P i := fun i z => by
    obtain ⟨e₁⟩ := nonempty_edge_of_trivialFibration ht
      ((SSet.Edge.id (t.app _ z)).ofEq (hts (t.app _ z)).symm rfl)
    obtain ⟨e₂⟩ := nonempty_edge_of_trivialFibration ht
      ((SSet.Edge.id (t.app _ z)).ofEq rfl (hts (t.app _ z)).symm)
    exact ⟨(hP i).mem_of_edge e₁, (hP i).mem_of_edge e₂⟩
  have hcP : ∀ i, (c i).1 ∈ P i := fun i => (vertex_mem_fullSubcomplex_iff _).1 (c i).2
  refine ⟨fun i => ⟨s.app _ ⁻¹' P i, ?_, (vertex_mem_fullSubcomplex_iff _).2
    ((hPQ i _).2 (hcP i)), (LeftLocalization.isStronglyInitial_preimage_iff ht (hPQ i) (hcP i)).2
      (hc i)⟩, fun x hx => ?_⟩
  · have h := (hP i).preimage (animatedAlgebras.piZero k) s
    rwa [hsV] at h
  · obtain ⟨i, hi⟩ := hcov (s.app _ x) (by
      rw [← hsV] at hx
      exact hx)
    obtain ⟨e⟩ := (hc i).nonempty_edge ⟨s.app _ x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
    exact ⟨i, ⟨((e.map (fullSubcomplex _ (P i)).ι).map t).ofEq rfl (hts x)⟩⟩

end Prestack

end DerivedGeometry

end
