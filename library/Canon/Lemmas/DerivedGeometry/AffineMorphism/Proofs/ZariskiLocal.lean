import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Animated
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LocallyAffine
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers

/-!
# Affineness of a map of derived stacks is local for basic open covers

A map of derived stacks is affine over a point of the target if it is affine over the
localisations of that point at functions with a combination equal to one: the base change to the
affine of the point is a derived stack with affine loci of those functions.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_underObjects_of_localisations`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat InfinityCat.LeftLocalization
open SSet (leftFibrations InnerFibration Quasicategory leftHornInclusions)

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace DerivedGeometry

/-- The full part on the inverse image of a set of vertices is the base change of that on the
set. -/
theorem isPullback_fullSubcomplex_preimage {M L : SSet.{u}} (b : M ⟶ L) (U : Set (L _⦋0⦌)) :
    ∃ b' : (fullSubcomplex M {x | b.app _ x ∈ U} : SSet.{u}) ⟶ (fullSubcomplex L U : SSet.{u}),
      IsPullback (fullSubcomplex M {x | b.app _ x ∈ U}).ι b' b (fullSubcomplex L U).ι := by
  let K := fullSubcomplex M {x | b.app _ x ∈ U}
  let b' : (K : SSet.{u}) ⟶ (fullSubcomplex L U : SSet.{u}) :=
    SSet.Subcomplex.lift (K.ι ≫ b) (range_le_fullSubcomplex _ fun x =>
      ((vertex_mem_fullSubcomplex_iff (P := {x | b.app _ x ∈ U}) x.1).1 x.2 :))
  refine ⟨b', ⟨⟨(SSet.Subcomplex.lift_ι _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => SSet.Subcomplex.lift s.fst (range_le_fullSubcomplex _ fun x => ?_))
    (fun s => SSet.Subcomplex.lift_ι _ _) (fun s => ?_) (fun s m h _ => ?_)⟩⟩⟩
  · change (s.fst ≫ b).app _ x ∈ U
    rw [s.condition]
    exact (vertex_mem_fullSubcomplex_iff _).1 (s.snd.app _ x).2
  · rw [← cancel_mono (fullSubcomplex L U).ι]
    simp only [b', Category.assoc, SSet.Subcomplex.lift_ι]
    exact s.condition
  · rw [← cancel_mono K.ι, SSet.Subcomplex.lift_ι]
    exact h

section

variable {k : Type u} [CommRing k]

/-- A prestack with descent over an affine has an initial point when functions on the affine with
a combination equal to one have loci over which its parts have initial points. -/
theorem exists_isStronglyInitial_of_pullback_loci {B T L : SSet.{u + 1}} [Quasicategory B]
    {π : B ⟶ nerve (CommAlgCat.{u} k)} (hπ : HasLocalisations π)
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
    (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o) (p : T ⟶ L) (q : L ⟶ B)
    (hpq : leftFibrations (p ≫ q)) (hd : HasBasicDescent π (p ≫ q)) {l : L _⦋0⦌}
    (hl : IsStronglyInitial l) {n : ℕ} (r c : Fin n → pointRing π q l)
    (hrc : ∑ i, c i * r i = 1)
    (haff : ∀ (i) (g : ∀ x : L _⦋0⦌, pointRing π q x), IsNaturalElement π q g → g l = r i →
      ∃ w : (fullSubcomplex T {t | p.app _ t ∈ unitLocus π q g} : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial w) :
    ∃ t : T _⦋0⦌, IsStronglyInitial t := by
  let a : ∀ v, SSet.Edge l v := fun v => (hl.nonempty_edge v).some
  let ext : pointRing π q l → ∀ v, pointRing π q v := fun x v => (pointMap π q (a v)).hom x
  have hext : ∀ x, IsNaturalElement π q (ext x) := fun x {v w} ε => by
    obtain ⟨t⟩ := hl.nonempty_compStruct (a v) ε (a w)
    have h : pointMap π q (a v) ≫ pointMap π q ε = pointMap π q (a w) :=
      nerve.homEquiv_comp (t.map (q ≫ π))
    change (pointMap π q (a v) ≫ pointMap π q ε).hom x = (pointMap π q (a w)).hom x
    rw [h]
  have hext₀ : ∀ x, ext x l = x := fun x => by
    obtain ⟨t⟩ := hl.nonempty_compStruct (SSet.Edge.id l) (a l) (SSet.Edge.id l)
    have h : pointMap π q (SSet.Edge.id l) ≫ pointMap π q (a l) =
        pointMap π q (SSet.Edge.id l) :=
      nerve.homEquiv_comp (t.map (q ≫ π))
    rw [pointMap_id, Category.id_comp] at h
    change (pointMap π q (a l)).hom x = x
    rw [h]
    rfl
  have hsum : ∀ v, ∑ i, ext (c i) v * ext (r i) v = 1 := fun v =>
    ((Finset.sum_congr rfl fun j _ => (map_mul (pointMap π q (a v)).hom _ _).symm).trans
      (map_sum _ _ _).symm).trans ((congrArg (pointMap π q (a v)).hom hrc).trans (map_one _))
  obtain _ | m := n
  · exact exists_isStronglyInitial_of_subsingleton hπ hpq hd hinit fun t =>
      subsingleton_of_zero_eq_one (hsum (p.app _ t))
  exact exists_isStronglyInitial_of_loci hπ hrep hglue m (p ≫ q) hpq hd
    (fun j t => ext (r j) (p.app _ t)) (fun j t => ext (c j) (p.app _ t))
    (fun j {_ _} e => hext (r j) (e.map p)) (fun j {_ _} e => hext (c j) (e.map p))
    (fun t => hsum (p.app _ t)) fun j => haff j _ (hext (r j)) (hext₀ (r j))

end

variable {k : Type u} [Field k] [CharZero k]

/-- **Affineness is local for basic open covers.** -/
theorem exists_isStronglyInitial_underObjects_of_localisations
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : IsDerivedStack D) {Y : SSet.{u + 1}}
    (φ : Y ⟶ D.left) (hφ : leftFibrations φ) (hY : IsDerivedStack (Over.mk (φ ≫ D.hom)))
    (z : D.left _⦋0⦌) {n : ℕ}
    (r c : Fin n → pointRing (animatedAlgebras.piZero k) D.hom z)
    (hrc : ∑ j, c j * r j = 1)
    (hloc : ∀ j, ∃ (z' : D.left _⦋0⦌) (e : SSet.Edge z z'),
      IsLocalisationAt (animatedAlgebras.piZero k) (e.map D.hom) (r j) ∧
        ∃ v : (underObjects φ z') _⦋0⦌, IsStronglyInitial v) :
    ∃ v : (underObjects φ z) _⦋0⦌, IsStronglyInitial v := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration D.hom := hD.1.innerFibration
  have : Quasicategory D.left := SSet.quasicategory_of_innerFibration D.hom
  let π := animatedAlgebras.piZero k
  suffices key : ∀ {L : SSet.{u + 1}} (σ : L ⟶ D.left), leftFibrations σ → ∀ l₀ : L _⦋0⦌,
      IsStronglyInitial l₀ → IsDerivedStack (Over.mk (pullback.snd φ σ ≫ σ ≫ D.hom)) →
        σ.app _ l₀ = z → ∃ v : (underObjects φ z) _⦋0⦌, IsStronglyInitial v by
    obtain ⟨l₀, hl₀, hlz⟩ := exists_slice_vertex z
    exact key (altSlice.forget (SSet.const z : Δ[0] ⟶ D.left)) (altSlice.leftFibrations_forget _)
      l₀ hl₀ (isDerivedStack_pullback_slice hT hD φ hφ hY z) hlz
  intro L σ hσ l₀ hl₀ hstack hlz
  subst hlz
  let p := pullback.snd φ σ
  have hp : leftFibrations p :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hφ
  have hσD : leftFibrations (σ ≫ D.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hD.1
  suffices h : ∀ (j) (g : ∀ x : L _⦋0⦌, pointRing π (σ ≫ D.hom) x),
      IsNaturalElement π (σ ≫ D.hom) g → g l₀ = r j →
      ∃ w : (fullSubcomplex (pullback φ σ) {t | p.app _ t ∈ unitLocus π (σ ≫ D.hom) g} :
        SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w from
    (exists_isStronglyInitial_pullback_iff hσ hl₀ φ).1
      ((exists_isStronglyInitial_iff_of_iso (pullbackSymmetry φ σ)).1
        (exists_isStronglyInitial_of_pullback_loci (hasLocalisations_piZero hT)
          (fun t => restricts_unitArrows_slice hT t) (hasGluedAlgebras_piZero hT)
          (animatedAlgebras.exists_isStronglyInitial k) p (σ ≫ D.hom)
          (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hp hσD)
          (restricts_unitArrows_of_isDerivedStack hT hstack) hl₀ r c hrc h))
  intro j g hg hgl
  -- the locus of a function is affine
  obtain ⟨z', e, he, hz'⟩ := hloc j
  obtain ⟨b, d, hb, hd⟩ := SSet.leftFibrations.exists_edge_lift (q := σ) hσ l₀ e
  subst hb
  let U := unitLocus π (σ ≫ D.hom) g
  have hde : d.map (σ ≫ D.hom) = e.map D.hom := SSet.Edge.ext (congrArg (D.hom.app _) hd)
  have hdl : IsLocalisationAt π (d.map (σ ≫ D.hom)) (g l₀) := by
    rw [hgl, hde]
    exact he
  have hbU : b ∈ Set.univ ∩ U := ⟨Set.mem_univ _, by
    change IsUnit (g b)
    rw [← hg d]
    exact hdl.isUnit⟩
  have hinit := hdl.isStronglyInitial_push hσD hg
    (hx := Set.mem_univ _) (isStronglyInitial_univ hl₀) d hbU
  rw [Set.univ_inter] at hbU
  let ιU := (fullSubcomplex L U).ι
  have hU : leftFibrations (ιU ≫ σ) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (InfinityCat.LeftLocalization.leftFibrations_fullSubcomplex_ι _
        fun e => hg.mem_unitLocus_of_edge e) hσ
  have hinit' : IsStronglyInitial (X := (fullSubcomplex _ U : SSet.{u + 1}))
      ⟨b, (vertex_mem_fullSubcomplex_iff _).2 hbU⟩ := by
    revert hinit
    generalize_proofs h
    revert h
    rw [Set.univ_inter]
    exact fun _ h => h
  obtain ⟨b', hsq⟩ := isPullback_fullSubcomplex_preimage p U
  refine (exists_isStronglyInitial_iff_of_iso
    (hsq.paste_horiz (IsPullback.of_hasPullback φ σ)).isoPullback).2 ?_
  refine (exists_isStronglyInitial_iff_of_iso (pullbackSymmetry φ (ιU ≫ σ))).2 ?_
  exact (exists_isStronglyInitial_pullback_iff hU hinit' φ).2 hz'

end DerivedGeometry

end
