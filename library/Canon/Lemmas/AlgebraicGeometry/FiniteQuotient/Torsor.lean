import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Free
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Limits

/-!
# The quotient by a free action is a torsor

For a free action of a finite group on a scheme, the fibre square of the quotient is the disjoint
union of the graphs of the group elements.

## Main results

* `AlgebraicGeometry.Scheme.IsInvariantQuotient.isIso_graphsMap`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.isPullback_sigmaDesc`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}

/-- The map from copies of a scheme indexed by the group to its fibre square over an invariant
morphism, given on each copy by the graph of the group element. -/
noncomputable def graphsMap (hinv : ∀ g : G, (σ g).hom ≫ q = q) :
    (∐ fun _ : G => X) ⟶ pullback q q :=
  Sigma.desc fun g => pullback.lift (𝟙 X) (σ g).hom (by rw [Category.id_comp, hinv g])

@[reassoc (attr := simp)]
theorem graphsMap_fst (hinv : ∀ g : G, (σ g).hom ≫ q = q) :
    graphsMap hinv ≫ pullback.fst q q = Sigma.desc fun _ => 𝟙 X := by
  ext g
  simp only [graphsMap, colimit.ι_desc_assoc, Cofan.mk_pt, Cofan.mk_ι_app, pullback.lift_fst,
    colimit.ι_desc]

@[reassoc (attr := simp)]
theorem graphsMap_snd (hinv : ∀ g : G, (σ g).hom ≫ q = q) :
    graphsMap hinv ≫ pullback.snd q q = Sigma.desc fun g => (σ g).hom := by
  ext g
  simp only [graphsMap, colimit.ι_desc_assoc, Cofan.mk_pt, Cofan.mk_ι_app, pullback.lift_snd,
    colimit.ι_desc]

namespace IsInvariantQuotient

variable (hq : IsInvariantQuotient σ q) (hσ : IsFreeAction σ)

include hq hσ

/-- The quotient by a free action is a torsor: the graphs make up the fibre square. -/
theorem isIso_graphsMap : IsIso (graphsMap hq.comp_eq) := by
  let m := graphsMap hq.comp_eq
  have := hq.etale_of_isFreeAction hσ
  have : Etale (m ≫ pullback.fst q q) := by
    rw [graphsMap_fst]
    have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance
  have : Etale m := Etale.of_comp m (pullback.fst q q)
  have hcomp (g : G) {K : Type u} [Field K] (r : Spec (.of K) ⟶ X) :
      (r ≫ Sigma.ι (fun _ : G => X) g ≫ m) ≫ pullback.fst q q = r ∧
        (r ≫ Sigma.ι (fun _ : G => X) g ≫ m) ≫ pullback.snd q q = r ≫ (σ g).hom := by
    constructor <;> simp [m]
  have hsurj : Surjective m := ⟨fun z => by
    let φ := (pullback q q).fromSpecResidueField z
    obtain ⟨g, hg, -⟩ := hq.existsUnique_comp_hom_eq hσ (φ ≫ pullback.fst q q)
      (φ ≫ pullback.snd q q) ((Category.assoc _ _ _).trans
        ((congrArg (φ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
    have he : (φ ≫ pullback.fst q q) ≫ Sigma.ι (fun _ : G => X) g ≫ m = φ :=
      pullback.hom_ext (hcomp g _).1 ((hcomp g _).2.trans hg)
    exact ⟨((φ ≫ pullback.fst q q) ≫ Sigma.ι (fun _ : G => X) g) (IsLocalRing.closedPoint _),
      (congrArg (fun ψ : Spec _ ⟶ pullback q q => ψ (IsLocalRing.closedPoint _)) he).trans
        ((pullback q q).fromSpecResidueField_apply z _)⟩⟩
  have hinj : ∀ (K : Type u) [Field K],
      Function.Injective fun p : Spec (.of K) ⟶ ∐ fun _ : G => X => p ≫ m := fun K _ p p' h => by
    have hfac (r : Spec (.of K) ⟶ ∐ fun _ : G => X) :
        ∃ (g : G) (r' : Spec (.of K) ⟶ X), r = r' ≫ Sigma.ι (fun _ : G => X) g := by
      obtain ⟨g, x, hx⟩ := (sigmaOpenCover fun _ : G => X).exists_eq (r (IsLocalRing.closedPoint K))
      refine ⟨g, IsOpenImmersion.lift (Sigma.ι (fun _ : G => X) g) r ?_,
        (IsOpenImmersion.lift_fac _ _ _).symm⟩
      rintro _ ⟨y, rfl⟩
      exact ⟨x, hx.trans (congrArg r (Subsingleton.elim _ _))⟩
    obtain ⟨g, r, rfl⟩ := hfac p
    obtain ⟨g', r', rfl⟩ := hfac p'
    simp only [Category.assoc] at h
    have h₁ : r = r' := (hcomp g r).1.symm.trans
      ((congrArg (· ≫ pullback.fst q q) h).trans (hcomp g' r').1)
    subst h₁
    have h₂ : r ≫ (σ g).hom = r ≫ (σ g').hom := (hcomp g r).2.symm.trans
      ((congrArg (· ≫ pullback.snd q q) h).trans (hcomp g' r).2)
    rw [(hq.existsUnique_comp_hom_eq hσ r (r ≫ (σ g').hom) (by
      rw [Category.assoc, hq.comp_eq])).unique h₂ rfl]
  have : UniversallyInjective m := ((tfae_universallyInjective m).out 1 0).1 hinj
  have : Surjective (pullback.diagonal m) := (UniversallyInjective.iff_diagonal m).1 this
  have : IsIso (pullback.diagonal m) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, this⟩
  have : Mono m := (pullback.isIso_diagonal_iff m).1 this
  have := IsOpenImmersion.of_flat_of_mono m
  exact (isIso_iff_isOpenImmersion_and_surjective m).2 ⟨this, hsurj⟩

/-- The first projection and the action form a cartesian square over the quotient. -/
theorem isPullback_sigmaDesc :
    IsPullback (Sigma.desc fun _ : G => 𝟙 X) (Sigma.desc fun g => (σ g).hom) q q := by
  have := hq.isIso_graphsMap hσ
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (graphsMap hq.comp_eq)) ?_ ?_
  · ext g
    simp [hq.comp_eq g]
  · simp
  · simp

end IsInvariantQuotient

end AlgebraicGeometry.Scheme
