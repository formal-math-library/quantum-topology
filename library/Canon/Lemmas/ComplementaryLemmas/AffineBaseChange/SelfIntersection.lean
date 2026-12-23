import Canon.Lemmas.ComplementaryLemmas.AffineBaseChange.BaseChange
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.IdempotentFG

/-!
# Base change fails for the self-intersection of a closed point

For the cartesian square of a closed subscheme `Z` of an affine scheme with itself the base change
map compares `i^* i_*` with the identity. If it is invertible, the structure sheaf of `Z` has no
extensions by modules on `Z`, so the ideal of `Z` is idempotent. In an integral affine scheme this
holds for no closed subscheme given by finitely many equations besides the empty one and the whole
scheme. So base change holds for derived fibre products, and not for all fibre products.

## Main results

* `ComplementaryLemmas.AffineBaseChange.isIdempotentElem_of_torIndependent`: a closed subscheme which is
  Tor-independent of itself has an idempotent ideal.
-/

universe w u

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace ComplementaryLemmas.AffineBaseChange

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] {R : CommRingCat.{u}}
  (I : Ideal R)

/-- The map of rings of the closed subscheme of an affine scheme given by an ideal. -/
abbrev closedSubscheme : R ⟶ CommRingCat.of (R ⧸ I) :=
  CommRingCat.ofHom (Ideal.Quotient.mk I)

/-- A map from the free module of rank one to an object without homology in degree zero is zero. -/
theorem eq_zero_of_isZero_homology {S : CommRingCat.{u}} {Y : DerivedCategory (ModuleCat.{u} S)}
    (hY : IsZero ((homologyFunctor _ 0).obj Y))
    (f : (singleFunctor _ 0).obj (ModuleCat.of S S) ⟶ Y) : f = 0 := by
  have : Projective (ModuleCat.of S S) := (IsProjective.iff_projective _).1 inferInstance
  exact (existsUnique_map_homologyFunctor (0 : ModuleCat.of S S ⟶ _)).unique
    (hY.eq_of_tgt _ _) (hY.eq_of_tgt _ _)

/-- If a closed subscheme is Tor-independent of itself, its structure sheaf has no extensions by its
modules in the ambient affine scheme. -/
theorem eq_zero_of_torIndependent (hT : TorIndependent (closedSubscheme I) (closedSubscheme I))
    (N : ModuleCat.{u} (CommRingCat.of (R ⧸ I)))
    (f : (singleFunctor _ 0).obj ((ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj
        (ModuleCat.of (CommRingCat.of (R ⧸ I)) (CommRingCat.of (R ⧸ I)))) ⟶
      ((singleFunctor _ 0).obj
        ((ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj N))⟦(1 : ℤ)⟧) : f = 0 := by
  have h := isIso_adjunct (closedSubscheme I) 0
    (B := ModuleCat.of (CommRingCat.of (R ⧸ I)) (CommRingCat.of (R ⧸ I))) (𝟙 _) (fun M => ?_) hT
  · let e : (push (closedSubscheme I)).obj (((singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧) ≅
        ((singleFunctor _ 0).obj
          ((ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj N))⟦(1 : ℤ)⟧ :=
      ((push (closedSubscheme I)).commShiftIso (1 : ℤ)).app _ ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso ((pushSingle (closedSubscheme I) 0).app N)
    have hY : IsZero ((homologyFunctor _ 0).obj (((singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)) :=
      (isZero_homology_single N one_ne_zero).of_iso
        (((homologyFunctor (ModuleCat.{u} (CommRingCat.of (R ⧸ I))) 0).shiftIso (1 : ℤ) 0 1
          rfl).app _)
    let E := (pullPushAdj (closedSubscheme I)).homEquiv ((singleFunctor _ 0).obj
      ((ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj
        (ModuleCat.of (CommRingCat.of (R ⧸ I)) (CommRingCat.of (R ⧸ I)))))
        (((singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    have h₀ : E.symm (f ≫ e.inv) = 0 := by
      rw [← cancel_epi (inv (adjunct (closedSubscheme I) 0 (𝟙 _))), comp_zero]
      exact eq_zero_of_isZero_homology hY _
    have h₁ : f ≫ e.inv = 0 := by
      rw [← E.apply_symm_apply (f ≫ e.inv), h₀]
      exact (Adjunction.homEquiv_unit _ _ _ _).trans (by rw [Functor.map_zero, comp_zero])
    exact (cancel_mono e.inv).1 (h₁.trans zero_comp.symm)
  · constructor
    · intro g g' hg
      exact (ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).map_injective
        ((cancel_epi (𝟙 _)).1 hg)
    · intro g
      refine ⟨ModuleCat.ofHom
        { toFun x := g.hom x
          map_add' := map_add g.hom
          map_smul' r x := by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
            exact g.hom.map_smul r x }, ?_⟩
      exact (Category.id_comp _).trans rfl

/-- The map from the first infinitesimal neighbourhood of a closed subscheme to the subscheme, on
functions. -/
def factorSquare : ModuleCat.of R (R ⧸ I ^ 2) ⟶ (ModuleCat.restrictScalars.{u}
    (closedSubscheme I).hom).obj (ModuleCat.of (CommRingCat.of (R ⧸ I)) (CommRingCat.of (R ⧸ I))) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj
      (ModuleCat.of (CommRingCat.of (R ⧸ I)) (CommRingCat.of (R ⧸ I))))
    { toFun x := Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero) x
      map_add' := map_add _
      map_smul' r x := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }

/-- The conormal module of a closed subscheme, in the functions on its first infinitesimal
neighbourhood. -/
def conormalMap : (ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj
    (ModuleCat.of (CommRingCat.of (R ⧸ I)) I.Cotangent) ⟶ ModuleCat.of R (R ⧸ I ^ 2) :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj
      (ModuleCat.of (CommRingCat.of (R ⧸ I)) I.Cotangent))
    { toFun x := I.cotangentToQuotientSquare x
      map_add' := map_add _
      map_smul' r x := (congrArg _ (algebraMap_smul (R ⧸ I) r (show I.Cotangent from x))).trans
        (I.cotangentToQuotientSquare.map_smul r x) }

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The conormal module vanishes on the closed subscheme. -/
theorem conormalMap_comp_factorSquare : conormalMap I ≫ factorSquare I = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := I.toCotangent_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.2 y.2

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The functions on the first infinitesimal neighbourhood of a closed subscheme are an extension of
those on the subscheme by the conormal module. -/
theorem shortExact_conormal : (ShortComplex.mk (conormalMap I) (factorSquare I)
    (conormalMap_comp_factorSquare I)).ShortExact where
  exact := by
    refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) x
    exact ⟨I.toCotangent ⟨a, Ideal.Quotient.eq_zero_iff_mem.1 hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 I.cotangentToQuotientSquare_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- **The self-intersection of a closed subscheme**: if a closed subscheme of an affine scheme is
Tor-independent of itself, its ideal is idempotent. So the origin of the affine line and a closed
point of the spectrum of the integers are not. -/
theorem isIdempotentElem_of_torIndependent
    (hT : TorIndependent (closedSubscheme I) (closedSubscheme I)) : IsIdempotentElem I := by
  have hS := shortExact_conormal I
  have hδ : hS.singleδ = 0 := eq_zero_of_torIndependent I hT _ _
  obtain ⟨s, hs⟩ : ∃ s, 𝟙 _ = s ≫ (singleFunctor _ 0).map (factorSquare I) :=
    Pretriangulated.Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished (𝟙 _)
      ((Category.id_comp _).trans hδ)
  obtain ⟨σ, rfl⟩ := (singleFunctor _ 0).map_surjective s
  have hσ : σ ≫ factorSquare I = 𝟙 _ := (singleFunctor _ 0).map_injective
    (((singleFunctor _ 0).map_comp _ _).trans (hs.symm.trans ((singleFunctor _ 0).map_id _).symm))
  let o : (ModuleCat.restrictScalars.{u} (closedSubscheme I).hom).obj
    (ModuleCat.of (CommRingCat.of (R ⧸ I)) (CommRingCat.of (R ⧸ I))) := (1 : R ⧸ I)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) (σ.hom o)
  have ha₁ : a - 1 ∈ I := by
    have h : (factorSquare I).hom (σ.hom o) = o := congrArg (fun f => ModuleCat.Hom.hom f o) hσ
    rw [← ha] at h
    exact Ideal.Quotient.eq.1 h
  refine (pow_two I).symm.trans (le_antisymm (Ideal.pow_le_self two_ne_zero) fun i hi => ?_)
  have hi₁ : i * a ∈ I ^ 2 := by
    have h₀ : i • o = 0 := (congrArg (· * (1 : R ⧸ I)) (Ideal.Quotient.eq_zero_iff_mem.2 hi)).trans
      (zero_mul _)
    have h := σ.hom.map_smul i o
    rw [h₀, map_zero, ← ha] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm
  have hi₂ : i * (a - 1) ∈ I ^ 2 := (pow_two I).symm ▸ Ideal.mul_mem_mul hi ha₁
  have h := (I ^ 2).sub_mem hi₁ hi₂
  rwa [← mul_sub, sub_sub_cancel, mul_one] at h

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The intersection of a closed subscheme with itself, as a fibre product of schemes, is the
subscheme. -/
theorem isPushout_closedSubscheme :
    IsPushout (closedSubscheme I) (closedSubscheme I) (𝟙 _) (𝟙 _) :=
  have : Epi (closedSubscheme I) :=
    ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
  IsPushout.of_isColimit (PushoutCocone.isColimitMkIdId _)

end ComplementaryLemmas.AffineBaseChange

end
