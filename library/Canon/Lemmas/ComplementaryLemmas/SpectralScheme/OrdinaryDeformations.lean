import Canon.AlgebraicGeometry.Spectral.EllipticCurve.PreorientedSheaf
import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.NilpotentLift
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.EilenbergMacLane
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryCurves
import Canon.Lemmas.FurtherNotions.EllipticCurve.EtaleFamily
import Canon.Lemmas.RingTheory.RegularCompletion

/-!
# Deformations over Eilenberg–MacLane ring spectra

An elliptic curve in Weierstrass form over a ring `A` gives a preoriented elliptic curve over the
Eilenberg–MacLane ring spectrum `HA`. If the curve over `A` is a deformation over a complete ring,
then so is the one over `HA`. So the elliptic curve that underlies a universal preoriented
deformation receives maps from all deformations over complete rings.

## Main results

* `ComplementaryLemmas.PreorientedCurve.exists_iso_total`: the preoriented elliptic curve over `HA`.
* `ComplementaryLemmas.PreorientedCurve.isAdicComplete_homotopyRing_iff`: deformations over `HA`.
* `ComplementaryLemmas.PreorientedCurve.exists_hom_of_isTerminal`: maps to a universal deformation.
* `ComplementaryLemmas.PreorientedCurve.exists_completion`: the completion of a family at a member.
-/

open CategoryTheory hiding Projective
open Limits Opposite DirectSum FurtherNotions FurtherTheory AlgebraicGeometry EllipticCurve
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.PreorientedCurve

open SpectralScheme

/-- An elliptic curve in Weierstrass form over a ring `A` underlies a preoriented elliptic curve
over the Eilenberg–MacLane ring spectrum of `A`. -/
theorem exists_iso_total {A : Type} [CommRing A] (W : Projective A) [W.IsElliptic] :
    ∃ Y : PreorientedCurve, Nonempty (classical.obj Y ≅ WeierstrassScheme.total W) ∧
      ∀ n : ℤ, n ≠ 0 → Subsingleton (HomotopyPiece (base.obj Y).unop.obj n) := by
  obtain ⟨X, i⟩ := ordinaryRings.exists_curvesOver_curve W
  refine ⟨X.obj.left, i, fun n hn => ?_⟩
  let H := ordinaryRings.functor.obj (.of A)
  have : Subsingleton (HomotopyPiece H.obj n) := ordinaryRings.subsingleton _ hn
  have : Subsingleton ((underlyingSpectrum.obj H).homotopyGroup n) :=
    Function.Injective.subsingleton (β := HomotopyPiece H.obj n) (homotopyGroupEquiv H n).injective
  have : Subsingleton ((underlyingSpectrum.obj (base.obj X.obj.left).unop).homotopyGroup n) :=
    (X.property n).2.subsingleton
  exact (homotopyGroupEquiv (base.obj X.obj.left).unop n).surjective.subsingleton

/-- Let `Y` be a preoriented elliptic curve over an Eilenberg–MacLane ring spectrum and `X` its
underlying elliptic curve. A map from `K` to `Y` is a deformation if and only if the map from `K` to
`X` is one. -/
theorem isAdicComplete_homotopyRing_iff {Y : PreorientedCurve} {K X : Total}
    (i : classical.obj Y ≅ X)
    (h : ∀ n : ℤ, n ≠ 0 → Subsingleton (HomotopyPiece (base.obj Y).unop.obj n)) (x : K ⟶ X) :
    letI r : homotopyRing.obj (base.obj Y).unop →+* K.R := (Total.Hom.ring (x ≫ i.inv)).hom
    (IsNoetherianRing (homotopyRing.obj (base.obj Y).unop) ∧ Function.Surjective r ∧
      IsAdicComplete (RingHom.ker r) (homotopyRing.obj (base.obj Y).unop) ∧
      ∀ n, Module.Finite (HomotopyPiece (base.obj Y).unop.obj 0)
        (HomotopyPiece (base.obj Y).unop.obj n)) ↔
      IsNoetherianRing X.R ∧ Function.Surjective x.ring.hom ∧
        IsAdicComplete (RingHom.ker x.ring.hom) X.R := by
  let e : X.R ≅ homotopyRing.obj (base.obj Y).unop :=
    ⟨Total.Hom.ring i.hom, Total.Hom.ring i.inv, congrArg Total.Hom.ring i.inv_hom_id,
      congrArg Total.Hom.ring i.hom_inv_id⟩
  let φ : X.R ≃+* homotopyRing.obj (base.obj Y).unop := e.commRingCatIsoToRingEquiv
  let s : homotopyRing.obj (base.obj Y).unop →+* K.R := (Total.Hom.ring (x ≫ i.inv)).hom
  have hs : s.comp φ.toRingHom = x.ring.hom :=
    congrArg (fun f => f.ring.hom) ((Category.assoc x i.inv i.hom).trans
      ((congrArg (x ≫ ·) i.inv_hom_id).trans (Category.comp_id x)))
  have hk : (RingHom.ker x.ring.hom).map φ = RingHom.ker s := by
    rw [← hs, ← RingHom.comap_ker]
    exact Ideal.map_comap_of_surjective φ φ.surjective _
  have hsurj : Function.Surjective s ↔ Function.Surjective x.ring.hom := by
    rw [← hs]
    exact (Function.Surjective.of_comp_iff s φ.surjective).symm
  have hfin n : Module.Finite (HomotopyPiece (base.obj Y).unop.obj 0)
      (HomotopyPiece (base.obj Y).unop.obj n) := by
    obtain rfl | hn := eq_or_ne n 0
    · infer_instance
    · have := h n hn
      infer_instance
  have hN : IsNoetherianRing (homotopyRing.obj (base.obj Y).unop) ↔ IsNoetherianRing X.R :=
    ⟨fun _ => isNoetherianRing_of_ringEquiv _ φ.symm, fun _ => isNoetherianRing_of_ringEquiv _ φ⟩
  have hc := IsAdicComplete.congr_ringEquiv (RingHom.ker x.ring.hom) φ
  rw [hk] at hc
  exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨hN.1 h1, hsurj.1 h2, hc.1 h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨hN.2 h1, hsurj.2 h2, hc.2 h3, hfin⟩⟩

/-- A map of preoriented elliptic curves whose map of ring spectra is a stable equivalence is an
isomorphism of the underlying elliptic curves. -/
theorem isIso_classical_map_of_stableEquivalences {X Y : PreorientedCurve} (f : X ⟶ Y)
    (h : TopologicalModularForms.stableEquivalences (base.map f).unop) :
    IsIso (classical.map f) := by
  have : IsIso (Total.Hom.ring (classical.map f)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (h 0)
  exact WeierstrassScheme.Deuring.isIso_of_ring _

/-- If a preoriented elliptic curve is universal up to equivalence among those of a given class,
then all underlying elliptic curves of these map to its underlying elliptic curve. -/
theorem exists_hom_of_isTerminal {K : Total} {P : ObjectProperty (StructuredArrow K classical)}
    {T : P.FullSubcategory}
    (hT : IsTerminal ((equivalences (P.ι ⋙ StructuredArrow.proj K classical)).Q.obj T))
    (D : P.FullSubcategory) :
    ∃ b : classical.obj D.obj.right ⟶ classical.obj T.obj.right, D.obj.hom ≫ b = T.obj.hom := by
  let G : P.FullSubcategory ⥤ Under K := P.ι ⋙ StructuredArrow.toUnder K classical
  have hG : (equivalences (P.ι ⋙ StructuredArrow.proj K classical)).IsInvertedBy G := by
    intro D D' f hf
    have : IsIso ((Under.forget K).map (G.map f)) := isIso_classical_map_of_stableEquivalences _ hf
    exact isIso_of_reflects_iso _ (Under.forget K)
  let m : G.obj D ⟶ G.obj T := (Localization.Construction.lift G hG).map
    (hT.from ((equivalences (P.ι ⋙ StructuredArrow.proj K classical)).Q.obj D))
  exact ⟨m.right, Under.w m⟩

/-- The completion of an elliptic curve in Weierstrass form at a member is a deformation of the
member. -/
theorem exists_completion {C : Type} [CommRing C] [IsNoetherianRing C] (W : Projective C)
    [W.IsElliptic] {K : Total} (x : K ⟶ WeierstrassScheme.total W)
    (hx : Function.Surjective x.ring.hom) {I : Ideal C} (hI : RingHom.ker x.ring.hom = I) :
    letI X := WeierstrassScheme.total (W⁄(AdicCompletion I C))
    IsNoetherianRing X.R ∧ ∃ y : K ⟶ X, y ≫ WeierstrassScheme.totalBaseChange W _ = x ∧
      Function.Surjective y.ring.hom ∧ IsAdicComplete (RingHom.ker y.ring.hom) X.R := by
  have hfg : I.FG := IsNoetherian.noetherian I
  let s : C ⧸ I →+* K.R := Ideal.Quotient.lift I x.ring.hom fun a ha =>
    (hI ▸ ha : a ∈ RingHom.ker x.ring.hom)
  let σ : AdicCompletion I C →+* K.R := s.comp (AdicCompletion.evalOneₐ I).toRingHom
  have hσ : σ.comp (algebraMap C (AdicCompletion I C)) = x.ring.hom := by
    rw [RingHom.comp_assoc, AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk]
    rfl
  have hσs : Function.Surjective σ := .of_comp (g := algebraMap C (AdicCompletion I C)) (by
    rw [← RingHom.coe_comp, hσ]
    exact hx)
  have hs : Function.Injective s := RingHom.lift_injective_of_ker_le_ideal _ _ hI.le
  have hk : RingHom.ker σ = I.map (algebraMap C (AdicCompletion I C)) := by
    rw [← AdicCompletion.ker_evalOneₐ_eq_map I hfg, RingHom.ker_comp_of_injective _ hs]
  have hc : IsAdicComplete (RingHom.ker σ) (AdicCompletion I C) := by
    rw [hk, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete hfg
  obtain ⟨y, ⟨hy, hyx⟩, -⟩ := Total.existsUnique_hom (WeierstrassScheme.totalBaseChange W
    (AdicCompletion I C)) x (CommRingCat.ofHom σ) (CommRingCat.hom_ext hσ)
  refine ⟨AdicCompletion.isNoetherianRing I, y, hyx, ?_⟩
  rw [hy]
  exact ⟨hσs, hc⟩

end ComplementaryLemmas.PreorientedCurve
