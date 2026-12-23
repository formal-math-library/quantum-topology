/-
Intersections of the charts of the varieties of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ChartRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.RingHom.Flat

/-!
# Intersections of charts

For a finite non-empty set `S` of frames, the chains framed by all of them are the points of an
algebra `R(S)`: the localisation of the ring of any one chart of `S` at the product of the minors
of the others.  Enlarging `S` localises `R(S)` at one element.

## Main definitions and results

* `CautisKamnitzer.frameMinor s t`: the product of minors cutting the chart of `t` out of that
  of `s`.
* `CautisKamnitzer.Chain.IsUniversalFor`: the chain of `R(S)`.
* `CautisKamnitzer.isUniversalFor_overlapChain`: existence.
* `CautisKamnitzer.Chain.IsUniversalFor.exists_isLocalizationAway`: enlarging `S`.
-/

noncomputable section

namespace CautisKamnitzer

open Chain

variable {A B R R' : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] {N n : ℕ}

/-- The product over all members of the minor at `t` of the frame matrix of the chart of `s`. -/
def frameMinor (s t : Frame N n) : ChartRing s :=
  ∏ i, ((chartMatrix s i).submatrix (t i) id).det

/-- A frame cuts nothing out of its own chart. -/
theorem frameMinor_self (s : Frame N n) : frameMinor s s = 1 :=
  Finset.prod_eq_one fun i _ => by
    rw [(isFrameMatrix_universalChain s i).1, Matrix.det_one]

/-- A point of the chart of `s` lies in that of `t` when the minor is invertible there. -/
theorem isFramedBy_map_universalChain_iff (s t : Frame N n) (φ : ChartRing s →ₐ[ℂ] A) :
    ((universalChain s).map φ.toRingHom).IsFramedBy t ↔ IsUnit (φ (frameMinor s t)) := by
  rw [frameMinor, map_prod, IsUnit.prod_iff]
  refine ⟨fun h i _ => ?_, fun h i => ?_⟩ <;>
    have hM := (isFrameMatrix_universalChain s i).coordMap φ.toRingHom
  · obtain ⟨M', hM'⟩ := h i
    have := hM.isUnit_det hM'
    rwa [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  · refine hM.isFramed_iff.2 ?_
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h i (Finset.mem_univ _)

namespace Chain

/-- The chain `U` over `R` is universal among the chains framed by every frame in `S`. -/
def IsUniversalFor (S : Finset (Frame N n)) (U : Chain R N n) : Prop :=
  (∀ s ∈ S, U.IsFramedBy s) ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n),
    (∀ s ∈ S, L.IsFramedBy s) → ∃! φ : R →ₐ[ℂ] A, U.map φ.toRingHom = L

end Chain

/-- The ring of the intersection of the chart of `s` with those in `S`. -/
abbrev OverlapRing (s : Frame N n) (S : Finset (Frame N n)) : Type :=
  Localization.Away (∏ t ∈ S, frameMinor s t)

/-- The chain over the intersection of charts. -/
def overlapChain (s : Frame N n) (S : Finset (Frame N n)) : Chain (OverlapRing s S) N n :=
  (universalChain s).map (IsScalarTower.toAlgHom ℂ (ChartRing s) (OverlapRing s S)).toRingHom

/-- The intersection of the charts in `S` is the localisation of any one of them. -/
theorem isUniversalFor_overlapChain {s : Frame N n} {S : Finset (Frame N n)} (hs : s ∈ S) :
    (overlapChain s S).IsUniversalFor S := by
  refine ⟨fun t ht => (isFramedBy_map_universalChain_iff s t _).2 <|
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ ht))
      (IsLocalization.Away.algebraMap_isUnit (∏ t ∈ S, frameMinor s t)), fun A _ _ L hL => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_map_universalChain_eq (hL s hs)
  have hu : IsUnit (φ (∏ t ∈ S, frameMinor s t)) := by
    rw [map_prod, IsUnit.prod_iff]
    exact fun t ht => (isFramedBy_map_universalChain_iff s t φ).1 (hφ ▸ hL t ht)
  have hlift (ψ : OverlapRing s S →ₐ[ℂ] A) :
      (overlapChain s S).map ψ.toRingHom =
        (universalChain s).map
          (ψ.comp (IsScalarTower.toAlgHom ℂ (ChartRing s) (OverlapRing s S))).toRingHom :=
    Chain.map_map _ _ _
  let ψ : OverlapRing s S →ₐ[ℂ] A :=
    IsLocalization.Away.liftAlgHom (∏ t ∈ S, frameMinor s t) (f := φ) hu
  have hψ : ψ.comp (IsScalarTower.toAlgHom ℂ (ChartRing s) (OverlapRing s S)) = φ :=
    AlgHom.ext fun x => IsLocalization.Away.lift_eq _ hu x
  refine ⟨ψ, (hlift ψ).trans (hψ.symm ▸ hφ), fun χ hχ => ?_⟩
  refine IsLocalization.algHom_ext (Submonoid.powers (∏ t ∈ S, frameMinor s t)) ?_
  exact (algHom_ext_of_map_universalChain ((hlift χ).symm.trans (hχ.trans hφ.symm))).trans hψ.symm

/-- The intersection of a non-empty family of charts exists. -/
theorem exists_isUniversalFor {S : Finset (Frame N n)} (hS : S.Nonempty) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (U : Chain R N n), U.IsUniversalFor S :=
  ⟨_, inferInstance, inferInstance, _, isUniversalFor_overlapChain hS.choose_spec⟩

namespace Chain.IsUniversalFor

variable {S T : Finset (Frame N n)} {U : Chain R N n} {V : Chain R' N n}

/-- Maps out of the intersection are determined by the chain. -/
theorem algHom_ext (hU : U.IsUniversalFor S) {φ ψ : R →ₐ[ℂ] A}
    (h : U.map φ.toRingHom = U.map ψ.toRingHom) : φ = ψ :=
  (hU.2 A _ fun s hs => (hU.1 s hs).map φ.toRingHom).unique rfl h.symm

/-- Two universal chains for the same frames have isomorphic rings. -/
theorem exists_algEquiv (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor S) :
    ∃ e : R ≃ₐ[ℂ] R', U.map e.toAlgHom.toRingHom = V := by
  obtain ⟨φ, hφ, -⟩ := hU.2 R' V hV.1
  obtain ⟨ψ, hψ, -⟩ := hV.2 R U hU.1
  refine ⟨AlgEquiv.ofAlgHom φ ψ (hV.algHom_ext ?_) (hU.algHom_ext ?_), hφ⟩
  · exact ((V.map_map ψ.toRingHom φ.toRingHom).symm.trans (by rw [hψ, hφ])).trans V.map_id.symm
  · exact ((U.map_map φ.toRingHom ψ.toRingHom).symm.trans (by rw [hφ, hψ])).trans U.map_id.symm

/-- Enlarging the set of frames inverts the minors of the new frames. -/
theorem isLocalizationAway (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T)
    (hST : S ⊆ T) {φ : R →ₐ[ℂ] R'} (hφ : U.map φ.toRingHom = V) {s : Frame N n}
    {χ : ChartRing s →ₐ[ℂ] R} (hχ : (universalChain s).map χ.toRingHom = U) :
    letI := φ.toRingHom.toAlgebra
    IsLocalization.Away (χ (∏ t ∈ T, frameMinor s t)) R' := by
  let g : R := χ (∏ t ∈ T, frameMinor s t)
  let ι : R →ₐ[ℂ] Localization.Away g := IsScalarTower.toAlgHom ℂ R _
  let W : Chain (Localization.Away g) N n := U.map ι.toRingHom
  have hW : W = (universalChain s).map (ι.comp χ).toRingHom := by
    rw [show W = U.map ι.toRingHom from rfl, ← hχ, map_map]
    rfl
  have huni : W.IsUniversalFor T := by
    refine ⟨fun t ht => hW ▸ (isFramedBy_map_universalChain_iff s t _).2
      (isUnit_of_dvd_unit (map_dvd (ι.comp χ) (Finset.dvd_prod_of_mem _ ht))
        (IsLocalization.Away.algebraMap_isUnit g)), fun A _ _ L hL => ?_⟩
    obtain ⟨φ, hφ, -⟩ := hU.2 A L fun t ht => hL t (hST ht)
    have hu : IsUnit (φ g) := by
      rw [show φ g = φ.comp χ (∏ t ∈ T, frameMinor s t) from rfl, map_prod, IsUnit.prod_iff]
      refine fun t ht => (isFramedBy_map_universalChain_iff s t _).1 ?_
      rw [show (universalChain s).map (φ.comp χ).toRingHom = L by
        rw [← hφ, ← hχ, map_map]; rfl]
      exact hL t ht
    have hlift (ψ : Localization.Away g →ₐ[ℂ] A) :
        W.map ψ.toRingHom = U.map (ψ.comp ι).toRingHom := Chain.map_map _ _ _
    let ψ : Localization.Away g →ₐ[ℂ] A := IsLocalization.Away.liftAlgHom g (f := φ) hu
    have hψ : ψ.comp ι = φ := AlgHom.ext fun x => IsLocalization.Away.lift_eq _ hu x
    refine ⟨ψ, (hlift ψ).trans (hψ.symm ▸ hφ), fun ω hω => ?_⟩
    refine IsLocalization.algHom_ext (Submonoid.powers g) ?_
    exact (hU.algHom_ext ((hlift ω).symm.trans (hω.trans hφ.symm))).trans hψ.symm
  obtain ⟨e, he⟩ := huni.exists_algEquiv hV
  obtain rfl : φ = e.toAlgHom.comp ι :=
    hU.algHom_ext (hφ.trans (((U.map_map _ _).symm.trans he).symm))
  let := (e.toAlgHom.comp ι).toRingHom.toAlgebra
  let e' : Localization.Away g ≃ₐ[R] R' :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g) e'

/-- Enlarging the set of frames localises the ring at one element. -/
theorem exists_isLocalizationAway (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T)
    (hS : S.Nonempty) (hST : S ⊆ T) :
    ∃ (φ : R →ₐ[ℂ] R') (g : R), U.map φ.toRingHom = V ∧
      letI := φ.toRingHom.toAlgebra
      IsLocalization.Away g R' := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨χ, hχ⟩ := exists_map_universalChain_eq (hU.1 s hs)
  obtain ⟨φ, hφ, -⟩ := hU.2 R' V fun t ht => hV.1 t (hST ht)
  exact ⟨φ, _, hφ, hU.isLocalizationAway hV hST hφ hχ⟩

/-- Enlarging the set of frames is flat. -/
theorem exists_flat (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T)
    (hS : S.Nonempty) (hST : S ⊆ T) :
    ∃ φ : R →ₐ[ℂ] R', U.map φ.toRingHom = V ∧ φ.toRingHom.Flat := by
  obtain ⟨φ, g, hφ, hloc⟩ := hU.exists_isLocalizationAway hV hS hST
  let := φ.toRingHom.toAlgebra
  exact ⟨φ, hφ, IsLocalization.flat R' (Submonoid.powers g)⟩

end Chain.IsUniversalFor

end CautisKamnitzer
