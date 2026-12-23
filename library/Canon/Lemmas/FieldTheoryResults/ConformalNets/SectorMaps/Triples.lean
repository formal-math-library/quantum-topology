/-
Morphisms of sectors as triples of an operator and two morphisms of defects.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Morphisms of sectors as triples

A morphism of sectors is determined by its operator and by its two morphisms of defects. These
agree on the two nets, and the operator is linear over them for every bicoloured subinterval of the
circle. Conversely every such triple is a morphism of sectors.

## Main results

* `FieldTheoryResults.ConformalNets.SectorHom.existsUnique_iff`: the triples that are morphisms.
* `FieldTheoryResults.ConformalNets.SectorHom.existsUnique_over_id_iff`: for sectors between the same two
  defects, the operators that commute with the actions.
* `FieldTheoryResults.ConformalNets.DefectHom.existsUnique_over_id_iff`: for defects between the same two
  nets, the isomorphisms of defects.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **A morphism of sectors is a triple of an operator and two morphisms of defects.** Let `δ` and
`ε` be morphisms from the upper and from the lower defect of `H` to those of `K`, equal on the two
nets. A bounded linear map `T` belongs to a morphism of sectors over `δ` and `ε`, and then to just
one, if and only if `T (x v) = δ x (T v)` for the intervals that avoid the lower defect point and
`T (x v) = ε x (T v)` for those that avoid the upper one. -/
theorem SectorHom.existsUnique_iff {H K : SectorObj}
    {δ : SectorObj.upperFunctor.obj H ⟶ SectorObj.upperFunctor.obj K}
    {ε : SectorObj.lowerFunctor.obj H ⟶ SectorObj.lowerFunctor.obj K}
    (hs : DefectObj.srcFunctor.map δ = DefectObj.srcFunctor.map ε)
    (ht : DefectObj.tgtFunctor.map δ = DefectObj.tgtFunctor.map ε)
    (T : H.sector.sector.space →L[ℂ] K.sector.sector.space) :
    (∃! f : SectorHom H K, SectorObj.upperFunctor.map f = δ ∧ SectorObj.lowerFunctor.map f = ε ∧
      f.toCLM = T) ↔
      (∀ J h x v, T (H.sector.sector.white J h x v) =
        K.sector.sector.white J h (δ.src.hom J x) (T v)) ∧
      (∀ J h x v, T (H.sector.sector.black J h x v) =
        K.sector.sector.black J h (δ.tgt.hom J x) (T v)) ∧
      (∀ I h x v, T (H.sector.sector.upper I h x v) =
        K.sector.sector.upper I h (δ.iso.hom I x) (T v)) ∧
      ∀ I h x v, T (H.sector.sector.lower I h x v) =
        K.sector.sector.lower I h (ε.iso.hom I x) (T v) := by
  obtain ⟨α, β, δ⟩ := δ
  obtain ⟨α', β', ε⟩ := ε
  obtain rfl : α = α' := hs
  obtain rfl : β = β' := ht
  constructor
  · rintro ⟨f, ⟨hδ, hε, rfl⟩, -⟩
    cases hδ
    cases hε
    exact ⟨fun J h x v => DFunLike.congr_fun (f.comm_white J h x) v,
      fun J h x v => DFunLike.congr_fun (f.comm_black J h x) v,
      fun I h x v => DFunLike.congr_fun (f.comm_upper I h x) v,
      fun I h x v => DFunLike.congr_fun (f.comm_lower I h x) v⟩
  · rintro ⟨hw, hb, hu, hl⟩
    refine ⟨⟨α, β, δ, ε, T, fun J h x => ContinuousLinearMap.ext (hw J h x),
      fun J h x => ContinuousLinearMap.ext (hb J h x),
      fun I h x => ContinuousLinearMap.ext (hu I h x),
      fun I h x => ContinuousLinearMap.ext (hl I h x)⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro f ⟨hδ, hε, rfl⟩
    cases hδ
    cases hε
    rfl

/-- **For sectors between the same two defects the morphisms over the identities are the operators
that commute with the actions.** A bounded linear map `T` between `D`-`E`-sectors belongs to a
morphism of sectors, `SectorHom`, over the identities of `D` and `E`, and then to just one, if and
only if it commutes with the actions of all bicoloured subintervals. -/
theorem SectorHom.existsUnique_over_id_iff {A B : FiniteNet} {D E : Defect A B}
    {H K : DefectSector D E} (T : H.sector.space →L[ℂ] K.sector.space) :
    (∃! f : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E, K⟩, SectorObj.upperFunctor.map f = 𝟙 _ ∧
      SectorObj.lowerFunctor.map f = 𝟙 _ ∧ f.toCLM = T) ↔
      (∀ J h x v, T (H.sector.white J h x v) = K.sector.white J h x (T v)) ∧
      (∀ J h x v, T (H.sector.black J h x v) = K.sector.black J h x (T v)) ∧
      (∀ I h x v, T (H.sector.upper I h x v) = K.sector.upper I h x (T v)) ∧
      ∀ I h x v, T (H.sector.lower I h x v) = K.sector.lower I h x (T v) :=
  SectorHom.existsUnique_iff (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, D, E, K⟩) (δ := 𝟙 _) (ε := 𝟙 _)
    rfl rfl T

/-- **For defects between the same two nets the morphisms over the identities are the isomorphisms
of defects.** A family of maps belongs to a morphism of defects, `DefectHom`, over the identities of
the nets, and then to just one, if and only if it is a natural isomorphism of defects that is the
identity on white and on black intervals. -/
theorem DefectHom.existsUnique_over_id_iff {A B : FiniteNet} {D E : Defect A B}
    (f : ∀ I, NormalStarAlgHom (D.net.alg I).alg (E.net.alg I).alg) :
    (∃! δ : DefectHom ⟨A, B, D⟩ ⟨A, B, E⟩, DefectObj.srcFunctor.map δ = 𝟙 _ ∧
      DefectObj.tgtFunctor.map δ = 𝟙 _ ∧ δ.iso.hom = f) ↔
      ∃ α : BicolouredNet.Iso D.net E.net, α.hom = f := by
  constructor
  · rintro ⟨⟨α, β, δ⟩, ⟨hα, hβ, rfl⟩, -⟩
    obtain rfl : α = NetIso.id A.net := hα
    obtain rfl : β = NetIso.id B.net := hβ
    exact ⟨⟨δ.hom, δ.bijective, δ.natural, δ.natural_white, δ.natural_black⟩, rfl⟩
  · rintro ⟨α, rfl⟩
    refine ⟨⟨NetIso.id A.net, NetIso.id B.net, α.hom, α.bijective, α.natural, α.natural_white,
      α.natural_black⟩, ⟨rfl, rfl, rfl⟩, fun δ h => ?_⟩
    exact DefectHom.ext h.1 h.2.1 fun I x => by rw [h.2.2]

end FieldTheoryResults.ConformalNets
