import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Canon.AlgebraicGeometry.Group.Fppf.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Extensions of connected group schemes

An extension of a connected group scheme by a connected group scheme is connected.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.GroupDevissage

/-- Geometric connectedness descends along surjective morphisms. -/
theorem geometricallyConnected_of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (h : IsPullback g' f' f g) [Surjective g]
    [GeometricallyConnected f'] : GeometricallyConnected f := by
  refine ⟨fun K _ y Z fst snd hZ => ?_⟩
  obtain ⟨w, -⟩ := (pullback.fst y g).surjective (IsLocalRing.closedPoint K)
  let z := (pullback y g).fromSpecResidueField w
  have hW := IsPullback.of_hasPullback f' (z ≫ pullback.snd y g)
  have hc : ConnectedSpace (pullback f' (z ≫ pullback.snd y g) : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ hW
  have hp := hW.paste_horiz h
  have hyz : (z ≫ pullback.snd y g) ≫ g = (z ≫ pullback.fst y g) ≫ y := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  rw [hyz] at hp
  have hq := IsPullback.of_right' hp hZ
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : Surjective (z ≫ pullback.fst y g) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have hs := MorphismProperty.of_isPullback (P := @Surjective) hq.flip this
  exact hs.surj.connectedSpace (Scheme.Hom.continuous _)

section Extension

variable {S : Scheme.{u}} {A B C : Over S} [GrpObj A] [GrpObj B] [GrpObj C] {i : A ⟶ B} {q : B ⟶ C}
  [IsMonHom i] [IsMonHom q] (h : GroupScheme.IsExtension i q)

include h

/-- The subgroup is the kernel of the quotient map. -/
theorem isPullback_kernel : IsPullback i (toUnit A) q η :=
  have := h.isIso_lift
  .of_iso_pullback ⟨h.comp_eq_one.trans Hom.one_def⟩ (asIso (pullback.lift i (toUnit A)
    (h.comp_eq_one.trans Hom.one_def))) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The quotient map of an extension is a torsor under the subgroup. -/
theorem isPullback_torsor : IsPullback (fst B A * (snd B A ≫ i)) (fst B A) q q := by
  have hK := isPullback_kernel h
  have hs (s : PullbackCone q q) : (s.snd⁻¹ * s.fst) ≫ q = toUnit _ ≫ η := by
    rw [mul_comp, GrpObj.inv_comp, s.condition, inv_mul_cancel, Hom.one_def]
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd (hK.lift _ _ (hs s)))
    (fun s => ?_) (fun s => lift_fst _ _) fun s m h₁ h₂ => ?_⟩⟩
  · rw [mul_comp, Category.assoc, h.comp_eq_one, comp_one, _root_.mul_one]
  · rw [comp_mul, lift_fst, lift_snd_assoc, hK.lift_fst, mul_inv_cancel_left]
  · rw [comp_mul, h₂] at h₁
    refine CartesianMonoidalCategory.hom_ext _ _ (by rw [h₂, lift_fst]) (hK.hom_ext ?_
      (toUnit_unique _ _))
    rw [lift_snd, hK.lift_fst, ← h₁, inv_mul_cancel_left, Category.assoc]

/-- The quotient map of an extension is a quotient map of spaces. -/
theorem isQuotientMap : Topology.IsQuotientMap q.left := by
  obtain ⟨T, g, b, hg, hb⟩ := h.surjective C (𝟙 C)
  have hg' : Topology.IsQuotientMap (b ≫ q).left := by
    rw [← hb, Category.comp_id]
    exact g.left.isOpenMap.isQuotientMap g.left.continuous g.left.surjective
  rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp] at hg'
  exact .of_comp b.left.continuous q.left.continuous hg'

/-- The quotient map of an extension by a group scheme with connected fibres has connected
fibres. -/
theorem geometricallyConnected_quotient [GeometricallyConnected A.hom] :
    GeometricallyConnected q.left := by
  have hp := (isPullback_torsor h).map (Over.forget S)
  have : Surjective ((Over.forget S).map q) := ⟨(isQuotientMap h).surjective⟩
  have : GeometricallyConnected ((Over.forget S).map (fst B A)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst B.hom A.hom))
  have hq := geometricallyConnected_of_isPullback hp
  exact hq

/-- Over a point, an extension of a connected group scheme by a connected one is connected. -/
theorem connectedSpace_of_isExtension [Subsingleton S] [Nonempty S] [GeometricallyConnected A.hom]
    [GeometricallyConnected C.hom] : ConnectedSpace B.left := by
  have := geometricallyConnected_quotient h
  have : ConnectedSpace C.left := GeometricallyConnected.connectedSpace_of_subsingleton C.hom
  have hc := (isQuotientMap h).isCoinducing.isConnected_preimage_of_isClosed
    q.left.isConnected_preimage_singleton isClosed_univ isConnected_univ
  rwa [Set.preimage_univ, ← connectedSpace_iff_univ] at hc

end Extension

/-- A constant group scheme is connected only if it is trivial. -/
theorem subsingleton_of_connectedSpace_constant (S : Scheme.{u}) [Nonempty S] (A : Type u)
    [CommGroup A] [Finite A] (h : ConnectedSpace (GroupScheme.constant S A).X.left) :
    Subsingleton A := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have hi (a : A) : GroupScheme.sigmaIndex S A (sigmaMk (fun _ : A => S) ⟨a, s⟩) = a :=
    congrArg Sigma.fst ((sigmaMk fun _ : A => S).symm_apply_apply ⟨a, s⟩)
  have : PreconnectedSpace (∐ fun _ : A => S : Scheme.{u}) := h.toPreconnectedSpace
  have hc := (GroupScheme.sigmaIndex S A).isLocallyConstant
  exact ⟨fun a b => (hi a).symm.trans ((hc.apply_eq_of_preconnectedSpace _ _).trans (hi b))⟩

end ComplementaryLemmas.GroupDevissage
