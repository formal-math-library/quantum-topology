import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine.Sanity
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Circle.Sanity
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Comparison

/-!
# Tests for the comparison of the forms of geometric fixed points
-/

noncomputable section

namespace GeometricFixedPointsSanity

universe u v w

open CategoryTheory OrthogonalSpectrum CoordinateFree ComplementaryLemmas CircleFixedPointsSanity
open scoped Simplicial

section Localization

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {U : Type u}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {H : Subgroup G} [H.Normal]
  {L : GenuineSpectra.{u} G} {L' : GenuineSpectra.{u} (G ⧸ H)}

/-- The geometric fixed points of genuine spectra are unique up to natural equivalence. -/
theorem geometricFixedPointsLocalization_unique
    (T T' : GeometricFixedPointsLocalization 𝒰 H L L') : SSet.NatEquiv T.toFun T'.toFun :=
  (L.natEquiv_loc_comp_iff L'.quasicategory _ _).1 (T.toFun_loc.trans T'.toFun_loc.symm)

/-- The geometric fixed points of genuine spectra exist exactly if the universe is complete and the
point-set functor keeps equivalences. -/
theorem nonempty_geometricFixedPointsLocalization_iff :
    Nonempty (GeometricFixedPointsLocalization 𝒰 H L L') ↔ 𝒰.IsComplete ∧
      ∀ ⦃X Y : GSpectrum.{u} G⦄ (f : X ⟶ Y), genuineEquivalences G f →
        genuineEquivalences (G ⧸ H) ((ComplementaryLemmas.geometricFixedPoints 𝒰 H).map f) := by
  have key := L.exists_natEquiv_loc_comp_iff L'.quasicategory
    (nerveMap (ComplementaryLemmas.geometricFixedPoints 𝒰 H) ≫ L'.loc)
  have hf {X Y : GSpectrum.{u} G} (f : X ⟶ Y) : L'.obj.IsInvertibleEdge
      ((nerveMap (ComplementaryLemmas.geometricFixedPoints 𝒰 H) ≫ L'.loc).app _
        (ComposableArrows.mk₁ f)) ↔
      genuineEquivalences (G ⧸ H) ((ComplementaryLemmas.geometricFixedPoints 𝒰 H).map f) :=
    (iff_of_eq (congrArg (fun e => L'.obj.IsInvertibleEdge (L'.loc.app (Opposite.op ⦋1⦌) e))
      (nerveMap_app_mk₁ (ComplementaryLemmas.geometricFixedPoints 𝒰 H) f))).trans
        (genuineSpectra_isInvertibleEdge_iff L' _)
  refine ⟨fun ⟨T⟩ => ⟨T.isComplete, fun X Y f h => (hf f).1 (key.1 ⟨_, T.toFun_loc⟩ f h)⟩,
    fun ⟨hc, h⟩ => ?_⟩
  obtain ⟨T, hT⟩ := key.2 fun X Y f hXY => (hf f).2 (h f hXY)
  exact ⟨⟨hc, T, hT⟩⟩

end Localization

section Terms

theorem bijective_hocolimMap {J : Type u} [SmallCategory J] {D E : J ⥤ OrthogonalSpectrum.{u}}
    (τ : D ⟶ 𝟭 J ⋙ E) {n : ℕ} (h : ∀ j, Function.Bijective ((τ.app j).f n)) :
    Function.Bijective ((spectrumHocolim.map (𝟭 J) τ).f n) := by
  let e (j : J) := Equiv.ofBijective _ (h j)
  refine Function.bijective_iff_has_inverse.2 ⟨spectrumHocolim.Level.map (𝟭 J)
    (fun j => (e j).symm) (fun i j a x => (e j).symm_apply_eq.2 ?_)
    (fun j => (e j).symm_apply_eq.2 ((τ.app j).f_base n).symm), ?_, ?_⟩
  · exact ((congrArg ((E.map a).f n) ((e i).apply_symm_apply x)).symm.trans
      (congrArg (fun f => MatrixGroupSpectrum.Hom.f f n ((e i).symm x)) (τ.naturality a)).symm)
  · refine spectrumHocolim.Level.ind rfl fun k c t x => ?_
    exact congrArg (spectrumHocolim.Level.mk (D := D) c t) ((e _).symm_apply_apply x)
  · refine spectrumHocolim.Level.ind rfl fun k c t x => ?_
    exact congrArg (spectrumHocolim.Level.mk (D := E) c t) ((e _).apply_symm_apply x)

variable {G : Type v} [Group G] [Finite G] {K : Type w} [CommGroup K] (ι : G →* K)

theorem bijective_diagonal_zero (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (X : OrthogonalSpectrum.{u}) : Function.Bijective
      (spaceAtMap X (isometrySum (regularEmbedding G 0) (.id : V →ₗᵢ[ℝ] V)) 0) := by
  have : IsEmpty (Fin (0 * Nat.card G)) := ⟨fun i => absurd i.2 (by simp)⟩
  let r : EuclideanSpace ℝ (Fin (0 * Nat.card G)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
    { toLinearMap := 0, norm_map' := fun x => by simp [Subsingleton.elim x 0] }
  have h₁ : r.comp (regularEmbedding G 0) = .id :=
    LinearIsometry.ext fun _ => Subsingleton.elim _ _
  have h₂ : (regularEmbedding G 0).comp r = .id :=
    LinearIsometry.ext fun _ => Subsingleton.elim _ _
  refine Function.bijective_iff_has_inverse.2 ⟨spaceAtMap X (isometrySum r .id) 0,
    fun x => ?_, fun x => ?_⟩
  · rw [spaceAtMap_zero_comp, isometrySum_comp, h₁]
    exact spaceAtMap_id X x
  · rw [spaceAtMap_zero_comp, isometrySum_comp, h₂]
    exact spaceAtMap_id X x

theorem bijective_fixedToGeometric_zero (V : Action EuclideanSpaceCat.{u} K)
    (X : GSpectrum.{u} G) : Function.Bijective ((fixedToGeometricHom ι V X).f 0) := by
  have hb := bijective_diagonal_zero (G := G) V.V X.V
  refine ⟨fun x y h => Subtype.ext (hb.1 (congrArg Subtype.val h)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hb.2 y.1
  refine ⟨⟨x, fun g _ => hb.1 ?_⟩, Subtype.ext hx⟩
  have h := y.2 g
  have e : regularMatrix G 0 g = 1 := Subtype.ext (Matrix.ext fun i => absurd i.2 (by simp))
  rw [e, (shiftedAction ι V X).V.act_one, ← hx] at h
  exact (shiftedAction_regularShift ι V X g x).symm.trans h

end Terms

section Circle

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse Circle U)
  (p : ℕ) [Fact p.Prime] (X : GSpectrum.{u} (pruferLevel p 1))

/-- The comparison takes the term of a subrepresentation `V` to the term of the family with the
single member `V`. -/
theorem inclusion_geometricFixedPointsComparison (V : FreePart 𝒰 (cyclicToCircle p).range) :
    spectrumHocolim.inclusion ((freePartRep 𝒰 (cyclicToCircle p).range ⋙
        shiftedValue (cyclicToCircle p) (fixedPoints ⊤)).flip.obj X ⋙ Action.forget _ _) V ≫
      ((geometricFixedPointsComparison 𝒰 p).app X).hom.hom =
    (((shiftedValue (cyclicToCircle p) (fixedPoints ⊤)).map
        ((singleRep 𝒰 (cyclicToCircle p).range).app V)).app X).hom ≫
      spectrumHocolim.inclusion ((familyRep 𝒰 (cyclicToCircle p).range ⋙
        shiftedValue (cyclicToCircle p) (fixedPoints ⊤)).flip.obj X ⋙ Action.forget _ _)
          (singleFamily.obj V) :=
  spectrumHocolim.inclusion_map _ _ _

/-- The classical geometric fixed points lie in the extended form. -/
theorem injective_classicalGeometricFixedPointsComparison (n : ℕ) : Function.Injective
    (((classicalGeometricFixedPointsComparison 𝒰 p).app X).hom.hom.f n) :=
  (spectrumHocolim.inclusion_injective_of_forall_eq
    (D := (familyRep 𝒰 (cyclicToCircle p).range ⋙ shiftedValue (cyclicToCircle p)
      (fixedPointFunctor (pruferLevel p 1))).flip.obj X ⋙ Action.forget _ _)
    (j := emptyFamily _) eq_emptyFamily n).comp fun _ _ h => Subtype.ext
      (zeroShift_injective ((familyRep 𝒰 (cyclicToCircle p).range).obj (emptyFamily _)).V X.V _
        (congrArg Subtype.val h))

/-- At level zero, where `ℝⁿ` and `ℝⁿ ⊗ ρ` are zero, the lax form of the geometric fixed points and
the extended form agree. -/
theorem bijective_laxGeometricFixedPointsComparison_zero :
    Function.Bijective (((laxGeometricFixedPointsComparison 𝒰 p).app X).hom.hom.f 0) :=
  bijective_hocolimMap _ fun V => bijective_fixedToGeometric_zero (cyclicToCircle p)
    ((familyRep 𝒰 (cyclicToCircle p).range).obj V) X

end Circle

end GeometricFixedPointsSanity

end
