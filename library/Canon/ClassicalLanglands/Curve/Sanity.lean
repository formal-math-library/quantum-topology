import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.NumberTheory.FunctionField.LocalField.Sanity
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.RingHom.Finite

/-!
# Tests for smooth projective connected curves
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.IsSmoothProjectiveCurve.Sanity

variable (k : Type u) [Field k]

theorem not_isField_mvPolynomial : ¬ IsField (MvPolynomial Unit k) := fun h =>
  Polynomial.not_isField k ((MvPolynomial.pUnitAlgEquiv k).symm.toRingEquiv.toMulEquiv.isField h)

/-- The projective line over `k` is a smooth projective connected curve. -/
theorem isSmoothProjectiveCurve_projectiveLine :
    IsSmoothProjectiveCurve (ProjectiveLineModel.projectiveLineHom k) where
  connectedSpace := inferInstance

/-- The bundled curves of `SmoothProjectiveCurve` are exactly the morphisms of this class. -/
theorem isSmoothProjectiveCurve_iff_exists_bundled {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) :
    IsSmoothProjectiveCurve f ↔
      ∃ C : SmoothProjectiveCurve k, ∃ e : X = C.toScheme, f = eqToHom e ≫ C.hom := by
  constructor
  · intro h
    exact ⟨⟨X, f, h.toSmoothOfRelativeDimension, h.toIsProper, h.connectedSpace⟩, rfl, by simp⟩
  · rintro ⟨C, rfl, rfl⟩
    simp only [eqToHom_refl, Category.id_comp]
    exact { toSmoothOfRelativeDimension := C.smoothOfRelativeDimension
            toIsProper := C.isProper
            connectedSpace := C.connectedSpace }

/-- A point is not a curve: `Spec k` has relative dimension zero over `k`. -/
theorem not_isSmoothProjectiveCurve_point :
    ¬ IsSmoothProjectiveCurve (𝟙 (Spec (CommRingCat.of k))) := by
  intro h
  have h1 : SmoothOfRelativeDimension 1 (Spec.map (𝟙 (CommRingCat.of k))) := by
    rw [Spec.map_id]; exact h.toSmoothOfRelativeDimension
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 1)] at h1
  obtain ⟨s, hs, hP⟩ := h1
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ s, t ≠ (0 : k) := by
    by_contra hne
    push Not at hne
    have : Ideal.span s ≤ (⊥ : Ideal k) := Ideal.span_le.2 fun t ht => Ideal.mem_bot.2 (hne t ht)
    exact bot_ne_top (top_le_iff.1 (hs ▸ this))
  have h2 := hP t ht
  rw [CommRingCat.hom_id, RingHom.comp_id,
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h2
  let e : k ≃ₐ[k] Localization.Away t :=
    IsLocalization.atUnits k (Submonoid.powers t) (fun m hm => by
      obtain ⟨n, rfl⟩ := hm
      exact (Ne.isUnit ht0).pow n)
  have hsur : Function.Surjective (algebraMap k (Localization.Away t)) := fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, (e.commutes y).symm⟩
  have hsub : Subsingleton (Ω[Localization.Away t⁄k]) :=
    KaehlerDifferential.subsingleton_of_surjective k _ hsur
  have hnt : Nontrivial (Localization.Away t) := e.injective.nontrivial
  have := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := Localization.Away t) 1
  simp at this

/-- The affine line is not a projective curve: it is not proper over `k`. -/
theorem not_isSmoothProjectiveCurve_affineLine :
    ¬ IsSmoothProjectiveCurve
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k)))) := by
  intro h
  have := h.toIsProper
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k)))) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨h.toIsProper, inferInstance⟩
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap] at hfin
  exact Algebra.IsIntegral.isField_iff_isField (R := k) (S := MvPolynomial Unit k)
    (algebraMap k (MvPolynomial Unit k)).injective |>.1 (Field.toIsField k) |>
      not_isField_mvPolynomial k

/-- The empty scheme is not a curve: a curve is connected, hence non-empty. -/
theorem not_isSmoothProjectiveCurve_empty {X : Scheme.{u}} [IsEmpty X]
    (f : X ⟶ Spec (CommRingCat.of k)) : ¬ IsSmoothProjectiveCurve f := fun h =>
  isEmpty_iff.1 inferInstance h.connectedSpace.toNonempty.some

/-- Two disjoint copies of a curve are not a curve: a curve is connected. -/
theorem not_isSmoothProjectiveCurve_coprod {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsSmoothProjectiveCurve f] : ¬ IsSmoothProjectiveCurve (Limits.coprod.desc f f) := by
  intro h
  have := h.connectedSpace
  have : ConnectedSpace X := IsSmoothProjectiveCurve.connectedSpace f
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let P := (Limits.coprod.inl : X ⟶ X ⨿ X)
  let Q := (Limits.coprod.inr : X ⟶ X ⨿ X)
  obtain ⟨z, -, hzP, hzQ⟩ := (PreconnectedSpace.isPreconnected_univ (α := (X ⨿ X : Scheme)))
    (Set.range P) (Set.range Q) P.opensRange.isOpen Q.opensRange.isOpen
    (isCompl_range_inl_inr _ _).codisjoint.top_le ⟨P x, trivial, x, rfl⟩ ⟨Q x, trivial, x, rfl⟩
  exact (isCompl_range_inl_inr _ _).disjoint.ne_of_mem hzP hzQ rfl

/-- In particular two disjoint projective lines are not a curve. -/
theorem not_isSmoothProjectiveCurve_twoLines :
    ¬ IsSmoothProjectiveCurve (Limits.coprod.desc (ProjectiveLineModel.projectiveLineHom k)
      (ProjectiveLineModel.projectiveLineHom k)) :=
  haveI := isSmoothProjectiveCurve_projectiveLine k
  not_isSmoothProjectiveCurve_coprod k _

/-- A curve is integral, in particular irreducible. -/
theorem isIntegral_and_irreducibleSpace {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsSmoothProjectiveCurve f] : AlgebraicGeometry.IsIntegral X ∧ IrreducibleSpace X := by
  have : ConnectedSpace X := IsSmoothProjectiveCurve.connectedSpace f
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected f
  exact ⟨this, inferInstance⟩

end AlgebraicGeometry.IsSmoothProjectiveCurve.Sanity

end
