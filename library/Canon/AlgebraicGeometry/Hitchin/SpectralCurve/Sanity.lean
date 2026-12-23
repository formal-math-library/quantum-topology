import Canon.AlgebraicGeometry.Hitchin.Base.Sanity
import Canon.Lemmas.ComplementaryLemmas.SpectralCurve.BaseChange
import Canon.Lemmas.ComplementaryLemmas.SpectralCurve.ProjectiveLine

/-!
# Tests for spectral curves
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry Scheme.Modules TopologicalSpace

namespace ComplementaryLemmas.SpectralCurve

variable {Y : Scheme.{u}} {D : Y.Modules} (hD : D.IsInvertible) {r : ℕ}
  (a : ∀ i : Fin r, Γ(tensorPower D (i + 1), ⊤))

/-- Over an affine open `U` with a generator `e` of the line bundle, where `aᵢ = αᵢ e ^ i`, the
spectral curve is the scheme of roots of `t ^ r - α₁ t ^ (r - 1) + ⋯ + (-1) ^ r αᵣ`. -/
theorem exists_isPullback_spectralCurve {U : Y.Opens} (hU : IsAffineOpen U) {e : Γ(D, U)}
    (he : IsGenerator D e) (α : Fin r → Γ(Y, U))
    (hα : ∀ i : Fin r, α i • powSection e (i + 1) = (tensorPower D (i + 1)).res le_top (a i)) :
    ∃ g : Spec (.of (AdjoinRoot ((spectralPolynomial r Γ(Y, U)).map (MvPolynomial.eval α)))) ⟶
        (spectralCurve hD a).left,
      IsPullback g (Spec.map (CommRingCat.ofHom (AdjoinRoot.of _))) (spectralCurve hD a).hom
        hU.fromSpec := by
  obtain rfl : Chart.coeff a ⟨U, hU, e, he⟩ = α := funext fun i => coord_eq _ (hα i)
  exact ⟨colimit.ι (gluingData a hD).functor ⟨U, hU, e, he⟩,
    ((gluingData a hD).isPullback_natTrans_ι_toBase ⟨U, hU, e, he⟩).flip⟩

/-- A property of schemes over `Y`, local on `Y`, that every finite free algebra has. -/
theorem hom_of_free {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    (h : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B]
      [Module.Finite A B], P (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :
    P (spectralCurve hD a).hom := by
  refine IsZariskiLocalAtTarget.of_openCover (cover hD) fun c => ?_
  have h1 := ((gluingData a hD).isPullback_natTrans_ι_toBase c).flip
  refine (P.arrow_mk_iso_iff (Arrow.isoMk h1.isoPullback (Iso.refl _) ?_)).1 (?_ : P (c.proj a))
  · exact (h1.isoPullback_hom_snd).trans (Category.comp_id _).symm
  · have hm : (c.equation a).Monic := (spectralPolynomial_monic r _).map _
    have := hm.free_adjoinRoot
    have := hm.finite_adjoinRoot
    exact h Γ(Y, c.opens) (AdjoinRoot (c.equation a))

set_option backward.isDefEq.respectTransparency false in
/-- A spectral curve is finite over `Y`. -/
theorem isFinite_hom : IsFinite (spectralCurve hD a).hom :=
  hom_of_free (P := @IsFinite) hD a fun A B _ _ _ _ _ => (IsFinite.SpecMap_iff _).2 <| by
    rw [CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A spectral curve is flat over `Y`. -/
theorem flat_hom : Flat (spectralCurve hD a).hom :=
  hom_of_free (P := @Flat) hD a fun A B _ _ _ _ _ => by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance

/-- The sections of the spectral curve over `Y` are the solutions `t` of its equation
`t ^ r - a₁ t ^ (r - 1) + ⋯ + (-1) ^ r aᵣ = 0` among the sections of the line bundle. -/
theorem exists_section_spectralCurve_iff :
    (∃ s : Y ⟶ (spectralCurve hD a).left, s ≫ (spectralCurve hD a).hom = 𝟙 Y) ↔
      ∃ t : Γ(D, ⊤), horner a t r = 0 :=
  exists_section_iff a hD

/-- The spectral curve of the pullbacks of `a₁, …, aᵣ` is the pullback of the spectral curve. -/
theorem exists_isPullback_pullback {T : Scheme.{u}} (f : T ⟶ Y) :
    ∃ g, IsPullback (spectralCurve (hD.pullback f) (pullbackCoeff f a)).hom g f
      (spectralCurve hD a).hom :=
  ⟨_, isPullback_baseChange a hD⟩

/-- **Example.** The spectral curve of the sections `0` of `𝒪(1)` and `x₀ x₁` of `𝒪(2)` on the
projective line has the equation `t ^ 2 + x₀ x₁ = 0`. One of its fibres is a point, another one has
two points. -/
theorem exists_spectralCurve_varying (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (hD : ((SatakeTheory.projectiveLineCharts k).twist 1).IsInvertible)
      (a : ∀ i : Fin 2, Γ(tensorPower ((SatakeTheory.projectiveLineCharts k).twist 1) (i + 1), ⊤))
      (y y' : (projectiveLine k).left), (∃! z, (spectralCurve hD a).hom z = y) ∧
        ∃ z z', z ≠ z' ∧ (spectralCurve hD a).hom z = y' ∧ (spectralCurve hD a).hom z' = y' :=
  exists_spectralCurve_projectiveLine k h2

end ComplementaryLemmas.SpectralCurve

end
