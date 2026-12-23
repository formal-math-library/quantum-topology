/-
Proof of the classification of boundary conditions of a semisimple open-closed theory.
-/
import Canon.Frobenius.OpenClosed.BoundaryTheory.Statements
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Canon.Lemmas.OpenClosedTFT.SemisimpleClassification
import Canon.Lemmas.OpenClosedTFT.SpectrumPoints
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Boundary conditions over a semisimple closed algebra are vector bundles

The closed algebra is a power of `ℂ`, indexed by its points. In a maximal theory every point
supports a boundary condition, since otherwise one could be adjoined, and splitting idempotents
gives one with scalar endomorphisms at each point. Any such family is Hom-orthogonal, and by the
Cardy condition every boundary condition is a sum of members.
-/

open CategoryTheory Limits Module OpenClosedTFT

universe u v w

noncomputable section

namespace OpenClosed

variable {C : CommFrobeniusAlgebra.{0, w} ℂ} {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear ℂ B]

/-- A theory from the axioms in the form of the lemmas. -/
private def ofHyp {θ : ∀ a : B, (a ⟶ a) →ₗ[ℂ] ℂ} {ι : ∀ a : B, C →ₗ[ℂ] (a ⟶ a)}
    {adj : ∀ a : B, (a ⟶ a) →ₗ[ℂ] C} (H : BoundaryHyp ℂ C B C.form θ ι adj) :
    BoundaryTheory C B where
  finite := H.finite
  boundaryTrace := θ
  boundaryTrace_comm := H.cyclic
  nondegenerate := H.nondegenerate
  toEnd a := AlgHom.ofLinearMap (ι a : C →ₗ[ℂ] End a) (H.map_one a) fun c d => by
    rw [End.mul_def, mul_comm c d]
    exact H.map_mul a d c
  central := H.central
  adjoint := adj
  adjoint_spec := H.adjoint
  cardy a b n e e' h ψ := H.cardy a b n e e' (fun ν μ => h μ ν) ψ

/-- Over a semisimple closed algebra a maximal category of boundary conditions is equivalent to
that of vector bundles on the points.

Route: Moore–Segal's Theorem 2 at a point is `OpenClosedTFT.BoundaryHyp.exists_simple_of_ne_zero`
(with `OpenClosedTFT.BoundaryHyp.isSemisimpleRing_end`), their Lemma on the bimodules `O_ab` is
`OpenClosedTFT.BoundaryHyp.eq_zero_of_ne` with `OpenClosedTFT.BoundaryHyp.exists_sum_eq_point`,
and the decomposition (3.9) is `OpenClosedTFT.BoundaryHyp.nonempty_decomposition`. Wedderburn's
theorem is `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`. Departures: the endomorphism
algebras are semisimple as nilpotent elements have trace zero
(`OpenClosedTFT.BoundaryHyp.trace_supported`), without the Euler element and the trace form; that
every point supports a boundary condition, which the source takes for granted, follows from
maximality by `OpenClosedTFT.BoundaryHyp.exists_extension`; the equivalence is obtained by
`CategoryTheory.Semisimple.isEquivalence_of_homFamily` for any choice of the simple objects. -/
theorem boundaryTheory_equivalence_vectorBundles_proved {C : CommFrobeniusAlgebra.{0, w} ℂ}
    [IsSemisimpleRing C] {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    (T : BoundaryTheory C B) (hT : T.IsMaximal) :
    (∃ a : C.Points → B, ∀ x,
        T.toEnd (a x) x = 1 ∧ Nonempty (End (a x) ≃ₐ[ℂ] ℂ)) ∧
      ∀ a : C.Points → B,
        (∀ x, T.toEnd (a x) x = 1 ∧ Nonempty (End (a x) ≃ₐ[ℂ] ℂ)) →
          ∃ E : B ≌ (C.Points → FGModuleCat.{v} ℂ),
            E.functor = T.homFamilyFunctor a ∧
            (∀ x, (E.functor ⋙ Pi.eval _ x).Additive ∧ (E.functor ⋙ Pi.eval _ x).Linear ℂ) ∧
            (haveI := hT.hasFiniteBiproducts
            ∀ (W : C.Points → FGModuleCat.{v} ℂ) (n : C.Points → ℕ),
              (∀ x, Basis (Fin (n x)) ℂ (W x)) →
                Nonempty (E.inverse.obj W ≅ ⨁ fun p : Σ x, Fin (n x) => a p.1)) := by
  classical
  have : Fintype C.Points := Fintype.ofFinite _
  have := C.isFrobeniusForm.finite
  obtain ⟨N, ⟨φ₀⟩⟩ := exists_algEquiv_pi (k := ℂ) (C := C)
  obtain ⟨p, hp⟩ := exists_pointsEquiv φ₀
  obtain ⟨φ, hφ⟩ : ∃ φ : C ≃ₐ[ℂ] (C.Points → ℂ), ∀ x : C.Points,
      φ.symm (Pi.single x 1) = (x : C) := by
    refine ⟨φ₀.trans (AlgEquiv.piCongrLeft' ℂ (fun _ => ℂ) p), fun x => ?_⟩
    obtain ⟨i, rfl⟩ := p.surjective x
    rw [hp i]
    refine congrArg φ₀.symm (funext fun j => ?_)
    simp [AlgEquiv.piCongrLeft'_symm_apply, Pi.single_apply]
  have H := T.boundaryHyp
  have := hT.isIdempotentComplete
  have := hT.hasFiniteBiproducts
  have hsupp : ∀ x : C.Points, ∃ b, (T.toEnd b).toLinearMap (φ.symm (Pi.single x 1)) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨t, e, H'⟩ := H.exists_extension φ hx
    have := hT.essSurj_of_isRestriction (AdjoinPoint ℂ B) (ofHyp H') (AdjoinPoint.inclusion ℂ B)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨b, ⟨i⟩⟩ := this.mem_essImage (⟨none⟩ : AdjoinPoint ℂ B)
    exact (AdjoinPoint.isEmpty_iso (k := ℂ) b).false i.symm
  constructor
  · obtain ⟨S, hS⟩ := H.exists_simple_family φ hsupp
    refine ⟨S, fun x => ⟨?_, ?_⟩⟩
    · have h := (hS x).1
      rw [hφ] at h
      exact h
    · have hne : (1 : End (S x)) ≠ 0 := (hS x).2.1
      refine ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ (End (S x))) ⟨?_, fun f => ?_⟩).symm⟩
      · intro c d hcd
        by_contra hcd'
        apply hne
        have h : (c - d) • (1 : End (S x)) = 0 := by
          rw [sub_smul, sub_eq_zero]
          simpa [Algebra.algebraMap_eq_smul_one] using hcd
        exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hcd')
      · obtain ⟨c, hc⟩ := (hS x).2.2 f
        exact ⟨c, by simp [Algebra.algebraMap_eq_smul_one, hc]⟩
  · intro a ha
    have hs : ∀ x, (T.toEnd (a x)).toLinearMap (φ.symm (Pi.single x 1)) = 𝟙 (a x) := fun x => by
      rw [hφ]
      exact (ha x).1
    have h0 : ∀ x, 𝟙 (a x) ≠ 0 := fun x h => by
      obtain ⟨e⟩ := (ha x).2
      have h' : (1 : End (a x)) = 0 := h
      exact one_ne_zero ((map_one e).symm.trans ((congrArg e h').trans (map_zero e)))
    have hscal : ∀ x (f : a x ⟶ a x), ∃ c : ℂ, f = c • 𝟙 (a x) := fun x f => by
      obtain ⟨e⟩ := (ha x).2
      refine ⟨e f, e.injective ?_⟩
      change e (f : End (a x)) = e ((e f) • (1 : End (a x)))
      rw [map_smul, map_one, smul_eq_mul, mul_one]
    have o := H.homOrthogonal φ a hs
    let F := T.homFamilyFunctor a
    have hF : F.IsEquivalence := Semisimple.isEquivalence_of_homFamily F
      (fun Z x => LinearEquiv.refl ℂ (a x ⟶ Z)) (fun f x u => rfl) o hscal h0
      fun Z => H.nonempty_decomposition φ a hs h0 hscal Z
    refine ⟨F.asEquivalence, rfl, fun x => ⟨⟨?_⟩, ⟨?_⟩⟩, fun W n hW => ?_⟩
    · intro Z Z' f g
      exact FGModuleCat.hom_ext (LinearMap.ext fun u => Preadditive.comp_add _ _ _ u f g)
    · intro Z Z' f c
      exact FGModuleCat.hom_ext (LinearMap.ext fun u => Linear.comp_smul _ _ _ u c f)
    · obtain ⟨i⟩ := Semisimple.nonempty_obj_biproduct_iso F
        (fun Z x => LinearEquiv.refl ℂ (a x ⟶ Z)) o hscal h0 W n
        fun x => (finrank_eq_card_basis (hW x)).trans (Fintype.card_fin _)
      exact ⟨F.asEquivalence.inverse.mapIso i.symm ≪≫ (F.asEquivalence.unitIso.app _).symm⟩

/-- **Boundary conditions are vector bundles on the points.**  For a maximal category of boundary
conditions over a semisimple closed algebra and boundary conditions `a x`, each with the scalars as
endomorphisms and on which the unit of its point acts as the identity, the functor
`b ↦ (a x ⟶ b)ₓ` is an equivalence. -/
theorem BoundaryTheory.IsMaximal.isEquivalence_homFamilyFunctor {C : CommFrobeniusAlgebra.{0, w} ℂ}
    [IsSemisimpleRing C] {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    {T : BoundaryTheory C B} (hT : T.IsMaximal) {a : C.Points → B}
    (ha : ∀ x, T.toEnd (a x) x = 1 ∧ Nonempty (End (a x) ≃ₐ[ℂ] ℂ)) :
    (T.homFamilyFunctor a).IsEquivalence := by
  obtain ⟨E, hE, -⟩ := (boundaryTheory_equivalence_vectorBundles_proved T hT).2 a ha
  exact hE ▸ E.isEquivalence_functor

end OpenClosed
