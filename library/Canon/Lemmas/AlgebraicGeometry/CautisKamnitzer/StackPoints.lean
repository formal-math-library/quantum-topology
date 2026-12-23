/-
The stack charts inside a scheme with the chains as points.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps

/-!
# Stack charts of a scheme with chains as points

In any scheme with the chains of length `n ≤ N` as points, the point of a universal chain of a
stack chart is an open immersion of an affine space, and these immersions cover the scheme.

## Main results

* `CautisKamnitzer.isOpenImmersion_stackPoint`
* `CautisKamnitzer.exists_mem_range_stackPoint`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

open Chain

variable {N n m : ℕ} {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}

/-- A universal chain of a stack chart: the chains framed by the stacks are its base changes in
exactly one way. -/
def IsStackUniversal (w : ℕ → Fin 2) (hn : n ≤ N) (L : Chain (MvPolynomial (Fin n) ℂ) N n) :
    Prop :=
  L.IsFramedBy (stackFrame w hn) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L' : Chain A N n),
      L'.IsFramedBy (stackFrame w hn) →
        ∃! φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A, L.map φ.toRingHom = L'

/-- The chain ring map to a universal chain is an isomorphism. -/
theorem isIso_specMap_of_isStackUniversal {w : ℕ → Fin 2} {hn : n ≤ N}
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (h : IsStackUniversal w hn L)
    {s : Chain.Frame N n} (hs : s = stackFrame w hn) {φ : ChartRing s →ₐ[ℂ] MvPolynomial (Fin n) ℂ}
    (hφ : (universalChain s).map φ.toRingHom = L) :
    IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  subst hs
  obtain ⟨ψ, hψ, -⟩ := h.2 _ _ (isFramedBy_universalChain (stackFrame w hn))
  have h1 : φ.comp ψ = AlgHom.id ℂ _ := by
    obtain ⟨χ, -, hu⟩ := h.2 _ L h.1
    rw [hu (φ.comp ψ) ?_, hu (AlgHom.id ℂ _) L.map_id]
    exact ((L.map_map ψ.toRingHom φ.toRingHom).symm.trans (by rw [hψ, hφ]))
  have h2 : ψ.comp φ = AlgHom.id ℂ _ := algHom_ext_of_map_universalChain
    (((universalChain _).map_map φ.toRingHom ψ.toRingHom).symm.trans
      (by rw [hφ, hψ]; exact (map_id _).symm))
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), ?_, ?_⟩ <;>
    rw [← specMap_comp_algHom] <;> [rw [h1]; rw [h2]] <;> exact Spec.map_id _

/-- The point of a universal chain is the chart of its frames, up to an isomorphism of affine
schemes. -/
theorem exists_chart_factorisation {fr : Fin (m + 1) → Chain.Frame N n}
    {hn : n ≤ N} (P : PointsModel N n p)
    {P₀ : PointsModel N n (chainSchemeStr fr)}
    (hP₀ : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (g : complexAlgebraPoints (chainSchemeStr fr) A), Corresponds fr g.1 (P₀.pointsEquiv A g))
    (e : Y ≅ chainScheme fr) (he : e.hom ≫ chainSchemeStr fr = p)
    (heq : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A)
      (g' : complexAlgebraPoints (chainSchemeStr fr) A), g'.1 = g.1 ≫ e.hom →
        P₀.pointsEquiv A g' = P.pointsEquiv A g)
    {w : ℕ → Fin 2} {b : Fin (m + 1)} (hb : fr b = stackFrame w hn)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (h : IsStackUniversal w hn L) :
    ∃ φ : ChartRing (fr b) →ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      ((P.pointsEquiv _).symm L).1 ≫ e.hom =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chartMap fr b := by
  obtain ⟨φ, hφ⟩ := exists_map_universalChain_eq (hb ▸ h.1 : L.IsFramedBy (fr b))
  obtain ⟨g', hg'⟩ := exists_point_comp e.hom he ((P.pointsEquiv _).symm L)
  have hL : P₀.pointsEquiv _ g' = L := (heq _ _ g' hg').trans ((P.pointsEquiv _).apply_symm_apply L)
  refine ⟨φ, isIso_specMap_of_isStackUniversal h hb hφ, ?_⟩
  have := ((hL ▸ hP₀ _ g') _ (AlgHom.id ℂ _) b φ).2 ((L.map_id).trans hφ.symm)
  rw [← hg']
  refine Eq.trans ?_ this
  rw [show (CommRingCat.ofHom (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ)).toRingHom) = 𝟙 _ from rfl,
    Spec.map_id, Category.id_comp]

variable {hn : n ≤ N}

/-- The point of a universal chain of a stack chart is an open immersion. -/
theorem isOpenImmersion_stackPoint (P : PointsModel N n p) {w : ℕ → Fin 2}
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (h : IsStackUniversal w hn L) :
    IsOpenImmersion ((P.pointsEquiv _).symm L).1 := by
  obtain ⟨m, fr, hfr⟩ := exists_surjective_frames (n := n) (N := N) (by omega)
  obtain ⟨P₀, hP₀⟩ := exists_pointsModel_chainScheme hfr
  obtain ⟨e, he, heq⟩ := exists_iso_of_chainEquiv P P₀ (fun A _ _ => Equiv.refl _)
    (fun _ _ _ _ _ _ _ _ => rfl)
  obtain ⟨b, hb⟩ := hfr (stackFrame w hn)
  obtain ⟨φ, hφ, hfac⟩ := exists_chart_factorisation P hP₀ e he heq hb h
  have := isOpenImmersion_chartMap hfr b
  rw [show ((P.pointsEquiv _).symm L).1 =
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chartMap fr b) ≫ e.inv by
    rw [← hfac, Category.assoc, e.hom_inv_id, Category.comp_id]]
  infer_instance

/-- The universal chains of the stack charts cover a scheme with chains as points. -/
theorem exists_mem_range_stackPoint (hn : n ≤ N) (P : PointsModel N n p) (y : Y) :
    ∃ w : ℕ → Fin 2, ∀ L : Chain (MvPolynomial (Fin n) ℂ) N n, IsStackUniversal w hn L →
      y ∈ Set.range ((P.pointsEquiv _).symm L).1 := by
  obtain ⟨m, fr, hfr⟩ := exists_surjective_frames (n := n) (N := N) (by omega)
  obtain ⟨P₀, hP₀⟩ := exists_pointsModel_chainScheme hfr
  obtain ⟨e, he, heq⟩ := exists_iso_of_chainEquiv P P₀ (fun A _ _ => Equiv.refl _)
    (fun _ _ _ _ _ _ _ _ => rfl)
  obtain ⟨b, w, hb, x, hx⟩ := exists_mem_range_stackChart hfr hn (e.hom y)
  refine ⟨w, fun L h => ?_⟩
  obtain ⟨φ, hφ, hfac⟩ := exists_chart_factorisation P hP₀ e he heq hb h
  let z := inv (Spec.map (CommRingCat.ofHom φ.toRingHom)) x
  refine ⟨z, ?_⟩
  apply e.hom.homeomorph.injective
  change (((P.pointsEquiv _).symm L).1 ≫ e.hom) z = e.hom y
  rw [hfac, ← hx, Scheme.Hom.comp_apply]
  congr 1
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

end CautisKamnitzer
