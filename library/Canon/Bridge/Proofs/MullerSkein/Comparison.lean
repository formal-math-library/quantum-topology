import Canon.Bridge.Proofs.MullerSkein.BaseChange
import Canon.Bridge.Proofs.MullerSkein.Hom
import Canon.Bridge.Proofs.MullerSkein.Injective
import Canon.Bridge.Proofs.MullerSkein.Monogon
import Canon.Bridge.Proofs.MullerSkein.Triple
import Canon.Bridge.Proofs.MullerSkein.Unknot
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Assembly

/-!
# The Muller algebra of links is the skein algebra of marked tangles

Over every commutative ring and unit the class of a link by its lifts gives an isomorphism of the
algebra of links of a triangulable marked surface with the skein algebra of an end locus around the
marked points onto whose algebra that of the points maps. Surjectivity and injectivity are needed
over `ℤ[q^(±1/2)]` only: both algebras commute with a change of the coefficients.

## Main results

* `Canon.MarkedSurface.HasLiftExchange.exists_liftHom`;
* `Canon.MarkedSurface.exists_bijective_algHom_map`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {hS : S.BoundaryMarked} {R : Type*} [CommRing R] {v : Rˣ}

/-- The exchange law gives a homomorphism from the algebra of links to the skein algebra. -/
theorem HasLiftExchange.exists_liftHom
    (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v) :
    ∃ ψ : MullerAlgebra S R v →ₐ[R] _root_.Skein.MullerSkein
        (_root_.Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) R (v ^ 2),
      ∀ L, ψ (MullerAlgebra.mk R v L) =
        liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L :=
  ⟨hex.liftHom (fun _ _ _ h => liftValue_kauffman hex h)
    (fun _ _ h => liftValue_unknotRemoval hex h)
    (fun _ h => liftValue_eq_zero_of_hasMonogon hex h), fun L => hex.liftHom_mk _ _ _ L⟩

/-- The variable `q^(1/2)` is not a root of unity. -/
theorem eq_zero_of_halfVariable_zpow_eq_one {n : ℤ} (h : halfVariable ^ n = 1) : n = 0 := by
  have key : ∀ m : ℤ, ((halfVariable ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T m := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]
      rfl
    | pred m ih =>
      rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]
      rfl
  have h1 := key n
  rw [h, Units.val_one, ← LaurentPolynomial.T_zero] at h1
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact WithBot.coe_injective h2.symm

variable (T : IdealTriangulation S)
  (hex₀ : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) halfVariable)
  (hsurj₀ : ∀ U : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier),
    ∃ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r)
      (c : ℤ[T;T⁻¹]), _root_.Skein.MullerSkein.mk _ _ ℤ[T;T⁻¹] (halfVariable ^ 2) U =
        c • liftClass hS (_root_.Manifold.Orientation.ofOther S.orientation) halfVariable H)
  (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v)
  {D : Type*} [Ring D] [NoZeroDivisors D] [Nontrivial D] [Algebra ℤ[T;T⁻¹] D]
  (hD : Function.Injective (algebraMap ℤ[T;T⁻¹] D))

include hex₀ hsurj₀ hex hD

/-- **The comparison isomorphism at an end locus.** Where the skein algebra of the marked points
maps onto that of a larger end locus, tangles going to themselves, and edges are not killed
there, the algebra of links is the skein algebra of the larger end locus. -/
theorem exists_bijective_algHom_map {P : Set S.carrier} (hsub : (S.marked : Set S.carrier) ⊆ P)
    (hsep : ∀ p ∈ S.marked, ∀ q ∈ S.marked, q ∈ connectedComponentIn P p → q = p)
    (F₀ : _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) ℤ[T;T⁻¹] (halfVariable ^ 2) →ₐ[ℤ[T;T⁻¹]]
      _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation) P ℤ[T;T⁻¹]
        (halfVariable ^ 2))
    (hF₀s : Function.Surjective F₀)
    (hF₀ : ∀ (U₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (U : _root_.Skein.MarkedTangle (𝓡∂ 2) P), U.1.1 = U₀.1.1 →
        F₀ (_root_.Skein.MullerSkein.mk _ _ _ _ U₀) = _root_.Skein.MullerSkein.mk _ _ _ _ U)
    (F : _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2) →ₐ[R]
      _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation) P R (v ^ 2))
    (hF : ∀ (U₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (U : _root_.Skein.MarkedTangle (𝓡∂ 2) P), U.1.1 = U₀.1.1 →
        F (_root_.Skein.MullerSkein.mk _ _ _ _ U₀) = _root_.Skein.MullerSkein.mk _ _ _ _ U)
    (θ : _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation)
      P ℤ[T;T⁻¹] (halfVariable ^ 2) →ₐ[ℤ[T;T⁻¹]] D)
    (hθ : ∀ i L, T.IsEdgeLink i L → θ (F₀
      (liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) halfVariable L)) ≠ 0) :
    ∃ ψ : MullerAlgebra S R v →ₐ[R] _root_.Skein.MullerSkein
        (_root_.Manifold.Orientation.ofOther S.orientation) P R (v ^ 2),
      Function.Bijective ψ ∧ ∀ L, ψ (MullerAlgebra.mk R v L) =
        F (liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L) := by
  obtain ⟨f, hf⟩ := exists_eval_halfVariable v
  let ψ₀ := hex₀.liftHom (fun _ _ _ h => HasLiftExchange.liftValue_kauffman hex₀ h)
    (fun _ _ h => HasLiftExchange.liftValue_unknotRemoval hex₀ h)
    (fun _ h => HasLiftExchange.liftValue_eq_zero_of_hasMonogon hex₀ h)
  have hψ₀ : ∀ L, F₀.comp ψ₀ (MullerAlgebra.mk _ halfVariable L) = F₀
      (liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) halfVariable L) :=
    fun L => congrArg F₀ (hex₀.liftHom_mk _ _ _ L)
  have hinj : Function.Injective (F₀.comp ψ₀) := T.injective_of_apply_isEdgeLink_ne_zero hS _
    (fun n h => eq_zero_of_halfVariable_zpow_eq_one h) hsub hsep F₀ hF₀ (F₀.comp ψ₀) hψ₀ hD θ hθ
  obtain ⟨ψ, hψ⟩ := hex.exists_liftHom
  refine ⟨F.comp ψ, bijective_of_baseChange _ f hf (F₀.comp ψ₀) (F.comp ψ)
    ⟨hinj, hF₀s.comp (hex₀.liftHom_surjective _ _ _ hsurj₀)⟩ fun L => ?_, fun L =>
      congrArg F (hψ L)⟩
  rw [hψ₀, AlgHom.comp_apply, hψ, liftValue, liftValue, map_smul F₀, map_smul F, map_smulₛₗ,
    _root_.Skein.MullerSkein.map_val_zpow f hf, liftClass, liftClass]
  congr 1
  set H := (Link.exists_isLiftHeight hS L).choose_spec.2.choose_spec
  have hpar := (H.isTangleParam hS).of_subset_of_separated hsub hsep
  rw [hF₀ (liftTangle hS H) ⟨(liftTangle hS H).1, _, _, _, _, fun _ _ => (), hpar, rfl, rfl⟩ rfl,
    hF (liftTangle hS H) ⟨(liftTangle hS H).1, _, _, _, _, fun _ _ => (), hpar, rfl, rfl⟩ rfl]
  exact _root_.Skein.MullerSkein.baseChange_mk ..

end Canon.MarkedSurface

end
