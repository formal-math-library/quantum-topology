/-
Nondegeneracy of the twisted intersection numbers at a character of a finite group.
-/
import Canon.Lemmas.CassonGordon.Twisted.Cohomology
import Canon.Lemmas.CassonGordon.Twisted.InteriorDuality
import Canon.Lemmas.CassonGordon.Twisted.LiftOrientation
import Mathlib.Topology.Homotopy.Lifting

/-!
# Nondegeneracy of twisted intersection numbers

Let `(X, S)` be a pair whose complement is an oriented manifold with fundamental chains given by
`z`, with a collar and a push off `S`, and let `χ` be a character of a finite group with a cover
`p : E → X` of the cocycle.  A twisted relative cocycle orthogonal to all twisted relative cocycles
is a twisted coboundary, and a relative one where the twisted cohomology of `S` of degree one
vanishes.

## Main results

* `Knot.CassonGordon.IsCocycleCover.exists_twistedDifferential_eq_of_forall_twistedCupValue`.
* `Knot.CassonGordon.IsCocycleCover.mem_relativeTwistedCoboundaries_of_forall_twistedCupValue`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Module

noncomputable section

namespace Knot.CassonGordon

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- A deformation of a neighbourhood onto a subset that fixes the subset lifts along a covering. -/
theorem exists_lift_deformation {p : C(E, X)} (hc : IsCoveringMap p) {S N : Set X}
    (H : C(unitInterval × N, N)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (hfix : ∀ t (x : N), (x : X) ∈ S → H (t, x) = x) :
    ∃ H' : C(unitInterval × p ⁻¹' N, p ⁻¹' N), (∀ x, H' (0, x) = x) ∧
      (∀ x, (H' (1, x) : E) ∈ p ⁻¹' S) ∧
      ∀ x : p ⁻¹' N, (x : E) ∈ p ⁻¹' S → H' (1, x) = x := by
  let q : C(p ⁻¹' N, N) :=
    ⟨N.restrictPreimage p, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcov : IsCoveringMap q := hc.restrictPreimage N
  let H₀ : C(unitInterval × p ⁻¹' N, N) :=
    H.comp ((ContinuousMap.id unitInterval).prodMap q)
  have hH₀ : ∀ x, H₀ (0, x) = q (ContinuousMap.id _ x) := fun x => h0 (q x)
  set H' := hcov.liftHomotopy H₀ (ContinuousMap.id _) hH₀
  have hl : ∀ t x, q (H' (t, x)) = H (t, q x) := fun t x =>
    congrFun (hcov.liftHomotopy_lifts H₀ (ContinuousMap.id _) hH₀) (t, x)
  have hz : ∀ x, H' (0, x) = x := hcov.liftHomotopy_zero H₀ (ContinuousMap.id _) hH₀
  refine ⟨H', hz, fun x => ?_, fun x hx => ?_⟩
  · show p (H' (1, x) : E) ∈ S
    have h := hl 1 x
    rw [show p (H' (1, x) : E) = (H (1, q x) : X) from congrArg Subtype.val h]
    exact h1 _
  · refine (hcov.const_of_comp (g := fun t => H' (t, x))
      (H'.continuous.comp (continuous_id.prodMk continuous_const)) (fun t t' => ?_) 1 0).trans
      (hz x)
    rw [hl, hl, hfix t (q x) hx, hfix t' (q x) hx]

/-- A homotopy of the identity lifts along a covering. -/
theorem exists_lift_homotopy {p : C(E, X)} (hc : IsCoveringMap p) (P : C(unitInterval × X, X))
    (hP0 : ∀ x, P (0, x) = x) :
    ∃ P' : C(unitInterval × E, E), (∀ x, P' (0, x) = x) ∧
      ∀ t x, p (P' (t, x)) = P (t, p x) := by
  let P₀ : C(unitInterval × E, X) := P.comp ((ContinuousMap.id unitInterval).prodMap p)
  have hP₀ : ∀ x, P₀ (0, x) = p (ContinuousMap.id _ x) := fun x => hP0 (p x)
  exact ⟨_, hc.liftHomotopy_zero P₀ (ContinuousMap.id _) hP₀, fun t x =>
    congrFun (hc.liftHomotopy_lifts P₀ (ContinuousMap.id _) hP₀) (t, x)⟩

/-- A complex cochain of positive degree that is zero on the integral cycles is a coboundary. -/
theorem exists_singularCoboundary_eq_of_forall_cycles {j : ℕ} {φ : singularCochain X ℂ (j + 1)}
    (h : ∀ c : singularChain X (j + 1), singularChainBoundary X (j + 1) c = 0 →
      Finsupp.linearCombination ℤ φ c = 0) :
    ∃ η : singularCochain X ℂ j, singularCoboundary ℂ X ℂ j η = φ := by
  obtain ⟨η, -, hη⟩ := exists_isVanishingOn_coboundary_eq (R := ℂ)
    (Module.Baer.of_divisible ℂ) (S := (∅ : Set X)) (φ := φ) fun c hc => h c <| by
      refine Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun σ hσ => ?_)
      exact (mem_singularChainsIn_iff _).1 hc σ hσ (stdSimplex.vertex 0)
  exact ⟨η, hη⟩

variable {G : Type} [AddCommGroup G] [Fintype G] {a : singularCochain X G 1} {p : C(E, X)}
  {b : E → G} (hp : IsCocycleCover a p b) (χ : AddChar G ℂ)
include hp

/-- The differential twisted by a character squares to zero. -/
theorem IsCocycleCover.twistedDifferential_twistedDifferential (n : ℕ)
    (φ : singularCochain X ℂ n) :
    twistedDifferential (charMultiplier χ a) (n + 1)
      (twistedDifferential (charMultiplier χ a) n φ) = 0 := by
  have h := hp.lowerCochain_coverCochain χ (twistedDifferential (charMultiplier χ a) (n + 1)
    (twistedDifferential (charMultiplier χ a) n φ))
  rw [← hp.singularCoboundary_coverCochain, ← hp.singularCoboundary_coverCochain,
    singularCoboundary_sq_apply, map_zero, eq_comm] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

variable [T2Space X] [T2Space E] (hc : IsCoveringMap p) {S N : Set X} (hS : IsClosed S)
  (hSN : S ⊆ N) (H : C(unitInterval × N, N)) (h0 : ∀ x, H (0, x) = x)
  (h1 : ∀ x, (H (1, x) : X) ∈ S) (hfix : ∀ t (x : N), (x : X) ∈ S → H (t, x) = x)
  (P : C(unitInterval × X, X)) (hP0 : ∀ x, P (0, x) = x) (hP1 : ∀ x, P (1, x) ∉ S)
  {O : singularChain (Sᶜ : Set X) 4 → (Sᶜ : Set X) → Prop} (hO : IsOrientation O)
  {z : singularChain X 4} (hzS : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
  (hz : ∀ K : Set (Sᶜ : Set X), IsCompact K → ∃ c, IsOrientedFundamentalChain O K c ∧
    HomologousRel (Subtype.val '' K)ᶜ z (singularChainPush 4 (subsetInclusion Sᶜ) c))
include hc hS hSN h0 h1 hfix hP0 hP1 hO hzS hz

/-- **A twisted relative cocycle orthogonal to all twisted relative cocycles is a twisted
coboundary.** -/
theorem IsCocycleCover.exists_twistedDifferential_eq_of_forall_twistedCupValue
    {φ : singularCochain X ℂ 2} (hφ : φ ∈ relativeTwistedCocycles (charMultiplier χ a) S 2)
    (hpair : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a) S 2,
      twistedCupValue (charMultiplier χ a) z φ ψ = 0) :
    ∃ η, twistedDifferential (charMultiplier χ a) 1 η = φ := by
  set u := charMultiplier χ a
  set Φ := coverCochain χ p b 2 φ with hΦ
  have hΦd : singularCoboundary ℂ E ℂ 2 Φ = 0 := by
    rw [hΦ, hp.singularCoboundary_coverCochain,
      show twistedDifferential u 2 φ = 0 from hφ.2, map_zero]
  have hΦS : IsVanishingOn Φ (p ⁻¹' S) := fun τ hτ => by
    have h : φ (singularSimplexMap 2 p τ) = 0 :=
      (isVanishingOn_iff_comp_singularSimplexMap φ).2 (congrFun hφ.1) _ hτ
    show χ _ * φ _ = 0
    rw [h, mul_zero]
  obtain ⟨H', h0', h1', h1S'⟩ := exists_lift_deformation hc H h0 h1 hfix
  obtain ⟨P', hP0', hP'⟩ := exists_lift_homotopy hc P hP0
  obtain ⟨η, hη⟩ := exists_singularCoboundary_eq_of_forall_cycles (φ := Φ) fun c hc' => by
    refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
    rw [show f (Finsupp.linearCombination ℤ Φ c) = f.toAddMonoidHom _ from rfl,
      ← linearCombination_comp_addMonoidHom]
    refine linearCombination_eq_zero_of_forall_cup_eq_zero (n := 4) (j := 1) (q := 2)
      (hS.preimage p.continuous) (preimage_mono hSN) H' h0' h1' h1S' P' hP0'
      (fun x hx => hP1 (p x) (by rwa [← hP'])) (by norm_num)
      (hO.pullback (p := ⟨Sᶜ.restrictPreimage p,
        (p.continuous.comp continuous_subtype_val).subtype_mk _⟩)
        (hc.restrictPreimage Sᶜ).isLocalHomeomorph)
      (z := hp.liftChain 4 z) ?_ ?_ rfl (fun τ hτ => ?_) ?_ (fun Ψ hΨS hΨd => ?_) hc'
    · rw [hp.singularChainBoundary_liftChain 3]
      exact hp.liftChain_mem_singularChainsIn (n := 3) (S := S) hzS
    · exact fun K hK => hp.exists_restrict_liftChain hc Sᶜ hO hz hK
    · show f (Φ τ) = 0
      rw [hΦS τ hτ, map_zero]
    · rw [singularCoboundary_comp_addMonoidHom_ringChange ℂ ℚ, hΦd]
      exact funext fun τ => map_zero f
    · let Ψ' : singularCochain E ℂ 2 := fun τ => (Ψ τ : ℂ)
      have hΨ'd : singularCoboundary ℂ E ℂ 2 Ψ' = 0 := by
        rw [show Ψ' = ((algebraMap ℚ ℂ : ℚ →+* ℂ).toAddMonoidHom ∘ Ψ) from
            funext fun τ => rfl,
          singularCoboundary_comp_addMonoidHom_ringChange ℚ ℂ, hΨd]
        exact funext fun τ => map_zero _
      have hlow : hp.lowerCochain χ 2 Ψ' ∈ relativeTwistedCocycles u S 2 := by
        refine ⟨funext fun σ => ?_, ?_⟩
        · show hp.lowerCochain χ 2 Ψ' (singularSimplexMap 2 (subsetInclusion S) σ) = 0
          rw [hp.lowerCochain_apply]
          refine Finset.sum_eq_zero fun g _ => ?_
          have h : Ψ (hp.liftSimplex (singularSimplexMap 2 (subsetInclusion S) σ) g) = 0 :=
            hΨS _ fun t => by
              show p _ ∈ S
              rw [show p (toMap (hp.liftSimplex _ g) t) =
                  toMap (singularSimplexMap 2 (subsetInclusion S) σ) t from
                congrArg (fun q => toMap q t) (hp.liftSimplex_spec _ g).1]
              exact (toMap σ t).2
          simp [Ψ', h]
        · show twistedDifferential u 2 _ = 0
          rw [← hp.lowerCochain_singularCoboundary, hΨ'd, map_zero]
      have hcup := hp.linearCombination_cup_liftChain χ φ (Ψ := Ψ')
        (fun τ => by simp [Ψ']) z
      rw [hpair _ hlow] at hcup
      refine Eq.trans ?_ ((congrArg f hcup).trans (map_zero f))
      rw [show f (Finsupp.linearCombination ℤ _ (hp.liftChain 4 z)) = f.toAddMonoidHom _ from rfl,
        ← linearCombination_comp_addMonoidHom]
      congr 2
      funext τ
      simp only [Function.comp_apply, cochainCupAux_apply, LinearMap.mul_apply',
        LinearMap.toAddMonoidHom_coe, Ψ']
      rw [mul_comm _ (Ψ _), mul_comm _ ((Ψ _ : ℚ) : ℂ), ← Rat.smul_def, map_smul, smul_eq_mul]
  refine ⟨(Fintype.card G : ℂ)⁻¹ • hp.lowerCochain χ 1 η, ?_⟩
  rw [map_smul, ← hp.lowerCochain_singularCoboundary, hη, hp.lowerCochain_coverCochain,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- **Nondegeneracy.**  Where every twisted cocycle of degree one on `S` is a coboundary, a twisted
relative cocycle orthogonal to all is a relative coboundary. -/
theorem IsCocycleCover.mem_relativeTwistedCoboundaries_of_forall_twistedCupValue
    (hS1 : ∀ ν : singularCochain S ℂ 1,
      twistedDifferential (fun e => charMultiplier χ a (singularSimplexMap 1 (subsetInclusion S) e))
        1 ν = 0 →
      ∃ κ, twistedDifferential
        (fun e => charMultiplier χ a (singularSimplexMap 1 (subsetInclusion S) e)) 0 κ = ν)
    {φ : singularCochain X ℂ 2} (hφ : φ ∈ relativeTwistedCocycles (charMultiplier χ a) S 2)
    (hpair : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a) S 2,
      twistedCupValue (charMultiplier χ a) z φ ψ = 0) :
    φ ∈ relativeTwistedCoboundaries (charMultiplier χ a) S 1 := by
  obtain ⟨η, hη⟩ := hp.exists_twistedDifferential_eq_of_forall_twistedCupValue χ hc hS hSN H h0 h1
    hfix P hP0 hP1 hO hzS hz hφ hpair
  obtain ⟨κ, hκ⟩ := hS1 (restrictCochain S 1 η) (by
    rw [← restrictCochain_twistedDifferential, hη]
    exact hφ.1)
  refine ⟨η - twistedDifferential (charMultiplier χ a) 0 (extendByZero S κ), ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, restrictCochain_twistedDifferential,
      show restrictCochain S 0 (extendByZero S κ) = κ from
        funext (extendByZero_singularSimplexMap κ), hκ, sub_self]
  · rw [map_sub, hp.twistedDifferential_twistedDifferential, hη, sub_zero]

end Knot.CassonGordon
