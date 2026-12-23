/-
The cup product on the first cohomology of a closed surface group with twisted coefficients.
-/
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Duality for the first cohomology of a closed surface group

Let a representation of the fundamental group of a closed oriented surface carry an invariant
symmetric nondegenerate form.  The cup product of two cocycles, paired by the form and evaluated on
a cycle that represents the fundamental class, depends only on their classes, and it is a
nondegenerate alternating form on the first cohomology, which has finite dimension.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_cupForm`: the form on the first cohomology.
-/

open Goldman groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]

section Cycle

variable {π : Type} [Group π] {ρ : Representation k π V} {B : LinearMap.BilinForm k V}
  {c : π × π →₀ ℤ} {u v : π → V}
  (hB : ∀ (γ : π) (X Y : V), B (ρ γ X) (ρ γ Y) = B X Y)
  (hu : ∀ a b, u (a * b) = u a + ρ a (u b)) (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
  (hc : ∀ h : π → k, Finsupp.linearCombination ℤ
    (fun ab : π × π => h ab.1 + h ab.2 - h (ab.1 * ab.2)) c = 0)

include hB hu hv in
/-- The cup product of two cocycles is a two-cocycle with trivial coefficients. -/
theorem cup_isCocycle (a b d : π) :
    B (u b) (ρ b (v d)) + B (u a) (ρ a (v (b * d))) =
      B (u (a * b)) (ρ (a * b) (v d)) + B (u a) (ρ a (v b)) := by
  simp only [hu a b, hv b d, map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, hB]
  ring

include hB hv hc in
/-- On a cycle a coboundary pairs to zero with every cocycle. -/
theorem linearCombination_coboundary_left (X : V) :
    Finsupp.linearCombination ℤ (fun ab : π × π => B (ρ ab.1 X - X) (ρ ab.1 (v ab.2))) c = 0 := by
  rw [← hc fun γ => B X (v γ)]
  refine congrArg (fun f => Finsupp.linearCombination ℤ f c) (funext fun ab => ?_)
  simp only [hv ab.1 ab.2, map_add, map_sub, LinearMap.sub_apply, hB]
  ring

include hB hu hv hc in
/-- On a cycle the cup product of cocycles is skew. -/
theorem linearCombination_cup_swap (hs : ∀ X Y, B X Y = B Y X) :
    Finsupp.linearCombination ℤ (fun ab : π × π => B (u ab.1) (ρ ab.1 (v ab.2))) c =
      -Finsupp.linearCombination ℤ (fun ab : π × π => B (v ab.1) (ρ ab.1 (u ab.2))) c := by
  rw [eq_neg_iff_add_eq_zero, ← neg_eq_zero, ← hc fun γ => B (u γ) (v γ)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, ← smul_add, ← smul_neg]
  refine Finset.sum_congr rfl fun ab _ => congrArg _ ?_
  simp only [hu ab.1 ab.2, hv ab.1 ab.2, map_add, LinearMap.add_apply, hB]
  rw [hs (ρ ab.1 (u ab.2)) (v ab.1)]
  ring

end Cycle

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} {x : S}
  (ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V)

/-- A cocycle in additive form. -/
theorem cocycle_mul {π : Type} [Group π] {ρ : Representation k π V} (u : cocycles₁ (Rep.of ρ))
    (a b : π) : u (a * b) = u a + ρ a (u b) :=
  ((mem_cocycles₁_iff (A := Rep.of ρ) u).1 u.2 a b).trans (add_comm _ _)

/-- The class of a cocycle is zero exactly when it is a coboundary. -/
theorem H1π_eq_zero_iff_exists {π : Type} [Group π] {ρ : Representation k π V}
    (u : cocycles₁ (Rep.of ρ)) :
    H1π (Rep.of ρ) u = 0 ↔ ∃ X : V, ∀ γ, u γ = ρ γ X - X := by
  refine (H1π_eq_zero_iff u).trans ⟨?_, ?_⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, fun γ => (congrFun hX γ).symm⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, funext fun γ => (hX γ).symm⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A cocycle of a surface group is determined by its values on the generators, so the cocycles
form a space of finite dimension. -/
theorem finiteDimensional_cocycles₁ [FiniteDimensional k V]
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) :
    FiniteDimensional k (cocycles₁ (Rep.of ρ)) := by
  let T : cocycles₁ (Rep.of ρ) →ₗ[k] Fin g ⊕ Fin g → V :=
    (LinearMap.funLeft k V fun i => e.symm (PresentedGroup.of i)).comp
      (cocycles₁ (Rep.of ρ)).subtype
  refine Module.Finite.of_injective T fun u v huv => Subtype.ext <| funext fun γ => ?_
  have h := surfaceCocycle_ext (ρ := ρ.comp e.symm.toMonoidHom) (u := fun w => u (e.symm w))
    (v := fun w => v (e.symm w))
    (fun a b => by rw [map_mul, cocycle_mul]; rfl)
    (fun a b => by rw [map_mul, cocycle_mul]; rfl)
    fun i => ⟨congrFun huv (Sum.inl i), congrFun huv (Sum.inr i)⟩
  have h' := congrFun h (e γ)
  rw [e.symm_apply_apply] at h'
  exact h'

variable [CharZero k] [FiniteDimensional k V] {B : LinearMap.BilinForm k V}

/-- **The cup product on the first cohomology.**  For a closed oriented surface of positive genus
and a representation of its group with an invariant symmetric nondegenerate form, the cup product
on the fundamental class is a nondegenerate alternating form on the first cohomology, which has
finite dimension. -/
theorem exists_cupForm (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (hB : ∀ γ X Y, B (ρ γ X) (ρ γ Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X) (hn : B.Nondegenerate) :
    FiniteDimensional k (H1 (Rep.of ρ)) ∧
    ∃ Ω : LinearMap.BilinForm k (H1 (Rep.of ρ)), Ω.IsAlt ∧ Ω.Nondegenerate ∧
      ∀ c, IsFundamentalGroupCycle oS x c → ∀ u v : cocycles₁ (Rep.of ρ),
        Ω (H1π _ u) (H1π _ v) =
          Finsupp.linearCombination ℤ (fun ab => B (u ab.1) (ρ ab.1 (v ab.2))) c := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  have := finiteDimensional_cocycles₁ ρ e
  have hsurj : Function.Surjective (H1π (Rep.of ρ)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hfin : FiniteDimensional k (H1 (Rep.of ρ)) := Module.Finite.of_surjective _ hsurj
  refine ⟨hfin, ?_⟩
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS k hS hg e
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  have hcyc := fun h : (FundamentalGroup S x)ᵐᵒᵖ → k =>
    hc₀.linearCombination_coboundary oS hS h
  let P : cocycles₁ (Rep.of ρ) →ₗ[k] cocycles₁ (Rep.of ρ) →ₗ[k] k :=
    LinearMap.mk₂ k
      (fun u v => Finsupp.linearCombination ℤ (fun ab => B (u ab.1) (ρ ab.1 (v ab.2))) c₀)
      (fun u u' v => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ab _ => by
          rw [← smul_add, ← LinearMap.add_apply, ← map_add]; rfl)
      (fun t u v => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun ab _ => (congrArg (c₀ ab • ·)
          (LinearMap.congr_fun (map_smul B t (u ab.1)) _)).trans (smul_comm (c₀ ab) t _))
      (fun u v v' => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ab _ => by
          rw [← smul_add, ← map_add, ← map_add]; rfl)
      (fun t u v => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun ab _ => (congrArg (c₀ ab • ·)
          ((congrArg (B (u ab.1)) (map_smul (ρ ab.1) t (v ab.2))).trans
            (map_smul (B (u ab.1)) t _))).trans (smul_comm _ _ _))
  have hP : ∀ u v, P u v =
      Finsupp.linearCombination ℤ (fun ab => B (u ab.1) (ρ ab.1 (v ab.2))) c₀ := fun _ _ => rfl
  have hskew : ∀ u v, P u v = -P v u := fun u v =>
    linearCombination_cup_swap hB (cocycle_mul u) (cocycle_mul v) hcyc hs
  have hleft : ∀ u v, H1π (Rep.of ρ) u = 0 → P u v = 0 := fun u v hu => by
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_exists u).1 hu
    rw [hP]
    simp only [hX]
    exact linearCombination_coboundary_left hB (cocycle_mul v) hcyc X
  have hright : ∀ u v, H1π (Rep.of ρ) v = 0 → P u v = 0 := fun u v hv => by
    rw [hskew, hleft v u hv, neg_zero]
  obtain ⟨s, hs'⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hsurj)
  have hsec : ∀ a, H1π (Rep.of ρ) (s a) = a := fun a => LinearMap.congr_fun hs' a
  let Ω : LinearMap.BilinForm k (H1 (Rep.of ρ)) := P.compl₁₂ s s
  have hΩ : ∀ u v, Ω (H1π _ u) (H1π _ v) = P u v := fun u v => by
    have h1 : P (s (H1π (Rep.of ρ) u) - u) (s (H1π (Rep.of ρ) v)) = 0 :=
      hleft _ _ (by rw [map_sub, hsec, sub_self])
    have h2 : P u (s (H1π (Rep.of ρ) v) - v) = 0 :=
      hright _ _ (by rw [map_sub, hsec, sub_self])
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [map_sub, sub_eq_zero] at h2
    exact h1.trans h2
  have hΩs : ∀ a b, Ω a b = -Ω b a := fun a b => hskew _ _
  have hΩl : ∀ a, (∀ b, Ω a b = 0) → a = 0 := fun a ha => by
    obtain ⟨X, hX⟩ := exists_coboundary_of_forall_cup_eq_zero (ρ := ρ.comp e.symm.toMonoidHom)
      (B := B) (fun w X Y => hB _ X Y) hn hs (u := fun w => s a (e.symm w))
      (fun a b => by rw [map_mul, cocycle_mul]; rfl) fun v hv => by
        let v' : cocycles₁ (Rep.of ρ) := ⟨fun γ => v (e γ),
          (mem_cocycles₁_iff (A := Rep.of ρ) _).2 fun a b => by
            rw [map_mul, hv, add_comm]
            simp⟩
        have h0 := ha (H1π _ v')
        rw [← hsec a, hΩ, hP, hval c₀ hc₀ (fun a b => B (s _ a) (ρ a (v' b)))
          (cup_isCocycle hB (cocycle_mul _) (cocycle_mul v'))
          (by rw [cocycles₁_map_one, map_zero, LinearMap.zero_apply])] at h0
        have h1 := (mul_eq_zero.1 h0).resolve_left hr
        have hv' : ∀ w, v' (e.symm w) = v w := fun w => congrArg v (e.apply_symm_apply w)
        simp only [hv'] at h1
        exact h1
    rw [← hsec a, H1π_eq_zero_iff_exists]
    exact ⟨X, fun γ => by simpa using hX (e γ)⟩
  refine ⟨Ω, fun a => self_eq_neg.1 (hΩs a a), ⟨hΩl, fun b hb => hΩl b fun a => by
    rw [hΩs, hb, neg_zero]⟩, fun c hc u v => ?_⟩
  rw [hΩ, hP, hval c₀ hc₀ (fun a b => B (u a) (ρ a (v b))) (cup_isCocycle hB (cocycle_mul u)
      (cocycle_mul v)) (by rw [cocycles₁_map_one, map_zero, LinearMap.zero_apply]),
    hval c hc (fun a b => B (u a) (ρ a (v b))) (cup_isCocycle hB (cocycle_mul u)
      (cocycle_mul v)) (by rw [cocycles₁_map_one, map_zero, LinearMap.zero_apply])]

end Surface

end ComparisonTheorems.GoldmanBracket

end
