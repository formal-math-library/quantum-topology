/-
The map to the circle that belongs to an orientation of a surface with a collar.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Parts

/-!
# Passages across an oriented surface

Let a compact orientable surface `S` in a compact oriented 3-manifold `N` have a collar.  Each
orientation of `S` belongs to a way of turning the collar over along some of the components, so that
`S` with this orientation is the cap product of a fundamental cycle of `N` with the turns of the map
to the circle that passes across `S` in the collar.  This holds relative to each part of the
boundary of `N` that is open in it and contains the boundary of the surface with its collar.

## Main results

* `Checks.HomologicalDual.exists_factorCochain_prod_zpow`: the turns of a product of maps.
* `Checks.HomologicalDual.Parts.homologousRel_frontCapChain`: the surface with signs.
* `Checks.HomologicalDual.exists_isPassage_homologousRel`: from an orientation to a passage.
* `Checks.HomologicalDual.exists_chain_homologousRel`: from a passage to an orientation.
-/

open AlgebraicTopology Set Topology TopManifold Manifold3 Checks.DualSurface Checks.SurfaceDuality
open SpinorCocycle SingularSimplex
open scoped Manifold ContDiff Real

noncomputable section

namespace Checks.HomologicalDual

/-- The turns of a product of powers of maps to the circle are the sum of the turns, up to the
coboundary of the number of turns between the sum of the arguments and the argument of the
product. -/
theorem exists_factorCochain_prod_zpow {X : Type} [TopologicalSpace X] {κ : Type*} [Fintype κ]
    (f : κ → C(X, Circle)) (e : κ → ℤ) :
    ∃ h : X → ℤ, (∀ x, ∑ j, e j * Complex.arg (f j x) =
        Complex.arg ((∏ j, f j ^ e j : C(X, Circle)) x) + h x * (2 * π)) ∧
      factorCochain (fun y => ((∏ j, f j ^ e j : C(X, Circle)) y : ℂ)) =
        ∑ j, e j • factorCochain (fun y => (f j y : ℂ)) +
          singularCoboundary ℤ X ℤ 0 fun σ => h (toMap σ (stdSimplex.vertex 0)) := by
  have hexp : ∀ (x : X) (F : κ → ℝ), (∀ j, Circle.exp (F j) = f j x) →
      Circle.exp (∑ j, e j * F j) = (∏ j, f j ^ e j : C(X, Circle)) x := fun x F hF => by
    rw [ContinuousMap.coe_prod, Finset.prod_apply]
    have h1 : Circle.exp (∑ j, e j * F j) = ∏ j, Circle.exp (e j * F j) :=
      map_sum Circle.expHom (fun j => (e j : ℝ) * F j) Finset.univ
    rw [h1]
    exact Finset.prod_congr rfl fun j _ => by
      rw [Circle.exp_intCast_mul, hF, ContinuousMap.zpow_apply]
  have hh : ∀ x, ∃ k : ℤ, ∑ j, e j * Complex.arg (f j x) =
      Complex.arg ((∏ j, f j ^ e j : C(X, Circle)) x) + k * (2 * π) := fun x => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hexp x (fun j => Complex.arg (f j x)) fun j =>
      Circle.exp_arg _).trans (Circle.exp_arg _).symm)
    exact ⟨k, hk⟩
  choose h hh using hh
  refine ⟨h, hh, funext fun σ => ?_⟩
  choose F hF hFe using fun j => exists_lift ((f j).comp (toMap σ))
  have hk : ∀ j, ∃ k : ℤ, F j (stdSimplex.vertex 1) - F j (stdSimplex.vertex 0) =
      Complex.arg (f j (toMap σ (stdSimplex.vertex 1))) -
        Complex.arg (f j (toMap σ (stdSimplex.vertex 0))) + k * (2 * π) := fun j => by
    obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1
      ((hFe j (stdSimplex.vertex 1)).trans (Circle.exp_arg _).symm)
    obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1
      ((hFe j (stdSimplex.vertex 0)).trans (Circle.exp_arg _).symm)
    refine ⟨a - b, ?_⟩
    rw [ha, hb, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    push_cast
    ring
  choose k hk using hk
  have h1 : ∀ j, factorCochain (fun y => (f j y : ℂ)) σ = k j := fun j =>
    factorCochain_eq (f j) (hF j) (hFe j) (hk j)
  have h2 : singularCoboundary ℤ X ℤ 0 (fun σ => h (toMap σ (stdSimplex.vertex 0))) σ =
      h (toMap σ (stdSimplex.vertex 1)) - h (toMap σ (stdSimplex.vertex 0)) := by
    have hv : ∀ i : Fin 2, toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (stdSimplex.vertex 0) =
        toMap σ (stdSimplex.vertex (i.succAbove 0)) := fun i => by
      rw [toMap_δ_eq, ContinuousMap.comp_apply,
        show stdFace i (stdSimplex.vertex 0) = stdSimplex.vertex (i.succAbove 0) from
          stdSimplex.map_vertex _ _]
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, hv, hv,
      show (0 : Fin 2).succAbove 0 = 1 by decide, show (1 : Fin 2).succAbove 0 = 0 by decide]
    simp [sub_eq_add_neg]
  refine (factorCochain_eq _ (F := fun t => ∑ j, e j * F j t)
    (continuous_finsetSum _ fun j _ => (hF j).const_mul _) (fun t => hexp _ _ fun j => hFe j t)
      (k := ∑ j, e j * k j + (h (toMap σ (stdSimplex.vertex 1)) -
        h (toMap σ (stdSimplex.vertex 0)))) ?_).trans ?_
  · have h3 : ∑ j, e j * F j (stdSimplex.vertex 1) - ∑ j, e j * F j (stdSimplex.vertex 0) =
        ∑ j, e j * Complex.arg (f j (toMap σ (stdSimplex.vertex 1))) -
          ∑ j, e j * Complex.arg (f j (toMap σ (stdSimplex.vertex 0))) +
            (∑ j, e j * k j : ℤ) * (2 * π) := by
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_sub, hk]
        ring
    rw [h3, hh, hh]
    push_cast
    ring
  · rw [Pi.add_apply, Finset.sum_apply, h2]
    simp [h1]

variable {N : Type} [TopologicalSpace N] {S V : Set N} {c : ↥S × ℝ → N} {μ : singularChain N 3}
  {z : singularChain S 2}

/-- The cap product is linear in the cochain. -/
private theorem capChain_sum {κ : Type*} (t : Finset κ) (p q n : ℕ) (α : κ → singularCochain N ℤ q)
    (e : κ → ℤ) (μ : singularChain N n) :
    capChain p q n (∑ j ∈ t, e j • α j) μ = ∑ j ∈ t, e j • capChain p q n (α j) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [capChain_zero_left]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, capChain_add_left, capChain_zsmul_left, ih]

/-- **The surface with signs.**  The cap product with the turns of the map that passes across the
parts of the surface with given signs is the surface with signs on its parts. -/
theorem Parts.homologousRel_frontCapChain (P : Parts V c μ z) (hc : IsTwoSidedCollar c)
    (hμV : singularChainBoundary N 3 μ ∈ singularChainsIn N V 2 ⊔ singularChainsIn N Sᶜ 2)
    (d : Fin P.n → ℤˣ) :
    HomologousRel V (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩
        (∑ j, ((d j * P.sign j : ℤˣ) : ℤ) • P.chain j))
      (frontCapChain 1 2 3
        (factorCochain fun y => ((∏ j, P.pass j ^ (d j : ℤ) : C(N, Circle)) y : ℂ)) μ) := by
  obtain ⟨c', hc', -, hF⟩ := P.exists_isPassage hc d
  set F : C(N, Circle) := ∏ j, P.pass j ^ (d j : ℤ) with hFdef
  obtain ⟨h, hh, hFh⟩ := exists_factorCochain_prod_zpow P.pass fun j => (d j : ℤ)
  -- off the surface the arguments add up
  have h0 : ∀ x ∉ S, h x = 0 := fun x hx => by
    have hlt : |∑ j, ((d j : ℤ) : ℝ) * Complex.arg (P.pass j x)| < π := by
      by_cases hi : ∃ i, x ∈ c '' (P.part i ×ˢ univ)
      · obtain ⟨i, ⟨s, r⟩, ⟨hs, -⟩, rfl⟩ := hi
        rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => absurd (Finset.mem_univ i) hi]
        · have h1 : |((d i : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (d i) with h | h <;> simp [h]
          rw [abs_mul, h1, one_mul]
          refine lt_of_le_of_ne (Complex.abs_arg_le_pi _) fun h => ?_
          have h2 : (P.pass i) (c (s, r)) ≠ Circle.exp π :=
            (P.isPassage i).apply_ne hc fun ⟨s', _, hs'⟩ => hx (hs' ▸ s'.2)
          rcases abs_eq Real.pi_pos.le |>.1 h with h | h
          · exact h2 (by rw [← h, Circle.exp_arg])
          · exact (Complex.neg_pi_lt_arg _).ne' h
        · rw [(P.isPassage j).eq_one, Circle.coe_one, Complex.arg_one, mul_zero]
          rintro ⟨p, hp, he⟩
          obtain rfl := hc.isOpenEmbedding.injective he
          exact (P.disjoint hj).le_bot ⟨hp.1, hs⟩
      · push Not at hi
        rw [Finset.sum_eq_zero fun j _ => by
          rw [(P.isPassage j).eq_one x (hi j), Circle.coe_one, Complex.arg_one, mul_zero], abs_zero]
        exact Real.pi_pos
    have h1 : Circle.exp (∑ j, ((d j : ℤ) : ℝ) * Complex.arg (P.pass j x)) = F x := by
      rw [hh, Circle.exp_add, mul_comm ((h x : ℤ) : ℝ), Circle.exp_two_pi_mul_int, mul_one,
        Circle.exp_arg]
    have h2 := hh x
    rw [← hFdef, ← h1, Circle.arg_exp (abs_lt.1 hlt).1 (abs_lt.1 hlt).2.le] at h2
    have h3 : (h x : ℝ) * (2 * π) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h3).resolve_right (by positivity)
  have h1 := homologousRel_capChain_frontCapChain_of_sup (n := 2) (B := Sᶜ)
    (singularCoboundary_factorCochain F) (fun σ hσ => factorCochain_eq_zero F fun t =>
      hF.apply_ne hc' (by rw [image_univ, Subtype.range_coe]; exact hσ t)) hμV
  rw [neg_one_sq, one_smul] at h1
  refine HomologousRel.trans ?_ h1
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hμV
  set g : singularCochain N ℤ 0 := fun σ => h (toMap σ (stdSimplex.vertex 0))
  have hg : capChain 2 0 2 g b = 0 := capChain_eq_zero_of_mem_singularChainsIn 2 0 2 (S := Sᶜ) g
    (funext fun τ => h0 _ (toMap τ (stdSimplex.vertex 0)).2) hb
  have h2 : HomologousRel V (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩
      (∑ j, ((d j * P.sign j : ℤˣ) : ℤ) • P.chain j))
      (∑ j, (d j : ℤ) • capChain 2 1 3 (factorCochain fun y => (P.pass j y : ℂ)) μ) := by
    rw [map_sum]
    refine homologousRel_sum fun j => ?_
    rw [map_zsmul, Units.val_mul, mul_smul]
    exact (P.homologousRel j).zsmul (d j : ℤ)
  have h3 : capChain 2 1 3 (factorCochain fun y => (F y : ℂ)) μ =
      ∑ j, (d j : ℤ) • capChain 2 1 3 (factorCochain fun y => (P.pass j y : ℂ)) μ +
        capChain 2 1 3 (singularCoboundary ℤ N ℤ 0 g) μ :=
    (congrArg (fun α => capChain 2 1 3 α μ) hFh).trans (by rw [capChain_add_left, capChain_sum])
  refine h2.trans ⟨-capChain 3 0 3 g μ, capChain 2 0 2 g a, capChain_mem g ha, ?_⟩
  have h4 := singularChainBoundary_capChain 2 0 3 rfl g μ
  rw [show singularChainBoundary N 3 μ = a + b from hab.symm, map_add, hg, add_zero] at h4
  rw [map_neg]
  refine (congrArg Neg.neg h4).trans ?_
  refine Eq.trans ?_ (congrArg (· - _ - capChain 2 0 2 g a) h3).symm
  norm_num
  abel

variable [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
  [CompactSpace N] {o : Manifold.Orientation (𝓡∂ 3) N} {k : ℕ}

/-- **From an orientation to a passage.**  For a chain `z` that represents an orientation of the
surface, the collar can be turned over along some components so that `z` is the cap product with the
turns of the map that passes across the surface in the collar. -/
theorem exists_isPassage_homologousRel (hk : Surface.HasChiMinus S k) (hc : IsTwoSidedCollar c)
    (hμ : Manifold.IsFundamentalCycle o μ) (hV : V ⊆ (𝓡∂ 3).boundary N)
    (hVc : IsClosed ((𝓡∂ 3).boundary N \ V)) (hcV : ∀ p, c p ∈ (𝓡∂ 3).boundary N → c p ∈ V)
    (hμV : singularChainBoundary N 3 μ ∈ singularChainsIn N V 2 ⊔ singularChainsIn N Sᶜ 2)
    (hz : singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 ↥S) 1)
    (hgen : ∀ s ∈ (boundary 2 ↥S)ᶜ, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) :
    ∃ (c' : ↥S × ℝ → N) (F : C(N, Circle)), IsTwoSidedCollar c' ∧ range c' ⊆ range c ∧
      IsPassage c' univ F ∧
      HomologousRel V (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z)
        (frontCapChain 1 2 3 (factorCochain fun y => (F y : ℂ)) μ) := by
  obtain ⟨P⟩ := nonempty_parts hk hc hμ hV hVc hcV hμV hz hgen
  obtain ⟨c', hc', hr, hF⟩ := P.exists_isPassage hc P.sign
  have h1 := P.homologousRel_frontCapChain hc hμV P.sign
  simp only [Int.units_mul_self, Units.val_one, one_zsmul, P.sum_chain] at h1
  exact ⟨c', _, hc', hr, hF, h1⟩

/-- **From a passage to an orientation.**  The cap product with the turns of the map that passes
across the surface in its collar is a chain of the surface that represents an orientation. -/
theorem exists_chain_homologousRel (hk : Surface.HasChiMinus S k) (hc : IsTwoSidedCollar c)
    (hμ : Manifold.IsFundamentalCycle o μ) (hV : V ⊆ (𝓡∂ 3).boundary N)
    (hVc : IsClosed ((𝓡∂ 3).boundary N \ V)) (hcV : ∀ p, c p ∈ (𝓡∂ 3).boundary N → c p ∈ V)
    (hμV : singularChainBoundary N 3 μ ∈ singularChainsIn N V 2 ⊔ singularChainsIn N Sᶜ 2)
    {F : C(N, Circle)} (hF : IsPassage c univ F) :
    ∃ z : singularChain S 2, singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 ↥S) 1 ∧
      (∀ s ∈ (boundary 2 ↥S)ᶜ, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) ∧
      HomologousRel V (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z)
        (frontCapChain 1 2 3 (factorCochain fun y => (F y : ℂ)) μ) := by
  obtain ⟨z, hz, hgen⟩ := exists_chain_span_relChainClass hk
  obtain ⟨P⟩ := nonempty_parts hk hc hμ hV hVc hcV hμV hz hgen
  have h1 := P.homologousRel_frontCapChain hc hμV 1
  simp only [Pi.one_apply, one_mul, Units.val_one, zpow_one] at h1
  have h2 : ∏ j, P.pass j = F := ContinuousMap.ext fun x => by
    have h3 := IsPassage.prod P.isPassage hc P.disjoint P.cover
    by_cases hx : x ∈ c '' (univ ×ˢ univ)
    · obtain ⟨⟨s, r⟩, hs, rfl⟩ := hx
      rw [h3.apply s hs.1, hF.apply s hs.1]
    · rw [h3.eq_one x hx, hF.eq_one x hx]
  rw [h2] at h1
  refine ⟨_, ?_, fun s hs => P.span_relChainClass P.sign hs (hgen s hs), h1⟩
  rw [map_sum]
  exact sum_mem fun j _ => by
    rw [map_zsmul]
    exact zsmul_mem (P.boundary_mem j) _

end Checks.HomologicalDual
