/-
Twists along the circles of a product inside a space.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Regluing
import Canon.Lemmas.Links3.Topology.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Twists along the circles of a product

Let a space consist of a closed part and of a product `S × S¹`, and let a map to the circle be the
projection on the product, up to homotopy.  Every map to the circle that has the same class on the
closed part is, up to homotopy, the given map after a homeomorphism that turns the circles of the
product.

## Main results

* `PreferredClosure.exists_log_prod_circle`: maps of a product with a circle to the circle.
* `PreferredClosure.exists_twist`: the homeomorphism.
-/

open Function Set Topology
open unitInterval

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

open FurtherProofs.InstantonKnot

/-- A map of `S × S¹` to the circle that is constant on one of the circles only depends on `S`, up
to homotopy.  Where it is constant on a circle nothing is changed. -/
theorem exists_log_prod_circle {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PreconnectedSpace S] (h : C(S × Circle, Circle)) {p₀ : S} (h0 : ∀ z, h (p₀, z) = h (p₀, 1)) :
    ∃ b : C(S × Circle, ℝ), (∀ p z, h (p, z) = h (p, 1) * Circle.exp (b (p, z))) ∧
      ∀ p, (∀ z, h (p, z) = h (p, 1)) → ∀ z, b (p, z) = 0 := by
  -- the logarithm along the circles
  let e (s : I) : Circle := Circle.exp (2 * Real.pi * s)
  have he : Continuous e := by fun_prop
  let G : C(I × S, Circle) := ⟨fun p => h (p.2, e p.1) / h (p.2, 1), by fun_prop⟩
  have hG0 (p : S) : G (0, p) = Circle.exp (ContinuousMap.const S (0 : ℝ) p) := by
    simp [G, e]
  let Γ := Circle.isCoveringMap_exp.liftHomotopy G (ContinuousMap.const S 0) hG0
  have hΓ (p : I × S) : Circle.exp (Γ p) = G p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ hG0) p
  have hΓ0 (p : S) : Γ (0, p) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero G _ hG0 p
  have hconst (p : S) (hp : ∀ z, h (p, z) = h (p, 1)) (s : I) : Γ (s, p) = 0 := by
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun s : I => Γ (s, p)) (G := fun _ => 0)
      (by fun_prop) (by fun_prop) fun s => by simp [hΓ, G, hp]
    rw [hm, ← hm 0, hΓ0]
  have hΓ1 (p : S) : Γ (1, p) = 0 := by
    have : Nonempty S := ⟨p⟩
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun p : S => Γ (1, p)) (G := fun _ => 0)
      (by fun_prop) (by fun_prop) fun p => by simp [hΓ, G, e]
    rw [hm, ← hm p₀, hconst p₀ h0]
  -- it closes up
  obtain ⟨f, hf⟩ := Published3.exists_circlePath_eq (γ := Γ.curry)
    (ContinuousMap.ext fun p => (hΓ0 p).trans (hΓ1 p).symm)
  have hfΓ (s : I) (p : S) : f (e s) p = Γ (s, p) :=
    DFunLike.congr_fun (DFunLike.congr_fun hf s) p
  refine ⟨⟨fun q => f q.2 q.1, by fun_prop⟩, fun p z => ?_, fun p hp z => ?_⟩
  · obtain ⟨s, -, rfl⟩ := Published3.exists_exp_eq z
    show _ = _ * Circle.exp (f (e s) p)
    rw [hfΓ, hΓ]
    exact (mul_div_cancel _ _).symm
  · obtain ⟨s, -, rfl⟩ := Published3.exists_exp_eq z
    exact (hfΓ s p).trans (hconst p hp s)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {C : Set Y}

/-- A map to the circle with a logarithm on a closed set is, up to homotopy, constant near it. -/
theorem exists_eq_one_near (g : C(Y, Circle)) (hC : IsClosed C) {l : Y → ℝ} (hl : ContinuousOn l C)
    (hg : ∀ y ∈ C, g y = Circle.exp (l y)) :
    ∃ (g' : C(Y, Circle)) (L : C(Y, ℝ)) (W : Set Y), IsOpen W ∧ C ⊆ W ∧ (∀ y ∈ W, g' y = 1) ∧
      ∀ y, g y = g' y * Circle.exp (L y) := by
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hC
    (⟨C.domRestrict l, continuousOn_iff_continuous_domRestrict.1 hl⟩ : C(C, ℝ))
  let g₁ : C(Y, Circle) := ⟨fun y => g y * Circle.exp (-L y), by fun_prop⟩
  have hg₁ (y) (hy : y ∈ C) : g₁ y = 1 := by
    have h1 : L y = l y := DFunLike.congr_fun hL (⟨y, hy⟩ : C)
    show g y * Circle.exp (-L y) = 1
    rw [hg y hy, h1, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have hA : Continuous fun y => Real.arcsin (g₁ y : ℂ).im := by fun_prop
  refine ⟨⟨fun y => g₁ y * Circle.exp (-Real.arcsin (g₁ y : ℂ).im), by fun_prop⟩,
    ⟨fun y => L y + Real.arcsin (g₁ y : ℂ).im, by fun_prop⟩, {y | 0 < (g₁ y : ℂ).re},
    isOpen_lt continuous_const (by fun_prop), fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
  · show 0 < (g₁ y : ℂ).re
    rw [hg₁ y hy]
    exact one_pos
  · have h1 := Complex.arg_of_re_nonneg (le_of_lt (show 0 < (g₁ y : ℂ).re from hy))
    rw [Circle.norm_coe, div_one] at h1
    show g₁ y * Circle.exp (-Real.arcsin (g₁ y : ℂ).im) = 1
    rw [← h1, Circle.exp_neg, Circle.exp_arg, mul_inv_cancel]
  · show g y = g y * Circle.exp (-L y) * Circle.exp (-_) * Circle.exp (L y + _)
    rw [mul_assoc, mul_assoc, ← Circle.exp_add, ← Circle.exp_add]
    simp

/-- **Twisting along the circles of a product.**  Let a space consist of a closed set `C` and of a
product `S × S¹`, which `C` contains or misses circle by circle, and let `ζ` be a map to the circle
that on the product is the projection up to homotopy.  A map `χ` to the circle that has the class of
`ζ` on `C` has the class of `ζ` after a homeomorphism that is the identity near `C`. -/
theorem exists_twist {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PreconnectedSpace S] {k : S × Circle → Y} (hk : Continuous k) (hki : Injective k)
    (hC : IsClosed C) (hCk : C ∪ range k = univ) (hkC : ∀ p z w, k (p, z) ∈ C → k (p, w) ∈ C)
    {p₀ : S} (h₀ : k (p₀, 1) ∈ C) {ζ χ : Y → ℂ} (hζ : Continuous ζ) (hζ1 : ∀ y, ‖ζ y‖ = 1)
    (hχ : Continuous χ) (hχ1 : ∀ y, ‖χ y‖ = 1)
    (hζk : SameClassOn univ (fun q : S × Circle => (q.2 : ℂ)) (ζ ∘ k)) (h : SameClassOn C ζ χ) :
    ∃ (ψ : Y ≃ₜ Y) (W : Set Y), IsOpen W ∧ C ⊆ W ∧ (∀ y ∈ W, ψ y = y) ∧
      SameClassOn univ χ (ζ ∘ ψ) := by
  obtain ⟨l, hl, hlχ⟩ := h
  obtain ⟨m, hm, hmζ⟩ := hζk
  rw [continuousOn_univ] at hm
  let ζ' : C(Y, Circle) := ⟨fun y => ⟨ζ y, mem_sphere_zero_iff_norm.2 (hζ1 y)⟩, hζ.subtype_mk _⟩
  let χ' : C(Y, Circle) := ⟨fun y => ⟨χ y, mem_sphere_zero_iff_norm.2 (hχ1 y)⟩, hχ.subtype_mk _⟩
  have hζ' (q) : ζ' (k q) = q.2 * Circle.exp (m q) :=
    Circle.ext ((hmζ q trivial).trans (by rw [Circle.coe_mul, Circle.coe_exp]))
  obtain ⟨g, L, W, hW, hCW, hgW, hgL⟩ := exists_eq_one_near (χ' / ζ') hC hl fun y hy =>
    div_eq_iff_eq_mul'.2 (Circle.ext ((hlχ y hy).trans (by
      rw [Circle.coe_mul, Circle.coe_exp]
      rfl)))
  have hχ' (y) : χ' y = ζ' y * (g y * Circle.exp (L y)) := div_eq_iff_eq_mul'.1 (hgL y)
  -- the turns of the circles
  let h : C(S × Circle, Circle) := g.comp ⟨k, hk⟩
  have hC1 (p z) (hp : k (p, z) ∈ C) (w) : h (p, w) = 1 := hgW _ (hCW (hkC p z w hp))
  obtain ⟨b, hb, hb0⟩ := exists_log_prod_circle h (p₀ := p₀) fun z => by
    rw [hC1 _ _ h₀, hC1 _ _ h₀]
  -- the homeomorphism
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  let s : C(C ⊕ S × Circle, Y) := ⟨Sum.elim Subtype.val k, continuous_subtype_val.sumElim hk⟩
  let t : C(C ⊕ S × Circle, Y) := ⟨Sum.elim Subtype.val fun q => k (q.1, h (q.1, 1) * q.2),
    continuous_subtype_val.sumElim (hk.comp (by fun_prop))⟩
  have hs : Surjective s := fun y => by
    rcases hCk.superset (mem_univ y) with hy | ⟨q, hq⟩
    exacts [⟨.inl ⟨y, hy⟩, rfl⟩, ⟨.inr q, hq⟩]
  have ht : Surjective t := fun y => by
    rcases hCk.superset (mem_univ y) with hy | ⟨⟨p, z⟩, hq⟩
    · exact ⟨.inl ⟨y, hy⟩, rfl⟩
    · refine ⟨.inr (p, (h (p, 1))⁻¹ * z), Eq.trans ?_ hq⟩
      show k (p, h (p, 1) * ((h (p, 1))⁻¹ * z)) = k (p, z)
      rw [mul_inv_cancel_left]
  have hst : ∀ x y, s x = s y ↔ t x = t y := by
    have key (a : C) (q : S × Circle) : (a : Y) = k q ↔ (a : Y) = k (q.1, h (q.1, 1) * q.2) := by
      constructor <;> intro ha
      · rw [hC1 q.1 q.2 (ha ▸ a.2), one_mul, ha]
      · rwa [hC1 q.1 _ (ha ▸ a.2), one_mul] at ha
    rintro (a | q) (a' | q')
    · exact Iff.rfl
    · exact key a q'
    · exact eq_comm.trans ((key a' q).trans eq_comm)
    · refine hki.eq_iff.trans ((Prod.ext_iff.trans ?_).trans (hki.eq_iff.trans Prod.ext_iff).symm)
      refine and_congr_right fun hq => ?_
      show _ ↔ h (q.1, 1) * q.2 = h (q'.1, 1) * q'.2
      rw [hq, mul_right_inj]
  obtain ⟨ψ, hψ⟩ := FurtherTheory.HandleSlide.exists_homeomorph_of_fibres s t hs ht hst
  have hψC (y) (hy : y ∈ C) : ψ y = y := hψ (.inl ⟨y, hy⟩)
  have hψk (p z) : ψ (k (p, z)) = k (p, h (p, 1) * z) := hψ (.inr (p, z))
  let K : Set S := Prod.fst '' (k ⁻¹' Wᶜ)
  have hK : IsCompact K := (hW.isClosed_compl.preimage hk).isCompact.image continuous_fst
  refine ⟨ψ, (k '' (K ×ˢ univ))ᶜ, ((hK.prod isCompact_univ).image hk).isClosed.isOpen_compl, ?_,
    fun y hy => ?_, ?_⟩
  · rintro y hy ⟨⟨p, z⟩, ⟨⟨⟨_, w⟩, hw, rfl⟩, -⟩, rfl⟩
    exact hw (hCW (hkC _ _ _ hy))
  · rcases hCk.superset (mem_univ y) with hy' | ⟨⟨p, z⟩, rfl⟩
    · exact hψC y hy'
    · have h1 : k (p, 1) ∈ W := by
        by_contra h2
        exact hy ⟨(p, z), ⟨⟨(p, 1), h2, rfl⟩, trivial⟩, rfl⟩
      rw [hψk, show h (p, 1) = 1 from hgW _ h1, one_mul]
  -- the logarithm of the quotient
  · let e : C(C ⊕ S × Circle, ℝ) := ⟨Sum.elim (fun y => -L y) fun q =>
      m (q.1, h (q.1, 1) * q.2) - m q - b q - L (k q), by fun_prop⟩
    have hq : IsQuotientMap s := s.continuous.isClosedMap.isQuotientMap s.continuous hs
    have he : FactorsThrough e s := by
      have key (a : C) (q : S × Circle) (ha : (a : Y) = k q) : e (.inl a) = e (.inr q) := by
        have h1 : h (q.1, 1) = 1 := hC1 q.1 q.2 (ha ▸ a.2) 1
        have h2 : b q = 0 := hb0 q.1 (fun z => by rw [hC1 q.1 q.2 (ha ▸ a.2), h1]) q.2
        show -L a = m (q.1, h (q.1, 1) * q.2) - m q - b q - L (k q)
        rw [h1, h2, one_mul, ha, sub_self, zero_sub, neg_zero, zero_sub]
      rintro (a | q) (a' | q') hxy
      · exact congrArg (fun y : C => -L y) (Subtype.ext hxy)
      · exact key a q' hxy
      · exact (key a' q hxy.symm).symm
      · exact congrArg (fun q => e (.inr q)) (hki hxy)
    have hex (x) : ζ' (ψ (s x)) = χ' (s x) * Circle.exp (e x) := by
      rcases x with y | ⟨p, z⟩
      · show ζ' (ψ y) = χ' y * Circle.exp (-L y)
        rw [hψC y y.2, hχ', hgW y (hCW y.2), one_mul, mul_assoc, ← Circle.exp_add, add_neg_cancel,
          Circle.exp_zero, mul_one]
      · have h1 (u v : Circle) (a b c d : ℝ) : u * v * Circle.exp a = v * Circle.exp b *
            (u * Circle.exp c * Circle.exp d) * Circle.exp (a - b - c - d) := by
          rw [show a = b + c + d + (a - b - c - d) by ring, Circle.exp_add, Circle.exp_add,
            Circle.exp_add, show b + c + d + (a - b - c - d) - b - c - d = a - b - c - d by ring]
          ac_rfl
        show ζ' (ψ (k (p, z))) = χ' (k (p, z)) * Circle.exp _
        rw [hψk, hχ', hζ', hζ', show g (k (p, z)) = _ from hb p z]
        exact h1 _ _ _ _ _ _
    refine ⟨hq.lift e he, (hq.lift e he).continuous.continuousOn, fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := hs y
    rw [show hq.lift e he (s x) = e x from DFunLike.congr_fun (hq.lift_comp e he) x,
      ← Circle.coe_exp]
    exact congrArg Subtype.val (hex x)

end ComplementaryLemmas.PreferredClosure
