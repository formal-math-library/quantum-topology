/-
Tests for insertion brackets.
-/
import Canon.Export.FiniteType.FramedBraidClosure.Sanity
import Canon.Export.FiniteType.InsertionBracket
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# Tests for insertion brackets

Brackets in every degree from a braid with one component, the terms and signs in low degrees,
non-examples, and the augmentation.
-/

namespace Export.InsertionBracketSanity

open scoped Manifold ContDiff commutatorElement
open Metric (sphere)

open Braid Braid.BraidGroup IsInsertionBracket

/-- Surgery on a knot with framing `1` gives a homology sphere. -/
theorem exists_homologySphere_isSurgery
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.framing 0 = 1) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        Kirby.IsSurgery L M.carrier M.orientation := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨oM, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT
    (p := fun _ => 0) (q := fun _ => 1) (r := fun _ => -1) (s := fun _ => 0)
    fun _ => by norm_num
  obtain ⟨e, g, h1, h2, h3⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  have hM := (hs.isIntegralHomologySphere_iff
    ((Knot.Tube.hasFraming_iff_corePair T hT 0 1).2 ((hlk 0).trans hL))).2 (Or.inl (by norm_num))
  have := hs.1
  have := hM.2.2.1
  exact ⟨⟨_, oM⟩, hM, inferInstance, T, hlk, e, g, h1, h2, h3⟩

/-- The Borromean braid is pure. -/
theorem toPerm_borromeanBraid {n : ℕ} (hn : 3 ≤ n) : toPerm n (borromeanBraid hn) = 1 := by
  simp [borromeanBraid, commutatorElement_def, toPerm_σ_sq]

/-- The closure of `σ₀ σ₁` followed by any pure braid is a knot, so every family of conjugates
inserted after it has a bracket. -/
theorem exists_isSum (d : ℕ) (g : Fin d → BraidGroup 3) :
    ∃ x, IsSum (fun _ => 1) (σ (⟨0, by omega⟩ : Fin (3 - 1)) * σ ⟨1, by omega⟩)
      (fun i => g i * borromeanBraid le_rfl * (g i)⁻¹) x := by
  have key : ∀ γ : BraidGroup 3,
      toPerm 3 γ = toPerm 3 (σ (⟨0, by omega⟩ : Fin (3 - 1)) * σ ⟨1, by omega⟩) →
      ∃ (M : BordismB.ClosedOrientedManifold 3) (m : ℕ) (a : Fin 3 → Fin m) (L : _),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        (IsBraidClosureThrough γ a L.toLink ∧
           ∀ p, L.framing (a p) = 1) ∧
          Kirby.IsSurgery L M.carrier M.orientation := by
    intro γ hγ
    obtain ⟨m, a, L, h⟩ :=
      (FramedBraidClosureSanity.exists_framed_iff_constant γ fun _ => 1).2 fun _ _ _ => rfl
    have hc : ∀ p, a p = a 0 := fun p => (FramedBraidClosureSanity.apply_eq_iff h.1 p 0).2 (by
      rw [hγ, map_mul, toPerm_σ_eq_swap, toPerm_σ_eq_swap]; revert p; decide)
    have hm : m = 1 := by
      have hs := FramedBraidClosureSanity.surjective h.1
      refine le_antisymm (le_of_not_gt fun hm => ?_) (a 0).pos
      obtain ⟨p, hp⟩ := hs ⟨0, by omega⟩
      obtain ⟨q, hq⟩ := hs ⟨1, hm⟩
      rw [hc] at hp hq
      exact absurd (congrArg Fin.val (hp.symm.trans hq)) (by simp)
    subst hm
    have hf : L.framing 0 = 1 := by
      simpa [Subsingleton.elim (a 0) 0] using h.2 0
    obtain ⟨M, hM, hS⟩ := exists_homologySphere_isSurgery L hf
    exact ⟨M, 1, a, L, hM, h, hS⟩
  choose W m a L hW hL hS using fun S : Finset (Fin d) => key
    (σ (⟨0, by omega⟩ : Fin (3 - 1)) * σ ⟨1, by omega⟩ *
      (List.ofFn fun i => if i ∈ S then g i * borromeanBraid le_rfl * (g i)⁻¹ else 1).prod) (by
    rw [map_mul, map_list_prod]
    refine mul_eq_left.2 (List.prod_eq_one fun x hx => ?_)
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hx
    obtain ⟨i, rfl⟩ := hx
    split_ifs <;> simp [toPerm_borromeanBraid])
  exact ⟨_, W, hW, fun S => ⟨m S, a S, L S, hL S, hS S⟩, rfl⟩

/-- Brackets exist in every degree. -/
theorem exists_isInsertionBracket (d : ℕ) : ∃ x, IsInsertionBracket d x := by
  obtain ⟨x, hx⟩ := exists_isSum d fun _ => 1
  exact ⟨x, 3, le_rfl, _, _, _, hx⟩

/-- In degree zero a bracket is the class of the surgery on a framed closed braid. -/
theorem degree_zero {x : Manifold3.HomologySphereClass →₀ ℚ} (hx : IsInsertionBracket 0 x) :
    ∃ (n : ℕ) (φ : Fin n → ℤ) (β : BraidGroup n) (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (m : ℕ) (a : Fin n → Fin m)
      (L : _), (IsBraidClosureThrough β a L.toLink ∧
                  ∀ p, L.framing (a p) = φ p) ∧
        Kirby.IsSurgery L M.carrier M.orientation ∧
        x = Finsupp.single (Manifold3.HomologySphereClass.mk M hM) 1 := by
  obtain ⟨n, hn, φ, β, g, W, hW, h, rfl⟩ := hx
  obtain ⟨m, a, L, hL, hS⟩ := h ∅
  exact ⟨n, φ, β, W ∅, hW ∅, m, a, L, by simpa using hL, hS, by rw [Fintype.sum_subsingleton _ ∅]; simp⟩

/-- Zero is no bracket of degree zero. -/
theorem not_isInsertionBracket_zero : ¬ IsInsertionBracket 0 0 := by
  intro h
  obtain ⟨n, φ, β, M, hM, m, a, L, -, -, hx⟩ := degree_zero h
  exact absurd hx.symm (by simp [Finsupp.single_eq_zero])

/-- In degree one the bracket is the surgery on the closure minus the surgery after inserting
one conjugate of `σ₀ σ₀ σ₁ σ₁ σ₀⁻¹ σ₀⁻¹ σ₁⁻¹ σ₁⁻¹`. -/
theorem degree_one {x : Manifold3.HomologySphereClass →₀ ℚ} (hx : IsInsertionBracket 1 x) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (φ : Fin n → ℤ) (β g : BraidGroup n)
      (M N : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
      (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier),
      (∃ (m : ℕ) (a : Fin n → Fin m) (L : _),
        (IsBraidClosureThrough β a L.toLink ∧
           ∀ p, L.framing (a p) = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation) ∧
      (∃ (m : ℕ) (a : Fin n → Fin m) (L : _),
        (IsBraidClosureThrough (β * (g *
          (σ (⟨0, by omega⟩ : Fin (n - 1)) * σ ⟨0, by omega⟩ * σ ⟨1, by omega⟩ * σ ⟨1, by omega⟩ *
            (σ ⟨0, by omega⟩)⁻¹ * (σ ⟨0, by omega⟩)⁻¹ * (σ ⟨1, by omega⟩)⁻¹ *
            (σ ⟨1, by omega⟩)⁻¹) * g⁻¹)) a L.toLink ∧
        ∀ p, L.framing (a p) = φ p) ∧
          Kirby.IsSurgery L N.carrier N.orientation) ∧
      x = Finsupp.single (Manifold3.HomologySphereClass.mk M hM) 1 -
        Finsupp.single (Manifold3.HomologySphereClass.mk N hN) 1 := by
  obtain ⟨n, hn, φ, β, g, W, hW, h, rfl⟩ := hx
  refine ⟨n, hn, φ, β, g 0, W ∅, W {0}, hW _, hW _, ?_, ?_, ?_⟩
  · simpa using h ∅
  · simpa [borromeanBraid, commutatorElement_def, sq, mul_assoc] using h {0}
  · rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} from by decide,
      Finset.sum_pair (by decide)]
    simp [sub_eq_add_neg]

/-- Two insertions follow the braid in increasing order. -/
theorem degree_two_order {n : ℕ} {φ : Fin n → ℤ} {β b₀ b₁ : BraidGroup n}
    {x : Manifold3.HomologySphereClass →₀ ℚ} (hx : IsSum φ β ![b₀, b₁] x) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (m : ℕ) (a : Fin n → Fin m) (L : _),
      (IsBraidClosureThrough (β * (b₀ * b₁)) a L.toLink ∧
         ∀ p, L.framing (a p) = φ p) ∧
        Kirby.IsSurgery L M.carrier M.orientation := by
  obtain ⟨W, -, h, -⟩ := hx
  obtain ⟨m, a, L, hL, hS⟩ := h Finset.univ
  exact ⟨_, m, a, L, by simpa using hL, hS⟩

/-- In positive degree the coefficients of a bracket sum to zero, as on the filtration. -/
theorem augmentation_eq_zero {d : ℕ} (hd : 0 < d) {x : Manifold3.HomologySphereClass →₀ ℚ}
    (hx : IsInsertionBracket d x) :
    Manifold3.homologySphereAugmentation ℚ x = 0 := by
  obtain ⟨n, hn, φ, β, g, W, hW, -, rfl⟩ := hx
  simp only [map_sum, map_smul, Manifold3.homologySphereAugmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin ℚ hd

/-- In positive degree no homology sphere is by itself a bracket. -/
theorem not_isInsertionBracket_single {d : ℕ} (hd : 0 < d) (c : Manifold3.HomologySphereClass) :
    ¬ IsInsertionBracket d (Finsupp.single c 1) := fun h => by
  simpa [Manifold3.homologySphereAugmentation_single] using augmentation_eq_zero hd h

end Export.InsertionBracketSanity
