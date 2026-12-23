/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Product
import Canon.Lemmas.Analysis.EllTwoSequences
import Canon.Lemmas.KTheory.FHT.ProductAlgebra
import Canon.Lemmas.KTheory.FlatTwisting
import Canon.Lemmas.KTheory.ProjectiveSections
import Canon.Lemmas.FurtherNotions.TwistedPairing.TensorPairing

/-!
# Tests for `Canon.KTheory.TwistingPower.Exterior`

Sections `a` and `b` of two twistings have a section `a ⊗ b` of the exterior product.  At a fixed
point a twisting is given by a two-cocycle of the group, and the cocycle of an exterior product is
the product of those of the factors.  So the twisting by the Pauli matrices, which has order two,
gives a representation with itself, though it is not one, and none with an untwisted bundle.  A
twisting is only locally a product: over the circle of four points one has no global frame.
-/

noncomputable section

open Matrix UniformSpace
open scoped TensorProduct

namespace KTheory.ExteriorSanity

open CompactOperatorBundle Twisting

/-! ### Twistings -/

/-- The four-group. -/
abbrev V : Type :=
  ℤˣ × ℤˣ

/-- A point with the trivial action of the four-group. -/
abbrev Point : Type :=
  WithTrivialAction V Unit

/-- The untwisted bundle with the Hilbert space `H`. -/
def untwisted (G X H : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] : Twisting G X :=
  ⟨H, _, trivialTwisting G X H⟩

/-- The twisting of a point by the Pauli matrices. -/
def pauli : Twisting V Point :=
  ⟨_, _, pauliTwisting Point⟩

/-- There are twistings with fibres of infinite dimension. -/
theorem exists_not_finiteDimensional : ∃ t : Twisting V Point, ¬ FiniteDimensional ℂ t.Fibre :=
  have : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := ⟨EllTwo.unitVec 0, 0, fun h =>
    one_ne_zero ((EllTwo.norm_unitVec 0).symm.trans (norm_eq_zero.2 h))⟩
  ⟨untwisted V Point (lp (fun _ : ℕ => ℂ) 2), EllTwo.not_finiteDimensional⟩

/-- There are twistings with fibres of every finite dimension, bundles of matrix algebras. -/
theorem exists_finrank_eq (n : ℕ) : ∃ t : Twisting V Point, Module.finrank ℂ t.Fibre = n + 1 :=
  ⟨untwisted V Point (EuclideanSpace ℂ (Fin (n + 1))), finrank_euclideanSpace_fin⟩

/-- A group that acts freely has twistings. -/
theorem nonempty_twisting : Nonempty (Twisting V V) :=
  ⟨untwisted V V ℂ⟩

/-! ### Sections -/

section sections

variable {G X₁ X₂ X : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (t₁ : Twisting G X₁) (t₂ : Twisting G X₂) (f : EquivariantMap G (X₁ × X₂) X)
  (hf : IsHomeomorph f.1)

/-- The frame of the exterior product given by a frame of each factor. -/
def frameProduct (p : t₁.Frames) (q : t₂.Frames) : (t₁.exterior t₂ f hf).Frames :=
  Quotient.mk (exteriorSetoid t₁ t₂) ((p, q), Frame.one)

/-- Sections `a` and `b` of the factors have a tensor product `a ⊗ b`. -/
theorem exists_section (a : t₁.bundle.sectionAlgebra) (b : t₂.bundle.sectionAlgebra) :
    ∃ s : (t₁.exterior t₂ f hf).bundle.sectionAlgebra, ∀ p q v w,
      s.1 (frameProduct t₁ t₂ f hf p q) (tensorVectors t₁.Fibre t₂.Fibre v w) =
        tensorVectors t₁.Fibre t₂.Fibre (a.1 p v) (b.1 q w) := by
  obtain ⟨s, hs⟩ := (exteriorPairing t₁ t₂ f hf).exists_section_left_mul_right hf a b
  refine ⟨s, fun p q v w => ?_⟩
  refine (congrArg (fun T => T (tensorVectors t₁.Fibre t₂.Fibre v w)) (hs p q)).trans ?_
  change tensorOperator (a.1 p) 1 (tensorOperator 1 (b.1 q) _) = _
  rw [tensorOperator_apply, tensorOperator_apply]
  rfl

end sections

/-! ### Cocycles -/

section cocycle

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- A twisting **has the cocycle** `c` if the group moves a frame by unitary operators `s g` with
`s (g h) = c(g, h) s(g) s(h)`. -/
def HasCocycle (t : Twisting G X) (c : G → G → ℂ) : Prop :=
  ∃ (p : t.Frames) (s : G → unitary (t.Fibre →L[ℂ] t.Fibre)), (∀ g, g • p = t.bundle.act p (s g)) ∧
    ∀ g h, (s (g * h)).1 = c g h • ((s g).1 * (s h).1)

/-- A twisting **is a product** if it has a continuous global frame. -/
def IsProduct (t : Twisting G X) : Prop :=
  ∃ σ : X → t.Frames, Continuous σ ∧ ∀ x, t.bundle.proj (σ x) = x

/-- A unitary operator is not zero. -/
theorem coe_unitary_ne_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (u : unitary (H →L[ℂ] H)) : u.1 ≠ 0 := fun h => by
  have h1 := Unitary.star_mul_self_of_mem u.2
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- Over a point two cocycles `c` and `d` of a twisting for a commutative group have the same
commutators `c(g, h) / c(h, g)`. -/
theorem HasCocycle.mul_eq {A : Type} [CommGroup A] [TopologicalSpace A] [MulAction A X]
    [ContinuousSMul A X] [Subsingleton X] {t : Twisting A X} {c d : A → A → ℂ} (hc : HasCocycle t c)
    (hd : HasCocycle t d) (g h : A) : c g h * d h g = c h g * d g h := by
  obtain ⟨p, s, hp, hs⟩ := hc
  obtain ⟨q, r, hq, hr⟩ := hd
  obtain ⟨w, rfl⟩ := t.bundle.exists_act_eq p q (Subsingleton.elim _ _)
  have key : ∀ g, ∃ z : ℂ, (s g).1 * w.1 = z • (w.1 * (r g).1) := fun g => by
    have hg := hq g
    rw [t.bundle.smul_act, hp, t.bundle.act_mul, t.bundle.act_mul] at hg
    exact (t.bundle.act_eq_act_iff _ _ _).1 hg
  obtain ⟨y, hy⟩ := key g
  obtain ⟨z, hz⟩ := key h
  have e₁ : c g h • ((s g).1 * (s h).1 * w.1) = c h g • ((s h).1 * (s g).1 * w.1) := by
    have e := (hs g h).symm.trans ((congrArg (fun a => (s a).1) (mul_comm g h)).trans (hs h g))
    rw [← smul_mul_assoc, e, smul_mul_assoc]
  have e₂ : d g h • ((s g).1 * (s h).1 * w.1) = d h g • ((s h).1 * (s g).1 * w.1) := by
    have e := (hr g h).symm.trans ((congrArg (fun a => (r a).1) (mul_comm g h)).trans (hr h g))
    have m₁ : (s g).1 * (s h).1 * w.1 = (y * z) • (w.1 * ((r g).1 * (r h).1)) := by
      rw [mul_assoc, hz, mul_smul_comm, ← mul_assoc, hy, smul_mul_assoc, smul_smul, mul_assoc,
        mul_comm z]
    have m₂ : (s h).1 * (s g).1 * w.1 = (y * z) • (w.1 * ((r h).1 * (r g).1)) := by
      rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, hz, smul_mul_assoc, smul_smul, mul_assoc]
    rw [m₁, m₂, smul_comm, ← mul_smul_comm, e, mul_smul_comm, smul_comm]
  refine smul_left_injective ℂ (coe_unitary_ne_zero (s h * s g * w)) ?_
  change (c g h * d h g) • ((s h).1 * (s g).1 * w.1) = (c h g * d g h) • ((s h).1 * (s g).1 * w.1)
  rw [mul_smul, ← e₂, smul_comm, e₁, smul_smul, mul_comm]

/-- An untwisted bundle over a space with a fixed point has the cocycle one. -/
theorem hasCocycle_untwisted (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {x : X} (hx : ∀ g : G, g • x = x) :
    HasCocycle (untwisted G X H) fun _ _ => 1 :=
  ⟨(x, Frame.one), fun _ => 1, fun g => (smul_trivialTwisting g _).trans
    (Prod.ext (hx g) (Frame.act_one _).symm), fun _ _ => by simp⟩

/-- **The classes of twistings add**: the exterior product has the product of the cocycles. -/
theorem HasCocycle.exterior {X₁ X₂ : Type} [TopologicalSpace X₁] [MulAction G X₁]
    [ContinuousSMul G X₁] [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
    {t₁ : Twisting G X₁} {t₂ : Twisting G X₂} {c d : G → G → ℂ} (h₁ : HasCocycle t₁ c)
    (h₂ : HasCocycle t₂ d) (f : EquivariantMap G (X₁ × X₂) X) (hf : IsHomeomorph f.1) :
    HasCocycle (t₁.exterior t₂ f hf) fun g h => c g h * d g h := by
  obtain ⟨p, s, hp, hs⟩ := h₁
  obtain ⟨q, r, hq, hr⟩ := h₂
  refine ⟨frameProduct t₁ t₂ f hf p q, fun g => tensorUnitary (s g, r g), fun g => ?_, fun g h =>
    ext_tensorVectors fun v w => ?_⟩
  · refine Eq.trans ?_ (mk_act t₁ t₂ f hf p q (s g) (r g))
    rw [← hp, ← hq]
    rfl
  · change tensorOperator (s (g * h)).1 (r (g * h)).1 _ = (c g h * d g h) •
      tensorOperator (s g).1 (r g).1 (tensorOperator (s h).1 (r h).1 _)
    simp only [tensorOperator_apply, hs, hr, map_smul, LinearMap.smul_apply, smul_smul, mul_comm,
      _root_.smul_apply]
    rfl

end cocycle

/-! ### The Pauli matrices -/

/-- A pair of points is a point. -/
def pointMap : EquivariantMap V (Point × Point) Point :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem isHomeomorph_pointMap : IsHomeomorph pointMap.1 :=
  (Homeomorph.uniqueProd Point Point).isHomeomorph

/-- The Pauli matrices `Z` and `X` anticommute. -/
theorem pauliUnitary_anticommute : (pauliUnitary (-1, 1)).1 * (pauliUnitary (1, -1)).1 =
    -((pauliUnitary (1, -1)).1 * (pauliUnitary (-1, 1)).1) := by
  rw [coe_pauliUnitary, coe_pauliUnitary, ← map_mul, ← map_mul, ← map_neg]
  congr 1
  simp only [signPower_one, signPower_neg_one, Matrix.one_mul, Matrix.mul_one, pauliZ_mul_pauliX,
    neg_neg]

/-- **A twisting need not be a product globally**: the bundle over the circle of four points that is
glued by the conjugation with a Pauli matrix is none. -/
theorem exists_not_isProduct : ∃ t : Twisting Unit FourPointCircle, ¬ IsProduct t := by
  refine ⟨⟨_, _, flatTwisting (pauliUnitary (-1, 1))⟩,
    not_exists_continuous_section_flatTwisting _ fun ⟨z, hz⟩ => ?_⟩
  have h := pauliUnitary_anticommute
  rw [hz, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h
  refine coe_unitary_ne_zero (pauliUnitary (-1, 1)) ?_
  rw [hz, self_eq_neg.1 (smul_left_injective ℂ (coe_unitary_ne_zero (pauliUnitary (1, -1)))
    (h.trans (neg_smul z _).symm)), zero_smul]

/-- The twisting of the Pauli matrices has a cocycle of signs, whose commutator is not trivial. -/
theorem exists_hasCocycle_pauli : ∃ c : V → V → ℂ, HasCocycle pauli c ∧
    (∀ g h, c g h * c g h = 1) ∧ c (-1, 1) (1, -1) = -c (1, -1) (-1, 1) := by
  choose c hc hgh using FurtherNotions.TwistedPairing.exists_pauliUnitary_mul
  refine ⟨c, ⟨(default, Frame.one), pauliUnitary, fun g => Prod.ext rfl (Frame.one_conj _), hgh⟩,
    hc, smul_left_injective ℂ
      (coe_unitary_ne_zero (pauliUnitary (-1, 1) * pauliUnitary (1, -1))) ?_⟩
  have e := hgh (1, -1) (-1, 1)
  rw [mul_comm, hgh] at e
  refine e.trans ?_
  change _ = -c (1, -1) (-1, 1) • ((pauliUnitary (-1, 1)).1 * (pauliUnitary (1, -1)).1)
  rw [pauliUnitary_anticommute, neg_smul_neg]

/-- **The sum of the twisting of the Pauli matrices with itself is that of a representation.** -/
theorem hasCocycle_pauli_pauli :
    HasCocycle (pauli.exterior pauli pointMap isHomeomorph_pointMap) fun _ _ => 1 := by
  obtain ⟨c, hc, hs, -⟩ := exists_hasCocycle_pauli
  simpa only [hs] using hc.exterior hc pointMap isHomeomorph_pointMap

/-- The twisting itself is not, nor are its sums with an untwisted bundle. -/
theorem not_hasCocycle_pauli (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] : ¬ HasCocycle pauli (fun _ _ => 1) ∧
      ¬ HasCocycle (pauli.exterior (untwisted V Point H) pointMap isHomeomorph_pointMap)
        (fun _ _ => 1) ∧
      ¬ HasCocycle ((untwisted V Point H).exterior pauli pointMap isHomeomorph_pointMap)
        fun _ _ => 1 := by
  obtain ⟨c, hc, hs, hn⟩ := exists_hasCocycle_pauli
  have key : c (-1, 1) (1, -1) ≠ c (1, -1) (-1, 1) := fun h => by
    rw [hn, neg_eq_self] at h
    exact zero_ne_one (α := ℂ) (by simpa [h] using hs (1, -1) (-1, 1))
  have h₀ := hasCocycle_untwisted H (G := V) (X := Point) (x := default) fun _ => rfl
  refine ⟨fun h => key ?_, fun h => key ?_, fun h => key ?_⟩
  · simpa using hc.mul_eq h (-1, 1) (1, -1)
  · simpa using (hc.exterior h₀ _ _).mul_eq h (-1, 1) (1, -1)
  · simpa using (h₀.exterior hc _ _).mul_eq h (-1, 1) (1, -1)

end KTheory.ExteriorSanity

end
