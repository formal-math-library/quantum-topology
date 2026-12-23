import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.InstantonFloer.CylinderHalves

/-!
# Stacked submanifolds of the cylinder

Two smooth submanifolds of the cylinder `[0, 1] × Y` are stacked by squeezing the first one into the
lower half and the second one into the upper half.  If both are products with one subset of `Y` near
the slice where they meet, the result is a smooth submanifold again.

## Main results

* `AdditionalLemmas.isSmoothSubmanifold_of_partialHomeomorph`: being a smooth submanifold is local and
  may be tested after local diffeomorphisms.
* `AdditionalLemmas.isSmoothSubmanifold_stack`: stacked submanifolds are submanifolds.
-/

open Set Topology Manifold Manifold.ProdOverHalfSpace InstantonFloer InstantonFloer.OrientedCylinder
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

/-- A closed subset is a smooth submanifold if near each of its points a local diffeomorphism
carries it to a smooth submanifold. -/
theorem isSmoothSubmanifold_of_partialHomeomorph {n k : ℕ} {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {L : Set X} (hL : IsClosed L)
    (h : ∀ x ∈ L, ∃ (L' : Set X) (σ : OpenPartialHomeomorph X X), IsSmoothSubmanifold I L' k ∧
      ContMDiffOn I I ∞ σ σ.source ∧ ContMDiffOn I I ∞ σ.symm σ.target ∧ x ∈ σ.source ∧
      ∀ y ∈ σ.source, y ∈ L ↔ σ y ∈ L') : IsSmoothSubmanifold I L k := by
  refine ⟨hL, fun x hx => ?_⟩
  obtain ⟨L', σ, hL', hσ, hσ', hxσ, hy⟩ := h x hx
  obtain ⟨φ, hφ, hxφ, hφL⟩ := hL'.2 (σ x) ((hy x hxσ).1 hx)
  refine ⟨σ.trans φ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp (hσ.mono fun y hy => hy.1) fun y hy => hy.2
  · exact hσ'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun y hy => hy.1)
      fun y hy => hy.2
  · exact ⟨hxσ, hxφ⟩
  · exact fun y hyσ => (hy y hyσ.1).trans (hφL (σ y) hyσ.2)

/-- An affine map of the segment is smooth where it stays in the segment. -/
theorem contMDiffOn_segMap (a c : ℝ) :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (segMap a c) {t | a + c * t ∈ Icc (0 : ℝ) 1} := by
  have h : ContDiff ℝ ∞ fun r : ℝ => a + c * r := by fun_prop
  exact contMDiffOn_projIcc.comp (h.comp_contMDiff contMDiff_subtypeVal_Icc).contMDiffOn
    fun t ht => ht

/-- The value of an affine map of the segment at a point that it keeps in the segment. -/
theorem coe_segMap_of_mem {a c : ℝ} {t : Icc (0 : ℝ) 1} (h : a + c * t ∈ Icc (0 : ℝ) 1) :
    (segMap a c t : ℝ) = a + c * t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

/-- An increasing affine map between two relatively open intervals of the segment. -/
def stretch (a c l r : ℝ) (hc : 0 < c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, l < t → t < r → a + c * t ∈ Icc (0 : ℝ) 1)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, a + c * l < s → s < a + c * r →
      -(c⁻¹ * a) + c⁻¹ * s ∈ Icc (0 : ℝ) 1) :
    OpenPartialHomeomorph (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) where
  toFun := segMap a c
  invFun := segMap (-(c⁻¹ * a)) c⁻¹
  source := {t | l < t ∧ (t : ℝ) < r}
  target := {s | a + c * l < s ∧ (s : ℝ) < a + c * r}
  map_source' t ht := by
    rw [mem_ofPred_eq, coe_segMap_of_mem (h t t.2 ht.1 ht.2)]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  map_target' s hs := by
    rw [mem_ofPred_eq, coe_segMap_of_mem (h' s s.2 hs.1 hs.2), ← mul_neg, ← mul_add,
      lt_inv_mul_iff₀ hc, inv_mul_lt_iff₀ hc]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  left_inv' t ht := by
    have h1 := coe_segMap_of_mem (h t t.2 ht.1 ht.2)
    have h2 : -(c⁻¹ * a) + c⁻¹ * (segMap a c t : ℝ) = t := by
      rw [h1]
      field_simp
      ring
    exact Subtype.ext ((coe_segMap_of_mem (h2 ▸ t.2)).trans h2)
  right_inv' s hs := by
    have h1 := coe_segMap_of_mem (h' s s.2 hs.1 hs.2)
    have h2 : a + c * (segMap (-(c⁻¹ * a)) c⁻¹ s : ℝ) = s := by
      rw [h1]
      field_simp
      ring
    exact Subtype.ext ((coe_segMap_of_mem (h2 ▸ s.2)).trans h2)
  open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  open_target := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  continuousOn_toFun := ((contMDiffOn_segMap a c).mono fun t ht => h t t.2 ht.1 ht.2).continuousOn
  continuousOn_invFun :=
    ((contMDiffOn_segMap _ c⁻¹).mono fun s hs => h' s s.2 hs.1 hs.2).continuousOn

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y]

/-- A partial homeomorphism of the segment, times the identity, as one of the cylinder. -/
def cylinderStretch (σ : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    OpenPartialHomeomorph (Space m Y) (Space m Y) :=
  let D := (ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞).toHomeomorph
  D.symm.toOpenPartialHomeomorph.trans
    ((σ.prod (OpenPartialHomeomorph.refl Y)).trans D.toOpenPartialHomeomorph)

/-- An affine map between two intervals of the segment, times the identity, is a local
diffeomorphism of the cylinder that may be used to test whether a subset is a submanifold. -/
theorem exists_partialHomeomorph_of_stretch {k : ℕ} {a c l r : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, l < t → t < r → a + c * t ∈ Icc (0 : ℝ) 1)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, a + c * l < s → s < a + c * r →
      -(c⁻¹ * a) + c⁻¹ * s ∈ Icc (0 : ℝ) 1) {S S' : Set (Icc (0 : ℝ) 1 × Y)}
    (hS' : IsSmoothSubmanifold (𝓡∂ (m + 1)) (toProd ⁻¹' S' : Set (Space m Y)) k)
    (hS : ∀ p : Icc (0 : ℝ) 1 × Y, l < p.1 → p.1 < r → (p ∈ S ↔ (segMap a c p.1, p.2) ∈ S'))
    {x : Space m Y} (hl : l < (toProd x).1) (hr : (toProd x).1 < r) :
    ∃ (L' : Set (Space m Y)) (σ : OpenPartialHomeomorph (Space m Y) (Space m Y)),
      IsSmoothSubmanifold (𝓡∂ (m + 1)) L' k ∧
      ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ σ.source ∧
      ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ.symm σ.target ∧ x ∈ σ.source ∧
      ∀ y ∈ σ.source, y ∈ (toProd ⁻¹' S : Set (Space m Y)) ↔ σ y ∈ L' := by
  let D := ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞
  let σ := stretch a c l r hc h h'
  have h1 : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ σ σ.source :=
    (contMDiffOn_segMap a c).mono fun t ht => h t t.2 ht.1 ht.2
  have h2 : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ σ.symm σ.target :=
    (contMDiffOn_segMap _ c⁻¹).mono fun s hs => h' s s.2 hs.1 hs.2
  refine ⟨toProd ⁻¹' S', cylinderStretch σ, hS', ?_, ?_, ?_, ?_⟩
  · exact D.contMDiff.comp_contMDiffOn ((h1.prodMap (contMDiffOn_id (s := univ))).comp
      D.symm.contMDiff.contMDiffOn fun y hy => hy.2.1)
  · exact D.contMDiff.comp_contMDiffOn ((h2.prodMap (contMDiffOn_id (s := univ))).comp
      D.symm.contMDiff.contMDiffOn fun y hy => hy.1.2)
  · exact ⟨mem_univ _, ⟨⟨hl, hr⟩, mem_univ _⟩, mem_univ _⟩
  · exact fun y hy => hS _ hy.2.1.1.1 hy.2.1.1.2

/-- **Stacked submanifolds.**  Two smooth submanifolds of the cylinder, the first of which is the
product with a subset near the outgoing end and the second the product with the same subset near the
incoming end, give a smooth submanifold when the first is squeezed into the lower half of the
cylinder and the second into the upper half. -/
theorem isSmoothSubmanifold_stack {k : ℕ} {S₁ S₂ S : Set (Icc (0 : ℝ) 1 × Y)} {K : Set Y} {δ : ℝ}
    (hδ : 0 < δ)
    (h₁ : IsSmoothSubmanifold (𝓡∂ (m + 1)) (toProd ⁻¹' S₁ : Set (Space m Y)) k)
    (h₂ : IsSmoothSubmanifold (𝓡∂ (m + 1)) (toProd ⁻¹' S₂ : Set (Space m Y)) k)
    (e₁ : ∀ p : Icc (0 : ℝ) 1 × Y, 1 - δ < p.1 → (p ∈ S₁ ↔ p.2 ∈ K))
    (e₂ : ∀ p : Icc (0 : ℝ) 1 × Y, (p.1 : ℝ) < δ → (p ∈ S₂ ↔ p.2 ∈ K))
    (hS : ∀ p : Icc (0 : ℝ) 1 × Y, p ∈ S ↔
      ((p.1 : ℝ) ≤ 1 / 2 ∧ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1), p.2) ∈ S₁) ∨
        (1 / 2 ≤ (p.1 : ℝ) ∧ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1 - 1), p.2) ∈ S₂)) :
    IsSmoothSubmanifold (𝓡∂ (m + 1)) (toProd ⁻¹' S : Set (Space m Y)) k := by
  let D := ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞
  refine isSmoothSubmanifold_of_partialHomeomorph ?_ fun x _ => ?_
  · refine D.symm.toHomeomorph.isClosed_preimage.2 ?_
    have c₁ : IsClosed S₁ := D.symm.toHomeomorph.isClosed_preimage.1 h₁.1
    have c₂ : IsClosed S₂ := D.symm.toHomeomorph.isClosed_preimage.1 h₂.1
    have hc : Continuous fun p : Icc (0 : ℝ) 1 × Y => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have f₁ : Continuous fun p : Icc (0 : ℝ) 1 × Y =>
        (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1), p.2) :=
      (continuous_projIcc.comp (hc.const_mul 2)).prodMk continuous_snd
    have f₂ : Continuous fun p : Icc (0 : ℝ) 1 × Y =>
        (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1 - 1), p.2) :=
      (continuous_projIcc.comp ((hc.const_mul 2).sub continuous_const)).prodMk continuous_snd
    convert ((isClosed_le hc continuous_const).inter (c₁.preimage f₁)).union
      ((isClosed_le continuous_const hc).inter (c₂.preimage f₂)) using 1
    exact ext hS
  rcases lt_trichotomy ((toProd x).1 : ℝ) (1 / 2) with hlt | heq | hgt
  · refine exists_partialHomeomorph_of_stretch (a := 0) (c := 2) (l := -1) (r := 1 / 2) two_pos
      ?_ ?_ h₁ ?_ (by linarith [(toProd x).1.2.1]) hlt
    · exact fun t ht _ h => ⟨by linarith [ht.1], by linarith⟩
    · exact fun s hs _ h => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro p _ hp
      rw [hS, segMap, zero_add, and_iff_right hp.le, or_iff_left fun h => absurd h.1 (not_le.2 hp)]
  · obtain ⟨η, hη, hηδ, hη4⟩ : ∃ η > 0, 2 * η ≤ δ ∧ η ≤ 1 / 4 :=
      ⟨min (δ / 2) (1 / 4), by positivity, by linarith [min_le_left (δ / 2) (1 / 4)],
        min_le_right _ _⟩
    refine exists_partialHomeomorph_of_stretch (a := 1 / 2 - η) (c := 1) (l := 1 / 2 - η)
      (r := 1 / 2 + η) one_pos ?_ ?_ h₁ ?_ (by linarith) (by linarith)
    · exact fun t ht h h' => ⟨by linarith, by linarith⟩
    · exact fun s hs h h' => ⟨by linarith, by linarith⟩
    · intro p hp hp'
      rw [hS, e₁ (segMap _ 1 p.1, p.2) (by
        rw [coe_segMap_of_mem ⟨by linarith, by linarith⟩]
        linarith)]
      have k₁ (h : (p.1 : ℝ) ≤ 1 / 2) := e₁ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1), p.2) (by
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
        show 1 - δ < 2 * (p.1 : ℝ)
        linarith)
      have k₂ (h : 1 / 2 ≤ (p.1 : ℝ)) := e₂ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1 - 1), p.2) (by
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
        show 2 * (p.1 : ℝ) - 1 < δ
        linarith)
      rcases le_total (p.1 : ℝ) (1 / 2) with h | h
      · exact ⟨fun h' => h'.elim (fun q => (k₁ q.1).1 q.2) fun q => (k₂ q.1).1 q.2,
          fun q => .inl ⟨h, (k₁ h).2 q⟩⟩
      · exact ⟨fun h' => h'.elim (fun q => (k₁ q.1).1 q.2) fun q => (k₂ q.1).1 q.2,
          fun q => .inr ⟨h, (k₂ h).2 q⟩⟩
  · refine exists_partialHomeomorph_of_stretch (a := -1) (c := 2) (l := 1 / 2) (r := 2) two_pos
      ?_ ?_ h₂ ?_ hgt (by linarith [(toProd x).1.2.2])
    · exact fun t ht h _ => ⟨by linarith, by linarith [ht.2]⟩
    · exact fun s hs h _ => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro p hp _
      rw [hS, segMap, neg_add_eq_sub, and_iff_right hp.le,
        or_iff_right fun h => absurd h.1 (not_le.2 hp)]

end AdditionalLemmas
