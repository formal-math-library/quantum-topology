/-
Counting the spin variants on a gluing.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Variants
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The number of spin variants over a class

A function of the components of a composite is a pair of functions of the components of the
pieces that agree along the seam.  So with `c` components in the composite and `e` components of
the first piece off the seam, each fibre of the map from classes and signs to variants has
`2 ^ (c - e)` elements, and a sum over the variants of a function of the glued class is the sum
over the classes up to powers of two.

## Main results

* `Canon.LinkedBordism.card_fiber_variantOfSigns`
* `Canon.LinkedBordism.nsmul_finsum_glue`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module

noncomputable section

namespace Canon.LinkedBordism

variable {S : BordismB.ExtendedSpinSurface}
  (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    S.toExtendedSurface.toOther)
  (y : SpinLinkedBordism S BordismB.ExtendedSpinSurface.empty)

/-- The components of `x` that miss the end. -/
def componentsOffEnd : Set (ConnectedComponents x.bordism.carrier) :=
  {c | ∀ p, ConnectedComponents.mk (x.bordism.outCollar (p, 0)) ≠ c}

/-- Pairs of functions of the components of the pieces that agree along the seam. -/
private abbrev SeamPair : Type :=
  {ts : (ConnectedComponents x.bordism.carrier → ℤˣ) ×
      (ConnectedComponents y.bordism.carrier → ℤˣ) //
    ∀ p : S.toExtendedSurface.surface.carrier,
      ts.1 (ConnectedComponents.mk (x.bordism.outCollar (p, 0))) =
        ts.2 (ConnectedComponents.mk (y.bordism.inCollar (p, 0)))}

/-- A function of the components of the composite is a pair that agrees along the seam. -/
private theorem card_seamPair :
    Nat.card (SeamPair x y) =
      Nat.card (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier → ℤˣ) := by
  classical
  let G := x.bordism.gluing y.bordism
  have hseam : ∀ p, G.inl (x.bordism.outCollar (p, 0)) = G.inr (y.bordism.inCollar (p, 0)) :=
    fun p => G.inl_eq_inr_iff.2 ⟨p, rfl, rfl⟩
  have := x.discreteTopology_connectedComponents
  have := y.toLinkedBordism.discreteTopology_connectedComponents
  let φ : (ConnectedComponents G.Space → ℤˣ) → SeamPair x y := fun f =>
    ⟨(f ∘ G.continuous_inl.connectedComponentsMap, f ∘ G.continuous_inr.connectedComponentsMap),
      fun p => congrArg f (congrArg ConnectedComponents.mk (hseam p))⟩
  refine (Nat.card_eq_of_bijective φ ⟨fun f f' h => funext fun c => ?_, fun ts => ?_⟩).symm
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    have h' := congrArg Subtype.val h
    rcases G.exists_inl_or_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrFun (congrArg Prod.fst h') (ConnectedComponents.mk a)
    · exact congrFun (congrArg Prod.snd h') (ConnectedComponents.mk b)
  · let F : G.Space → ℤˣ := extend G.inl (ts.1.1 ∘ ConnectedComponents.mk)
      (extend G.inr (ts.1.2 ∘ ConnectedComponents.mk) fun _ => 1)
    have hl : ∀ a, F (G.inl a) = ts.1.1 (ConnectedComponents.mk a) := fun a => by
      simp [F, G.inl_injective.extend_apply]
    have hr : ∀ b, F (G.inr b) = ts.1.2 (ConnectedComponents.mk b) := fun b => by
      by_cases h : ∃ a, G.inl a = G.inr b
      · obtain ⟨a, ha⟩ := h
        rw [← ha, hl]
        obtain ⟨p, rfl, rfl⟩ := G.inl_eq_inr_iff.1 ha
        exact ts.2 p
      · simp [F, extend_apply' _ _ _ h, G.inr_injective.extend_apply]
    have hF : Continuous F := by
      refine continuous_iff_isClosed.2 fun A _ => ?_
      have hA : F ⁻¹' A = G.inl '' ((ts.1.1 ∘ ConnectedComponents.mk) ⁻¹' A) ∪
          G.inr '' ((ts.1.2 ∘ ConnectedComponents.mk) ⁻¹' A) := by
        ext z
        constructor
        · intro hz
          rcases G.exists_inl_or_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · exact Or.inl ⟨a, by rw [mem_preimage, comp_apply, ← hl]; exact hz, rfl⟩
          · exact Or.inr ⟨b, by rw [mem_preimage, comp_apply, ← hr]; exact hz, rfl⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
          · rw [mem_preimage, hl]
            exact ha
          · rw [mem_preimage, hr]
            exact hb
      rw [hA]
      exact ((G.continuous_inl.isClosedEmbedding G.inl_injective).isClosedMap _
        ((isClosed_discrete A).preimage
          (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe))).union
        ((G.continuous_inr.isClosedEmbedding G.inr_injective).isClosedMap _
          ((isClosed_discrete A).preimage
            (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe)))
    refine ⟨hF.connectedComponentsLift, Subtype.ext (Prod.ext (funext fun c => ?_)
      (funext fun c => ?_))⟩
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
      exact hl a
    · obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
      exact hr b

/-- The pairs are the signs that extend, with a free choice off the seam. -/
private theorem card_seamPair_eq_mul :
    Nat.card (SeamPair x y) =
      Nat.card (x.seamSigns y) * Nat.card (x.componentsOffEnd → ℤˣ) := by
  classical
  have hex : ∀ s : x.seamSigns y, ∃ t : ConnectedComponents x.bordism.carrier → ℤˣ, ∀ p,
      t (ConnectedComponents.mk (x.bordism.outCollar (p, 0))) =
        s.1 (ConnectedComponents.mk (y.bordism.inCollar (p, 0))) := fun s => s.2
  choose t₀ ht₀ using hex
  let ψ : SeamPair x y → x.seamSigns y × (x.componentsOffEnd → ℤˣ) := fun ts =>
    (⟨ts.1.2, ts.1.1, ts.2⟩, fun c => ts.1.1 c.1)
  rw [← Nat.card_prod]
  refine Nat.card_eq_of_bijective ψ ⟨fun a b h => ?_, fun ⟨s, u⟩ => ?_⟩
  · have hs : a.1.2 = b.1.2 := congrArg (fun w => w.1.1) h
    refine Subtype.ext (Prod.ext (funext fun c => ?_) hs)
    by_cases hc : c ∈ x.componentsOffEnd
    · exact congrFun (congrArg Prod.snd h) ⟨c, hc⟩
    · obtain ⟨p, rfl⟩ : ∃ p, ConnectedComponents.mk (x.bordism.outCollar (p, 0)) = c := by
        simpa [componentsOffEnd] using hc
      rw [a.2 p, b.2 p, hs]
  · refine ⟨⟨(fun c => if hc : c ∈ x.componentsOffEnd then u ⟨c, hc⟩ else t₀ s c, s.1),
      fun p => ?_⟩, Prod.ext rfl (funext fun c => dif_pos c.2)⟩
    show dite _ _ _ = _
    rw [dif_neg fun hc : _ ∈ x.componentsOffEnd => hc p rfl]
    exact ht₀ s p

/-- The number of functions to the units of the integers. -/
private theorem card_fun_units_int (α : Type) [Finite α] :
    Nat.card (α → ℤˣ) = 2 ^ Nat.card α := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int]

/-- The signs that extend over `x`, times two to the number of components off the seam, are two
to the number of components of the composite. -/
theorem card_seamSigns_mul :
    Nat.card (x.seamSigns y) * 2 ^ Nat.card x.componentsOffEnd =
      2 ^ Nat.card (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier) := by
  have := x.finite_connectedComponents
  have := (x.comp y.toLinkedBordism).finite_connectedComponents
  rw [← card_fun_units_int, ← card_fun_units_int, ← card_seamPair x y, card_seamPair_eq_mul]

/-- **All fibres of the parametrisation have `2 ^ (c - e)` elements.** -/
theorem card_fiber_variantOfSigns (v : x.SpinVariant) :
    Nat.card {z // x.variantOfSigns y z = v} =
      2 ^ (Nat.card (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier) -
        Nat.card x.componentsOffEnd) := by
  have h := x.card_seamSigns_mul y
  have hle : Nat.card x.componentsOffEnd ≤
      Nat.card (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier) :=
    (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).1 ⟨_, h.symm.trans (mul_comm _ _)⟩
  rw [x.card_fiber_variantOfSigns_eq_seamSigns y v]
  refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (Nat.card x.componentsOffEnd)) ?_
  rw [h, ← pow_add, Nat.sub_add_cancel hle]

/-- Gluing reaches every class. -/
theorem surjective_glue : Surjective (x.glue y) := fun c =>
  ⟨x.variantOfSigns y (c, fun _ => 1), x.glue_variantOfSigns y _⟩

/-- With finitely many classes there are finitely many variants. -/
theorem finite_spinVariant [Finite (x.GluedClass y)] : Finite x.SpinVariant :=
  have := y.toLinkedBordism.finite_connectedComponents
  Finite.of_surjective _ (x.surjective_variantOfSigns y)

/-- **A sum over the variants of a function of the glued class is the sum over the classes**, up
to the powers of two of the components. -/
theorem nsmul_finsum_glue {R : Type*} [AddCommMonoid R] (f : x.GluedClass y → R) :
    2 ^ Nat.card (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier) •
        ∑ᶠ v, f (x.glue y v) =
      2 ^ (Nat.card (ConnectedComponents y.bordism.carrier) + Nat.card x.componentsOffEnd) •
        ∑ᶠ c, f c := by
  classical
  have := y.toLinkedBordism.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents y.bordism.carrier)
  by_cases hf : (support f).Finite
  swap
  · have hg : ¬ (support fun v => f (x.glue y v)).Finite := fun h => hf <| by
      have := h.image (x.glue y)
      rwa [show (support fun v => f (x.glue y v)) = x.glue y ⁻¹' support f from rfl,
        image_preimage_eq _ (x.surjective_glue y)] at this
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support hg, smul_zero, smul_zero]
  let s : Finset (x.GluedClass y × (ConnectedComponents y.bordism.carrier → ℤˣ)) :=
    hf.toFinset ×ˢ Finset.univ
  have h2 : ∑ z ∈ s, f z.1 =
      2 ^ Nat.card (ConnectedComponents y.bordism.carrier) • ∑ᶠ c, f c := by
    rw [finsum_eq_sum f hf, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => ?_
    show ∑ _s : ConnectedComponents y.bordism.carrier → ℤˣ, f c = _
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_fun_units_int]
  have hsub : (support fun v => f (x.glue y v)) ⊆ (s.image (x.variantOfSigns y) : Set _) :=
    fun v hv => by
      obtain ⟨z, rfl⟩ := x.surjective_variantOfSigns y v
      refine Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hf.mem_toFinset.2 ?_,
        Finset.mem_univ _⟩)
      rwa [mem_support, x.glue_variantOfSigns y z] at hv
  have h3 : ∑ z ∈ s, f z.1 = (2 ^ (Nat.card (ConnectedComponents
      (x.comp y.toLinkedBordism).bordism.carrier) - Nat.card x.componentsOffEnd)) •
      ∑ᶠ v, f (x.glue y v) := by
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.smul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := x.variantOfSigns y)
        fun z hz => Finset.mem_image_of_mem _ hz]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hv
    rw [x.glue_variantOfSigns y z₀, Finset.sum_congr rfl fun z hz => congrArg f
      ((x.glue_variantOfSigns y z).symm.trans ((congrArg (x.glue y) (Finset.mem_filter.1 hz).2).trans
        (x.glue_variantOfSigns y z₀))), Finset.sum_const,
      ← x.card_fiber_variantOfSigns y (x.variantOfSigns y z₀)]
    congr 1
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun z => z ∈ s.filter fun z =>
      x.variantOfSigns y z = x.variantOfSigns y z₀) fun z => ?_), Nat.card_eq_finsetCard]
    refine ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩, h⟩,
      fun h => (Finset.mem_filter.1 h).2⟩
    rw [show z.1 = z₀.1 from (x.glue_variantOfSigns y z).symm.trans
      ((congrArg (x.glue y) h).trans (x.glue_variantOfSigns y z₀))]
    exact (Finset.mem_product.1 hz₀).1
  have hle : Nat.card x.componentsOffEnd ≤
      Nat.card (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier) :=
    (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).1
      ⟨_, (x.card_seamSigns_mul y).symm.trans (mul_comm _ _)⟩
  rw [pow_add, mul_nsmul, ← h2, h3, smul_smul, ← pow_add, Nat.add_sub_cancel' hle]

end Canon.LinkedBordism

end
