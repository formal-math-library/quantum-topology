/-
A planar spine that carries the plane less its points is a tree with loops.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Pieces
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The graph of a planar spine

A planar spine fills the plane less its points when it avoids them, its core is connected, each
edge has a function without zeros that turns once along it and is `1` on the rest of the core,
and a function with a logarithm on the core has one everywhere off the points.  Then the
exponents along the edges modulo coboundaries of the vertices are the exponents at the points, so
there are as many independent cycles as points: the edges that are not loops form a tree.

## Main results

* `Standardisation.PlanarSpine.Fills.isTree`.
* `Standardisation.PlanarSpine.Fills.exists_zpow_hasLogOn`: exponents at the points.
-/

noncomputable section

open Set Filter Complex ContinuousLog
open scoped Topology Real

namespace Standardisation

namespace PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- The spine fills the plane less its points. -/
structure Fills : Prop where
  /-- The points are different. -/
  injective : Function.Injective S.puncture
  /-- The squares avoid the points. -/
  square_avoid : ∀ v, Disjoint (S.chart v '' stdSquare) (range S.puncture)
  /-- The bands avoid the points. -/
  band_avoid : ∀ e, Disjoint (S.band e '' bandRect) (range S.puncture)
  /-- The spine is not empty. -/
  nonempty : S.core.Nonempty
  /-- The core is connected. -/
  preconnected : IsPreconnected S.core
  /-- Each edge can be turned once round the circle. -/
  squash : ∀ e, ∃ (f : ℂ → ℂ) (φ : ℝ → ℝ), ContinuousOn f (range S.puncture)ᶜ ∧
    (∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) ∧ Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    (∀ z ∈ S.core, z ∉ S.band e '' bandCore → f z = 1) ∧
    ∀ z ∈ bandCore, f (S.band e z) = exp (2 * π * φ z.re * I)
  /-- Logarithms extend from the core. -/
  log : ∀ f : ℂ → ℂ, ContinuousOn f (range S.puncture)ᶜ →
    (∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) → HasLogOn f S.core → HasLogOn f (range S.puncture)ᶜ

/-- The coboundary of an integer on each vertex. -/
def coboundary : (Fin nV → ℤ) →ₗ[ℤ] (Fin nE → ℤ) :=
  LinearMap.pi fun e => LinearMap.proj (R := ℤ) (φ := fun _ : Fin nV => ℤ) (S.ends e true) -
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin nV => ℤ) (S.ends e false)

/-- The core is in the squares and bands. -/
theorem core_subset : S.core ⊆
    (⋃ v, S.chart v '' stdSquare) ∪ ⋃ e, S.band e '' bandRect := by
  rw [core_eq]
  exact union_subset_union (iUnion_mono fun v => S.vertexCore_subset v)
    (iUnion_mono fun e => image_mono bandCore_subset)

/-- The core is compact. -/
theorem isCompact_core : IsCompact S.core := by
  rw [core_eq]
  exact (isCompact_iUnion S.isCompact_vertexCore).union (isCompact_iUnion fun e =>
    isCompact_bandCore.image_of_continuousOn ((S.continuousOn_band e).mono bandCore_subset))

/-- The part of the core at a vertex is in the core. -/
theorem vertexCore_subset_core (v : Fin nV) : S.vertexCore v ⊆ S.core := by
  rw [core_eq]
  exact fun z hz => Or.inl (mem_iUnion.2 ⟨v, hz⟩)

/-- The middle part of an edge is in the core. -/
theorem band_core_subset (e : Fin nE) : S.band e '' bandCore ⊆ S.core := by
  rw [core_eq]
  exact fun z hz => Or.inr (mem_iUnion.2 ⟨e, hz⟩)

/-- An edge meets the core at a vertex only in its ends there. -/
theorem exists_end_of_mem_vertexCore {e : Fin nE} {v : Fin nV} {z : ℂ} (hz : z ∈ bandCore)
    (hmem : S.band e z ∈ S.vertexCore v) : ∃ b, S.ends e b = v ∧ z ∈ endSegment b 1 := by
  obtain ⟨b, hb, hb'⟩ :=
    S.exists_end_of_mem_square (bandCore_subset hz) (S.vertexCore_subset v hmem)
  exact ⟨b, hb, hb'.1, hz.2⟩

/-- **Logarithms on the pieces of the core glue.** -/
theorem hasLogOn_core {F : ℂ → ℂ} (ψ : Fin nV → ℂ → ℂ) (χ : Fin nE → ℂ → ℂ)
    (hψ : ∀ v, ContinuousOn (ψ v) (S.vertexCore v))
    (hψF : ∀ v, ∀ w ∈ S.vertexCore v, F w = exp (ψ v w))
    (hχ : ∀ e, ContinuousOn (χ e) bandCore)
    (hχF : ∀ e, ∀ z ∈ bandCore, F (S.band e z) = exp (χ e z))
    (hagree : ∀ e b, ∀ z ∈ endSegment b 1, χ e z = ψ (S.ends e b) (S.band e z)) :
    HasLogOn F S.core := by
  have hc := fun e => (S.continuousOn_band e).mono bandCore_subset
  have hi := fun e => (S.injOn_band e).mono bandCore_subset
  have hinv : ∀ e, LeftInvOn (Function.invFunOn (S.band e) bandCore) (S.band e) bandCore :=
    fun e => (hi e).leftInvOn_invFunOn
  let A : Fin nV ⊕ Fin nE → Set ℂ := Sum.elim S.vertexCore fun e => S.band e '' bandCore
  let Φ : Fin nV ⊕ Fin nE → ℂ → ℂ :=
    Sum.elim ψ fun e => χ e ∘ Function.invFunOn (S.band e) bandCore
  have hmix : ∀ v e, EqOn (ψ v) (χ e ∘ Function.invFunOn (S.band e) bandCore)
      (S.vertexCore v ∩ S.band e '' bandCore) := by
    rintro v e _ ⟨hv, z, hz, rfl⟩
    obtain ⟨b, rfl, hb⟩ := S.exists_end_of_mem_vertexCore hz hv
    simp only [Function.comp_apply, hinv e hz, hagree e b z hb]
  have hlog : HasLogOn F (⋃ x, A x) := by
    refine hasLogOn_iUnion (φ := Φ) (fun x => ?_) (fun x => ?_) (fun x y => ?_) fun x => ?_
    · cases x with
      | inl v => exact (S.isCompact_vertexCore v).isClosed
      | inr e => exact (isCompact_bandCore.image_of_continuousOn (hc e)).isClosed
    · cases x with
      | inl v => exact hψ v
      | inr e =>
        refine (hχ e).comp (continuousOn_invFunOn isCompact_bandCore (hc e) (hi e)) ?_
        rintro _ ⟨z, hz, rfl⟩
        rwa [hinv e hz]
    · rcases x with v | e <;> rcases y with w | e'
      · intro z hz
        rcases eq_or_ne v w with rfl | hne
        · rfl
        · exact absurd (S.vertexCore_subset w hz.2)
            (disjoint_left.1 (S.disjoint_square v w hne) (S.vertexCore_subset v hz.1))
      · exact hmix v e'
      · exact fun z hz => (hmix w e ⟨hz.2, hz.1⟩).symm
      · intro z hz
        rcases eq_or_ne e e' with rfl | hne
        · rfl
        · exact absurd (image_mono bandCore_subset hz.2)
            (disjoint_left.1 (S.disjoint_band e e' hne) (image_mono bandCore_subset hz.1))
    · cases x with
      | inl v => exact hψF v
      | inr e =>
        rintro _ ⟨z, hz, rfl⟩
        show F (S.band e z) = exp (χ e (Function.invFunOn (S.band e) bandCore (S.band e z)))
        rw [hinv e hz]
        exact hχF e z hz
  refine hlog.mono ?_
  rw [core_eq]
  exact union_subset (iUnion_subset fun v => subset_iUnion A (Sum.inl v))
    (iUnion_subset fun e => subset_iUnion A (Sum.inr e))

namespace Fills

variable {S} (h : S.Fills)
include h

/-- The squares avoid the points. -/
theorem square_subset (v : Fin nV) : S.chart v '' stdSquare ⊆ (range S.puncture)ᶜ :=
  fun _ hz hz' => disjoint_left.1 (h.square_avoid v) hz hz'

/-- The bands avoid the points. -/
theorem band_subset (e : Fin nE) : S.band e '' bandRect ⊆ (range S.puncture)ᶜ :=
  fun _ hz hz' => disjoint_left.1 (h.band_avoid e) hz hz'

/-- The core avoids the points. -/
theorem core_subset_compl : S.core ⊆ (range S.puncture)ᶜ :=
  S.core_subset.trans (union_subset (iUnion_subset h.square_subset) (iUnion_subset h.band_subset))

/-- **The graph is connected.** -/
theorem connected (v w : Fin nV) :
    Relation.ReflTransGen (fun a b => ∃ e ∉ range S.loop,
      (S.ends e false = a ∧ S.ends e true = b) ∨ S.ends e false = b ∧ S.ends e true = a) v w := by
  set R : Fin nV → Prop := Relation.ReflTransGen (fun a b => ∃ e ∉ range S.loop,
    (S.ends e false = a ∧ S.ends e true = b) ∨ S.ends e false = b ∧ S.ends e true = a) v
  have hedge : ∀ e b, R (S.ends e b) ↔ R (S.ends e false) := fun e b => by
    cases b
    · rfl
    · by_cases he : e ∈ range S.loop
      · obtain ⟨i, rfl⟩ := he
        rw [S.ends_loop i]
      · exact ⟨fun hr => hr.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩,
          fun hr => hr.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  by_contra hw
  let piece : Prop → Set ℂ := fun q =>
    (⋃ a : {a // R a ↔ q}, S.vertexCore a.1) ∪
      ⋃ e : {e // R (S.ends e false) ↔ q}, S.band e.1 '' bandCore
  have hcl : ∀ q, IsClosed (piece q) := fun q =>
    ((isCompact_iUnion fun a : {a // R a ↔ q} => S.isCompact_vertexCore a.1).union
      (isCompact_iUnion fun e : {e // R (S.ends e false) ↔ q} =>
        isCompact_bandCore.image_of_continuousOn
          ((S.continuousOn_band e.1).mono bandCore_subset))).isClosed
  have hcov : S.core ⊆ piece True ∪ piece False := by
    rw [core_eq]
    rintro z (hz | hz) <;> obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    · by_cases hR : R a
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨⟨a, iff_true_intro hR⟩, ha⟩))
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨a, iff_false_intro hR⟩, ha⟩))
    · by_cases hR : R (S.ends a false)
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨a, iff_true_intro hR⟩, ha⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨a, iff_false_intro hR⟩, ha⟩))
  have hve : ∀ a e z, z ∈ S.vertexCore a → z ∈ S.band e '' bandCore →
      (R a ↔ R (S.ends e false)) := by
    rintro a e _ ha ⟨z, hz, rfl⟩
    obtain ⟨b, rfl, -⟩ := S.exists_end_of_mem_vertexCore hz ha
    exact hedge e b
  have hdis : ∀ z, z ∈ piece True → z ∈ piece False → False := by
    rintro z (hz | hz) (hz' | hz') <;> obtain ⟨⟨a, ha⟩, hza⟩ := mem_iUnion.1 hz <;>
      obtain ⟨⟨a', ha'⟩, hza'⟩ := mem_iUnion.1 hz'
    · rcases eq_or_ne a a' with rfl | hne
      · exact ha'.1 (ha.2 trivial)
      · exact disjoint_left.1 (S.disjoint_square a a' hne) (S.vertexCore_subset _ hza)
          (S.vertexCore_subset _ hza')
    · exact ha'.1 ((hve a a' z hza hza').1 (ha.2 trivial))
    · exact ha'.1 ((hve a' a z hza' hza).2 (ha.2 trivial))
    · rcases eq_or_ne a a' with rfl | hne
      · exact ha'.1 (ha.2 trivial)
      · exact disjoint_left.1 (S.disjoint_band a a' hne) (image_mono bandCore_subset hza)
          (image_mono bandCore_subset hza')
  have hpt : ∀ a, S.chart a 0 ∈ S.vertexCore a := fun a =>
    ⟨0, Or.inl (by rw [stateRect, mem_reProdIm]; norm_num), rfl⟩
  have hone : S.core ⊆ piece True ∨ S.core ⊆ piece False :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 h.preconnected) _ _ (hcl _) (hcl _) hcov
      (eq_empty_of_forall_notMem fun z hz => hdis z hz.2.1 hz.2.2)
  rcases hone with h1 | h1
  · exact hdis _ (h1 (S.vertexCore_subset_core w (hpt w)))
      (Or.inl (mem_iUnion.2 ⟨⟨w, iff_false_intro hw⟩, hpt w⟩))
  · exact hdis _ (Or.inl (mem_iUnion.2 ⟨⟨v, iff_true_intro Relation.ReflTransGen.refl⟩, hpt v⟩))
      (h1 (S.vertexCore_subset_core v (hpt v)))

omit h in
/-- A product of powers of turning functions on the pieces of the core. -/
theorem prod_squash {f : Fin nE → ℂ → ℂ} {φ : Fin nE → ℝ → ℝ}
    (hf1 : ∀ e, ∀ z ∈ S.core, z ∉ S.band e '' bandCore → f e z = 1)
    (hfb : ∀ e, ∀ z ∈ bandCore, f e (S.band e z) = exp (2 * π * φ e z.re * I))
    (hφ : ∀ e b, φ e (endRe b) = endRe b) (c : Fin nE → ℤ) :
    (∀ v, ∀ w ∈ S.vertexCore v, ∏ e, f e w ^ c e = 1) ∧
      ∀ e, ∀ z ∈ bandCore, ∏ d, f d (S.band e z) ^ c d =
        exp ((c e : ℂ) * (2 * π * φ e z.re * I)) := by
  constructor
  · intro v w hw
    refine Finset.prod_eq_one fun e _ => ?_
    by_cases hm : w ∈ S.band e '' bandCore
    · obtain ⟨z, hz, rfl⟩ := hm
      obtain ⟨b, -, hb⟩ := S.exists_end_of_mem_vertexCore hz hw
      rw [hfb e z hz, show z.re = endRe b from hb.1, hφ e b]
      cases b <;> simp [endRe, exp_two_pi_mul_I]
    · rw [hf1 e w (S.vertexCore_subset_core v hw) hm, one_zpow]
  · intro e z hz
    rw [Finset.prod_eq_single e, hfb e z hz, exp_int_mul]
    · intro d _ hd
      rw [hf1 d _ (S.band_core_subset e ⟨z, hz, rfl⟩) fun hm => disjoint_left.1
        (S.disjoint_band e d hd.symm) ⟨z, bandCore_subset hz, rfl⟩ (image_mono bandCore_subset hm),
        one_zpow]
    · simp

/-- **Exponents at the points.**  A function without zeros off the points becomes, times powers,
one with a logarithm off the points. -/
theorem exists_zpow_hasLogOn {f : ℂ → ℂ} (hf : ContinuousOn f (range S.puncture)ᶜ)
    (h0 : ∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) :
    ∃ n : Fin g → ℤ,
      HasLogOn (fun z => f z * ∏ i, (z - S.puncture i) ^ n i) (range S.puncture)ᶜ := by
  obtain ⟨n, hn⟩ := exists_zpow_hasLogOn_of_finite h.injective S.isCompact_core
    (disjoint_left.2 fun z hz hz' => h.core_subset_compl hz hz') hf h0
  exact ⟨n, h.log _ (hf.mul (continuousOn_prod_zpow _ n))
    (fun z hz => mul_ne_zero (h0 z hz) (prod_zpow_ne_zero n hz)) hn⟩

/-- **There are as many cycles as points.** -/
theorem card_edges : nE + 1 = g + nV := by
  classical
  choose f φ hfc hf0 hφc hφ0 hφ1 hf1 hfb using h.squash
  have hφ : ∀ e b, φ e (endRe b) = endRe b := fun e b => by
    cases b
    exacts [hφ0 e, hφ1 e]
  let G : (Fin nE → ℤ) × (Fin g → ℤ) → ℂ → ℂ := fun x z =>
    (∏ e, f e z ^ x.1 e) * ∏ i, (z - S.puncture i) ^ x.2 i
  have hF0 : ∀ (c : Fin nE → ℤ), ∀ z ∈ (range S.puncture)ᶜ, ∏ e, f e z ^ c e ≠ 0 := fun c z hz =>
    Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (hf0 e z hz)
  have hFc : ∀ (c : Fin nE → ℤ),
      ContinuousOn (fun z => ∏ e, f e z ^ c e) (range S.puncture)ᶜ := fun c =>
    continuousOn_finsetProd _ fun e _ => (hfc e).zpow₀ _ fun z hz => Or.inl (hf0 e z hz)
  let A : AddSubgroup ((Fin nE → ℤ) × (Fin g → ℤ)) :=
    { carrier := {x | HasLogOn (G x) S.core}
      zero_mem' := (hasLogOn_const one_ne_zero _).congr fun z _ => by simp [G]
      add_mem' := fun {x y} hx hy => (hx.mul hy).congr fun z hz => by
        simp only [G, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [Finset.prod_congr rfl fun e _ =>
            zpow_add₀ (hf0 e z (h.core_subset_compl hz)) (x.1 e) (y.1 e),
          Finset.prod_congr rfl fun i _ => zpow_add₀ (sub_ne_zero.2 fun hzi : z = S.puncture i =>
            h.core_subset_compl hz ⟨i, hzi.symm⟩) (x.2 i) (y.2 i),
          Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
      neg_mem' := fun {x} hx => hx.inv.congr fun z _ => by
        simp [G, zpow_neg, Finset.prod_inv_distrib, mul_comm] }
  let W : Submodule ℤ ((Fin nE → ℤ) × (Fin g → ℤ)) := AddSubgroup.toIntSubmodule A
  have hind : ∀ n : Fin g → ℤ, ((0, n) : (Fin nE → ℤ) × (Fin g → ℤ)) ∈ W → n = 0 := fun n hn =>
    eq_zero_of_hasLogOn_prod h.injective (h.log _ (continuousOn_prod_zpow _ n)
      (fun z hz => prod_zpow_ne_zero n hz)
      ((show HasLogOn (G (0, n)) S.core from hn).congr fun z _ => by simp [G]))
  have hfst : ∀ c, ∃ n, (c, n) ∈ W := fun c => by
    obtain ⟨n, hn⟩ := exists_zpow_hasLogOn_of_finite h.injective S.isCompact_core
      (disjoint_left.2 fun z hz hz' => h.core_subset_compl hz hz') (hFc c) (hF0 c)
    exact ⟨n, hn⟩
  have hsnd : ∀ n, ∃ c, (c, n) ∈ W := fun n => by
    set F : ℂ → ℂ := fun z => ∏ i, (z - S.puncture i) ^ n i
    have hsq : ∀ v, HasLogOn F (S.chart v '' stdSquare) := fun v =>
      hasLogOn_image_convex isCompact_stdSquare convex_stdSquare
        (S.chart v).continuous.continuousOn (S.chart v).injective.injOn
        ((continuousOn_prod_zpow _ n).mono (h.square_subset v))
        fun z hz => prod_zpow_ne_zero n (h.square_subset v hz)
    have hbd : ∀ e, HasLogOn (F ∘ S.band e) bandRect := fun e =>
      hasLogOn_of_isCompact_convex isCompact_bandRect convex_bandRect
        ((continuousOn_prod_zpow _ n).comp (S.continuousOn_band e)
          fun z hz => h.band_subset e ⟨z, hz, rfl⟩)
        fun z hz => prod_zpow_ne_zero n (h.band_subset e ⟨z, hz, rfl⟩)
    choose ψ hψc hψ using hsq
    choose χ hχc hχ using hbd
    have hd : ∀ e b, ∃ d : ℤ, ∀ z ∈ endSegment b 1,
        χ e z = ψ (S.ends e b) (S.band e z) + d * (2 * π * I) := fun e b => by
      have hsub : endSegment b 1 ⊆ bandRect := endSegment_subset b (by norm_num)
      have hmaps : MapsTo (S.band e) (endSegment b 1) (S.chart (S.ends e b) '' stdSquare) :=
        fun z hz => S.vertexCore_subset _ (S.band_mem_vertexCore e b hz)
      refine exists_int_of_exp_eq (isPreconnected_endSegment b 1) ((hχc e).mono hsub)
        ((hψc _).comp ((S.continuousOn_band e).mono hsub) hmaps)
        (fun z hz => ?_) (x₀ := (⟨endRe b, 0⟩ : ℂ)) ⟨rfl, by norm_num⟩
      rw [← hχ e z (hsub hz)]
      exact hψ _ _ (hmaps hz)
    choose d hd using hd
    refine ⟨fun e => d e false - d e true, S.hasLogOn_core ψ
      (fun e z => χ e z - (d e false : ℂ) * (2 * π * I) +
        ((d e false - d e true : ℤ) : ℂ) * (2 * π * φ e z.re * I))
      (fun v => (hψc v).mono (S.vertexCore_subset v)) (fun v w hw => ?_) (fun e => ?_)
      (fun e z hz => ?_) fun e b z hz => ?_⟩
    · simp only [G, (prod_squash hf1 hfb hφ _).1 v w hw, one_mul]
      exact hψ v w (S.vertexCore_subset v hw)
    · exact (((hχc e).mono bandCore_subset).sub continuousOn_const).add
        (Continuous.continuousOn (by have := hφc e; fun_prop))
    · simp only [G, (prod_squash hf1 hfb hφ _).2 e z hz]
      rw [exp_add, exp_sub, exp_int_mul_two_pi_mul_I, div_one, ← hχ e z (bandCore_subset hz)]
      simp [F, mul_comm]
    · have hre : z.re = endRe b := hz.1
      rw [hd e b z hz, hre, hφ e b]
      cases b
      · simp [endRe]
      · simp [endRe]
        ring
  have hker : ∀ c, ((c, 0) : (Fin nE → ℤ) × (Fin g → ℤ)) ∈ W ↔
      c ∈ LinearMap.range S.coboundary := by
    intro c
    constructor
    · intro hc
      obtain ⟨Ψ, hΨc, hΨ⟩ := (show HasLogOn (G (c, 0)) S.core from hc)
      have hpt : ∀ v, S.chart v 0 ∈ S.vertexCore v := fun v =>
        ⟨0, Or.inl (by rw [stateRect, mem_reProdIm]; norm_num), rfl⟩
      have hm : ∀ v, ∃ m : ℤ, ∀ w ∈ S.vertexCore v, Ψ w = 0 + m * (2 * π * I) := fun v =>
        exists_int_of_exp_eq (ψ := fun _ => 0) (S.isPreconnected_vertexCore v)
          (hΨc.mono (S.vertexCore_subset_core v)) continuousOn_const (fun w hw => by
            rw [← hΨ w (S.vertexCore_subset_core v hw)]
            simp [G, (prod_squash hf1 hfb hφ c).1 v w hw]) (hpt v)
      choose m hm using hm
      refine ⟨m, funext fun e => ?_⟩
      have hmaps : MapsTo (S.band e) bandCore S.core := fun z hz => S.band_core_subset e ⟨z, hz, rfl⟩
      have hpre : IsPreconnected bandCore :=
        (((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
          ((convex_Icc (-1 : ℝ) 1).linear_preimage imLm)).isPreconnected
      have hend : ∀ b, (⟨endRe b, 0⟩ : ℂ) ∈ endSegment b 1 := fun b => ⟨rfl, by norm_num⟩
      have hendc : ∀ b, (⟨endRe b, 0⟩ : ℂ) ∈ bandCore := fun b => ⟨endRe_mem b, by norm_num⟩
      obtain ⟨k, hk⟩ := exists_int_of_exp_eq hpre
        (hΨc.comp ((S.continuousOn_band e).mono bandCore_subset) hmaps)
        (ψ := fun z => (c e : ℂ) * (2 * π * φ e z.re * I))
        (Continuous.continuousOn (by have := hφc e; fun_prop))
        (fun z hz => by
          rw [Function.comp_apply, ← hΨ _ (hmaps hz)]
          simp [G, (prod_squash hf1 hfb hφ c).2 e z hz]) (hendc false)
      have key : ∀ b, ((m (S.ends e b) : ℤ) : ℂ) * (2 * π * I) =
          ((c e : ℂ) * endRe b + k) * (2 * π * I) := fun b => by
        have h1 := hk _ (hendc b)
        rw [Function.comp_apply, hm _ _ (S.band_mem_vertexCore e b (hend b))] at h1
        simp only [hφ e b, zero_add] at h1
        rw [h1]
        ring
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have k0 := mul_right_cancel₀ h2pi (key false)
      have k1 := mul_right_cancel₀ h2pi (key true)
      simp [endRe] at k0 k1
      have : (m (S.ends e true) : ℂ) - m (S.ends e false) = (c e : ℂ) := by rw [k0, k1]; ring
      simp [coboundary]
      exact_mod_cast this
    · rintro ⟨m, rfl⟩
      refine S.hasLogOn_core (fun v _ => (m v : ℂ) * (2 * π * I))
        (fun e z => (m (S.ends e false) : ℂ) * (2 * π * I) +
          ((S.coboundary m e : ℤ) : ℂ) * (2 * π * φ e z.re * I))
        (fun v => continuousOn_const) (fun v w hw => ?_) (fun e => ?_) (fun e z hz => ?_)
        fun e b z hz => ?_
      · simp [G, (prod_squash hf1 hfb hφ _).1 v w hw, exp_int_mul_two_pi_mul_I]
      · exact Continuous.continuousOn (by have := hφc e; fun_prop)
      · simp only [G, (prod_squash hf1 hfb hφ _).2 e z hz, exp_add, exp_int_mul_two_pi_mul_I]
        simp
      · simp only [show z.re = endRe b from hz.1, hφ e b, coboundary]
        cases b
        · simp [endRe]
        · simp [endRe]
          ring
  let p₁ : W →ₗ[ℤ] (Fin nE → ℤ) := (LinearMap.fst ℤ _ _).comp W.subtype
  let p₂ : W →ₗ[ℤ] (Fin g → ℤ) := (LinearMap.snd ℤ _ _).comp W.subtype
  have hp₁ : Function.Injective p₁ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨c, n⟩, hx⟩ (hc : c = 0)
    subst hc
    obtain rfl := hind n hx
    rfl
  have e1 : Module.finrank ℤ W = nE := by
    rw [(LinearEquiv.ofBijective p₁ ⟨hp₁, fun c => ⟨⟨(c, (hfst c).choose), (hfst c).choose_spec⟩,
      rfl⟩⟩).finrank_eq, Module.finrank_fin_fun]
  have e2 : Module.finrank ℤ (LinearMap.range p₂) = g := by
    rw [LinearMap.range_eq_top.2 fun n => ⟨⟨((hsnd n).choose, n), (hsnd n).choose_spec⟩, rfl⟩,
      finrank_top, Module.finrank_fin_fun]
  have e3 : Module.finrank ℤ (LinearMap.ker p₂) =
      Module.finrank ℤ (LinearMap.range S.coboundary) := by
    rw [← LinearMap.finrank_range_of_inj (f := p₁.comp (LinearMap.ker p₂).subtype)
      (hp₁.comp Subtype.coe_injective)]
    refine congrArg (fun M : Submodule ℤ (Fin nE → ℤ) => Module.finrank ℤ M) (Submodule.ext ?_)
    intro c
    constructor
    · rintro ⟨⟨⟨⟨c', n⟩, hx⟩, hn⟩, rfl⟩
      obtain rfl : n = 0 := hn
      exact (hker c').1 hx
    · intro hc
      exact ⟨⟨⟨(c, 0), (hker c).2 hc⟩, rfl⟩, rfl⟩
  have e4 : Module.finrank ℤ (LinearMap.ker S.coboundary) = 1 := by
    obtain ⟨z, hz⟩ := h.nonempty
    have hv : Nonempty (Fin nV) := by
      rw [core_eq] at hz
      rcases hz with hz | hz <;> obtain ⟨x, -⟩ := mem_iUnion.1 hz
      exacts [⟨x⟩, ⟨S.ends x false⟩]
    obtain ⟨v₀⟩ := hv
    let cst : ℤ →ₗ[ℤ] (Fin nV → ℤ) := LinearMap.pi fun _ => LinearMap.id
    have hci : Function.Injective cst := fun a b hab => congrFun hab v₀
    have : LinearMap.ker S.coboundary = LinearMap.range cst := by
      ext m
      rw [LinearMap.mem_ker]
      constructor
      · intro hm
        refine ⟨m v₀, funext fun v => ?_⟩
        show m v₀ = m v
        have hrel := h.connected v₀ v
        induction hrel with
        | refl => rfl
        | tail _ hstep ih =>
          obtain ⟨e, -, he⟩ := hstep
          have h0 : m (S.ends e true) - m (S.ends e false) = 0 := congrFun hm e
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h0 <;> rw [ih] <;> omega
      · rintro ⟨a, rfl⟩
        funext e
        simp [coboundary, cst]
    rw [this, LinearMap.finrank_range_of_inj hci, Module.finrank_self]
  have r1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker p₂)
  rw [p₂.quotKerEquivRange.finrank_eq] at r1
  have r2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker S.coboundary)
  rw [S.coboundary.quotKerEquivRange.finrank_eq] at r2
  rw [Module.finrank_fin_fun] at r2
  omega

/-- **The edges that are not loops form a tree.** -/
theorem isTree : S.IsTree := by
  classical
  refine ⟨h.connected, ?_⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have : Fintype.card {e // e ∈ range S.loop} = g := by
    rw [← Fintype.card_congr (Equiv.ofInjective _ S.loop_injective), Fintype.card_fin]
  have h1 := h.card_edges
  have h2 : g ≤ nE := by
    simpa using Fintype.card_le_of_injective _ S.loop_injective
  omega

end Fills

end PlanarSpine

end Standardisation
