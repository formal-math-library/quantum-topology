/-
The connecting classes of a centre with three legs.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.CoverPrimitive
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.Duality.Oriented.CupPairing

/-!
# The connecting classes of a centre with three legs

An open set is the union of a centre `A` and three disjoint legs `B i`, each meeting the centre in
a region whose first cohomology is spanned by the restriction of a closed cochain `Θ` of the centre,
the circle of the centre, read off by a functional `t i`.  Then the classes of degree two are
combinations of the three connecting classes `Ψ i`, with coefficients the periods of the
differences of the primitives, and the only relation is that the sum of the three vanishes.

The end of the union is met through its periods: `γ i` round the `i`-th leg and `t' i` along the
circle, with `t' i = f i * γ i` on the leg and the `γ i` of sum zero on the centre.

## Main definitions

* `CassonGordon.IsStarCover A B Θ t`: the hypotheses on centre, legs and regions.
* `CassonGordon.IsStarEnd A B E t f`: the hypotheses on an end.
* `CassonGordon.IsStarCover.connecting`: the connecting cocycles.

## Main results

* `CassonGordon.IsStarCover.sub_sum_connecting_mem`: every class is a combination of the three.
* `CassonGordon.IsStarCover.sum_connecting_mem`, `eq_of_sum_connecting_mem`: the one relation.
-/

open Set AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- A centre `A` and three disjoint legs `B i`, with the closed cochain `Θ` of the circle of the
centre and the functionals `t i` reading it in the regions. -/
structure IsStarCover (A : Set X) (B : Fin 3 → Set X) (Θ : singularCochain X ℚ 1)
    (t : Fin 3 → singularCochain X ℚ 1 →ₗ[ℚ] ℚ) : Prop where
  /-- The centre is open. -/
  isOpen_centre : IsOpen A
  /-- The legs are open. -/
  isOpen_leg : ∀ i, IsOpen (B i)
  /-- The legs are disjoint. -/
  disjoint_leg : Pairwise (Function.onFun Disjoint B)
  /-- The centre has no second cohomology. -/
  centre_two : cocyclesOn A 2 ≤ coboundariesOn A 2
  /-- The legs have no second cohomology. -/
  leg_two : ∀ i, cocyclesOn (B i) 2 ≤ coboundariesOn (B i) 2
  /-- `Θ` is closed on the centre. -/
  circle_mem : Θ ∈ cocyclesOn A 1
  /-- It is read as one in every region. -/
  period_circle : ∀ i, t i Θ = 1
  /-- The circles of the regions are homologous in the centre. -/
  period_centre : ∀ η ∈ cocyclesOn A 1, ∀ i j, t i η = t j η
  /-- They die in the legs. -/
  period_leg : ∀ i, ∀ η ∈ cocyclesOn (B i) 1, t i η = 0
  /-- The first cohomology of a region is spanned by `Θ`. -/
  region_one : ∀ i, ∀ η ∈ cocyclesOn (A ∩ B i) 1,
    η - t i η • Θ ∈ coboundariesOn (A ∩ B i) 1

/-- The periods at an end `E` of the star: `γ i` round the leg, `t' i` along the circle. -/
structure IsStarEnd (A : Set X) (B : Fin 3 → Set X) (E : Set X)
    (t : Fin 3 → singularCochain X ℚ 1 →ₗ[ℚ] ℚ) (f : Fin 3 → ℚ) : Prop where
  /-- The end is open. -/
  isOpen_end : IsOpen E
  /-- Its complement in the star is compact. -/
  isCompact_diff : IsCompact ((A ∪ ⋃ i, B i) \ E)
  /-- The periods. -/
  periods : ∃ γ t' : Fin 3 → singularCochain X ℚ 1 →ₗ[ℚ] ℚ,
    (∀ η ∈ cocyclesOn (E ∩ A) 1, ∑ i, γ i η = 0 ∧ ∀ i j, t' i η = t' j η) ∧
      (∀ i, ∀ η ∈ cocyclesOn (E ∩ B i) 1,
        t' i η = f i * γ i η ∧ (γ i η = 0 → η ∈ coboundariesOn (E ∩ B i) 1)) ∧
      ∀ i, ∀ η ∈ cocyclesOn (A ∩ B i) 1, γ i η = 0 ∧ t' i η = t i η

namespace IsStarCover

variable {A : Set X} {B : Fin 3 → Set X} {Θ : singularCochain X ℚ 1}
  {t : Fin 3 → singularCochain X ℚ 1 →ₗ[ℚ] ℚ}

/-- The union of the centre and the legs is open. -/
theorem isOpen_star (h : IsStarCover A B Θ t) : IsOpen (A ∪ ⋃ i, B i) :=
  h.isOpen_centre.union (isOpen_iUnion h.isOpen_leg)

/-- The centre and all legs but one. -/
def others (A : Set X) (B : Fin 3 → Set X) (i : Fin 3) : Set X := A ∪ ⋃ j, ⋃ _ : j ≠ i, B j

/-- They form an open set. -/
theorem isOpen_others (h : IsStarCover A B Θ t) (i : Fin 3) : IsOpen (others A B i) :=
  h.isOpen_centre.union (isOpen_iUnion fun j => isOpen_iUnion fun _ => h.isOpen_leg j)

omit [TopologicalSpace X] in
/-- With the leg they fill the star. -/
theorem leg_union_others (i : Fin 3) : B i ∪ others A B i = A ∪ ⋃ j, B j := by
  refine subset_antisymm (union_subset ((subset_iUnion B i).trans subset_union_right)
    (union_subset_union_right _ (iUnion₂_subset fun j _ => subset_iUnion B j)))
    (union_subset (subset_union_left.trans subset_union_right) (iUnion_subset fun j => ?_))
  rcases eq_or_ne j i with rfl | hj
  · exact subset_union_left
  · exact ((subset_iUnion₂ (s := fun j (_ : j ≠ i) => B j) j hj).trans subset_union_right).trans
      subset_union_right

/-- The leg meets them inside the centre. -/
theorem leg_inter_others_subset (h : IsStarCover A B Θ t) (i : Fin 3) :
    B i ∩ others A B i ⊆ A ∩ B i := by
  rintro x ⟨hx, hx'⟩
  refine ⟨hx'.resolve_right fun hx' => ?_, hx⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
  exact disjoint_left.1 (h.disjoint_leg hj) hxj hx

/-- The connecting cocycle of a leg: the coboundary of `Θ` on the leg, zero elsewhere. -/
theorem exists_connecting (h : IsStarCover A B Θ t) (i : Fin 3) :
    ∃ Ψ ∈ cocyclesOn (A ∪ ⋃ j, B j) 2,
      IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ 1 Θ) (B i) ∧
        IsVanishingOn Ψ (others A B i) := by
  obtain ⟨Ψ, hΨ, h1, h2⟩ := exists_mem_cocyclesOn_union_of_mem_cocyclesOn_inter
    (h.isOpen_leg i) (h.isOpen_others i)
    (cocyclesOn_anti ((h.leg_inter_others_subset i).trans inter_subset_left) 1 h.circle_mem)
  rw [leg_union_others] at hΨ
  exact ⟨Ψ, hΨ, h1, h2⟩

/-- The connecting cocycle. -/
def connecting (h : IsStarCover A B Θ t) (i : Fin 3) : singularCochain X ℚ 2 :=
  (h.exists_connecting i).choose

theorem connecting_mem (h : IsStarCover A B Θ t) (i : Fin 3) :
    h.connecting i ∈ cocyclesOn (A ∪ ⋃ j, B j) 2 :=
  (h.exists_connecting i).choose_spec.1

/-- On its leg it is `δ Θ`. -/
theorem connecting_sub_isVanishingOn (h : IsStarCover A B Θ t) (i : Fin 3) :
    IsVanishingOn (h.connecting i - singularCoboundary ℚ X ℚ 1 Θ) (B i) :=
  (h.exists_connecting i).choose_spec.2.1

/-- Elsewhere it vanishes. -/
theorem connecting_isVanishingOn (h : IsStarCover A B Θ t) (i : Fin 3) :
    IsVanishingOn (h.connecting i) (others A B i) :=
  (h.exists_connecting i).choose_spec.2.2

/-- On the centre all vanish. -/
theorem connecting_isVanishingOn_centre (h : IsStarCover A B Θ t) (i : Fin 3) :
    IsVanishingOn (h.connecting i) A :=
  (h.connecting_isVanishingOn i).mono subset_union_left

/-- On another leg it vanishes. -/
theorem connecting_isVanishingOn_leg (h : IsStarCover A B Θ t) {i j : Fin 3} (hij : j ≠ i) :
    IsVanishingOn (h.connecting i) (B j) :=
  (h.connecting_isVanishingOn i).mono
    ((subset_iUnion₂ (s := fun j (_ : j ≠ i) => B j) j hij).trans subset_union_right)

/-- A combination vanishes on the centre. -/
theorem sum_connecting_isVanishingOn_centre (h : IsStarCover A B Θ t) (a : Fin 3 → ℚ) :
    IsVanishingOn (∑ i, a i • h.connecting i) A := fun σ hσ => by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ((h.connecting_isVanishingOn_centre i).smul (a i)) σ hσ

/-- A combination is a multiple of `δ Θ` on a leg. -/
theorem sum_connecting_sub_isVanishingOn (h : IsStarCover A B Θ t) (a : Fin 3 → ℚ) (j : Fin 3) :
    IsVanishingOn (∑ i, a i • h.connecting i - singularCoboundary ℚ X ℚ 1 (a j • Θ)) (B j) := by
  intro σ hσ
  have h1 := h.connecting_sub_isVanishingOn j σ hσ
  rw [Pi.sub_apply, sub_eq_zero] at h1
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij =>
      ((h.connecting_isVanishingOn_leg hij.symm).smul (a i)) σ hσ)
    (fun hj => absurd (Finset.mem_univ j) hj), map_smul, Pi.smul_apply, Pi.smul_apply, h1,
    sub_self]

/-- Primitives on the centre and on the legs with exact differences glue. -/
theorem mem_coboundariesOn_star (h : IsStarCover A B Θ t) {Φ : singularCochain X ℚ 2}
    (hΦ : Φ ∈ cocyclesOn (A ∪ ⋃ j, B j) 2) {α : singularCochain X ℚ 1}
    (hα : IsVanishingOn (Φ - singularCoboundary ℚ X ℚ 1 α) A)
    {β : Fin 3 → singularCochain X ℚ 1}
    (hβ : ∀ j, IsVanishingOn (Φ - singularCoboundary ℚ X ℚ 1 (β j)) (B j))
    (hdiff : ∀ j, α - β j ∈ coboundariesOn (A ∩ B j) 1) :
    Φ ∈ coboundariesOn (A ∪ ⋃ j, B j) 2 := by
  choose u hu using fun j => mem_coboundariesOn_succ.1 (hdiff j)
  suffices ∀ T : Finset (Fin 3), ∃ c, IsVanishingOn (Φ - singularCoboundary ℚ X ℚ 1 c)
      (A ∪ ⋃ j ∈ T, B j) ∧ IsVanishingOn (c - α) A by
    obtain ⟨c, hc, -⟩ := this Finset.univ
    exact mem_coboundariesOn_succ.2 ⟨c, hc.mono (by simp)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨α, by simpa using hα, by rw [sub_self]; exact isVanishingOn_zero _ _⟩
  | insert j T hj ih =>
    obtain ⟨c, hc, hca⟩ := ih
    have hopen : IsOpen (A ∪ ⋃ i ∈ T, B i) :=
      h.isOpen_centre.union (isOpen_biUnion fun i _ => h.isOpen_leg i)
    have hsub : (A ∪ ⋃ i ∈ T, B i) ∪ B j ⊆ A ∪ ⋃ i, B i :=
      union_subset (union_subset_union_right _ (iUnion₂_subset fun i _ => subset_iUnion B i))
        ((subset_iUnion B j).trans subset_union_right)
    obtain ⟨c', hc', hcc, -⟩ := exists_primitive_union (R := ℚ) hopen (h.isOpen_leg j)
      ((mem_cocyclesOn.1 hΦ).mono hsub) hc (b := β j + singularCoboundary ℚ X ℚ 0 (u j))
      (by rw [map_add, singularCoboundary_sq_apply, add_zero]; exact hβ j)
      (by
        intro σ hσ
        have hA : ∀ x ∈ (A ∪ ⋃ i ∈ T, B i) ∩ B j, x ∈ A ∩ B j := by
          rintro x ⟨hx, hxj⟩
          refine ⟨hx.resolve_right fun hx => ?_, hxj⟩
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
          exact disjoint_left.1 (h.disjoint_leg fun e : i = j => hj (e ▸ hi)) hxi hxj
        have h1 := hca σ fun s => (hA _ (hσ s)).1
        have h2 := hu j σ fun s => hA _ (hσ s)
        simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
        linarith)
    refine ⟨c', hc'.mono ?_, ?_⟩
    · rw [Finset.set_biUnion_insert, union_comm (B j), ← union_assoc]
    · have := (hcc.mono subset_union_left).add hca
      rwa [sub_add_sub_cancel] at this

/-- **Every class of degree two is a combination of the connecting classes**, with coefficients
the periods of the differences of the primitives. -/
theorem sub_sum_connecting_mem (h : IsStarCover A B Θ t) {ψ : singularCochain X ℚ 2}
    (hψ : ψ ∈ cocyclesOn (A ∪ ⋃ j, B j) 2) {α : singularCochain X ℚ 1}
    (hα : IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 α) A)
    {β : Fin 3 → singularCochain X ℚ 1}
    (hβ : ∀ j, IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 (β j)) (B j)) :
    ψ - ∑ i, t i (β i - α) • h.connecting i ∈ coboundariesOn (A ∪ ⋃ j, B j) 2 := by
  refine h.mem_coboundariesOn_star (α := α) (β := fun j => β j - t j (β j - α) • Θ)
    (Submodule.sub_mem _ hψ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (h.connecting_mem i))) ?_ (fun j => ?_) fun j => ?_
  · intro σ hσ
    have h1 := hα σ hσ
    have h2 := h.sum_connecting_isVanishingOn_centre (fun i => t i (β i - α)) σ hσ
    simp only [Pi.sub_apply] at h1 h2 ⊢
    linarith
  · intro σ hσ
    have h1 := hβ j σ hσ
    have h2 := h.sum_connecting_sub_isVanishingOn (fun i => t i (β i - α)) j σ hσ
    rw [map_sub]
    simp only [Pi.sub_apply] at h1 h2 ⊢
    linarith
  · have hc : α - β j ∈ cocyclesOn (A ∩ B j) 1 := by
      intro σ hσ
      have h1 := hα σ fun s => (hσ s).1
      have h2 := hβ j σ fun s => (hσ s).2
      rw [map_sub]
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith
    convert h.region_one j _ hc using 1
    rw [← neg_sub (β j) α, map_neg, neg_smul, sub_neg_eq_add]
    abel

/-- **The sum of the three connecting classes vanishes.** -/
theorem sum_connecting_mem (h : IsStarCover A B Θ t) :
    ∑ i, h.connecting i ∈ coboundariesOn (A ∪ ⋃ j, B j) 2 := by
  refine h.mem_coboundariesOn_star (α := Θ) (β := fun _ => Θ)
    (Submodule.sum_mem _ fun i _ => h.connecting_mem i) ?_ (fun j => ?_) fun j => ?_
  · intro σ hσ
    have h1 := h.sum_connecting_isVanishingOn_centre 1 σ hσ
    have h2 := h.circle_mem σ hσ
    simp only [Pi.one_apply, one_smul] at h1
    rw [Pi.sub_apply, h1, h2, sub_zero]
  · simpa using h.sum_connecting_sub_isVanishingOn 1 j
  · rw [sub_self]
    exact Submodule.zero_mem _

/-- **It is the only relation.** -/
theorem eq_of_sum_connecting_mem (h : IsStarCover A B Θ t) {a : Fin 3 → ℚ}
    (ha : ∑ i, a i • h.connecting i ∈ coboundariesOn (A ∪ ⋃ j, B j) 2) (i j : Fin 3) :
    a i = a j := by
  obtain ⟨η, hη⟩ := mem_coboundariesOn_succ.1 ha
  have hA : η ∈ cocyclesOn A 1 := fun σ hσ => by
    have h1 := hη σ fun s => Or.inl (hσ s)
    have h2 := h.sum_connecting_isVanishingOn_centre a σ hσ
    simp only [Pi.sub_apply] at h1
    linarith
  have hB : ∀ k, t k η = a k := fun k => by
    have hc : η - a k • Θ ∈ cocyclesOn (B k) 1 := fun σ hσ => by
      have h1 := hη σ fun s => Or.inr (mem_iUnion.2 ⟨k, hσ s⟩)
      have h2 := h.sum_connecting_sub_isVanishingOn a k σ hσ
      rw [map_sub]
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith
    have h0 := h.period_leg k _ hc
    rw [map_sub, map_smul, h.period_circle, smul_eq_mul, mul_one] at h0
    linarith
  rw [← hB i, ← hB j]
  exact h.period_centre η hA i j

end IsStarCover

end CassonGordon
