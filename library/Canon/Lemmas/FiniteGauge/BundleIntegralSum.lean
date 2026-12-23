/-
Flat bundles on a disjoint union.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.Covering.TransportGluing

/-!
# Flat bundles on a disjoint union

A path of a disjoint union `X ⊕ Y` stays in one summand, so a path transport on `X ⊕ Y` is a
pair of path transports, on `X` and on `Y`, and a gauge transformation of `X ⊕ Y` is a pair of
gauge transformations.  Hence the gauge classes of the path transports of `X ⊕ Y` are the pairs
of gauge classes, the automorphism group of a pair is the product of the automorphism groups,
and the integral over the flat bundles on `X ⊕ Y` of a product of a function of the restriction
to `X` and a function of the restriction to `Y` is the product of the two integrals.

## Main results

* `PathTransport.sum ρ₁ ρ₂`: the path transport on `X ⊕ Y` that restricts to `ρ₁` and `ρ₂`.
* `FiniteGauge.existsUnique_pathTransport_sum`: it is the only path transport with these
  restrictions.
* `FiniteGauge.bundleIntegral_sum`: the integral over the bundles on a disjoint union of a
  product of two functions is the product of the integrals.
-/

open Set

universe u v

noncomputable section

namespace Path

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path of a disjoint union that starts in the first summand stays in the first summand. -/
theorem mem_range_inl {x : X} {b : X ⊕ Y} (γ : Path (Sum.inl x) b)
    (t : unitInterval) : γ t ∈ range (Sum.inl : X → X ⊕ Y) :=
  (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inl
    ⟨Sum.inl x, ⟨0, γ.source⟩, mem_range_self x⟩ (mem_range_self t)

/-- A path of a disjoint union that starts in the second summand stays in the second
summand. -/
theorem mem_range_inr {y : Y} {b : X ⊕ Y} (γ : Path (Sum.inr y) b)
    (t : unitInterval) : γ t ∈ range (Sum.inr : Y → X ⊕ Y) :=
  (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inr
    ⟨Sum.inr y, ⟨0, γ.source⟩, mem_range_self y⟩ (mem_range_self t)

end Path

namespace PathTransport

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {G : Type v} [Group G]

/-- The map of a disjoint union onto its first summand which is the identity there and sends
the second summand to the point `x`. -/
def retractInl (x : X) : C(X ⊕ Y, X) :=
  ⟨Sum.elim id fun _ => x, continuous_id.sumElim continuous_const⟩

/-- The map of a disjoint union onto its second summand which is the identity there and sends
the first summand to the point `y`. -/
def retractInr (y : Y) : C(X ⊕ Y, Y) :=
  ⟨Sum.elim (fun _ => y) id, continuous_const.sumElim continuous_id⟩

/-- The path transport on a disjoint union whose restrictions to the two summands are two
given path transports: a path, which lies in one summand, has the transport of the same path
of the summand. -/
def sum (ρ₁ : PathTransport X G) (ρ₂ : PathTransport Y G) : PathTransport (X ⊕ Y) G where
  toFun {a _} γ :=
    match a, γ with
    | Sum.inl x, γ => ρ₁.toFun (γ.map (retractInl x).continuous)
    | Sum.inr y, γ => ρ₂.toFun (γ.map (retractInr y).continuous)
  map_trans {a b c} γ γ' := by
    rcases a with x | y
    · obtain ⟨x', rfl⟩ : b ∈ range (Sum.inl : X → X ⊕ Y) := γ.target ▸ γ.mem_range_inl 1
      change ρ₁.toFun ((γ.trans γ').map (retractInl x).continuous) =
        ρ₁.toFun (γ.map (retractInl x).continuous) * ρ₁.toFun (γ'.map (retractInl x').continuous)
      rw [Path.map_trans, ρ₁.map_trans]
      refine congrArg _ (ρ₁.toFun_congr _ _ fun t => ?_)
      obtain ⟨z, hz⟩ := γ'.mem_range_inl t
      change retractInl x (γ' t) = retractInl x' (γ' t)
      rw [← hz]
      rfl
    · obtain ⟨y', rfl⟩ : b ∈ range (Sum.inr : Y → X ⊕ Y) := γ.target ▸ γ.mem_range_inr 1
      change ρ₂.toFun ((γ.trans γ').map (retractInr y).continuous) =
        ρ₂.toFun (γ.map (retractInr y).continuous) * ρ₂.toFun (γ'.map (retractInr y').continuous)
      rw [Path.map_trans, ρ₂.map_trans]
      refine congrArg _ (ρ₂.toFun_congr _ _ fun t => ?_)
      obtain ⟨z, hz⟩ := γ'.mem_range_inr t
      change retractInr y (γ' t) = retractInr y' (γ' t)
      rw [← hz]
      rfl
  map_homotopic {a b γ γ'} h := by
    rcases a with x | y
    · exact ρ₁.map_homotopic (h.map (retractInl x))
    · exact ρ₂.map_homotopic (h.map (retractInr y))

/-- The restriction of `PathTransport.sum ρ₁ ρ₂` to the first summand is `ρ₁`. -/
theorem sum_comap_inl (ρ₁ : PathTransport X G) (ρ₂ : PathTransport Y G) :
    (sum ρ₁ ρ₂).comap ⟨Sum.inl, continuous_inl⟩ = ρ₁ :=
  ext' fun _ => ρ₁.toFun_congr _ _ fun _ => rfl

/-- The restriction of `PathTransport.sum ρ₁ ρ₂` to the second summand is `ρ₂`. -/
theorem sum_comap_inr (ρ₁ : PathTransport X G) (ρ₂ : PathTransport Y G) :
    (sum ρ₁ ρ₂).comap ⟨Sum.inr, continuous_inr⟩ = ρ₂ :=
  ext' fun _ => ρ₂.toFun_congr _ _ fun _ => rfl

/-- A path transport on a disjoint union is determined by its restrictions to the summands. -/
theorem eq_sum_comap (ρ : PathTransport (X ⊕ Y) G) :
    ρ = sum (ρ.comap ⟨Sum.inl, continuous_inl⟩) (ρ.comap ⟨Sum.inr, continuous_inr⟩) := by
  refine ext' fun {a b} γ => ?_
  rcases a with x | y
  · refine ρ.toFun_congr _ _ fun t => ?_
    obtain ⟨z, hz⟩ := γ.mem_range_inl t
    change γ t = Sum.inl (retractInl x (γ t))
    rw [← hz]
    rfl
  · refine ρ.toFun_congr _ _ fun t => ?_
    obtain ⟨z, hz⟩ := γ.mem_range_inr t
    change γ t = Sum.inr (retractInr y (γ t))
    rw [← hz]
    rfl

/-- The gauge transform of `PathTransport.sum ρ₁ ρ₂` by a function on the disjoint union is the
sum of the gauge transforms by the restrictions of the function. -/
theorem sum_gauge (ρ₁ : PathTransport X G) (ρ₂ : PathTransport Y G) (k : X ⊕ Y → G) :
    (sum ρ₁ ρ₂).gauge k = sum (ρ₁.gauge (k ∘ Sum.inl)) (ρ₂.gauge (k ∘ Sum.inr)) := by
  rw [eq_sum_comap ((sum ρ₁ ρ₂).gauge k), comap_gauge, comap_gauge, sum_comap_inl, sum_comap_inr]
  rfl

/-- Two sums of path transports are equal only if the summands are. -/
theorem sum_eq_sum_iff {ρ₁ ρ₁' : PathTransport X G} {ρ₂ ρ₂' : PathTransport Y G} :
    sum ρ₁ ρ₂ = sum ρ₁' ρ₂' ↔ ρ₁ = ρ₁' ∧ ρ₂ = ρ₂' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · rw [← sum_comap_inl ρ₁ ρ₂, h, sum_comap_inl]
  · rw [← sum_comap_inr ρ₁ ρ₂, h, sum_comap_inr]

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G]

/-- A path transport on a disjoint union is a pair of path transports: two path transports on
the summands are the restrictions of exactly one path transport on the disjoint union. -/
theorem existsUnique_pathTransport_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ₁ : PathTransport X G) (ρ₂ : PathTransport Y G) :
    ∃! ρ : PathTransport (X ⊕ Y) G, ρ.comap ⟨Sum.inl, continuous_inl⟩ = ρ₁ ∧
      ρ.comap ⟨Sum.inr, continuous_inr⟩ = ρ₂ :=
  ⟨PathTransport.sum ρ₁ ρ₂, ⟨PathTransport.sum_comap_inl ρ₁ ρ₂, PathTransport.sum_comap_inr ρ₁ ρ₂⟩,
    fun ρ h => by rw [ρ.eq_sum_comap, h.1, h.2]⟩

/-- A function on a disjoint union is `1` on the union of the images of two sets exactly when
its restrictions are `1` on the two sets. -/
theorem forall_mem_image_union_iff {X Y : Type*} (B₁ : Set X) (B₂ : Set Y) (k : X ⊕ Y → G) :
    (∀ z ∈ Sum.inl '' B₁ ∪ Sum.inr '' B₂, k z = 1) ↔
      (∀ x ∈ B₁, k (Sum.inl x) = 1) ∧ ∀ y ∈ B₂, k (Sum.inr y) = 1 := by
  refine ⟨fun h => ⟨fun x hx => h _ (Or.inl (mem_image_of_mem _ hx)),
    fun y hy => h _ (Or.inr (mem_image_of_mem _ hy))⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact h₁ x hx
  · exact h₂ y hy

section Sum

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The path transports on a disjoint union whose restrictions to the summands lie in two given
sets. -/
def sumSet (C₁ : Set (PathTransport X G)) (C₂ : Set (PathTransport Y G)) :
    Set (PathTransport (X ⊕ Y) G) :=
  {ρ | ρ.comap ⟨Sum.inl, continuous_inl⟩ ∈ C₁ ∧ ρ.comap ⟨Sum.inr, continuous_inr⟩ ∈ C₂}

/-- The sum of two path transports of two sets lies in the set of the sums. -/
theorem sum_mem_sumSet {C₁ : Set (PathTransport X G)} {C₂ : Set (PathTransport Y G)}
    {ρ₁ : PathTransport X G} {ρ₂ : PathTransport Y G} (h₁ : ρ₁ ∈ C₁) (h₂ : ρ₂ ∈ C₂) :
    PathTransport.sum ρ₁ ρ₂ ∈ sumSet C₁ C₂ := by
  refine ⟨?_, ?_⟩
  · rw [PathTransport.sum_comap_inl]
    exact h₁
  · rw [PathTransport.sum_comap_inr]
    exact h₂

/-- The gauge classes of the path transports on a disjoint union are the pairs of gauge classes
of path transports on the summands. -/
def quotientSumEquiv (B₁ : Set X) (B₂ : Set Y) (C₁ : Set (PathTransport X G))
    (C₂ : Set (PathTransport Y G)) :
    Quotient (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂)) ≃
      Quotient (gaugeSetoid B₁ C₁) × Quotient (gaugeSetoid B₂ C₂) where
  toFun := Quotient.lift
    (fun ρ : sumSet C₁ C₂ =>
      ((Quotient.mk (gaugeSetoid B₁ C₁) ⟨ρ.1.comap ⟨Sum.inl, continuous_inl⟩, ρ.2.1⟩,
        Quotient.mk (gaugeSetoid B₂ C₂) ⟨ρ.1.comap ⟨Sum.inr, continuous_inr⟩, ρ.2.2⟩) :
        Quotient (gaugeSetoid B₁ C₁) × Quotient (gaugeSetoid B₂ C₂)))
    (by
      rintro ρ ρ' ⟨k, hk, h⟩
      rw [forall_mem_image_union_iff] at hk
      refine Prod.ext (Quotient.sound ⟨k ∘ Sum.inl, hk.1, ?_⟩)
        (Quotient.sound ⟨k ∘ Sum.inr, hk.2, ?_⟩)
      · change ρ'.1.comap ⟨Sum.inl, continuous_inl⟩ = _
        rw [h, PathTransport.comap_gauge]
        rfl
      · change ρ'.1.comap ⟨Sum.inr, continuous_inr⟩ = _
        rw [h, PathTransport.comap_gauge]
        rfl)
  invFun p := Quotient.liftOn₂ p.1 p.2
    (fun ρ₁ ρ₂ => Quotient.mk (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂))
      ⟨PathTransport.sum ρ₁.1 ρ₂.1, sum_mem_sumSet ρ₁.2 ρ₂.2⟩)
    (by
      rintro ρ₁ ρ₂ ρ₁' ρ₂' ⟨k₁, hk₁, h₁⟩ ⟨k₂, hk₂, h₂⟩
      refine Quotient.sound ⟨Sum.elim k₁ k₂, ?_, ?_⟩
      · rw [forall_mem_image_union_iff]
        exact ⟨hk₁, hk₂⟩
      · change PathTransport.sum ρ₁'.1 ρ₂'.1 = (PathTransport.sum ρ₁.1 ρ₂.1).gauge _
        rw [PathTransport.sum_gauge, h₁, h₂]
        rfl)
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | _ ρ =>
      exact congrArg (Quotient.mk (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂)))
        (Subtype.ext ρ.1.eq_sum_comap.symm)
  right_inv := by
    rintro ⟨c₁, c₂⟩
    induction c₁ using Quotient.inductionOn with
    | _ ρ₁ =>
      induction c₂ using Quotient.inductionOn with
      | _ ρ₂ =>
        refine Prod.ext ?_ ?_
        · exact congrArg (Quotient.mk (gaugeSetoid B₁ C₁))
            (Subtype.ext (PathTransport.sum_comap_inl ρ₁.1 ρ₂.1))
        · exact congrArg (Quotient.mk (gaugeSetoid B₂ C₂))
            (Subtype.ext (PathTransport.sum_comap_inr ρ₁.1 ρ₂.1))

/-- The inverse of `quotientSumEquiv` on a pair of classes of two path transports is the class
of their sum. -/
theorem quotientSumEquiv_symm_mk (B₁ : Set X) (B₂ : Set Y) (C₁ : Set (PathTransport X G))
    (C₂ : Set (PathTransport Y G)) (ρ₁ : C₁) (ρ₂ : C₂) :
    (quotientSumEquiv B₁ B₂ C₁ C₂).symm
        (Quotient.mk (gaugeSetoid B₁ C₁) ρ₁, Quotient.mk (gaugeSetoid B₂ C₂) ρ₂) =
      Quotient.mk (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂))
        ⟨PathTransport.sum ρ₁.1 ρ₂.1, sum_mem_sumSet ρ₁.2 ρ₂.2⟩ :=
  rfl

/-- The gauge transformations of a disjoint union, `1` on the union of the images of two sets,
that leave the sum of two path transports unchanged are the pairs of such gauge transformations
of the summands. -/
def stabilizerSumEquiv (B₁ : Set X) (B₂ : Set Y) (ρ₁ : PathTransport X G)
    (ρ₂ : PathTransport Y G) :
    {k : X ⊕ Y → G // (∀ z ∈ Sum.inl '' B₁ ∪ Sum.inr '' B₂, k z = 1) ∧
        (PathTransport.sum ρ₁ ρ₂).gauge k = PathTransport.sum ρ₁ ρ₂} ≃
      {k : X → G // (∀ x ∈ B₁, k x = 1) ∧ ρ₁.gauge k = ρ₁} ×
        {k : Y → G // (∀ y ∈ B₂, k y = 1) ∧ ρ₂.gauge k = ρ₂} where
  toFun k :=
    (⟨k.1 ∘ Sum.inl, ((forall_mem_image_union_iff B₁ B₂ k.1).1 k.2.1).1,
        (PathTransport.sum_eq_sum_iff.1 ((PathTransport.sum_gauge ρ₁ ρ₂ k.1).symm.trans k.2.2)).1⟩,
      ⟨k.1 ∘ Sum.inr, ((forall_mem_image_union_iff B₁ B₂ k.1).1 k.2.1).2,
        (PathTransport.sum_eq_sum_iff.1 ((PathTransport.sum_gauge ρ₁ ρ₂ k.1).symm.trans k.2.2)).2⟩)
  invFun p :=
    ⟨Sum.elim p.1.1 p.2.1, (forall_mem_image_union_iff B₁ B₂ _).2 ⟨p.1.2.1, p.2.2.1⟩, by
      rw [PathTransport.sum_gauge, Sum.elim_comp_inl, Sum.elim_comp_inr, p.1.2.2, p.2.2.2]⟩
  left_inv k := Subtype.ext (Sum.elim_comp_inl_inr k.1)
  right_inv p := Prod.ext (Subtype.ext (Sum.elim_comp_inl p.1.1 p.2.1))
    (Subtype.ext (Sum.elim_comp_inr p.1.1 p.2.1))

/-- The integral over the bundles on a disjoint union of a product of two functions, of the
restriction to the first and to the second summand, is the product of the integrals. -/
theorem bundleIntegral_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B₁ : Set X) (B₂ : Set Y) (C₁ : Set (PathTransport X G)) (C₂ : Set (PathTransport Y G))
    (F₁ : PathTransport X G → ℂ) (F₂ : PathTransport Y G → ℂ)
    (hF₁ : ∀ (ρ : PathTransport X G) (k : X → G), ρ ∈ C₁ → ρ.gauge k ∈ C₁ →
      (∀ x ∈ B₁, k x = 1) → F₁ (ρ.gauge k) = F₁ ρ)
    (hF₂ : ∀ (ρ : PathTransport Y G) (k : Y → G), ρ ∈ C₂ → ρ.gauge k ∈ C₂ →
      (∀ x ∈ B₂, k x = 1) → F₂ (ρ.gauge k) = F₂ ρ)
    (h₁ : Finite (Quotient (gaugeSetoid B₁ C₁))) (h₂ : Finite (Quotient (gaugeSetoid B₂ C₂))) :
    bundleIntegral (Sum.inl '' B₁ ∪ Sum.inr '' B₂)
        {ρ : PathTransport (X ⊕ Y) G | ρ.comap ⟨Sum.inl, continuous_inl⟩ ∈ C₁ ∧
          ρ.comap ⟨Sum.inr, continuous_inr⟩ ∈ C₂}
        (fun ρ => F₁ (ρ.comap ⟨Sum.inl, continuous_inl⟩) * F₂ (ρ.comap ⟨Sum.inr, continuous_inr⟩)) =
      bundleIntegral B₁ C₁ F₁ * bundleIntegral B₂ C₂ F₂ := by
  classical
  set e := quotientSumEquiv B₁ B₂ C₁ C₂ with he
  -- the integrand on the disjoint union is gauge invariant
  have hF : ∀ (ρ : PathTransport (X ⊕ Y) G) (k : X ⊕ Y → G), ρ ∈ sumSet C₁ C₂ →
      ρ.gauge k ∈ sumSet C₁ C₂ → (∀ z ∈ Sum.inl '' B₁ ∪ Sum.inr '' B₂, k z = 1) →
      F₁ ((ρ.gauge k).comap ⟨Sum.inl, continuous_inl⟩) *
          F₂ ((ρ.gauge k).comap ⟨Sum.inr, continuous_inr⟩) =
        F₁ (ρ.comap ⟨Sum.inl, continuous_inl⟩) * F₂ (ρ.comap ⟨Sum.inr, continuous_inr⟩) := by
    intro ρ k hρ hρk hk
    rw [forall_mem_image_union_iff] at hk
    have e₁ := hF₁ (ρ.comap ⟨Sum.inl, continuous_inl⟩) (k ∘ Sum.inl) hρ.1 hρk.1 hk.1
    have e₂ := hF₂ (ρ.comap ⟨Sum.inr, continuous_inr⟩) (k ∘ Sum.inr) hρ.2 hρk.2 hk.2
    rw [PathTransport.comap_gauge, PathTransport.comap_gauge]
    exact congrArg₂ (· * ·) e₁ e₂
  -- representatives of the classes: the sums of the chosen representatives on the summands
  let r : Quotient (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂)) → sumSet C₁ C₂ :=
    fun c => ⟨PathTransport.sum (e c).1.out.1 (e c).2.out.1,
      sum_mem_sumSet (e c).1.out.2 (e c).2.out.2⟩
  have hr : ∀ c, Quotient.mk (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂)) (r c) =
      c := by
    intro c
    rw [← quotientSumEquiv_symm_mk B₁ B₂ C₁ C₂ (e c).1.out (e c).2.out, Quotient.out_eq,
      Quotient.out_eq]
    exact e.symm_apply_apply c
  change bundleIntegral (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂) _ = _
  rw [bundleIntegral_eq_finsum_of_rep _ _ _ hF r hr]
  -- the summand of a class is the product of the summands of its two classes
  let g₁ : Quotient (gaugeSetoid B₁ C₁) → ℂ := fun c =>
    F₁ c.out.1 / (Nat.card {k : X → G // (∀ x ∈ B₁, k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ)
  let g₂ : Quotient (gaugeSetoid B₂ C₂) → ℂ := fun c =>
    F₂ c.out.1 / (Nat.card {k : Y → G // (∀ x ∈ B₂, k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ)
  have hterm : ∀ c : Quotient (gaugeSetoid (Sum.inl '' B₁ ∪ Sum.inr '' B₂) (sumSet C₁ C₂)),
      (F₁ ((r c).1.comap ⟨Sum.inl, continuous_inl⟩) *
          F₂ ((r c).1.comap ⟨Sum.inr, continuous_inr⟩)) /
        (Nat.card {k : X ⊕ Y → G // (∀ z ∈ Sum.inl '' B₁ ∪ Sum.inr '' B₂, k z = 1) ∧
          (r c).1.gauge k = (r c).1} : ℂ) = (fun p : _ × _ => g₁ p.1 * g₂ p.2) (e c) := by
    intro c
    have hcard := Nat.card_congr (stabilizerSumEquiv B₁ B₂ (e c).1.out.1 (e c).2.out.1)
    rw [Nat.card_prod] at hcard
    change (F₁ ((PathTransport.sum (e c).1.out.1 (e c).2.out.1).comap ⟨Sum.inl, continuous_inl⟩) *
        F₂ ((PathTransport.sum (e c).1.out.1 (e c).2.out.1).comap ⟨Sum.inr, continuous_inr⟩)) /
      (Nat.card {k : X ⊕ Y → G // (∀ z ∈ Sum.inl '' B₁ ∪ Sum.inr '' B₂, k z = 1) ∧
        (PathTransport.sum (e c).1.out.1 (e c).2.out.1).gauge k =
          PathTransport.sum (e c).1.out.1 (e c).2.out.1} : ℂ) = g₁ (e c).1 * g₂ (e c).2
    rw [hcard, PathTransport.sum_comap_inl, PathTransport.sum_comap_inr, Nat.cast_mul,
      mul_div_mul_comm]
  rw [finsum_congr hterm, finsum_comp_equiv e (f := fun p : _ × _ => g₁ p.1 * g₂ p.2)]
  -- a finite sum over a product of a product is the product of the sums
  have : Fintype (Quotient (gaugeSetoid B₁ C₁)) := Fintype.ofFinite _
  have : Fintype (Quotient (gaugeSetoid B₂ C₂)) := Fintype.ofFinite _
  unfold bundleIntegral
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]

end Sum

end FiniteGauge
