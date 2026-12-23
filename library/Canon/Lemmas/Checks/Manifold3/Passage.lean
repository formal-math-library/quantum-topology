/-
Maps to the circle that pass once through `-1` along the lines of a collar.
-/
import Canon.Lemmas.Checks.DualSurface.Duality
import Canon.Lemmas.Checks.Manifold3.TurnClass

/-!
# Passages across a surface

Let a compact subset `S` have a two-sided collar.  For each open and closed part `C` of `S` there is
a map to the circle that is `1` off the collar of `C` and passes once through `-1` along each line
of this collar.  The product of these maps over a partition of `S` belongs to `S` itself, and `S` is
dual to its class.

## Main results

* `Checks.SurfaceDuality.exists_isPassage`: the map to the circle of a part of the surface.
* `Checks.SurfaceDuality.IsPassage.prod`: the product over a partition.
* `Checks.SurfaceDuality.IsPassage.isDualSurface`: the surface is dual to the class of the map.
* `Checks.SurfaceDuality.exists_isTwoSidedCollar_of_isDualSurface`: every dual surface arises so.
-/

open Set Topology unitInterval Real Checks.DualSurface

noncomputable section

namespace Checks.SurfaceDuality

variable {N : Type*} [TopologicalSpace N] {S : Set N} {c : ↥S × ℝ → N} {C : Set ↥S}

/-- The map to the circle passes once through `-1` along each line of the collar `c` over the part
`C` of the surface, and it is `1` off these lines. -/
structure IsPassage (c : ↥S × ℝ → N) (C : Set ↥S) (f : C(N, Circle)) : Prop where
  /-- The angle along the lines of the part. -/
  apply : ∀ s ∈ C, ∀ r, f (c (s, r)) = Circle.exp (π + 2 * arctan r)
  /-- The value off these lines. -/
  eq_one : ∀ x, x ∉ c '' (C ×ˢ univ) → f x = 1

/-- A two-sided collar restricts to the open parts of the surface. -/
theorem exists_isTwoSidedCollar_image (hc : IsTwoSidedCollar c) (hC : IsOpen C) :
    ∃ d : ↥(Subtype.val '' C : Set N) × ℝ → N, IsTwoSidedCollar d ∧
      ∀ s (hs : s ∈ C) r, d (⟨s, mem_image_of_mem _ hs⟩, r) = c (s, r) := by
  let e : ↥C ≃ₜ ↥(Subtype.val '' C : Set N) := IsEmbedding.subtypeVal.homeomorphImage C
  have he : ∀ s (hs : s ∈ C), e.symm ⟨s, mem_image_of_mem _ hs⟩ = ⟨s, hs⟩ := fun s hs =>
    e.symm_apply_eq.2 rfl
  refine ⟨fun p => c ((e.symm p.1 : ↥S), p.2), ⟨?_, ?_⟩, fun s hs r => ?_⟩
  · exact hc.isOpenEmbedding.comp ((hC.isOpenEmbedding_subtypeVal.comp
      e.symm.isOpenEmbedding).prodMap .id)
  · rintro ⟨_, s, hs, rfl⟩
    show c ((e.symm ⟨s, mem_image_of_mem _ hs⟩ : ↥S), 0) = _
    rw [he s hs, hc.apply_zero]
  · show c ((e.symm ⟨s, mem_image_of_mem _ hs⟩ : ↥S), r) = _
    rw [he s hs]

/-- A passage takes the value `-1` on its part of the surface alone. -/
theorem IsPassage.apply_ne {f : C(N, Circle)} (h : IsPassage c C f) (hc : IsTwoSidedCollar c)
    {x : N} (hx : x ∉ (Subtype.val '' C : Set N)) : f x ≠ Circle.exp π := by
  by_cases h' : x ∈ c '' (C ×ˢ univ)
  · obtain ⟨⟨s, r⟩, ⟨hs, -⟩, rfl⟩ := h'
    rw [h.apply s hs r]
    intro hr
    have h0 : r = 0 := (isOpenEmbedding_exp_arctan (a := π) two_pos le_rfl).injective
      (by simpa using hr)
    subst h0
    exact hx ⟨s, hs, (hc.apply_zero s).symm⟩
  · rw [h.eq_one x h']
    exact Circle.exp_pi_ne_one.symm

/-- Every open and closed part of a compact surface with a two-sided collar has a passage. -/
theorem exists_isPassage [T2Space N] (hS : IsCompact S) (hc : IsTwoSidedCollar c)
    (hC : IsClopen C) : ∃ f, IsPassage c C f := by
  obtain ⟨d, hd, hdc⟩ := exists_isTwoSidedCollar_image hc hC.isOpen
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS
  obtain ⟨f, hf, hf'⟩ := exists_collapse (hC.isClosed.isCompact.image continuous_subtype_val) hd
  refine ⟨.const N (Circle.exp π) * f, fun s hs r => ?_, fun x hx => ?_⟩
  · rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, ← hdc s hs r, hf, Circle.exp_add]
  · rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, hf', ← Circle.exp_add, ← two_mul,
      Circle.exp_two_pi]
    rintro ⟨⟨⟨_, s, hs, rfl⟩, r⟩, rfl⟩
    exact hx ⟨(s, r), ⟨hs, mem_univ _⟩, (hdc s hs r).symm⟩

/-- The product of the passages of the parts of a partition is a passage of the surface. -/
theorem IsPassage.prod {κ : Type*} [Fintype κ] {C : κ → Set ↥S} {f : κ → C(N, Circle)}
    (h : ∀ j, IsPassage c (C j) (f j)) (hc : IsTwoSidedCollar c)
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = univ) :
    IsPassage c univ (∏ j, f j) := by
  refine ⟨fun s _ r => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ s)
    rw [ContinuousMap.coe_prod, Finset.prod_apply, Finset.prod_eq_single j, (h j).apply s hj r]
    · intro i _ hij
      refine (h i).eq_one _ ?_
      rintro ⟨p, hp, he⟩
      obtain rfl := hc.isOpenEmbedding.injective he
      exact (hdisj hij).le_bot ⟨hp.1, hj⟩
    · exact fun hj => absurd (Finset.mem_univ j) hj
  · rw [ContinuousMap.coe_prod, Finset.prod_apply]
    refine Finset.prod_eq_one fun j _ => (h j).eq_one x ?_
    rintro ⟨p, -, he⟩
    exact hx ⟨p, ⟨mem_univ _, mem_univ _⟩, he⟩

/-- A two-sided collar may be turned over along some of the parts of the surface. -/
theorem isTwoSidedCollar_mul (hc : IsTwoSidedCollar c) {ε : ↥S → ℝ} (hε : Continuous ε)
    (h : ∀ s, ε s * ε s = 1) : IsTwoSidedCollar fun p => c (p.1, ε p.1 * p.2) := by
  have hinv : ∀ p : ↥S × ℝ, (p.1, ε p.1 * (ε p.1 * p.2)) = p := fun p =>
    Prod.ext rfl (by rw [← mul_assoc, h, one_mul])
  let e : ↥S × ℝ ≃ₜ ↥S × ℝ :=
    { toFun := fun p => (p.1, ε p.1 * p.2)
      invFun := fun p => (p.1, ε p.1 * p.2)
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨hc.isOpenEmbedding.comp e.isOpenEmbedding, fun s => ?_⟩
  rw [mul_zero, hc.apply_zero]

/-- Where the collar is turned over the inverse of the passage takes its place. -/
theorem IsPassage.zpow {f : C(N, Circle)} (h : IsPassage c C f) {ε : ↥S → ℝ} {e : ℤˣ}
    (he : ∀ s ∈ C, ε s = (e : ℤ)) :
    IsPassage (fun p => c (p.1, ε p.1 * p.2)) C (f ^ (e : ℤ)) := by
  have h1 : ∀ x, x ∉ (fun p : ↥S × ℝ => c (p.1, ε p.1 * p.2)) '' (C ×ˢ univ) → f x = 1 := by
    refine fun x hx => h.eq_one x ?_
    rintro ⟨⟨s, r⟩, hs, rfl⟩
    refine hx ⟨(s, ε s * r), ⟨hs.1, mem_univ _⟩, ?_⟩
    show c (s, ε s * (ε s * r)) = c (s, r)
    rw [← mul_assoc, he s hs.1]
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [Units.val_one, zpow_one]
    exact ⟨fun s hs r => by simp [he s hs, h.apply s hs], h1⟩
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]
    refine ⟨fun s hs r => ?_, fun x hx => ?_⟩
    · rw [ContinuousMap.inv_apply, he s hs, h.apply s hs, ← Circle.exp_neg, Circle.exp_eq_exp]
      refine ⟨-1, ?_⟩
      simp [arctan_neg]
      ring
    · rw [ContinuousMap.inv_apply, h1 x hx, inv_one]

/-- On a loop the passage of a surface counts the crossings. -/
theorem IsPassage.windingNumber_eq {f : C(N, Circle)} (h : IsPassage c univ f)
    (hc : IsTwoSidedCollar c) {x₀ y : N} (q : Path x₀ y) {p : Path y y} {n : ℤ}
    (hp : Crosses c p n) :
    Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((q.trans p).trans q.symm)))) = Multiplicative.ofAdd n := by
  refine hp.windingNumber_eq (a := π) (ψ := fun r => 2 * arctan r) (by fun_prop) (fun r hr => ?_)
    (fun r hr => ?_) (fun x hx => h.apply_ne hc ?_) (fun s r => h.apply s (mem_univ s) r) q
  · exact ⟨mul_pos two_pos (arctan_pos.2 hr), by linarith [arctan_lt_pi_div_two r]⟩
  · exact ⟨by linarith [neg_pi_div_two_lt_arctan r],
      mul_neg_of_pos_of_neg two_pos (arctan_lt_zero.2 hr)⟩
  · rwa [image_univ, Subtype.range_coe]

/-- A compact surface is dual to the class of its passage. -/
theorem IsPassage.isDualSurface [T2Space N] (hS : IsCompact S) {f : C(N, Circle)}
    (h : IsPassage c univ f) (hc : IsTwoSidedCollar c) {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) :
    Manifold3.IsDualSurface φ S :=
  isDualSurface_of_isDual hS
    ⟨c, hc, fun _ q _ _ hp => (hφ _).symm.trans (h.windingNumber_eq hc q hp)⟩

/-- A surface that is dual to a class has a two-sided collar whose passage induces the class. -/
theorem exists_isTwoSidedCollar_of_isDualSurface (hS : IsClosed S) {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : Manifold3.IsDualSurface φ S) :
    ∃ c : ↥S × ℝ → N, IsTwoSidedCollar c ∧ ∀ f, IsPassage c univ f →
      ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  obtain ⟨c, hc, hφ⟩ := isDual_of_isDualSurface h
  refine ⟨c, hc, fun f hf γ => ?_⟩
  choose b d hb hd hd' using exists_leg hc
  obtain ⟨q, n, hq, hγ⟩ := exists_crosses_of_legs hc hS d hb hd hd' γ
  have key : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((d x₀).trans q).trans (d x₀).symm)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hγ,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [key, hφ _ _ _ _ hq, hf.windingNumber_eq hc _ hq]

end Checks.SurfaceDuality
