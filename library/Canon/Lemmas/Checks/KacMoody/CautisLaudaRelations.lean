/-
The relations of Cautis, Lauda and Webster for the Kac–Moody 2-category.
-/
import Canon.Bicategory.Isomorphism
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.KacMoody.BubbleRescale

/-!
# The Kac–Moody 2-category in the normalisation of Cautis, Lauda and Webster

`KacMoody.U` has bubble parameters `c`, crossings that are cyclic and sideways crossings that are
inverse to each other.  Cautis and Lauda, and Webster after them, set every bubble of degree zero to
`1`; the two mates of a crossing and the mixed relations then carry the scalars `t i j`.  The two
2-categories are isomorphic: `η'_{i,λ}` is multiplied by `c λ i` and `ε'_{i,λ}` by its inverse.

## Main definitions

* `Checks.CautisLauda.rel`: the relations with bubbles of degree zero equal to `1`.
* `Checks.CautisLauda.Cat`: the 2-category that they present.
* `Checks.CautisLauda.functor`: the strict 2-functor from `KacMoody.U`.

## Main results

* `Checks.CautisLauda.isIsomorphism_functor`: it is an isomorphism of 2-categories.
-/

universe u v w

noncomputable section

open CategoryTheory KacMoody PresentedBicategory

namespace Checks.CautisLauda

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] (α : I → X)
  (h : I → X →+ ℤ)

/-- The relations beyond the quiver Hecke relations and the first duality, for the scalars `t`:

* the second duality, and dots are cyclic;
* the two mates of a crossing from `F_i F_j` to `F_j F_i` agree after division by `t i j` and
  `t j i`;
* bubbles of negative degree vanish and bubbles of degree zero are `1`;
* for `i ≠ j` the sideways crossings compose to `t j i` on `E_i F_j` and on `F_j E_i`;
* the extended `sl₂` relations, in which the inverse series of bubbles start with `1`. -/
def rel (t : I → I → kˣ) (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  {ρ |
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = x ∧
      ρ = gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [(-1, i)] (Gen.counit i) [] -
        gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, i)]) ∨
    (∃ i j, x = [(-1, i), (-1, j)] ∧ y = [(-1, j), (-1, i)] ∧
      ρ = (((t i j)⁻¹ : kˣ) : k) • (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.counit j) []) -
        (((t j i)⁻¹ : kˣ) : k) • (gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
          gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)])) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCW k α lam i m - 1) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < -h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = -h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCCW k α lam i m - 1) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (-1, j)] ∧ y = x ∧
      ρ = sigma k α lam i j * sigma' k α lam i j - algebraMap k _ (t j i : k)) ∨
    (∃ i j, i ≠ j ∧ x = [(-1, j), (1, i)] ∧ y = x ∧
      ρ = sigma' k α lam i j * sigma k α lam i j - algebraMap k _ (t j i : k)) ∨
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ Finset.range (1 - h i lam).toNat,
          gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
            whisk k [(1, i)] [] (cwBubble k α h 1 lam i f)) ∨
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h 1 (act α (1, i) lam) i g) *
            gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) ∨
    (∃ i, x = [(1, i), (-1, i)] ∧ y = x ∧
      ρ = 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h 1 lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) ∨
    (∃ i, x = [(-1, i), (1, i)] ∧ y = x ∧
      ρ = 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h 1 lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂))}

section Matches

variable {G : Type*} (a : G → kˣ)

/-- Up to units, the rescaling sends the relations `S` exactly to the relations `S'`. -/
def Matches (S S' : Set (PreCell k (Letter I) G)) : Prop :=
  (∀ ρ ∈ S, ∃ r : kˣ, ∃ ρ' ∈ S', rescale a ρ = (r : k) • ρ') ∧
    ∀ ρ' ∈ S', ∃ r : kˣ, ∃ ρ ∈ S, rescale a ρ = (r : k) • ρ'

variable {a}

/-- Two lists of relations match when their parts do. -/
theorem Matches.or {p p' q q' : PreCell k (Letter I) G → Prop} (hp : Matches a {ρ | p ρ} {ρ | p' ρ})
    (hq : Matches a {ρ | q ρ} {ρ | q' ρ}) : Matches a {ρ | p ρ ∨ q ρ} {ρ | p' ρ ∨ q' ρ} := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · rcases hρ with hρ | hρ
    · obtain ⟨r, ρ', h, e⟩ := hp.1 ρ hρ
      exact ⟨r, ρ', .inl h, e⟩
    · obtain ⟨r, ρ', h, e⟩ := hq.1 ρ hρ
      exact ⟨r, ρ', .inr h, e⟩
  · rcases hρ with hρ | hρ
    · obtain ⟨r, ρ', h, e⟩ := hp.2 ρ hρ
      exact ⟨r, ρ', .inl h, e⟩
    · obtain ⟨r, ρ', h, e⟩ := hq.2 ρ hρ
      exact ⟨r, ρ', .inr h, e⟩

/-- Relations with one parameter that go to multiples of others. -/
theorem Matches.one {ι : Type*} {x y : List (Letter I)} {X Y : ι → List (Letter I)}
    {f f' : ι → PreCell k (Letter I) G} (r : ι → kˣ)
    (hf : ∀ i, rescale a (f i) = (r i : k) • f' i) :
    Matches a {ρ | ∃ i, x = X i ∧ y = Y i ∧ ρ = f i} {ρ | ∃ i, x = X i ∧ y = Y i ∧ ρ = f' i} :=
  ⟨fun _ ⟨i, hx, hy, e⟩ => ⟨r i, f' i, ⟨i, hx, hy, rfl⟩, e ▸ hf i⟩,
    fun _ ⟨i, hx, hy, e⟩ => ⟨r i, f i, ⟨i, hx, hy, rfl⟩, e ▸ hf i⟩⟩

/-- Relations with two parameters that go to multiples of others. -/
theorem Matches.two {ι κ : Type*} {x y : List (Letter I)} {X Y : ι → κ → List (Letter I)}
    {f f' : ι → κ → PreCell k (Letter I) G} (r : ι → κ → kˣ)
    (hf : ∀ i j, rescale a (f i j) = (r i j : k) • f' i j) :
    Matches a {ρ | ∃ i j, x = X i j ∧ y = Y i j ∧ ρ = f i j}
      {ρ | ∃ i j, x = X i j ∧ y = Y i j ∧ ρ = f' i j} :=
  ⟨fun _ ⟨i, j, hx, hy, e⟩ => ⟨r i j, f' i j, ⟨i, j, hx, hy, rfl⟩, e ▸ hf i j⟩,
    fun _ ⟨i, j, hx, hy, e⟩ => ⟨r i j, f i j, ⟨i, j, hx, hy, rfl⟩, e ▸ hf i j⟩⟩

/-- Relations with two parameters under a condition that go to multiples of others. -/
theorem Matches.cond {ι κ : Type*} {p : ι → κ → Prop} {x y : List (Letter I)}
    {X Y : ι → κ → List (Letter I)} {f f' : ι → κ → PreCell k (Letter I) G} (r : ι → κ → kˣ)
    (hf : ∀ i j, p i j → rescale a (f i j) = (r i j : k) • f' i j) :
    Matches a {ρ | ∃ i j, p i j ∧ x = X i j ∧ y = Y i j ∧ ρ = f i j}
      {ρ | ∃ i j, p i j ∧ x = X i j ∧ y = Y i j ∧ ρ = f' i j} :=
  ⟨fun _ ⟨i, j, h, hx, hy, e⟩ => ⟨r i j, f' i j, ⟨i, j, h, hx, hy, rfl⟩, e ▸ hf i j h⟩,
    fun _ ⟨i, j, h, hx, hy, e⟩ => ⟨r i j, f i j, ⟨i, j, h, hx, hy, rfl⟩, e ▸ hf i j h⟩⟩

/-- The inverse units match the relations the other way. -/
theorem Matches.symm {S S' : Set (PreCell k (Letter I) G)} (hS : Matches a S S') :
    Matches (fun g => (a g)⁻¹) S' S := by
  have key {ρ ρ' : PreCell k (Letter I) G} {r : kˣ} (e : rescale a ρ = (r : k) • ρ') :
      rescale (fun g => (a g)⁻¹) ρ' = ((r⁻¹ : kˣ) : k) • ρ := by
    rw [← rescale_inv_rescale a ρ, e, map_smul, smul_smul, Units.inv_mul, one_smul]
  refine ⟨fun ρ' h => ?_, fun ρ h => ?_⟩
  · obtain ⟨r, ρ, hρ, e⟩ := hS.2 ρ' h
    exact ⟨r⁻¹, ρ, hρ, key e⟩
  · obtain ⟨r, ρ', hρ, e⟩ := hS.1 ρ h
    exact ⟨r⁻¹, ρ', hρ, key e⟩

end Matches

section Scale

variable {α h} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} {t : I → I → kˣ}

/-- The image of a unit `η'`. -/
theorem rescale_lunit (lam : X) (u v : List (Letter I)) (i : I) :
    rescale (bubbleScale c 1) (gen k α lam u (Gen.lunit i) v) =
      (c (wordAct (act α) v lam) i : k) • gen k α lam u (Gen.lunit i) v := by
  rw [rescale_bubbleScale_lunit, Pi.one_apply, Pi.one_apply, inv_one, mul_one]

/-- The image of a counit `ε'`. -/
theorem rescale_lcounit (lam : X) (u v : List (Letter I)) (i : I) :
    rescale (bubbleScale c 1) (gen k α lam u (Gen.lcounit i) v) =
      (((c (wordAct (act α) v lam) i)⁻¹ : kˣ) : k) • gen k α lam u (Gen.lcounit i) v := by
  rw [rescale_bubbleScale_lcounit, Pi.one_apply, Pi.one_apply, mul_one]

/-- A clockwise bubble is multiplied by its parameter. -/
theorem rescale_bubbleCW (lam : X) (i : I) (m : ℕ) :
    rescale (bubbleScale c 1) (bubbleCW k α lam i m) = (c lam i : k) • bubbleCW k α lam i m := by
  simp [bubbleCW, rescale_lunit, wordAct]

/-- A counterclockwise bubble is divided by its parameter. -/
theorem rescale_bubbleCCW (lam : X) (i : I) (m : ℕ) :
    rescale (bubbleScale c 1) (bubbleCCW k α lam i m) =
      (((c lam i)⁻¹ : kˣ) : k) • bubbleCCW k α lam i m := by
  simp [bubbleCCW, rescale_lcounit, wordAct]

/-- A clockwise bubble, real or fake, is multiplied by its parameter. -/
theorem rescale_cwBubble (lam : X) (i : I) (m : ℕ) :
    rescale (bubbleScale c 1) (cwBubble k α h c lam i m) =
      (c lam i : k) • cwBubble k α h 1 lam i m := by
  unfold cwBubble
  split_ifs
  · exact rescale_bubbleCW lam i _
  · rw [map_invSeries, funext fun b => rescale_bubbleCCW lam i (-h i lam - 1 + (b : ℕ)).toNat]
    exact invSeries_smul _ (by simp) _ _ _

/-- A counterclockwise bubble, real or fake, is divided by its parameter. -/
theorem rescale_ccwBubble (lam : X) (i : I) (m : ℕ) :
    rescale (bubbleScale c 1) (ccwBubble k α h c lam i m) =
      (((c lam i)⁻¹ : kˣ) : k) • ccwBubble k α h 1 lam i m := by
  unfold ccwBubble
  split_ifs
  · exact rescale_bubbleCCW lam i _
  · rw [map_invSeries, funext fun a => rescale_bubbleCW lam i (h i lam - 1 + (a : ℕ)).toNat,
      ← inv_inv (c lam i), inv_inv (c lam i)⁻¹]
    exact invSeries_smul _ (by simp) _ _ _

/-- The sideways crossing `σ` is fixed. -/
theorem rescale_sigma (lam : X) (i j : I) :
    rescale (bubbleScale c 1) (sigma k α lam i j : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
      sigma k α lam i j :=
  rescale_sigma_eq lam i j

variable (hc : ∀ mu i j, c (mu + α j) i = t i j * c mu i) (ht : ∀ i, t i i = 1)

include hc

omit ht in
/-- The parameters at a weight lowered by a simple root. -/
theorem sub_root (mu : X) (i j : I) : c (mu - α j) i = (t i j)⁻¹ * c mu i := by
  rw [eq_inv_mul_iff_mul_eq, ← hc, sub_add_cancel]

include ht

/-- The sideways crossing `σ'` is divided by a scalar. -/
theorem rescale_sigma' (lam : X) (i j : I) :
    rescale (bubbleScale c 1) (sigma' k α lam i j) =
      (((t j i)⁻¹ : kˣ) : k) • sigma' k α lam i j := by
  simp only [sigma', map_mul, rescale_bubbleScale_cross, rescale_lunit, rescale_lcounit,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul]
  congr 3
  simp [wordAct, hc, ht, sub_root hc, mul_right_comm]

/-- **The relations match.**  Dividing `η'` and multiplying `ε'` by the bubble parameters sends the
relations of `KacMoody.U` to multiples of the relations of Cautis and Lauda. -/
theorem matches_rel (lam : X) (x y : List (Letter I)) :
    Matches (bubbleScale c 1) (extendedRel k α h c lam x y) (rel α h t lam x y) := by
  refine .or (.one (fun _ => 1) fun i => ?_) <| .or (.one (fun _ => 1) fun i => ?_) <|
    .or (.one (fun _ => 1) fun i => ?_) <| .or (.two (fun i j => t i j) fun i j => ?_) <|
    .or (.cond (fun i _ => c lam i) fun i m _ => ?_) <|
    .or (.cond (fun i _ => c lam i) fun i m _ => ?_) <|
    .or (.cond (fun i _ => (c lam i)⁻¹) fun i m _ => ?_) <|
    .or (.cond (fun i _ => (c lam i)⁻¹) fun i m _ => ?_) <|
    .or (.cond (fun i j => (t j i)⁻¹) fun i j _ => ?_) <|
    .or (.cond (fun i j => (t j i)⁻¹) fun i j _ => ?_) <|
    .or (.one (fun i => c lam i) fun i => ?_) <| .or (.one (fun i => (c lam i)⁻¹) fun i => ?_) <|
    .or (.one (fun _ => 1) fun i => ?_) (.one (fun _ => 1) fun i => ?_)
  · simp [rescale_lunit, rescale_lcounit, wordAct, hc, ht, smul_smul]
  · simp [rescale_lunit, rescale_lcounit, wordAct, sub_root hc, ht, smul_smul]
  · simp [rescale_lunit, rescale_lcounit, wordAct, sub_root hc, ht, smul_smul]
  · simp only [map_sub, map_mul, rescale_bubbleScale_cross, rescale_bubbleScale_unit,
      rescale_bubbleScale_counit, rescale_lunit, rescale_lcounit, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← Units.val_mul, smul_sub, mul_inv_cancel, Units.val_one, one_smul]
    congr 3
    simp only [wordAct, List.foldr_cons, List.foldr_nil, act_one, act_neg_one, hc, ht, sub_root hc,
      inv_one, one_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right]
    rw [mul_right_comm (t j i)⁻¹, mul_comm _ (c lam j), inv_mul_cancel_left, mul_comm _ (t i j),
      mul_assoc, mul_comm _ (c lam i), inv_mul_cancel_left]
  · exact rescale_bubbleCW lam i m
  · simp [rescale_bubbleCW, smul_sub, Algebra.algebraMap_eq_smul_one]
  · exact rescale_bubbleCCW lam i m
  · simp [rescale_bubbleCCW, smul_sub, Algebra.algebraMap_eq_smul_one]
  · simp [rescale_sigma, rescale_sigma' hc ht, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul]
  · simp [rescale_sigma, rescale_sigma' hc ht, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul]
  · simp [rescale_lunit, rescale_cwBubble, rescale_whisk, Finset.smul_sum, smul_add, wordAct]
  · simp [rescale_lcounit, rescale_ccwBubble, rescale_whisk, Finset.smul_sum, smul_sub, wordAct,
      hc, ht]
  · simp [rescale_sigma, rescale_sigma' hc ht, rescale_lunit, rescale_ccwBubble, smul_smul, ht,
      wordAct]
  · simp [rescale_sigma, rescale_sigma' hc ht, rescale_lcounit, rescale_cwBubble, smul_smul, ht,
      wordAct]

end Scale

section Functor

variable {α h} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} {t : I → I → kˣ}

/-- The quiver Hecke relations and the first duality do not change. -/
theorem rescale_of_mem_coreRel {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ coreRel k α Q lam x y) :
    rescale (bubbleScale c 1) ρ = ρ := by
  rcases hρ with
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
    simp [KLRAlgebra.map_evalTwo, KLRAlgebra.map_divDiff]

/-- All relations match. -/
theorem matches_union (hc : ∀ mu i j, c (mu + α j) i = t i j * c mu i) (ht : ∀ i, t i i = 1)
    (lam : X) (x y : List (Letter I)) :
    Matches (bubbleScale c 1) (coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (coreRel k α Q lam x y ∪ rel α h t lam x y) :=
  .or (p := (· ∈ coreRel k α Q lam x y)) (p' := (· ∈ coreRel k α Q lam x y))
    ⟨fun ρ hρ => ⟨1, ρ, hρ, by rw [Units.val_one, one_smul, rescale_of_mem_coreRel hρ]⟩,
      fun ρ hρ => ⟨1, ρ, hρ, by rw [Units.val_one, one_smul, rescale_of_mem_coreRel hρ]⟩⟩
    (matches_rel hc ht lam x y)

/-- The strict 2-category with the relations of Cautis and Lauda for the scalars `t`. -/
abbrev Cat (α : I → X) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (t : I → I → kˣ) :=
  PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    fun lam x y => coreRel k α Q lam x y ∪ rel α h t lam x y

/-- The substitution that multiplies the generators by their units. -/
def scaled (r : Gen I X (LeftGen I X) → kˣ) (g : Gen I X (LeftGen I X)) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (r g : k) • FreeAlgebra.ι k ([], g, [])

omit [AddCommGroup X] in
/-- Substituting multiples of the generators is rescaling. -/
theorem subst_scaled (r : Gen I X (LeftGen I X) → kˣ)
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) : subst (scaled r) m = rescale r m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    subst (scaled r) = rescale r) m
  simp [scaled, whisk]

/-- A multiple of a generator is a span of diagrams between the words of the generator. -/
theorem scaled_mem_cells (r : Gen I X (LeftGen I X) → kˣ) (g : Gen I X (LeftGen I X)) :
    scaled r g ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (Gen.reg leftReg g) (Gen.dom leftDom g) (Gen.cod leftCod g) := by
  refine Submodule.smul_mem _ _ ?_
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact gen_dot_mem_cells lam [] i []
  · exact gen_cross_mem_cells lam [] i j []
  · exact gen_unit_mem_cells lam [] i []
  · exact gen_counit_mem_cells lam [] i []
  · exact gen_lunit_mem_cells lam [] i []
  · exact gen_lcounit_mem_cells lam [] i []

/-- Relations that match go to relations. -/
theorem subst_mem_ideal {r : Gen I X (LeftGen I X) → kˣ}
    {R R' : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
    (hR : ∀ lam x y, Matches r (R lam x y) (R' lam x y)) (lam : X) (x y : List (Letter I))
    (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (h : ρ ∈ R lam x y)
    (hρ : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    subst (scaled r) ρ ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R' lam x y := by
  obtain ⟨u, ρ', h', e⟩ := (hR lam x y).1 ρ h
  rw [subst_scaled, e]
  refine Submodule.smul_mem _ _ (mem_ideal_of_mem h' ?_)
  have := Submodule.smul_mem _ ((u⁻¹ : kˣ) : k) (rescale_mem_cells r hρ)
  rwa [e, smul_smul, Units.inv_mul, one_smul] at this

variable [hcQ : Fact (IsBubbleCompatible α h Q c)] (ht₁ : ∀ i, t i i = 1)
  (ht : ∀ i j, i ≠ j → (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat) = (t i j : k))

include hcQ ht₁ ht in
/-- Compatible bubble parameters change by the scalars `t` along the simple roots. -/
theorem add_root (mu : X) (i j : I) : c (mu + α j) i = t i j * c mu i := by
  rcases eq_or_ne i j with rfl | hij
  · rw [hcQ.out.1, ht₁, one_mul]
  · rw [Units.ext_iff, hcQ.out.2 mu i j hij, ht i j hij, Units.val_mul]

/-- The strict 2-functor from `KacMoody.U` that is the identity on objects and 1-morphisms and
multiplies `η'_{i,λ}` by `c λ i` and `ε'_{i,λ}` by its inverse. -/
def functor : StrictPseudofunctor (U k α h Q c) (Cat α h Q t) :=
  substFunctor (scaled (bubbleScale c 1)) (scaled_mem_cells _)
    (subst_mem_ideal (matches_union (add_root ht₁ ht) ht₁))

/-- **The normalisation of Cautis, Lauda and Webster.**  When the scalars `t i j` are the leading
coefficients of `Q i j`, the 2-category `KacMoody.U` is isomorphic to the one with bubbles of degree
zero equal to `1`. -/
theorem isIsomorphism_functor :
    StrictPseudofunctor.IsIsomorphism
      (functor ht₁ ht : StrictPseudofunctor (KacMoody.U k α h Q c) (Cat α h Q t)) := by
  refine substFunctor_isIsomorphism _ _ _ (scaled fun g => (bubbleScale c 1 g)⁻¹)
    (scaled_mem_cells _) (subst_mem_ideal fun lam x y =>
      (matches_union (add_root ht₁ ht) ht₁ lam x y).symm) (fun g => ?_) fun g => ?_
  · simp [scaled, smul_smul]
  · simp [scaled, smul_smul]

end Functor

end Checks.CautisLauda
