/-
Weights of pure braids with a deep factor.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.PureWeights

/-!
# Products with a deep factor

A product of weight `w` is deep when one of its factors `x - 1` has `x` in the second term of the
lower central series or deeper. Congruences of products of commutators are deep, and the deep
products are spanned, modulo higher weight, by products of brackets of bands one of which has
weight at least two.

## Main definitions

* `Canon.BraidGroup.deepWeight`: the span of the deep products.

## Main results

* `Canon.BraidGroup.deepWeight_le_span_bracketProducts`.
-/

noncomputable section

open MonoidAlgebra Canon.OhtsukiBrunnian

namespace Canon.BraidGroup

variable {m n r s w : ℕ}

/-- The span of the products of weight at least `w` with a factor `x - 1` of weight at least two. -/
def deepWeight (n w : ℕ) : Submodule ℚ (MonoidAlgebra ℚ (pureBraidGroup n)) :=
  Submodule.span ℚ {a | ∃ (w₁ r w₂ : ℕ) (A B : MonoidAlgebra ℚ (pureBraidGroup n))
    (g : pureBraidGroup n), A ∈ pureWeight n w₁ ∧ B ∈ pureWeight n w₂ ∧
      g ∈ Subgroup.lowerCentralSeries ⊤ r ∧ 2 ≤ r ∧ w ≤ w₁ + r + w₂ ∧
      A * (of ℚ _ g - 1) * B = a}

/-- The deep filtration decreases. -/
theorem deepWeight_antitone (n : ℕ) : Antitone (deepWeight n) := fun _ _ hab =>
  Submodule.span_mono fun _ ⟨w₁, r, w₂, A, B, g, hA, hB, hg, hr, hw, h⟩ =>
    ⟨w₁, r, w₂, A, B, g, hA, hB, hg, hr, hab.trans hw, h⟩

/-- A deep product of weight `w` has weight `w`. -/
theorem deepWeight_le_pureWeight (n w : ℕ) : deepWeight n w ≤ pureWeight n w := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w₁, r, w₂, A, B, g, hA, hB, hg, hr, hw, rfl⟩
  exact pureWeight_antitone n hw (mul_mem_pureWeight
    (mul_mem_pureWeight hA (of_sub_one_mem_pureWeight (by omega) hg)) hB)

/-- A product with a deep second factor is deep, the weights adding. -/
theorem mul_mem_deepWeight_left {a b : MonoidAlgebra ℚ (pureBraidGroup n)}
    (ha : a ∈ pureWeight n r) (hb : b ∈ deepWeight n s) : a * b ∈ deepWeight n (r + s) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨w₁, q, w₂, A, B, g, hA, hB, hg, hq, hw, rfl⟩ := hb
    exact Submodule.subset_span ⟨r + w₁, q, w₂, a * A, B, g, mul_mem_pureWeight ha hA, hB, hg, hq,
      by omega, by simp only [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- A product with a deep first factor is deep, the weights adding. -/
theorem mul_mem_deepWeight_right {a b : MonoidAlgebra ℚ (pureBraidGroup n)}
    (ha : a ∈ deepWeight n r) (hb : b ∈ pureWeight n s) : a * b ∈ deepWeight n (r + s) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w₁, q, w₂, A, B, g, hA, hB, hg, hq, hw, rfl⟩ := ha
    exact Submodule.subset_span ⟨w₁, q, w₂ + s, A, B * b, g, hA, mul_mem_pureWeight hB hb, hg, hq,
      by omega, by simp only [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- For `x` in the term `r ≥ 2` of the lower central series, `x - 1` is deep of weight `r`. -/
theorem of_sub_one_mem_deepWeight {x : pureBraidGroup n} (hr : 2 ≤ r)
    (hx : x ∈ Subgroup.lowerCentralSeries ⊤ r) : of ℚ _ x - 1 ∈ deepWeight n r :=
  Submodule.subset_span ⟨0, r, 0, 1, 1, x, one_mem_pureWeight n, one_mem_pureWeight n, hx, hr,
    by omega, by rw [one_mul, mul_one]⟩

/-- Homomorphisms of pure braid groups keep the deep products. -/
theorem mapDomain_mem_deepWeight (f : pureBraidGroup n →* pureBraidGroup m)
    {a : MonoidAlgebra ℚ (pureBraidGroup n)} (ha : a ∈ deepWeight n w) :
    mapDomainAlgHom ℚ ℚ f a ∈ deepWeight m w := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w₁, q, w₂, A, B, g, hA, hB, hg, hq, hw, rfl⟩ := ha
    exact Submodule.subset_span ⟨w₁, q, w₂, _, _, f g, mapDomain_mem_pureWeight f hA,
      mapDomain_mem_pureWeight f hB, map_mem_series f hg, hq, hw,
      by simp only [map_mul, map_sub, map_one, mapDomainAlgHom_of]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Congruent factors differ by a deep product. -/
theorem of_sub_of_mem_deepWeight {x y : pureBraidGroup n} (hr : 1 ≤ r)
    (hx : x ∈ Subgroup.lowerCentralSeries ⊤ 1)
    (h : y * x⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (r + 1)) :
    (of ℚ _ y - 1) - (of ℚ _ x - 1) ∈ deepWeight n (r + 1) := by
  rw [show (of ℚ _ y - 1) - (of ℚ _ x - 1) = (of ℚ _ (y * x⁻¹) - 1) * of ℚ _ x by
    rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right, sub_sub_sub_cancel_right]]
  exact mul_mem_deepWeight_right (s := 0) (of_sub_one_mem_deepWeight (by omega) h)
    (of_mem_pureWeight hx)

/-- Products with congruent factors differ by deep products. -/
theorem mul_sub_mul_mem_deepWeight {a a' b b' : MonoidAlgebra ℚ (pureBraidGroup n)}
    (ha : a ∈ pureWeight n r) (hb' : b' ∈ pureWeight n s) (haa : a' - a ∈ deepWeight n (r + 1))
    (hbb : b' - b ∈ deepWeight n (s + 1)) : a' * b' - a * b ∈ deepWeight n (r + s + 1) := by
  rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by noncomm_ring]
  have h₁ := mul_mem_deepWeight_right haa hb'
  have h₂ := mul_mem_deepWeight_left ha hbb
  rw [show r + 1 + s = r + s + 1 by omega] at h₁
  rw [← add_assoc] at h₂
  exact add_mem h₁ h₂

/-- The product along joined lists is the product of the products. -/
theorem entryProd_append (l₁ l₂ : List (BracketEntry n)) :
    entryProd (l₁ ++ l₂) = entryProd l₁ * entryProd l₂ := by
  simp [entryProd, augmentationProd_append]

/-- The product along a list with a first entry. -/
theorem entryProd_cons (e : BracketEntry n) (l : List (BracketEntry n)) :
    entryProd (e :: l) = (of ℚ _ e.2.2 - 1) * entryProd l := by
  simp [entryProd, augmentationProd_cons]

/-- The entries of two homomorphisms congruent on each give congruent products. -/
theorem entryProd_map_sub_mem (l : List (BracketEntry n)) (hl : ∀ e ∈ l, IsBracketEntry e)
    (f g : pureBraidGroup n →* pureBraidGroup m)
    (hfg : ∀ e ∈ l, f e.2.2 * (g e.2.2)⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (e.1 + 1)) :
    mapDomainAlgHom ℚ ℚ f (entryProd l) - mapDomainAlgHom ℚ ℚ g (entryProd l) ∈
      deepWeight m ((l.map Prod.fst).sum + 1) := by
  induction l with
  | nil => simp [entryProd, augmentationProd]
  | cons e l ih =>
    rw [List.forall_mem_cons] at hl hfg
    simp only [entryProd_cons, map_mul, map_sub, map_one, mapDomainAlgHom_of, List.map_cons,
      List.sum_cons]
    have h₁ := map_mem_series g hl.1.mem_series
    exact mul_sub_mul_mem_deepWeight (of_sub_one_mem_pureWeight hl.1.1 h₁)
      (mapDomain_mem_pureWeight f (entryProd_mem_pureWeight l hl.2))
      (of_sub_of_mem_deepWeight hl.1.1
        (Subgroup.lowerCentralSeries_antitone _ hl.1.1 h₁) hfg.1) (ih hl.2 hfg.2)

/-- A product with a bracket of weight at least two is deep. -/
theorem entryProd_mem_deepWeight {l : List (BracketEntry n)} (hl : ∀ e ∈ l, IsBracketEntry e)
    (h : ∃ e ∈ l, 2 ≤ e.1) : entryProd l ∈ deepWeight n (l.map Prod.fst).sum := by
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  rw [entryProd_append, entryProd_cons, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons]
  exact mul_mem_deepWeight_left (entryProd_mem_pureWeight l₁ fun x hx => hl x (by simp [hx]))
    (mul_mem_deepWeight_right (of_sub_one_mem_deepWeight hr (hl e he).mem_series)
      (entryProd_mem_pureWeight l₂ fun x hx => hl x (by simp [hx])))

/-- Modulo higher weight the deep products are spanned by products of brackets of bands one of
which has weight at least two. -/
theorem deepWeight_le_span_bracketProducts (n w : ℕ) :
    deepWeight n w ≤ Submodule.span ℚ {a | ∃ l : List (BracketEntry n),
      (∀ e ∈ l, IsBracketEntry e) ∧ (∃ e ∈ l, 2 ≤ e.1) ∧ (l.map Prod.fst).sum = w ∧
        entryProd l = a} ⊔ deepWeight n (w + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w₁, r, w₂, A, B, g, hA, hB, hg, hr, hw, rfl⟩
  rcases hw.eq_or_lt with rfl | hlt
  swap
  · exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨w₁, r, w₂, A, B, g, hA, hB, hg, hr, hlt, rfl⟩)
  set T := Submodule.span ℚ {a | ∃ l : List (BracketEntry n),
      (∀ e ∈ l, IsBracketEntry e) ∧ (∃ e ∈ l, 2 ≤ e.1) ∧
        (l.map Prod.fst).sum = w₁ + r + w₂ ∧ entryProd l = a} ⊔
    deepWeight n (w₁ + r + w₂ + 1)
  obtain ⟨A₀, hA₀, A₁, hA₁, rfl⟩ :=
    Submodule.mem_sup.1 (pureWeight_le_span_bracketProducts n w₁ hA)
  obtain ⟨B₀, hB₀, B₁, hB₁, rfl⟩ :=
    Submodule.mem_sup.1 (pureWeight_le_span_bracketProducts n w₂ hB)
  have hg' := of_sub_one_mem_deepWeight hr hg
  rw [add_mul, add_mul, mul_add (A₀ * _)]
  refine add_mem (add_mem ?_ (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
  swap
  · simpa [add_assoc] using mul_mem_deepWeight_right
      (mul_mem_deepWeight_left (span_bracketProducts_le n w₁ hA₀) hg') hB₁
  swap
  · refine deepWeight_antitone n ?_
      (mul_mem_deepWeight_right (mul_mem_deepWeight_left hA₁ hg') hB)
    omega
  clear hA₁ hB₁ hA hB
  induction hA₀ using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | mem A hA =>
  obtain ⟨l₁, hl₁, rfl, rfl⟩ := hA
  induction hB₀ using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | mem B hB =>
  obtain ⟨l₂, hl₂, rfl, rfl⟩ := hB
  have h1 := entryProd_mem_pureWeight l₁ hl₁
  have h2 := entryProd_mem_pureWeight l₂ hl₂
  refine bracketSpan_sub_one_mem (r := r) (by omega)
    (V := T.comap (LinearMap.mulRight ℚ (entryProd l₂) ∘ₗ LinearMap.mulLeft ℚ (entryProd l₁)))
    (fun e he her => ?_) (fun y hy => ?_) (fun a ha b hb => ?_)
    (series_le_bracketSpan closure_range_bandValue commutator_bandValue_mem r hg)
  · refine Submodule.mem_sup_left (Submodule.subset_span ⟨l₁ ++ e :: l₂, ?_, ⟨e, by simp,
      by omega⟩, by simp [her, add_assoc], by simp [entryProd_append, entryProd_cons, mul_assoc]⟩)
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl₁ x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [he, hl₂ x hx]
  · refine Submodule.mem_sup_right (deepWeight_antitone n ?_ (mul_mem_deepWeight_right
      (mul_mem_deepWeight_left h1 (of_sub_one_mem_deepWeight (r := r + 1) (by omega) hy)) h2))
    omega
  · refine Submodule.mem_sup_right (deepWeight_antitone n ?_ (mul_mem_deepWeight_right
      (mul_mem_deepWeight_left h1 (mul_mem_deepWeight_right (of_sub_one_mem_deepWeight hr ha)
        (of_sub_one_mem_pureWeight (show 1 ≤ r by omega) hb))) h2))
    omega

end Canon.BraidGroup

end
