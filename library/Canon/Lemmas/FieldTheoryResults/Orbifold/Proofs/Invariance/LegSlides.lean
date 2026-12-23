/-
Weighted balls from equal weights on the outer legs of both sides of a move.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedBall

/-!
# Exponents that slide to the outer legs

An outer triangle of a move misses one place `l` of the first side and one place `x` of the
second, so its line is a leg of the cell `l` on one side and of the cell `x` on the other.  The
power of an edge of that triangle may sit at this leg in both cells.  So a pattern has weighted
balls as soon as its identity is kept when a map is put on an outer line on both sides and holds
with `ψ²` on the inner edge.

## Main definitions

* `FieldTheoryResults.Orbifold.legFace l x`: the place of `x` in the cell that misses `l`.
* `FieldTheoryResults.Orbifold.slidCoupons`: coupons with a map put on an outer line.

## Main results

* `FieldTheoryResults.Orbifold.datumCoupon_add_leg`: the power of an edge at a leg.
* `FieldTheoryResults.Orbifold.hasWeightedBall_of_slide`: weighted balls.
-/

open Function Finset
open CategoryTheory MonoidalCategory DefectTQFT TensorCat

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- The place of `x` in the cell that misses `l`. -/
def legFace (l x : Fin 5) : Fin 4 :=
  ⟨if (x : ℕ) < l then min x 3 else x - 1, by split_ifs <;> omega⟩

/-- The edges of the triangle that misses `l` and `x` have the same places from both cells. -/
theorem succAbove_edge : ∀ l x : Fin 5, l ≠ x → ∀ a : Fin 3,
    l.succAbove (edgeStart (legFace l x) a) = x.succAbove (edgeStart (legFace x l) a) ∧
      l.succAbove (edgeEnd (legFace l x) a) = x.succAbove (edgeEnd (legFace x l) a) ∧
      edgeStart (legFace l x) a < edgeEnd (legFace l x) a := by
  decide

/-- Exponents give their shares additively. -/
theorem cellShare_add (e e' : Fin 4 → Fin 4 → ℕ) (l x y : Fin 5) :
    cellShare (e + e') l x y = cellShare e l x y + cellShare e' l x y := by
  simp only [cellShare, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

/-- The share of an exponent at one edge. -/
theorem cellShare_edgeExponent {i j : Fin 4} (h : i < j) (n : ℕ) (l x y : Fin 5) :
    cellShare (edgeExponent i j n) l x y =
      if l.succAbove i = x ∧ l.succAbove j = y then n else 0 := by
  rw [cellShare, Finset.sum_eq_single (i, j)]
  · simp [edgeExponent, h]
  · intro c _ hc
    refine ite_eq_right_iff.2 fun _ => ?_
    simp only [edgeExponent, ite_eq_right_iff]
    exact fun e => absurd (Prod.ext e.1 e.2) hc
  · simp

/-- Only the exponents at increasing pairs have shares. -/
theorem cellShare_congr {e e' : Fin 4 → Fin 4 → ℕ} (h : ∀ i j, i < j → e i j = e' i j)
    (l x y : Fin 5) : cellShare e l x y = cellShare e' l x y := by
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · exact h _ _ hc.1
  · rfl

/-- An edge of the triangle that misses `l` and `x`, with the power `n` in both cells. -/
def legExponents (l x : Fin 5) (a : Fin 3) (n : ℕ) : Fin 5 → Fin 4 → Fin 4 → ℕ :=
  Pi.single l (edgeExponent (edgeStart (legFace l x) a) (edgeEnd (legFace l x) a) n) +
    Pi.single x (edgeExponent (edgeStart (legFace x l) a) (edgeEnd (legFace x l) a) n)

/-- **Equal powers at an outer triangle keep exponents balanced.** -/
theorem IsBalanced.add_legExponents {P : Finset (Fin 5)} {m : Fin 5 → Fin 4 → Fin 4 → ℕ}
    (hm : IsBalanced P m) {l x : Fin 5} (hl : l ∈ P) (hx : x ∈ Pᶜ) (a : Fin 3) (n : ℕ) :
    IsBalanced P (m + legExponents l x a n) := by
  classical
  intro u v huv
  have hne : l ≠ x := fun h => Finset.mem_compl.1 hx (h ▸ hl)
  obtain ⟨e₁, e₂, e₃⟩ := succAbove_edge l x hne a
  have e₄ := (succAbove_edge x l hne.symm a).2.2
  set q : ℕ := if l.succAbove (edgeStart (legFace l x) a) = u ∧
    l.succAbove (edgeEnd (legFace l x) a) = v then n else 0 with hq
  have key : ∀ {R : Finset (Fin 5)} {c c' : Fin 5} (e e' : Fin 4 → Fin 4 → ℕ), c ∈ R → c' ∉ R →
      sideShare (m + (Pi.single c e + Pi.single c' e')) R u v =
        sideShare m R u v + cellShare e c u v := by
    intro R c c' e e' hc hc'
    simp only [sideShare, Pi.add_apply, cellShare_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single c, Finset.sum_eq_zero]
    · simp
    · intro b hb
      simp [ne_of_mem_of_not_mem hb hc', cellShare]
    · intro b _ hb
      simp [hb, cellShare]
    · exact fun h => absurd hc h
  have h₁ := key (R := P) (edgeExponent (edgeStart (legFace l x) a) (edgeEnd (legFace l x) a) n)
    (edgeExponent (edgeStart (legFace x l) a) (edgeEnd (legFace x l) a) n) hl
    (Finset.mem_compl.1 hx)
  have h₂ := key (R := Pᶜ) (edgeExponent (edgeStart (legFace x l) a) (edgeEnd (legFace x l) a) n)
    (edgeExponent (edgeStart (legFace l x) a) (edgeEnd (legFace l x) a) n) hx
    (fun h => Finset.mem_compl.1 h hl)
  rw [cellShare_edgeExponent e₃] at h₁
  rw [cellShare_edgeExponent e₄, ← e₁, ← e₂] at h₂
  rw [legExponents, h₁, add_comm (Pi.single l _), h₂]
  have := hm u v huv
  omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {hθ : TensorCat.IsRibbon θ}

/-- The sign of a coupon in the dual graph. -/
def couponSign (p : Bool) : ℤˣ := if p then -1 else 1

/-- **The power of an edge at a leg of a coupon of a system.** -/
theorem datumCoupon_add_leg (p : Bool) (f : Fin 4) (a : Fin 3) (m : Fin 4 → Fin 4 → ℕ) (n : ℕ) :
    datumCoupon D p (m + edgeExponent (edgeStart f a) (edgeEnd f a) n) =
      insertOnLeg D (couponSign p) f.rev (regionWeight D (![0, 2, 1] a) ^ n : End D.T)
        (datumCoupon D p m) := by
  have key : reversedExponent (m + edgeExponent (edgeStart f a) (edgeEnd f a) n) =
      reversedExponent m +
        edgeExponent (edgeStart f.rev (![0, 2, 1] a)) (edgeEnd f.rev (![0, 2, 1] a)) n := by
    funext i j
    have h : (j.rev = edgeStart f a ∧ i.rev = edgeEnd f a) ↔
        (i = edgeStart f.rev (![0, 2, 1] a) ∧ j = edgeEnd f.rev (![0, 2, 1] a)) := by
      revert f a i j
      decide
    simp only [reversedExponent, Pi.add_apply, edgeExponent, h]
  rw [datumCoupon, key, couponLabel_add_edge]
  rfl

/-- A coupon without powers. -/
theorem datumCoupon_zero (p : Bool) :
    datumCoupon D p 0 = if p then D.alphaBar else D.alpha := by
  cases p <;> simp [datumCoupon, couponLabel, orientedCoupon, weightedCoupon, lowRow, highRow,
    reversedExponent, Row.single_zero, rowWeight_zero]

/-- Coupons on five cells with the map `h` put on the line of the triangle that misses `l` and
`x`, in both cells. -/
def slidCoupons (σ : Bool) (P : Finset (Fin 5)) (g : Fin 5 → (D.T ⊗ D.T ⟶ D.T ⊗ D.T))
    (l x : Fin 5) (h : D.T ⟶ D.T) (c : Fin 5) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  if c = l then insertOnLeg D (couponSign (cellPositive σ P c)) (legFace c x).rev h (g c)
  else if c = x then insertOnLeg D (couponSign (cellPositive σ P c)) (legFace c l).rev h (g c)
  else g c

/-- **Weighted balls from slides**: an identity of five coupons that is kept by maps on the outer
lines and holds for one choice of balanced exponents with none on the first side gives weighted
balls. -/
theorem hasWeightedBall_of_slide {σ : Bool} {P : Finset (Fin 5)}
    (Rel : (Fin 5 → (D.T ⊗ D.T ⟶ D.T ⊗ D.T)) → Prop)
    (hball : ∀ g, Rel g → HasColouredBall hθ D.T σ P g (1 : k) 1)
    (hslide : ∀ g, Rel g → ∀ l ∈ P, ∀ x ∈ Pᶜ, ∀ h, Rel (slidCoupons D σ P g l x h))
    (hcover : ∀ l ∈ P, ∀ i j : Fin 4, i < j → ∃ x ∈ Pᶜ, ∃ a,
      edgeStart (legFace l x) a = i ∧ edgeEnd (legFace l x) a = j)
    (base : Fin 5 → Fin 4 → Fin 4 → ℕ) (h₀ : ∀ l ∈ P, base l = 0) (hbal : IsBalanced P base)
    (hbase : Rel fun c => datumCoupon D (cellPositive σ P c) (base c)) :
    HasWeightedBall D hθ σ P := by
  classical
  intro m₀
  let Good : (Fin 5 → Fin 4 → Fin 4 → ℕ) → Prop := fun n => ∃ m,
    (∀ l ∈ P, ∀ i j, i < j → m l i j = n l i j) ∧ IsBalanced P m ∧
      Rel fun c => datumCoupon D (cellPositive σ P c) (m c)
  have hstep : ∀ n, Good n → ∀ l ∈ P, ∀ i j : Fin 4, i < j → ∀ q : ℕ,
      Good (n + Pi.single l (edgeExponent i j q)) := by
    rintro n ⟨m, hn, hm, hrel⟩ l hl i j hij q
    obtain ⟨x, hx, a, rfl, rfl⟩ := hcover l hl i j hij
    refine ⟨m + legExponents l x a q, fun c hc i' j' h' => ?_, hm.add_legExponents hl hx a q, ?_⟩
    · have hcx : c ≠ x := fun h => Finset.mem_compl.1 hx (h ▸ hc)
      simp only [legExponents, Pi.add_apply, Pi.single_eq_of_ne hcx, Pi.zero_apply, add_zero,
        hn c hc i' j' h']
    · convert hslide _ hrel l hl x hx (regionWeight D (![0, 2, 1] a) ^ q : End D.T) using 1
      funext c
      have hne : l ≠ x := fun h => Finset.mem_compl.1 hx (h ▸ hl)
      rcases eq_or_ne c l with rfl | hcl
      · simp only [slidCoupons, legExponents, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, add_zero, if_true]
        exact datumCoupon_add_leg D _ _ _ _ _
      rcases eq_or_ne c x with rfl | hcx
      · simp only [slidCoupons, legExponents, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hcl, zero_add, if_neg hcl, if_true]
        exact datumCoupon_add_leg D _ _ _ _ _
      simp only [slidCoupons, legExponents, Pi.add_apply, Pi.single_eq_of_ne hcl,
        Pi.single_eq_of_ne hcx, add_zero, if_neg hcl, if_neg hcx]
  let S := P ×ˢ (Finset.univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2)
  have hgood : ∀ T ⊆ S, Good (∑ e ∈ T,
      Pi.single e.1 (edgeExponent e.2.1 e.2.2 (m₀ e.1 e.2.1 e.2.2))) := by
    intro T
    induction T using Finset.induction with
    | empty => exact fun _ => ⟨base, fun l hl i j _ => by simp [h₀ l hl], hbal, hbase⟩
    | insert e T he ih =>
      intro hT
      have hmem : e ∈ S := hT (Finset.mem_insert_self e T)
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [Finset.sum_insert he, add_comm]
      exact hstep _ (ih fun a ha => hT (Finset.mem_insert_of_mem ha)) _ hmem.1 _ _ hmem.2 _
  obtain ⟨m, hn, hm, hrel⟩ := hgood S subset_rfl
  have hP : ∀ l ∈ P, ∀ i j, i < j → m l i j = m₀ l i j := by
    intro l hl i j hij
    rw [hn l hl i j hij, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single (l, i, j)]
    · simp [edgeExponent]
    · rintro ⟨c, i', j'⟩ _ hne
      by_cases hc : c = l
      · subst hc
        simp only [Pi.single_eq_same, edgeExponent, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact absurd rfl hne
      · simp [Pi.single_eq_of_ne (Ne.symm hc)]
    · exact fun h => absurd (by simp [S, hl, hij]) h
  have hsame : ∀ c, ∀ i j, i < j → (if c ∈ P then m₀ c else m c) i j = m c i j := fun c i j hij => by
    split_ifs with hc
    · exact (hP c hc i j hij).symm
    · rfl
  refine ⟨fun c => if c ∈ P then m₀ c else m c, fun l hl => if_pos hl, fun u v huv => ?_, ?_⟩
  · have e : ∀ R, sideShare (fun c => if c ∈ P then m₀ c else m c) R u v = sideShare m R u v :=
      fun R => Finset.sum_congr rfl fun c _ => cellShare_congr (hsame c) c u v
    rw [e, e]
    exact hm u v huv
  · refine hball _ ?_
    convert hrel using 1
    funext c
    exact datumCoupon_congr D _ (hsame c)

end FieldTheoryResults.Orbifold

end
