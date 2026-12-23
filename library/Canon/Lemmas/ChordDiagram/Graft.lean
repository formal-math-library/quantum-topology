/-
Grafting chord diagrams on two circles into chord diagrams on circles.
-/
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.GraftWords
import Canon.Lemmas.ChordDiagram.Product

/-!
# Grafting diagrams on two circles

Grafting a diagram on two circles into the `i`-th of `k` circles is the connected sum of the first
of the two circles with that circle, the second becoming a new last circle: the form in which the
value of a link changes when a small ring is put round one of its components.  It is well defined
modulo the four-term relations, adds orders and commutes with connected sums.

## Main definitions and results

* `ChordDiagram.Space.graft`, `ChordDiagram.Space.Completed.graft`: the bilinear maps.
* `ChordDiagram.Space.graft_of_mk`: the value on diagrams, by any of their Gauss codes.
* `ChordDiagram.Space.Completed.connectedSum_castSucc_graft`,
  `ChordDiagram.Space.Completed.connectedSum_castSucc_self_graft`,
  `ChordDiagram.Space.Completed.connectedSum_last_graft`: connected sums with a graft.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} {R : Type*} [CommRing R]

/-- A Gauss code of a graft into the `i`-th circle: the chords of `u` get odd names and those of
`w` even names. -/
def pairWords (i : Fin k) (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) : Fin (k + 1) → List ℕ :=
  graftWords (fun a => 2 * a + 1) (fun a => 2 * a) i u w

/-- The graft into the `i`-th circle, as a bilinear map modulo the four-term relations: the first
circle of a diagram on two circles is spliced into the `i`-th circle of a diagram on `k` circles
and the second becomes the last one. -/
def Space.graft (i : Fin k) : Space R 2 →ₗ[R] Space R k →ₗ[R] Space R (k + 1) :=
  LinearMap.liftQ₂OrZero (fourTerm R 2) (fourTerm R k)
    (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] Space R (k + 1)) R (OnCircles 2) fun A =>
      Finsupp.lift (Space R (k + 1)) R (OnCircles k) fun D =>
        A.lift fun u => D.lift fun w => Space.ofWords R (pairWords i u w))

/-- The graft of the classes of two diagrams is the class of the grafted Gauss codes, whichever
Gauss codes of the diagrams are used. -/
theorem Space.graft_of_mk (i : Fin k) {u : Fin 2 → List ℕ} {w : Fin k → List ℕ} (hu : IsCode u)
    (hw : IsCode w) :
    Space.graft i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.ofWords R (pairWords i u w) := by
  let Φ : OnCircles 2 → OnCircles k → Space R (k + 1) := fun A D =>
    A.lift fun u => D.lift fun w => Space.ofWords R (pairWords i u w)
  have hΦ : ∀ (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) (hu : IsCode u) (hw : IsCode w),
      Φ (OnCircles.mk u hu) (OnCircles.mk w hw) = Space.ofWords R (pairWords i u w) := by
    intro u w hu hw
    obtain ⟨u', hu', hA, h1⟩ := OnCircles.lift_eq_apply_code
      (fun u' => (OnCircles.mk w hw).lift fun w' => Space.ofWords R (pairWords i u' w'))
      (OnCircles.mk u hu)
    obtain ⟨w', hw', hD, h2⟩ := OnCircles.lift_eq_apply_code
      (fun w' => Space.ofWords R (pairWords i u' w')) (OnCircles.mk w hw)
    show (OnCircles.mk u hu).lift _ = _
    rw [h1, h2]
    exact Space.ofWords_graftWords_congr R injective_two_mul_add_one injective_two_mul
      two_mul_add_one_ne_two_mul i hu hu' hw hw' hA hD
  have hl : fourTerm R 2 ≤ LinearMap.ker (Finsupp.lift
      ((OnCircles k →₀ R) →ₗ[R] Space R (k + 1)) R (OnCircles 2)
      fun A => Finsupp.lift (Space R (k + 1)) R (OnCircles k) (Φ A)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨u, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun D r => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hi₁ : i₁ < (u c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing u b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply]
    rw [hΦ _ _ h₁ hw, hΦ _ _ h₂ hw, hΦ _ _ h₃ hw, hΦ _ _ h₄ hw, ← smul_sub, ← smul_add,
      ← smul_sub]
    exact (congrArg (r • ·) (Space.graftWords_fourTerm_left R injective_two_mul_add_one
      injective_two_mul two_mul_add_one_ne_two_mul i hw hmiss ha₁ ha₂ hne)).trans (smul_zero r)
  have hr : fourTerm R k ≤ LinearMap.ker (Finsupp.lift
      ((OnCircles k →₀ R) →ₗ[R] Space R (k + 1)) R (OnCircles 2)
      fun A => Finsupp.lift (Space R (k + 1)) R (OnCircles k) (Φ A)).flip := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun A r => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing w b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    simp only [LinearMap.flip_apply, map_sub, map_add, Finsupp.lift_apply,
      Finsupp.sum_single_index, zero_smul, one_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.zero_apply, LinearMap.smul_apply]
    rw [hΦ _ _ hu h₁, hΦ _ _ hu h₂, hΦ _ _ hu h₃, hΦ _ _ hu h₄, ← smul_sub, ← smul_add,
      ← smul_sub]
    exact (congrArg (r • ·) (Space.graftWords_fourTerm_right R injective_two_mul_add_one
      injective_two_mul two_mul_add_one_ne_two_mul i hu hmiss ha₁ ha₂ hne)).trans (smul_zero r)
  have h := LinearMap.liftQ₂OrZero_mk hl hr (single (OnCircles.mk u hu) (1 : R))
    (single (OnCircles.mk w hw) (1 : R))
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul] at h
  rw [hΦ u w hu hw] at h
  exact h

/-- The grafted code of two Gauss codes is a Gauss code. -/
theorem IsCode.pairWords (i : Fin k) {u : Fin 2 → List ℕ} {w : Fin k → List ℕ} (hu : IsCode u)
    (hw : IsCode w) : IsCode (pairWords i u w) :=
  hu.graftWords injective_two_mul_add_one injective_two_mul two_mul_add_one_ne_two_mul i hw

/-- The graft of two diagrams is the class of a diagram. -/
theorem Space.graft_of_mk_eq_of (i : Fin k) {u : Fin 2 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    Space.graft i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.of R (OnCircles.mk (pairWords i u w) (hu.pairWords i hw)) := by
  rw [Space.graft_of_mk, Space.ofWords_of_isCode]

/-- Degrees add under grafting. -/
theorem Space.graft_mem_degree (i : Fin k) {p q : ℕ} {a : Space R 2} {x : Space R k}
    (ha : a ∈ Space.degree R 2 p) (hx : x ∈ Space.degree R k q) :
    Space.graft i a x ∈ Space.degree R (k + 1) (p + q) := by
  have h1 : ∀ A : OnCircles 2, A.order = p → Space.degree R k q
      ≤ (Space.degree R (k + 1) (p + q)).comap (Space.graft i (Space.of R A)) := by
    intro A hA
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    show Space.graft i (Space.of R A) (Space.of R D) ∈ Space.degree R (k + 1) (p + q)
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hD' : (OnCircles.mk w hw).order = q := hD
    have hlen : (flat (ChordDiagram.pairWords i u w)).length
        = (flat u).length + (flat w).length := by
      unfold ChordDiagram.pairWords graftWords
      rw [length_flat_prependAt, length_flat, Fin.sum_univ_castSucc, flat_fin_two]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.length_map, List.length_append,
        length_flat]
      omega
    have key : (OnCircles.mk _ (hu.pairWords i hw)).order
        = (OnCircles.mk u hu).order + (OnCircles.mk w hw).order := by
      rw [OnCircles.order_mk, OnCircles.order_mk, OnCircles.order_mk, ← length_flat,
        ← length_flat, ← length_flat, hlen, hw.length_flat, hu.length_flat]
      omega
    rw [Space.graft_of_mk_eq_of, ← hA, ← hD', ← key]
    exact Space.of_mem_degree R _
  have h2 : Space.degree R 2 p
      ≤ (Space.degree R (k + 1) (p + q)).comap ((Space.graft i).flip x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    exact h1 A hA hx
  exact h2 ha

/-- The graft into the `i`-th circle on the completed spaces: terms of equal degree are
collected. -/
def Space.Completed.graft (i : Fin k) :
    Space.Completed R 2 →ₗ[R] Space.Completed R k →ₗ[R] Space.Completed R (k + 1) :=
  GradedBilin.extend (Space.degree R 2) (Space.degree R k) (Space.degree R (k + 1))
    (Space.graft i) fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx

/-- The term of degree `n` of a graft of series. -/
theorem Space.Completed.graft_apply (i : Fin k) (a : Space.Completed R 2)
    (x : Space.Completed R k) (n : ℕ) :
    (Space.Completed.graft i a x n : Space R (k + 1))
      = ∑ p ∈ Finset.antidiagonal n, Space.graft i (a p.1 : Space R 2) (x p.2) :=
  rfl

/-- Putting a word in front of a word that is not the last. -/
theorem prependAt_snoc {α : Type*} (A : Fin k → List α) (B : List α) (c : Fin k) (V : List α) :
    prependAt (Fin.snoc A B) c.castSucc V = Fin.snoc (prependAt A c V) B := by
  unfold prependAt
  rw [Fin.snoc_castSucc, Fin.snoc_update]

/-- Putting a word in front of the last word. -/
theorem prependAt_snoc_last {α : Type*} (A : Fin k → List α) (B V : List α) :
    prependAt (Fin.snoc A B) (Fin.last k) V = Fin.snoc A (V ++ B) := by
  unfold prependAt
  rw [Fin.snoc_last, Fin.update_snoc_last]

/-- The names of the letters of a family over three alphabets do not matter. -/
theorem Space.ofWords_map_sum₃ {n : ℕ} (X : Fin n → List (ℕ ⊕ ℕ ⊕ ℕ)) {a b : ℕ ⊕ ℕ ⊕ ℕ → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Space.ofWords R (fun c => (X c).map a) = Space.ofWords R (fun c => (X c).map b) :=
  Space.ofWords_map_congr R X b a (fun _ _ _ _ h => hb h) fun _ _ _ _ h => ha h

/-- The names given to three families by nesting the odd and even names. -/
theorem injective_nested_names :
    Function.Injective (Sum.elim (fun a => 2 * a + 1)
        (Sum.elim (fun a => 2 * (2 * a + 1)) fun a => 2 * (2 * a)) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) ∧
      Function.Injective (Sum.elim (fun a => 2 * (2 * a + 1))
        (Sum.elim (fun a => 2 * a + 1) fun a => 2 * (2 * a)) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) ∧
      Function.Injective (Sum.elim (fun a => 2 * (2 * a + 1) + 1)
        (Sum.elim (fun a => 2 * (2 * a) + 1) fun a => 2 * a) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro (x | x | x) (y | y | y) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega

/-- On diagrams, a connected sum along an old circle may be made before or after grafting. -/
theorem Space.connectedSum_castSucc_graft_of (c i : Fin k) (A : OnCircles 1) (H : OnCircles 2)
    (D : OnCircles k) :
    Space.connectedSum c.castSucc (Space.of R A) (Space.graft i (Space.of R H) (Space.of R D))
      = Space.graft i (Space.of R H) (Space.connectedSum c (Space.of R A) (Space.of R D)) := by
  obtain ⟨v, hv, rfl⟩ := A.exists_mk
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [Space.graft_of_mk_eq_of, Space.connectedSum_of_mk, Space.connectedSum_of_mk_eq_of]
  have key := Space.ofWords_map_sum₃ (R := R)
    (prependAt (prependAt (Fin.snoc (fun d => (w d).map (Sum.inr ∘ Sum.inr))
      ((u 1).map (Sum.inr ∘ Sum.inl))) i.castSucc ((u 0).map (Sum.inr ∘ Sum.inl))) c.castSucc
      ((v 0).map Sum.inl)) injective_nested_names.1 injective_nested_names.2.1
  rw [prependAt_map, prependAt_map, map_snoc, prependAt_map, prependAt_map, map_snoc] at key
  simp only [List.map_map] at key
  refine Eq.trans ?_ (key.trans ?_)
  · unfold sumWords ChordDiagram.pairWords spliceWords graftWords
    rw [prependAt_map, map_snoc]
    simp only [List.map_map]
    rfl
  by_cases hci : c = i
  swap
  · rw [Space.graft_of_mk]
    unfold ChordDiagram.pairWords graftWords sumWords spliceWords
    rw [prependAt_comm _ ((Fin.castSucc_injective k).ne hci)]
    simp only [prependAt_map, List.map_map, ← prependAt_snoc]
    rfl
  -- along the circle grafted into, start the code of the sum behind the spliced word
  subst hci
  let w₂ : Fin k → List ℕ := Function.update (sumWords c v w) c
    ((w c).map (fun a => 2 * a) ++ (v 0).map fun a => 2 * a + 1)
  have hrot : ∀ d, sumWords c v w d ~r w₂ d := by
    intro d
    by_cases hd : d = c
    · subst hd
      unfold w₂ sumWords spliceWords
      rw [Function.update_self, prependAt_self]
      exact List.isRotated_append
    · unfold w₂
      rw [Function.update_of_ne hd]
  have hw₂ : IsCode w₂ := (hv.sumWords c hw).of_isRotated hrot
  rw [← OnCircles.mk_eq_of_isRotated (hv.sumWords c hw) hw₂ hrot, Space.graft_of_mk]
  refine Space.ofWords_of_isRotated R fun d => ?_
  refine Fin.lastCases ?_ (fun d => ?_) d
  · unfold ChordDiagram.pairWords
    rw [graftWords_last, prependAt_of_ne _ (Fin.castSucc_lt_last c).ne',
      prependAt_of_ne _ (Fin.castSucc_lt_last c).ne', Fin.snoc_last]
    exact List.IsRotated.refl _
  · unfold ChordDiagram.pairWords
    by_cases hd : d = c
    · subst hd
      rw [graftWords_self, prependAt_self, prependAt_self, Fin.snoc_castSucc]
      unfold w₂
      rw [Function.update_self]
      simp only [List.map_append, List.map_map, ← List.append_assoc]
      refine List.isRotated_append.trans ?_
      rw [← List.append_assoc]
      exact List.IsRotated.refl _
    · rw [graftWords_castSucc _ _ hd, prependAt_of_ne _ ((Fin.castSucc_injective k).ne hd),
        prependAt_of_ne _ ((Fin.castSucc_injective k).ne hd), Fin.snoc_castSucc]
      unfold w₂ sumWords spliceWords
      rw [Function.update_of_ne hd, prependAt_of_ne _ hd, List.map_map]
      exact List.IsRotated.refl _

/-- On diagrams, a connected sum along the circle grafted into or along the new one is a graft of
a connected sum along the first or the second circle. -/
theorem Space.connectedSum_graft_of (i : Fin k) (A : OnCircles 1) (H : OnCircles 2)
    (D : OnCircles k) :
    Space.connectedSum i.castSucc (Space.of R A) (Space.graft i (Space.of R H) (Space.of R D))
        = Space.graft i (Space.connectedSum 0 (Space.of R A) (Space.of R H)) (Space.of R D) ∧
      Space.connectedSum (Fin.last k) (Space.of R A)
          (Space.graft i (Space.of R H) (Space.of R D))
        = Space.graft i (Space.connectedSum 1 (Space.of R A) (Space.of R H)) (Space.of R D) := by
  obtain ⟨v, hv, rfl⟩ := A.exists_mk
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  simp only [Space.graft_of_mk_eq_of, Space.connectedSum_of_mk_eq_of]
  simp only [← Space.ofWords_of_isCode]
  let X := fun C : Fin (k + 1) => prependAt (prependAt (Fin.snoc
    (fun d => (w d).map (Sum.inr ∘ Sum.inr : ℕ → ℕ ⊕ ℕ ⊕ ℕ))
      ((u 1).map (Sum.inr ∘ Sum.inl))) i.castSucc ((u 0).map (Sum.inr ∘ Sum.inl))) C
      ((v 0).map Sum.inl)
  constructor
  · have key := Space.ofWords_map_sum₃ (R := R) (X i.castSucc) injective_nested_names.1
      injective_nested_names.2.2
    simp only [X, prependAt_map, map_snoc, List.map_map] at key
    refine Eq.trans ?_ (key.trans ?_)
    · unfold sumWords ChordDiagram.pairWords spliceWords graftWords
      rw [prependAt_map, map_snoc]
      simp only [List.map_map]
      rfl
    · unfold ChordDiagram.pairWords graftWords sumWords spliceWords
      rw [prependAt_prependAt, prependAt_self, prependAt_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      simp only [List.map_map, List.map_append]
      rfl
  · have key := Space.ofWords_map_sum₃ (R := R) (X (Fin.last k)) injective_nested_names.1
      injective_nested_names.2.2
    simp only [X, prependAt_map, map_snoc, List.map_map] at key
    refine Eq.trans ?_ (key.trans ?_)
    · unfold sumWords ChordDiagram.pairWords spliceWords graftWords
      rw [prependAt_map, map_snoc]
      simp only [List.map_map]
      rfl
    · unfold ChordDiagram.pairWords graftWords sumWords spliceWords
      rw [prependAt_comm _ (Fin.castSucc_lt_last i).ne', prependAt_snoc_last, prependAt_self,
        prependAt_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      simp only [List.map_map, List.map_append]
      rfl

/-- Identities of trilinear maps that hold on diagrams hold everywhere. -/
theorem Space.hom_ext₃ {k₁ k₂ k₃ : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    {F G : Space R k₁ →ₗ[R] Space R k₂ →ₗ[R] Space R k₃ →ₗ[R] N}
    (h : ∀ A B D, F (Space.of R A) (Space.of R B) (Space.of R D)
      = G (Space.of R A) (Space.of R B) (Space.of R D)) : F = G :=
  Space.hom_ext fun A => Space.hom_ext fun B => Space.hom_ext fun D => h A B D

/-- A connected sum along an old circle may be made before or after grafting. -/
theorem Space.connectedSum_castSucc_graft (c i : Fin k) (a : Space R 1) (h : Space R 2)
    (x : Space R k) :
    Space.connectedSum c.castSucc a (Space.graft i h x)
      = Space.graft i h (Space.connectedSum c a x) := by
  let F : Space R 1 →ₗ[R] Space R 2 →ₗ[R] Space R k →ₗ[R] Space R (k + 1) :=
    LinearMap.mk₂ R (fun a h => (Space.connectedSum c.castSucc a).comp (Space.graft i h))
      (fun a b h => by ext; simp) (fun r a h => by ext; simp) (fun a h h' => by ext; simp)
      fun r a h => by ext; simp
  let G : Space R 1 →ₗ[R] Space R 2 →ₗ[R] Space R k →ₗ[R] Space R (k + 1) :=
    LinearMap.mk₂ R (fun a h => (Space.graft i h).comp (Space.connectedSum c a))
      (fun a b h => by ext; simp) (fun r a h => by ext; simp) (fun a h h' => by ext; simp)
      fun r a h => by ext; simp
  exact congr($(Space.hom_ext₃ (F := F) (G := G)
    (Space.connectedSum_castSucc_graft_of c i)) a h x)

/-- A connected sum along the circle grafted into is a graft of one along the first circle. -/
theorem Space.connectedSum_castSucc_self_graft (i : Fin k) (a : Space R 1) (h : Space R 2)
    (x : Space R k) :
    Space.connectedSum i.castSucc a (Space.graft i h x)
      = Space.graft i (Space.connectedSum 0 a h) x := by
  let F : Space R 1 →ₗ[R] Space R 2 →ₗ[R] Space R k →ₗ[R] Space R (k + 1) :=
    LinearMap.mk₂ R (fun a h => (Space.connectedSum i.castSucc a).comp (Space.graft i h))
      (fun a b h => by ext; simp) (fun r a h => by ext; simp) (fun a h h' => by ext; simp)
      fun r a h => by ext; simp
  exact congr($(Space.hom_ext₃ (F := F) (G := (Space.connectedSum 0).compr₂ (Space.graft i))
    fun A H D => (Space.connectedSum_graft_of i A H D).1) a h x)

/-- A connected sum along the new circle is a graft of one along the second circle. -/
theorem Space.connectedSum_last_graft (i : Fin k) (a : Space R 1) (h : Space R 2)
    (x : Space R k) :
    Space.connectedSum (Fin.last k) a (Space.graft i h x)
      = Space.graft i (Space.connectedSum 1 a h) x := by
  let F : Space R 1 →ₗ[R] Space R 2 →ₗ[R] Space R k →ₗ[R] Space R (k + 1) :=
    LinearMap.mk₂ R (fun a h => (Space.connectedSum (Fin.last k) a).comp (Space.graft i h))
      (fun a b h => by ext; simp) (fun r a h => by ext; simp) (fun a h h' => by ext; simp)
      fun r a h => by ext; simp
  exact congr($(Space.hom_ext₃ (F := F) (G := (Space.connectedSum 1).compr₂ (Space.graft i))
    fun A H D => (Space.connectedSum_graft_of i A H D).2) a h x)

/-- A connected sum of series along an old circle may be made before or after grafting. -/
theorem Space.Completed.connectedSum_castSucc_graft (c i : Fin k) (a : Space.Completed R 1)
    (h : Space.Completed R 2) (x : Space.Completed R k) :
    Space.Completed.connectedSum c.castSucc a (Space.Completed.graft i h x)
      = Space.Completed.graft i h (Space.Completed.connectedSum c a x) :=
  GradedBilin.extend_extend_comm (Space.degree R 2) (Space.degree R 1) (Space.degree R k)
    (Space.degree R (k + 1)) (Space.degree R k) (Space.degree R (k + 1)) (Space.graft i)
    (fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx) (Space.connectedSum c.castSucc)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree _ ha hx) (Space.connectedSum c)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree c ha hx) (Space.graft i)
    (fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx)
    (fun a h x => Space.connectedSum_castSucc_graft c i a h x) a h x

/-- A connected sum of series along the circle grafted into is a graft of one along the first
circle. -/
theorem Space.Completed.connectedSum_castSucc_self_graft (i : Fin k) (a : Space.Completed R 1)
    (h : Space.Completed R 2) (x : Space.Completed R k) :
    Space.Completed.connectedSum i.castSucc a (Space.Completed.graft i h x)
      = Space.Completed.graft i (Space.Completed.connectedSum 0 a h) x :=
  GradedBilin.extend_extend_assoc (Space.degree R 2) (Space.degree R 1) (Space.degree R 2)
    (Space.degree R k) (Space.degree R (k + 1)) (Space.degree R (k + 1)) (Space.graft i)
    (fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx) (Space.connectedSum i.castSucc)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree _ ha hx) (Space.connectedSum 0)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree _ ha hx) (Space.graft i)
    (fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx)
    (fun a h x => Space.connectedSum_castSucc_self_graft i a h x) a h x

/-- A connected sum of series along the new circle is a graft of one along the second circle. -/
theorem Space.Completed.connectedSum_last_graft (i : Fin k) (a : Space.Completed R 1)
    (h : Space.Completed R 2) (x : Space.Completed R k) :
    Space.Completed.connectedSum (Fin.last k) a (Space.Completed.graft i h x)
      = Space.Completed.graft i (Space.Completed.connectedSum 1 a h) x :=
  GradedBilin.extend_extend_assoc (Space.degree R 2) (Space.degree R 1) (Space.degree R 2)
    (Space.degree R k) (Space.degree R (k + 1)) (Space.degree R (k + 1)) (Space.graft i)
    (fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx) (Space.connectedSum (Fin.last k))
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree _ ha hx) (Space.connectedSum 1)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree _ ha hx) (Space.graft i)
    (fun _ _ _ ha _ hx => Space.graft_mem_degree i ha hx)
    (fun a h x => Space.connectedSum_last_graft i a h x) a h x

end ChordDiagram

end
