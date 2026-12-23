/-
The alternating class of a product of boxes is unchanged when the two boxes on a strand are
inverted.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.BoxMarks

/-!
# Boxes inverted along a strand

For `n` strands framed `1` with `3 j ≤ 2 n` the alternating class over all forgotten strands of a
pure braid depends, modulo the step `j + 1`, only on the class of the braid modulo weight two.
It vanishes for a product of boxes that leaves a strand out, and it does not change when the two
boxes that use a strand are both inverted.

## Main definitions

* `Canon.BraidGroup.fullAlternation`: the alternating class over all forgotten strands.

## Main results

* `Canon.BraidGroup.fullAlternation_congr`, `Canon.BraidGroup.fullAlternation_prod_mem`,
  `Canon.BraidGroup.fullAlternation_flip`.
-/

noncomputable section

open MonoidAlgebra Canon.OhtsukiBrunnian

namespace Canon.BraidGroup

variable {n j : ℕ}

/-- The alternating class over all forgotten strands, every strand framed `1`. -/
def fullAlternation (β : pureBraidGroup n) : HomologySphereClass →₀ ℚ :=
  classMap n (fun _ => 1) (forgetSum Finset.univ β)

/-- All strands marked, counting twice. -/
theorem isMarking_full (n : ℕ) : IsMarking (n := n) (fun _ => 1) n ∅ 1 :=
  ⟨le_rfl, fun _ _ => .inl rfl, by simp, one_mem _⟩

/-- The alternating class over all strands as a class of marked strands. -/
theorem fullAlternation_eq (β : pureBraidGroup n) :
    fullAlternation β = markedClass (fun _ => 1) 1 (markedStrands n n ∅) (of ℚ _ β) := by
  rw [show markedStrands n n ∅ = Finset.univ from
    Finset.eq_univ_of_forall fun p => mem_markedStrands.2 (.inl p.2), markedClass_of]
  simp only [fullAlternation, forgetSum, map_sum, map_smul, classMap_of, one_mul]

/-- Congruent braids have congruent alternating classes. -/
theorem fullAlternation_congr (hj : 3 * j ≤ 2 * n) {β β' : pureBraidGroup n}
    (hβ : β ∈ Subgroup.lowerCentralSeries ⊤ 1)
    (h : β' * β⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ 2) :
    fullAlternation β' - fullAlternation β ∈ yGraphFiltration ℚ (j + 1) := by
  have hd := of_sub_of_mem_deepWeight (r := 1) le_rfl hβ h
  rw [sub_sub_sub_cancel_right] at hd
  rw [fullAlternation_eq, fullAlternation_eq, ← map_sub]
  exact markedBound j 2 n _ n ∅ 1 (isMarking_full n) (by simpa using hj) _ (.inl hd)

/-- A product of braids is spanned by the products of `x - 1` over them. -/
theorem of_prod_mem_span_entryProd (l : List (BracketEntry n)) :
    of ℚ _ (l.map fun e => e.2.2).prod ∈
      Submodule.span ℚ {a | ∃ m : List (BracketEntry n), (∀ e ∈ m, e ∈ l) ∧ entryProd m = a} := by
  induction l with
  | nil =>
    exact Submodule.subset_span ⟨[], by simp, (map_one (of ℚ _)).symm⟩
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    generalize of ℚ _ (l.map fun e => e.2.2).prod = y at ih ⊢
    induction ih using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨m, hm, rfl⟩ := ha
      rw [show of ℚ _ e.2.2 * entryProd m = entryProd m + entryProd (e :: m) by
        rw [entryProd_cons, sub_mul, one_mul]; abel]
      exact add_mem (Submodule.subset_span ⟨m, fun x hx => List.mem_cons_of_mem _ (hm x hx), rfl⟩)
        (Submodule.subset_span ⟨e :: m, fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hm x hx)], rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- A product of boxes that leaves a strand out has a class in the next step. -/
theorem fullAlternation_prod_mem (hj : 3 * j ≤ 2 * n) (l : List (BracketEntry n))
    (hl : ∀ e ∈ l, IsBoxEntry e) {p : Fin n} (hp : ∀ e ∈ l, p ∉ e.2.1) :
    fullAlternation (l.map fun e => e.2.2).prod ∈ yGraphFiltration ℚ (j + 1) := by
  rw [fullAlternation_eq]
  refine (Submodule.span_le (p := (yGraphFiltration ℚ (j + 1)).comap
    (markedClass (fun _ => 1) 1 (markedStrands n n ∅)))).2 ?_ (of_prod_mem_span_entryProd l)
  rintro _ ⟨m, hm, rfl⟩
  exact markedClass_boxes_mem (isMarking_full n) (by simpa using hj) m (fun e he => hl e (hm e he))
    (.inl ⟨p, mem_markedStrands.2 (.inl p.2), useCount_eq_zero.2 fun e he => hp e (hm e he)⟩)

/-- A position that two of the entries use is counted twice. -/
theorem two_le_useCount {q : List (BracketEntry n)} {x y : BracketEntry n} (h : [x, y].Sublist q)
    {i : Fin n} (hx : i ∈ x.2.1) (hy : i ∈ y.2.1) : 2 ≤ useCount q i :=
  le_trans (by simp [hx, hy]) h.countP_le

/-- Both boxes of a product of two may be inverted when the products in which one of them is
followed by its inverse are killed. -/
theorem pair_invEntry_sub_mem {S : Submodule ℚ (MonoidAlgebra ℚ (pureBraidGroup n))}
    {e f : BracketEntry n}
    (h₁ : entryProd [e, f, invEntry f] ∈ S) (h₂ : entryProd [e, invEntry e, f] ∈ S)
    (h₃ : entryProd [e, invEntry e, f, invEntry f] ∈ S) :
    entryProd [invEntry e, invEntry f] - entryProd [e, f] ∈ S := by
  convert add_mem (add_mem h₁ h₂) h₃ using 1
  simp only [entryProd, augmentationProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, invEntry]
  set x := of ℚ (pureBraidGroup n) e.2.2
  set y := of ℚ (pureBraidGroup n) f.2.2
  set x' := of ℚ (pureBraidGroup n) e.2.2⁻¹
  set y' := of ℚ (pureBraidGroup n) f.2.2⁻¹
  have hx : x * x' = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hy : y * y' = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hx' : ∀ z, x * (x' * z) = z := fun z => by rw [← mul_assoc, hx, one_mul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hx, hy, hx']
  abel

/-- The bilinear part of the doubled product of two boxes. -/
def pairTerm (a : Fin (n + 1)) (e₁ e₂ : BracketEntry (n + 1)) :
    MonoidAlgebra ℚ (pureBraidGroup (n + 3)) :=
  entryProd [leftEntry a e₁, rightEntry a e₁] + entryProd [leftEntry a e₁, rightEntry a e₂] +
    entryProd [rightEntry a e₁, leftEntry a e₂] + entryProd [leftEntry a e₂, rightEntry a e₂]

/-- The left copy of an inverse box is the inverse of the left copy. -/
theorem leftEntry_invEntry (a : Fin (n + 1)) (e : BracketEntry (n + 1)) :
    leftEntry a (invEntry e) = invEntry (leftEntry a e) := by
  simp [leftEntry, invEntry]

/-- The right copy of an inverse box is the inverse of the right copy. -/
theorem rightEntry_invEntry (a : Fin (n + 1)) (e : BracketEntry (n + 1)) :
    rightEntry a (invEntry e) = invEntry (rightEntry a e) := by
  simp [rightEntry, invEntry]

/-- Inverting both boxes that use a strand keeps the class. -/
theorem fullAlternation_flip (hj : 3 * j ≤ 2 * (n + 1)) (p : Fin (n + 1))
    (l : List (BracketEntry (n + 1))) (hl : ∀ e ∈ l, IsBoxEntry e ∧ p ∉ e.2.1)
    {e₁ e₂ : BracketEntry (n + 1)} (he₁ : IsBoxEntry e₁) (he₂ : IsBoxEntry e₂)
    (hp₁ : p ∈ e₁.2.1) (hp₂ : p ∈ e₂.2.1) :
    fullAlternation ((l.map fun e => e.2.2).prod * (e₁.2.2 * e₂.2.2)) -
        fullAlternation ((l.map fun e => e.2.2).prod * (e₁.2.2⁻¹ * e₂.2.2⁻¹)) ∈
      yGraphFiltration ℚ (j + 1) := by
  set F := markedClass (fun _ => 1) 1 (markedStrands (n + 1) (n + 1) ∅)
  obtain ⟨φ', K', H', hm', hcard, -, hL, hR, hdbl⟩ := (isMarking_full (n + 1)).exists_doubled p.2
  rw [fullAlternation_eq, fullAlternation_eq, map_mul (of ℚ _), map_mul (of ℚ _) _ (_⁻¹ * _),
    ← map_sub, ← mul_sub]
  refine (Submodule.span_le (p := Submodule.comap (F ∘ₗ LinearMap.mulRight ℚ
    (of ℚ _ (e₁.2.2 * e₂.2.2) - of ℚ _ (e₁.2.2⁻¹ * e₂.2.2⁻¹)))
    (yGraphFiltration ℚ (j + 1)))).2 ?_
    (of_prod_mem_span_entryProd l)
  rintro _ ⟨m, hm, rfl⟩
  show F (entryProd m * _) ∈ yGraphFiltration ℚ (j + 1)
  have hbox : ∀ e ∈ m.map (leafEntry p), IsBoxEntry e := fun e he => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (hl x (hm x hx)).1.leaf p
  set G := markedClass φ' K' (markedStrands (n + 3) n H')
  -- the classes of the terms that are killed
  set S := (yGraphFiltration ℚ (j + 1)).comap
    (G ∘ₗ LinearMap.mulLeft ℚ (entryProd (m.map (leafEntry p))))
  have hdeep : ∀ x, x ∈ deepWeight (n + 3) 2 → x ∈ S := fun x hx =>
    markedBound j _ _ φ' n H' K' hm' (by rw [hcard]; simp; omega) _
      (.inl (mul_mem_deepWeight_left
        (entryProd_mem_pureWeight _ fun e he => (hbox e he).1) hx))
  have hkill : ∀ q : List (BracketEntry (n + 3)), (∀ e ∈ q, IsBoxEntry e) →
      2 ≤ useCount q (Fin.last (n + 1)).castSucc ∨ 2 ≤ useCount q (Fin.last (n + 2)) →
      entryProd q ∈ S := fun q hq h => by
    show G (entryProd (m.map (leafEntry p)) * entryProd q) ∈ yGraphFiltration ℚ (j + 1)
    rw [← entryProd_append]
    refine markedClass_boxes_mem hm' (by rw [hcard]; simp; omega) _ (fun e he => ?_) (.inr ?_)
    · rcases List.mem_append.1 he with he | he
      exacts [hbox e he, hq e he]
    · simp only [useCount, List.countP_append]
      rcases h with h | h <;> rw [useCount] at h
      exacts [⟨_, hL, by omega⟩, ⟨_, hR, by omega⟩]
  have hmemL : ∀ e : BracketEntry (n + 1), p ∈ e.2.1 →
      (Fin.last (n + 1)).castSucc ∈ (leftEntry p e).2.1 := fun e he =>
    leftPosition_self p ▸ Finset.mem_map_of_mem _ he
  have hmemR : ∀ e : BracketEntry (n + 1), p ∈ e.2.1 →
      Fin.last (n + 2) ∈ (rightEntry p e).2.1 := fun e he =>
    rightPosition_self p ▸ Finset.mem_map_of_mem _ he
  have hser : ∀ {e : BracketEntry (n + 1)}, IsBoxEntry e →
      e.2.2 ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 1))) 1 :=
    fun h => by have := h.1.mem_series; rwa [h.2] at this
  -- a doubled pair of boxes is bilinear up to the killed terms
  have hpair : ∀ {f₁ f₂ : BracketEntry (n + 1)}, IsBoxEntry f₁ → IsBoxEntry f₂ →
      p ∈ f₁.2.1 → p ∈ f₂.2.1 →
      leafDoubled p (f₁.2.2 * f₂.2.2) - pairTerm p f₁ f₂ ∈ S := by
    intro f₁ f₂ h₁ h₂ q₁ q₂
    have hs : ∀ f : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3),
        ∀ {e : BracketEntry (n + 1)}, IsBoxEntry e →
          f e.2.2 ∈ Subgroup.lowerCentralSeries ⊤ 1 := fun f e h => map_mem_series f (hser h)
    have hP : pureDoubleLast (n + 1) (outerInclusion n (conjPureHom (toLast n p)
          (f₁.2.2 * f₂.2.2))) *
        (leftHom p f₁.2.2 * rightHom p f₁.2.2 * (leftHom p f₂.2.2 * rightHom p f₂.2.2))⁻¹ ∈
        Subgroup.lowerCentralSeries ⊤ 2 := by
      rw [← mk'_eq_iff, map_mul, map_mul, map_mul, map_mul, map_mul (QuotientGroup.mk' _) (_ * _),
        (mk'_eq_iff _).2 (pureDoubleLast_box_mem h₁ q₁),
        (mk'_eq_iff _).2 (pureDoubleLast_box_mem h₂ q₂)]
    have hd := of_sub_of_mem_deepWeight le_rfl (mul_mem
      (mul_mem (hs (leftHom p) h₁) (hs (rightHom p) h₁))
      (mul_mem (hs (leftHom p) h₂) (hs (rightHom p) h₂))) hP
    have hb₁ := h₁.left p
    have hb₂ := h₂.left p
    have hc₁ := h₁.right p
    have hc₂ := h₂.right p
    convert add_mem (hdeep _ hd) (add_mem (add_mem
      (hkill [leftEntry p f₁, rightEntry p f₁, leftEntry p f₂] (by simp [hb₁, hb₂, hc₁])
        (.inl (two_le_useCount (x := leftEntry p f₁) (y := leftEntry p f₂) (by simp)
            (hmemL _ q₁) (hmemL _ q₂))))
      (hkill [leftEntry p f₁, rightEntry p f₁, rightEntry p f₂] (by simp [hb₁, hc₁, hc₂])
        (.inr (two_le_useCount (x := rightEntry p f₁) (y := rightEntry p f₂) (by simp)
            (hmemR _ q₁) (hmemR _ q₂)))))
      (add_mem (add_mem
        (hkill [leftEntry p f₁, leftEntry p f₂, rightEntry p f₂] (by simp [hb₁, hb₂, hc₂])
          (.inl (two_le_useCount (x := leftEntry p f₁) (y := leftEntry p f₂) (by simp)
            (hmemL _ q₁) (hmemL _ q₂))))
        (hkill [rightEntry p f₁, leftEntry p f₂, rightEntry p f₂] (by simp [hc₁, hb₂, hc₂])
          (.inr (two_le_useCount (x := rightEntry p f₁) (y := rightEntry p f₂) (by simp)
            (hmemR _ q₁) (hmemR _ q₂)))))
        (hkill [leftEntry p f₁, rightEntry p f₁, leftEntry p f₂, rightEntry p f₂]
          (by simp [hb₁, hb₂, hc₁, hc₂])
          (.inl (two_le_useCount (x := leftEntry p f₁) (y := leftEntry p f₂) (by simp)
            (hmemL _ q₁) (hmemL _ q₂)))))) using 1
    simp only [leafDoubled, doubledPart, pairTerm, entryProd, augmentationProd, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, leftEntry, rightEntry, leftHom,
      rightHom, MonoidHom.comp_apply, map_mul]
    noncomm_ring
  -- inverting both boxes keeps the bilinear terms
  have hinv : pairTerm p (invEntry e₁) (invEntry e₂) - pairTerm p e₁ e₂ ∈ S := by
    have hp : ∀ {x y : BracketEntry (n + 3)}, IsBoxEntry x → IsBoxEntry y →
        ((Fin.last (n + 1)).castSucc ∈ x.2.1 ∧ Fin.last (n + 2) ∈ y.2.1) ∨
          (Fin.last (n + 2) ∈ x.2.1 ∧ (Fin.last (n + 1)).castSucc ∈ y.2.1) →
        entryProd [invEntry x, invEntry y] - entryProd [x, y] ∈ S := fun {x y} hx hy h =>
      pair_invEntry_sub_mem
        (hkill _ (by simp [hx, hy, hy.inv]) (by
          rcases h with ⟨-, h⟩ | ⟨-, h⟩
          exacts [.inr (two_le_useCount (x := y) (y := invEntry y) (by simp) h h),
            .inl (two_le_useCount (x := y) (y := invEntry y) (by simp) h h)]))
        (hkill _ (by simp [hx, hx.inv, hy]) (by
          rcases h with ⟨h, -⟩ | ⟨h, -⟩
          exacts [.inl (two_le_useCount (x := x) (y := invEntry x) (by simp) h h),
            .inr (two_le_useCount (x := x) (y := invEntry x) (by simp) h h)]))
        (hkill _ (by simp [hx, hx.inv, hy, hy.inv]) (by
          rcases h with ⟨h, -⟩ | ⟨h, -⟩
          exacts [.inl (two_le_useCount (x := x) (y := invEntry x) (by simp) h h),
            .inr (two_le_useCount (x := x) (y := invEntry x) (by simp) h h)]))
    convert add_mem (add_mem
      (hp (he₁.left p) (he₁.right p) (.inl ⟨hmemL _ hp₁, hmemR _ hp₁⟩))
      (hp (he₁.left p) (he₂.right p) (.inl ⟨hmemL _ hp₁, hmemR _ hp₂⟩)))
      (add_mem (hp (he₁.right p) (he₂.left p) (.inr ⟨hmemR _ hp₁, hmemL _ hp₂⟩))
        (hp (he₂.left p) (he₂.right p) (.inl ⟨hmemL _ hp₂, hmemR _ hp₂⟩))) using 1
    simp only [pairTerm, leftEntry_invEntry, rightEntry_invEntry]
    abel
  -- both sides are the multiple `-1/2` of the doubled pairs
  have hside : ∀ {f₁ f₂ : BracketEntry (n + 1)}, IsBoxEntry f₁ → IsBoxEntry f₂ →
      p ∈ f₁.2.1 → p ∈ f₂.2.1 →
      F (entryProd m * (of ℚ _ (f₁.2.2 * f₂.2.2) - 1)) +
        (1 / 2 : ℚ) • G (entryProd (m.map (leafEntry p)) * pairTerm p f₁ f₂) ∈
        yGraphFiltration ℚ (j + 1) := by
    intro f₁ f₂ h₁ h₂ q₁ q₂
    have hf : ∀ {e : BracketEntry (n + 1)}, IsBoxEntry e → p ∈ e.2.1 →
        forgetStrand (Fin.last n) (conjPureHom (toLast n p) e.2.2) ∈
          Subgroup.lowerCentralSeries ⊤ 2 := fun {e} h q => by
      have hbr : IsBandBracket e.1 (e.2.1.map (toPerm (toLast n p)).toEmbedding)
          (conjPureHom (toLast n p) e.2.2) :=
        h.1.2.1.map _ _ fun _ _ _ hb => isBand_conjPure _ hb
      have := forgetStrand_bracket_mem hbr (i := Fin.last n)
        (by rw [← toPerm_toLast n p]; exact Finset.mem_map_of_mem _ q)
      rwa [h.2] at this
    have h := hdbl j m [] (f₁.2.2 * f₂.2.2) 1 (by simpa using hj)
      (fun e he => ⟨(hl e (hm e he)).1.1, (hl e (hm e he)).2⟩) (by simp) le_rfl
      (mul_mem (hser h₁) (hser h₂)) (by rw [map_mul, map_mul]; exact mul_mem (hf h₁ q₁) (hf h₂ q₂))
      (markedBound j _)
    simp only [List.map_nil, show entryProd ([] : List (BracketEntry (n + 1))) = 1 from rfl,
      show entryProd ([] : List (BracketEntry (n + 3))) = 1 from rfl, mul_one] at h
    have hG : G (entryProd (m.map (leafEntry p)) *
        (leafDoubled p (f₁.2.2 * f₂.2.2) - pairTerm p f₁ f₂)) ∈ yGraphFiltration ℚ (j + 1) :=
      hpair h₁ h₂ q₁ q₂
    rw [mul_sub, map_sub] at hG
    have h' := Submodule.smul_mem _ (1 / 2 : ℚ) hG
    convert sub_mem h h' using 1
    rw [smul_sub]
    abel
  have h₁ := hside he₁ he₂ hp₁ hp₂
  have h₂ := hside he₁.inv he₂.inv hp₁ hp₂
  have hG : G (entryProd (m.map (leafEntry p)) *
      (pairTerm p (invEntry e₁) (invEntry e₂) - pairTerm p e₁ e₂)) ∈ yGraphFiltration ℚ (j + 1) :=
    hinv
  rw [mul_sub, map_sub] at hG
  have h₃ := Submodule.smul_mem _ (1 / 2 : ℚ) hG
  convert add_mem (sub_mem h₁ h₂) h₃ using 1
  simp only [invEntry, mul_sub, mul_one, map_sub, smul_sub]
  abel

end Canon.BraidGroup

end
