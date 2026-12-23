/-
The differential of the functional of a closed disc.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.BlockOperation

/-!
# The differential of the functional of a disc

The functional of a disc fails to be a chain map by the sum over the blocks of consecutive slots,
not containing the last one, of the functional of the smaller disc that takes in the operation on
the block.

## Main results

* `d_discFunctional`: the differential of a functional on named intervals.
* `pairing_relationTerm`: a summand as the functional of a smaller disc after a smaller operation.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization.UnitalExtendedCalabiYau

open IntervalFunctor Emitter Absorber

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ} {M : List Λ}

/-- A summand of the A∞ relation on named intervals. -/
theorem perm_relationTerm (hL : 2 ≤ M.length) {r s : ℕ} (h : r + s < M.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ M.length) {A B C : List ι} {m o : ι}
    (hA : A.map lab = arcs (M.take (r + 1))) (hB : B.map lab = arcs (block M r s))
    (hC : C.map lab = arcs (M.drop (r + s)))
    (hm : lab m = span (block M r s) (block_ne_nil M r s h))
    (ho : lab o = span M (List.ne_nil_of_length_pos (by omega))) {S : List ι}
    (hN : ((((S ++ A) ++ B) ++ C) ++ [m]).Nodup) (x : Φ.obj ((S ++ ((A ++ B) ++ C)).map lab)) :
    Φ.perm (IntervalPerm.ofEq (show S.map lab ++ [span M (List.ne_nil_of_length_pos (by omega))] =
        (S ++ [o]).map lab by simp [ho]))
      (Φ.toIntervalFunctor.relationTerm Φ.act M hL r s h hs hs' (S.map lab)
        (Φ.perm (IntervalPerm.ofEq (show (S ++ ((A ++ B) ++ C)).map lab = S.map lab ++ arcs M by
          rw [arcs_eq_block M r s h]; simp [hA, hB, hC])) x)) =
      Φ.slotAct lab (.mult (outer M r s) (by have := length_outer M r s h hs'; omega))
        (show ((A ++ [m]) ++ C).map lab = arcs (outer M r s) by
          rw [← arcs_outer M r s h]; simp [hA, hC, hm])
        (show [o].map lab = [span (outer M r s) (List.ne_nil_of_length_pos
            (by have := length_outer M r s h hs'; omega))] by
          rw [span_outer M r s h _ (List.ne_nil_of_length_pos (by omega))]; simp [ho]) S
        (Φ.relabel lab (((S ++ A) ++ C) ++ [m]) (S ++ ((A ++ [m]) ++ C))
          (Φ.slotAct lab (.mult (block M r s) (by have := length_block M r s h hs; omega)) hB
            (show [m].map lab = [span (block M r s) _] by simp [hm]) ((S ++ A) ++ C)
            (Φ.relabel lab (S ++ ((A ++ B) ++ C)) (((S ++ A) ++ C) ++ B) x))) := by
  classical
  have h₁ : (((S ++ A) ++ B) ++ C).Nodup := hN.of_append_left
  have h₂ : (((S ++ A) ++ C) ++ [m]).Nodup :=
    hN.sublist (((List.sublist_append_left (S ++ A) B).append_right C).append_right [m])
  have h₃ : ((S ++ A ++ C) ++ [m]).Perm (S ++ A ++ [m] ++ C) := by
    simp only [List.append_assoc]
    exact (List.perm_append_comm.append_left _).append_left _
  have h₄ : ((S ++ A ++ [m]) ++ C).Nodup := h₃.nodup_iff.1 h₂
  rw [← Φ.relabel_trans (T := ((S ++ A) ++ B) ++ C) (U := ((S ++ A) ++ C) ++ B) (by simp) x,
    Φ.relabel_eq_ofEq (show S ++ ((A ++ B) ++ C) = ((S ++ A) ++ B) ++ C by simp)
      (by simpa using h₁), Φ.relabel_swapLast h₁,
    ← Φ.relabel_trans (T := ((S ++ A) ++ [m]) ++ C) (U := S ++ ((A ++ [m]) ++ C)) h₃,
    Φ.relabel_swapLast h₂,
    Φ.relabel_eq_ofEq (show ((S ++ A) ++ [m]) ++ C = S ++ ((A ++ [m]) ++ C) by simp) h₄]
  simp only [slotAct, IntervalFunctor.relationTerm, IntervalFunctor.actBetween,
    LinearMap.comp_apply, Φ.perm_ofEq_trans]
  have gen : ∀ (α a b c e γ δ : List (Λ × Λ)) (_ : a = arcs (M.take (r + 1)))
      (_ : b = arcs (block M r s)) (_ : c = arcs (M.drop (r + s)))
      (_ : e = [span (block M r s) (block_ne_nil M r s h)]) (_ : γ = α ++ a) (_ : δ = γ ++ c)
      (k₁ : 3 ≤ (block M r s).length) (k₂ : 3 ≤ (outer M r s).length) (X X' Y : List (Λ × Λ))
      (x : Φ.obj X) (p₀ : X = X')
      (p₁ : X' = ((α ++ arcs (M.take (r + 1))) ++ arcs (block M r s)) ++ arcs (M.drop (r + s)))
      (p₂ : ((α ++ arcs (M.take (r + 1))) ++ [span (block M r s) (block_ne_nil M r s h)]) ++
          arcs (M.drop (r + s)) = α ++ Disc.source (.mult (outer M r s) k₂))
      (p₃ : α ++ Disc.target (.mult (outer M r s) k₂) = Y)
      (q₁ : X = (γ ++ b) ++ c) (q₂ : (γ ++ c) ++ b = δ ++ Disc.source (.mult (block M r s) k₁))
      (q₃ : δ ++ Disc.target (.mult (block M r s) k₁) = (γ ++ c) ++ e)
      (q₄ : (γ ++ e) ++ c = α ++ Disc.source (.mult (outer M r s) k₂)),
      Φ.perm (IntervalPerm.ofEq p₃) (Φ.act (.mult (outer M r s) k₂) α
          (Φ.perm (IntervalPerm.ofEq p₂)
            (Φ.perm (IntervalPerm.swapLast (α ++ arcs (M.take (r + 1))) (arcs (M.drop (r + s)))
                [span (block M r s) (block_ne_nil M r s h)])
              (Φ.act (.mult (block M r s) k₁)
                ((α ++ arcs (M.take (r + 1))) ++ arcs (M.drop (r + s)))
                (Φ.perm (IntervalPerm.swapLast (α ++ arcs (M.take (r + 1))) (arcs (block M r s))
                    (arcs (M.drop (r + s))))
                  (Φ.perm (IntervalPerm.ofEq p₁) (Φ.perm (IntervalPerm.ofEq p₀) x))))))) =
        Φ.perm (IntervalPerm.ofEq p₃) (Φ.act (.mult (outer M r s) k₂) α
          (Φ.perm (IntervalPerm.ofEq q₄) (Φ.perm (IntervalPerm.swapLast γ c e)
            (Φ.perm (IntervalPerm.ofEq q₃) (Φ.act (.mult (block M r s) k₁) δ
              (Φ.perm (IntervalPerm.ofEq q₂) (Φ.perm (IntervalPerm.swapLast γ b c)
                (Φ.perm (IntervalPerm.ofEq q₁) x)))))))) := by
    rintro α _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl k₁ k₂ X X' Y x _ _ _ _ _ _ _ _
    rw [Φ.perm_ofEq_trans]
    congr 3
    refine Eq.trans ?_ (congrArg _ (Φ.perm_ofEq_self _ _).symm)
    congr 2
    exact (Φ.perm_ofEq_self _ _).symm
  exact gen (S.map lab) (A.map lab) (B.map lab) (C.map lab) ([m].map lab) ((S ++ A).map lab)
    (((S ++ A) ++ C).map lab) hA hB hC (by simp [hm]) List.map_append List.map_append _ _ _ _ _ x
    _ _ _ _ _ _ _ _

variable (hM : 3 ≤ M.length) {n : ℤ}

/-- The differential of the functional of a disc with at least three slots. -/
theorem d_discFunctional (hne : M ≠ []) (e : (((M.length - 3 : ℕ) : ℤ) + dim) = n) {I : List ι}
    {o z : ι} (hI : I.map lab = arcs M) (hz : lab z = (M.getLast hne, M.head hne))
    (ho : lab o = (M.head hne, M.getLast hne)) {S : List ι}
    (hN : (((S ++ [z]) ++ I) ++ [o]).Nodup) (x : Φ.obj ((S ++ (I ++ [z])).map lab)) :
    Φ.d _ ((Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (I ++ [z])
        (by rw [List.map_append, hI, List.map_singleton, hz, closedArcs_of_ne_nil hne])).app S x) =
      n.negOnePow • (Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (I ++ [z])
          (by rw [List.map_append, hI, List.map_singleton, hz, closedArcs_of_ne_nil hne])).app S
          (Φ.d _ x) +
        ∑ r ∈ Finset.range M.length, ∑ s ∈ Finset.range M.length,
          if h : r + s < M.length ∧ 2 ≤ s ∧ s + 2 ≤ M.length then
            ((dim + 1) * ((M.length : ℤ) + 1) + dim + 1 +
                ((r : ℤ) + s * ((M.length : ℤ) - 1 - r - s))).negOnePow •
              (Absorber.ofDisc (Φ := Φ) (.pairing (M.head hne) (M.getLast hne)) rfl [o, z]
                  (by simp [Disc.source, ho, hz])).app S
                (Φ.relabel lab ((S ++ [z]) ++ [o]) (S ++ [o, z])
                  (Φ.perm (IntervalPerm.ofEq
                      (show (S ++ [z]).map lab ++ [span M hne] = ((S ++ [z]) ++ [o]).map lab by
                        simp [span, ho]))
                    (Φ.toIntervalFunctor.relationTerm Φ.act M (by omega) r s h.1 h.2.1 h.2.2
                      ((S ++ [z]).map lab)
                      (Φ.perm (IntervalPerm.ofEq
                          (show ((S ++ [z]) ++ I).map lab = (S ++ [z]).map lab ++ arcs M by
                            simp [hI]))
                        (Φ.relabel lab (S ++ (I ++ [z])) ((S ++ [z]) ++ I) x)))))
          else 0 := by
  rw [discFunctional_app_eq hM hne e hI hz ho hN]
  erw [discFunctional_app_eq hM hne e hI hz ho hN]
  set P := Absorber.ofDisc (Φ := Φ) (lab := lab) (.pairing (M.head hne) (M.getLast hne)) rfl [o, z]
    (by simp [Disc.source, ho, hz])
  have hP : ∀ y, Φ.d _ (P.app S y) = dim.negOnePow • P.app S (Φ.d _ y) := by
    intro y
    show Φ.d _ (Φ.relabel lab (S ++ []) S (Φ.slotAct lab (.pairing (M.head hne) (M.getLast hne))
        (show [o, z].map lab = _ by simp [Disc.source, ho, hz]) (O := []) rfl S y)) = _
    rw [Φ.d_relabel]
    erw [Φ.d_slotAct]
    simp only [IntervalFunctor.discBoundary, LinearMap.zero_apply, map_zero, add_zero,
      LinearMap.map_smul_of_tower]
    rfl
  rw [LinearMap.map_smul_of_tower]
  erw [hP]
  erw [Φ.d_relabel, Φ.d_slotAct, Φ.d_relabel]
  simp only [IntervalFunctor.discBoundary, IntervalFunctor.relationSum, map_add,
    LinearMap.map_smul_of_tower, smul_add, smul_smul, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (congrArg (· • _) ?_) ?_
  · simp only [discSign, Disc.deg, ← Int.negOnePow_add]
    rw [Int.negOnePow_eq_iff]
    exact ⟨0, by omega⟩
  · have gen : ∀ {X Y Z : List (Λ × Λ)} (F : Φ.obj Y →ₗ[K] Φ.obj Z) (v : Φ.obj X) (c : ℤˣ)
        (p : ℕ → ℕ → Prop) [∀ r s, Decidable (p r s)] (k k' : ℕ → ℕ → ℤˣ)
        (g : ∀ r s, p r s → (Φ.obj X →ₗ[K] Φ.obj Y)) (_ : ∀ r s, -(c * k r s) = k' r s)
        (t : Finset ℕ),
        c • F ((∑ r ∈ t, ∑ s ∈ t, -(if h : p r s then (k r s : ℤ) • g r s h else 0)) v) =
          ∑ r ∈ t, ∑ s ∈ t, if h : p r s then k' r s • F (g r s h v) else 0 := by
      intro X Y Z F v c p _ k k' g hk t
      simp only [LinearMap.sum_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · simp [← hk, Units.smul_def, mul_smul]
      · simp
    refine (gen (P.app S ∘ₗ Φ.relabel lab ((S ++ [z]) ++ [o]) (S ++ [o, z]) ∘ₗ
      Φ.perm (IntervalPerm.ofEq (show (S ++ [z]).map lab ++ [span M hne] =
        ((S ++ [z]) ++ [o]).map lab by simp [span, ho]))) _ _
      (fun r s => r + s < M.length ∧ 2 ≤ s ∧ s + 2 ≤ M.length)
      (fun r s => ((r : ℤ) + s * ((M.length : ℤ) - 1 - r - s)).negOnePow)
      (fun r s => ((dim + 1) * ((M.length : ℤ) + 1) + dim + 1 +
        ((r : ℤ) + s * ((M.length : ℤ) - 1 - r - s))).negOnePow) _ ?_ _).trans ?_
    · intro r s
      simp only [discSign, ← Int.negOnePow_add, ← Int.negOnePow_succ]
      rw [Int.negOnePow_eq_iff]
      exact ⟨0, by ring⟩
    · rfl

/-- A summand in the differential of a disc is the functional of a smaller disc that takes in
the operation on a block. -/
theorem pairing_relationTerm (hne : M ≠ []) {r s : ℕ} (h : r + s < M.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ M.length) {A B C : List ι} {m o z : ι}
    (e : ((((outer M r s).length - 3 : ℕ) : ℤ) + dim) = n)
    (hA : A.map lab = arcs (M.take (r + 1))) (hB : B.map lab = arcs (block M r s))
    (hC : C.map lab = arcs (M.drop (r + s)))
    (hm : lab m = span (block M r s) (block_ne_nil M r s h))
    (ho : lab o = span M hne) (hz : lab z = (M.getLast hne, M.head hne)) {S : List ι}
    (hN : (((((S ++ [z]) ++ A) ++ B) ++ C) ++ [m]).Nodup)
    (hN' : (((S ++ [z]) ++ ((A ++ [m]) ++ C)) ++ [o]).Nodup)
    (x : Φ.obj ((S ++ (((A ++ B) ++ C) ++ [z])).map lab)) :
    discSign dim (outer M r s).length •
      (Absorber.ofDisc (Φ := Φ) (.pairing (M.head hne) (M.getLast hne)) rfl [o, z]
          (by simp [Disc.source, ho, hz, span])).app S
        (Φ.relabel lab ((S ++ [z]) ++ [o]) (S ++ [o, z])
          (Φ.perm (IntervalPerm.ofEq
              (show (S ++ [z]).map lab ++ [span M hne] = ((S ++ [z]) ++ [o]).map lab by simp [ho]))
            (Φ.toIntervalFunctor.relationTerm Φ.act M (by omega) r s h hs hs'
              ((S ++ [z]).map lab)
              (Φ.perm (IntervalPerm.ofEq
                  (show ((S ++ [z]) ++ ((A ++ B) ++ C)).map lab = (S ++ [z]).map lab ++ arcs M by
                    rw [arcs_eq_block M r s h]; simp [hA, hB, hC]))
                (Φ.relabel lab (S ++ (((A ++ B) ++ C) ++ [z])) ((S ++ [z]) ++ ((A ++ B) ++ C))
                  x))))) =
      (Absorber.ofOperator
          ((Φ.discFunctional (outer M r s) (List.ne_nil_of_length_pos
            (by have := length_outer M r s h hs'; omega))).castDeg e) (((A ++ [m]) ++ C) ++ [z])
          (by
            have ho' := span_outer M r s h (List.ne_nil_of_length_pos
              (by have := length_outer M r s h hs'; omega)) hne
            simp only [span, List.cons.injEq, Prod.mk.injEq, and_true] at ho'
            rw [List.map_append, List.map_singleton, hz, closedArcs_of_ne_nil
              (List.ne_nil_of_length_pos
              (by have := length_outer M r s h hs'; omega)), ho'.1, ho'.2,
              ← arcs_outer M r s h]
            simp [hA, hC, hm])).app S
        (Φ.relabel lab ((((S ++ [z]) ++ A) ++ C) ++ [m]) (S ++ (((A ++ [m]) ++ C) ++ [z]))
          (Φ.slotAct lab (.mult (block M r s) (by have := length_block M r s h hs; omega)) hB
            (show [m].map lab = [span (block M r s) _] by simp [hm]) (((S ++ [z]) ++ A) ++ C)
            (Φ.relabel lab (S ++ (((A ++ B) ++ C) ++ [z]))
              ((((S ++ [z]) ++ A) ++ C) ++ B) x))) := by
  classical
  have hlen := length_outer M r s h hs'
  have ho' := span_outer M r s h (List.ne_nil_of_length_pos (by omega)) hne
  simp only [span, List.cons.injEq, Prod.mk.injEq, and_true] at ho'
  rw [discFunctional_app_eq (M := outer M r s) hlen _ e (I := (A ++ [m]) ++ C) (o := o) (z := z)
      (by rw [← arcs_outer M r s h]; simp [hA, hC, hm]) (by rw [hz, ho'.1, ho'.2])
      (by rw [ho, ho'.1, ho'.2]; rfl) hN',
    perm_relationTerm (by omega) h hs hs' hA hB hC hm ho hN]
  rw [Φ.relabel_trans (List.perm_iff_count.2 fun t => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega),
    Φ.relabel_trans (List.perm_iff_count.2 fun t => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega)]
  have gen : ∀ (p q p' q' : Λ) (_ : p = p') (_ : q = q')
      (h₁ : [o, z].map lab = (Disc.pairing p q).source)
      (h₂ : [o, z].map lab = (Disc.pairing p' q').source) (w : Φ.obj ((S ++ [o, z]).map lab)),
      (Absorber.ofDisc (Φ := Φ) (.pairing p q) rfl [o, z] h₁).app S w =
        (Absorber.ofDisc (Φ := Φ) (.pairing p' q') rfl [o, z] h₂).app S w := by
    rintro p q _ _ rfl rfl _ _ _
    rfl
  exact congrArg _ (gen _ _ _ _ ho'.1.symm ho'.2.symm _ _ _)

end ChainFactorization.UnitalExtendedCalabiYau
