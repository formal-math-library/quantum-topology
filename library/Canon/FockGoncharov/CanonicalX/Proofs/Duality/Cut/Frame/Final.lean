import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Grow
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Rigidity
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Select
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Terms
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.TieData

/-!
# A grown frame gives a strict extreme monomial

Twist the positive classes of a grown list, choose the ties on the face where all other classes
vanish, and take the point of the frame with a large weight of the classes and these ties: it has
a single monomial of largest weight, and the states at it are strict.

## Main statements

* `IsFrame.isPeelable`: the end of the peeling step.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX Stable

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  {L : List (E × E)} {T : List (Tree E)}

/-- **The end of the peeling step.** A frame with a list of positive classes, on whose face the
other classes are not positive, vanish together and have the thresholds there, gives a strict
extreme monomial. -/
theorem IsFrame.isPeelable {D : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (aAtlas Γ)) (hhom : IsHomogeneous Γ D f) {w : List E} {P : LPoly E}
    (hP : evalLP (aAtlas Γ w) P = f) (hF : IsFrame (flips Γ w) L T (DegConst Γ f w))
    {A : List (E → ℤ)} (hA : ∀ x ∈ A, x ∈ classes L T)
    (hpos : IsPositiveList P.coeff.support A)
    (hle : ∀ x ∈ classes L T, x ∉ A → ∀ m ∈ face P.coeff.support A, pairing x m ≤ 0)
    (hzero : ∃ m ∈ face P.coeff.support A, ∀ x ∈ classes L T, x ∉ A → pairing x m = 0)
    (hnode : ∀ (q a b : E × Bool) (tA tB : Branch E),
      (q, Branch.node a b tA tB) ∈ parts T → (Branch.node a b tA tB).vec ∉ A →
      ∀ m ∈ face P.coeff.support A, (∀ x ∈ classes L T, x ∉ A → pairing x m = 0) →
        0 ≤ m a.1 ∧ m b.1 + value m tB ≤ 0) :
    SpanA.IsPeelable Γ f := by
  classical
  obtain ⟨m₀, hm₀, hm₀Z⟩ := hzero
  -- twisting the positive classes
  obtain ⟨u, φ, hfl, hfix, hR⟩ := hF.exists_twisted hf hP (fun x hx y hy => hF.compatible hx hy)
    (fun x hx => ⟨let ⟨l, hl⟩ := hF.exists_oneLeg hx; ⟨l, 2, hl⟩, hF.hasNonnegCorners hx,
      fun z hz hs => hF.eq_zero_of_shear_eq_zero hx hz hs⟩) hA hpos
  obtain ⟨R, hRe⟩ := exists_evalLP_aAtlas Γ hf (w ++ u)
  obtain ⟨hface, hφ⟩ := hR R hRe
  have hw' : flips Γ (w ++ u) = flips Γ w := by rw [flips_append, hfl]
  have hdeg : ∀ h, DegConst Γ f w h → ∀ n ∈ R.coeff.support, 0 ≤ pairing h n := by
    intro h hh n hn
    have hfix' : tropAChart (flips Γ w) h u = h := hfix h fun y hy => by
      obtain ⟨l, hl⟩ := hF.exists_oneLeg (hA y hy)
      exact compatible_of_shear_eq_zero hl (hF.hasNonnegCorners (hA y hy))
        fun e _ => congrFun hh.1 e
    obtain ⟨-, t, ht, hQ⟩ := hh.chart hf (u := u)
    rw [hfix'] at hQ
    exact (hQ R hRe n hn).symm ▸ ht
  -- the other classes on the new face
  set S := face R.coeff.support A with hS
  set Z := (classes L T).toFinset.filter (· ∉ A) with hZ
  have memZ : ∀ {x}, x ∈ Z ↔ x ∈ classes L T ∧ x ∉ A := fun {x} => by simp [hZ]
  have back : ∀ n ∈ S, ∃ k ∈ face P.coeff.support A, φ k = n := fun n hn =>
    Finset.mem_image.1 (hface ▸ hn)
  have hle' : ∀ x ∈ Z, ∀ n ∈ S, pairing x n ≤ 0 := fun x hx n hn => by
    obtain ⟨k, hk, rfl⟩ := back n hn
    rw [(hφ k hk).1 x (memZ.1 hx).1]
    exact hle x (memZ.1 hx).1 (memZ.1 hx).2 k hk
  have hn₀ : φ m₀ ∈ S := hface.symm ▸ Finset.mem_image_of_mem φ hm₀
  have hn₀Z : ∀ x ∈ Z, pairing x (φ m₀) = 0 := fun x hx => by
    rw [(hφ m₀ hm₀).1 x (memZ.1 hx).1]
    exact hm₀Z x (memZ.1 hx).1 (memZ.1 hx).2
  set n₀ := φ m₀
  obtain ⟨c, hc, htop₀⟩ := exists_zero_weight R.coeff.support A Z hle' ⟨n₀, hn₀, hn₀Z⟩
  set v₀ := (∑ i, c i • A.get i) + ∑ x ∈ Z, x with hv₀
  obtain ⟨hn₀s, hn₀max⟩ := mem_top.1 ((htop₀ n₀).2 ⟨hn₀, hn₀Z⟩)
  have htop : IsTopWeight v₀ R (pairing v₀ n₀) := ⟨hn₀max, n₀, hn₀s, rfl⟩
  have hiff₀ : ∀ m, (m ∈ R.coeff.support ∧ pairing v₀ m = pairing v₀ n₀) ↔
      m ∈ S ∧ ∀ x ∈ Z, pairing x m = 0 := fun m => by
    rw [hS, ← htop₀, mem_top]
    exact ⟨fun ⟨hm, he⟩ => ⟨hm, fun k hk => he ▸ hn₀max k hk⟩,
      fun ⟨hm, hm'⟩ => ⟨hm, le_antisymm (hn₀max m hm) (hm' n₀ hn₀s)⟩⟩
  -- the terms
  set U := terms L T with hU
  have hUnd : (U.map Prod.fst).Nodup := hF.nodup_terms
  have hUinj : Function.Injective fun i : Fin U.length => (U.get i).1 := fun i j h => by
    have hi : i.1 < (U.map Prod.fst).length := by rw [List.length_map]; exact i.2
    have hj : j.1 < (U.map Prod.fst).length := by rw [List.length_map]; exact j.2
    exact Fin.ext ((hUnd.getElem_inj_iff (hi := hi) (hj := hj)).1 (by simpa using h))
  set tiev : Fin U.length → E → ℤ := fun i => (U.get i).2
  set val : Fin U.length → ℤ := fun i => pairing (U.get i).1 n₀ with hvaldef
  have hsameval : ∀ x ∈ classes L T, ∀ n, (n ∈ S ∧ ∀ y ∈ Z, pairing y n = 0) →
      pairing x n = pairing x n₀ := by
    intro x hx n ⟨hn, hnZ⟩
    by_cases h : x ∈ A
    · exact pairing_eq_of_mem_face _ _ h n hn n₀ hn₀
    · rw [hnZ x (memZ.2 ⟨hx, h⟩), hn₀Z x (memZ.2 ⟨hx, h⟩)]
  have hsum0 : ∀ k ∈ R.coeff.support, ∀ n ∈ R.coeff.support, ∀ p,
      (XTropicalPoint.ofCoord (k - n) : XTropicalPoint (flips Γ w)).holeSum p = 0 := by
    rw [← hw']
    intro k hk n hn p
    have h1 := SpanA.chartDegree_eq_of_mem_support hhom hRe hk
    have h2 := SpanA.chartDegree_eq_of_mem_support hhom hRe hn
    obtain ⟨p, rfl⟩ := (flipsHole Γ (w ++ u)).surjective p
    have h := (congrFun h1 p).trans (congrFun h2 p).symm
    simp only [chartDegree, monomialDegree] at h
    rw [← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
  have hsep : ∀ k ∈ R.coeff.support, pairing v₀ k = pairing v₀ n₀ → ∀ n ∈ R.coeff.support,
      pairing v₀ n = pairing v₀ n₀ → (∀ i, pairing (tiev i) k = pairing (tiev i) n) → k = n := by
    intro k hk hkt n hn hnt htie
    refine sub_eq_zero.1 (hF.eq_zero_of_terms (hsum0 k hk n hn) fun x hx => ?_)
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨?_, ?_⟩
    · rw [pairing_sub_right, hsameval _ (fst_mem_classes hx) k ((hiff₀ k).1 ⟨hk, hkt⟩),
        hsameval _ (fst_mem_classes hx) n ((hiff₀ n).1 ⟨hn, hnt⟩), sub_self]
    · rw [pairing_sub_right, sub_eq_zero]
      exact htie i
  -- the selection
  obtain ⟨η, m, K₀, hη, hm, hmt, hzband, htopK⟩ :=
    exists_tie_selection hf hRe htop tiev val hsep
  have hmF := (hiff₀ m).1 ⟨hm, hmt⟩
  obtain ⟨hmS, hmZ⟩ := hmF
  obtain ⟨m', hm', hφm⟩ := back m hmS
  have hkeep : ∀ x ∈ classes L T, pairing x m = pairing x m' := fun x hx =>
    hφm ▸ (hφ m' hm').1 x hx
  have hm'Z : ∀ x ∈ classes L T, x ∉ A → pairing x m' = 0 := fun x hx hxA =>
    hkeep x hx ▸ hmZ x (memZ.2 ⟨hx, hxA⟩)
  have hval0 : ∀ x ∈ classes L T, 0 ≤ pairing x m := fun x hx => by
    by_cases h : x ∈ A
    · rw [hkeep x hx]
      exact (pos_of_isPositiveList hpos x h m' hm').le
    · exact (hmZ x (memZ.2 ⟨hx, h⟩)).ge
  have hband : ∀ p ∈ L, 0 ≤ m p.1 + m p.2 ∧ m p.1 ≤ 0 := by
    intro p hp
    have hcl : bandClass p.1 p.2 ∈ classes L T :=
      List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    refine ⟨by have := hval0 _ hcl; rwa [IsBand.pairing_bandClass] at this, ?_⟩
    by_cases hpA : bandClass p.1 p.2 ∈ A
    · exact hφm ▸ (hφ m' hm').2.2.2 p hp hpA
    obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩) :
      (bandClass p.1 p.2, Pi.single p.1 1 - Pi.single p.2 1) ∈ U)
    set Z' := Z.erase (bandClass p.1 p.2) with hZ'
    obtain ⟨c', -, htop'⟩ := exists_zero_weight R.coeff.support A Z'
      (fun x hx => hle' x (Finset.mem_of_mem_erase hx))
      ⟨n₀, hn₀, fun x hx => hn₀Z x (Finset.mem_of_mem_erase hx)⟩
    set v' := (∑ i, c' i • A.get i) + ∑ x ∈ Z', x with hv'
    obtain ⟨-, hn'max⟩ :=
      mem_top.1 ((htop' n₀).2 ⟨hn₀, fun x hx => hn₀Z x (Finset.mem_of_mem_erase hx)⟩)
    have hshear : ∀ e, (e = p.1 ∨ e = p.2) → shear (flips Γ w) v' e = 0 := fun e he =>
      shear_combination_eq_zero _ c'
        (fun x hx => hF.shear_band_eq_zero hp (hA x hx) (fun h => hpA (h ▸ hx)) he)
        fun x hx => hF.shear_band_eq_zero hp (memZ.1 (Finset.mem_of_mem_erase hx)).1
          (Finset.ne_of_mem_erase hx) he
    have hiff' : ∀ m, (m ∈ R.coeff.support ∧ pairing v' m = pairing v' n₀) ↔
        m ∈ S ∧ ∀ x ∈ Z', pairing x m = 0 := fun m => by
      rw [hS, ← htop', mem_top]
      exact ⟨fun ⟨hm, he⟩ => ⟨hm, fun k hk => he ▸ hn'max k hk⟩,
        fun ⟨hm, hm'⟩ => ⟨hm, le_antisymm (hn'max m hm) (hm' n₀ hn₀s)⟩⟩
    have hbZ : bandClass p.1 p.2 ∈ Z := memZ.2 ⟨hcl, hpA⟩
    refine hzband i p.1 p.2 v' (pairing v' n₀) ?_ (congrArg Prod.snd hi)
      (hw'.symm ▸ hF.bands.2 p hp)
      (hw'.symm ▸ hshear _ (Or.inl rfl)) (hw'.symm ▸ hshear _ (Or.inr rfl)) ⟨hn'max, n₀, hn₀s, rfl⟩
      (fun k hk hkt => hle' _ hbZ k ((hiff' k).1 ⟨hk, hkt⟩).1)
      (fun k hk => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩) fun j => ?_
    · exact (congrArg (fun t => pairing t.1 n₀) hi).trans (hn₀Z _ hbZ)
    · obtain ⟨hkS, hk0⟩ := (hiff' k).1 ⟨hk, h1⟩
      refine ((hiff₀ k).2 ⟨hkS, fun x hx => ?_⟩).2
      by_cases hxb : x = bandClass p.1 p.2
      · exact hxb ▸ h2
      · exact hk0 x (Finset.mem_erase.2 ⟨hxb, hx⟩)
    · obtain ⟨hkS, hk0⟩ := (hiff₀ k).1 ⟨hk, h⟩
      exact ⟨((hiff' k).2 ⟨hkS, fun x hx => hk0 x (Finset.mem_of_mem_erase hx)⟩).2,
        hk0 _ hbZ⟩
    · rcases terms_cases (List.get_mem U j) with ⟨p', hp', hj⟩ | ⟨q, x, y, tx, ty, hs, hj⟩
      · by_cases hpp : p' = p
        · subst hpp
          refine Or.inl ⟨congrArg Prod.snd (hj.trans hi.symm), ?_⟩
          show pairing (U.get j).1 n₀ = 0
          rw [hj]
          exact hn₀Z _ hbZ
        · have n : ∀ e e', (e = p.1 ∨ e = p.2) → (e' = p'.1 ∨ e' = p'.2) → e ≠ e' :=
            fun e e' he he' h => hpp (hF.bands.eq_of_mem hp' hp (by
              rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> tauto))
          refine Or.inr ?_
          simp only [tiev, hj]
          simp [n p.1 p'.1 (Or.inl rfl) (Or.inl rfl), n p.1 p'.2 (Or.inl rfl) (Or.inr rfl),
            n p.2 p'.1 (Or.inr rfl) (Or.inl rfl), n p.2 p'.2 (Or.inr rfl) (Or.inr rfl)]
      · obtain ⟨x0, x1⟩ := (hF.part hs).2.1.1.1 p hp
        obtain ⟨y0, y1⟩ := (hF.part hs).2.1.1.2 p hp
        refine Or.inr ?_
        simp only [tiev, hj]
        simp [Stable.tie, Ne.symm x0, Ne.symm x1, Ne.symm y0, Ne.symm y1]
  have hval : ∀ q ∈ parts T, 0 ≤ value m q.2 := fun q hq => by
    rw [← Branch.pairing_vec]
    exact hval0 _ (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩))
  have hthr : ∀ q ∈ parts T, ∀ p₁ p₂ t₁ t₂, q.2 = Branch.node p₁ p₂ t₁ t₂ →
      0 ≤ m p₁.1 ∧ m p₂.1 + value m t₂ ≤ 0 := by
    rintro ⟨q, s⟩ hs p₁ p₂ t₁ t₂ rfl
    by_cases hv : (Branch.node p₁ p₂ t₁ t₂).vec ∈ A
    · have h := (hφ m' hm').2.2.1 q p₁ p₂ t₁ t₂ hs hv
      rwa [hφm, Branch.pairing_vec] at h
    have hcoord : ∀ e, (e = p₁.1 ∨ e = p₂.1) → m e = m' e := fun e he => hφm ▸
      (hφ m' hm').2.1 e fun x hx => hF.shear_eq_zero hs he (hA x hx) fun h => hv (h ▸ hx)
    have h2 : value m t₂ = value m' t₂ := by
      rw [← Branch.pairing_vec, ← Branch.pairing_vec]
      refine hkeep _ (List.mem_append_left _ (List.mem_map.2 ⟨(p₂, t₂), ?_, rfl⟩))
      exact (mem_parts_children (fun c hc => ⟨(hF.tree c hc).2.2.2.1, (hF.tree c hc).2.2.2.2.1⟩)
        hs (hF.part hs).2.1.2.1 (hF.part hs).2.1.2.2).2
    rw [hcoord _ (Or.inl rfl), hcoord _ (Or.inr rfl), h2]
    exact hnode q p₁ p₂ t₁ t₂ hs hv m' hm' hm'Z
  -- the constants
  set η' : (E → ℤ) → ℤ := Function.extend (fun i => (U.get i).1) η fun _ => -2 with hη'
  have hη'le : ∀ x, η' x ≤ -2 := fun x => by
    rw [hη', Function.extend_def]
    split_ifs
    exacts [hη _, le_rfl]
  obtain ⟨K, R', N, B, hK, M₁, hdata⟩ := exists_isTieData hband hval hthr η' hη'le K₀
  obtain ⟨M₀, hM₀⟩ := htopK K hK
  set M := max (max M₀ M₁) 0
  set κ : (E → ℤ) → ℤ := fun x =>
    M * ((∑ j, if A.get j = x then c j else 0) + if x ∈ Z then 1 else 0) with hκ
  set s : (E → ℤ) → ℤ := fun x => K * pairing x m + η' x with hs
  have hcoef : ∀ x j, 0 ≤ if A.get j = x then c j else (0 : ℤ) := fun x j => by
    split_ifs
    exacts [(hc j).le, le_rfl]
  have hκge : ∀ x ∈ classes L T, M ≤ κ x := fun x hx => by
    refine le_mul_of_one_le_right (le_max_right _ _) ?_
    have h0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hcoef x j
    by_cases h : x ∈ A
    · obtain ⟨j, hj⟩ := List.get_of_mem h
      have h1 := Finset.single_le_sum (fun k _ => hcoef x k) (Finset.mem_univ j)
      rw [if_pos hj] at h1
      have h2 := hc j
      split_ifs <;> omega
    · rw [if_pos (memZ.2 ⟨hx, h⟩)]
      omega
  have hget : ∀ g : (E → ℤ) × (E → ℤ) → ℤ, (U.map g).sum = ∑ i, g (U.get i) := fun g => by
    conv_lhs => rw [← List.ofFn_get U, List.map_ofFn, List.sum_ofFn]
    rfl
  have hterm : ∀ y ∈ classes L T, ∀ g : (E → ℤ) → ℤ,
      ∑ i, (if y = (U.get i).1 then g (U.get i).1 else 0) = g y := fun y hy g => by
    obtain ⟨t, ht, rfl⟩ := hF.exists_term hy
    obtain ⟨i, rfl⟩ := List.get_of_mem ht
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk =>
      if_neg fun h => hk (hUinj h.symm), if_pos rfl]
  have hpair : ∀ x, pairing (framePoint L T κ s) x =
      pairing (M • v₀ + ∑ i, (K * val i + η i) • tiev i) x := by
    intro x
    have hz : pairing (∑ y ∈ Z, y) x = ∑ y ∈ Z, pairing y x := by
      simp only [pairing, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hmain : ∑ i, κ (U.get i).1 * pairing (U.get i).1 x = M * pairing v₀ x := by
      simp only [hκ, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        ite_mul, one_mul, zero_mul]
      rw [hv₀, pairing_add_left, pairing_sum_smul, hz, Finset.sum_comm]
      congr 2
      · exact Finset.sum_congr rfl fun j _ =>
          hterm _ (hA _ (A.get_mem j)) fun y => c j * pairing y x
      · rw [← Finset.sum_congr rfl fun y hy => hterm y (memZ.1 hy).1 fun y => pairing y x,
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq']
    rw [pairing_framePoint, hget, Finset.sum_add_distrib, hmain, pairing_add_left (M • v₀),
      pairing_smul_left, pairing_sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, hη', hUinj.extend_apply, hvaldef, tiev]
    rw [hsameval _ (fst_mem_classes (List.get_mem U i)) m ⟨hmS, hmZ⟩]
  have huniq := hM₀ M ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨w ++ u, framePoint L T κ s, m, R, hRe,
    ⟨huniq.1, fun k hk hne => by rw [hpair, hpair]; exact huniq.2 k hk hne⟩, ?_⟩
  rw [hw']
  refine hF.strictStates_framePoint (K := K) (R := R') (N := N) (B := B)
    (fun h hh => hdeg h hh m hm)
    (fun κ' s' h1 h2 => ?_)
    fun x hx h => hF.eq_zero_of_terms hx fun t ht => hF.pairing_terms_eq_zero h ht
  refine hdata M ((le_max_right _ _).trans (le_max_left _ _)) κ' s' (fun x hx => ?_)
    fun x hx => h2 x
  have := abs_le.1 (h1 x)
  have := hκge x hx
  omega

end ConjectureProofs.FGDuality.Cut
