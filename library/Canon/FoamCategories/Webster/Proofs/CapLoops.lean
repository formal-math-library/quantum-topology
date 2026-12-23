import Canon.FoamCategories.Webster.Proofs.CapLoopBox
import Canon.FoamCategories.Webster.Proofs.CapLoopRight

/-!
# A loop under a cap is a scalar

Lemma 7.16 of Webster's article on knot invariants and higher representation theory, on words:
a black strand that passes under the box of a cap and comes back is the scalar of the cap, on
either side of the box. The generator of the box is in the image of the longest crossings of the
blocks, where the passage under the box computes the loop.

## Main statements

* `FloerLinks.Webster.hasFrameLoops_boxRelations`: the loops are scalars.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open FurtherNotions.Webster (blockLabels_append coe_blockLabels exists_blocksLong_eq)
open FloerLinks.Webster.Stendhal (HasFrameLoops boxLabels insertBox frame frameKilled readState
  rightAct leftOuterOps rightOuterOps rightPos leftPos Reads)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lamPlus j) (hQ : IsParameterPolynomials C Q)

section Frame

variable {C hg hQ} {z : Canon.Stendhal.Triple g 2}
  {E : Canon.StendhalAlgebra hQ.toOther (boxLabels lamPlus j) g}
  (hE : 1 - E ∈ boxRelations C Q D w lamPlus j hg hQ)
  (hz : E * Canon.StendhalAlgebra.e _ _ z = E)
  {w₀ : Canon.Stendhal.Triple ν l} {p : ℕ} (h : w₀.IsGap j p)

omit [DecidableEq I] [Fintype I] in
include hE in
/-- In a frame every element is the element above the generator. -/
theorem mk_eq_mk_hom_mul (a : Canon.StendhalAlgebra hQ.toOther lamPlus (ν + g)) :
    (Submodule.Quotient.mk a : Canon.StendhalAlgebra hQ.toOther lamPlus (ν + g) ⧸
        frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) h) =
      Submodule.Quotient.mk ((frame lamPlus g h).hom hQ.toOther E * a) := by
  rw [Submodule.Quotient.eq, show a - (frame lamPlus g h).hom hQ.toOther E * a =
      (1 - (frame lamPlus g h).unit hQ.toOther) * a +
        (frame lamPlus g h).hom hQ.toOther (1 - E) * a by
    rw [map_sub, Canon.Stendhal.Placement.hom_one, sub_mul, sub_mul, one_mul]; abel]
  exact Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.subset_span ⟨a, .inl rfl⟩)
    (Submodule.subset_span ⟨a, .inr ⟨_, hE, rfl⟩⟩))

omit [DecidableEq I] [Fintype I] in
include hE hz in
/-- The generator of a frame has the bottom of the generator of the box. -/
theorem mk_one_mem_readState {pos : ℕ → ℕ} {m q₀ c₀ : ℕ} {reds : Set ℕ} {L : ℕ → I}
    (hr : Reads pos m reds q₀ c₀ L (insertBox w₀ p z)) :
    Submodule.Quotient.mk 1 ∈ readState
      (frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) h)
      (fun _ => Stendhal.mul_mem_frameKilled_right) pos m reds q₀ c₀ L := by
  show rightAct _ _ _ _ = _
  rw [Stendhal.rightAct_mk, unop_op, one_mul, mk_eq_mk_hom_mul hE h,
    mk_eq_mk_hom_mul hE h 1, mul_one]
  conv_lhs => rw [← hz, map_mul, Canon.Stendhal.Placement.hom_e, Stendhal.idem_frame,
    mul_assoc, Stendhal.e_mul_sumIdem
      (show insertBox w₀ p z ∈ {u | Reads pos m reds q₀ c₀ L u} from hr),
    ← Stendhal.idem_frame (P := hQ.toOther) h, ← Canon.Stendhal.Placement.hom_e, ← map_mul,
    hz]
  rfl

omit [DecidableEq I] [Fintype I] in
include hE in
/-- A crossing that the generator of the box kills kills the generator of a frame. -/
theorem rightAct_tau_mk_one {c : ℕ} (hc : c + 1 < Canon.KLR.size g + 2)
    (hk : E * Canon.StendhalAlgebra.tau _ _ g c = 0) :
    rightAct (frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) h)
      (fun _ => Stendhal.mul_mem_frameKilled_right)
      (op (Canon.StendhalAlgebra.tau hQ.toOther lamPlus (ν + g) (p + c)))
      (Submodule.Quotient.mk 1) = 0 := by
  obtain ⟨r', -, hc'⟩ := Stendhal.exists_hom_eq (π := frame lamPlus g h)
    (Stendhal.tau_mem_windowAlg (P := hQ.toOther) (lam := lamPlus) (ν := ν + g) (a := p)
      (n := Canon.KLR.size g + 2) (b := p + c) (by omega) (by omega))
  rw [Stendhal.rightAct_mk, unop_op, one_mul, mk_eq_mk_hom_mul hE h]
  have he : (frame lamPlus g h).hom hQ.toOther E *
      Canon.StendhalAlgebra.tau hQ.toOther lamPlus (ν + g) (p + c) =
      (frame lamPlus g h).hom hQ.toOther (E * Canon.StendhalAlgebra.tau _ _ g c) := by
    conv_rhs => rw [map_mul, (frame lamPlus g h).hom_tau hQ.toOther hc,
      show (frame lamPlus g h).offset = p from rfl, ← hc', ← mul_assoc,
      ← Canon.Stendhal.Placement.hom_one, ← map_mul, mul_one]
  rw [he, hk, map_zero, Submodule.Quotient.mk_zero]

end Frame

/-- A black strand that passes under the box of a cap and comes back is the scalar of the cap, on
either side of the box. -/
theorem hasFrameLoops_boxRelations (hw : C.IsLongestWord w)
    (hlam : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) {s : I → kˣ}
    (hs : ∀ i, (s i : k) = capScalar C Q w lamPlus j i) :
    HasFrameLoops hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) s ν := by
  intro w₀ p i h h' ho
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  set R := boxRelations C Q D w lamPlus j hg hQ
  have hR : Stendhal.HasBlackEdges R := hasBlackEdges_boxRelations hg hQ
  obtain ⟨S, hS⟩ : ∃ S, S = extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ) := ⟨_, rfl⟩
  obtain ⟨z, E, hz1, hE, hEz, hkill⟩ := exists_boxWord C (D := D) (w := w) hg hQ
  rw [← hS] at hz1 hkill
  have hcont : capContent C w lamPlus j = ((blockLabels S) : Multiset I) := by
    rw [coe_blockLabels, hS]; exact content_eq_divContent C w _
  have hn : (blockLabels S).length = Canon.KLR.size g := by
    rw [Canon.KLR.size, hg, hcont, Multiset.coe_card]
  have hz : ∀ c (hc : c < (blockLabels S).length), z.1[1 + c]? =
      some (some (blockLabels S)[c]) := fun c hc => by
    rw [hz1, show 1 + c = c + 1 from Nat.add_comm 1 c, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa using hc), List.getElem?_map,
      List.getElem?_eq_getElem hc]
    rfl
  have hz0 : z.1[0]? = some none := by rw [hz1]; rfl
  have hzn : z.1[(blockLabels S).length + 1]? = some none := by
    rw [hz1, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    rfl
  have hscal : (s i : k) = ((blockLabels S).map fun m => if m = i then (-1 : k) else
      (Q i m).coeff (Finsupp.single 0 (-C.cartan i m).toNat)).prod := by
    rw [hs, capScalar, hcont, Multiset.map_coe, Multiset.prod_coe]
  have hwlen : p < w₀.1.length := (List.getElem?_eq_some_iff.1 ho).1
  constructor
  · set pre : ℕ → I := fun r => (i :: blockLabels S).getD r i with hpre
    have hlab : ∀ r (hr : r < (blockLabels S).length), pre (r + 1) = (blockLabels S)[r] :=
      fun r hr => by
      simp [hpre, List.getD_eq_getElem?_getD, hr]
    have hpos : (w₀.1.take (p + 1)).length = p + 1 := by rw [List.length_take]; omega
    have hreads : Reads (leftPos p) (Canon.KLR.size g) {p + 1, p + Canon.KLR.size g + 2} p j pre
        (insertBox w₀ (p + 1) z) := by
      refine ⟨fun c hc => ?_, fun q hq => ?_, ?_⟩
      · rcases c with _ | c
        · rw [show leftPos p 0 = p from if_pos rfl, Stendhal.insertBox_val,
            List.append_assoc, List.getElem?_append_left (by omega),
            List.getElem?_take_of_lt (by omega), ho]
          rfl
        · rw [show leftPos p (c + 1) = p + 1 + (c + 1) from if_neg (by omega),
            Stendhal.insertBox_getElem? h' z (by omega), Nat.add_comm c 1,
            hz c (by omega), Nat.add_comm 1 c, hlab c (by omega)]
      · rcases hq with rfl | rfl
        · rw [show p + 1 = p + 1 + 0 from rfl, Stendhal.insertBox_getElem? h' z (by omega),
            hz0]
        · rw [show p + Canon.KLR.size g + 2 = p + 1 + ((blockLabels S).length + 1) by omega,
            Stendhal.insertBox_getElem? h' z (by omega), hzn]
      · rw [Stendhal.insertBox_val, List.append_assoc,
          List.take_append_of_le_length (by omega), List.take_take, min_eq_left (by omega)]
        exact h.2
    have hG : Submodule.Quotient.mk 1 ∈ (leftOuterOps R h').state pre :=
      Submodule.mem_inf.2 ⟨mk_one_mem_readState hE hEz h' hreads, by
        rw [mk_eq_mk_hom_mul hE h' 1, mul_one]; exact Stendhal.mk_mem_frameSpan E⟩
    have hset : IsPassSetting Q (leftOuterOps R h') (Stendhal.middleOps R h' p)
        (Stendhal.leftIn R h') (Stendhal.leftOut R h') (lamPlus j.castSucc)
        (Canon.KLR.size g) := Stendhal.isPassSetting_left h' hR
    obtain ⟨P, hP, hpm⟩ := hset.exists_passes C hQ hC hw.1 (pre := pre)
      (fun r hr => by simp only [← hS] at hr ⊢; exact hlab r hr) (by rw [← hS]; exact hn)
    rw [← hS] at hP hpm
    obtain ⟨v, hv, hWv⟩ := exists_blocksLong_eq hset.klr₀ (L := pre) i S 0 (by omega)
      (fun r hr => by rw [show 0 + 1 + r = r + 1 by omega]; exact hlab r hr) _ hG
      fun s₁ p' s₂ he _ r hr => by
        have hlen : (blockLabels S).length = _ := congrArg (fun t => (blockLabels t).length) he
        simp only [blockLabels_append, List.length_append, length_blockLabels_cons] at hlen
        rw [Nat.zero_add]
        exact rightAct_tau_mk_one hE h' (by omega) (hkill s₁ p' s₂ he r hr)
    refine Stendhal.slide_slideBack_sub_mem h' (L := pre) hG ?_ hR
    have hexp : (lamPlus j.succ (pre 0) : ℤ) +
        C.weightWord w.reverse (fun m => (lamPlus j.castSucc m : ℤ)) (pre 0) = 0 := by
      rw [hlam, natCast_dualWeight C hw, neg_add_cancel]
    have hloop := hP.loop_eq_smul hset hpm hexp (fun r _ => rfl) hv
    rw [show pre 0 = i from rfl] at hloop
    rw [hscal, ← hWv]
    exact hloop
  · set pre : ℕ → I := fun r => (i :: (blockLabels S).reverse).getD r i with hpre
    have hlab : ∀ r (hr : r < (blockLabels S).reverse.length), 
        pre (r + 1) = (blockLabels S).reverse[r] := fun r hr => by
      rw [List.length_reverse] at hr
      simp [hpre, List.getD_eq_getElem?_getD, hr]
    have hseq : extremalSequence C w.reverse (fun m => (lamPlus j.succ m : ℤ)) = S.reverse := by
      rw [show (fun m => (lamPlus j.succ m : ℤ)) =
          -C.weightWord w.reverse fun m => (lamPlus j.castSucc m : ℤ) from
        funext fun m => by rw [hlam, natCast_dualWeight C hw]; rfl, extremalSequence_reverse, hS]
    have hpos : (w₀.1.take p).length = p := by rw [List.length_take]; omega
    have hreads : Reads (rightPos (Canon.KLR.size g) p) (Canon.KLR.size g)
        {p, p + Canon.KLR.size g + 1} p j (pre ∘ mirrorPlace (Canon.KLR.size g))
        (insertBox w₀ p z) := by
      refine ⟨fun c hc => ?_, fun q hq => ?_, ?_⟩
      · rw [Function.comp_apply, mirrorPlace_of_le hc]
        rcases eq_or_lt_of_le hc with rfl | hc'
        · rw [rightPos, if_neg (lt_irrefl _), Stendhal.insertBox_val, List.append_assoc,
            List.getElem?_append_right (by omega),
            List.getElem?_append_right (by rw [z.length_eq, hpos]; omega),
            List.getElem?_drop, List.length_take, z.length_eq, min_eq_left hwlen.le,
            show p + (p + 2 + Canon.KLR.size g - p - (Canon.KLR.size g + 2)) = p by omega, ho,
            Nat.sub_self]
          rfl
        · rw [rightPos, if_pos hc', Nat.add_assoc,
            Stendhal.insertBox_getElem? h z (by omega),
            hz c (by omega),
            show Canon.KLR.size g - c = (blockLabels S).length - 1 - c + 1 by omega,
            hlab _ (by simp; omega), List.getElem_reverse]
          simp only [show (blockLabels S).length - 1 - ((blockLabels S).length - 1 - c) = c by
            omega]
      · rcases hq with rfl | rfl
        · exact (Stendhal.insertBox_getElem? h z (c := 0) (by omega)).trans hz0
        · rw [show p + Canon.KLR.size g + 1 = p + ((blockLabels S).length + 1) by omega,
            Stendhal.insertBox_getElem? h z (by omega), hzn]
      · rw [Stendhal.insertBox_val, List.append_assoc,
          List.take_append_of_le_length (by omega), List.take_take, min_self]
        exact h.2
    have hG : Submodule.Quotient.mk 1 ∈ (rightOuterOps R h).state pre :=
      Submodule.mem_inf.2 ⟨mk_one_mem_readState hE hEz h hreads, by
        rw [mk_eq_mk_hom_mul hE h 1, mul_one]; exact Stendhal.mk_mem_frameSpan E⟩
    have hset : IsPassSetting Q (rightOuterOps R h) (Stendhal.rightMiddleOps R h)
        (Stendhal.rightIn R h) (Stendhal.rightOut R h) (lamPlus j.succ)
        (Canon.KLR.size g) := Stendhal.isPassSetting_right h hR fun a b => hQ.symm a b
    obtain ⟨P, hP, hpm⟩ := hset.exists_passes C hQ hC (CartanDatum.IsReducedWord.reverse C hw.1)
      (pre := pre)
      (fun r hr => by
        simp only [hseq, blockLabels_reverse] at hr ⊢
        exact hlab r hr)
      (by rw [hseq, blockLabels_reverse, List.length_reverse]; exact hn)
    rw [hseq] at hP hpm
    obtain ⟨v, hv, hWv⟩ := exists_blocksLong_eq hset.klr₀ (L := pre) i S.reverse 0
      (by rw [blockLabels_reverse, List.length_reverse, Nat.zero_add]; omega)
      (fun r hr => by
        simp only [blockLabels_reverse] at hr ⊢
        rw [show 0 + 1 + r = r + 1 by omega]; exact hlab r hr) _ hG
      fun s₁ p' s₂ he _ r hr => by
        have he' : S = s₂.reverse ++ p' :: s₁.reverse := by
          rw [← List.reverse_reverse S, he]; simp
        have hlen' : (blockLabels S).length = _ := congrArg (fun t => (blockLabels t).length) he'
        simp only [blockLabels_append, List.length_append, length_blockLabels_cons,
          blockLabels_reverse, List.length_reverse] at hlen'
        have hk := rightAct_tau_mk_one hE h (by simp [blockLabels_reverse]; omega)
          (hkill s₂.reverse p' s₁.reverse he' (p'.2 - 2 - r) (by omega))
        simp only [blockLabels_reverse, List.length_reverse] at hk
        show Stendhal.signedOp R h
          (Canon.KLR.size g - 1 - (0 + 1 + ((blockLabels s₁).length + r))) _ = 0
        have hidx : Canon.KLR.size g - 1 - (0 + 1 + ((blockLabels s₁).length + r)) =
            (blockLabels s₂).length + (p'.2 - 2 - r) := by omega
        rw [hidx, Stendhal.signedOp,
          Stendhal.rightAct_signedTau (pos := rightPos (Canon.KLR.size g) p) (by omega)
            (if_pos (by omega)) (if_pos (by omega)) hG.1,
          show p + 1 + ((blockLabels s₂).length + (p'.2 - 2 - r)) =
            p + (1 + ((blockLabels s₂).length + (p'.2 - 2 - r))) by omega, hk, smul_zero]
    refine Stendhal.slideBack_slide_sub_mem h (L := pre) (fun a b => hQ.symm a b) hG ?_ hR
    have hneg : ∀ y : I → ℤ, C.weightWord w (-y) = -C.weightWord w y :=
      fun y => map_neg (AddMonoidHom.mk' (C.weightWord w) (C.weightWord_add w)) y
    have hexp : (lamPlus j.castSucc (pre 0) : ℤ) +
        C.weightWord w.reverse.reverse (fun m => (lamPlus j.succ m : ℤ)) (pre 0) = 0 := by
      rw [show (fun m => (lamPlus j.succ m : ℤ)) =
          -C.weightWord w.reverse fun m => (lamPlus j.castSucc m : ℤ) from
        funext fun m => by rw [hlam, natCast_dualWeight C hw]; rfl, List.reverse_reverse, hneg,
        CartanDatum.weightWord_weightWord_reverse]
      simp
    have hloop := hP.loop_eq_smul hset hpm hexp (fun r _ => rfl) hv
    rw [show pre 0 = i from rfl] at hloop
    rw [hscal, ← hWv]
    simp only [blockLabels_reverse, List.map_reverse, List.prod_reverse] at hloop
    exact hloop

end FloerLinks.Webster

end
