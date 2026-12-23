/-
The colours of a cup at the last place among those of all orders of the red strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrameOrders
import Canon.FoamCategories.Webster.Proofs.CupMiddle.Killed
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues
import Canon.FoamCategories.Webster.Proofs.OrderStrips.EndBlockLast

/-!
# A cup at the last place in the algebra of all orders

With a colour for each red strand, the two ends of a cup at the last place and the strands before
them are two blocks. The juxtaposition of a diagram of the ends behind an arrangement of the other
strands is, in the block of the row, that diagram placed at the maximum behind all strands.

## Main definitions

* `FloerLinks.Webster.CupLast.backPlace`: the maximum behind all strands.
* `FloerLinks.Webster.CupLast.restSeq`: the colours of an arrangement of the other strands.
* `FloerLinks.Webster.CupLast.boxColours`: a diagram of the ends on coloured strands.

## Main statements

* `FloerLinks.Webster.CupLast.boxColours_blockOrder`: the order of the ends goes to the triples.
* `FloerLinks.Webster.CupLast.toBlock_lastBlock`: juxtaposition is the box placed at the back.
* `FloerLinks.Webster.CupLast.lastBlock_orderIdem_eq_sum`: the idempotent of the other strands.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupLast

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (finP finColour extParams RedAlgebra redUnit colours redContent redCount Triple)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open FloerLinks.Webster.RedCut (redColours orderList)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ}

/-- The red labels beside the last pair, as an embedding. -/
def restEmb (l : ℕ) : Fin l ↪ Fin (l + 2) := Fin.castSuccEmb.trans Fin.castSuccEmb

/-- The content of the two ends of a cup at the last place. -/
abbrev endsWeight (l : ℕ) (g : I →₀ ℕ) : I ⊕ Fin (l + 2) →₀ ℕ :=
  g.mapDomain Sum.inl + Finsupp.single (Sum.inr (Fin.last l).castSucc) 1 +
    Finsupp.single (Sum.inr (Fin.last l).succ) 1

/-- The content of the strands beside them. -/
abbrev restWeight (l : ℕ) (μ : I →₀ ℕ) : I ⊕ Fin (l + 2) →₀ ℕ :=
  μ.mapDomain Sum.inl + ∑ m : Fin l, Finsupp.single (Sum.inr (restEmb l m)) 1

/-- The two red colours of the ends, in their order. -/
abbrev endsOrder (I : Type u) (l : ℕ) : List (I ⊕ Fin (l + 2)) :=
  [Sum.inr (Fin.last l).castSucc, Sum.inr (Fin.last l).succ]

/-- The red colours of the ends of the cup. -/
theorem filter_endsWeight (g : I →₀ ℕ) :
    (Finsupp.toMultiset (endsWeight l g)).filter (· ∈ redColours I (l + 2)) =
      ((endsOrder I l : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) := by
  simp only [endsWeight, map_add, Finsupp.toMultiset_single, one_smul, Multiset.filter_add,
    CupFirst.filter_mapDomain_inl, zero_add]
  rw [← Multiset.map_singleton Sum.inr (Fin.last l).castSucc,
    ← Multiset.map_singleton Sum.inr (Fin.last l).succ, CupFirst.filter_map_inr,
    CupFirst.filter_map_inr]
  rfl

/-- The red colours of the strands beside the cup. -/
theorem filter_restWeight (μ : I →₀ ℕ) :
    (Finsupp.toMultiset (restWeight l μ)).filter (· ∈ redColours I (l + 2)) =
      ((orderList (restEmb l) : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) := by
  simp only [restWeight, map_add, map_sum, Finsupp.toMultiset_single, one_smul,
    Multiset.filter_add, CupFirst.filter_mapDomain_inl, zero_add]
  rw [show ∑ m : Fin l, ({Sum.inr (restEmb l m)} : Multiset (I ⊕ Fin (l + 2))) =
    ((Finset.univ : Finset (Fin l)).val.map (restEmb l)).map Sum.inr by
      conv_rhs => rw [Multiset.map_map, ← Multiset.sum_map_singleton (Multiset.map _ _),
        Multiset.map_map]
      rfl,
    CupFirst.filter_map_inr, Multiset.map_map, orderList, ← Multiset.map_coe]
  rfl

/-- The colours of all the strands in their order: first the others, then the ends. -/
theorem orderList_one :
    orderList (I := I) ((1 : Equiv.Perm (Fin (l + 2)))⁻¹).toEmbedding =
      orderList (restEmb l) ++ endsOrder I l := by
  simp only [orderList, List.finRange_succ_last, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- The number of all strands. -/
theorem size_add (μ g : I →₀ ℕ) :
    Canon.KLR.size (μ + g) + (l + 2) =
      Canon.KLR.size (restWeight l μ + endsWeight l g) := by
  simp only [Canon.KLR.size, endsWeight, restWeight, map_add, map_sum, Multiset.card_add,
    Finsupp.toMultiset_single, one_smul, ← Finsupp.toMultiset_map, Multiset.card_map,
    Multiset.card_singleton, Multiset.card_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- The weight of the row is that of the two parts. -/
theorem finContent_eq (μ g : I →₀ ℕ) :
    (Canon.Stendhal.finContent (ℓ := l + 2) (μ + g) (size_add μ g)).1 =
      restWeight l μ + endsWeight l g := by
  simp only [Canon.Stendhal.finContent, endsWeight, restWeight, Finsupp.mapDomain_add,
    Fin.sum_univ_castSucc]
  rw [Fin.succ_last]
  simp only [show ∀ m, restEmb l m = m.castSucc.castSucc from fun _ => rfl]
  abel

/-- The colours of the content of the other strands, as numbers. -/
theorem mapDomain_restWeight (μ : I →₀ ℕ) :
    (restWeight l μ).mapDomain (finColour I (l + 2)) = redContent μ l := by
  simp only [restWeight, redContent, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
    Finset.sum_range, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
  rfl

/-- The last pair in the identity order. -/
theorem pairColour_one {c : ℕ} (hc : c < 2) :
    CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l) c = l + c := by
  rw [CupMiddle.pairColour_of_lt _ hc,
    show ((Fin.last l : Fin (l + 1)) : ℕ) + c = ((⟨l + c, by omega⟩ : Fin (l + 2)) : ℕ) from rfl,
    labelPerm_val, inv_one, Equiv.Perm.one_apply]

/-- The identity order keeps the colours. -/
theorem map_orderColour_one {n : ℕ} (L : List (I ⊕ ℕ)) :
    L.map (orderColour I (1 : Equiv.Perm (Fin n))) = L := by
  refine (List.map_congr_left fun c _ => ?_).trans (List.map_id L)
  rcases c with i | m
  · rfl
  · simp [orderColour, labelPerm, Equiv.Perm.extendDomain_one]

variable {lam : Fin (l + 2) → I → ℕ} {ν : Multiset I}

/-- The maximum behind all strands of an arrangement. -/
def backPlace (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    CapPlace lam (Fin.last l) ν :=
  ⟨(t, Fin.last _), fun m => ⟨fun _ => Fin.le_last _, fun h => absurd h (by simp)⟩⟩

/-- All strands of the arrangement are before the maximum. -/
theorem word_split_backPlace (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    (backPlace t).triple.word.take ((backPlace t).pos + (Fin.last l : Fin (l + 1))) = t.word ∧
      (backPlace t).triple.word.drop ((backPlace t).pos + (Fin.last l : Fin (l + 1))) = [] := by
  have h : t.word.length = (backPlace t).pos + (Fin.last l : Fin (l + 1)) :=
    t.length_word.trans (by simp [backPlace, CapPlace.pos])
  exact ⟨List.take_of_length_le h.le, List.drop_of_length_le h.le⟩

/-- The colours of an arrangement as those of all orders. -/
theorem map_filterMap_colours {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    ((colours 0 t.word).filterMap fun c =>
      Sum.elim (fun i => some (Sum.inl i))
        (fun m => if h : m < l then some (Sum.inr (restEmb l ⟨m, h⟩)) else none) c).map
        (finColour I (l + 2)) = colours 0 t.word := by
  rw [List.map_filterMap]
  refine (List.filterMap_congr fun c hc => ?_).trans List.filterMap_some
  rcases c with i | m
  · rfl
  · have hm : m ∈ List.range' 0 (redCount t.word) :=
      filterMap_getRight_colours 0 t.word ▸ List.mem_filterMap.2 ⟨_, hc, rfl⟩
    rw [show redCount t.word = l from (t.toTriple hν).redCount_eq, List.mem_range'_1] at hm
    simp only [Sum.elim_inr, dif_pos (show m < l by omega)]
    rfl

/-- The colours of the strands of an arrangement, on all orders. -/
def restSeq {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) : Canon.KLR.Seq (restWeight l μ) :=
  ⟨(Canon.Stendhal.colours 0 t.word).filterMap fun c =>
    Sum.elim (fun i => some (Sum.inl i))
      (fun m => if h : m < l then some (Sum.inr (restEmb l ⟨m, h⟩)) else none) c,
    Multiset.map_injective (finColour I (l + 2)).injective (by
      rw [Multiset.map_coe, map_filterMap_colours hν t, Finsupp.toMultiset_map,
        mapDomain_restWeight]
      exact (t.toTriple hν).toSeq.2)⟩

/-- The colours of the sequence, as numbers. -/
theorem map_finColour_restSeq {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    (restSeq hν t).1.map (finColour I (l + 2)) = colours 0 t.word :=
  map_filterMap_colours hν t

/-- The strands before the maximum at the back are all the other strands. -/
theorem leftColours_backPlace {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    (CupMiddle.leftColours (1 : Equiv.Perm (Fin (l + 2))) (backPlace t)).1 =
      (restSeq hν t).1.map (finColour I (l + 2)) := by
  show (colours 0 ((backPlace t).triple.word.take _)).map _ = _
  rw [(word_split_backPlace t).1, map_orderColour_one, map_finColour_restSeq]

/-- No strand is after the maximum at the back. -/
theorem rightColours_backPlace (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    (CupMiddle.rightColours (1 : Equiv.Perm (Fin (l + 2))) (backPlace t)).1 = [] := by
  show (colours _ ((backPlace t).triple.word.drop _)).map _ = _
  rw [(word_split_backPlace t).2]
  rfl

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)
  (Lam : Fin (l + 2) → I → ℕ)

/-- The content of the ends, as numbers. -/
theorem mapDomain_endsWeight (g : I →₀ ℕ) :
    (endsWeight l g).mapDomain (finColour I (l + 2)) =
      embedContent (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l)) g 2 := by
  simp only [endsWeight, embedContent, redContent, Finsupp.mapDomain_add,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finsupp.mapDomain_single,
    ← Finsupp.mapDomain_comp, strandColour_inr, pairColour_one (show 0 < 2 by omega),
    pairColour_one (show 1 < 2 by omega)]
  rw [add_assoc]
  rfl

/-- The parameters of all orders are those of the numbered colours. -/
theorem finP_Q (a b : I ⊕ Fin (l + 2)) : (finP P Lam).Q a b =
    (extParams P Lam).Q (finColour I (l + 2) a) (finColour I (l + 2) b) :=
  rfl

/-- A diagram of the ends, on coloured strands. -/
def boxColours (g : I →₀ ℕ) : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g) ≃ₐ[k]
    Canon.KLR.KLRAlgebra (extParams P Lam)
      (embedContent (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l)) g 2) :=
  CupFirst.colourIso (finP_Q P Lam) (mapDomain_endsWeight g)

variable {P}

/-- The order of the ends goes to the triples of the box. -/
theorem boxColours_blockOrder (g : I →₀ ℕ) (h : lam = Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) :
    boxColours P Lam g (blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
        (endsOrder I l)) =
      CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g P h
        (redUnit P (boxLabels lam (Fin.last l)) g) := by
  refine (AlgEquiv.symm_apply_eq _).1 (CupFirst.map_orderIdem
    (τ := [(Fin.last l).castSucc, (Fin.last l).succ])
    (w := (1 : Equiv.Perm (Fin (l + 2)))) P Lam
    ((boxColours P Lam g).trans (CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g P h).symm)
    (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l))
    ((Canon.KLR.seqEquiv (finColour I (l + 2)) (mapDomain_endsWeight g)).trans
      (Canon.KLR.seqEquiv (strandColour I
        (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l))) rfl).symm)
    (fun s => ?_) (fun s => ?_) ?_)
  · rw [AlgEquiv.trans_apply, boxColours, CupFirst.colourIso_e, AlgEquiv.symm_apply_eq,
      CupMiddle.pairEquiv, Equiv.trans_apply, embedIso_e, Equiv.apply_symm_apply]
  · rw [← Canon.KLR.seqEquiv_val _ rfl, Equiv.trans_apply, Equiv.apply_symm_apply,
      Canon.KLR.seqEquiv_val]
    exact List.map_congr_left fun c _ => by rcases c with i | m <;> rfl
  · simp [List.range_succ, pairColour_one]

/-- The value in the block of diagrams of all weights is that of the weight of the row. -/
theorem toBlock_eq_colourValue [Fintype I] (μ g : I →₀ ℕ)
    (hm : (restWeight l μ + endsWeight l g).mapDomain (finColour I (l + 2)) =
      redContent (μ + g) (l + 2))
    (z : Canon.KLR.SizeAlgebra (finP P Lam)
      (Canon.KLR.size (restWeight l μ + endsWeight l g))) :
    toBlock P Lam (size_add μ g) z =
      colourValue P Lam (μ + g) (Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hm
        (z ⟨restWeight l μ + endsWeight l g, rfl⟩)) := by
  suffices H : ∀ (W : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
      (Canon.KLR.size (restWeight l μ + endsWeight l g)))
      (_ : W = ⟨restWeight l μ + endsWeight l g, rfl⟩)
      (hW : W.1.mapDomain (finColour I (l + 2)) = redContent (μ + g) (l + 2)),
      Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hW (z W) =
        Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hm
          (z ⟨restWeight l μ + endsWeight l g, rfl⟩) by
    exact congrArg (colourValue P Lam (μ + g)) (H _ (Subtype.ext (finContent_eq μ g)) _)
  rintro W rfl hW
  rfl

/-- A diagram of the ends behind an arrangement, on coloured strands. -/
theorem relabel_juxtapose {μ g : I →₀ ℕ} {c : Multiset I} (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = c) (hN : Finsupp.toMultiset (μ + g) = ν + c)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    (hm : (restWeight l μ + endsWeight l g).mapDomain (finColour I (l + 2)) =
      redContent (μ + g) (l + 2))
    (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :
    Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hm
        (Canon.KLR.juxtapose _ _ _ (Canon.KLR.e _ (restSeq hν t) ⊗ₜ a)) =
      Canon.KLR.weightCast (extParams P Lam)
        (CupMiddle.gapContent_eq (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) hg hN)
        (Canon.KLR.juxtapose _ _ _
          (Canon.KLR.e _ (CupMiddle.leftColours (1 : Equiv.Perm (Fin (l + 2))) (backPlace t)) ⊗ₜ
            Canon.KLR.juxtapose _ _ _ (boxColours P Lam g a ⊗ₜ
              Canon.KLR.e _
                (CupMiddle.rightColours (1 : Equiv.Perm (Fin (l + 2))) (backPlace t))))) := by
  set u := restSeq hν t
  set sl := CupMiddle.leftColours (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) with hl
  set sr := CupMiddle.rightColours (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) with hr
  let R := Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hm
  let W := Canon.KLR.weightCast (extParams P Lam)
    (CupMiddle.gapContent_eq (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) hg hN)
  let F (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :=
    R (Canon.KLR.juxtapose (finP P Lam) _ _ (Canon.KLR.e (finP P Lam) u ⊗ₜ[k] a))
  let G a := W (Canon.KLR.juxtapose _ _ _ (Canon.KLR.e _ sl ⊗ₜ
    Canon.KLR.juxtapose _ _ _ (boxColours P Lam g a ⊗ₜ Canon.KLR.e _ sr)))
  have hF : ∀ a b, F (a * b) = F a * F b := fun a b => by
    simp only [F]
    rw [← map_mul R, ← Canon.KLR.juxtapose_mul_mul, Canon.KLR.e_mul_self]
  have hG : ∀ a b, G (a * b) = G a * G b := fun a b => by
    simp only [G]
    rw [← map_mul W, ← Canon.KLR.juxtapose_mul_mul, ← Canon.KLR.juxtapose_mul_mul,
      Canon.KLR.e_mul_self, Canon.KLR.e_mul_self, ← map_mul (boxColours P Lam g)]
  have he : ∀ s, F (Canon.KLR.e _ s) = G (Canon.KLR.e _ s) := fun s => by
    simp only [F, G, R, W, boxColours, CupFirst.colourIso_e, Canon.KLR.juxtapose_e,
      Canon.KLR.weightCast_e]
    refine (Canon.KLR.relabel_e _ _ _ _).trans (congrArg _ (Canon.KLR.Seq.ext ?_))
    show _ = sl.1 ++ ((Canon.KLR.seqEquiv _ _ s).1 ++ sr.1)
    rw [Canon.KLR.seqEquiv_val, Canon.KLR.seqEquiv_val, hr, rightColours_backPlace,
      List.append_nil, hl, leftColours_backPlace hν]
    exact List.map_append
  have hone : F 1 = G 1 := by
    simp only [F, G, ← Canon.KLR.sum_e (finP P Lam) (ν := endsWeight l g),
      TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun s _ => he s
  have hsu : Canon.KLR.size (restWeight l μ) =
      Canon.KLR.size (CupMiddle.gapLeft (1 : Equiv.Perm (Fin (l + 2))) (backPlace t)) := by
    rw [← u.length_eq, ← sl.length_eq, hl, leftColours_backPlace hν, List.length_map]
  have hsg := Canon.KLR.size_eq_of_mapDomain_eq (finColour I (l + 2))
    (mapDomain_endsWeight (l := l) g)
  show F a = G a
  let Fl : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g) →ₗ[k]
      Canon.KLR.KLRAlgebra (extParams P Lam) (redContent (μ + g) (l + 2)) :=
    { toFun := F
      map_add' := fun a b => by simp [F, TensorProduct.tmul_add]
      map_smul' := fun r a => by simp [F, TensorProduct.tmul_smul] }
  let Gl : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g) →ₗ[k]
      Canon.KLR.KLRAlgebra (extParams P Lam) (redContent (μ + g) (l + 2)) :=
    { toFun := G
      map_add' := fun a b => by simp [G, TensorProduct.tmul_add, TensorProduct.add_tmul]
      map_smul' := fun r a => by simp [G, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
  refine Canon.KLR.eq_of_generators (finP P Lam) Fl Gl
    hF hG he (fun p hp => ?_) (fun p hp => ?_) a
  · show F (Canon.KLR.x _ _ p * 1) = G (Canon.KLR.x _ _ p * 1)
    simp only [F, G, R, W, boxColours, map_mul, CupFirst.colourIso_x,
      Canon.KLR.juxtapose_mul_x, Canon.KLR.juxtapose_x_mul _ (hsg ▸ hp),
      Canon.KLR.weightCast_x, hsu]
    erw [Canon.KLR.relabel_x]
    exact congrArg _ hone
  · show F (Canon.KLR.tau _ _ p * 1) = G (Canon.KLR.tau _ _ p * 1)
    simp only [F, G, R, W, boxColours, map_mul, CupFirst.colourIso_tau,
      Canon.KLR.juxtapose_mul_tau, Canon.KLR.juxtapose_tau_mul _ (hsg ▸ hp),
      Canon.KLR.weightCast_tau, hsu]
    erw [Canon.KLR.relabel_tau]
    exact congrArg _ hone

/-- **The juxtaposition behind an arrangement is the box placed at the back.** -/
theorem toBlock_lastBlock [Fintype I] {μ g : I →₀ ℕ} {c : Multiset I}
    (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = c)
    (hN : Finsupp.toMultiset (μ + g) = ν + c)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν)
    (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :
    toBlock P Lam (size_add μ g)
        (lastBlock (finP P Lam) (endsWeight l g) (restWeight l μ)
          (a ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP P Lam) (restSeq hν t).1)) =
      CupMiddle.placedBox P Lam (1 : Equiv.Perm (Fin (l + 2))) (backPlace t) hg hN
        (boxColours P Lam g a) := by
  have hm : (restWeight l μ + endsWeight l g).mapDomain (finColour I (l + 2)) =
      redContent (μ + g) (l + 2) := by
    rw [← finContent_eq]
    exact Canon.Stendhal.mapDomain_finContent _ _
  rw [lastBlock_apply_tmul, toBlock_eq_colourValue Lam μ g hm]
  simp only [Pi.single_eq_same]
  rw [CupMiddle.placedBox_apply, CupMiddle.gapMap_apply,
    Canon.KLR.SizeAlgebra.E_apply (⟨restWeight l μ, rfl⟩ : Canon.KLR.SizeWeight _ _)
      (restSeq hν t),
    relabel_juxtapose Lam hν hg hN t hm a]
  rfl

omit [Field k] in
/-- An arrangement has the red colours of the other strands in their order. -/
theorem restSeq_mem_orderLists {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν) :
    (restSeq hν t).1 ∈ orderLists (redColours I (l + 2)) (orderList (restEmb l)) := by
  rw [show orderList (I := I) (restEmb l) = ((List.finRange l).map (restEmb l)).map Sum.inr by
    rw [orderList, List.map_map]; rfl, CupFirst.mem_orderLists_map_inr,
    ← (List.map_injective_iff.2 Fin.val_injective).eq_iff,
    ← CupFirst.filterMap_getRight_map (finColour I (l + 2)) Fin.val (fun _ => rfl) fun _ => rfl,
    map_finColour_restSeq, filterMap_getRight_colours,
    show redCount t.word = l from (t.toTriple hν).redCount_eq, List.map_map,
    ← List.range_eq_range', ← List.map_coe_finRange_eq_range]
  rfl

omit [Field k] in
/-- An arrangement is known from its colours. -/
theorem restSeq_injective {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) :
    Function.Injective (restSeq (lam := lam) hν) := fun t t' h => by
  refine StendhalTriple.word_injective (Canon.Stendhal.colours_injective 0 ?_)
  rw [← map_finColour_restSeq hν t, ← map_finColour_restSeq hν t']
  exact congrArg (fun s : Canon.KLR.Seq (restWeight l μ) => s.1.map _) h

/-- The idempotent of the other strands is the sum over the arrangements. -/
theorem orderIdem_restWeight {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) :
    orderIdem (finP P Lam) (Canon.KLR.size (restWeight l μ)) (redColours I (l + 2))
        (orderList (restEmb l)) ⟨restWeight l μ, rfl⟩ =
      ∑ t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν,
        Canon.KLR.e (finP P Lam) (restSeq hν t) := by
  have hτ : orderList (I := I) (restEmb l) =
      ((List.finRange l).map (restEmb l)).map Sum.inr := by
    rw [orderList, List.map_map]; rfl
  show (∑ s : Canon.KLR.Seq (restWeight l μ), _) = _
  rw [← Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl)
    (Finset.sum_image fun _ _ _ _ h => restSeq_injective hν h)
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    rw [hτ, CupFirst.mem_orderLists_map_inr] at h
    have hmap : ((List.finRange l).map (restEmb l)).map Fin.val = List.range l := by
      rw [List.map_map, ← List.map_coe_finRange_eq_range]; rfl
    rw [← (List.map_injective_iff.2 Fin.val_injective).eq_iff, hmap,
      ← CupFirst.filterMap_getRight_map (finColour I (l + 2)) Fin.val (fun _ => rfl) fun _ => rfl]
      at h
    obtain ⟨z, hz⟩ := exists_toSeq_eq
      (Canon.KLR.seqEquiv (finColour I (l + 2)) (mapDomain_restWeight μ) s)
      (by rw [Canon.KLR.seqEquiv_val, h]; exact List.pairwise_lt_range)
    refine ⟨(StendhalTriple.tripleEquiv hν).symm z, Canon.KLR.Seq.ext
      (List.map_injective_iff.2 (finColour I (l + 2)).injective ?_)⟩
    rw [map_finColour_restSeq, StendhalTriple.word_tripleEquiv_symm]
    exact (congrArg (fun q : Canon.KLR.Seq (redContent μ l) => q.1) hz).trans
      (Canon.KLR.seqEquiv_val _ _ _)
  · rintro ⟨t, rfl⟩
    exact restSeq_mem_orderLists hν t

/-- The idempotent of the other strands, in their weight, is the sum over the arrangements. -/
theorem lastBlock_orderIdem_eq_sum {μ g : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :
    lastBlock (finP P Lam) (endsWeight l g) (restWeight l μ)
        (a ⊗ₜ[k] orderIdem (finP P Lam) _ (redColours I (l + 2)) (orderList (restEmb l))) =
      ∑ t : StendhalTriple (lam ∘ gapSkip (Fin.last l)) ν,
        lastBlock (finP P Lam) (endsWeight l g) (restWeight l μ)
          (a ⊗ₜ[k] Canon.KLR.SizeAlgebra.E (finP P Lam) (restSeq hν t).1) := by
  rw [← map_sum, ← TensorProduct.tmul_sum, lastBlock_apply_tmul, lastBlock_apply_tmul,
    Finset.sum_apply, orderIdem_restWeight (lam := lam) Lam hν]
  congr 3
  exact Finset.sum_congr rfl fun t _ => (Canon.KLR.SizeAlgebra.E_apply
    (⟨restWeight l μ, rfl⟩ : Canon.KLR.SizeWeight _ _) (restSeq hν t)).symm

end FloerLinks.Webster.CupLast

end
