import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.DeletedClosure
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves

/-!
# Forgotten strands in the closure of a pure braid

Deleting a strand of a pure braid deletes the component of its closure, and forgetting the strand
instead adds a split circle, which a number `±1` makes invisible. So the class of a braid with
strands numbered `±1` forgotten is that of surgery on the other components.

## Main results

* `Canon.BraidGroup.cableValue_eq_deleteStrand`
* `Canon.BraidGroup.closureClass_forgetStrands_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff commutatorElement

namespace Canon.BraidGroup

open BraidWord Link Link.IsOpenTubeFamily

variable {n : ℕ}

/-- The places of all positions but `j`. -/
def keepSizes (j : Fin (n + 1)) : Fin (n + 1) → ℕ := fun q => if q = j then 0 else 1

/-- Deleting one of `n + 1` strands keeps `n`. -/
theorem sum_keepSizes (j : Fin (n + 1)) : ∑ q, keepSizes j q = n := by
  simp [keepSizes, Finset.sum_ite, Finset.filter_ne']

/-- Exchanging neighbours carries the kept sizes to those of the moved position. -/
theorem keepSizes_comp_swap (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    keepSizes j ∘ Equiv.swap (left i) (right i) = keepSizes (Equiv.swap (left i) (right i) j) := by
  funext q
  exact if_congr (Equiv.swap _ _).eq_symm_apply.symm rfl rfl

/-- After deleting a position, later positions move down by one. -/
theorem blockStart_keepSizes (j q : Fin (n + 1)) :
    blockStart (keepSizes j) q = if j < q then (q : ℕ) - 1 else q := by
  rw [blockStart]
  split_ifs with h
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Iio.2 h)]
    simp only [keepSizes, if_pos, zero_add]
    rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)]
    simp [Finset.card_erase_of_mem (Finset.mem_Iio.2 h)]
  · rw [Finset.sum_congr rfl (g := fun _ => 1) fun x hx => ?_]
    · simp
    · refine if_neg ?_
      rintro rfl
      exact h (Finset.mem_Iio.1 hx)

/-- A letter with a position left out. -/
theorem lettersValue_blockGrid_keepSizes (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) (b : Bool) :
    lettersValue n (blockGrid (keepSizes j) (i, b)) =
      if (i : ℕ) + 1 < j then cond b (natGen n i) (natGen n i)⁻¹
      else if (j : ℕ) < i then cond b (natGen n (i - 1)) (natGen n (i - 1))⁻¹ else 1 := by
  have hl : keepSizes j (left i) = if (i : ℕ) = j then 0 else 1 :=
    if_congr (by simp [Fin.ext_iff, left]) rfl rfl
  have hr : keepSizes j (right i) = if (i : ℕ) + 1 = j then 0 else 1 :=
    if_congr (by simp [Fin.ext_iff, right]) rfl rfl
  have hs : blockStart (keepSizes j) (left i) = if (j : ℕ) < i then (i : ℕ) - 1 else i := by
    rw [blockStart_keepSizes]
    exact if_congr (by simp [Fin.lt_def, left]) rfl rfl
  rw [blockGrid, hl, hr, hs]
  split_ifs <;>
    first
      | omega
      | cases b <;>
          simp [CableFormula.gridLetters, CableFormula.rowLetters, List.range_succ, lettersValue,
            letterElement]

/-- The part on the other strands of a braid times a word, as a cable without one position. -/
theorem right_coordinates_mul_ofWord : ∀ (w : BraidWord (n + 1)) (g : BraidGroup (n + 1)),
    (coordinates n (g * ofWord w)).1.right =
      (coordinates n g).1.right * cableValue n w (keepSizes (coordinates n g).2)
  | [], g => by
    rw [ofWord_nil, mul_one, cableValue_nil, mul_one]
  | (i, b) :: w, g => by
    have hi : (i : ℕ) < n := by have := i.2; omega
    have e : g * ofWord ((i, b) :: w : BraidWord (n + 1)) =
        g * cond b (σ i) (σ i)⁻¹ * ofWord w := by
      rw [ofWord_cons]; cases b <;> simp [mul_assoc]
    rw [e, right_coordinates_mul_ofWord w, cableValue_cons, keepSizes_comp_swap,
      lettersValue_blockGrid_keepSizes, ← mul_assoc]
    have hmove : ∀ (a : CombedBraid n) (j : Fin (n + 1)),
        ((cosetMove n ⟨i, hi⟩ (a, j)).1.right =
          a.right * if (i : ℕ) + 1 < j then natGen n i
            else if (j : ℕ) < i then natGen n (i - 1) else 1) ∧
        (cosetMove n ⟨i, hi⟩ (a, j)).2 = Equiv.swap (left i) (right i) j := fun a j => by
      refine ⟨?_, rfl⟩
      show (a * cosetCocycle n i j).right = _
      rw [SemidirectProduct.mul_right, cosetCocycle]
      split_ifs <;> first | omega | simp
    have hσ : σ (n := n + 1) (⟨i, hi⟩ : Fin n) = σ i := rfl
    cases b
    · have h := coordinates_mul_σ n (g * (σ i)⁻¹) ⟨i, hi⟩
      rw [hσ, inv_mul_cancel_right] at h
      obtain ⟨⟨a, j⟩, hx⟩ : ∃ x, coordinates n (g * (σ i)⁻¹) = x := ⟨_, rfl⟩
      rw [hx] at h
      obtain ⟨h₁, h₂⟩ := hmove a j
      simp only [cond_false, hx, h, h₂, Equiv.swap_apply_self]
      rw [h₁]
      congr 1
      have := hi
      have hj := j.2
      simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
      split_ifs <;> first | omega | simp_all
    · have h := coordinates_mul_σ n g ⟨i, hi⟩
      rw [hσ] at h
      obtain ⟨⟨a, j⟩, hx⟩ : ∃ x, coordinates n g = x := ⟨_, rfl⟩
      rw [hx] at h
      obtain ⟨h₁, h₂⟩ := hmove a j
      simp only [cond_true, hx, h, h₂, h₁]

/-- A word of a pure braid with a position left out spells the braid without that strand. -/
theorem cableValue_eq_deleteStrand (γ : pureBraidGroup (n + 1)) {w : BraidWord (n + 1)}
    (hw : ofWord w = γ) (p : Fin (n + 1)) :
    cableValue n w (keepSizes p) = deleteStrand p γ := by
  have hm : toLast n p * γ * (toLast n p)⁻¹ ∈ pureBraidGroup (n + 1) := MonoidHom.mem_ker.2 (by
    rw [map_mul, map_mul, MonoidHom.mem_ker.1 γ.2, mul_one, map_inv, mul_inv_cancel])
  rw [deleteStrand_eq_toLast p (h := ⟨_, hm⟩) rfl]
  have h := right_coordinates_mul_ofWord w (toLast n p)
  rw [coordinates_toLast, hw, SemidirectProduct.one_right, one_mul] at h
  rw [← h]
  obtain ⟨a, ha⟩ := exists_ofCombed_of_fixes_last n (g := toLast n p * γ * (toLast n p)⁻¹)
    (by rw [MonoidHom.mem_ker.1 hm]; rfl)
  show _ = (coordinates n (toLast n p * γ * (toLast n p)⁻¹)).1.right
  have e : toLast n p * (γ : BraidGroup (n + 1)) = cosetBraid n (a, p) := by
    rw [cosetBraid, ha]; group
  have hc : coordinates n (cosetBraid n (a, p)) = (a, p) := by
    have ht := coordinates_toLast n p
    have hr := coordinates_ofCombed n a
    rw [coordinates] at ht hr
    rw [coordinates, cosetBraid, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hr]
    have := cosetAction_mul_left n (toLast n p)⁻¹ a 1 (Fin.last n)
    rw [mul_one, ht, mul_one] at this
    exact this
  rw [← ha, coordinates_ofCombed, e, hc]

/-- The positive passage from the last position keeps the others in their order. -/
theorem toPerm_fromLast_castSucc (p : Fin (n + 1)) (j : Fin n) :
    toPerm (fromLast n p) j.castSucc = p.succAbove j := by
  obtain ⟨x, hx⟩ := exists_toLast_mul_fromLast (Nat.le_of_lt_succ p.2)
  have h := congrArg toPerm hx
  rw [map_mul, toPerm_lift_lastLoop] at h
  refine (toPerm (toLast n p)).injective ?_
  rw [← Equiv.Perm.mul_apply, h, toPerm_toLast_succAbove]
  rfl

/-- A forgotten strand with a number `±1` gives the class of the braid without it. -/
theorem closureClass_forgetStrand (p : Fin (n + 1)) (g : pureBraidGroup (n + 1))
    {φ : Fin (n + 1) → ℤ} (hφ : φ p = 1 ∨ φ p = -1) :
    closureClass (forgetStrand p g : BraidGroup (n + 1)) φ =
      closureClass (deleteStrand p g : BraidGroup n) (φ ∘ p.succAbove) := by
  set u := fromLast n p
  set X := inclusion n.le_succ (deleteStrand p g : BraidGroup n)
  have hsnoc : φ ∘ toPerm u = Fin.snoc (φ ∘ p.succAbove) (φ p) := funext fun q => by
    induction q using Fin.lastCases with
    | last => simp [u, toPerm_fromLast]
    | cast q => simp [u, toPerm_fromLast_castSucc]
  conv_rhs => rw [← closureClass_inclusion _ _ hφ, ← hsnoc]
  rw [coe_forgetStrand]
  have h := closureClass_conj X u⁻¹ (φ ∘ toPerm u)
  rw [inv_inv, comp_assoc, map_inv, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    comp_id] at h
  exact h

/-- The image of a set under skipping a position, elementwise. -/
theorem mem_map_succAbove_iff {p q : Fin (n + 1)} {V : Finset (Fin n)} :
    q ∈ V.map ⟨p.succAbove, Fin.succAbove_right_injective⟩ ↔ ∃ r ∈ V, p.succAbove r = q := by
  simp [Finset.mem_map]

/-- Deleting a strand after forgetting others. -/
theorem deleteStrand_forgetStrands (p : Fin (n + 1)) (V : Finset (Fin n))
    (g : pureBraidGroup (n + 1)) :
    deleteStrand p (forgetStrands (V.map ⟨p.succAbove, Fin.succAbove_right_injective⟩) g) =
      forgetStrands V (deleteStrand p g) := by
  suffices key : (deleteStrand p).comp
      (forgetStrands (V.map ⟨p.succAbove, Fin.succAbove_right_injective⟩)) =
        (forgetStrands V).comp (deleteStrand p) from DFunLike.congr_fun key g
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrands_standardBand, apply_ite (deleteStrand p), map_one]
  have h := deleteStrand_standardBand p l k
  split_ifs at h with hp
  · rw [h, map_one, ite_self]
  · obtain ⟨l', k', h₁, hl, hk, -⟩ := h
    rw [h₁, forgetStrands_standardBand]
    have hk' : p.succAbove ⟨k', k'.2.trans l'.2⟩ = (⟨k, k.2.trans l.2⟩ : Fin (n + 1)) :=
      Fin.ext hk
    refine if_congr (or_congr ?_ ?_) rfl rfl
    · rw [← hl]
      exact Finset.mem_map' ⟨p.succAbove, Fin.succAbove_right_injective⟩
    · rw [← hk']
      exact Finset.mem_map' ⟨p.succAbove, Fin.succAbove_right_injective⟩

/-- Surgery on the components of kept strands of a pure braid presents the class of the braid with
the others forgotten. -/
theorem closureClass_forgetStrands_eq : ∀ {n : ℕ} (β : pureBraidGroup n) (φ : Fin n → ℤ)
    (U : Finset (Fin n)), (∀ p ∈ U, φ p = 1 ∨ φ p = -1) →
    ∀ {L : Link} {ν : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
      {hν : ∀ i, IsFraming (L.curve i) (ν i)} {f : Fin n → Fin L.numComponents},
      IsLabelledClosure (β : BraidGroup n) ⟨L, ν, hν⟩ f →
    ∀ (G : SpatialFramedLink) (ι : Fin G.numComponents → Fin L.numComponents),
      Injective ι → (∀ i, L.curve (ι i) = G.curve i) → (∀ p, f p ∈ range ι ↔ p ∉ U) →
      (∀ i p, ι i = f p → G.framingNumber i = φ p) →
    ∀ N : OrientedHomologySphere, G.IsSurgeryPresentation N.orientation →
      closureClass (forgetStrands U β : BraidGroup n) φ = Finsupp.single N.toClass 1
  | 0, β, φ, U, _, L, ν, hν, f, hc, G, ι, hι, hcur, hr, hfr, N, hN => by
    obtain rfl : U = ∅ := Finset.eq_empty_of_forall_notMem fun p => p.elim0
    rw [forgetStrands_empty, MonoidHom.id_apply]
    obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L fun _ => 0
    refine IsClosureClass.closureClass_eq ⟨L, ν, hν, v, hv, f, N, hc, fun p => p.elim0,
      hN.of_isIsotopicUnoriented ?_, rfl⟩
    have hL : IsEmpty (Fin L.numComponents) := ⟨fun i => (hc.surjective i).choose.elim0⟩
    have : IsEmpty (Fin G.numComponents) := ⟨fun i => hL.false (ι i)⟩
    exact SpatialFramedLink.isIsotopicUnoriented_of_image (Equiv.equivOfIsEmpty _ _) .refl
      (fun k => isEmptyElim k) fun k => isEmptyElim k
  | n + 1, β, φ, U, hU, L, ν, hν, f, hc, G, ι, hι, hcur, hr, hfr, N, hN => by
    classical
    have hπ : toPerm (β : BraidGroup (n + 1)) = 1 := MonoidHom.mem_ker.1 β.2
    have hf : Injective f := fun a b hab => by
      obtain ⟨k, hk⟩ := (hc.apply_eq_iff a b).1 hab
      simpa [hπ] using hk
    rcases U.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · rw [forgetStrands_empty, MonoidHom.id_apply]
      have hs : Bijective ι := ⟨hι, fun i => by
        obtain ⟨q, rfl⟩ := hc.surjective i
        exact (hr q).2 (Finset.notMem_empty q)⟩
      let e := (Equiv.ofBijective ι hs).symm
      obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L
        fun i => G.framingNumber (e i)
      refine IsClosureClass.closureClass_eq ⟨L, ν, hν, v, hv, f, N, hc, fun q => ?_,
        hN.of_isIsotopicUnoriented ?_, rfl⟩
      · rw [hn]
        exact hfr _ q ((Equiv.ofBijective ι hs).apply_symm_apply (f q))
      · refine SpatialFramedLink.isIsotopicUnoriented_of_image (F := ⟨L, v, hv⟩) e .refl
          (fun k => ?_) fun k => (hn k).symm
        show id '' range (L.curve k) = range (G.curve (e k))
        rw [image_id, ← hcur]
        exact congrArg (range ∘ L.curve) ((Equiv.ofBijective ι hs).apply_symm_apply k).symm
    -- the component of one forgotten strand goes
    let V : Finset (Fin n) := Finset.univ.filter fun j => p.succAbove j ∈ U
    have hUV : U = insert p (V.map ⟨p.succAbove, Fin.succAbove_right_injective⟩) := by
      ext q
      rcases Fin.eq_self_or_eq_succAbove p q with rfl | ⟨j, rfl⟩
      · simp [hp]
      · simp [V, Fin.succAbove_ne]
    have hpV : p ∉ V.map ⟨p.succAbove, Fin.succAbove_right_injective⟩ := fun h => by
      obtain ⟨r, -, hr'⟩ := mem_map_succAbove_iff.1 h
      exact Fin.succAbove_ne p r hr'
    rw [hUV, forgetStrands_insert hpV, MonoidHom.comp_apply,
      closureClass_forgetStrand p _ (hU p hp), deleteStrand_forgetStrands]
    let C : Finset (Fin L.numComponents) := Finset.univ.erase (f p)
    let ι₁ := C.orderEmbOfFin rfl
    let F : SpatialFramedLink := ⟨L.sublink C, fun a => ν (ι₁ a), fun a => hν (ι₁ a)⟩
    have hrange : ∀ i, i ∈ range ι₁ ↔ i ≠ f p := fun i => by
      rw [Finset.range_orderEmbOfFin]; simp [C]
    obtain ⟨w, hw, cV, hcV, hlab⟩ := hc.exists_deletion F ι₁.injective (fun _ => rfl) (fun _ => rfl)
      (keepSizes p) (fun q => by unfold keepSizes; split_ifs <;> omega)
      fun q => ((show keepSizes p q = 1 ↔ f q ≠ f p by
        rw [hf.ne_iff]; simp [keepSizes]).trans (hrange (f q)).symm)
    -- transported to `n` strands
    obtain ⟨c, hclosed, hc'⟩ : ∃ c : Fin n → Fin F.numComponents,
        IsLabelledClosure (deleteStrand p β : BraidGroup n) F c ∧
          ∀ j, ι₁ (c j) = f (p.succAbove j) := by
      rw [← cableValue_eq_deleteStrand β hw p]
      have key : ∀ m (hm : ∑ q, keepSizes p q = m), ∃ c : Fin m → Fin F.numComponents,
          IsLabelledClosure (cableValue m w (keepSizes p)) F c ∧
            ∀ q (hq : keepSizes p q = 1), ι₁ (c (keptPlace hm hq)) = f q := by
        rintro m rfl
        refine ⟨cV, ?_, hlab⟩
        rw [show cableValue (∑ q, keepSizes p q) w (keepSizes p) =
          ofWord (w.blockCable (keepSizes p)) from
            (ofWord_toWord fun _ => add_two_le_of_mem_blockLetters).symm]
        exact hcV
      obtain ⟨c, h₁, h₂⟩ := key n (sum_keepSizes p)
      refine ⟨c, h₁, fun j => ?_⟩
      have hq : keepSizes p (p.succAbove j) = 1 := if_neg (Fin.succAbove_ne p j)
      rw [← h₂ _ hq]
      congr 2
      refine Fin.ext ?_
      simp only [keptPlace, blockStart_keepSizes]
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp_all <;> omega
    have hne : ∀ i, ι i ≠ f p := fun i e => (hr p).1 ⟨i, e⟩ hp
    choose ι' hι' using fun i => (hrange (ι i)).2 (hne i)
    refine closureClass_forgetStrands_eq (deleteStrand p β) (φ ∘ p.succAbove) V
      (fun j hj => hU _ (Finset.mem_filter.1 hj).2) hclosed G ι'
      (fun a b hab => hι ((hι' a).symm.trans ((congrArg ι₁ hab).trans (hι' b))))
      (fun i => ?_) (fun j => ?_) (fun i j hij => hfr i _ ?_) N hN
    · show L.curve (ι₁ (ι' i)) = _
      rw [hι', hcur]
    · rw [show j ∉ V ↔ p.succAbove j ∉ U by simp [V], ← hr, ← hc' j]
      refine ⟨?_, ?_⟩ <;> rintro ⟨i, hi⟩
      · exact ⟨i, (hι' i).symm.trans (congrArg ι₁ hi)⟩
      · exact ⟨i, ι₁.injective ((hι' i).trans hi)⟩
    · rw [← hι', hij, hc']

end Canon.BraidGroup

end
