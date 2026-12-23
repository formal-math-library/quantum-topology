/-
The value of a twisted cable linked with an unknot, and its integral along the unknot.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegralTurn
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OneStrandIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistShedding
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CircleLevels
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistWord
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle
import Canon.Lemmas.Tangle.Coloured.Support

/-!
# A twisted cable linked with an unknot

The diagram of a word and of the left half of an unknot with `±1` full twists has the value of
the circle around one strand, cabled over the strands of the word and turned on those that run
downwards. So it integrates along the circle to `U±`.

## Main results

* `FiniteTypeFoundations.exists_twistedCircle_value`: the value.
* `FiniteTypeFoundations.exitPlace_twistedCircle`: the arcs run straight through.
* `FiniteTypeFoundations.integratesTo_twistedCircle`: the integral along the circle.
* `FiniteTypeFoundations.integratesTwistedCircle`: such a diagram exists on every word.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Kontsevich
open StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra (pull glue halfChord)
open GradedCompletion (exp component)
open Autonomous.WordCat (Slab Gen IsPath)
open TangleB (RibbonCat)
open TangleB.RibbonCat (ofWord ofList pt twistWordAut twistedCircle)
open CategoryTheory MonoidalCategory
open QTangleDecomposition (markSeries TwistValue SameValue)

section Rebracketing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The re-bracketing element of the word with a pair to its right. -/
theorem wordComb_circleWord (hΦ : IsAssociator R Φ) {N n : ℕ} (t : NonAssocWord Bool)
    (hn : (Level.signList t).length = n) :
    wordComb hΦ N (circleWord t) = wordComb hΦ N t * assocAt hΦ N 0 n 1 1 := by
  have h0 : ∀ p q, assocAt hΦ N 0 0 p q = 1 := fun p q => by
    refine Units.ext (hΦ.pull_eq_one _ 0 fun c hc => ?_)
    unfold cable at hc
    split_ifs at hc <;> first | omega | exact absurd hc (by decide)
  rw [← hn, ← length_unsigned, wordComb, wordComb, circleWord, Level.unsigned_mul]
  induction Level.unsigned t using WithOne.recOneCoe with
  | one =>
    rw [one_mul]
    show assocAt hΦ N 0 0 1 1 * 1 * 1 = 1 * assocAt hΦ N 0 0 1 1
    rw [mul_one, mul_one, one_mul]
  | coe a =>
    show assocAt hΦ N 0 0 a.length _ * comb hΦ N 0 a 0 *
        (assocAt hΦ N 0 (0 + a.length) 1 1 * 1 * 1) =
      comb hΦ N 0 a 0 * assocAt hΦ N 0 a.length 1 1
    rw [h0, one_mul, mul_one, mul_one, Nat.zero_add]

/-- Re-bracketings of the first strands come from the first strands. -/
theorem exists_pull_firstStrands (hΦ : IsAssociator R Φ) {N k : ℕ} (hk : k ≤ N)
    {g : (CompletedChordAlgebra R (Fin N))ˣ} (hg : g ∈ localSubgroup hΦ N (strands N 0 k)) :
    ∃ z, g.val = pull R (firstStrands N k) z := by
  induction hg using Subgroup.closure_induction'' with
  | one => exact ⟨1, (map_one _).symm⟩
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨pull R (fun b => f (Fin.castLE hk b)) hΦ.unit.val, ?_⟩
    rw [val_pullU, CompletedChordAlgebra.pull_pull]
    refine congrArg (fun f => pull R f _) (funext fun c => ?_)
    unfold firstStrands
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hf c hne).2
  | inv_mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨pull R (fun b => f (Fin.castLE hk b)) hΦ.unit⁻¹.val, ?_⟩
    rw [← map_inv, val_pullU, CompletedChordAlgebra.pull_pull]
    refine congrArg (fun f => pull R f _) (funext fun c => ?_)
    unfold firstStrands
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hf c hne).2
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a * b, by rw [Units.val_mul, ha, hb, map_mul]⟩

end Rebracketing

/-- The conjugate of the twist by the brackets of a word with a pair to its right only sees the
brackets of the pair. -/
theorem conj_wordComb_circleWord {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) {n : ℕ} (t : NonAssocWord Bool)
    (hn : (Level.signList t).length = n) (c : ℚ) :
    (wordComb hΦ (n + 2) (circleWord t)).val *
        exp (c • pull ℚ (firstStrands (n + 2) (n + 1)) (BraidRep.allChords ℚ (n + 1))) *
        (wordComb hΦ (n + 2) (circleWord t))⁻¹.val =
      (assocAt hΦ (n + 2) 0 n 1 1).val *
        exp (c • pull ℚ (firstStrands (n + 2) (n + 1)) (BraidRep.allChords ℚ (n + 1))) *
        (assocAt hΦ (n + 2) 0 n 1 1)⁻¹.val := by
  set A := assocAt hΦ (n + 2) 0 n 1 1
  set C := wordComb hΦ (n + 2) t
  have hmem : C ∈ localSubgroup hΦ (n + 2) (strands (n + 2) 0 n) := by
    have h := combWord_mem hΦ (N := n + 2) 0 (Level.unsigned t) 0
    simp only [length_unsigned, hn, Nat.zero_add] at h
    exact h
  have hA : Commute A C := by
    refine commute_pullU_of_mem_localSubgroup hΦ hmem _ (Or.inl ⟨0, fun a ha => ?_⟩)
    have : a.val < n := ha.2
    simp [cable, this]
  have hX : Commute C.val
      (exp (c • pull ℚ (firstStrands (n + 2) (n + 1)) (BraidRep.allChords ℚ (n + 1)))) := by
    obtain ⟨z, hz⟩ := exists_pull_firstStrands hΦ (N := n + 2) (k := n + 1) (by omega)
      (localSubgroup_mono hΦ (strands_subset le_rfl (Nat.le_succ n)) hmem)
    refine (GradedCompletion.commute_exp_left ?_ (Commute.smul_left ?_ c)).symm
    · rw [map_smul, CompletedChordAlgebra.component_pull, BraidRep.component_zero_allChords,
        map_zero, smul_zero]
    · rw [hz]
      exact (BraidRep.commute_allChords ℚ z).map _
  rw [wordComb_circleWord hΦ t hn, ← hA.eq, mul_inv_rev, Units.val_mul, Units.val_mul,
    mul_assoc A.val, hX.eq, ← mul_assoc, ← mul_assoc, mul_assoc _ C.val, Units.mul_inv, mul_one]


variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {Φ : CompletedChordAlgebra ℚ (Fin 3)}

omit [Fintype Y] [DecidableEq Y] in
/-- A series on one component as series on single components. -/
theorem pull_single_eq_singles (x : X) (b : CompletedChordAlgebra ℚ (Fin 1)) :
    pull ℚ (singleStrand x) b = singles fun y => if y = x then b else 1 := by
  classical
  unfold singles
  rw [List.map_congr_left (g := fun y => if y = x then pull ℚ (singleStrand x) b else 1)
      fun y _ => by by_cases h : y = x <;> simp [h],
    prod_map_ite_unique (Finset.nodup_toList _) _ fun _ _ _ _ e e' => e.trans e'.symm,
    if_pos ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩]

/-- **The value of the twisted cable with an unknot.** -/
theorem exists_twistedCircle_value (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    {n : ℕ} (w : List Bool) (W : List (Slab RibbonCat.sig))
    (h : IsPath w W w) (hW : ofWord W h = twistedCircle ε w)
    {Z : Type} [Fintype Z] [DecidableEq Z] (D : QTangleDecomposition Z) (hD : D.slabWord = W)
    (htb : D.top = D.bottom) (hv : boundarySigns D.bottom = w) (hn : w.length = n) :
    (Level.signList D.bottom).length = n ∧
    ∃ ρ : Fin n ⊕ Fin 1 ≃ Z, (∀ x, D.closed (ρ x) = Sum.isRight x) ∧
      (∀ i : Fin n,
        D.entryPlace (ρ (.inl i)) = (!(Level.signList D.bottom).getD i.val false, i.val) ∧
        D.exitPlace (ρ (.inl i)) = ((Level.signList D.bottom).getD i.val false, i.val)) ∧
      completedChordsToJacobi ℚ D.closed
          (D.withNu Φ fun x => D.numMinima x + if D.closed x then 1 else 0) =
        completedChordsToJacobi ℚ D.closed
          (singles (fun x => (if D.closed x then nu Φ * nu Φ else 1) *
              exp ((ε : ℚ) • halfChord ℚ (0 : Fin 1) 0)) *
            glue ℚ (circlePieces ρ)
              (fun a : Fin (n + 2) => !(Level.signList (circleWord D.bottom)).getD a.val false)
              ((assocAt hΦ (n + 2) 0 n 1 1).val *
                exp ((ε : ℚ) • pull ℚ (firstStrands (n + 2) (n + 1))
                  (BraidRep.allChords ℚ (n + 1))) *
                (assocAt hΦ (n + 2) 0 n 1 1)⁻¹.val)) := by
  set t := D.bottom with ht
  set u := circleWord t with hu
  have hwl : (Level.signList t).length = n := by rw [← hn, ← hv, boundarySigns, List.length_map]
  have huv : boundarySigns u = (w ++ [false]) ++ [true] := by
    simp [hu, boundarySigns, signList_circleWord, ← hv]
  obtain ⟨W₀, h₀, hW₀⟩ := RibbonCat.exists_eq_ofWord (twistWordAut (w ++ [false]) ^ ε).hom
  obtain ⟨Y, hYb, hYf, hY, ha, hb, heq⟩ := exists_twist_zpow_words (w ++ [false])
    (a := ε.natAbs) (b := (ε + ε.natAbs).toNat) (by omega) h₀ hW₀.symm
  have hN : (w ++ [false] ++ [true]).length = n + 2 := by simp [hn]
  obtain ⟨m, G, eG, hGw, hGt, hGb, hGn, heG, -⟩ :=
    QTangleDecomposition.exists_twistBraidDiagram hΦ hN huv hYb hYf hY
  obtain ⟨mM, M, hMw, hMt, hMb⟩ := exists_slabWord_eq (t := u) (b := u)
    (W := W₀.map (Slab.addRight [true])) (huv.symm ▸ IsPath.addRight [true] h₀)
  have hGM := QTangleDecomposition.twistValue_twistBraid hΦ hG (n := ε) (a := ε.natAbs)
    (b := (ε + ε.natAbs).toNat) (by omega) h₀ hY ha hb heq hGw (hGt.trans hGb.symm)
    (by rw [hGb, huv]) ((finCongr hN).trans eG) (fun i => by simpa using heG (finCongr hN i))
    M hMw (hMt.trans hGt.symm) (hMb.trans hGb.symm)
  obtain ⟨mP, P, hPl, hPt, hPb⟩ :=
    QTangleDecomposition.exists_of_levels t u [capLevel t] rfl
  obtain ⟨mQ, Q, hQl, hQt, hQb⟩ :=
    QTangleDecomposition.exists_of_levels u t [cupLevel t] rfl
  obtain ⟨m₁, E₁, c₁, hc₁, -, hE₁t, hE₁b⟩ :=
    QTangleDecomposition.exists_stack G Q (hGb.trans hQt.symm)
  obtain ⟨m₂, E, c₂, hc₂, -, hEt, -⟩ :=
    QTangleDecomposition.exists_stack P E₁ (hPb.trans (hGt.symm.trans hE₁t.symm))
  obtain ⟨m₃, D₁, d₁, hd₁, hD₁w, hD₁t, hD₁b⟩ :=
    QTangleDecomposition.exists_stack M Q (hMb.trans hQt.symm)
  obtain ⟨m₄, D₀, d₂, hd₂, hD₀w, hD₀t, hD₀b⟩ :=
    QTangleDecomposition.exists_stack P D₁ (hPb.trans (hMt.symm.trans hD₁t.symm))
  have hEl : E.levels = capLevel t :: (G.levels ++ [cupLevel t]) := by
    rw [hc₂.levels, hc₁.levels, hPl, hQl, List.singleton_append]
  set z := exp ((ε : ℚ) • halfChord ℚ (0 : Fin 1) 0) with hz
  have hGtopPts : ∀ q ∈ topMarks (w ++ [false]).length,
      q ∈ QTangle.points G.top G.levels := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range, List.length_append, List.length_singleton, hn] at hj
    refine QTangleDecomposition.mem_points_iff.mpr ⟨Nat.zero_le _, ?_⟩
    simp [QTangle.dirs, hGt, hu, signList_circleWord, hwl]
    omega
  have hT₁ := TwistValue.stack hc₁ hd₁ hGM (SameValue.refl Q).twistValue
  have hQ1 : (1 : Fin mQ → CompletedChordAlgebra ℚ (Fin 1)) = markSeries Q z [] :=
    funext fun _ => rfl
  have hP1 : (1 : Fin mP → CompletedChordAlgebra ℚ (Fin 1)) = markSeries P z [] :=
    funext fun _ => rfl
  rw [hQ1] at hT₁
  have hT₁' : TwistValue Φ
      (markSeries E₁ z (topMarks (w ++ [false]).length)) E₁ D₁ := by
    have e : markSeries E₁ z (topMarks (w ++ [false]).length) = _ :=
      funext fun x => ((hc₁.prod_markSeries z hGtopPts (L' := []) (fun _ hq => absurd hq
        List.not_mem_nil) x).trans (by rw [List.map_nil, List.append_nil])).symm
    exact e ▸ hT₁
  have hT₂ := TwistValue.stack hc₂ hd₂ (SameValue.refl P).twistValue hT₁'
  rw [hP1] at hT₂
  have hE₁pts : ∀ q ∈ topMarks (w ++ [false]).length,
      q ∈ QTangle.points E₁.top E₁.levels :=
    fun q hq => hc₁.toIsStack.mem_points_left (hGtopPts q hq)
  set marks := (topMarks (w ++ [false]).length).map fun q : ℕ × ℕ =>
    (1 + q.1, q.2) with hmarks
  have hT : TwistValue Φ (markSeries E z marks) E D₀ := by
    have e : markSeries E z marks = _ := funext fun x =>
      ((hc₂.prod_markSeries z (L := []) (fun _ hq => absurd hq List.not_mem_nil) hE₁pts x).trans
        (by rw [List.nil_append, hPl]; rfl)).symm
    exact e ▸ hT₂
  -- the reference diagram has the word of the twisted circle
  obtain ⟨h', hW'⟩ := ofWord_circle_words w h₀ hW₀.symm
  have hD₀W : D₀.slabWord = [⟨w, Gen.cup (S := RibbonCat.sig) false, []⟩] ++
      (W₀.map (Slab.addRight [true]) ++ [⟨w, Gen.cap (S := RibbonCat.sig) true, []⟩]) := by
    rw [hD₀w, hD₁w, hMw]
    simp [QTangleDecomposition.slabWord, hPl, hQl, levelSlab_capLevel, hv]
  have hsame : SameValue Φ D₀ D := wordsAgree_of_ofWord_eq hΦ hG h' h (hW'.trans hW.symm)
    _ _ D₀ D hD₀W hD (by rw [hD₀t, hPt, htb]) (by rw [hD₀b, hD₁b, hQb])
  obtain ⟨π, hπ, hint⟩ := (hT.trans_sameValue hsame).exists_matching
  -- the components of the braid with the circle
  obtain ⟨U, hU, hUv⟩ := QTangleDecomposition.exists_prod_stepEl_twist hΦ G hN hYb hYf hGw
    (hGt.trans hGb.symm) (by rw [hGb, huv])
  have hpure : (G.levels.map fun l : Level => l.shape.stepPerm (n + 2) [] [] 0).prod = 1 := by
    have h := congrArg SemidirectProduct.rightHom hU
    rw [map_list_prod, List.map_map, SemidirectProduct.rightHom_inl] at h
    exact h
  obtain ⟨e, harc, hcirc, hmem, hmin, hval⟩ := QTangleDecomposition.exists_circleComponents hwl hEl
    (hEt.trans hPt) hGt (hGw ▸ hYb.map_addRight _) hpure
  set ρ : Fin n ⊕ Fin 1 ≃ Z := e.trans π.symm with hρ
  have hρr : ∀ x, D.closed (ρ x) = x.isRight := fun x => by
    rw [← hπ.closed (ρ x), hρ, Equiv.trans_apply, π.apply_symm_apply]
    rcases x with i | z
    · exact (harc i).1
    · rw [Subsingleton.elim z 0]; exact hcirc
  refine ⟨hwl, ρ, hρr, fun i => ?_, ?_⟩
  · have hcl : D.closed (ρ (.inl i)) = false := hρr _
    have e1 := hπ.entry _ hcl
    have e2 := hπ.exit _ hcl
    rw [hρ, Equiv.trans_apply, π.apply_symm_apply] at e1 e2
    exact ⟨e1.symm.trans (harc i).2.1, e2.symm.trans (harc i).2.2⟩
  · have hmark : ∀ x, markSeries E z marks (e x) = z := fun x => by
      classical
      unfold markSeries
      rw [hmarks, topMarks, List.map_map, List.map_map]
      have hiff : ∀ j < n + 1, ((1, j) : ℕ × ℕ) ∈ E.walk (e x) ↔
          (if h : j < n then (Sum.inl ⟨j, h⟩ : Fin n ⊕ Fin 1) else .inr 0) = x := by
        intro j hj
        have hm := hmem ⟨j, by omega⟩
        simp only [circleThread] at hm
        exact ⟨fun h => e.injective
          ((E.covers _ ((E.walk_nodup _).2 _ h)).unique hm h), fun h => h ▸ hm⟩
      rw [List.map_congr_left (g := fun j =>
          if (if h : j < n then (Sum.inl ⟨j, h⟩ : Fin n ⊕ Fin 1) else .inr 0) = x then z else 1)
          fun j hj => by
            rw [List.mem_range, List.length_append, List.length_singleton, hn] at hj
            exact if_congr (hiff j hj) rfl rfl,
        prod_map_ite_unique List.nodup_range z fun j hj j' hj' h h' => ?_,
        if_pos]
      · rcases x with i | z'
        · exact ⟨i.val, List.mem_range.mpr (by simp [hn]), dif_pos i.isLt⟩
        · exact ⟨n, List.mem_range.mpr (by simp [hn]),
            by rw [dif_neg (lt_irrefl n), Subsingleton.elim z' 0]⟩
      · rw [List.mem_range, List.length_append, List.length_singleton, hn] at hj hj'
        have h'' := h.trans h'.symm
        split_ifs at h'' with a b
        · exact congrArg Fin.val (Sum.inl.inj h'')
        · omega
    have hD1 : completedChordsToJacobi ℚ D.closed (D.withNu Φ D.numMinima) =
        completedChordsToJacobi ℚ D.closed (singles (fun _ => z) *
          (singles (fun x => if D.closed x then nu Φ else 1) *
            glue ℚ (circlePieces ρ) (fun a : Fin (n + 2) => !(Level.signList u).getD a.val false)
              U.val)) := by
      refine Subtype.ext (funext fun d => ?_)
      show (D.integral Φ).1 d = _
      rw [hint d, QTangleDecomposition.twisted, ← hπ.completedChordsToJacobi_glue,
        show E.withNu Φ E.numMinima =
          singles (fun x => nu Φ ^ E.numMinima x) * E.compositeValue Φ from rfl,
        hval hΦ, hU, SemidirectProduct.left_inl, glue_singles_mul π.symm,
        glue_singles_mul π.symm,
        CompletedChordAlgebra.glue_glue ℚ (circlePieces_injective e.injective)
          (fun a b h => π.symm.injective (Prod.mk.inj h).1) _ (fun _ => false)
          (circlePieces_injective ρ.injective) (fun _ => rfl) (fun _ _ hab h => ?_)
          (fun _ => (Bool.xor_false _).symm)]
      · refine congrArg (fun v => (completedChordsToJacobi ℚ D.closed v).1 d)
          (congrArg₂ (· * ·) (congrArg singles (funext fun x => ?_))
            (congrArg (· * _) (congrArg singles (funext fun x => ?_))))
        · obtain ⟨x', hx'⟩ := e.surjective (π x)
          simp [← hx', hmark]
        · obtain ⟨x', hx'⟩ := e.surjective (π x)
          have hx : x = ρ x' := by simp [hρ, hx']
          simp only [Function.comp_apply, Equiv.symm_symm, ← hx', hmin]
          rw [hx, hρr]
          rcases x' with _ | _ <;> simp
      · exact Or.inr ⟨π.symm.injective hab, h⟩
    rw [hUv, hGb, hu, List.length_append, List.length_singleton, hn,
      conj_wordComb_circleWord hΦ t hwl] at hD1
    rw [QTangleDecomposition.withNu_add]
    refine (completedChordsToJacobi_singles_congr Finset.univ.toList id _ hD1).trans ?_
    refine congrArg _ ?_
    show singles _ * _ = _
    rw [← mul_assoc, ← singles_mul, ← mul_assoc, ← singles_mul]
    refine congrArg (· * _) (congrArg singles (funext fun x => ?_))
    cases D.closed x with
    | false => simp [hz]
    | true =>
      simp only [if_true, pow_one]
      rw [mul_assoc, (commute_one_strand z (nu Φ)).eq, ← mul_assoc]

/-- A bijection that keeps the one circle fixes it. -/
theorem apply_inr_zero_eq {n : ℕ} {D : QTangleDecomposition (Fin n ⊕ Fin 1)}
    {ρ : Fin n ⊕ Fin 1 ≃ Fin n ⊕ Fin 1} (hρ : ∀ x, D.closed (ρ x) = Sum.isRight x)
    (hc : D.closed = Sum.isRight) : ρ (.inr 0) = .inr 0 := by
  have h := hρ (.inr 0)
  rw [hc] at h
  rcases hx : ρ (.inr 0) with i | z
  · rw [hx] at h; cases h
  · rw [Subsingleton.elim z 0]

/-- The twisted cable has as many arcs as letters. -/
theorem length_twistedCircle (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    {n : ℕ} (w : List Bool) (W : List (Slab RibbonCat.sig))
    (h : IsPath w W w) (hW : ofWord W h = twistedCircle ε w)
    (D : QTangleDecomposition (Fin n ⊕ Fin 1)) (hD : D.slabWord = W) (htb : D.top = D.bottom)
    (hv : boundarySigns D.bottom = w) : w.length = n := by
  obtain ⟨-, ρ, -⟩ := exists_twistedCircle_value hΦ hG w W h hW D hD htb hv rfl
  simpa using Fintype.card_congr ρ

/-- **The arcs of the twisted cable run straight through.** -/
theorem exitPlace_twistedCircle (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    {n : ℕ} (w : List Bool) (W : List (Slab RibbonCat.sig))
    (h : IsPath w W w) (hW : ofWord W h = twistedCircle ε w)
    (D : QTangleDecomposition (Fin n ⊕ Fin 1)) (hD : D.slabWord = W) (htb : D.top = D.bottom)
    (hv : boundarySigns D.bottom = w) (hc : D.closed = Sum.isRight) (i : Fin n) :
    D.exitPlace (.inl i) = (!(D.entryPlace (.inl i)).1, (D.entryPlace (.inl i)).2) := by
  obtain ⟨-, ρ, hρ, hplace, -⟩ := exists_twistedCircle_value hΦ hG w W h hW D hD htb hv
    (length_twistedCircle hΦ hG w W h hW D hD htb hv)
  have hρ0 := apply_inr_zero_eq hρ hc
  obtain ⟨x, hx⟩ := ρ.surjective (.inl i)
  rcases x with j | z
  · rw [← hx, (hplace j).1, (hplace j).2, Bool.not_not]
  · rw [Subsingleton.elim z 0, hρ0] at hx
    cases hx

/-- The circle around one strand, cabled and turned: the series on the pieces. -/
theorem turn_pull_oneStrandCircle (hΦ : IsAssociator ℚ Φ) (ε : ℤ) {n : ℕ}
    (ρ : Fin n ⊕ Fin 1 ≃ Fin n ⊕ Fin 1) (hρ0 : ρ (.inr 0) = .inr 0)
    (r : Fin n ⊕ Fin 1 → Bool) (hr : r (.inr 0) = false) :
    glue ℚ (fun z => (z, 0)) r (pull ℚ
        (Sum.elim (fun _ => some (.inl 0)) fun s => some (.inr s) :
          Fin n ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1)) (oneStrandCircle Φ ε)) =
      singles (fun x => (if Sum.isRight x then nu Φ * nu Φ else 1) *
          exp ((ε : ℚ) • halfChord ℚ (0 : Fin 1) 0)) *
        glue ℚ (fun a : Fin (n + 2) => (ρ (circleThread n a), if a.val = n + 1 then 1 else 0))
          (fun a => if a.val = n + 1 then true else r (ρ (circleThread n a)))
          ((assocAt hΦ (n + 2) 0 n 1 1).val *
            exp ((ε : ℚ) • pull ℚ (firstStrands (n + 2) (n + 1)) (BraidRep.allChords ℚ (n + 1))) *
            (assocAt hΦ (n + 2) 0 n 1 1)⁻¹.val) := by
  set A := assocAt hΦ (n + 2) 0 n 1 1 with hA
  set z := exp ((ε : ℚ) • halfChord ℚ (0 : Fin 1) 0) with hz
  let f : Fin n ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1) :=
    Sum.elim (fun _ => some (.inl 0)) fun s => some (.inr s)
  let p : Fin (n + 2) → (Fin n ⊕ Fin 1) × ℕ :=
    fun a => (ρ (circleThread n a), if a.val = n + 1 then 1 else 0)
  let g : Fin (n + 2) → Option (Fin 3) := cable (n + 2) 0 n (n + 1) (n + 2)
  have hid : Function.Injective fun x : Fin n ⊕ Fin 1 => (x, 0) := fun a b h => (Prod.mk.inj h).1
  have hp : Function.Injective p := by
    intro a b h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1 := ρ.injective h1
    unfold circleThread at h1
    apply Fin.ext
    split_ifs at h1 h2 <;> simp only [Sum.inl.injEq, Fin.mk.injEq] at h1 <;> omega
  have hone : ∀ x, (ρ x).isRight = x.isRight := fun x => by
    rcases x with i | s
    · rcases hx : ρ (.inl i) with j | s
      · rfl
      · exact absurd (ρ.injective (hx.trans (by rw [Subsingleton.elim s 0, hρ0]))) Sum.inl_ne_inr
    · rw [Subsingleton.elim s 0, hρ0]
  have hg : ∀ a : Fin (n + 2), g a =
      if a.val < n then some 0 else if a.val = n then some 1 else some 2 := fun a => by
    have := a.isLt
    simp only [g, cable]
    split_ifs <;> first | rfl | omega
  rw [oneStrandCircle, map_mul, CompletedChordAlgebra.pull_pull,
    show (fun x => (f x).bind (Sum.elim (fun _ => none) some)) = singleStrand (.inr 0) from
      funext fun x => by
        rcases x with i | s
        · simp [f, singleStrand]
        · simp [f, singleStrand, Subsingleton.elim s 0],
    (QTangleDecomposition.commute_completed_pull_single _ (nu Φ * nu Φ) _).symm.eq,
    QTangleDecomposition.glue_turn_pull_single_mul, hr, CompletedChordAlgebra.glue_self,
    CompletedChordAlgebra.pull_glue ℚ (p := (![(Sum.inl 0, 0), (Sum.inr 0, 0), (Sum.inr 0, 1)] :
        Fin 3 → (Fin 1 ⊕ Fin 1) × ℕ)) (p' := p) (f := g)
      (r' := fun a => decide (a.val = n + 1)) (by decide) hp ?_ ?_,
    CompletedChordAlgebra.glue_glue ℚ hp hid _ r hp (t := fun a =>
      if a.val = n + 1 then true else r (p a).1) (fun _ => rfl)
      (fun a b hab hlt => Or.inr ⟨hab, ?_⟩) ?_]
  · have hgA : pull ℚ g Φ = A.val := by
      simp only [g, hA, assocAt, val_pullU, IsAssociator.val_unit, Nat.zero_add]
    have hgI : pull ℚ g (Ring.inverse Φ) = A⁻¹.val := by
      rw [hA, assocAt, ← map_inv, val_pullU,
        (congrArg Ring.inverse hΦ.val_unit).symm.trans (Ring.inverse_unit _)]
      simp only [g, Nat.zero_add]
    have hgE : pull ℚ g (pull ℚ (![some 0, some 0, none] : Fin 3 → Option (Fin 1)) z) =
        ((Finset.univ.toList (α := Fin (n + 1))).map fun j =>
          pull ℚ (singleStrand (Fin.castLE (by omega) j : Fin (n + 2))) z).prod *
        exp ((ε : ℚ) • pull ℚ (firstStrands (n + 2) (n + 1)) (BraidRep.allChords ℚ (n + 1))) := by
      rw [CompletedChordAlgebra.pull_pull,
        show (fun a => (g a).bind ![some 0, some 0, none]) =
            fun a => (firstStrands (n + 2) (n + 1) a).bind fun _ => some (0 : Fin 1) from
          funext fun a => by
            rw [hg]
            unfold firstStrands
            split_ifs <;> first | rfl | omega,
        ← CompletedChordAlgebra.pull_pull, hz, pull_const_exp, map_mul,
        StrandChord.CompletedChordAlgebra.pull_exp, map_smul]
      refine congrArg (· * _) ?_
      rw [singles, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
      rw [Function.comp_apply, CompletedChordAlgebra.pull_pull]
      refine congrArg (fun f => pull ℚ f _) (funext fun a => ?_)
      unfold firstStrands singleStrand
      by_cases ha : a.val < n + 1
      · simp [ha, Fin.ext_iff]
      · have : a ≠ Fin.castLE (by omega) j := fun h => ha (by rw [h]; exact j.isLt)
        simp [ha, this]
    simp only [map_mul]
    rw [hgA, hgE, hgI, ← mul_assoc A.val,
      ← (Commute.list_prod_left _ A.val fun u hu => ?_).eq, mul_assoc _ A.val,
      mul_assoc _ (A.val * _),
      show ((Finset.univ.toList (α := Fin (n + 1))).map fun j =>
          pull ℚ (singleStrand (Fin.castLE (by omega) j : Fin (n + 2))) z).prod =
        (((Finset.univ.toList (α := Fin (n + 1))).map (Fin.castLE (by omega))).map fun i =>
          pull ℚ (singleStrand (i : Fin (n + 2))) z).prod from by rw [List.map_map]; rfl,
      glue_prod_single_exp_mul hp, List.map_map, Function.comp_def,
      show ((Finset.univ.toList (α := Fin (n + 1))).map fun j =>
          pull ℚ (singleStrand (p (Fin.castLE (by omega) j)).1) z).prod =
          singles fun _ => z from ?_,
      pull_single_eq_singles, ← mul_assoc, ← singles_mul]
    · rw [← singles_mul]
      refine congrArg (· * _) (congrArg singles (funext fun x => congrArg (· * z) ?_))
      rcases x with i | s <;> simp [Subsingleton.elim _ (0 : Fin 1)]
    · refine (congrArg List.prod (List.map_congr_left fun j _ => ?_)).trans
        (prod_single_equiv (finSumFinEquiv.symm.trans ρ) fun _ => z)
      refine congrArg (fun x => pull ℚ (singleStrand x) z) (congrArg ρ ?_)
      refine finSumFinEquiv.injective ?_
      rw [Equiv.apply_symm_apply]
      have := j.isLt
      unfold circleThread
      simp only [Fin.val_castLE]
      split_ifs with hj
      · exact Fin.ext rfl
      · exact Fin.ext (by simp; omega)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
      exact QTangleDecomposition.commute_completed_pull_single _ _ _
  · intro a
    by_cases ha : a.val = n + 1
    · have : ρ (circleThread n a) = .inr 0 := by
        rw [show circleThread n a = .inr 0 by simp [circleThread, ha], hρ0]
      simp [ha, p, this, hr]
    · simp [ha, p]
  · rcases hx : ρ.symm (p a).1 with i | s
    · exfalso
      have ha : circleThread n a = .inl i := by simpa [p] using hx
      have hb : circleThread n b = .inl i := by rw [hab] at hx; simpa [p] using hx
      unfold circleThread at ha hb
      split_ifs at ha with ha'
      split_ifs at hb with hb'
      have e : a = b := Fin.ext (congrArg Fin.val (Sum.inl.inj (ha.trans hb.symm)) :)
      rw [e] at hlt
      exact lt_irrefl _ hlt
    · rw [Equiv.symm_apply_eq] at hx
      rw [hx, Subsingleton.elim s 0, hρ0, hr]
      simpa using hlt
  · intro a s hs
    rw [hg] at hs
    have := a.isLt
    show f (ρ (circleThread n a)) = _ ∧ (if a.val = n + 1 then 1 else 0) = _ ∧ _
    have hf : ∀ x, f (ρ x) = Sum.elim (fun _ => some (.inl 0)) (fun _ => some (.inr 0)) x := by
      intro x
      rcases x with i | s'
      · rcases hx : ρ (.inl i) with j | s''
        · rfl
        · have := hone (.inl i)
          rw [hx] at this
          cases this
      · rw [Subsingleton.elim s' 0, hρ0]
        rfl
    rw [hf]
    unfold circleThread
    split_ifs at hs with h1 h2 <;> cases hs <;> simp [*] <;> omega
  · intro s k hk
    rcases k with i | z'
    · have hs : s = 0 := by
        revert hk; fin_cases s <;> simp
      obtain ⟨x, hx⟩ := ρ.surjective (.inl i)
      rcases x with j | z''
      · refine ⟨⟨j.val, by omega⟩, by simp [hg, hs, j.isLt], ?_⟩
        simpa [p, circleThread, j.isLt] using hx
      · rw [Subsingleton.elim z'' 0, hρ0] at hx; cases hx
    · have hs : s = 1 ∨ s = 2 := by
        revert hk; fin_cases s <;> simp
      rw [Subsingleton.elim z' 0, ← hρ0]
      rcases hs with rfl | rfl
      · exact ⟨⟨n, by omega⟩, by simp [hg], by simp [p, circleThread]⟩
      · exact ⟨⟨n + 1, by omega⟩, by simp [hg], by simp [p, circleThread]⟩

/-- On the closed circle the order of its two pieces does not count. -/
theorem completedChordsToJacobi_circlePieces {n : ℕ} (ρ : Fin n ⊕ Fin 1 ≃ Fin n ⊕ Fin 1)
    (hρ0 : ρ (.inr 0) = .inr 0) (r : Fin (n + 2) → Bool)
    (u : CompletedChordAlgebra ℚ (Fin (n + 2))) :
    completedChordsToJacobi ℚ Sum.isRight (glue ℚ (circlePieces ρ) r u) =
      completedChordsToJacobi ℚ Sum.isRight (glue ℚ
        (fun a : Fin (n + 2) => (ρ (circleThread n a), if a.val = n + 1 then 1 else 0)) r u) := by
  set q : Fin (n + 2) → (Fin n ⊕ Fin 1) × ℕ :=
    fun a => (ρ (circleThread n a), if a.val = n + 1 then 1 else 0) with hq
  have hqinj : Function.Injective q := by
    intro a b h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1 := ρ.injective h1
    unfold circleThread at h1
    apply Fin.ext
    split_ifs at h1 h2 <;> simp only [Sum.inl.injEq, Fin.mk.injEq] at h1 <;> omega
  let a₀ : Fin (n + 2) := ⟨n, by omega⟩
  let a₁ : Fin (n + 2) := ⟨n + 1, by omega⟩
  let c : Fin n ⊕ Fin 1 → List (Fin (n + 2)) := fun x =>
    Sum.elim (fun i : Fin n => [⟨i.val, by omega⟩]) (fun _ => [a₀, a₁]) (ρ.symm x)
  have hmem : ∀ x a, a ∈ c x ↔ ρ (circleThread n a) = x := by
    intro x a
    rw [← Equiv.eq_symm_apply]
    simp only [c]
    rcases ρ.symm x with i | z
    · simp only [Sum.elim_inl, List.mem_singleton, circleThread]
      split_ifs with h
      · simp [Fin.ext_iff]
      · simp only [iff_false, Fin.ext_iff]
        omega
    · simp only [Sum.elim_inr, List.mem_cons, List.not_mem_nil, or_false, circleThread]
      split_ifs with h
      · simp [a₀, a₁, Fin.ext_iff]
        omega
      · simp [a₀, a₁, Fin.ext_iff, Subsingleton.elim z 0]
        omega
  have hj : IsJoining (skeletonKinds fun _ : Fin (n + 2) => false)
      (skeletonKinds (Sum.isRight : Fin n ⊕ Fin 1 → Bool)) c :=
    ⟨⟨fun x => by simp only [c]; rcases ρ.symm x with i | z <;> simp [a₀, a₁],
      fun x y hxy a ha hb => hxy (((hmem x a).mp ha).symm.trans ((hmem y a).mp hb)),
      fun a => ⟨_, (hmem _ a).mpr rfl⟩⟩,
      fun x => Or.inr ⟨fun _ _ => rfl, skeletonKinds_interval_or_circle _ x⟩⟩
  have hid : Function.Injective fun a : Fin (n + 2) => (a, 0) := fun a b h => (Prod.mk.inj h).1
  have key : ∀ {p : Fin (n + 2) → (Fin n ⊕ Fin 1) × ℕ}, Function.Injective p →
      glue ℚ p r u = glue ℚ p (fun _ => false) (glue ℚ (fun a => (a, 0)) r u) := fun {p} hp =>
    (CompletedChordAlgebra.glue_glue ℚ hid hp r (fun _ => false) hp (fun _ => rfl)
      (fun _ _ _ h => Or.inl h) (fun a => (Bool.xor_false _).symm) u).symm
  have hP : ∀ x, ∃ l, (skeletonKinds (Sum.isRight : Fin n ⊕ Fin 1 → Bool) x).SameLegs (c x) l ∧
      l.Pairwise fun a b => (circlePieces ρ a).2 < (circlePieces ρ b).2 := fun x => by
    obtain ⟨y, rfl⟩ := ρ.surjective x
    rcases y with i | z
    · exact ⟨c _, SiteKind.SameLegs.refl _ _, by simp [c]⟩
    · rw [Subsingleton.elim z 0, hρ0]
      refine ⟨[a₁, a₀], ?_, by simp [circlePieces, a₀, a₁]⟩
      rw [show skeletonKinds (Sum.isRight : Fin n ⊕ Fin 1 → Bool) (.inr 0) = SiteKind.circle from
        rfl, show c (.inr 0) = [a₀, a₁] by simp [c, ρ.symm_apply_eq.mpr hρ0.symm]]
      exact List.isRotated_append (l := [_]) (l' := [_])
  have hQ : ∀ x, ∃ l, (skeletonKinds (Sum.isRight : Fin n ⊕ Fin 1 → Bool) x).SameLegs (c x) l ∧
      l.Pairwise fun a b => (q a).2 < (q b).2 := fun x => by
    obtain ⟨y, rfl⟩ := ρ.surjective x
    refine ⟨c _, SiteKind.SameLegs.refl _ _, ?_⟩
    rcases y with i | z <;> simp [c, q, a₀, a₁]
  refine Subtype.ext (funext fun d => ?_)
  rw [key (circlePieces_injective ρ.injective), key hqinj,
    completedChordsToJacobi_glue (circlePieces_injective ρ.injective) hj
      (fun x a ha => (hmem x a).mp ha) hP,
    completedChordsToJacobi_glue hqinj hj (fun x a ha => (hmem x a).mp ha) hQ]

/-- **The twisted cable integrates along its unknot to `U±`.** -/
theorem integratesTo_twistedCircle (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {n : ℕ} (w : List Bool) (W : List (Slab RibbonCat.sig))
    (h : IsPath w W w) (hW : ofWord W h = twistedCircle ε w)
    (D : QTangleDecomposition (Fin n ⊕ Fin 1)) (hD : D.slabWord = W) (htb : D.top = D.bottom)
    (hv : boundarySigns D.bottom = w) (hc : D.closed = Sum.isRight) :
    IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0)
      (unknotFactor Φ ε) 1 := by
  obtain ⟨hn, ρ, hρ, -, hval⟩ := exists_twistedCircle_value hΦ hG w W h hW D hD htb hv
    (length_twistedCircle hΦ hG w W h hW D hD htb hv)
  have hρ0 := apply_inr_zero_eq hρ hc
  rw [hc] at hval
  have hdet : (Matrix.of fun _ _ : Fin 1 => (ε : ℚ)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    rcases hε with rfl | rfl <;> simp
  let r : Fin n ⊕ Fin 1 → Bool := fun x => Sum.elim
    (fun i : Fin n => !(Level.signList D.bottom).getD i.val false) (fun _ => false) (ρ.symm x)
  have hr : r (.inr 0) = false := by
    simp [r, ρ.symm_apply_eq.mpr hρ0.symm]
  have hrs : r = Sum.elim (fun i : Fin n => r (.inl i)) fun _ => false := funext fun x => by
    rcases x with i | z
    · rfl
    · rw [Subsingleton.elim z 0]; exact hr
  have hint := ((integratesTo_oneStrandCircle hΦ hG hε).pull hdet
    (Sum.elim (fun _ => some (.inl 0)) fun s => some (.inr s) :
      Fin n ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1)) fun _ => rfl).turn fun i => r (.inl i)
  rw [map_one, CompletedChordAlgebra.glue_one (fun a b h => (Prod.mk.inj h).1), ← hrs] at hint
  set Z := glue ℚ (fun z : Fin n ⊕ Fin 1 => (z, 0)) r (pull ℚ
    (Sum.elim (fun _ => some (.inl 0)) fun s => some (.inr s) :
      Fin n ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1)) (oneStrandCircle Φ ε)) with hZ
  have he : completedChordsToJacobi ℚ Sum.isRight Z = completedChordsToJacobi ℚ Sum.isRight
      (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0) := by
    rw [hval, hZ, turn_pull_oneStrandCircle hΦ ε ρ hρ0 r hr]
    refine completedChordsToJacobi_singles_congr Finset.univ.toList id _ ?_
    rw [completedChordsToJacobi_circlePieces ρ hρ0]
    refine congrArg (completedChordsToJacobi ℚ Sum.isRight) (congrArg (fun r' => glue ℚ _ r' _)
      (funext fun a => ?_))
    have := a.isLt
    simp only [r, Equiv.symm_apply_apply, circleThread, signList_circleWord]
    rcases lt_trichotomy a.val n with h | h | h
    · simp [h, show ¬a.val = n + 1 by omega, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show a.val < (Level.signList D.bottom).length by omega)]
    · simp [h, List.getD_eq_getElem?_getD, hn]
    · simp [show a.val = n + 1 by omega, List.getD_eq_getElem?_getD, hn]
  have h0 : component (ChordAlgebra.degreePart ℚ (Fin n ⊕ Fin 1)) 0 Z = 1 := by
    simp only [hZ, CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_pull,
      oneStrandCircle, GradedCompletion.component_zero_mul, map_one, one_mul,
      GradedCompletion.component_zero_exp, hG.component_zero,
      QTangleDecomposition.component_zero_nu Φ hG.component_zero]
    have hinv : component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 (Ring.inverse Φ) = 1 := by
      have h := congrArg (component (ChordAlgebra.degreePart ℚ (Fin 3)) 0)
        (Ring.inverse_mul_cancel Φ (hΦ.val_unit ▸ hΦ.unit.isUnit))
      rwa [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_one,
        hG.component_zero, mul_one] at h
    simp only [hinv, mul_one]
    rw [ChordAlgebra.glue_one (by decide), map_one,
      ChordAlgebra.glue_one fun a b h => (Prod.mk.inj h).1]
  exact hint.congr hdet
    (isGaussianAlong_canonicalLift_of_closed_eq h0 hint.gaussian
      (D.isComulSquare_withNu hG.component_zero hG.comul_component _) he.symm) he

/-- **On every word the twisted circle has such a diagram.** -/
theorem integratesTwistedCircle (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : IntegratesTwistedCircle Φ ε := fun wb => by
  obtain ⟨W, h, hW⟩ :=
    RibbonCat.exists_eq_ofWord (twistedCircle ε (boundarySigns wb))
  obtain ⟨k, D, hD, ht, hb⟩ := exists_slabWord_eq (t := wb) (b := wb) h
  obtain ⟨-, ρ, hρ, -, -⟩ := exists_twistedCircle_value hΦ hG _ W h hW.symm D hD
    (ht.trans hb.symm) (congrArg boundarySigns hb) rfl
  set T := D.renamed ρ.symm with hT
  have hc : T.closed = Sum.isRight := funext fun x => hρ x
  have hTD : T.slabWord = W := hD
  have htb : T.top = T.bottom := ht.trans hb.symm
  have hv : boundarySigns T.bottom = boundarySigns wb := congrArg boundarySigns hb
  refine ⟨_, T, ht, hb, hc, fun i =>
    exitPlace_twistedCircle hΦ hG _ W h hW.symm T hTD htb hv hc i, ⟨hTD ▸ h, ?_⟩,
    integratesTo_twistedCircle hΦ hG hε _ W h hW.symm T hTD htb hv hc⟩
  rw [hW]
  exact RibbonCat.ofWord_congr hTD _ _

end FiniteTypeFoundations

end
