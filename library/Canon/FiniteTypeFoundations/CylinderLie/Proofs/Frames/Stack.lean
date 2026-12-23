/-
One frame stacked on another is a plat.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.PlatParts
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackLists

/-!
# Stacked frames as plats

The word of two frames, one on the other beside the leaves of the second, is brought to the word
of a plat: curls, cups and caps go to the ends and the arcs which the frames share are taken away.

## Main results

* `FiniteTypeFoundations.CylinderLie.sameClasses_stack`: the two words have the same classes.
* `FiniteTypeFoundations.CylinderLie.isPlatClass_stack`: the class of stacked frames.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m n : ℕ} (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n)

/-- The curls of the leaves of a frame. -/
private abbrev leafTwists : List (Slab RibbonCat.sig) :=
  twistsWord m fun a => frameTwists col (Fin.natAdd g a)

/-- The curls of a frame are those of its leaves. -/
private theorem twistsWord_frame :
    twistsWord (g + m) (frameTwists col) =
      (leafTwists col).map (Slab.addLeft (pairSigns g)) := by
  rw [twistsWord_add, show (fun i : Fin g => frameTwists col (Fin.castAdd m i)) = fun _ => 0 from
    funext fun i => Fin.addCases_left i, twistsWord_zero]
  simp

/-- The curls of the leaves side by side. -/
private theorem leafTwists_beside :
    leafTwists (besideSites col col') =
      (leafTwists col).map (Slab.addRight (pairSigns n)) ++
        (leafTwists col').map (Slab.addLeft (pairSigns m)) := by
  simp only [leafTwists, twistsWord_add]
  have hU : ∀ a, besideSites col col' (Fin.castAdd n a) = (col a).move (Fin.castAdd n) := fun a =>
    Fin.addCases_left a
  have hV : ∀ b, besideSites col col' (Fin.natAdd m b) = (col' b).move (Fin.natAdd m) := fun b =>
    Fin.addCases_right b
  congr 3 <;> funext a <;> simp only [frameTwists, Fin.addCases_right]
  · rw [hU]; cases col a <;> rfl
  · rw [hV]; cases col' a <;> rfl

/-- The clasps of a list put together. -/
private theorem flatMap_claspAt (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun pq => claspAt pq.1 pq.2) = claspsWord ps := rfl

/-- The clasps of two leaves lie among the leaves. -/
private theorem lt_of_mem_pairs {g m : ℕ} {col : Fin m → LeafSite g m} {pq : ℕ × ℕ}
    (h : pq ∈ (List.finRange m).flatMap fun a => pairStrands a (col a)) :
    2 * g ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 < 2 * (g + m) := by
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
  cases hx : col a <;> simp only [hx, pairStrands, List.not_mem_nil] at ha
  rename_i b σ
  split_ifs at ha with hab
  · obtain rfl := List.mem_singleton.1 ha
    have := σ.toNat_le
    simp only [leafLeg, Fin.lt_def] at hab ⊢
    omega
  · simp at ha

/-- **The crossings between the shared arcs come to the clasps of stacked frames.** -/
private theorem sameClasses_middle :
    SameClasses (pairSigns (g + m) ++ pairSigns (n + g)) (pairSigns (g + m) ++ pairSigns (n + g))
      (((cupSlabs g).map (Slab.addRight (pairSigns (n + g)))).map
          (Slab.addLeft (pairSigns (g + m))) ++
        crossingSlabs (claspsWord (framePairs col))
          (pairSigns (g + m) ++ pairSigns g ++ pairSigns (n + g)) ++
        ((claspSlabs g).map (Slab.addRight (pairSigns (n + g)))).map
          (Slab.addLeft (pairSigns (g + m))) ++
        crossingSlabs (claspsWord ((framePairs col').map fun pq =>
            (pq.1 + 2 * (g + m), pq.2 + 2 * (g + m))))
          (pairSigns (g + m) ++ pairSigns g ++ pairSigns (n + g)) ++
        ((leftCapSlabs g).map (Slab.addRight (pairSigns (n + g)))).map
          (Slab.addLeft (pairSigns (g + m))))
      (crossingSlabs (claspsWord (stackPairs col col'))
        (pairSigns (g + m) ++ pairSigns (n + g))) := by
  set A := pairSigns (g + m) with hA
  set M := pairSigns (n + g) with hM
  set A' := A ++ pairSigns g with hA'
  have lA : A.length = 2 * (g + m) := by simp [A, length_pairSigns]
  have lM : M.length = 2 * (n + g) := by simp [M, length_pairSigns]
  have lA' : A'.length = 2 * (g + m) + 2 * g := by simp [A', lA, length_pairSigns]
  let s := stageAt col col'
  have hs : ∀ i < g, (s i).IsOn A M := fun i hi => isOn_stageAt hi
  have ih := sameClasses_stages (A := A) (M := M) (s := s) g hs
  set pU := (List.finRange m).flatMap fun a => pairStrands a (col a) with hpU
  set pV := (List.finRange n).flatMap fun b => pairStrands b (col' b) with hpV
  set hiV := pV.map fun pq => (pq.1 + 2 * (g + m), pq.2 + 2 * (g + m)) with hhiV
  set loV := pV.map fun pq => (pq.1 + 2 * m, pq.2 + 2 * m) with hloV
  set inV := pV.map fun pq => (pq.1 - 2 * g, pq.2 - 2 * g) with hinV
  set lo := stagesLower A.length g s
  set hi := stagesUpper A.length g s
  have hlow : framePairs col = pU ++ lo := by
    simp only [lo, lA, s]
    exact (stagesLower_stageAt (col := col) (col' := col')).symm
  have hupp : (framePairs col').map (fun pq => (pq.1 + 2 * (g + m), pq.2 + 2 * (g + m))) =
      hiV ++ hi := by
    simp only [hi, lA, s]
    exact (stagesUpper_stageAt (col := col) (col' := col')).symm
  have hst : stackPairs col col' = pU ++ loV ++ stagesStacked A.length g s := by
    simp only [lA, s]
    exact (stagesStacked_stageAt (col := col) (col' := col')).symm
  have bU : ∀ pq ∈ pU, pq.1 < pq.2 ∧ pq.2 < A.length := fun pq h => by
    have := lt_of_mem_pairs h; omega
  have bloV : ∀ pq ∈ loV, pq.1 < pq.2 ∧ pq.2 < A.length + M.length := fun pq h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := lt_of_mem_pairs hx
    simp
    omega
  have bUV : ∀ pq ∈ pU ++ loV, pq.1 < pq.2 ∧ pq.2 < A.length + M.length := fun pq h =>
    (List.mem_append.1 h).elim (fun h => by have := bU pq h; omega) (bloV pq)
  have binV : ∀ pq ∈ inV, pq.1 < pq.2 ∧ pq.2 < M.length := fun pq h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := lt_of_mem_pairs hx
    simp
    omega
  have bhiV : ∀ pq ∈ hiV, pq.1 < pq.2 ∧ pq.2 < (A' ++ M).length := fun pq h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := lt_of_mem_pairs hx
    simp
    omega
  have blo : ∀ pq ∈ lo, pq.1 < pq.2 ∧ pq.2 < A'.length := fun pq h => by
    have := lt_of_mem_stagesLower hs pq h; omega
  have bU' : ∀ pq ∈ pU, pq.1 < pq.2 ∧ pq.2 < (A' ++ M).length := fun pq h => by
    have := bU pq h; simp; omega
  let X : List (ℕ × ℕ) → List Bool → List (Slab RibbonCat.sig) :=
    fun ps N => crossingSlabs (claspsWord ps) N
  let cups := ((cupSlabs g).map (Slab.addRight M)).map (Slab.addLeft A)
  let cl := ((claspSlabs g).map (Slab.addRight M)).map (Slab.addLeft A)
  let caps := ((leftCapSlabs g).map (Slab.addRight M)).map (Slab.addLeft A)
  have pcups : IsPath (A ++ M) cups (A' ++ M) := by
    simpa [A', cups] using ((isPath_cupSlabs g).addRight (S := RibbonCat.sig) M).addLeft
      (S := RibbonCat.sig) A
  have pcl : IsPath (A' ++ M) cl (A' ++ M) := by
    simpa [A', cl] using ((isPath_claspSlabs g).addRight (S := RibbonCat.sig) M).addLeft
      (S := RibbonCat.sig) A
  have pcaps : IsPath (A' ++ M) caps (A ++ M) := by
    simpa [A', caps] using ((isPath_leftCapSlabs g).addRight (S := RibbonCat.sig) M).addLeft
      (S := RibbonCat.sig) A
  have phi : IsPath (A' ++ M) (X hi (A' ++ M)) (A' ++ M) := isPath_claspsWord fun pq h => by
    have := lt_of_mem_stagesUpper hs pq h; simp; omega
  have plo : IsPath (A' ++ M) (X lo (A' ++ M)) (A' ++ M) := isPath_claspsWord fun pq h => by
    have := blo pq h; simp; omega
  have pU' : IsPath (A' ++ M) (X pU (A' ++ M)) (A' ++ M) := isPath_claspsWord bU'
  -- the clasps of pairs of upper leaves go down past the arcs
  have e₁ : WordEq (A' ++ M) (A' ++ M) (X lo (A' ++ M) ++ cl ++ X hiV (A' ++ M))
      (X hiV (A' ++ M) ++ X lo (A' ++ M) ++ cl) := by
    have ev : X hiV (A' ++ M) = (X inV M).map (Slab.addLeft A') := by
      simp only [X]
      rw [← crossingSlabs_append_left A' _ _ (claspsWord_pure _ _ binV).2,
        shiftBy_claspsWord _ _ fun x hx => (binV x hx).1, hinV, hhiV, List.map_map]
      refine congrArg (fun ps => crossingSlabs (claspsWord ps) _) (List.map_congr_left
        fun pq hpq => ?_)
      have := lt_of_mem_pairs hpq
      simp
      omega
    have elo : X lo (A' ++ M) = (X lo A').map (Slab.addRight M) :=
      (crossingSlabs_append_right M _ _ (claspsWord_pure _ _ blo).2).1
    have ecl : cl = ((claspSlabs g).map (Slab.addLeft A)).map (Slab.addRight M) := by
      simp [cl, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
    have h := WordEq.exchange (X := A') (Y := A') ((isPath_claspsWord blo).append
      ((isPath_claspSlabs g).addLeft (S := RibbonCat.sig) A :
        IsPath A' ((claspSlabs g).map (Slab.addLeft A)) A')) (isPath_claspsWord binV)
    simp only [List.map_append] at h
    rw [ev, elo, ecl]
    simpa [X, List.append_assoc] using h
  -- the clasps of pairs of leaves go down past the cups
  have e₂ : WordEq (A ++ M) (A' ++ M) (cups ++ (X pU (A' ++ M) ++ X hiV (A' ++ M)))
      (X (pU ++ loV) (A ++ M) ++ cups) := by
    have h := wordEq_claspsWord_pass (isPath_cupSlabs g) A M (pU ++ loV) bUV
    have e : (pU ++ loV).map (raisePair A.length (2 * g)) = pU ++ hiV := by
      rw [List.map_append, hloV, hhiV, List.map_map]
      refine congrArg₂ _ (map_raisePair_of_lt bU) (List.map_congr_left fun pq hpq => ?_)
      have := lt_of_mem_pairs hpq
      simp [raisePair, lA, show ¬ pq.1 + 2 * m < 2 * (g + m) by omega,
        show ¬ pq.2 + 2 * m < 2 * (g + m) by omega]
      omega
    simp only [length_pairSigns, e, map_raisePair_zero, List.length_nil] at h
    simp only [X]
    rw [← crossingSlabs_claspsWord_append bU']
    simpa [cups, A'] using h.symm
  have f₁ := SameClasses.of_wordEq ((WordEq.append_left (pcups.append pU') e₁).append_right
    (phi.append pcaps))
  have f₂ := SameClasses.of_wordEq (e₂.append_right ((plo.append pcl).append (phi.append pcaps)))
  have f₃ := SameClasses.append_left
    (isPath_claspsWord (M := A ++ M) (ps := pU ++ loV) fun pq h => by simpa using bUV pq h) ih
  rw [hst, crossingSlabs_claspsWord_append (fun pq h => by simpa using bUV pq h), hlow,
    crossingSlabs_claspsWord_append bU', hupp, crossingSlabs_claspsWord_append bhiV]
  simp only [List.append_assoc, X, cups, cl, caps, A', lo, hi] at f₁ f₂ f₃ ⊢
  exact f₁.trans (f₂.trans f₃)

/-- **The word of stacked frames has the classes of the plat of their clasps.** -/
theorem sameClasses_stack :
    SameClasses (pairSigns (g + (m + n))) (pairSigns g)
      (platSlabs g (g + (m + n)) (frameTwists (besideSites col col'))
        ((stackPairs col col').flatMap fun pq => claspAt pq.1 pq.2))
      ((platSlabs g (g + m) (frameTwists col) (frameCrossings col) ++ claspSlabs g).map
          (Slab.addRight (pairSigns n)) ++
        platSlabs g (g + n) (frameTwists col') (frameCrossings col')) := by
  set A := pairSigns (g + m)
  set Mn := pairSigns n
  set G := pairSigns g
  set M := pairSigns (n + g) with hM
  have hMG : M = Mn ++ G := pairSigns_add n g
  have hN : pairSigns (g + (m + n)) = A ++ Mn := by rw [← pairSigns_add, Nat.add_assoc]
  have hmid := sameClasses_middle col col'
  have bR : ∀ pq ∈ framePairs col, pq.1 < pq.2 ∧ pq.2 < (A ++ G).length := fun pq h => by
    have := lt_of_mem_framePairs h
    simp [A, G, length_pairSigns]; omega
  have bR' : ∀ pq ∈ framePairs col', pq.1 < pq.2 ∧ pq.2 < (G ++ M).length := fun pq h => by
    have := lt_of_mem_framePairs h
    simp [M, G, length_pairSigns]; omega
  let twR := (leafTwists col).map (Slab.addLeft G)
  let twV := leafTwists col'
  let XR := crossingSlabs (claspsWord (framePairs col)) (A ++ G)
  let cupsR := (cupSlabs g).map (Slab.addLeft A)
  let capsR := (leftCapSlabs (g + m)).map (Slab.addRight G)
  let X' := crossingSlabs (claspsWord (framePairs col')) (G ++ M)
  let W₁ := cupsR ++ XR ++ capsR ++ claspSlabs g
  let capN := (leftCapSlabs n).map (Slab.addRight G)
  let capG := (leftCapSlabs g).map (Slab.addRight M)
  let V₃ := (claspSlabs g).map (Slab.addRight M) ++ X' ++ capG
  -- the two sides
  have eT : (platSlabs g (g + m) (frameTwists col) (frameCrossings col) ++ claspSlabs g).map
        (Slab.addRight Mn) ++ platSlabs g (g + n) (frameTwists col') (frameCrossings col') =
      twR.map (Slab.addRight Mn) ++ (W₁.map (Slab.addRight Mn) ++ twV.map (Slab.addLeft G)) ++
        (cupSlabs g).map (Slab.addLeft (G ++ Mn)) ++ X' ++ capG ++ capN := by
    rw [platSlabs_eq_parts, platSlabs_eq_parts, twistsWord_frame, twistsWord_frame,
      frameCrossings_eq, frameCrossings_eq, flatMap_claspAt, flatMap_claspAt, leftCapSlabs_add g n]
    simp [twR, twV, W₁, cupsR, XR, capsR, X', capG, capN, A, G, M, Mn, pairSigns_add,
      List.append_assoc, List.map_map, Function.comp_def, Slab.addRight]
  have eTgt : platSlabs g (g + (m + n)) (frameTwists (besideSites col col'))
        ((stackPairs col col').flatMap fun pq => claspAt pq.1 pq.2) =
      twR.map (Slab.addRight Mn) ++ twV.map (Slab.addLeft A) ++
        (cupSlabs g).map (Slab.addLeft (A ++ Mn)) ++
        crossingSlabs (claspsWord (stackPairs col col')) (A ++ M) ++
        (leftCapSlabs (g + m)).map (Slab.addRight M) ++ capN := by
    rw [platSlabs_eq_parts, twistsWord_frame, leafTwists_beside, flatMap_claspAt, ← Nat.add_assoc,
      leftCapSlabs_add (g + m) n]
    simp [twR, twV, capN, A, G, M, Mn, pairSigns_add, List.append_assoc, List.map_map,
      Function.comp_def, show ∀ L : List Bool, (Slab.addRight L : Slab RibbonCat.sig → _) =
        fun x => ⟨x.left, x.gen, x.right ++ L⟩ from fun _ => rfl,
      show ∀ L : List Bool, (Slab.addLeft L : Slab RibbonCat.sig → _) =
        fun x => ⟨L ++ x.left, x.gen, x.right⟩ from fun _ => rfl]
  -- their parts
  have ptwR : IsPath A twR A := by
    have h := (isPath_twistsWord fun a => frameTwists col (Fin.natAdd g a)).addLeft
      (S := RibbonCat.sig) G
    rwa [← pairSigns_add] at h
  have ptwR' : IsPath (A ++ Mn) (twR.map (Slab.addRight Mn)) (A ++ Mn) := ptwR.addRight Mn
  have ptwV : IsPath Mn twV Mn := isPath_twistsWord _
  have pW₁ : IsPath A W₁ G := by
    refine (((?_ : IsPath A cupsR (A ++ G)).append (isPath_claspsWord bR)).append
      (?_ : IsPath (A ++ G) capsR G)).append (isPath_claspSlabs g)
    · simpa using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) A
    · simpa using (isPath_leftCapSlabs (g + m)).addRight (S := RibbonCat.sig) G
  have pW₁' : IsPath (A ++ Mn) (W₁.map (Slab.addRight Mn)) (G ++ Mn) := pW₁.addRight Mn
  have pcapG : IsPath (G ++ M) capG M := by
    simpa using (isPath_leftCapSlabs g).addRight (S := RibbonCat.sig) M
  have pV₃ : IsPath (G ++ M) V₃ M :=
    (((isPath_claspSlabs g).addRight (S := RibbonCat.sig) M).append
      (isPath_claspsWord bR')).append pcapG
  have pcapN : IsPath M capN G := by
    rw [hMG]
    simpa using (isPath_leftCapSlabs n).addRight (S := RibbonCat.sig) G
  have pX' : IsPath (G ++ M) X' (G ++ M) := isPath_claspsWord bR'
  have pcupsT : IsPath (A ++ Mn) ((cupSlabs g).map (Slab.addLeft (A ++ Mn))) (A ++ M) := by
    rw [hMG]
    simpa using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) (A ++ Mn)
  have pcupsG : IsPath (G ++ Mn) ((cupSlabs g).map (Slab.addLeft (G ++ Mn))) (G ++ M) := by
    rw [hMG]
    simpa using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) (G ++ Mn)
  have ptwA : IsPath (A ++ Mn) (twV.map (Slab.addLeft A)) (A ++ Mn) := ptwV.addLeft A
  -- the curls come first, then the upper cups
  have e₁ : WordEq (A ++ Mn) (G ++ Mn) (W₁.map (Slab.addRight Mn) ++ twV.map (Slab.addLeft G))
      (twV.map (Slab.addLeft A) ++ W₁.map (Slab.addRight Mn)) := WordEq.exchange pW₁ ptwV
  have e₂ : WordEq (A ++ Mn) (G ++ M)
      (W₁.map (Slab.addRight Mn) ++ (cupSlabs g).map (Slab.addLeft (G ++ Mn)))
      ((cupSlabs g).map (Slab.addLeft (A ++ Mn)) ++ W₁.map (Slab.addRight M)) := by
    have h := WordEq.exchange pW₁' (isPath_cupSlabs g)
    have e₀ : (W₁.map (Slab.addRight Mn)).map (Slab.addRight ([] : List Bool)) =
        W₁.map (Slab.addRight Mn) := List.map_id'' (fun x => by simp [Slab.addRight]) _
    have e' : (W₁.map (Slab.addRight Mn)).map (Slab.addRight G) = W₁.map (Slab.addRight M) := by
      rw [List.map_map, hMG]
      exact List.map_congr_left fun x _ => by simp [Slab.addRight]
    rw [e₀, show pairSigns g = G from rfl, e', List.append_nil, List.append_assoc G Mn G,
      ← hMG] at h
    exact h
  -- the lower caps go up past the shared arcs
  have e₃ : WordEq (A ++ (G ++ M)) M
      ((leftCapSlabs (g + m)).map (Slab.addRight (G ++ M)) ++ V₃)
      (V₃.map (Slab.addLeft A) ++ (leftCapSlabs (g + m)).map (Slab.addRight M)) := by
    have e : V₃.map (Slab.addLeft ([] : List Bool)) = V₃ := List.map_id'' (fun _ => rfl) V₃
    have h := WordEq.exchange (isPath_leftCapSlabs (g + m)) pV₃
    rw [e] at h
    exact h
  have hup : (crossingSlabs (claspsWord (framePairs col')) (G ++ M)).map (Slab.addLeft A) =
      crossingSlabs (claspsWord ((framePairs col').map fun pq =>
        (pq.1 + 2 * (g + m), pq.2 + 2 * (g + m)))) (A ++ G ++ M) := by
    rw [← crossingSlabs_append_left A _ _ (claspsWord_pure _ _ bR').2,
      shiftBy_claspsWord _ _ fun x hx => (bR' x hx).1, List.append_assoc]
    simp [A, length_pairSigns]
  have hlo : (crossingSlabs (claspsWord (framePairs col)) (A ++ G)).map (Slab.addRight M) =
      crossingSlabs (claspsWord (framePairs col)) (A ++ G ++ M) :=
    (crossingSlabs_append_right M _ _ (claspsWord_pure _ _ bR).2).1.symm
  have hlow : IsPath (A ++ M)
      (cupsR.map (Slab.addRight M) ++ XR.map (Slab.addRight M)) (A ++ (G ++ M)) := by
    have h₁ : IsPath A (cupsR ++ XR) (A ++ G) := by
      refine (?_ : IsPath A cupsR (A ++ G)).append (isPath_claspsWord bR)
      simpa using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) A
    simpa using h₁.addRight (S := RibbonCat.sig) M
  have f₁ := SameClasses.of_wordEq ((WordEq.append_left ptwR' e₁).append_right
    (pcupsG.append (pX'.append (pcapG.append pcapN))))
  have f₂ := SameClasses.of_wordEq ((WordEq.append_left (ptwR'.append ptwA) e₂).append_right
    (pX'.append (pcapG.append pcapN)))
  have f₃ := SameClasses.of_wordEq ((WordEq.append_left
    (((ptwR'.append ptwA).append pcupsT).append hlow) e₃).append_right pcapN)
  have f₄ := (SameClasses.append_left ((ptwR'.append ptwA).append pcupsT) hmid).append_right
    (((?_ : IsPath (A ++ M) ((leftCapSlabs (g + m)).map (Slab.addRight M)) M)).append pcapN)
  swap
  · simpa using (isPath_leftCapSlabs (g + m)).addRight (S := RibbonCat.sig) M
  rw [eT, eTgt, hN]
  refine SameClasses.symm ?_
  rw [← hup, ← hlo] at f₄
  simp only [W₁, V₃, cupsR, XR, capsR, X', capG, List.map_append, List.map_map, List.append_assoc]
    at f₁ f₂ f₃ f₄ ⊢
  simp only [Function.comp_def, Slab.addRight, Slab.addLeft, List.append_assoc]
    at f₁ f₂ f₃ f₄ ⊢
  exact f₁.trans (f₂.trans (f₃.trans f₄))

variable {col col'}

/-- **The class of stacked frames is the plat of their clasps.** -/
theorem isPlatClass_stack {R : LagrangianClass g (g + m)} {R' : LagrangianClass g (g + n)}
    (hR : IsFrame col R) (hR' : IsFrame col' R') :
    IsPlatClass (frameTwists (besideSites col col'))
      ((stackPairs col col').flatMap fun pq => claspAt pq.1 pq.2)
      (cast (congrArg (LagrangianClass g) (Nat.add_assoc g m n))
        (LagrangianClass.comp R' (LagrangianClass.tensor R (idClass n)))).1 := by
  obtain ⟨y, hy⟩ := exists_isPlatClass_stack col col'
  rw [stack_eq_of_presentsWord hR.2 hR'.2 ((sameClasses_stack col col').presentsWord hy)]
  exact hy

end FiniteTypeFoundations.CylinderLie

end
