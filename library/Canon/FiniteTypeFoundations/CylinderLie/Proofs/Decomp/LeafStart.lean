/-
The plat of a tangle without circles, with its leaves named.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafChains
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PlatReading

/-!
# The leaves before they are split

A tangle without circles which presents a class has a word whose morphism is that of a plat with
the cups between the ends of the product and the leaves.  The names of the arcs on this plat keep
the leaves apart, and no cup or cap is off all arcs.

## Main results

* `FiniteTypeFoundations.exists_leafState`.
-/

open CategoryTheory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath Gen)

noncomputable section

namespace FiniteTypeFoundations

/-- The pairs of a range of consecutive numbers. -/
def rangePairs (o n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun i => (2 * (o + i), 2 * (o + i) + 1)

/-- The numbers in consecutive pairs are consecutive. -/
theorem pairsList_rangePairs (o : ℕ) : ∀ n,
    pairsList (rangePairs o n) = List.range' (2 * o) (2 * n)
  | 0 => rfl
  | n + 1 => by
    rw [rangePairs, List.range_succ, List.map_append, ← rangePairs, pairsList_append,
      pairsList_rangePairs o n, show 2 * (n + 1) = 2 * n + 2 by omega, ← List.range'_append_1]
    simp [List.range'_succ]
    omega

/-- A list of even length is a list of pairs. -/
theorem exists_pairsList {α : Type*} : ∀ (n : ℕ) (L : List α), L.length = 2 * n →
    ∃ l, l.length = n ∧ pairsList l = L
  | 0, L, h => ⟨[], rfl, by simp [List.eq_nil_of_length_eq_zero h]⟩
  | n + 1, L, h => by
    rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
    · simp at h
    · simp at h; omega
    obtain ⟨l, hl, e⟩ := exists_pairsList n L (by simp at h; omega)
    exact ⟨(a, b) :: l, by simp [hl], by simp [e]⟩

/-- Pairs with doubled values. -/
theorem map_eq_of_pairsList {α β : Type*} (f : α → β) : ∀ (l : List (α × α)) (L : List β),
    l.length = L.length → (pairsList l).map f = L.flatMap (fun a => [a, a]) →
      l.map (fun p => f p.1) = L ∧ ∀ p ∈ l, f p.1 = f p.2
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], a :: L, h, _ => by simp at h
  | p :: l, [], h, _ => by simp at h
  | p :: l, a :: L, h, e => by
    simp only [pairsList_cons, List.map_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, List.cons.injEq] at e
    obtain ⟨h₁, h₂⟩ := map_eq_of_pairsList f l L (by simpa using h) e.2.2
    refine ⟨by simp [e.1, h₁], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [e.1.trans e.2.1.symm, h₂ q hq]

/-- Pairs with the signs `+ -`. -/
theorem signs_of_pairsList {α : Type*} (σ : α → Bool) : ∀ l : List (α × α),
    (pairsList l).map σ = pairSigns l.length → ∀ p ∈ l, σ p.1 = true ∧ σ p.2 = false
  | [], _ => by simp
  | p :: l, h => by
    simp [pairSigns, List.replicate_succ] at h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [⟨h.1, h.2.1⟩, signs_of_pairsList σ l h.2.2 q hq]

/-- The doubled values of paired lists. -/
theorem map_pairsList_of_eq {α β : Type*} (f : α → β) : ∀ l : List (α × α),
    (∀ p ∈ l, f p.1 = f p.2) →
      (pairsList l).map f = (l.map fun p => f p.1).flatMap fun a => [a, a]
  | [], _ => rfl
  | p :: l, h => by
    simp [map_pairsList_of_eq f l fun q hq => h q (List.mem_cons_of_mem _ hq),
      h p List.mem_cons_self]

/-- **The plat of a tangle without circles, with its leaves named.** -/
theorem exists_leafState {g m : ℕ} {S : FramedTangleB (g + (g + m)) 0}
    {x : CobordismClass g (g + m)} (hx : IsPresentedClass S x) :
    ∃ WR, PresentsWord (pairSigns (g + m)) (pairSigns g) WR x ∧
      ∃ (σ : ℕ → Bool) (f : ℕ → Option (ArcIndex g (g + m) ⊕ Fin 0)) (Z U : List ℕ)
        (cs ls ks : List (ℕ × ℕ)), LeafState g m WR σ f Z U cs ls [] ks := by
  obtain ⟨W, hW, hread⟩ := exists_platWord_readings hx
  refine ⟨W, hW, ?_⟩
  obtain ⟨q, r, w, hw, hp, hs⟩ := exists_platWord hW.isPath
  obtain ⟨⟨new, acc, hnew⟩, honly⟩ := hread _ hs
  generalize hbots : (((List.finRange (g + m)).flatMap fun i => [Sum.inr i, Sum.inr i]).map
    (Sum.inl : ArcIndex g (g + m) → ArcIndex g (g + m) ⊕ Fin 0)) = bots at hnew honly
  generalize htops : (((List.finRange g).flatMap fun i => [Sum.inl i, Sum.inl i]).map
    (Sum.inl : ArcIndex g (g + m) → ArcIndex g (g + m) ⊕ Fin 0)) = tops at hnew honly
  have hb : bots.length = (pairSigns (g + m)).length := by
    simp [← hbots, length_pairSigns, List.flatMap_def, List.length_flatten, List.map_map,
      Function.comp_def, mul_comm]
  obtain ⟨hq, kl, hkl, hperm⟩ := (readWord_plat_iff hw hp hb).1 ⟨acc, hnew⟩
  -- the tags
  let σ : ℕ → Bool := fun t => (pairSigns (g + m) ++ pairSigns q).getD t true
  let lab := bots ++ new.flatMap fun a => [a, a]
  let f : ℕ → Option (ArcIndex g (g + m) ⊕ Fin 0) := fun t => lab[t]?
  have hlab : lab.length = 2 * (g + m + q) := by
    simp [lab, hb, hq, length_pairSigns, List.flatMap_def, List.length_flatten, List.map_map,
      Function.comp_def]
    omega
  let Z := List.range (2 * g)
  let cs := rangePairs (g + m) q
  let ls := rangePairs g m
  have hrange : List.range (2 * (g + m + q)) = Z ++ pairsList ls ++ pairsList cs := by
    rw [pairsList_rangePairs, pairsList_rangePairs, show Z = List.range' 0 (2 * g) from
      List.range_eq_range' .., List.range_eq_range',
      show 2 * (g + m + q) = 2 * g + (2 * m + 2 * q) by omega, ← List.range'_append_1,
      ← List.range'_append_1, Nat.zero_add, show 2 * g + 2 * m = 2 * (g + m) by omega,
      List.append_assoc]
  have hσ : (List.range (2 * (g + m + q))).map σ = pairSigns (g + m) ++ pairSigns q :=
    List.ext_getElem (by simp [length_pairSigns]; omega) fun n h₁ h₂ => by
      simp [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have hf : (List.range (2 * (g + m + q))).map f = lab.map some :=
    List.ext_getElem (by simp [hlab]) fun n h₁ h₂ => by
      simp at h₁ h₂
      simp [f, List.getElem?_eq_getElem h₂]
  obtain ⟨N', hN'⟩ : ∃ N, N = permuteBy w (List.range (2 * (g + m + q))) := ⟨_, rfl⟩
  have hlenr : q + (g + m) = r + g := by
    have := congrArg List.length hp
    simp [length_permuteBy, length_pairSigns] at this
    omega
  have hlenN : N'.length = 2 * g + 2 * r := by
    rw [hN', length_permuteBy, List.length_range]; omega
  obtain ⟨ks, hks, hksN⟩ := exists_pairsList r (N'.drop (2 * g)) (by simp [hlenN])
  let U := N'.take (2 * g)
  have hN : N' = U ++ pairsList ks := by rw [hksN, List.take_append_drop]
  have hU : U.length = 2 * g := by simp [U, hlenN]
  have hσN : N'.map σ = pairSigns g ++ pairSigns r := by rw [hN', map_permuteBy, hσ, hp]
  have hfN : N'.map f = tops.map some ++ (kl.map some).flatMap fun a => [a, a] := by
    rw [hN', map_permuteBy, hf, ← map_permuteBy, hperm, List.map_append, List.map_flatMap,
      List.flatMap_map]
    rfl
  have htl : tops.length = 2 * g := by
    simp [← htops, List.flatMap_def, List.length_flatten, List.map_map, Function.comp_def,
      mul_comm]
  rw [hN, List.map_append] at hσN hfN
  obtain ⟨hσU, hσks⟩ := List.append_inj hσN (by simp [hU, length_pairSigns])
  obtain ⟨hfU, hfks⟩ := List.append_inj hfN (by simp [hU, htl])
  obtain ⟨bZ, bL, hbsplit, hbZ, hbL⟩ : ∃ bZ bL : List (ArcIndex g (g + m) ⊕ Fin 0),
      bots = bZ.flatMap (fun a => [a, a]) ++ bL.flatMap (fun a => [a, a]) ∧
      bZ = List.ofFn (fun i : Fin g => Sum.inl (Sum.inr (i.castAdd m))) ∧
      bL = List.ofFn (fun i : Fin m => Sum.inl (Sum.inr (i.natAdd g))) := by
    refine ⟨_, _, ?_, rfl, rfl⟩
    rw [← hbots, ← List.flatMap_append, ← List.ofFn_fin_append, List.ofFn_eq_map,
      List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
    induction i using Fin.addCases <;> simp
  have hdup : ∀ {α : Type} (L : List α), (L.flatMap fun a => [a, a]).length = 2 * L.length :=
    fun L => by
      simp [List.flatMap_def, List.length_flatten, List.map_map, Function.comp_def, mul_comm]
  have hsplit : Z.map f = (bZ.map some).flatMap (fun a => [a, a]) ∧
      (pairsList ls).map f = (bL.map some).flatMap (fun a => [a, a]) ∧
      (pairsList cs).map f = (new.map some).flatMap fun a => [a, a] := by
    have h := hf
    rw [hrange, List.map_append, List.map_append] at h
    simp only [lab, hbsplit, List.map_append] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by
      simp [Z, hdup, hbZ, hbL, length_pairsList, ls, rangePairs]
      try omega)
    obtain ⟨h₃, h₄⟩ := List.append_inj h₁ (by simp [Z, hdup, hbZ])
    simp only [List.flatMap_map, List.map_flatMap, List.map_cons, List.map_nil] at h₂ h₃ h₄ ⊢
    exact ⟨h₃, h₄, h₂⟩
  obtain ⟨hfZ, hfls, hfcs⟩ := hsplit
  have hlenl : ls.length = m ∧ cs.length = q := ⟨by simp [ls, rangePairs], by simp [cs, rangePairs]⟩
  obtain ⟨hls₁, hls₂⟩ := map_eq_of_pairsList f ls (bL.map some) (by simp [hlenl.1, hbL]) hfls
  obtain ⟨-, hcs₂⟩ := map_eq_of_pairsList f cs (new.map some) (by simp [hlenl.2, hq]) hfcs
  obtain ⟨-, hks₂⟩ := map_eq_of_pairsList f ks (kl.map some) (by simp [hks, hkl]) hfks
  obtain ⟨z, hz, hzT, hzS⟩ := exists_cupsPass m q
  have hshift : ∀ c ∈ shiftBy (pairSigns g).length z, c.1 + 1 < 2 * (g + m + q) := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have := hz d hd
    simp only [length_pairSigns] at this ⊢
    omega
  have hlift : permuteBy (shiftBy (pairSigns g).length z) (Z ++ pairsList cs ++ pairsList ls) =
      List.range (2 * (g + m + q)) := by
    rw [List.append_assoc, show (pairSigns g).length = Z.length by simp [Z, length_pairSigns],
      permuteBy_shiftBy, hzT _ _ (by rw [length_pairsList, hlenl.2])
        (by rw [length_pairsList, hlenl.1]), hrange, List.append_assoc]
  have hsgn : permuteBy (shiftBy (pairSigns g).length z)
      (pairSigns g ++ pairSigns q ++ pairSigns m) = pairSigns (g + m) ++ pairSigns q := by
    rw [List.append_assoc, permuteBy_shiftBy,
      hzT _ _ (length_pairSigns q) (length_pairSigns m), pairSigns_add, List.append_assoc]
  refine ⟨σ, f, Z, U, cs, ls, ks, ⟨?_, by simp [Z], hU, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.append_nil]
    have h := List.nodup_range (n := 2 * (g + m + q))
    rw [← hlift] at h
    exact ((permuteBy_perm _ _).nodup_iff).1 h
  · have h := hσ
    rw [hrange, List.map_append, List.map_append, pairSigns_add, List.append_assoc,
      List.append_assoc] at h
    obtain ⟨-, h'⟩ := List.append_inj h (by simp [Z, length_pairSigns])
    obtain ⟨h₁, h₂⟩ := List.append_inj h' (by simp [length_pairsList, length_pairSigns, hlenl.1])
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact signs_of_pairsList σ cs (by rw [h₂, hlenl.2]) p hp
      · exact signs_of_pairsList σ ls (by rw [h₁, hlenl.1]) p hp
    · exact signs_of_pairsList σ ks (by rw [hσks, hks]) p hp
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      exacts [hcs₂ p hp, hls₂ p hp]
    · exact hks₂ p hp
  · rw [hls₁]
    refine List.Nodup.map (Option.some_injective _) ?_
    rw [hbL, List.nodup_ofFn]
    intro a b h
    simpa using h
  · intro t ht p hp e
    have hp' : f p.1 ∈ bL.map some := hls₁ ▸ List.mem_map_of_mem hp
    have ht' : f t ∈ (bZ.map some).flatMap (fun a => [a, a]) ∨ f t ∈ tops.map some := by
      rcases List.mem_append.1 ht with ht | ht
      · exact Or.inl (hfZ ▸ List.mem_map_of_mem ht)
      · exact Or.inr (hfU ▸ List.mem_map_of_mem ht)
    rw [e] at ht'
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 hp'
    rw [hbL, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    rw [← hae] at ht'
    rcases ht' with ht' | ht'
    · simp [hbZ, List.mem_ofFn] at ht'
      obtain ⟨j, hj⟩ := ht'
      simp [Fin.ext_iff] at hj
      omega
    · simp [← htops] at ht'
  · -- every tag is on an arc
    classical
    intro h hh hiff
    let ℓ : ℕ → Option (ArcIndex g (g + m) ⊕ Fin 0) := fun t => if h t then f t else none
    have hℓ : ∀ L : List ℕ, (∀ t ∈ L, h t) → L.map ℓ = L.map f := fun L hL =>
      List.map_congr_left fun t ht => if_pos (hL t ht)
    have hℓp : ∀ p ∈ cs ++ ks, ℓ p.1 = ℓ p.2 := fun p hpc => by
      have h₁ := hiff p hpc
      have h₂ : f p.1 = f p.2 := by
        rcases List.mem_append.1 hpc with hpc | hpc
        exacts [hcs₂ p hpc, hks₂ p hpc]
      by_cases hq' : h p.1
      · simp [ℓ, if_pos hq', if_pos (h₁.1 hq'), h₂]
      · simp [ℓ, if_neg hq', if_neg (fun h' => hq' (h₁.2 h'))]
    have hbot : (Z ++ pairsList ls).map ℓ = bots.map some := by
      rw [hℓ _ fun t ht => hh t (by
        simp only [pairsList_append, List.mem_append] at ht ⊢
        tauto), List.map_append, hfZ, hfls, hbsplit]
      simp [List.flatMap_map, List.map_flatMap]
    have hcl := map_pairsList_of_eq ℓ cs fun p hp => hℓp p (List.mem_append_left _ hp)
    have hkl' := map_pairsList_of_eq ℓ ks fun p hp => hℓp p (List.mem_append_right _ hp)
    have hnone : none ∉ cs.map fun p => ℓ p.1 := by
      obtain ⟨acc', hacc⟩ := (readWord_plat_iff hw hp (bot := bots.map some)
        (top := tops.map some) (new := cs.map fun p => ℓ p.1) (by simpa using hb)).2
        ⟨by simp [hlenl.2], ks.map fun p => ℓ p.1, by simp [hks], by
          rw [← hbot, ← hcl, ← List.map_append, ← hrange, ← map_permuteBy, ← hN', hN,
            List.map_append, hkl', hℓ U fun t ht => hh t (by simp [ht]), hfU]⟩
      exact honly _ _ hacc
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hh t (by simp [ht])
    obtain ⟨p, hp', hp''⟩ := mem_pairsList.1 ht
    by_contra hne
    have h1 : ¬h p.1 := by
      rcases hp'' with rfl | rfl
      exacts [hne, fun h' => hne ((hiff p (List.mem_append_left _ hp')).1 h')]
    exact hnone (List.mem_map.2 ⟨p, hp', if_neg h1⟩)
  · refine ⟨[], [], shiftBy (pairSigns g).length z ++ w, rfl, fun c hc => ?_, ?_, ?_,
      ⟨m, 𝟙 _, by simp [hlenl.1], LinkedRings.IsSplitting.refl m, rfl,
        (RibbonCat.ofWord_nil _).trans (by simp)⟩, ?_⟩
    · simp only [List.length_nil, Nat.add_zero, hlenl]
      rcases List.mem_append.1 hc with hc | hc
      · have := hshift c hc; omega
      · have := hw c hc
        simp [length_pairSigns] at this
        omega
    · rw [List.append_nil, permuteBy_append, hlift, ← hN', hN, List.append_nil]
    · simp only [List.length_nil, Nat.add_zero, hlenl, hks]
      rw [permuteBy_append, hsgn, hp]
    · have hP : IsPath (pairSigns (g + m) ++ pairSigns q)
          (crossingSlabs w (pairSigns (g + m) ++ pairSigns q) ++
            (capSlabs r).map (Slab.addLeft (pairSigns g))) (pairSigns g) := by
        refine IsPath.append (hp ▸ isPath_crossingSlabs w hw) ?_
        simpa using (isPath_capSlabs r).addLeft (pairSigns g)
      have hcups := hzS.addLeft (pairSigns g)
      rw [← pairSigns_add g m, List.map_append, List.map_map, List.map_map,
        Slab.addLeft_comp_addLeft, ← pairSigns_add g m,
        ← crossingSlabs_append_left _ _ _ hz] at hcups
      have eqm : pairSigns g ++ pairSigns (q + m) = pairSigns (g + m) ++ pairSigns q := by
        simp only [← pairSigns_add]
        congr 1
        omega
      rw [eqm] at hcups
      have hall := hs.trans (by simpa [List.append_assoc] using hcups.append (SameHom.refl hP))
      have er : q + m = r := by omega
      rw [show pairSigns g ++ pairSigns q ++ pairSigns m = pairSigns (g + m) ++ pairSigns q by
        rw [List.append_assoc, ← pairSigns_add q m, eqm]] at hsgn
      simp only [leafWord, tailTwists, List.map_nil, List.nil_append, List.length_nil, Nat.add_zero,
        hlenl, er]
      rw [show pairSigns g ++ pairSigns q ++ pairSigns m = pairSigns (g + m) ++ pairSigns q by
        rw [List.append_assoc, ← pairSigns_add q m, eqm], crossingSlabs_append, hsgn]
      simpa [List.append_assoc] using hall

end FiniteTypeFoundations

end
