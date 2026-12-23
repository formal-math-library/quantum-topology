/-
Words of crossings on cups side by side, with their linear forms.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaPlat

/-!
# Words on plats and their forms

A word of crossings on named cups side by side has a form: for a symmetric function of two names,
the sum over the crossings of sign, directions and function, plus the curls.  Words on one list
of names with one permutation and one form are equal modulo delta moves.

## Main definitions

* `FiniteTypeFoundations.platEnds`, `FiniteTypeFoundations.platForm`.

## Main results

* `FiniteTypeFoundations.DeltaTangle.act_eq_of_platForm`: the form decides.
* `FiniteTypeFoundations.DeltaTangle.exists_reorder`: the cups may be put in any order.
-/

open TangleB Autonomous.WordCat
open Canon (BraidGroup BraidWord IsBand)
open Canon.BraidGroup (toPerm ofWord pureBraidGroup weightSum)

noncomputable section

namespace FiniteTypeFoundations

variable {κ ι α : Type*}

open DeltaTangle (dirWeight)

/-- The labelled ends of named cups side by side. -/
def platEnds (cs : List (κ × ℤ)) : List (κ × Bool) :=
  cs.flatMap fun c => [(c.1, true), (c.1, false)]

/-- The curls of named cups, weighted. -/
def twistSum (H : κ → κ → ℤ) (cs : List (κ × ℤ)) : ℤ :=
  (cs.map fun c => c.2 * H c.1 c.1).sum

/-- The form of a word of crossings on named cups. -/
def platForm (H : κ → κ → ℤ) (w : List (ℕ × Bool)) (cs : List (κ × ℤ)) : ℤ :=
  signSum (dirWeight H) w (platEnds cs) + twistSum H cs

theorem length_platEnds (cs : List (κ × ℤ)) : (platEnds cs).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [platEnds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem platEnds_append (cs cs' : List (κ × ℤ)) :
    platEnds (cs ++ cs') = platEnds cs ++ platEnds cs' := List.flatMap_append

theorem nodup_platEnds {cs : List (κ × ℤ)} (h : (cs.map Prod.fst).Nodup) :
    (platEnds cs).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have hm : ∀ e, (c.1, e) ∉ platEnds cs := fun e he => by
      obtain ⟨d, hd, hde⟩ := List.mem_flatMap.1 he
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hde
      exact h.1 (List.mem_map.2 ⟨d, hd, by rcases hde with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e.symm⟩)
    show ((c.1, true) :: (c.1, false) :: platEnds cs).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨by simp [hm], hm false, ih h.2⟩

theorem map_platEnds (g : κ → ι) (cs : List (κ × ℤ)) :
    (platEnds cs).map (Prod.map g id) = platEnds (cs.map (Prod.map g id)) := by
  simp [platEnds, List.map_flatMap, List.flatMap_map]

theorem platForm_map (g : κ → ι) (H : ι → ι → ℤ) (w : List (ℕ × Bool)) (cs : List (κ × ℤ)) :
    platForm H w (cs.map (Prod.map g id)) = platForm (fun x y => H (g x) (g y)) w cs := by
  rw [platForm, platForm, ← map_platEnds, signSum_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · rfl
  · simp [twistSum, List.map_map, Function.comp_def]

/-- The word that carries a pair at the bottom left past `k` strands to their right. -/
def slideRight : ℕ → List (ℕ × Bool)
  | 0 => []
  | k + 1 => (1, true) :: (0, true) :: shiftBy 1 (slideRight k)

theorem slideRight_spec (G : α → α → ℤ) (a b : α) :
    ∀ (l r : List α), permuteBy (slideRight l.length) (a :: b :: (l ++ r)) = l ++ a :: b :: r ∧
      signSum G (slideRight l.length) (a :: b :: (l ++ r)) =
        (l.map fun c => G b c + G a c).sum
  | [], r => ⟨rfl, rfl⟩
  | c :: l, r => by
    obtain ⟨h1, h2⟩ := slideRight_spec G a b l r
    constructor
    · show permuteBy (shiftBy [c].length (slideRight l.length)) ([c] ++ a :: b :: (l ++ r)) = _
      rw [permuteBy_shiftBy, h1]
      rfl
    · show signAt G 1 true (a :: b :: c :: (l ++ r)) +
        (signAt G 0 true (a :: c :: b :: (l ++ r)) +
          signSum G (shiftBy [c].length (slideRight l.length)) ([c] ++ a :: b :: (l ++ r))) = _
      rw [signSum_shiftBy, h2]
      simp [signAt]
      ring

/-- A pair of one name with opposite directions slides for nothing. -/
theorem sum_dirWeight_pair (H : κ → κ → ℤ) (x : κ) (e : Bool) (l : List (κ × Bool)) :
    (l.map fun c => dirWeight H (x, !e) c + dirWeight H (x, e) c).sum = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases e <;> cases hc : c.2 <;> simp [dirWeight, hc]

namespace DeltaTangle

/-- The plat of named cups. -/
def platTangle (cs : List (κ × ℤ)) : DeltaTangle := plat (cs.map Prod.snd)

theorem top_platTangle (cs : List (κ × ℤ)) :
    (platTangle cs).top = (platEnds cs).map Prod.snd := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [platTangle, List.map_cons, top_plat, List.flatMap_cons, ← top_plat,
      show plat (cs.map Prod.snd) = platTangle cs from rfl, ih]
    rfl

theorem top_act_platTangle (w : List (ℕ × Bool)) (cs : List (κ × ℤ)) :
    (act w (platTangle cs)).top = (permuteBy w (platEnds cs)).map Prod.snd := by
  rw [top_act, top_platTangle, map_permuteBy]

/-- The name and leg at each position. -/
def endLabel (cs : List (κ × ℤ)) (p : Fin (2 * cs.length)) : κ × Bool :=
  ((cs.get (platLabel p).1).1, (platLabel p).2)

theorem platEnds_eq_ofFn (cs : List (κ × ℤ)) : platEnds cs = List.ofFn (endLabel cs) := by
  refine List.ext_getElem (by rw [length_platEnds, List.length_ofFn]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  induction cs generalizing i with
  | nil => simp [platEnds] at h₁
  | cons c cs ih =>
    match i, h₁, h₂ with
    | 0, h₁, h₂ => simp [platEnds, endLabel, platLabel]
    | 1, h₁, h₂ => simp [platEnds, endLabel, platLabel]
    | i + 2, h₁, h₂ =>
      have hi : i < (platEnds cs).length := by
        simp only [platEnds, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at h₁ ⊢
        omega
      have := ih i hi (by rw [List.length_ofFn, ← length_platEnds]; exact hi)
      have e : ∀ (h' : i + 2 < (platEnds (c :: cs)).length),
          (platEnds (c :: cs))[i + 2] = (platEnds cs)[i] := fun _ => by simp [platEnds]
      rw [e, this]
      simp only [endLabel, platLabel, List.get_eq_getElem]
      have e1 : (i + 2) / 2 = i / 2 + 1 := by omega
      have e2 : (i + 2) % 2 = i % 2 := by omega
      simp [e1, e2]

theorem endLabel_injective {cs : List (κ × ℤ)} (h : (cs.map Prod.fst).Nodup) :
    Function.Injective (endLabel cs) :=
  List.nodup_ofFn.1 (platEnds_eq_ofFn cs ▸ nodup_platEnds h)

theorem crossingLabelSum_map {n : ℕ} (G : ι → ι → ℤ) (g : α → ι) : ∀ (v : BraidWord n)
    (f : Fin n → α),
    BraidWord.crossingLabelSum G v (g ∘ f) =
      BraidWord.crossingLabelSum (fun a b => G (g a) (g b)) v f
  | [], f => rfl
  | c :: v, f => by
    simp only [BraidWord.crossingLabelSum, BraidWord.labelBelow, Function.comp_assoc,
      crossingLabelSum_map G g v]
    rfl

/-- A braid with the permutation of a word differs from it by a pure braid. -/
theorem exists_pure_of_permuteBy_eq {n : ℕ} {f : Fin n → α} (hf : Function.Injective f)
    {w w' : List (ℕ × Bool)}
    (hp : permuteBy w (List.ofFn f) = permuteBy w' (List.ofFn f)) :
    ∃ β : BraidGroup n, ∃ q : pureBraidGroup n,
      (∀ x : Level n, act w x.1 = (braidAction n β x).1 ∧
        act w' x.1 = (braidAction n (β * q) x).1) ∧
      ∀ G : α → α → ℤ, (∀ a b, G a b = G b a) →
        signSum G w' (List.ofFn f) = signSum G w (List.ofFn f) + weightSum G (q : BraidGroup n) f := by
  have hl : (List.ofFn f).length = n := List.length_ofFn
  rw [← permuteBy_braidWordOf w hl, ← permuteBy_braidWordOf w' hl, permuteBy_positions,
    permuteBy_positions, List.ofFn_inj] at hp
  have e : toPerm (ofWord (braidWordOf n w)) = toPerm (ofWord (braidWordOf n w')) := by
    refine Equiv.symm_bijective.injective (Equiv.ext fun j => hf ?_)
    exact congrFun hp j
  let q : pureBraidGroup n := ⟨(ofWord (braidWordOf n w))⁻¹ * ofWord (braidWordOf n w'), by
    simp [pureBraidGroup, MonoidHom.mem_ker, e]⟩
  refine ⟨ofWord (braidWordOf n w), q, fun x => ⟨?_, ?_⟩, fun G hG => ?_⟩
  · rw [← act_braidWordOf w x.1 x.2, act_positions]
  · rw [← act_braidWordOf w' x.1 x.2, act_positions]
    simp [q]
  · rw [← signSum_braidWordOf w' hl, ← signSum_braidWordOf w hl, signSum_positions hG,
      signSum_positions hG, ← Canon.BraidGroup.weightSum_ofWord hG,
      ← Canon.BraidGroup.weightSum_ofWord hG, ← e,
      show ofWord (braidWordOf n w') = ofWord (braidWordOf n w) * (q : BraidGroup n) by simp [q],
      Canon.BraidGroup.weightSum_mul hG, Function.comp_assoc]
    simp

/-- **Modulo delta moves the form and the permutation decide.** -/
theorem act_eq_of_platForm {cs cs' : List (κ × ℤ)} (hn : (cs.map Prod.fst).Nodup)
    (hnames : cs.map Prod.fst = cs'.map Prod.fst) {w w' : List (ℕ × Bool)}
    (hperm : permuteBy w (platEnds cs) = permuteBy w' (platEnds cs'))
    (hform : ∀ H : κ → κ → ℤ, (∀ a b, H a b = H b a) → platForm H w cs = platForm H w' cs') :
    act w (platTangle cs) = act w' (platTangle cs') := by
  classical
  have hlen : cs.length = cs'.length := by simpa using congrArg List.length hnames
  let N := cs.length
  let t : Fin N → ℤ := fun j => cs[j.1].2
  let t' : Fin N → ℤ := fun j => (cs'[j.1]'(hlen ▸ j.2)).2
  let c : Fin N → κ := fun j => cs[j.1].1
  have hc : Function.Injective c := fun i j h => by
    refine Fin.ext ((hn.getElem_inj_iff (hi := by rw [List.length_map]; exact i.2)
      (hj := by rw [List.length_map]; exact j.2)).1 ?_)
    simpa [c] using h
  have hends : platEnds cs' = platEnds cs := by
    have e : ∀ l : List (κ × ℤ),
        platEnds l = (l.map Prod.fst).flatMap fun a => [(a, true), (a, false)] := fun l => by
      rw [List.flatMap_map]; rfl
    rw [e, e, hnames]
  rw [hends, platEnds_eq_ofFn] at hperm
  obtain ⟨β, q, hA, hW⟩ := exists_pure_of_permuteBy_eq (endLabel_injective hn) hperm
  have hH : ∀ H : κ → κ → ℤ, (∀ a b, H a b = H b a) →
      weightSum (dirWeight fun a b => H (c a) (c b)) (q : BraidGroup (2 * N)) platLabel +
        ∑ j, t' j * H (c j) (c j) = ∑ j, t j * H (c j) (c j) := by
    intro H hHs
    have hs : ∀ a b : κ × Bool, dirWeight H a b = dirWeight H b a := dirWeight_symm hHs
    have := hform H hHs
    rw [platForm, platForm, hends, platEnds_eq_ofFn, hW _ hs] at this
    have e1 : weightSum (dirWeight H) (q : BraidGroup (2 * N)) (endLabel cs) =
        weightSum (dirWeight fun a b => H (c a) (c b)) (q : BraidGroup (2 * N)) platLabel :=
      crossingLabelSum_map (dirWeight H) (fun z : Fin N × Bool => (c z.1, z.2)) _ platLabel
    have e2 : twistSum H cs = ∑ j, t j * H (c j) (c j) := by
      rw [twistSum, ← List.sum_ofFn]
      refine congrArg List.sum (List.ext_getElem (by simp [N]) fun i h₁ h₂ => ?_)
      simp [t, c]
    have e3 : twistSum H cs' = ∑ j, t' j * H (c j) (c j) := by
      rw [twistSum, ← List.sum_ofFn]
      refine congrArg List.sum (List.ext_getElem (by simp [N, hlen]) fun i h₁ h₂ => ?_)
      have hi : i < cs.length := by simp only [List.length_map] at h₁; omega
      have hn' : cs[i].1 = (cs'[i]'(hlen ▸ hi)).1 := by
        simpa [List.getElem?_eq_getElem, hi, hlen ▸ hi] using congrArg (fun l => l[i]?) hnames
      simp [t', c, hn']
    omega
  have hpair : ∀ a b : Fin N,
      cupCrossings a b q + ∑ j, t' j * cupPair a b j j = ∑ j, t j * cupPair a b j j := by
    intro a b
    have hcc : ∀ i j, (if s(c i, c j) = s(c a, c b) then (1 : ℤ) else 0) = cupPair a b i j := by
      intro i j
      rw [cupPair]
      exact if_congr (by rw [← Sym2.map_mk, ← Sym2.map_mk, (Sym2.map.injective hc).eq_iff]) rfl rfl
    have := hH (fun x y => if s(x, y) = s(c a, c b) then 1 else 0)
      (fun x y => by rw [Sym2.eq_swap])
    simp only [hcc] at this
    exact this
  have hoff : ∀ a b : Fin N, a ≠ b → cupCrossings a b q = 0 := fun a b hab => by
    have e : ∀ j, cupPair a b j j = 0 := fun j => by
      rw [cupPair, if_neg]
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)
    simpa [e] using hpair a b
  have hdiag : ∀ j : Fin N, t' j + cupCrossings j j q = t j := fun j => by
    have := hpair j j
    have e : ∀ i, cupPair j j i i = if i = j then 1 else 0 := fun i => by
      rw [cupPair]
      exact if_congr (by simp) rfl rfl
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    omega
  have ht : platTangle cs = (platLevel t).1 :=
    congrArg plat (List.ext_getElem (by simp [N]) fun i h₁ h₂ => by simp [t])
  have ht' : platTangle cs' = (platLevel t').1 :=
    congrArg plat (List.ext_getElem (by simp [N, hlen]) fun i h₁ h₂ => by simp [t'])
  rw [ht, ht', (hA _).1, (hA _).2, map_mul, Equiv.Perm.mul_apply, braidAction_plat q hoff]
  exact congrArg (fun t => (braidAction (2 * N) β (platLevel t)).1) (funext fun j => (hdiag j).symm)

/-- A block of curls passes a word of crossings to some position below. -/
theorem act_curl (w : List (ℕ × Bool)) (j : ℕ) (n : ℤ) (x : DeltaTangle) :
    ∃ i, curl j n (act w x) = act w (curl i n x) ∧
      ∀ (L : List α) (d : α), L.length = x.top.length →
        (permuteBy w L).getD j d = L.getD i d := by
  induction w generalizing x with
  | nil => exact ⟨j, rfl, fun _ _ _ => rfl⟩
  | cons c w ih =>
    obtain ⟨i, hi, hL⟩ := ih (cross c.1 c.2 x)
    by_cases h : c.1 + 1 < x.top.length
    · refine ⟨Equiv.swap c.1 (c.1 + 1) i, ?_, fun L d hlen => ?_⟩
      · show curl j n (act w (cross c.1 c.2 x)) = act w (cross c.1 c.2 _)
        rw [hi, cross_curl h]
      · show (permuteBy w (swapAt c.1 L)).getD j d = _
        rw [hL _ d (by rw [length_swapAt, length_cross, hlen]), getD_swapAt (by omega)]
    · refine ⟨i, ?_, fun L d hlen => ?_⟩
      · show curl j n (act w (cross c.1 c.2 x)) = act w (cross c.1 c.2 _)
        rw [hi, cross_of_le (by omega), cross_of_le (x := curl i n x) (by rw [top_curl]; omega)]
      · show (permuteBy w (swapAt c.1 L)).getD j d = _
        rw [swapAt_of_le _ _ (by omega)]
        exact hL L d (by rw [length_cross, hlen])

/-- A cup moves past a neighbouring cup. -/
theorem platTangle_swap (l r : List (κ × ℤ)) (a b : κ × ℤ) :
    ∃ R : List (ℕ × Bool), act R (platTangle (l ++ a :: b :: r)) = platTangle (l ++ b :: a :: r) ∧
      permuteBy R (platEnds (l ++ a :: b :: r)) = platEnds (l ++ b :: a :: r) ∧
      ∀ H : κ → κ → ℤ, signSum (dirWeight H) R (platEnds (l ++ a :: b :: r)) = 0 := by
  let k := 2 * l.length
  refine ⟨shiftBy k (slideRight 2), ?_, ?_, fun H => ?_⟩
  · let y : DeltaTangle := plat ((l ++ b :: r).map Prod.snd)
    have e1 : platTangle (l ++ a :: b :: r) = curl k a.2 (cup k true y) := by
      have := plat_insert (l.map Prod.snd) (b.2 :: r.map Prod.snd) a.2
      simpa [platTangle, y, k] using this
    have e2 : platTangle (l ++ b :: a :: r) = curl (k + 2) a.2 (cup (k + 2) true y) := by
      have := plat_insert ((l ++ [b]).map Prod.snd) (r.map Prod.snd) a.2
      simpa [platTangle, y, k, mul_add] using this
    have hy : y.top.length = 2 * (l.length + r.length + 1) := by
      simp [y, length_plat]
      ring
    have hcup : act (shiftBy k (slideRight 2)) (cup k true y) = cup (k + 2) true y := by
      simp only [shiftBy, slideRight, List.map_cons, List.map_nil, act, List.foldl_cons,
        List.foldl_nil]
      simp only [Nat.zero_add, Nat.add_comm 1 k, show 1 + 1 + k = k + 1 + 1 by omega]
      rw [cup_left (by rw [hy]; omega), cup_left (by rw [hy]; omega)]
    rw [e1, e2, ← hcup]
    have hlen : k + 3 < (cup k true y).top.length := by rw [length_cup, hy]; omega
    simp only [shiftBy, slideRight, List.map_cons, List.map_nil, act, List.foldl_cons,
      List.foldl_nil, Nat.zero_add, Nat.add_comm 1 k, show 1 + 1 + k = k + 1 + 1 by omega]
    -- the curls follow the leg
    have step : ∀ (z : DeltaTangle) (j i i' : ℕ), j + 1 < z.top.length →
        Equiv.swap j (j + 1) i = i' → cross j true (curl i a.2 z) = curl i' a.2 (cross j true z) :=
      fun z j i i' hz e => by
        rw [← e]
        conv_lhs => rw [← Equiv.swap_apply_self j (j + 1) i]
        exact cross_curl hz _ true a.2
    rw [step _ (k + 1) k k (by omega) (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)),
      step _ k k (k + 1) (by rw [length_cross]; omega) (Equiv.swap_apply_left _ _),
      step _ (k + 1 + 1) (k + 1) (k + 1) (by simp only [length_cross]; omega)
        (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)),
      step _ (k + 1) (k + 1) (k + 2) (by simp only [length_cross]; omega)
        (Equiv.swap_apply_left _ _)]
  · simp only [platEnds, List.flatMap_append, List.flatMap_cons]
    rw [show k = (List.flatMap (fun c : κ × ℤ => [(c.1, true), (c.1, false)]) l).length from
      (length_platEnds l).symm, permuteBy_shiftBy]
    refine congrArg (_ ++ ·) ?_
    exact (slideRight_spec (fun _ _ => 0) (a.1, true) (a.1, false) [(b.1, true), (b.1, false)] _).1
  · simp only [platEnds, List.flatMap_append, List.flatMap_cons]
    rw [show k = (List.flatMap (fun c : κ × ℤ => [(c.1, true), (c.1, false)]) l).length from
      (length_platEnds l).symm, signSum_shiftBy]
    exact ((slideRight_spec (dirWeight H) (a.1, true) (a.1, false)
      [(b.1, true), (b.1, false)] _).2).trans (sum_dirWeight_pair H a.1 true _)

/-- The cups may be put in any order. -/
theorem exists_reorder {cs cs' : List (κ × ℤ)} (h : cs.Perm cs') :
    ∃ R : List (ℕ × Bool), act R (platTangle cs) = platTangle cs' ∧
      permuteBy R (platEnds cs) = platEnds cs' ∧
      ∀ H : κ → κ → ℤ, signSum (dirWeight H) R (platEnds cs) = 0 := by
  suffices ∀ l : List (κ × ℤ), ∃ R : List (ℕ × Bool),
      act R (platTangle (l ++ cs)) = platTangle (l ++ cs') ∧
      permuteBy R (platEnds (l ++ cs)) = platEnds (l ++ cs') ∧
      ∀ H : κ → κ → ℤ, signSum (dirWeight H) R (platEnds (l ++ cs)) = 0 from this []
  induction h with
  | nil => exact fun l => ⟨[], rfl, rfl, fun _ => rfl⟩
  | cons c _ ih => exact fun l => by simpa [List.append_assoc] using ih (l ++ [c])
  | swap a b r => exact fun l => platTangle_swap l r b a
  | trans _ _ ih ih' =>
    intro l
    obtain ⟨R, h1, h2, h3⟩ := ih l
    obtain ⟨R', h1', h2', h3'⟩ := ih' l
    refine ⟨R ++ R', by rw [act_append, h1, h1'], by rw [permuteBy_append, h2, h2'], fun H => ?_⟩
    rw [signSum_append, h3, h2, h3', add_zero]

end DeltaTangle

end FiniteTypeFoundations

end
