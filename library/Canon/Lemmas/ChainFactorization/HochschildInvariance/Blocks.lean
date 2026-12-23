/-
Cutting a path into blocks and applying an A∞ functor to each.
-/
import Canon.ChainFactorization.CalabiYau.Hochschild

/-!
# Sums over the blocks of a path

An A∞ functor `F` sends a composable path to a sum over all ways to cut it into non-empty blocks,
`F` being applied to each block.  This is the map of bar constructions.

* `ChainFactorization.blockSum`: the sum of a function over all these paths of images.
* `ChainFactorization.blockSum_splitSum`: cutting the path of images is cutting the path.
* `ChainFactorization.blockSum_comp`: the block that contains a given place.
* `ChainFactorization.blockSum_mu`: the law of an A∞ functor.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  (F : AInfinityFunctor A B) {M : Type*} [AddCommGroup M]

/-- The value of an A∞ functor on a path, as an arrow. -/
abbrev mapArrow {X Y : Q.Obj} (v : Path X Y) : F.obj X ⟶ F.obj Y := ⟨_, F.map v, F.map_mem v⟩

/-- The sum over all ways to cut `t` followed by `s` into blocks, the last of which contains `s`. -/
def runSum {X : Q.Obj} : ∀ {Y : Q.Obj} (_ : Path X Y) {Z : Q.Obj} (_ : Path Y Z)
    (_ : Path (F.obj X) (F.obj Z) → M), M
  | _, .nil, _, s, H => H (Path.nil.cons (mapArrow F s))
  | _, .cons t e, _, s, H => runSum t ((Path.nil.cons e).comp s) H +
      runSum t (Path.nil.cons e) fun q => H (q.cons (mapArrow F s))

/-- The sum over all ways to cut a path into non-empty blocks, of a function of the path of their
images. -/
def blockSum {X : Q.Obj} : ∀ {Y : Q.Obj} (_ : Path X Y) (_ : Path (F.obj X) (F.obj Y) → M), M
  | _, .nil, H => H .nil
  | _, .cons t e, H => runSum F t (Path.nil.cons e) H

theorem blockSum_nil (X : Q.Obj) (H : Path (F.obj X) (F.obj X) → M) :
    blockSum F (.nil : Path X X) H = H .nil := rfl

theorem splitSum_nil (X : Q.Obj) (G : ∀ Z, Path X Z → Path Z X → M) :
    splitSum (.nil : Path X X) G = G X .nil .nil := by
  simp only [splitSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem splitSum_cons_last {X Y Z : Q.Obj} (t : Path X Y) (e : Y ⟶ Z)
    (G : ∀ W, Path X W → Path W Z → M) : splitSum (t.cons e) G =
      splitSum t (fun W a b => G W a (b.cons e)) + G Z (t.cons e) .nil := by
  simp only [splitSum, splits, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem runSum_eq {X : Q.Obj} : ∀ {Y : Q.Obj} (t : Path X Y) {Z : Q.Obj} (s : Path Y Z)
    (H : Path (F.obj X) (F.obj Z) → M), runSum F t s H =
      splitSum t fun _ a b => blockSum F a fun q => H (q.cons (mapArrow F (b.comp s)))
  | _, .nil, _, s, H => by rw [splitSum_nil, blockSum_nil, Path.nil_comp, runSum]
  | _, .cons t e, _, s, H => by
    rw [runSum, runSum_eq t, splitSum_cons_last, blockSum, Path.nil_comp]
    refine congrArg (· + _) (splitSum_congr t fun _ a b => ?_)
    rw [cons_comp b e s]

/-- The last block. -/
theorem blockSum_cons {X Y Z : Q.Obj} (t : Path X Y) (e : Y ⟶ Z)
    (H : Path (F.obj X) (F.obj Z) → M) : blockSum F (t.cons e) H =
      splitSum t fun _ a b => blockSum F a fun q => H (q.cons (mapArrow F (b.cons e))) :=
  runSum_eq F t _ H

/-- What holds for paths, given that it holds for all shorter ones, holds for all. -/
theorem path_induction {X : Q.Obj} {P : ∀ Y : Q.Obj, Path X Y → Prop} (h₀ : P X .nil)
    (h : ∀ Y Z (t : Path X Y) (e : Y ⟶ Z),
      (∀ W (a : Path X W), a.length ≤ t.length → P W a) → P Z (t.cons e)) {Y : Q.Obj}
    (t : Path X Y) : P Y t := by
  suffices ∀ (n : ℕ) (Y) (t : Path X Y), t.length ≤ n → P Y t from this _ _ t le_rfl
  intro n
  induction n with
  | zero =>
    rintro Y (_ | ⟨t, e⟩) hn
    · exact h₀
    · exact absurd hn (Nat.not_succ_le_zero _)
  | succ n ih =>
    rintro Y (_ | ⟨t, e⟩) hn
    · exact h₀
    · exact h _ _ t e fun W a ha => ih W a (ha.trans (Nat.le_of_succ_le_succ hn))

theorem length_le_of_comp_eq {X Y Z : Q.Obj} {a : Path X Y} {b : Path Y Z} {t : Path X Z}
    (h : a.comp b = t) : a.length ≤ t.length := by
  rw [← h, Path.length_comp]
  exact Nat.le_add_right _ _

/-- Two functions have the same sum if they agree on all paths that have the suspended degree of
the path and are empty if it is. -/
theorem blockSum_congr {X Y : Q.Obj} (t : Path X Y) :
    ∀ {H H' : Path (F.obj X) (F.obj Y) → M}, (∀ q, shiftedSign q = shiftedSign t →
      (q.length = 0 ↔ t.length = 0) → q.length ≤ t.length → H q = H' q) →
        blockSum F t H = blockSum F t H' := by
  refine path_induction (P := fun Y t => ∀ {H H' : Path (F.obj X) (F.obj Y) → M},
    (∀ q, shiftedSign q = shiftedSign t → (q.length = 0 ↔ t.length = 0) →
      q.length ≤ t.length → H q = H' q) → blockSum F t H = blockSum F t H')
    (fun h => h _ rfl Iff.rfl le_rfl) (fun Y Z t e ih H H' h => ?_) t
  rw [blockSum_cons, blockSum_cons]
  refine splitSum_congr_mem t fun W a b hab => ih W a (length_le_of_comp_eq hab) fun q hq _ hl =>
    h _ ?_ ?_ ?_
  · have hs : shiftedSign (t.cons e) = shiftedSign a + shiftedSign (b.cons e) := by
      rw [← hab, ← Path.comp_cons, shiftedSign_comp]
    rw [hs, ← hq]
    simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [Path.length_cons, Nat.succ_ne_zero]
  · rw [← hab]
    simp only [Path.length_cons, Path.length_comp]
    omega

theorem blockSum_map {N : Type*} [AddCommGroup N] (L : M →+ N) {X Y : Q.Obj} (t : Path X Y) :
    ∀ H : Path (F.obj X) (F.obj Y) → M, L (blockSum F t H) = blockSum F t fun q => L (H q) := by
  refine path_induction (P := fun Y t => ∀ H : Path (F.obj X) (F.obj Y) → M,
    L (blockSum F t H) = blockSum F t fun q => L (H q)) (fun H => rfl)
    (fun Y Z t e ih H => ?_) t
  rw [blockSum_cons, blockSum_cons, splitSum_map]
  exact splitSum_congr_mem t fun W a b hab => ih W a (length_le_of_comp_eq hab) _

theorem blockSum_add {X Y : Q.Obj} (t : Path X Y) : ∀ H H' : Path (F.obj X) (F.obj Y) → M,
    (blockSum F t fun q => H q + H' q) = blockSum F t H + blockSum F t H' := by
  refine path_induction (P := fun Y t => ∀ H H' : Path (F.obj X) (F.obj Y) → M,
    (blockSum F t fun q => H q + H' q) = blockSum F t H + blockSum F t H') (fun H H' => rfl)
    (fun Y Z t e ih H H' => ?_) t
  rw [blockSum_cons, blockSum_cons, blockSum_cons, ← splitSum_add]
  exact splitSum_congr_mem t fun W a b hab => ih W a (length_le_of_comp_eq hab) _ _

theorem blockSum_zero {X Y : Q.Obj} (t : Path X Y) :
    (blockSum F t fun _ => (0 : M)) = 0 :=
  map_zero (AddMonoidHom.mk' (blockSum F t (M := M)) (blockSum_add F t))

/-- Sums over the blocks of one path and over the cuts of another may be exchanged. -/
theorem blockSum_splitSum_comm {X Y Z W : Q.Obj} (t : Path X Y) (s : Path Z W)
    (G : Path (F.obj X) (F.obj Y) → ∀ U, Path Z U → Path U W → M) :
    (blockSum F t fun q => splitSum s (G q)) = splitSum s fun U a b =>
      blockSum F t fun q => G q U a b := by
  have h := splitSum_map (AddMonoidHom.mk' (blockSum F t (M := M)) (blockSum_add F t)) s
    fun U a b q => G q U a b
  simp only [AddMonoidHom.mk'_apply] at h
  rw [← h]
  refine congrArg _ (funext fun q => ?_)
  exact (splitSum_map (Pi.evalAddMonoidHom (fun _ => M) q) s fun U a b q => G q U a b).symm

/-- Cutting the path of images is cutting the path. -/
theorem blockSum_splitSum {X Y : Q.Obj} (t : Path X Y) :
    ∀ G : ∀ Z, Path (F.obj X) Z → Path Z (F.obj Y) → M,
      (blockSum F t fun q => splitSum q G) = splitSum t fun Z a b =>
        blockSum F a fun q => blockSum F b fun q' => G (F.obj Z) q q' := by
  refine path_induction (P := fun Y t => ∀ G : ∀ Z, Path (F.obj X) Z → Path Z (F.obj Y) → M,
      (blockSum F t fun q => splitSum q G) = splitSum t fun Z a b =>
        blockSum F a fun q => blockSum F b fun q' => G (F.obj Z) q q') (fun G => ?_)
    (fun Y Z t e ih G => ?_) t
  · simp only [splitSum_nil, blockSum_nil]
  · rw [blockSum_cons, splitSum_cons_last]
    simp only [splitSum_cons_last, blockSum_add, splitSum_add, blockSum_nil]
    refine congrArg₂ (· + ·) ?_ (blockSum_cons F t e fun q => G _ q .nil).symm
    rw [splitSum_congr_mem t fun W a b hab => ih W a (length_le_of_comp_eq hab) _,
      splitSum_assoc t fun U W a b c => blockSum F a fun q => blockSum F b fun q' =>
        G (F.obj U) q (q'.cons (mapArrow F (c.cons e)))]
    refine splitSum_congr t fun W a r => ?_
    simp only [blockSum_cons, blockSum_splitSum_comm]

/-- Cutting the path of images twice. -/
theorem blockSum_splitSum_splitSum {X Y : Q.Obj} (t : Path X Y)
    (G : ∀ U V, Path (F.obj X) U → Path U V → Path V (F.obj Y) → M) :
    (blockSum F t fun q => splitSum q fun U a r => splitSum r fun V b c => G U V a b c) =
      splitSum t fun U a r => splitSum r fun V b c => blockSum F a fun q =>
        blockSum F b fun q' => blockSum F c fun q'' => G (F.obj U) (F.obj V) q q' q'' := by
  rw [blockSum_splitSum F t fun U a r => splitSum r fun V b c => G U V a b c]
  simp only [blockSum_splitSum, blockSum_splitSum_comm]

/-- Sums over the blocks of two paths may be exchanged. -/
theorem blockSum_comm {X Y Z W : Q.Obj} (t : Path X Y) (s : Path Z W)
    (H : Path (F.obj X) (F.obj Y) → Path (F.obj Z) (F.obj W) → M) :
    (blockSum F t fun q => blockSum F s (H q)) =
      blockSum F s fun q' => blockSum F t fun q => H q q' := by
  have h := blockSum_map F (AddMonoidHom.mk' (blockSum F s (M := M)) (blockSum_add F s)) t H
  simp only [AddMonoidHom.mk'_apply] at h
  rw [← h]
  exact congrArg _ (funext fun q' => blockSum_map F (Pi.evalAddMonoidHom (fun _ => M) q') t H)

/-- The block that contains the first arrow of the second of two paths: it begins in the first
path, possibly at its end, and ends in the second. -/
theorem blockSum_comp {X Y Z : Q.Obj} (p : Path X Y) (t : Path Y Z) (ht : t.length ≠ 0) :
    ∀ H : Path (F.obj X) (F.obj Z) → M, blockSum F (p.comp t) H =
      splitSum p fun _ a x => splitSum t fun _ u b => if u.length = 0 then 0 else
        blockSum F a fun q => blockSum F b fun q' =>
          H ((q.cons (mapArrow F (x.comp u))).comp q') := by
  revert ht
  refine path_induction (P := fun Z t => t.length ≠ 0 → ∀ H : Path (F.obj X) (F.obj Z) → M,
    blockSum F (p.comp t) H =
      splitSum p fun _ a x => splitSum t fun _ u b => if u.length = 0 then 0 else
        blockSum F a fun q => blockSum F b fun q' =>
          H ((q.cons (mapArrow F (x.comp u))).comp q')) (fun h => absurd rfl h)
    (fun Y' Z' t e ih _ H => ?_) t
  rw [Path.comp_cons, blockSum_cons, splitSum_comp]
  simp only [splitSum_cons_last, Path.length_cons, Nat.succ_ne_zero, if_false, splitSum_add,
    blockSum_nil, Path.comp_nil, Path.comp_cons]
  rw [add_comm]
  refine congrArg (· + _) ?_
  have h₁ : ∀ W (a : Path Y W) (b : Path W Y'), a.comp b = t →
      (if a.length = 0 then 0 else
        blockSum F (p.comp a) fun q => H (q.cons (mapArrow F (b.cons e)))) =
      splitSum a fun _ u c => splitSum p fun _ a' x => if u.length = 0 then 0 else
        blockSum F a' fun q => blockSum F c fun q' =>
          H (((q.cons (mapArrow F (x.comp u))).comp q').cons (mapArrow F (b.cons e))) := by
    intro W a b hab
    rw [← splitSum_comm]
    split_ifs with ha
    · refine ((splitSum_congr p fun V a' x => ?_).trans (splitSum_zero p)).symm
      refine (splitSum_congr_mem a fun U u c hu => if_pos ?_).trans (splitSum_zero a)
      exact Nat.le_zero.1 ((length_le_of_comp_eq hu).trans ha.le)
    · exact ih W a (length_le_of_comp_eq hab) ha _
  rw [splitSum_congr_mem t h₁, splitSum_assoc t fun U W u c b => splitSum p fun _ a' x =>
    if u.length = 0 then 0 else blockSum F a' fun q => blockSum F c fun q' =>
      H (((q.cons (mapArrow F (x.comp u))).comp q').cons (mapArrow F (b.cons e))),
    splitSum_comm p t]
  refine splitSum_congr t fun U u r => ?_
  rw [splitSum_comm]
  refine splitSum_congr p fun V a x => ?_
  rw [← ite_splitSum]
  simp only [blockSum_cons, blockSum_splitSum_comm, Path.comp_cons]

/-- The sum over the ways to cut a path into blocks, the last of which may be empty. -/
theorem sum_cuts {X Y : Q.Obj} (t : Path X Y)
    (G : ∀ Z, Path (F.obj X) (F.obj Z) → Path Z Y → M) :
    ((cuts (φ := F.obj) (fun p => mapArrow F p) t).map fun c => G c.1 c.2.1 c.2.2).sum =
      splitSum t fun Z a b => blockSum F a fun q => G Z q b := by
  induction t with
  | nil => simp only [cuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      splitSum_nil, blockSum_nil]
  | cons t e ih =>
    rw [cuts, sum_map_flatMap_pair, splitSum_cons_last, blockSum_cons]
    refine (ih fun Z q b => G Z q (b.cons e) + G _ (q.cons (mapArrow F (b.cons e))) .nil).trans ?_
    simp only [blockSum_add, splitSum_add]

theorem mapArrow_nil_eq (X : Q.Obj) : (mapArrow F (.nil : Path X X)).2.1 = 0 := F.map_nil X

/-- A function that is linear in each arrow is zero if an arrow is. -/
theorem IsArrowLinear.eq_zero [Module K M] {X Y Z W : Q.Obj} {G : Path X W → M}
    (hG : IsArrowLinear G) (p : Path X Y) (e : Y ⟶ Z) (he : (e.2 : Q.Hom Y Z) = 0)
    (s : Path Z W) : G ((p.cons e).comp s) = 0 := by
  obtain ⟨n, f, hf⟩ := e
  obtain rfl : f = 0 := he
  have h := hG _ _ _ p 1 (0 : Q.homDeg Y Z n) 0 s
  rwa [one_smul, one_smul, add_zero, left_eq_add] at h

/-- **The law of an A∞ functor**: the operations on the blocks of a path are the values at the
path in which an operation has been applied to a part. -/
theorem blockSum_mu {X Y : Q.Obj} (t : Path X Y) :
    blockSum F t B.μ = splitSum t fun _ a r => splitSum r fun _ b c =>
      ((shiftedSign a).negOnePow : ℤ) • F.map ((a.cons (muArrow A b)).comp c) := by
  have h := F.relation t
  rw [sum_cuts F t fun Z q b => B.μ (q.cons (mapArrow F b))] at h
  refine Eq.trans ?_ h
  rcases t with _ | ⟨t, e⟩
  · rw [splitSum_nil, blockSum_nil, blockSum_nil]
    exact (B.μ_nil _).trans ((isArrowLinear_mu B).eq_zero .nil _ (mapArrow_nil_eq F X) .nil).symm
  · rw [splitSum_cons_last, ← blockSum_cons F t e B.μ]
    refine (add_eq_left.2 ((blockSum_congr F _ fun q _ _ _ => ?_).trans (blockSum_zero F _))).symm
    exact (isArrowLinear_mu B).eq_zero q _ (mapArrow_nil_eq F _) .nil

end

end ChainFactorization
