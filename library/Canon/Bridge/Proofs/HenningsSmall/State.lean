/-
Closed braids as intertwiners, with their values at changes of the framings.
-/
import Canon.Lemmas.HenningsSmall.Gadgets
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Doubling
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsFramingChange

/-!
# Closed intertwiners

A closed intertwiner has strands `Fin m`, an intertwiner from the list of the strands at its top to
that at its bottom, the permutation that joins a strand at the bottom to the one at the top in the
same place, and the components of the strands with their linking matrix `B`, twice which is the
matrix of the intertwiner added up over the components. Its value at a change `g` of the framings
inserts `v ^ (-g c)` on the component `c`.

## Main definitions

* `HenningsSmall.IsBraidReduction`: a crossing reduction gives the beads of braids.
* `HenningsSmall.Closed`: closed intertwiners.
* `HenningsSmall.Closed.value`: their values.

## Main results

* `HenningsSmall.Closed.valueAt_congr`: the value depends on the framings by components only.
* `HenningsSmall.Closed.exists_shift`: the framings are changed by kinks.
* `HenningsSmall.Closed.exists_top_perm`: any order of the strands at the top.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Canon.BraidBeads

namespace HenningsSmall

section Ring

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : Canon.IsRibbonElement R v)

/-- The bead `v ^ (-z)` of a change `z` of a framing. -/
def frameBead (z : ℤ) : H := ((hv.isUnit.unit ^ (-z) : Hˣ) : H)

/-- A bead of a framing is central. -/
theorem commute_frameBead (z : ℤ) (x : H) : Commute (frameBead hv z) x :=
  Commute.units_zpow_left (show Commute (hv.isUnit.unit : H) x from hv.mem_center x) _

/-- Beads of framings multiply. -/
theorem frameBead_add (a b : ℤ) : frameBead hv (a + b) = frameBead hv a * frameBead hv b := by
  simp only [frameBead, neg_add, zpow_add, Units.val_mul]

/-- No change of a framing gives the unit. -/
theorem frameBead_zero : frameBead hv 0 = 1 := by simp [frameBead]

/-- The bead of a curl is that of a change of a framing by one. -/
theorem curlBead_eq_frameBead (o : Bool) : curlBead hv o = frameBead hv (sgn o) := by
  cases o <;> simp [curlBead, frameBead, sgn]

variable {ι : Type*}

/-- Beads of framings on all strands. -/
def frameBeads (e : ι → ℤ) : ⨂[k] _ : ι, H := PiTensorProduct.tprod k fun p => frameBead hv (e p)

/-- Beads of framings on all strands multiply. -/
theorem frameBeads_add (a b : ι → ℤ) :
    frameBeads hv (a + b) = frameBeads hv a * frameBeads hv b := by
  rw [frameBeads, frameBeads, frameBeads, PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (funext fun p => frameBead_add hv (a p) (b p))

/-- No change of framings gives the unit. -/
theorem frameBeads_zero : frameBeads hv (0 : ι → ℤ) = 1 := by
  simp only [frameBeads, Pi.zero_apply, frameBead_zero]
  rfl

/-- Beads of framings are central. -/
theorem commute_frameBeads (e : ι → ℤ) (x : ⨂[k] _ : ι, H) : Commute (frameBeads hv e) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    refine Commute.smul_right ?_ c
    rw [frameBeads, Commute, SemiconjBy, PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.tprod_mul_tprod]
    exact congrArg _ (funext fun p => (commute_frameBead hv (e p) (f p)).eq)
  | add x y hx hy => exact hx.add_right hy

/-- A single bead of a framing. -/
theorem frameBeads_single [DecidableEq ι] (p : ι) (z : ℤ) :
    frameBeads hv (Pi.single p z) = single k p (frameBead hv z) := by
  rw [single_eq_tprod, frameBeads]
  refine congrArg _ (funext fun t => ?_)
  rcases eq_or_ne t p with rfl | ht
  · simp
  · simp [ht, frameBead_zero]

end Ring

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]

/-- The elements of a crossing reduction are those of braids for a ribbon element. -/
structure IsBraidReduction (r : CrossingReduction D H ℓ) {R : H ⊗[k] H} {v : H}
    (hv : Canon.IsRibbonElement R v) : Prop where
  crossing_eq : ∀ (o : Bool) {ι : Type} [DecidableEq ι] {p t : ι}, p ≠ t →
    pairMap k p t (r.crossing o) = letterBeads hv o p t
  curl_eq : ∀ o, r.curl o = curlBead hv o
  balanced_eq : Canon.balancedElement hv = r.red (D.Kz 1)

/-- The indicator of a component. -/
def fibreInd {n m : ℕ} (cmp : Fin m → Fin n) (c : Fin n) (p : Fin m) : ℤ :=
  if cmp p = c then 1 else 0

/-- An intertwiner with a permutation that closes it up. -/
structure Closed (D : CartanGrading q 𝒜) (n m : ℕ) where
  /-- The strands at the top. -/
  top : List (Fin m)
  /-- The strands at the bottom. -/
  bot : List (Fin m)
  nodup_top : top.Nodup
  mem_top : ∀ p, p ∈ top
  /-- The intertwiner. -/
  W : Intertwiner D top bot
  /-- The strand after a strand. -/
  perm : Equiv.Perm (Fin m)
  map_bot : bot.map perm = top
  /-- The component of a strand. -/
  cmp : Fin m → Fin n
  surjective : Surjective cmp
  cmp_eq_iff : ∀ p t, cmp p = cmp t ↔ perm.SameCycle p t
  /-- The linking matrix of the components. -/
  B : Matrix (Fin n) (Fin n) ℤ
  isSymm : B.IsSymm
  two_mul_B : ∀ c d, fibreInd cmp c ⬝ᵥ W.X *ᵥ fibreInd cmp d = 2 * B c d

variable {n m : ℕ}

omit [NeZero ℓ] in
/-- The quadratic form of a crossing on indicators. -/
theorem fibreInd_crossMatrix (cmp : Fin m → Fin n) (c d : Fin n) (p t : Fin m) (s : ℤ) :
    fibreInd cmp c ⬝ᵥ crossMatrix p t s *ᵥ fibreInd cmp d =
      s * (fibreInd cmp c p * fibreInd cmp d t + fibreInd cmp c t * fibreInd cmp d p) := by
  simp only [crossMatrix, add_mulVec, dotProduct_add, Matrix.single_mulVec]
  rw [show Function.update (0 : Fin m → ℤ) p (s * fibreInd cmp d t) = Pi.single p _ from rfl,
    show Function.update (0 : Fin m → ℤ) t (s * fibreInd cmp d p) = Pi.single t _ from rfl,
    dotProduct_single, dotProduct_single]
  ring

namespace CrossingReduction

variable (r : CrossingReduction D H ℓ) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The kink intertwiner at a member of a list. -/
def kinkIn (o : Bool) {l : List ι} (hl : l.Nodup) {p : ι} (hp : p ∈ l) : Intertwiner D l l where
  Θ := bead k p (r.κ o)
  X := Matrix.single p p (2 * sgn o)
  isSymm := by simp [Matrix.IsSymm]
  intertwines a := by
    obtain ⟨u, w, rfl⟩ := List.append_of_mem hp
    have h := (r.kinkPad o u w (p := p) (by simpa using hl)).intertwines a
    rw [show u ++ p :: w = u ++ [p] ++ w by simp]
    exact h

/-- The image of a kink intertwiner. -/
theorem ev_kinkIn (o : Bool) {l : List ι} (hl : l.Nodup) {p : ι} (hp : p ∈ l) :
    (r.kinkIn o hl hp).ev r.toCartanReduction = bead k p (r.curl o) := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem hp
  exact r.ev_kinkPad o u w (by simpa using hl)

/-- The crossing intertwiner of two adjacent members of a list. -/
def letterIn (o : Bool) {l l' : List ι} {u w : List ι} {p t : ι} (h : l = u ++ p :: t :: w)
    (h' : l' = u ++ t :: p :: w) (hl : l.Nodup) : Intertwiner D l l' where
  Θ := pairMap k p t (r.θ o)
  X := crossMatrix p t (sgn o)
  isSymm := isSymm_crossMatrix p t _
  intertwines a := by
    subst h h'
    have e := (r.letterPad o u w (p := p) (t := t) (by simpa using hl)).intertwines a
    rw [show u ++ p :: t :: w = u ++ [p, t] ++ w by simp,
      show u ++ t :: p :: w = u ++ [t, p] ++ w by simp]
    exact e

/-- The image of a crossing intertwiner. -/
theorem ev_letterIn (o : Bool) {l l' : List ι} {u w : List ι} {p t : ι}
    (h : l = u ++ p :: t :: w) (h' : l' = u ++ t :: p :: w) (hl : l.Nodup) :
    (r.letterIn o h h' hl).ev r.toCartanReduction = pairMap k p t (r.crossing o) := by
  subst h h'
  exact r.ev_letterPad o u w (by simpa using hl)

end CrossingReduction

namespace Closed

variable (S : Closed D n m)

/-- The strands at the bottom are distinct. -/
theorem nodup_bot : S.bot.Nodup := List.Nodup.of_map _ (S.map_bot ▸ S.nodup_top)

/-- The strand after a strand is on its component. -/
theorem cmp_perm (p : Fin m) : S.cmp (S.perm p) = S.cmp p :=
  ((S.cmp_eq_iff p (S.perm p)).2 ⟨1, by simp⟩).symm

/-- The framings on strands that give the framings `g` on components. -/
def weights (g : Fin n → ℤ) (p : Fin m) : ℤ :=
  if p = surjInv S.surjective (S.cmp p) then g (S.cmp p) else 0

/-- The framings of the components. -/
theorem fibreInd_weights (g : Fin n → ℤ) (c : Fin n) :
    fibreInd S.cmp c ⬝ᵥ S.weights g = g c := by
  have hc := surjInv_eq S.surjective c
  rw [dotProduct, Finset.sum_eq_single (surjInv S.surjective c)]
  · simp [fibreInd, weights, hc]
  · intro p _ hp
    by_cases hpc : S.cmp p = c
    · simp [weights, hpc, hp]
    · simp [fibreInd, hpc]
  · simp

variable (r : CrossingReduction D H ℓ) {R : H ⊗[k] H} {v : H}
  (hv : Canon.IsRibbonElement R v) (μ : H →ₗ[k] k)

/-- The value with framings on the strands. -/
def valueAt (e : Fin m → ℤ) : k :=
  cycleTrace μ S.perm (closingBeads hv _ * frameBeads hv e * S.W.ev r.toCartanReduction)

/-- The value at a change of the framings. -/
def value (g : Fin n → ℤ) : k := S.valueAt r hv μ (S.weights g)

/-- A cycle of the strands lists a component. -/
theorem mem_iff_cmp_eq {l : List (Fin m)} (hl : l ∈ cycleList S.perm) {p t : Fin m} (hp : p ∈ l) :
    t ∈ l ↔ S.cmp t = S.cmp p := by
  rw [((isCycleList_cycleList S.perm).isRotated hl hp).mem_iff, mem_orbitList, eq_comm,
    S.cmp_eq_iff]

/-- The value depends on the framings by components only. -/
theorem valueAt_congr {e e' : Fin m → ℤ}
    (h : ∀ c, fibreInd S.cmp c ⬝ᵥ e = fibreInd S.cmp c ⬝ᵥ e') :
    S.valueAt r hv μ e = S.valueAt r hv μ e' := by
  have key : ∀ (e : Fin m → ℤ) (x : ⨂[k] _ : Fin m, H),
      cycleTrace μ S.perm (closingBeads hv _ * frameBeads hv e * x) =
        cycleTrace μ S.perm (frameBeads hv e * (closingBeads hv _ * x)) := fun e x => by
    rw [← mul_assoc, (commute_frameBeads hv e _).eq]
  rw [valueAt, valueAt, key, key]
  generalize closingBeads hv (Fin m) * S.W.ev r.toCartanReduction = x
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | smul_tprod c f =>
    simp only [mul_smul_comm, map_smul, frameBeads, PiTensorProduct.tprod_mul_tprod,
      cycleTrace_tprod]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun l hl => congrArg μ ?_)
    have hword : ∀ (e : Fin m → ℤ) (l : List (Fin m)),
        listWord l ((fun p => frameBead hv (e p)) * f) =
          frameBead hv (l.map e).sum * listWord l f := by
      intro e l
      induction l with
      | nil => simp [frameBead_zero]
      | cons p l ih =>
        rw [listWord_cons, listWord_cons, ih, Pi.mul_apply, List.map_cons, List.sum_cons,
          add_comm (e p), frameBead_add, ← mul_assoc, mul_assoc _ (listWord l f),
          ← (commute_frameBead hv (e p) (listWord l f)).eq]
        simp only [mul_assoc]
    have hsum : ∀ e : Fin m → ℤ, ∀ p ∈ l, (l.map e).sum = fibreInd S.cmp (S.cmp p) ⬝ᵥ e := by
      intro e p hp
      have hn : l.Nodup := (List.nodup_flatten.1 (isCycleList_cycleList S.perm).nodup).1 l hl
      rw [← List.sum_toFinset _ hn, dotProduct]
      rw [show l.toFinset = Finset.univ.filter fun t => S.cmp t = S.cmp p by
        ext t; simp [S.mem_iff_cmp_eq hl hp], Finset.sum_filter]
      simp only [fibreInd, ite_mul, one_mul, zero_mul]
    obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil
      ((isCycleList_cycleList S.perm).ne_nil l hl)
    rw [hword, hword, hsum e p List.mem_cons_self, hsum e' p List.mem_cons_self, h]

/-- The value at the framings of some framings of the strands. -/
theorem valueAt_eq_value (e : Fin m → ℤ) :
    S.valueAt r hv μ e = S.value r hv μ fun c => fibreInd S.cmp c ⬝ᵥ e :=
  S.valueAt_congr r hv μ fun c => (S.fibreInd_weights (fun c => fibreInd S.cmp c ⬝ᵥ e) c).symm

variable {r hv}

/-- A kink changes a framing by one. -/
theorem exists_kink (hr : IsBraidReduction r hv) (o : Bool) (c : Fin n) :
    ∃ S' : Closed D n m, S'.B = S.B + Matrix.single c c (sgn o) ∧
      ∀ μ h, S'.value r hv μ h = S.value r hv μ (h + Pi.single c (sgn o)) := by
  obtain ⟨p, rfl⟩ := S.surjective c
  refine ⟨{ S with
    W := S.W.comp (r.kinkIn o S.nodup_top (S.mem_top p))
    B := S.B + Matrix.single (S.cmp p) (S.cmp p) (sgn o)
    isSymm := S.isSymm.add (by simp [Matrix.IsSymm])
    two_mul_B := fun c d => ?_ }, rfl, fun μ h => ?_⟩
  · rw [Intertwiner.comp_X, add_mulVec, dotProduct_add, S.two_mul_B]
    simp only [CrossingReduction.kinkIn, Matrix.single_mulVec, dotProduct, Matrix.add_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single p (fun t _ ht => by simp [ht]) (by simp)]
    simp [fibreInd, mul_add]
    split_ifs <;> grind
  · have e : S.valueAt r hv μ (S.weights h + Pi.single p (sgn o)) =
        S.value r hv μ (h + Pi.single (S.cmp p) (sgn o)) :=
      S.valueAt_congr r hv μ fun c => by
        rw [S.fibreInd_weights, dotProduct_add, S.fibreInd_weights, dotProduct_single,
          Pi.add_apply]
        rcases eq_or_ne c (S.cmp p) with rfl | hc
        · simp [fibreInd]
        · simp [fibreInd, hc, hc.symm]
    rw [← e]
    show cycleTrace μ S.perm (closingBeads hv _ * frameBeads hv (S.weights h) *
      (S.W.comp (r.kinkIn o S.nodup_top (S.mem_top p))).ev r.toCartanReduction) = _
    rw [Intertwiner.ev_comp, r.ev_kinkIn, hr.curl_eq, valueAt, frameBeads_add, frameBeads_single,
      ← curlBead_eq_frameBead, ← (commute_single_curlBead hv p o _).eq]
    simp only [mul_assoc]

/-- Framings are changed by kinks. -/
theorem exists_shift (hr : IsBraidReduction r hv) (g : Fin n → ℤ) :
    ∃ S' : Closed D n m, S'.B = S.B + Matrix.diagonal g ∧
      ∀ μ h, S'.value r hv μ h = S.value r hv μ (h + g) := by
  let P : (Fin n → ℤ) → Prop := fun g => ∀ S : Closed D n m, ∃ S' : Closed D n m,
    S'.B = S.B + Matrix.diagonal g ∧ ∀ μ h, S'.value r hv μ h = S.value r hv μ (h + g)
  have h0 : P 0 := fun S => ⟨S, by simp, fun μ h => by simp⟩
  have hadd : ∀ g g', P g → P g' → P (g + g') := fun g g' hg hg' S => by
    obtain ⟨S₁, hB₁, hv₁⟩ := hg S
    obtain ⟨S₂, hB₂, hv₂⟩ := hg' S₁
    refine ⟨S₂, ?_, fun μ h => ?_⟩
    · rw [hB₂, hB₁, add_assoc, Matrix.diagonal_add]
      rfl
    · rw [hv₂, hv₁, add_assoc, add_comm g']
  have hunit : ∀ (o : Bool) (c : Fin n), P (Pi.single c (sgn o)) := fun o c S => by
    obtain ⟨S', hB, hV⟩ := S.exists_kink hr o c
    refine ⟨S', hB.trans ?_, hV⟩
    rw [Matrix.diagonal_single]
  have hz : ∀ (c : Fin n) (z : ℤ), P (Pi.single c z) := fun c z => by
    induction z using Int.induction_on with
    | zero => simpa using h0
    | succ i ih => simpa [Pi.single_add, sgn] using hadd _ _ ih (hunit true c)
    | pred i ih =>
      rw [sub_eq_add_neg, Pi.single_add]
      exact hadd _ _ ih (hunit false c)
  rw [← Finset.univ_sum_single g]
  exact (show P (∑ c, Pi.single c (g c)) from
    Finset.sum_induction _ P hadd h0 fun c _ => hz c (g c)) S

/-- Two adjacent strands at the top exchanged by a conjugation. -/
theorem exists_swap_top (hr : IsBraidReduction r hv) {u w : List (Fin m)} {p₁ p₂ : Fin m}
    (htop : S.top = u ++ p₁ :: p₂ :: w) :
    ∃ S' : Closed D n m, S'.top = u ++ p₂ :: p₁ :: w ∧ S'.B = S.B ∧ S'.perm = S.perm ∧
      S'.cmp = S.cmp ∧ ∀ μ : H →ₗ[k] k, (∀ x y, μ (x * y) = μ (y * x)) → ∀ e,
        S'.valueAt r hv μ e = S.valueAt r hv μ e := by
  obtain ⟨u', b, hbot, hu, hb⟩ := List.map_eq_append_iff.1 (S.map_bot.trans htop)
  obtain ⟨s₁, b, rfl, h₁, hb⟩ := List.map_eq_cons_iff.1 hb
  obtain ⟨s₂, w', rfl, h₂, hw⟩ := List.map_eq_cons_iff.1 hb
  have hs : s₁ ≠ s₂ := fun e => by
    have := S.nodup_bot
    rw [hbot, e] at this
    simpa using (List.nodup_append.1 this).2.1
  have htop' : (u ++ p₂ :: p₁ :: w).Nodup :=
    ((List.Perm.swap p₁ p₂ w).append_left u).nodup_iff.2 (htop ▸ S.nodup_top)
  let f : Intertwiner D (u ++ p₂ :: p₁ :: w) (u' ++ s₂ :: s₁ :: w') :=
    (r.letterIn true hbot rfl S.nodup_bot).comp
      (S.W.comp (r.letterIn false rfl htop htop'))
  refine ⟨{ S with
    top := u ++ p₂ :: p₁ :: w
    bot := u' ++ s₂ :: s₁ :: w'
    nodup_top := htop'
    mem_top := fun p => ((List.Perm.swap p₁ p₂ w).append_left u).mem_iff.2 (htop ▸ S.mem_top p)
    W := f
    map_bot := by simp [hu, h₁, h₂, hw]
    two_mul_B := fun c d => ?_ }, rfl, rfl, rfl, rfl, fun μ hμ e => ?_⟩
  · simp only [f, Intertwiner.comp_X, add_mulVec, dotProduct_add, S.two_mul_B]
    simp only [CrossingReduction.letterIn, fibreInd_crossMatrix, ← h₁, ← h₂, fibreInd, S.cmp_perm,
      sgn, if_true, Bool.false_eq_true, if_false]
    ring
  · show cycleTrace μ S.perm (closingBeads hv _ * frameBeads hv e * f.ev r.toCartanReduction) = _
    simp only [f, Intertwiner.ev_comp, r.ev_letterIn]
    have hp : p₂ ≠ p₁ := by
      rintro rfl
      simpa using (List.nodup_append.1 htop').2.1
    rw [hr.crossing_eq true hs, hr.crossing_eq false hp, valueAt]
    set C := closingBeads hv (Fin m)
    set F := frameBeads hv e
    set E := S.W.ev r.toCartanReduction
    rw [← mul_assoc (C * F), ← mul_assoc (C * F * _), cycleTrace_mul_comm hμ]
    have hren : rename S.perm.symm (letterBeads hv false p₂ p₁) = letterBeads hv false s₂ s₁ := by
      simp only [letterBeads, Bool.false_eq_true, if_false, rename_legs]
      rw [← h₁, ← h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hinv : letterBeads hv false s₂ s₁ * letterBeads hv true s₁ s₂ = 1 := by
      rw [letterBeads, letterBeads, if_neg Bool.false_ne_true, if_pos rfl, ← legs_mul hs]
      have : Canon.BeadCalculus.crossingElement hv false *
          Canon.BeadCalculus.crossingElement hv true = 1 :=
        hv.isUniversalRMatrix.isUnit.unit.inv_mul
      rw [this, legs_one]
    have hC : Commute C (letterBeads hv false s₂ s₁) := by
      rw [letterBeads, if_neg Bool.false_ne_true]
      exact commute_tprod_legs (commute_crossingElement hv _) hs
    rw [hren]
    simp only [← mul_assoc]
    rw [← hC.eq, mul_assoc C _ F,
      ← (commute_frameBeads hv e _).eq, ← mul_assoc C F,
      mul_assoc (C * F) _ (letterBeads hv true _ _),
      hinv, mul_one]

/-- Any order of the strands at the top. -/
theorem exists_top_perm (hr : IsBraidReduction r hv) {l : List (Fin m)} (hl : S.top.Perm l) :
    ∃ S' : Closed D n m, S'.top = l ∧ S'.B = S.B ∧ S'.perm = S.perm ∧ S'.cmp = S.cmp ∧
      ∀ μ : H →ₗ[k] k, (∀ x y, μ (x * y) = μ (y * x)) → ∀ e,
        S'.valueAt r hv μ e = S.valueAt r hv μ e := by
  suffices key : ∀ {a b : List (Fin m)}, a.Perm b → ∀ (u : List (Fin m)) (S : Closed D n m),
      S.top = u ++ a → ∃ S' : Closed D n m, S'.top = u ++ b ∧ S'.B = S.B ∧ S'.perm = S.perm ∧
        S'.cmp = S.cmp ∧ ∀ μ : H →ₗ[k] k, (∀ x y, μ (x * y) = μ (y * x)) → ∀ e,
          S'.valueAt r hv μ e = S.valueAt r hv μ e from key hl [] S rfl
  intro a b hab
  induction hab with
  | nil => exact fun u S hS => ⟨S, hS, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | @cons x a b _ ih =>
    intro u S hS
    obtain ⟨S', h, rest⟩ := ih (u ++ [x]) S (by simpa using hS)
    exact ⟨S', by simpa using h, rest⟩
  | swap x y a => exact fun u S hS => S.exists_swap_top hr hS
  | trans _ _ ih₁ ih₂ =>
    intro u S hS
    obtain ⟨S₁, h₁, hB₁, hp₁, hc₁, hv₁⟩ := ih₁ u S hS
    obtain ⟨S₂, h₂, hB₂, hp₂, hc₂, hv₂⟩ := ih₂ u S₁ h₁
    exact ⟨S₂, h₂, hB₂.trans hB₁, hp₂.trans hp₁, hc₂.trans hc₁,
      fun μ hμ e => (hv₂ μ hμ e).trans (hv₁ μ hμ e)⟩

end Closed

end HenningsSmall
