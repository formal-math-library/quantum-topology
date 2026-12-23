/-
A crossing directly above the marked minimum does not change the homology.
-/
import Canon.Lemmas.BorderedKnot.Invariance.CloseUp
import Canon.Lemmas.BorderedKnot.Invariance.ShortBox
import Canon.Lemmas.BorderedKnot.Invariance.WordAssembly

/-!
# The closing move

No state of a product of rows has an outer interval occupied.  So on the last line the only state
is the middle interval, the crossing directly above the marked minimum has its north corner only,
and the terminal module below it acts as the terminal module above it: the closed up complexes
differ only in the names of their generators.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.avoidsOuter_foldl`: the states of the product of a word.
* `BorderedKnot.hasIsoHomology_closing`: the closing move.
-/

namespace BorderedKnot

open Diagram SliceAlgebra DAOperations Coefficients Finset

attribute [local instance] Classical.propDecidable

/-! ### The states of the products -/

/-- No generator has an outer interval occupied on the line. -/
def AvoidsOuter (A : PartialProduct) : Prop :=
  ∀ g : A.module.Gen, 0 ∉ (A.module.left g).1 ∧ A.points ∉ (A.module.left g).1

variable {m k : ℕ}

/-- Below a crossing the outer intervals stay free. -/
theorem avoidsOuter_lowerState {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) {y : Finset ℕ}
    (h : 0 ∉ y ∧ m ∉ y) (q : Corner) :
    0 ∉ q.lowerState i y ∧ m ∉ q.lowerState i y := by
  cases q <;> simp only [Corner.lowerState, mem_insert, mem_erase] <;>
    refine ⟨?_, ?_⟩ <;> simp [h.1, h.2] <;> omega

/-- Below a maximum the outer intervals stay free. -/
theorem avoidsOuter_below_maximum {c : ℕ} {y : IdemState (m + 2) (k + 1)}
    (hy : IsAllowedBelowMax m c y.1)
    (h : 0 ∉ (aboveMaximum y hy).1 ∧ m ∉ (aboveMaximum y hy).1) :
    0 ∉ y.1 ∧ m + 2 ∉ y.1 := by
  obtain ⟨hc, hcm⟩ := hy.1
  simp only [aboveMaximum, mem_image, mem_erase, not_exists, not_and] at h
  refine ⟨fun h' => h.1 0 ⟨by omega, h'⟩ ?_, fun h' => h.2 (m + 2) ⟨by omega, h'⟩ ?_⟩ <;>
    unfold mergeInterval <;> split_ifs <;> omega

/-- Below a minimum the outer intervals stay free. -/
theorem avoidsOuter_belowMinimum {c : ℕ} {z : IdemState m k} (hz : IsPreferred m c z.1)
    (h : 0 ∉ z.1 ∧ m ∉ z.1) :
    0 ∉ (belowMinimum z hz).1 ∧ m - 2 ∉ (belowMinimum z hz).1 := by
  obtain ⟨⟨hc, hcm⟩, hcz, hor⟩ := hz
  simp only [belowMinimum, mem_image, mem_erase, not_exists, not_and]
  refine ⟨fun a ⟨hne, ha⟩ he => ?_, fun a ⟨hne, ha⟩ he => ?_⟩ <;>
    · have h₀ : a ≠ 0 := fun e => h.1 (e ▸ ha)
      have h₁ : a ≠ m := fun e => h.2 (e ▸ ha)
      have h₂ : a ≠ c := fun e => hcz (e ▸ ha)
      have h₃ : a ≤ m := z.le a ha
      unfold mergeInterval at he
      by_cases hup : c + 1 ∈ z.1
      · rw [if_pos hup] at hne
        have h₄ : c + 1 ≠ m := fun e => h.2 (e ▸ hup)
        split_ifs at he <;> omega
      · rw [if_neg hup] at hne
        have h₄ : c - 1 ≠ 0 := fun e => h.1 (e ▸ hor.resolve_right hup)
        have h₅ : a ≠ c + 1 := fun e => hup (e ▸ ha)
        split_ifs at he <;> omega

/-- One more piece keeps the outer intervals free. -/
theorem AvoidsOuter.addPiece {A : PartialProduct} (h : AvoidsOuter A) (x : Piece) :
    AvoidsOuter (A.addPiece x) := by
  obtain ⟨n, j, S, X, corners, dfd⟩ := A
  simp only [PartialProduct.addPiece, PartialProduct.addRow]
  generalize pieceKind x.row = e
  cases e with
  | id => exact h
  | crossPos =>
    intro p
    have hp : p.1.1.upper = X.left p.1.2 := p.2
    obtain ⟨hi, him⟩ := p.1.1.2.1
    exact avoidsOuter_lowerState hi him
      ((congrArg (fun s : IdemState n j => 0 ∉ s.1 ∧ n ∉ s.1) hp).mpr (h p.1.2)) _
  | crossNeg =>
    intro p
    have hp : p.1.1.upper = X.left p.1.2 := p.2
    obtain ⟨hi, him⟩ := p.1.1.2.1
    exact avoidsOuter_lowerState hi him
      ((congrArg (fun s : IdemState n j => 0 ∉ s.1 ∧ n ∉ s.1) hp).mpr (h p.1.2)) _
  | max =>
    intro p
    have hp : aboveMaximum p.1.1.1 p.1.1.2 = X.left p.1.2 := p.2
    exact avoidsOuter_below_maximum p.1.1.2
      ((congrArg (fun s : IdemState n j => 0 ∉ s.1 ∧ n ∉ s.1) hp).mpr (h p.1.2))
  | min =>
    generalize pieceIndex x.row = c
    intro p
    match c, p with
    | 0, p | 1, p | _ + 2, p =>
      have hp : p.1.1.1 = X.left p.1.2 := p.2
      exact avoidsOuter_belowMinimum p.1.1.2
        ((congrArg (fun s : IdemState n j => 0 ∉ s.1 ∧ n ∉ s.1) hp).mpr (h p.1.2))

/-- The states of the product of a word never occupy an outer interval. -/
theorem avoidsOuter_foldl (w : List Piece) :
    AvoidsOuter (w.foldl PartialProduct.addPiece PartialProduct.start) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro g
    have h : ∀ x : IdemState 0 0, x.1 = ∅ := fun x => Finset.card_eq_zero.1 x.card
    exact ⟨fun e => Finset.notMem_empty 0 ((congrArg (0 ∈ ·) (h g)).mp e),
      fun e => Finset.notMem_empty 0 ((congrArg (0 ∈ ·) (h g)).mp e)⟩
  | append_singleton w x ih =>
    rw [List.foldl_concat]
    exact ih.addPiece x

/-- The middle interval of the last line. -/
def middleState : IdemState 2 1 :=
  ⟨{1}, by simp⟩

/-- The only state of the last line without an outer interval. -/
theorem eq_middleState (x : IdemState 2 1) (h : 0 ∉ x.1 ∧ 2 ∉ x.1) : x = middleState := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 x.card
  have he2 : e ≤ 2 := x.le e (by simp [he])
  rw [he, mem_singleton, mem_singleton] at h
  refine Subtype.ext (he.trans ?_)
  obtain rfl : e = 1 := by omega
  rfl

/-! ### Renamed complexes -/

/-- A renaming of the generators that keeps gradings and differential keeps the homology. -/
theorem hasIsoHomology_of_renaming {C C' : BigradedUVComplex} (e : C.Gen ≃ C'.Gen)
    (hM : ∀ p, C'.maslov (e p) = C.maslov p) (hA : ∀ p, C'.alexander (e p) = C.alexander p)
    (hd : ∀ p c, C'.differential (Finsupp.single (e p) c) =
      Finsupp.domLCongr (R := UVRing) (M := UVRing) e (C.differential (Finsupp.single p c))) :
    HasIsoHomology C C' := by
  let L := Finsupp.domLCongr (R := UVRing) (M := UVRing) e
  have hL : ∀ v, C'.differential (L v) = L (C.differential v) :=
    LinearMap.congr_fun (f := C'.differential ∘ₗ L.toLinearMap)
      (g := L.toLinearMap ∘ₗ C.differential) (Finsupp.lhom_ext fun p c => by simpa [L] using hd p c)
  have key : ∀ {D D' : BigradedUVComplex} (ε : D.Gen ≃ D'.Gen),
      (∀ p, D'.maslov (ε p) = D.maslov p) → (∀ p, D'.alexander (ε p) = D.alexander p) →
        ∀ d s, ∀ v ∈ D.piece d s, Finsupp.domLCongr (R := UVRing) (M := UVRing) ε v ∈
          D'.piece d s := by
    intro D D' ε hM hA d s v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, a, b, hd, hs, rfl⟩ := hw
      exact Submodule.subset_span ⟨ε p, a, b, by rw [hM]; exact hd, by rw [hA]; exact hs, by simp⟩
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul r u _ hu =>
      change (Finsupp.domLCongr (R := UVRing) (M := UVRing) ε).toLinearMap (r • u) ∈ _
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r hu
  refine exists_homologyIso_of_homotopyInverse L.toLinearMap L.symm.toLinearMap 0 0 hL
    (fun v => ?_) (fun v => by simp) (fun v => by simp) (key e hM hA)
    fun d s v hv => ?_
  · apply L.injective
    simp only [LinearEquiv.coe_coe, L.apply_symm_apply]
    rw [← hL, L.apply_symm_apply]
  · have := key e.symm (fun p => by rw [← hM (e.symm p), e.apply_symm_apply])
      (fun p => by rw [← hA (e.symm p), e.apply_symm_apply]) d s v hv
    simpa [L, Finsupp.domLCongr_symm] using this

/-! ### The crossing above the marked minimum -/

variable {S : Finset ℕ}

/-- A pure element with the two points of the last line exchanged, if there is one. -/
noncomputable def exchanged (b : PureElement 2 1 S) :
    SliceAlgebra 2 1 (S.image (Equiv.swap 1 2)) :=
  ofOption (PureElement.ofData middleState middleState (fun t => b.weight (Equiv.swap 1 2 t))
    (b.gens.image (Equiv.swap 1 2)))

/-- The action on an exchanged element is the one on the element. -/
theorem uvActOn_exchanged (hS : S = {1} ∨ S = {2}) (b : PureElement 2 1 S)
    (hl : b.left = middleState) (hr : b.right = middleState)
    (t : {x : IdemState 2 1 // IsTerminalState S x}) (ht : t.1 = middleState)
    (t' : {x : IdemState 2 1 // IsTerminalState (S.image (Equiv.swap 1 2)) x})
    (ht' : t'.1 = middleState) :
    uvActOn (S.image (Equiv.swap 1 2)) t' (exchanged b) t' = uvAct S t b t := by
  have hS' : S.image (Equiv.swap 1 2) = {1} ∨ S.image (Equiv.swap 1 2) = {2} := by
    rcases hS with rfl | rfl <;> simp
  have hup : terminalUp (S.image (Equiv.swap 1 2)) = Equiv.swap 1 2 (terminalUp S) := by
    rcases hS with rfl | rfl <;> simp [terminalUp]
  have hdown : terminalDown (S.image (Equiv.swap 1 2)) = Equiv.swap 1 2 (terminalDown S) := by
    rcases hS with rfl | rfl <;> simp [terminalDown]
  have hone : middleState.1 = {1} := rfl
  simp only [exchanged]
  unfold PureElement.ofData
  by_cases h : b.gens = ∅ ∧ b.weight (terminalUp S) = 0
  · have hall : PureElement.IsAllowed 2 (S.image (Equiv.swap 1 2)) middleState.1 middleState.1
        (fun s => b.weight (Equiv.swap 1 2 s)) (b.gens.image (Equiv.swap 1 2)) := by
      refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_, by simp [h.1],
        not_vanishes_terminal hS' (Or.inl rfl) (Or.inl rfl)
          (by simp [hup, Equiv.swap_apply_self, h.2])⟩
      · simp
      · have := b.parity (Equiv.swap 1 2 s)
        simpa [hl, hr] using this
      · beta_reduce
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact b.support s hs
    rw [dif_pos hall]
    change extend _ (basisElem _) = _
    rw [extend_basisElem, uvAct,
      if_pos ⟨ht'.symm, ht'.symm, by simp [h.1], by simp [hup, h.2]⟩,
      uvAct, if_pos ⟨hl.trans ht.symm, hr.trans ht.symm, h.1, h.2⟩]
    simp [hdown, ht, ht', hone, uvExp]
  · refine Eq.trans ?_ (Eq.symm ?_) (b := 0)
    · split_ifs with hall
      · change extend _ (basisElem _) = _
        rw [extend_basisElem, uvAct, if_neg]
        rintro ⟨-, -, e3, e4⟩
        exact h ⟨Finset.image_eq_empty.1 e3, by simpa [hup] using e4⟩
      · exact map_zero _
    · rw [uvAct, if_neg]
      exact fun e => h ⟨e.2.2.1, e.2.2.2⟩

/-- The north corner over the middle interval. -/
def northMiddle : CrossingState 2 1 1 :=
  ⟨(Corner.north, middleState), ⟨le_rfl, le_rfl⟩, by simp [Corner.Fits, middleState]⟩

/-- The north corner is the only one over the middle interval. -/
theorem eq_northMiddle (g : CrossingState 2 1 1) (h : g.upper = middleState) : g = northMiddle := by
  refine Subtype.ext (Prod.ext ?_ h)
  have hf : g.1.1.Fits 1 middleState.1 := h ▸ g.2.2
  show g.1.1 = Corner.north
  revert hf
  generalize g.1.1 = q
  cases q <;> simp [Corner.Fits, middleState]

/-- The crossing above the minimum on one output of the product above it, at its north corner. -/
theorem positiveCrossing_north (b : PureElement 2 1 S) (hl : b.left = middleState)
    (hr : b.right = middleState) :
    (positiveCrossing 2 1 S 1).op northMiddle [b] northMiddle = exchanged b := by
  have hcomp : DAOperations.Composable northMiddle.upper [b] northMiddle.upper := ⟨hl, hr⟩
  have h₁ : (positiveCrossing 2 1 S 1).op northMiddle [b] northMiddle =
      crossingOne 1 northMiddle b northMiddle := if_pos hcomp
  rw [h₁, crossingOne]
  simp only [show northMiddle.corner = Corner.north from rfl, reduceCtorEq, if_false,
    show crossingMoves (b.weight 1) (b.weight (1 + 1)) Corner.north Corner.north from trivial,
    if_true, crossingOutput, sub_self, Int.zero_ediv, ite_self, add_zero, Finset.sdiff_empty]
  have hmem : ∀ s, s ∈ b.gens.image (Equiv.swap 1 2) ↔ Equiv.swap 1 2 s ∈ b.gens := fun s => by
    rw [mem_image]
    exact ⟨fun ⟨a, ha, e⟩ => by rwa [← e, Equiv.swap_apply_self],
      fun h => ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩
  rw [pureOf, if_pos fun s => ?_]
  · unfold exchanged
    refine congrArg ofOption ?_
    refine congrArg (fun W => PureElement.ofData middleState middleState W _) (funext fun s => ?_)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, PureElement.totalWeight, hmem]
    split_ifs <;> omega
  · simp only [show (1 : ℕ) + 1 = 2 from rfl, PureElement.totalWeight, hmem]
    split_ifs <;> omega

/-- The opposite of an exchanged element. -/
theorem opposite_exchanged (b : PureElement 2 1 S) : opposite (exchanged b) = exchanged b := by
  unfold exchanged
  unfold PureElement.ofData
  split_ifs with h
  · change opposite (basisElem _) = basisElem _
    rw [opposite, extend_basisElem]
    rfl
  · exact map_zero _

/-- Linear extensions agree on an element when the maps agree on its terms. -/
theorem extend_congr_of_coeff {m k : ℕ} {S : Finset ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {f g : PureElement m k S → V} (a : SliceAlgebra m k S)
    (h : ∀ b, coeff a b ≠ 0 → f b = g b) : extend f a = extend g a := by
  refine (Finsupp.linearCombination_apply _ _).trans
    ((Finsupp.sum_congr fun b hb => ?_).trans (Finsupp.linearCombination_apply _ _).symm)
  exact congrArg _ (h b (Finsupp.mem_support_iff.1 hb))

/-- A bimodule of the exchange of the two points of the last line that acts at its only generator
over the middle interval by exchanging keeps the homology of the closed up complex. -/
theorem hasIsoHomology_closeUp_box (hS : S = {1} ∨ S = {2})
    (P : DAOperations 2 1 (S.image (Equiv.swap 1 2)) 2 1 S) (g₀ : P.Gen)
    (hright : P.right g₀ = middleState) (hleft : P.left g₀ = middleState)
    (honly : ∀ g, P.right g = middleState → g = g₀)
    (hM : P.maslov g₀ = 0) (hA : P.alexander g₀ = 0)
    (hlong : ∀ g as g', 2 < as.length → P.op g as g' = 0)
    (hnone : P.op g₀ [] g₀ = 0) (htwo : ∀ b b', P.op g₀ [b, b'] g₀ = 0)
    (hone : ∀ b : PureElement 2 1 S, b.left = middleState → b.right = middleState →
      P.op g₀ [b] g₀ = exchanged b)
    (X : DAOperations 2 1 S 0 0 ∅) (hX : X.IsDABimodule)
    (hstate : ∀ x, X.left x = middleState) :
    HasIsoHomology (closeUpUV X) (closeUpUV (P.box X)) := by
  let t₀ : {x : IdemState 2 1 // IsTerminalState (S.image (Equiv.swap 1 2)) x} :=
    ⟨middleState, Or.inl rfl⟩
  let u₀ : {x : IdemState 2 1 // IsTerminalState S x} := ⟨middleState, Or.inl rfl⟩
  let e : (closeUpUV X).Gen ≃ (closeUpUV (P.box X)).Gen :=
    { toFun := fun p => ⟨(t₀, ⟨(g₀, p.1.2), hright.trans (hstate _).symm⟩), hleft.symm⟩
      invFun := fun q => ⟨(u₀, q.1.2.1.2), (hstate _).symm⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (p.2.trans (hstate _)).symm) rfl)
      right_inv := fun q => by
        have hg : q.1.2.1.1 = g₀ := honly _ (q.1.2.2.trans (hstate _))
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext (Prod.ext hg.symm rfl)))
        show middleState = q.1.1.1
        exact hleft.symm.trans ((congrArg P.left hg).symm.trans q.2.symm) }
  have hu : ∀ p : (closeUpUV X).Gen, p.1.1.1 = middleState := fun p => p.2.trans (hstate _)
  refine hasIsoHomology_of_renaming e (fun p => ?_) (fun p => ?_) fun p c => ?_
  · change 0 + (P.maslov g₀ + X.maslov p.1.2) = 0 + X.maslov p.1.2
    rw [hM, zero_add]
  · change uvAlexander (S.image (Equiv.swap 1 2)) t₀ + (P.alexander g₀ + X.alexander p.1.2) =
      uvAlexander S p.1.1 + X.alexander p.1.2
    simp [uvAlexander, t₀, hA, hu p, middleState]
  · rw [closeUpUV_differential, closeUpUV_differential, closeMap_single, closeMap_single,
      map_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.domLCongr_single]
    congr 2
    change uvActOn _ t₀ ((P.box X).op ⟨(g₀, p.1.2), _⟩ [] ⟨(g₀, q.1.2), _⟩) t₀ = _
    refine (congrArg (fun a => uvActOn _ t₀ a t₀) (box_op_of_length_two hlong _ _ _)).trans ?_
    have hzero : ∀ a : SliceAlgebra 2 1 S, ∀ z : X.Gen, extend (fun b => extend
        (fun b' => P.op g₀ [b, b'] g₀) (X.op z [] q.1.2)) a = 0 := fun a z =>
      LinearMap.congr_fun (g := 0) (ext_basisElem fun b => by
        rw [extend_basisElem]
        exact LinearMap.congr_fun (g := 0) (ext_basisElem fun b' => by
          rw [extend_basisElem]
          exact htwo b b') _) a
    simp only [hnone, ite_self, zero_add, splitSum, hzero, Finset.sum_const_zero, add_zero,
      uvActOn]
    refine (LinearMap.congr_fun
      (f := (extend fun r => uvAct (S.image (Equiv.swap 1 2)) t₀ r t₀).comp
        (extend fun b => P.op g₀ [b] g₀))
      (g := extend fun b => extend
        (fun r => uvAct (S.image (Equiv.swap 1 2)) t₀ r t₀) (P.op g₀ [b] g₀))
      (ext_basisElem fun b => by rw [LinearMap.comp_apply, extend_basisElem, extend_basisElem])
      _).trans ?_
    refine extend_congr_of_coeff _ fun b hb => ?_
    obtain ⟨hl, hr⟩ := hX.outgoing _ _ _ b hb
    rw [hone b (hl.trans (hstate _)) (hr.trans (hstate _)),
      show p.1.1 = u₀ from Subtype.ext (hu p), show q.1.1 = u₀ from Subtype.ext (hu q)]
    exact uvActOn_exchanged hS b (hl.trans (hstate _)) (hr.trans (hstate _)) u₀ rfl t₀ rfl

/-- The box product with such a bimodule keeps the homology of the complex over `F[v ^ 2]`. -/
theorem hasIsoHomology_restrict_box (hS : S = {1} ∨ S = {2})
    (P : DAOperations 2 1 (S.image (Equiv.swap 1 2)) 2 1 S) (g₀ : P.Gen)
    (hright : P.right g₀ = middleState) (hleft : P.left g₀ = middleState)
    (honly : ∀ g, P.right g = middleState → g = g₀)
    (hM : P.maslov g₀ = 0) (hA : P.alexander g₀ = 0)
    (hlong : ∀ g as g', 2 < as.length → P.op g as g' = 0)
    (hnone : P.op g₀ [] g₀ = 0) (htwo : ∀ b b', P.op g₀ [b, b'] g₀ = 0)
    (hone : ∀ b : PureElement 2 1 S, b.left = middleState → b.right = middleState →
      P.op g₀ [b] g₀ = exchanged b)
    (X : DAOperations 2 1 S 0 0 ∅) (hX : X.IsDABimodule)
    (hstate : ∀ x, X.left x = middleState) (hS' : S.image (Equiv.swap 1 2) = {1} ∨
      S.image (Equiv.swap 1 2) = {2}) :
    HasIsoHomology (closeUp hS X).restrictToSquare.extendScalars
      (closeUp hS' (P.box X)).restrictToSquare.extendScalars := by
  rw [closeUpUV_eq hS X fun x => congrArg Subtype.val (hstate x),
    closeUpUV_eq hS' (P.box X) fun p => congrArg Subtype.val
      ((congrArg P.left (honly _ (p.2.trans (hstate _)))).trans hleft)]
  exact hasIsoHomology_closeUp_box hS P g₀ hright hleft honly hM hA hlong hnone htwo hone X hX
    hstate

/-- **The closing move keeps the homology.** -/
theorem hasIsoHomology_closing (w : List Piece) (p : Bool) (hw : IsMarkedWord w)
    (hfree : IsCircleFree id w) :
    HasIsoHomology
      (w.foldl PartialProduct.addPiece
        PartialProduct.start).close.1.restrictToSquare.extendScalars
      ((w ++ [Piece.crossing p 1]).foldl PartialProduct.addPiece
        PartialProduct.start).close.1.restrictToSquare.extendScalars := by
  obtain ⟨a, ha⟩ := hw
  have hA := (wordAssembled_start id).foldl ha hfree
  have havoid := avoidsOuter_foldl w
  rw [List.foldl_concat]
  generalize w.foldl PartialProduct.addPiece PartialProduct.start = A at hA havoid
  obtain ⟨n, j, S, X, corners, dfd⟩ := A
  obtain ⟨-, hn, hS, hj, hX, -⟩ := hA
  dsimp only at hn hS hj hX
  simp only [List.length_cons, List.length_nil] at hn hj
  obtain rfl : n = 2 := hn
  obtain rfl : j = 1 := by omega
  have hS' : S = {1} ∨ S = {2} := by
    rw [hS]
    cases a <;> decide
  have hstate : ∀ x, X.left x = middleState := fun x => eq_middleState _ (havoid x)
  have hS'' : S.image (Equiv.swap 1 2) = {1} ∨ S.image (Equiv.swap 1 2) = {2} := by
    rcases hS' with rfl | rfl <;> simp
  cases p
  · change HasIsoHomology _
      (PartialProduct.addPiece _
        (Elementary.crossNeg, 1, false)).close.1.restrictToSquare.extendScalars
    have hid : Elementary.crossNeg ≠ Elementary.id := by simp
    simp only [PartialProduct.addPiece, PartialProduct.addRow,
      MarkedSlicedDiagram.pieceKind_row hid]
    have hi := MarkedSlicedDiagram.pieceIndex_row hid (le_refl 1) false
    generalize pieceIndex (Piece.row (Elementary.crossNeg, 1, false)) = i at hi ⊢
    subst hi
    simp only [PartialProduct.addNegative, PartialProduct.addCrossing]
    erw [PartialProduct.close_eq hS', PartialProduct.close_eq hS'']
    refine hasIsoHomology_restrict_box hS' (negativeCrossing 2 1 S 1) northMiddle rfl rfl
      (fun g h => eq_northMiddle g h) ?_ ?_ (fun g as g' h => ?_) ?_ (fun b b' => ?_)
      (fun b hl hr => ?_) X hX hstate hS''
    · rcases hS' with rfl | rfl <;> simp [negativeCrossing, Corner.maslov,
        Corner.betweenOutgoing, northMiddle, CrossingState.corner]
    · rcases hS' with rfl | rfl <;> simp [negativeCrossing, Corner.alexander, Corner.grading,
        northMiddle, CrossingState.corner]
    · exact (congrArg opposite (positiveCrossing_op_long (m := 2) (k := 1) (S := S) g' g _
        (by simpa using h))).trans (map_zero _)
    · simp [negativeCrossing, positiveCrossing, northMiddle, CrossingState.corner]
    · simp [negativeCrossing, positiveCrossing, crossingTwo, northMiddle, CrossingState.corner]
    · show opposite ((positiveCrossing 2 1 S 1).op northMiddle
        ([b].reverse.map PureElement.opposite) northMiddle) = exchanged b
      simp only [List.reverse_singleton, List.map_singleton]
      rw [positiveCrossing_north b.opposite hr hl, opposite_exchanged]
      rfl
  · change HasIsoHomology _
      (PartialProduct.addPiece _
        (Elementary.crossPos, 1, false)).close.1.restrictToSquare.extendScalars
    have hid : Elementary.crossPos ≠ Elementary.id := by simp
    simp only [PartialProduct.addPiece, PartialProduct.addRow,
      MarkedSlicedDiagram.pieceKind_row hid]
    have hi := MarkedSlicedDiagram.pieceIndex_row hid (le_refl 1) false
    generalize pieceIndex (Piece.row (Elementary.crossPos, 1, false)) = i at hi ⊢
    subst hi
    simp only [PartialProduct.addPositive, PartialProduct.addCrossing]
    erw [PartialProduct.close_eq hS', PartialProduct.close_eq hS'']
    refine hasIsoHomology_restrict_box hS' (positiveCrossing 2 1 S 1) northMiddle rfl rfl
      (fun g h => eq_northMiddle g h) ?_ ?_ (fun g as g' h => positiveCrossing_op_long g g' as h)
      ?_ (fun b b' => ?_) positiveCrossing_north X hX hstate hS''
    · rcases hS' with rfl | rfl <;> simp [positiveCrossing, Corner.maslov,
        Corner.betweenOutgoing, northMiddle, CrossingState.corner]
    · rcases hS' with rfl | rfl <;> simp [positiveCrossing, Corner.alexander, Corner.grading,
        northMiddle, CrossingState.corner]
    · simp [positiveCrossing, northMiddle, CrossingState.corner]
    · simp [positiveCrossing, crossingTwo, northMiddle, CrossingState.corner]

end BorderedKnot
