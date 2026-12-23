/-
Colourings of tangle diagrams by involutions, and those of rational tangles.
-/
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Montesinos.Colouring
import Canon.Diagram.RationalTangle
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.RationalLoops
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Group

/-!
# Colourings of rational tangles

A colouring of a tangle diagram gives each dart and each end an involution; arcs and upper strands
keep it, and the upper colour conjugates the lower one.  On the rational tangle of a continued
fraction of value `p/q` every colouring is `y ↦ wⁿ⁽ʸ⁾ x` for one integer function `n` of the points,
which is `0, q, q - p, -p` at the ends SW, NW, NE, SE, one involution `x` and one element `w` that
`x` inverts.  So the products of the colours at the two left and at the two right ends agree, say
`h = wᵠ`, and `(NW · NE)ᵠ = hᵖ`; conversely such colours of the ends extend, in only one way.

## Main definitions

* `Diagram.IsCrossingColours`, `Diagram.IsTangleColouring`
* `Diagram.IsPattern`: the integer function of a tangle with the universal property.

## Main results

* `Diagram.exists_isPattern_rationalTangle`
* `Diagram.IsPattern.colours_spec`: what the colours at the ends satisfy, and what they determine.
* `Diagram.IsPattern.exists_colouring`: colours at the ends with these relations extend.
-/

noncomputable section

namespace Diagram

open Sum (inl inr)
open Canon (InvolutionClass)

/-! ### Cutting pairs -/

section Detach

variable {α β : Type*} [DecidableEq α] {e : α → α} {a b : α}

/-- A function constant on the pairs and equal at two points is constant on the pairs after these
points are cut out. -/
theorem apply_detach_eq {f : α → β} (h2 : ∀ x, e (e x) = x) (hf : ∀ x, f (e x) = f x)
    (hab : f a = f b) (x : α) : f (detach e a b x) = f x := by
  have hswap : ∀ y, f (Equiv.swap a (e b) y) = f y := fun y => by
    rcases eq_or_ne y a with rfl | ha
    · rw [Equiv.swap_apply_left, hf, hab]
    · rcases eq_or_ne y (e b) with rfl | hb
      · rw [Equiv.swap_apply_right, hf, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have := detach_detach h2 a b x
  simp only [detach] at this ⊢
  rw [hswap, hf, hswap]

/-- A function constant on the pairs left by a cut comes from one that is constant on the old
pairs and equal at the two points, with the same values elsewhere. -/
theorem exists_extend_of_detach (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hab : a ≠ b)
    {f : α → β} (hf : ∀ x, f (detach e a b x) = f x) :
    ∃ g : α → β, (∀ x, g (e x) = g x) ∧ g a = g b ∧ (∀ x, x ≠ a → x ≠ b → g x = f x) ∧
      ∀ x, g x ∈ Set.range f := by
  refine ⟨f ∘ threadPair e a b, fun x => ?_, ?_, fun x ha hb => ?_, fun x => ⟨_, rfl⟩⟩
  · simp only [Function.comp_apply, ← detach_threadPair h2 h hab, hf]
  · simp only [Function.comp_apply, ← detach_threadPair_pair h2 h hab, hf]
  · simp only [Function.comp_apply, threadPair_of_ne ha hb]

end Detach

variable {G : Type*} [Group G]

/-- The colours at a crossing whose strand through the darts `1` and `3` is the upper one exactly
when `b` is true: the upper strand keeps its colour, which conjugates the lower one. -/
def IsCrossingColours (b : Bool) (f : ZMod 4 → G) : Prop :=
  f (3 + if b then 0 else 1) = f (1 + if b then 0 else 1) ∧
    f (2 + if b then 0 else 1) =
      f (1 + if b then 0 else 1) * f (if b then 0 else 1) * f (1 + if b then 0 else 1)

/-- The same rule for exponents. -/
def IsCrossingExponents (b : Bool) (f : ZMod 4 → ℤ) : Prop :=
  f (3 + if b then 0 else 1) = f (1 + if b then 0 else 1) ∧
    f (2 + if b then 0 else 1) =
      2 * f (1 + if b then 0 else 1) - f (if b then 0 else 1)

/-- A colouring of the darts and ends of a tangle diagram by a set of involutions. -/
structure IsTangleColouring (M : InvolutionClass G) (T : TangleB.PD 2 2)
    (c : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G) : Prop where
  mem : ∀ x, c x ∈ M.carrier
  edge : ∀ x, c (T.edge x) = c x
  crossing : ∀ k, IsCrossingColours (T.oddOver k) fun i => c (inl (k, i))

/-- An integer function on the points of a tangle diagram with values `0, q, q - p, -p` at SW, NW,
NE, SE that obeys the linear colouring rules and through which every colouring by involutions
factors. -/
structure IsPattern (T : TangleB.PD 2 2) (pq : ℤ × ℤ)
    (N : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℤ) : Prop where
  coprime : IsCoprime pq.1 pq.2
  sw : N (inr endSW) = 0
  nw : N (inr endNW) = pq.2
  ne : N (inr endNE) = pq.2 - pq.1
  se : N (inr endSE) = -pq.1
  edge : ∀ x, N (T.edge x) = N x
  crossing : ∀ k, IsCrossingExponents (T.oddOver k) fun i => N (inl (k, i))
  universal : ∀ {H : Type} [Group H] (M : InvolutionClass H) c, IsTangleColouring M T c →
    ∃ x w : H, x * x = 1 ∧ x * w * x = w⁻¹ ∧ ∀ y, c y = w ^ N y * x

/-! ### Dihedral arithmetic -/

section Dihedral

variable {x w : G}

/-- An involution that inverts `w` inverts its powers. -/
theorem mul_zpow_of_inverts (hx : x * x = 1) (hw : x * w * x = w⁻¹) (k : ℤ) :
    x * w ^ k = w ^ (-k) * x := by
  have h : SemiconjBy x w w⁻¹ := by
    show x * w = w⁻¹ * x
    rw [← hw, mul_assoc, hx, mul_one]
  have h' := h.zpow_right k
  rwa [inv_zpow', SemiconjBy] at h'

/-- One reflection conjugated by another. -/
theorem reflection_conj (hx : x * x = 1) (hw : x * w * x = w⁻¹) (a b : ℤ) :
    w ^ a * x * (w ^ b * x) * (w ^ a * x) = w ^ (2 * a - b) * x := by
  calc w ^ a * x * (w ^ b * x) * (w ^ a * x)
      = w ^ a * (x * w ^ b) * (x * w ^ a) * x := by simp only [mul_assoc]
    _ = w ^ a * w ^ (-b) * (x * x) * (w ^ a) * x := by
        rw [mul_zpow_of_inverts hx hw b, mul_zpow_of_inverts hx hw a,
          show x * x = 1 from hx]
        have := mul_zpow_of_inverts hx hw (-a)
        rw [neg_neg] at this
        calc w ^ a * (w ^ (-b) * x) * (w ^ (-a) * x) * x
            = w ^ a * w ^ (-b) * (x * w ^ (-a)) * (x * x) := by simp only [mul_assoc]
          _ = w ^ a * w ^ (-b) * 1 * w ^ a * x := by
            rw [this, hx, mul_one, mul_one, ← mul_assoc]
    _ = w ^ (2 * a - b) * x := by
        rw [hx, mul_one, ← zpow_add, ← zpow_add]
        ring_nf

/-- A class of involutions with `x` and `w x` has all `wᵏ x`. -/
theorem reflection_mem (M : InvolutionClass G) (hx : x ∈ M.carrier) (hwx : w * x ∈ M.carrier)
    (k : ℤ) : x * w * x = w⁻¹ ∧ w ^ k * x ∈ M.carrier := by
  have h1 : x * x = 1 := M.mul_self x hx
  have h2 : x * w * x = w⁻¹ := by
    refine (eq_inv_of_mul_eq_one_left ?_)
    have := M.mul_self _ hwx
    calc x * w * x * w = x * (w * x * (w * x)) * x := by
          simp only [mul_assoc, h1, mul_one]
      _ = 1 := by rw [this, mul_one, h1]
  refine ⟨h2, ?_⟩
  have hc : ∀ m i : ℤ, w ^ m * (w ^ i * x) * (w ^ m)⁻¹ = w ^ (2 * m + i) * x := fun m i => by
    rw [← zpow_neg, mul_assoc, mul_assoc, mul_zpow_of_inverts h1 h2 (-m), neg_neg,
      ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]
    ring_nf
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := M.conj_mem (w ^ (0 : ℤ) * x) (by simpa using hx) (w ^ m)
    rwa [hc, add_zero] at this
  · have := M.conj_mem (w ^ (1 : ℤ) * x) (by simpa using hwx) (w ^ m)
    rwa [hc] at this

/-- A class of involutions with some `wᵏ x` of odd `k`, and `x`, has `w x`. -/
theorem reflection_mem_of_odd (M : InvolutionClass G) (hx : x ∈ M.carrier)
    (hw : x * w * x = w⁻¹) {k : ℤ} (hk : Odd k) (hkx : w ^ k * x ∈ M.carrier) :
    w * x ∈ M.carrier := by
  obtain ⟨m, rfl⟩ := hk
  have h1 : x * x = 1 := M.mul_self x hx
  have := M.conj_mem _ hkx (w ^ (-m))
  rw [← zpow_neg, neg_neg, mul_assoc, mul_assoc, mul_zpow_of_inverts h1 hw m, ← mul_assoc,
    ← mul_assoc, ← zpow_add, ← zpow_add] at this
  ring_nf at this
  simpa using this

/-- Linear rules on exponents give the rule on colours. -/
theorem IsCrossingExponents.isCrossingColours {b : Bool} {f : ZMod 4 → ℤ}
    (hf : IsCrossingExponents b f) (hx : x * x = 1) (hw : x * w * x = w⁻¹) :
    IsCrossingColours b fun i => w ^ f i * x :=
  ⟨by simp only [hf.1], by simp only [hf.2, reflection_conj hx hw]⟩

end Dihedral

/-! ### One crossing more -/

section Add

variable {T : TangleB.PD 2 2} {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i}
  {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool}
  {hP : TangleB.PD.IsPlanar
    (detach (detach (extendEdge T.edge κ) (inr b₁) (inl (Fin.last _, i₁)))
      (inr b₂) (inl (Fin.last _, i₂)))}

/-- The last crossing has the given kind, the others keep theirs. -/
theorem oddOver_addCrossing (k : Fin T.numCrossings) :
    (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).oddOver (Fin.last _) = pos ∧
      (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).oddOver k.castSucc = T.oddOver k := by
  simp [addCrossing]

/-- A function on the points of a diagram and one on the darts of a new crossing, fitting at the
ends at which it is added, give a function on the new points that is constant on arcs. -/
theorem exists_extend_addCrossing {β : Type*} (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hall : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    {c : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → β} (hc : ∀ x, c (T.edge x) = c x)
    {f : ZMod 4 → β} (h₁ : f (κ i₁) = c (inr b₁)) (h₂ : f (κ i₂) = c (inr b₂)) :
    ∃ c' : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → β,
      (∀ k i, c' (inl (Fin.castSucc k, i)) = c (inl (k, i))) ∧
      (∀ i, c' (inl (Fin.last _, i)) = f i) ∧ c' (inr b₁) = f i₁ ∧ c' (inr b₂) = f i₂ ∧
      (∀ z, z ≠ b₁ → z ≠ b₂ → c' (inr z) = c (inr z)) ∧
      ∀ x, c' ((addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge x) = c' x := by
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  let c' : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → β :=
    Sum.elim (fun d => if h : d.1.val < T.numCrossings then c (inl (⟨d.1.val, h⟩, d.2)) else f d.2)
      fun z => if z = b₁ then f i₁ else if z = b₂ then f i₂ else c (inr z)
  have hs : ∀ k i, c' (inl (Fin.castSucc k, i)) = c (inl (k, i)) := fun k i => by simp [c']
  have hl : ∀ i, c' (inl (Fin.last _, i)) = f i := fun i => by simp [c']
  have he : ∀ z, z ≠ b₁ → z ≠ b₂ → c' (inr z) = c (inr z) := fun z u v => by simp [c', u, v]
  have e₁ : c' (inr b₁) = f i₁ := by simp [c']
  have e₂ : c' (inr b₂) = f i₂ := by simp [c', hb.symm]
  refine ⟨c', hs, hl, e₁, e₂, he, ?_⟩
  have hK' : ∀ z, c' (K z) = c z := by
    rintro (⟨k, i⟩ | z)
    · rw [hKslot, hs]
    · rcases eq_or_ne z b₁ with rfl | u
      · rw [hKb₁, hl, h₁]
      · rcases eq_or_ne z b₂ with rfl | v
        · rw [hKb₂, hl, h₂]
        · rw [hKend z u v, he z u v]
  have hKD : ∀ z, c' (D.edge (K z)) = c' (K z) := fun z => by
    rw [show D.edge (K z) = K (T.edge z) from hK z, hK', hK', hc]
  have hd₁ : D.edge (inr b₁) = inl (Fin.last _, i₁) :=
    (congrArg D.edge hD₁.symm).trans (D.edge_edge _)
  have hd₂ : D.edge (inr b₂) = inl (Fin.last _, i₂) :=
    (congrArg D.edge hD₂.symm).trans (D.edge_edge _)
  rintro (⟨k, i⟩ | z)
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · have := hKD (inl (k', i))
      rwa [hKslot] at this
    · rcases hall i with rfl | rfl | rfl | rfl
      · exact (congrArg c' hD₁).trans (e₁.trans (hl _).symm)
      · exact (congrArg c' hD₂).trans (e₂.trans (hl _).symm)
      · have := hKD (inr b₁)
        rwa [hKb₁] at this
      · have := hKD (inr b₂)
        rwa [hKb₂] at this
  · rcases eq_or_ne z b₁ with rfl | u
    · exact (congrArg c' hd₁).trans ((hl _).trans e₁.symm)
    · rcases eq_or_ne z b₂ with rfl | v
      · exact (congrArg c' hd₂).trans ((hl _).trans e₂.symm)
      · have := hKD (inr z)
        rwa [hKend z u v] at this

/-- A colouring of a diagram with one crossing more gives one of the diagram without it. -/
theorem IsTangleColouring.exists_of_addCrossing {M : InvolutionClass G} (hb : b₁ ≠ b₂)
    (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    {c' : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G}
    (hc' : IsTangleColouring M (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) c') :
    ∃ c, IsTangleColouring M T c ∧ (∀ k i, c' (inl (Fin.castSucc k, i)) = c (inl (k, i))) ∧
      c (inr b₁) = c' (inl (Fin.last _, κ i₁)) ∧ c (inr b₂) = c' (inl (Fin.last _, κ i₂)) ∧
      (∀ z, z ≠ b₁ → z ≠ b₂ → c' (inr z) = c (inr z)) ∧
      c' (inr b₁) = c' (inl (Fin.last _, i₁)) ∧ c' (inr b₂) = c' (inl (Fin.last _, i₂)) ∧
      IsCrossingColours pos fun i => c' (inl (Fin.last _, i)) := by
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  refine ⟨c' ∘ K, ⟨fun z => hc'.mem _, fun z => ?_, fun k => ?_⟩, fun k i => ?_, ?_, ?_,
    fun z u v => ?_, ?_, ?_, ?_⟩
  · exact (congrArg c' (hK z)).symm.trans (hc'.edge (K z))
  · have := hc'.crossing k.castSucc
    rw [(oddOver_addCrossing (b₁ := b₁) (b₂ := b₂) (pos := pos) k).2] at this
    simp only [Function.comp_def, hKslot]
    exact this
  · exact (congrArg c' (hKslot k i)).symm
  · exact congrArg c' hKb₁
  · exact congrArg c' hKb₂
  · exact (congrArg c' (hKend z u v)).symm
  · exact (congrArg c' hD₁.symm).trans (hc'.edge _)
  · exact (congrArg c' hD₂.symm).trans (hc'.edge _)
  · have := hc'.crossing (Fin.last _)
    simpa [addCrossing] using this

end Add

/-! ### The patterns -/

/-- Twisting the two right ends adds the denominator to the numerator, with the sign of the
crossing. -/
theorem IsPattern.exists_hTwist {T : TangleB.PD 2 2} {p q : ℤ}
    {N : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℤ} (hN : IsPattern T (p, q) N)
    (pos : Bool) :
    ∃ N', IsPattern (hTwist pos T) (p + (if pos then 1 else -1) * q, q) N' := by
  let f : ZMod 4 → ℤ := if pos then ![q - p, -p, -p - q, -p] else ![q - p, -p, q - p, 2 * q - p]
  have hf : IsCrossingExponents pos f ∧ f 0 = q - p ∧ f 1 = -p ∧
      f 3 = q - (p + (if pos then 1 else -1) * q) ∧ f 2 = -(p + (if pos then 1 else -1) * q) := by
    cases pos
    · refine ⟨⟨?_, ?_⟩, rfl, rfl, ?_, ?_⟩
      · show f 0 = f 2; rfl
      · show f 3 = 2 * f 2 - f 1; show 2 * q - p = 2 * (q - p) - -p; ring
      · show 2 * q - p = _; simp; ring
      · show q - p = _; simp; ring
    · refine ⟨⟨rfl, ?_⟩, rfl, rfl, ?_, ?_⟩
      · show -p - q = 2 * -p - (q - p); ring
      · show -p = _; simp
      · show -p - q = _; simp; ring
  obtain ⟨hfc, f0, f1, f3, f2⟩ := hf
  obtain ⟨N', hs, hl, e₁, e₂, he, hedge⟩ := exists_extend_addCrossing (T := T)
    (κ := fun i => 3 - i) (hκ := by decide) (hκ' := by decide) (b₁ := endNE) (b₂ := endSE)
    (i₁ := 3) (i₂ := 2) (pos := pos)
    (hP := isPlanar_detach_detach_extendEdge_right T.edge_edge T.edge_ne T.planar)
    (by decide) (by decide) (by decide) (by decide) hN.edge (f := f)
    (f0.trans hN.ne.symm) (f1.trans hN.se.symm)
  refine ⟨N', ⟨hN.coprime.add_mul_right_left _, ?_, ?_, ?_, ?_, hedge, fun k => ?_, ?_⟩⟩
  · exact (he _ (by decide) (by decide)).trans hN.sw
  · exact (he _ (by decide) (by decide)).trans hN.nw
  · exact e₁.trans f3
  · exact e₂.trans f2
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · simpa [hTwist, addCrossing, hs] using hN.crossing k'
    · simpa [hTwist, addCrossing, hl] using hfc
  intro H _ M c' hc'
  obtain ⟨c, hc, hcs, hcb₁, hcb₂, hce, hn₁, hn₂, hX⟩ :=
    IsTangleColouring.exists_of_addCrossing (by decide) (by decide) (by decide) hc'
  obtain ⟨x, w, hx, hw, hcw⟩ := hN.universal M c hc
  refine ⟨x, w, hx, hw, ?_⟩
  have k0 : c' (inl (Fin.last _, (0 : ZMod 4))) = w ^ f 0 * x := by
    rw [f0, ← hN.ne, ← hcw]; exact hcb₁.symm
  have k1 : c' (inl (Fin.last _, (1 : ZMod 4))) = w ^ f 1 * x := by
    rw [f1, ← hN.se, ← hcw]; exact hcb₂.symm
  have hX' := hfc.isCrossingColours hx hw
  have klast : ∀ i, c' (inl (Fin.last _, i)) = w ^ f i * x := by
    have hall : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    cases pos
    · have k2 : c' (inl (Fin.last _, (2 : ZMod 4))) = w ^ f 2 * x :=
        (hX.1.symm.trans k0).trans hX'.1
      have k3 : c' (inl (Fin.last _, (3 : ZMod 4))) = w ^ f 3 * x := by
        refine hX.2.trans (Eq.trans ?_ hX'.2.symm)
        exact congrArg₂ (fun a b => a * b * a) k2 k1
      intro i
      rcases hall i with rfl | rfl | rfl | rfl
      exacts [k0, k1, k2, k3]
    · have k3 : c' (inl (Fin.last _, (3 : ZMod 4))) = w ^ f 3 * x :=
        (hX.1.trans k1).trans hX'.1.symm
      have k2 : c' (inl (Fin.last _, (2 : ZMod 4))) = w ^ f 2 * x := by
        refine hX.2.trans (Eq.trans ?_ hX'.2.symm)
        exact congrArg₂ (fun a b => a * b * a) k1 k0
      intro i
      rcases hall i with rfl | rfl | rfl | rfl
      exacts [k0, k1, k2, k3]
  rintro (⟨k, i⟩ | z)
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · exact ((hcs k' i).trans (hcw _)).trans (congrArg (w ^ · * x) (hs k' i).symm)
    · exact (klast i).trans (congrArg (w ^ · * x) (hl i).symm)
  · rcases eq_or_ne z endNE with rfl | u
    · exact (hn₁.trans (klast _)).trans (congrArg (w ^ · * x) e₁.symm)
    · rcases eq_or_ne z endSE with rfl | v
      · exact (hn₂.trans (klast _)).trans (congrArg (w ^ · * x) e₂.symm)
      · exact ((hce z u v).trans (hcw _)).trans (congrArg (w ^ · * x) (he z u v).symm)

/-- Twisting the two top ends adds the numerator to the denominator, with the sign of the
crossing. -/
theorem IsPattern.exists_vTwist {T : TangleB.PD 2 2} {p q : ℤ}
    {N : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℤ} (hN : IsPattern T (p, q) N)
    (pos : Bool) :
    ∃ N', IsPattern (vTwist pos T) (p, q + (if pos then 1 else -1) * p) N' := by
  let f : ZMod 4 → ℤ := if pos then ![q + p, q, q - p, q] else ![q - p, q, q - p, q - 2 * p]
  have hf : IsCrossingExponents pos f ∧ f 1 = q ∧ f 2 = q - p ∧
      f 0 = q + (if pos then 1 else -1) * p ∧ f 3 = q + (if pos then 1 else -1) * p - p := by
    cases pos
    · refine ⟨⟨?_, ?_⟩, rfl, rfl, ?_, ?_⟩
      · show f 0 = f 2; rfl
      · show f 3 = 2 * f 2 - f 1; show q - 2 * p = 2 * (q - p) - q; ring
      · show q - p = _; simp; ring
      · show q - 2 * p = _; simp; ring
    · refine ⟨⟨rfl, ?_⟩, rfl, rfl, ?_, ?_⟩
      · show q - p = 2 * q - (q + p); ring
      · show q + p = _; simp
      · show q = _; simp
  obtain ⟨hfc, f1, f2, f0, f3⟩ := hf
  obtain ⟨N', hs, hl, e₁, e₂, he, hedge⟩ := exists_extend_addCrossing (T := T)
    (κ := fun i => 1 - i) (hκ := by decide) (hκ' := by decide) (b₁ := endNW) (b₂ := endNE)
    (i₁ := 0) (i₂ := 3) (pos := pos)
    (hP := isPlanar_detach_detach_extendEdge_top T.edge_edge T.edge_ne T.planar)
    (by decide) (by decide) (by decide) (by decide) hN.edge (f := f)
    (f1.trans hN.nw.symm) (f2.trans hN.ne.symm)
  refine ⟨N', ⟨hN.coprime.add_mul_right_right _, ?_, ?_, ?_, ?_, hedge, fun k => ?_, ?_⟩⟩
  · exact (he _ (by decide) (by decide)).trans hN.sw
  · exact e₁.trans f0
  · exact e₂.trans f3
  · exact (he _ (by decide) (by decide)).trans hN.se
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · simpa [vTwist, addCrossing, hs] using hN.crossing k'
    · simpa [vTwist, addCrossing, hl] using hfc
  intro H _ M c' hc'
  obtain ⟨c, hc, hcs, hcb₁, hcb₂, hce, hn₁, hn₂, hX⟩ :=
    IsTangleColouring.exists_of_addCrossing (by decide) (by decide) (by decide) hc'
  obtain ⟨x, w, hx, hw, hcw⟩ := hN.universal M c hc
  refine ⟨x, w, hx, hw, ?_⟩
  have k1 : c' (inl (Fin.last _, (1 : ZMod 4))) = w ^ f 1 * x := by
    rw [f1, ← show N (inr endNW) = q from hN.nw, ← hcw]; exact hcb₁.symm
  have k2 : c' (inl (Fin.last _, (2 : ZMod 4))) = w ^ f 2 * x := by
    rw [f2, ← hN.ne, ← hcw]; exact hcb₂.symm
  have hX' := hfc.isCrossingColours hx hw
  have klast : ∀ i, c' (inl (Fin.last _, i)) = w ^ f i * x := by
    have hall : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    cases pos
    · have k0 : c' (inl (Fin.last _, (0 : ZMod 4))) = w ^ f 0 * x :=
        (hX.1.trans k2).trans hX'.1.symm
      have k3 : c' (inl (Fin.last _, (3 : ZMod 4))) = w ^ f 3 * x := by
        refine hX.2.trans (Eq.trans ?_ hX'.2.symm)
        exact congrArg₂ (fun a b => a * b * a) k2 k1
      intro i
      rcases hall i with rfl | rfl | rfl | rfl
      exacts [k0, k1, k2, k3]
    · have k3 : c' (inl (Fin.last _, (3 : ZMod 4))) = w ^ f 3 * x :=
        (hX.1.trans k1).trans hX'.1.symm
      have k0 : c' (inl (Fin.last _, (0 : ZMod 4))) = w ^ f 0 * x := by
        have hm : c' (inl (Fin.last _, (1 : ZMod 4))) * c' (inl (Fin.last _, (1 : ZMod 4))) = 1 :=
          M.mul_self _ (hc'.mem _)
        have hX2 : c' (inl (Fin.last _, (2 : ZMod 4))) =
            c' (inl (Fin.last _, (1 : ZMod 4))) * c' (inl (Fin.last _, (0 : ZMod 4))) *
              c' (inl (Fin.last _, (1 : ZMod 4))) := hX.2
        have key : c' (inl (Fin.last _, (0 : ZMod 4))) =
            c' (inl (Fin.last _, (1 : ZMod 4))) * c' (inl (Fin.last _, (2 : ZMod 4))) *
              c' (inl (Fin.last _, (1 : ZMod 4))) := by
          rw [hX2]
          simp only [← mul_assoc, hm, one_mul]
          rw [mul_assoc, hm, mul_one]
        rw [key, k1, k2, reflection_conj hx hw, f1, f2, f0]
        simp
        ring_nf
      intro i
      rcases hall i with rfl | rfl | rfl | rfl
      exacts [k0, k1, k2, k3]
  rintro (⟨k, i⟩ | z)
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · exact ((hcs k' i).trans (hcw _)).trans (congrArg (w ^ · * x) (hs k' i).symm)
    · exact (klast i).trans (congrArg (w ^ · * x) (hl i).symm)
  · rcases eq_or_ne z endNW with rfl | u
    · exact (hn₁.trans (klast _)).trans (congrArg (w ^ · * x) e₁.symm)
    · rcases eq_or_ne z endNE with rfl | v
      · exact (hn₂.trans (klast _)).trans (congrArg (w ^ · * x) e₂.symm)
      · exact ((hce z u v).trans (hcw _)).trans (congrArg (w ^ · * x) (he z u v).symm)

/-- A band of twists. -/
theorem exists_isPattern_iterate {g : Bool → TangleB.PD 2 2 → TangleB.PD 2 2}
    {step : ℤ → ℤ × ℤ → ℤ × ℤ}
    (hg : ∀ {T pq N}, IsPattern T pq N → ∀ pos, ∃ N',
      IsPattern (g pos T) (step (if pos then 1 else -1) pq) N')
    (hstep0 : ∀ v, step 0 v = v) (hstep : ∀ a b v, step a (step b v) = step (a + b) v)
    {T : TangleB.PD 2 2} {pq : ℤ × ℤ}
    {N : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℤ} (hN : IsPattern T pq N) (a : ℤ) :
    ∃ N', IsPattern ((g (decide (0 < a)))^[a.natAbs] T) (step a pq) N' := by
  have key : ∀ n : ℕ, ∃ N', IsPattern ((g (decide (0 < a)))^[n] T)
      (step ((n : ℤ) * (if decide (0 < a) then 1 else -1)) pq) N' := by
    intro n
    induction n with
    | zero => exact ⟨N, by simpa [hstep0] using hN⟩
    | succ n ih =>
      obtain ⟨N₁, h₁⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨N₂, h₂⟩ := hg h₁ (decide (0 < a))
      rw [hstep] at h₂
      exact ⟨N₂, by convert h₂ using 2; push_cast; ring⟩
  have ha : ((a.natAbs : ℤ) * if decide (0 < a) then 1 else -1) = a := by
    by_cases h : 0 < a
    · rw [decide_eq_true h, if_pos rfl, mul_one]
      omega
    · rw [decide_eq_false h, if_neg Bool.false_ne_true, mul_neg, mul_one]
      omega
  have := key a.natAbs
  rwa [ha] at this

/-- The diagram of every continued fraction has a pattern with the value of the fraction. -/
theorem exists_isPattern_rationalAux : ∀ (b : Bool) (l : List ℤ),
    ∃ N, IsPattern (rationalAux b l) (auxFraction b l) N
  | true, [] => by
    refine ⟨Sum.elim (fun d => d.1.elim0) (Sum.elim ![0, -1] ![0, -1]),
      ⟨isCoprime_one_left, rfl, rfl, rfl, rfl, ?_, fun k => k.elim0, ?_⟩⟩
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k <;> rfl
      · fin_cases k <;> rfl
    intro H _ M c hc
    have hs := M.mul_self _ (hc.mem (inr endSW))
    have hn := M.mul_self _ (hc.mem (inr endNE))
    refine ⟨c (inr endSW), c (inr endSW) * c (inr endNE), hs, ?_, ?_⟩
    · rw [mul_inv_rev, M.inv_eq (hc.mem _), M.inv_eq (hc.mem _), ← mul_assoc, hs, one_mul]
    · have hL : c (inr endNW) = c (inr endSW) := hc.edge (inr endSW)
      have hR : c (inr endSE) = c (inr endNE) := hc.edge (inr endNE)
      rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k
        · simp
        · simp [hR, M.inv_eq (hc.mem _), mul_assoc, hs]
      · fin_cases k
        · simp [hL]
        · simp [M.inv_eq (hc.mem _), mul_assoc, hs]
  | false, [] => by
    refine ⟨Sum.elim (fun d => d.1.elim0) (Sum.elim ![0, 0] ![1, 1]),
      ⟨isCoprime_one_right, rfl, rfl, rfl, rfl, ?_, fun k => k.elim0, ?_⟩⟩
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k <;> rfl
      · fin_cases k <;> rfl
    intro H _ M c hc
    have hs := M.mul_self _ (hc.mem (inr endSW))
    have hn := M.mul_self _ (hc.mem (inr endNW))
    refine ⟨c (inr endSW), c (inr endNW) * c (inr endSW), hs, ?_, ?_⟩
    · rw [mul_inv_rev, M.inv_eq (hc.mem _), M.inv_eq (hc.mem _), mul_assoc, mul_assoc, hs,
        mul_one]
    · have hB : c (inr endSE) = c (inr endSW) := hc.edge (inr endSW)
      have hT : c (inr endNE) = c (inr endNW) := hc.edge (inr endNW)
      rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k
        · simp
        · simp [hB]
      · fin_cases k
        · simp [mul_assoc, hs]
        · simp [hT, mul_assoc, hs]
  | true, a :: l => by
    obtain ⟨N, hN⟩ := exists_isPattern_rationalAux false l
    obtain ⟨N', hN'⟩ := exists_isPattern_iterate (g := hTwist)
      (step := fun a v => (v.1 + a * v.2, v.2))
      (fun h pos => h.exists_hTwist pos) (by simp) (fun a b v => by simp; ring) hN a
    refine ⟨N', ?_⟩
    have e : auxFraction true (a :: l) =
        ((auxFraction false l).1 + a * (auxFraction false l).2, (auxFraction false l).2) :=
      Prod.ext (by simp [auxFraction, fraction]; ring) rfl
    rw [e]
    exact hN'
  | false, a :: l => by
    obtain ⟨N, hN⟩ := exists_isPattern_rationalAux true l
    obtain ⟨N', hN'⟩ := exists_isPattern_iterate (g := vTwist)
      (step := fun a v => (v.1, v.2 + a * v.1))
      (fun h pos => h.exists_vTwist pos) (by simp) (fun a b v => by simp; ring) hN a
    refine ⟨N', ?_⟩
    have e : auxFraction false (a :: l) =
        ((auxFraction true l).1, (auxFraction true l).2 + a * (auxFraction true l).1) :=
      Prod.ext rfl (by simp [auxFraction, fraction]; ring)
    rw [e]
    exact hN'

/-- The rational tangle of a continued fraction has a pattern with the value of the fraction. -/
theorem exists_isPattern_rationalTangle (l : List ℤ) :
    ∃ N, IsPattern (rationalTangle l) (fraction l) N :=
  exists_isPattern_rationalAux true l

/-! ### Colours at the ends -/

namespace IsPattern

variable {H : Type} [Group H] {M : InvolutionClass H} {T : TangleB.PD 2 2} {p q : ℤ}
  {N : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℤ}
  {c : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → H}

/-- The colours at the ends: equal products left and right, the relation of the fraction, and
every colour is in the group that they generate. -/
theorem colours_spec (hN : IsPattern T (p, q) N) (hc : IsTangleColouring M T c) :
    c (inr endNE) * c (inr endSE) = c (inr endNW) * c (inr endSW) ∧
      (c (inr endNW) * c (inr endNE)) ^ q = (c (inr endNW) * c (inr endSW)) ^ p ∧
      (∀ y, c y ∈ Subgroup.closure {c (inr endNW), c (inr endSW), c (inr endNE)}) ∧
      ∀ {c'}, IsTangleColouring M T c' → c' (inr endNW) = c (inr endNW) →
        c' (inr endSW) = c (inr endSW) → c' (inr endNE) = c (inr endNE) → c' = c := by
  obtain ⟨x, w, hx, hw, hcw⟩ := hN.universal M c hc
  obtain ⟨m, n, hmn⟩ := hN.coprime
  have hsw : c (inr endSW) = x := by simp [hcw, hN.sw]
  have hnw : c (inr endNW) = w ^ q * x := by rw [hcw, hN.nw]
  have hne : c (inr endNE) = w ^ (q - p) * x := by rw [hcw, hN.ne]
  have hse : c (inr endSE) = w ^ (-p) * x := by rw [hcw, hN.se]
  have hmul : ∀ a b : ℤ, w ^ a * x * (w ^ b * x) = w ^ (a - b) := fun a b => by
    rw [mul_assoc, ← mul_assoc x, mul_zpow_of_inverts hx hw, mul_assoc, hx, mul_one, ← zpow_add,
      sub_eq_add_neg]
  have h₁ : c (inr endNW) * c (inr endSW) = w ^ q := by
    rw [hnw, hsw, mul_assoc, hx, mul_one]
  have h₂ : c (inr endNW) * c (inr endNE) = w ^ p := by
    rw [hnw, hne, hmul]; ring_nf
  have hgen : w = (c (inr endNW) * c (inr endNE)) ^ m * (c (inr endNW) * c (inr endSW)) ^ n := by
    rw [h₁, h₂, ← zpow_mul, ← zpow_mul, ← zpow_add]
    simp only at hmn
    rw [mul_comm p m, mul_comm q n, hmn, zpow_one]
  refine ⟨?_, ?_, fun y => ?_, fun {c'} hc' e₁ e₂ e₃ => ?_⟩
  · rw [h₁, hne, hse, hmul]; ring_nf
  · rw [h₁, h₂, ← zpow_mul, ← zpow_mul, mul_comm]
  · rw [hcw y]
    refine mul_mem (zpow_mem ?_ _) (Subgroup.subset_closure (by simp [hsw]))
    rw [hgen]
    exact mul_mem
      (zpow_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) _)
      (zpow_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) _)
  · obtain ⟨x', w', hx', hw', hcw'⟩ := hN.universal M c' hc'
    have hxx : x' = x := by
      rw [← hsw, ← e₂, hcw', hN.sw, zpow_zero, one_mul]
    subst hxx
    have h₁' : w' ^ q = w ^ q := mul_right_cancel
      (((congrArg (w' ^ · * x') hN.nw).symm.trans (hcw' _).symm).trans (e₁.trans hnw))
    have h₃' : w' ^ (q - p) = w ^ (q - p) := mul_right_cancel
      (((congrArg (w' ^ · * x') hN.ne).symm.trans (hcw' _).symm).trans (e₃.trans hne))
    have h₂' : w' ^ p = w ^ p := by
      have := congrArg₂ (· * ·⁻¹) h₁' h₃'
      simp only [← zpow_neg, ← zpow_add] at this
      simpa using this
    simp only at hmn
    have hww : w' = w := by
      calc w' = (w' ^ p) ^ m * (w' ^ q) ^ n := by
            rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p m, mul_comm q n, hmn, zpow_one]
        _ = (w ^ p) ^ m * (w ^ q) ^ n := by rw [h₁', h₂']
        _ = w := by
            rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p m, mul_comm q n, hmn, zpow_one]
    funext y
    rw [hcw', hcw, hww]

/-- Involutions at the ends with equal products left and right and the relation of the fraction
extend to a colouring. -/
theorem exists_colouring (hN : IsPattern T (p, q) N) {a b u v : H} (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) (hu : u ∈ M.carrier) (hv : v ∈ M.carrier) (huv : u * v = a * b)
    (hrel : (a * u) ^ q = (a * b) ^ p) :
    ∃ c, IsTangleColouring M T c ∧ c (inr endNW) = a ∧ c (inr endSW) = b ∧
      c (inr endNE) = u ∧ c (inr endSE) = v := by
  obtain ⟨m, n, hmn⟩ := hN.coprime
  simp only at hmn
  have haa := M.mul_self a ha
  have hbb := M.mul_self b hb
  have huu := M.mul_self u hu
  set h := a * b with hh
  set s := a * u with hs
  have inv_h : ∀ {y z : H}, y * y = 1 → z * z = 1 → y * z = h → y * h * y = h⁻¹ := by
    intro y z hy hz e
    rw [← e, ← mul_assoc, hy, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_right hy,
      inv_eq_of_mul_eq_one_right hz]
  have hah : a * h = h⁻¹ * a := by
    rw [← inv_h haa hbb rfl, mul_assoc _ a a, haa, mul_one]
  have huh : u * h = h⁻¹ * u := by
    rw [← inv_h huu (M.mul_self v hv) huv, mul_assoc _ u u, huu, mul_one]
  have hua : u * h⁻¹ = h * u := by
    have := congrArg (fun z => h * z * h⁻¹) huh
    simpa [mul_assoc] using this.symm
  have hcomm : Commute s h := by
    show a * u * h = h * (a * u)
    have hah' : a * h⁻¹ = h * a := by
      have := congrArg (fun z => h * z * h⁻¹) hah
      simpa [mul_assoc] using this.symm
    rw [mul_assoc, huh, ← mul_assoc, hah', mul_assoc]
  set w := s ^ m * h ^ n with hw
  have hwp : w ^ p = s := by
    rw [hw, (hcomm.zpow_zpow m n).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm n p,
      zpow_mul h p n, ← hrel, ← zpow_mul, ← zpow_add, mul_comm q n, hmn, zpow_one]
  have hwq : w ^ q = h := by
    rw [hw, (hcomm.zpow_zpow m n).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm m q,
      zpow_mul s q m, hrel, ← zpow_mul, ← zpow_add, mul_comm p m, hmn, zpow_one]
  have hbw : b * w * b = w⁻¹ := by
    have hbs : b * s * b = s⁻¹ := by
      have hb' : b = a * h := by rw [hh, ← mul_assoc, haa, one_mul]
      have hb'' : b = h⁻¹ * a := hb'.trans hah
      calc b * s * b = a * h * s * (h⁻¹ * a) := by rw [← hb', ← hb'']
        _ = a * (h * s * h⁻¹) * a := by simp only [mul_assoc]
        _ = a * (a * u) * a := by rw [← hcomm.eq, mul_inv_cancel_right]
        _ = s⁻¹ := by
          rw [← mul_assoc a, haa, one_mul, hs, mul_inv_rev, M.inv_eq ha, M.inv_eq hu]
    have hbh : b * h * b = h⁻¹ := by
      rw [hh, mul_inv_rev, M.inv_eq ha, M.inv_eq hb, mul_assoc, mul_assoc, hbb, mul_one]
    have hconj : ∀ z : H, ∀ k : ℤ, b * z ^ k * b = (b * z * b) ^ k := fun z k => by
      conv_rhs => rw [show b * z * b = b * z * b⁻¹ by rw [M.inv_eq hb], conj_zpow, M.inv_eq hb]
    calc b * w * b = b * s ^ m * (b * b) * h ^ n * b := by
          rw [hbb, mul_one, hw, mul_assoc b (s ^ m) (h ^ n)]
      _ = (b * s ^ m * b) * (b * h ^ n * b) := by simp only [mul_assoc]
      _ = (s ^ m)⁻¹ * (h ^ n)⁻¹ := by rw [hconj, hconj, hbs, hbh, inv_zpow, inv_zpow]
      _ = w⁻¹ := by
          rw [hw, mul_inv_rev]
          exact ((hcomm.zpow_zpow m n).inv_inv).eq
  have e1 : w ^ q * b = a := by rw [hwq, hh, mul_assoc, hbb, mul_one]
  have e2 : w ^ (q - p) * b = u := by
    rw [zpow_sub, hwq, hwp]
    have hb' : b = a * h := by rw [hh, ← mul_assoc, haa, one_mul]
    rw [hs, mul_inv_rev, M.inv_eq ha, M.inv_eq hu, hb']
    simp only [← mul_assoc]
    rw [mul_assoc (h * u) a a, haa, mul_one, mul_assoc, huh, mul_inv_cancel_left]
  have e3 : w ^ (-p) * b = v := by
    rw [zpow_neg, hwp, hs, mul_inv_rev, M.inv_eq ha, M.inv_eq hu, mul_assoc, ← hh, ← huv,
      ← mul_assoc, huu, one_mul]
  have hwb : w * b ∈ M.carrier := by
    rcases Int.even_or_odd q with hq | hq
    · refine reflection_mem_of_odd M hb hbw (k := -p) ?_ (e3.symm ▸ hv)
      refine Odd.neg ?_
      rcases Int.even_or_odd p with hp | hp
      · have he : Even (m * p + n * q) := (hp.mul_left m).add (hq.mul_left n)
        rw [hmn] at he
        exact absurd he Int.not_even_one
      · exact hp
    · exact reflection_mem_of_odd M hb hbw hq (e1.symm ▸ ha)
  refine ⟨fun y => w ^ N y * b, ⟨fun y => (reflection_mem M hb hwb _).2, fun y => ?_, fun k =>
    (hN.crossing k).isCrossingColours hbb hbw⟩, ?_, ?_, ?_, ?_⟩
  · simp only [hN.edge]
  · simp only [hN.nw, e1]
  · simp [hN.sw]
  · simp only [hN.ne, e2]
  · simp only [hN.se, e3]

end IsPattern

end Diagram

end
