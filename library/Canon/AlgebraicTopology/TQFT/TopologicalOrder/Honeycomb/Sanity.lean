import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Complex Matrix HoneycombLattice
open scoped Kronecker

noncomputable section

namespace HoneycombSanity

/-- The single-spin Pauli matrices `σ^x, σ^y, σ^z`. -/
def P (α : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] α

lemma pauliAt_apply {J : Type*} [Fintype J] [DecidableEq J] (j : J) (α : Fin 3)
    (σ τ : J → Fin 2) :
    pauliAt j α σ τ = if ∀ k, k ≠ j → σ k = τ k then P α (σ j) (τ j) else 0 := rfl

/-- The entries of a product of site Pauli operators at two distinct sites. -/
lemma pauliAt_mul_pauliAt_apply {J : Type*} [Fintype J] [DecidableEq J] {j k : J} (hjk : j ≠ k)
    (α β : Fin 3) (σ τ : J → Fin 2) :
    (pauliAt j α * pauliAt k β) σ τ =
      if ∀ l, l ≠ j → l ≠ k → σ l = τ l then P α (σ j) (τ j) * P β (σ k) (τ k) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ j (τ j))]
  · rw [pauliAt_apply, pauliAt_apply, Function.update_self, Function.update_of_ne hjk.symm]
    have h1 : ∀ l, l ≠ j → σ l = Function.update σ j (τ j) l := fun l hl => by
      rw [Function.update_of_ne hl]
    rw [if_pos h1]
    by_cases h : ∀ l, l ≠ j → l ≠ k → σ l = τ l
    · have h2 : ∀ l, l ≠ k → Function.update σ j (τ j) l = τ l := fun l hl => by
        by_cases hlj : l = j
        · subst hlj; rw [Function.update_self]
        · rw [Function.update_of_ne hlj]; exact h l hlj hl
      rw [if_pos h2, if_pos h]
    · have h2 : ¬ ∀ l, l ≠ k → Function.update σ j (τ j) l = τ l := fun h2 => h fun l hlj hlk => by
        have := h2 l hlk
        rwa [Function.update_of_ne hlj] at this
      rw [if_neg h2, if_neg h, mul_zero]
  · intro ρ _ hρ
    rw [pauliAt_apply, pauliAt_apply]
    by_cases h1 : ∀ l, l ≠ j → σ l = ρ l
    · by_cases h2 : ∀ l, l ≠ k → ρ l = τ l
      · exfalso
        apply hρ
        funext l
        by_cases hlj : l = j
        · subst hlj; rw [Function.update_self]; exact h2 l hjk
        · rw [Function.update_of_ne hlj]; exact (h1 l hlj).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P01 : P 0 * P 1 = I • P 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

lemma P_sq (α : Fin 3) : P α * P α = 1 := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]

lemma evenEnd_ne_oddEnd {L M : ℕ} (e : Link L M) : evenEnd e ≠ oddEnd e := fun h =>
  absurd (congrArg Prod.snd h) (by simp [evenEnd, oddEnd])

variable {L M : ℕ}

/-- Every vertex of the `3 × 3` honeycomb torus has exactly one link of each type. -/
theorem card_links_at_vertex : ∀ (v : Vertex 3 3) (α : Fin 3),
    (Finset.univ.filter fun e : Link 3 3 => e.2 = α ∧ v ∈ linkEnds e).card = 1 := by
  unfold linkEnds evenEnd oddEnd linkShift
  decide

/-- Non-instance of a multigraph: the `2 × 2` honeycomb torus has no multiple links (it fails on the
`1 × 1` torus, where all three links join the same two vertices). -/
theorem linkEnds_injective_two : ∀ e e' : Link 2 2, linkEnds e = linkEnds e' → e = e' := by
  unfold linkEnds evenEnd oddEnd linkShift
  decide

/-- Degenerate (the plane, `L = M = 0`, cells `ℤ × ℤ`): the source's own lattice has no multiple
links. -/
theorem linkEnds_injective_plane :
    Function.Injective (linkEnds : Link 0 0 → Sym2 (Vertex 0 0)) := by
  rintro ⟨r, α⟩ ⟨r', α'⟩ h
  simp only [linkEnds, evenEnd, oddEnd] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have hr : r = r' := congrArg Prod.fst h1
    subst hr
    have hs : (linkShift α : ZMod 0 × ZMod 0) = linkShift α' :=
      add_left_cancel (congrArg Prod.fst h2)
    have key : ∀ β β' : Fin 3,
        (linkShift β : ZMod 0 × ZMod 0) = linkShift β' → β = β' := by
      unfold linkShift
      decide
    rw [key α α' hs]
  · exact absurd (congrArg Prod.snd h1) (by simp)

/-- Characterisation: the six links of each plaquette close up around its six vertices
(`3 × 3` torus). -/
theorem linkEnds_plaquetteLink : ∀ (p : ZMod 3 × ZMod 3) (i : Fin 6),
    linkEnds (plaquetteLink p i) = s(plaquetteVertex p i, plaquetteVertex p (i + 1)) := by
  unfold linkEnds evenEnd oddEnd linkShift plaquetteLink plaquetteVertex
  decide

/-- Characterisation: on the `2 × 2` torus every plaquette is an embedded hexagon. -/
theorem plaquetteVertex_injective_two : ∀ (p : ZMod 2 × ZMod 2) (i j : Fin 6),
    plaquetteVertex p i = plaquetteVertex p j → i = j := by
  unfold plaquetteVertex
  decide

/-- Configurations of the `1 × 1` torus are pairs (even spin, odd spin). -/
def cfg : (Vertex 1 1 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun σ := (σ (0, 0), σ (0, 1))
  invFun x v := if v.2 = 0 then x.1 else x.2
  left_inv σ := by
    funext v
    obtain ⟨c, s⟩ := v
    obtain rfl : c = 0 := Subsingleton.elim _ _
    fin_cases s <;> rfl
  right_inv x := by simp

lemma hcond (e : Link 1 1) (l : Vertex 1 1) (h1 : l ≠ evenEnd e) (h2 : l ≠ oddEnd e) : False := by
  obtain ⟨c, s⟩ := l
  fin_cases s
  · exact h1 (Prod.ext (Subsingleton.elim _ _) rfl)
  · exact h2 (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The bond operator `σ^α ⊗ σ^α` of the `1 × 1` torus. -/
def Kα (α : Fin 3) : Matrix (Vertex 1 1 → Fin 2) (Vertex 1 1 → Fin 2) ℂ :=
  (P α ⊗ₖ P α).submatrix cfg cfg

lemma neg_one_kron : ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (-1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  rw [← Matrix.one_kronecker_one]
  ext i j
  simp [Matrix.kroneckerMap_apply]

/-- `A` moves configurations by `f`, i.e. `A σ τ ≠ 0` only for `τ = σ + f`. -/
def IsShift {V : Type*} (A : Matrix (V → Fin 2) (V → Fin 2) ℂ) (f : V → Fin 2) : Prop :=
  ∀ σ τ, A σ τ ≠ 0 → τ = σ + f

lemma IsShift.mul {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    {f g : V → Fin 2} (hA : IsShift A f) (hB : IsShift B g) : IsShift (A * B) (f + g) := by
  intro σ τ h
  rw [Matrix.mul_apply] at h
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hB ρ τ (right_ne_zero_of_mul hρ), hA σ ρ (left_ne_zero_of_mul hρ), add_assoc]

lemma isShift_one {V : Type*} [Fintype V] [DecidableEq V] :
    IsShift (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) 0 := by
  intro σ τ h
  rw [add_zero]
  by_contra hne
  exact h (Matrix.one_apply_ne (Ne.symm hne))

lemma isShift_list_prod {V ι : Type*} [Fintype V] [DecidableEq V] (l : List ι)
    (A : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (f : ι → V → Fin 2)
    (h : ∀ i, IsShift (A i) (f i)) : IsShift (l.map A).prod (l.map f).sum := by
  induction l with
  | nil => simpa using isShift_one
  | cons a l ih => simpa using (h a).mul ih

/-- `σ^x, σ^y` flip a spin, `σ^z` does not. -/
def flipOf (α : Fin 3) : Fin 2 := if α = 2 then 0 else 1

lemma isShift_pauliAt {V : Type*} [Fintype V] [DecidableEq V] (j : V) (α : Fin 3) :
    IsShift (pauliAt j α) (fun k => if k = j then flipOf α else 0) := by
  intro σ τ h
  rw [pauliAt_apply] at h
  split_ifs at h with hc
  · funext k
    by_cases hk : k = j
    · subst hk
      simp only [Pi.add_apply, if_true]
      generalize σ k = a at h ⊢
      generalize τ k = b at h ⊢
      fin_cases α <;> fin_cases a <;> fin_cases b <;> simp_all [P, flipOf]
    · simp only [Pi.add_apply, if_neg hk, add_zero]
      exact (hc k hk).symm
  · exact absurd rfl h

/-- The spins flipped by the bond operator of a link. -/
def bondShift (e : Link L M) : Vertex L M → Fin 2 :=
  (fun k => if k = evenEnd e then flipOf e.2 else 0) +
    (fun k => if k = oddEnd e then flipOf e.2 else 0)

/-- The gauge transformation at `v`, flipping the bond variables of the links at `v`. -/
def gaugeFlip (v : Vertex 3 3) : Z2GaugeField (Link 3 3) :=
  fun e => if v ∈ linkEnds e then -1 else 1

/-- Flipping the `z`-link of cell `(0, 0)` makes vortices exactly on the two hexagons
containing it, `p = (0, 0)` and `p = (2, 1)`. -/
theorem flux_flip_z : ∀ p : ZMod 3 × ZMod 3,
    flux (Pi.mulSingle (((0, 0), 2) : Link 3 3) (-1)) p = -1 ↔ p = (0, 0) ∨ p = (2, 1) := by
  simp only [flux, plaquetteBoundary, List.ofFn_succ, List.ofFn_zero]
  unfold plaquetteLink
  decide

/-- Characterisation (gauge invariance): a gauge transformation at any vertex leaves every flux
unchanged (each hexagon meets the three links at a vertex in `0` or `2` of them). -/
theorem flux_gaugeFlip : ∀ (v : Vertex 3 3) (p : ZMod 3 × ZMod 3), flux (gaugeFlip v) p = 1 := by
  simp only [flux, plaquetteBoundary, List.ofFn_succ, List.ofFn_zero]
  unfold gaugeFlip plaquetteLink linkEnds evenEnd oddEnd linkShift
  decide

section Majorana

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  (S : MajoranaSpinRep J κ) (hS : IsMajoranaFamily S.modes.majorana)
include hS

lemma b_star (j : J) (α : Fin 3) : star (S.b j α) = S.b j α := hS.star_eq _

lemma b_sq (j : J) (α : Fin 3) : S.b j α * S.b j α = 1 := hS.mul_self _

lemma b_anticomm {j k : J} (hjk : j ≠ k) (α β : Fin 3) :
    S.b j α * S.b k β = -(S.b k β * S.b j α) := by
  refine hS.anticomm _ _ ?_
  fin_cases α <;> fin_cases β <;> simp [hjk]

lemma b_anticomm_same (j : J) {α β : Fin 3} (hαβ : α ≠ β) :
    S.b j α * S.b j β = -(S.b j β * S.b j α) := by
  refine hS.anticomm _ _ ?_
  revert hαβ
  fin_cases α <;> fin_cases β <;> simp

lemma b_anticomm_of_ne {j k : J} {α β : Fin 3} (h : (j, α) ≠ (k, β)) :
    S.b j α * S.b k β = -(S.b k β * S.b j α) := by
  by_cases hjk : j = k
  · subst hjk
    exact b_anticomm_same S hS j fun hαβ => h (by rw [hαβ])
  · exact b_anticomm S hS hjk α β

lemma c_anticomm {j k : J} (hjk : j ≠ k) : S.c j * S.c k = -(S.c k * S.c j) := by
  refine hS.anticomm _ _ ?_
  simp [hjk]

lemma c_b_anticomm (j k : J) (α : Fin 3) : S.c j * S.b k α = -(S.b k α * S.c j) := by
  refine hS.anticomm _ _ ?_
  fin_cases α <;> simp

end Majorana

/-- `x y` commutes with `z` when `z` anticommutes with both `x` and `y`. -/
lemma commute_pair {A : Type*} [Ring A] {x y z : A} (hx : x * z = -(z * x))
    (hy : y * z = -(z * y)) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  calc x * y * z = x * (y * z) := mul_assoc _ _ _
    _ = x * (-(z * y)) := by rw [hy]
    _ = -((x * z) * y) := by rw [mul_neg, mul_assoc]
    _ = -((-(z * x)) * y) := by rw [hx]
    _ = z * (x * y) := by rw [neg_mul, neg_neg, mul_assoc]

/-- A finite double sum over ordered pairs picks out both orientations of each edge. -/
lemma sum_sum_sum_sym2 {V E A : Type*} [Fintype V] [DecidableEq V] [Fintype E] [AddCommMonoid A]
    (ends : E → Sym2 V) (a b : E → V) (hab : ∀ e, ends e = s(a e, b e)) (hne : ∀ e, a e ≠ b e)
    (F : E → V → V → A) :
    ∑ j, ∑ k, ∑ e, (if s(j, k) = ends e then F e j k else 0) =
      ∑ e, (F e (a e) (b e) + F e (b e) (a e)) := by
  have per_e : ∀ e, ∑ j, ∑ k, (if s(j, k) = ends e then F e j k else 0) =
      F e (a e) (b e) + F e (b e) (a e) := by
    intro e
    have key : ∀ j k, (if s(j, k) = ends e then F e j k else 0) =
        (if k = b e then (if j = a e then F e j k else 0) else 0) +
          (if k = a e then (if j = b e then F e j k else 0) else 0) := by
      intro j k
      rw [hab e]
      have h := hne e
      generalize a e = x at h ⊢
      generalize b e = y at h ⊢
      by_cases h1 : j = x <;> by_cases h2 : k = y <;> by_cases h3 : k = x <;>
        by_cases h4 : j = y <;> simp_all
    simp only [key]
    simp [Finset.sum_add_distrib]
  calc ∑ j, ∑ k, ∑ e, (if s(j, k) = ends e then F e j k else 0)
      = ∑ j, ∑ e, ∑ k, (if s(j, k) = ends e then F e j k else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ e, ∑ j, ∑ k, (if s(j, k) = ends e then F e j k else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => per_e e

section HoneycombMajorana

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [NeZero L] [NeZero M]
  (S : MajoranaSpinRep (Vertex L M) κ) (hS : IsMajoranaFamily S.modes.majorana)
include hS

/-- Characterisation: `û_kj = -û_jk` for `j ≠ k`. -/
theorem bondVariable_swap {j k : Vertex L M} (hjk : j ≠ k) (α : Fin 3) :
    bondVariable S k j α = -bondVariable S j k α := by
  rw [bondVariable, bondVariable, b_anticomm S hS hjk.symm α α, smul_neg]

/-- Characterisation: the link variable is `û_jk` with `j` the even and `k` the odd end, so the
reversed pair gives `-û` (false if links are oriented odd-to-even). -/
theorem linkVariable_eq_neg_bondVariable (e : Link L M) :
    linkVariable S e = -bondVariable S (oddEnd e) (evenEnd e) e.2 :=
  bondVariable_swap S hS (evenEnd_ne_oddEnd e).symm e.2

/-- Characterisation: `û_jk = i b^α_j b^α_k` is Hermitian (false without the factor `i`). -/
theorem bondVariable_star {j k : Vertex L M} (hjk : j ≠ k) (α : Fin 3) :
    star (bondVariable S j k α) = bondVariable S j k α := by
  rw [bondVariable, star_smul, star_mul, b_star S hS, b_star S hS, b_anticomm S hS hjk.symm,
    Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

lemma bondVariable_sq {j k : Vertex L M} (hjk : j ≠ k) (α : Fin 3) :
    bondVariable S j k α * bondVariable S j k α = 1 := by
  have h : S.b j α * S.b k α * (S.b j α * S.b k α) = -1 := by
    rw [← mul_assoc, mul_assoc (S.b j α) (S.b k α) (S.b j α), b_anticomm S hS hjk.symm α α,
      mul_neg, neg_mul, ← mul_assoc, b_sq S hS, one_mul, b_sq S hS]
  simp only [bondVariable, smul_mul_assoc, mul_smul_comm, smul_smul, h, I_mul_I, neg_smul,
    one_smul, smul_neg, neg_neg]

lemma bondVariable_commute {j k : Vertex L M} (hjk : j ≠ k) {α β : Fin 3} (hαβ : α ≠ β) :
    Commute (bondVariable S j k α) (bondVariable S j k β) := by
  have hX : Commute (S.b j α * S.b k α) (S.b j β * S.b k β) :=
    (commute_pair (b_anticomm_same S hS j hαβ) (b_anticomm S hS hjk.symm α β)).mul_right
      (commute_pair (b_anticomm S hS hjk α β) (b_anticomm_same S hS k hαβ))
  exact (hX.smul_left I).smul_right I

end HoneycombMajorana

/-- The bond operator of the pair (even, odd) of the `1 × 1` torus. -/
def U {κ : Type*} [Fintype κ] [DecidableEq κ] (S : MajoranaSpinRep (Vertex 1 1) κ) (α : Fin 3) :
    Matrix κ κ ℂ := bondVariable S (0, 0) (0, 1) α

lemma linkVariable_one_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : MajoranaSpinRep (Vertex 1 1) κ) (e : Link 1 1) : linkVariable S e = U S e.2 := by
  obtain ⟨c, α⟩ := e
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have hs : (0 : ZMod 1 × ZMod 1) + linkShift α = 0 := Subsingleton.elim _ _
  simp only [linkVariable, U, evenEnd, oddEnd, hs]

/-- Test (degenerate case): on the `1 × 1` torus `W̃_p = (û_z û_x û_y)² = 1`, matching
`plaquetteOperator_one_one` as the restriction lemma `W̃_p|_L = W_p` requires. -/
theorem fluxOperator_one_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : MajoranaSpinRep (Vertex 1 1) κ) (hS : IsMajoranaFamily S.modes.majorana)
    (p : ZMod 1 × ZMod 1) : fluxOperator S p = 1 := by
  have hEO : ((0, 0) : Vertex 1 1) ≠ (0, 1) := by decide
  have hl : (List.ofFn fun i => linkVariable S (plaquetteLink p i)) =
      [U S 2, U S 0, U S 1, U S 2, U S 0, U S 1] := by
    simp only [List.ofFn_succ, List.ofFn_zero, linkVariable_one_one]
    rfl
  have hsq : ∀ α, U S α * U S α = 1 := fun α => bondVariable_sq S hS hEO α
  have hc : ∀ α β : Fin 3, α ≠ β → Commute (U S α) (U S β) := fun α β h =>
    bondVariable_commute S hS hEO h
  rw [fluxOperator, hl]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [(hc 1 2 (by decide)).left_comm, (hc 0 2 (by decide)).left_comm, ← mul_assoc, hsq, one_mul,
    (hc 1 0 (by decide)).left_comm, ← mul_assoc, hsq, one_mul, hsq]

/-- On the `2 × 2` torus `b^z_1` occurs once among the twelve Majoranas of
`W̃_p = ∏ û_jk`, so `W̃_p` anticommutes with it (false for `W̃_p = 1`). -/
theorem fluxOperator_anticomm_b {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : MajoranaSpinRep (Vertex 2 2) κ) (hS : IsMajoranaFamily S.modes.majorana)
    (p : ZMod 2 × ZMod 2) :
    fluxOperator S p * S.b (p, 0) 2 = -(S.b (p, 0) 2 * fluxOperator S p) := by
  have hne : ∀ p : ZMod 2 × ZMod 2, ∀ i : Fin 5,
      (evenEnd (plaquetteLink p i.succ), (plaquetteLink p i.succ).2) ≠ ((p, 0), 2) ∧
        (oddEnd (plaquetteLink p i.succ), (plaquetteLink p i.succ).2) ≠ ((p, 0), 2) := by
    unfold plaquetteLink evenEnd oddEnd linkShift
    decide
  have hc : Commute (List.ofFn fun i : Fin 5 => linkVariable S (plaquetteLink p i.succ)).prod
      (S.b (p, 0) 2) := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (commute_pair (b_anticomm_of_ne S hS (hne p i).1)
      (b_anticomm_of_ne S hS (hne p i).2)).smul_left I
  have hy : S.b (oddEnd ((p, 2) : Link 2 2)) 2 * S.b (p, 0) 2 =
      -(S.b (p, 0) 2 * S.b (oddEnd ((p, 2) : Link 2 2)) 2) :=
    b_anticomm_of_ne S hS (by simp [oddEnd])
  have h0 : linkVariable S (plaquetteLink p 0) * S.b (p, 0) 2 =
      -(S.b (p, 0) 2 * linkVariable S (plaquetteLink p 0)) := by
    show I • (S.b (p, 0) 2 * S.b (oddEnd ((p, 2) : Link 2 2)) 2) * S.b (p, 0) 2 =
      -(S.b (p, 0) 2 * (I • (S.b (p, 0) 2 * S.b (oddEnd ((p, 2) : Link 2 2)) 2)))
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, hy, mul_neg, smul_neg]
  rw [fluxOperator, List.ofFn_succ, List.prod_cons, mul_assoc, hc.eq, ← mul_assoc, h0, neg_mul,
    mul_assoc]

/-- On every lattice the `x`-link of cell `r` joins the even vertex of `r` to the odd
vertex of `r - (1, 0)`: the row fixes the sign of the cell offset of an `x`-link. -/
theorem oddEnd_x_link (r : ZMod L × ZMod M) :
    oddEnd ((r, 0) : Link L M) = (r - (1, 0), 1) := by
  rw [oddEnd, linkShift, sub_eq_add_neg]
  rfl

section Lattice

variable {L M : ℕ}

/-- In the plane (`L = M = 0`, cells `ℤ × ℤ`) the cell offsets of the `x`-, `y`- and `z`-links are
`(-1, 0)`, `(0, -1)` and `(0, 0)`. -/
theorem linkShift_plane_values :
    (linkShift 0 : ZMod 0 × ZMod 0) = (-1, 0) ∧ (linkShift 1 : ZMod 0 × ZMod 0) = (0, -1) ∧
      (linkShift 2 : ZMod 0 × ZMod 0) = (0, 0) := by
  unfold linkShift
  decide

/-- In the plane the three link types have three distinct cell offsets. -/
theorem linkShift_injective_plane :
    Function.Injective (linkShift : Fin 3 → ZMod 0 × ZMod 0) := by
  unfold Function.Injective linkShift
  decide

/-- On the `3 × 3` torus the three link types still have distinct cell offsets. -/
theorem linkShift_injective_three :
    Function.Injective (linkShift : Fin 3 → ZMod 3 × ZMod 3) := by
  unfold Function.Injective linkShift
  decide

/-- Non-example: on the `1 × 1` torus the three cell offsets coincide, so the three links of the
single cell join the same pair of vertices. -/
theorem linkShift_not_injective_one :
    ¬ Function.Injective (linkShift : Fin 3 → ZMod 1 × ZMod 1) := by
  unfold Function.Injective linkShift
  decide

/-- The `z`-link of a cell joins the two vertices of that cell. -/
theorem linkShift_z : (linkShift 2 : ZMod L × ZMod M) = 0 := rfl

/-- Every link joins the even vertex of its cell to the odd vertex of the cell displaced by the
offset of its type: the lattice is bipartite. -/
theorem linkEnds_eq_even_odd (e : Link L M) :
    linkEnds e = s((e.1, 0), (e.1 + linkShift e.2, 1)) := rfl

/-- The lattice of cells acts by translations: translating a link by a cell vector translates its
two ends, and keeps its type and the sublattice of each end. -/
theorem linkEnds_translate (t : ZMod L × ZMod M) (e : Link L M) :
    linkEnds ((e.1 + t, e.2) : Link L M) =
      (linkEnds e).map fun v : Vertex L M => (v.1 + t, v.2) := by
  simp only [linkEnds, evenEnd, oddEnd, Sym2.map_mk, add_right_comm]

/-- The three even neighbours of the odd vertex of a cell `q`: for each type `α` the link of type
`α` in the cell `q - linkShift α` ends at that vertex. -/
theorem linkEnds_at_odd_vertex (q : ZMod L × ZMod M) (α : Fin 3) :
    linkEnds ((q - linkShift α, α) : Link L M) = s((q - linkShift α, 0), (q, 1)) := by
  simp only [linkEnds, evenEnd, oddEnd, sub_add_cancel]

/-- In the plane every vertex lies on exactly three links, one of each type: an even vertex on
the three links of its own cell, an odd vertex on one link from each of three cells. -/
theorem mem_linkEnds_plane_iff (v : Vertex 0 0) (e : Link 0 0) :
    v ∈ linkEnds e ↔ (v.2 = 0 ∧ e.1 = v.1) ∨ (v.2 = 1 ∧ e.1 = v.1 - linkShift e.2) := by
  obtain ⟨p, s⟩ := v
  obtain ⟨r, α⟩ := e
  simp only [linkEnds, evenEnd, oddEnd, Sym2.mem_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, by abel⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by rw [h]; abel, rfl⟩

/-- Each link of the `3 × 3` torus lies on the boundary of exactly two plaquettes. -/
theorem card_plaquettes_at_link : ∀ e : Link 3 3,
    (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => ∃ i, plaquetteLink p i = e).card = 2 := by
  unfold plaquetteLink
  decide

end Lattice

section Geometry

variable {E : Type*} [AddCommGroup E]

/-- The position of the even vertex of the cell `(m, n)` of the plane: `m • a₁ + n • a₂`. -/
def cellPoint (a₁ a₂ : E) (p : ℤ × ℤ) : E :=
  p.1 • a₁ + p.2 • a₂

/-- The vector from the even end to the odd end of a link of type `α` in the plane, when the
even vertex of the cell `(m, n)` is placed at `m • a₁ + n • a₂` and the odd vertex of each cell is
displaced from the even one by `δ`. -/
def linkVector (a₁ a₂ δ : E) (α : Fin 3) : E :=
  δ + cellPoint a₁ a₂ (linkShift α : ZMod 0 × ZMod 0)

theorem linkVector_x (a₁ a₂ δ : E) : linkVector a₁ a₂ δ 0 = δ - a₁ := by
  change δ + ((-1 : ℤ) • a₁ + (0 : ℤ) • a₂) = δ - a₁
  rw [neg_one_zsmul, zero_zsmul, add_zero, sub_eq_add_neg]

theorem linkVector_y (a₁ a₂ δ : E) : linkVector a₁ a₂ δ 1 = δ - a₂ := by
  change δ + ((0 : ℤ) • a₁ + (-1 : ℤ) • a₂) = δ - a₂
  rw [neg_one_zsmul, zero_zsmul, zero_add, sub_eq_add_neg]

theorem linkVector_z (a₁ a₂ δ : E) : linkVector a₁ a₂ δ 2 = δ := by
  change δ + ((0 : ℤ) • a₁ + (0 : ℤ) • a₂) = δ
  rw [zero_zsmul, zero_zsmul, add_zero, add_zero]

/-- Regular hexagons: for lattice vectors `a₁`, `a₂` of length `1` at an angle of `60°`, and the
odd vertex at the centroid `(a₁ + a₂) / 3`, the three link vectors have the same length
`1 / √3`, and two of different types make an angle of `120°` (inner product `-1 / 6`). -/
theorem inner_linkVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a₁ a₂ : E) (h₁ : inner ℝ a₁ a₁ = 1) (h₂ : inner ℝ a₂ a₂ = 1)
    (h₁₂ : inner ℝ a₁ a₂ = 1 / 2) (α β : Fin 3) :
    inner ℝ (linkVector a₁ a₂ ((1 / 3 : ℝ) • (a₁ + a₂)) α)
        (linkVector a₁ a₂ ((1 / 3 : ℝ) • (a₁ + a₂)) β) =
      if α = β then 1 / 3 else -1 / 6 := by
  have h₂₁ : inner ℝ a₂ a₁ = 1 / 2 := by rw [real_inner_comm, h₁₂]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, linkVector_x, linkVector_y,
      linkVector_z, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, h₁, h₂, h₁₂, h₂₁] <;> norm_num <;> decide

end Geometry

end HoneycombSanity

end
