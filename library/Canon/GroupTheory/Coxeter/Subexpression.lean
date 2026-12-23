import Canon.GroupTheory.Coxeter.Bruhat

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subsequence of an expression `ω = s_1 ⋯ s_m`: a sequence `π_1 ⋯ π_m` with `π_i ∈ {1, s_i}`
for each `1 ≤ i ≤ m`.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 16).
Catalogue: rt-def-subsequence-01-sequence-expression. -/
def IsSubsequence (ω : List B) (π : Fin ω.length → W) : Prop :=
  ∀ i, π i = 1 ∨ π i = cs.simple (ω.get i)

/-- The subsequence of an expression `ω = s_1 ⋯ s_m` whose 01-sequence is `e`: `π_i = s_i` if
`e_i = 1` and `π_i = 1` if `e_i = 0`, so `e` is the indicator function of `π`.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 16).
Catalogue: rt-def-subsequence-01-sequence-expression. -/
def subsequence (ω : List B) (e : Fin ω.length → Bool) : Fin ω.length → W :=
  fun i ↦ if e i then cs.simple (ω.get i) else 1

/-- The sequence `y_0, …, y_m ∈ W` of a subexpression `e` of a word `y = s_{i_1} ⋯ s_{i_m}`:
`y_0 = id` and `y_j = s_{i_{m+1-j}}^{e_{m+1-j}} y_{j-1}`, so `y_j` multiplies the last `j` factors
of `y_e = s_{i_1}^{e_1} ⋯ s_{i_m}^{e_m}` in their order; in particular `y_m = y_e`
(`cs.subexpressionEndpoint y e`).
See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
def subexpressionSuffix (y : List B) (e : Fin y.length → Bool) (j : Fin (y.length + 1)) : W :=
  ((List.ofFn fun k : Fin y.length ↦ if e k then cs.simple (y.get k) else 1).drop
    (y.length - j)).prod

/-- For a 01-sequence `e` of `ω = s_1 ⋯ s_m`, with `x` its Bruhat stroll, the token of the index
`i` is `U` (up) if `x_{i-1} s_i > x_{i-1}` in the Bruhat order: for `e_i = 1` the stroll moved up
(`x_i > x_{i-1}`), for `e_i = 0` the road not taken would have gone up. Otherwise it is `D`.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 16).
Catalogue: rt-def-defect. -/
def IsUpToken (ω : List B) (e : Fin ω.length → Bool) (i : Fin ω.length) : Prop :=
  cs.BruhatLE (cs.bruhatStroll ω e i.castSucc)
      (cs.bruhatStroll ω e i.castSucc * cs.simple (ω.get i)) ∧
    cs.bruhatStroll ω e i.castSucc ≠ cs.bruhatStroll ω e i.castSucc * cs.simple (ω.get i)

/-- The defect `d(e)` of a 01-sequence `e` of `ω`: the number of indices `i` with `e_i = 0` and
token `U` (`U0`) minus the number with `e_i = 0` and token `D` (`D0`).
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 16).
Catalogue: rt-def-defect. -/
noncomputable def defect (ω : List B) (e : Fin ω.length → Bool) : ℤ :=
  open Classical in
  ((Finset.univ.filter fun i ↦ e i = false ∧ cs.IsUpToken ω e i).card : ℤ) -
    (Finset.univ.filter fun i ↦ e i = false ∧ ¬ cs.IsUpToken ω e i).card

/-- For a subexpression `e` of `y = s_{i_1} ⋯ s_{i_m}`, Williamson's decoration `d_j` of the
position `j` is `U` if `s_{i_j} y_{m-j} > y_{m-j}` in the Bruhat order, where
`y_{m-j} = s_{i_{j+1}}^{e_{j+1}} ⋯ s_{i_m}^{e_m}` (`cs.subexpressionSuffix`); otherwise it is `D`.
See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
def IsUpTokenRightToLeft (y : List B) (e : Fin y.length → Bool) (j : Fin y.length) : Prop :=
  cs.BruhatLE (cs.subexpressionSuffix y e j.succ.rev)
      (cs.simple (y.get j) * cs.subexpressionSuffix y e j.succ.rev) ∧
    cs.subexpressionSuffix y e j.succ.rev ≠
      cs.simple (y.get j) * cs.subexpressionSuffix y e j.succ.rev

/-- Williamson's defect `df(e) = |{i | d_i e_i = U0}| - |{i | d_i e_i = D0}|` of a subexpression
`e` of `y`, with the right-to-left decorations `d_i` (`IsUpTokenRightToLeft`).
See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
noncomputable def defectRightToLeft (y : List B) (e : Fin y.length → Bool) : ℤ :=
  open Classical in
  ((Finset.univ.filter fun i ↦ e i = false ∧ cs.IsUpTokenRightToLeft y e i).card : ℤ) -
    (Finset.univ.filter fun i ↦ e i = false ∧ ¬ cs.IsUpTokenRightToLeft y e i).card

/-- `J(s) ⊆ W` for a sequence `s = (s_1, …, s_l)` of simple reflections: the elements smaller than
or equal, in the Bruhat order, to some subword of the product `s_1 ⋯ s_l`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
def belowSubwords (s : List B) : Set W :=
  {x | ∃ e : Fin s.length → Bool, cs.BruhatLE x (cs.subexpressionEndpoint s e)}

end CoxeterSystem
