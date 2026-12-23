import Canon.AlgebraicTopology.TQFT.TCFT.DiscChain
import Canon.AlgebraicTopology.TQFT.TCFT.OpenCellular.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set CategoryTheory Real

universe u

noncomputable section

namespace OpenClosedBoundary

variable {Λ : Type u}

/-- `{a, b, c}` has two open boundaries, the second running from `b` to `c`. -/
theorem ofDBranes_three (a b c : Λ) : (ofDBranes ![a, b, c]).numOpen = 2 ∧
    (ofDBranes ![a, b, c]).src (1 : Fin 2) = b ∧ (ofDBranes ![a, b, c]).tgt (1 : Fin 2) = c :=
  ⟨rfl, rfl, rfl⟩

/-- `{λ₀}` is the empty object of `D^d_open`: no open and no closed boundary. -/
theorem ofDBranes_single (a : Λ) : (ofDBranes ![a]).numOpen = 0 ∧ ofDBranes ![a] ∈ openObjects :=
  ⟨rfl, rfl⟩

/-- The cyclic object closes up: its last open boundary ends at `λ₀`. -/
theorem cyclicOfDBranes_tgt_last {n : ℕ} (l : Fin (n + 1) → Λ) :
    (cyclicOfDBranes l).tgt (Fin.last n) = l 0 := by
  show Fin.snoc (α := fun _ => Λ) l (l 0) (Fin.last n).succ = l 0
  rw [Fin.succ_last, Fin.snoc_last]

/-- `{λ₀}^c` is the loop object: one open boundary, from `λ₀` to `λ₀`. -/
theorem cyclicOfDBranes_single (a : Λ) : (cyclicOfDBranes ![a]).numOpen = 1 ∧
    (cyclicOfDBranes ![a]).src (0 : Fin 1) = a ∧ (cyclicOfDBranes ![a]).tgt (0 : Fin 1) = a :=
  ⟨rfl, rfl, rfl⟩

end OpenClosedBoundary

/-- The points at angles `0, π/2, π` are in counterclockwise cyclic order. -/
theorem Circle.isCyclicallyOrdered_ccw :
    Circle.IsCyclicallyOrdered ![Circle.exp 0, Circle.exp (π / 2), Circle.exp π] := by
  refine ⟨![0, π / 2, π], Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith [pi_pos]
  · fin_cases i <;> fin_cases j <;> simp <;> linarith [pi_pos]
  · fin_cases i <;> rfl

/-- The points at angles `0, π, π/2` (clockwise) are not in counterclockwise cyclic order. -/
theorem Circle.not_isCyclicallyOrdered_cw :
    ¬Circle.IsCyclicallyOrdered ![Circle.exp 0, Circle.exp π, Circle.exp (π / 2)] := by
  rintro ⟨θ, hθ, hw, hp⟩
  have h0 : Circle.exp 0 = Circle.exp (θ 0) := hp 0
  have h1 : Circle.exp π = Circle.exp (θ 1) := hp 1
  have h2 : Circle.exp (π / 2) = Circle.exp (θ 2) := hp 2
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 h0
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨c, hc⟩ := Circle.exp_eq_exp.1 h2
  have h01 : θ 0 < θ 1 := hθ (by decide : (0 : Fin 3) < 1)
  have h12 : θ 1 < θ 2 := hθ (by decide : (1 : Fin 3) < 2)
  have h20 : θ 2 < θ 0 + 2 * π := hw 0 2
  have e1 : ((a - b : ℤ) : ℝ) > -1 := by push_cast; nlinarith [pi_pos]
  have e2 : ((b - c : ℤ) : ℝ) > 0 := by push_cast; nlinarith [pi_pos]
  have e3 : ((c - a : ℤ) : ℝ) > -1 := by push_cast; nlinarith [pi_pos]
  have i1 : a - b > -1 := by exact_mod_cast e1
  have i2 : b - c > 0 := by exact_mod_cast e2
  have i3 : c - a > -1 := by exact_mod_cast e3
  omega

/-- The degree of the disc with two marked points is `d` (not `d - 1`). -/
theorem discChainDegree_two (d : ℤ) : discChainDegree d 2 = d := by simp [discChainDegree]

/-- The disc with five marked points has degree `2 + d` (the pentagon). -/
theorem discChainDegree_five (d : ℤ) : discChainDegree d 5 = 2 + d := by
  norm_num [discChainDegree]

/-- `dD(λ₀, λ₁, λ₂) = 0`: the triangle has no chord. -/
theorem discDifferential_three {Λ : Type u} (a b c : Λ) : discDifferential ![a, b, c] = 0 := rfl

/-- `dD(λ₀, …, λ₃)` has the two diagonals of the square as its terms. -/
theorem discDifferential_four {Λ : Type u} (a b c d : Λ) :
    discDifferential ![a, b, c, d] = ↑[([a, b, c], [c, d, a]), ([b, c, d], [d, a, b])] := rfl

/-- `dD` of five points has five terms, the diagonals of the pentagon. -/
theorem card_discDifferential_five :
    Multiset.card (discDifferential (id : Fin 5 → Fin 5)) = 5 := rfl

/-- `dA(λ₀) = 0`: `A(λ₀)` is a `0`-chain. -/
theorem annulusDifferential_one {Λ : Type u} (a : Λ) : annulusDifferential ![a] = 0 := rfl

/-- `dA(λ₀, λ₁)`: the two ends of the interval `A(λ₀, λ₁)`. -/
theorem annulusDifferential_two {Λ : Type u} (a b : Λ) :
    annulusDifferential ![a, b] = ↑[([a], [a, b, a]), ([b], [b, a, b])] := rfl

/-- `dA` of three points has six terms, the sides of the hexagon (the cyclohedron `W₃`). -/
theorem card_annulusDifferential_three :
    Multiset.card (annulusDifferential (id : Fin 3 → Fin 3)) = 6 := rfl

namespace BorderedNodalSurface

variable {Λ : Type u} {α β : OpenClosedBoundary Λ}

/-- A disc is cellular. -/
theorem IsDisc.isCellular {S : BorderedNodalSurface α β} (h : S.IsDisc) : S.IsCellular := fun i =>
  ⟨h.2.2 i, Or.inl (Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (Fin.ext (by
    have := a.1.2; have := b.1.2; have := h.2.1; omega))⟩, ⟨⟨i, mem_connectedComponent⟩⟩⟩)⟩

/-- `D(λ₀, …, λₙ)` is a chain of the cellular model `G`. -/
theorem discCell_subset_cellularModel {n : ℕ} (l : Fin (n + 1) → Λ) :
    discCell l ⊆ cellularModel _ _ := by
  rintro x ⟨S, rfl, hS, -⟩
  exact ⟨S, rfl, hS.isCellular⟩

/-- With one hole, any two holes are nodally linked. -/
theorem nodalLink_of_holes_eq_one {S : BorderedNodalSurface α β} (hh : S.holes = 1)
    (i j : Fin S.holes) : S.NodalLink i j := by
  have : i = j := Fin.ext (by have := i.2; have := j.2; omega)
  subst this
  exact Relation.EqvGen.refl _

/-- Node-free surfaces of single-hole components: nodal links are equalities. -/
theorem eq_of_nodalLink {S : BorderedNodalSurface α β} (hn : S.nodes = 0)
    (hD : ∀ i j, S.coords.point j ∈ connectedComponent (S.coords.point i) → j = i)
    {i j : Fin S.holes} (h : S.NodalLink i j) : i = j := by
  unfold NodalLink at h
  induction h with
  | rel a b h =>
    rcases h with h | ⟨k, -⟩
    · exact (hD a b h).symm
    · exact absurd k.2 (by omega)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The identity surfaces (one disc per strand) are one-outgoing: they are the identity
generators `1 ∈ D^+(α, α)`. -/
theorem isOneOutgoing_of_isIdentity {T : BorderedNodalSurface β β} (hT : T.IsIdentity) :
    T.IsOneOutgoing := by
  obtain ⟨⟨hn, hD⟩, -, -, hsurj, hiff, hout⟩ := hT
  have hL : ∀ {i j}, T.NodalLink i j → i = j := eq_of_nodalLink hn fun i j => (hD i).2 j
  have hcl := T.numClosed_in_eq_zero
  refine ⟨fun i => ⟨(hD i).1, Or.inl (Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext
    (((hD i).2 _ a.2).trans ((hD i).2 _ b.2).symm)⟩, ⟨⟨i, mem_connectedComponent⟩⟩⟩)⟩,
    fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hsurj i
    replace hb : (T.openIn b).1 = i := hb
    refine ⟨.inl b, ?_, ?_⟩
    · show T.NodalLink i (T.openOut b).1
      rw [hout b, id, hb]
      exact Relation.EqvGen.refl _
    · rintro (o | c) h
      · have h' : i = (T.openOut o).1 := hL h
        have e : (T.openIn o).1 = (T.openIn b).1 := by
          rw [hb, h', hout o]
          rfl
        rcases (hiff o b).1 e with e' | ⟨e', -⟩
        · rw [e']
        · exact absurd e' (Set.notMem_empty _)
      · exact absurd c.2 (by omega)
  · have e1 : Nat.card {j // T.NodalLink i j} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext ((hL a.2).symm.trans (hL b.2))⟩, ⟨⟨i, Relation.EqvGen.refl _⟩⟩⟩
    have : IsEmpty {k // T.NodalLink i (T.node k).1.1} := ⟨fun k => absurd k.1.2 (by omega)⟩
    have : IsEmpty {c // T.NodalLink i (T.closedOut c)} := ⟨fun c => absurd c.1.2 (by omega)⟩
    rw [e1, Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- `D^+_open` contains the identities of `N^open`. -/
theorem containsIdentities_oneOutgoingMorphisms (𝒩 : OpenCategoryData Λ) :
    (oneOutgoingMorphisms 𝒩).ContainsIdentities :=
  ⟨fun X => ⟨_, rfl, isOneOutgoing_of_isIdentity
    (𝒩.exists_identity _ X.mem_openObjects).choose_spec⟩⟩

/-- Two outgoing points on one hole (e.g. the disc with two outgoing boundaries, a morphism of
`D^d_open`) are not one-outgoing. -/
theorem not_isOneOutgoing_of_openOut_eq {S : BorderedNodalSurface α β} {o o' : Fin β.numOpen}
    (hne : o ≠ o') (h : (S.openOut o).1 = (S.openOut o').1) : ¬S.IsOneOutgoing := by
  rintro ⟨-, hS⟩
  obtain ⟨b, -, hu⟩ := (hS (S.openOut o).1).1
  have e1 := hu (.inl o) (Relation.EqvGen.refl _)
  have e2 := hu (.inl o') (by
    show S.NodalLink _ (S.openOut o').1
    rw [h]
    exact Relation.EqvGen.refl _)
  exact hne (Sum.inl_injective (e1.trans e2.symm))

/-- `D^+(α, ∅)` consists of the empty surface: a one-outgoing surface without outgoing boundary
has no hole. -/
theorem holes_eq_zero_of_isOneOutgoing {S : BorderedNodalSurface α ⟨0, 0, Fin.elim0, Fin.elim0⟩}
    (h : S.IsOneOutgoing) : S.holes = 0 := by
  by_contra hne
  obtain ⟨b, -, -⟩ := (h.2 ⟨0, Nat.pos_of_ne_zero hne⟩).1
  rcases b with o | c
  · exact o.elim0
  · exact c.elim0

/-- The numbers of holes and nodes are invariants of a point of `N(α, β)`. -/
theorem holes_nodes_eq_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Quot.mk Iso S = Quot.mk Iso T) : S.holes = T.holes ∧ S.nodes = T.nodes :=
  Prod.ext_iff.1 <| congrArg (Quot.lift (fun S : BorderedNodalSurface α β => (S.holes, S.nodes))
    fun _ _ ⟨_, _, σ, _, τ, _⟩ => Prod.ext (by simpa using Fintype.card_congr σ)
      (by simpa using Fintype.card_congr τ)) h

/-- Every representative of a point of `D^+(λ₀, …, λₙ)` is a node-free surface with one hole:
the cell is a union of isomorphism classes of discs. -/
theorem holes_nodes_of_mk_mem_plusDiscCell {n : ℕ} {l : Fin (n + 1) → Λ}
    {S : BorderedNodalSurface (OpenClosedBoundary.ofDBranes l)
      (OpenClosedBoundary.ofDBranes ![l 0, l (Fin.last n)])}
    (h : Quot.mk _ S ∈ plusDiscCell l) : S.holes = 1 ∧ S.nodes = 0 := by
  obtain ⟨T, hT, ⟨hn, hh, -⟩, -⟩ := h
  obtain ⟨e1, e2⟩ := holes_nodes_eq_of_mk_eq hT
  exact ⟨e1 ▸ hh, e2 ▸ hn⟩

/-- `D^+(λ₀, …, λₙ)` lies in `D^+_open`, from `{λ₀, …, λₙ}` to `{λ₀, λₙ}`. -/
theorem plusDiscCell_subset_plusModuli {n : ℕ} (l : Fin (n + 1) → Λ) :
    plusDiscCell l ⊆ plusModuli (OpenClosedBoundary.ofDBranes l)
      (OpenClosedBoundary.ofDBranes ![l 0, l (Fin.last n)]) := by
  rintro x ⟨S, rfl, hS, -⟩
  have hc := hS.isCellular
  obtain ⟨hn, hh, -⟩ := hS
  refine ⟨S, rfl, hc, fun i => ⟨⟨.inl ⟨0, Nat.zero_lt_one⟩,
    nodalLink_of_holes_eq_one hh _ _, ?_⟩, ?_⟩⟩
  · rintro (o | c) -
    · have : (o : ℕ) < 1 := o.2
      exact congrArg Sum.inl (Fin.ext (by show (o : ℕ) = 0; omega))
    · have : (c : ℕ) < 0 := c.2
      omega
  · have e1 : Nat.card {j // S.NodalLink i j} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext (Fin.ext (by have := a.1.2; have := b.1.2; omega))⟩,
        ⟨⟨i, Relation.EqvGen.refl _⟩⟩⟩
    have : IsEmpty {k // S.NodalLink i (S.node k).1.1} := ⟨fun k => absurd k.1.2 (by omega)⟩
    have : IsEmpty {c // S.NodalLink i (S.closedOut c)} :=
      ⟨fun c => by have : (c.1 : ℕ) < 0 := c.1.2; omega⟩
    rw [e1, Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- `D^+(λ₀, …, λₙ)` is a chain of the cellular model `G`. -/
theorem plusDiscCell_subset_cellularModel {n : ℕ} (l : Fin (n + 1) → Λ) :
    plusDiscCell l ⊆ cellularModel _ _ := fun _ hx =>
  let ⟨S, hS, h⟩ := plusDiscCell_subset_plusModuli l hx
  ⟨S, hS, h.1⟩

/-- The identity surfaces lie in `C`: each strand is a disc with one incoming and one outgoing
point (two points, not both incoming). -/
theorem noSmallComponent_of_isIdentity {T : BorderedNodalSurface β β} (hT : T.IsIdentity) :
    T.IsCellular ∧ ∀ i, ¬T.IsSmallDiscComponent i ∧ ¬T.IsExceptionalAnnulus i := by
  have hc := (isOneOutgoing_of_isIdentity hT).1
  obtain ⟨⟨hn, hD⟩, -, -, hsurj, hiff, hout⟩ := hT
  have hL : ∀ {i j}, T.NodalLink i j → i = j := eq_of_nodalLink hn fun i j => (hD i).2 j
  refine ⟨hc, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hsurj i
    replace hb : (T.openIn b).1 = i := hb
    have key : ∀ o, T.NodalLink i (T.openIn o).1 ↔ o = b := fun o => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (hiff o b).1 ((hL h).symm.trans hb.symm) with e | ⟨e, -⟩
        · exact e
        · exact absurd e (Set.notMem_empty _)
      · rw [h, hb]
        exact Relation.EqvGen.refl _
    have keyOut : ∀ o, T.NodalLink i (T.openOut o).1 ↔ o = b := fun o => by
      rw [hout o]
      exact key o
    have cIn : Nat.card {o // T.NodalLink i (T.openIn o).1} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext (((key _).1 x.2).trans ((key _).1 y.2).symm)⟩,
        ⟨⟨b, (key _).2 rfl⟩⟩⟩
    have cOut : Nat.card {o // T.NodalLink i (T.openOut o).1} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext (((keyOut _).1 x.2).trans ((keyOut _).1 y.2).symm)⟩,
        ⟨⟨b, (keyOut _).2 rfl⟩⟩⟩
    rintro ⟨-, -, h⟩
    rw [cIn, cOut] at h
    omega
  · rintro ⟨-, h2, -⟩
    have : Nat.card {j // T.coords.point j ∈ connectedComponent (T.coords.point i)} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext
        (((hD i).2 _ a.2).trans ((hD i).2 _ b.2).symm)⟩, ⟨⟨i, mem_connectedComponent⟩⟩⟩
    omega

/-- `C` contains the identities of `N^open`. -/
theorem containsIdentities_noSmallComponentMorphisms (𝒩 : OpenCategoryData Λ) :
    (noSmallComponentMorphisms 𝒩).ContainsIdentities :=
  ⟨fun X => ⟨_, rfl, noSmallComponent_of_isIdentity
    (𝒩.exists_identity _ X.mem_openObjects).choose_spec⟩⟩

/-- The node-free disc with (at most) one incoming point and no outgoing point is small, so not a
morphism of `C`. -/
theorem isSmallDiscComponent_of_disc {S : BorderedNodalSurface α β} (hα : α.numOpen = 1)
    (hβ : β.numOpen = 0) (hn : S.nodes = 0) (hh : S.holes = 1) (i : Fin S.holes) :
    S.IsSmallDiscComponent i := by
  refine ⟨fun j _ j' _ => Fin.ext (by have := j.2; have := j'.2; omega), ?_, Or.inl ?_⟩
  · have e1 : Nat.card {j // S.NodalLink i j} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext (Fin.ext (by have := a.1.2; have := b.1.2; omega))⟩,
        ⟨⟨i, Relation.EqvGen.refl _⟩⟩⟩
    have : IsEmpty {k // S.NodalLink i (S.node k).1.1} := ⟨fun k => absurd k.1.2 (by omega)⟩
    rw [e1, Nat.card_of_isEmpty]
  · have ha : Nat.card {o // S.NodalLink i (S.openIn o).1} ≤ α.numOpen := by
      simpa using Finite.card_subtype_le fun o => S.NodalLink i (S.openIn o).1
    have hb : Nat.card {o // S.NodalLink i (S.openOut o).1} ≤ β.numOpen := by
      simpa using Finite.card_subtype_le fun o => S.NodalLink i (S.openOut o).1
    omega

/-- A surface with an annulus without marked points is not a morphism of `C`. -/
theorem not_noSmallComponent_of_isExceptionalAnnulus {S : BorderedNodalSurface α β}
    {i : Fin S.holes} (hi : S.IsExceptionalAnnulus i) :
    ¬(S.IsCellular ∧ ∀ i, ¬S.IsSmallDiscComponent i ∧ ¬S.IsExceptionalAnnulus i) :=
  fun h => (h.2 i).2 hi

/-- `A(λ₀, …, λₙ)` is a generator of `D^+(−, (1, 0))`: its surfaces are one-outgoing (a single
nodal component: the annulus, whose outgoing boundary is the closed one). -/
theorem annulusCell_subset_plusModuli {n : ℕ} (l : Fin (n + 1) → Λ) :
    annulusCell l ⊆ plusModuli _ OpenClosedBoundary.closedCircle := by
  rintro x ⟨S, rfl, hc, hn, hh, hcc, -, -⟩
  have hne : (S.openIn (Fin.last n)).1 ≠ S.closedOut ⟨0, Nat.zero_lt_one⟩ := fun e =>
    S.special_not_closed (.inl (Fin.last n)) ⟨_, e.symm⟩
  have hlink : S.NodalLink (S.openIn (Fin.last n)).1 (S.closedOut ⟨0, Nat.zero_lt_one⟩) :=
    Relation.EqvGen.rel _ _ (.inl hcc)
  have key : ∀ i, S.NodalLink (S.openIn (Fin.last n)).1 i := fun i => by
    have h1 := (S.openIn (Fin.last n)).1.2
    have h2 := (S.closedOut ⟨0, Nat.zero_lt_one⟩).2
    have h3 : ((S.openIn (Fin.last n)).1 : ℕ) ≠ S.closedOut ⟨0, Nat.zero_lt_one⟩ :=
      fun e => hne (Fin.ext e)
    have h4 := i.2
    rcases (by omega : (i : ℕ) = (S.openIn (Fin.last n)).1 ∨
        (i : ℕ) = S.closedOut ⟨0, Nat.zero_lt_one⟩) with e | e
    · rw [Fin.ext e]
      exact Relation.EqvGen.refl _
    · rw [Fin.ext e]
      exact hlink
  have hall : ∀ i j, S.NodalLink i j := fun i j =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (key i)) (key j)
  refine ⟨S, rfl, hc, fun i => ⟨⟨.inr ⟨0, Nat.zero_lt_one⟩, hall _ _, ?_⟩, ?_⟩⟩
  · rintro (o | c) -
    · have : (o : ℕ) < 0 := o.2
      omega
    · have : (c : ℕ) < 1 := c.2
      exact congrArg Sum.inr (Fin.ext (by show (c : ℕ) = 0; omega))
  · have : IsEmpty {k // S.NodalLink i (S.node k).1.1} := ⟨fun k => absurd k.1.2 (by omega)⟩
    have e2 : Nat.card {k // S.NodalLink i (S.node k).1.1} = 0 := Nat.card_of_isEmpty
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (hall i)),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun c => hall i (S.closedOut c)), e2]
    simp [hh, OpenClosedBoundary.closedCircle]

/-- Every representative of a point of `A(λ₀, …, λₙ)` is a node-free surface with two holes:
the cell is a union of isomorphism classes of annuli. -/
theorem holes_nodes_of_mk_mem_annulusCell {n : ℕ} {l : Fin (n + 1) → Λ}
    {S : BorderedNodalSurface (OpenClosedBoundary.cyclicOfDBranes l)
      OpenClosedBoundary.closedCircle}
    (h : Quot.mk _ S ∈ annulusCell l) : S.holes = 2 ∧ S.nodes = 0 := by
  obtain ⟨T, hT, -, hn, hh, -⟩ := h
  obtain ⟨e1, e2⟩ := holes_nodes_eq_of_mk_eq hT
  exact ⟨e1 ▸ hh, e2 ▸ hn⟩

/-- `A(λ₀, …, λₙ)` is a chain of the cellular model `G`. -/
theorem annulusCell_subset_cellularModel {n : ℕ} (l : Fin (n + 1) → Λ) :
    annulusCell l ⊆ cellularModel _ _ := by
  rintro x ⟨S, rfl, hc, -⟩
  exact ⟨S, rfl, hc⟩

/-- In the model of `OC_Λ(−, (1, 0))` (`D^+` with one closed output) every surface is connected:
each nodal component contains the closed boundary. -/
theorem nodalLink_of_isOneOutgoing_closedCircle
    {S : BorderedNodalSurface α OpenClosedBoundary.closedCircle} (h : S.IsOneOutgoing)
    (i j : Fin S.holes) : S.NodalLink i j := by
  obtain ⟨b, hb, -⟩ := (h.2 i).1
  obtain ⟨b', hb', -⟩ := (h.2 j).1
  rcases b with o | c
  · have : (o : ℕ) < 0 := o.2
    omega
  rcases b' with o' | c'
  · have : (o' : ℕ) < 0 := o'.2
    omega
  have : c = c' := Fin.ext (by
    have : (c : ℕ) < 1 := c.2
    have : (c' : ℕ) < 1 := c'.2
    omega)
  subst this
  exact Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ hb')

end BorderedNodalSurface

namespace DiscChainSanity

open BorderedNodalSurface OpenCellularSanity

/-- With labels in `Empty` every point of `N(α, β)` lies in `D^+(α, β)`: its surfaces have no
hole, so the one-outgoing conditions are vacuous. -/
theorem mem_plusModuli_of_empty {α β : OpenClosedBoundary Empty} (x : Moduli α β) :
    x ∈ plusModuli α β := by
  obtain ⟨S, rfl⟩ := Quot.exists_rep x
  have := isEmpty_holes S
  exact ⟨S, rfl, fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-- Degenerate: gluing preserves `D^+` over `emptyOpenCategoryData` (`D^+ = N`, one point each).
Degenerate (`Λ = Empty`); it shows the field is satisfiable. -/
instance emptyPlusGlue : emptyOpenCategoryData.PreservesOneOutgoing :=
  ⟨fun _ _ => mem_plusModuli_of_empty _⟩

end DiscChainSanity

