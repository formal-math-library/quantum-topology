import Canon.ChainFactorization.CalabiYau.Extended.Disc
import Canon.ChainFactorization.DGModule
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unital extended Calabi–Yau A∞ categories

For a set `Λ` of objects, an open interval runs from one object to another, and a finite sequence
of intervals is a list of pairs.  An extended Calabi–Yau A∞ category has a complex for every such
list instead of one for every pair, with comparison maps that are isomorphisms only in homology;
the operations, units, pairing and copairing act beside any further intervals.

## Main definitions

* `ChainFactorization.IntervalPerm`: bijections between lists of intervals that keep the labels.
* `ChainFactorization.IntervalFunctor`: h-split symmetric monoidal functors on sequences of intervals.
* `ChainFactorization.UnitalExtendedCalabiYau`: unital extended Calabi–Yau A∞ categories.
-/

universe w u v

open CategoryTheory
open scoped TensorProduct

namespace ChainFactorization

variable {Λ : Type u}

/-- A permutation between two sequences of labelled intervals, keeping the labels.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.34
-/
@[ext]
structure IntervalPerm (α β : List (Λ × Λ)) where
  /-- The bijection of positions. -/
  equiv : Fin α.length ≃ Fin β.length
  /-- Labels are kept. -/
  get_equiv : ∀ i, β.get (equiv i) = α.get i

namespace IntervalPerm

variable {α β γ δ : List (Λ × Λ)}

/-- The identity permutation. -/
def refl (α : List (Λ × Λ)) : IntervalPerm α α := ⟨Equiv.refl _, fun _ => rfl⟩

/-- Composition of permutations. -/
def trans (σ : IntervalPerm α β) (τ : IntervalPerm β γ) : IntervalPerm α γ :=
  ⟨σ.equiv.trans τ.equiv, fun i => (τ.get_equiv _).trans (σ.get_equiv i)⟩

/-- The permutation that fixes every position of two equal sequences. -/
def ofEq (h : α = β) : IntervalPerm α β :=
  ⟨finCongr (congrArg List.length h), fun i => by subst h; rfl⟩

/-- The positions of a concatenation are those of the first list and those of the second. -/
def appendEquiv (α β : List (Λ × Λ)) :
    Fin (α ++ β).length ≃ Fin α.length ⊕ Fin β.length :=
  (finCongr (List.length_append (as := α) (bs := β))).trans finSumFinEquiv.symm

theorem get_appendEquiv_symm (s : Fin α.length ⊕ Fin β.length) :
    (α ++ β).get ((appendEquiv α β).symm s) = s.elim α.get β.get := by
  cases s <;>
    simp [appendEquiv, finSumFinEquiv, List.getElem_append_left, List.getElem_append_right]

/-- Side by side. -/
def append (σ : IntervalPerm α β) (τ : IntervalPerm γ δ) : IntervalPerm (α ++ γ) (β ++ δ) :=
  ⟨(appendEquiv α γ).trans ((σ.equiv.sumCongr τ.equiv).trans (appendEquiv β δ).symm), fun i => by
    obtain ⟨s, rfl⟩ := (appendEquiv α γ).symm.surjective i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, get_appendEquiv_symm]
    cases s <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
      Sum.elim_inr, σ.get_equiv, τ.get_equiv]⟩

/-- Exchanging two sequences. -/
def swap (α β : List (Λ × Λ)) : IntervalPerm (α ++ β) (β ++ α) :=
  ⟨(appendEquiv α β).trans ((Equiv.sumComm _ _).trans (appendEquiv β α).symm), fun i => by
    obtain ⟨s, rfl⟩ := (appendEquiv α β).symm.surjective i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, get_appendEquiv_symm]
    cases s <;> rfl⟩

/-- Exchanging the last two of three sequences. -/
def swapLast (α β γ : List (Λ × Λ)) : IntervalPerm ((α ++ β) ++ γ) ((α ++ γ) ++ β) :=
  (ofEq (List.append_assoc α β γ)).trans
    (((refl α).append (swap β γ)).trans (ofEq (List.append_assoc α γ β).symm))

end IntervalPerm

/-- An h-split symmetric monoidal functor from sequences of intervals to complexes: a complex at
each sequence, chain isomorphisms for the permutations of intervals, composing as these do, and
associative comparison maps, natural in the permutations, symmetric with the Koszul sign and
inducing isomorphisms on homology.

See more: costello-tcft-calabi-yau p.27
See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.20
Convention: h-split of p.27 is built in, as Definition 7.3.3 p.42 uses it: a monoidal functor of p.21 whose comparison maps also induce isomorphisms on homology.
-/
structure IntervalFunctor (K : Type w) [CommRing K] (Λ : Type u)
    extends ComplexFamily.{w, v} K (List (Λ × Λ)) where
  /-- Permutations of intervals act. -/
  perm : ∀ {α β}, IntervalPerm α β → obj α →ₗ[K] obj β
  /-- The comparison maps. -/
  comparison : ∀ α β, obj α ⊗[K] obj β →ₗ[K] obj (α ++ β)
  perm_mem : ∀ {α β} (σ : IntervalPerm α β) {p : ℤ} {x : obj α},
    x ∈ deg α p → perm σ x ∈ deg β p
  d_perm : ∀ {α β} (σ : IntervalPerm α β) (x : obj α),
    d β (perm σ x) = perm σ (d α x)
  perm_refl : ∀ (α) (x : obj α), perm (IntervalPerm.refl α) x = x
  perm_trans : ∀ {α β γ} (σ : IntervalPerm α β) (τ : IntervalPerm β γ) (x : obj α),
    perm (σ.trans τ) x = perm τ (perm σ x)
  comparison_mem : ∀ {α β} {p q : ℤ} {x : obj α} {y : obj β},
    x ∈ deg α p → y ∈ deg β q → comparison α β (x ⊗ₜ y) ∈ deg (α ++ β) (p + q)
  d_comparison : ∀ {α β} {p : ℤ} {x : obj α} (y : obj β), x ∈ deg α p →
    d (α ++ β) (comparison α β (x ⊗ₜ y)) =
      comparison α β (d α x ⊗ₜ y) +
        p.negOnePow • comparison α β (x ⊗ₜ d β y)
  comparison_perm : ∀ {α α' β β'} (σ : IntervalPerm α α') (τ : IntervalPerm β β') (x : obj α)
    (y : obj β), comparison α' β' (perm σ x ⊗ₜ perm τ y) =
      perm (σ.append τ) (comparison α β (x ⊗ₜ y))
  comparison_assoc : ∀ (α β γ) (x : obj α) (y : obj β) (z : obj γ),
    perm (IntervalPerm.ofEq (List.append_assoc α β γ))
        (comparison (α ++ β) γ (comparison α β (x ⊗ₜ y) ⊗ₜ z)) =
      comparison α (β ++ γ) (x ⊗ₜ comparison β γ (y ⊗ₜ z))
  comparison_symm : ∀ {α β} {p q : ℤ} {x : obj α} {y : obj β}, x ∈ deg α p → y ∈ deg β q →
    perm (IntervalPerm.swap α β) (comparison α β (x ⊗ₜ y)) =
      (p * q).negOnePow • comparison β α (y ⊗ₜ x)
  isHomologyIso_comparison : ∀ α β, IsHomologyIso (tensorD toComplexFamily toComplexFamily α β)
    (d (α ++ β)) (comparison α β)

namespace IntervalFunctor

variable {K : Type w} [CommRing K] (Φ : IntervalFunctor.{w, u, v} K Λ)
  (act : ∀ (g : Disc Λ) (α : List (Λ × Λ)),
    Φ.obj (α ++ g.source) →ₗ[K] Φ.obj (α ++ g.target))

/-- A disc acting between the intervals `α` and `β`. -/
def actBetween (g : Disc Λ) (α β : List (Λ × Λ)) :
    Φ.obj ((α ++ g.source) ++ β) →ₗ[K] Φ.obj ((α ++ g.target) ++ β) :=
  Φ.perm (IntervalPerm.swapLast α β g.target) ∘ₗ act g (α ++ β) ∘ₗ
    Φ.perm (IntervalPerm.swapLast α g.source β)

/-- The unit at `a`, put after the intervals `α`. -/
def unitAfter (a : Λ) (α : List (Λ × Λ)) : Φ.obj α →ₗ[K] Φ.obj (α ++ [(a, a)]) :=
  act (.unit a) α ∘ₗ Φ.perm (IntervalPerm.ofEq (List.append_nil α).symm)

end IntervalFunctor

theorem arcs_append_drop (L : List Λ) (r : ℕ) (hr : r < L.length) :
    arcs (L.take (r + 1)) ++ arcs (L.drop r) = arcs L := by
  induction L generalizing r with
  | nil => simp at hr
  | cons a L ih =>
    cases r with
    | zero => simp [arcs]
    | succ r =>
      rcases L with _ | ⟨b, L⟩
      · simp at hr
      · have h := ih r (by simpa using hr)
        simp only [arcs, List.take_succ_cons, List.drop_succ_cons, List.tail_cons,
          List.zip_cons_cons, List.cons_append] at h ⊢
        rw [h]

/-- The objects of the block of `s` intervals that begins at position `r`. -/
def block (L : List Λ) (r s : ℕ) : List Λ := (L.drop r).take (s + 1)

/-- The objects that are left when that block becomes one interval. -/
def outer (L : List Λ) (r s : ℕ) : List Λ := L.take (r + 1) ++ L.drop (r + s)

theorem arcs_eq_block (L : List Λ) (r s : ℕ) (h : r + s < L.length) :
    arcs L = (arcs (L.take (r + 1)) ++ arcs (block L r s)) ++ arcs (L.drop (r + s)) := by
  rw [List.append_assoc, block, ← List.drop_drop,
    arcs_append_drop (L.drop r) s (by rw [List.length_drop]; omega),
    arcs_append_drop L r (by omega)]

theorem block_ne_nil (L : List Λ) (r s : ℕ) (h : r + s < L.length) : block L r s ≠ [] :=
  List.ne_nil_of_length_pos (by rw [block, List.length_take, List.length_drop]; omega)

theorem arcs_outer (L : List Λ) (r s : ℕ) (h : r + s < L.length) :
    (arcs (L.take (r + 1)) ++ [span (block L r s) (block_ne_nil L r s h)]) ++
        arcs (L.drop (r + s)) = arcs (outer L r s) := by
  rw [outer, arcs_append _ _ (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
    (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)), List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ List.cons (Prod.ext ?_ ?_) rfl)
  · simp only [span, block, List.head_take, List.head_drop, List.getLast_take]
    simp [List.getElem?_eq_getElem (show r < L.length by omega)]
  · simp only [span, block, List.getLast_take, List.head_drop, List.getLast_drop]
    simp [List.getElem?_eq_getElem (show r + s < L.length by omega)]

theorem length_block (L : List Λ) (r s : ℕ) (h : r + s < L.length) (hs : 2 ≤ s) :
    3 ≤ (block L r s).length := by
  rw [block, List.length_take, List.length_drop]; omega

theorem length_outer (L : List Λ) (r s : ℕ) (h : r + s < L.length) (hs : s + 2 ≤ L.length) :
    3 ≤ (outer L r s).length := by
  rw [outer, List.length_append, List.length_take, List.length_drop]; omega

theorem span_outer (L : List Λ) (r s : ℕ) (h : r + s < L.length) (h₁ : outer L r s ≠ [])
    (h₂ : L ≠ []) : [span (outer L r s) h₁] = [span L h₂] := by
  refine congrArg (fun x => [x]) (Prod.ext ?_ ?_)
  · simp only [span, outer]
    rw [List.head_append_of_ne_nil (List.ne_nil_of_length_pos
      (by rw [List.length_take]; omega)), List.head_take]
  · simp only [span, outer]
    rw [List.getLast_append_of_ne_nil _ (List.ne_nil_of_length_pos
      (by rw [List.length_drop]; omega)), List.getLast_drop]

theorem nil_append_arcs_unit (L : List Λ) (i : ℕ) (hi : i + 1 < L.length)
    (e : L[i] = L[i + 1]) :
    (arcs (L.take (i + 1)) ++ [(L[i], L[i])]) ++ arcs (L.drop (i + 1)) = arcs L := by
  conv_rhs => rw [← List.take_append_drop (i + 1) L,
    arcs_append _ _ (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega))]
  rw [List.append_assoc, List.getLast_take, List.head_drop]
  simp [e, List.getElem?_eq_getElem (show i < L.length by omega)]

theorem arcs_closing_rotate (a c : Λ) (M : List Λ) :
    (arcs (c :: M) ++ [((c :: M).getLast (List.cons_ne_nil _ _), a)]) =
      arcs ((c :: M) ++ [a]) := by
  rw [arcs_append _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil a [])]
  rfl

namespace IntervalFunctor

variable {K : Type w} [CommRing K] (Φ : IntervalFunctor.{w, u, v} K Λ)
  (act : ∀ (g : Disc Λ) (α : List (Λ × Λ)),
    Φ.obj (α ++ g.source) →ₗ[K] Φ.obj (α ++ g.target))

/-- The summand of the A∞ relation on the path `L` in which a block of `s` intervals at position
`r` is composed first. -/
def relationTerm (L : List Λ) (hL : 2 ≤ L.length) (r s : ℕ) (h : r + s < L.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ L.length) (α : List (Λ × Λ)) :
    Φ.obj (α ++ arcs L) →ₗ[K] Φ.obj (α ++ [span L (List.ne_nil_of_length_pos (by omega))]) :=
  Φ.perm (IntervalPerm.ofEq (congrArg (α ++ ·)
      (span_outer L r s h (List.ne_nil_of_length_pos (by have := length_outer L r s h hs'; omega))
        (List.ne_nil_of_length_pos (by omega))))) ∘ₗ
    act (.mult (outer L r s) (by have := length_outer L r s h hs'; omega)) α ∘ₗ
    Φ.perm (IntervalPerm.ofEq (show ((α ++ arcs (L.take (r + 1))) ++
        [span (block L r s) (block_ne_nil L r s h)]) ++ arcs (L.drop (r + s)) =
          α ++ arcs (outer L r s) by
      rw [← arcs_outer L r s h]; simp only [List.append_assoc])) ∘ₗ
    Φ.actBetween act (.mult (block L r s) (by have := length_block L r s h hs; omega)) (α ++ arcs (L.take (r + 1)))
      (arcs (L.drop (r + s))) ∘ₗ
    Φ.perm (IntervalPerm.ofEq (show α ++ arcs L = ((α ++ arcs (L.take (r + 1))) ++
        arcs (block L r s)) ++ arcs (L.drop (r + s)) by
      rw [arcs_eq_block L r s h]; simp only [List.append_assoc]))

/-- The sum of the summands of the A∞ relation with signs `(-1)^(r + s t)`, `t` intervals standing
after the block. -/
def relationSum (L : List Λ) (hL : 2 ≤ L.length) (α : List (Λ × Λ)) :
    Φ.obj (α ++ arcs L) →ₗ[K] Φ.obj (α ++ [span L (List.ne_nil_of_length_pos (by omega))]) :=
  ∑ r ∈ Finset.range L.length, ∑ s ∈ Finset.range L.length,
    if h : r + s < L.length ∧ 2 ≤ s ∧ s + 2 ≤ L.length then
      (((r : ℤ) + s * ((L.length : ℤ) - 1 - r - s)).negOnePow : ℤ) •
        Φ.relationTerm act L hL r s h.1 h.2.1 h.2.2 α
    else 0

/-- The failure of a disc to be a chain map. -/
def discBoundary : ∀ (g : Disc Λ) (α : List (Λ × Λ)),
    Φ.obj (α ++ g.source) →ₗ[K] Φ.obj (α ++ g.target)
  | .mult L _, α => -Φ.relationSum act L (by omega) α
  | .unit _, _ => 0
  | .pairing _ _, _ => 0
  | .copairing _ _, _ => 0

/-- The operation on a path followed by the pairing with the interval that closes it:
`x₁ ⊗ ⋯ ⊗ xₙ₊₁ ↦ ⟨mₙ(x₁, …, xₙ), xₙ₊₁⟩`. -/
def closedOperation (L : List Λ) (h : 3 ≤ L.length) (α : List (Λ × Λ)) :
    Φ.obj ((α ++ arcs L) ++ [(L.getLast (List.ne_nil_of_length_pos (by omega)),
      L.head (List.ne_nil_of_length_pos (by omega)))]) →ₗ[K] Φ.obj α :=
  Φ.perm (IntervalPerm.ofEq (List.append_nil α)) ∘ₗ
    act (.pairing (L.head (List.ne_nil_of_length_pos (by omega)))
      (L.getLast (List.ne_nil_of_length_pos (by omega)))) α ∘ₗ
    Φ.perm (IntervalPerm.ofEq (List.append_assoc α _ _)) ∘ₗ
    Φ.actBetween act (.mult L (by omega)) α [(L.getLast (List.ne_nil_of_length_pos (by omega)),
      L.head (List.ne_nil_of_length_pos (by omega)))]

/-- Moving the first interval `(a, c)` of a closed path to the end. -/
def rotateFirst (a c : Λ) (M : List Λ) (α : List (Λ × Λ)) :
    IntervalPerm ((α ++ arcs (a :: c :: M)) ++
        [((a :: c :: M).getLast (List.cons_ne_nil _ _), a)])
      ((α ++ arcs ((c :: M) ++ [a])) ++
        [(((c :: M) ++ [a]).getLast (by simp), c)]) :=
  ((IntervalPerm.ofEq (show (α ++ arcs (a :: c :: M)) ++
        [((a :: c :: M).getLast (List.cons_ne_nil _ _), a)] =
      (α ++ [(a, c)]) ++ (arcs (c :: M) ++ [((c :: M).getLast (List.cons_ne_nil _ _), a)]) by
    simp only [arcs_cons_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.getLast_cons (List.cons_ne_nil c M)])).trans
    (IntervalPerm.swapLast α [(a, c)] _)).trans
    (IntervalPerm.ofEq (by
      rw [arcs_closing_rotate]
      simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a []), List.getLast_singleton]))

end IntervalFunctor

/-- A unital extended Calabi–Yau A∞ category of dimension `d` with set of objects `Λ`: an h-split
symmetric monoidal functor to complexes on the dg category that discs generate.  There is a
complex at each finite sequence of intervals, with an action of permutations, associative and
symmetric comparison maps that are quasi-isomorphisms, and, acting beside any intervals and
commuting with each other and with the comparison maps by the Koszul rule,

* operations `mₙ` of degree `n - 2` on composable intervals, `n ≥ 2`, with
  `[∂, mₙ] = -∑ (-1)^(r + s t) m_(r+1+t) (1^r ⊗ mₛ ⊗ 1^t)`;
* closed units of degree `0`, neutral for `m₂` and killed by the higher operations;
* a closed symmetric pairing of degree `d` and a closed copairing inverse to it;
* cyclic symmetry of `⟨mₙ(x₁, …, xₙ), xₙ₊₁⟩`, the sign being `(-1)^n` and the Koszul sign.

The functors of the source need not take units to units, so nothing is asked at the empty sequence;
over a field the value there has the homology of the ground field unless all values are acyclic, by
`IntervalFunctor.exists_generator_or_acyclic`.

See more: costello-tcft-calabi-yau p.42
See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.36
Convention: the functor is given on the generators and relations of the disc category, with the signs of Stasheff and Keller where the source leaves them open; as on p. 21 nothing is asked at the empty sequence; any commutative ring is allowed, the source's being a field of characteristic zero. -/
structure UnitalExtendedCalabiYau (K : Type w) [CommRing K] (Λ : Type u) (dim : ℤ)
    extends IntervalFunctor.{w, u, v} K Λ where
  /-- A disc acts beside the intervals `α`. -/
  act : ∀ (g : Disc Λ) (α : List (Λ × Λ)), obj (α ++ g.source) →ₗ[K] obj (α ++ g.target)
  act_mem : ∀ (g : Disc Λ) (α) {p : ℤ} {x : obj (α ++ g.source)},
    x ∈ deg (α ++ g.source) p → act g α x ∈ deg (α ++ g.target) (p + g.deg dim)
  d_act : ∀ (g : Disc Λ) (α) (x : obj (α ++ g.source)),
    d (α ++ g.target) (act g α x) =
      (g.deg dim).negOnePow • act g α (d (α ++ g.source) x) +
        toIntervalFunctor.discBoundary act g α x
  act_perm : ∀ (g : Disc Λ) {α β} (σ : IntervalPerm α β) (x : obj (α ++ g.source)),
    perm (σ.append (IntervalPerm.refl g.target)) (act g α x) =
      act g β (perm (σ.append (IntervalPerm.refl g.source)) x)
  act_comparison : ∀ (g : Disc Λ) (γ α) {p : ℤ} {x : obj γ} (y : obj (α ++ g.source)),
    x ∈ deg γ p → comparison γ (α ++ g.target) (x ⊗ₜ act g α y) =
      (p * g.deg dim).negOnePow • perm (IntervalPerm.ofEq (List.append_assoc γ α g.target))
        (act g (γ ++ α) (perm (IntervalPerm.ofEq (List.append_assoc γ α g.source).symm)
          (comparison γ (α ++ g.source) (x ⊗ₜ y))))
  act_act : ∀ (g h : Disc Λ) (α) (x : obj ((α ++ g.source) ++ h.source)),
    act h (α ++ g.target) (toIntervalFunctor.actBetween act g α h.source x) =
      (g.deg dim * h.deg dim).negOnePow •
        toIntervalFunctor.actBetween act g α h.target (act h (α ++ g.source) x)
  mult_unit_right : ∀ (a b : Λ) (α) (x : obj (α ++ [(a, b)])),
    act (.mult [a, b, b] (by simp)) α
        (perm (IntervalPerm.ofEq (List.append_assoc α [(a, b)] [(b, b)]))
          (toIntervalFunctor.unitAfter act b (α ++ [(a, b)]) x)) = x
  mult_unit_left : ∀ (a b : Λ) (α) (x : obj (α ++ [(a, b)])),
    act (.mult [a, a, b] (by simp)) α
        (perm (IntervalPerm.ofEq (List.append_assoc α [(a, a)] [(a, b)]))
          (perm (IntervalPerm.swapLast α [(a, b)] [(a, a)])
            (toIntervalFunctor.unitAfter act a (α ++ [(a, b)]) x))) = x
  mult_unit_higher : ∀ (L : List Λ) (_ : 4 ≤ L.length) (i : ℕ)
    (hi : i + 1 < L.length) (e : L[i] = L[i + 1]) (α)
    (x : obj ((α ++ arcs (L.take (i + 1))) ++ arcs (L.drop (i + 1)))),
    act (.mult L (by omega)) α
      (perm (IntervalPerm.ofEq (show ((α ++ arcs (L.take (i + 1))) ++ [(L[i], L[i])]) ++
          arcs (L.drop (i + 1)) = α ++ arcs L by
        rw [← nil_append_arcs_unit L i hi e]; simp only [List.append_assoc]))
        (perm (IntervalPerm.swapLast (α ++ arcs (L.take (i + 1))) (arcs (L.drop (i + 1)))
            [(L[i], L[i])])
          (toIntervalFunctor.unitAfter act L[i]
            ((α ++ arcs (L.take (i + 1))) ++ arcs (L.drop (i + 1))) x))) = 0
  pairing_symm : ∀ (a b : Λ) (α) (x : obj (α ++ [(a, b), (b, a)])),
    act (.pairing a b) α x =
      act (.pairing b a) α
        (perm ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)])) x)
  zigzag : ∀ (a b : Λ) (α) (x : obj (α ++ [(a, b)])),
    perm (IntervalPerm.ofEq (show (α ++ []) ++ [(a, b)] = α ++ [(a, b)] by
        rw [List.append_nil]))
      (toIntervalFunctor.actBetween act (.pairing a b) α [(a, b)]
        (perm (IntervalPerm.ofEq (show (α ++ [(a, b)]) ++ [(b, a), (a, b)] =
            (α ++ [(a, b), (b, a)]) ++ [(a, b)] by simp))
          (act (.copairing b a) (α ++ [(a, b)])
            (perm (IntervalPerm.ofEq (List.append_nil (α ++ [(a, b)])).symm) x)))) = x
  cyclic : ∀ (a c : Λ) (M : List Λ) (h : 3 ≤ (a :: c :: M).length)
    (h' : 3 ≤ ((c :: M) ++ [a]).length) (α)
    (x : obj ((α ++ arcs (a :: c :: M)) ++
      [((a :: c :: M).getLast (List.cons_ne_nil _ _), a)])),
    toIntervalFunctor.closedOperation act (a :: c :: M) h α x =
      ((M.length : ℤ) + 1).negOnePow •
        toIntervalFunctor.closedOperation act ((c :: M) ++ [a]) h' α
          (perm (IntervalFunctor.rotateFirst a c M α) x)

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ}

/-- A morphism of extended categories: chain maps at all sequences of intervals that commute with
the permutations, the comparison maps and the discs.

See more: costello-tcft-calabi-yau p.21
-/
@[ext]
structure Hom (Φ Ψ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim) where
  /-- The map at a sequence of intervals. -/
  app : ∀ α, Φ.obj α →ₗ[K] Ψ.obj α
  app_mem : ∀ {α} {p : ℤ} {x : Φ.obj α}, x ∈ Φ.deg α p → app α x ∈ Ψ.deg α p
  d_app : ∀ {α} (x : Φ.obj α),
    app α (Φ.d α x) = Ψ.d α (app α x)
  app_perm : ∀ {α β} (σ : IntervalPerm α β) (x : Φ.obj α),
    app β (Φ.perm σ x) = Ψ.perm σ (app α x)
  app_comparison : ∀ {α β} (x : Φ.obj α) (y : Φ.obj β),
    app (α ++ β) (Φ.comparison α β (x ⊗ₜ y)) = Ψ.comparison α β (app α x ⊗ₜ app β y)
  app_act : ∀ (g : Disc Λ) (α) (x : Φ.obj (α ++ g.source)),
    app (α ++ g.target) (Φ.act g α x) = Ψ.act g α (app (α ++ g.source) x)

/-- Extended categories with their morphisms form a category. -/
instance : Category (UnitalExtendedCalabiYau.{w, u, v} K Λ dim) where
  Hom := Hom
  id Φ :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_perm := fun _ _ => rfl
      app_comparison := fun _ _ => rfl
      app_act := fun _ _ _ => rfl }
  comp f g :=
    { app := fun α => (g.app α).comp (f.app α)
      app_mem := fun h => g.app_mem (f.app_mem h)
      d_app := fun x => (congrArg (g.app _) (f.d_app x)).trans (g.d_app _)
      app_perm := fun σ x => (congrArg (g.app _) (f.app_perm σ x)).trans (g.app_perm σ _)
      app_comparison := fun x y => by simp [f.app_comparison, g.app_comparison]
      app_act := fun j α x => (congrArg (g.app _) (f.app_act j α x)).trans (g.app_act j α _) }

/-- The quasi-isomorphisms of extended categories: at every sequence of intervals the map is
bijective on homology.

See more: costello-tcft-calabi-yau p.22 -/
def quasiIso : MorphismProperty (UnitalExtendedCalabiYau.{w, u, v} K Λ dim) :=
  fun Φ Ψ f => ∀ α, IsHomologyIso (Φ.d α) (Ψ.d α) (f.app α)

end UnitalExtendedCalabiYau

end ChainFactorization
