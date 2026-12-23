/-
The functionals of closed discs of an extended Calabi–Yau category.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.IntervalOperator

/-!
# Functionals of closed discs

A disc with `n` boundary slots gives a functional on the intervals at its slots: the pairing with
the unit for `n = 1`, the pairing for `n = 2`, and the operation followed by the pairing, with the
sign `(-1) ^ ((d + 1) (n + 1))`, for `n ≥ 3`.  These and the copairings commute by the Koszul
rule, and the functional of a disc changes by `(-1) ^ (n - 3)` under rotation.

## Main definitions

* `ChainFactorization.closedArcs`: the intervals of a closed path of objects.
* `ChainFactorization.UnitalExtendedCalabiYau.discFunctional`: the functional of a disc.

## Main results

* `ChainFactorization.UnitalExtendedCalabiYau.commute_discFunctional`: the Koszul rule.
* `ChainFactorization.UnitalExtendedCalabiYau.discFunctional_rotate`: cyclic symmetry.
* `ChainFactorization.UnitalExtendedCalabiYau.copairing_symm`: symmetry of the copairing.
-/

universe w u v

open scoped TensorProduct

namespace ChainFactorization

variable {Λ : Type u}

/-- The intervals of the closed path through the objects of `L`, the closing one last. -/
def closedArcs : List Λ → List (Λ × Λ)
  | [] => []
  | a :: L => arcs (a :: L) ++ [((a :: L).getLast (List.cons_ne_nil _ _), a)]

namespace IntervalFunctor.Operator

variable {K : Type w} [CommRing K] {Φ : IntervalFunctor.{w, u, v} K Λ}
  {A B C A' B' : List (Λ × Λ)} {p q r : ℤ}

/-- A multiple of an operator. -/
def scale (f : Φ.Operator A B p) (c : ℤˣ) : Φ.Operator A B p where
  app α := c • f.app α
  app_mem hx := by
    rw [LinearMap.smul_apply, Units.smul_def]
    exact zsmul_mem (f.app_mem hx) _
  app_perm σ x := by
    simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower, f.app_perm]
  app_comparison γ α {s x} y hx := by
    simp only [LinearMap.smul_apply, TensorProduct.tmul_smul, LinearMap.map_smul_of_tower,
      f.app_comparison γ α _ hx, smul_smul, mul_comm c]

/-- An operator read in an equal degree. -/
def castDeg (f : Φ.Operator A B p) (h : p = q) : Φ.Operator A B q where
  app := f.app
  app_mem hx := h ▸ f.app_mem hx
  app_perm := f.app_perm
  app_comparison γ α {_ _} y hx := h ▸ f.app_comparison γ α y hx

/-- Commutation passes to multiples. -/
theorem Commute.scale {f : Φ.Operator A B p} {g : Φ.Operator A' B' q} (h : f.Commute g) (c : ℤˣ) :
    (f.scale c).Commute g := by
  intro α x
  have H := h α x
  simp only [Operator.between, Operator.scale, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.map_smul_of_tower] at H ⊢
  rw [H, smul_smul, smul_smul, mul_comm]

/-- Commutation does not depend on how the degree is written. -/
theorem Commute.castDeg {f : Φ.Operator A B p} {g : Φ.Operator A' B' q} (h : f.Commute g)
    (e : p = r) : (f.castDeg e).Commute g := by
  subst e
  exact h

end IntervalFunctor.Operator

open IntervalFunctor

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- A generating disc as an operator. -/
def discOperator (g : Disc Λ) : Φ.Operator g.source g.target (g.deg dim) where
  app := Φ.act g
  app_mem hx := Φ.act_mem g _ hx
  app_perm σ x := Φ.act_perm g σ x
  app_comparison γ α {_ _} y hx := Φ.act_comparison g γ α y hx

/-- Generating discs commute by the Koszul rule. -/
theorem commute_discOperator (g h : Disc Λ) : (Φ.discOperator g).Commute (Φ.discOperator h) :=
  fun α x => Φ.act_act g h α x

/-- The sign of the functional of a disc with `n ≠ 2` slots. -/
def discSign (dim : ℤ) (n : ℕ) : ℤˣ := ((dim + 1) * ((n : ℤ) + 1)).negOnePow

/-- The functional of the disc whose slots carry the intervals of the closed path `L`. -/
def discFunctional :
    ∀ L : List Λ, L ≠ [] → Φ.Operator (closedArcs L) [] (((L.length - 3 : ℕ) : ℤ) + dim)
  | [], h => absurd rfl h
  | [a], _ =>
    ((((Φ.discOperator (.unit a)).whisker [(a, a)]).comp (Φ.discOperator (.pairing a a))).scale
      (discSign dim 1)).castDeg (by simp [Disc.deg])
  | [a, b], _ => (Φ.discOperator (.pairing a b)).castDeg (by simp [Disc.deg])
  | a :: b :: c :: M, _ =>
    ((((Φ.discOperator (.mult (a :: b :: c :: M) (by simp))).whisker
        [((a :: b :: c :: M).getLast (List.cons_ne_nil _ _), a)]).comp
      (Φ.discOperator (.pairing a ((a :: b :: c :: M).getLast (List.cons_ne_nil _ _))))).scale
        (discSign dim (M.length + 3))).castDeg (by simp [Disc.deg]; omega)

/-- What commutes with all generating discs commutes with every functional. -/
theorem commute_discFunctional_of {A B : List (Λ × Λ)} {q : ℤ} {g : Φ.Operator A B q}
    (h : ∀ e, (Φ.discOperator e).Commute g) :
    ∀ (L : List Λ) (hL : L ≠ []), (Φ.discFunctional L hL).Commute g
  | [], hL => absurd rfl hL
  | [_], _ => ((((h _).whisker _).comp_left (h _)).scale _).castDeg (by simp [Disc.deg])
  | [_, _], _ => (h _).castDeg (by simp [Disc.deg])
  | _ :: _ :: _ :: _, _ =>
    ((((h _).whisker _).comp_left (h _)).scale _).castDeg (by simp [Disc.deg]; omega)

/-- A functional commutes with the generating discs, in particular with the copairings. -/
theorem commute_discFunctional_discOperator (L : List Λ) (hL : L ≠ []) (g : Disc Λ) :
    (Φ.discFunctional L hL).Commute (Φ.discOperator g) :=
  Φ.commute_discFunctional_of (fun e => Φ.commute_discOperator e g) L hL

/-- Two functionals commute. -/
theorem commute_discFunctional (L M : List Λ) (hL : L ≠ []) (hM : M ≠ []) :
    (Φ.discFunctional L hL).Commute (Φ.discFunctional M hM) :=
  Φ.commute_discFunctional_of
    (fun e => (Φ.commute_discFunctional_discOperator M hM e).symm) L hL

/-- The closed path read from its second object. -/
theorem closedArcs_cons (a c : Λ) (M : List Λ) :
    closedArcs (a :: c :: M) =
      [(a, c)] ++ (arcs (c :: M) ++ [((c :: M).getLast (List.cons_ne_nil _ _), a)]) := by
  simp only [closedArcs, arcs_cons_cons, List.cons_append, List.nil_append,
    List.getLast_cons (List.cons_ne_nil c M)]

/-- The rotated closed path. -/
theorem closedArcs_snoc (a c : Λ) (M : List Λ) :
    closedArcs (c :: (M ++ [a])) =
      (arcs (c :: M) ++ [((c :: M).getLast (List.cons_ne_nil _ _), a)]) ++ [(a, c)] := by
  rw [arcs_closing_rotate a c M]
  simp only [closedArcs, List.cons_append]
  simp

/-- Moving the first interval of a closed path to the end. -/
def rotation (a c : Λ) (M : List Λ) :
    IntervalPerm (closedArcs (a :: c :: M)) (closedArcs (c :: (M ++ [a]))) :=
  ((IntervalPerm.ofEq (closedArcs_cons a c M)).trans (IntervalPerm.swap _ _)).trans
    (IntervalPerm.ofEq (closedArcs_snoc a c M).symm)

/-- The positions under a rotation. -/
theorem val_rotation (a c : Λ) (M : List Λ) (i : Fin (closedArcs (a :: c :: M)).length) :
    ((rotation a c M).equiv i : ℕ) =
      if (i : ℕ) < 1 then (arcs (c :: M)).length + 1 + i else i - 1 := by
  rw [rotation, IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_trans,
    IntervalPerm.val_swap, IntervalPerm.val_ofEq]
  simp

/-- The functional of a disc with at least three slots is the closed operation. -/
theorem discFunctional_eq_closedOperation :
    ∀ (a : Λ) (L : List Λ) (h : 3 ≤ (a :: L).length) (α : List (Λ × Λ))
      (x : Φ.obj (α ++ closedArcs (a :: L))),
    (Φ.discFunctional (a :: L) (List.cons_ne_nil _ _)).app α x =
      discSign dim (a :: L).length • Φ.perm (IntervalPerm.ofEq (List.append_nil α).symm)
        (Φ.toIntervalFunctor.closedOperation Φ.act (a :: L) h α
          (Φ.perm (IntervalPerm.ofEq (List.append_assoc α _ _).symm) x))
  | a, [], h, _, _ => absurd h (by simp)
  | a, [_], h, _, _ => absurd h (by simp)
  | a, b :: c :: M, h, α, x => by
    simp only [discFunctional, Operator.castDeg, Operator.scale, Operator.comp, Operator.whisker,
      discOperator, IntervalFunctor.closedOperation, LinearMap.comp_apply,
      ← Φ.perm_trans]
    rw [show ∀ h h', (IntervalPerm.ofEq (α := α ++ []) (β := α) h).trans (IntervalPerm.ofEq h') =
      IntervalPerm.refl _ from fun h h' => IntervalPerm.ext_val fun _ => rfl, Φ.perm_refl]
    rfl

/-- A disc changes by `(-1) ^ (n - 3)` when its first slot becomes the last. -/
theorem discFunctional_rotate (a c : Λ) (M : List Λ) (α : List (Λ × Λ))
    (x : Φ.obj (α ++ closedArcs (a :: c :: M))) :
    (Φ.discFunctional (a :: c :: M) (List.cons_ne_nil _ _)).app α x =
      (((a :: c :: M).length - 3 : ℕ) : ℤ).negOnePow •
        (Φ.discFunctional (c :: (M ++ [a])) (List.cons_ne_nil _ _)).app α
          (Φ.perm ((IntervalPerm.refl α).append (rotation a c M)) x) := by
  match M with
  | [] =>
    simp only [discFunctional, List.nil_append, Operator.castDeg, discOperator, List.length_cons,
      List.length_nil]
    refine (Φ.pairing_symm a c α x).trans ?_
    rw [show rotation a c [] = IntervalPerm.swap [(a, c)] [(c, a)] from
      IntervalPerm.ext_val fun i => by
        refine (val_rotation a c [] i).trans (Eq.trans ?_ (IntervalPerm.val_swap i).symm)
        simp [arcs]]
    simp
    rfl
  | b :: N =>
    have e : (((a :: c :: b :: N).length - 3 : ℕ) : ℤ).negOnePow =
        (((b :: N).length : ℤ) + 1).negOnePow := by
      rw [Int.negOnePow_eq_iff]
      exact ⟨-1, by simp; omega⟩
    have hlen : 3 ≤ (a :: c :: b :: N).length := by simp
    have hlen' : 3 ≤ (c :: (b :: N ++ [a])).length := by simp
    rw [e, discFunctional_eq_closedOperation Φ a _ hlen,
      discFunctional_eq_closedOperation Φ c _ hlen']
    refine (congrArg (fun z => discSign dim (a :: c :: b :: N).length •
      Φ.perm (IntervalPerm.ofEq (List.append_nil α).symm) z)
        (Φ.cyclic a c (b :: N) hlen hlen' α _)).trans ?_
    rw [LinearMap.map_smul_of_tower]
    rw [smul_smul, smul_smul, mul_comm, show discSign dim (a :: c :: b :: N).length =
      discSign dim (c :: (b :: N ++ [a])).length by simp]
    refine congrArg (fun z => ((((b :: N).length : ℤ) + 1).negOnePow *
      discSign dim (c :: (b :: N ++ [a])).length) •
        Φ.perm (IntervalPerm.ofEq (List.append_nil α).symm)
          (Φ.toIntervalFunctor.closedOperation Φ.act (c :: (b :: N ++ [a])) hlen' α z))
      (((Φ.perm_trans _ _ x).symm.trans ?_).trans (Φ.perm_trans _ _ x))
    refine congrArg (fun σ => Φ.perm σ x) ?_
    refine IntervalPerm.ext_val fun i => ?_
    have hi := i.isLt
    simp only [List.length_append, closedArcs, List.length_cons, List.length_nil] at hi
    simp only [IntervalFunctor.rotateFirst]
    erw [IntervalPerm.val_trans, IntervalPerm.val_trans, IntervalPerm.val_ofEq,
      IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_ofEq, IntervalPerm.val_ofEq, IntervalPerm.val_append]
    simp only [IntervalPerm.val_refl]
    simp only [val_rotation, List.length_append, List.length_cons, List.length_nil, arcs,
      List.length_zip, List.tail_cons] at hi ⊢
    · split_ifs <;> omega
    · rfl

/-- The pairing of two opposite intervals as an operator. -/
abbrev pairingOperator (a b : Λ) : Φ.Operator ([(a, b)] ++ [(b, a)]) [] dim :=
  Φ.discOperator (.pairing a b)

/-- The copairing of two opposite intervals as an operator. -/
abbrev copairingOperator (a b : Λ) : Φ.Operator [] ([(a, b)] ++ [(b, a)]) (-dim) :=
  Φ.discOperator (.copairing a b)

/-- The zigzag law for the two operators. -/
theorem zigzag_operator (a b : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [(a, b)])) :
    Φ.perm (IntervalPerm.ofEq (show (α ++ []) ++ [(a, b)] = α ++ [(a, b)] by simp))
      (Φ.perm (IntervalPerm.swapLast α [(a, b)] [])
        ((Φ.pairingOperator a b).app (α ++ [(a, b)])
          (Φ.perm (IntervalPerm.swapLast α ([(a, b)] ++ [(b, a)]) [(a, b)])
            (Φ.perm ((IntervalPerm.ofEq (List.append_assoc (α ++ [(a, b)])
              [(b, a)] [(a, b)]).symm).trans
                ((IntervalPerm.ofEq (List.append_assoc α [(a, b)] [(b, a)])).append
                  (IntervalPerm.refl [(a, b)])))
              ((Φ.copairingOperator b a).app (α ++ [(a, b)])
                (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ [(a, b)])).symm) x)))))) = x :=
  Eq.trans (by
    refine congrArg _ (congrArg _ (congrArg _ (congrArg _ ?_)))
    exact congrArg (fun σ => Φ.perm σ _) (IntervalPerm.ext_val fun i => by
      have := i.isLt
      simp only [IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_append,
        IntervalPerm.refl, Equiv.refl_apply, List.length_append, List.length_cons,
        List.length_nil] at this ⊢
      repeat' split_ifs
      all_goals omega)) (Φ.zigzag a b α x)

/-- Adding no intervals is natural. -/
theorem perm_nil_symm {α β : List (Λ × Λ)} (σ : IntervalPerm α β) (x : Φ.obj α) :
    Φ.perm (IntervalPerm.ofEq (List.append_nil β).symm) (Φ.perm σ x) =
      Φ.perm (σ.append (IntervalPerm.refl []))
        (Φ.perm (IntervalPerm.ofEq (List.append_nil α).symm) x) := by
  rw [← Φ.perm_trans, ← Φ.perm_trans]
  congr 2
  refine IntervalPerm.ext_val fun i => ?_
  rw [IntervalPerm.val_trans, IntervalPerm.val_trans, IntervalPerm.val_ofEq,
    IntervalPerm.val_append]
  have h : ((IntervalPerm.ofEq (List.append_nil α).symm).equiv i : ℕ) < α.length := i.isLt
  simp only [dif_pos h]
  rfl

/-- From `p q r t` to `q t p r`. -/
def pairOff (α : List (Λ × Λ)) (p q r t : Λ × Λ) :
    IntervalPerm ((α ++ ([p] ++ [q])) ++ ([r] ++ [t])) ((α ++ ([q] ++ [t])) ++ ([p] ++ [r])) :=
  ((IntervalPerm.ofEq (List.append_assoc α ([p] ++ [q]) ([r] ++ [t]))).trans
    ((IntervalPerm.refl α).append
      ((((IntervalPerm.swap [p] [q]).append (IntervalPerm.refl ([r] ++ [t]))).trans
        (IntervalPerm.ofEq (List.append_assoc [q] [p] ([r] ++ [t])))).trans
          (((IntervalPerm.refl [q]).append
            (((IntervalPerm.ofEq (List.append_assoc [p] [r] [t]).symm).trans
              (IntervalPerm.swap ([p] ++ [r]) [t])))).trans
            (IntervalPerm.ofEq (List.append_assoc [q] [t] ([p] ++ [r])).symm))))).trans
    (IntervalPerm.ofEq (List.append_assoc α ([q] ++ [t]) ([p] ++ [r])).symm)

/-- Two copairings, one interval of each paired off: the zigzag. -/
theorem pairing_copairing_copairing (a b : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [])) :
    Φ.perm (IntervalPerm.ofEq (List.append_nil _))
      ((Φ.pairingOperator a b).app (α ++ ([(b, a)] ++ [(a, b)]))
        (Φ.perm (pairOff α (a, b) (b, a) (b, a) (a, b))
          ((Φ.copairingOperator b a).app (α ++ ([(a, b)] ++ [(b, a)]))
            (Φ.perm (IntervalPerm.ofEq (List.append_nil _).symm)
              ((Φ.copairingOperator a b).app α x))))) =
      Φ.perm ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)]))
        ((Φ.copairingOperator a b).app α x) := by
  set y := (Φ.copairingOperator a b).app α x
  have hz := Φ.zigzag_operator a b (α ++ [(b, a)]) (Φ.perm
    (((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)])).trans
      (IntervalPerm.ofEq (List.append_assoc α [(b, a)] [(a, b)]).symm)) y)
  rw [perm_nil_symm, ← (Φ.copairingOperator b a).app_perm] at hz
  have h2 := congrArg (Φ.perm (IntervalPerm.ofEq (List.append_assoc α [(b, a)] [(a, b)]))) hz
  simp only [← Φ.perm_trans] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · refine (Φ.pairingOperator a b).app_congr
      (IntervalPerm.ofEq (List.append_assoc α [(b, a)] [(a, b)]).symm) ?_ ?_ _
    · refine IntervalPerm.ext_val fun i => ?_
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
        IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
        List.length_append, List.length_cons, List.length_nil]
      (repeat' split_ifs) <;> omega
    · simp only [pairOff]
      refine IntervalPerm.ext (Equiv.ext ?_)
      simp only [IntervalPerm.forall_append, IntervalPerm.trans_equiv, IntervalPerm.append_inl,
        IntervalPerm.append_inr, IntervalPerm.refl_equiv, IntervalPerm.swap_inl,
        IntervalPerm.swap_inr, IntervalPerm.swapLast_inl_inl, IntervalPerm.swapLast_inl_inr,
        IntervalPerm.swapLast_inr, IntervalPerm.assoc_inl_inl, IntervalPerm.assoc_inl_inr,
        IntervalPerm.assoc_inr, IntervalPerm.assoc_symm_inl, IntervalPerm.assoc_symm_inr_inl,
        IntervalPerm.assoc_symm_inr_inr, implies_true, and_self]
  · congr 2

/-- Two copairings commute. -/
theorem copairing_copairing (a b : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [])) :
    (Φ.copairingOperator b a).app (α ++ ([(a, b)] ++ [(b, a)]))
        (Φ.perm (IntervalPerm.ofEq (List.append_nil _).symm)
          ((Φ.copairingOperator a b).app α x)) =
      (-dim * -dim).negOnePow •
        Φ.perm (IntervalPerm.swapLast α ([(b, a)] ++ [(a, b)]) ([(a, b)] ++ [(b, a)]))
          ((Φ.copairingOperator a b).app (α ++ ([(b, a)] ++ [(a, b)]))
            (Φ.perm (IntervalPerm.ofEq (List.append_nil _).symm)
              ((Φ.copairingOperator b a).app α x))) := by
  have h := Φ.commute_discOperator (.copairing a b) (.copairing b a) α
    (Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl [])) x)
  change (Φ.copairingOperator b a).app (α ++ ([(a, b)] ++ [(b, a)]))
      ((Φ.copairingOperator a b).between α [] _) = (-dim * -dim).negOnePow •
        (Φ.copairingOperator a b).between α ([(b, a)] ++ [(a, b)])
          ((Φ.copairingOperator b a).app (α ++ []) _) at h
  simp only [Operator.between, LinearMap.comp_apply] at h
  rw [← (Φ.copairingOperator b a).app_perm] at h
  simp only [← Φ.perm_trans] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    rw [← Φ.perm_refl (α ++ []) x]
    simp only [← Φ.perm_trans]
    refine (Φ.copairingOperator a b).app_congr (IntervalPerm.ofEq (List.append_nil α).symm) ?_ ?_ x
    · refine IntervalPerm.ext_val fun i => ?_
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
        IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
        List.length_append, List.length_cons, List.length_nil]
      (repeat' split_ifs) <;> omega
    · refine IntervalPerm.ext_val fun i => ?_
      have := i.isLt
      simp only [List.length_append, List.length_nil] at this
      simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
        IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
        List.length_append, List.length_nil]
      (repeat' split_ifs) <;> omega
  · congr 5
    refine IntervalPerm.ext_val fun i => ?_
    have := i.isLt
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
      List.length_append, List.length_cons, List.length_nil]
    (repeat' split_ifs) <;> omega

/-- The copairing is symmetric up to `(-1) ^ d`. -/
theorem copairing_symm (a b : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [])) :
    Φ.perm ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)]))
        ((Φ.copairingOperator a b).app α x) =
      dim.negOnePow • (Φ.copairingOperator b a).app α x := by
  rw [← pairing_copairing_copairing, copairing_copairing]
  have h' := Φ.pairing_copairing_copairing b a α x
  have hsw : ∀ (δ : List (Λ × Λ)) (z : Φ.obj (δ ++ ([(a, b)] ++ [(b, a)]))),
      (Φ.pairingOperator a b).app δ z = (Φ.pairingOperator b a).app δ
        (Φ.perm ((IntervalPerm.refl δ).append (IntervalPerm.swap [(a, b)] [(b, a)])) z) :=
    fun δ z => Φ.pairing_symm a b δ z
  simp only [LinearMap.map_smul_of_tower, hsw, ← Φ.perm_trans]
  rw [show (-dim * -dim).negOnePow = dim.negOnePow by
    rw [neg_mul_neg, Int.negOnePow_eq_iff]; exact Int.even_sub.2 (by simp [Int.even_mul])]
  congr 1
  have h2 := congrArg
    (Φ.perm ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)]))) h'
  simp only [← Φ.perm_trans] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · refine (Φ.pairingOperator b a).app_congr
      ((IntervalPerm.refl α).append (IntervalPerm.swap [(b, a)] [(a, b)])) ?_ ?_ _
    · refine IntervalPerm.ext_val fun i => ?_
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [IntervalPerm.val_trans, IntervalPerm.val_ofEq,
        IntervalPerm.val_append, IntervalPerm.val_swap, IntervalPerm.refl, Equiv.refl_apply,
        List.length_append, List.length_cons, List.length_nil]
      (repeat' split_ifs) <;> omega
    · simp only [pairOff]
      refine IntervalPerm.ext (Equiv.ext ?_)
      simp only [IntervalPerm.forall_append, IntervalPerm.trans_equiv, IntervalPerm.append_inl,
        IntervalPerm.append_inr, IntervalPerm.refl_equiv, IntervalPerm.swap_inl,
        IntervalPerm.swap_inr, IntervalPerm.swapLast_inl_inl, IntervalPerm.swapLast_inl_inr,
        IntervalPerm.swapLast_inr, IntervalPerm.assoc_inl_inl, IntervalPerm.assoc_inl_inr,
        IntervalPerm.assoc_inr, IntervalPerm.assoc_symm_inl, IntervalPerm.assoc_symm_inr_inl,
        IntervalPerm.assoc_symm_inr_inr, implies_true, and_self]
  · rw [IntervalPerm.append_swap_trans_swap, Φ.perm_refl]

end UnitalExtendedCalabiYau

end ChainFactorization
