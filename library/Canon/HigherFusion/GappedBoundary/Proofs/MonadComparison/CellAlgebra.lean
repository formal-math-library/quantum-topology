import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellElements

/-!
# Products of unary elements from one action

Let a presheaf over the cells of the walking right module have the product property, let `a` lie
over the action step and, for every `n`, let `c n` lie over the monad's step from `n` letters to
one and be the only such element that, whiskered by the module and followed by `a`, gives the
iterate of `a`. Then the composites along segments of the `c n` are closed under composition
along rows: no equation has to be assumed.

## Main definitions

* `HigherFusion.CellElements.idMonad`, `idModule`: the identities of words.
* `HigherFusion.CellElements.actionPower`: the iterates of an action.
* `HigherFusion.CellElements.product`: the composite of a list of unary elements.

## Main results

* `HigherFusion.CellElements.product_flatten_vcomp`, `product_replicate_one`
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace HigherFusion

namespace CellElements

open Canon (MultiSimplex)

variable {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} {p : D ⟶ rightModuleCells₂} (hp : IsProductOverSteps p)

include hp

/-- The identity of a word of `n` letters of the monad. -/
def idMonad (n : ℕ) : D.obj (op (biIndex 1 1)) :=
  (exists_identity hp (Fin.succ_ne_zero (0 : Fin 2)) n).choose

/-- The identity of the module after `n` letters of the monad. -/
def idModule (n : ℕ) : D.obj (op (biIndex 1 1)) :=
  (exists_identity hp (Fin.succ_ne_zero (1 : Fin 2)) n).choose

/-- The identity of a word of the monad is an identity. -/
theorem isIdentityStep_idMonad (n : ℕ) : IsIdentityStep (idMonad hp n) :=
  (exists_identity hp (Fin.succ_ne_zero (0 : Fin 2)) n).choose_spec.1

/-- The shape of the identity of a word of the monad. -/
theorem shaped_idMonad (n : ℕ) : Shaped p (idMonad hp n) 1 n n :=
  (exists_identity hp (Fin.succ_ne_zero (0 : Fin 2)) n).choose_spec.2

/-- The identity of a word of the module is an identity. -/
theorem isIdentityStep_idModule (n : ℕ) : IsIdentityStep (idModule hp n) :=
  (exists_identity hp (Fin.succ_ne_zero (1 : Fin 2)) n).choose_spec.1

/-- The shape of the identity of a word of the module. -/
theorem shaped_idModule (n : ℕ) : Shaped p (idModule hp n) 2 n n :=
  (exists_identity hp (Fin.succ_ne_zero (1 : Fin 2)) n).choose_spec.2

/-- The identity of two words side by side. -/
theorem hcomp_idMonad (n k : ℕ) : hcomp (idMonad hp n) (idMonad hp k) = idMonad hp (n + k) :=
  eq_of_isIdentityStep hp
    (isIdentityStep_hcomp hp (isIdentityStep_idMonad hp n) (shaped_idMonad hp n)
      (isIdentityStep_idMonad hp k) (shaped_idMonad hp k))
    (isIdentityStep_idMonad hp _) ((shaped_idMonad hp n).hcomp hp (shaped_idMonad hp k))
    (shaped_idMonad hp _)

variable (a : D.obj (op (biIndex 1 1)))

/-- The iterates of an action: it takes the letters of the monad one by one. -/
def actionPower : ℕ → D.obj (op (biIndex 1 1))
  | 0 => idModule hp 0
  | n + 1 => vcomp (hcomp (idMonad hp 1) (actionPower n)) a

variable {a} (ha : Shaped p a 2 1 0)

include ha

/-- The iterate of an action takes `n` letters to none. -/
theorem shaped_actionPower (n : ℕ) : Shaped p (actionPower hp a n) 2 n 0 := by
  induction n with
  | zero => exact shaped_idModule hp 0
  | succ n ih =>
    have h := ((shaped_idMonad hp 1).hcomp hp ih).vcomp hp ha
    rwa [Nat.add_comm 1 n] at h

/-- The iterate of a sum is that of the second part followed by that of the first. -/
theorem actionPower_add (n k : ℕ) : vcomp (hcomp (idMonad hp n) (actionPower hp a k))
    (actionPower hp a n) = actionPower hp a (n + k) := by
  have sk := shaped_actionPower hp ha k
  induction n with
  | zero =>
    rw [idStep_hcomp hp (isIdentityStep_idMonad hp 0) (shaped_idMonad hp 0) sk, Nat.zero_add]
    exact vcomp_idStep hp (isIdentityStep_idModule hp 0) (shaped_idModule hp 0) sk
  | succ n ih =>
    have s₁ := shaped_idMonad hp 1
    have sn := shaped_idMonad hp n
    have snk := sn.hcomp hp sk
    have sp := shaped_actionPower hp ha n
    have e : idMonad hp (n + 1) = hcomp (idMonad hp 1) (idMonad hp n) := by
      rw [hcomp_idMonad hp, Nat.add_comm]
    rw [e, hcomp_assoc hp s₁ sn sk, Nat.add_right_comm, actionPower, actionPower, ← ih,
      ← vcomp_assoc hp (s₁.hcomp hp snk) (s₁.hcomp hp sp) ha,
      vcomp_hcomp_interchange hp s₁ s₁ snk sp,
      vcomp_idStep hp (isIdentityStep_idMonad hp 1) s₁ s₁]

variable {c : ℕ → D.obj (op (biIndex 1 1))} (hc : ∀ n, Shaped p (c n) 1 n 1)
  (hca : ∀ n, vcomp (hcomp (c n) (idModule hp 0)) a = actionPower hp a n)
  (hinj : ∀ n x, Shaped p x 1 n 1 →
    vcomp (hcomp x (idModule hp 0)) a = actionPower hp a n → x = c n)

omit ha in
/-- The composite along segments of the unary elements of a list. -/
def product (c : ℕ → D.obj (op (biIndex 1 1))) : List ℕ → D.obj (op (biIndex 1 1))
  | [] => idMonad hp 0
  | k :: L => hcomp (c k) (product c L)

include hc

omit ha in
/-- The shape of a product. -/
theorem shaped_product (L : List ℕ) : Shaped p (product hp c L) 1 L.sum L.length := by
  induction L with
  | nil => exact shaped_idMonad hp 0
  | cons k L ih =>
    have h := (hc k).hcomp hp ih
    rwa [Nat.add_comm 1] at h

omit ha in
/-- The product of an appended list. -/
theorem product_append (L L' : List ℕ) :
    product hp c (L ++ L') = hcomp (product hp c L) (product hp c L') := by
  induction L with
  | nil => exact (idStep_hcomp hp (isIdentityStep_idMonad hp 0) (shaped_idMonad hp 0)
      (shaped_product hp hc L')).symm
  | cons k L ih =>
    rw [List.cons_append, product, ih, product,
      hcomp_assoc hp (hc k) (shaped_product hp hc L) (shaped_product hp hc L')]

include hca

/-- A product of unary elements takes the iterate of its target to that of its source. -/
theorem product_hcomp_vcomp (L : List ℕ) :
    vcomp (hcomp (product hp c L) (idModule hp 0)) (actionPower hp a L.length) =
      actionPower hp a L.sum := by
  have s₀ := shaped_idModule hp 0
  induction L with
  | nil =>
    change vcomp (hcomp (idMonad hp 0) (idModule hp 0)) (idModule hp 0) = idModule hp 0
    rw [idStep_hcomp hp (isIdentityStep_idMonad hp 0) (shaped_idMonad hp 0) s₀,
      idStep_vcomp hp (isIdentityStep_idModule hp 0) s₀ s₀]
  | cons k L ih =>
    have sL := shaped_product hp hc L
    have sm := shaped_actionPower hp ha L.length
    have s₁ := shaped_idMonad hp 1
    have sk := shaped_idMonad hp k
    have sn := shaped_actionPower hp ha L.sum
    rw [product, List.length_cons, List.sum_cons, actionPower,
      hcomp_assoc hp (hc k) sL s₀,
      ← vcomp_assoc hp ((hc k).hcomp hp (sL.hcomp hp s₀)) (s₁.hcomp hp sm) ha,
      vcomp_hcomp_interchange hp (hc k) s₁ (sL.hcomp hp s₀) sm,
      vcomp_idStep hp (isIdentityStep_idMonad hp 1) s₁ (hc k), ih]
    have e : hcomp (c k) (actionPower hp a L.sum) =
        vcomp (hcomp (idMonad hp k) (actionPower hp a L.sum)) (hcomp (c k) (idModule hp 0)) := by
      rw [vcomp_hcomp_interchange hp sk (hc k) sn s₀,
        idStep_vcomp hp (isIdentityStep_idMonad hp k) sk (hc k),
        vcomp_idStep hp (isIdentityStep_idModule hp 0) s₀ sn]
    rw [e, vcomp_assoc hp (sk.hcomp hp sn) ((hc k).hcomp hp s₀) ha, hca,
      actionPower_add hp ha]

include hinj

omit hca hc ha in
/-- The only unary element on one letter is the identity. -/
theorem unary_one : c 1 = idMonad hp 1 :=
  (hinj 1 _ (shaped_idMonad hp 1) rfl).symm

omit hca hc ha in
/-- The product of ones is the identity. -/
theorem product_replicate_one (n : ℕ) :
    product hp c (List.replicate n 1) = idMonad hp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, product, ih, unary_one hp hinj, hcomp_idMonad hp,
      Nat.add_comm]

/-- A product followed by a unary element is the unary element. -/
theorem product_vcomp_unary (L : List ℕ) : vcomp (product hp c L) (c L.length) = c L.sum := by
  have s₀ := shaped_idModule hp 0
  have sL := shaped_product hp hc L
  refine hinj _ _ (sL.vcomp hp (hc _)) ?_
  have e : hcomp (vcomp (product hp c L) (c L.length)) (idModule hp 0) =
      vcomp (hcomp (product hp c L) (idModule hp 0)) (hcomp (c L.length) (idModule hp 0)) := by
    rw [vcomp_hcomp_interchange hp sL (hc _) s₀ s₀,
      idStep_vcomp hp (isIdentityStep_idModule hp 0) s₀ s₀]
  rw [e, vcomp_assoc hp (sL.hcomp hp s₀) ((hc _).hcomp hp s₀) ha, hca,
    product_hcomp_vcomp hp ha hc hca]

/-- **Products are closed under composition along rows.** -/
theorem product_flatten_vcomp (L : List (List ℕ)) :
    vcomp (product hp c L.flatten) (product hp c (L.map List.length)) =
      product hp c (L.map List.sum) := by
  induction L with
  | nil =>
    exact idStep_vcomp hp (isIdentityStep_idMonad hp 0) (shaped_idMonad hp 0) (shaped_idMonad hp 0)
  | cons g L ih =>
    have sr := shaped_product hp hc L.flatten
    rw [List.length_flatten] at sr
    have sl := shaped_product hp hc (L.map List.length)
    rw [List.flatten_cons, product_append hp hc, List.map_cons, List.map_cons, product, product,
      vcomp_hcomp_interchange hp (shaped_product hp hc g) (hc g.length) sr sl, ih,
      product_vcomp_unary hp ha hc hca hinj]

end CellElements

end HigherFusion
