import Canon.FoamCategories.Webster.Proofs.RedKLR.Positions

/-!
# Bare crossings as KLR crossings

In the KLR algebra of the extended datum modulo red dots, the diagrams from the order of the
exchanged labels to that of the labels carry the actions of the two algebras of Stendhal
diagrams, and the crossing of the two red colours satisfies the relations of a bare crossing.

## Main definitions

* `FloerLinks.Webster.RedKLR.crossingSpace`: the diagrams between the two orders.
* `FloerLinks.Webster.RedKLR.crossingMap`: the map from `B̃_w` to them.

## Main statements

* `FloerLinks.Webster.RedKLR.crossingMap_top`, `FloerLinks.Webster.RedKLR.crossingMap_bottom`:
  it respects the two actions.
* `FloerLinks.Webster.RedKLR.crossingMap_crossingClass`: the value of a bare crossing.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redEmbedding Realises)
open KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

section Sandwich

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The elements fixed by `E` on the left and by `F` on the right. -/
def sandwich (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A] (E F : A) :
    Submodule k A where
  carrier := {y | E * y = y ∧ y * F = y}
  add_mem' {a b} ha hb := ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  smul_mem' c a ha := ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩

variable (φ : B →ₗ[k] A) (hφ : ∀ b c, φ (b * c) = φ b * φ c) {E F : A}

/-- A multiplicative map with value `E` at `1` acts from the left. -/
def sandwichLeft (h1 : φ 1 = E) : B →ₐ[k] Module.End k (sandwich k E F) :=
  AlgHom.ofLinearMap
    { toFun := fun b =>
        { toFun := fun y => ⟨φ b * y.1,
            (mul_assoc _ _ _).symm.trans
              (congrArg (· * y.1) (show E * φ b = φ b by rw [← h1, ← hφ, one_mul])),
            by rw [mul_assoc, y.2.2]⟩
          map_add' := fun y z => Subtype.ext (mul_add _ _ _)
          map_smul' := fun c y => Subtype.ext (mul_smul_comm c _ _) }
      map_add' := fun b c => LinearMap.ext fun y => Subtype.ext <| by
        show φ (b + c) * y.1 = φ b * y.1 + φ c * y.1
        rw [map_add, add_mul]
      map_smul' := fun r b => LinearMap.ext fun y => Subtype.ext <| by
        show φ (r • b) * y.1 = r • (φ b * y.1)
        rw [map_smul, smul_mul_assoc] }
    (LinearMap.ext fun y => Subtype.ext <| by
      show φ 1 * y.1 = y.1
      rw [h1, y.2.1])
    fun b c => LinearMap.ext fun y => Subtype.ext <| by
      show φ (b * c) * y.1 = φ b * (φ c * y.1)
      rw [hφ, mul_assoc]

/-- A multiplicative map with value `F` at `1` acts from the right. -/
def sandwichRight (h1 : φ 1 = F) : B →ₐ[k] (Module.End k (sandwich k E F))ᵐᵒᵖ :=
  AlgHom.ofLinearMap
    { toFun := fun b => MulOpposite.op
        { toFun := fun y => ⟨y.1 * φ b,
            by rw [← mul_assoc, y.2.1],
            (mul_assoc _ _ _).trans
              (congrArg (y.1 * ·) (show φ b * F = φ b by rw [← h1, ← hφ, mul_one]))⟩
          map_add' := fun y z => Subtype.ext (add_mul _ _ _)
          map_smul' := fun c y => Subtype.ext (smul_mul_assoc c _ _) }
      map_add' := fun b c => MulOpposite.unop_injective <| LinearMap.ext fun y => Subtype.ext <| by
        show y.1 * φ (b + c) = y.1 * φ b + y.1 * φ c
        rw [map_add, mul_add]
      map_smul' := fun r b => MulOpposite.unop_injective <| LinearMap.ext fun y => Subtype.ext <| by
        show y.1 * φ (r • b) = r • (y.1 * φ b)
        rw [map_smul, mul_smul_comm] }
    (MulOpposite.unop_injective <| LinearMap.ext fun y => Subtype.ext <| by
      show y.1 * φ 1 = y.1
      rw [h1, y.2.2])
    fun b c => MulOpposite.unop_injective <| LinearMap.ext fun y => Subtype.ext <| by
      show y.1 * φ (b * c) = y.1 * φ b * φ c
      rw [hφ, mul_assoc]

/-- The value of the left action. -/
theorem coe_sandwichLeft (h1 : φ 1 = E) (b : B) (y : sandwich k E F) :
    (sandwichLeft φ hφ h1 b y : A) = φ b * y := rfl

/-- The value of the right action. -/
theorem coe_sandwichRight (h1 : φ 1 = F) (b : B) (y : sandwich k E F) :
    ((sandwichRight φ hφ h1 b).unop y : A) = y * φ b := rfl

end Sandwich

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- The crossing of the colours at `p` at the bottom sequence `s`, modulo red dots. -/
def tauE (p : ℕ) (s : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  redQuotientMap hQ.toOther lam μ
    (Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ p *
      Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s)

/-- The dot at `p` on the sequence `s`, modulo red dots. -/
def xE (p : ℕ) (s : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  redQuotientMap hQ.toOther lam μ
    (Canon.KLR.x (Canon.Stendhal.extParams hQ.toOther lam) _ p *
      Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s)

/-- The idempotent of the sequence `s`, modulo red dots. -/
def eE (s : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  redQuotientMap hQ.toOther lam μ (Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s)

variable {hQ lam}
variable {p q r : ℕ} {s t : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)}

/-- The sequence above a crossing. -/
theorem eE_mul_tauE (h : t = s.swap p) : eE hQ lam t * tauE hQ lam p s = tauE hQ lam p s := by
  subst h
  rw [eE, tauE, ← map_mul, ← mul_assoc, ← Canon.KLR.tau_mul_e, mul_assoc, Canon.KLR.e_mul_self]

/-- The sequence below a crossing. -/
theorem tauE_mul_eE : tauE hQ lam p s * eE hQ lam s = tauE hQ lam p s := by
  rw [eE, tauE, ← map_mul, mul_assoc, Canon.KLR.e_mul_self]

/-- A dot above a crossing. -/
theorem xE_mul_tauE (h : t = s.swap p) :
    xE hQ lam q t * tauE hQ lam p s = redQuotientMap hQ.toOther lam μ
      (Canon.KLR.x (Canon.Stendhal.extParams hQ.toOther lam) _ q *
        Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ p *
          Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s) := by
  subst h
  rw [xE, tauE, ← map_mul, ← mul_assoc, mul_assoc _ (Canon.KLR.e _ (s.swap p)),
    ← Canon.KLR.tau_mul_e, mul_assoc _ _ (Canon.KLR.e _ s), mul_assoc _ _ (Canon.KLR.e _ s),
    Canon.KLR.e_mul_self, ← mul_assoc]

/-- A dot below a crossing. -/
theorem tauE_mul_xE :
    tauE hQ lam p s * xE hQ lam q s = redQuotientMap hQ.toOther lam μ
      (Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ p *
        Canon.KLR.x (Canon.Stendhal.extParams hQ.toOther lam) _ q *
          Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s) := by
  rw [xE, tauE, ← map_mul, mul_assoc, mul_assoc, Canon.KLR.x_mul_e, ← mul_assoc (Canon.KLR.e _ s),
    Canon.KLR.e_mul_self]

/-- A crossing above a crossing. -/
theorem tauE_mul_tauE (h : t = s.swap p) :
    tauE hQ lam q t * tauE hQ lam p s = redQuotientMap hQ.toOther lam μ
      (Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ q *
        Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ p *
          Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s) := by
  subst h
  rw [tauE, tauE, ← map_mul, ← mul_assoc, mul_assoc _ (Canon.KLR.e _ (s.swap p)),
    ← Canon.KLR.tau_mul_e, mul_assoc _ _ (Canon.KLR.e _ s), mul_assoc _ _ (Canon.KLR.e _ s),
    Canon.KLR.e_mul_self, ← mul_assoc]

/-- Three crossings over each other. -/
theorem tauE_mul_tauE_mul_tauE (h : t = s.swap p) {u : Canon.KLR.Seq _} (h' : u = t.swap q) :
    tauE hQ lam r u * tauE hQ lam q t * tauE hQ lam p s = redQuotientMap hQ.toOther lam μ
      (Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ r *
        Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ q *
          Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ p *
            Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) s) := by
  subst h
  rw [tauE_mul_tauE h', tauE, ← map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (Canon.KLR.e _ (s.swap p)), ← Canon.KLR.tau_mul_e, mul_assoc,
    Canon.KLR.e_mul_self]

variable (hQ lam μ)

/-- The diagrams from the order of the exchanged labels to that of the labels. -/
abbrev crossingSpace : Submodule k (RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) :=
  sandwich k (redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ))
    (orderUnit hQ.toOther lam μ (crossingPerm i))

variable {μ}

/-- The map of the algebra of the labels into the quotient. -/
def topEmbedding : StendhalAlgebra Q lam ν →ₗ[k]
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  (IsIdempotentElem.Corner.inclusion k
      (Canon.Stendhal.isIdempotentElem_quotient_redUnit hQ.toOther lam μ) :
      Canon.Stendhal.RedCorner hQ.toOther lam μ →ₗ[k] _) ∘ₗ
    ((redEmbedding hQ.toOther lam μ).comp (StendhalAlgebra.toOther hQ lam hν)).toLinearMap

/-- The map of the algebra of the exchanged labels into the quotient. -/
def bottomEmbedding : StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν →ₗ[k]
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  orderEmbedding hQ.toOther lam μ (crossingPerm i) ∘ₗ
    (StendhalAlgebra.toOther hQ (lam ∘ ⇑(crossingPerm i)⁻¹) hν).toLinearMap

/-- The value of the map at the top. -/
theorem topEmbedding_apply (a : StendhalAlgebra Q lam ν) :
    topEmbedding hQ lam hν a =
      (redEmbedding hQ.toOther lam μ (StendhalAlgebra.toOther hQ lam hν a)).val := rfl

/-- The map at the top is multiplicative. -/
theorem topEmbedding_mul (a b : StendhalAlgebra Q lam ν) :
    topEmbedding hQ lam hν (a * b) = topEmbedding hQ lam hν a * topEmbedding hQ lam hν b := by
  simp only [topEmbedding_apply, map_mul, IsIdempotentElem.Corner.val_mul]

/-- The map at the top sends `1` to the idempotent of the triples. -/
theorem topEmbedding_one :
    topEmbedding hQ lam hν 1 = redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) := by
  rw [topEmbedding_apply, map_one, map_one, IsIdempotentElem.Corner.val_one]

/-- The map at the bottom is multiplicative. -/
theorem bottomEmbedding_mul (a b : StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν) :
    bottomEmbedding hQ lam i hν (a * b) =
      bottomEmbedding hQ lam i hν a * bottomEmbedding hQ lam i hν b := by
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact orderEmbedding_mul _ _ _

/-- The map at the bottom sends `1` to the idempotent of the exchanged order. -/
theorem bottomEmbedding_one :
    bottomEmbedding hQ lam i hν 1 = orderUnit hQ.toOther lam μ (crossingPerm i) := by
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  exact orderEmbedding_one _

variable {i}

/-- The idempotent of a triple at the top. -/
theorem topEmbedding_idem (s : StendhalTriple lam ν) :
    topEmbedding hQ lam hν (StendhalAlgebra.idem Q lam s) =
      eE hQ lam (s.toTriple hν).toSeq := by
  rw [topEmbedding_apply, StendhalAlgebra.toOther_idem, Canon.Stendhal.redEmbedding_e,
    Canon.Stendhal.val_redGen_e]
  rfl

/-- A dot at the top. -/
theorem topEmbedding_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    topEmbedding hQ lam hν (StendhalAlgebra.dot Q lam a s) =
      xE hQ lam (blackPos s.kappa a) (s.toTriple hν).toSeq := by
  rw [topEmbedding_apply, StendhalAlgebra.toOther_dot, map_mul, Canon.Stendhal.redEmbedding_e,
    Canon.Stendhal.redEmbedding_x, (Realises.dot _).1]
  rfl

/-- A crossing of black strands at the top. -/
theorem topEmbedding_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    topEmbedding hQ lam hν (StendhalAlgebra.cross Q lam a s h) =
      tauE hQ lam (blackPos s.kappa (lo a)) (s.toTriple hν).toSeq := by
  obtain ⟨l₁, l₂, h1, h2⟩ := h.exists_split hν
  rw [topEmbedding_apply, StendhalAlgebra.toOther_cross, map_mul, Canon.Stendhal.redEmbedding_e,
    Canon.Stendhal.redEmbedding_tau, (Realises.crossing h1 h2 (.inl (by simp))).1]
  rfl

/-- A step towards the left at the top. -/
theorem topEmbedding_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    topEmbedding hQ lam hν (StendhalAlgebra.up Q lam h) =
      tauE hQ lam (redPos s.kappa m) (s.toTriple hν).toSeq := by
  obtain ⟨l₁, l₂, h1, -, h2⟩ := h.exists_split hν
  rw [topEmbedding_apply, StendhalAlgebra.toOther_up, map_mul, Canon.Stendhal.redEmbedding_e,
    Canon.Stendhal.redEmbedding_tau, (Realises.crossing h1 h2 (.inr (by simp))).1]
  rfl

/-- A step towards the right at the top. -/
theorem topEmbedding_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    topEmbedding hQ lam hν (StendhalAlgebra.down Q lam h) =
      tauE hQ lam (redPos s.kappa m) (t.toTriple hν).toSeq := by
  obtain ⟨l₁, l₂, h1, -, h2⟩ := h.exists_split' hν
  rw [topEmbedding_apply, StendhalAlgebra.toOther_down, map_mul, Canon.Stendhal.redEmbedding_e,
    Canon.Stendhal.redEmbedding_tau, (Realises.crossing h1 h2 (.inl (by simp))).1]
  rfl

variable (i)

/-- The sequence below a bare crossing. -/
abbrev bottomSeq (s : StendhalTriple lam ν) : Canon.KLR.Seq (Canon.Stendhal.redContent μ l) :=
  orderSeq μ (crossingPerm i) (s.toTriple hν)

variable {i}

/-- The idempotent of a triple at the bottom. -/
theorem bottomEmbedding_idem (s : StendhalTriple lam ν) :
    bottomEmbedding hQ lam i hν (StendhalAlgebra.idem Q _ (s.relabel _)) =
      eE hQ lam (bottomSeq lam i hν s) := by
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    StendhalAlgebra.toOther_idem, orderEmbedding_e]
  rfl

/-- A dot at the bottom. -/
theorem bottomEmbedding_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    bottomEmbedding hQ lam i hν (StendhalAlgebra.dot Q _ a (s.relabel _)) =
      xE hQ lam (blackPos s.kappa a) (bottomSeq lam i hν s) := by
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    StendhalAlgebra.toOther_dot, orderEmbedding_x_mul_e]
  rfl

/-- A crossing of black strands at the bottom. -/
theorem bottomEmbedding_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Adjacent a) :
    bottomEmbedding hQ lam i hν (StendhalAlgebra.cross Q _ a (s.relabel _) h) =
      tauE hQ lam (blackPos s.kappa (lo a)) (bottomSeq lam i hν s) := by
  obtain ⟨l₁, l₂, h1, h2⟩ := h.exists_split hν
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    StendhalAlgebra.toOther_cross, orderEmbedding_tau_mul_e _ h1 h2 (.inl (by simp))]
  rfl

/-- A step towards the left at the bottom. -/
theorem bottomEmbedding_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    bottomEmbedding hQ lam i hν (StendhalAlgebra.up Q (lam ∘ ⇑(crossingPerm i)⁻¹)
        (s := s.relabel _) (t := t.relabel _) h) =
      tauE hQ lam (redPos s.kappa m) (bottomSeq lam i hν s) := by
  have h' : (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step m (t.relabel _) := h
  obtain ⟨l₁, l₂, h1, -, h2⟩ := h'.exists_split hν
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    StendhalAlgebra.toOther_up hQ (lam := lam ∘ ⇑(crossingPerm i)⁻¹) hν h',
    orderEmbedding_tau_mul_e _ h1 h2 (.inr (by simp))]
  rfl

/-- A step towards the right at the bottom. -/
theorem bottomEmbedding_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    bottomEmbedding hQ lam i hν (StendhalAlgebra.down Q (lam ∘ ⇑(crossingPerm i)⁻¹)
        (s := s.relabel _) (t := t.relabel _) h) =
      tauE hQ lam (redPos s.kappa m) (bottomSeq lam i hν t) := by
  have h' : (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step m (t.relabel _) := h
  obtain ⟨l₁, l₂, h1, -, h2⟩ := h'.exists_split' hν
  rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    StendhalAlgebra.toOther_down hQ (lam := lam ∘ ⇑(crossingPerm i)⁻¹) hν h',
    orderEmbedding_tau_mul_e _ h1 h2 (.inl (by simp))]
  rfl

variable {lam} {s u t : StendhalTriple lam ν}

/-- The sequence below a bare crossing, exchanged there. -/
theorem bottomSeq_swap (h : IsJoined i s) :
    (s.toTriple hν).toSeq = (bottomSeq lam i hν s).swap (redPos s.kappa (lo i)) :=
  (orderSeq_crossing_swap hν h).symm

/-- A step exchanges two colours at the top. -/
theorem toSeq_step {m : Fin l} (h : s.Step m t) :
    (t.toTriple hν).toSeq = (s.toTriple hν).toSeq.swap (redPos s.kappa m) := by
  obtain ⟨l₁, l₂, h1, -, h2⟩ := h.exists_split hν
  rw [toTriple_step hν h, Canon.Stendhal.Triple.toSeq_swap h1 h2 (.inr (by simp))]

/-- A step exchanges two colours at the bottom. -/
theorem bottomSeq_step {m : Fin l} (h : s.Step m t) :
    bottomSeq lam i hν t = (bottomSeq lam i hν s).swap (redPos s.kappa m) := by
  obtain ⟨l₁, l₂, h1, -, h2⟩ := h.exists_split hν
  rw [bottomSeq, toTriple_step hν h, orderSeq_swap _ h1 h2 (.inr (by simp))]

/-- A step backwards exchanges the same colours. -/
theorem bottomSeq_step' {m : Fin l} (h : s.Step m t) :
    bottomSeq lam i hν s = (bottomSeq lam i hν t).swap (redPos s.kappa m) := by
  rw [bottomSeq_step hν h, Canon.KLR.Seq.swap_swap]

/-- A step backwards exchanges the same colours at the top. -/
theorem toSeq_step' {m : Fin l} (h : s.Step m t) :
    (s.toTriple hν).toSeq = (t.toTriple hν).toSeq.swap (redPos s.kappa m) := by
  rw [toSeq_step hν h, Canon.KLR.Seq.swap_swap]

variable (lam i)

/-- The value of a bare crossing. -/
def crossingElt (s : StendhalTriple lam ν) : crossingSpace hQ lam i μ :=
  if h : IsJoined i s then
    ⟨tauE hQ lam (redPos s.kappa (lo i)) (bottomSeq lam i hν s), by
      rw [← eE_mul_tauE (bottomSeq_swap hν h), ← mul_assoc, eE, ← map_mul,
        Canon.Stendhal.redUnit_mul_toSeq], by
      rw [← tauE_mul_eE, mul_assoc, ← bottomEmbedding_idem, ← bottomEmbedding_one hQ lam i hν,
        ← bottomEmbedding_mul, mul_one]⟩
  else 0

variable {hQ lam i}

/-- The value of a bare crossing, in the quotient. -/
theorem coe_crossingElt (h : IsJoined i s) :
    (crossingElt hQ lam i hν s : RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) =
      tauE hQ lam (redPos s.kappa (lo i)) (bottomSeq lam i hν s) := by
  rw [crossingElt, dif_pos h]

/-- The positions at two steps of a black strand over a crossing point. -/
theorem slide_positions (h₁ : s.Step (hi i) u) (h₂ : u.Step (lo i) t) (h : IsJoined i s) :
    redPos u.kappa (lo i) = redPos s.kappa (lo i) ∧
      redPos s.kappa (hi i) = redPos s.kappa (lo i) + 1 ∧
      redPos t.kappa (lo i) = redPos s.kappa (lo i) + 1 ∧
      redPos u.kappa (hi i) = redPos s.kappa (lo i) + 2 := by
  have hne : lo i ≠ hi i := fun e => by
    have h1 : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
    rw [← e] at h1
    omega
  have h1 := h₁.redPos_of_ne hne
  have h2 := redPos_hi_of_isJoined h
  have h3 := h₂.redPos_target
  have h4 := h₁.redPos_target
  omega

variable (hQ lam i) in
/-- The crossings of the two red colours satisfy the relations of bare crossings. -/
def crossingData : CrossingData Q lam i ν (crossingSpace hQ lam i μ) where
  top := sandwichLeft (topEmbedding hQ lam hν) (topEmbedding_mul hQ lam hν)
    (topEmbedding_one hQ lam hν)
  bot := sandwichRight (bottomEmbedding hQ lam i hν) (bottomEmbedding_mul hQ lam i hν)
    (bottomEmbedding_one hQ lam i hν)
  comm a b y := Subtype.ext (by simp only [coe_sandwichLeft, coe_sandwichRight, mul_assoc])
  elt := crossingElt hQ lam i hν
  top_idem s h := Subtype.ext <| by
    rw [coe_sandwichLeft, coe_crossingElt hν h, topEmbedding_idem,
      eE_mul_tauE (bottomSeq_swap hν h)]
  bot_idem s h := Subtype.ext <| by
    rw [coe_sandwichRight, coe_crossingElt hν h, bottomEmbedding_idem, tauE_mul_eE]
  dot_elt a s h := Subtype.ext <| by
    rw [coe_sandwichRight, coe_sandwichLeft, coe_crossingElt hν h, bottomEmbedding_dot,
      topEmbedding_dot, tauE_mul_xE, xE_mul_tauE (bottomSeq_swap hν h),
      Canon.KLR.tau_mul_x _ (blackPos_ne_redPos s.kappa a (lo i))
        (redPos_hi_of_isJoined h ▸ blackPos_ne_redPos s.kappa a (hi i))]
  cross_elt a s ha h := Subtype.ext <| by
    obtain ⟨l₁, l₂, h1, h2⟩ := ha.exists_split hν
    have hb : bottomSeq lam i hν (s.swap a) =
        (bottomSeq lam i hν s).swap (blackPos s.kappa (lo a)) := by
      rw [bottomSeq, toTriple_swap hν ha, orderSeq_swap _ h1 h2 (.inl (by simp))]
    rw [coe_sandwichRight, coe_sandwichLeft, coe_crossingElt hν h,
      coe_crossingElt hν (show IsJoined i (s.swap a) from h), bottomEmbedding_cross,
      topEmbedding_cross, tauE_mul_tauE hb, tauE_mul_tauE (bottomSeq_swap hν h)]
    show redQuotientMap _ _ _ (_ * _ * _) = _
    rcases far_of_adjacent ha h with hf | hf
    · rw [show redPos (s.swap a).kappa (lo i) = redPos s.kappa (lo i) from rfl,
        Canon.KLR.tau_mul_tau _ hf]
    · rw [show redPos (s.swap a).kappa (lo i) = redPos s.kappa (lo i) from rfl,
        ← Canon.KLR.tau_mul_tau _ hf]
  up_elt m s t hs h1 h2 h := Subtype.ext <| by
    obtain ⟨e, hf⟩ := far_of_step hs h1 h2 h
    rw [coe_sandwichRight, coe_sandwichLeft,
      coe_crossingElt hν ((isJoined_iff_of_step hs h1 h2).1 h), coe_crossingElt hν h,
      bottomEmbedding_up, topEmbedding_up, tauE_mul_tauE (bottomSeq_step hν hs),
      tauE_mul_tauE (bottomSeq_swap hν h), e]
    rcases hf with hf | hf
    · rw [Canon.KLR.tau_mul_tau _ hf]
    · rw [← Canon.KLR.tau_mul_tau _ hf]
  down_elt m s t hs h1 h2 h := Subtype.ext <| by
    obtain ⟨e, hf⟩ := far_of_step hs h1 h2 h
    rw [coe_sandwichRight, coe_sandwichLeft, coe_crossingElt hν h,
      coe_crossingElt hν ((isJoined_iff_of_step hs h1 h2).1 h), bottomEmbedding_down,
      topEmbedding_down, tauE_mul_tauE (bottomSeq_step' hν hs),
      tauE_mul_tauE (bottomSeq_swap hν ((isJoined_iff_of_step hs h1 h2).1 h)), e]
    rcases hf with hf | hf
    · rw [Canon.KLR.tau_mul_tau _ hf]
    · rw [← Canon.KLR.tau_mul_tau _ hf]
  slide_left s u t h₁ h₂ h := Subtype.ext <| by
    obtain ⟨e1, e2, e3, -⟩ := slide_positions h₁ h₂ h
    have e0 := bottomSeq_swap hν h
    have hb : (bottomSeq lam i hν s).1[redPos s.kappa (lo i) + 2]? =
        some (Sum.inl (s.seq h₁.strand)) := by
      rw [show redPos s.kappa (lo i) + 2 = blackPos s.kappa h₁.strand by
        rw [h₁.blackPos_strand]; omega]
      exact getElem?_orderSeq_blackPos hν _ s h₁.strand
    rw [coe_sandwichRight, coe_sandwichLeft, coe_crossingElt hν h,
      coe_crossingElt hν ((isJoined_iff_of_two_steps h₁ h₂).1 h), topEmbedding_mul,
      bottomEmbedding_mul, ← mul_assoc, topEmbedding_up, topEmbedding_up, bottomEmbedding_up,
      bottomEmbedding_up, tauE_mul_tauE_mul_tauE e0 (toSeq_step hν h₁),
      tauE_mul_tauE_mul_tauE (bottomSeq_step hν h₁) (bottomSeq_step hν h₂), e1, e2, e3]
    exact congrArg _ (tau_braid_mul_e (getElem?_orderSeq_redPos hν _ s (lo i)) hb Sum.inr_ne_inl)
  slide_right s u t h₁ h₂ h := Subtype.ext <| by
    obtain ⟨e1, e2, e3, -⟩ := slide_positions h₁ h₂ h
    have h' := (isJoined_iff_of_two_steps h₁ h₂).1 h
    have hb : (bottomSeq lam i hν t).1[redPos s.kappa (lo i)]? =
        some (Sum.inl (u.seq h₂.strand)) := by
      rw [show redPos s.kappa (lo i) = blackPos t.kappa h₂.strand by
        rw [h₂.blackPos_strand_target, e1]]
      exact (getElem?_orderSeq_blackPos hν _ t h₂.strand).trans (by rw [h₂.seq_eq])
    have hr : (bottomSeq lam i hν t).1[redPos s.kappa (lo i) + 2]? =
        some (Sum.inr (((crossingPerm i)⁻¹ (hi i) : Fin l) : ℕ)) := by
      rw [show redPos s.kappa (lo i) + 2 = redPos t.kappa (hi i) by
        rw [redPos_hi_of_isJoined h', e3]]
      exact getElem?_orderSeq_redPos hν _ t (hi i)
    rw [coe_sandwichRight, coe_sandwichLeft, coe_crossingElt hν h, coe_crossingElt hν h',
      topEmbedding_mul, bottomEmbedding_mul, ← mul_assoc, topEmbedding_down, topEmbedding_down,
      bottomEmbedding_down, bottomEmbedding_down,
      tauE_mul_tauE_mul_tauE (bottomSeq_swap hν h') (toSeq_step' hν h₂),
      tauE_mul_tauE_mul_tauE (bottomSeq_step' hν h₂) (bottomSeq_step' hν h₁), e1, e2, e3]
    exact congrArg _ (tau_braid_mul_e hb hr Sum.inl_ne_inr).symm
  slide_mid s u t h₁ h₂ h := Subtype.ext <| by
    obtain ⟨e1, e2, e3, e4⟩ := slide_positions h₁ h₂ h
    have h' := (isJoined_iff_of_two_steps h₁ h₂).1 h
    rw [coe_sandwichLeft, coe_sandwichLeft, coe_sandwichRight, coe_sandwichRight,
      coe_crossingElt hν h, coe_crossingElt hν h', topEmbedding_down, topEmbedding_up,
      bottomEmbedding_up, bottomEmbedding_down, ← mul_assoc, ← mul_assoc,
      tauE_mul_tauE_mul_tauE (bottomSeq_step hν h₂) (bottomSeq_swap hν h'),
      tauE_mul_tauE_mul_tauE (bottomSeq_step' hν h₁) (bottomSeq_swap hν h), e1, e2, e3]
    refine congrArg _ (tau_braid_mul_e (e1 ▸ getElem?_orderSeq_redPos hν (crossingPerm i) u (lo i))
      (e4 ▸ getElem?_orderSeq_redPos hν (crossingPerm i) u (hi i)) fun e => ?_)
    have h0 := (crossingPerm i)⁻¹.injective (Fin.val_injective (Sum.inr_injective e))
    exact absurd (congrArg Fin.val h0) (by simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val])

variable (hQ lam i) in
/-- The map from `B̃_w` into the KLR algebra of the extended datum modulo red dots. -/
def crossingMap : LocalWQuotient Q lam (crossingPerm i) ν →ₗ[k] crossingSpace hQ lam i μ :=
  (crossingData hQ lam i hν).lift

/-- The value of a bare crossing is the crossing of the two red colours. -/
theorem crossingMap_crossingClass (h : IsJoined i s) :
    (crossingMap hQ lam i hν (crossingClass Q i s) :
        RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) =
      tauE hQ lam (redPos s.kappa (lo i)) (bottomSeq lam i hν s) := by
  rw [crossingMap, CrossingData.lift_crossingClass _ s h]
  exact coe_crossingElt hν h

/-- The map respects the action at the top. -/
theorem crossingMap_top (a : StendhalAlgebra Q lam ν)
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (crossingMap hQ lam i hν (LocalWQuotient.topAction Q lam (crossingPerm i) ν a y) :
        RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) =
      topEmbedding hQ lam hν a * (crossingMap hQ lam i hν y).1 := by
  rw [crossingMap, CrossingData.lift_top]
  rfl

/-- The map respects the action at the bottom. -/
theorem crossingMap_bottom (a : StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (crossingMap hQ lam i hν ((LocalWQuotient.bottomAction Q lam (crossingPerm i) ν a).unop y) :
        RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) =
      (crossingMap hQ lam i hν y).1 * bottomEmbedding hQ lam i hν a := by
  rw [crossingMap, CrossingData.lift_bottom]
  rfl

end FloerLinks.Webster.RedKLR

end
