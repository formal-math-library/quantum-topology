/-
Topological operads with finite sets of inputs have numbered inputs.
-/
import Canon.AlgebraicTopology.Operad.Endomorphism
import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter.Operad

/-!
# Operads with sets of inputs and operads with numbered inputs

A topological operad with a space of operations for every finite set of inputs gives an operad with
numbered inputs: its operations with `n` inputs are those with the set of inputs `Fin n`.

* `ComplementaryLemmas.FiniteSetOperad.sigmaComp`: composition for a family of sets of inputs.
* `ComplementaryLemmas.FiniteSetOperad.toUnreduced`: the operad with numbered inputs.
-/

open CategoryTheory

namespace ComplementaryLemmas.FiniteSetOperad

variable (F : TopCat.OperadData) {S S' T T' : Type} [Finite S] [Finite S'] [Finite T] [Finite T']

/-- The relabelling of a composite. -/
theorem relabel_comp_eq {φ : S → T} {φ' : S' → T'} (e : S ≃ S') (f : T ≃ T')
    (h : ∀ s, φ' (e s) = f (φ s)) (x : F.ops T) (y : ∀ t, F.ops {s // φ s = t})
    (y' : ∀ t, F.ops {s // φ' s = t})
    (hy : ∀ t, y' (f t) = F.relabel (e.subtypeEquiv fun s ↦ by rw [h, f.apply_eq_iff_eq]) (y t)) :
    F.relabel e (F.comp φ x y) = F.comp φ' (F.relabel f x) y' := by
  refine (F.relabel_comp e f h x y).trans (F.comp_congr fun t' ↦ ?_)
  obtain ⟨t, rfl⟩ := f.surjective t'
  have key : ∀ u (_ : u = t) (h₁ : ∀ s, φ s = u ↔ φ' (e s) = f t),
      F.relabel (e.subtypeEquiv h₁) (y u) = y' (f t) := by
    rintro _ rfl _
    exact (hy _).symm
  exact key _ (f.symm_apply_apply t) _

/-- The elements of a sum of sets with a given first component. -/
def fiberFst {A : T → Type} (t : T) : A t ≃ {s : Σ t, A t // s.1 = t} where
  toFun a := ⟨⟨t, a⟩, rfl⟩
  invFun s := s.2 ▸ s.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_, _⟩, rfl⟩
    rfl

variable {A : T → Type} [∀ t, Finite (A t)] {A' : T' → Type} [∀ t, Finite (A' t)]

/-- Composition for a family of sets of inputs. -/
def sigmaComp (x : F.ops T) (y : ∀ t, F.ops (A t)) : F.ops (Σ t, A t) :=
  F.comp Sigma.fst x fun t ↦ F.relabel (fiberFst t) (y t)

/-- The relabelling of a composite of this kind. -/
theorem relabel_sigmaComp (e : T ≃ T') (τ : ∀ t, A t ≃ A' (e t)) {x : F.ops T}
    {y : ∀ t, F.ops (A t)} {y' : ∀ t, F.ops (A' t)} (hy : ∀ t, y' (e t) = F.relabel (τ t) (y t))
    (E : (Σ t, A t) ≃ Σ t, A' t) (hE : ∀ t a, E ⟨t, a⟩ = ⟨e t, τ t a⟩) :
    F.relabel E (sigmaComp F x y) = sigmaComp F (F.relabel e x) y' := by
  refine relabel_comp_eq F E e (fun s ↦ by rw [hE]) x _ _ fun t ↦ ?_
  rw [hy, ← F.relabel_trans, ← F.relabel_trans]
  exact congrArg (fun q ↦ F.relabel q (y t)) (Equiv.ext fun a ↦ Subtype.ext (hE t a).symm)

/-- Relabelling the inputs of the outer operation. -/
theorem sigmaComp_relabel_left (e : T ≃ T') (x : F.ops T) (y : ∀ t, F.ops (A' t)) :
    sigmaComp F (F.relabel e x) y =
      F.relabel (Equiv.sigmaCongrLeft e) (sigmaComp F x fun t ↦ y (e t)) :=
  (relabel_sigmaComp F e (fun _ ↦ Equiv.refl _) (fun _ ↦ (F.relabel_refl _).symm) _
    fun _ _ ↦ rfl).symm

/-- Relabelling the inputs of the inner operations. -/
theorem sigmaComp_relabel_right {C : T → Type} [∀ t, Finite (C t)] (τ : ∀ t, A t ≃ C t)
    (x : F.ops T) (y : ∀ t, F.ops (A t)) :
    sigmaComp F x (fun t ↦ F.relabel (τ t) (y t)) =
      F.relabel (Equiv.sigmaCongrRight τ) (sigmaComp F x y) := by
  have h := relabel_sigmaComp F (A' := C) (Equiv.refl T) τ (x := x) (y := y)
    (y' := fun t ↦ F.relabel (τ t) (y t)) (fun _ ↦ rfl) (Equiv.sigmaCongrRight τ) fun _ _ ↦ rfl
  rw [F.relabel_refl] at h
  exact h.symm

/-- The unit with the set of inputs `Fin 1`. -/
def one : F.ops (Fin 1) := F.relabel (Equiv.ofUnique Unit (Fin 1)) F.one

/-- The unit is a left unit. -/
theorem sigmaComp_one_left (x : F.ops S) :
    sigmaComp F (one F) (fun _ ↦ x) = F.relabel (Equiv.uniqueSigma fun _ : Fin 1 ↦ S).symm x := by
  have h := relabel_comp_eq F (φ := fun _ : S ↦ ()) (φ' := Sigma.fst)
    (Equiv.uniqueSigma fun _ : Fin 1 ↦ S).symm (Equiv.ofUnique Unit (Fin 1)) (fun s ↦ rfl) F.one
    (fun _ ↦ F.relabel (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm x)
    (fun t ↦ F.relabel (fiberFst t) x) fun t ↦ by
      rw [← F.relabel_trans]
      exact congrArg (fun q ↦ F.relabel q x) (Equiv.ext fun a ↦ Subtype.ext rfl)
  rw [F.one_comp] at h
  exact h.symm

/-- The unit is a right unit. -/
theorem sigmaComp_one_right (x : F.ops S) :
    sigmaComp F x (fun _ ↦ one F) = F.relabel (Equiv.sigmaUnique S fun _ ↦ Fin 1).symm x := by
  have h := relabel_comp_eq F (φ := fun s : S ↦ s) (φ' := Sigma.fst)
    (Equiv.sigmaUnique S fun _ ↦ Fin 1).symm (Equiv.refl S) (fun s ↦ rfl) x
    (fun s ↦ F.relabel (Equiv.ofUnique Unit {t // t = s}) F.one)
    (fun t ↦ F.relabel (fiberFst t) (one F)) fun t ↦ by
      rw [one, ← F.relabel_trans, ← F.relabel_trans]
      exact congrArg (fun q ↦ F.relabel q F.one) (Equiv.ext fun a ↦ Subtype.ext rfl)
  rw [F.comp_one, F.relabel_refl] at h
  exact h.symm

/-- The composition is associative. -/
theorem sigmaComp_assoc {B : (Σ t, A t) → Type} [∀ p, Finite (B p)] (z : F.ops T)
    (y : ∀ t, F.ops (A t)) (x : ∀ p, F.ops (B p)) :
    sigmaComp F (sigmaComp F z y) x = F.relabel (Equiv.sigmaAssoc fun t a ↦ B ⟨t, a⟩).symm
      (sigmaComp F z fun t ↦ sigmaComp F (y t) fun a ↦ x ⟨t, a⟩) := by
  refine (F.comp_assoc _ _ _ _ _).trans ?_
  have h := relabel_comp_eq F (φ := Sigma.fst) (φ' := fun s : Σ p, B p ↦ s.1.1)
    (Equiv.sigmaAssoc fun t a ↦ B ⟨t, a⟩).symm (Equiv.refl T) (fun s ↦ rfl) z
    (fun t ↦ F.relabel (fiberFst t) (sigmaComp F (y t) fun a ↦ x ⟨t, a⟩))
    (fun u ↦ F.comp (T := {t : Σ t, A t // t.1 = u})
      (fun s : {s : Σ p, B p // s.1.1 = u} ↦ ⟨s.1.1, s.2⟩) (F.relabel (fiberFst u) (y u)) fun t ↦
        F.relabel (TopCat.OperadData.fiberEquiv Sigma.fst Sigma.fst t)
          (F.relabel (fiberFst t.1) (x t.1))) fun t ↦ by
      rw [← F.relabel_trans]
      refine (relabel_comp_eq F (φ := fun s : Σ a : A t, B ⟨t, a⟩ ↦ s.1)
        (φ' := fun s : {s : Σ p, B p // s.1.1 = t} ↦ (⟨s.1.1, s.2⟩ : {p : Σ t, A t // p.1 = t}))
        _ (fiberFst t) (fun s ↦ rfl) _ _ _ fun a ↦ ?_).symm
      rw [← F.relabel_trans, ← F.relabel_trans]
      exact congrArg (fun q ↦ F.relabel q (x ⟨t, a⟩)) (Equiv.ext fun a ↦ Subtype.ext rfl)
  rw [F.relabel_refl] at h
  exact h.symm

/-- The composition is continuous. -/
theorem continuous_sigmaComp :
    Continuous fun p : F.ops T × (∀ t, F.ops (A t)) ↦ sigmaComp F p.1 p.2 :=
  (F.continuous_comp Sigma.fst).comp (continuous_fst.prodMk (continuous_pi fun t ↦
    (F.relabel (fiberFst t)).continuous.comp ((continuous_apply t).comp continuous_snd)))

/-- The operad with numbered inputs: its operations with `n` inputs are those with the set of inputs
`Fin n`. -/
def toUnreduced : UnreducedOperad.{0} where
  ops n := F.ops (Fin n)
  one := one F
  relabel e := F.relabel e
  comp _ x y := F.relabel finSigmaFinEquiv (sigmaComp F x y)
  continuous_relabel e := (F.relabel e).continuous
  continuous_comp _ := (F.relabel _).continuous.comp (continuous_sigmaComp F)
  relabel_refl := F.relabel_refl
  relabel_trans := F.relabel_trans
  one_comp c := by
    rw [sigmaComp_one_left, ← F.relabel_trans]
  comp_one c := by
    rw [sigmaComp_one_right, ← F.relabel_trans]
  comp_assoc js ls c d e := by
    rw [sigmaComp_relabel_left, sigmaComp_assoc, sigmaComp_relabel_right, ← F.relabel_trans,
      ← F.relabel_trans, ← F.relabel_trans, ← F.relabel_trans]
    refine congrArg (fun q ↦ F.relabel q _) (Equiv.ext fun s ↦ ?_)
    simp
  comp_relabel_left e js c d := by
    rw [sigmaComp_relabel_left, ← F.relabel_trans, ← F.relabel_trans, ← Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.refl_trans]
  comp_relabel_right js js' τ c d := by
    rw [sigmaComp_relabel_right, ← F.relabel_trans, ← F.relabel_trans, ← Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.refl_trans]

end ComplementaryLemmas.FiniteSetOperad
