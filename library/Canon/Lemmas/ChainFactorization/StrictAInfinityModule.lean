/-
A∞ modules over a differential graded algebra without higher operations.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing

/-!
# A∞ modules without higher operations

In an A∞ module on `B` over a differential graded algebra `A` the operation with one input from `A`
is a chain map `A ⊗ B ⟶ B`.  The A∞ modules in which all operations with two or more inputs vanish
are the differential graded modules.

## Main results

* `ChainFactorization.AInfinityModule.existsUnique_action`: the chain map.
* `ChainFactorization.AInfinityModule.exists_equiv_strict`: the differential graded modules.
-/

open CategoryTheory MonoidalCategory DirectSum FieldTheoryResults.BlobAction
open scoped MonObj TensorProduct

universe u

noncomputable section

namespace ChainFactorization.AInfinityModule

variable {R : Type u} [CommRing R] {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
  {B : ChainComplex (ModuleCat.{u} R) ℕ} (m : AInfinityModule A B)

/-- The operation without inputs from the algebra is the differential. -/
theorem op_zero_apply (v : Fin 0 → totalModule A.X) : m.op 0 v = totalD B := by
  rw [Subsingleton.elim v Fin.elim0, m.op_zero]

/-- The operation with one input from the algebra as a bilinear map. -/
def opOne : totalModule A.X →ₗ[R] totalModule B →ₗ[R] totalModule B :=
  (MultilinearMap.ofSubsingleton R _ _ (0 : Fin 1)).symm (m.op 1)

/-- The bilinear map is the operation. -/
theorem op_one_apply (v : Fin 1 → totalModule A.X) : m.op 1 v = m.opOne (v 0) :=
  congrArg (m.op 1) (funext fun i => congrArg v (Subsingleton.elim i 0))

/-- The Leibniz rule of the operation with one input. -/
theorem totalD_opOne {p : ℕ} {a : totalModule A.X}
    (ha : a ∈ LinearMap.range (lof R ℕ (fun n => A.X.X n) p)) (y : totalModule B) :
    totalD B (m.opOne a y) = m.opOne (totalD A.X a) y + (-1 : R) ^ p • m.opOne a (totalD B y) := by
  have h := m.relation 0 (fun _ => p) (fun _ => a) (fun _ => ha) y
  simp [Fin.sum_univ_two, op_zero_apply, op_one_apply, pow_add] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The bilinear maps on homogeneous elements. -/
def component {p q n : ℕ} (_ : p + q = n) : A.X.X p →ₗ[R] B.X q →ₗ[R] B.X n :=
  (m.opOne.compl₁₂ (lof R ℕ (fun n => A.X.X n) p) (lof R ℕ (fun n => B.X n) q)).compr₂
    (DirectSum.component R ℕ (fun n => B.X n) n)

/-- The operation on homogeneous elements. -/
theorem lof_component {p q n : ℕ} (h : p + q = n) (x : A.X.X p) (y : B.X q) :
    lof R ℕ (fun n => B.X n) n (m.component h x y) =
      m.opOne (lof R ℕ (fun n => A.X.X n) p x) (lof R ℕ (fun n => B.X n) q y) := by
  have hd := m.degree 1 (fun _ => p) (fun _ => x) q y
  rw [op_one_apply, show ∑ _ : Fin 1, p + q + 1 - 1 = n by simp [h]] at hd
  obtain ⟨z, hz⟩ := hd
  show lof R ℕ _ n (DirectSum.component R ℕ _ n (m.opOne _ _)) = _
  rw [← hz, DirectSum.component.lof_self]

/-- **The action of an A∞ module.**  The operation with one input from the algebra is a chain map
from the tensor product, and no other one. -/
theorem existsUnique_action : ∃! act : A.X ⊗ B ⟶ B, ∀ (p q : ℕ) (a : A.X.X p) (b : B.X q),
    m.op 1 ![lof R ℕ (fun l => A.X.X l) p a] (lof R ℕ (fun l => B.X l) q b) =
      lof R ℕ (fun l => B.X l) (p + q) (act.f (p + q)
        ((HomologicalComplex.ιTensorObj A.X B p q (p + q) rfl).hom (a ⊗ₜ[R] b))) := by
  have hφ {p q n l : ℕ} (h : p + q = n) (hl : l + 1 = n) (x : A.X.X p) (y : B.X q) :
      (B.d n l).hom (m.component h x y) =
        (if hp : p - 1 + q = l then m.component hp ((A.X.d p (p - 1)).hom x) y else 0) +
          (-1 : R) ^ p •
            (if hq : p + (q - 1) = l then m.component hq x ((B.d q (q - 1)).hom y) else 0) := by
    apply DirectSum.of_injective (β := fun l => B.X l) l
    change lof R ℕ (fun l => B.X l) l _ = lof R ℕ (fun l => B.X l) l _
    subst hl
    have h1 := m.totalD_opOne (LinearMap.mem_range_self (lof R ℕ (fun l => A.X.X l) p) x)
      (lof R ℕ (fun l => B.X l) q y)
    rw [← lof_component m h, totalD_lof, totalD_lof, totalD_lof] at h1
    refine h1.trans ?_
    rw [map_add, map_smul]
    congr 1
    · split_ifs with hp
      · exact (lof_component m hp _ _).symm
      · obtain rfl : p = 0 := by omega
        simp
    · congr 1
      split_ifs with hq
      · exact (lof_component m hq _ _).symm
      · obtain rfl : q = 0 := by omega
        simp
  refine ⟨pairingHom (fun h => m.component h) hφ, fun p q a b => ?_, fun act hact =>
    pairing_ext fun {p q n} h x y => DirectSum.of_injective (β := fun l => B.X l) n ?_⟩
  · rw [op_one_apply]
    exact (m.lof_component rfl a b).symm.trans
      (congrArg _ (pairing_pairingHom (fun h => m.component h) hφ rfl a b).symm)
  · subst h
    have h := hact p q x y
    rw [op_one_apply] at h
    exact h.symm.trans ((m.lof_component rfl x y).symm.trans
      (congrArg _ (pairing_pairingHom (fun h => m.component h) hφ rfl x y).symm))

variable (act : A.X ⊗ B ⟶ B) (hact : μ[A.X] ▷ B ≫ act = (α_ A.X A.X B).hom ≫ A.X ◁ act ≫ act)

/-- The operations of a differential graded module. -/
def strictOp : ∀ j : ℕ,
    MultilinearMap R (fun _ : Fin j => totalModule A.X) (totalModule B →ₗ[R] totalModule B)
  | 0 => MultilinearMap.constOfIsEmpty R _ (totalD B)
  | 1 => MultilinearMap.ofSubsingleton R _ _ (0 : Fin 1) (totalPairing act)
  | _ + 2 => 0

/-- There are no higher operations. -/
theorem strictOp_of_two_le {j : ℕ} (hj : 2 ≤ j) : strictOp act j = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

include hact in
/-- The action is associative. -/
theorem totalPairing_totalMul {p q : ℕ} {a b : totalModule A.X}
    (ha : a ∈ LinearMap.range (lof R ℕ (fun n => A.X.X n) p))
    (hb : b ∈ LinearMap.range (lof R ℕ (fun n => A.X.X n) q)) (y : totalModule B) :
    totalPairing act (totalMul A a b) y = totalPairing act a (totalPairing act b y) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨x', rfl⟩ := hb
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' h h' => simp [h, h']
  | of r z =>
    rw [totalMul_eq_totalPairing, totalPairing_lof _ rfl]
    change _ = totalPairing act _ (totalPairing act _ (lof R ℕ (fun n => B.X n) r z))
    rw [totalPairing_lof _ rfl, totalPairing_lof _ (add_assoc p q r).symm,
      ← (module_assoc_iff _ act).1 hact rfl]
    exact totalPairing_lof _ rfl _ _

/-- A differential graded module is an A∞ module without higher operations. -/
def ofAction : AInfinityModule A B where
  op := strictOp act
  degree
    | 0, p, x, b, y => by
      rw [show ∑ i, p i + b + 0 - 1 = b - 1 by simp]
      exact ⟨_, (totalD_lof y).symm⟩
    | 1, p, x, b, y => by
      rw [show ∑ i, p i + b + 1 - 1 = p 0 + b by simp]
      exact ⟨_, (totalPairing_lof act rfl (x 0) y).symm⟩
    | j + 2, p, x, b, y => ⟨0, by simp [strictOp]⟩
  op_zero := rfl
  relation
    | 0, p, a, ha, y => by
      have h := totalD_totalPairing act (a 0) y
      obtain ⟨x, hx⟩ := ha 0
      rw [← hx, parity_lof, hx, map_smul] at h
      simp [Fin.sum_univ_two, strictOp, pow_add]
      rw [h, LinearMap.smul_apply]
      abel
    | 1, p, a, ha, y => by
      have h := totalPairing_totalMul act hact (ha 0) (ha 1) y
      simp [Fin.sum_univ_succ, strictOp, pow_add]
      exact neg_add_eq_zero.2 h.symm
    | j + 2, p, a, ha, y => by
      have h (r : Fin (j + 2 + 2)) : strictOp act r = 0 ∨ strictOp act (j + 2 + 1 - r) = 0 := by
        rcases le_or_gt 2 (r : ℕ) with hr | hr
        exacts [.inl (strictOp_of_two_le act hr), .inr (strictOp_of_two_le act (by omega))]
      have h0 (r : Fin (j + 2 + 2)) :
          strictOp act r (fun i => a (i.castLE (Nat.le_of_lt_succ r.isLt)))
            (strictOp act (j + 2 + 1 - r)
              (fun i => a ⟨r + i, by have h1 := i.isLt; have h2 := r.isLt; omega⟩) y) = 0 := by
        rcases h r with hr | hr <;> simp [hr]
      simp [h0, strictOp_of_two_le act (j := j + 2) (by omega),
        strictOp_of_two_le act (j := j + 2 + 1) (by omega)]

variable {act m}

/-- The operation with one input on homogeneous elements, in terms of the chain map. -/
theorem opOne_lof (h : ∀ (p q : ℕ) (a : A.X.X p) (b : B.X q),
    m.op 1 ![lof R ℕ (fun l => A.X.X l) p a] (lof R ℕ (fun l => B.X l) q b) =
      lof R ℕ (fun l => B.X l) (p + q)
        (act.f (p + q) ((HomologicalComplex.ιTensorObj A.X B p q (p + q) rfl).hom (a ⊗ₜ[R] b))))
    {p q n : ℕ} (hn : p + q = n) (x : A.X.X p) (y : B.X q) :
    m.opOne (lof R ℕ (fun l => A.X.X l) p x) (lof R ℕ (fun l => B.X l) q y) =
      lof R ℕ (fun l => B.X l) n (pairing act hn x y) := by
  subst hn
  exact (congrArg (fun f => f (lof R ℕ (fun l => B.X l) q y)) (m.op_one_apply _)).symm.trans
    (h p q x y)

/-- Without higher operations the action is associative. -/
theorem opOne_totalMul (h2 : m.op 2 = 0) {p q : ℕ} (x : A.X.X p) (x' : A.X.X q)
    (y : totalModule B) :
    m.opOne (totalMul A (lof R ℕ (fun l => A.X.X l) p x) (lof R ℕ (fun l => A.X.X l) q x')) y =
      m.opOne (lof R ℕ (fun l => A.X.X l) p x) (m.opOne (lof R ℕ (fun l => A.X.X l) q x') y) := by
  have h := m.relation 1 ![p, q] ![lof R ℕ (fun l => A.X.X l) p x, lof R ℕ (fun l => A.X.X l) q x']
    (fun i => by fin_cases i <;> exact LinearMap.mem_range_self _ _) y
  simp [Fin.sum_univ_succ, op_zero_apply, op_one_apply, Finset.sum_filter, h2, pow_add] at h
  exact (neg_add_eq_zero.1 h).symm

/-- **A∞ modules without higher operations are the differential graded modules**: on a complex `B`
they are the associative actions `A ⊗ B ⟶ B`, the operation with one input from `A`. -/
theorem exists_equiv_strict (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ))
    (B : ChainComplex (ModuleCat.{u} R) ℕ) :
    ∃ e : {m : AInfinityModule A B // ∀ j, 2 ≤ j → m.op j = 0} ≃
        {act : A.X ⊗ B ⟶ B // μ[A.X] ▷ B ≫ act = (α_ A.X A.X B).hom ≫ A.X ◁ act ≫ act},
      ∀ m (p q : ℕ) (a : A.X.X p) (b : B.X q),
        m.1.op 1 ![lof R ℕ (fun l => A.X.X l) p a] (lof R ℕ (fun l => B.X l) q b) =
          lof R ℕ (fun l => B.X l) (p + q) ((e m).1.f (p + q)
            ((HomologicalComplex.ιTensorObj A.X B p q (p + q) rfl).hom (a ⊗ₜ[R] b))) := by
  choose φ hφ hφ' using fun m : AInfinityModule A B => m.existsUnique_action
  have hassoc (m : AInfinityModule A B) (h2 : m.op 2 = 0) :
      μ[A.X] ▷ B ≫ φ m = (α_ A.X A.X B).hom ≫ A.X ◁ φ m ≫ φ m := by
    refine (module_assoc_iff _ _).2 fun {p q r n} h h' x y z =>
      DirectSum.of_injective (β := fun l => B.X l) n ?_
    have e := opOne_totalMul h2 x y (lof R ℕ (fun l => B.X l) r z)
    rw [totalMul_eq_totalPairing, totalPairing_lof _ rfl, opOne_lof (hφ m) h, opOne_lof (hφ m) rfl,
      opOne_lof (hφ m) h'] at e
    exact e
  refine ⟨.ofBijective (fun m => ⟨φ m.1, hassoc m.1 (m.2 2 le_rfl)⟩)
    ⟨fun m m' h => ?_, fun a => ?_⟩, fun m => hφ m.1⟩
  · have hop : m.1.opOne = m'.1.opOne := by
      refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
        DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
      have h : φ m.1 = φ m'.1 := congrArg Subtype.val h
      exact (opOne_lof (hφ m.1) rfl x y).trans (h ▸ (opOne_lof (hφ m'.1) rfl x y).symm)
    have key : m.1.op = m'.1.op := funext fun j => match j with
      | 0 => MultilinearMap.ext fun v => by rw [op_zero_apply, op_zero_apply]
      | 1 => MultilinearMap.ext fun v => by rw [op_one_apply, op_one_apply, hop]
      | j + 2 => (m.2 _ (by omega)).trans (m'.2 _ (by omega)).symm
    obtain ⟨⟨op, _, _, _⟩, _⟩ := m
    obtain ⟨⟨op', _, _, _⟩, _⟩ := m'
    obtain rfl : op = op' := key
    rfl
  · exact ⟨⟨ofAction a.1 a.2, fun j hj => strictOp_of_two_le a.1 hj⟩, Subtype.ext
      (hφ' _ a.1 fun p q x y => totalPairing_lof a.1 rfl x y).symm⟩

end ChainFactorization.AInfinityModule

end
