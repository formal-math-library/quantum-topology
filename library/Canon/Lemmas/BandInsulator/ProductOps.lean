import Canon.Lemmas.BandInsulator.ProductSplit
import Canon.Lemmas.BandInsulator.FramePair
import Canon.Lemmas.FreeFermion.Classes

/-!
# Frames of representations of a class

For a product of the translations with a class the constant frames on the torus are the same as
the representations of the generators of the class, and odd fields of such frames are the fields
with the symmetry of gapped Hamiltonians.

## Main definitions

* `AltlandZirnbauer.CartanLabel.ClassOps`: matrices for all symmetries of a class.
* `AltlandZirnbauer.CartanLabel.ClassOps.ofRep`: those of a representation of the generators.
* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.frameOf`: the constant frame of such matrices.
* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.repAt`: the representation of a frame.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.frame_ext`: constant frames by their generators.
* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.isOdd_iff`: the symmetry of fields by generators.
-/

noncomputable section

open Matrix KTheory
open FreeFermion (cj sgn labelSymm Rep)

namespace AltlandZirnbauer

/-- A sign as a point of the circle, read in `ℂ`. -/
lemma coe_signCircle (s : ℤˣ) : ((signCircle s : Circle) : ℂ) = sgn s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signCircle]

namespace CartanLabel

variable {L : CartanLabel}

/-- Whether a symmetry of a class is antiunitary. -/
abbrev isAnti (L : CartanLabel) (a : L.symmetries) : Bool :=
  decide (antiunitarySign (a : KleinGroup) = -1)

/-- The flags of a product. -/
lemma isAnti_mul (a b : L.symmetries) : L.isAnti (a * b) = (L.isAnti a ^^ L.isAnti b) := by
  simp only [isAnti, Subgroup.coe_mul, map_mul]
  rcases Int.units_eq_one_or (antiunitarySign (a : KleinGroup)) with h | h <;>
    rcases Int.units_eq_one_or (antiunitarySign (b : KleinGroup)) with h' | h' <;> simp [h, h']

/-- The flag of a generator. -/
lemma isAnti_genSymmetry (i : (labelSymm L).ι) :
    L.isAnti (L.genSymmetry i) = (labelSymm L).anti i := by
  rcases i with i | i | i <;>
    simp [isAnti, genSymmetry, timeReversal, particleHole, chiral, antiunitarySign]

/-- The pairing of signs is symmetric. -/
lemma signPairing_comm : ∀ (a b : ℤˣ) (g h : KleinGroup),
    signPairing a b g h = signPairing a b h g := by
  decide

/-- Unitary matrices for all symmetries of a class, multiplying up to the pairing of signs. -/
structure ClassOps (L : CartanLabel) (n : Type) [Fintype n] [DecidableEq n] where
  /-- The matrix of a symmetry. -/
  V : L.symmetries → Matrix n n ℂ
  /-- It is unitary. -/
  unitary : ∀ a, (V a)ᴴ * V a = 1
  /-- The multiplication. -/
  mul : ∀ a b, V a * cj (L.isAnti a) (V b) = sgn (L.pairing a b) • V (a * b)
  /-- The unit acts trivially. -/
  one : V 1 = 1

/-- A matrix with a flag, as the semilinear map it gives. -/
@[ext]
structure Semimatrix (n : Type) where
  /-- The matrix. -/
  mat : Matrix n n ℂ
  /-- Whether vectors are conjugated first. -/
  anti : Bool

namespace Semimatrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Composition of semilinear maps. -/
instance : Mul (Semimatrix n) := ⟨fun x y => ⟨x.mat * cj x.anti y.mat, x.anti ^^ y.anti⟩⟩

/-- The identity. -/
instance : One (Semimatrix n) := ⟨⟨1, false⟩⟩

omit [DecidableEq n] in
/-- The matrix of a composite. -/
lemma mat_mul (x y : Semimatrix n) : (x * y).mat = x.mat * cj x.anti y.mat := rfl

omit [DecidableEq n] in
/-- The flag of a composite. -/
lemma anti_mul (x y : Semimatrix n) : (x * y).anti = (x.anti ^^ y.anti) := rfl

instance : Monoid (Semimatrix n) where
  mul_assoc x y z := Semimatrix.ext
    (by simp only [mat_mul, anti_mul, FreeFermion.cj_mul, FreeFermion.cj_xor, Matrix.mul_assoc])
    (Bool.xor_assoc _ _ _)
  one_mul x := Semimatrix.ext (Matrix.one_mul _) (Bool.false_xor _)
  mul_one x := Semimatrix.ext (by simp [mat_mul, show (1 : Semimatrix n).mat = 1 from rfl])
    (Bool.xor_false _)

/-- A sign as a semilinear map. -/
def ofSign (s : ℤˣ) : Semimatrix n := ⟨sgn s • 1, false⟩

/-- Signs multiply. -/
lemma ofSign_mul (s t : ℤˣ) : ofSign s * ofSign t = (ofSign (s * t) : Semimatrix n) :=
  Semimatrix.ext (by simp [mat_mul, ofSign, FreeFermion.sgn_mul, smul_smul, mul_comm]) rfl

omit [Fintype n] in
/-- The trivial sign. -/
lemma ofSign_one : (ofSign 1 : Semimatrix n) = 1 :=
  Semimatrix.ext (by simp [ofSign]; rfl) rfl

/-- Signs are central. -/
lemma commute_ofSign (s : ℤˣ) (x : Semimatrix n) : Commute (ofSign s) x :=
  Semimatrix.ext (by simp [mat_mul, ofSign]) (by simp [anti_mul, ofSign])

/-- The matrix of a product with a sign. -/
lemma mat_ofSign_mul (s : ℤˣ) (x : Semimatrix n) : (ofSign s * x).mat = sgn s • x.mat := by
  simp [mat_mul, ofSign]

/-- A power with exponent a flag. -/
def sel (b : Bool) (x : Semimatrix n) : Semimatrix n := bif b then x else 1

/-- Powers with flags of an element of sign square. -/
lemma sel_mul_sel {x : Semimatrix n} {t : ℤˣ} (h : x * x = ofSign t) (b b' : Bool) :
    sel b x * sel b' x = ofSign (bif b && b' then t else 1) * sel (b ^^ b') x := by
  cases b <;> cases b' <;> simp [sel, ofSign_one, h]

/-- Products of unitaries are unitary. -/
lemma unitary_mul {x y : Semimatrix n} (hx : x.matᴴ * x.mat = 1) (hy : y.matᴴ * y.mat = 1) :
    (x * y).matᴴ * (x * y).mat = 1 := by
  rw [mat_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.matᴴ, hx, Matrix.one_mul,
    ← FreeFermion.cj_conjTranspose, ← FreeFermion.cj_mul, hy, FreeFermion.cj_one]

end Semimatrix

namespace ClassOps

open Semimatrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The representation of the generators. -/
def toRep (V : ClassOps L n) : Rep (labelSymm L) n where
  U i := V.V (L.genSymmetry i)
  unitary i := V.unitary _
  sq_mul i := by
    rw [← L.isAnti_genSymmetry, V.mul, show L.genSymmetry i * L.genSymmetry i = 1 from
      Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)), V.one]
    congr 2
    rcases i with ⟨ε, h⟩ | ⟨ε, h⟩ | ⟨h⟩
    · simp [pairing, genSymmetry, signPairing_timeReversal, timeSign, Option.mem_def.1 h]
    · simp [pairing, genSymmetry, signPairing_particleHole, chargeSign, Option.mem_def.1 h]
    · obtain ⟨rfl⟩ := h
      simp [pairing, genSymmetry, timeSign, chargeSign, timeReversalSquare, particleHoleSquare,
        signPairing]
  comm i j := by
    rw [← L.isAnti_genSymmetry, ← L.isAnti_genSymmetry, V.mul, V.mul, pairing, pairing,
      signPairing_comm, mul_comm (L.genSymmetry i), FreeFermion.sgn_one, one_smul]

variable (R : Rep (labelSymm L) n)

/-- The operator in the slot of time reversal, which holds the chiral symmetry in class AIII. -/
def timeOp : Semimatrix n :=
  if h : L.timeReversalSquare.isSome then
    ⟨R.U (Sum.inl ⟨L.timeReversalSquare.get h, Option.get_mem h⟩), true⟩
  else if h' : L = .AIII then ⟨R.U (Sum.inr (Sum.inr ⟨h'⟩)), false⟩ else 1

/-- The operator in the slot of particle-hole conjugation. -/
def chargeOp : Semimatrix n :=
  if h : L.particleHoleSquare.isSome then
    ⟨R.U (Sum.inr (Sum.inl ⟨L.particleHoleSquare.get h, Option.get_mem h⟩)), true⟩
  else 1

/-- The square of the first slot. -/
lemma timeOp_sq : timeOp R * timeOp R = ofSign L.timeSign := by
  unfold timeOp
  split_ifs with h h'
  · exact Semimatrix.ext ((R.sq_mul _).trans (by
      obtain ⟨ε, hε⟩ := Option.isSome_iff_exists.1 h
      simp [ofSign, timeSign, hε])) rfl
  · subst h'
    exact Semimatrix.ext ((R.sq_mul _).trans (by simp [ofSign, timeSign, timeReversalSquare])) rfl
  · rw [one_mul, show L.timeSign = 1 by simp [timeSign, Option.not_isSome_iff_eq_none.1 h],
      ofSign_one]

/-- The square of the second slot. -/
lemma chargeOp_sq : chargeOp R * chargeOp R = ofSign L.chargeSign := by
  unfold chargeOp
  split_ifs with h
  · exact Semimatrix.ext ((R.sq_mul _).trans (by
      obtain ⟨ε, hε⟩ := Option.isSome_iff_exists.1 h
      simp [ofSign, chargeSign, hε])) rfl
  · rw [one_mul, show L.chargeSign = 1 by simp [chargeSign, Option.not_isSome_iff_eq_none.1 h],
      ofSign_one]

/-- The slots commute. -/
lemma commute_ops : Commute (timeOp R) (chargeOp R) := by
  by_cases hA : L = .AIII
  · subst hA
    simp [chargeOp, particleHoleSquare]
  unfold timeOp chargeOp
  split_ifs <;> first
    | exact Commute.one_right _
    | exact Commute.one_left _
    | exact Semimatrix.ext ((R.comm _ _).trans (by simp [mat_mul])) rfl

/-- The semilinear map of a symmetry. -/
def semiOf (a : L.symmetries) : Semimatrix n :=
  sel (decide ((a : KleinGroup).1 * (a : KleinGroup).2 = -1)) (timeOp R) *
    sel (decide ((a : KleinGroup).2 = -1)) (chargeOp R)

/-- The semilinear maps multiply up to the pairing of signs. -/
lemma semiOf_mul (a b : L.symmetries) :
    semiOf R a * semiOf R b = ofSign (L.pairing a b) * semiOf R (a * b) := by
  have hc : ∀ p q : Bool, Commute (sel p (timeOp R)) (sel q (chargeOp R)) := fun p q => by
    cases p <;> cases q <;> simp [sel, commute_ops R]
  have hp : ∀ (t c : ℤˣ) (g h : KleinGroup), signPairing t c g h =
      (bif decide (g.1 * g.2 = -1) && decide (h.1 * h.2 = -1) then t else 1) *
        (bif decide (g.2 = -1) && decide (h.2 = -1) then c else 1) ∧
      decide ((g * h).1 * (g * h).2 = -1) = (decide (g.1 * g.2 = -1) ^^ decide (h.1 * h.2 = -1)) ∧
      decide ((g * h).2 = -1) = (decide (g.2 = -1) ^^ decide (h.2 = -1)) := by decide
  obtain ⟨e₁, e₂, e₃⟩ := hp L.timeSign L.chargeSign a b
  simp only [semiOf, pairing, Subgroup.coe_mul, e₁, e₂, e₃]
  rw [Commute.mul_mul_mul_comm (hc _ _).symm, sel_mul_sel (timeOp_sq R),
    sel_mul_sel (chargeOp_sq R), (commute_ofSign _ _).symm.mul_mul_mul_comm, ofSign_mul]

/-- The semilinear map of a generator. -/
lemma semiOf_genSymmetry (i : (labelSymm L).ι) :
    semiOf R (L.genSymmetry i) = ⟨R.U i, (labelSymm L).anti i⟩ := by
  rcases i with ⟨ε, h⟩ | ⟨ε, h⟩ | ⟨h⟩
  · have hs : L.timeReversalSquare.isSome := by simp [Option.mem_def.1 h]
    have e : (⟨L.timeReversalSquare.get hs, Option.get_mem hs⟩ :
        {ε // ε ∈ L.timeReversalSquare}) = ⟨ε, h⟩ := Subtype.ext (Option.get_of_mem _ h)
    show timeOp R * 1 = _
    rw [mul_one, timeOp, dif_pos hs, e]
    rfl
  · have hs : L.particleHoleSquare.isSome := by simp [Option.mem_def.1 h]
    have e : (⟨L.particleHoleSquare.get hs, Option.get_mem hs⟩ :
        {ε // ε ∈ L.particleHoleSquare}) = ⟨ε, h⟩ := Subtype.ext (Option.get_of_mem _ h)
    show 1 * chargeOp R = _
    rw [one_mul, chargeOp, dif_pos hs, e]
    rfl
  · obtain ⟨rfl⟩ := h
    show timeOp R * chargeOp R = _
    rw [timeOp, dif_neg (by simp [timeReversalSquare]), dif_pos rfl, chargeOp,
      dif_neg (by simp [particleHoleSquare]), mul_one]
    rfl

/-- The semilinear map of the unit. -/
lemma semiOf_one : semiOf R (1 : L.symmetries) = 1 := by
  simp [semiOf, sel]

/-- Semilinear maps of symmetries have their flags and are unitary. -/
lemma semiOf_spec (a : L.symmetries) :
    (semiOf R a).anti = L.isAnti a ∧ (semiOf R a).matᴴ * (semiOf R a).mat = 1 := by
  refine L.symmetries_induction (P := fun a => (semiOf R a).anti = L.isAnti a ∧
    (semiOf R a).matᴴ * (semiOf R a).mat = 1) ?_ (fun i => ?_) (fun a b ha hb => ?_) a
  · rw [semiOf_one]
    exact ⟨by simp [show (1 : Semimatrix n).anti = false from rfl, isAnti],
      by simp [show (1 : Semimatrix n).mat = 1 from rfl]⟩
  · rw [semiOf_genSymmetry, isAnti_genSymmetry]
    exact ⟨rfl, R.unitary i⟩
  · have he := semiOf_mul R a b
    have hu := unitary_mul ha.2 hb.2
    refine ⟨?_, ?_⟩
    · have := congrArg Semimatrix.anti he
      simp only [anti_mul, ofSign, Bool.false_xor] at this
      rw [← this, isAnti_mul, ha.1, hb.1]
    · rw [he, mat_ofSign_mul] at hu
      simpa [smul_smul] using hu

/-- **The matrices of a representation of the generators.** -/
def ofRep : ClassOps L n where
  V a := (semiOf R a).mat
  unitary a := (semiOf_spec R a).2
  mul a b := by
    rw [← (semiOf_spec R a).1, ← mat_mul, semiOf_mul, mat_ofSign_mul]
  one := by rw [semiOf_one]; rfl

/-- The generators act by the representation. -/
lemma toRep_ofRep : (ofRep R).toRep = R :=
  Rep.ext (funext fun i => congrArg Semimatrix.mat (semiOf_genSymmetry R i))

end ClassOps

end CartanLabel

namespace LatticeSymmetry.ClassSplit

open CartanLabel (ClassOps)

variable {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel} (S : σ.ClassSplit L)
  {n : Type} [Fintype n] [DecidableEq n]

include S

/-- The flag of an element is that of its image in the class. -/
lemma antiFlag_eq (e : σ.extension.carrier) :
    σ.twist.antiFlag e = L.isAnti (S.part e).base :=
  congrArg (fun s : ℤˣ => decide (s = -1)) (S.antiunitary_eq e)

/-- The parity of an element is that of its image in the class. -/
lemma parity_eq (e : σ.extension.carrier) :
    σ.twist.parity e = hamiltonianSign ((S.part e).base : KleinGroup) :=
  S.hamiltonian_eq e

omit S in
/-- Conjugation of a point of the circle by a flag. -/
lemma cond_conj_coe (b : Bool) (s : ℤˣ) (hb : b = decide (s = -1)) (w : Circle) :
    (bif b then (starRingEnd ℂ) (w : ℂ) else (w : ℂ)) = (signAct s w : Circle) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [hb, signAct, ← Circle.coe_inv_eq_conj]

/-- The phase by which an element acts beside the matrix of its symmetry of the class. -/
def phase (e : σ.extension.carrier) (x : σ.Torus) : Circle :=
  σ.momentumAct (σ.extension.ext.rightHom e) x (S.shift e) * (S.part e).circle

/-- The phase of a product. -/
lemma phase_mul (e e' : σ.extension.carrier) (x : σ.Torus) :
    S.phase (e * e') x = S.phase e (σ.momentumAct (σ.extension.ext.rightHom e') x) *
      signAct (σ.antiunitary (σ.extension.ext.rightHom e)) (S.phase e' x) *
        signCircle (L.pairing (S.part e).base (S.part e').base) := by
  have hφ : σ.antiunitary (σ.extension.ext.rightHom e) =
      restrictedSign L.symmetries (S.part e).base := S.antiunitary_eq e
  simp only [phase, map_mul, σ.momentumAct_mul, SignPairExtension.mul_def]
  rw [show ∀ y : σ.Torus, y (S.shift e * S.shift e') = y (S.shift e) * y (S.shift e') from
      fun y => MonoidHom.map_mul (y : σ.translations →* Circle) _ _,
    S.momentumAct_apply _ _ (S.shift e'), signAct_mul, hφ]
  ac_rfl

/-- Phases times matrices of symmetries multiply like the lifts. -/
lemma phase_smul_mul (V : ClassOps L n) (e e' : σ.extension.carrier) (x : σ.Torus) :
    (S.phase (e * e') x : ℂ) • V.V (S.part (e * e')).base =
      (S.phase e (σ.momentumAct (σ.extension.ext.rightHom e') x) : ℂ) • V.V (S.part e).base *
        cj (L.isAnti (S.part e).base) ((S.phase e' x : ℂ) • V.V (S.part e').base) := by
  rw [FreeFermion.cj_smul, cond_conj_coe (L.isAnti (S.part e).base)
      (σ.antiunitary (σ.extension.ext.rightHom e)) (by rw [S.antiunitary_eq]), Matrix.smul_mul,
    Matrix.mul_smul, V.mul, smul_smul, smul_smul, S.phase_mul, map_mul, Circle.coe_mul,
    Circle.coe_mul, coe_signCircle]
  rfl

/-- The constant frame of matrices for the symmetries of the class. -/
def frameOf (V : ClassOps L n) : TwistFrame σ.twist n where
  U e := ⟨fun x => (S.phase e x : ℂ) • V.V (S.part e).base, by
    have h : Continuous fun x : σ.Torus =>
        σ.momentumAct (σ.extension.ext.rightHom e) x (S.shift e) :=
      (BrillouinTorus.eval (S.shift e)).continuous.comp (σ.momentumAct _).continuous
    exact (continuous_subtype_val.comp (h.mul continuous_const)).smul continuous_const⟩
  unitary e x := by
    show ((S.phase e x : ℂ) • _)ᴴ * ((S.phase e x : ℂ) • _) = (1 : Matrix n n ℂ)
    simp [conjTranspose_smul, smul_smul, V.unitary, ← Circle.coe_inv_eq_conj]
  mul e e' x := by
    refine (S.phase_smul_mul V e e' x).trans ?_
    rw [← S.antiFlag_eq e]
    rfl
  inl z x := by
    show ((σ.momentumAct (σ.extension.ext.rightHom (σ.extension.ext.inl z)) x
        (S.shift (σ.extension.ext.inl z)) * (S.part (σ.extension.ext.inl z)).circle : Circle) : ℂ) •
      V.V (S.part (σ.extension.ext.inl z)).base = (z : ℂ) • 1
    rw [S.shift_inl, S.part_inl, V.one,
      show ∀ y : σ.Torus, y (1 : σ.translations) = 1 from
        fun y => MonoidHom.map_one (y : σ.translations →* Circle), one_mul]
  lift k x := by
    show ((σ.momentumAct (σ.extension.ext.rightHom (σ.splitting k)) x
        (S.shift (σ.splitting k)) * (S.part (σ.splitting k)).circle : Circle) : ℂ) •
      V.V (S.part (σ.splitting k)).base = _
    erw [S.shift_splitting, S.part_splitting]
    rw [show (1 : SignPairExtension L.symmetries
      L.timeSign L.chargeSign).base = 1 from rfl, V.one]
    erw [σ.rightHom_splitting]
    erw [σ.momentumAct_translation _ k.2]
    rw [show (1 : SignPairExtension L.symmetries L.timeSign
      L.chargeSign).circle = 1 from rfl, mul_one]
    rfl

/-- A lift acts by the matrix of its symmetry. -/
lemma frameOf_classLift (V : ClassOps L n) (a : L.symmetries) (x : σ.Torus) :
    (S.frameOf V).U (S.classLift a) x = V.V a := by
  show (S.phase (S.classLift a) x : ℂ) • V.V (S.part (S.classLift a)).base = V.V a
  rw [phase, S.shift_classLift, S.part_classLift,
    show ∀ y : σ.Torus, y (1 : σ.translations) = 1 from
      fun y => MonoidHom.map_one (y : σ.translations →* Circle)]
  simp

omit S in
/-- The trivial character. -/
def origin (σ : LatticeSymmetry d) : σ.Torus := (1 : σ.translations →* Circle)

/-- The origin is fixed. -/
lemma momentumAct_origin (g : σ.sym) : σ.momentumAct g (origin σ) = origin σ :=
  DFunLike.ext _ _ fun n => by
    rw [S.momentumAct_apply]
    exact one_zpow _

/-- The matrices of a frame at the origin. -/
def opsAt (M : TwistFrame σ.twist n) : ClassOps L n where
  V a := M.U (S.classLift a) (origin σ)
  unitary a := M.unitary _ _
  mul a b := by
    have h := M.mul (S.classLift a) (S.classLift b) (origin σ)
    rw [show σ.twist.liftAct (S.classLift b) (origin σ) = origin σ from S.momentumAct_origin _,
      S.antiFlag_eq, S.part_classLift] at h
    refine h.symm.trans ((congrArg (fun e => M.U e (origin σ)) (S.classLift_mul a b)).trans ?_)
    refine (M.mul (σ.extension.ext.inl _) _ _).trans ?_
    erw [σ.twist.antiFlag_inl]
    rw [FreeFermion.cj_false]
    refine (congrArg (· * _) (M.inl _ _)).trans ?_
    rw [Matrix.smul_mul, Matrix.one_mul, coe_signCircle]
  one := by
    rw [S.classLift_one, ← map_one σ.extension.ext.inl]
    exact (M.inl 1 _).trans (by simp)

/-- The representation of the generators of a frame at the origin. -/
def repAt (M : TwistFrame σ.twist n) : Rep (labelSymm L) n := (S.opsAt M).toRep

/-- A frame in which the generators of the class act by constant matrices. -/
def IsConst (M : TwistFrame σ.twist n) : Prop :=
  ∀ (i : (labelSymm L).ι) (x : σ.Torus),
    M.U (S.classLift (L.genSymmetry i)) x = M.U (S.classLift (L.genSymmetry i)) (origin σ)

/-- The frame of matrices is constant. -/
lemma isConst_frameOf (V : ClassOps L n) : S.IsConst (S.frameOf V) := fun i x => by
  rw [S.frameOf_classLift, S.frameOf_classLift]

/-- The representation of the frame of matrices. -/
lemma repAt_frameOf (V : ClassOps L n) : S.repAt (S.frameOf V) = V.toRep :=
  Rep.ext (funext fun _ => S.frameOf_classLift V _ _)

/-- **Constant frames with one representation are equal.** -/
theorem frame_ext {M M' : TwistFrame σ.twist n} (hM : S.IsConst M) (hM' : S.IsConst M')
    (h : S.repAt M = S.repAt M') (e : σ.extension.carrier) (x : σ.Torus) :
    M.U e x = M'.U e x := by
  revert x
  refine S.generated (P := fun e => ∀ x, M.U e x = M'.U e x) (fun z x => ?_) (fun k x => ?_)
    (fun i x => ?_) (fun e e' he he' x => ?_) e
  · exact (M.inl z x).trans (M'.inl z x).symm
  · exact (M.lift k x).trans (M'.lift k x).symm
  · exact (hM i x).trans ((congrFun (congrArg Rep.U h) i).trans (hM' i x).symm)
  · exact (M.mul e e' x).trans ((congrArg₂ (fun A B => A * cj _ B) (he _) (he' x)).trans
      (M'.mul e e' x).symm)

/-- A lift of a generator moves momenta as the generator does. -/
lemma liftAct_genSymmetry (i : (labelSymm L).ι) (x : σ.Torus) :
    σ.twist.liftAct (S.classLift (L.genSymmetry i)) x =
      FreeFermion.momAct (labelSymm L) σ.realTorus.conj i x := by
  show σ.momentumAct (σ.extension.ext.rightHom (S.classLift (L.genSymmetry i))) x = _
  refine DFunLike.ext (F := σ.Torus) _ _ fun k => ?_
  refine (S.momentumAct_apply _ x k).trans ?_
  rw [S.antiunitary_eq, S.part_classLift]
  rcases i with i | i | i
  · exact signAct_neg_one _
  · exact signAct_neg_one _
  · exact signAct_one _

/-- The flag of a lift of a generator. -/
lemma antiFlag_genSymmetry (i : (labelSymm L).ι) :
    σ.twist.antiFlag (S.classLift (L.genSymmetry i)) = (labelSymm L).anti i := by
  rw [S.antiFlag_eq, S.part_classLift, CartanLabel.isAnti_genSymmetry]

/-- The parity of a lift of a generator. -/
lemma parity_genSymmetry (i : (labelSymm L).ι) :
    σ.twist.parity (S.classLift (L.genSymmetry i)) = (labelSymm L).c i := by
  rw [S.parity_eq, S.part_classLift]
  rcases i with i | i | i <;> rfl

/-- **A field of a constant frame is odd if the generators of the class see it so.** -/
theorem isOdd_iff {M : TwistFrame σ.twist n} (hM : S.IsConst M) {A : σ.Torus → Matrix n n ℂ} :
    M.IsOdd A ↔ Continuous A ∧ ∀ i x, FreeFermion.EquivAt (S.repAt M) i (A x)
      (A (FreeFermion.momAct (labelSymm L) σ.realTorus.conj i x)) := by
  refine ⟨fun h => ⟨h.1, fun i x => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have := h.2 (S.classLift (L.genSymmetry i)) x
    rw [S.liftAct_genSymmetry, S.antiFlag_genSymmetry, S.parity_genSymmetry, hM] at this
    exact this
  refine S.generated (P := fun e => ∀ x, M.U e x * cj (σ.twist.antiFlag e) (A x) =
    sgn (σ.twist.parity e) • (A (σ.twist.liftAct e x) * M.U e x)) (fun z x => ?_) (fun k x => ?_)
    (fun i x => ?_) (fun e e' he he' x => ?_)
  · rw [show σ.twist.liftAct (σ.extension.ext.inl z) x = x from σ.twist.liftAct_inl z x,
      show σ.twist.antiFlag (σ.extension.ext.inl z) = false from σ.twist.antiFlag_inl z,
      show M.U (σ.extension.ext.inl z) x = (z : ℂ) • 1 from M.inl z x]
    have hp : σ.twist.parity (σ.extension.ext.inl z) = 1 :=
      (congrArg σ.hamiltonian (σ.extension.ext.rightHom_inl z)).trans (map_one _)
    simp [hp]
  · rw [show σ.twist.liftAct (σ.splitting k) x = x from σ.twist.liftAct_lift k x,
      show σ.twist.antiFlag (σ.splitting k) = false from σ.twist.antiFlag_lift k,
      show M.U (σ.splitting k) x = _ from M.lift k x,
      show σ.twist.parity (σ.splitting k) = 1 from (congrArg σ.hamiltonian
        (σ.rightHom_splitting k)).trans (σ.hamiltonian_translation _ k.2)]
    simp
  · show M.U (S.classLift (L.genSymmetry i)) x *
        cj (σ.twist.antiFlag (S.classLift (L.genSymmetry i))) (A x) = _
    rw [S.antiFlag_genSymmetry, S.parity_genSymmetry]
    erw [S.liftAct_genSymmetry, hM i x]
    exact h.2 i x
  · rw [show M.U (e * e') x = _ from M.mul e e' x,
      show σ.twist.antiFlag (e * e') = _ from σ.twist.antiFlag_mul e e',
      show σ.twist.liftAct (e * e') x = _ from σ.twist.liftAct_mul e e' x,
      show σ.twist.parity (e * e') = σ.twist.parity e * σ.twist.parity e' from
        (congrArg σ.hamiltonian (map_mul σ.extension.ext.rightHom e e')).trans (map_mul _ _ _),
      FreeFermion.cj_xor, Matrix.mul_assoc,
      ← FreeFermion.cj_mul, he', FreeFermion.cj_sgn_smul, FreeFermion.cj_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, he, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      ← FreeFermion.sgn_mul, mul_comm (σ.twist.parity e')]

end LatticeSymmetry.ClassSplit

end AltlandZirnbauer

end
