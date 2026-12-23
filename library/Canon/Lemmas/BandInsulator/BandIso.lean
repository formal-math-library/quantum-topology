import Canon.Lemmas.BandInsulator.PartialPolar
import Canon.Lemmas.BandInsulator.TwistedIso

/-!
# Intertwiners of bands

An isomorphism of the bundles of two bands is an invertible intertwining field of matrices, and
its polar part is a unitary one, which carries a Hermitian odd field to any Hermitian odd field to
which the isomorphism carries it.

## Main definitions

* `KTheory.BandFrame.Intertwines`: intertwining fields.
* `KTheory.BandFrame.isoMap`: the isomorphism of an invertible intertwining field.

## Main results

* `KTheory.BandFrame.exists_of_isIsoMap`: isomorphisms come from intertwining fields.
* `KTheory.BandFrame.Intertwines.polar`: the polar part intertwines.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer

namespace KTheory

open FreeFermion (cj cjVec sgn RangeInverse)

namespace BandFrame

variable {τ : EquivariantTwist} {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype k] [DecidableEq k]

/-- A continuous field of maps between two bands which commutes with the actions. -/
structure Intertwines (B : BandFrame τ n) (B' : BandFrame τ m) (R : τ.space → Matrix m n ℂ) :
    Prop where
  /-- Continuity. -/
  continuous : Continuous R
  /-- The values lie in the second band. -/
  proj_mul : ∀ x, B'.P x * R x = R x
  /-- The complement of the first band is sent to zero. -/
  mul_proj : ∀ x, R x * B.P x = R x
  /-- The symmetry. -/
  equiv : ∀ e x, B'.U e x * cj (τ.antiFlag e) (R x) = R (τ.liftAct e x) * B.U e x

variable {B : BandFrame τ n} {B' : BandFrame τ m} {B'' : BandFrame τ k}
  {R : τ.space → Matrix m n ℂ} {R' : τ.space → Matrix n m ℂ}

namespace Intertwines

/-- The composite of intertwiners. -/
lemma comp {S : τ.space → Matrix k m ℂ} (hS : B'.Intertwines B'' S) (hR : B.Intertwines B' R) :
    B.Intertwines B'' fun x => S x * R x where
  continuous := hS.continuous.matrix_mul hR.continuous
  proj_mul x := by rw [← Matrix.mul_assoc, hS.proj_mul]
  mul_proj x := by rw [Matrix.mul_assoc, hR.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, hS.equiv, Matrix.mul_assoc, hR.equiv,
      ← Matrix.mul_assoc]

/-- The adjoint of an intertwiner. -/
lemma adjoint (hR : B.Intertwines B' R) : B'.Intertwines B fun x => (R x)ᴴ where
  continuous := hR.continuous.matrix_conjTranspose
  proj_mul x := by simpa [(B.herm x).eq] using congrArg conjTranspose (hR.mul_proj x)
  mul_proj x := by simpa [(B'.herm x).eq] using congrArg conjTranspose (hR.proj_mul x)
  equiv e x := by
    have h := congrArg (fun A => B.U e x * Aᴴ * B'.U e x) (hR.equiv e x)
    simp only [conjTranspose_mul, ← FreeFermion.cj_conjTranspose, Matrix.mul_assoc, B'.isometry]
      at h
    rw [← FreeFermion.cj_mul, ← Matrix.mul_assoc (B.U e x) (B.U e x)ᴴ, B.coisometry] at h
    have hr : (R x)ᴴ * B'.P x = (R x)ᴴ := by
      simpa [(B'.herm x).eq] using congrArg conjTranspose (hR.proj_mul x)
    have hl : B.P (τ.liftAct e x) * (R (τ.liftAct e x))ᴴ = (R (τ.liftAct e x))ᴴ := by
      simpa [(B.herm _).eq] using congrArg conjTranspose (hR.mul_proj (τ.liftAct e x))
    rw [hr, ← Matrix.mul_assoc (B.P _) (R _)ᴴ, hl] at h
    exact h

/-- The polar part of an invertible intertwiner is an intertwiner. -/
lemma polar (hR : B.Intertwines B' R)
    (h : ∀ x, RangeInverse (B.P x) (B'.P x) (R x) (R' x)) :
    B.Intertwines B' fun x => FreeFermion.polar (B.P x) (B'.P x) (R x) where
  continuous := FreeFermion.continuous_polar B.P.continuous B'.P.continuous hR.continuous h
  proj_mul x := (h x).mul_polar
  mul_proj x := (h x).polar_mul
  equiv e x := FreeFermion.polar_intertwine (B.herm x) (B'.herm x) (B.herm _) (B'.herm _) _
    (by rw [B.mul_proj, B.proj_mul]) (by rw [B'.mul_proj, B'.proj_mul]) (hR.equiv e x)
    (hR.adjoint.equiv e x)

end Intertwines

/-- The polar part of an intertwiner of Hermitian fields intertwines them. -/
lemma polar_comm {A : τ.space → Matrix n n ℂ} {A' : τ.space → Matrix m m ℂ}
    (hA : B.IsOddField A) (hA' : B'.IsOddField A') (hh : ∀ x, (A x).IsHermitian)
    (hh' : ∀ x, (A' x).IsHermitian) (h : ∀ x, A' x * R x = R x * A x) (x : τ.space) :
    A' x * FreeFermion.polar (B.P x) (B'.P x) (R x) =
      FreeFermion.polar (B.P x) (B'.P x) (R x) * A x := by
  have hadj : A x * (R x)ᴴ = (R x)ᴴ * A' x := by
    simpa [(hh x).eq, (hh' x).eq] using (congrArg conjTranspose (h x)).symm
  simpa using FreeFermion.polar_intertwine (B.herm x) (B'.herm x) (B.herm x) (B'.herm x) false
    (U := A x) (V := A' x) (by simp [hA.mul_proj, hA.proj_mul])
    (by simp [hA'.mul_proj, hA'.proj_mul]) (by simpa using h x) (by simpa using hadj)

/-- Equivalences of the fibres from a pair of mutually inverse intertwiners. -/
def isoMap (hR : B.Intertwines B' R) (hR' : B'.Intertwines B R')
    (hl : ∀ x, R' x * R x = B.P x) (hr : ∀ x, R x * R' x = B'.P x) (x : τ.space) :
    B.twisted.bundle.E x ≃ₗ[ℂ] B'.twisted.bundle.E x :=
  FreeFermion.rangeEquiv (hc := B.P.continuous) (hP := B.idem) (hc' := B'.P.continuous)
    (hQ := B'.idem) (A := R x) (B := R' x) (hR.proj_mul x) (hR'.proj_mul x) (hl x) (hr x)

/-- The equivalences of an invertible intertwiner form an isomorphism. -/
lemma isIsoMap_isoMap (hR : B.Intertwines B' R) (hR' : B'.Intertwines B R')
    (hl : ∀ x, R' x * R x = B.P x) (hr : ∀ x, R x * R' x = B'.P x) :
    B.twisted.IsIsoMap B'.twisted (isoMap hR hR' hl hr) := by
  have d := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
  have d' := FreeFermion.rangeBundle_isInducing (P := B'.P) (hc := B'.P.continuous) (hP := B'.idem)
  refine ⟨d'.continuous_iff.2 ((continuous_fst.comp d.continuous).prodMk
      ((hR.continuous.comp (continuous_fst.comp d.continuous)).matrix_mulVec
        (continuous_snd.comp d.continuous))),
    d.continuous_iff.2 ((continuous_fst.comp d'.continuous).prodMk
      ((hR'.continuous.comp (continuous_fst.comp d'.continuous)).matrix_mulVec
        (continuous_snd.comp d'.continuous))), fun e {x y} h v => Subtype.ext ?_⟩
  show R y *ᵥ (B.U e x *ᵥ cjVec _ v.1) = B'.U e x *ᵥ cjVec _ (R x *ᵥ v.1)
  rw [mulVec_mulVec, ← FreeFermion.cj_mulVec, mulVec_mulVec, h, hR.equiv]

/-- The matrix of a family of maps between the bands. -/
def fieldOf (B : BandFrame τ n) (B' : BandFrame τ m)
    (f : ∀ x, B.twisted.bundle.E x →ₗ[ℂ] B'.twisted.bundle.E x) (x : τ.space) : Matrix m n ℂ :=
  LinearMap.toMatrix' ((Submodule.subtype _).comp ((f x).comp (B.P x).mulVecLin.rangeRestrict))

/-- The defining property of the matrix of a family of maps. -/
lemma fieldOf_mulVec (f : ∀ x, B.twisted.bundle.E x →ₗ[ℂ] B'.twisted.bundle.E x) (x : τ.space)
    (v : n → ℂ) :
    fieldOf B B' f x *ᵥ v = (f x ((B.P x).mulVecLin.rangeRestrict v)).1 := by
  rw [← Matrix.toLin'_apply, fieldOf, Matrix.toLin'_toMatrix']
  rfl

/-- On the band the matrix is the map. -/
lemma fieldOf_mulVec_coe (f : ∀ x, B.twisted.bundle.E x →ₗ[ℂ] B'.twisted.bundle.E x)
    (x : τ.space) (v : B.twisted.bundle.E x) : fieldOf B B' f x *ᵥ v.1 = (f x v).1 := by
  rw [fieldOf_mulVec]
  exact congrArg (fun w => (f x w).1) (Subtype.ext
    ((FreeFermion.mem_range_mulVecLin_iff (B.idem x)).1 v.2))

/-- A continuous family of maps which commutes with the action gives an intertwiner. -/
lemma intertwines_fieldOf (f : ∀ x, B.twisted.bundle.E x →ₗ[ℂ] B'.twisted.bundle.E x)
    (hc : Continuous fun p : TotalSpace ℂ B.twisted.bundle.E =>
      (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ B'.twisted.bundle.E))
    (hop : ∀ (e : τ.extension.carrier) {x y : τ.space} (h : y = τ.liftAct e x)
      (v : B.twisted.bundle.E x), f y (B.twisted.op e h v) = B'.twisted.op e h (f x v)) :
    B.Intertwines B' (fieldOf B B' f) where
  continuous := by
    refine continuous_matrix fun i j => ?_
    have d := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
    have d' := FreeFermion.rangeBundle_isInducing (P := B'.P) (hc := B'.P.continuous)
      (hP := B'.idem)
    have hs : Continuous fun x =>
        (⟨x, (B.P x).mulVecLin.rangeRestrict (Pi.single j 1)⟩ :
          TotalSpace ℂ B.twisted.bundle.E) :=
      d.continuous_iff.2 (continuous_id.prodMk
        (B.P.continuous.matrix_mulVec continuous_const))
    refine ((continuous_apply i).comp
      (continuous_snd.comp (d'.continuous.comp (hc.comp hs)))).congr fun x => ?_
    show (f x _).1 i = _
    rw [← fieldOf_mulVec, mulVec_single_one]
    rfl
  proj_mul x := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, fieldOf_mulVec]
    exact (FreeFermion.mem_range_mulVecLin_iff (B'.idem x)).1 (f x _).2
  mul_proj x := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, fieldOf_mulVec, fieldOf_mulVec]
    exact congrArg (fun w => (f x w).1) (Subtype.ext
      (by show B.P x *ᵥ (B.P x *ᵥ _) = B.P x *ᵥ _; rw [mulVec_mulVec, B.idem]))
  equiv e x := Matrix.ext_of_mulVec_single fun i => by
    have hu : cjVec (τ.antiFlag e) (Pi.single i (1 : ℂ)) = Pi.single i 1 := by
      funext l
      cases τ.antiFlag e <;> simp [cjVec, Pi.single_apply, apply_ite]
    have key := hop e rfl (x := x) ((B.P x).mulVecLin.rangeRestrict (Pi.single i 1))
    have key' := congrArg Subtype.val key
    rw [← fieldOf_mulVec_coe] at key'
    change fieldOf B B' f _ *ᵥ (B.U e x *ᵥ cjVec _ (B.P x *ᵥ Pi.single i 1)) =
      B'.U e x *ᵥ cjVec _ _ at key'
    rw [← fieldOf_mulVec, ← FreeFermion.cj_mulVec, mulVec_mulVec (M := B.U e x), B.mul_proj,
      ← FreeFermion.cj_mulVec, hu] at key'
    simp only [← mulVec_mulVec]
    exact key'.symm

/-- Every isomorphism of the bundles of two bands comes from an invertible intertwiner. -/
theorem exists_of_isIsoMap {f : ∀ x, B.twisted.bundle.E x ≃ₗ[ℂ] B'.twisted.bundle.E x}
    (hf : B.twisted.IsIsoMap B'.twisted f) :
    ∃ R R', B.Intertwines B' R ∧ B'.Intertwines B R' ∧
      (∀ x, RangeInverse (B.P x) (B'.P x) (R x) (R' x)) ∧
      ∀ x (v : B.twisted.bundle.E x), R x *ᵥ v.1 = (f x v).1 := by
  have h := intertwines_fieldOf (fun x => (f x).toLinearMap) hf.continuous
    fun e {x y} h v => hf.map_op e h v
  have h' := intertwines_fieldOf (fun x => (f x).symm.toLinearMap) hf.continuous_symm
    fun e {x y} h v => hf.symm.map_op e h v
  refine ⟨_, _, h, h', fun x => ⟨B.herm x, B'.herm x, B.idem x, B'.idem x, h.proj_mul x,
    h.mul_proj x, h'.proj_mul x, h'.mul_proj x, Matrix.ext_of_mulVec_single fun i => ?_,
    Matrix.ext_of_mulVec_single fun i => ?_⟩, fun x v => fieldOf_mulVec_coe _ x v⟩
  · rw [← mulVec_mulVec, fieldOf_mulVec _ x (Pi.single i 1), fieldOf_mulVec_coe]
    exact congrArg Subtype.val ((f x).symm_apply_apply _)
  · rw [← mulVec_mulVec, fieldOf_mulVec _ x (Pi.single i 1), fieldOf_mulVec_coe]
    exact congrArg Subtype.val ((f x).apply_symm_apply _)

end BandFrame

end KTheory

end
