import Canon.BMW.Braid
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Topology.Knot.Braid.BirmanWenzl

/-!
# The two presentations of the Birman–Murakami–Wenzl algebra

The library holds the Birman–Murakami–Wenzl algebra on `n` strands twice:

* `BMWAlgebraB R l m n`, presented by letters `g i`, `(g i)⁻¹`, `e i` and the relations of
  Birman and Wenzl;
* `BirmanWenzlAlgebra R l m n`, the quotient of the group algebra of the braid group by the
  relations between the crossings `σ i` and the elements `m⁻¹ (σ i + (σ i)⁻¹) - 1`.

This file proves that they are the same algebra: there is an isomorphism of `R`-algebras
`BMWAlgebraB.legacyEquiv` between them which matches the generators `g i` and the generators
`e i`.

## Main definitions and results

* `BMWAlgebraB.ofLegacy`, `BMWAlgebraB.toLegacy`: the two algebra maps, given by the universal
  properties of the two presentations.
* `BMWAlgebraB.legacyEquiv`: the isomorphism `BirmanWenzlAlgebra R l m n ≃ₐ[R] BMWAlgebraB R l m n`.
* `BMWAlgebraB.legacyEquiv_g`, `BMWAlgebraB.legacyEquiv_e`: its values on the generators.
-/

noncomputable section

open BraidGroup

namespace BirmanWenzlAlgebra

variable {R : Type*} [CommRing R] {l m : Rˣ} {n : ℕ}

/-- The crossing generator of `BirmanWenzlAlgebra` is the class of the generator `σ i` of the
braid group. -/
theorem g_eq_mk (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) = mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)) :=
  rfl

/-- The class of a crossing times the class of the inverse crossing is one. -/
theorem g_mul_mk_inv (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) * mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) =
      1 := by
  rw [g_eq_mk, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

/-- The class of the inverse crossing times the class of the crossing is one. -/
theorem mk_inv_mul_g (i : Fin (n - 1)) :
    mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) * (g i : BirmanWenzlAlgebra R l m n) =
      1 := by
  rw [g_eq_mk, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

/-- The crossing generator `g i` of `BirmanWenzlAlgebra` as an invertible element: its inverse is
the class of the inverse crossing. -/
def gUnit (i : Fin (n - 1)) : (BirmanWenzlAlgebra R l m n)ˣ where
  val := g i
  inv := mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹)
  val_inv := g_mul_mk_inv i
  inv_val := mk_inv_mul_g i

/-- The cup–cap generator of `BirmanWenzlAlgebra` in terms of the crossing generator:
`e i = m⁻¹ (g i + (g i)⁻¹) - 1`. -/
theorem e_eq (i : Fin (n - 1)) :
    (e i : BirmanWenzlAlgebra R l m n) =
      ((m⁻¹ : Rˣ) : R) • (g i + mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹)) - 1 := by
  rw [g_eq_mk, e, BirmanWenzl.cap, map_sub, map_smul, map_add, map_one]

/-- Kauffman's skein relation in `BirmanWenzlAlgebra`: `g i + (g i)⁻¹ = m (1 + e i)`. -/
theorem skein (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) + mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) =
      (m : R) • (1 + e i) := by
  rw [e_eq, add_sub_cancel, smul_smul, Units.mul_inv, one_smul]

/-- The tangle relation `e i * e j * e i = e i` of `BirmanWenzlAlgebra`, for neighbours. -/
theorem e_e_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (e i : BirmanWenzlAlgebra R l m n) * e j * e i = e i := by
  have := RingQuot.mkAlgHom_rel R
    (BirmanWenzl.Rel.cap_cap_cap (l := l) (m := m) (n := n) i j (by omega))
  simp only [map_mul] at this
  exact this

/-- The tangle relation `g i * g j * e i = e j * e i` of `BirmanWenzlAlgebra`, for neighbours. -/
theorem g_g_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g i : BirmanWenzlAlgebra R l m n) *
        (g j : BirmanWenzlAlgebra R l m n) *
        e i = e j * e i := by
  have := RingQuot.mkAlgHom_rel R
    (BirmanWenzl.Rel.sigma_sigma_cap (l := l) (m := m) (n := n) j i (by omega))
  simp only [map_mul] at this
  exact this

/-- The tangle relation `e i * g j * g i = e i * e j` of `BirmanWenzlAlgebra`, for neighbours. -/
theorem e_g_g (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (e i : BirmanWenzlAlgebra R l m n) *
        (g j : BirmanWenzlAlgebra R l m n) *
        (g i : BirmanWenzlAlgebra R l m n) =
      e i * e j := by
  have := RingQuot.mkAlgHom_rel R
    (BirmanWenzl.Rel.cap_sigma_sigma (l := l) (m := m) (n := n) i j (by omega))
  simp only [map_mul] at this
  exact this

/-- The untwisting relation `g i * e i = l⁻¹ e i` of `BirmanWenzlAlgebra`. -/
theorem g_mul_e (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) * e i =
      ((l⁻¹ : Rˣ) : R) • e i := by
  have := RingQuot.mkAlgHom_rel R
    (BirmanWenzl.Rel.sigma_mul_cap (l := l) (m := m) (n := n) i)
  simp only [map_mul, map_smul] at this
  exact this

/-- The untwisting relation `e i * g i = l⁻¹ e i` of `BirmanWenzlAlgebra`. -/
theorem e_mul_g (i : Fin (n - 1)) :
    (e i : BirmanWenzlAlgebra R l m n) *
        (g i : BirmanWenzlAlgebra R l m n) =
      ((l⁻¹ : Rˣ) : R) • e i := by
  have := RingQuot.mkAlgHom_rel R
    (BirmanWenzl.Rel.cap_mul_sigma (l := l) (m := m) (n := n) i)
  simp only [map_mul, map_smul] at this
  exact this

/-- The untwisting relation `e i * g j * e i = l e i` of `BirmanWenzlAlgebra`, for neighbours. -/
theorem e_g_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (e i : BirmanWenzlAlgebra R l m n) *
        (g j : BirmanWenzlAlgebra R l m n) *
        e i = (l : R) • e i := by
  have := RingQuot.mkAlgHom_rel R
    (BirmanWenzl.Rel.cap_sigma_cap (l := l) (m := m) (n := n) i j (by omega))
  simp only [map_mul, map_smul] at this
  exact this

end BirmanWenzlAlgebra

namespace BMWAlgebraB

variable (R : Type*) [CommRing R] (l m : Rˣ) (n : ℕ)

/-- The homomorphism from the braid group of the Coxeter matrix of type `A` to the units of
`BMWAlgebraB R l m n` which sends the generator `σ i` to the crossing generator `g i`. -/
def legacyBraidHom : BraidGroup n →* (BMWAlgebraB R l m n)ˣ :=
  (ofBraid l m n).comp (BraidGroup.artinEquiv n).toMonoidHom

variable {R n}

/-- Two algebra maps out of a group algebra agree as soon as they agree on the group. -/
theorem groupAlgHom_ext {G B : Type*} [Monoid G] [Semiring B] [Algebra R B]
    {φ ψ : MonoidAlgebra R G →ₐ[R] B}
    (h : ∀ b : G, φ (MonoidAlgebra.of R G b) = ψ (MonoidAlgebra.of R G b)) : φ = ψ :=
  (MonoidAlgebra.lift R B G).symm.injective (MonoidHom.ext h)

/-- The homomorphism `legacyBraidHom` sends the generator `σ i` of the braid group to the crossing
generator `g i`. -/
@[simp]
theorem legacyBraidHom_sigma (i : Fin (n - 1)) :
    legacyBraidHom R l m n (sigma i) = g l m i := by
  show ofBraid l m n (BraidGroup.artinEquiv n (sigma i)) = g l m i
  rw [BraidGroup.artinEquiv_sigma]
  exact Braid.BraidGroup.lift_σ ..

variable (R n)

/-- The algebra map from the group algebra of the braid group to `BMWAlgebraB R l m n` which
sends the generator `σ i` to the crossing generator `g i`. -/
def legacyGroupAlgHom : MonoidAlgebra R (BraidGroup n) →ₐ[R] BMWAlgebraB R l m n :=
  MonoidAlgebra.lift R (BMWAlgebraB R l m n) (BraidGroup n)
    ((Units.coeHom (BMWAlgebraB R l m n)).comp (legacyBraidHom R l m n))

variable {R n}

/-- The group-algebra map sends a braid to its image under `legacyBraidHom`. -/
theorem legacyGroupAlgHom_of (b : BraidGroup n) :
    legacyGroupAlgHom R l m n (MonoidAlgebra.of R (BraidGroup n) b) =
      (legacyBraidHom R l m n b : BMWAlgebraB R l m n) := by
  rw [legacyGroupAlgHom, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The group-algebra map sends the braid generator `σ i` to the crossing generator `g i`. -/
@[simp]
theorem legacyGroupAlgHom_of_sigma (i : Fin (n - 1)) :
    legacyGroupAlgHom R l m n (MonoidAlgebra.of R (BraidGroup n) (sigma i)) =
      (g l m i : BMWAlgebraB R l m n) := by
  rw [legacyGroupAlgHom_of, legacyBraidHom_sigma]

/-- The group-algebra map sends the inverse of the generator `σ i` of the braid group to the inverse
of the crossing generator `g i`. -/
@[simp]
theorem legacyGroupAlgHom_of_sigma_inv (i : Fin (n - 1)) :
    legacyGroupAlgHom R l m n (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) =
      (((g l m i)⁻¹ : (BMWAlgebraB R l m n)ˣ) : BMWAlgebraB R l m n) := by
  rw [legacyGroupAlgHom_of, map_inv, legacyBraidHom_sigma]

/-- The group-algebra map sends the element `m⁻¹ (σ i + (σ i)⁻¹) - 1` to the cup–cap generator
`e i`. -/
@[simp]
theorem legacyGroupAlgHom_cap (i : Fin (n - 1)) :
    legacyGroupAlgHom R l m n (BirmanWenzl.cap m i) = e l m i := by
  rw [BirmanWenzl.cap, map_sub, map_smul, map_add, map_one,
    legacyGroupAlgHom_of_sigma, legacyGroupAlgHom_of_sigma_inv, e_eq l m i]

/-- In `BMWAlgebraB`, `e i * (g j)⁻¹ * e i = l⁻¹ e i` for neighbours `i`, `j`. -/
theorem e_g_inv_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e l m i * (((g l m j)⁻¹ : (BMWAlgebraB R l m n)ˣ) : BMWAlgebraB R l m n) * e l m i =
      ((l⁻¹ : Rˣ) : R) • e l m i := by
  have hinv : (((g l m j)⁻¹ : (BMWAlgebraB R l m n)ˣ) : BMWAlgebraB R l m n) =
      (m : R) • (1 + e l m j) - (g l m j : BMWAlgebraB R l m n) := by
    rw [← skein l m j, add_sub_cancel_left]
  have hδ : (m : R) * (delta l m + 1) - l = ((l⁻¹ : Rˣ) : R) := by
    rw [delta, sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one, add_sub_cancel_left]
  rw [hinv, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul,
    e_mul_e, e_e_e l m i j h, e_g_e l m i j h, ← hδ, sub_smul, mul_smul, add_smul, one_smul,
    smul_add]

variable (R n)

/-- The algebra map from the quotient of the group algebra of the braid group to the presented
Birman–Murakami–Wenzl algebra which sends each crossing generator to the crossing generator with
the same index, and each cup–cap generator likewise. -/
def ofLegacy : BirmanWenzlAlgebra R l m n →ₐ[R] BMWAlgebraB R l m n :=
  RingQuot.liftAlgHom R ⟨legacyGroupAlgHom R l m n, by
    intro x y hxy
    cases hxy with
    | cap_mul_sigma i =>
      rw [map_mul, map_smul, legacyGroupAlgHom_cap, legacyGroupAlgHom_of_sigma]
      exact e_mul_g l m i
    | sigma_mul_cap i =>
      rw [map_mul, map_smul, legacyGroupAlgHom_cap, legacyGroupAlgHom_of_sigma]
      exact g_mul_e l m i
    | cap_mul_cap i =>
      rw [map_mul, map_smul, legacyGroupAlgHom_cap]
      exact e_mul_e l m i
    | cap_sigma_cap i j h =>
      rw [map_mul, map_mul, map_smul, legacyGroupAlgHom_cap, legacyGroupAlgHom_of_sigma]
      exact e_g_e l m i j (by omega)
    | cap_sigmaInv_cap i j h =>
      rw [map_mul, map_mul, map_smul, legacyGroupAlgHom_cap, legacyGroupAlgHom_of_sigma_inv]
      exact e_g_inv_e l m i j (by omega)
    | cap_cap_cap i j h =>
      rw [map_mul, map_mul, legacyGroupAlgHom_cap, legacyGroupAlgHom_cap]
      exact e_e_e l m i j (by omega)
    | sigma_sigma_cap i j h =>
      rw [map_mul, map_mul, map_mul, legacyGroupAlgHom_cap, legacyGroupAlgHom_cap,
        legacyGroupAlgHom_of_sigma, legacyGroupAlgHom_of_sigma]
      exact g_g_e l m j i (by omega)
    | cap_sigma_sigma i j h =>
      rw [map_mul, map_mul, map_mul, legacyGroupAlgHom_cap, legacyGroupAlgHom_cap,
        legacyGroupAlgHom_of_sigma, legacyGroupAlgHom_of_sigma]
      exact e_g_g l m i j (by omega)⟩

variable {R n}

/-- `BMWAlgebraB.ofLegacy` sends the class of an element of the group algebra to its image under the
group-algebra map. -/
theorem ofLegacy_mk (x : MonoidAlgebra R (BraidGroup n)) :
    ofLegacy R l m n (BirmanWenzlAlgebra.mk x) = legacyGroupAlgHom R l m n x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- `BMWAlgebraB.ofLegacy` sends the crossing generator `g i` to the crossing generator `g i`. -/
@[simp]
theorem ofLegacy_g (i : Fin (n - 1)) :
    ofLegacy R l m n (BirmanWenzlAlgebra.g i) = (g l m i : BMWAlgebraB R l m n) := by
  rw [BirmanWenzlAlgebra.g_eq_mk, ofLegacy_mk, legacyGroupAlgHom_of_sigma]

/-- `BMWAlgebraB.ofLegacy` sends the cup–cap generator `e i` to the cup–cap generator `e i`. -/
@[simp]
theorem ofLegacy_e (i : Fin (n - 1)) :
    ofLegacy R l m n (BirmanWenzlAlgebra.e i) = e l m i := by
  rw [BirmanWenzlAlgebra.e, ofLegacy_mk, legacyGroupAlgHom_cap]

variable (R n)

/-- The algebra map from the presented Birman–Murakami–Wenzl algebra to the quotient of the
group algebra of the braid group which sends each crossing generator to the crossing generator
with the same index, and each cup–cap generator likewise. -/
def toLegacy : BMWAlgebraB R l m n →ₐ[R] BirmanWenzlAlgebra R l m n :=
  lift l m (fun i => BirmanWenzlAlgebra.gUnit i) (fun i => BirmanWenzlAlgebra.e i)
    (fun i => BirmanWenzlAlgebra.skein i)
    (fun i j h => by
      show BirmanWenzlAlgebra.g i * BirmanWenzlAlgebra.g j * BirmanWenzlAlgebra.g i =
        BirmanWenzlAlgebra.g j * BirmanWenzlAlgebra.g i * BirmanWenzlAlgebra.g j
      simp only [BirmanWenzlAlgebra.g_eq_mk, ← map_mul]
      rw [sigma_braid_of_succ i j h.symm])
    (fun i j h => by
      show BirmanWenzlAlgebra.g i * BirmanWenzlAlgebra.g j =
        BirmanWenzlAlgebra.g j * BirmanWenzlAlgebra.g i
      simp only [BirmanWenzlAlgebra.g_eq_mk, ← map_mul]
      rw [(sigma_commute_of_lt i j (by omega)).eq])
    (fun i j h => BirmanWenzlAlgebra.e_e_e i j h)
    (fun i j h => BirmanWenzlAlgebra.g_g_e i j h)
    (fun i j h => BirmanWenzlAlgebra.e_g_g i j h)
    (fun i => BirmanWenzlAlgebra.g_mul_e i)
    (fun i => BirmanWenzlAlgebra.e_mul_g i)
    (fun i j h => BirmanWenzlAlgebra.e_g_e i j h)

variable {R n}

/-- `BMWAlgebraB.toLegacy` sends the crossing generator `g i` to the crossing generator `g i`. -/
@[simp]
theorem toLegacy_g (i : Fin (n - 1)) :
    toLegacy R l m n (g l m i : BMWAlgebraB R l m n) = BirmanWenzlAlgebra.g i :=
  lift_g ..

/-- `BMWAlgebraB.toLegacy` sends the cup–cap generator `e i` to the cup–cap generator `e i`. -/
@[simp]
theorem toLegacy_e (i : Fin (n - 1)) :
    toLegacy R l m n (e l m i) = BirmanWenzlAlgebra.e i :=
  lift_e ..

/-- `BMWAlgebraB.toLegacy` sends the image of a braid in `BMWAlgebraB` to its class. -/
theorem toLegacy_legacyBraidHom (b : BraidGroup n) :
    toLegacy R l m n (legacyBraidHom R l m n b : BMWAlgebraB R l m n) =
      BirmanWenzlAlgebra.mk (MonoidAlgebra.of R (BraidGroup n) b) := by
  have h : (Units.map (toLegacy R l m n).toRingHom.toMonoidHom).comp
      (legacyBraidHom R l m n) =
      MonoidHom.toHomUnits ((BirmanWenzlAlgebra.mk :
        MonoidAlgebra R (BraidGroup n) →ₐ[R] BirmanWenzlAlgebra R l m n).toMonoidHom.comp
          (MonoidAlgebra.of R (BraidGroup n))) := by
    refine PresentedGroup.ext fun i => Units.ext ?_
    show toLegacy R l m n (legacyBraidHom R l m n (sigma i) : BMWAlgebraB R l m n) = _
    rw [legacyBraidHom_sigma, toLegacy_g]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h b)

/-- `BMWAlgebraB.ofLegacy` after `BMWAlgebraB.toLegacy` is the identity of the presented algebra. -/
theorem ofLegacy_comp_toLegacy :
    (ofLegacy R l m n).comp (toLegacy R l m n) = AlgHom.id R (BMWAlgebraB R l m n) :=
  algHom_ext l m
    (fun i => by rw [AlgHom.comp_apply, toLegacy_g, ofLegacy_g, AlgHom.id_apply])
    (fun i => by rw [AlgHom.comp_apply, toLegacy_e, ofLegacy_e, AlgHom.id_apply])

/-- `BMWAlgebraB.toLegacy` after `BMWAlgebraB.ofLegacy` is the identity of the quotient of the group
algebra. -/
theorem toLegacy_comp_ofLegacy :
    (toLegacy R l m n).comp (ofLegacy R l m n) = AlgHom.id R (BirmanWenzlAlgebra R l m n) := by
  apply RingQuot.ringQuot_ext'
  refine groupAlgHom_ext fun b => ?_
  show toLegacy R l m n (ofLegacy R l m n (BirmanWenzlAlgebra.mk (MonoidAlgebra.of R _ b))) =
    BirmanWenzlAlgebra.mk (MonoidAlgebra.of R _ b)
  rw [ofLegacy_mk, legacyGroupAlgHom_of, toLegacy_legacyBraidHom]

variable (R n)

/-- The two presentations of the Birman–Murakami–Wenzl algebra on `n` strands give the same
algebra: the isomorphism of `R`-algebras from the quotient `BirmanWenzlAlgebra R l m n` of the
group algebra of the braid group onto the presented algebra `BMWAlgebraB R l m n` which sends
each crossing generator to the crossing generator with the same index, and each cup–cap
generator likewise. -/
def legacyEquiv : BirmanWenzlAlgebra R l m n ≃ₐ[R] BMWAlgebraB R l m n :=
  AlgEquiv.ofAlgHom (ofLegacy R l m n) (toLegacy R l m n) (ofLegacy_comp_toLegacy l m)
    (toLegacy_comp_ofLegacy l m)

variable {R n}

/-- The isomorphism `legacyEquiv` sends each crossing generator to the crossing generator with the
same index. -/
@[simp]
theorem legacyEquiv_g (i : Fin (n - 1)) :
    legacyEquiv R l m n (BirmanWenzlAlgebra.g i) = (g l m i : BMWAlgebraB R l m n) :=
  ofLegacy_g l m i

/-- The isomorphism `legacyEquiv` sends each cup–cap generator to the cup–cap generator with the
same index. -/
@[simp]
theorem legacyEquiv_e (i : Fin (n - 1)) :
    legacyEquiv R l m n (BirmanWenzlAlgebra.e i) = e l m i :=
  ofLegacy_e l m i

/-- The inverse of `legacyEquiv` sends each crossing generator to the crossing generator with the
same index. -/
@[simp]
theorem legacyEquiv_symm_g (i : Fin (n - 1)) :
    (legacyEquiv R l m n).symm (g l m i : BMWAlgebraB R l m n) = BirmanWenzlAlgebra.g i :=
  toLegacy_g l m i

/-- The inverse of `legacyEquiv` sends each cup–cap generator to the cup–cap generator with the same
index. -/
@[simp]
theorem legacyEquiv_symm_e (i : Fin (n - 1)) :
    (legacyEquiv R l m n).symm (e l m i) = BirmanWenzlAlgebra.e i :=
  toLegacy_e l m i

end BMWAlgebraB
