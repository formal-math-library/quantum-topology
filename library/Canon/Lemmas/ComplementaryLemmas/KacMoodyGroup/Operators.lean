import Canon.Lemmas.ComplementaryLemmas.KacMoody.RankOne
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.DirectSum
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Exponentials

/-!
# The direct sum of all integrable lattices

The root groups, the torus and the elements `x_i(1) x_{-i}(-1) x_i(1)` act on the direct sum of all
integrable lattices over a Kac–Moody root datum, over every commutative ring.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X)

/-- The basis vectors of all integrable lattices. -/
abbrev Vectors := Σ M : IntegrableLattice D, M.basis

variable {D} in
/-- The weight and the degree of a basis vector. -/
def weight (p : Vectors D) : X × (I →₀ ℤ) := (p.1.weight p.2, p.1.degree p.2)

/-- The simple roots and coroots of a root datum, with the degrees. -/
def gradedRoots [DecidableEq I] : GradedRoots D.cartan (X × (I →₀ ℤ)) where
  root i := (D.root i, single i 1)
  coroot i := (D.coroot i).toAddMonoidHom.comp (AddMonoidHom.fst _ _)
  level i := (liftAddHom fun j ↦ if j = i then 0 else AddMonoidHom.id ℤ).comp (AddMonoidHom.snd _ _)
  isGeneralizedCartan := D.cartan_isGeneralizedCartan
  coroot_root := D.coroot_root
  level_root i j := by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_snd, liftAddHom_apply_single]
    split_ifs <;> rfl

variable (R : Type*) [CommRing R]

/-- The operators on the direct sum of all integrable lattices. -/
abbrev Operators := Module.End R (Vectors D →₀ R)

/-- The divided powers of the Chevalley generators on the direct sum of all integrable lattices. -/
def chevalley (s : ℤˣ) (i : I) : DividedFamily R (Vectors D →₀ R) where
  op n := sigmaEnd fun M ↦ baseChange R (M.divPow s i n)
  op_zero := by
    simp only [divPow_zero, baseChange_id]
    exact map_one sigmaEnd
  op_mul m n := by
    rw [← map_mul, ← map_nsmul]
    refine congrArg sigmaEnd (funext fun M ↦ ?_)
    exact (baseChange_comp _ _).symm.trans (by rw [M.divPow_comp, baseChange_nsmul]; rfl)
  finite := exists_sigmaEnd_eq_zero fun M b ↦ M.exists_forall_divPow_eq_zero s i (single b 1)

/-- The root groups of the simple roots (`s = 1`) and of their negatives (`s = -1`). -/
def rootElt (s : ℤˣ) (i : I) : Multiplicative R →* (Operators D R)ˣ := (chevalley D R s i).expUnits

/-- The torus. -/
def torusElt : (Multiplicative X →* Rˣ) →* (Operators D R)ˣ :=
  ((sigmaEnd (R := R)).toMonoidHom.comp
    (MonoidHom.pi fun M : IntegrableLattice D ↦ M.torusEnd R)).toHomUnits

variable {R}

/-- The elements `x_i(u) x_{-i}(-1/u) x_i(u)`. -/
def weylElt (i : I) (u : Rˣ) : (Operators D R)ˣ :=
  rootElt D R 1 i (.ofAdd (u : R)) * rootElt D R (-1) i (.ofAdd (-((u⁻¹ : Rˣ) : R))) *
    rootElt D R 1 i (.ofAdd (u : R))

variable {D}

/-- The root groups act on each lattice. -/
lemma val_rootElt (s : ℤˣ) (i : I) (a : Multiplicative R) :
    (rootElt D R s i a : Operators D R) = sigmaEnd fun M ↦ M.rootEnd R s i a := by
  refine lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  obtain ⟨N, hN⟩ := p.1.exists_forall_divPow_eq_zero s i (single p.2 (1 : R))
  have h (n : ℕ) : (chevalley D R s i).op n (single p 1) = mapDomain (Sigma.mk p.1)
      (baseChange R (p.1.divPow s i n) (single p.2 1)) :=
    sigmaMap_single (fun M : IntegrableLattice D ↦ baseChange R (M.divPow s i n)) p
  refine ((chevalley D R s i).expUnits_apply a.toAdd (N := N) fun n hn ↦ ?_).trans
    (Eq.trans ?_ (sigmaMap_single (fun M : IntegrableLattice D ↦ M.rootEnd R s i a) p).symm)
  · exact (h n).trans (by rw [hN n hn, mapDomain_zero])
  · refine Eq.trans ?_ (congrArg (mapDomain (Sigma.mk p.1))
      (p.1.rootAction_apply s i a.toAdd hN).symm)
    rw [mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun n _ ↦ (congrArg _ (h n)).trans (mapDomain_smul _ _).symm

/-- The torus acts on each lattice. -/
lemma val_torusElt (t : Multiplicative X →* Rˣ) :
    (torusElt D R t : Operators D R) = sigmaEnd fun M ↦ M.torusEnd R t := rfl

/-- The elements `x_i(u) x_{-i}(-1/u) x_i(u)` act on each lattice. -/
lemma val_weylElt (i : I) (u : Rˣ) :
    (weylElt D i u : Operators D R) = sigmaEnd fun M ↦ M.weylEnd R i u := by
  rw [weylElt, Units.val_mul, Units.val_mul, val_rootElt, val_rootElt, ← map_mul, ← map_mul]
  rfl

/-- The relation `w(1) x(a) = y(-a) w(1)`. -/
lemma weylElt_mul_rootElt (i : I) (a : R) : weylElt D i 1 * rootElt D R 1 i (.ofAdd a) =
    rootElt D R (-1) i (.ofAdd (-a)) * weylElt D i 1 := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_weylElt, val_rootElt, val_rootElt, ← map_mul, ← map_mul]
  exact congrArg sigmaEnd (funext fun M ↦ M.weylEnd_mul_rootEnd i a)

/-- The torus normalises the root groups. -/
lemma torusElt_mul_rootElt (t : Multiplicative X →* Rˣ) (s : ℤˣ) (i : I) (a : R) :
    torusElt D R t * rootElt D R s i (.ofAdd a) =
      rootElt D R s i (.ofAdd (((t (.ofAdd (D.root i))) ^ (s : ℤ) : Rˣ) * a)) * torusElt D R t := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_torusElt, val_rootElt, val_rootElt, ← map_mul, ← map_mul]
  exact congrArg sigmaEnd (funext fun M ↦ M.torusEnd_mul_rootEnd t s i a)

/-- The relation `w(u) = h(u) w(1)`. -/
lemma weylElt_eq (i : I) (u : Rˣ) :
    weylElt D i u = torusElt D R (cocharacter D R i u) * weylElt D i 1 := by
  refine Units.ext ?_
  rw [Units.val_mul, val_torusElt, val_weylElt, val_weylElt, ← map_mul]
  exact congrArg sigmaEnd (funext fun M ↦ M.weylEnd_eq i u)

end ComplementaryLemmas.KacMoodyGroup
