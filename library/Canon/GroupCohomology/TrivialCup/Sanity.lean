import Canon.GroupCohomology.TrivialCup
import Canon.Lemmas.GroupCohomology.TrivialCup.Reversal
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Tests for the cup product with trivial coefficients

The value on the classes of cocycles, the units on both sides, associativity, graded
commutativity in all degrees, and the products of the coordinates of `ℤ²` and `ℤ³`, whose values on
the fundamental cycles are `1`; naturality in the group, and the group of order two, whose class
of degree one in characteristic two has non-zero square.  In every degree a product of classes of
degree one has a determinant as its value on the cycle of commuting elements, so the coordinates of
`ℤⁿ` have non-zero product.
-/

namespace groupCohomology.TrivialCupSanity

universe u

open CategoryTheory

variable {k G : Type u} [CommRing k] [Group G]

/-- The differential of a `1`-cochain. -/
theorem d_one_apply (h : (Fin 1 → G) → k) (x : Fin 2 → G) :
    inhomogeneousCochains.d (Rep.trivial k G k) 1 h x =
      h (fun _ => x 1) - h (fun _ => x 0 * x 1) + h (fun _ => x 0) := by
  refine (TrivialCup.d_trivial_apply h x).trans ?_
  have e : ∀ i, TrivialCup.face i x = fun _ => TrivialCup.face i x 0 := fun i =>
    funext fun r => by rw [Subsingleton.elim r 0]
  rw [Fin.sum_univ_three, e 0, e 1, e 2]
  simp [TrivialCup.face_apply]
  abel

/-- On the classes of cocycles it is the class of the product of the values on the first and on
the last arguments. -/
theorem trivialCup_π {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) (t : cocycles (Rep.trivial k G k) (p + q))
    (ht : ∀ x : Fin (p + q) → G, iCocycles _ (p + q) t x =
      iCocycles (Rep.trivial k G k) p z (fun i => x ⟨i, by omega⟩) *
        iCocycles (Rep.trivial k G k) q w (fun i => x ⟨p + i, by omega⟩)) :
    trivialCup p q (π _ p z) (π _ q w) = π _ (p + q) t := by
  have hz : ((π (Rep.trivial k G k) p).hom.quotKerEquivOfSurjective
      fun x => groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm (π _ p z) =
        Submodule.Quotient.mk z :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  have hw : ((π (Rep.trivial k G k) q).hom.quotKerEquivOfSurjective
      fun x => groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm (π _ q w) =
        Submodule.Quotient.mk w :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [trivialCup, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hz, hw]
  show π _ _ (cocycleMul z w) = _
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
  rw [iCocycles_cocycleMul]
  exact funext fun x => (ht x).symm

/-- The class of the constant cochain `1` is a unit on the right. -/
theorem trivialCup_one {p : ℕ} (a : groupCohomology (Rep.trivial k G k) p) :
    trivialCup p 0 a (π _ 0 (cocyclesMk (A := Rep.trivial k G k) (fun _ => (1 : k))
      (TrivialCup.d_const k G 1))) = a := by
  induction a using groupCohomology_induction_on with
  | h z =>
    refine trivialCup_π (q := 0) z _ z fun x => ?_
    rw [iCocycles_mk]
    exact (mul_one _).symm

/-- An additive function of one argument is a cocycle. -/
theorem d_hom (f : G →* Multiplicative k) :
    inhomogeneousCochains.d (Rep.trivial k G k) 1 (fun x => (f (x 0)).toAdd) = 0 := by
  funext x
  refine (d_one_apply _ x).trans ?_
  simp only [map_mul, toAdd_mul]
  show _ = (0 : k)
  ring

/-- The class of a homomorphism. -/
noncomputable def homClass (f : G →* Multiplicative k) : groupCohomology (Rep.trivial k G k) 1 :=
  π _ 1 (cocyclesMk (A := Rep.trivial k G k) (fun x => (f (x 0)).toAdd) (d_hom f))

/-- The cocycle of the product of two homomorphisms. -/
theorem d_hom_mul_hom (f g : G →* Multiplicative k) :
    inhomogeneousCochains.d (Rep.trivial k G k) (1 + 1)
      (fun x => (f (x 0)).toAdd * (g (x 1)).toAdd) = 0 := by
  refine (TrivialCup.d_mulAt (p := 1) (q := 1) rfl (fun x => (f (x 0)).toAdd)
    fun x => (g (x 0)).toAdd).trans ?_
  rw [d_hom, d_hom]
  funext x
  show (0 : k) * _ + ((-1 : ℤ) ^ 1) • (_ * (0 : k)) = 0
  simp

/-- The product of two classes of degree one. -/
theorem trivialCup_homClass (f g : G →* Multiplicative k) :
    trivialCup 1 1 (homClass f) (homClass g) =
      π _ (1 + 1) (cocyclesMk (A := Rep.trivial k G k)
        (fun x => (f (x 0)).toAdd * (g (x 1)).toAdd) (d_hom_mul_hom f g)) := by
  refine trivialCup_π _ _ _ fun x => ?_
  rw [iCocycles_mk, iCocycles_mk, iCocycles_mk]
  rfl

/-- A cochain of degree two whose class is zero takes equal values on two commuting elements in
either order. -/
theorem eq_of_π_eq_zero {z : cocycles (Rep.trivial k G k) (1 + 1)} (hz : π _ (1 + 1) z = 0)
    {a b : G} (hab : Commute a b) :
    iCocycles (Rep.trivial k G k) (1 + 1) z ![a, b] =
      iCocycles (Rep.trivial k G k) (1 + 1) z ![b, a] := by
  obtain ⟨h, rfl⟩ := (TrivialCup.π_eq_zero_iff z).1 hz
  revert h
  rw [CochainComplex.prev_nat_succ]
  intro h _
  rw [iCocycles_toCocycles, inhomogeneousCochains.d_def]
  erw [d_one_apply h ![a, b], d_one_apply h ![b, a]]
  simp [hab.eq]
  ring

/-- Classes of degree one anticommute. -/
theorem trivialCup_homClass_add (f g : G →* Multiplicative k) :
    trivialCup 1 1 (homClass f) (homClass g) + trivialCup 1 1 (homClass g) (homClass f) = 0 := by
  rw [trivialCup_homClass, trivialCup_homClass, ← map_add, TrivialCup.π_eq_zero_iff,
    CochainComplex.prev_nat_succ]
  refine ⟨fun x => -((f (x 0)).toAdd * (g (x 0)).toAdd), ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles _ (1 + 1))).1 inferInstance
  rw [iCocycles_toCocycles, inhomogeneousCochains.d_def, map_add, iCocycles_mk, iCocycles_mk]
  funext x
  refine (d_one_apply _ x).trans ?_
  simp only [map_mul, toAdd_mul]
  show _ = (f (x 0)).toAdd * (g (x 1)).toAdd + (g (x 0)).toAdd * (f (x 1)).toAdd
  ring

/-- The two coordinates of `ℤ × ℤ`. -/
def coord (i : Bool) : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
  if i then AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)
  else AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)

/-- For `ℤ × ℤ` the product of the two coordinates is not zero, and differs from the product in
the other order. -/
theorem trivialCup_coord_ne :
    trivialCup 1 1 (homClass (coord true)) (homClass (coord false)) ≠ 0 ∧
      trivialCup 1 1 (homClass (coord true)) (homClass (coord false)) ≠
        trivialCup 1 1 (homClass (coord false)) (homClass (coord true)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [trivialCup_homClass] at h
    have h' := eq_of_π_eq_zero h (Commute.all (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
      (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))
    rw [iCocycles_mk] at h'
    simp [coord] at h'
  · rw [trivialCup_homClass, trivialCup_homClass, ← sub_eq_zero, ← map_sub] at h
    have h' := eq_of_π_eq_zero h (Commute.all (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
      (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))
    rw [map_sub, iCocycles_mk, iCocycles_mk] at h'
    change (_ : ℤ) - _ = _ - _ at h'
    simp [coord] at h'

/-! ### The laws in all degrees -/

/-- The identification of two equal degrees. -/
noncomputable def castDegree {m n : ℕ} (h : m = n) :
    groupCohomology (Rep.trivial k G k) m →ₗ[k] groupCohomology (Rep.trivial k G k) n :=
  (eqToHom (congrArg (fun i => groupCohomology (Rep.trivial k G k) i) h)).hom

/-- Classes in equal degrees of cocycles with the same values. -/
theorem castDegree_π {m n : ℕ} (h : m = n) (z : cocycles (Rep.trivial k G k) m)
    (t : cocycles (Rep.trivial k G k) n)
    (ht : ∀ x : Fin n → G, iCocycles _ n t x =
      iCocycles (Rep.trivial k G k) m z (fun i => x ⟨i, by omega⟩)) :
    castDegree h (π _ m z) = π _ n t := by
  subst h
  show π _ m z = π _ m t
  congr 1
  exact (ModuleCat.mono_iff_injective (iCocycles _ m)).1 inferInstance
    (funext fun x => (ht x).symm)

/-- The values of a product of cocycles. -/
theorem cocycleMul_apply {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) (x : Fin (p + q) → G) :
    iCocycles _ (p + q) (cocycleMul z w) x =
      iCocycles (Rep.trivial k G k) p z (fun i => x ⟨i, by omega⟩) *
        iCocycles (Rep.trivial k G k) q w (fun i => x ⟨p + i, by omega⟩) :=
  congrFun (iCocycles_cocycleMul z w) x

/-- **Associativity.** -/
theorem trivialCup_assoc {p q r : ℕ} (a : groupCohomology (Rep.trivial k G k) p)
    (b : groupCohomology (Rep.trivial k G k) q) (c : groupCohomology (Rep.trivial k G k) r) :
    castDegree (add_assoc p q r) (trivialCup (p + q) r (trivialCup p q a b) c) =
      trivialCup p (q + r) a (trivialCup q r b c) := by
  induction a using groupCohomology_induction_on with | h z => ?_
  induction b using groupCohomology_induction_on with | h w => ?_
  induction c using groupCohomology_induction_on with | h v => ?_
  rw [trivialCup_π z w _ (cocycleMul_apply z w), trivialCup_π w v _ (cocycleMul_apply w v),
    trivialCup_π _ v _ (cocycleMul_apply _ v), trivialCup_π z _ _ (cocycleMul_apply z _)]
  refine castDegree_π _ _ _ fun x => ?_
  rw [cocycleMul_apply, cocycleMul_apply, cocycleMul_apply, cocycleMul_apply, mul_assoc]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (congrArg _ ?_))
  funext i
  exact congrArg x (Fin.ext (by simp; omega))

/-- The class of the constant cochain `1` is a unit on the left too. -/
theorem one_trivialCup {p : ℕ} (a : groupCohomology (Rep.trivial k G k) p) :
    castDegree (zero_add p) (trivialCup 0 p (π _ 0 (cocyclesMk (A := Rep.trivial k G k)
      (fun _ => (1 : k)) (TrivialCup.d_const k G 1))) a) = a := by
  induction a using groupCohomology_induction_on with | h z => ?_
  rw [trivialCup_π _ z _ (cocycleMul_apply _ z)]
  refine castDegree_π _ _ _ fun x => ?_
  rw [cocycleMul_apply, iCocycles_mk]
  refine Eq.trans (congrArg _ ?_) (one_mul _).symm
  funext i
  exact congrArg x (Fin.ext (by simp))

/-- A cocycle has the class of its reversal. -/
theorem exists_reverse {n : ℕ} (z : cocycles (Rep.trivial k G k) n) :
    ∃ z' : cocycles (Rep.trivial k G k) n, π _ n z' = π _ n z ∧
      iCocycles _ n z' = TrivialCup.reverse n (iCocycles (Rep.trivial k G k) n z) := by
  cases n with
  | zero => exact ⟨z, rfl, (TrivialCup.reverse_zero _).symm⟩
  | succ n =>
    obtain ⟨h, hh⟩ := TrivialCup.exists_d_eq_reverse_sub (TrivialCup.d_iCocycles z)
    refine ⟨z + toCocycles (Rep.trivial k G k) n (n + 1) h, ?_, ?_⟩
    · rw [map_add, add_eq_left]
      exact ConcreteCategory.congr_hom
        ((inhomogeneousCochains (Rep.trivial k G k)).toCycles_comp_homologyπ n (n + 1)) h
    · funext x
      rw [map_add, iCocycles_toCocycles, inhomogeneousCochains.d_def]
      refine (congrArg (iCocycles (Rep.trivial k G k) (n + 1) z x + ·) (hh x)).trans ?_
      exact add_sub_cancel _ _

/-- **Graded commutativity**, in all degrees. -/
theorem trivialCup_graded_comm {p q : ℕ} (a : groupCohomology (Rep.trivial k G k) p)
    (b : groupCohomology (Rep.trivial k G k) q) :
    trivialCup p q a b = (-1 : k) ^ (p * q) • castDegree (add_comm q p) (trivialCup q p b a) := by
  induction a using groupCohomology_induction_on with | h z => ?_
  induction b using groupCohomology_induction_on with | h w => ?_
  obtain ⟨z', hz, hz'⟩ := exists_reverse z
  obtain ⟨w', hw, hw'⟩ := exists_reverse w
  obtain ⟨t', ht, ht'⟩ := exists_reverse (cocycleMul z w)
  rw [trivialCup_π z w _ (cocycleMul_apply z w), ← ht, ← hw, ← hz,
    trivialCup_π w' z' _ (cocycleMul_apply w' z')]
  have hd : inhomogeneousCochains.d (Rep.trivial k G k) (p + q)
      (TrivialCup.mulAt (add_comm q p) (iCocycles _ q w') (iCocycles _ p z')) = 0 := by
    refine (TrivialCup.d_mulAt _ _ _).trans ?_
    rw [TrivialCup.d_iCocycles, TrivialCup.d_iCocycles]
    funext x
    show (0 : k) * _ + ((-1 : ℤ) ^ q) • (_ * (0 : k)) = 0
    simp
  rw [castDegree_π _ _ (cocyclesMk (A := Rep.trivial k G k) _ hd) fun x => ?_, ← map_smul]
  · congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
    rw [map_smul, iCocycles_mk, ht', iCocycles_cocycleMul, hw', hz']
    exact TrivialCup.reverse_mulAt rfl _ _
  · rw [iCocycles_mk, cocycleMul_apply]
    rfl

/-- The value on the fundamental cycle of `ℤ²`: a cocycle of the class of the product of the two
coordinates takes the difference `1` on the two orders of the basis. -/
theorem value_coord_cup (z : cocycles (Rep.trivial ℤ (Multiplicative (ℤ × ℤ)) ℤ) (1 + 1))
    (hz : π _ (1 + 1) z = trivialCup 1 1 (homClass (coord true)) (homClass (coord false))) :
    iCocycles _ (1 + 1) z ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)] -
      iCocycles _ (1 + 1) z ![Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0)] =
        (1 : ℤ) := by
  rw [trivialCup_homClass, ← sub_eq_zero, ← map_sub] at hz
  have h' := eq_of_π_eq_zero hz (Commute.all (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
    (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))
  rw [map_sub, iCocycles_mk] at h'
  change (_ : ℤ) - _ = _ - _ at h'
  simp [coord] at h'
  show (_ : ℤ) - _ = 1
  linarith

/-- A cochain of degree three whose class is zero has alternating sum zero on three commuting
elements. -/
theorem alternating_eq_zero {z : cocycles (Rep.trivial k G k) (1 + 1 + 1)}
    (hz : π _ (1 + 1 + 1) z = 0) {a b c : G}
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) :
    iCocycles (Rep.trivial k G k) (1 + 1 + 1) z ![a, b, c] -
      iCocycles (Rep.trivial k G k) (1 + 1 + 1) z ![b, a, c] -
      iCocycles (Rep.trivial k G k) (1 + 1 + 1) z ![a, c, b] -
      iCocycles (Rep.trivial k G k) (1 + 1 + 1) z ![c, b, a] +
      iCocycles (Rep.trivial k G k) (1 + 1 + 1) z ![b, c, a] +
      iCocycles (Rep.trivial k G k) (1 + 1 + 1) z ![c, a, b] = (0 : k) := by
  obtain ⟨h, rfl⟩ := (TrivialCup.π_eq_zero_iff z).1 hz
  revert h
  rw [CochainComplex.prev_nat_succ]
  intro h _
  have e : ∀ x y w : G, iCocycles (Rep.trivial k G k) (1 + 1 + 1)
      (toCocycles (Rep.trivial k G k) (1 + 1) (1 + 1 + 1) h) ![x, y, w] =
        h ![y, w] - h ![x * y, w] + h ![x, y * w] - h ![x, y] := by
    intro x y w
    rw [iCocycles_toCocycles, inhomogeneousCochains.d_def]
    refine (TrivialCup.d_trivial_apply h ![x, y, w]).trans ?_
    have f0 : TrivialCup.face 0 ![x, y, w] = ![y, w] := by
      funext i; fin_cases i <;> simp [TrivialCup.face_apply]
    have f1 : TrivialCup.face 1 ![x, y, w] = ![x * y, w] := by
      funext i; fin_cases i <;> simp [TrivialCup.face_apply]
    have f2 : TrivialCup.face 2 ![x, y, w] = ![x, y * w] := by
      funext i; fin_cases i <;> simp [TrivialCup.face_apply]
    have f3 : TrivialCup.face 3 ![x, y, w] = ![x, y] := by
      funext i; fin_cases i <;> simp [TrivialCup.face_apply]
    rw [Fin.sum_univ_four, f0, f1, f2, f3]
    simp
    abel
  simp only [e, hab.eq, hac.eq, hbc.eq]
  ring

/-- The three coordinates of `ℤ³`. -/
def coord₃ (i : Fin 3) : Multiplicative (Fin 3 → ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) i)

/-- The basis of `ℤ³`. -/
def axis₃ (i : Fin 3) : Multiplicative (Fin 3 → ℤ) := Multiplicative.ofAdd (Pi.single i 1)

/-- The value on the fundamental cycle of `ℤ³`: a product with a factor of degree two takes the
value `1` on the alternating sum over the orders of the basis, so is not zero. -/
theorem value_coord₃_cup (z : cocycles (Rep.trivial ℤ (Multiplicative (Fin 3 → ℤ)) ℤ) (1 + 1 + 1))
    (hz : π _ (1 + 1 + 1) z = trivialCup (1 + 1) 1
      (trivialCup 1 1 (homClass (coord₃ 0)) (homClass (coord₃ 1))) (homClass (coord₃ 2))) :
    iCocycles _ (1 + 1 + 1) z ![axis₃ 0, axis₃ 1, axis₃ 2] -
      iCocycles _ (1 + 1 + 1) z ![axis₃ 1, axis₃ 0, axis₃ 2] -
      iCocycles _ (1 + 1 + 1) z ![axis₃ 0, axis₃ 2, axis₃ 1] -
      iCocycles _ (1 + 1 + 1) z ![axis₃ 2, axis₃ 1, axis₃ 0] +
      iCocycles _ (1 + 1 + 1) z ![axis₃ 1, axis₃ 2, axis₃ 0] +
      iCocycles _ (1 + 1 + 1) z ![axis₃ 2, axis₃ 0, axis₃ 1] = (1 : ℤ) := by
  rw [trivialCup_homClass, homClass, trivialCup_π _ _ _ (cocycleMul_apply _ _), ← sub_eq_zero,
    ← map_sub] at hz
  have h' := alternating_eq_zero hz (Commute.all (axis₃ 0) (axis₃ 1))
    (Commute.all (axis₃ 0) (axis₃ 2)) (Commute.all (axis₃ 1) (axis₃ 2))
  simp only [map_sub] at h'
  erw [iCocycles_cocycleMul] at h'
  rw [iCocycles_mk, iCocycles_mk] at h'
  change (((((_ : ℤ) - _) - (_ - _)) - (_ - _)) - (_ - _)) + (_ - _) + (_ - _) = 0 at h'
  simp [TrivialCup.mulAt, coord₃, axis₃] at h'
  simp only [axis₃, Nat.reduceAdd]
  show (((((_ : ℤ) - _) - _) - _) + _) + _ = 1
  linarith

/-- Trivial coefficients restrict to trivial coefficients. -/
noncomputable def resTrivial {H : Type u} [Group H] (f : G →* H) :
    Rep.res f (Rep.trivial k H k) ⟶ Rep.trivial k G k :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- **Naturality**: a homomorphism of groups carries products to products. -/
theorem map_trivialCup {H : Type u} [Group H] (f : G →* H) {p q : ℕ}
    (a : groupCohomology (Rep.trivial k H k) p) (b : groupCohomology (Rep.trivial k H k) q) :
    map f (resTrivial f) (p + q) (trivialCup p q a b) =
      trivialCup p q (map f (resTrivial f) p a) (map f (resTrivial f) q b) := by
  induction a using groupCohomology_induction_on with
  | h z =>
  induction b using groupCohomology_induction_on with
  | h w =>
    have hi : ∀ (n : ℕ) (t : cocycles (Rep.trivial k H k) n) (x : Fin n → G),
        iCocycles (Rep.trivial k G k) n (cocyclesMap f (resTrivial f) n t) x =
          iCocycles (Rep.trivial k H k) n t (f ∘ x) := fun n t x => by
      exact congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (cochainsMap f (resTrivial f)) n) t) x
    rw [trivialCup_π _ _ (cocycleMul z w) (fun x => congrFun (iCocycles_cocycleMul z w) x)]
    have e : ∀ (n : ℕ) (t : cocycles (Rep.trivial k H k) n),
        map f (resTrivial f) n (π _ n t) = π _ n (cocyclesMap f (resTrivial f) n t) := fun n t =>
      ConcreteCategory.congr_hom (π_map f (resTrivial f) n) t
    rw [e, e, e]
    refine (trivialCup_π _ _ _ fun x => ?_).symm
    rw [hi, hi, hi, iCocycles_cocycleMul]
    rfl

/-- For the group of order two with coefficients mod two the class of degree one has non-zero
square. -/
theorem trivialCup_self_ne_zero_zmod_two :
    trivialCup (k := ZMod 2) (G := Multiplicative (ZMod 2)) 1 1
      (homClass (MonoidHom.id _)) (homClass (MonoidHom.id _)) ≠ 0 := by
  intro hz
  rw [trivialCup_homClass] at hz
  obtain ⟨h, hh⟩ := (TrivialCup.π_eq_zero_iff _).1 hz
  revert h
  rw [CochainComplex.prev_nat_succ]
  intro h hh
  have ev : ∀ a b : Multiplicative (ZMod 2),
      h (fun _ => b) - h (fun _ => a * b) + h (fun _ => a) = a.toAdd * b.toAdd := by
    intro a b
    have e := congrFun (congrArg (iCocycles _ (1 + 1)) hh) ![a, b]
    rw [iCocycles_toCocycles, iCocycles_mk, inhomogeneousCochains.d_def] at e
    erw [d_one_apply h ![a, b]] at e
    simpa using e
  have h0 := ev 1 1
  have h1 := ev (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  rw [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl, ofAdd_zero] at h1
  simp only [one_mul, sub_self, zero_add, toAdd_one, zero_mul] at h0
  simp only [toAdd_ofAdd, mul_one] at h1
  generalize h (fun _ => Multiplicative.ofAdd (1 : ZMod 2)) = u at h1
  generalize h (fun _ => (1 : Multiplicative (ZMod 2))) = v at h0 h1
  subst h0
  revert h1
  revert u
  decide

/-! ### Products in all degrees -/

/-- The product, from the left, of the classes of `n` homomorphisms. -/
noncomputable def prodClass : (n : ℕ) → (Fin n → G →* Multiplicative k) →
    groupCohomology (Rep.trivial k G k) n
  | 0, _ => π _ 0 (cocyclesMk (A := Rep.trivial k G k) (fun _ => (1 : k))
      (TrivialCup.d_const k G 1))
  | n + 1, f => trivialCup n 1 (prodClass n (Fin.init f)) (homClass (f (Fin.last n)))

/-- The product of `n` classes of degree one has the cocycle with value the product of the values
in turn. -/
theorem exists_prodCocycle : ∀ (n : ℕ) (f : Fin n → G →* Multiplicative k),
    ∃ z, π _ n z = prodClass n f ∧
      ∀ x, iCocycles (Rep.trivial k G k) n z x = ∏ i, (f i (x i)).toAdd
  | 0, f => ⟨_, rfl, fun x => by rw [iCocycles_mk]; simp⟩
  | n + 1, f => by
    obtain ⟨z, hz, hv⟩ := exists_prodCocycle n (Fin.init f)
    refine ⟨cocycleMul z (cocyclesMk (A := Rep.trivial k G k)
      (fun x => (f (Fin.last n) (x 0)).toAdd) (d_hom _)), ?_, fun x => ?_⟩
    · rw [prodClass, ← hz, homClass]
      exact (trivialCup_π _ _ _ (cocycleMul_apply _ _)).symm
    · rw [cocycleMul_apply, hv, iCocycles_mk, Fin.prod_univ_castSucc]
      rfl

/-- The alternating sum over the orders of commuting elements kills coboundaries. -/
theorem alternating_d_eq_zero {n : ℕ} (h : (Fin n → G) → k) (e : Fin (n + 1) → G)
    (he : ∀ i j, Commute (e i) (e j)) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : k) *
      inhomogeneousCochains.d (Rep.trivial k G k) n h (e ∘ σ) = 0 := by
  have hd : ∀ σ : Equiv.Perm (Fin (n + 1)),
      inhomogeneousCochains.d (Rep.trivial k G k) n h (e ∘ σ) =
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) : ℤ) * h (TrivialCup.face i (e ∘ σ)) := fun σ => by
    refine (TrivialCup.d_trivial_apply h _).trans ?_
    simp [zsmul_eq_mul]
  have mid : ∀ j : Fin n, ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : k) *
      h (TrivialCup.face j.succ.castSucc (e ∘ σ)) = 0 := by
    intro j
    have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
    refine Finset.sum_involution (fun σ _ => σ * Equiv.swap j.castSucc j.succ) (fun σ _ => ?_)
      (fun σ _ _ hσ => hne ?_) (fun _ _ => Finset.mem_univ _) (fun σ _ => by
        simp [mul_assoc])
    · have hf : TrivialCup.face j.succ.castSucc (e ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm _)) =
          TrivialCup.face j.succ.castSucc (e ∘ σ) := by
        funext r
        simp only [TrivialCup.face_apply, Function.comp_apply, Equiv.Perm.coe_mul,
          Fin.val_castSucc, Fin.val_succ, add_left_inj, add_lt_add_iff_right]
        split_ifs with h1 h2
        · rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
        · obtain rfl : r = j := Fin.ext h2
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact he _ _
        · rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
      rw [hf, map_mul, Equiv.Perm.sign_swap hne]
      simp
    · have := DFunLike.congr_fun (mul_left_cancel (a := σ) (b := Equiv.swap j.castSucc j.succ)
        (c := 1) (by rw [hσ, mul_one])) j.castSucc
      simpa using this.symm
  have ends : ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : k) *
      h (TrivialCup.face (Fin.last (n + 1)) (e ∘ σ)) = (-1) ^ n *
        ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : k) *
          h (TrivialCup.face 0 (e ∘ σ)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (finRotate (n + 1))⁻¹) _ _ fun σ => ?_
    have hf : TrivialCup.face 0 (e ∘ (σ * (finRotate (n + 1))⁻¹ : Equiv.Perm _)) =
        TrivialCup.face (Fin.last (n + 1)) (e ∘ σ) := by
      funext r
      have hr : (finRotate (n + 1))⁻¹ r.succ = r.castSucc := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
      simp only [TrivialCup.face_apply, Function.comp_apply, Equiv.Perm.coe_mul, Fin.val_zero,
        Fin.val_last, if_neg (Nat.not_lt_zero _), if_neg (Nat.succ_ne_zero _), hr,
        if_pos (Nat.succ_lt_succ r.isLt)]
    rw [Equiv.coe_mulRight, hf, map_mul, map_inv, sign_finRotate, Int.units_inv_eq_self, Nat.add_sub_cancel]
    push_cast [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [← mul_assoc, ← mul_assoc, mul_comm ((-1 : k) ^ n) (_ : k), mul_assoc _ ((-1 : k) ^ n) ((-1 : k) ^ n),
      ← mul_pow]
    simp
  simp only [hd, Finset.mul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [← mul_assoc, mul_comm _ (((-1 : ℤ) ^ _ : ℤ) : k)]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hz : ∀ j : Fin n, ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : k) *
      h (TrivialCup.face j.castSucc.succ (e ∘ σ)) = 0 := mid
  simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, Fin.succ_last, ends]
  simp only [Fin.val_zero, pow_zero, Int.cast_one, one_mul, Fin.val_last, Int.cast_pow,
    Int.cast_neg, ← mul_assoc, ← pow_add]
  rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]
  simp

/-- The value of a product of `n` classes of degree one on the cycle of `n` commuting elements is
the determinant of their values: in every degree the product of the coordinates of `ℤⁿ` takes the
value `1` on the fundamental cycle. -/
theorem value_prodClass {n : ℕ} (f : Fin n → G →* Multiplicative k) (e : Fin n → G)
    (he : ∀ i j, Commute (e i) (e j)) (z : cocycles (Rep.trivial k G k) n)
    (hz : π _ n z = prodClass n f) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k) *
        iCocycles (Rep.trivial k G k) n z (e ∘ σ) =
      (Matrix.of fun j i => (f i (e j)).toAdd).det := by
  obtain ⟨w, hw, hv⟩ := exists_prodCocycle n f
  rw [← hw, ← sub_eq_zero, ← map_sub] at hz
  rw [Matrix.det_apply', ← sub_eq_zero]
  have key : ∀ σ : Equiv.Perm (Fin n), (∏ i, Matrix.of (fun j i => (f i (e j)).toAdd) (σ i) i) =
      iCocycles (Rep.trivial k G k) n w (e ∘ σ) := fun σ => (hv _).symm
  simp only [key]
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  obtain ⟨h, hh⟩ := (TrivialCup.π_eq_zero_iff (z - w)).1 hz
  have hv' : ∀ x, iCocycles (Rep.trivial k G k) n z x - iCocycles (Rep.trivial k G k) n w x =
      iCocycles (Rep.trivial k G k) n (z - w) x := fun x => by rw [map_sub]; rfl
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (hv' _)) ?_
  rw [← hh]
  revert h
  cases n with
  | zero =>
    intro h _
    refine Finset.sum_eq_zero fun σ _ => ?_
    erw [iCocycles_toCocycles, (inhomogeneousCochains _).shape _ _ (show
      ¬ (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 by simp)]
    exact mul_zero _
  | succ n =>
    rw [CochainComplex.prev_nat_succ]
    intro h _
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
      (congrFun (iCocycles_toCocycles h) _)) ?_
    rw [inhomogeneousCochains.d_def]
    exact alternating_d_eq_zero h e he

/-- The product of all `n` coordinates of `ℤⁿ` is not zero, whatever `n` is. -/
theorem prodClass_coord_ne_zero (n : ℕ) :
    prodClass n (fun i => (AddMonoidHom.toMultiplicative
      (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i))) ≠ 0 := by
  intro h
  have := value_prodClass (fun i => (AddMonoidHom.toMultiplicative
      (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)))
    (fun j => Multiplicative.ofAdd (Pi.single j 1)) (fun _ _ => Commute.all _ _) 0
    (by rw [map_zero, h])
  have hI : (Matrix.of fun j i => (AddMonoidHom.toMultiplicative
      (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)
        (Multiplicative.ofAdd (Pi.single j (1 : ℤ)))).toAdd) = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext j i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hI, Matrix.det_one] at this
  refine zero_ne_one (Eq.trans (Finset.sum_eq_zero fun σ _ => ?_).symm this)
  erw [map_zero]
  exact mul_zero _

end groupCohomology.TrivialCupSanity
