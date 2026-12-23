import Canon.AlgebraicGeometry.Prestack.AffineScheme
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

universe u

open CategoryTheory Opposite Limits

namespace SqZero

variable (k : Type u) [Field k]

/-- A connective graded-commutative `k`-algebra `R ⊕ M 0[1] ⊕ M 1[2] ⊕ ⋯` with zero
differential in which every product of two elements of negative degree vanishes (`M j` sits in
cohomological degree `-(j+1)`); e.g. `k[ε]`, `|ε| = -1`, the derived self-intersection
`pt ×_{𝔸¹} pt` of the origin of `𝔸¹`. -/
structure Obj where
  /-- The degree-`0` part, a classical commutative `k`-algebra. -/
  R : Under (CommRingCat.of k)
  /-- The degree-`-(j+1)` part, an `R`-module. -/
  M : ℕ → ModuleCat.{u} R.right

variable {k}

/-- A map of graded square-zero algebras: a `k`-algebra map in degree `0` and additive
maps in negative degrees, semilinear over it. -/
structure Hom (A B : Obj k) where
  /-- The degree-`0` component. -/
  f : A.R ⟶ B.R
  /-- The degree-`-(j+1)` components. -/
  g : ∀ j, A.M j →+ B.M j
  g_smul : ∀ j (r : A.R.right) (m : A.M j), g j (r • m) = f.right.hom r • g j m

theorem Hom.ext' {A B : Obj k} {φ ψ : Hom A B} (hf : φ.f = ψ.f) (hg : ∀ j, φ.g j = ψ.g j) :
    φ = ψ := by
  cases φ; cases ψ; cases hf; obtain rfl : _ = _ := funext hg; rfl

instance : Category.{u} (Obj k) where
  Hom := Hom
  id A := ⟨𝟙 A.R, fun _ => AddMonoidHom.id _, fun _ _ _ => rfl⟩
  comp φ ψ := ⟨φ.f ≫ ψ.f, fun j => (ψ.g j).comp (φ.g j), fun j r m => by
    simp [φ.g_smul, ψ.g_smul]⟩
  id_comp φ := Hom.ext' (Category.id_comp _) fun _ => rfl
  comp_id φ := Hom.ext' (Category.comp_id _) fun _ => rfl
  assoc φ ψ χ := Hom.ext' (Category.assoc _ _ _) fun _ => rfl

@[ext]
theorem hom_ext {A B : Obj k} {φ ψ : A ⟶ B} (hf : φ.f = ψ.f) (hg : ∀ j, φ.g j = ψ.g j) :
    φ = ψ :=
  Hom.ext' hf hg

/-- `A` has `H^{-i}(A) = 0` for `i > n`. -/
def coconn (n : ℕ) : ObjectProperty (Obj k) := fun A => ∀ j, n ≤ j → Subsingleton (A.M j)

/-- The truncation `τ^{≥-n} A`: degree `-(j+1)` is `M j` for `j < n` and `0` otherwise
(written `PLift (j < n) → M j`). -/
def truncObj (n : ℕ) (A : Obj k) : Obj k :=
  ⟨A.R, fun j => ModuleCat.of A.R.right (PLift (j < n) → A.M j)⟩

theorem coconn_truncObj (n : ℕ) (A : Obj k) : coconn n (truncObj n A) := fun _ hj =>
  ⟨fun x y => funext fun h => absurd h.down (by omega)⟩

/-- `τ^{≥-n}` on maps. -/
def truncHom (n : ℕ) {A B : Obj k} (φ : A ⟶ B) : truncObj n A ⟶ truncObj n B :=
  ⟨φ.f, fun j => AddMonoidHom.compLeft (φ.g j) _, fun j r x => funext fun h => φ.g_smul j r (x h)⟩

/-- The functor `τ^{≥-n}`. -/
def trunc (n : ℕ) : Obj k ⥤ (coconn (k := k) n).FullSubcategory where
  obj A := ⟨truncObj n A, coconn_truncObj n A⟩
  map φ := ObjectProperty.homMk (truncHom n φ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit `A → τ^{≥-n} A`. -/
def unitMor (n : ℕ) (A : Obj k) : A ⟶ truncObj n A :=
  ⟨𝟙 A.R, fun _ => ⟨⟨fun m _ => m, rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- `x ↦ g (x ⟨h⟩)` if `h : j < n`, else `0`. -/
def liftAux {M N : Type u} [AddCommGroup M] [AddCommGroup N] (n j : ℕ) (g : M →+ N) :
    (PLift (j < n) → M) →+ N where
  toFun x := if h : j < n then g (x ⟨h⟩) else 0
  map_zero' := by split_ifs <;> simp
  map_add' x y := by split_ifs <;> simp

/-- The factorisation `τ^{≥-n} A → B` of `A → B` with `B` `n`-coconnective. -/
def lift (n : ℕ) {A B : Obj k} (φ : A ⟶ B) : truncObj n A ⟶ B :=
  ⟨φ.f, fun j => liftAux n j (φ.g j), fun j r x => by
    change (if h : j < n then _ else 0) = _ • (if h : j < n then _ else 0)
    split_ifs
    · exact φ.g_smul j r _
    · exact (smul_zero _).symm⟩

theorem lift_unitMor (n : ℕ) {A B : Obj k} (hB : coconn n B) (ψ : truncObj n A ⟶ B) :
    lift n (unitMor n A ≫ ψ) = ψ := by
  refine hom_ext (Category.id_comp _) fun j => AddMonoidHom.ext fun x => ?_
  change (if h : j < n then ψ.g j (fun _ => x ⟨h⟩) else 0) = ψ.g j x
  split_ifs with h
  · exact congrArg (ψ.g j) (funext fun _ => rfl)
  · exact (hB j (by omega)).elim _ _

theorem unitMor_lift (n : ℕ) {A B : Obj k} (hB : coconn n B) (φ : A ⟶ B) :
    unitMor n A ≫ lift n φ = φ := by
  refine hom_ext (Category.id_comp _) fun j => AddMonoidHom.ext fun m => ?_
  change (if h : j < n then φ.g j m else 0) = φ.g j m
  split_ifs with h
  · rfl
  · exact (hB j (by omega)).elim _ _

/-- `τ^{≥-n} ⊣ ι`. -/
def adj (n : ℕ) : trunc (k := k) n ⊣ (coconn n).ι :=
  Adjunction.mk'
    { homEquiv := fun A B =>
        { toFun := fun ψ => unitMor n A ≫ ψ.hom
          invFun := fun φ => ObjectProperty.homMk (lift n φ)
          left_inv := fun ψ => ObjectProperty.hom_ext _ (lift_unitMor n B.2 ψ.hom)
          right_inv := fun φ => unitMor_lift n B.2 φ }
      unit := { app := unitMor n, naturality := fun _ _ _ => rfl }
      counit := { app := fun B => ObjectProperty.homMk (lift n (𝟙 B.obj))
                  naturality := fun B B' ψ => ObjectProperty.hom_ext _ (by
                    refine hom_ext rfl fun j => AddMonoidHom.ext fun x => ?_
                    change (if h : j < n then _ else 0) = ψ.hom.g j (if h : j < n then _ else 0)
                    split_ifs
                    · rfl
                    · exact (map_zero _).symm) }
      homEquiv_unit := rfl
      homEquiv_counit := fun {A B φ} => ObjectProperty.hom_ext _ (by
        refine hom_ext (Category.comp_id _).symm fun j => AddMonoidHom.ext fun x => ?_
        change (if h : j < n then _ else 0) = (if h : j < n then _ else 0)
        split_ifs <;> rfl) }

/-- `H^0`, `A ↦ R`. -/
def H0 : Obj k ⥤ Under (CommRingCat.of k) where
  obj := Obj.R
  map := Hom.f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On `0`-coconnective objects (every `M j` zero) `H^0` is an equivalence onto classical
`k`-algebras. -/
theorem isEquivalence_H0_coconn_zero : ((coconn (k := k) 0).ι ⋙ H0).IsEquivalence where
  faithful := ⟨fun {_ B} _ _ h => ObjectProperty.hom_ext _
    (hom_ext h fun j => AddMonoidHom.ext fun _ => (B.2 j (Nat.zero_le j)).elim _ _)⟩
  full := ⟨fun {_ _} f => ⟨ObjectProperty.homMk ⟨f, fun _ => 0, fun _ _ _ => by simp⟩, rfl⟩⟩
  essSurj := ⟨fun R => ⟨⟨⟨R, fun _ => ModuleCat.of R.right PUnit.{u + 1}⟩,
    fun _ _ => (inferInstance : Subsingleton PUnit)⟩, ⟨Iso.refl _⟩⟩⟩

/-- The ground field `(k, 0)` is initial. -/
noncomputable def isInitialOne :
    IsInitial (⟨Under.mk (𝟙 (CommRingCat.of k)), fun _ => ModuleCat.of _ PUnit.{u + 1}⟩ : Obj k) :=
  IsInitial.ofUniqueHom
    (fun B => ⟨Under.mkIdInitial.to B.R, fun _ => 0, fun _ _ _ => by simp⟩)
    (fun _ φ => hom_ext (Under.mkIdInitial.hom_ext _ _) fun j => AddMonoidHom.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero]; rfl)

/-- `k[x]` with `x` of degree `-(i+1)`; here `x² = 0`. -/
def free (i : ℕ) : Obj k :=
  ⟨Under.mk (𝟙 (CommRingCat.of k)), fun j => ModuleCat.of (CommRingCat.of k) (PLift (i = j) → k)⟩

/-- The map `k[x] → A` with a given value at `x`. -/
noncomputable def ofClass (A : Obj k) (i : ℕ) (m : A.M i) : free i ⟶ A where
  f := Under.mkIdInitial.to A.R
  g j :=
    { toFun x := if h : i = j then A.R.hom.hom (x ⟨h⟩) • (h ▸ m : A.M j) else 0
      map_zero' := by
        split_ifs with h
        · exact (congrArg (· • _) (map_zero A.R.hom.hom)).trans (zero_smul _ _)
        · rfl
      map_add' x y := by
        split_ifs with h
        · exact (congrArg (· • _) (map_add A.R.hom.hom (x ⟨h⟩) (y ⟨h⟩))).trans (add_smul _ _ _)
        · exact (add_zero _).symm }
  g_smul j r x := by
    have hr : (Under.mkIdInitial.to A.R).right.hom r = A.R.hom.hom r :=
      ConcreteCategory.congr_hom
        ((Category.id_comp _).symm.trans (Under.w (Under.mkIdInitial.to A.R))) r
    change (if h : i = j then A.R.hom.hom (@HMul.hMul k k k _ r (x ⟨h⟩)) • _ else 0) =
      _ • (if h : i = j then _ else 0)
    split_ifs with h
    · exact (congrArg (· • _) (map_mul A.R.hom.hom (r : k) (x ⟨h⟩))).trans
        ((mul_smul _ _ _).trans (congrArg (· • _) hr.symm))
    · exact (smul_zero _).symm

/-- A class of degree `-(i+1)` is a map from `k[x]`. -/
noncomputable def freeEquiv (A : Obj k) (i : ℕ) : (free i ⟶ A) ≃ A.M i where
  toFun φ := Hom.g φ i fun _ => (1 : k)
  invFun := ofClass A i
  left_inv φ := hom_ext (Under.mkIdInitial.hom_ext _ _) fun j => AddMonoidHom.ext fun x => by
    change (if h : i = j then
      A.R.hom.hom (x ⟨h⟩) • (h ▸ Hom.g φ i fun _ => (1 : k) : A.M j) else 0) = Hom.g φ j x
    split_ifs with h
    · subst h
      have hx : x = (x ⟨rfl⟩ : k) • (fun _ => (1 : k) : PLift (i = i) → k) :=
        funext fun _ => (mul_one _).symm
      have hr : Under.Hom.right (Hom.f φ) = A.R.hom :=
        (Category.id_comp _).symm.trans (Under.w (Hom.f φ))
      have := Hom.g_smul φ i (x ⟨rfl⟩ : k) (fun _ => (1 : k))
      exact (congrArg (fun a : CommRingCat.of k ⟶ A.R.right => a.hom (x ⟨rfl⟩) • _) hr.symm).trans
        (this.symm.trans (congrArg (Hom.g φ i) hx.symm))
    · rw [show x = 0 from funext fun y => absurd y.down h, map_zero]
  right_inv m := by
    change (if h : i = i then A.R.hom.hom (1 : k) • (h ▸ m : A.M i) else 0) = m
    rw [dif_pos rfl]
    exact (congrArg (· • m) (map_one A.R.hom.hom)).trans (one_smul _ _)

theorem bijective_smul_freeEquiv_id (i : ℕ) : Function.Bijective
    fun r : (free (k := k) i).R.right => r • freeEquiv (free (k := k) i) i (𝟙 _) :=
  ⟨fun r s h => (mul_one (r : k)).symm.trans ((congrFun h ⟨rfl⟩).trans (mul_one (s : k))),
    fun x => ⟨(x ⟨rfl⟩ : k), funext fun _ => mul_one (x ⟨rfl⟩ : k)⟩⟩

/-- A commutative `k`-algebra in degree zero. -/
def ofAlgebra (A : Under (CommRingCat.of k)) : Obj k :=
  ⟨A, fun _ => ModuleCat.of A.right PUnit.{u + 1}⟩

end SqZero

open SqZero in
/-- The model of graded square-zero connective `k`-algebras (`SqZero.Obj`) with strict
maps: `H^0(A) = R`, `H^{-(j+1)}(A) = M j`, `τ^{≥-n}` kills `M j` for `j ≥ n`. Its derived objects
(e.g. `k[ε]`, `|ε| = -1`) are not `0`-coconnective. -/
noncomputable def sqZero (k : Type u) [Field k] : ConnectiveCommAlgebraModel k where
  Alg := Obj k
  Coconn n := (coconn n).FullSubcategory
  ι n := (coconn n).ι
  fullyFaithful n := (coconn n).fullyFaithfulι
  τ := trunc
  adj := SqZero.adj
  truncMap n A := ⟨𝟙 A.R, fun j => ⟨⟨fun x h => x ⟨Nat.lt_succ_of_lt h.down⟩, rfl⟩,
    fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  unit_truncMap _ _ := rfl
  H0 := SqZero.H0
  isEquivalence_H0_coconn_zero := SqZero.isEquivalence_H0_coconn_zero
  cohomology A i := match i with
    | 0 => ModuleCat.of A.R.right A.R.right
    | j + 1 => A.M j
  cohomologyMap f i := match i with
    | 0 => (SqZero.Hom.f f).right.hom.toAddMonoidHom
    | j + 1 => SqZero.Hom.g f j
  cohomologyMap_smul f i r x := match i, x with
    | 0, x => map_mul (SqZero.Hom.f f).right.hom r x
    | j + 1, x => SqZero.Hom.g_smul f j r x
  cohomologyMap_id _ i := by
    cases i with
    | zero => rfl
    | succ _ => rfl
  cohomologyMap_comp _ _ i := by
    cases i with
    | zero => rfl
    | succ _ => rfl
  cohomologyZeroIso _ := Iso.refl _
  cohomologyZeroIso_naturality _ _ := rfl
  essImage_iff n A := by
    constructor
    · rintro ⟨B, ⟨e⟩⟩ i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have : Subsingleton (((coconn n).ι.obj B).M j) := B.2 j (by omega)
      have hinj : Function.Injective (e.inv.g j) := Function.LeftInverse.injective
        (g := e.hom.g j) fun m =>
          DFunLike.congr_fun (congrArg (fun φ => Hom.g φ j) e.inv_hom_id) m
      exact hinj.subsingleton
    · exact fun h => ⟨⟨A, fun j hj => h (j + 1) (by omega)⟩, ⟨Iso.refl _⟩⟩
  isIso_H0_unit _ A := (inferInstance : IsIso (𝟙 A.R))
  bijective_cohomologyMap_unit n A i hi := match i, hi with
    | 0, _ => Function.bijective_id
    | _ + 1, hi => ⟨fun _ _ h => congrFun h ⟨by omega⟩, fun y => ⟨y ⟨by omega⟩, rfl⟩⟩
  one := ⟨Under.mk (𝟙 (CommRingCat.of k)), fun _ => ModuleCat.of _ PUnit.{u + 1}⟩
  isInitial_one := isInitialOne
  isIso_H0_one := (inferInstance : IsIso (𝟙 (CommRingCat.of k)))
  one_cohomology i hi := by
    cases i with
    | zero => exact absurd hi (by omega)
    | succ j => exact (inferInstance : Subsingleton PUnit)
  free := SqZero.free
  freeEquiv := SqZero.freeEquiv
  freeEquiv_comp _ _ _ := rfl
  bijective_smul_freeEquiv_id := SqZero.bijective_smul_freeEquiv_id

/-- The model of graded square-zero connective `ℚ`-algebras, `sqZero ℚ`: a non-degenerate
`ConnectiveCommAlgebraModel`, with derived objects such as `ℚ[ε]`, `|ε| = -1`
(`ratDualNumbersDegOne`), which are not `0`-coconnective. -/
noncomputable def _root_.AlgebraicGeometry.sqZeroModelRat : ConnectiveCommAlgebraModel ℚ := sqZero ℚ

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- `Sch^aff` is derived: `Spec(A)` with `H^{-1}(A) ≠ 0` is not `0`-coconnective. -/
theorem not_isCoconnective_zero_spec (A : M.Alg) (h : ¬ Subsingleton (M.cohomology A 1)) :
    ¬ M.IsCoconnective 0 (M.spec A) :=
  fun hA => h ((M.essImage_iff 0 A).1 hA 1 Nat.zero_lt_one)

/-- No model consists of ordinary algebras: the free algebra on a generator of degree `-(n + 1)` is
not `n`-coconnective. -/
theorem not_isCoconnective_spec_free (n : ℕ) : ¬ M.IsCoconnective n (M.spec (M.free n)) := by
  intro h
  have : Subsingleton (M.cohomology (M.free n) (n + 1)) :=
    (M.essImage_iff n _).1 h (n + 1) (Nat.lt_succ_self n)
  have := (M.bijective_smul_freeEquiv_id n).1.subsingleton
  have := M.isIso_H0_one
  have := (inv (M.H0.obj M.one).hom).hom.domain_nontrivial
  have := (M.H0.map ((M.freeEquiv M.one n).symm 0)).right.hom.domain_nontrivial
  exact not_subsingleton (M.H0.obj (M.free n)).right inferInstance

/-- `Spec(k)` is the final object `pt` of `Sch^aff`. -/
theorem isTerminal_spec_one : Nonempty (IsTerminal (M.spec M.one)) :=
  ⟨M.isInitial_one.op⟩

/-- `ℚ[ε] = ℚ ⊕ ℚ[1]`, `|ε| = -1`, `ε² = 0`: the derived self-intersection of `0 ∈ 𝔸¹_ℚ`. -/
def ratDualNumbersDegOne : sqZeroModelRat.Alg :=
  ⟨Under.mk (𝟙 (CommRingCat.of ℚ)), fun j => match j with
    | 0 => ModuleCat.of (CommRingCat.of ℚ) ℚ
    | _ + 1 => ModuleCat.of (CommRingCat.of ℚ) PUnit.{1}⟩

/-- `sqZeroModelRat` is genuinely derived: `Spec ℚ[ε]` is not `0`-coconnective. -/
theorem not_isCoconnective_zero_ratDualNumbersDegOne :
    ¬ sqZeroModelRat.IsCoconnective 0 (sqZeroModelRat.spec ratDualNumbersDegOne) :=
  sqZeroModelRat.not_isCoconnective_zero_spec _ fun h =>
    zero_ne_one (@Subsingleton.elim ℚ h 0 1)

/-- `Spec ℚ[ε]` is `1`-coconnective. -/
theorem isCoconnective_one_ratDualNumbersDegOne :
    sqZeroModelRat.IsCoconnective 1 (sqZeroModelRat.spec ratDualNumbersDegOne) :=
  (sqZeroModelRat.essImage_iff 1 _).2 fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    exact (inferInstance : Subsingleton PUnit)

/-- `Spec(k)` is `n`-coconnective for every `n ≥ 0`. -/
theorem isCoconnective_spec_one (n : ℕ) : M.IsCoconnective n (M.spec M.one) :=
  (M.essImage_iff n M.one).2 fun i hi => M.one_cohomology i (by omega)

/-- An `n`-coconnective `Spec(A)` has `H^{-(n+1)}(A) = 0`. -/
theorem subsingleton_cohomology_of_isCoconnective {n : ℕ} {S : M.AffineScheme}
    (h : M.IsCoconnective n S) : Subsingleton (M.cohomology (M.coordRing S) (n + 1)) :=
  (M.essImage_iff n _).1 h (n + 1) (Nat.lt_succ_self n)

/-- `≤nSch^aff ⊆ ≤(n+1)Sch^aff`. -/
theorem isCoconnective_succ {n : ℕ} {S : M.AffineScheme} (h : M.IsCoconnective n S) :
    M.IsCoconnective (n + 1) S :=
  (M.essImage_iff (n + 1) _).2 fun i hi => (M.essImage_iff n _).1 h i (by omega)

/-- An `n`-coconnective affine scheme is eventually coconnective. -/
theorem isEventuallyCoconnective_of_isCoconnective {n : ℕ} {S : M.AffineScheme}
    (h : M.IsCoconnective n S) : M.IsEventuallyCoconnective S :=
  ⟨n, h⟩

/-- `Spec(A)` with `H^{-i}(A) ≠ 0` for every `i > 0` is not eventually coconnective. -/
theorem not_isEventuallyCoconnective {S : M.AffineScheme}
    (h : ∀ n, ¬ Subsingleton (M.cohomology (M.coordRing S) (n + 1))) :
    ¬ M.IsEventuallyCoconnective S :=
  fun ⟨n, hn⟩ => h n (M.subsingleton_cohomology_of_isCoconnective hn)

/-- Characterisation: `S = Spec(A)` is eventually coconnective iff `H^{-i}(A) = 0` for
`i ≫ 0`. -/
theorem isEventuallyCoconnective_iff (S : M.AffineScheme) : M.IsEventuallyCoconnective S ↔
    ∃ n, ∀ i, n < i → Subsingleton (M.cohomology (M.coordRing S) i) :=
  exists_congr fun n => M.essImage_iff n _

/-- `Spec ℚ[ε]`, `|ε| = -1`, is eventually coconnective (but not `0`-coconnective). -/
theorem isEventuallyCoconnective_ratDualNumbersDegOne :
    sqZeroModelRat.IsEventuallyCoconnective (sqZeroModelRat.spec ratDualNumbersDegOne) :=
  ⟨1, isCoconnective_one_ratDualNumbersDegOne⟩

/-- Finite type is a notion on `<∞Sch^aff`: a finite-type affine scheme is eventually
coconnective. -/
theorem isEventuallyCoconnective_of_isFiniteType {S : M.AffineScheme} (h : M.IsFiniteType S) :
    M.IsEventuallyCoconnective S :=
  h.1

/-- `Spec(k)` is of finite type. -/
theorem isFiniteType_spec_one : M.IsFiniteType (M.spec M.one) := by
  refine ⟨⟨0, M.isCoconnective_spec_one 0⟩, ?_, fun i => ?_⟩
  · have := M.isIso_H0_one
    exact RingHom.FiniteType.of_surjective _
      (asIso (M.H0.obj M.one).hom).commRingCatIsoToRingEquiv.surjective
  · cases i with
    | zero =>
      have : Module.Finite (M.H0.obj M.one).right
          (ModuleCat.of (M.H0.obj M.one).right (M.H0.obj M.one).right) :=
        Module.Finite.self _
      exact Module.Finite.equiv (M.cohomologyZeroIso M.one).toLinearEquiv.symm
    | succ j =>
      have := M.one_cohomology (j + 1) (Nat.succ_pos j)
      exact Module.Finite.of_finite

/-- On an ordinary affine scheme `Spec A`, finite type is finite type of `A` over `k`. -/
theorem isFiniteType_iff_of_isCoconnective_zero {S : M.AffineScheme} (hS : M.IsCoconnective 0 S) :
    M.IsFiniteType S ↔ (M.H0.obj (M.coordRing S)).hom.hom.FiniteType := by
  refine ⟨fun h => h.2.1, fun h => ⟨⟨0, hS⟩, h, fun i => ?_⟩⟩
  cases i with
  | zero =>
    have : Module.Finite (M.H0.obj (M.coordRing S)).right
        (ModuleCat.of (M.H0.obj (M.coordRing S)).right (M.H0.obj (M.coordRing S)).right) :=
      Module.Finite.self _
    exact Module.Finite.equiv (M.cohomologyZeroIso (M.coordRing S)).toLinearEquiv.symm
  | succ j =>
    have := (M.essImage_iff 0 _).1 hS (j + 1) (Nat.succ_pos j)
    exact Module.Finite.of_finite

/-- Finite type transfers along an isomorphism `S ≅ T` in `Sch^aff`. -/
theorem isFiniteType_of_iso {S T : M.AffineScheme} (e : S ≅ T) (h : M.IsFiniteType S) :
    M.IsFiniteType T := by
  let ε : M.coordRing S ≅ M.coordRing T := e.symm.unop
  let φ := M.H0.map ε.hom
  have : IsIso φ.right := (inferInstance : IsIso ((Under.forget _).map φ))
  have hφ : Function.Surjective φ.right.hom :=
    (asIso φ.right).commRingCatIsoToRingEquiv.surjective
  refine ⟨h.1.imp fun n hn => Functor.essImage.ofIso ε hn, ?_, fun i => ?_⟩
  · have hw : (M.H0.obj (M.coordRing S)).hom ≫ φ.right = (M.H0.obj (M.coordRing T)).hom :=
      Under.w φ
    rw [← hw, CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp_surjective h.2.1 hφ
  · have : RingHomSurjective φ.right.hom := ⟨hφ⟩
    have := h.2.2 i
    let f : M.cohomology (M.coordRing S) i →ₛₗ[φ.right.hom] M.cohomology (M.coordRing T) i :=
      { toFun := M.cohomologyMap ε.hom i
        map_add' := map_add _
        map_smul' := M.cohomologyMap_smul ε.hom i }
    refine Module.Finite.of_surjective f fun y => ⟨M.cohomologyMap ε.inv i y, ?_⟩
    change M.cohomologyMap ε.hom i (M.cohomologyMap ε.inv i y) = y
    rw [← AddMonoidHom.comp_apply, ← M.cohomologyMap_comp, ε.inv_hom_id, M.cohomologyMap_id]
    rfl

/-- Finite type is invariant under isomorphism in `Sch^aff` (`Sch^aff_ft` is replete). -/
theorem isFiniteType_iff_of_iso {S T : M.AffineScheme} (e : S ≅ T) :
    M.IsFiniteType S ↔ M.IsFiniteType T :=
  ⟨M.isFiniteType_of_iso e, M.isFiniteType_of_iso e.symm⟩

/-- `Spec(ℚ ⊕ ℚ^(ℕ)[1])` is `1`-coconnective with `H^0` of finite type over `ℚ`, but it is not
of finite type: `H^{-1} = ℚ^(ℕ)` is not a finitely generated `ℚ`-module. -/
theorem exists_isCoconnective_one_not_isFiniteType : ∃ S : sqZeroModelRat.AffineScheme,
    sqZeroModelRat.IsCoconnective 1 S ∧
    (sqZeroModelRat.H0.obj (sqZeroModelRat.coordRing S)).hom.hom.FiniteType ∧
    ¬ sqZeroModelRat.IsFiniteType S := by
  let A : sqZeroModelRat.Alg :=
    ⟨Under.mk (𝟙 (CommRingCat.of ℚ)), fun j => match j with
      | 0 => ModuleCat.of (CommRingCat.of ℚ) (ℕ →₀ ℚ)
      | _ + 1 => ModuleCat.of (CommRingCat.of ℚ) PUnit.{1}⟩
  refine ⟨sqZeroModelRat.spec A, (sqZeroModelRat.essImage_iff 1 _).2 fun i hi => ?_,
    RingHom.FiniteType.id _, fun h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    exact (inferInstance : Subsingleton PUnit)
  · have h1 : Module.Finite ℚ (ℕ →₀ ℚ) := h.2.2 1
    have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
    exact not_finite ℕ

/-- Almost finite type is invariant under isomorphism in `Sch^aff` (`Sch^aff_aft` is
replete). -/
theorem isAlmostFiniteType_iff_of_iso {S T : M.AffineScheme} (e : S ≅ T) :
    M.IsAlmostFiniteType S ↔ M.IsAlmostFiniteType T := by
  have key : ∀ {S T : M.AffineScheme}, (S ≅ T) →
      M.IsAlmostFiniteType S → M.IsAlmostFiniteType T := fun e h n =>
    M.isFiniteType_of_iso ((M.ι n).mapIso ((M.τ n).mapIso e.symm.unop)).symm.op (h n)
  exact ⟨key e, key e.symm⟩

/-- If `S = Spec(A)` is almost of finite type, `H^0(A)` is of finite type over `k`. -/
theorem finiteType_H0_of_isAlmostFiniteType {S : M.AffineScheme}
    (h : M.IsAlmostFiniteType S) : (M.H0.obj (M.coordRing S)).hom.hom.FiniteType := by
  have h0 := (h 0).2.1
  let φ := M.H0.map ((M.adj 0).unit.app (M.coordRing S))
  have := M.isIso_H0_unit 0 (M.coordRing S)
  have : IsIso φ.right := (inferInstance : IsIso ((Under.forget _).map φ))
  have e : (M.H0.obj (M.coordRing S)).hom =
      ((M.H0.obj (M.coordRing S)).hom ≫ φ.right) ≫ inv φ.right := by simp
  have hw : (M.H0.obj (M.coordRing S)).hom ≫ φ.right =
      (M.H0.obj ((M.ι 0).obj ((M.τ 0).obj (M.coordRing S)))).hom := Under.w φ
  rw [e, hw, CommRingCat.hom_comp]
  exact RingHom.FiniteType.comp_surjective h0
    (asIso (inv φ.right)).commRingCatIsoToRingEquiv.surjective

/-- A finite-type affine scheme is almost of finite type. -/
theorem isAlmostFiniteType_of_isFiniteType {S : M.AffineScheme} (h : M.IsFiniteType S) :
    M.IsAlmostFiniteType S := by
  intro n
  let φ := M.H0.map ((M.adj n).unit.app (M.coordRing S))
  have := M.isIso_H0_unit n (M.coordRing S)
  have : IsIso φ.right := (inferInstance : IsIso ((Under.forget _).map φ))
  have hφ : Function.Surjective φ.right.hom :=
    (asIso φ.right).commRingCatIsoToRingEquiv.surjective
  refine ⟨⟨n, Functor.obj_mem_essImage _ _⟩, ?_, fun i => ?_⟩
  · have hw : (M.H0.obj (M.coordRing S)).hom ≫ φ.right =
        (M.H0.obj ((M.ι n).obj ((M.τ n).obj (M.coordRing S)))).hom := Under.w φ
    change (M.H0.obj ((M.ι n).obj ((M.τ n).obj (M.coordRing S)))).hom.hom.FiniteType
    rw [← hw, CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp_surjective h.2.1 hφ
  · by_cases hi : i ≤ n
    · have : RingHomSurjective φ.right.hom := ⟨hφ⟩
      have : Module.Finite (M.H0.obj ((𝟭 M.Alg).obj (M.coordRing S))).right
          (M.cohomology (M.coordRing S) i) := h.2.2 i
      let f : M.cohomology (M.coordRing S) i →ₛₗ[φ.right.hom]
          M.cohomology ((M.ι n).obj ((M.τ n).obj (M.coordRing S))) i :=
        { toFun := M.cohomologyMap ((M.adj n).unit.app (M.coordRing S)) i
          map_add' := map_add _
          map_smul' := M.cohomologyMap_smul ((M.adj n).unit.app (M.coordRing S)) i }
      exact Module.Finite.of_surjective f (M.bijective_cohomologyMap_unit n _ i hi).2
    · have := (M.essImage_iff n _).1
        (Functor.obj_mem_essImage _ ((M.τ n).obj (M.coordRing S))) i (by omega)
      exact Module.Finite.of_finite

/-- `Spec(k)` is almost of finite type. -/
theorem isAlmostFiniteType_spec_one : M.IsAlmostFiniteType (M.spec M.one) :=
  M.isAlmostFiniteType_of_isFiniteType M.isFiniteType_spec_one

/-- The trivial square-zero extension `ℚ ⊕ ⨁_{i ≥ 1} ℚ[i]`: `H^{-i} = ℚ` for every `i ≥ 0`. -/
def ratSqZeroEveryDegree : sqZeroModelRat.Alg :=
  ⟨Under.mk (𝟙 (CommRingCat.of ℚ)), fun _ => ModuleCat.of (CommRingCat.of ℚ) ℚ⟩

/-- `Spec(ℚ ⊕ ⨁_{i ≥ 1} ℚ[i])` is not eventually coconnective: `H^{-i} = ℚ ≠ 0` for every
`i`. -/
theorem not_isEventuallyCoconnective_ratSqZeroEveryDegree :
    ¬ sqZeroModelRat.IsEventuallyCoconnective (sqZeroModelRat.spec ratSqZeroEveryDegree) :=
  sqZeroModelRat.not_isEventuallyCoconnective (S := sqZeroModelRat.spec ratSqZeroEveryDegree)
    (fun _ hs => zero_ne_one (@Subsingleton.elim ℚ hs 0 1))

/-- `Spec(ℚ ⊕ ⨁_{i ≥ 1} ℚ[i])` is almost of finite type but not of finite type (it is
not eventually coconnective): aft puts no bound on the nonzero `H^{-i}`. -/
theorem isAlmostFiniteType_and_not_isFiniteType_ratSqZeroEveryDegree :
    sqZeroModelRat.IsAlmostFiniteType (sqZeroModelRat.spec ratSqZeroEveryDegree) ∧
      ¬ sqZeroModelRat.IsFiniteType (sqZeroModelRat.spec ratSqZeroEveryDegree) := by
  refine ⟨fun n => ⟨⟨n, Functor.obj_mem_essImage _ _⟩, RingHom.FiniteType.id _, fun i => ?_⟩,
    fun h => ?_⟩
  · cases i with
    | zero => exact (inferInstance : Module.Finite ℚ ℚ)
    | succ j =>
      change Module.Finite ℚ (PLift (j < n) → ℚ)
      infer_instance
  · exact sqZeroModelRat.not_isEventuallyCoconnective
      (S := sqZeroModelRat.spec ratSqZeroEveryDegree)
      (fun _ hs => zero_ne_one (@Subsingleton.elim ℚ hs 0 1))
      (sqZeroModelRat.isEventuallyCoconnective_of_isFiniteType h)

/-- On an ordinary affine scheme `Spec A`, almost finite type is finite type of `A` over `k`. -/
theorem isAlmostFiniteType_iff_of_isCoconnective_zero {S : M.AffineScheme}
    (hS : M.IsCoconnective 0 S) :
    M.IsAlmostFiniteType S ↔ (M.H0.obj (M.coordRing S)).hom.hom.FiniteType :=
  ⟨M.finiteType_H0_of_isAlmostFiniteType, fun h =>
    M.isAlmostFiniteType_of_isFiniteType ((M.isFiniteType_iff_of_isCoconnective_zero hS).2 h)⟩

/-- `τ^{≥-n} k` is initial among `n`-coconnective algebras. -/
theorem eq_of_truncation_one (n : ℕ) {B : M.Coconn n} (f g : (M.τ n).obj M.one ⟶ B) : f = g :=
  ((M.adj n).homEquiv _ _).injective (M.isInitial_one.hom_ext _ _)

/-- The terminal prestack `pt` (constant `PUnit`) is laft; its truncations are left Kan extended
from `≤nSch^aff_ft` because `Spec(τ^{≥-n} k)` is final there. -/
theorem isLocallyAlmostFiniteType_const_punit :
    M.IsLocallyAlmostFiniteType ((Functor.const M.Alg).obj PUnit.{u + 1}) := by
  refine ⟨fun A => ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, Subtype.ext (funext fun _ => rfl)⟩⟩,
    fun n => ?_⟩
  let P : ObjectProperty (M.Coconn n) := fun B => M.IsFiniteType (M.spec ((M.ι n).obj B))
  let I : P.FullSubcategory := ⟨(M.τ n).obj M.one, M.isAlmostFiniteType_spec_one n⟩
  let toI (B : M.Coconn n) : (M.τ n).obj M.one ⟶ B :=
    ((M.adj n).homEquiv _ _).symm (M.isInitial_one.to _)
  let E := Functor.LeftExtension.mk (M.ι n ⋙ (Functor.const M.Alg).obj PUnit.{u + 1})
    (𝟙 (P.ι ⋙ M.ι n ⋙ (Functor.const M.Alg).obj PUnit.{u + 1}))
  refine Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension (E := E)
    fun B => ?_
  let j₀ : CostructuredArrow P.ι B := CostructuredArrow.mk (Y := I) (toI B)
  let toJ (j : CostructuredArrow P.ι B) : j₀ ⟶ j :=
    CostructuredArrow.homMk (ObjectProperty.homMk (toI j.left.obj)) (M.eq_of_truncation_one n _ _)
  exact
    { desc := fun s => TypeCat.ofHom fun _ => s.ι.app j₀ PUnit.unit
      fac := fun s j => by
        ext
        exact (ConcreteCategory.congr_hom (s.w (toJ j)) PUnit.unit).symm
      uniq := fun s m hm => by
        ext
        exact ConcreteCategory.congr_hom (hm j₀) PUnit.unit }

/-- `A ↦` the finitely supported families in `∏_j H^{-(j+1)}(A)`, a prestack on
`sqZeroModelRat`. -/
def finSuppPrestack : sqZeroModelRat.Alg ⥤ Type where
  obj A := {x : ∀ j, SqZero.Obj.M A j // ∃ N, ∀ j, N ≤ j → x j = 0}
  map φ := TypeCat.ofHom fun x =>
    ⟨fun j => SqZero.Hom.g φ j (x.1 j),
      x.2.imp fun _ h j hj => (congrArg (SqZero.Hom.g φ j) (h j hj)).trans (map_zero _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The finitely-supported-families prestack is not convergent at `ℚ ⊕ ⨁_{i ≥ 1} ℚ[i]` (the
all-ones family lies in `lim_n Y(≤nS)` but not in `Y(S)`), hence not laft. -/
theorem not_isLocallyAlmostFiniteType_finSuppPrestack :
    ¬ sqZeroModelRat.IsLocallyAlmostFiniteType finSuppPrestack := by
  intro h
  let y : sqZeroModelRat.TruncationLimit finSuppPrestack ratSqZeroEveryDegree :=
    ⟨fun n => ⟨fun _ _ => (1 : ℚ), n, fun _ hj => funext fun h => absurd h.down (by omega)⟩,
      fun _ => rfl⟩
  obtain ⟨⟨x, N, hN⟩, hx⟩ := (h.1 ratSqZeroEveryDegree).2 y
  have h1 : @Eq ℚ (x N) 1 :=
    congrFun (congrArg (fun z => (z.1 (N + 1)).1 N) hx) ⟨Nat.lt_succ_self N⟩
  have h2 : (0 : ℚ) = 1 := (hN N le_rfl).symm.trans h1
  exact absurd h2 (by norm_num)

/-- A prestack that only depends on `H⁰` is convergent. -/
theorem isConvergent_H0_comp (Z : Under (CommRingCat.of k) ⥤ Type u) :
    M.IsConvergent (M.H0 ⋙ Z) := by
  intro A
  have hu (n : ℕ) : IsIso ((M.H0 ⋙ Z).map ((M.adj n).unit.app A)) := by
    have := M.isIso_H0_unit n A
    exact (inferInstance : IsIso (Z.map (M.H0.map ((M.adj n).unit.app A))))
  have hb (n : ℕ) : Function.Bijective ((M.H0 ⋙ Z).map ((M.adj n).unit.app A)) :=
    (isIso_iff_bijective _).1 (hu n)
  have ht (n : ℕ) : Function.Injective ((M.H0 ⋙ Z).map (M.truncMap n A)) := by
    have h : (M.H0 ⋙ Z).map (M.truncMap n A) =
        inv ((M.H0 ⋙ Z).map ((M.adj (n + 1)).unit.app A)) ≫
          (M.H0 ⋙ Z).map ((M.adj n).unit.app A) := by
      rw [IsIso.eq_inv_comp, ← Functor.map_comp, M.unit_truncMap]
    rw [h]
    exact ((isIso_iff_bijective _).1 inferInstance).1
  refine ⟨fun y y' h => (hb 0).1 (congrFun (congrArg Subtype.val h) 0), fun y => ?_⟩
  obtain ⟨x, hx⟩ := (hb 0).2 (y.1 0)
  refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact ht n (((M.toTruncationLimit (M.H0 ⋙ Z) A x).2 n).trans (ih.trans (y.2 n).symm))

/-- The functor `A ↦ A^ℕ = Hom(ℚ[x_0, x_1, …], A)` on commutative `ℚ`-algebras. -/
def seqPrestack : Under (CommRingCat.of ℚ) ⥤ Type where
  obj A := ℕ → A.right
  map f := TypeCat.ofHom fun x i => f.right.hom (x i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The subfunctor of `seqPrestack` of the sequences in `A` that factor through a
`ℚ`-algebra of finite type over `A`. -/
def seqPrestackFT : Under (CommRingCat.of ℚ) ⥤ Type where
  obj A := {x : ℕ → A.right // ∃ (B : Under (CommRingCat.of ℚ)) (f : B ⟶ A) (y : ℕ → B.right),
    B.hom.hom.FiniteType ∧ ∀ i, f.right.hom (y i) = x i}
  map g := TypeCat.ofHom fun x => ⟨fun i => g.right.hom (x.1 i), by
    obtain ⟨B, f, y, hB, hy⟩ := x.2
    exact ⟨B, f ≫ g, y, hB, fun i => by simp [hy]⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ℚ[x_0, x_1, …]`, the polynomial algebra in countably many variables. -/
noncomputable def ratPolyInfinite : Under (CommRingCat.of ℚ) :=
  Under.mk (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial ℕ ℚ)))

/-- The sequence of variables of `ℚ[x_0, x_1, …]` factors through no `ℚ`-algebra of
finite type (the image of one lies in `ℚ[x_i | i ∈ T]` for a finite `T`). -/
theorem not_exists_finiteType_factor_X :
    ¬ ∃ (B : Under (CommRingCat.of ℚ)) (f : B ⟶ ratPolyInfinite) (y : ℕ → B.right),
      B.hom.hom.FiniteType ∧ ∀ i, f.right.hom (y i) = MvPolynomial.X i := by
  rintro ⟨B, f, y, hB, hy⟩
  let _ : Algebra ℚ B.right := B.hom.hom.toAlgebra
  obtain ⟨t, ht⟩ := hB.out
  let φ : B.right →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    RingHom.toRatAlgHom (R := B.right) (S := MvPolynomial ℕ ℚ) f.right.hom
  let T : Set ℕ := ⋃ b ∈ t, ↑(φ b).vars
  have hT : T.Finite := t.finite_toSet.biUnion fun b _ => (φ b).vars.finite_toSet
  have hle : Algebra.adjoin ℚ (t : Set B.right) ≤ (MvPolynomial.supported ℚ T).comap φ :=
    Algebra.adjoin_le fun b hb => (MvPolynomial.mem_supported).2
      (Set.subset_biUnion_of_mem (u := fun b => (↑(φ b).vars : Set ℕ)) hb)
  obtain ⟨m, hm⟩ := hT.infinite_compl.nonempty
  have hmem : φ (y m) ∈ MvPolynomial.supported ℚ T := hle (ht ▸ Algebra.mem_top)
  rw [show φ (y m) = MvPolynomial.X m from hy m, MvPolynomial.X_mem_supported] at hmem
  exact hm hmem

/-- Not every convergent prestack is locally almost of finite type: `A ↦ H⁰(A)^ℕ` is convergent,
but on `n`-coconnective algebras it is not the left Kan extension from those of finite type.
Otherwise the universal property, applied to the sequences through a finite-type algebra (all of
them if `A` is of finite type), would retract `H⁰(A)^ℕ` onto these; but the variables of
`ℚ[x_0, x_1, …]` lie in no such algebra. -/
theorem isConvergent_and_not_isLocallyFiniteTypeTruncation_seqPrestack
    (M : ConnectiveCommAlgebraModel ℚ) : M.IsConvergent (M.H0 ⋙ seqPrestack) ∧
      ∀ n, ¬ M.IsLocallyFiniteTypeTruncation n (M.H0 ⋙ seqPrestack) := by
  refine ⟨M.isConvergent_H0_comp seqPrestack, fun n h => ?_⟩
  let P : ObjectProperty (M.Coconn n) := fun B => M.IsFiniteType (M.spec ((M.ι n).obj B))
  let F := M.ι n ⋙ M.H0 ⋙ seqPrestack
  let F' := M.ι n ⋙ M.H0 ⋙ seqPrestackFT
  have : F.IsLeftKanExtension (𝟙 (P.ι ⋙ F)) := h
  let β : P.ι ⋙ F ⟶ P.ι ⋙ F' :=
    { app := fun B => TypeCat.ofHom fun y => ⟨y, _, 𝟙 _, y, B.property.2.1, fun _ => rfl⟩ }
  let incl : F' ⟶ F := { app := fun _ => TypeCat.ofHom Subtype.val }
  let γ := F.descOfIsLeftKanExtension (𝟙 (P.ι ⋙ F)) F' β
  have hγ : γ ≫ incl = 𝟙 _ := F.hom_ext_of_isLeftKanExtension (𝟙 (P.ι ⋙ F)) _ _ (by
    rw [Functor.whiskerLeft_comp, ← Category.assoc, Functor.descOfIsLeftKanExtension_fac]
    rfl)
  have := M.isEquivalence_H0_coconn_zero
  let A₀ := (M.ι 0 ⋙ M.H0).objPreimage ratPolyInfinite
  obtain ⟨B₀, ⟨e⟩⟩ := (M.essImage_iff n ((M.ι 0).obj A₀)).2 fun i hi =>
    (M.essImage_iff 0 _).1 (Functor.obj_mem_essImage (M.ι 0) A₀) i (by omega)
  let ψ : M.H0.obj ((M.ι n).obj B₀) ≅ ratPolyInfinite :=
    M.H0.mapIso e ≪≫ (M.ι 0 ⋙ M.H0).objObjPreimageIso ratPolyInfinite
  let x : ℕ → (M.H0.obj ((M.ι n).obj B₀)).right := fun i => ψ.inv.right.hom (MvPolynomial.X i)
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hγ B₀) x
  obtain ⟨B, f, y, hB, hy⟩ := (γ.app B₀ x).2
  refine not_exists_finiteType_factor_X ⟨B, f ≫ ψ.hom, y, hB, fun i => ?_⟩
  have h1 : f.right.hom (y i) = ψ.inv.right.hom (MvPolynomial.X i) :=
    (hy i).trans (congrFun hx i)
  have h2 : ψ.inv ≫ ψ.hom = 𝟙 _ := ψ.inv_hom_id
  exact (congrArg ψ.hom.right.hom h1).trans
    (congrArg (fun g : ratPolyInfinite ⟶ ratPolyInfinite => g.right.hom (MvPolynomial.X i)) h2)

/-- The point `Spec ℚ` has two distinct maps into the affine line `Spec ℚ[X]`, evaluation at `0`
and at `1`: a map `Spec ℚ ⟶ Spec A` is a map of algebras `A → ℚ`, so `Spec ℚ` is not initial.
Catalogue: rt-def-affine-scheme-2. -/
theorem exists_ne_spec_one_to_spec_polynomial :
    ∃ f g : sqZeroModelRat.spec sqZeroModelRat.one ⟶ sqZeroModelRat.spec
        (SqZero.ofAlgebra (Under.mk (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))), f ≠ g := by
  let P : Under (CommRingCat.of ℚ) := Under.mk (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
  let O : Under (CommRingCat.of ℚ) := Under.mk (𝟙 (CommRingCat.of ℚ))
  let e (a : ℚ) : P ⟶ O := Under.homMk (CommRingCat.ofHom (Polynomial.evalRingHom a)) (by
    ext x
    simp [P, O])
  let ev (a : ℚ) : SqZero.ofAlgebra P ⟶ SqZero.ofAlgebra O := ⟨e a, fun _ => 0, fun _ _ _ => rfl⟩
  refine ⟨(ev 0).op, (ev 1).op, fun h => ?_⟩
  have h' := congrArg (fun f : SqZero.ofAlgebra P ⟶ SqZero.ofAlgebra O =>
    (SqZero.Hom.f f).right.hom Polynomial.X) (Quiver.Hom.op_inj h)
  have h'' : Polynomial.eval (0 : ℚ) Polynomial.X = Polynomial.eval 1 Polynomial.X := h'
  rw [Polynomial.eval_X, Polynomial.eval_X] at h''
  exact zero_ne_one h''

/-- `Sch^aff` is not the category of classical affine schemes: in the model of graded square-zero
`ℚ`-algebras the truncation `Spec(τ^{≥0} A) → Spec A` of `A = ℚ[ε]`, `|ε| = -1`, is not an
isomorphism in `Sch^aff`.
Catalogue: rt-def-affine-scheme-2. -/
theorem exists_not_isIso_truncation_zero :
    ∃ (M : ConnectiveCommAlgebraModel ℚ) (A : M.Alg), ¬ IsIso ((M.adj 0).unit.app A).op := by
  refine ⟨sqZeroModelRat, ratDualNumbersDegOne, fun h => ?_⟩
  have : IsIso ((sqZeroModelRat.adj 0).unit.app ratDualNumbersDegOne) := isIso_of_op _
  have hA : (sqZeroModelRat.ι 0).essImage ratDualNumbersDegOne :=
    Functor.essImage.ofIso (asIso ((sqZeroModelRat.adj 0).unit.app ratDualNumbersDegOne)).symm
      (Functor.obj_mem_essImage (sqZeroModelRat.ι 0)
        ((sqZeroModelRat.τ 0).obj ratDualNumbersDegOne))
  exact not_isCoconnective_zero_ratDualNumbersDegOne hA

end AlgebraicGeometry.ConnectiveCommAlgebraModel
