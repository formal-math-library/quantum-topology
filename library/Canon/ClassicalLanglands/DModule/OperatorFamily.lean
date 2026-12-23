import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Differential operators along a continuous map

For a continuous map `f : X ⟶ Y`, `A(V)`-modules `M(V)` on the opens of `Y` and modules `N(U)` on
the opens of `X` over the `A(V)` with `U ⊆ f⁻¹V`, the differential operators `f⁻¹M → N` on an open
`U` are the families of `k`-linear maps `M(V) → N(U')`, `U' ⊆ U ∩ f⁻¹V`, compatible with
restriction and of bounded order near every point of `U`.
-/

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace ClassicalLanglands

open DerivedGeometry

section Order

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
  {M : Type*} [AddCommGroup M] [Module k M] {N : Type*} [AddCommGroup N] [Module k N]

/-- A `k`-linear map between modules over `A`, the structures being given as maps into the
endomorphisms, is a differential operator of order at most `n`. -/
def IsOrderLE (qM : A →ₐ[k] Module.End k M) (qN : A →ₐ[k] Module.End k N) (n : ℕ)
    (φ : M →ₗ[k] N) : Prop :=
  letI := Module.compHom M qM.toRingHom
  letI := Module.compHom N qN.toRingHom
  haveI : IsScalarTower k A M := ⟨fun c a m => LinearMap.congr_fun (map_smul qM c a) m⟩
  haveI : IsScalarTower k A N := ⟨fun c a m => LinearMap.congr_fun (map_smul qN c a) m⟩
  IsDifferentialOperatorLE A n φ

variable {qM : A →ₐ[k] Module.End k M} {qN : A →ₐ[k] Module.End k N}

lemma isOrderLE_zero_iff {φ : M →ₗ[k] N} :
    IsOrderLE qM qN 0 φ ↔ ∀ a m, φ (qM a m) = qN a (φ m) :=
  Iff.rfl

lemma isOrderLE_succ_iff {n : ℕ} {φ : M →ₗ[k] N} :
    IsOrderLE qM qN (n + 1) φ ↔ ∀ a, IsOrderLE qM qN n (φ ∘ₗ qM a - qN a ∘ₗ φ) :=
  Iff.rfl

namespace IsOrderLE

lemma zero (n : ℕ) : IsOrderLE qM qN n (0 : M →ₗ[k] N) := by
  induction n with
  | zero => exact fun a m => (map_zero (qN a)).symm
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun a => ?_
    rw [show (0 : M →ₗ[k] N) ∘ₗ qM a - qN a ∘ₗ 0 = 0 by simp]
    exact ih

lemma add {n : ℕ} {φ ψ : M →ₗ[k] N} (hφ : IsOrderLE qM qN n φ) (hψ : IsOrderLE qM qN n ψ) :
    IsOrderLE qM qN n (φ + ψ) := by
  induction n generalizing φ ψ with
  | zero => exact fun a m => (congrArg₂ (· + ·) (hφ a m) (hψ a m)).trans (map_add _ _ _).symm
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun a => ?_
    have e : (φ + ψ) ∘ₗ qM a - qN a ∘ₗ (φ + ψ) =
        (φ ∘ₗ qM a - qN a ∘ₗ φ) + (ψ ∘ₗ qM a - qN a ∘ₗ ψ) := by
      rw [LinearMap.add_comp, LinearMap.comp_add]; abel
    exact e ▸ ih (hφ a) (hψ a)

lemma neg {n : ℕ} {φ : M →ₗ[k] N} (hφ : IsOrderLE qM qN n φ) : IsOrderLE qM qN n (-φ) := by
  induction n generalizing φ with
  | zero => exact fun a m => (congrArg Neg.neg (hφ a m)).trans (map_neg _ _).symm
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun a => ?_
    have e : (-φ) ∘ₗ qM a - qN a ∘ₗ (-φ) = -(φ ∘ₗ qM a - qN a ∘ₗ φ) := by
      rw [LinearMap.neg_comp, LinearMap.comp_neg]; abel
    exact e ▸ ih (hφ a)

lemma succ {n : ℕ} {φ : M →ₗ[k] N} (hφ : IsOrderLE qM qN n φ) : IsOrderLE qM qN (n + 1) φ := by
  induction n generalizing φ with
  | zero =>
    refine isOrderLE_succ_iff.2 fun a => ?_
    have e : φ ∘ₗ qM a - qN a ∘ₗ φ = 0 := LinearMap.ext fun m => sub_eq_zero.2 (hφ a m)
    exact e ▸ zero 0
  | succ n ih => exact fun a => ih (hφ a)

lemma mono {m n : ℕ} (h : m ≤ n) {φ : M →ₗ[k] N} (hφ : IsOrderLE qM qN m φ) :
    IsOrderLE qM qN n φ :=
  Nat.le_induction hφ (fun _ _ ih => ih.succ) n h

lemma comp {L : Type*} [AddCommGroup L] [Module k L] {qL : A →ₐ[k] Module.End k L} {m n : ℕ}
    {φ : N →ₗ[k] L} {ψ : M →ₗ[k] N} (hφ : IsOrderLE qN qL m φ) (hψ : IsOrderLE qM qN n ψ) :
    IsOrderLE qM qL (m + n) (φ ∘ₗ ψ) :=
  letI := Module.compHom M qM.toRingHom
  letI := Module.compHom N qN.toRingHom
  letI := Module.compHom L qL.toRingHom
  haveI : IsScalarTower k A M := ⟨fun c a x => LinearMap.congr_fun (map_smul qM c a) x⟩
  haveI : IsScalarTower k A N := ⟨fun c a x => LinearMap.congr_fun (map_smul qN c a) x⟩
  haveI : IsScalarTower k A L := ⟨fun c a x => LinearMap.congr_fun (map_smul qL c a) x⟩
  IsDifferentialOperatorLE.comp hφ hψ

/-- An operator for one algebra is one for another mapping to it. -/
lemma change {B : Type*} [CommRing B] [Algebra k B] {rM : B →ₐ[k] Module.End k M}
    {rN : B →ₐ[k] Module.End k N} (ρ : A → B) (hM : ∀ a, qM a = rM (ρ a))
    (hN : ∀ a, qN a = rN (ρ a)) {n : ℕ} {φ : M →ₗ[k] N} (hφ : IsOrderLE rM rN n φ) :
    IsOrderLE qM qN n φ := by
  induction n generalizing φ with
  | zero =>
    refine isOrderLE_zero_iff.2 fun a m => ?_
    rw [hM, hN]
    exact hφ (ρ a) m
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun a => ih ?_
    rw [hM, hN]
    exact hφ (ρ a)

/-- Composing with a semilinear map does not raise the order. -/
lemma comp_restriction {B M' : Type*} [CommRing B] [Algebra k B] [AddCommGroup M'] [Module k M']
    {rM : B →ₐ[k] Module.End k M'} {rN : B →ₐ[k] Module.End k N} (res : M →ₗ[k] M') (ρ : A → B)
    (hres : ∀ a m, res (qM a m) = rM (ρ a) (res m)) (hN : ∀ a, qN a = rN (ρ a)) {n : ℕ}
    {φ : M' →ₗ[k] N} (hφ : IsOrderLE rM rN n φ) : IsOrderLE qM qN n (φ ∘ₗ res) := by
  induction n generalizing φ with
  | zero =>
    refine isOrderLE_zero_iff.2 fun a m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hres, hN]
    exact hφ (ρ a) (res m)
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun a => ?_
    have e : (φ ∘ₗ res) ∘ₗ qM a - qN a ∘ₗ φ ∘ₗ res =
        (φ ∘ₗ rM (ρ a) - rN (ρ a) ∘ₗ φ) ∘ₗ res := LinearMap.ext fun m => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hres, hN]
    exact e ▸ ih (hφ (ρ a))

end IsOrderLE

end Order

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {k : Type u} [CommRing k]

/-- Pairs of opens `V ⊆ Y`, `U' ⊆ U ∩ f⁻¹V`. -/
abbrev OperatorIndex (U : Opens X) : Type u :=
  {p : Opens Y × Opens X // p.2 ≤ U ∧ p.2 ≤ (Opens.map f).obj p.1}

variable (k) in
/-- The modules between which differential operators along `f` are taken: a presheaf of commutative
`k`-algebras `A` on `Y`, a presheaf of `A`-modules `M` on `Y`, and a presheaf of modules `N` on `X`
over the presheaf inverse image of `A`, given by the actions of the `A(V)` on the `N(U)` with
`U ⊆ f⁻¹V`.
See more: standard notion (presheaves of modules over a presheaf of rings and over its inverse image) -/
structure OperatorSetting where
  /-- The algebras on `Y`. -/
  A : Opens Y → Type u
  /-- They are commutative rings. -/
  [ringA : ∀ V, CommRing (A V)]
  /-- They are algebras over `k`. -/
  [algebraA : ∀ V, Algebra k (A V)]
  /-- The modules on `Y`. -/
  M : Opens Y → Type u
  /-- They are abelian groups. -/
  [groupM : ∀ V, AddCommGroup (M V)]
  /-- They are `k`-modules. -/
  [moduleM : ∀ V, Module k (M V)]
  /-- The modules on `X`. -/
  N : Opens X → Type u
  /-- They are abelian groups. -/
  [groupN : ∀ U, AddCommGroup (N U)]
  /-- They are `k`-modules. -/
  [moduleN : ∀ U, Module k (N U)]
  /-- The module structures on `Y`. -/
  qM (V : Opens Y) : A V →ₐ[k] Module.End k (M V)
  /-- The module structures on `X`. -/
  qN {V : Opens Y} {U : Opens X} (h : U ≤ (Opens.map f).obj V) : A V →ₐ[k] Module.End k (N U)
  /-- Restriction of the algebras. -/
  resA {V V' : Opens Y} (h : V' ≤ V) : A V →ₐ[k] A V'
  /-- Restriction on `Y`. -/
  resM {V V' : Opens Y} (h : V' ≤ V) : M V →ₗ[k] M V'
  /-- Restriction on `X`. -/
  resN {U U' : Opens X} (h : U' ≤ U) : N U →ₗ[k] N U'
  /-- Restriction on `Y` is semilinear. -/
  resM_smul {V V' : Opens Y} (h : V' ≤ V) (a : A V) (m : M V) :
    resM h (qM V a m) = qM V' (resA h a) (resM h m)
  /-- The structures on `X` are compatible with restriction of the algebras. -/
  qN_res {V V' : Opens Y} {U : Opens X} (h : U ≤ (Opens.map f).obj V') (hV : V' ≤ V) (a : A V) :
    qN (h.trans ((Opens.map f).map (homOfLE hV)).le) a = qN h (resA hV a)
  /-- Restriction on `X` is linear over the algebras. -/
  resN_smul {V : Opens Y} {U U' : Opens X} (h : U ≤ (Opens.map f).obj V) (hU : U' ≤ U) (a : A V)
    (n : N U) : resN hU (qN h a n) = qN (hU.trans h) a (resN hU n)
  /-- Restriction of the algebras to the same open is the identity. -/
  resA_id {V : Opens Y} (a : A V) : resA (le_refl V) a = a
  /-- Restrictions of the algebras compose. -/
  resA_res {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (a : A V) :
    resA h' (resA h a) = resA (h'.trans h) a
  /-- Restriction on `Y` to the same open is the identity. -/
  resM_id {V : Opens Y} (m : M V) : resM (le_refl V) m = m
  /-- Restrictions on `Y` compose. -/
  resM_res {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : M V) :
    resM h' (resM h m) = resM (h'.trans h) m
  /-- Restriction on `X` to the same open is the identity. -/
  resN_id {U : Opens X} (n : N U) : resN (le_refl U) n = n
  /-- Restrictions on `X` compose. -/
  resN_res {U U' U'' : Opens X} (h : U' ≤ U) (h' : U'' ≤ U') (n : N U) :
    resN h' (resN h n) = resN (h'.trans h) n

variable {f} (S : OperatorSetting f k)

namespace OperatorSetting

instance (S : OperatorSetting f k) (V : Opens Y) : CommRing (S.A V) := S.ringA V
instance (S : OperatorSetting f k) (V : Opens Y) : Algebra k (S.A V) := S.algebraA V
instance (S : OperatorSetting f k) (V : Opens Y) : AddCommGroup (S.M V) := S.groupM V
instance (S : OperatorSetting f k) (V : Opens Y) : Module k (S.M V) := S.moduleM V
instance (S : OperatorSetting f k) (U : Opens X) : AddCommGroup (S.N U) := S.groupN U
instance (S : OperatorSetting f k) (U : Opens X) : Module k (S.N U) := S.moduleN U

/-- Families of linear maps `M(V) → N(U')` on the pairs of opens inside `U`. -/
abbrev Family (U : Opens X) : Type u := ∀ p : OperatorIndex f U, S.M p.1.1 →ₗ[k] S.N p.1.2

/-- The index of a pair inside a smaller open. -/
abbrev enlarge {U U' : Opens X} (h : U' ≤ U) (p : OperatorIndex f U') : OperatorIndex f U :=
  ⟨p.1, p.2.1.trans h, p.2.2⟩

/-- A family commutes with restriction in both variables. -/
def IsNatural {U : Opens X} (φ : S.Family U) : Prop :=
  ∀ (p q : OperatorIndex f U) (hV : q.1.1 ≤ p.1.1) (hU : q.1.2 ≤ p.1.2) (m : S.M p.1.1),
    S.resN hU (φ p m) = φ q (S.resM hV m)

/-- Near every point the order of the family is bounded. -/
def IsLocallyBounded {U : Opens X} (φ : S.Family U) : Prop :=
  ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ ∃ n, ∀ p : OperatorIndex f U, p.1.2 ≤ W →
    IsOrderLE (S.qM p.1.1) (S.qN p.2.2) n (φ p)

/-- The differential operators `f⁻¹M → N` on `U`. -/
def operators (U : Opens X) : AddSubgroup (S.Family U) where
  carrier := {φ | S.IsNatural φ ∧ S.IsLocallyBounded φ}
  add_mem' {φ ψ} hφ hψ := by
    refine ⟨fun p q hV hU m => ?_, fun x hx => ?_⟩
    · simp only [Pi.add_apply, LinearMap.add_apply, map_add, hφ.1 p q hV hU, hψ.1 p q hV hU]
    · obtain ⟨W, hW, n, hn⟩ := hφ.2 x hx
      obtain ⟨W', hW', n', hn'⟩ := hψ.2 x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, max n n', fun p hp =>
        ((hn p (hp.trans inf_le_left)).mono (le_max_left n n')).add
          ((hn' p (hp.trans inf_le_right)).mono (le_max_right n n'))⟩
  zero_mem' := ⟨fun p q hV hU m => map_zero _, fun x _ => ⟨⊤, trivial, 0, fun p _ => .zero 0⟩⟩
  neg_mem' {φ} hφ := by
    refine ⟨fun p q hV hU m => ?_, fun x hx => ?_⟩
    · simp only [Pi.neg_apply, LinearMap.neg_apply, map_neg, hφ.1 p q hV hU]
    · obtain ⟨W, hW, n, hn⟩ := hφ.2 x hx
      exact ⟨W, hW, n, fun p hp => (hn p hp).neg⟩

variable {S}

lemma operators_ext {U : Opens X} {φ ψ : S.operators U} (h : ∀ p m, φ.1 p m = ψ.1 p m) : φ = ψ :=
  Subtype.ext (funext fun p => LinearMap.ext (h p))

variable (S)

/-- Restriction of operators. -/
def restrict {U U' : Opens X} (h : U' ≤ U) : S.operators U →+ S.operators U' where
  toFun φ := ⟨fun p => φ.1 (enlarge h p),
    fun p q hV hU m => φ.2.1 (enlarge h p) (enlarge h q) hV hU m, fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := φ.2.2 x (h hx)
      exact ⟨W, hW, n, fun p hp => hn (enlarge h p) hp⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of abelian groups of differential operators `f⁻¹M → N`. -/
def presheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (S.operators U.unop)
  map i := AddCommGrpCat.ofHom (S.restrict i.unop.le)

/-- Composition of operators with a family of operators on `N`. -/
def postcompose {U : Opens X} (Q : ∀ U' : {U' : Opens X // U' ≤ U}, Module.End k (S.N U'.1))
    (hQ : ∀ (U' U'' : {U' : Opens X // U' ≤ U}) (h : U''.1 ≤ U'.1) (x : S.N U'.1),
      S.resN h (Q U' x) = Q U'' (S.resN h x))
    (hQ' : ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ ∃ n, ∀ p : OperatorIndex f U, p.1.2 ≤ W →
      IsOrderLE (S.qN p.2.2) (S.qN p.2.2) n (Q ⟨p.1.2, p.2.1⟩)) :
    S.operators U →+ S.operators U where
  toFun φ := ⟨fun p => Q ⟨p.1.2, p.2.1⟩ ∘ₗ φ.1 p, fun p q hV hU m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← φ.2.1 p q hV hU]
      exact hQ ⟨p.1.2, p.2.1⟩ ⟨q.1.2, q.2.1⟩ hU _, fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := hQ' x hx
      obtain ⟨W', hW', n', hn'⟩ := φ.2.2 x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, n + n', fun p hp =>
        (hn p (hp.trans inf_le_left)).comp (hn' p (hp.trans inf_le_right))⟩⟩
  map_zero' := operators_ext fun p m => (Q ⟨p.1.2, p.2.1⟩).map_zero
  map_add' φ ψ := operators_ext fun p m => (Q ⟨p.1.2, p.2.1⟩).map_add (φ.1 p m) (ψ.1 p m)

/-- The index with the first open shrunk to `V₀`. -/
abbrev shrink {U : Opens X} {V₀ : Opens Y} (h₀ : U ≤ (Opens.map f).obj V₀)
    (p : OperatorIndex f U) : OperatorIndex f U :=
  ⟨⟨p.1.1 ⊓ V₀, p.1.2⟩, p.2.1, le_inf p.2.2 (p.2.1.trans h₀)⟩

/-- Composition of operators with an operator `P` on `M` over an open `V₀ ⊇ f U`. -/
def precompose {U : Opens X} {V₀ : Opens Y} (h₀ : U ≤ (Opens.map f).obj V₀)
    (P : ∀ V : {V : Opens Y // V ≤ V₀}, Module.End k (S.M V.1))
    (hP : ∀ (V V' : {V : Opens Y // V ≤ V₀}) (h : V'.1 ≤ V.1) (m : S.M V.1),
      S.resM h (P V m) = P V' (S.resM h m))
    (hP' : ∀ y ∈ V₀, ∃ W : Opens Y, y ∈ W ∧ ∃ n, ∀ V : {V : Opens Y // V ≤ V₀}, V.1 ≤ W →
      IsOrderLE (S.qM V.1) (S.qM V.1) n (P V))
    (hres : ∀ {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : S.M V),
      S.resM h' (S.resM h m) = S.resM (h'.trans h) m)
    (hres' : ∀ {U : Opens X} (n : S.N U), S.resN le_rfl n = n) :
    S.operators U →+ S.operators U where
  toFun φ :=
    ⟨fun p => φ.1 (shrink h₀ p) ∘ₗ P ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ∘ₗ S.resM inf_le_left,
      fun p q hV hU m => by
      simp only [LinearMap.comp_apply]
      rw [φ.2.1 (shrink h₀ p) (shrink h₀ q) (inf_le_inf_right _ hV) hU,
        hP ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ⟨q.1.1 ⊓ V₀, inf_le_right⟩ (inf_le_inf_right _ hV),
        hres, hres],
      fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := φ.2.2 x hx
      obtain ⟨W', hW', n', hn'⟩ := hP' (f x) (h₀ hx)
      refine ⟨W ⊓ (Opens.map f).obj W', ⟨hW, hW'⟩, n + n', fun p hp => ?_⟩
      let V : Opens Y := p.1.1 ⊓ V₀ ⊓ W'
      have hV : p.1.2 ≤ (Opens.map f).obj V :=
        le_inf (le_inf p.2.2 (p.2.1.trans h₀)) (hp.trans inf_le_right)
      let q : OperatorIndex f U := ⟨⟨V, p.1.2⟩, p.2.1, hV⟩
      have hle : V ≤ p.1.1 := inf_le_left.trans inf_le_left
      have e : φ.1 (shrink h₀ p) ∘ₗ P ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ∘ₗ S.resM inf_le_left =
          φ.1 q ∘ₗ P ⟨V, inf_le_left.trans inf_le_right⟩ ∘ₗ S.resM hle :=
        LinearMap.ext fun m => by
          simp only [LinearMap.comp_apply]
          rw [← hres' (φ.1 (shrink h₀ p) _), φ.2.1 (shrink h₀ p) q inf_le_left le_rfl,
            hP ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ⟨V, inf_le_left.trans inf_le_right⟩ inf_le_left, hres]
      have hq : IsOrderLE (S.qM V) (S.qN hV) (n + n')
          (φ.1 q ∘ₗ P ⟨V, inf_le_left.trans inf_le_right⟩) :=
        (hn q (hp.trans inf_le_left)).comp (hn' ⟨V, _⟩ inf_le_right)
      change IsOrderLE _ _ _
        (φ.1 (shrink h₀ p) ∘ₗ P ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ∘ₗ S.resM inf_le_left)
      rw [e, ← LinearMap.comp_assoc]
      exact IsOrderLE.comp_restriction (S.resM hle) (S.resA hle) (S.resM_smul hle)
        (fun a => S.qN_res hV hle a) hq⟩
  map_zero' := operators_ext fun p m => rfl
  map_add' φ ψ := operators_ext fun p m => rfl

variable {S} in
/-- A family is unchanged by first restricting to a smaller open around the image. -/
lemma apply_shrink {U : Opens X} (φ : S.operators U) {V₀ : Opens Y}
    (h₀ : U ≤ (Opens.map f).obj V₀) (p : OperatorIndex f U) (m : S.M p.1.1)
    (hres' : ∀ {U : Opens X} (n : S.N U), S.resN le_rfl n = n) :
    φ.1 (shrink h₀ p) (S.resM inf_le_left m) = φ.1 p m :=
  ((φ.2.1 p (shrink h₀ p) inf_le_left le_rfl m).symm.trans (hres' _))

/-- Operators glue, if the sections of `N` do. -/
theorem isSheaf
    (hN : ∀ {U : Opens X} {ι : Type u} (T : ι → Opens X) (hT : ∀ i, T i ≤ U) (_ : U ≤ iSup T)
      (x : ∀ i, S.N (T i)),
      (∀ i j, S.resN (inf_le_left : T i ⊓ T j ≤ T i) (x i) = S.resN inf_le_right (x j)) →
        ∃! y : S.N U, ∀ i, S.resN (hT i) y = x i)
    (hres : ∀ {U U' U'' : Opens X} (h : U' ≤ U) (h' : U'' ≤ U') (n : S.N U),
      S.resN h' (S.resN h n) = S.resN (h'.trans h) n)
    (hresM : ∀ {V : Opens Y} (m : S.M V), S.resM le_rfl m = m) : S.presheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hcomp : ∀ (i j : ι) (p : OperatorIndex f (iSup U)) (hi : p.1.2 ≤ U i) (hj : p.1.2 ≤ U j),
      (sf i).1 ⟨p.1, hi, p.2.2⟩ = (sf j).1 ⟨p.1, hj, p.2.2⟩ := fun i j p hi hj =>
    congrArg (fun φ : S.operators (U i ⊓ U j) => φ.1 ⟨p.1, le_inf hi hj, p.2.2⟩) (hsf i j)
  let cut : ∀ (p : OperatorIndex f (iSup U)) (i : ι), OperatorIndex f (U i) := fun p i =>
    ⟨⟨p.1.1, p.1.2 ⊓ U i⟩, inf_le_right, inf_le_left.trans p.2.2⟩
  have hcov : ∀ p : OperatorIndex f (iSup U), p.1.2 ≤ iSup fun i => p.1.2 ⊓ U i := fun p x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (p.2.1 hx)
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  have hglue : ∀ (p : OperatorIndex f (iSup U)) (m : S.M p.1.1),
      ∃! y : S.N p.1.2, ∀ i, S.resN inf_le_left y = (sf i).1 (cut p i) m := by
    intro p m
    refine hN (fun i => p.1.2 ⊓ U i) (fun i => inf_le_left) (hcov p) _ fun i j => ?_
    let q : OperatorIndex f (iSup U) := ⟨⟨p.1.1, p.1.2 ⊓ U i ⊓ (p.1.2 ⊓ U j)⟩,
      (inf_le_left.trans inf_le_left).trans p.2.1, (inf_le_left.trans inf_le_left).trans p.2.2⟩
    have hi : q.1.2 ≤ U i := inf_le_left.trans inf_le_right
    have hj : q.1.2 ≤ U j := inf_le_right.trans inf_le_right
    rw [(sf i).2.1 (cut p i) ⟨q.1, hi, q.2.2⟩ le_rfl inf_le_left,
      (sf j).2.1 (cut p j) ⟨q.1, hj, q.2.2⟩ le_rfl inf_le_right, hcomp i j q hi hj]
  choose g hg hguniq using hglue
  let φ : S.Family (iSup U) := fun p =>
    { toFun := g p
      map_add' := fun m m' => (hguniq p (m + m') _ fun i => by
        rw [map_add, hg p m i, hg p m' i, map_add]).symm
      map_smul' := fun c m => (hguniq p (c • m) _ fun i => by
        rw [RingHom.id_apply, map_smul, hg p m i, map_smul]).symm }
  have hφ : ∀ i (p : OperatorIndex f (iSup U)) (hp : p.1.2 ≤ U i),
      φ p = (sf i).1 ⟨p.1, hp, p.2.2⟩ := fun i p hp =>
    LinearMap.ext fun m => (hguniq p m _ fun j => by
      rw [(sf i).2.1 ⟨p.1, hp, p.2.2⟩ ⟨⟨p.1.1, p.1.2 ⊓ U j⟩, inf_le_left.trans hp,
          inf_le_left.trans p.2.2⟩ le_rfl inf_le_left, hresM,
        hcomp i j ⟨⟨p.1.1, p.1.2 ⊓ U j⟩, inf_le_left.trans p.2.1, inf_le_left.trans p.2.2⟩
          (inf_le_left.trans hp) inf_le_right]).symm
  have hmem : φ ∈ S.operators (iSup U) := by
    refine ⟨fun p q hV hU m => hguniq q _ _ fun i => ?_, fun x hx => ?_⟩
    · have e := congrArg (S.resN (inf_le_inf_right (U i) hU)) (hg p m i)
      rw [hres, (sf i).2.1 (cut p i) (cut q i) hV (inf_le_inf_right (U i) hU)] at e
      rw [hres]
      exact e
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      obtain ⟨W, hW, n, hn⟩ := (sf i).2.2 x hi
      refine ⟨W ⊓ U i, ⟨hW, hi⟩, n, fun p hp => ?_⟩
      rw [hφ i p (hp.trans inf_le_right)]
      exact hn ⟨p.1, hp.trans inf_le_right, p.2.2⟩ (hp.trans inf_le_left)
  refine ⟨⟨φ, hmem⟩, fun i => operators_ext fun p m => ?_, fun ψ hψ => ?_⟩
  · exact LinearMap.congr_fun (hφ i (enlarge (le_iSup U i) p) p.2.1) m
  · refine operators_ext fun p m => hguniq p m _ fun i => ?_
    rw [ψ.2.1 p ⟨⟨p.1.1, p.1.2 ⊓ U i⟩, inf_le_left.trans p.2.1, inf_le_left.trans p.2.2⟩
      le_rfl inf_le_left, hresM]
    exact congrArg (fun θ : S.operators (U i) => θ.1 (cut p i) m) (hψ i)

end OperatorSetting

end ClassicalLanglands
