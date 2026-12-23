/-
Tests for descent for Weiss covers, complexes and prefactorization algebras of elements.
-/
import Canon.FieldTheory.BV.Observables.Sanity
import Canon.FieldTheory.WeissDescent
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.FieldTheory.BV.ObservableAlgebra
import Canon.Lemmas.FieldTheory.CosheafCriterion
import Canon.Models.FieldTheory.CompactFunctions
import Canon.Models.FieldTheory.MonoidAlgebraPrefactorization
import Canon.Models.FieldTheory.SubmodulePrefactorization
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Instances.Nat
/-!
# Sanity checks for Weiss descent

Complexes of elements are the cochain complexes of Mathlib seen in an ambient group, with the same
quasi-isomorphisms, and each condition on them is needed.

Series with terms of degree zero alone satisfy descent if and only if these terms are a cosheaf of
complexes for Weiss covers, whose value is then the cokernel of the two maps from double to single
intersections if everything has degree zero.  Series whose terms depend on finitely many points
satisfy descent, as do the observables of a scalar on the line; functions with arbitrary support,
finite series and series that miss terms on small open sets do not.

The submodules of a module with inclusions give prefactorization algebras of elements, such as
the linear observables of mechanics and the observables of a scalar on the line.  An algebra of
elements is determined by them and has injective extensions; the prefactorization algebra of an
associative algebra on the line has none.
-/

namespace WeissDescentTests

open TopologicalSpace CategoryTheory WeissDescent

noncomputable section

/-! ### Complexes -/

/-- The zero map of the line is no quasi-isomorphism. -/
theorem not_isQuasiIsoOn_zero :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set ℝ)) (fun _ _ => 0) (fun _ => (Set.univ : Set ℝ))
      (fun _ _ => 0) (fun _ => 0) := by
  intro h
  obtain ⟨c, -, -, y, -, hy⟩ := h.exists_cocycle 0 1 trivial rfl
  norm_num at hy

/-- The complex with all pieces the line and differential zero. -/
theorem isComplexOn_line :
    IsComplexOn (fun _ => (Set.univ : Set ℝ)) (fun _ _ => (0 : ℝ)) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => by simp,
    fun _ _ _ => rfl⟩

/-- The identity is one. -/
theorem isQuasiIsoOn_id :
    IsQuasiIsoOn (fun _ => (Set.univ : Set ℝ)) (fun _ _ => 0) (fun _ => (Set.univ : Set ℝ))
      (fun _ _ => 0) id :=
  ⟨isComplexOn_line, isComplexOn_line, fun _ _ h => h, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ x _ _ => ⟨x, trivial, rfl, 0, trivial, sub_self x⟩,
    fun _ _ _ _ _ _ hy => ⟨0, trivial, hy.symm⟩⟩

/-- A quasi-isomorphism maps into the target. -/
theorem not_isQuasiIsoOn_outside :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set ℝ)) (fun _ _ => 0) (fun _ => {(0 : ℝ)}) (fun _ _ => 0)
      id :=
  fun h => one_ne_zero (α := ℝ) (h.map_mem 0 1 trivial)

/-- A quasi-isomorphism is a chain map. -/
theorem not_isQuasiIsoOn_notChainMap :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set (ℝ × ℝ))) (fun _ x => (x.2, 0))
      (fun _ => (Set.univ : Set (ℝ × ℝ))) (fun _ x => (2 * x.2, 0)) id := fun h => by
  have h1 := congrArg Prod.fst (h.map_d 0 (0, 1) trivial)
  norm_num at h1

/-- A quasi-isomorphism is additive: the cube, a bijection of the line, is none. -/
theorem not_isQuasiIsoOn_cube :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set ℝ)) (fun _ _ => 0) (fun _ => (Set.univ : Set ℝ))
      (fun _ _ => 0) (fun x => x ^ 3) := fun h => by
  have h1 := h.map_sub 0 1 trivial (-1) trivial
  norm_num at h1

/-- An inclusion that misses a class is no quasi-isomorphism. -/
theorem not_isQuasiIsoOn_inclusion :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set ℝ)) (fun _ _ => 0)
      (fun _ => (Set.univ : Set (ℝ × ℝ))) (fun _ _ => 0) (fun x => (x, 0)) := fun h => by
  obtain ⟨c, -, -, y, -, hy⟩ := h.exists_cocycle 0 (0, 1) trivial rfl
  have h1 := congrArg Prod.snd hy
  norm_num at h1

/-- A projection that loses a class is none either. -/
theorem not_isQuasiIsoOn_projection :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set (ℝ × ℝ))) (fun _ _ => 0)
      (fun _ => (Set.univ : Set ℝ)) (fun _ _ => 0) Prod.fst := fun h => by
  obtain ⟨b, -, hb⟩ := h.exists_primitive 0 (0, 1) trivial rfl 0 trivial rfl
  exact zero_ne_one (α := ℝ) (congrArg Prod.snd hb)

/-- The pieces of a complex contain zero. -/
theorem not_isComplexOn_empty : ¬IsComplexOn (fun _ => (∅ : Set ℝ)) (fun _ x => x) :=
  fun h => h.zero_mem 0

/-- They are closed under differences. -/
theorem not_isComplexOn_halfLine : ¬IsComplexOn (fun _ => Set.Ici (0 : ℝ)) (fun _ _ => (0 : ℝ)) :=
  fun h => by
    have h1 := h.sub_mem 0 0 (Set.self_mem_Ici) 1 (Set.mem_Ici.2 zero_le_one)
    norm_num at h1

/-- The differential raises the degree by one. -/
theorem not_isComplexOn_wrongDegree :
    ¬IsComplexOn (fun m => {x : ℝ × ℝ | (m ≠ 1 → x.1 = 0) ∧ (m ≠ 0 → x.2 = 0)})
      (fun _ x => (0, x.1)) := fun h => by
  have h1 := h.d_mem 1 (1, 0) (by simp)
  norm_num at h1

/-- The differential squares to zero. -/
theorem not_isComplexOn_identity : ¬IsComplexOn (fun _ => (Set.univ : Set ℝ)) (fun _ x => x) :=
  fun h => one_ne_zero (α := ℝ) (h.d_d 0 1 trivial)

/-- The differential is additive: the square of the first coordinate, put in the second, has all
other properties of a differential. -/
theorem not_isComplexOn_square :
    ¬IsComplexOn (fun _ => (Set.univ : Set (ℝ × ℝ))) (fun _ x => (0, x.1 ^ 2)) := fun h => by
  have h1 := congrArg Prod.snd (h.d_sub 0 (1, 0) trivial (-1, 0) trivial)
  norm_num at h1

/-- The composite that must vanish is the one in rising degree: here only the other one does. -/
theorem not_isComplexOn_oneSided :
    ¬IsComplexOn (fun _ => (Set.univ : Set (ℝ × ℝ)))
      (fun m x => if m = 0 then (x.1, 0) else if m = 1 then (0, x.1) else 0) := fun h => by
  have h1 := congrArg Prod.snd (h.d_d 0 (1, 0) trivial)
  norm_num at h1

/-- The source of a quasi-isomorphism is a complex. -/
theorem not_isQuasiIsoOn_source :
    ¬IsQuasiIsoOn (fun _ => (Set.univ : Set ℝ)) (fun _ x => x) (fun _ => {(0 : ℝ)}) (fun _ _ => 0)
      (fun _ => 0) := fun h => one_ne_zero (α := ℝ) (h.source.d_d 0 1 trivial)

/-- Its target is one as well: the line in all degrees with the identity as differential has no
nonzero cocycles, but the zero map from the zero complex to it is no quasi-isomorphism. -/
theorem not_isQuasiIsoOn_target :
    ¬IsQuasiIsoOn (fun _ => {(0 : ℝ)}) (fun _ _ => 0) (fun _ => (Set.univ : Set ℝ)) (fun _ x => x)
      (fun _ => 0) := fun h => one_ne_zero (α := ℝ) (h.target.d_d 0 1 trivial)

/-- The elements of a cochain complex of modules, seen in an ambient group, form a complex. -/
theorem isComplexOn_range {R : Type} [Ring R] (K : CochainComplex (ModuleCat.{0} R) ℤ) {A : Type}
    [AddCommGroup A] (i : ∀ m, K.X m →+ A) (d : ℤ → A → A)
    (hd : ∀ m n, m + 1 = n → ∀ x, d m (i m x) = i n (K.d m n x)) :
    IsComplexOn (fun m => Set.range (i m)) d where
  zero_mem m := ⟨0, map_zero _⟩
  sub_mem m := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x - y, map_sub _ x y⟩
  d_mem m := by rintro _ ⟨x, rfl⟩; exact ⟨_, (hd m _ rfl x).symm⟩
  d_sub m := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_sub, hd m _ rfl, hd m _ rfl, hd m _ rfl, map_sub, map_sub]
  d_d m := by
    rintro _ ⟨x, rfl⟩
    rw [hd m _ rfl, hd (m + 1) _ rfl, ← ConcreteCategory.comp_apply, K.d_comp_d]
    exact map_zero _

/-- Complexes of elements of a group are the cochain complexes of Mathlib, seen in that group. -/
theorem isComplexOn_iff_exists_cochainComplex {A : Type} [AddCommGroup A] {C : ℤ → Set A}
    {d : ℤ → A → A} :
    IsComplexOn C d ↔ ∃ (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i : ∀ m, K.X m →+ A),
      (∀ m, Function.Injective (i m)) ∧ (∀ m, Set.range (i m) = C m) ∧
        ∀ m n, m + 1 = n → ∀ x, d m (i m x) = i n (K.d m n x) := by
  constructor
  · intro h
    let S (m : ℤ) : AddSubgroup A := AddSubgroup.ofSub (C m) ⟨0, h.zero_mem m⟩
      fun {a} ha {b} hb => by simpa [sub_eq_add_neg] using h.sub_mem m a ha b hb
    let X (m : ℤ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (S m)
    let δ (m : ℤ) : X m ⟶ X (m + 1) := ModuleCat.ofHom (AddMonoidHom.ofMapSub
      (fun a : S m => (⟨d m a, h.d_mem m a a.2⟩ : S (m + 1)))
      fun a b => Subtype.ext (h.d_sub m a a.2 b b.2)).toIntLinearMap
    refine ⟨CochainComplex.of X δ fun m =>
        ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext (h.d_d m a a.2)),
      fun m => (S m).subtype, fun m => Subtype.val_injective, fun m => Subtype.range_coe, ?_⟩
    rintro m _ rfl x
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (CochainComplex.of_d X δ m) x).symm
  · rintro ⟨K, i, -, hC, hd⟩
    rw [show C = fun m => Set.range (i m) from (funext hC).symm]
    exact isComplexOn_range K i d hd

/-- Between two cochain complexes of modules seen in ambient groups the quasi-isomorphisms are
those of Mathlib. -/
theorem isQuasiIsoOn_range_iff {R : Type} [Ring R] {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (φ : K ⟶ L) {A B : Type} [AddCommGroup A] [AddCommGroup B] (i : ∀ m, K.X m →+ A)
    (j : ∀ m, L.X m →+ B) (hi : ∀ m, Function.Injective (i m))
    (hj : ∀ m, Function.Injective (j m)) (dA : ℤ → A → A) (dB : ℤ → B → B)
    (hA : ∀ m n, m + 1 = n → ∀ x, dA m (i m x) = i n (K.d m n x))
    (hB : ∀ m n, m + 1 = n → ∀ y, dB m (j m y) = j n (L.d m n y)) (f : A → B)
    (hf : ∀ m x, f (i m x) = j m (φ.f m x)) :
    IsQuasiIsoOn (fun m => Set.range (i m)) dA (fun m => Set.range (j m)) dB f ↔ QuasiIso φ := by
  have hiff (m : ℤ) := HomologicalComplex.moduleCat_quasiIsoAt_iff φ (m - 1) m (m + 1)
    ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel m 1)) ((ComplexShape.up ℤ).next_eq' rfl)
  rw [quasiIso_iff]
  constructor
  · intro h m
    refine (hiff m).2 ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
    · obtain ⟨_, ⟨x, rfl⟩, hx, _, ⟨y, rfl⟩, he⟩ := h.exists_cocycle m _ ⟨z, rfl⟩
        (by rw [hB m _ rfl, hz, map_zero])
      refine ⟨x, -y, hi _ (by rw [← hA m _ rfl, hx, map_zero]), hj m ?_⟩
      rw [hf, hB (m - 1) m (sub_add_cancel m 1)] at he
      rw [map_add, map_neg, map_neg, ← he, neg_sub, add_sub_cancel]
    · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h.exists_primitive m _ ⟨x, rfl⟩
        (by rw [hA m _ rfl, hx, map_zero]) _ ⟨w, rfl⟩
        (by rw [hf, hB (m - 1) m (sub_add_cancel m 1), hw])
      exact ⟨y, hi m (by rw [← hA (m - 1) m (sub_add_cancel m 1), hy])⟩
  · intro h
    refine ⟨isComplexOn_range K i dA hA, isComplexOn_range L j dB hB, ?_, ?_, ?_, ?_, ?_⟩
    · rintro m _ ⟨x, rfl⟩
      exact ⟨_, (hf m x).symm⟩
    · rintro m _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [← map_sub, hf, hf, hf, map_sub, map_sub]
    · rintro m _ ⟨x, rfl⟩
      rw [hA m _ rfl, hf, hf, hB m _ rfl, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, φ.comm]
    · rintro m _ ⟨z, rfl⟩ hz
      obtain ⟨x, w, hx, rfl⟩ := ((hiff m).1 (h m)).1 z
        (hj _ (by rw [← hB m _ rfl, hz, map_zero]))
      refine ⟨_, ⟨x, rfl⟩, by rw [hA m _ rfl, hx, map_zero], _, ⟨-w, rfl⟩, ?_⟩
      rw [hf, hB (m - 1) m (sub_add_cancel m 1), map_add, map_neg, map_neg, sub_add_cancel_left]
    · rintro m _ ⟨x, rfl⟩ hx _ ⟨w, rfl⟩ hw
      rw [hf, hB (m - 1) m (sub_add_cancel m 1)] at hw
      obtain ⟨y, rfl⟩ := ((hiff m).1 (h m)).2 x w
        (hi _ (by rw [← hA m _ rfl, hx, map_zero])) (hj m hw)
      exact ⟨_, ⟨y, rfl⟩, hA (m - 1) m (sub_add_cancel m 1) y⟩

/-! ### The Čech complex -/

/-- The functions in degree zero with support in an open set of natural numbers. -/
def functions (U : Opens ℕ) (m : ℤ) : Set (ℕ → ℝ) :=
  {f | (m ≠ 0 → f = 0) ∧ ∀ a ∉ U, f a = 0}

/-- A finite set of natural numbers is open. -/
def finiteOpen (s : Finset ℕ) : Opens ℕ := ⟨↑s, isOpen_discrete _⟩

theorem mem_finset_of_mem_iInf {p : ℕ} {s : Fin (p + 1) → Finset ℕ} {a : ℕ} :
    a ∈ ⨅ r, finiteOpen (s r) ↔ ∀ r, a ∈ s r := by
  refine ⟨fun h r => iInf_le (fun r => finiteOpen (s r)) r h, fun h => ?_⟩
  exact (le_iInf fun r b (hb : b ∈ (⟨{a}, isOpen_discrete _⟩ : Opens ℕ)) =>
    (Set.mem_singleton_iff.1 hb).symm ▸ h r : (⟨{a}, isOpen_discrete _⟩ : Opens ℕ) ≤ _)
      (Set.mem_singleton a)

/-- The finite sets form a Weiss cover of the natural numbers. -/
theorem isWeissCover_finiteOpen : (⊤ : Opens ℕ).IsWeissCover finiteOpen :=
  ⟨fun _ => le_top, fun s _ => ⟨s, fun _ h => h⟩⟩

/-- A function on the common points of two finite sets is a cochain of degree `-1`. -/
theorem isCechCochain_pair (s t : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ a, ¬(a ∈ s ∧ a ∈ t) → f a = 0) :
    IsCechCochain functions finiteOpen (-1)
      fun p i => if p = 1 ∧ i 0 = s ∧ i (Fin.last p) = t then f else 0 := by
  refine ⟨fun p i => ?_, ?_⟩
  · by_cases h : p = 1 ∧ i 0 = s ∧ i (Fin.last p) = t
    · obtain ⟨rfl, h0, h1⟩ := h
      beta_reduce
      rw [if_pos ⟨rfl, h0, h1⟩]
      refine ⟨fun h => absurd rfl h, fun a ha => hf a fun h => ha (mem_finset_of_mem_iInf.2 ?_)⟩
      intro r
      fin_cases r
      · exact h0 ▸ h.1
      · exact h1 ▸ h.2
    · beta_reduce
      rw [if_neg h]
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · refine (Set.finite_singleton (⟨1, ![s, t]⟩ : Σ p, Fin (p + 1) → Finset ℕ)).subset ?_
    rintro ⟨p, i⟩ h
    by_cases h' : p = 1 ∧ i 0 = s ∧ i (Fin.last p) = t
    · obtain ⟨rfl, h0, h1⟩ := h'
      refine congrArg (Sigma.mk 1) (funext fun r => ?_)
      fin_cases r
      exacts [h0, h1]
    · exact absurd (if_neg h') h

/-- A cochain has a value on an intersection only where the members meet. -/
theorem not_isCechCochain_outside :
    ¬IsCechCochain functions finiteOpen 0
      (fun p i a => if p = 0 ∧ i 0 = {1} ∧ a = 0 then (1 : ℝ) else 0) := fun h => by
  simpa using (h.1 0 fun _ => {1}).2 0 fun hm => by simpa using mem_finset_of_mem_iInf.1 hm 0

/-- A family with infinitely many members is no cochain: the direct sum is no product. -/
theorem not_isCechCochain_infinite :
    ∃ c : CechFamily (ℕ → ℝ) (Finset ℕ),
      (∀ (p : ℕ) i, c p i ∈ functions (⨅ r, finiteOpen (i r)) (0 + p)) ∧
        ¬IsCechCochain functions finiteOpen 0 c := by
  classical
  refine ⟨fun p i a => if p = 0 ∧ a ∈ i 0 then 1 else 0, fun p i => ⟨fun hp => ?_, fun a ha => ?_⟩,
    fun h => ?_⟩
  · exact funext fun a => if_neg fun h => hp (by simp [h.1])
  · refine if_neg fun h => ha (mem_finset_of_mem_iInf.2 ?_)
    obtain ⟨rfl, h⟩ := h
    exact fun r => by rwa [Fin.eq_zero r]
  · refine Set.infinite_range_of_injective (f := fun n : ℕ =>
      (⟨0, fun _ => {n}⟩ : Σ p, Fin (p + 1) → Finset ℕ)) (fun n m e => ?_) (h.2.subset ?_)
    · exact Finset.singleton_injective (congrFun (eq_of_heq (Sigma.mk.inj e).2) 0)
    · rintro _ ⟨n, rfl⟩ h0
      simpa using congrFun h0 n

/-- The Čech complex is a direct sum over the numbers of members too.  Take one open set as cover
and all real numbers in every degree: the family with the value `1` on at most `n` members is a
cochain for every `n`, and the family with the value `1` on any number of members is none. -/
theorem not_isCechCochain_everyLevel :
    (∀ n, IsCechCochain (A := ℝ) (fun (_ : Opens ℕ) _ => Set.univ) (fun _ : Unit => ⊤) 0
      fun p _ => if p < n then 1 else 0) ∧
    ¬IsCechCochain (A := ℝ) (fun (_ : Opens ℕ) _ => Set.univ) (fun _ : Unit => ⊤) 0
      fun _ _ => 1 := by
  refine ⟨fun n => ⟨fun _ _ => trivial, ?_⟩, fun h => ?_⟩
  · refine ((Set.finite_Iio n).image
      fun p => (⟨p, fun _ => ()⟩ : Σ p, Fin (p + 1) → Unit)).subset ?_
    rintro ⟨p, i⟩ hp
    exact ⟨p, by by_contra h; exact hp (if_neg h), rfl⟩
  · exact Set.infinite_range_of_injective
      (f := fun p => (⟨p, fun _ => ()⟩ : Σ p, Fin (p + 1) → Unit))
      (fun _ _ e => (Sigma.mk.inj e).1) (h.2.subset fun _ _ => one_ne_zero)

/-- The cochain that is `x` on the pair of members `(false, true)`. -/
def edge (x : ℝ) : CechFamily ℝ Bool :=
  fun p i => if p = 1 ∧ i 0 = false ∧ i (Fin.last p) = true then x else 0

/-- The total differential of an edge: the differential of its value on the pair, and on the single
members its value, with the sign of the degree and that of the place which is forgotten. -/
theorem cechDifferential_edge :
    cechDifferential (2 * ·) 0 (edge 1) 1 ![false, true] = 2 ∧
      cechDifferential (2 * ·) 0 (edge 1) 0 ![true] = 1 ∧
      cechDifferential (2 * ·) 0 (edge 1) 0 ![false] = -1 ∧
      cechDifferential (2 * ·) 1 (edge 1) 0 ![true] = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [cechDifferential, edge, finsum_eq_sum_of_fintype, Fin.sum_univ_two,
      Fin.insertNth, Fin.succAboveCases, Fin.last, Finset.filter_insert,
      Finset.filter_singleton]

/-- Functions with arbitrary support are no cosheaf, since they are not finite sums of functions on
finite sets. -/
theorem not_isCosheaf_functions : ¬IsCosheaf functions fun _ => 0 := fun h => by
  obtain ⟨c, hc, -, y, -, hy⟩ := (h ⊤ _ _ isWeissCover_finiteOpen).exists_cocycle 0
    (fun _ => 1) ⟨fun hm => absurd rfl hm, fun a ha => absurd (Set.mem_univ a) ha⟩ rfl
  have hfin : {s : Finset ℕ | c 0 (fun _ => s) ≠ 0}.Finite :=
    hc.2.preimage (f := fun s : Finset ℕ => (⟨0, fun _ => s⟩ : Σ p, Fin (p + 1) → Finset ℕ))
      fun _ _ _ _ e => congrFun (eq_of_heq (Sigma.mk.inj e).2) 0
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (hfin.toFinset.biUnion id)
  have h0 : cechAugmentation c n = 0 := by
    refine finsum_induction (fun g : ℕ → ℝ => g n = 0) rfl (fun g g' hg hg' => by simp [hg, hg'])
      fun s => ?_
    by_cases hs : c 0 (fun _ => s) = 0
    · exact congrFun hs n
    · exact (hc.1 0 fun _ => s).2 n fun hmem => hn (Finset.mem_biUnion.2
        ⟨s, hfin.mem_toFinset.2 hs, mem_finset_of_mem_iInf.1 hmem 0⟩)
  simpa [h0] using congrFun hy n

/-! ### Cosheaves -/

section Cosheaves

variable {X : Type} [TopologicalSpace X] {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {S : Opens X → ℤ → Set A} {d : A → A}

/-- The members of a cover at which a Čech cochain does not vanish, with the other members of the
tuple fixed, are finitely many. -/
theorem finite_insertNth {ι : Type} {V : ι → Opens X} {m : ℤ} {c : CechFamily A ι}
    (hc : IsCechCochain S V m c) {p : ℕ} (r : Fin (p + 2)) (i : Fin (p + 1) → ι) :
    {j | c (p + 1) (Fin.insertNth r j i) ≠ 0}.Finite :=
  hc.2.preimage (f := fun j : ι => (⟨p + 1, Fin.insertNth r j i⟩ : Σ p : ℕ, Fin (p + 1) → ι))
    fun j _ j' _ e => by simpa using congrFun (eq_of_heq (Sigma.mk.inj e).2) r

/-- So are the single members. -/
theorem finite_single {ι : Type} {V : ι → Opens X} {m : ℤ} {c : CechFamily A ι}
    (hc : IsCechCochain S V m c) : {j | (c 0 fun _ => j) ≠ 0}.Finite :=
  hc.2.preimage (f := fun j : ι => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
    fun _ _ _ _ e => congrFun (eq_of_heq (Sigma.mk.inj e).2) 0

/-- A cosheaf carried over by bijections of its values is a cosheaf. -/
theorem isCosheaf_transfer {S' : Opens X → ℤ → Set B} {d' : B → B} (Φ : A →+ B) (Ψ : B →+ A)
    (hS : ∀ U m, ∀ x ∈ S U m, Φ x ∈ S' U m ∧ Ψ (Φ x) = x ∧ d' (Φ x) = Φ (d x))
    (hS' : ∀ U m, ∀ y ∈ S' U m, Ψ y ∈ S U m ∧ Φ (Ψ y) = y) (h : IsCosheaf S d) :
    IsCosheaf S' d' := fun U ι V hV => by
  have hu : ∀ (u : ℤˣ) (x : A), Φ (u • x) = u • Φ x := fun u x => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  let t : CechFamily A ι →+ CechFamily B ι := AddMonoidHom.mk' (fun c p i => Φ (c p i))
    fun c c' => funext fun p => funext fun i => map_add Φ (c p i) (c' p i)
  refine (h U ι V hV).map_isComplexIso (t := fun _ => t) (s := fun _ => Φ)
    { (h U ι V hV).source with
      bijOn := fun m => ⟨fun c hc => ⟨fun p i => (hS _ _ _ (hc.1 p i)).1, hc.2.subset
          fun σ hσ h0 => hσ ((congrArg Φ h0).trans (map_zero Φ))⟩,
        fun c hc c' hc' e => funext fun p => funext fun i => by
          rw [← (hS _ _ _ (hc.1 p i)).2.1, ← (hS _ _ _ (hc'.1 p i)).2.1]
          exact congrArg Ψ (congrFun (congrFun e p) i),
        fun c hc => ⟨fun p i => Ψ (c p i), ⟨fun p i => (hS' _ _ _ (hc.1 p i)).1, hc.2.subset
          fun σ hσ h0 => hσ ((congrArg Ψ h0).trans (map_zero Ψ))⟩,
          funext fun p => funext fun i => (hS' _ _ _ (hc.1 p i)).2⟩⟩
      map_d := fun m c hc => funext fun p => funext fun i => ?_ }
    { (h U ι V hV).target with
      bijOn := fun m => ⟨fun x hx => (hS U m x hx).1,
        Set.LeftInvOn.injOn (f₁' := Ψ) fun x hx => (hS U m x hx).2.1,
        fun y hy => ⟨Ψ y, hS' U m y hy⟩⟩
      map_d := fun m x hx => (hS U m x hx).2.2.symm }
    fun m c hc => Φ.map_finsum (finite_single hc)
  show Φ (cechDifferential d m c p i) = cechDifferential d' m (t c) p i
  simp only [cechDifferential, map_add, hu, map_sum, Φ.map_finsum (finite_insertNth hc _ i)]
  exact congrArg (· + _) (hS _ _ _ (hc.1 p i)).2.2.symm

/-- Each open has a complex. -/
theorem isComplexOn_of_isCosheaf (h : IsCosheaf S d) (U : Opens X) : IsComplexOn (S U) fun _ => d :=
  (h U Unit (fun _ => U) ⟨fun _ => le_rfl, fun _ hs => ⟨(), hs⟩⟩).target

/-- The cosheaf that is zero everywhere. -/
theorem isCosheaf_of_eq_zero (hS : ∀ U m, S U m = {0}) (hd : d 0 = 0) : IsCosheaf S d :=
  fun U ι V _ => by
    have hc : ∀ m (c : CechFamily A ι), IsCechCochain S V m c ↔ c = 0 := fun m c => by
      refine ⟨fun h => funext fun p => funext fun i => ?_, ?_⟩
      · simpa [hS] using h.1 p i
      · rintro rfl
        exact ⟨fun p i => by simp [hS], by simp⟩
    have hD : ∀ m, cechDifferential d m (0 : CechFamily A ι) = 0 := fun m => by
      funext p i
      simp [cechDifferential, hd]
    have h0 : cechAugmentation (0 : CechFamily A ι) = 0 := by simp [cechAugmentation]
    constructor
    · constructor <;> simp [hc, hD]
    · constructor <;> simp [hS, hd]
    all_goals simp [hc, hS, hD, hd, h0]

/-- **One coefficient gives the usual notion.**  Series with terms of degree zero alone satisfy
descent if and only if these terms are a cosheaf of complexes for Weiss covers. -/
theorem satisfiesWeissDescent_single_iff {P : ℕ → Type} [∀ j, AddCommGroup (P j)]
    {S : Opens X → ℤ → Set (P 0)} {d : P 0 → P 0} :
    SatisfiesWeissDescent (fun U q => Pi.single 0 '' S U q) (fun x => Pi.single 0 (d (x 0))) ↔
      IsCosheaf S d := by
  have ht : ∀ (k : ℕ) (a : P 0), truncate (k + 1) (Pi.single 0 a) = Pi.single 0 a := fun k a => by
    funext j
    rcases j with _ | j <;> simp [truncate]
  have h0 : ∀ x : ∀ j, P j, truncate 0 x = 0 := fun x => funext fun j => by simp [truncate]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine isCosheaf_transfer (Pi.evalAddMonoidHom P 0) (AddMonoidHom.single P 0) ?_ ?_
      (h.isCosheaf 1)
    · rintro U m _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [ht]
      simp [hx, ht]
    · exact fun U m y hy => ⟨⟨_, ⟨y, hy, rfl⟩, ht 0 y⟩, by simp⟩
  · refine ⟨fun k => ?_, fun U q x => ⟨?_, fun hx => ?_⟩, fun U q x _ k => ?_⟩
    · rcases k with _ | k
      · refine isCosheaf_of_eq_zero (fun U m => Set.eq_singleton_iff_nonempty_unique_mem.2
          ⟨(Set.Nonempty.image _ ⟨0, (isComplexOn_of_isCosheaf h U).zero_mem m⟩).image _, ?_⟩)
          (h0 _)
        rintro _ ⟨x, -, rfl⟩
        exact h0 x
      · refine isCosheaf_transfer (AddMonoidHom.single P 0) (Pi.evalAddMonoidHom P 0) ?_ ?_ h
        · exact fun U m x hx => ⟨⟨_, ⟨x, hx, rfl⟩, ht k x⟩, by simp, by simp [ht]⟩
        · rintro U m _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          rw [ht]
          simp [hx]
    · rintro ⟨a, ha, rfl⟩ (_ | k)
      · exact ⟨0, (isComplexOn_of_isCosheaf h U).zero_mem q, by rw [h0]; simp⟩
      · exact ⟨a, ha, (ht k a).symm⟩
    · obtain ⟨a, ha, e⟩ := hx 1
      refine ⟨a, ha, funext fun j => ?_⟩
      obtain ⟨b, -, e'⟩ := hx (j + 1)
      have := congrFun e' j
      rcases j with _ | j
      · simpa [truncate] using congrFun e 0
      · simpa [truncate] using this
    · rcases k with _ | k
      · rw [h0, h0]
      · simp [truncate]

/-- The value at `j` of a push-forward along `f` is the sum over the fibre, listed by `g`. -/
theorem mapDomain_apply_eq_finsum {ι κ : Type} (x : κ →₀ A) {f : κ → ι} {j : ι} {g : ι → κ}
    (hg : g.Injective) (hf : ∀ a, f a = j ↔ a ∈ Set.range g) :
    x.mapDomain f j = ∑ᶠ k, x (g k) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := x.support.preimage g hg.injOn) _ fun k hk => by
    simpa using hk, Finset.sum_preimage' g _ _ x]
  simp only [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hf,
    Finset.sum_filter]

/-- **The cosheaf sequence.**  For values in degree zero alone the sequence
`⨁ S (V i ∩ V j) → ⨁ S (V i) → S U → 0` of a Weiss cover of `U` is exact. -/
theorem exact_of_isCosheaf {ι : Type} (h : IsCosheaf S d) (h0 : ∀ U m, m ≠ 0 → S U m = {0})
    {U : Opens X} {V : ι → Opens X} (hV : U.IsWeissCover V) :
    (∀ x ∈ S U 0, ∃ c : ι →₀ A, (∀ i, c i ∈ S (V i) 0) ∧ (c.sum fun _ a => a) = x) ∧
      ∀ c : ι →₀ A, (∀ i, c i ∈ S (V i) 0) → ((c.sum fun _ a => a) = 0 ↔
        ∃ b : ι × ι →₀ A, (∀ i j, b (i, j) ∈ S (V i ⊓ V j) 0) ∧
          b.mapDomain Prod.fst - b.mapDomain Prod.snd = c) := by
  have hd : ∀ W m, ∀ x ∈ S W m, d x = 0 := fun W m x hx => by
    have hW := isComplexOn_of_isCosheaf h W
    rcases eq_or_ne m 0 with rfl | hm
    · exact (h0 W (0 + 1) one_ne_zero).subset (hW.d_mem 0 x hx)
    · obtain rfl : x = 0 := by simpa [h0 W m hm] using hx
      simpa using hW.d_sub m 0 hx 0 hx
  have hone : ∀ i : Fin 1 → ι, i = fun _ => i 0 := fun i => funext fun k => by rw [Fin.eq_zero k]
  refine ⟨fun x hx => ?_, fun c hc => ⟨fun hsum => ?_, ?_⟩⟩
  · obtain ⟨c, hc, -, y, hy, he⟩ := (h U ι V hV).exists_cocycle 0 x hx (hd U 0 x hx)
    refine ⟨Finsupp.ofSupportFinite (fun j => c 0 fun _ => j) (finite_single hc), fun j => ?_, ?_⟩
    · have hj := hc.1 0 fun _ => j
      simp only [ciInf_const, Nat.cast_zero, add_zero] at hj
      exact hj
    · rw [hd U _ y hy, sub_eq_zero] at he
      exact (finsum_eq_sum_of_support_subset _ fun j hj =>
        Finsupp.mem_support_iff.2 hj).symm.trans he
  · have hC : IsCechCochain S V 0 fun p i => if p = 0 then c (i 0) else 0 := by
      refine ⟨fun p i => ?_, ?_⟩
      · rcases p with _ | p
        · rw [hone i]
          simpa using hc (i 0)
        · simpa using (isComplexOn_of_isCosheaf h _).zero_mem _
      · refine (c.hasFiniteSupport.image fun j =>
          (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι)).subset ?_
        rintro ⟨_ | p, i⟩ hσ
        · exact ⟨i 0, by simpa using hσ, congrArg (Sigma.mk 0) (hone i).symm⟩
        · simp at hσ
    have hdC : cechDifferential d 0 (fun p i => if p = 0 then c (i 0) else 0) = 0 := by
      funext p i
      simp only [cechDifferential, hd _ _ _ (hC.1 p i), zero_add]
      simp
    have hsC : cechAugmentation (fun p (i : Fin (p + 1) → ι) => if p = 0 then c (i 0) else 0) = 0 :=
      (finsum_eq_sum_of_support_subset (s := c.support) _ fun j hj => by simpa using hj).trans
        (by simpa [Finsupp.sum] using hsum)
    have hU := (isComplexOn_of_isCosheaf h U).zero_mem (0 - 1)
    obtain ⟨b, hb, he⟩ := (h U ι V hV).exists_primitive 0 _ hC hdC 0 hU
      (hsC.trans (hd U _ 0 hU).symm)
    have hfin : (Function.support fun ij : ι × ι => b 1 ![ij.1, ij.2]).Finite :=
      hb.2.preimage (f := fun ij : ι × ι => (⟨1, ![ij.1, ij.2]⟩ : Σ p : ℕ, Fin (p + 1) → ι))
        fun x _ y _ e => Prod.ext (congrFun (eq_of_heq (Sigma.mk.inj e).2) 0)
          (congrFun (eq_of_heq (Sigma.mk.inj e).2) 1)
    refine ⟨Finsupp.ofSupportFinite _ hfin, fun i j => ?_, Finsupp.ext fun j => ?_⟩
    · have hij := hb.1 1 ![i, j]
      rw [show (⨅ k, V (![i, j] k)) = V i ⊓ V j from le_antisymm
        (le_inf (iInf_le (fun k => V (![i, j] k)) 0) (iInf_le (fun k => V (![i, j] k)) 1))
        (le_iInf fun k => by fin_cases k <;> simp)] at hij
      exact hij
    · rw [Finsupp.sub_apply,
        mapDomain_apply_eq_finsum _ (g := fun k => (j, k)) (Prod.mk_right_injective j)
          fun a => ⟨fun h => ⟨a.2, Prod.ext h.symm rfl⟩, by rintro ⟨k, rfl⟩; rfl⟩,
        mapDomain_apply_eq_finsum _ (g := fun k => (k, j)) (Prod.mk_left_injective j)
          fun a => ⟨fun h => ⟨a.1, Prod.ext rfl h.symm⟩, by rintro ⟨k, rfl⟩; rfl⟩]
      have e0 : ∀ i : ι, Fin.insertNth (0 : Fin 2) i (fun _ : Fin 1 => j) = ![i, j] := fun i => by
        funext t; fin_cases t <;> rfl
      have e1 : ∀ i : ι, Fin.insertNth (1 : Fin 2) i (fun _ : Fin 1 => j) = ![j, i] := fun i => by
        funext t; fin_cases t <;> rfl
      have hj : d (b 0 fun _ => j) + ((0 : ℤ) - 1).negOnePow • ∑ r : Fin 2, (r : ℤ).negOnePow •
        ∑ᶠ k, b 1 (Fin.insertNth r k fun _ : Fin 1 => j) = c j :=
          congrFun (congrFun he 0) fun _ => j
      rw [hd _ _ _ (hb.1 0 _), Fin.sum_univ_two] at hj
      have hj' : -∑ᶠ k, b 1 ![k, j] + ∑ᶠ k, b 1 ![j, k] = c j := by simpa [e0, e1] using hj
      exact (sub_eq_neg_add _ _).trans hj'
  · rintro ⟨b, -, rfl⟩
    rw [Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_mapDomain_index (fun _ => rfl)
      fun _ _ _ => rfl, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, sub_self]

end Cosheaves

/-! ### Descent of series -/

/-- The truncation at `k` keeps the terms of degree less than `k`. -/
theorem truncate_one : truncate 1 (fun j : ℕ => (j + 2 : ℤ)) = Pi.single 0 2 := by
  funext j
  obtain _ | j := j <;> simp [truncate]

section Laws

variable {X : Type} [TopologicalSpace X] {P : ℕ → Type} [∀ j, AddCommGroup (P j)]
  {S : Opens X → ℤ → Set (∀ j, P j)} {d : (∀ j, P j) → ∀ j, P j}

/-- The truncations of a series determine it. -/
theorem eq_of_truncate_eq {x y : ∀ j, P j} (h : ∀ k, truncate k x = truncate k y) : x = y :=
  funext fun j => by simpa [truncate] using congrFun (h (j + 1)) j

theorem truncate_sub (k : ℕ) (x y : ∀ j, P j) :
    truncate k (x - y) = truncate k x - truncate k y := by
  funext j
  by_cases h : j < k <;> simp [truncate, h]

/-- The members of a Weiss cover and the open itself. -/
theorem isWeissCover_self (U : Opens X) : U.IsWeissCover fun _ : Unit => U :=
  ⟨fun _ => le_rfl, fun _ hs => ⟨(), hs⟩⟩

theorem truncate_mem (h : SatisfiesWeissDescent S d) {U : Opens X} {q : ℤ} {k : ℕ} {x : ∀ j, P j}
    (hx : x ∈ truncate k '' S U q) : x ∈ S U q := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (h.mem_iff U q y).1 hy k

/-- The values of a precosheaf that satisfies descent are complexes. -/
theorem isComplexOn_of_descent (h : SatisfiesWeissDescent S d) (U : Opens X) :
    IsComplexOn (S U) fun _ => d := by
  have hk (k : ℕ) := (h.isCosheaf k U Unit _ (isWeissCover_self U)).target
  have hd (q : ℤ) (x : ∀ j, P j) (hx : x ∈ S U q) (k : ℕ) :
      truncate k (d x) ∈ truncate k '' S U (q + 1) := by
    rw [h.truncate_d U q x hx k]
    exact (hk k).d_mem q _ ⟨x, hx, rfl⟩
  have hsub (q : ℤ) (x : ∀ j, P j) (hx : x ∈ S U q) (y : ∀ j, P j) (hy : y ∈ S U q) :
      x - y ∈ S U q := (h.mem_iff U q _).2 fun k => truncate_mem h (k := k) (by
    rw [truncate_sub]
    exact (hk k).sub_mem q _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩)
  have hmem (q : ℤ) (x : ∀ j, P j) (hx : x ∈ S U q) : d x ∈ S U (q + 1) :=
    (h.mem_iff U _ _).2 fun k => truncate_mem h (hd q x hx k)
  refine ⟨fun q => truncate_mem h ((hk 0).zero_mem q), hsub, hmem,
    fun q x hx y hy => eq_of_truncate_eq fun k => ?_, fun q x hx => eq_of_truncate_eq fun k => ?_⟩
  · rw [h.truncate_d U q _ (hsub q x hx y hy), truncate_sub, truncate_sub,
      (hk k).d_sub q _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩, ← h.truncate_d U q x hx,
      ← h.truncate_d U q y hy]
  · rw [h.truncate_d U (q + 1) _ (hmem q x hx), h.truncate_d U q x hx,
      (hk k).d_d q _ ⟨x, hx, rfl⟩]
    exact funext fun j => (ite_self _).symm

/-- The values grow with the open set. -/
theorem mono_of_descent (h : SatisfiesWeissDescent S d) {U V : Opens X} (hUV : U ≤ V) (q : ℤ) :
    S U q ⊆ S V q := fun x hx => by
  classical
  refine (h.mem_iff V q x).2 fun k => truncate_mem h (k := k) ?_
  have hcover : V.IsWeissCover fun b : Bool => if b then V else U :=
    ⟨fun b => by cases b <;> simp [hUV], fun _ hs => ⟨true, hs⟩⟩
  let c : CechFamily (∀ j, P j) Bool := fun p i =>
    if p = 0 ∧ i = fun _ => false then truncate k x else 0
  have hc : cechAugmentation c = truncate k x :=
    (finsum_eq_single _ false fun j hj => if_neg fun h => hj (congrFun h.2 0)).trans
      (if_pos ⟨rfl, rfl⟩)
  refine hc ▸ (h.isCosheaf k V Bool _ hcover).map_mem q c ⟨fun p i => ?_, ?_⟩
  · by_cases hi : p = 0 ∧ i = fun _ => false
    · obtain ⟨rfl, rfl⟩ := hi
      simpa [c] using ⟨x, hx, rfl⟩
    · rw [show c p i = 0 from if_neg hi]
      exact (h.isCosheaf k _ Unit _ (isWeissCover_self _)).target.zero_mem _
  · refine (Set.finite_singleton (⟨0, fun _ => false⟩ : Σ p, Fin (p + 1) → Bool)).subset ?_
    rintro ⟨p, i⟩ hi
    by_cases h' : p = 0 ∧ i = fun _ => false
    · obtain ⟨rfl, rfl⟩ := h'
      rfl
    · exact absurd (if_neg h') hi

end Laws

/-- Series whose terms depend on finitely many points satisfy descent: one member of a Weiss cover
contains all points on which a chain depends. -/
theorem satisfiesWeissDescent_of_finite {X : Type} [TopologicalSpace X] {P : ℕ → Type}
    [∀ a, AddCommGroup (P a)] {T : Opens X → ℤ → ∀ a, AddSubgroup (P a)} {dep : ℕ → Finset ℕ}
    {d : (∀ a, P a) → ∀ a, P a} (hT : Cech.IsLocallyFiniteComplex T dep d)
    (hdep : ∀ a, ∀ b ∈ dep a, b ≤ a)
    (hfin : ∀ U q a, ∀ y ∈ T U q a, ∃ A : Finset X, ↑A ⊆ (U : Set X) ∧
      ∀ V : Opens X, ↑A ⊆ (V : Set X) → y ∈ T (V ⊓ U) q a) :
    SatisfiesWeissDescent (fun U q => {x | ∀ a, x a ∈ T U q a}) d := by
  classical
  refine satisfiesWeissDescent_of_exact hT hdep (fun _ _ _ => Iff.rfl) fun U ι V hV q a => ?_
  have hmember {p : ℕ} (f : Cech.Chain ι (P a) p) (hf : ∀ J, f J ∈ T (⨅ i, V (J i)) q a) :
      ∃ j, ∀ J, f J ∈ T (V j ⊓ ⨅ i, V (J i)) q a := by
    choose A hA hA' using fun J => hfin _ q a (f J) (hf J)
    obtain ⟨j, hj⟩ := hV.2 (f.support.biUnion A) (by
      simp only [Finset.coe_biUnion, Set.iUnion_subset_iff]
      exact fun J _ => (hA J).trans (SetLike.coe_subset_coe.2 ((iInf_le _ 0).trans (hV.1 (J 0)))))
    refine ⟨j, fun J => ?_⟩
    by_cases hJ : J ∈ f.support
    · exact hA' J _ ((Finset.coe_subset.2 (Finset.subset_biUnion_of_mem A hJ)).trans hj)
    · rw [Finsupp.notMem_support_iff.1 hJ]
      exact zero_mem _
  have hcons {p : ℕ} (f : Cech.Chain ι (P a) p) {j : ι}
      (hj : ∀ J, f J ∈ T (V j ⊓ ⨅ i, V (J i)) q a) (J : Fin (p + 2) → ι) :
      Cech.contraction (R := ℤ) {j} (fun _ => LinearMap.id) p f J ∈ T (⨅ i, V (J i)) q a := by
    rw [← f.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine sum_mem fun J' _ => ?_
    rw [Cech.contraction_single, Finset.sum_singleton, Finsupp.single_apply]
    split_ifs with e
    · subst e
      exact hT.mono (le_iInf (Fin.cases inf_le_left fun k => inf_le_right.trans (iInf_le _ k)))
        q a (hj J')
    · exact zero_mem _
  refine ⟨fun p f hf h0 => ?_, fun f hf h0 => ?_, fun y hy => ?_⟩
  · obtain ⟨j, hj⟩ := hmember f hf
    exact ⟨_, hcons f hj, Cech.boundary_contraction {j} (fun _ => LinearMap.id) f
      (fun J _ => by simp) h0⟩
  · obtain ⟨j, hj⟩ := hmember f hf
    exact ⟨_, hcons f hj, Cech.boundary_contraction_zero {j} (fun _ => LinearMap.id) f
      (fun J _ => by simp) h0⟩
  · obtain ⟨A, hA, hA'⟩ := hfin U q a y hy
    obtain ⟨j, hj⟩ := hV.2 A hA
    refine ⟨Finsupp.single (fun _ => j) y, fun J => ?_, by simp [Cech.augmentation]⟩
    rw [Finsupp.single_apply]
    split_ifs with e
    · subst e
      exact hT.mono (le_iInf fun _ => inf_le_left) q a (hA' (V j) hj)
    · exact zero_mem _

/-! ### Series on the natural numbers -/

/-- Pairs of numbers of degrees zero and one, if the condition `p` holds. -/
def twoTermPiece (q : ℤ) (p : Prop) : AddSubgroup (ℝ × ℝ) where
  carrier := {v | (¬(q = 0 ∧ p) → v.1 = 0) ∧ (¬(q = 1 ∧ p) → v.2 = 0)}
  add_mem' hv hw := ⟨fun h => by simp [hv.1 h, hw.1 h], fun h => by simp [hv.2 h, hw.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  neg_mem' hv := ⟨fun h => by simp [hv.1 h], fun h => by simp [hv.2 h]⟩

theorem twoTermPiece_mono {q : ℤ} {p p' : Prop} (h : p → p') :
    twoTermPiece q p ≤ twoTermPiece q p' :=
  fun _ hv => ⟨fun h' => hv.1 fun e => h' ⟨e.1, h e.2⟩, fun h' => hv.2 fun e => h' ⟨e.1, h e.2⟩⟩

/-- The series whose term of degree `j` lies over the finite set `s j`, in degrees zero and one. -/
def twoTermSeries (s : ℕ → Finset ℕ) (U : Opens ℕ) (q : ℤ) : Set (ℕ → ℝ × ℝ) :=
  {x | ∀ j, x j ∈ twoTermPiece q (↑(s j) ⊆ (U : Set ℕ))}

/-- The differential multiplies the term of degree `j` by `a j`. -/
def twoTermDifferential (a : ℕ → ℝ) (x : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ := (0, a j * (x j).1)

/-- **These series satisfy descent**, although their sums over the members of a Weiss cover are
finite only up to terms of high degree. -/
theorem satisfiesWeissDescent_twoTerm (s : ℕ → Finset ℕ) (a : ℕ → ℝ) :
    SatisfiesWeissDescent (twoTermSeries s) (twoTermDifferential a) := by
  refine satisfiesWeissDescent_of_finite (X := ℕ)
    (T := fun U q j => twoTermPiece q (↑(s j) ⊆ (U : Set ℕ)))
    (dep := fun a => {a}) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (fun a b hb => (Finset.mem_singleton.1 hb).le)
    fun U q j v hv => ?_
  · exact fun h q j => twoTermPiece_mono fun e _ hx => h (e hx)
  · exact fun j => ⟨1, fun U q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun v hv =>
      Prod.ext (hv.1 fun e => by omega) (hv.2 fun e => by omega)⟩
  · refine fun U q x hx j => ⟨fun _ => rfl, fun h => ?_⟩
    simp [twoTermDifferential, (hx j).1 fun e => h ⟨by omega, e.2⟩]
  · exact fun U q x y _ _ => funext fun j => by simp [twoTermDifferential, mul_add]
  · exact fun U q x y _ _ j h => by simp [twoTermDifferential, h j (Finset.mem_singleton_self j)]
  · exact fun U q x _ => funext fun j => by simp [twoTermDifferential]
  · by_cases hj : ↑(s j) ⊆ (U : Set ℕ)
    · exact ⟨s j, hj, fun V hV => ⟨fun h => hv.1 fun e => h ⟨e.1, Set.subset_inter hV hj⟩,
        fun h => hv.2 fun e => h ⟨e.1, Set.subset_inter hV hj⟩⟩⟩
    · refine ⟨∅, by simp, fun V _ => ?_⟩
      rw [show v = 0 from Prod.ext (hv.1 fun e => hj e.2) (hv.2 fun e => hj e.2)]
      exact zero_mem _

/-- **The differential may raise the degree of the terms**, as that of an interacting theory does:
the term of degree `j` of `d x` is any combination of the terms of `x` of degree at most `j`. -/
theorem satisfiesWeissDescent_triangular (t : Finset ℕ) (a : ℕ → ℕ → ℝ) :
    SatisfiesWeissDescent (twoTermSeries fun _ => t)
      fun x j => (0, ∑ i ∈ Finset.range (j + 1), a j i * (x i).1) := by
  refine satisfiesWeissDescent_of_finite (X := ℕ)
    (T := fun U q _ => twoTermPiece q (↑t ⊆ (U : Set ℕ)))
    (dep := fun j => Finset.range (j + 1)) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun j i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) fun U q j v hv => ?_
  · exact fun h q j => twoTermPiece_mono fun e _ hx => h (e hx)
  · exact fun j => ⟨1, fun U q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun v hv =>
      Prod.ext (hv.1 fun e => by omega) (hv.2 fun e => by omega)⟩
  · refine fun U q x hx j => ⟨fun _ => rfl, fun h => ?_⟩
    dsimp only
    exact Finset.sum_eq_zero fun i _ => by rw [(hx i).1 fun e => h ⟨by omega, e.2⟩, mul_zero]
  · exact fun U q x y _ _ => funext fun j => by simp [mul_add, Finset.sum_add_distrib]
  · exact fun U q x y _ _ j h => congrArg _ (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  · exact fun U q x _ => funext fun j => by simp
  · by_cases hU : ↑t ⊆ (U : Set ℕ)
    · exact ⟨t, hU, fun V hV => ⟨fun h => hv.1 fun e => h ⟨e.1, Set.subset_inter hV hU⟩,
        fun h => hv.2 fun e => h ⟨e.1, Set.subset_inter hV hU⟩⟩⟩
    · refine ⟨∅, by simp, fun V _ => ?_⟩
      rw [show v = 0 from Prod.ext (hv.1 fun e => hU e.2) (hv.2 fun e => hU e.2)]
      exact zero_mem _

/-- Elements that depend on finitely many points are a cosheaf. -/
theorem isCosheaf_of_finite {X A : Type} [TopologicalSpace X] [AddCommGroup A]
    {S : Opens X → ℤ → AddSubgroup A} {d : A →+ A} {N : ℤ}
    (hmono : ∀ {U V}, U ≤ V → ∀ q, S U q ≤ S V q) (hN : ∀ U q, N < q → S U q = ⊥)
    (hd : ∀ U q, ∀ x ∈ S U q, d x ∈ S U (q + 1) ∧ d (d x) = 0)
    (hfin : ∀ U q, ∀ y ∈ S U q, ∃ K : Finset X, ↑K ⊆ (U : Set X) ∧
      ∀ V : Opens X, ↑K ⊆ (V : Set X) → y ∈ S (V ⊓ U) q) :
    IsCosheaf (fun U q => (S U q : Set A)) d := by
  refine (satisfiesWeissDescent_single_iff (P := fun _ => A)).1 ?_
  have h := satisfiesWeissDescent_of_finite (X := X) (P := fun _ => A)
    (T := fun U q j => if j = 0 then S U q else ⊥) (dep := fun j => {j})
    (d := fun x => Pi.single 0 (d (x 0))) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun a b hb => (Finset.mem_singleton.1 hb).le) ?_
  · convert h using 1
    funext U q
    ext x
    refine ⟨?_, fun hx => ⟨x 0, hx 0, funext fun j => ?_⟩⟩
    · rintro ⟨a, ha, rfl⟩ (_ | j)
      exacts [ha, rfl]
    · obtain _ | j := j
      exacts [rfl, (hx (j + 1)).symm]
  · intro U V h q j
    split_ifs
    exacts [hmono h q, le_rfl]
  · exact fun j => ⟨N, fun U q hq => by rw [hN U q hq, ite_self]⟩
  · rintro U q x hx (_ | j)
    exacts [(hd U q _ (hx 0)).1, rfl]
  · exact fun U q x y _ _ => by simp [Pi.single_add]
  · rintro U q x y _ _ (_ | j) h
    exacts [congrArg d (h 0 (Finset.mem_singleton_self 0)), rfl]
  · exact fun U q x hx => by simp [(hd U q _ (hx 0)).2]
  · rintro U q (_ | j) y hy
    · exact hfin U q y hy
    · exact ⟨∅, by simp, fun V _ => hy⟩

/-- The series whose only term has degree one, on the whole space. -/
theorem single_mem_twoTermSeries (s : ℕ → Finset ℕ) :
    (Pi.single 1 (1, 0) : ℕ → ℝ × ℝ) ∈ twoTermSeries s ⊤ 0 := fun j => by
  obtain rfl | hj := eq_or_ne j 1
  · exact ⟨fun h => absurd ⟨rfl, Set.subset_univ _⟩ h, fun _ => by simp⟩
  · rw [Pi.single_eq_of_ne hj]
    exact zero_mem _

/-- The points form an open cover of the natural numbers, and series whose term of degree `j` lies
over the points `0` and `j` do not descend along it: descent is asked for Weiss covers alone. -/
theorem not_isQuasiIsoOn_points :
    (⨆ a : ℕ, finiteOpen {a}) = ⊤ ∧ ¬IsQuasiIsoOn
      (fun m => {c | IsCechCochain (fun U q => truncate 2 '' twoTermSeries (fun j => {0, j}) U q)
        (fun a => finiteOpen {a}) m c})
      (cechDifferential fun x => truncate 2 (twoTermDifferential 0 x))
      (fun q => truncate 2 '' twoTermSeries (fun j => {0, j}) ⊤ q)
      (fun _ x => truncate 2 (twoTermDifferential 0 x)) cechAugmentation := by
  refine ⟨eq_top_iff.2 fun a _ => Opens.mem_iSup.2 ⟨a, Finset.mem_singleton_self a⟩, fun h => ?_⟩
  have hd (x : ℕ → ℝ × ℝ) : truncate 2 (twoTermDifferential 0 x) = 0 := by
    funext j
    simp [truncate, twoTermDifferential]
  obtain ⟨c, hc, -, y, -, hy⟩ := h.exists_cocycle 0 (truncate 2 (Pi.single 1 (1, 0)))
    ⟨_, single_mem_twoTermSeries _, rfl⟩ (hd _)
  have h1 : cechAugmentation c 1 = 0 := by
    refine finsum_induction (fun g : ℕ → ℝ × ℝ => g 1 = 0) rfl
      (fun g g' hg hg' => by simp [hg, hg']) fun a => ?_
    obtain ⟨x, hx, e⟩ := hc.1 0 fun _ => a
    have ha : ¬((0 : ℕ) = a ∧ 1 = a) := by omega
    have hU : ¬↑({0, 1} : Finset ℕ) ⊆ ((⨅ _ : Fin 1, finiteOpen {a} : Opens ℕ) : Set ℕ) := by
      simpa [finiteOpen, Set.insert_subset_iff] using ha
    rw [← e]
    simpa [truncate] using Prod.ext ((hx 1).1 fun e => hU e.2) ((hx 1).2 fun e => hU e.2)
  simpa [h1, truncate] using congrFun (hy.trans (hd y)) 1

/-- The series with a term of degree one alone, on the whole space alone. -/
def lateSeries (U : Opens ℕ) (q : ℤ) : Set (ℕ → ℝ) :=
  {x | (q ≠ 0 ∨ U ≠ ⊤ → x = 0) ∧ ∀ j ≠ 1, x j = 0}

/-- They do not satisfy descent: the terms of all degrees count. -/
theorem not_satisfiesWeissDescent_late : ¬SatisfiesWeissDescent lateSeries fun _ => 0 := fun h => by
  obtain ⟨c, hc, -, y, -, hy⟩ := (h.isCosheaf 2 ⊤ _ _ isWeissCover_finiteOpen).exists_cocycle 0
    (truncate 2 (Pi.single 1 1)) ⟨_, ⟨by simp, fun j hj => by simp [hj]⟩, rfl⟩
    (funext fun j => by simp [truncate])
  have h1 : cechAugmentation c = 0 := finsum_eq_zero_of_forall_eq_zero fun s => by
    obtain ⟨x, hx, e⟩ := hc.1 0 fun _ => s
    rw [← e, hx.1 (Or.inr fun hs => ?_)]
    · exact funext fun j => by simp [truncate]
    · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
      exact ha (mem_finset_of_mem_iInf.1 (hs.ge (Set.mem_univ a)) 0)
  simpa [h1, truncate] using congrFun hy 1

/-- Finite series do not satisfy descent: infinite sums with one term in each degree exist. -/
theorem not_satisfiesWeissDescent_finite (d : (ℕ → ℝ) → ℕ → ℝ) :
    ¬SatisfiesWeissDescent (fun (_ : Opens ℕ) _ => {x | x.support.Finite}) d := fun h => by
  have := (h.mem_iff ⊤ 0 1).2 fun k => (Set.finite_lt_nat k).subset fun j hj => by
    by_contra hk
    exact hj (if_neg hk)
  exact Set.infinite_univ (this.subset fun j _ => one_ne_zero)

/-- Neither do constant sequences: the terms of a series count separately. -/
theorem not_satisfiesWeissDescent_constant (d : (ℕ → ℝ) → ℕ → ℝ) :
    ¬SatisfiesWeissDescent (fun (_ : Opens ℕ) _ => {x | ∀ j, x j = x 0}) d := fun h => by
  simpa [truncate] using (h.mem_iff ⊤ 0 1).1 (fun _ => rfl) 1 1

/-- The differential does not lower the degree of the terms. -/
theorem not_satisfiesWeissDescent_lower :
    ¬SatisfiesWeissDescent (twoTermSeries fun _ => ∅) fun x j => (0, (x (j + 1)).1) := fun h => by
  simpa [truncate] using congrFun (h.truncate_d ⊤ 0 _ (single_mem_twoTermSeries _) 1) 0

/-! ### Algebras of elements -/

/-- Signs do not matter in the field of two elements. -/
theorem units_smul_eq (u : ℤˣ) (x : ZMod 2) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ x
  · rw [Units.neg_smul, one_smul, ZMod.neg_eq_self_mod_two]

/-- The complex with the field of two elements in every degree and zero differential. -/
def twoComplex : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ where
  X _ := ModuleCat.of (ZMod 2) (ZMod 2)
  d _ _ := 0

/-- The prefactorization algebra with this complex on every open and the product of the field. -/
def twoAlgebra : PrefactorizationAlgebra.{0} (ZMod 2) ℕ where
  obj _ := twoComplex
  extend _ := 𝟙 twoComplex
  extend_refl _ := rfl
  extend_trans _ _ := Category.id_comp _
  mul _ _ _ _ _ _ _ := LinearMap.mul (ZMod 2) (ZMod 2)
  one := (1 : ZMod 2)
  d_mul := by
    intro U V W hU hV h p q r hr a b
    change (0 : ZMod 2) = (0 : ZMod 2) * (show ZMod 2 from b) +
      p.negOnePow • ((show ZMod 2 from a) * (0 : ZMod 2))
    exact ((congrArg₂ (· + ·) (zero_mul (show ZMod 2 from b))
      ((units_smul_eq _ _).trans (mul_zero (show ZMod 2 from a)))).trans
        (add_zero (0 : ZMod 2))).symm
  extend_mul := by intros; rfl
  mul_extend := by intros; rfl
  mul_comm := by
    intro U V W hU hV h p q r hr a b
    change (show ZMod 2 from a) * (show ZMod 2 from b) =
      (p * q).negOnePow • ((show ZMod 2 from b) * (show ZMod 2 from a))
    rw [units_smul_eq, mul_comm]
  mul_assoc := by
    intro U V W S S' T _ _ _ _ _ _ _ _ _ _ _ _ p q r pq qr t _ _ _ a b c
    exact mul_assoc (show ZMod 2 from a) (show ZMod 2 from b) (show ZMod 2 from c)
  one_mul := by
    intro U W hU p a
    exact one_mul (show ZMod 2 from a)

/-- Forgetting all elements is not injective. -/
theorem not_isAlgebraOfElements_zeroMap :
    ¬twoAlgebra.IsAlgebraOfElements (fun _ _ => (0 : _ →ₗ[ZMod 2] ZMod 2)) (fun _ _ => {0}) 0
      (fun _ _ => 0) (fun _ => 0) := by
  intro h
  exact zero_ne_one (α := ZMod 2) (@h.injective ⊥ 0 (0 : ZMod 2) (1 : ZMod 2) rfl)

/-- The elements of an open are exactly the image. -/
theorem not_isAlgebraOfElements_tooMany :
    ¬twoAlgebra.IsAlgebraOfElements (fun _ _ => LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2))
      (fun _ _ => (Set.univ : Set (ZMod 2 × ZMod 2))) (1, 0) (· * ·) (fun _ => 0) := by
  intro h
  obtain ⟨x, e⟩ := (h.range_eq ⊥ 0).ge (Set.mem_univ ((0, 1) : ZMod 2 × ZMod 2))
  exact zero_ne_one (α := ZMod 2) (congrArg Prod.snd e)

/-- The product of the elements is that of the algebra. -/
theorem not_isAlgebraOfElements_zeroProduct :
    ¬twoAlgebra.IsAlgebraOfElements (fun _ _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2))
      (fun _ _ => (Set.univ : Set (ZMod 2))) 1 (fun _ _ => 0) (fun _ => 0) := by
  intro h
  exact one_ne_zero (α := ZMod 2)
    (@h.map_mul ⊥ ⊥ ⊥ le_rfl le_rfl disjoint_bot_left 0 0 0 rfl (1 : ZMod 2) (1 : ZMod 2))

/-- The algebra of submodules is an algebra of elements. -/
theorem isAlgebraOfElements_submoduleData {R : Type} [CommRing R] {X : Type}
    [TopologicalSpace X] (D : PrefactorizationAlgebra.SubmoduleData R X) :
    D.algebra.IsAlgebraOfElements (fun U p => (D.S U p).subtype) (fun U p => (D.S U p : Set D.E))
      D.one (fun a b => D.m a b) D.δ where
  injective _ _ := Subtype.val_injective
  range_eq _ _ := Subtype.range_coe
  map_extend _ _ _ := rfl
  map_d U p a := D.complex_d U p a
  map_mul _ _ _ _ _ _ _ _ _ := rfl
  map_one := rfl

/-- The unit and the elements are those of the algebra. -/
theorem isAlgebraOfElements_unique {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {W : Type} [AddCommGroup W] [Module R W] {F : PrefactorizationAlgebra.{0} R X}
    {e : ∀ U p, (F.obj U).X p →ₗ[R] W} {S S' : Opens X → ℤ → Set W} {o o' : W}
    {m m' : W → W → W} {d d' : W → W} (h : F.IsAlgebraOfElements e S o m d)
    (h' : F.IsAlgebraOfElements e S' o' m' d') : o = o' ∧ S = S' :=
  ⟨h.map_one.symm.trans h'.map_one,
    funext fun U => funext fun p => (h.range_eq U p).symm.trans (h'.range_eq U p)⟩

section Elements

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
  {W : Type} [AddCommGroup W] [Module R W] {F F' : PrefactorizationAlgebra.{0} R X}
  {e : ∀ U p, (F.obj U).X p →ₗ[R] W} {e' : ∀ U p, (F'.obj U).X p →ₗ[R] W}
  {S : Opens X → ℤ → Set W} {o : W} {m : W → W → W} {d : W → W}

/-- Extensions are inclusions as soon as the products and the unit are those of the elements,
since the product with the unit is the extension. -/
theorem map_extend_of_map_mul
    (hmul : ∀ {U U' T : Opens X} (hU : U ≤ T) (hU' : U' ≤ T) (h : Disjoint U U') {p q r : ℤ}
      (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj U').X q),
      e T r (F.mul hU hU' h hr a b) = m (e U p a) (e U' q b))
    (hone : e ⊥ 0 F.one = o) {U T : Opens X} (h : U ≤ T) (p : ℤ) (a : (F.obj U).X p) :
    e T p ((F.extend h).f p a) = e U p a := by
  have h' : ∀ {T : Opens X} (h : U ≤ T), e T p ((F.extend h).f p a) = m o (e U p a) := fun h => by
    rw [← F.one_mul h a, hmul, hone]
  rw [h' h, ← h' le_rfl, F.extend_refl]
  rfl

/-- So the extension maps are injective. -/
theorem extend_injective (hF : F.IsAlgebraOfElements e S o m d) {U T : Opens X} (h : U ≤ T)
    (p : ℤ) : Function.Injective ((F.extend h).f p) := fun a b hab =>
  hF.injective U p (by rw [← hF.map_extend h p a, ← hF.map_extend h p b, hab])

/-- **The elements determine the algebra**: two algebras of the same elements are isomorphic,
compatibly with the maps to them, so that identifying an algebra with its image loses nothing. -/
theorem isAlgebraOfElements_iso (hF : F.IsAlgebraOfElements e S o m d)
    (hF' : F'.IsAlgebraOfElements e' S o m d) :
    ∃ φ : ∀ U p, (F.obj U).X p ≃ₗ[R] (F'.obj U).X p,
      (∀ U p a, e' U p (φ U p a) = e U p a) ∧
      (∀ U p a, φ U (p + 1) ((F.obj U).d p (p + 1) a) = (F'.obj U).d p (p + 1) (φ U p a)) ∧
      (∀ {U T : Opens X} (h : U ≤ T) p a,
        φ T p ((F.extend h).f p a) = (F'.extend h).f p (φ U p a)) ∧
      (∀ {U U' T : Opens X} (hU : U ≤ T) (hU' : U' ≤ T) (h : Disjoint U U') {p q r : ℤ}
        (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj U').X q),
        φ T r (F.mul hU hU' h hr a b) = F'.mul hU hU' h hr (φ U p a) (φ U' q b)) ∧
      φ ⊥ 0 F.one = F'.one := by
  let φ : ∀ U p, (F.obj U).X p ≃ₗ[R] (F'.obj U).X p := fun U p =>
    (LinearEquiv.ofInjective (e U p) (hF.injective U p)).trans
      ((LinearEquiv.ofEq _ _ (SetLike.coe_injective (by
        rw [LinearMap.coe_range, LinearMap.coe_range, hF.range_eq, hF'.range_eq]))).trans
        (LinearEquiv.ofInjective (e' U p) (hF'.injective U p)).symm)
  have hφ : ∀ U p a, e' U p (φ U p a) = e U p a := fun U p a => by
    simp only [φ, LinearEquiv.trans_apply]
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  refine ⟨φ, hφ, fun U p a => hF'.injective _ _ ?_, fun {U T} h p a => hF'.injective _ _ ?_,
    fun {U U' T} hU hU' h p q r hr a b => hF'.injective _ _ ?_, hF'.injective _ _ ?_⟩
  · rw [hφ, hF.map_d, hF'.map_d, hφ]
  · rw [hφ, hF.map_extend, hF'.map_extend, hφ]
  · rw [hφ, hF.map_mul, hF'.map_mul, hφ, hφ]
  · rw [hφ, hF.map_one, hF'.map_one]

end Elements

/-- Two intervals of the line. -/
def twoIntervals : Opens ℝ :=
  ⟨Set.Ioo 0 1 ∪ Set.Ioo 2 3, isOpen_Ioo.union isOpen_Ioo⟩

/-- **The prefactorization algebra of an associative algebra on the line** is no algebra of
elements: its extension from two intervals to the line multiplies, and so is no inclusion. -/
theorem not_isAlgebraOfElements_monoidLine {W : Type} [AddCommGroup W] [Module ℝ W]
    (e : ∀ U p, ((PrefactorizationAlgebra.MonoidLine.algebra ℤˣ).obj U).X p →ₗ[ℝ] W)
    (S : Opens ℝ → ℤ → Set W) (o : W) (m : W → W → W) (d : W → W) :
    ¬(PrefactorizationAlgebra.MonoidLine.algebra ℤˣ).IsAlgebraOfElements e S o m d := by
  intro hF
  classical
  open PrefactorizationAlgebra.MonoidLine in
  let c : Config ℤˣ twoIntervals := ⟨{1 / 2, 5 / 2},
    fun t => if t ∈ ({1 / 2, 5 / 2} : Finset ℝ) then -1 else 1, fun t ht => if_neg ht,
    fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inl ⟨by norm_num, by norm_num⟩
      · exact Or.inr ⟨by norm_num, by norm_num⟩⟩
  open PrefactorizationAlgebra.MonoidLine in
  let c₀ : Config ℤˣ twoIntervals := ⟨∅, fun _ => 1, fun _ _ => rfl, by simp⟩
  open PrefactorizationAlgebra.MonoidLine in
  let v : Config ℤˣ twoIntervals → values ℤˣ twoIntervals 0 := fun c =>
    ⟨Finsupp.single (Quotient.mk _ c) 1, fun h => absurd rfl h⟩
  have hmid : ¬c ≈ c₀ := fun h => by
    have hb : PrefactorizationAlgebra.MonoidLine.Outside twoIntervals ((3 / 2 : ℝ) : EReal) := by
      intro t ht hmem
      rw [EReal.coe_eq_coe_iff.1 ht] at hmem
      rcases hmem with ⟨-, h'⟩ | ⟨h', -⟩ <;> norm_num at h'
    have hbot : PrefactorizationAlgebra.MonoidLine.Outside twoIntervals ⊥ := fun t ht =>
      absurd ht (EReal.coe_ne_bot t)
    have h1 : c.points.filter (fun t : ℝ => (⊥ : EReal) < (t : EReal) ∧
        (t : EReal) < ((3 / 2 : ℝ) : EReal)) = {1 / 2} := by
      ext t
      simp only [c, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, EReal.bot_lt_coe,
        EReal.coe_lt_coe_iff, true_and]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · rfl
        · norm_num at ht
      · rintro rfl
        exact ⟨Or.inl rfl, by norm_num⟩
    have := h ⊥ ((3 / 2 : ℝ) : EReal) hbot hb
    rw [PrefactorizationAlgebra.MonoidLine.Config.value, h1] at this
    simp [PrefactorizationAlgebra.MonoidLine.Config.value, c, c₀,
      PrefactorizationAlgebra.MonoidLine.word, Finset.sort_singleton] at this
  have hext : c.extend (le_top : twoIntervals ≤ ⊤) ≈ c₀.extend le_top := by
    intro a b ha hb
    have key : ∀ a : EReal, PrefactorizationAlgebra.MonoidLine.Outside (⊤ : Opens ℝ) a →
        a = ⊥ ∨ a = ⊤ := fun a ha => by
      induction a using EReal.rec with
      | bot => exact Or.inl rfl
      | top => exact Or.inr rfl
      | coe t => exact absurd trivial (ha t rfl)
    rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl <;>
      simp [PrefactorizationAlgebra.MonoidLine.Config.value,
        PrefactorizationAlgebra.MonoidLine.Config.extend, c, c₀,
        PrefactorizationAlgebra.MonoidLine.word]
    rw [Finset.sort_insert _ (fun t ht => by
      rw [Finset.mem_singleton.1 ht]; norm_num) (by norm_num)]
    norm_num [Finset.sort_singleton]
  have hne : v c ≠ v c₀ := fun h =>
    hmid (Quotient.exact ((Finsupp.single_left_inj one_ne_zero).1 (congrArg Subtype.val h)))
  refine hne (extend_injective hF (le_top : twoIntervals ≤ ⊤) 0 (Subtype.ext ?_))
  show Finsupp.lmapDomain ℝ ℝ _ (v c).1 = Finsupp.lmapDomain ℝ ℝ _ (v c₀).1
  simp only [v, Finsupp.lmapDomain_apply]
  refine Finsupp.mapDomain_single.trans (Eq.trans ?_ Finsupp.mapDomain_single.symm)
  exact congrArg (Finsupp.single · 1) (Quotient.sound hext)

/-- **The linear observables of mechanics on the line**, with differential the derivative, are an
algebra of elements: a scalar and compactly supported functions in degrees zero and one. -/
theorem isAlgebraOfElements_compactFunctions :
    (PrefactorizationAlgebra.CompactFunctions.data 1).algebra.IsAlgebraOfElements
      (fun U p => (PrefactorizationAlgebra.CompactFunctions.values U p).subtype)
      (fun U p => {a | (p ≠ 0 → a.1 = 0 ∧ a.2.1 = 0) ∧ (p ≠ 1 → a.2.2 = 0) ∧
        PrefactorizationAlgebra.CompactFunctions.IsSupportedIn U a.2.1 ∧
        PrefactorizationAlgebra.CompactFunctions.IsSupportedIn U a.2.2})
      (1, 0, 0)
      (fun a b => (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1, a.1 • b.2.2 + b.1 • a.2.2))
      (fun a => (0, 0, PrefactorizationAlgebra.CompactFunctions.slope a.2.1)) := by
  have h := isAlgebraOfElements_submoduleData (PrefactorizationAlgebra.CompactFunctions.data 1)
  refine ⟨h.injective, fun U p => (h.range_eq U p).trans rfl, h.map_extend,
    fun U p a => (h.map_d U p a).trans ?_, fun hU hU' hd _ _ _ hr a b =>
      (h.map_mul hU hU' hd hr a b).trans rfl, h.map_one⟩
  simp [PrefactorizationAlgebra.CompactFunctions.data,
    PrefactorizationAlgebra.CompactFunctions.differential]
  rfl

open BVTheory BVTheory.ObservablesTests in
/-- **The observables of the massive scalar on the line** form an algebra of elements: the
evaluation at a point is an element of exactly the opens around the point, and the product of
evaluations at points of disjoint opens is their product as observables. -/
theorem exists_isAlgebraOfElements_lineObservables :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ (FunctionalTests.Space 1))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet lineTheory.bundle),
      F.IsAlgebraOfElements e lineTheory.observables (observableOne lineTheory.bundle)
          observableMul lineTheory.ceDifferential ∧
        (∀ x U, evalJet x ∈ Set.range (e U 0) ↔ x ∈ U) ∧
        ∀ {U U' T : Opens (FunctionalTests.Space 1)} (hU : U ≤ T) (hU' : U' ≤ T)
          (h : Disjoint U U') x y, x ∈ U → y ∈ U' →
          ∃ a b, e U 0 a = evalJet x ∧ e U' 0 b = evalJet y ∧
            e T 0 (F.mul hU hU' h (zero_add 0) a b) = observableMul (evalJet x) (evalJet y) := by
  obtain ⟨F, e, hF, -⟩ := lineTheory.exists_isAlgebraOfElements_observables
  refine ⟨F, e, hF, fun x U => ?_, fun {U U' T} hU hU' h x y hx hy => ?_⟩
  · rw [hF.range_eq]
    exact evalJet_mem_observables_iff x U
  · obtain ⟨a, ha⟩ := (hF.range_eq U 0).ge ((evalJet_mem_observables_iff x U).2 hx)
    obtain ⟨b, hb⟩ := (hF.range_eq U' 0).ge ((evalJet_mem_observables_iff y U').2 hy)
    refine ⟨a, b, ha, hb, (hF.map_mul hU hU' h (zero_add 0) a b).trans ?_⟩
    rw [ha, hb]
    rfl

open BVTheory BVTheory.ObservablesTests in
/-- The observables of the massive scalar on the line satisfy descent for Weiss covers. -/
theorem satisfiesWeissDescent_lineObservables :
    SatisfiesWeissDescent lineTheory.observables lineTheory.ceDifferential :=
  lineTheory.observables_satisfiesWeissDescent

end

end WeissDescentTests

/-! ### The cosheaf condition without derived functors -/

namespace Supplements.WeissDescentSanity

open TopologicalSpace WeissDescent WeissDescentTests DirectSum CategoryTheory

noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- The map `⨁ F (V i) → F U` of a family of open subsets of `U`. -/
def sumMap (F : Opens X ⥤ AddCommGrpCat.{0}) {ι : Type} [DecidableEq ι] {U : Opens X}
    {V : ι → Opens X} (hV : ∀ i, V i ≤ U) : (⨁ i, F.obj (V i)) →+ F.obj U :=
  DirectSum.toAddMonoid fun i => (F.map (homOfLE (hV i))).hom

/-- The map `⨁ F (V i ∩ V j) → ⨁ F (V i)`, over the pairs with `i ≠ j`: the image in `F (V i)` minus
the image in `F (V j)`. -/
def pairMap (F : Opens X ⥤ AddCommGrpCat.{0}) {ι : Type} [DecidableEq ι] (V : ι → Opens X) :
    (⨁ ij : {ij : ι × ι // ij.1 ≠ ij.2}, F.obj (V ij.1.1 ⊓ V ij.1.2)) →+ ⨁ i, F.obj (V i) :=
  DirectSum.toAddMonoid fun ij =>
    (DirectSum.of (fun i => F.obj (V i)) ij.1.1).comp (F.map (homOfLE inf_le_left)).hom -
      (DirectSum.of (fun i => F.obj (V i)) ij.1.2).comp (F.map (homOfLE inf_le_right)).hom

/-- A functor `F` from the open sets to abelian groups is a cosheaf for Weiss covers, without
derived functors: for every Weiss cover of an open `U` the sequence
`⨁ F (V i ∩ V j) → ⨁ F (V i) → F U → 0` is exact on the right and in the middle. -/
def IsUnderivedCosheaf (F : Opens X ⥤ AddCommGrpCat.{0}) : Prop :=
  ∀ (U : Opens X) (ι : Type) (_ : DecidableEq ι) (V : ι → Opens X) (hV : U.IsWeissCover V),
    Function.Surjective (sumMap F hV.1) ∧ Function.Exact (pairMap F V) (sumMap F hV.1)

theorem map_map_homOfLE (F : Opens X ⥤ AddCommGrpCat.{0}) {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W)
    (x : F.obj U) : (F.map (homOfLE h')).hom ((F.map (homOfLE h)).hom x) =
      (F.map (homOfLE (h.trans h'))).hom x := by
  rw [← homOfLE_comp h h', F.map_comp]
  rfl

theorem sumMap_pairMap (F : Opens X ⥤ AddCommGrpCat.{0}) {ι : Type} [DecidableEq ι]
    {U : Opens X} {V : ι → Opens X} (hV : ∀ i, V i ≤ U)
    (y : ⨁ ij : {ij : ι × ι // ij.1 ≠ ij.2}, F.obj (V ij.1.1 ⊓ V ij.1.2)) :
    sumMap F hV (pairMap F V y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of ij a => simp [sumMap, pairMap, map_map_homOfLE]
  | add y y' h h' => rw [map_add, map_add, h, h', add_zero]

theorem of_apply_eq_ite {A ι : Type} [AddCommGroup A] [DecidableEq ι]
    {F : Opens X ⥤ AddCommGrpCat.{0}} (π : ∀ U, A →+ F.obj U) (V : ι → Opens X) (k j : ι) (a : A) :
    (DirectSum.of (fun i => F.obj (V i)) k (π (V k) a)) j = π (V j) (if k = j then a else 0) := by
  obtain rfl | h := eq_or_ne k j
  · simp
  · rw [if_neg h, map_zero, DirectSum.of_eq_of_ne _ _ _ h.symm]

theorem exists_pairMap_apply {A ι : Type} [AddCommGroup A] [DecidableEq ι]
    {F : Opens X ⥤ AddCommGrpCat.{0}} (π : ∀ U, A →+ F.obj U) {V : ι → Opens X} (B : ι × ι →₀ A)
    (hB : ∀ ij, ∀ W, ∀ h : V ij.1 ⊓ V ij.2 ≤ W,
      (F.map (homOfLE h)).hom (π (V ij.1 ⊓ V ij.2) (B ij)) = π W (B ij)) :
    ∃ y, ∀ j, pairMap F V y j =
      π (V j) (B.mapDomain Prod.fst j - B.mapDomain Prod.snd j) := by
  refine ⟨∑ ij ∈ B.support, if h : ij.1 ≠ ij.2 then DirectSum.of
    (fun ij : {ij : ι × ι // ij.1 ≠ ij.2} => F.obj (V ij.1.1 ⊓ V ij.1.2)) ⟨ij, h⟩
      (π (V ij.1 ⊓ V ij.2) (B ij)) else 0, fun j => ?_⟩
  rw [map_sum, DFinsupp.finsetSum_apply, Finsupp.mapDomain, Finsupp.mapDomain, Finsupp.sum,
    Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib,
    map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases h : ij.1 = ij.2
  · simp [h]
  · rw [dif_pos h, pairMap, DirectSum.toAddMonoid_of, AddMonoidHom.sub_apply, DFinsupp.sub_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hB ij _ inf_le_left, hB ij _ inf_le_right,
      of_apply_eq_ite, of_apply_eq_ite, Finsupp.single_apply, Finsupp.single_apply, map_sub]

/-- The cosheaf condition holds if `F` is the cohomology in degree zero of a cosheaf of complexes
of elements, in degrees zero and less. -/
theorem isUnderivedCosheaf_of_isCosheaf {A : Type} [AddCommGroup A] {S : Opens X → ℤ → Set A}
    {d : A → A} (h : IsCosheaf S d) (hS : ∀ U q, 0 < q → S U q = {0})
    {F : Opens X ⥤ AddCommGrpCat.{0}} {π : ∀ U, A →+ F.obj U}
    (hπ : ∀ {U V : Opens X} (hUV : U ≤ V), ∀ x ∈ S U 0, (F.map (homOfLE hUV)).hom (π U x) = π V x)
    (hsurj : ∀ (U : Opens X) (y : F.obj U), ∃ x ∈ S U 0, π U x = y)
    (hker : ∀ (U : Opens X), ∀ x ∈ S U 0, π U x = 0 ↔ ∃ y ∈ S U (-1), d y = x) :
    IsUnderivedCosheaf F := by
  intro U ι _ V hV
  have hd0 (W : Opens X) (x : A) (hx : x ∈ S W 0) : d x = 0 :=
    (hS W (0 + 1) (by norm_num)).subset ((isComplexOn_of_isCosheaf h W).d_mem 0 x hx)
  have hπd (W : Opens X) (z : A) (hz : z ∈ S W (-1)) : π W (d z) = 0 :=
    (hker W _ ((isComplexOn_of_isCosheaf h W).d_mem (-1) z hz)).2 ⟨z, hz, rfl⟩
  have hone : ∀ i : Fin 1 → ι, i = fun _ => i 0 := fun i => funext fun k => by rw [Fin.eq_zero k]
  refine ⟨fun y => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj U y
    obtain ⟨c, hc, -, z, hz, he⟩ := (h U ι V hV).exists_cocycle 0 x hx (hd0 U x hx)
    have hfin := finite_single hc
    have hmem (j : ι) : (c 0 fun _ => j) ∈ S (V j) 0 := by
      have hj := hc.1 0 fun _ => j
      simp only [ciInf_const, Nat.cast_zero, add_zero] at hj
      exact hj
    refine ⟨∑ j ∈ hfin.toFinset, DirectSum.of (fun i => F.obj (V i)) j
      (π (V j) (c 0 fun _ => j)), ?_⟩
    have h1 : x = cechAugmentation c - d z := by rw [← he, sub_sub_cancel]
    rw [h1, map_sub, hπd U z hz, sub_zero, map_sum]
    simp only [sumMap, DirectSum.toAddMonoid_of, hπ (hV.1 _) _ (hmem _)]
    rw [← map_sum]
    exact congrArg (π U) (finsum_eq_sum_of_support_subset _ fun j hj => by simpa using hj).symm
  · -- lift the family to elements
    have hlift (i : ι) : ∃ a ∈ S (V i) 0, π (V i) a = x i ∧ (x i = 0 → a = 0) := by
      by_cases hi : x i = 0
      · exact ⟨0, (isComplexOn_of_isCosheaf h _).zero_mem 0, by rw [map_zero, hi], fun _ => rfl⟩
      · obtain ⟨a, ha, e⟩ := hsurj (V i) (x i)
        exact ⟨a, ha, e, fun h => absurd h hi⟩
    choose a ha hax ha0 using hlift
    have hfin : {i | a i ≠ 0}.Finite := (DFinsupp.finite_support x).subset fun i hi h0 =>
      hi (ha0 i h0)
    let c : CechFamily A ι := fun p i => if p = 0 then a (i 0) else 0
    have hC : IsCechCochain S V 0 c := by
      refine ⟨fun p i => ?_, ?_⟩
      · rcases p with _ | p
        · rw [hone i]
          simpa [c] using ha (i 0)
        · simpa [c] using (isComplexOn_of_isCosheaf h _).zero_mem _
      · refine (hfin.image fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι)).subset ?_
        rintro ⟨_ | p, i⟩ hσ
        · exact ⟨i 0, by simpa [c] using hσ, congrArg (Sigma.mk 0) (hone i).symm⟩
        · simp [c] at hσ
    have hdC : cechDifferential d 0 c = 0 := by
      funext p i
      have h0 : d (c p i) = 0 := by
        rcases p with _ | p
        · exact hd0 _ _ (ha (i 0))
        · exact hd0 U 0 ((isComplexOn_of_isCosheaf h U).zero_mem 0)
      simp [cechDifferential, h0, c]
    have hsum : cechAugmentation c = ∑ j ∈ hfin.toFinset, a j :=
      finsum_eq_sum_of_support_subset _ fun j hj => by simpa [c] using hj
    have hx' : x = ∑ j ∈ hfin.toFinset, DirectSum.of (fun i => F.obj (V i)) j (π (V j) (a j)) := by
      refine DFinsupp.ext fun i => ?_
      rw [DFinsupp.finsetSum_apply]
      simp only [of_apply_eq_ite π V]
      rw [← map_sum, Finset.sum_ite_eq', ← hax]
      split_ifs with hi
      · rfl
      · exact congrArg _ (by simpa using hi)
    have hπc : π U (cechAugmentation c) = 0 := by
      rw [hsum, map_sum, ← hx, hx', map_sum]
      simp only [sumMap, DirectSum.toAddMonoid_of, hπ (hV.1 _) _ (ha _)]
    obtain ⟨z, hz, hzc⟩ := (hker U _ ((h U ι V hV).map_mem 0 c hC)).1 hπc
    obtain ⟨b, hb, he⟩ := (h U ι V hV).exists_primitive 0 c hC hdC z hz hzc.symm
    have hbfin : (Function.support fun ij : ι × ι => b 1 ![ij.1, ij.2]).Finite :=
      hb.2.preimage (f := fun ij : ι × ι => (⟨1, ![ij.1, ij.2]⟩ : Σ p : ℕ, Fin (p + 1) → ι))
        fun x _ y _ e => Prod.ext (congrFun (eq_of_heq (Sigma.mk.inj e).2) 0)
          (congrFun (eq_of_heq (Sigma.mk.inj e).2) 1)
    have hmem (i j : ι) : b 1 ![i, j] ∈ S (V i ⊓ V j) 0 := by
      have hij := hb.1 1 ![i, j]
      rw [show (⨅ k, V (![i, j] k)) = V i ⊓ V j from le_antisymm
        (le_inf (iInf_le (fun k => V (![i, j] k)) 0) (iInf_le (fun k => V (![i, j] k)) 1))
        (le_iInf fun k => by fin_cases k <;> simp)] at hij
      exact hij
    obtain ⟨y, hy⟩ := exists_pairMap_apply π (V := V) (Finsupp.ofSupportFinite _ hbfin)
      fun ij W hW => hπ hW _ (hmem ij.1 ij.2)
    refine ⟨y, DFinsupp.ext fun j => (hy j).trans ?_⟩
    have e0 : ∀ i : ι, Fin.insertNth (0 : Fin 2) i (fun _ : Fin 1 => j) = ![i, j] := fun i => by
      funext t; fin_cases t <;> rfl
    have e1 : ∀ i : ι, Fin.insertNth (1 : Fin 2) i (fun _ : Fin 1 => j) = ![j, i] := fun i => by
      funext t; fin_cases t <;> rfl
    have hj : d (b 0 fun _ => j) + ((0 : ℤ) - 1).negOnePow • ∑ r : Fin 2, (r : ℤ).negOnePow •
        ∑ᶠ k, b 1 (Fin.insertNth r k fun _ : Fin 1 => j) = a j :=
      congrFun (congrFun he 0) fun _ => j
    rw [Fin.sum_univ_two] at hj
    have hj' : d (b 0 fun _ => j) + (-∑ᶠ k, b 1 ![k, j] + ∑ᶠ k, b 1 ![j, k]) = a j := by
      simpa [e0, e1] using hj
    have hbj : (b 0 fun _ => j) ∈ S (V j) (-1) := by
      have hj := hb.1 0 fun _ => j
      simp only [ciInf_const, Nat.cast_zero, add_zero, zero_sub] at hj
      exact hj
    rw [mapDomain_apply_eq_finsum _ (g := fun k => (j, k)) (Prod.mk_right_injective j)
        fun a => ⟨fun h => ⟨a.2, Prod.ext h.symm rfl⟩, by rintro ⟨k, rfl⟩; rfl⟩,
      mapDomain_apply_eq_finsum _ (g := fun k => (k, j)) (Prod.mk_left_injective j)
        fun a => ⟨fun h => ⟨a.1, Prod.ext rfl h.symm⟩, by rintro ⟨k, rfl⟩; rfl⟩,
      ← hax, ← hj', map_add, hπd _ _ hbj, zero_add, ← sub_eq_neg_add]
    rfl
  · rintro ⟨y, rfl⟩
    exact sumMap_pairMap F hV.1 y

open Classical in
/-- The sum of elements of `F` on all open sets, extended to `U` from those inside `U`. -/
def sumInside (F : Opens X ⥤ AddCommGrpCat.{0}) (U : Opens X) : (⨁ W, F.obj W) →+ F.obj U :=
  DirectSum.toAddMonoid fun W => if h : W ≤ U then (F.map (homOfLE h)).hom else 0

/-- The formal sums of elements of `F` on open subsets of `U`. -/
def generators (F : Opens X ⥤ AddCommGrpCat.{0}) (U : Opens X) : AddSubgroup (⨁ W, F.obj W) where
  carrier := {g | ∀ W, ¬W ≤ U → g W = 0}
  zero_mem' _ _ := rfl
  add_mem' hg hg' W hW := by rw [DirectSum.add_apply, hg W hW, hg' W hW, add_zero]
  neg_mem' hg W hW := by rw [DFinsupp.neg_apply, hg W hW, neg_zero]

/-- The complex of **generators and relations** of `F` on `U`: the formal sums of elements on open
subsets of `U` in degree zero, and in degree `-1` those among them whose sum in `F U` is zero. -/
def presentation (F : Opens X ⥤ AddCommGrpCat.{0}) (U : Opens X) (q : ℤ) :
    Set ((⨁ W, F.obj W) × ⨁ W, F.obj W) :=
  {x | (x.1 ∈ generators F U ∧ sumInside F U x.1 = 0 ∧ (q ≠ -1 → x.1 = 0)) ∧
    x.2 ∈ generators F U ∧ (q ≠ 0 → x.2 = 0)}

open Classical in
theorem sumInside_of (F : Opens X ⥤ AddCommGrpCat.{0}) {U W : Opens X} (h : W ≤ U) (a : F.obj W) :
    sumInside F U (DirectSum.of (fun W => F.obj W) W a) = (F.map (homOfLE h)).hom a := by
  rw [sumInside, DirectSum.toAddMonoid_of, dif_pos h]

theorem map_sumInside (F : Opens X ⥤ AddCommGrpCat.{0}) {U V : Opens X} (hUV : U ≤ V)
    {g : ⨁ W, F.obj W} (hg : g ∈ generators F U) :
    (F.map (homOfLE hUV)).hom (sumInside F U g) = sumInside F V g := by
  classical
  rw [← DirectSum.sum_support_of g, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hWU : W ≤ U := by
    by_contra h
    exact DFinsupp.mem_support_iff.1 hW (hg W h)
  rw [sumInside_of F hWU, sumInside_of F (hWU.trans hUV), map_map_homOfLE]

/-- **Generators and relations compute `F`**: the maps from relations to generators on `U` and from
generators to `F U` form a short exact sequence, which is natural in `U`. -/
theorem presentation_exact (F : Opens X ⥤ AddCommGrpCat.{0}) (U : Opens X) :
    (∀ y : F.obj U, ∃ g, (0, g) ∈ presentation F U 0 ∧ sumInside F U g = y) ∧
      ∀ g, (0, g) ∈ presentation F U 0 →
        (sumInside F U g = 0 ↔ (g, 0) ∈ presentation F U (-1)) := by
  classical
  refine ⟨fun y => ⟨DirectSum.of (fun W => F.obj W) U y, ⟨⟨zero_mem _, map_zero _, fun _ => rfl⟩,
    fun W hW => DirectSum.of_eq_of_ne _ _ _ fun h => hW h.le, fun h => absurd rfl h⟩, ?_⟩,
    fun g hg => ⟨fun h => ⟨⟨hg.2.1, h, fun h => absurd rfl h⟩, zero_mem _, fun _ => rfl⟩,
      fun h => h.1.2.1⟩⟩
  rw [sumInside_of F le_rfl]
  exact ConcreteCategory.congr_hom (F.map_id U) y

/-- **Values with any maps.**  Let `F` be a functor from the open sets to abelian groups, whose maps
need not be injective.  If its complexes of generators and relations satisfy descent, then `F`
satisfies the cosheaf condition for Weiss covers. -/
theorem isUnderivedCosheaf_of_presentation (F : Opens X ⥤ AddCommGrpCat.{0})
    (h : SatisfiesWeissDescent (P := fun _ => (⨁ W, F.obj W) × ⨁ W, F.obj W)
      (fun U q => {x | x 0 ∈ presentation F U q ∧ ∀ j ≠ 0, x j = 0})
      (fun x => Pi.single 0 (0, (x 0).1))) : IsUnderivedCosheaf F := by
  have hS : IsCosheaf (presentation F) fun x => (0, x.1) := by
    refine (satisfiesWeissDescent_single_iff (P := fun _ => (⨁ W, F.obj W) × ⨁ W, F.obj W)).1 ?_
    convert h using 1
    funext U q
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by simpa using ha, fun j hj => by simp [hj]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨x 0, h1, funext fun j => ?_⟩
      rcases j with _ | j
      · simp
      · simp [h2 (j + 1)]
  refine isUnderivedCosheaf_of_isCosheaf hS (fun U q hq => ?_)
    (π := fun U => (sumInside F U).comp (AddMonoidHom.snd _ _)) (fun hUV x hx => ?_)
    (fun U y => ?_) fun U x hx => ?_
  · ext x
    refine ⟨fun hx => Prod.ext (hx.1.2.2 (by omega)) (hx.2.2 (by omega)), ?_⟩
    rintro rfl
    exact ⟨⟨zero_mem _, map_zero _, fun _ => rfl⟩, zero_mem _, fun _ => rfl⟩
  · exact map_sumInside F hUV hx.2.1
  · obtain ⟨g, hg, e⟩ := (presentation_exact F U).1 y
    exact ⟨_, hg, e⟩
  · obtain ⟨x₁, x₂⟩ := x
    obtain rfl : x₁ = 0 := hx.1.2.2 (by omega)
    refine ((presentation_exact F U).2 x₂ hx).trans ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨⟨y₁, y₂⟩, hy, e⟩
    obtain rfl : y₁ = x₂ := congrArg Prod.snd e
    obtain rfl : y₂ = 0 := hy.2.2 (by omega)
    exact hy

/-- **The cosheaf sequence of series.**  For series in degree zero alone that satisfy descent, the
sequence `⨁ S (V i ∩ V j) → ⨁ S (V i) → S U → 0` of a Weiss cover of `U` is exact up to terms of
degree `k` and more. -/
theorem exact_of_satisfiesWeissDescent {P : ℕ → Type} [∀ j, AddCommGroup (P j)]
    {S : Opens X → ℤ → Set (∀ j, P j)} {d : (∀ j, P j) → ∀ j, P j} (h : SatisfiesWeissDescent S d)
    (h0 : ∀ U q, q ≠ 0 → S U q = {0}) {ι : Type} {U : Opens X} {V : ι → Opens X}
    (hV : U.IsWeissCover V) (k : ℕ) :
    (∀ x ∈ S U 0, ∃ c : ι →₀ ∀ j, P j, (∀ i, c i ∈ S (V i) 0) ∧
        (c.sum fun _ a => a) = truncate k x) ∧
      ∀ c : ι →₀ ∀ j, P j, (∀ i, c i ∈ S (V i) 0 ∧ truncate k (c i) = c i) →
        ((c.sum fun _ a => a) = 0 ↔ ∃ b : ι × ι →₀ ∀ j, P j, (∀ i j, b (i, j) ∈ S (V i ⊓ V j) 0) ∧
          b.mapDomain Prod.fst - b.mapDomain Prod.snd = c) := by
  have h0' (U : Opens X) (q : ℤ) (hq : q ≠ 0) : truncate k '' S U q = {0} := by
    rw [h0 U q hq, Set.image_singleton]
    exact congrArg _ (funext fun j => ite_self _)
  obtain ⟨h1, h2⟩ := exact_of_isCosheaf (h.isCosheaf k) h0' hV
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, e⟩ := h1 _ ⟨x, hx, rfl⟩
    exact ⟨c, fun i => truncate_mem h (hc i), e⟩
  · refine ⟨fun hsum => ?_, ?_⟩
    · obtain ⟨b, hb, e⟩ := (h2 c fun i => ⟨c i, (hc i).1, (hc i).2⟩).1 hsum
      exact ⟨b, fun i j => truncate_mem h (hb i j), e⟩
    · rintro ⟨b, -, rfl⟩
      rw [Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_mapDomain_index (fun _ => rfl)
        fun _ _ _ => rfl, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, sub_self]

/-- The homogeneous polynomials of degree `j` in the values of a function at points of `U`. -/
def pointPolynomials (U : Opens X) (j : ℕ) : AddSubgroup (MvPolynomial X ℝ) :=
  ((MvPolynomial.supported ℝ (U : Set X)).toSubmodule ⊓
    MvPolynomial.homogeneousSubmodule X ℝ j).toAddSubgroup

theorem mem_pointPolynomials {U : Opens X} {j : ℕ} {f : MvPolynomial X ℝ} :
    f ∈ pointPolynomials U j ↔ (f.vars : Set X) ⊆ U ∧ f.IsHomogeneous j :=
  and_congr_left' MvPolynomial.mem_supported

/-- **Power series in the values of a function**, in degree zero: those whose terms depend on the
values at finitely many points of `U` satisfy descent. -/
theorem satisfiesWeissDescent_pointPolynomials :
    SatisfiesWeissDescent (P := fun _ => MvPolynomial X ℝ)
      (fun U q => {f | ∀ j, f j ∈ if q = 0 then pointPolynomials U j else ⊥}) fun _ => 0 := by
  have hmono {U V : Opens X} (h : U ≤ V) (q : ℤ) (j : ℕ) :
      (if q = 0 then pointPolynomials U j else ⊥) ≤ if q = 0 then pointPolynomials V j else ⊥ := by
    split_ifs
    · exact fun f hf => mem_pointPolynomials.2
        ⟨(mem_pointPolynomials.1 hf).1.trans h, (mem_pointPolynomials.1 hf).2⟩
    · exact le_rfl
  refine satisfiesWeissDescent_of_finite
    (T := fun U q j => if q = 0 then pointPolynomials U j else ⊥) (dep := fun _ => ∅)
    ⟨hmono, fun j => ⟨0, fun U q hq => if_neg hq.ne'⟩, fun U q f _ j => zero_mem _,
      fun _ _ _ _ _ _ => (add_zero _).symm, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    (fun a b hb => absurd hb (Finset.notMem_empty b)) fun U q j f hf => ?_
  split_ifs at hf with hq
  · obtain ⟨h1, h2⟩ := mem_pointPolynomials.1 hf
    exact ⟨f.vars, h1, fun V hV => by
      rw [if_pos hq]
      exact mem_pointPolynomials.2 ⟨Set.subset_inter hV h1, h2⟩⟩
  · exact ⟨∅, by simp, fun V _ => by rwa [if_neg hq]⟩

end

end Supplements.WeissDescentSanity
