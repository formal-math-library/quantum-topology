/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
/-
Tests for Thom classes.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Multiplicative.Sanity
import Canon.AlgebraicTopology.Spectrum.Thom.DifferenceClass
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity

/-!
# Tests for `TopPair.MultiplicativeCohomologyTheory.IsThomClass`

* The groups `A*(E, E₀)` are a module over `A*(B)`: `thomHom_one` and `thomHom_absMul`.
* The difference class: for a Thom class `u` every class of the same degree is `du` for exactly one
  `d` in `A⁰(B)` (`IsThomClass.existsUnique_eq`), and the Thom classes are the classes `du` for the
  units `d` (`IsThomClass.isThomClass_iff`).
* The trivial line bundle over any space has a Thom class in every multiplicative cohomology theory
  (`exists_isThomClass_trivial`): the suspension isomorphism.  It is the image under the connecting
  homomorphism of the class on the nonzero vectors that is `1` on the positive and `0` on the
  negative ones.
* Over a space that is not empty `0` is no Thom class in integral singular cohomology
  (`not_isThomClass_zero`), nor is twice a Thom class (`IsThomClass.not_isThomClass_two_nsmul`).
-/

namespace TopPair.MultiplicativeCohomologyTheory

open CategoryTheory Opposite Bundle

universe u

/-! ### The module of the relative classes -/

section Module

variable (T : MultiplicativeCohomologyTheory.{u}) {B : Type u} [TopologicalSpace B] {F : Type u}
  [NormedAddCommGroup F] {E : B → Type u} [∀ b, AddCommGroup (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- The product of the unit of `A⁰(B)` with a class of the pair `(E, E₀)` is this class. -/
theorem thomHom_one {n : ℤ} (u : (T.A n).obj (op (thomPair F E))) :
    T.thomHom F E (zero_add n) u (T.one (TopCat.of B)) = u :=
  (congrArg (fun x => T.mul (.inr (.inl rfl)) (Set.empty_union _) (zero_add n) x u)
    (T.map_one _ _)).trans (T.one_mul _ _ _ u)

/-- Associativity: `(xy)u = x(yu)` for `x` and `y` in `A*(B)` and a class `u` of `(E, E₀)`. -/
theorem thomHom_absMul {k l n kl ln m : ℤ} (h₁ : k + l = kl) (h₂ : kl + n = m) (h₃ : l + n = ln)
    (h₄ : k + ln = m) (x : (T.A k).obj (op (ofSubset (∅ : Set (TopCat.of B)))))
    (y : (T.A l).obj (op (ofSubset (∅ : Set (TopCat.of B)))))
    (u : (T.A n).obj (op (thomPair F E))) :
    T.thomHom F E h₂ u (T.absMul h₁ x y) = T.thomHom F E h₄ (T.thomHom F E h₃ u y) x :=
  (congrArg (fun z => T.mul (.inr (.inl rfl)) (Set.empty_union _) h₂ z u)
    (T.absMap_absMul _ h₁ x y)).trans (T.mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The product is additive in the class: `x(cu) = c(xu)` for a number `c`. -/
theorem thomHom_nsmul {k n m : ℤ} (h : k + n = m) (c : ℕ) (u : (T.A n).obj (op (thomPair F E)))
    (x : (T.A k).obj (op (ofSubset (∅ : Set (TopCat.of B))))) :
    T.thomHom F E h (c • u) x = c • T.thomHom F E h u x :=
  map_nsmul (T.mul _ _ h _) c u

end Module

/-! ### The difference class -/

section Difference

variable {T : MultiplicativeCohomologyTheory.{u}} {B : Type u} [TopologicalSpace B] {F : Type u}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type u} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] [FiniteDimensional ℝ F] {n : ℤ}
  {u : (T.A n).obj (op (thomPair F E))}

/-- The difference class: for a Thom class `u` every class `v` of the same degree is `du` for
exactly one `d` in `A⁰(B)`. -/
theorem IsThomClass.existsUnique_eq (hu : T.IsThomClass F E u)
    (v : (T.A n).obj (op (thomPair F E))) :
    ∃! d, T.thomHom F E (zero_add n) u d = v :=
  (hu.2 (zero_add n)).existsUnique v

/-- The Thom classes are the multiples of one Thom class by the units of the ring `A⁰(B)`. -/
theorem IsThomClass.isThomClass_iff (hu : T.IsThomClass F E u)
    (v : (T.A n).obj (op (thomPair F E))) :
    T.IsThomClass F E v ↔ ∃ d d', T.absMul (zero_add 0) d' d = T.one (TopCat.of B) ∧
      v = T.thomHom F E (zero_add n) u d := by
  constructor
  · intro hv
    obtain ⟨d, hd⟩ := (hu.2 (zero_add n)).2 v
    obtain ⟨d', hd'⟩ := (hv.2 (zero_add n)).2 u
    refine ⟨d, d', (hu.2 (zero_add n)).1 ?_, hd.symm⟩
    rw [T.thomHom_absMul (zero_add 0) (zero_add n) (zero_add n) (zero_add n), hd, hd',
      T.thomHom_one]
  · rintro ⟨d, d', hd, rfl⟩
    have hd₂ : T.absMul (zero_add 0) d d' = T.one (TopCat.of B) := by
      let := T.commRing (TopCat.of B)
      exact (_root_.mul_comm d d').trans hd
    refine ⟨hu.1, fun k m h => ?_⟩
    have e : ∀ x, T.thomHom F E h (T.thomHom F E (zero_add n) u d) x =
        T.thomHom F E h u (T.absMul (add_zero k) x d) := fun x =>
      (T.thomHom_absMul (add_zero k) h (zero_add n) h x d u).symm
    have key : ∀ {a b} (_ : T.absMul (zero_add 0) a b = T.one (TopCat.of B)) x,
        T.absMul (add_zero k) (T.absMul (add_zero k) x a) b = x := fun hab x => by
      rw [T.absMul_assoc (add_zero k) (add_zero k) (zero_add 0) (add_zero k), hab, T.absMul_one]
    refine ⟨fun x y hxy => ?_, fun w => ?_⟩
    · have hxy' := (hu.2 h).1 ((e x).symm.trans (hxy.trans (e y)))
      rw [← key hd₂ x, hxy', key hd₂ y]
    · obtain ⟨x, hx⟩ := (hu.2 h).2 w
      exact ⟨T.absMul (add_zero k) x d', (e _).trans (by rw [key hd, hx])⟩

end Difference

/-! ### Classes on spaces -/

section Absolute

variable (T : MultiplicativeCohomologyTheory.{u})

/-- A composite induces the composite of the induced maps. -/
theorem absMap_comp {X'' X' X : TopCat.{u}} (g : X'' ⟶ X') (f : X' ⟶ X) (n : ℤ)
    (a : (T.A n).obj (op (ofSubset (∅ : Set X)))) :
    T.absMap (g ≫ f) n a = T.absMap g n (T.absMap f n a) := by
  have e : subsetMap (g ≫ f) (Set.mapsTo_empty (g ≫ f) ∅) =
      subsetMap g (Set.mapsTo_empty g ∅) ≫ subsetMap f (Set.mapsTo_empty f ∅) :=
    subsetMap_comp g f _ _ _
  exact congrArg (fun q => q.hom a)
    ((congrArg (fun q => (T.A n).map q.op) e).trans ((T.A n).map_comp _ _))

/-- The groups of the two pairs `(X, ∅)` are isomorphic. -/
noncomputable def absEquiv (n : ℤ) (X : TopCat.{u}) :
    (T.A n).obj (op (incl.obj X)) ≃+ (T.A n).obj (op (ofSubset (∅ : Set X))) :=
  ((T.A n).mapIso (emptyIso X).op).addCommGroupIsoToAddEquiv

/-- These isomorphisms are natural. -/
theorem absMap_absEquiv {X' X : TopCat.{u}} (f : X' ⟶ X) (n : ℤ)
    (a : (T.A n).obj (op (incl.obj X))) :
    T.absMap f n (T.absEquiv n X a) = T.absEquiv n X' (((T.A n).map (incl.map f).op).hom a) := by
  have e : subsetMap f (Set.mapsTo_empty f ∅) ≫ (emptyIso X).hom =
      (emptyIso X').hom ≫ incl.map f := by
    ext y
    · exact y.2.elim
    · rfl
  exact congrArg (fun q => q.hom a) (((T.A n).map_comp _ _).symm.trans
    ((congrArg (fun q => (T.A n).map q.op) e).trans ((T.A n).map_comp _ _)))

/-- A weak homotopy equivalence induces bijections. -/
theorem bijective_absMap {X' X : TopCat.{u}} (f : X' ⟶ X) (hf : f.hom.IsWeakHomotopyEquiv)
    (n : ℤ) : Function.Bijective (T.absMap f n) := by
  have h := (ConcreteCategory.isIso_iff_bijective _).1 (T.weakEquiv n f hf)
  have e : ⇑(T.absMap f n) = T.absEquiv n X' ∘ ((T.A n).map (incl.map f).op).hom ∘
      (T.absEquiv n X).symm := funext fun a => by
    obtain ⟨b, rfl⟩ := (T.absEquiv n X).surjective a
    simp [absMap_absEquiv]
  rw [e]
  exact (T.absEquiv n X').bijective.comp (h.comp (T.absEquiv n X).symm.bijective)

end Absolute

/-! ### The trivial line bundle -/

section Line

variable (T : MultiplicativeCohomologyTheory.{0})

section Parts

variable {Y : TopCat.{0}} (c : C(Y, Bool))

/-- The part of the space `Y` on which the function `c` has the value `b`. -/
def part (b : Bool) : TopCat.{0} :=
  TopCat.of {y : Y // c y = b}

/-- The inclusion of a part. -/
def partIncl (b : Bool) : part c b ⟶ Y :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A class on `Y` is the same as a class on each of the two parts. -/
theorem bijective_parts (n : ℤ) : Function.Bijective
    fun (a : (T.A n).obj (op (ofSubset (∅ : Set Y)))) b => T.absMap (partIncl c b) n a := by
  let e : (Σ b, part c b) ≃ₜ Y := (Equiv.sigmaFiberEquiv c).toHomeomorphOfContinuousOpen
    (continuous_sigma fun b => continuous_subtype_val)
    (isOpenMap_sigma.2 fun b =>
      ((isOpen_discrete {b}).preimage c.continuous).isOpenMap_subtype_val)
  let f : TopCat.of (Σ b, part c b) ⟶ Y := TopCat.ofHom e
  have e' : (fun (a : (T.A n).obj (op (ofSubset (∅ : Set Y)))) b =>
      T.absMap (partIncl c b) n a) =
      (Equiv.piCongrRight fun b => (T.absEquiv n (part c b)).toEquiv) ∘
        (fun a b => ((T.A n).map (incl.map (TopCat.sigmaι.{0, 0} (part c) b)).op).hom a) ∘
        (T.absEquiv n _).symm ∘ T.absMap f n := by
    funext a b
    obtain ⟨z, hz⟩ := (T.absEquiv n _).surjective (T.absMap f n a)
    have h := T.absMap_comp (TopCat.sigmaι.{0, 0} (part c) b) f n a
    rw [← hz, T.absMap_absEquiv] at h
    simp only [Function.comp_apply, ← hz, AddEquiv.symm_apply_apply]
    exact h
  rw [e']
  exact (Equiv.bijective _).comp ((T.additive n Bool (part c)).comp
    ((T.absEquiv n _).symm.bijective.comp
      (T.bijective_absMap f (WeakHomotopyEquivSanity.homeomorph e) n)))

end Parts

variable {B X : TopCat.{0}} (p : X ⟶ B) {Y : Set X} (c : C(TopCat.of ↥Y, Bool))

/-- The inclusion of a subset. -/
def setIncl (Y : Set X) : TopCat.of ↥Y ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The connecting homomorphism `Aᵏ(Y) ⟶ Aᵏ⁺¹(X, Y)` of a subset. -/
def conn (Y : Set X) (k : ℤ) : (T.A k).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y)))) →+
    (T.A (k + 1)).obj (op (ofSubset Y)) :=
  (T.δ k (ofSubset (∅ : Set (TopCat.of ↥Y))).map (ofSubset Y).map (isEmbedding_map _)
    (isEmbedding_map _)).hom

/-- The connecting homomorphism vanishes on the classes that come from `X` and on no others. -/
theorem conn_eq_zero_iff (k : ℤ) (y : (T.A k).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y))))) :
    T.conn Y k y = 0 ↔ ∃ x, T.absMap (setIncl Y) k x = y :=
  T.exact_subset₂ (Set.empty_subset Y) k y

/-- The connecting homomorphism is onto if classes on `X` are determined by their restrictions to
`Y`. -/
theorem conn_surjective (k : ℤ) (h : Function.Injective (T.absMap (setIncl Y) (k + 1))) :
    Function.Surjective (T.conn Y k) := fun w =>
  (T.exact_subset₃ (Set.empty_subset Y) k w).1 (h
    (((T.exact_subset₁ (Set.empty_subset Y) (k + 1) _).2 ⟨w, rfl⟩).trans (map_zero _).symm))

/-- If a subset `Y` of `X` has two open and closed parts, and `X` and both parts have the cohomology
of `B`, then the classes of the pair `(X, Y)` are the multiples of one class by those of `B`. -/
theorem exists_forall_bijective (hp : ∀ n, Function.Bijective (T.absMap p n))
    (hc : ∀ b n, Function.Bijective (T.absMap (partIncl c b ≫ setIncl Y ≫ p) n)) :
    ∃ u : (T.A (0 + 1)).obj (op (ofSubset Y)), ∀ ⦃k m : ℤ⦄ (h : k + (0 + 1) = m),
      Function.Bijective fun x =>
        T.mul (.inr (.inl rfl)) (Set.empty_union Y) h (T.absMap p k x) u := by
  have hpi : ∀ b n, Function.Bijective fun a =>
      T.absMap (partIncl c b) n (T.absMap (setIncl Y) n a) := fun b n => by
    refine (Function.Bijective.of_comp_iff _ (hp n)).1 ?_
    convert hc b n using 1
    funext a
    exact ((T.absMap_comp _ _ n a).trans (congrArg _ (T.absMap_comp _ _ n a))).symm
  have hi : ∀ n, Function.Injective (T.absMap (setIncl Y) n) := fun n a a' h =>
    (hpi true n).1 (congrArg (T.absMap (partIncl c true) n) h)
  obtain ⟨e, he⟩ := (T.bijective_parts c 0).2 fun b => if b then T.one _ else 0
  have he₁ : T.absMap (partIncl c true) 0 e = T.one _ := congrFun he true
  have he₀ : T.absMap (partIncl c false) 0 e = 0 := congrFun he false
  -- the product with `e` is the identity on one part and zero on the other
  have hm₁ : ∀ k y, T.absMap (partIncl c true) k (T.absMul (zero_add k) e y) =
      T.absMap (partIncl c true) k y := fun k y => by
    rw [T.absMap_absMul, he₁, T.one_absMul]
  have hm₀ : ∀ k y, T.absMap (partIncl c false) k (T.absMul (zero_add k) e y) = 0 := fun k y => by
    rw [T.absMap_absMul, he₀, map_zero]
    rfl
  have key : ∀ k, Function.Bijective fun x =>
      T.conn Y k (T.absMul (zero_add k) e (T.absMap (setIncl Y) k (T.absMap p k x))) := by
    intro k
    constructor
    · intro x x' hx
      rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub, ← map_sub, T.conn_eq_zero_iff] at hx
      obtain ⟨z, hz⟩ := hx
      have hz₀ : z = 0 := (hpi false k).1 ((congrArg _ hz).trans ((hm₀ k _).trans (by simp)))
      rw [hz₀, map_zero] at hz
      have h := hm₁ k (T.absMap (setIncl Y) k (T.absMap p k (x - x')))
      rw [← hz, map_zero, ← T.absMap_comp, ← T.absMap_comp, ← map_zero (T.absMap _ k)] at h
      exact sub_eq_zero.1 ((hc true k).1 h).symm
    · intro w
      obtain ⟨y, rfl⟩ := T.conn_surjective k (hi (k + 1)) w
      obtain ⟨z, hz⟩ := (hpi false k).2 (T.absMap (partIncl c false) k y)
      obtain ⟨x, hx⟩ := (hc true k).2
        (T.absMap (partIncl c true) k (y - T.absMap (setIncl Y) k z))
      refine ⟨x, ?_⟩
      have h : T.absMul (zero_add k) e (T.absMap (setIncl Y) k (T.absMap p k x)) =
          y - T.absMap (setIncl Y) k z := (T.bijective_parts c k).1 (funext fun b => by
        cases b
        · exact (hm₀ k _).trans ((map_sub (T.absMap (partIncl c false) k) _ _).trans
            (sub_eq_zero.2 hz.symm)).symm
        · refine (hm₁ k _).trans (Eq.trans ?_ hx)
          exact ((T.absMap_comp _ _ k x).trans (congrArg _ (T.absMap_comp _ _ k x))).symm)
      change T.conn Y k _ = _
      rw [h, map_sub, (T.conn_eq_zero_iff k _).2 ⟨z, rfl⟩, sub_zero]
  refine ⟨T.conn Y 0 e, ?_⟩
  rintro k m rfl
  have hs : ∀ x, T.mul (.inr (.inl rfl)) (Set.empty_union Y) rfl (T.absMap p k x) (T.conn Y 0 e) =
      (k * (0 + 1)).negOnePow • T.conn Y k (T.absMul (zero_add k) e
        (T.absMap (setIncl Y) k (T.absMap p k x))) := fun x =>
    (T.mul_comm _ (.inr (.inr rfl)) _ (Set.union_empty Y) _ (by ring) _ _).trans
      (congrArg _ (T.δ_mul Y (zero_add k) (by ring) _ _ _ _ _ e (T.absMap p k x)).symm)
  exact (funext hs : _ = _ ∘ _) ▸ (MulAction.bijective (k * (0 + 1)).negOnePow).comp (key k)

end Line

section Trivial

variable (B : Type) [TopologicalSpace B]

/-- The coordinate of a vector of the trivial line bundle is continuous. -/
theorem continuous_coordinate :
    Continuous fun v : TotalSpace ℝ (Bundle.Trivial B ℝ) => (v.2 : ℝ) :=
  continuous_snd.comp (Bundle.Trivial.homeomorphProd B ℝ).continuous

/-- Whether a nonzero vector of the trivial line bundle is positive. -/
noncomputable def isPositive : C(TopCat.of ↥(nonzeroVectors ℝ (Bundle.Trivial B ℝ)), Bool) where
  toFun v := decide ((0 : ℝ) < v.1.2)
  continuous_toFun := by
    have h := (continuous_coordinate B).comp
      (continuous_subtype_val (p := (· ∈ nonzeroVectors ℝ (Bundle.Trivial B ℝ))))
    refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
    · convert isClosed_Ici.preimage h using 1
      ext v
      simpa using ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm v.2)⟩
    · convert (isOpen_Ioi (a := (0 : ℝ))).preimage h using 1
      ext v
      simp

/-- The vectors of one sign form a space homeomorphic to `B × ℝ`. -/
noncomputable def partHomeomorph (b : Bool) : part (isPositive B) b ≃ₜ B × ℝ where
  toFun v := (v.1.1.1, Real.log |v.1.1.2|)
  invFun x := ⟨⟨⟨x.1, (if b then 1 else -1) * Real.exp x.2⟩, by
    cases b <;> simp [nonzeroVectors, Real.exp_ne_zero]⟩, by
    cases b <;> simp [isPositive, Real.exp_pos, (Real.exp_pos _).le]⟩
  left_inv v := by
    obtain ⟨⟨⟨x, t⟩, ht⟩, hb⟩ := v
    change ℝ at t
    have ht : t ≠ 0 := ht
    have hb : decide (0 < t) = b := hb
    refine Subtype.ext (Subtype.ext (TotalSpace.ext rfl (heq_of_eq ?_)))
    change (if b then 1 else -1) * Real.exp (Real.log |t|) = t
    rw [Real.exp_log (abs_pos.2 ht), ← hb]
    rcases ht.lt_or_gt with h | h
    · simp [h.not_gt, abs_of_neg h]
    · simp [h, abs_of_pos h]
  right_inv x := by
    cases b <;> simp
  continuous_toFun := by
    have h := (continuous_coordinate B).comp (continuous_subtype_val.comp continuous_subtype_val :
      Continuous fun v : part (isPositive B) b => (v.1.1 : TotalSpace ℝ (Bundle.Trivial B ℝ)))
    exact ((FiberBundle.continuous_proj ℝ (Bundle.Trivial B ℝ)).comp
      (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (h.abs.log fun v => abs_ne_zero.2 v.1.2)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp
      (continuous_fst.prodMk ((continuous_const (y := if b then (1 : ℝ) else -1)).mul
        (Real.continuous_exp.comp continuous_snd)))

variable (T : MultiplicativeCohomologyTheory.{0})

/-- The trivial line bundle over any space has a Thom class in every multiplicative cohomology
theory. -/
theorem exists_isThomClass_trivial :
    ∃ u : (T.A (0 + 1)).obj (op (thomPair ℝ (Bundle.Trivial B ℝ))),
      T.IsThomClass ℝ (Bundle.Trivial B ℝ) u := by
  let p : TopCat.of (TotalSpace ℝ (Bundle.Trivial B ℝ)) ⟶ TopCat.of B :=
    TopCat.ofHom ⟨π ℝ (Bundle.Trivial B ℝ), FiberBundle.continuous_proj ℝ _⟩
  have hp : p.hom.IsWeakHomotopyEquiv := by
    have h := WeakHomotopyEquivSanity.comp (WeakHomotopyEquivSanity.fst_prod_real B)
      (WeakHomotopyEquivSanity.homeomorph (Bundle.Trivial.homeomorphProd B ℝ))
    exact h
  let i := setIncl (X := TopCat.of (TotalSpace ℝ (Bundle.Trivial B ℝ))) (nonzeroVectors ℝ _)
  have hc : ∀ b, (partIncl (isPositive B) b ≫ i ≫ p).hom.IsWeakHomotopyEquiv := fun b => by
    have h := WeakHomotopyEquivSanity.comp (WeakHomotopyEquivSanity.fst_prod_real B)
      (WeakHomotopyEquivSanity.homeomorph (partHomeomorph B b))
    exact h
  obtain ⟨u, hu⟩ := T.exists_forall_bijective p (isPositive B)
    (fun n => T.bijective_absMap p hp n) (fun b n => T.bijective_absMap _ (hc b) n)
  exact ⟨u, by simp, hu⟩

end Trivial

/-! ### Classes that are no Thom classes -/

/-- Zero is no Thom class if the unit of `A⁰(B)` is not zero. -/
theorem not_isThomClass_zero {T : MultiplicativeCohomologyTheory.{u}} {B : Type u}
    [TopologicalSpace B] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type u}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [FiniteDimensional ℝ F]
    (h : T.one (TopCat.of B) ≠ 0) (n : ℤ) :
    ¬ T.IsThomClass F E (0 : (T.A n).obj (op (thomPair F E))) := fun h₀ =>
  h ((h₀.2 (zero_add n)).1 ((T.thomHom_one _).trans (map_zero _).symm))

section Integral

/-- The integral singular cohomology of a point in degree zero is `ℤ`. -/
noncomputable def pointEquiv :
    ((singular ℤ).A 0).obj (op (ofSubset (∅ : Set (TopCat.of PUnit)))) ≃+ ℤ :=
  ((singular ℤ).absEquiv 0 (TopCat.of PUnit)).symm.trans
    (GeneralizedCohomologyTheory.singularPointEquiv ℤ (ModuleCat.of ℤ ℤ))

/-- The integral singular cohomology of a point has no elements of order two. -/
theorem eq_zero_of_two_nsmul {k : ℤ}
    (x : ((singular ℤ).A k).obj (op (ofSubset (∅ : Set (TopCat.of PUnit))))) (h : 2 • x = 0) :
    x = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h₂ : ∀ z : ℤ, 2 • z = 0 → z = 0 := fun z hz => by simpa using hz
    exact pointEquiv.injective ((h₂ _ ((map_nsmul pointEquiv 2 x).symm.trans
      ((congrArg pointEquiv h).trans (map_zero _)))).trans (map_zero _).symm)
  · exact ((singular ℤ).absEquiv k _).symm.injective
      ((GeneralizedCohomologyTheory.subsingleton_singular_point ℤ (ModuleCat.of ℤ ℤ) k hk).elim _ _)

/-- In the integral singular cohomology of a point `1` is not divisible by two. -/
theorem two_nsmul_ne_one (d : ((singular ℤ).A 0).obj (op (ofSubset (∅ : Set (TopCat.of PUnit))))) :
    2 • d ≠ (singular ℤ).one (TopCat.of PUnit) := by
  intro h
  let T := singular ℤ
  let e := pointEquiv
  have h₂ : 2 • T.absMul (zero_add 0) d (e.symm 1) = e.symm 1 := by
    have := congrArg (fun x => T.absMul (zero_add 0) x (e.symm 1)) h
    simp only [map_nsmul] at this
    exact this.trans (T.one_absMul _ _)
  have h₃ : 2 • e (T.absMul (zero_add 0) d (e.symm 1)) = 1 :=
    (map_nsmul e 2 _).symm.trans ((congrArg e h₂).trans (e.apply_symm_apply 1))
  rw [two_nsmul] at h₃
  omega

/-- Twice a Thom class need not be a Thom class, even if no class on the base is killed by two: in
the integral singular cohomology of the line over a point it generates a smaller module. -/
theorem exists_not_isThomClass_two_nsmul :
    ∃ (T : MultiplicativeCohomologyTheory.{0})
      (u : (T.A (0 + 1)).obj (op (thomPair ℝ (Bundle.Trivial PUnit ℝ)))),
      (∀ (k : ℤ) (x : (T.A k).obj (op (ofSubset (∅ : Set (TopCat.of PUnit))))),
        2 • x = 0 → x = 0) ∧
      T.IsThomClass ℝ (Bundle.Trivial PUnit ℝ) u ∧
        ¬T.IsThomClass ℝ (Bundle.Trivial PUnit ℝ) (2 • u) := by
  obtain ⟨u, hu⟩ := exists_isThomClass_trivial PUnit (singular ℤ)
  refine ⟨singular ℤ, u, fun _ => eq_zero_of_two_nsmul, hu, fun h => ?_⟩
  obtain ⟨d, hd⟩ := (h.2 (zero_add _)).2 u
  rw [thomHom_nsmul] at hd
  exact two_nsmul_ne_one d ((hu.2 (zero_add _)).1
    ((map_nsmul _ 2 d).trans (hd.trans ((singular ℤ).thomHom_one u).symm)))

/-- In a theory whose unit is not zero on a point, integral singular cohomology, the trivial line
bundle over every space has a Thom class. -/
theorem exists_forall_exists_isThomClass :
    ∃ T : MultiplicativeCohomologyTheory.{0}, T.one (TopCat.of PUnit) ≠ 0 ∧
      ∀ (B : Type) [TopologicalSpace B],
        ∃ u : (T.A (0 + 1)).obj (op (thomPair ℝ (Bundle.Trivial B ℝ))),
          T.IsThomClass ℝ (Bundle.Trivial B ℝ) u :=
  ⟨singular ℤ, singular_one_ne_zero ℤ _, fun B => exists_isThomClass_trivial B (singular ℤ)⟩

end Integral

end TopPair.MultiplicativeCohomologyTheory
