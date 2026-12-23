import Canon.AlgebraicTopology.Localization.Fracture
import Mathlib.Topology.Connected.TotallyDisconnected

universe u

open CategoryTheory Topology

namespace FractureSanity

/-- The discrete two-point space `S⁰ = {false, true}`, based at `false`. -/
def boolK : PointedTopCat.{0} := PointedTopCat.of Bool false

/-- `Bool` with the discrete topology as a CW complex: two `0`-cells. -/
instance cwSpaceBool : CWSpace Bool := {}

/-- `S⁰` as a CW complex. -/
instance cwSpaceBoolK : CWSpace boolK.right := inferInstanceAs (CWSpace Bool)

/-- `S⁰` is discrete. -/
instance discreteTopologyBoolK : DiscreteTopology boolK.right :=
  inferInstanceAs (DiscreteTopology Bool)

/-- The constant based map `S⁰ → S⁰` at the basepoint. -/
def constK : boolK ⟶ boolK :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const Bool false)) (by ext; rfl)

/-- The unit interval based at `0`. -/
def intervalK : PointedTopCat.{0} := PointedTopCat.of unitInterval 0

/-- `S⁰` has dimension `0`: its only cells are its two `0`-cells. -/
theorem boolK_dim :
    (∀ m, 0 < m → IsEmpty (RelCWComplex.cell (Set.univ : Set boolK.right) m)) ∧
      Nonempty (RelCWComplex.cell (Set.univ : Set boolK.right) 0) := by
  refine ⟨fun m hm => ?_, ⟨(⟨false, Set.mem_univ _⟩ : (Set.univ : Set Bool))⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨fun c => PEmpty.elim c⟩

/-- Based maps `S⁰ → S⁰` in the same based homotopy class agree at `true`: a homotopy moves
`true` along a path in a discrete space. -/
theorem eval_true_eq_of_map_eq {f g : boolK ⟶ boolK}
    (h : (Quotient.functor PointedTopCat.homotopic).map f =
      (Quotient.functor PointedTopCat.homotopic).map g) :
    f.right.hom true = g.right.hom true := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel f g hfg =>
    obtain @⟨_, _, _, _, a, m₁, m₂, b, ⟨F⟩⟩ := hfg
    change b.right.hom (m₁.right.hom (a.right.hom true)) =
      b.right.hom (m₂.right.hom (a.right.hom true))
    have hc : Continuous fun t : unitInterval => b.right.hom (F (t, a.right.hom true)) := by
      fun_prop
    simpa using PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The point is `T`-local for every `T`: all maps into it are equal. -/
theorem isTLocalSpace_punit (T : Set ℕ) : IsTLocalSpace T (PUnit.unit : PUnit.{1}) := by
  have key : ∀ (W : Type) [TopologicalSpace W] (w : W) (a b : C(W, PUnit.{1})),
      ContinuousMap.BasedHomotopic a b w PUnit.unit := by
    intro W _ w a b
    obtain rfl : a = b := ContinuousMap.ext fun _ => rfl
    exact ContinuousMap.HomotopicWith.refl _ fun _ _ => rfl
  intro X Y _ _ _ _ _ _ _ _ x₀ y₀ ξ _
  exact ⟨fun g => ⟨⟨ContinuousMap.const _ PUnit.unit, rfl⟩, key _ _ _ _⟩,
    fun _ _ _ => key _ _ _ _⟩

/-- For `K` of dimension `0` the `(-1)`-skeleton is empty, so `[K, X]_f = [K, X]`. -/
theorem homotopyClassesAgreeingBelowTop_dim_zero (K X : PointedTopCat.{u}) [CWSpace K.right]
    (hn : (∀ m, 0 < m → IsEmpty (RelCWComplex.cell (Set.univ : Set K.right) m)) ∧
      Nonempty (RelCWComplex.cell (Set.univ : Set K.right) 0)) (f : K ⟶ X) :
    PointedTopCat.homotopyClassesAgreeingBelowTop K X 0 hn f = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨g, rfl⟩ := (Quotient.functor PointedTopCat.homotopic).map_surjective c
  refine ⟨g, rfl, ?_⟩
  have hA : ∀ a : (CWComplex.skeletonLT (Set.univ : Set K.right) ((0 : ℕ) : ℕ∞) : Set K.right),
      False := by
    intro a
    have ha := a.2
    simp [CWComplex.skeletonLT_zero_eq_empty] at ha
  convert ContinuousMap.HomotopicRel.refl (f.right.hom.restrict _) using 1
  ext a
  exact (hA a).elim

/-- On `S⁰` (dimension `0`) with `f` the constant map, the class of the identity lies in
`[S⁰, S⁰]_f`, although it is not the class of `f`. -/
theorem id_mem_homotopyClassesAgreeingBelowTop_boolK :
    (Quotient.functor PointedTopCat.homotopic).map (𝟙 boolK) ∈
        PointedTopCat.homotopyClassesAgreeingBelowTop boolK boolK 0 boolK_dim constK ∧
      (Quotient.functor PointedTopCat.homotopic).map (𝟙 boolK) ≠
        (Quotient.functor PointedTopCat.homotopic).map constK := by
  refine ⟨by rw [homotopyClassesAgreeingBelowTop_dim_zero]; trivial, fun h => ?_⟩
  have h2 : true = false := eval_true_eq_of_map_eq h
  exact absurd h2 (by decide)

/-- The class of `f` always lies in `[K, X]_f`. -/
theorem map_mem_homotopyClassesAgreeingBelowTop (K X : PointedTopCat.{u}) [CWSpace K.right]
    (n : ℕ) (hn : (∀ m, n < m → IsEmpty (RelCWComplex.cell (Set.univ : Set K.right) m)) ∧
      Nonempty (RelCWComplex.cell (Set.univ : Set K.right) n)) (f : K ⟶ X) :
    (Quotient.functor PointedTopCat.homotopic).map f ∈
      PointedTopCat.homotopyClassesAgreeingBelowTop K X n hn f :=
  ⟨f, rfl, ContinuousMap.HomotopicRel.refl _⟩

/-- For `T = ∅`, `Z = ∏_{p ∈ ∅} X_p` is a point. -/
theorem subsingleton_primeProduct_empty
    (X : {p : ℕ // p.Prime ∧ p ∈ (∅ : Set ℕ)} → PointedTopCat.{u}) :
    Subsingleton (PointedTopCat.primeProduct ∅ X).right :=
  ⟨fun _ _ => funext fun p => ((Set.mem_empty_iff_false _).mp p.2.2).elim⟩

/-- For `T = {2}`, evaluation at `2` identifies `Z = ∏_{p ∈ {2}} X_p` with `X_2`. -/
theorem bijective_eval_primeProduct_two :
    Function.Bijective fun z : (PointedTopCat.primeProduct {2} fun _ => boolK).right =>
      z ⟨2, Nat.prime_two, Set.mem_singleton 2⟩ := by
  refine ⟨fun z₁ z₂ h => funext fun p => ?_, fun y => ⟨fun _ => y, rfl⟩⟩
  obtain rfl : p = ⟨2, Nat.prime_two, Set.mem_singleton 2⟩ := Subtype.ext p.2.2
  exact h

/-- `Z` carries the product topology: the diagonal `I → ∏_{p ∈ {2}} I` is continuous. -/
theorem continuous_diagonal_primeProduct :
    Continuous (X := unitInterval) (Y := (PointedTopCat.primeProduct {2} fun _ => intervalK).right)
      fun t _ => t :=
  continuous_pi fun _ => continuous_id

/-- For `T = ∅` the collapse of the point `Z` to `PUnit` is an isomorphism. -/
theorem isIso_primeProduct_empty_toPUnit :
    IsIso (TopCat.ofHom (ContinuousMap.const (PointedTopCat.primeProduct ∅ fun _ => boolK).right
      PUnit.unit.{1})) :=
  ⟨⟨TopCat.ofHom (ContinuousMap.const _ (PointedTopCat.primeProduct ∅ fun _ => boolK).pt),
    by ext z; exact (subsingleton_primeProduct_empty _).elim _ _, by ext⟩⟩

/-- For `T = ∅` the point is a rationalization of the point `Z`. -/
def productRationalizationEmpty : PointedTopCat.ProductRationalization ∅ fun _ => boolK where
  carrier := PUnit.{1}
  pt := PUnit.unit
  toFun := ⟨ContinuousMap.const _ PUnit.unit, rfl⟩
  isRationalization := And.intro (isTLocalSpace_punit ∅) fun _ => by
    have := isIso_primeProduct_empty_toPUnit
    infer_instance

/-- `Z₀` is rational and `φ₀ : Z → Z₀` is a rational homology isomorphism (localization at the
empty set of primes, not at `T`). -/
theorem ProductRationalization.isTLocalSpace_empty {T : Set ℕ}
    {X : {p : ℕ // p.Prime ∧ p ∈ T} → PointedTopCat.{u}}
    (R : PointedTopCat.ProductRationalization T X) :
    IsTLocalSpace ∅ R.pt ∧ TopCat.IsTLocalEquiv ∅ (TopCat.ofHom R.toFun.1) :=
  R.isRationalization

/-- On `ℤ/2` the rationalization `A → A₀` kills the generator (torsion dies in `A ⊗ ℚ`). -/
theorem arithmeticSquare_zmod_two_f₁₃ :
    (AddCommGroup.arithmeticSquare (ZMod 2)).f₁₃ (1 : ZMod 2) = 0 := by
  change LocalizedModule.mk (1 : ZMod 2) 1 = 0
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  exact ⟨⟨2, by simp⟩, by decide⟩

/-- On `ℤ/2` the generator survives in `(ℤ/2)_(2)` and dies in `(ℤ/2)_(3)`. -/
theorem arithmeticSquare_zmod_two_f₁₂ :
    (AddCommGroup.arithmeticSquare (ZMod 2)).f₁₂ (1 : ZMod 2) ⟨2, Nat.prime_two⟩ ≠ 0 ∧
      (AddCommGroup.arithmeticSquare (ZMod 2)).f₁₂ (1 : ZMod 2) ⟨3, Nat.prime_three⟩ = 0 := by
  refine ⟨?_, ?_⟩
  · change LocalizedModule.mk (1 : ZMod 2) 1 ≠ 0
    rw [← LocalizedModule.zero_mk 1, Ne, LocalizedModule.mk_eq]
    rintro ⟨⟨u, hu⟩, h⟩
    have h' : ((u : ℤ) : ZMod 2) = 0 := by simpa using h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    exact (Int.mem_primeToSubmonoid.mp hu).2 2 Nat.prime_two (Set.mem_singleton 2)
      (by exact_mod_cast h')
  · change LocalizedModule.mk (1 : ZMod 2) 1 = 0
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    exact ⟨⟨2, Int.mem_primeToSubmonoid.mpr ⟨by norm_num, fun p _ hp => by
      rw [Set.mem_singleton_iff.mp hp]; norm_num⟩⟩, by decide⟩

/-- The right map `∏_p A_(p) → (∏_p A_(p))₀` is a rationalization of the product: what it kills
is torsion. (The map `∏_p A_(p) → ∏_p A₀` also kills non-torsion elements such as
`(e_p)_p ∈ ∏_p (⊕_q ℤ/q)_(p)`.) -/
theorem arithmeticSquare_f₂₄_eq_zero (A : Type u) [AddCommGroup A]
    (x : (AddCommGroup.arithmeticSquare A).X₂) (hx : (AddCommGroup.arithmeticSquare A).f₂₄ x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  change LocalizedModule.mk x 1 = 0 at hx
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hx
  obtain ⟨⟨n, hn⟩, hnx⟩ := hx
  refine ⟨n, (Int.mem_primeToSubmonoid.mp hn).1, ?_⟩
  simpa using hnx

end FractureSanity
