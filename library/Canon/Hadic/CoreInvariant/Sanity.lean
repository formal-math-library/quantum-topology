/-
Tests of the invariant of integral homology spheres given by a core subalgebra.
-/
import Canon.Hadic.CoreInvariant
import Canon.Diagram.BottomClosure.Sanity
import Canon.Hadic.Core.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Checks.QuantumGroup.SqrtBasis
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.GroupDoubleCore
import Canon.Lemmas.Hadic.GroupDoubleTwistUnique
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.QuantumGroup.UhTwistFormOne
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Manifold3.HomologySphere.Sanity

/-!
# Tests for `Hadic.IsCoreInvariant`

* The twisted value of a bottom tangle: it is the value of `T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ`, with `T₊` for the
  sign `1` and `T₋` for the sign `-1`, on the elements of `B^{⊗̂ n}` whose image is the universal
  invariant, with no assumption on `A` there is at most one, and there is none when the form
  differs on two such elements; it is a twisted value when `B^{⊗̂ n}` embeds into `A^{⊗̂ n}`, as
  for a topologically free algebra and, in any case, for `n ≤ 1`; the empty tangle has the
  twisted value `1` only; the trivial tangle with one component has the twisted value `T_s(1)`.
* In the double `D(G)` of a finite group, which is a core subalgebra of itself: the empty tangle
  and the trivial tangle with one component have the twisted value `1` only; the arc with a
  positive curl has the twisted value `T₊(r⁻¹)`, the number of elements of order at most `2`,
  for the sign `1` and `T₋(r⁻¹)`, the order of `G`, for the sign `-1`: `4` and `6` for the
  symmetric group on three letters.
* The presentation of the clasp element does not matter: the clasp form, the twist forms and the
  twisted values of a tangle are the same for all of them, for every algebra with a topological
  basis, hence for `U_√h`, and for `D(G)`.
* Two families that do not present the clasp element give no twisted value: in `D(G)` the
  families `c'` and `-c''`, dual to each other for the opposite of the clasp form.
* Surgery presentations: the empty tangle presents exactly the oriented manifolds diffeomorphic
  to the 3-sphere; the trivial tangle with one component and a sign presents exactly the results
  of surgery along the trivial knot framed by that sign, among them the 3-sphere, whereas the
  closure with its own framing `0` does not give the 3-sphere; a manifold presented by a tangle
  with one component is an integral homology sphere; the arc with a curl, the empty word taken
  with one component and Euclidean space give no presentation; presentations pass to
  diffeomorphic oriented manifolds.
* The invariant given by a core subalgebra: the value in the form of the statement of Habiro and
  Lê; values pass to diffeomorphic oriented manifolds; Euclidean space has no value; a value
  computed from the empty tangle is `1`; the 3-sphere has the values `1` and `T_s(1)`; for
  `D(G)` the 3-sphere has the value `1`, by three presentations, and so has every oriented
  manifold diffeomorphic to it; no value without a presentation of the clasp element.
* The invariant of Habiro and Lê, for the quantized enveloping algebra and `X_h`: the word is a
  longest reduced word and the manifold an integral homology sphere, the result of surgery
  along a link with framings `1` and `-1`; values pass to diffeomorphic oriented manifolds;
  Euclidean space and real projective space have no value; a value of the invariant given by
  `X_h` is a value of the invariant of Habiro and Lê; a tangle with signs has at most one value
  over all choices in the definition; the 3-sphere has the value `1`, and the values `T₊(1)` and
  `T₋(1)`, which for `𝔰𝔩₂` are `1`.  That `X_h` is a core subalgebra with twist forms is a theorem
  of Habiro and Lê, which the last two tests take as a hypothesis.
-/

namespace Hadic.CoreInvariantSanity

open PowerSeries TensorProduct Diagram.Sliced BottomWord CoreSanity IsCoreInvariant
open scoped Manifold ContDiff
open Metric

universe u v w

/-! ### The twisted value of a bottom tangle -/

section General

variable (k : Type v) [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {g : A} {B : Subalgebra k⟦X⟧ A} {ι : Type w} {c' c'' : ι → B}

/-- The value `(T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(z)`, with the twist form `T₊` in the places where the sign is
`1` and the twist form `T₋` in the others, on an element `z` of `B^{⊗̂ n}` whose image is the
universal invariant of the tangle, is a twisted value when the form takes the same value on
every element with that image. -/
theorem isTwistedValue_of_lift (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm)
    {d : List (List Diagram.Elementary)} {n : ℕ} (ε : Fin n → ℤˣ) {z : completedPower k B n}
    (hz : completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n)
    (hall : ∀ z', completedPowerMap k n B.val.toLinearMap z' =
        completedPowerMap k n B.val.toLinearMap z →
      completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z' =
        completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z) :
    IsTwistedValue k hB c' c'' d ε
      (completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z) :=
  ⟨hc, fun s => if s = 1 then Tp else Tm, fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hp
    · exact hm, ⟨z, hz⟩, fun z' hz' => hall z' (hz'.trans hz.symm)⟩

/-- The value on a lift is a twisted value when `B^{⊗̂ n}` embeds into `A^{⊗̂ n}`. -/
theorem isTwistedValue_of_injective (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm)
    {d : List (List Diagram.Elementary)} {n : ℕ} (ε : Fin n → ℤˣ)
    (hinj : Function.Injective (completedPowerMap k n B.val.toLinearMap))
    {z : completedPower k B n}
    (hz : completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n) :
    IsTwistedValue k hB c' c'' d ε
      (completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z) :=
  isTwistedValue_of_lift k hB hc hp hm ε hz fun _ h => by rw [hinj h]

/-- A tangle has at most one twisted value for given signs and a given presentation of the clasp
element, whatever the algebra `A` is: the twist forms are determined by the presentation, and
the value is the same on all elements of `B^{⊗̂ n}` with the image `J_T`. -/
theorem IsTwistedValue.unique {hB : IsCoreSubalgebra k Δ S R g B}
    {d : List (List Diagram.Elementary)} {n : ℕ} {ε : Fin n → ℤˣ} {J J' : k⟦X⟧}
    (h : IsTwistedValue k hB c' c'' d ε J) (h' : IsTwistedValue k hB c' c'' d ε J') : J = J' := by
  obtain ⟨-, T, hT, ⟨z, hz⟩, hJ⟩ := h
  obtain ⟨-, T', hT', -, hJ'⟩ := h'
  have e : T = T' := funext fun s => IsTwistForm.unique k (hT s) (hT' s)
  rw [← hJ z hz, e, hJ' z hz]

/-- The twisted value is the value of `T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ` on every element of `B^{⊗̂ n}` whose
image is the universal invariant: no such element may be singled out. -/
theorem IsTwistedValue.apply_lift {hB : IsCoreSubalgebra k Δ S R g B}
    {d : List (List Diagram.Elementary)} {n : ℕ} {ε : Fin n → ℤˣ} {J : k⟦X⟧}
    (h : IsTwistedValue k hB c' c'' d ε J) {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm)
    {z : completedPower k B n}
    (hz : completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n) :
    completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z = J := by
  obtain ⟨-, T, hT, -, hJ⟩ := h
  have e : (fun i => if ε i = 1 then Tp else Tm) = fun i => T (ε i) := funext fun i => by
    rcases Int.units_eq_one_or (ε i) with h | h
    · rw [h, if_pos rfl, IsTwistForm.unique k hp (hT 1)]
    · rw [h, if_neg (by decide), IsTwistForm.unique k hm (hT (-1))]
  rw [e]
  exact hJ z hz

/-- For a topologically free subalgebra `B` of the separated and complete algebra `A` the map
`B^{⊗̂ 1} → A^{⊗̂ 1}` is injective: it is the inclusion of `B`. -/
theorem completedPowerMap_one_val_injective (hB : IsTopologicallyFree k B) :
    Function.Injective (completedPowerMap k 1 B.val.toLinearMap) := by
  haveI := hB.choose_spec.isAdicComplete
  obtain ⟨eB, heB⟩ := completedPower_one_of_isAdicComplete k (A := B)
  obtain ⟨eA, heA⟩ := completedPower_one_of_isAdicComplete k (A := A)
  have h : eA.toLinearMap ∘ₗ completedPowerMap k 1 B.val.toLinearMap =
      B.val.toLinearMap ∘ₗ eB.toLinearMap := by
    refine completion_linearMap_ext k fun s => ?_
    induction s using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      simp only [map_smul, LinearMap.comp_apply, completedPowerMap_toCompletion_tprod,
        AlgEquiv.toLinearMap_apply, heA, heB]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  apply eB.injective
  apply Subtype.val_injective
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at hx hy
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- When `B^{⊗̂ n}` embeds into `A^{⊗̂ n}`, the twisted value of a tangle is the value of
`T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ` on the element of `B^{⊗̂ n}` whose image is the universal invariant, with `T₊`
for the sign `1` and `T₋` for the sign `-1`, and nothing else. -/
theorem isTwistedValue_iff (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm)
    {d : List (List Diagram.Elementary)} {n : ℕ} (ε : Fin n → ℤˣ)
    (hinj : Function.Injective (completedPowerMap k n B.val.toLinearMap))
    {z : completedPower k B n}
    (hz : completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n)
    (J : k⟦X⟧) :
    IsTwistedValue k hB c' c'' d ε J ↔
      J = completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z :=
  ⟨fun h => IsTwistedValue.unique k h (isTwistedValue_of_injective k hB hc hp hm ε hinj hz),
    fun h => h ▸ isTwistedValue_of_injective k hB hc hp hm ε hinj hz⟩

/-- The empty bottom tangle has the twisted value `1`, and no other: its universal invariant is
the unit of the ground ring `A^{⊗̂ 0} = k⟦X⟧`. -/
theorem isTwistedValue_nil_iff (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm)
    (ε : Fin 0 → ℤˣ) (J : k⟦X⟧) : IsTwistedValue k hB c' c'' [] ε J ↔ J = 1 := by
  have h1 : bottomTangleInvariant k S R g [] 0 = 1 :=
    (bottomTangleInvariant_eq_beadProduct k S R g (by decide)).trans
      (universalInvariant_nil k S R g)
  have hall : ∀ (f : Fin 0 → B →ₗ[k⟦X⟧] k⟦X⟧) (z : completedPower k B 0),
      completedPowerMap k 0 B.val.toLinearMap z = 1 → completedPowerForm k f z = 1 := by
    intro f z hz
    obtain ⟨c, rfl⟩ := completedPower_zero k z
    rw [completedPowerMap_zero_algebraMap] at hz
    have h2 := congrArg (completedPowerForm k (fun i : Fin 0 => (i.elim0 : A →ₗ[k⟦X⟧] k⟦X⟧))) hz
    rw [completedPowerForm_zero_algebraMap, completedPowerForm_zero_one] at h2
    rw [completedPowerForm_zero_algebraMap, h2]
  constructor
  · rintro ⟨-, T, -, ⟨z, hz⟩, hJ⟩
    rw [← hJ z hz]
    exact hall _ z (hz.trans h1)
  · rintro rfl
    have h := isTwistedValue_of_lift k hB hc hp hm ε (d := [])
      ((completedPowerMap_one_eq_universalInvariant_nil k S R g B).trans
        (bottomTangleInvariant_eq_beadProduct k S R g (by decide)).symm)
      fun z' hz' => by
        rw [completedPowerForm_zero_one]
        exact hall _ z' (hz'.trans (completedPowerMap_zero_one k _))
    rwa [completedPowerForm_zero_one] at h

/-- The trivial bottom tangle with one component, with the sign `s`, has the twisted value
`T_s(1)`, the value of the twist form at the unit: its universal invariant is `1`. -/
theorem isTwistedValue_trivial_one (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm) (s : ℤˣ) :
    IsTwistedValue k hB c' c'' (trivial 1) (fun _ : Fin 1 => s)
      ((if s = 1 then Tp else Tm) 1) := by
  have h := isTwistedValue_of_injective k hB hc hp hm (fun _ : Fin 1 => s) (d := trivial 1)
    (completedPowerMap_one_val_injective k hB.isTopologicallyFree)
    ((completedPowerMap_one_eq_universalInvariant_trivial_one k S R g B).trans
      (bottomTangleInvariant_eq_beadProduct k S R g (by decide)).symm)
  rwa [completedPowerForm_one] at h

/-- The clasp form does not hang on the presentation: when `A` has a topological basis, the clasp
form for one presentation of the clasp element is the clasp form for every other. -/
theorem isClaspForm_of_isClaspPresentation {μ : Type*} {e : μ → A} (he : IsTopologicalBasis k e)
    (hc : IsClaspPresentation k S R B c' c'') {κ : Type*} {d' d'' : κ → B}
    (hd : IsClaspPresentation k S R B d' d'')
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) : IsClaspForm k B d' d'' L := by
  classical
  have key : ∀ x, HasSum k (fun j => L x (d' j) • (d'' j : A)) (x : A) := fun x =>
    hc.hasSum_apply_smul_of_presentation hd he (L x) (IsClaspForm.hasSum_apply_smul k hL x)
  refine ⟨fun x a y b hx _ hy => ?_, fun x => ⟨_, key x⟩⟩
  -- the coefficients in `d''` are unique
  have huniq : ∀ j, L x (d' j) = a j := fun j => by
    obtain ⟨l, hl⟩ := hd.isTopologicalBasis_left.exists_pairing fun j => L x (d' j) - a j
    have hld : ∀ j, l (d' j) = L x (d' j) - a j := fun j => by
      have h := hasSum_of_eq_zero k (x := fun i => (L x (d' i) - a i) *
        hd.isTopologicalBasis_left.coord (d' j) i) {j} fun i hi => by
          rw [hd.isTopologicalBasis_left.coord_basis, Pi.single_eq_of_ne (by simpa using hi),
            mul_zero]
      rw [(hl (d' j)).unique k h, Finset.sum_singleton, hd.isTopologicalBasis_left.coord_basis,
        Pi.single_eq_same, mul_one]
    have h0 : HasSum k (fun j => l (d' j) • (d'' j : A)) 0 := by
      have h := (key x).sub k hx
      rw [sub_self] at h
      have e : ((fun j => L x (d' j) • (d'' j : A)) - fun j => a j • (d'' j : A)) =
          fun j => l (d' j) • (d'' j : A) := funext fun j => by
        rw [hld, Pi.sub_apply, sub_smul]
      rwa [e] at h
    have h1 := hd.hasSum_apply_smul_of_presentation hc he l h0
    have h2 : ∀ i, l (c' i) = 0 := fun i => by
      have h := IsClaspForm.apply_basis k hL 0 (a := fun i => l (c' i)) (by simpa using h1) i
      rwa [map_zero, LinearMap.zero_apply, eq_comm] at h
    have h3 := (hc.isTopologicalBasis_left.hasSum_coord (d' j)).map k l
    have e : (fun i => l (hc.isTopologicalBasis_left.coord (d' j) i • c' i)) = 0 :=
      funext fun i => by rw [map_smul, h2, smul_zero, Pi.zero_apply]
    rw [e] at h3
    exact sub_eq_zero.1 ((hld j).symm.trans (h3.unique k (hasSum_zero k)))
  have h := hy.map k (L x)
  have e : (fun j => L x (b j • d' j)) = fun j => a j * b j := funext fun j => by
    rw [map_smul, huniq, smul_eq_mul, mul_comm]
  rwa [e] at h

/-- So the twist forms do not hang on the presentation. -/
theorem isTwistForm_iff_of_isClaspPresentation (hB : IsCoreSubalgebra k Δ S R g B) {μ : Type*}
    {e : μ → A} (he : IsTopologicalBasis k e) (hc : IsClaspPresentation k S R B c' c'')
    {κ : Type*} {d' d'' : κ → B} (hd : IsClaspPresentation k S R B d' d'') (s : ℤˣ)
    (T : B →ₗ[k⟦X⟧] k⟦X⟧) : IsTwistForm k hB c' c'' s T ↔ IsTwistForm k hB d' d'' s T :=
  ⟨fun ⟨_, _, L, hL, h⟩ =>
      have hL' := isClaspForm_of_isClaspPresentation k he hc hd hL
      ⟨hd, hL'.existsUnique_hasSum, L, hL', h⟩,
    fun ⟨_, _, L, hL, h⟩ =>
      have hL' := isClaspForm_of_isClaspPresentation k he hd hc hL
      ⟨hc, hL'.existsUnique_hasSum, L, hL', h⟩⟩

/-- The twisted values do not hang on the presentation of the clasp element, whatever the core
subalgebra, as soon as `A` has a topological basis. -/
theorem isTwistedValue_iff_of_presentations (hB : IsCoreSubalgebra k Δ S R g B) {μ : Type*}
    {e : μ → A} (he : IsTopologicalBasis k e) (hc : IsClaspPresentation k S R B c' c'')
    {κ : Type*} {d' d'' : κ → B} (hd : IsClaspPresentation k S R B d' d'')
    (d : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ) (J : k⟦X⟧) :
    IsTwistedValue k hB c' c'' d ε J ↔ IsTwistedValue k hB d' d'' d ε J :=
  and_congr (iff_of_true hc hd) <| exists_congr fun T => and_congr_left' <|
    forall_congr' fun s => isTwistForm_iff_of_isClaspPresentation k hB he hc hd s (T s)

/-- So a tangle and signs have at most one value over all presentations. -/
theorem IsTwistedValue.eq_of_presentations {hB : IsCoreSubalgebra k Δ S R g B} {μ : Type*}
    {e : μ → A} (he : IsTopologicalBasis k e) {κ : Type*} {d' d'' : κ → B}
    {d : List (List Diagram.Elementary)} {n : ℕ} {ε : Fin n → ℤˣ} {J J' : k⟦X⟧}
    (h : IsTwistedValue k hB c' c'' d ε J) (h' : IsTwistedValue k hB d' d'' d ε J') : J = J' :=
  IsTwistedValue.unique k ((isTwistedValue_iff_of_presentations k hB he h.1 h'.1 d ε J).1 h) h'

end General

/-- For the subalgebra `⊤`, the whole algebra, the completed tensor power `B^{⊗̂ n}` embeds into
`A^{⊗̂ n}`. -/
theorem completedPowerMap_top_val_injective (k : Type*) [CommRing k] {A : Type*} [Ring A]
    [Algebra k⟦X⟧ A] (n : ℕ) :
    Function.Injective (completedPowerMap k n (⊤ : Subalgebra k⟦X⟧ A).val.toLinearMap) :=
  completedPowerMap_subalgebraTop_injective k n

/-! ### The double of a finite group -/

section Double

open HopfAlgebra

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

/-- In `D(G)` the empty bottom tangle has the twisted value `1` only. -/
theorem isTwistedValue_nil_groupDouble_iff
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (ε : Fin 0 → ℤˣ) (J : k⟦X⟧) :
    IsTwistedValue k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) [] ε J ↔
      J = 1 :=
  isTwistedValue_nil_iff k hB (GroupDouble.isClaspPresentation k G)
    (GroupDouble.isTwistForm_twistPos k G hB) (GroupDouble.isTwistForm_twistNeg k G hB) ε J

/-- In `D(G)` the trivial bottom tangle with one component has the twisted value `1` only, for
each of the two signs. -/
theorem isTwistedValue_trivial_one_groupDouble_iff
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (s : ℤˣ) (J : k⟦X⟧) :
    IsTwistedValue k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) (trivial 1)
      (fun _ : Fin 1 => s) J ↔ J = 1 := by
  have h := isTwistedValue_trivial_one k hB (GroupDouble.isClaspPresentation k G)
    (GroupDouble.isTwistForm_twistPos k G hB) (GroupDouble.isTwistForm_twistNeg k G hB) s
  have e : (if s = 1 then GroupDouble.twistPos k G else GroupDouble.twistNeg k G) 1 = 1 := by
    split_ifs
    · exact GroupDouble.twistPos_one k G
    · exact GroupDouble.twistNeg_one k G
  rw [e] at h
  exact ⟨fun h' => IsTwistedValue.unique k h' h,
    fun h' => h' ▸ h⟩

/-- In `D(G)` the arc with a positive curl has, for the sign `1`, the twisted value
`T₊(r⁻¹)`, the number of the elements of `G` that are their own inverses, and for the sign `-1`
the twisted value `T₋(r⁻¹)`, the order of `G`: the sign chooses the twist form. -/
theorem isTwistedValue_kink_groupDouble_iff
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (s : ℤˣ) (J : k⟦X⟧) :
    IsTwistedValue k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) kink
      (fun _ : Fin 1 => s) J ↔
      J = if s = 1 then ((Finset.univ.filter fun a : G => a⁻¹ = a).card : k⟦X⟧)
        else (Fintype.card G : k⟦X⟧) := by
  rw [isTwistedValue_iff k hB (GroupDouble.isClaspPresentation k G)
    (GroupDouble.isTwistForm_twistPos k G hB) (GroupDouble.isTwistForm_twistNeg k G hB)
    (fun _ : Fin 1 => s) (completedPowerMap_top_val_injective k 1)
    ((GroupDouble.completedPowerMap_ribbonElementInv_eq_universalInvariant_kink k G).trans
      (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).symm),
    completedPowerForm_one]
  split_ifs
  · rw [GroupDouble.twistPos_ribbonElementInv]
  · rw [GroupDouble.twistNeg_ribbonElementInv]

/-- In the double of the symmetric group on three letters over `ℚ⟦X⟧` the arc with a positive
curl has the twisted value `4` for the sign `1` and the twisted value `6` for the sign `-1`. -/
theorem isTwistedValue_kink_groupDouble_perm
    (hB : IsCoreSubalgebra ℚ (GroupDouble.comul ℚ (Equiv.Perm (Fin 3))) (antipode ℚ⟦X⟧)
      (GroupDouble.rMatrix ℚ (Equiv.Perm (Fin 3))) 1
      (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3))))) (J : ℚ⟦X⟧) :
    (IsTwistedValue ℚ hB (GroupDouble.claspLeft ℚ (Equiv.Perm (Fin 3)))
        (GroupDouble.claspRight ℚ (Equiv.Perm (Fin 3))) kink (fun _ : Fin 1 => 1) J ↔ J = 4) ∧
      (IsTwistedValue ℚ hB (GroupDouble.claspLeft ℚ (Equiv.Perm (Fin 3)))
        (GroupDouble.claspRight ℚ (Equiv.Perm (Fin 3))) kink (fun _ : Fin 1 => -1) J ↔
          J = 6) := by
  rw [isTwistedValue_kink_groupDouble_iff, isTwistedValue_kink_groupDouble_iff, if_pos rfl,
    if_neg (by decide)]
  have h4 : (Finset.univ.filter fun a : Equiv.Perm (Fin 3) => a⁻¹ = a).card = 4 := by decide
  have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [h4, h6]
  norm_num

/-- With nothing assumed: the double of the symmetric group on three letters over `ℚ⟦X⟧` is a
core subalgebra of itself, and for it the arc with a positive curl has the twisted value `4`
for the sign `1` and the twisted value `6` for the sign `-1`, and no others. -/
theorem exists_isCoreSubalgebra_isTwistedValue_kink_groupDouble_perm :
    ∃ hB : IsCoreSubalgebra ℚ (GroupDouble.comul ℚ (Equiv.Perm (Fin 3))) (antipode ℚ⟦X⟧)
        (GroupDouble.rMatrix ℚ (Equiv.Perm (Fin 3))) 1
        (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3)))),
      ∀ J : ℚ⟦X⟧,
        (IsTwistedValue ℚ hB (GroupDouble.claspLeft ℚ (Equiv.Perm (Fin 3)))
            (GroupDouble.claspRight ℚ (Equiv.Perm (Fin 3))) kink (fun _ : Fin 1 => 1) J ↔
              J = 4) ∧
          (IsTwistedValue ℚ hB (GroupDouble.claspLeft ℚ (Equiv.Perm (Fin 3)))
            (GroupDouble.claspRight ℚ (Equiv.Perm (Fin 3))) kink (fun _ : Fin 1 => -1) J ↔
              J = 6) :=
  ⟨GroupDouble.isCoreSubalgebra ℚ _, isTwistedValue_kink_groupDouble_perm _⟩

/-- In `D(G)` every presentation of the clasp element gives every tangle the twisted values of
the standard one. -/
theorem isTwistedValue_groupDouble_iff_of_isClaspPresentation
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    {κ : Type} {d' d'' : κ → (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))}
    (hd : IsClaspPresentation k (antipode k⟦X⟧) (GroupDouble.rMatrix k G)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) d' d'')
    (d : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ) (J : k⟦X⟧) :
    IsTwistedValue k hB d' d'' d ε J ↔
      IsTwistedValue k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) d ε J := by
  have hc := GroupDouble.isClaspPresentation k G
  have key : ∀ (s : ℤˣ) T, IsTwistForm k hB d' d'' s T ↔
      IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) s T := fun s T =>
    (GroupDouble.isTwistForm_iff_of_isClaspPresentation k G hB hd s T).trans
      (GroupDouble.isTwistForm_iff_of_isClaspPresentation k G hB hc s T).symm
  constructor
  · rintro ⟨-, T, hT, hz⟩
    exact ⟨hc, T, fun s => (key s _).1 (hT s), hz⟩
  · rintro ⟨-, T, hT, hz⟩
    exact ⟨hd, T, fun s => (key s _).2 (hT s), hz⟩

/-- In `D(G)` the three presentations of the 3-sphere have the twisted value `1` only, whatever
the presentations of the clasp element used for each. -/
theorem isTwistedValue_sphere_groupDouble_any
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    {κ : Type} {d' d'' : κ → (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))}
    (hd : IsClaspPresentation k (antipode k⟦X⟧) (GroupDouble.rMatrix k G)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) d' d'') (s : ℤˣ) (J : k⟦X⟧) :
    (IsTwistedValue k hB d' d'' [] (Fin.elim0 : Fin 0 → ℤˣ) J ↔ J = 1) ∧
      (IsTwistedValue k hB d' d'' (trivial 1) (fun _ : Fin 1 => s) J ↔ J = 1) := by
  rw [isTwistedValue_groupDouble_iff_of_isClaspPresentation k G hB hd,
    isTwistedValue_groupDouble_iff_of_isClaspPresentation k G hB hd]
  exact ⟨isTwistedValue_nil_groupDouble_iff k G hB _ J,
    isTwistedValue_trivial_one_groupDouble_iff k G hB s J⟩

end Double

/-! ### Families that do not present the clasp element -/

section Neg

open HopfAlgebra

attribute [local instance] GroupDouble.isAdicComplete

/-- The clasp element has to be presented by the two families: in `D(G)` over `ℚ⟦X⟧` the
families `c'` and `-c''` are dual to each other for the opposite of the clasp form, but they
present the opposite of the clasp element, and no tangle has a twisted value for them. -/
theorem not_isTwistedValue_groupDouble_neg (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hB : IsCoreSubalgebra ℚ (GroupDouble.comul ℚ G) (antipode ℚ⟦X⟧) (GroupDouble.rMatrix ℚ G) 1
      (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ G)))
    (d : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ) (J : ℚ⟦X⟧) :
    ¬ IsTwistedValue ℚ hB (GroupDouble.claspLeft ℚ G) (fun p => -GroupDouble.claspRight ℚ G p)
      d ε J :=
  fun h => GroupDouble.not_isClaspPresentation_neg ℚ G two_ne_zero h.1

end Neg

/-! ### Surgery presentations by bottom tangles -/

section Topology

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The manifolds presented by the empty bottom tangle are exactly the oriented manifolds
diffeomorphic to the 3-sphere by a diffeomorphism preserving the orientations. -/
theorem isSurgeryTangle_nil_iff (ε : Fin 0 → ℤˣ) (o : Manifold.Orientation (𝓡 3) N) :
    IsSurgeryTangle [] ε N o ↔ (Manifold.sphereOrientation 3).Diffeomorphic o := by
  constructor
  · rintro ⟨-, -, K, -, hs⟩
    exact (Kirby.SurgerySanity.isSurgery_fin_zero_iff _ o).1 hs
  · intro h
    exact ⟨isClosureLink_nil.1, Subsingleton.elim _ _, _, isClosureLink_nil,
      (Kirby.SurgerySanity.isSurgery_fin_zero_iff _ o).2 h⟩

/-- The 3-sphere is presented by the empty bottom tangle. -/
theorem isSurgeryTangle_nil_sphere (ε : Fin 0 → ℤˣ) :
    IsSurgeryTangle [] ε (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) :=
  ⟨isClosureLink_nil.1, Subsingleton.elim _ _, _, isClosureLink_nil,
    Kirby.SurgerySanity.isSurgery_sphere_of_fin_zero _⟩

/-- The manifolds presented by the trivial bottom tangle with one component and the sign `ε`
are exactly the results of surgery along the trivial knot with framing `ε`: the framing `0` of
the closure is replaced by the sign. -/
theorem isSurgeryTangle_trivial_one_iff (ε : Fin 1 → ℤˣ) (o : Manifold.Orientation (𝓡 3) N) :
    IsSurgeryTangle (trivial 1) ε N o ↔
      Kirby.IsSurgery
        (⟨Knot.unknot.toSphere, fun _ => (ε 0 : ℤ)⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) N o := by
  constructor
  · rintro ⟨-, -, K, hK, hs⟩
    obtain ⟨hiso, -⟩ := (BottomClosureSanity.isClosureLink_trivial_one_iff K).1 hK
    refine Kirby.SurgerySanity.of_isotopic _ _ N o
      ⟨Equiv.refl _, fun _ => false, ?_, fun j => ?_⟩ hs
    · have h1 : ((K.toLink.sublink (Equiv.refl (Fin 1)).toEmbedding).reorient fun _ => false) =
          K.toLink := by
        ext i t
        rfl
      rw [h1]
      exact hiso
    · rw [Subsingleton.elim j 0]
      rfl
  · intro hs
    have hK : IsClosureLink (trivial 1) 1 ⟨Knot.unknot.toSphere, fun _ => 0⟩ :=
      (BottomClosureSanity.isClosureLink_trivial_one_iff _).2 ⟨Knot.Link.IsotopicB.refl _, rfl⟩
    refine ⟨hK.1, Matrix.ext fun i j => ?_, _, hK, ?_⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      decide
    · have e : (fun i : Fin 1 => ((ε i : ℤˣ) : ℤ)) = fun _ => ((ε 0 : ℤˣ) : ℤ) :=
        funext fun i => by rw [Subsingleton.elim i 0]
      rw [e]
      exact hs

/-- The 3-sphere is presented by the trivial bottom tangle with one component, with either
sign: surgery along the trivial knot with framing `1` or `-1` gives the 3-sphere. -/
theorem isSurgeryTangle_trivial_one_sphere (ε : Fin 1 → ℤˣ) :
    IsSurgeryTangle (trivial 1) ε (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) := by
  rw [isSurgeryTangle_trivial_one_iff, ← Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  refine Kirby.isSurgery_greatCircle ?_
  rcases Int.units_eq_one_or (ε 0) with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

/-- The change of the framings matters: with its own framing `0`, the closure of the trivial
bottom tangle with one component does not give the 3-sphere, whatever the orientation. -/
theorem not_isSurgery_of_isClosureLink_trivial_one
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsClosureLink (trivial 1) 1 K)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ Kirby.IsSurgery K (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  obtain ⟨hiso, hf⟩ := (BottomClosureSanity.isClosureLink_trivial_one_iff K).1 hK
  refine Kirby.SurgerySanity.not_isSurgery_sphere_of_isotopic_greatCircle
    ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ (fun t => Knot.SphereTube.coe_greatCircle 0 t) K
    ⟨Equiv.refl _, fun _ => false, ?_, fun j => ?_⟩ (by rw [hf]; decide) (by rw [hf]; decide) o
  · have h1 : ((K.toLink.sublink (Equiv.refl (Fin 1)).toEmbedding).reorient fun _ => false) =
        K.toLink := by
      ext i t
      rfl
    rw [h1, Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact hiso
  · rw [Subsingleton.elim ((Equiv.refl (Fin 1)) j) 0, hf]

/-- A manifold presented by a bottom tangle with one component is an integral homology
sphere. -/
theorem IsSurgeryTangle.isIntegralHomologySphere {d : List (List Diagram.Elementary)}
    {ε : Fin 1 → ℤˣ} {o : Manifold.Orientation (𝓡 3) N} (h : IsSurgeryTangle d ε N o) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨-, -, K, -, hs⟩ := h
  refine Kirby.SurgerySanity.isIntegralHomologySphere_of_framing _ N o hs ?_
  rcases Int.units_eq_one_or (ε 0) with h | h
  · exact Or.inl (by change ((ε 0 : ℤˣ) : ℤ) = 1; rw [h]; rfl)
  · exact Or.inr (by change ((ε 0 : ℤˣ) : ℤ) = -1; rw [h]; rfl)

/-- The linking matrix has to vanish: the arc with a positive curl, whose closure has framing
`1`, presents no manifold. -/
theorem not_isSurgeryTangle_kink (ε : Fin 1 → ℤˣ) (o : Manifold.Orientation (𝓡 3) N) :
    ¬ IsSurgeryTangle kink ε N o :=
  fun h => absurd (congrFun (congrFun h.2.1 0) 0) (by decide)

/-- The word has to draw a bottom tangle with the given number of components: the empty word
presents no manifold as a tangle with one component. -/
theorem not_isSurgeryTangle_nil_one (ε : Fin 1 → ℤˣ) (o : Manifold.Orientation (𝓡 3) N) :
    ¬ IsSurgeryTangle [] ε N o := by
  rintro ⟨hd, -⟩
  exact absurd hd (by decide)

/-- Euclidean 3-space, which is not compact, is presented by no bottom tangle. -/
theorem not_isSurgeryTangle_euclideanSpace (d : List (List Diagram.Elementary)) {n : ℕ}
    (ε : Fin n → ℤˣ) (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSurgeryTangle d ε (EuclideanSpace ℝ (Fin 3)) o := by
  rintro ⟨-, -, K, -, hs⟩
  exact Kirby.SurgerySanity.not_isSurgery_euclideanSpace _ o hs

/-- An oriented manifold diffeomorphic, by a diffeomorphism preserving the orientations, to a
manifold presented by a bottom tangle and signs is presented by the same tangle and signs. -/
theorem IsSurgeryTangle.of_diffeomorphic {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {d : List (List Diagram.Elementary)} {n : ℕ} {ε : Fin n → ℤˣ}
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    (h : IsSurgeryTangle d ε N o) (hd : o.Diffeomorphic o') : IsSurgeryTangle d ε N' o' := by
  obtain ⟨hd', h0, K, hK, hs⟩ := h
  exact ⟨hd', h0, K, hK, Kirby.SurgerySanity.of_diffeomorphic _ N N' o o' hs hd⟩

end Topology

/-! ### The invariant given by a core subalgebra -/

section Invariant

variable (k : Type v) [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {g : A} {B : Subalgebra k⟦X⟧ A} {ι : Type*} {c' c'' : ι → B}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The value in the form in which Habiro and Lê state that `J_M` is an invariant.  Let `T₊` and
`T₋` be the twist forms of the core subalgebra `B`, and let `(N, o)` be obtained from the
3-sphere by surgery along the closure `K` of a bottom tangle with zero linking matrix, drawn by
`d`, the framings being changed to the signs `εᵢ`.  If `z` is an element of `B^{⊗̂ n}` whose image
is the universal invariant of the tangle, then `(T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(z)` is a value of the
invariant of `(N, o)` given by `B`, when the form takes this value on every such element. -/
theorem ofCore_of_presentation (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm)
    {d : List (List Diagram.Elementary)} {n : ℕ} (ε : Fin n → ℤˣ)
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h0 : bottomLinkingMatrix d n = 0) (hK : IsClosureLink d n K)
    {o : Manifold.Orientation (𝓡 3) N}
    (hs : Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } N o)
    {z : completedPower k B n}
    (hz : completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n)
    (hall : ∀ z', completedPowerMap k n B.val.toLinearMap z' =
        completedPowerMap k n B.val.toLinearMap z →
      completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z' =
        completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z) :
    OfCore k hB c' c'' N o (completedPowerForm k (fun i => if ε i = 1 then Tp else Tm) z) :=
  ⟨n, d, ε, ⟨hK.1, h0, K, hK, hs⟩, isTwistedValue_of_lift k hB hc hp hm ε hz hall⟩

/-- A value for `(N, o)` is a value for every oriented manifold diffeomorphic to it by a
diffeomorphism preserving the orientations. -/
theorem OfCore.of_diffeomorphic {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {hB : IsCoreSubalgebra k Δ S R g B} {o : Manifold.Orientation (𝓡 3) N}
    {o' : Manifold.Orientation (𝓡 3) N'} {J : k⟦X⟧} (h : OfCore k hB c' c'' N o J)
    (hd : o.Diffeomorphic o') : OfCore k hB c' c'' N' o' J := by
  obtain ⟨n, d, ε, hs, hJ⟩ := h
  exact ⟨n, d, ε, IsSurgeryTangle.of_diffeomorphic hs hd, hJ⟩

/-- Euclidean 3-space, which is not compact, has no value. -/
theorem not_ofCore_euclideanSpace (hB : IsCoreSubalgebra k Δ S R g B)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (J : k⟦X⟧) :
    ¬ OfCore k hB c' c'' (EuclideanSpace ℝ (Fin 3)) o J := by
  rintro ⟨n, d, ε, hs, -⟩
  exact not_isSurgeryTangle_euclideanSpace d ε o hs

/-- A value computed from the empty bottom tangle is `1`, and then the manifold is the 3-sphere
up to a diffeomorphism preserving the orientations. -/
theorem eq_one_of_isSurgeryTangle_nil_of_isTwistedValue_nil
    (hB : IsCoreSubalgebra k Δ S R g B) {ε : Fin 0 → ℤˣ} {o : Manifold.Orientation (𝓡 3) N}
    {J : k⟦X⟧} (hs : IsSurgeryTangle [] ε N o) (hJ : IsTwistedValue k hB c' c'' [] ε J) :
    (Manifold.sphereOrientation 3).Diffeomorphic o ∧ J = 1 := by
  obtain ⟨hc, T, hT, -⟩ := id hJ
  exact ⟨(isSurgeryTangle_nil_iff ε o).1 hs,
    (isTwistedValue_nil_iff k hB hc (hT 1) (hT (-1)) ε J).1 hJ⟩

/-- The 3-sphere has the value `1`, through the empty bottom tangle, and the value `T_s(1)`,
through the trivial bottom tangle with one component and the sign `s`. -/
theorem ofCore_sphere (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') {Tp Tm : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hp : IsTwistForm k hB c' c'' 1 Tp) (hm : IsTwistForm k hB c' c'' (-1) Tm) (s : ℤˣ) :
    OfCore k hB c' c'' (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        1 ∧
      OfCore k hB c' c'' (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        ((if s = 1 then Tp else Tm) 1) :=
  ⟨⟨0, [], Fin.elim0, isSurgeryTangle_nil_sphere _,
      (isTwistedValue_nil_iff k hB hc hp hm _ 1).2 rfl⟩,
    1, trivial 1, fun _ => s, isSurgeryTangle_trivial_one_sphere _,
      isTwistedValue_trivial_one k hB hc hp hm s⟩

end Invariant

section InvariantDouble

open HopfAlgebra

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

/-- For the double `D(G)` of a finite group, a core subalgebra of itself, the 3-sphere has the
value `1`. -/
theorem ofCore_sphere_groupDouble
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    OfCore k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  ⟨0, [], Fin.elim0, isSurgeryTangle_nil_sphere _,
    (isTwistedValue_nil_groupDouble_iff k G hB _ 1).2 rfl⟩

/-- With nothing assumed: the double `D(G)` of a finite group is a core subalgebra of itself,
and for it the 3-sphere has the value `1`. -/
theorem exists_isCoreSubalgebra_ofCore_sphere_groupDouble :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      OfCore k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  ⟨GroupDouble.isCoreSubalgebra k G, ofCore_sphere_groupDouble k G _⟩

/-- For the double `D(G)`, the three presentations of the 3-sphere by the empty bottom tangle
and by the trivial bottom tangle with one component and the sign `1` or `-1` give the same
value `1`, as the invariance of `J_M` demands. -/
theorem isTwistedValue_sphere_groupDouble_iff
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (s : ℤˣ) (J : k⟦X⟧) :
    (IsSurgeryTangle [] (Fin.elim0 : Fin 0 → ℤˣ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) ∧
      (IsTwistedValue k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) []
        (Fin.elim0 : Fin 0 → ℤˣ) J ↔ J = 1)) ∧
    IsSurgeryTangle (trivial 1) (fun _ : Fin 1 => s) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) ∧
      (IsTwistedValue k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) (trivial 1)
        (fun _ : Fin 1 => s) J ↔ J = 1) :=
  ⟨⟨isSurgeryTangle_nil_sphere _, isTwistedValue_nil_groupDouble_iff k G hB _ J⟩,
    isSurgeryTangle_trivial_one_sphere _, isTwistedValue_trivial_one_groupDouble_iff k G hB s J⟩

/-- For the double `D(G)`, every oriented manifold diffeomorphic to the 3-sphere by a
diffeomorphism preserving the orientations has the value `1`. -/
theorem ofCore_groupDouble_of_diffeomorphic {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    (o : Manifold.Orientation (𝓡 3) N) (hd : (Manifold.sphereOrientation 3).Diffeomorphic o) :
    OfCore k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) N o 1 :=
  OfCore.of_diffeomorphic k (ofCore_sphere_groupDouble k G hB) hd

end InvariantDouble

section InvariantNeg

open HopfAlgebra

attribute [local instance] GroupDouble.isAdicComplete

/-- Without a presentation of the clasp element there is no value: for the families `c'` and
`-c''` of `D(G)` over `ℚ⟦X⟧` no manifold has a value. -/
theorem not_ofCore_groupDouble_neg (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hB : IsCoreSubalgebra ℚ (GroupDouble.comul ℚ G) (antipode ℚ⟦X⟧) (GroupDouble.rMatrix ℚ G) 1
      (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ G)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) (J : ℚ⟦X⟧) :
    ¬ OfCore ℚ hB (GroupDouble.claspLeft ℚ G) (fun p => -GroupDouble.claspRight ℚ G p) N o J := by
  rintro ⟨n, d, ε, -, h⟩
  exact not_isTwistedValue_groupDouble_neg G hB d ε J h

end InvariantNeg

/-! ### The invariant of Habiro and Lê -/

section Uh

open QuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsSimple}
  {w : List I} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {J : ℂ⟦X⟧}

/-- The word along which the R-matrix and `X_h` are formed is a longest reduced word. -/
theorem IsCoreInvariant.isLongestWord (h : IsCoreInvariant C hC w N o J) : C.IsLongestWord w :=
  h.1

/-- Only integral homology spheres have a value. -/
theorem IsCoreInvariant.isIntegralHomologySphere (h : IsCoreInvariant C hC w N o J) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N :=
  h.2.1

/-- A manifold with a value is the result of surgery on the 3-sphere along a framed link all of
whose framings are `1` or `-1`. -/
theorem IsCoreInvariant.exists_isSurgery (h : IsCoreInvariant C hC w N o J) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧ Kirby.IsSurgery L N o := by
  obtain ⟨-, -, B, hB, ι, c', c'', -, n, d, ε, ⟨-, -, K, -, hs⟩, -⟩ := h
  refine ⟨n, _, fun i => ?_, hs⟩
  rcases Int.units_eq_one_or (ε i) with h | h
  · exact Or.inl (by change ((ε i : ℤˣ) : ℤ) = 1; rw [h]; rfl)
  · exact Or.inr (by change ((ε i : ℤˣ) : ℤ) = -1; rw [h]; rfl)

/-- The invariant is an invariant of oriented manifolds up to diffeomorphism: a value for
`(N, o)` is a value for every oriented manifold diffeomorphic to it by a diffeomorphism
preserving the orientations. -/
theorem IsCoreInvariant.of_diffeomorphic {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {o' : Manifold.Orientation (𝓡 3) N'} (h : IsCoreInvariant C hC w N o J)
    (hd : o.Diffeomorphic o') : IsCoreInvariant C hC w N' o' J := by
  obtain ⟨hw, hN, B, hB, ι, c', c'', hX, hJ⟩ := h
  obtain ⟨f, -⟩ := id hd
  exact ⟨hw, hN.of_homeomorph f.toHomeomorph (by simp), B, hB, ι, c', c'', hX,
    OfCore.of_diffeomorphic ℂ hJ hd⟩

/-- Euclidean 3-space, which is not compact, has no value. -/
theorem not_isCoreInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (J : ℂ⟦X⟧) :
    ¬ IsCoreInvariant C hC w (EuclideanSpace ℝ (Fin 3)) o J := by
  rintro ⟨-, -, B, hB, ι, c', c'', -, hJ⟩
  exact not_ofCore_euclideanSpace ℂ hB o J hJ

/-- Real projective 3-space, whose first homology group has order two, has no value. -/
theorem not_isCoreInvariant_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (J : ℂ⟦X⟧) :
    ¬ IsCoreInvariant C hC w (Manifold3.SphereQuotient Quaternion.signSubgroup) o J :=
  fun h => Manifold3.not_isIntegralHomologySphere_projectiveSpace h.2.1

/-- The invariant of Habiro and Lê is the invariant given by the core subalgebra `X_h`.  Let `w`
be a longest reduced word and `B` a subalgebra of `U_√h` with underlying module `X_h` that is a
core subalgebra, for the coproduct, the antipode, the R-matrix along `w` and the balanced
element `K_{-2ρ}`.  Then every value of the invariant given by `B`, for a presentation of its
clasp element, on an integral homology sphere is a value of the invariant of Habiro and Lê; with
`ofCore_of_presentation` this is the value `(T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(z)` in the form of their
statement. -/
theorem isCoreInvariant_of_ofCore (hw : C.IsLongestWord w)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N) {B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)}
    (hX : Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w)
    (hB : IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
      (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B)
    {ι : Type} {c' c'' : ι → B} (h : OfCore ℂ hB c' c'' N o J) : IsCoreInvariant C hC w N o J :=
  ⟨hw, hN, B, hB, ι, c', c'', hX, h⟩

/-- For `U_√h` the choices in the definition do not matter, with nothing assumed: `U_√h` has the
topological basis `e_h(n)`, so a tangle and signs have at most one value over all core subalgebras
with underlying module `X_h` and all presentations of the clasp element. -/
theorem eq_of_isTwistedValue_uhSqrt (hw : C.IsLongestWord w) {B B' : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)}
    (hX : Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w)
    (hX' : Subalgebra.toSubmodule B' = UhSqrt.coreSubmodule ℂ C w)
    {hB : IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
      (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B}
    {hB' : IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
      (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B'}
    {ι κ : Type*} {c' c'' : ι → B} {d' d'' : κ → B'} {d : List (List Diagram.Elementary)} {n : ℕ}
    {ε : Fin n → ℤˣ} {J' : ℂ⟦X⟧} (h : IsTwistedValue ℂ hB c' c'' d ε J)
    (h' : IsTwistedValue ℂ hB' d' d'' d ε J') : J = J' := by
  obtain rfl : B = B' := Subalgebra.toSubmodule_injective (hX.trans hX'.symm)
  exact IsTwistedValue.eq_of_presentations ℂ
    (Checks.SqrtBasis.isTopologicalBasis_uhSqrt ℂ C hw) h h'

/-- The 3-sphere.  Let `w` be a longest reduced word and `B` a subalgebra of `U_√h` with
underlying module `X_h` that is a core subalgebra, with twist forms `T₊` and `T₋` for a
presentation of its clasp element.  Then `1` is a value of the invariant of the 3-sphere,
through the empty bottom tangle, and so are `T₊(1)` and `T₋(1)`, through the trivial knot with
framing `1` or `-1`: the invariance of `J_M` says that the twist forms have the value `1` at the
unit. -/
theorem isCoreInvariant_sphere (hw : C.IsLongestWord w) {B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)}
    (hX : Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w)
    (hB : IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
      (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B)
    {ι : Type} {c' c'' : ι → B}
    (hc : IsClaspPresentation ℂ (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
      (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w) B c' c'')
    {Tp Tm : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧} (hp : IsTwistForm ℂ hB c' c'' 1 Tp)
    (hm : IsTwistForm ℂ hB c' c'' (-1) Tm) :
    IsCoreInvariant C hC w (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 ∧
      IsCoreInvariant C hC w (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (Tp 1) ∧
      IsCoreInvariant C hC w (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (Tm 1) := by
  have hp1 := (ofCore_sphere ℂ hB hc hp hm 1).2
  have hm1 := (ofCore_sphere ℂ hB hc hp hm (-1)).2
  rw [if_pos rfl] at hp1
  rw [if_neg (by decide)] at hm1
  exact ⟨⟨hw, Manifold3.isIntegralHomologySphere_sphere, B, hB, ι, c', c'', hX,
      (ofCore_sphere ℂ hB hc hp hm 1).1⟩,
    ⟨hw, Manifold3.isIntegralHomologySphere_sphere, B, hB, ι, c', c'', hX, hp1⟩,
    ⟨hw, Manifold3.isIntegralHomologySphere_sphere, B, hB, ι, c', c'', hX, hm1⟩⟩

/-- For `𝔰𝔩₂` the three presentations of the 3-sphere give one value: for every core subalgebra
of `U_√h` and every presentation of its clasp element with twist forms, the empty tangle and the
trivial knot with framing `1` or `-1` have the twisted value `1` only. -/
theorem isTwistedValue_sphere_rankOne [Subsingleton I] (hw : C.IsLongestWord w)
    {B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)}
    (hB : IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
      (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B)
    {ι : Type} {c' c'' : ι → B}
    (hc : IsClaspPresentation ℂ (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
      (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w) B c' c'')
    {Tp Tm : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧} (hp : IsTwistForm ℂ hB c' c'' 1 Tp)
    (hm : IsTwistForm ℂ hB c' c'' (-1) Tm) (s : ℤˣ) (J : ℂ⟦X⟧) :
    (IsTwistedValue ℂ hB c' c'' [] (Fin.elim0 : Fin 0 → ℤˣ) J ↔ J = 1) ∧
      (IsTwistedValue ℂ hB c' c'' (trivial 1) (fun _ : Fin 1 => s) J ↔ J = 1) := by
  refine ⟨isTwistedValue_nil_iff ℂ hB hc hp hm _ J, ?_⟩
  have h := isTwistedValue_trivial_one ℂ hB hc hp hm s
  have e : (if s = 1 then Tp else Tm) 1 = 1 := by
    obtain rfl := hw.eq_singleton hC.2.2.choose
    split_ifs
    · exact UhB.twistForm_one C _ hC.1 _ _ hB hp
    · exact UhB.twistForm_one C _ hC.1 _ _ hB hm
  rw [e] at h
  exact ⟨fun h' => IsTwistedValue.unique ℂ h' h, fun h' => h' ▸ h⟩

end Uh

end Hadic.CoreInvariantSanity
