/-
Tests for reduced odd Khovanov homology.
-/
import Canon.FurtherTheorems.ReducedOdd
import Canon.Khovanov.Odd.Homology.Sanity
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Reduction

/-!
# Tests for reduced odd Khovanov homology

* The reduced chains and the multiples of the circle through a point are subcomplexes.
* The odd Khovanov homology of a diagram with a point is the sum of two copies of the reduced one.
* Wedge product with the circle through a point identifies the two homologies, for every point.
* The difference of two circles lies in the reduced algebra, a single circle does not.
* The unknot has one group, in bidegree `(0, 0)`; two disjoint circles have two, in `(0, 1)` and
  `(0, -1)`, and the Hopf link has two, in `(0, 1)` and `(2, 5)`.
* Boundaries are zero: a group of the diagram with one negative crossing vanishes although it has a
  cycle.  Boundaries of chains outside the subcomplex are not.
* The splitting fails for the empty diagram.
-/

noncomputable section

namespace FurtherTheorems.ReducedOdd.Tests

open Diagram OddKhovanov

universe u

section General

variable (R : Type u) [CommRing R]

/-- The chains of the reduced complex are those that the contraction with the sum of the circles
kills. -/
theorem pi_reducedExterior {D : PD} (p : D.Dart ⊕ Fin D.loops) :
    Submodule.pi Set.univ (fun s => (reducedExterior R D s).toSubmodule) =
      LinearMap.ker (chainContraction R D) := by
  ext x
  rw [mem_ker_chainContraction_iff p]
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const]
  rfl

variable {R}

/-- The homology of a subcomplex as a subquotient of the chains. -/
theorem nonempty_subcomplexHomology_equiv {D : PD} {o : D.Orientation} {a : Arrows D}
    {ε : Edge D → ℤˣ} {S : ∀ s : D.State, Submodule R (CircleExterior R D s)}
    {K : Submodule R (ChainGroup R D)} (h : Submodule.pi Set.univ S = K) (i j : ℤ) :
    Nonempty (subcomplexHomology R D o a ε S i j ≃ₗ[R]
      Subquotient (differential R a ε) (chainPiece R D o (i - 1) j ⊓ K)
        (chainPiece R D o i j ⊓ K)) := by
  subst h
  exact ⟨LinearEquiv.refl R _⟩

/-- The reduced homology as a subquotient of the chains. -/
theorem nonempty_reducedHomology_equiv {D : PD} (p : D.Dart ⊕ Fin D.loops) {o : D.Orientation}
    {a : Arrows D} {ε : Edge D → ℤˣ} (i : ℤ) {j j' : ℤ} (hj : j + 1 = j') :
    Nonempty (reducedHomology R D o a ε i j ≃ₗ[R]
      Subquotient (differential R a ε)
        (chainPiece R D o (i - 1) j' ⊓ LinearMap.ker (chainContraction R D))
        (chainPiece R D o i j' ⊓ LinearMap.ker (chainContraction R D))) := by
  subst hj
  exact nonempty_subcomplexHomology_equiv (pi_reducedExterior R p) i (j + 1)

/-- Property. The odd Khovanov homology of a diagram with a point is the sum of two copies of the
reduced one. -/
theorem nonempty_homology_equiv_reduced {D : PD} (p : D.Dart ⊕ Fin D.loops) (o : D.Orientation)
    (a : Arrows D) (ε : Edge D → ℤˣ) (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R]
      reducedHomology R D o a ε i (j - 1) × reducedHomology R D o a ε i (j + 1)) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_prod (R := R) p o a ε i (j := j) (j' := j + 2) rfl
  obtain ⟨f⟩ := nonempty_reducedHomology_equiv (R := R) p (o := o) (a := a) (ε := ε) i
    (show j - 1 + 1 = j by ring)
  obtain ⟨g⟩ := nonempty_reducedHomology_equiv (R := R) p (o := o) (a := a) (ε := ε) i
    (show j + 1 + 1 = j + 2 by ring)
  exact ⟨e.trans (f.symm.prodCongr g.symm)⟩

/-- The circle of a point, as a point of the diagram. -/
theorem exists_pointCircle_eq {D : PD} (p : D.Edge) :
    ∃ q : D.Dart ⊕ Fin D.loops, ∀ s, D.circleOf s p = pointCircle q s := by
  rcases p with p | l
  · induction p using Quotient.inductionOn with
    | h d => exact ⟨Sum.inl d, fun _ => rfl⟩
  · exact ⟨Sum.inr l, fun _ => rfl⟩

/-- The multiples of the circle through a point are the chains that the product with it kills. -/
theorem pi_range_mulLeft {D : PD} {p : D.Edge} {q : D.Dart ⊕ Fin D.loops}
    (h : ∀ s, D.circleOf s p = pointCircle q s) :
    Submodule.pi Set.univ (fun s => LinearMap.range (LinearMap.mulLeft R
      (ExteriorAlgebra.ι R (Finsupp.single (D.circleOf s p) 1)))) =
      LinearMap.ker (pointProduct R q) := by
  ext x
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const, LinearMap.mem_ker, LinearMap.mem_range,
    h, LinearMap.mulLeft_apply]
  constructor
  · intro hx
    funext s
    obtain ⟨y, hy⟩ := hx s
    rw [pointProduct, signedEnd_apply, LinearMap.mulLeft_apply, ← hy, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
    rfl
  · intro hx s
    have h0 := congrFun (chainContraction_pointProduct_add q x) s
    rw [hx, map_zero, zero_add, pointProduct, chainContraction, signedEnd_signedEnd] at h0
    exact ⟨_, h0⟩

/-- Property. The reduced chains and the multiples of the circle through a point form
subcomplexes. -/
theorem map_differential_le {D : PD} (p : D.Edge) (a : Arrows D) (ε : Edge D → ℤˣ) :
    (Submodule.pi Set.univ fun s => (reducedExterior R D s).toSubmodule).map (differential R a ε) ≤
        Submodule.pi Set.univ (fun s => (reducedExterior R D s).toSubmodule) ∧
      (Submodule.pi Set.univ fun s => LinearMap.range (LinearMap.mulLeft R
          (ExteriorAlgebra.ι R (Finsupp.single (D.circleOf s p) 1)))).map (differential R a ε) ≤
        Submodule.pi Set.univ (fun s => LinearMap.range (LinearMap.mulLeft R
          (ExteriorAlgebra.ι R (Finsupp.single (D.circleOf s p) 1)))) := by
  obtain ⟨q, hq⟩ := exists_pointCircle_eq p
  rw [pi_reducedExterior R q, pi_range_mulLeft hq]
  constructor <;> rintro _ ⟨x, hx, rfl⟩
  · rw [LinearMap.mem_ker, chainContraction_differential, LinearMap.mem_ker.1 hx, map_zero]
  · rw [LinearMap.mem_ker, pointProduct_differential, LinearMap.mem_ker.1 hx, map_zero]

/-- Property. Wedge product with the circle through a point identifies the reduced homology with the
homology of the multiples of that circle, whatever the point. -/
theorem nonempty_pointedHomology_equiv {D : PD} (p : D.Edge) (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (i j : ℤ) :
    Nonempty (pointedHomology R D o a ε p i j ≃ₗ[R] reducedHomology R D o a ε i j) := by
  obtain ⟨q, hq⟩ := exists_pointCircle_eq p
  obtain ⟨e⟩ := nonempty_subcomplexHomology_equiv (R := R) (o := o) (a := a) (ε := ε)
    (pi_range_mulLeft hq) i (j - 1)
  obtain ⟨f⟩ := nonempty_reducedHomology_equiv (R := R) q (o := o) (a := a) (ε := ε) i
    (j := j) rfl
  obtain ⟨g⟩ := nonempty_subquotient_equiv (d := differential R a ε)
    (P₀ := chainPiece R D o (i - 1) (j - 1)) (P := chainPiece R D o i (j - 1))
    (Q₀ := chainPiece R D o (i - 1) (j + 1)) (Q := chainPiece R D o i (j + 1))
    chainContraction_chainContraction (pointProduct_pointProduct q)
    (chainContraction_pointProduct_add q) (chainContraction_differential a ε)
    (pointProduct_differential q a ε) (fun _ => chainContraction_mem o (by ring))
    (fun _ => pointProduct_mem q o (by ring)) (fun _ => chainContraction_mem o (by ring))
    (fun _ => pointProduct_mem q o (by ring))
  exact ⟨e.trans (g.trans f.symm)⟩

/-- The factors of a trivial module are trivial. -/
theorem subsingleton_of_equiv_prod {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] (e : Nonempty (M ≃ₗ[R] N × P))
    (h : Subsingleton M) : Subsingleton N ∧ Subsingleton P := by
  obtain ⟨e⟩ := e
  have := e.symm.toEquiv.subsingleton
  exact ⟨(Function.LeftInverse.injective (g := Prod.fst (α := N) (β := P))
    (f := fun x => (x, 0)) fun _ => rfl).subsingleton,
    (Function.LeftInverse.injective (g := Prod.snd (α := N) (β := P))
    (f := fun x => (0, x)) fun _ => rfl).subsingleton⟩

/-- Where the homology vanishes two degrees further up, the reduced homology is the homology one
degree up. -/
theorem nonempty_reducedHomology_equiv_add {D : PD} (p : D.Dart ⊕ Fin D.loops) (o : D.Orientation)
    (a : Arrows D) (ε : Edge D → ℤˣ) (i : ℤ) {j j₁ j₃ : ℤ} (h₁ : j₁ = j + 1) (h₃ : j₃ = j₁ + 2)
    (h : Subsingleton (homology R D o a ε i j₃)) :
    Nonempty (reducedHomology R D o a ε i j ≃ₗ[R] homology R D o a ε i j₁) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_reduced (R := R) p o a ε i j₁
  have h2 := (subsingleton_of_equiv_prod (nonempty_homology_equiv_reduced (R := R) p o a ε i
    j₃) h).1
  rw [show j₃ - 1 = j₁ + 1 by omega] at h2
  rw [show j₁ - 1 = j by omega] at e
  have : Unique (reducedHomology R D o a ε i (j₁ + 1)) := ⟨⟨0⟩, fun _ => h2.elim _ _⟩
  exact ⟨(e ≪≫ₗ LinearEquiv.prodUnique).symm⟩

/-- Where the homology vanishes two degrees further down, the reduced homology is the homology one
degree down. -/
theorem nonempty_reducedHomology_equiv_sub {D : PD} (p : D.Dart ⊕ Fin D.loops) (o : D.Orientation)
    (a : Arrows D) (ε : Edge D → ℤˣ) (i : ℤ) {j j₁ j₃ : ℤ} (h₁ : j₁ = j - 1) (h₃ : j₃ = j₁ - 2)
    (h : Subsingleton (homology R D o a ε i j₃)) :
    Nonempty (reducedHomology R D o a ε i j ≃ₗ[R] homology R D o a ε i j₁) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_reduced (R := R) p o a ε i j₁
  have h2 := (subsingleton_of_equiv_prod (nonempty_homology_equiv_reduced (R := R) p o a ε i
    j₃) h).2
  rw [show j₃ + 1 = j₁ - 1 by omega] at h2
  rw [show j₁ + 1 = j by omega] at e
  have : Unique (reducedHomology R D o a ε i (j₁ - 1)) := ⟨⟨0⟩, fun _ => h2.elim _ _⟩
  exact ⟨(e ≪≫ₗ LinearEquiv.uniqueProd).symm⟩

end General

section Unknot

open HomologySanity

variable (R : Type) [CommRing R] (dir : Fin 1 → Bool) (a : Arrows Example.unknot)
  (ε : Edge Example.unknot → ℤˣ)

/-- Value. The reduced homology of the unknot without crossings vanishes outside the bidegree
`(0, 0)`. -/
theorem subsingleton_reducedHomology_unknot {i j : ℤ} (h : ¬ (i = 0 ∧ j = 0)) :
    Subsingleton (reducedHomology R Example.unknot (circleOrientation dir) a ε i j) := by
  by_cases hj : i = 0 ∧ (j + 1 = 1 ∨ j + 1 = -1)
  · have h1 := (subsingleton_of_equiv_prod (nonempty_homology_equiv_reduced (R := R)
      (.inr (0 : Fin 1)) (circleOrientation dir) a ε i (j - 1))
      (subsingleton_homology_circle R dir a ε (by omega))).2
    rwa [sub_add_cancel] at h1
  · have h1 := (subsingleton_of_equiv_prod (nonempty_homology_equiv_reduced (R := R)
      (.inr (0 : Fin 1)) (circleOrientation dir) a ε i (j + 1))
      (subsingleton_homology_circle R dir a ε hj)).1
    rwa [add_sub_cancel_right] at h1

/-- Value. In the bidegree `(0, 0)` the reduced homology of the unknot is one copy of `R`. -/
theorem nonempty_reducedHomology_unknot_equiv :
    Nonempty (reducedHomology R Example.unknot (circleOrientation dir) a ε 0 0 ≃ₗ[R] R) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_reduced (R := R) (.inr (0 : Fin 1))
    (circleOrientation dir) a ε 0 1
  obtain ⟨f⟩ := nonempty_homology_circle_equiv R dir a ε 0
  have h2 := subsingleton_reducedHomology_unknot R dir a ε (i := 0) (j := 2) (by omega)
  have : Unique (reducedHomology R Example.unknot (circleOrientation dir) a ε 0 (1 + 1)) :=
    ⟨⟨0⟩, fun _ => h2.elim _ _⟩
  exact ⟨(LinearEquiv.prodUnique.symm.trans e.symm).trans f⟩

/-- Value. The homology of the multiples of the circle of the unknot is one copy of `R` in bidegree
`(0, 0)`, and zero elsewhere. -/
theorem pointedHomology_unknot (p : Example.unknot.Edge) :
    Nonempty (pointedHomology R Example.unknot (circleOrientation dir) a ε p 0 0 ≃ₗ[R] R) ∧
      ∀ i j : ℤ, ¬ (i = 0 ∧ j = 0) →
        Subsingleton (pointedHomology R Example.unknot (circleOrientation dir) a ε p i j) := by
  have h := nonempty_pointedHomology_equiv (R := R) p (circleOrientation dir) a ε
  refine ⟨?_, fun i j hij => ?_⟩
  · obtain ⟨e⟩ := h 0 0
    obtain ⟨f⟩ := nonempty_reducedHomology_unknot_equiv R dir a ε
    exact ⟨e.trans f⟩
  · obtain ⟨e⟩ := h i j
    have := subsingleton_reducedHomology_unknot R dir a ε hij
    exact e.toEquiv.subsingleton

end Unknot

section Components

open HomologySanity

/-- A group without boundaries is a copy of `ℤ` if its cycles are the multiples of one chain, on
which some linear form is one. -/
theorem nonempty_subcomplexHomology_equiv_int {D : PD} {o : D.Orientation} {a : Arrows D}
    {ε : Edge D → ℤˣ} {S : ∀ s : D.State, Submodule ℤ (CircleExterior ℤ D s)} {i j : ℤ}
    {g : ChainGroup ℤ D} (φ : ChainGroup ℤ D →ₗ[ℤ] ℤ) (hφ : φ g = 1)
    (hb : chainPiece ℤ D o (i - 1) j = ⊥)
    (hg : LinearMap.ker (differential ℤ a ε) ⊓ (chainPiece ℤ D o i j ⊓ Submodule.pi Set.univ S) =
      Submodule.span ℤ {g}) :
    Nonempty (subcomplexHomology ℤ D o a ε S i j ≃ₗ[ℤ] ℤ) := by
  refine ⟨Submodule.quotEquivOfEqBot _ ?_ ≪≫ₗ
    LinearEquiv.ofEq _ _ (hg.trans (LinearMap.range_toSpanSingleton g).symm) ≪≫ₗ
    (LinearEquiv.ofInjective (LinearMap.toSpanSingleton ℤ _ g)
      (Function.LeftInverse.injective (g := φ) fun n => by
        rw [LinearMap.toSpanSingleton_apply, map_smul, hφ, smul_eq_mul, mul_one])).symm⟩
  rw [hb, bot_inf_eq, Submodule.map_bot, Submodule.comap_bot, Submodule.ker_subtype]

/-- The component at the vertex `s` of a chain of one bidegree lies in one exterior power. -/
theorem apply_mem_exteriorPower {D : PD} {o : D.Orientation} {i j : ℤ} {x : ChainGroup ℤ D}
    (hx : x ∈ chainPiece ℤ D o i j) (s : D.State) (k : ℕ)
    (hk : (Fintype.card (D.Circle s) : ℤ) - 2 * k +
      (Finset.univ.filter fun c => s c = true).card +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) :
    x s ∈ ⋀[ℤ]^k (D.Circle s →₀ ℤ) :=
  mem_of_mem_biSup ((mem_chainPiece_iff o i j x).1 hx s) fun l hl => by
    obtain rfl : l = k := by have := hl.2; omega
    exact le_rfl

/-- The component is zero if no exterior power has the right bidegree. -/
theorem apply_eq_zero_or_mem_exteriorPower {D : PD} {o : D.Orientation} {i j : ℤ}
    {x : ChainGroup ℤ D} (hx : x ∈ chainPiece ℤ D o i j) (s : D.State) :
    x s = 0 ∨ ∃ k : ℕ, x s ∈ ⋀[ℤ]^k (D.Circle s →₀ ℤ) ∧
      ((Finset.univ.filter fun c => s c = true).card : ℤ) -
          (Finset.univ.filter fun c => D.sign o c = -1).card = i ∧
        (Fintype.card (D.Circle s) : ℤ) - 2 * k + (Finset.univ.filter fun c => s c = true).card +
            (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j := by
  refine or_iff_not_imp_right.2 fun h => (Submodule.mem_bot ℤ).1
    (mem_of_mem_biSup ((mem_chainPiece_iff o i j x).1 hx s) fun k hk => ?_)
  exact absurd ⟨k, apply_mem_exteriorPower hx s k hk.2, hk⟩ h

/-- In exterior degree zero the component is a multiple of the unit. -/
theorem exists_smul_one_eq {D : PD} {o : D.Orientation} {i j : ℤ} {x : ChainGroup ℤ D}
    (hx : x ∈ chainPiece ℤ D o i j) (s : D.State)
    (hk : (Fintype.card (D.Circle s) : ℤ) - 2 * (0 : ℕ) +
      (Finset.univ.filter fun c => s c = true).card +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) :
    ∃ n : ℤ, x s = n • 1 := by
  have h := apply_mem_exteriorPower hx s 0 hk
  rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_range] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← hn, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]⟩

/-- In exterior degree one and on two circles, the reduced elements are the multiples of the
difference of the circles. -/
theorem exists_smul_sub_eq {D : PD} {s : D.State} {c c' : D.Circle s} (hcc : ∀ C, C = c ∨ C = c')
    (hne : c ≠ c') {y : CircleExterior ℤ D s} (hy : y ∈ ⋀[ℤ]^1 (D.Circle s →₀ ℤ))
    (hr : y ∈ reducedExterior ℤ D s) :
    ∃ n : ℤ, y = n • ExteriorAlgebra.ι ℤ (Finsupp.single c 1 - Finsupp.single c' 1) := by
  rw [ExteriorAlgebra.exteriorPower, pow_one] at hy
  obtain ⟨v, rfl⟩ := hy
  have hsum : v c + v c' = 0 := by
    have h := (contractLeft_eq_zero_iff_mem_adjoin (circleSum_single ℤ c 1) _).2 hr
    rw [show ExteriorAlgebra.ι ℤ v = CliffordAlgebra.ι (0 : QuadraticForm ℤ _) v from rfl,
      CliffordAlgebra.contractLeft_ι, map_eq_zero_iff _ (ExteriorAlgebra.algebraMap_leftInverse
        _).injective, circleSum, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_eq_add c c' hne fun C hC => absurd (hcc C) (by tauto)] at h
    simpa using h
  refine ⟨v c, ?_⟩
  rw [← map_smul]
  congr 1
  ext C
  rcases hcc C with rfl | rfl
  · simp [Finsupp.single_eq_of_ne hne]
  · simp [Finsupp.single_eq_of_ne hne.symm]
    linarith

/-- In exterior degrees from the number of circles on there are no reduced elements but zero. -/
theorem eq_zero_of_card_le {D : PD} {s : D.State} {k : ℕ} (h : Fintype.card (D.Circle s) ≤ k)
    (c : D.Circle s) {y : CircleExterior ℤ D s} (hy : y ∈ ⋀[ℤ]^k (D.Circle s →₀ ℤ))
    (hr : y ∈ reducedExterior ℤ D s) : y = 0 := by
  have h1 := ExteriorAlgebra.ι_mul_contractLeft_add (circleSum_single ℤ c 1) y
  rw [(contractLeft_eq_zero_iff_mem_adjoin (circleSum_single ℤ c 1) _).2 hr, mul_zero,
    zero_add] at h1
  have h2 : ExteriorAlgebra.ι ℤ (Finsupp.single c 1) * y ∈ ⋀[ℤ]^(k + 1) (D.Circle s →₀ ℤ) := by
    rw [ExteriorAlgebra.exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul ⟨_, rfl⟩ hy
  have : IsEmpty (Set.powersetCard (Fin (Fintype.card (D.Circle s))) (k + 1)) := ⟨fun t => by
    have h3 := Finset.card_le_univ t.1
    rw [Fintype.card_fin, t.2] at h3
    omega⟩
  have : Subsingleton (⋀[ℤ]^(k + 1) (D.Circle s →₀ ℤ)) :=
    ((Finsupp.basisSingleOne.reindex (Fintype.equivFin _)).exteriorPower
      (n := k + 1)).repr.toEquiv.subsingleton
  rw [← h1, show ExteriorAlgebra.ι ℤ (Finsupp.single c 1) * y = 0 from
    congrArg Subtype.val (Subsingleton.elim (⟨_, h2⟩ : ⋀[ℤ]^(k + 1) (D.Circle s →₀ ℤ)) 0), map_zero]

/-- A chain of a height at which there is one vertex is given by its component there. -/
theorem eq_smul_single {D : PD} {o : D.Orientation} {i j : ℤ} {x : ChainGroup ℤ D}
    (hx : x ∈ chainPiece ℤ D o i j) (s : D.State)
    (hs : ∀ t, t ≠ s → ((Finset.univ.filter fun c => t c = true).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card ≠ i) {n : ℤ} {y : CircleExterior ℤ D s}
    (h : x s = n • y) : x = n • single s y := funext fun t => by
  rcases eq_or_ne t s with rfl | ht
  · rw [Pi.smul_apply, (single_apply t t y).1, h]
  · rw [Pi.smul_apply, (single_apply s t y).2 ht, smul_zero, apply_eq_zero_of_height hx t (hs t ht)]

/-- The unit at a vertex is a reduced chain. -/
theorem single_one_mem {D : PD} {o : D.Orientation} {i j : ℤ} (s : D.State)
    (hi : ((Finset.univ.filter fun c => s c = true).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card = i)
    (hj : (Fintype.card (D.Circle s) : ℤ) - 2 * (0 : ℕ) +
      (Finset.univ.filter fun c => s c = true).card +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) :
    single s 1 ∈ chainPiece ℤ D o i j ⊓
      Submodule.pi Set.univ fun s => (reducedExterior ℤ D s).toSubmodule := by
  refine ⟨single_mem_chainPiece o i j s 0 hi hj ?_, fun t _ => ?_⟩
  · rw [ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.one_le.1 le_rfl
  · rcases eq_or_ne t s with rfl | ht
    · rw [(single_apply t t _).1]
      exact one_mem (reducedExterior ℤ D t)
    · rw [(single_apply s t _).2 ht]
      exact zero_mem _

/-- The differential at a vertex at which one edge starts. -/
theorem differential_single_of_unique {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ) {f : Edge D}
    (h : ∀ e : Edge D, e.source = f.source → e = f) (y : CircleExterior ℤ D f.source) :
    differential ℤ a ε (single f.source y) = (ε f : ℤ) • single f.target (edgeMap ℤ a f y) := by
  rw [differential_single, Finset.sum_eq_single f (fun e _ he => ?_)
    (fun h => absurd (Finset.mem_univ _) h), (single_apply f.source f.source y).1, Int.cast_id]
  rw [(single_apply f.source e.source y).2 fun h' => he (h e h')]
  simp [single]

end Components

section Values

open HomologySanity EdgeMapSanity

/-- Value. The difference of two circles lies in the reduced algebra, a single circle does not. -/
theorem reducedExterior_values {D : PD} {s : D.State} (C C' : D.Circle s) :
    ExteriorAlgebra.ι ℤ (Finsupp.single C 1 - Finsupp.single C' 1) ∈ reducedExterior ℤ D s ∧
      ExteriorAlgebra.ι ℤ (Finsupp.single C 1) ∉ reducedExterior ℤ D s := by
  refine ⟨Algebra.subset_adjoin ⟨_, by simp, rfl⟩, fun h => ?_⟩
  have h1 := (contractLeft_eq_zero_iff_mem_adjoin (circleSum_single ℤ C 1) _).2 h
  rw [show ExteriorAlgebra.ι ℤ (Finsupp.single C (1 : ℤ)) =
    CliffordAlgebra.ι (0 : QuadraticForm ℤ (D.Circle s →₀ ℤ)) (Finsupp.single C 1) from rfl,
    CliffordAlgebra.contractLeft_ι, circleSum_single, map_one] at h1
  exact one_ne_zero h1

/-- Value. Boundaries are zero: on the negative kink the difference of the two circles at the second
vertex spans the reduced chains of bidegree `(0, -2)`, and it is the boundary of the unit at the
first. -/
theorem subsingleton_reducedHomology_kinkNeg (ε : Edge Example.kinkNeg → ℤˣ) :
    Subsingleton (reducedHomology ℤ Example.kinkNeg Example.kinkNegOrientation
      (fun _ => false : Arrows Example.kinkNeg) ε 0 (-2)) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 fun ⟨x, hx, hxp, hxr⟩ => ?_)
  obtain ⟨n, hn⟩ := exists_smul_sub_eq
    (c := Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1))
    (c' := Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 3)) (by decide +kernel)
    (by decide +kernel) (apply_mem_exteriorPower hxp kinkEdge₀.target 1 (by decide +kernel))
    (hxr _ trivial)
  refine ⟨(n * ε kinkEdge₀) • single kinkEdge₀.source 1, Submodule.smul_mem _ _
    (single_one_mem kinkEdge₀.source (by decide +kernel) (by decide +kernel)), ?_⟩
  rw [map_smul, differential_kinkNeg_one, smul_smul, mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, mul_one, circleGen, circleGen, ← map_sub]
  exact (eq_smul_single hxp kinkEdge₀.target (by decide +kernel) hn).symm

/-- Excluded. Only boundaries of chains in the subcomplex are zero: on the negative kink the
boundary of the unit spans a subcomplex whose homology is not zero. -/
theorem nontrivial_subcomplexHomology_kinkNeg (ε : Edge Example.kinkNeg → ℤˣ) :
    Nontrivial (subcomplexHomology ℤ Example.kinkNeg Example.kinkNegOrientation
      (fun _ => false : Arrows Example.kinkNeg) ε (fun s => Submodule.span ℤ
        {differential ℤ (fun _ => false : Arrows Example.kinkNeg) ε (single kinkEdge₀.source 1) s})
      0 (-1)) := by
  set a : Arrows Example.kinkNeg := fun _ => false
  set b := differential ℤ a ε (single kinkEdge₀.source 1) with hb
  have hb0 : b ≠ 0 := fun h => by
    have h1 := congrFun h kinkEdge₀.target
    rw [hb, differential_kinkNeg_one, Pi.smul_apply,
      (single_apply kinkEdge₀.target kinkEdge₀.target _).1, circleGen, circleGen, ← map_sub,
      ← map_zsmul, Pi.zero_apply, ExteriorAlgebra.ι_eq_zero_iff] at h1
    have hne : Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 3) ≠
        Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1) := by decide +kernel
    have h2 := DFunLike.congr_fun h1
      (Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1))
    simp [Finsupp.single_eq_of_ne hne.symm] at h2
  refine Submodule.Quotient.nontrivial_iff.2 fun htop => hb0 ?_
  have hbk := boundary_mem_kinkNeg ε
  rw [← differential_kinkNeg_one ε] at hbk
  have hx : (⟨b, hbk.1, hbk.2,
      fun s _ => Submodule.mem_span_singleton_self _⟩ : ↥(LinearMap.ker (differential ℤ a ε) ⊓
        (chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 (-1) ⊓
          Submodule.pi Set.univ fun s => Submodule.span ℤ {b s}))) ∈ (⊤ : Submodule ℤ _) :=
    trivial
  rw [← htop] at hx
  obtain ⟨y, ⟨hy, hyS⟩, hyx⟩ := hx
  have hbs : b kinkEdge₀.source = 0 := by
    rw [hb, differential_kinkNeg_one, Pi.smul_apply,
      (single_apply kinkEdge₀.target kinkEdge₀.source _).2 (by decide +kernel), smul_zero]
  have hys : y kinkEdge₀.source = 0 := by
    have h : y kinkEdge₀.source ∈ Submodule.span ℤ {b kinkEdge₀.source} :=
      hyS kinkEdge₀.source (Set.mem_univ _)
    rwa [hbs, Submodule.span_zero_singleton, Submodule.mem_bot] at h
  rw [← show differential ℤ a ε y = b from hyx, differential_kinkNeg, hys, map_zero]
  simp [single]

end Values

section Unlink

open HomologySanity

variable {n : ℕ} (dir : Fin n → Bool) (a : Arrows (Example.unlink n))
  (ε : Edge (Example.unlink n) → ℤˣ)

/-- The circles of `n` disjoint circles are those circles. -/
def circleEquiv (s : (Example.unlink n).State) : (Example.unlink n).Circle s ≃ Fin n :=
  have : IsEmpty {d : (Example.unlink n).Dart // (Example.unlink n).IsFirstOnCircle s d} :=
    ⟨fun d => d.1.1.elim0⟩
  Equiv.emptySum _ _

/-- The exterior powers on `n` circles. -/
theorem nonempty_exteriorPower_unlink_equiv (s : (Example.unlink n).State) (k : ℕ) :
    Nonempty (⋀[ℤ]^k ((Example.unlink n).Circle s →₀ ℤ) ≃ₗ[ℤ] (Fin (n.choose k) → ℤ)) := by
  classical
  have e : Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  exact ⟨(((Finsupp.basisSingleOne.reindex (circleEquiv s)).exteriorPower (n := k)).reindex
    (Fintype.equivFinOfCardEq e)).equivFun⟩

/-- The homology of `n` disjoint circles in one bidegree, at the only vertex. -/
theorem nonempty_homology_unlink_equiv_iSup (s : (Example.unlink n).State) (i j : ℤ) :
    Nonempty (homology ℤ (Example.unlink n) (Example.unlinkOrientation n dir) a ε i j ≃ₗ[ℤ]
      ↥(⨆ (k : ℕ) (_ : i = 0 ∧ j = n - 2 * k), ⋀[ℤ]^k ((Example.unlink n).Circle s →₀ ℤ))) := by
  have hF : ∀ q : (Example.unlink n).Crossing → Prop, [DecidablePred q] →
      Finset.univ.filter q = ∅ := fun q _ => Finset.eq_empty_of_forall_notMem fun c => c.elim0
  have hP : ∀ x, x ∈ chainPiece ℤ (Example.unlink n) (Example.unlinkOrientation n dir) i j ↔
      x s ∈ ⨆ (k : ℕ) (_ : i = 0 ∧ j = n - 2 * k), ⋀[ℤ]^k ((Example.unlink n).Circle s →₀ ℤ) := by
    intro x
    rw [mem_chainPiece_iff]
    simp only [hF, Finset.card_empty, Nat.cast_zero, sub_zero, mul_zero, add_zero,
      Fintype.card_congr (circleEquiv _), Fintype.card_fin, eq_comm (b := i), eq_comm (b := j)]
    refine ⟨fun h => h s, fun h t => ?_⟩
    obtain rfl : s = t := funext fun c => c.elim0
    exact h
  have hZ : LinearMap.ker (differential ℤ a ε) ⊓ chainPiece ℤ (Example.unlink n)
      (Example.unlinkOrientation n dir) i j =
        chainPiece ℤ (Example.unlink n) (Example.unlinkOrientation n dir) i j := by
    rw [differential_unlink, LinearMap.ker_zero, top_inf_eq]
  refine ⟨Submodule.quotEquivOfEqBot _ ?_ ≪≫ₗ LinearEquiv.ofEq _ _ hZ ≪≫ₗ
    LinearEquiv.ofLinearMap
      ((LinearMap.proj s ∘ₗ Submodule.subtype _).codRestrict _ fun x => (hP x).1 x.2)
      ((LinearMap.single ℤ (CircleExterior ℤ (Example.unlink n)) s ∘ₗ
        Submodule.subtype _).codRestrict _ fun x => (hP _).2 (by simp))
      (LinearMap.ext fun x => Subtype.ext (Pi.single_eq_same
        (M := fun t => CircleExterior ℤ (Example.unlink n) t) s x.1))
      (LinearMap.ext fun x => Subtype.ext (funext fun t => by
        obtain rfl : s = t := funext fun c => c.elim0
        exact Pi.single_eq_same s _))⟩
  rw [differential_unlink, Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]

/-- The homology of `n` disjoint circles in the bidegree `(0, n - 2 k)`. -/
theorem nonempty_homology_unlink_equiv (k : ℕ) {j : ℤ} (hj : j = n - 2 * k) :
    Nonempty (homology ℤ (Example.unlink n) (Example.unlinkOrientation n dir) a ε 0 j ≃ₗ[ℤ]
      (Fin (n.choose k) → ℤ)) := by
  obtain ⟨e⟩ := nonempty_homology_unlink_equiv_iSup dir a ε (fun c => c.elim0) 0 j
  obtain ⟨f⟩ := nonempty_exteriorPower_unlink_equiv (n := n) (fun c => c.elim0) k
  refine ⟨e ≪≫ₗ LinearEquiv.ofEq _ _ (le_antisymm (iSup₂_le fun l hl => ?_)
    (le_iSup₂_of_le k ⟨rfl, hj⟩ le_rfl)) ≪≫ₗ f⟩
  rw [show l = k by have := hl.2; omega]

/-- The homology of `n` disjoint circles vanishes in the quantum degrees above `n`. -/
theorem subsingleton_homology_unlink {i j : ℤ} (hj : n < j) :
    Subsingleton (homology ℤ (Example.unlink n) (Example.unlinkOrientation n dir) a ε i j) := by
  obtain ⟨e⟩ := nonempty_homology_unlink_equiv_iSup dir a ε (fun c => c.elim0) i j
  have hb : (⨆ (k : ℕ) (_ : i = 0 ∧ j = n - 2 * k),
      ⋀[ℤ]^k ((Example.unlink n).Circle (fun c => c.elim0) →₀ ℤ)) = ⊥ :=
    eq_bot_iff.2 (iSup₂_le fun k hk => by have := hk.2; omega)
  rw [hb] at e
  exact e.toEquiv.subsingleton

/-- The homology of `n` disjoint circles vanishes in the quantum degree `-n - 2`. -/
theorem subsingleton_homology_unlink_neg {j : ℤ} (hj : j = -n - 2) :
    Subsingleton (homology ℤ (Example.unlink n) (Example.unlinkOrientation n dir) a ε 0 j) := by
  obtain ⟨e⟩ := nonempty_homology_unlink_equiv dir a ε (n + 1) (j := j) (by push_cast; omega)
  have : IsEmpty (Fin (n.choose (n + 1))) := by
    rw [Nat.choose_succ_self]
    exact Fin.isEmpty
  exact e.toEquiv.subsingleton

end Unlink

section UnlinkValues

open Example

/-- Value. The reduced homology of two disjoint circles is one copy of `ℤ` in each of the bidegrees
`(0, 1)` and `(0, -1)`. -/
theorem nonempty_reducedHomology_unlink_equiv (dir : Fin 2 → Bool) (a : Arrows (unlink 2))
    (ε : Edge (unlink 2) → ℤˣ) :
    Nonempty (reducedHomology ℤ (unlink 2) (unlinkOrientation 2 dir) a ε 0 1 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (reducedHomology ℤ (unlink 2) (unlinkOrientation 2 dir) a ε 0 (-1) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := nonempty_reducedHomology_equiv_add (R := ℤ) (D := unlink 2)
    (.inr (0 : Fin 2)) (unlinkOrientation 2 dir) a ε 0 (j := 1) (j₁ := 2) (by norm_num)
    (by norm_num) (subsingleton_homology_unlink dir a ε (j := 4) (by norm_num))
  obtain ⟨f⟩ := nonempty_reducedHomology_equiv_sub (R := ℤ) (D := unlink 2)
    (.inr (0 : Fin 2)) (unlinkOrientation 2 dir) a ε 0 (j := -1) (j₁ := -2) (by norm_num)
    (by norm_num) (subsingleton_homology_unlink_neg dir a ε (j := -4) (by norm_num))
  obtain ⟨e'⟩ := nonempty_homology_unlink_equiv dir a ε 0 (j := 2) (by norm_num)
  obtain ⟨f'⟩ := nonempty_homology_unlink_equiv dir a ε 2 (j := -2) (by norm_num)
  exact ⟨⟨e ≪≫ₗ e' ≪≫ₗ LinearEquiv.funUnique (Fin 1) ℤ ℤ⟩,
    ⟨f ≪≫ₗ f' ≪≫ₗ LinearEquiv.funUnique (Fin 1) ℤ ℤ⟩⟩

/-- Excluded. Without circles the reduced algebra is the whole one, so the reduced homology of the
empty diagram is one copy of `ℤ` in the bidegree `(0, -1)`.  The homology in the bidegree `(0, -2)`
is zero, hence not the sum of two reduced groups. -/
theorem reducedHomology_empty (dir : Fin 0 → Bool) (a : Arrows (unlink 0))
    (ε : Edge (unlink 0) → ℤˣ) :
    Nonempty (reducedHomology ℤ (unlink 0) (unlinkOrientation 0 dir) a ε 0 (-1) ≃ₗ[ℤ] ℤ) ∧
    Subsingleton (homology ℤ (unlink 0) (unlinkOrientation 0 dir) a ε 0 (-2)) := by
  refine ⟨?_, subsingleton_homology_unlink_neg dir a ε (by norm_num)⟩
  have hS : (Submodule.pi Set.univ fun t => (reducedExterior ℤ (unlink 0) t).toSubmodule) = ⊤ := by
    refine eq_top_iff.2 fun x _ t _ => ?_
    have : IsEmpty ((unlink 0).Circle t) := (circleEquiv t).isEmpty
    have ht : reducedExterior ℤ (unlink 0) t = ⊤ := by
      rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨v, rfl⟩
      exact ⟨v, by simp [Subsingleton.elim v 0], rfl⟩
    simp [ht]
  obtain ⟨e⟩ := nonempty_subcomplexHomology_equiv (o := unlinkOrientation 0 dir) (a := a)
    (ε := ε) hS 0 (-1 + 1)
  obtain ⟨f⟩ := nonempty_homology_unlink_equiv dir a ε 0 (j := -1 + 1) (by norm_num)
  rw [inf_top_eq, inf_top_eq] at e
  exact ⟨e ≪≫ₗ f ≪≫ₗ LinearEquiv.funUnique (Fin 1) ℤ ℤ⟩

end UnlinkValues

section Hopf

open HomologySanity EdgeMapSanity

variable (a : Arrows Example.hopf) (ε : Edge Example.hopf → ℤˣ)

/-- The Hopf diagram with positive crossings has `2`, `1` and `2` circles at the vertices of height
`0`, `1` and `2`. -/
theorem card_circle_hopf (s : Example.hopf.State) :
    (Finset.univ.filter fun c => Example.hopf.sign Example.hopfOrientation c = 1).card = 2 ∧
    (Finset.univ.filter fun c => Example.hopf.sign Example.hopfOrientation c = -1).card = 0 ∧
    ((Finset.univ.filter fun c => s c = true).card, Fintype.card (Example.hopf.Circle s)) ∈
      ({(0, 2), (1, 1), (2, 2)} : Finset (ℕ × ℕ)) := by
  revert s
  decide +kernel

/-- On the Hopf diagram the difference of the two circles at the first vertex is a cycle: both edges
merge them. -/
theorem differential_hopf_sub :
    differential ℤ a ε (single (fun _ => false) (ExteriorAlgebra.ι ℤ
      (Finsupp.single (Example.hopf.dartCircle _ ((0 : Fin 2), 0)) 1 -
        Finsupp.single (Example.hopf.dartCircle _ ((0 : Fin 2), 2)) 1))) = 0 := by
  rw [differential_single]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h : ∀ e : Edge Example.hopf, e.source = (fun _ => false) → ¬ e.IsSplit ∧
      Example.hopf.dartCircle e.target ((0 : Fin 2), 0) =
        Example.hopf.dartCircle e.target ((0 : Fin 2), 2) := by decide +kernel
  rcases eq_or_ne e.source (fun _ => false) with he | he
  · obtain ⟨⟨s, c⟩, hc⟩ := e
    obtain rfl : s = fun _ => false := he
    have hm := edgeMap_merge (R := ℤ) a ⟨(_, c), hc⟩ (h _ rfl).1
    have h0 : edgeMap ℤ a ⟨(_, c), hc⟩ (ExteriorAlgebra.ι ℤ
        (Finsupp.single (Example.hopf.dartCircle _ ((0 : Fin 2), 0)) 1 -
          Finsupp.single (Example.hopf.dartCircle _ ((0 : Fin 2), 2)) 1)) = 0 := by
      rw [map_sub]
      refine (map_sub _ _ _).trans (sub_eq_zero.2
        ((hm.2.2.1 ((0 : Fin 2), 0)).trans (Eq.trans ?_ (hm.2.2.1 ((0 : Fin 2), 2)).symm)))
      rw [circleGen, circleGen, (h _ rfl).2]
    erw [(single_apply (fun _ => false) (fun _ => false) _).1, h0]
    simp [single]
  · rw [(single_apply (fun _ => false) e.source _).2 he]
    simp [single]

/-- Value. The reduced homology of the Hopf link with positive crossings is one copy of `ℤ` in each
of the bidegrees `(0, 1)` and `(2, 5)`. -/
theorem nonempty_reducedHomology_hopf_equiv :
    Nonempty (reducedHomology ℤ Example.hopf Example.hopfOrientation a ε 0 1 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (reducedHomology ℤ Example.hopf Example.hopfOrientation a ε 2 5 ≃ₗ[ℤ] ℤ) := by
  constructor
  · set s₀ : Example.hopf.State := fun _ => false
    set c := Example.hopf.dartCircle s₀ ((0 : Fin 2), 0)
    set c' := Example.hopf.dartCircle s₀ ((0 : Fin 2), 2)
    have hcc : ∀ C, C = c ∨ C = c' := by decide +kernel
    have hne : c ≠ c' := by decide +kernel
    refine nonempty_subcomplexHomology_equiv_int (g := single s₀
      (ExteriorAlgebra.ι ℤ (Finsupp.single c 1 - Finsupp.single c' 1)))
      (Finsupp.lapply c ∘ₗ ExteriorAlgebra.ιInv ∘ₗ LinearMap.proj s₀) ?_ ?_ (le_antisymm ?_ ?_)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        (single_apply s₀ s₀ _).1, ExteriorAlgebra.ι_leftInverse]
      simp [Finsupp.single_eq_of_ne hne]
    · exact (Submodule.eq_bot_iff _).2 fun x hx => funext fun s =>
        apply_eq_zero_of_height hx s (by revert s; decide +kernel)
    · rintro x ⟨-, hx, hr⟩
      obtain ⟨n, hn⟩ := exists_smul_sub_eq hcc hne
        (apply_mem_exteriorPower hx s₀ 1 (by decide +kernel)) (hr _ trivial)
      exact Submodule.mem_span_singleton.2
        ⟨n, (eq_smul_single hx s₀ (by decide +kernel) hn).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨differential_hopf_sub a ε,
        single_mem_chainPiece _ _ _ _ 1 (by decide +kernel) (by decide +kernel) ?_, fun s _ => ?_⟩
      · rw [ExteriorAlgebra.exteriorPower, pow_one]
        exact ⟨_, rfl⟩
      · rcases eq_or_ne s s₀ with rfl | hs
        · rw [(single_apply s₀ s₀ _).1]
          exact (reducedExterior_values c c').1
        · rw [(single_apply s₀ s _).2 hs]
          exact zero_mem _
  · set s₂ : Example.hopf.State := fun _ => true
    refine nonempty_subcomplexHomology_equiv_int (g := single s₂ 1)
      (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ LinearMap.proj s₂) ?_ ?_ (le_antisymm ?_ ?_)
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, (single_apply s₂ s₂ _).1,
        AlgHom.toLinearMap_apply, map_one]
    · refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun s =>
        (apply_eq_zero_or_mem_exteriorPower hx s).resolve_right fun ⟨k, _, hi, hj⟩ => ?_
      obtain ⟨h1, h2, h3⟩ := card_circle_hopf s
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h3
      rw [h1, h2] at hj
      rw [h2] at hi
      omega
    · rintro x ⟨-, hx, -⟩
      obtain ⟨n, hn⟩ := exists_smul_one_eq hx s₂ (by decide +kernel)
      exact Submodule.mem_span_singleton.2
        ⟨n, (eq_smul_single hx s₂ (by decide +kernel) hn).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨?_, single_one_mem s₂ (by decide +kernel) (by decide +kernel)⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, differential_single]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [(single_apply s₂ e.source 1).2 (by revert e; decide +kernel)]
      simp [single]

variable {a ε}

/-- Value. In the other bidegrees the reduced homology of the Hopf link vanishes, for signs with
which the square anticommutes. -/
theorem subsingleton_reducedHomology_hopf (hε : IsAnticommuting a ε) {i j : ℤ}
    (h₀ : ¬ (i = 0 ∧ j = 1)) (h₂ : ¬ (i = 2 ∧ j = 5)) :
    Subsingleton (reducedHomology ℤ Example.hopf Example.hopfOrientation a ε i j) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 fun ⟨x, hx, hxp, hxr⟩ => ?_)
  show x ∈ (chainPiece ℤ Example.hopf Example.hopfOrientation (i - 1) (j + 1) ⊓
    Submodule.pi Set.univ fun s => (reducedExterior ℤ Example.hopf s).toSubmodule).map
      (differential ℤ a ε)
  by_cases hj : (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3
  swap
  · -- there are no reduced chains
    obtain rfl : x = 0 := funext fun s => by
      obtain h | ⟨k, hk, h4, h5⟩ := apply_eq_zero_or_mem_exteriorPower hxp s
      · exact h
      obtain ⟨h1, h2, h3⟩ := card_circle_hopf s
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h3
      rw [h1, h2] at h5
      rw [h2] at h4
      exact eq_zero_of_card_le (by omega) (Example.hopf.dartCircle s ((0 : Fin 2), 0)) hk
        (hxr s trivial)
    exact zero_mem _
  obtain ⟨hi, rfl⟩ := hj
  set s₀ : Example.hopf.State := fun _ => false
  set e₁ : Edge Example.hopf := ⟨(s₀, (0 : Fin 2)), rfl⟩
  set e₂ : Edge Example.hopf := ⟨(s₀, (1 : Fin 2)), rfl⟩
  set f₁ : Edge Example.hopf := hopfSecond₀
  set f₂ : Edge Example.hopf := hopfSecond₁
  set c := Example.hopf.dartCircle f₁.target (a.turnedTail f₁.crossing) with hc
  set c' := Example.hopf.dartCircle f₁.target (a.turnedHead f₁.crossing) with hc'
  have hcc : c ≠ c' ∧ ∀ C, C = c ∨ C = c' := by
    have h : ∀ b : Arrows Example.hopf,
        Example.hopf.dartCircle f₁.target (b.turnedTail f₁.crossing) ≠
          Example.hopf.dartCircle f₁.target (b.turnedHead f₁.crossing) ∧
        ∀ C, C = Example.hopf.dartCircle f₁.target (b.turnedTail f₁.crossing) ∨
          C = Example.hopf.dartCircle f₁.target (b.turnedHead f₁.crossing) := by
      unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head
      decide +kernel
    exact h a
  have hd₀ : differential ℤ a ε (single s₀ 1) =
      (ε e₁ : ℤ) • single f₁.source 1 + (ε e₂ : ℤ) • single f₂.source 1 :=
    differential_hopf_one a ε
  have hd₁ := differential_single_of_unique a ε (f := f₁) (by decide +kernel) 1
  rw [edgeMap_split_one a f₁ (by decide +kernel), circleGen, circleGen, ← map_sub, ← hc,
    ← hc'] at hd₁
  have hf : f₁.source ≠ f₂.source := by decide +kernel
  rcases hi with rfl | rfl | rfl
  · -- the unit at the first vertex is not a cycle
    obtain ⟨n, hn⟩ := exists_smul_one_eq hxp s₀ (by decide +kernel)
    have hx' := eq_smul_single hxp s₀ (by decide +kernel) hn
    have h := congrArg ExteriorAlgebra.algebraMapInv (congrFun (LinearMap.mem_ker.1 hx) f₁.source)
    rw [hx', map_smul, hd₀, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      (single_apply f₁.source f₁.source _).1, (single_apply f₂.source f₁.source _).2 hf, smul_zero,
      add_zero, Pi.zero_apply, map_smul, map_smul, map_one, map_zero] at h
    obtain rfl : n = 0 := by rcases Int.units_eq_one_or (ε e₁) with h' | h' <;> simpa [h'] using h
    rw [hx', zero_smul]
    exact zero_mem _
  · -- the cycles at height one are the multiples of its boundary
    obtain ⟨m, hm⟩ := exists_smul_one_eq hxp f₁.source (by decide +kernel)
    obtain ⟨n, hn⟩ := exists_smul_one_eq hxp f₂.source (by decide +kernel)
    have hx' : x = m • single f₁.source 1 + n • single f₂.source 1 := funext fun s => by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases eq_or_ne s f₁.source with rfl | h₁
      · rw [(single_apply f₁.source f₁.source _).1, (single_apply f₂.source f₁.source _).2 hf,
          smul_zero, add_zero, hm]
      rcases eq_or_ne s f₂.source with rfl | h₂
      · rw [(single_apply f₂.source f₂.source _).1, (single_apply f₁.source f₂.source _).2 hf.symm,
          smul_zero, zero_add, hn]
      · rw [(single_apply f₁.source s _).2 h₁, (single_apply f₂.source s _).2 h₂, smul_zero,
          smul_zero, add_zero, apply_eq_zero_of_height hxp s]
        revert s
        decide +kernel
    obtain ⟨φ, h3⟩ : ∃ φ : ChainGroup ℤ Example.hopf →ₗ[ℤ] ℤ,
        φ (differential ℤ a ε (single f₁.source 1)) = ε f₁ := by
      refine ⟨Finsupp.lapply c ∘ₗ ExteriorAlgebra.ιInv ∘ₗ LinearMap.proj f₁.target, ?_⟩
      rw [hd₁, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        (single_apply f₁.target f₁.target _).1, ExteriorAlgebra.ι_leftInverse]
      simp [Finsupp.single_eq_of_ne hcc.1]
    have h1 := congrArg φ (LinearMap.congr_fun (differential_comp_self hε) (single s₀ 1))
    rw [LinearMap.comp_apply, hd₀, map_add, map_smul, map_smul, LinearMap.zero_apply, map_add,
      map_smul, map_smul, h3, map_zero, smul_eq_mul, smul_eq_mul] at h1
    have h2 := congrArg φ (LinearMap.mem_ker.1 hx)
    rw [hx', map_add, map_smul, map_smul, map_add, map_smul, map_smul, h3, map_zero, smul_eq_mul,
      smul_eq_mul] at h2
    refine ⟨(n * ε e₂) • single s₀ 1, Submodule.smul_mem _ _
      (single_one_mem s₀ (by decide +kernel) (by decide +kernel)), ?_⟩
    rw [map_smul, hd₀, hx', smul_add, smul_smul, smul_smul]
    generalize φ (differential ℤ a ε (single f₂.source 1)) = w at h1 h2
    have h4 : n * ε e₂ * ε e₁ = m ∧ n * ε e₂ * ε e₂ = n := by
      rcases Int.units_eq_one_or (ε e₁) with h | h <;>
        rcases Int.units_eq_one_or (ε e₂) with h' | h' <;>
        rcases Int.units_eq_one_or (ε f₁) with h'' | h'' <;>
        simp only [h, h', h'', Units.val_one, Units.val_neg] at h1 h2 ⊢ <;>
        rcases (by omega : w = 1 ∨ w = -1) with rfl | rfl <;> omega
    rw [h4.1, h4.2]
  · -- the difference of the two circles at the last vertex is a boundary
    obtain ⟨n, hn⟩ := exists_smul_sub_eq hcc.2 hcc.1
      (apply_mem_exteriorPower hxp f₁.target 1 (by decide +kernel)) (hxr _ trivial)
    refine ⟨(n * ε f₁) • single f₁.source 1, Submodule.smul_mem _ _
      (single_one_mem f₁.source (by decide +kernel) (by decide +kernel)), ?_⟩
    rw [map_smul, hd₁, smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      mul_one]
    exact (eq_smul_single hxp f₁.target (by decide +kernel) hn).symm

end Hopf

end FurtherTheorems.ReducedOdd.Tests

end
