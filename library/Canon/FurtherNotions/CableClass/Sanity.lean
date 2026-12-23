/-
Tests for the classes of cables in their colimit.
-/
import Canon.FurtherNotions.CableClass
import Canon.FurtherNotions.CableClass.Witnesses.Unknot
import Canon.FurtherNotions.CableColimit.Sanity

/-!
# Tests for the classes of cables in their colimit

* A class agrees with its images under braids and permutations of equally directed parallels and
  under annuli with `N - 1` dots; its images under annuli with fewer dots vanish.  The colimit is
  universal with these properties.
* For `N = 2` the class lies in the quantum degree that the 2-handle formula gives it.  It agrees
  with its images under all permutations of the parallels, whatever their directions, and the
  colimit is universal with this and the annuli with one dot.
* In `gl₂` homology the cables of the unknot with framing `0` have a colimit with a basis in the
  bidegrees `(0, 0), (0, -2), (0, -4), ...`, and all their classes are computed in it.
* Without handles the classes are those of the link in the boundary, and nothing else.  Without a
  link in the boundary they are the classes of cabled homology.
* In the rank-one theory the units of all cables have one class, which is not zero.  For `N = 3` the
  classes of a pair of opposite parallels of the great circle vanish in a theory without odd
  degrees; for `N = 2` two parallels have a class that does not vanish.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FurtherTheory

/-! ### Maps on the homologies of the cables -/

namespace Supplements.CableClass

open FurtherNotions FurtherNotions.cableColimit StatementNotions Knot.SphereTube

section

variable {R : Type} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {J : Finset (Fin m)}
  {α : Fin m → ℤ}

/-- The map that takes each class of a cable, in the sum of the homologies of the cables, to its
class in the colimit. -/
def classOf (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (J : Finset (Fin m)) (α : Fin m → ℤ) : Sum K.1 T J α →ₗ[R] ⨁ p, cableColimit K T J α p :=
  DirectSum.toModule R _ _ fun q => mk K T q.1.1 q.1.2.1 q.1.2.2 q.2

/-- The linear map `f` on the homologies of the cables is invariant: it takes one value on a class
and on its images under braids of equally directed parallels and under annuli with `N - 1` dots, and
it vanishes on the images under annuli with fewer dots. -/
structure IsInvariant (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    {M : Type*} [AddCommGroup M] [Module R M] (f : Sum K.1 T J α →ₗ[R] M) : Prop where
  braid : ∀ (k : Index J α) b E g, IsParallelAction.KeepsSides b → E.IsBraid T b →
    ActsBy K.1 E g → ∀ d v, f (of K.1 T k d (g d v)) = f (of K.1 T k d v)
  dottedAnnulus : ∀ (k : Index J α) {i} (hi : i ∉ J) E x, E.IsDottedAnnulus T i → K.1.IsDot x →
    ∀ {d} v, f (annulus K.1 k hi E x v) = f (of K.1 T k d v)
  fewerDots : ∀ (k : Index J α) {i} (hi : i ∉ J) E {j : ℤ} (x : K.1.space roundUnknot (0, j)),
    E.IsDottedAnnulus T i → j < (N : ℤ) - 1 →
      ∀ {d} (v : K.1.space (cable T k.1) d), f (annulus K.1 k hi E x v) = 0

/-- The linear map `f` on the `gl₂` homologies of the cables is symmetric: it takes one value on a
class and on its images under all permutations of the parallels, whatever their directions, and
under annuli with one dot. -/
structure IsSymmetric {F : Type} [Field F] [CharZero F]
    (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) {M : Type*}
    [AddCommGroup M] [Module F M] (f : Sum K.1 T J α →ₗ[F] M) : Prop where
  permutation : ∀ (k : Index J α) σ g, IsStrandPermutation K T (c := k.1) σ g →
    ∀ d v, f (of K.1 T k d (g d v)) = f (of K.1 T k d v)
  dottedAnnulus : ∀ (k : Index J α) {i} (hi : i ∉ J) φ, IsPairInsertion K T (c := k.1) i φ →
    ∀ d v, f (of K.1 T (k.addPair hi) (d + (0, 2)) (φ d v)) = f (of K.1 T k d v)

end

/-- The tube `T` is the untwisted tube of the great circle `t ↦ (cos t, sin t, 0, 0)`: it takes
`(t, w)` to the point of the 3-sphere in the direction of `(cos t, sin t, re w, im w)`. -/
def IsRoundTube {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube L) : Prop :=
  ∀ (t : ℝ) (w : ℂ), ∃ c : ℝ, 0 < c ∧
    (T 0 (t, w) : EuclideanSpace ℝ (Fin 4)) = c • !₂[Real.cos t, Real.sin t, w.re, w.im]

/-- The tube `tube 0` of the library is this one. -/
theorem isRoundTube_tube : IsRoundTube (tube 0) := fun t w =>
  ⟨_, inv_pos.2 (rho_pos (t, w)),
    (coe_tubeMap 0 (t, w)).trans (by simp [Knot.SphereTube.tubeFun, twist])⟩

end Supplements.CableClass

namespace FurtherNotions.cableColimit

open Supplements.CableClass

attribute [local instance] optionOrder

section Functorial

variable {R : Type} [CommRing R] {N m : ℕ} {K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {J : Finset (Fin m)} {α : Fin m → ℤ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The colimit is a quotient of the sum of the homologies of the cables, and there the class of `v`
is that of `v` in its summand. -/
theorem coeLinearMap_mk (hJ : ∀ i ∈ J, k.1 i = 1 ∧ k.2 i = 0)
    (hk : ∀ i ∉ J, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : K.1.space (cable T k) d) :
    DirectSum.coeLinearMap (part K.1 T J α) (mk K T k hJ hk d v) =
      Submodule.Quotient.mk (of K.1 T ⟨k, hJ, hk⟩ d v) :=
  DirectSum.coeLinearMap_of (part K.1 T J α) _ _

/-- On the homology of one cable the map to the colimit is `mk`. -/
theorem classOf_of (k : Index J α) (d : ℤ × ℤ) (v : K.1.space (cable T k.1) d) :
    classOf K T J α (of K.1 T k d v) = mk K T k.1 k.2.1 k.2.2 d v :=
  DirectSum.toModule_lof R (M := fun q : Index J α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2)
    (k, d) v

/-- The colimit is the quotient of the sum by the relations. -/
theorem coeLinearMap_classOf (y : Sum K.1 T J α) :
    DirectSum.coeLinearMap (part K.1 T J α) (classOf K T J α y) = Submodule.Quotient.mk y :=
  LinearMap.congr_fun (f := DirectSum.coeLinearMap (part K.1 T J α) ∘ₗ classOf K T J α)
    (g := Submodule.mkQ _) (DirectSum.linearMap_ext R fun ⟨k, d⟩ => LinearMap.ext fun v =>
      (congrArg _ (classOf_of k d v)).trans (coeLinearMap_mk k.2.1 k.2.2 d v)) y

/-- **The relations.**  Two elements of the sum have one class exactly when they differ by a
combination of the relations of braids and annuli. -/
theorem classOf_eq_iff {y y' : Sum K.1 T J α} : classOf K T J α y = classOf K T J α y' ↔
    y - y' ∈ Submodule.span R (relators K.1 T J α) := by
  rw [← Submodule.Quotient.eq, ← coeLinearMap_classOf, ← coeLinearMap_classOf]
  exact (isInternal_part K.1 T J α).injective.eq_iff.symm

/-- Every element of the colimit is the class of some element of the sum. -/
theorem surjective_classOf : Function.Surjective (classOf K T J α) := fun z => by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (DirectSum.coeLinearMap (part K.1 T J α) z)
  exact ⟨y, (isInternal_part K.1 T J α).injective ((coeLinearMap_classOf y).trans hy)⟩

/-- The classes in the colimit are invariant under braids and annuli. -/
theorem isInvariant_classOf : IsInvariant K T (classOf K T J α) where
  braid k b E g hb hE hg d v := by
    have he := congrArg (DirectSum.toAddMonoid fun p => DirectSum.of (fun q : Index J α × (ℤ × ℤ) =>
      K.1.space (cable T q.1.1) q.2) (k, p)) (hg d v)
    simp only [DirectSum.toAddMonoid_of] at he
    exact (classOf_eq_iff.2 (Submodule.subset_span
      (Or.inl ⟨k, b, E, d, v, hb, hE, congrArg _ he.symm⟩))).symm
  dottedAnnulus k i hi E x hE hx d v := (classOf_eq_iff.2 (Submodule.subset_span
    (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inl ⟨x, hx, rfl⟩⟩))).symm
  fewerDots k i hi E j x hE hj d v := by
    rw [← map_zero (classOf K T J α), classOf_eq_iff, sub_zero]
    exact Submodule.subset_span (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inr ⟨j, x, hj, rfl⟩⟩)

/-- A linear map that vanishes on the relations is that of exactly one linear map on the colimit. -/
theorem existsUnique_comp_classOf {M : Type*} [AddCommGroup M] [Module R M]
    {f : Sum K.1 T J α →ₗ[R] M} (hf : ∀ r ∈ relators K.1 T J α, f r = 0) :
    ∃! φ : (⨁ p, cableColimit K T J α p) →ₗ[R] M, φ ∘ₗ classOf K T J α = f := by
  let g := Submodule.liftQ _ f (Submodule.span_le.2 hf)
  refine ⟨g ∘ₗ DirectSum.coeLinearMap (part K.1 T J α), LinearMap.ext fun y =>
    congrArg g (coeLinearMap_classOf y), fun φ h => LinearMap.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := surjective_classOf z
  exact (LinearMap.congr_fun h y).trans (congrArg g (coeLinearMap_classOf y)).symm

/-- **The universal property.**  The invariant linear maps on the homologies of the cables are those
of exactly one linear map on the colimit. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module R M] {f : Sum K.1 T J α →ₗ[R] M}
    (hf : IsInvariant K T f) :
    ∃! φ : (⨁ p, cableColimit K T J α p) →ₗ[R] M, φ ∘ₗ classOf K T J α = f := by
  refine existsUnique_comp_classOf ?_
  rintro r (⟨k, b, E, d, v, hb, hE, rfl⟩ |
    ⟨k, i, hi, E, d, v, hE, ⟨x, hx, rfl⟩ | ⟨j, x, hj, rfl⟩⟩)
  · obtain ⟨g, hg⟩ := StatementNotions.exists_actsBy K.1 E fun d =>
      hE.isBraidDiagram.degree_eq b.isBraidPath N d
    have he := congrArg (DirectSum.toAddMonoid fun p => DirectSum.of (fun q : Index J α × (ℤ × ℤ) =>
      K.1.space (cable T q.1.1) q.2) (k, p)) (hg d v)
    simp only [DirectSum.toAddMonoid_of] at he
    exact (map_sub f _ _).trans (sub_eq_zero.2 ((hf.braid k b E g hb hE hg d v).symm.trans
      (congrArg f he.symm)))
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (hf.dottedAnnulus k hi E x hE hx v).symm)
  · exact hf.fewerDots k hi E x hE hj v

/-- **Coinvariants.**  A class and its image under a permutation of equally directed parallels
agree. -/
theorem mk_parallelAction {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}
    (h : IsParallelAction K T k ρ) (hJ : ∀ i ∈ J, k.1 i = 1 ∧ k.2 i = 0)
    (hk : ∀ i ∉ J, (k.1 i : ℤ) - k.2 i = α i)
    (σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) (d : ℤ × ℤ)
    (v : K.1.space (cable T k) d) : mk K T k hJ hk d (ρ σ d v) = mk K T k hJ hk d v := by
  obtain ⟨b, hb, hσ⟩ := (h σ).1
  obtain ⟨E, hE⟩ := ((h σ).2 b hb hσ).1
  have := isInvariant_classOf.braid ⟨k, hJ, hk⟩ b E (fun d => (ρ σ d).toLinearMap) hb hE
    (((h σ).2 b hb hσ).2 E hE) d v
  rwa [classOf_of, classOf_of] at this

/-- **The degree in the 2-handle formula.**  For `N = 2` the classes of the cable with `i + n`
parallels in the direction of each component and `n` against it are moved by `-|i| - 2 |n|` in
quantum degree. -/
theorem mk_mem_range {K : {A : Theory.{0} R 2 // FoamCat.IsFoamKhRAlgebra A}} (i n : Fin m → ℕ)
    (d : ℤ × ℤ) (v : K.1.space (cable T (i + n, n)) d) :
    mk K T (J := ∅) (α := fun j => i j) (i + n, n) (by simp) (by simp) d v ∈ LinearMap.range
      (DirectSum.lof R (ℤ × ℤ) (fun p => cableColimit K T ∅ (fun j => (i j : ℤ)) p)
        (d.1, d.2 - ∑ j, (i j : ℤ) - 2 * ∑ j, (n j : ℤ))) := by
  have : d + (0, (1 - ((2 : ℕ) : ℤ)) * ∑ j ∈ (∅ : Finset (Fin m))ᶜ, (((i + n) j : ℤ) + n j)) =
      (d.1, d.2 - ∑ j, (i j : ℤ) - 2 * ∑ j, (n j : ℤ)) := by
    refine Prod.ext (by simp) ?_
    simp [Finset.sum_add_distrib]
    ring
  exact this ▸ ⟨_, rfl⟩

/-- **No handles.**  If all components make up the link in the boundary, every element of the
colimit is the class of exactly one element of the homology of this link. -/
theorem bijective_mk (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (α : Fin m → ℤ) :
    Function.Bijective (DirectSum.toModule R (ℤ × ℤ) (⨁ p, cableColimit K T Finset.univ α p)
      (mk K T (1, 0) (fun _ _ => ⟨rfl, rfl⟩) fun i hi => absurd (Finset.mem_univ i) hi)) := by
  obtain ⟨⟨_, hk⟩, rfl, h⟩ := exists_part_univ_equiv K.1 T α
  choose e he using h
  have : DirectSum.toModule R (ℤ × ℤ) (⨁ p, cableColimit K T Finset.univ α p)
      (mk K T (1, 0) (fun _ _ => ⟨rfl, rfl⟩) fun i hi => absurd (Finset.mem_univ i) hi) =
        DirectSum.lmap fun p => (e p).toLinearMap := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun v => ?_
    refine (DirectSum.toModule_lof R _ _).trans (Eq.trans ?_ (DirectSum.lmap_lof _ _ _).symm)
    refine (isInternal_part K.1 T Finset.univ α).injective ((coeLinearMap_mk _ _ _ _).trans ?_)
    exact (he p v).symm.trans (DirectSum.coeLinearMap_of (part K.1 T Finset.univ α) _ _).symm
  rw [this]
  exact ⟨(DirectSum.lmap_injective _).2 fun p => (e p).injective,
    (DirectSum.lmap_surjective _).2 fun p => (e p).surjective⟩

/-- **The 4-ball.**  Over a field the empty link has a class that does not vanish. -/
theorem exists_mk_ne_zero {F : Type} [Field F]
    (K : {A : Theory.{0} F N // FoamCat.IsFoamKhRAlgebra A})
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T : Knot.Tube L)
    (α : Fin 0 → ℤ) : ∃ v : K.1.space (cable T 0) 0,
      mk K T (J := ∅) (α := α) 0 (fun i => i.elim0) (fun i => i.elim0) 0 v ≠ 0 := by
  by_contra! h
  have h1 := finrank_cableColimit_noComponent K T α (0, 0)
  have h0 : part K.1 T ∅ α (0, 0) = ⊥ := by
    refine le_bot_iff.1 (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨k, hJ, hk⟩, d, v, hd, rfl⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : d = 0 := by simpa [← Prod.zero_eq_mk] using hd
    exact (coeLinearMap_mk hJ hk 0 v).symm.trans ((congrArg _ (h v)).trans (map_zero _))
  rw [if_pos rfl] at h1
  exact zero_ne_one ((finrank_bot F _).symm.trans
    ((congrArg (fun U : Submodule F _ => Module.finrank F U) h0).symm.trans h1))

/-- **Agreement.**  Without a link in the boundary, and where all braids of the parallels act
through the permutations, the classes are those of the cabled homology. -/
theorem exists_equiv_mk (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (hK : ∀ k : Multiplicity α, ∃ ρ, IsStrandAction K T k.1 ρ) :
    ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[R] CabledHomology K.1 T α,
      ∀ k hk d v, e (mk K T k (by simp) (fun i _ => hk i) d v) = CabledHomology.mk k hk d v := by
  obtain ⟨e, he⟩ := exists_equiv_cabledHomology K T α hK
  exact ⟨e, fun k hk d v => he ⟨k, by simp, fun i _ => hk i⟩ hk d v _ _ rfl⟩

end Functorial

/-! ### Classes in given theories -/

/-- **Example.**  In the rank-one theory, at `N = 1`, the units of all cables at `α` have one class,
and it is not zero: opposite parallels leave no sign and no multiplicity. -/
theorem exists_unit_constantTheory : ∀ {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (J : Finset (Fin m)) (α : Fin m → ℤ), ∃ y ≠ 0, ∀ (k : Index J α) (c : ℚ),
      (mk.inTheory (ConstantTheory.constantTheory ℚ) T k 0 (ConstantTheory.scalar ℚ 0 c)).1 =
        c • y := by
  intro m L T J α
  let A := ConstantTheory.constantTheory ℚ
  let β : Fin m → ℤ := fun i => if i ∈ J then 1 else α i
  obtain ⟨g, hg⟩ := exists_colimit_map A T (J := J) (α := α) (β := β) fun k i => by
    by_cases hi : i ∈ J
    · simp [β, hi, k.2.1 i hi]
    · simpa [β, hi] using k.2.2 i hi
  obtain ⟨φ, hφ⟩ := CabledHomology.exists_coefficient T β
  have hψ : ∀ (k : Index J α) c,
      φ (g (mk.inTheory A T k 0 (ConstantTheory.scalar ℚ 0 c)).1) = c := fun k c =>
    (congrArg φ (hg k 0 _)).trans ((hφ _ _ _ _).trans (ConstantTheory.coefficient_scalar ℚ c))
  have hmem : ∀ (k : Index J α) c,
      (mk.inTheory A T k 0 (ConstantTheory.scalar ℚ 0 c)).1 ∈ part A T J α 0 := fun k c =>
    Submodule.subset_span ⟨k, 0, ConstantTheory.scalar ℚ 0 c, by simp, rfl⟩
  let k₀ : Index J α := ⟨(fun i => if i ∈ J then 1 else (α i).toNat,
    fun i => if i ∈ J then 0 else (-α i).toNat), fun i hi => by simp [hi], fun i hi => by simp [hi]⟩
  let f : part A T J α 0 →ₗ[ℚ] ℚ := (φ.comp g).comp (Submodule.subtype _)
  have h1 : Module.finrank ℚ (part A T J α 0) = 1 :=
    (finrank_part_constantTheory T J α 0).trans (if_pos rfl)
  have := Module.finite_of_finrank_pos (h1.symm ▸ one_pos)
  have hf : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h1.trans (Module.finrank_self ℚ).symm)).2 fun c => ⟨⟨_, hmem k₀ c⟩, hψ k₀ c⟩
  refine ⟨_, fun h => one_ne_zero ((hψ k₀ 1).symm.trans ((congrArg (φ.comp g) h).trans
    (map_zero _))), fun k c => ?_⟩
  refine congrArg Subtype.val (hf (a₁ := ⟨_, hmem k c⟩) (a₂ := c • ⟨_, hmem k₀ 1⟩) ?_)
  rw [map_smul]
  exact (hψ k c).trans ((mul_one c).symm.trans (congrArg (c * ·) (hψ k₀ 1).symm))

/-- **A class that vanishes.**  For `N = 3` there is a theory, with homology in bidegree `0` for
every link, in which all classes of the great circle with one pair of opposite parallels are
zero. -/
theorem exists_mk_eq_zero : ∃ A : Theory.{0} ℚ 3, (∀ S, ∃ v : A.space S 0, v ≠ 0) ∧
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube L),
      IsRoundTube T ∧ ∃ k : Index ∅ (0 : Fin 1 → ℤ), k.1 = (1, 1) ∧
        ∀ d v, mk.inTheory A T k d v = 0 := by
  obtain ⟨k, hk, h⟩ := evenTheory_pair_mem_span
  exact ⟨KhovanovStudies.EvenTheory.evenTheory ℚ, fun S => ⟨⟨1, by
    simp [KhovanovStudies.EvenTheory.part]⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩, _, _,
      isRoundTube_tube, k, hk.trans (Prod.ext
        (funext fun i => by simp [addPair, Subsingleton.elim i 0])
          (funext fun i => by simp [addPair, Subsingleton.elim i 0])),
        fun d v => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (h d v))⟩

/-- **A class that does not vanish.**  For `N = 2` there is a theory in which two parallels of the
great circle, directed alike, have in every bidegree a class that is not zero in the colimit. -/
theorem exists_parallels_mk_ne_zero : ∃ (A : Theory.{0} ℚ 2)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube L),
      IsRoundTube T ∧ ∃ k : Index ∅ (2 : Fin 1 → ℤ), k.1 = (2, 0) ∧
        ∀ d, ∃ v, mk.inTheory A T k d v ≠ 0 := by
  obtain ⟨k, hk, h⟩ := exists_parallels_part
  refine ⟨KhovanovStudies.SurvivingClass.theory ℚ 2, _, _, isRoundTube_tube, k, hk, fun d => ?_⟩
  obtain ⟨v, hv⟩ := h d
  refine ⟨v, fun h0 => absurd ((hv (d.1, d.2 - 3)).1 ?_) (by simp [Prod.ext_iff])⟩
  exact (congrArg (· ∈ part _ _ _ _ _) (congrArg Subtype.val h0)).mpr (Submodule.zero_mem _)

end FurtherNotions.cableColimit

/-! ### Khovanov homology -/

namespace Supplements.CableClass

open FurtherNotions FurtherNotions.cableColimit StatementNotions
open Knot.SphereTube (tube)

attribute [local instance] optionOrder

/-- The relations of the colimit span the same module as those of the lemmas on permutations. -/
private theorem relators_eq {R : Type} [CommRing R] {m : ℕ} (A : Theory.{0} R 2)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (J : Finset (Fin m)) (α : Fin m → ℤ) :
    Submodule.span R (cableColimit.relators A T J α) = Submodule.span R (relators A T J α) := by
  have hann : ∀ (k : Index J α) {i : Fin m} (hi : i ∉ J) E {j : ℤ}
      (x : A.space roundUnknot (0, j)) {d : ℤ × ℤ} (v : A.space (cable T k.1) d),
      @Eq (FurtherNotions.cableColimit.Sum A T J α) (annulus A k hi E x v)
        (cableColimit.annulus A k hi E x v) := by
    intro k i hi E j x d v
    first
      | rfl
      | (refine congrArg (of A T (k.addPair hi) _) (congrArg (A.evaluate E _) (funext fun b => ?_))
         rcases b with _ | ⟨⟩ <;> rfl)
      | (have key : ∀ δ δ' f f', δ = δ' → HEq f f' →
             of A T (k.addPair hi) _ (A.evaluate E δ f) =
               of A T (k.addPair hi) _ (A.evaluate E δ' f') := by
           intro δ δ' f f' h1 h2
           subst h1
           cases h2
           rfl
         refine key _ _ _ _ (funext fun b => ?_) (Function.hfunext rfl fun b b' hb => ?_)
         · rcases b with _ | ⟨⟩ <;> rfl
         · cases hb
           rcases b with _ | ⟨⟩ <;> exact HEq.rfl)
      | exact ((congrArg _ (A.dotMap_of E x d v)).trans (inclusion_of _ _ _)).symm
      | (unfold FurtherNotions.cableColimit.annulus cableColimit.annulus
         try unfold FurtherNotions.cableColimit.of cableColimit.of)
  have main : Submodule.span (M := FurtherNotions.cableColimit.Sum A T J α) R
      (cableColimit.relators A T J α) = Submodule.span R (relators A T J α) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro r (⟨k, b, E, d, v, hb, hE, h⟩ |
        ⟨k, i, hi, E, d, v, hE, ⟨x, hx, h⟩ | ⟨j, x, hj, h⟩⟩)
      · first
          | exact Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hb, hE, h⟩)
          | exact Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, hb, h⟩)
      · have h1 : r = of A T k d v - annulus A k hi E x v :=
          Eq.trans (α := FurtherNotions.cableColimit.Sum A T J α) h
            (congrArg (fun y : FurtherNotions.cableColimit.Sum A T J α => of A T k d v - y)
              (hann k hi E x v)).symm
        exact Submodule.subset_span (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inl ⟨x, hx, h1⟩⟩)
      · have h1 : r = annulus A k hi E x v :=
          Eq.trans (α := FurtherNotions.cableColimit.Sum A T J α) h (hann k hi E x v).symm
        exact Submodule.subset_span (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inr ⟨j, x, hj, h1⟩⟩)
    · rintro r (⟨k, b, E, d, v, hb, hE, h⟩ |
        ⟨k, i, hi, E, d, v, hE, ⟨x, hx, h⟩ | ⟨j, x, hj, h⟩⟩)
      · first
          | exact Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hb, hE, h⟩)
          | exact Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, hb, h⟩)
      · have h1 := congrArg (fun y : FurtherNotions.cableColimit.Sum A T J α => of A T k d v - y)
          (hann k hi E x v)
        have h2 := Eq.trans (α := FurtherNotions.cableColimit.Sum A T J α) h h1
        exact Submodule.subset_span (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inl ⟨x, hx, h2⟩⟩)
      · have h1 : r = cableColimit.annulus A k hi E x v :=
          Eq.trans (α := FurtherNotions.cableColimit.Sum A T J α) h (hann k hi E x v)
        exact Submodule.subset_span (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inr ⟨j, x, hj, h1⟩⟩)
  exact main

/-- **Full symmetrisation.**  For `N = 2` every permutation of the parallels of the components,
whatever their directions, acts on the module of a cable by maps that keep the classes: two opposite
parallels are exchanged by `id - ⌣ ∘ ⌢`, and `⌣` is an annulus without dots. -/
theorem exists_inTheory_permutation : ∀ {R : Type} [CommRing R] (A : Theory.{0} R 2) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {J : Finset (Fin m)} {α : Fin m → ℤ} (k : Index J α)
    (σ : ∀ i, Equiv.Perm (Fin (k.1.1 i) ⊕ Fin (k.1.2 i))),
    ∃ f, IsStrandPermutation.InTheory A T σ f ∧
      ∀ d v, mk.inTheory A T k d (f d v) = mk.inTheory A T k d v := by
  intro R _ A m L T J α k σ
  obtain ⟨f, hf, h⟩ := exists_permutation_sub_mem (A := A) (T := T) k.2 σ
  exact ⟨f, hf, fun d v => Subtype.ext ((Submodule.Quotient.eq _).2 (h d v)).symm⟩

section Foams

variable {F : Type} [Field F] {K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A}} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {J : Finset (Fin m)} {α : Fin m → ℤ}

/-- In `gl₂` homology, too, a class agrees with its images under all permutations of the
parallels. -/
theorem exists_mk_permutation {k : (Fin m → ℕ) × (Fin m → ℕ)} (hJ : ∀ i ∈ J, k.1 i = 1 ∧ k.2 i = 0)
    (hk : ∀ i ∉ J, (k.1 i : ℤ) - k.2 i = α i) (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) :
    ∃ f, IsStrandPermutation K T σ f ∧
      ∀ d v, mk K T (J := J) (α := α) k hJ hk d (f d v) = mk K T k hJ hk d v := by
  obtain ⟨f, hf, h⟩ := exists_inTheory_permutation K.1 T ⟨k, hJ, hk⟩ σ
  exact ⟨f, hf, fun d v => congrArg (DirectSum.lof F (ℤ × ℤ) (fun p => cableColimit K T J α p) _)
    (h d v)⟩

/-- **The colimit of the symmetrised cables.**  The symmetric linear maps on the `gl₂` homologies of
the cables are those of exactly one linear map on the colimit.  So the relations of the colimit are
those of the full symmetrisation and of the dotted annuli: the annuli without dots add none. -/
theorem existsUnique_lift_permutation [CharZero F] {M : Type*} [AddCommGroup M] [Module F M]
    {f : Sum K.1 T J α →ₗ[F] M} (hf : IsSymmetric K T f) :
    ∃! φ : (⨁ p, cableColimit K T J α p) →ₗ[F] M, φ ∘ₗ classOf K T J α = f := by
  obtain ⟨φ, hφ⟩ := exists_map_of_permutations (A := K.1) (T := T) K.2.hasUnlinkValues
    (fun k hk => f ∘ₗ inclusion K.1 T hk)
    (fun k hk σ s hs x => LinearMap.congr_fun (f := f ∘ₗ inclusion K.1 T hk ∘ₗ DirectSum.lmap s)
      (g := f ∘ₗ inclusion K.1 T hk) (DirectSum.linearMap_ext F fun d => LinearMap.ext fun v =>
        (congrArg (f ∘ₗ inclusion K.1 T hk) (DirectSum.lmap_lof s d v)).trans
          ((congrArg f (inclusion_of hk d _)).trans ((hf.permutation ⟨k, hk⟩ σ s hs d v).trans
            (congrArg f (inclusion_of hk d v)).symm))) x)
    fun k hk i hk' E x hx hE y => by
      obtain ⟨φ, hφ, h⟩ := IsPairInsertion.exists_inTheory (T := T) ⟨hx, hE⟩
      exact LinearMap.congr_fun (f := f ∘ₗ inclusion K.1 T hk' ∘ₗ K.1.dotMap E x)
        (g := f ∘ₗ inclusion K.1 T hk) (DirectSum.linearMap_ext F fun d => LinearMap.ext fun v =>
          (congrArg (f ∘ₗ inclusion K.1 T hk') ((K.1.dotMap_of E x d v).trans (h d v))).trans
            ((congrArg f (inclusion_of hk' _ _)).trans
              ((hf.dottedAnnulus ⟨k, hk⟩ (hasClass_addPair_iff.1 hk').1 φ hφ d v).trans
                (congrArg f (inclusion_of hk d v)).symm))) y
  refine existsUnique_comp_classOf fun r hr => ?_
  have h : φ ∘ₗ Submodule.mkQ _ = f := DirectSum.linearMap_ext F fun ⟨k, d⟩ =>
    LinearMap.ext fun v => (congrArg (fun y => φ (Submodule.Quotient.mk y))
      (inclusion_of k.2 d v).symm).trans ((hφ k.1 k.2 _).trans (congrArg f (inclusion_of k.2 d v)))
  exact (LinearMap.congr_fun h r).symm.trans ((congrArg φ ((Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span hr))).trans (map_zero φ))

/-- **The unknot with framing `0`.**  The homology of its cable with `n` parallels is
`(F[x]/(x²))^⊗n`, with a basis indexed by the sets of parallels: those in the set have the factor
`1`, the others `x`.  In the colimit, at every class `α`, only the number `j` of factors `1` counts.
The classes for `j = 0, 1, 2, ...` are a basis, of bidegrees `(0, 0), (0, -2), (0, -4), ...`: the
polynomial representation of the Kirby object.  So the 2-handlebody `S² × B²` without a link in its
boundary has the same module at every `α`, even or odd. -/
theorem exists_basis_mk_unknot [CharZero F]
    (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A}) (α : Fin 1 → ℤ) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube L),
      IsRoundTube T ∧ ∃ e : Module.Basis ℕ F (⨁ p, cableColimit K T ∅ α p),
        (∀ j : ℕ, e j ∈ LinearMap.range
          (DirectSum.lof F (ℤ × ℤ) (fun p => cableColimit K T ∅ α p) (0, -2 * j))) ∧
        ∀ k : Index ∅ α,
          ∃ w : Module.Basis (Finset (Strand k.1)) F (⨁ d, K.1.space (cable T k.1) d),
            ∀ s, ∃ v, w s = DirectSum.of (fun d => K.1.space (cable T k.1) d)
                (0, (Fintype.card (Strand k.1) : ℤ) - 2 * s.card) v ∧
              mk K T k.1 k.2.1 k.2.2 _ v = e s.card := by
  obtain ⟨w, e, hw, he⟩ := exists_basis_unknot K α
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (part K.1 (tube 0) ∅ α))
    (isInternal_part K.1 (tube 0) ∅ α)
  have hmk : ∀ k hJ hk s, ∃ v, w k s = DirectSum.of (fun d => K.1.space (cable (tube 0) k) d)
      (0, (Fintype.card (Strand k) : ℤ) - 2 * s.card) v ∧
        mk K (tube 0) (J := ∅) (α := α) k hJ hk _ v = e.map E.symm s.card := fun k hJ hk s => by
    obtain ⟨v, hv⟩ := hw k s
    have h := (congrArg Submodule.Quotient.mk
      ((congrArg (inclusion K.1 (tube 0) ⟨hJ, hk⟩) hv).trans
        (inclusion_of ⟨hJ, hk⟩ _ v))).symm.trans (he k ⟨hJ, hk⟩ s)
    exact ⟨v, hv, (E.symm_apply_eq.2 (coeLinearMap_mk hJ hk _ v).symm).symm.trans
      ((congrArg E.symm h).trans (Module.Basis.map_apply e E.symm _).symm)⟩
  refine ⟨_, _, isRoundTube_tube, e.map E.symm, fun j => ?_,
    fun k => ⟨w k.1, hmk k.1 k.2.1 k.2.2⟩⟩
  let k : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun i => j + (α i).toNat, fun i => j + (-α i).toNat)
  have hk : Fintype.card (Strand k) = k.1 0 + k.2 0 := by simp [Fintype.card_sigma]
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Strand k)))
    (n := j) (by rw [Finset.card_univ, hk]; simp only [k]; omega)
  obtain ⟨v, -, hv⟩ := hmk k (by simp) (fun i _ => by simp only [k]; omega) s
  have hd : ((0, (Fintype.card (Strand k) : ℤ) - 2 * s.card) : ℤ × ℤ) +
      (0, (1 - ((2 : ℕ) : ℤ)) * ∑ i ∈ (∅ : Finset (Fin 1))ᶜ, ((k.1 i : ℤ) + k.2 i)) =
        (0, -2 * (j : ℤ)) := by
    rw [hk, hs]
    simp
    ring
  exact hd ▸ ⟨_, hv.trans (congrArg (e.map E.symm) hs)⟩

end Foams

end Supplements.CableClass

end
