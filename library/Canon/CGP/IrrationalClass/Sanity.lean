/-
Tests for irrational classes of decorated surfaces.
-/
import Canon.CGP.DecoratedSurface.Sanity
import Canon.CGP.IrrationalClass
import Canon.CGP.Sphere
import Canon.Lemmas.CGP.PolarSphereHomology
import Canon.Lemmas.CGP.SurfaceOfPeriods
import Canon.Lemmas.CGP.TorusPeriodClass
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.LinearAlgebra.Lagrangian.Sanity

/-!
# Tests for irrational classes of decorated surfaces

* The value of the class of a decorated surface on the homology class of a loop is its value on
  the loop (`exists_periodHom_eq_evalLoop`).
* Link with the form of the definition in Subsection 6.4 of the source: when the homology has no
  torsion, a class is irrational exactly when its value on every non-zero homology class is not
  an integer modulo `2` (`isIrrational_iff_forall_periodHom_ne_intCast`), and exactly when it is
  injective on homology (`isIrrational_iff_injective`).
* Real examples: the sphere with two marked points coloured by the typical module `V_i`, whose
  class has the non-zero value `i + r - 1` on a meridian (`isIrrational_typicalSphere_I`,
  `exists_periodHom_typicalSphere_I_ne_zero`); a decorated surface whose complement of marked
  points has no first homology, such as the empty decorated surface.
* Failing examples: a class with a non-zero rational value on a loop is not irrational; so the
  colour of a marked point of a decorated surface with an irrational class has degree zero or a
  degree which is not rational; the sphere with two marked points coloured by `V_{1/2}`, and the
  decorated spheres at even levels, whose class has the value `1` on the meridians of two marked
  points, do not have an irrational class.
* Any genus: for a free first homology the class is irrational exactly when no non-trivial
  integral combination of the periods on a basis is rational (`isIrrational_iff_periods`).
  Every family of complex numbers is the family of periods of a class of the surface without
  marked points, irrational classes are dense among these, and every genus has irrational classes
  and, from genus one on, a class which is not (`isIrrational_surfaceOfPeriods_iff`,
  `dense_setOf_isIrrational_surfaceOfPeriods`, `exists_isIrrational_genus`).
* Genus one: on the decorated torus `ℝ² / ℤ²` with no marked point, whose class has the periods
  `a` and `b` on the two circles, the first homology is free on the two circles and the value
  on `m • c₁ + n • c₂` is `m • a + n • b`; the class is irrational exactly when no combination
  `m • a + n • b` with `(m, n) ≠ (0, 0)` is the class of a rational number
  (`isIrrational_torusOfPeriods_iff`), that is, for complex periods `α` and `β`, when `1`, `α`
  and `β` are linearly independent over `ℚ` (`isIrrational_torusOfPeriods_mk_iff`).  The periods
  `√2` and `i` give an irrational class; the periods `(0, i)`, `(1/2, i)` and `(√2, √2)` do not.
  The first homology of the torus has no torsion, so there the form of Subsection 6.4 needs no
  hypothesis (`isIrrational_torusOfPeriods_iff_forall_intCast`), and irrational classes are
  dense in the plane of periods (`dense_setOf_isIrrational_torusOfPeriods`).
-/

namespace CGP.IrrationalClassSanity

open AlgebraicTopology BordismB

variable {r : ℕ}

/-- The value of the class of a decorated surface on the homology class of a loop in the
complement of the marked points is the value of the class on the loop. -/
theorem exists_periodHom_eq_evalLoop (S : DecoratedSurface r)
    {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} (γ : Path y y) :
    ∃ x, S.periodHom x =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        S.cohomologyClass := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ S.cohomologyClass
  obtain ⟨z, -, hz⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ
    (Submodule.inclusion (inf_le_right : relativeCocycles ℤ _ _ _ 1 ≤ _) φ) γ
  rw [DecoratedSurface.periodHom, ← hφ]
  exact ⟨_, hz⟩

/-- The values of an irrational class on non-zero homology classes are not integers modulo
`2`. -/
theorem periodHom_ne_intCast {S : DecoratedSurface r} (h : S.IsIrrational)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of ↥(MarkedPoint.pt '' S.marks)ᶜ)} (hx : x ≠ 0) (k : ℤ) :
    S.periodHom x ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have := h x hx (k : ℚ)
  rwa [Rat.cast_intCast] at this

/-- An irrational class is injective on homology. -/
theorem periodHom_injective {S : DecoratedSurface r} (h : S.IsIrrational) :
    Function.Injective S.periodHom := by
  refine (injective_iff_map_eq_zero S.periodHom).2 fun x hx => ?_
  by_contra hne
  refine h x hne 0 ?_
  rw [hx, Rat.cast_zero]
  rfl

/-- Link with the source's Subsection 6.4: when the first homology of the complement of the
marked points has no torsion, the class is irrational as soon as its value on every non-zero
homology class is not an integer modulo `2`. -/
theorem isIrrational_iff_forall_periodHom_ne_intCast (S : DecoratedSurface r)
    [IsAddTorsionFree (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(MarkedPoint.pt '' S.marks)ᶜ))] :
    S.IsIrrational ↔ ∀ x, x ≠ 0 → ∀ k : ℤ,
      S.periodHom x ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine ⟨fun h x hx k => periodHom_ne_intCast h hx k, fun h x hx q hq => ?_⟩
  have hne : q.den • x ≠ 0 := fun h0 =>
    hx (IsAddTorsionFree.nsmul_right_injective q.den_nz (h0.trans (nsmul_zero _).symm))
  refine h (q.den • x) hne q.num ?_
  rw [map_nsmul, hq, ← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  exact_mod_cast Rat.den_mul_eq_num q

/-- When the first homology of the complement of the marked points has no torsion, the class is
irrational exactly when it is injective on homology. -/
theorem isIrrational_iff_injective (S : DecoratedSurface r)
    [IsAddTorsionFree (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(MarkedPoint.pt '' S.marks)ᶜ))] :
    S.IsIrrational ↔ Function.Injective S.periodHom := by
  refine ⟨periodHom_injective, fun h => ?_⟩
  rw [isIrrational_iff_forall_periodHom_ne_intCast]
  intro x hx k hk
  have hne : 2 • x ≠ 0 := fun h0 =>
    hx (IsAddTorsionFree.nsmul_right_injective two_ne_zero (h0.trans (nsmul_zero _).symm))
  refine hne (h ?_)
  rw [map_nsmul, hk, map_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff]
  exact ⟨k, by rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring⟩

/-- A decorated surface whose complement of marked points has no first homology has an
irrational class. -/
theorem isIrrational_of_subsingleton (S : DecoratedSurface r)
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(MarkedPoint.pt '' S.marks)ᶜ))] :
    S.IsIrrational :=
  fun x hx => (hx (Subsingleton.elim x 0)).elim

/-- Real example: the class of the empty decorated surface is irrational. -/
theorem isIrrational_empty (r : ℕ) : (DecoratedSurface.empty r).IsIrrational := by
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstance
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (one_ne_zero : (1 : ℕ) ≠ 0)
    ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ
  exact isIrrational_of_subsingleton _

/-- Failing example: a class which takes on some loop a non-zero value which is the class of a
rational number is not irrational. -/
theorem not_isIrrational_of_evalLoop_eq (S : DecoratedSurface r)
    {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} (γ : Path y y) (q : ℚ)
    (hq : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      S.cohomologyClass = ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h0 : ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0) : ¬ S.IsIrrational := by
  intro h
  obtain ⟨x, hx⟩ := exists_periodHom_eq_evalLoop S γ
  refine h x (fun hx0 => h0 ?_) q (hx.trans hq)
  rw [← hq, ← hx, hx0, map_zero]

/-- The colour of a marked point of a decorated surface with an irrational class has degree
zero, or a degree which is not the class of a rational number. -/
theorem degree_eq_zero_of_isIrrational {S : DecoratedSurface r} (h : S.IsIrrational)
    {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) (q : ℚ)
    (hq : p.degree = ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) : p.degree = 0 := by
  by_contra hne
  obtain ⟨y, γ, -, hγ⟩ := S.exists_loop p hp
  rcases hpos : p.positive with _ | _
  · rw [hpos, if_neg (by simp), hq] at hγ
    exact not_isIrrational_of_evalLoop_eq S γ q hγ (hq ▸ hne) h
  · rw [hpos, if_pos rfl, hq] at hγ
    refine not_isIrrational_of_evalLoop_eq S γ (-q) ?_ ?_ h
    · rw [hγ, Rat.cast_neg]
      rfl
    · rw [Rat.cast_neg]
      intro h0
      refine hne ?_
      rw [hq, ← neg_eq_zero]
      exact h0

/-- Failing example: at an even level `r` the class of the decorated sphere `Ŝ_k` is not
irrational: the degree `r - 1` of the colour `V_0` of its marked points is the class of an odd
integer. -/
theorem not_isIrrational_sphere [NeZero r] (hr : Even r) (k : ℤ) : ¬ (sphere r k).IsIrrational := by
  intro h
  have hq : (sphereRightMark r).degree =
      ((((r : ℤ) - 1 : ℤ) : ℚ) : ℂ) := by
    change (((0 : ℂ) + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
    congr 1
    push_cast
    ring
  have h0 := degree_eq_zero_of_isIrrational h
    (show sphereRightMark r ∈ (sphere r k).marks from Or.inl (Or.inr rfl)) _ hq
  rw [hq, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨m, hm⟩ := h0
  obtain ⟨j, rfl⟩ := hr
  rw [zsmul_eq_mul] at hm
  have hm' : m * 2 = ((j + j : ℕ) : ℤ) - 1 := by exact_mod_cast hm
  push_cast at hm'
  omega

/-- Real example, at the level `2`: the class of the empty decorated surface is irrational. -/
theorem isIrrational_empty_two : (DecoratedSurface.empty 2).IsIrrational :=
  isIrrational_empty 2

/-- Failing example, at the level `2`: the class of the decorated sphere `Ŝ_0` is not
irrational. -/
theorem not_isIrrational_sphere_two : ¬ (sphere 2 0).IsIrrational :=
  not_isIrrational_sphere even_two 0

/-- The class of the sphere with two marked points coloured by a module of degree `d`, which
has the value `d` on the meridian of the negative point, is irrational as soon as no non-zero
integer multiple of `d` is the class of a rational number. -/
theorem isIrrational_polarSphere (V : QuantumGroup.UnrolledSl2.WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree r d V)
    (hd : ∀ n : ℤ, n ≠ 0 → ∀ q : ℚ, n • d ≠ ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    (DecoratedSurface.Sanity.polarSphere V d hV).IsIrrational := by
  intro x hx q hq
  have hP : ∀ y ∈ MarkedPoint.pt '' (DecoratedSurface.Sanity.polarSphere V d hV).marks,
      y = rightPole ∨ y = leftPole := by
    intro y hy
    rw [(DecoratedSurface.Sanity.polarSphere_marks V d hV).2.2.1] at hy
    exact hy.symm
  obtain ⟨n, hn, m, hm⟩ := exists_zsmul_kronecker_polarClass
    (DecoratedSurface.Sanity.rightPole_mem_polarMarks V d hV)
    (DecoratedSurface.Sanity.leftPole_mem_polarMarks V d hV) hP _
    (subsingleton_preimage_range_const bottomPole) d hx
  refine hd n hn (m * q) ?_
  rw [← hm]
  change m • (DecoratedSurface.Sanity.polarSphere V d hV).periodHom x = _
  rw [hq, ← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- Real example: the class of the sphere with two marked points coloured by the typical
module `V_α` with `α = i`, which has the value `i + r - 1` on the meridian of the negative
point, is irrational. -/
theorem isIrrational_typicalSphere_I (r : ℕ) :
    (DecoratedSurface.Sanity.typicalSphere r Complex.I).IsIrrational := by
  refine isIrrational_polarSphere _ _ _ fun n hn q hq => hn ?_
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
  obtain ⟨k, hk⟩ := hq
  have h := congrArg Complex.im hk
  simp at h
  exact h

/-- The condition on the sphere with two marked points coloured by `V_i` is not empty: its class
has a non-zero value. -/
theorem exists_periodHom_typicalSphere_I_ne_zero (r : ℕ) :
    ∃ x, (DecoratedSurface.Sanity.typicalSphere r Complex.I).periodHom x ≠ 0 := by
  obtain ⟨y, γ, -, hγ⟩ := (DecoratedSurface.Sanity.typicalSphere r Complex.I).exists_loop
    (sphereMark r rightPole rightPole_one false _ _ _) (Or.inr rfl)
  obtain ⟨x, hx⟩ := exists_periodHom_eq_evalLoop _ γ
  refine ⟨x, ?_⟩
  rw [hx, hγ]
  change ((Complex.I + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  have h := congrArg Complex.im hk
  simp at h

/-- Failing example: the class of the sphere with two marked points coloured by the typical
module `V_α` with `α = 1/2` is not irrational: its value `r - 1/2` on the meridian of the
negative point is the class of a rational number, and not zero. -/
theorem not_isIrrational_typicalSphere_half (r : ℕ) :
    ¬ (DecoratedSurface.Sanity.typicalSphere r (1 / 2)).IsIrrational := by
  intro h
  have h0 := degree_eq_zero_of_isIrrational h
    (p := sphereMark r rightPole rightPole_one false _ _ _) (Or.inr rfl) ((r : ℚ) - 1 / 2)
    (by
      change (((1 / 2 : ℂ) + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
      congr 1
      push_cast
      ring)
  change (((1 / 2 : ℂ) + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [zsmul_eq_mul] at hk
  have h1 : ((4 * k : ℤ) : ℂ) = ((2 * r - 1 : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * hk
  have h2 : 4 * k = 2 * (r : ℤ) - 1 := Int.cast_injective h1
  omega

/-! ### Any genus: the periods on a basis of homology -/

/-- On a surface of any genus whose complement of marked points has the first homology free on
a finite basis `e`, with `periodHom (e i)` the class of `α i`, the class is irrational exactly
when no non-trivial integral combination of the periods `α i` is a rational number. -/
theorem isIrrational_iff_periods {ι : Type*} [Fintype ι] (S : DecoratedSurface r)
    (e : Module.Basis ι ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(MarkedPoint.pt '' S.marks)ᶜ)))
    (α : ι → ℂ) (hα : ∀ i, S.periodHom (e i) = (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    S.IsIrrational ↔ ∀ c : ι → ℤ, c ≠ 0 → ∀ q : ℚ, ∑ i, (c i : ℂ) * α i ≠ q := by
  have hval : ∀ c : ι → ℤ, S.periodHom (e.equivFun.symm c) =
      ((∑ i, (c i : ℂ) * α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun c => by
    rw [Module.Basis.equivFun_symm_apply, map_sum, ← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine ((congrArg S.periodHom (int_smul_eq_zsmul _ (c i) (e i))).trans
      (map_zsmul S.periodHom (c i) (e i))).trans ?_
    rw [hα, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  constructor
  · intro h c hc q hq
    refine h (e.equivFun.symm c) (fun h0 => hc ?_) q (by rw [hval, hq])
    exact e.equivFun.symm.injective (h0.trans (map_zero _).symm)
  · intro h x hx q hq
    obtain ⟨c, rfl⟩ := e.equivFun.symm.surjective x
    rw [hval, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    refine h c (fun h0 => hx (by rw [h0, map_zero])) (q - 2 * k) ?_
    rw [zsmul_eq_mul] at hk
    push_cast
    linear_combination hk

/-! ### Genus one: the torus with two periods -/

/-- The decorated torus with the periods `a` and `b` is the torus `ℝ² / ℤ²`, a closed oriented
surface of genus one, with no marked point. -/
theorem torusOfPeriods_surface_marks (r : ℕ) (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (torusOfPeriods r a b).surface = BordismB.flatTorus ∧ (torusOfPeriods r a b).marks = ∅ :=
  ⟨rfl, rfl⟩

/-- The first homology of the torus is free on the classes of its two circles: every class is
a combination `m • c₁ + n • c₂` for exactly one pair of integers, its winding numbers. -/
theorem existsUnique_eq_zsmul_add_zsmul (r : ℕ) (x : TorusHomology r) :
    ∃! p : ℤ × ℤ, x = p.1 • torusCircleOne r + p.2 • torusCircleTwo r := by
  refine ⟨torusWinding r x, eq_zsmul_torusCircleOne_add_zsmul_torusCircleTwo r x, ?_⟩
  rintro ⟨m, n⟩ h
  rw [h, torusWinding_zsmul_add_zsmul]

/-- The class of the decorated torus with the periods `a` and `b` takes the value `a` on the
first circle. -/
theorem periodHom_torusOfPeriods_torusCircleOne (r : ℕ)
    (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (torusOfPeriods r a b).periodHom (torusCircleOne r) = a := by
  rw [periodHom_torusOfPeriods, torusWinding_torusCircleOne]
  simp

/-- The class of the decorated torus with the periods `a` and `b` takes the value `b` on the
second circle. -/
theorem periodHom_torusOfPeriods_torusCircleTwo (r : ℕ)
    (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (torusOfPeriods r a b).periodHom (torusCircleTwo r) = b := by
  rw [periodHom_torusOfPeriods, torusWinding_torusCircleTwo]
  simp

/-- **Genus one.**  The class of the decorated torus with the periods `a` and `b` is irrational
exactly when no combination `m • a + n • b`, with integers `m` and `n` not both zero, is the
class of a rational number. -/
theorem isIrrational_torusOfPeriods_iff (r : ℕ) (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (torusOfPeriods r a b).IsIrrational ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → ∀ q : ℚ,
        m • a + n • b ≠ ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · intro h m n hmn q hq
    refine h (m • torusCircleOne r + n • torusCircleTwo r) (fun h0 => ?_) q ?_
    · have hw := (torusWinding_zsmul_add_zsmul r m n).symm.trans
        ((torusWinding_eq_zero_iff r _).2 h0)
      rcases hmn with hm | hn
      · exact hm (congrArg Prod.fst hw)
      · exact hn (congrArg Prod.snd hw)
    · rw [periodHom_torusOfPeriods, torusWinding_zsmul_add_zsmul]
      exact hq
  · intro h x hx q hq
    refine h (torusWinding r x).1 (torusWinding r x).2 ?_ q
      ((periodHom_torusOfPeriods r a b x).symm.trans hq)
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hx ((torusWinding_eq_zero_iff r x).1 (Prod.ext hcon.1 hcon.2))

/-- In terms of complex periods: the class of the decorated torus with the periods `α` and `β`
modulo `2ℤ` is irrational exactly when no `m α + n β`, with integers `m` and `n` not both zero,
is a rational number, that is, when `1`, `α` and `β` are linearly independent over `ℚ`.  The
classes which are not irrational lie on countably many lines of the plane of periods. -/
theorem isIrrational_torusOfPeriods_mk_iff (r : ℕ) (α β : ℂ) :
    (torusOfPeriods r (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → ∀ q : ℚ, (m : ℂ) * α + n * β ≠ q := by
  rw [isIrrational_torusOfPeriods_iff]
  refine forall₂_congr fun m n => imp_congr_right fun _ => ?_
  constructor
  · intro h q hq
    refine h q ?_
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
      zsmul_eq_mul, zsmul_eq_mul, hq]
  · intro h q hq
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
      QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at hk
    refine h (q - 2 * k) ?_
    push_cast
    linear_combination hk

/-- Real example of genus one: the class of the decorated torus with the periods `√2` and `i`
is irrational. -/
theorem isIrrational_torusOfPeriods_sqrtTwo_I (r : ℕ) :
    (torusOfPeriods r (((Real.sqrt 2 : ℝ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ((Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational := by
  rw [isIrrational_torusOfPeriods_mk_iff]
  intro m n hmn q hq
  have him := congrArg Complex.im hq
  have hre := congrArg Complex.re hq
  simp at him hre
  have hm : m ≠ 0 := by
    rcases hmn with h | h
    · exact h
    · exact absurd him h
  exact (irrational_sqrt_two.intCast_mul hm) ⟨q, hre.symm⟩

/-- Real example of genus one, at the level `2`. -/
theorem isIrrational_torusOfPeriods_sqrtTwo_I_two :
    (torusOfPeriods 2 (((Real.sqrt 2 : ℝ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ((Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational :=
  isIrrational_torusOfPeriods_sqrtTwo_I 2

/-- Failing example of genus one: the class of the decorated torus with the periods `0` and `i`
is not irrational: it vanishes on the first circle, whose homology class is not zero, although
each of its non-zero values is a non-zero multiple of `i`. -/
theorem not_isIrrational_torusOfPeriods_zero_I (r : ℕ) :
    ¬ (torusOfPeriods r 0
      ((Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational := by
  rw [isIrrational_torusOfPeriods_iff]
  intro h
  refine h 1 0 (Or.inl one_ne_zero) 0 ?_
  rw [smul_zero, zero_zsmul, add_zero, Rat.cast_zero]
  rfl

/-- Failing example of genus one, at the level `2`. -/
theorem not_isIrrational_torusOfPeriods_zero_I_two :
    ¬ (torusOfPeriods 2 0
      ((Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational :=
  not_isIrrational_torusOfPeriods_zero_I 2

/-- Failing example of genus one: the class of the decorated torus with the periods `1/2` and
`i` is not irrational: its value on the first circle is the class of a rational number. -/
theorem not_isIrrational_torusOfPeriods_half_I (r : ℕ) :
    ¬ (torusOfPeriods r (((1 / 2 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ((Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational := by
  rw [isIrrational_torusOfPeriods_mk_iff]
  intro h
  exact h 1 0 (Or.inl one_ne_zero) (1 / 2) (by push_cast; ring)

/-- Failing example of genus one: the class of the decorated torus with both periods `√2` is
not irrational, although its values on the two circles are not rational: it vanishes on the
difference of the two circles.  The condition bears on every non-zero homology class, not on
the classes of a basis. -/
theorem not_isIrrational_torusOfPeriods_sqrtTwo_sqrtTwo (r : ℕ) :
    ¬ (torusOfPeriods r (((Real.sqrt 2 : ℝ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (((Real.sqrt 2 : ℝ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational := by
  rw [isIrrational_torusOfPeriods_mk_iff]
  intro h
  exact h 1 (-1) (Or.inl one_ne_zero) 0 (by push_cast; ring)

/-- On the torus the form of the definition in Subsection 6.4 of the source needs no
hypothesis: the first homology of the torus has no torsion, so the class of the decorated torus
is irrational exactly when its value on every non-zero homology class is not an integer modulo
`2`. -/
theorem isIrrational_torusOfPeriods_iff_forall_intCast (r : ℕ)
    (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (torusOfPeriods r a b).IsIrrational ↔ ∀ x, x ≠ 0 → ∀ k : ℤ,
      (torusOfPeriods r a b).periodHom x ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  @isIrrational_iff_forall_periodHom_ne_intCast r (torusOfPeriods r a b)
    (isAddTorsionFree_torusHomology r)

/-- **Irrational classes are generic on the torus**: the pairs of complex periods `(α, β)` for
which the class of the decorated torus is irrational are dense in the plane of periods; they
form the complement of countably many lines. -/
theorem dense_setOf_isIrrational_torusOfPeriods (r : ℕ) :
    Dense {p : ℂ × ℂ | (torusOfPeriods r (p.1 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (p.2 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational} := by
  have hset : {p : ℂ × ℂ | (torusOfPeriods r (p.1 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (p.2 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsIrrational} =
      ⋂ i : {mn : ℤ × ℤ // mn.1 ≠ 0 ∨ mn.2 ≠ 0} × ℚ,
        {p : ℂ × ℂ | (i.1.1.1 : ℂ) * p.1 + i.1.1.2 * p.2 ≠ i.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isIrrational_torusOfPeriods_mk_iff]
    constructor
    · rintro h ⟨⟨⟨m, n⟩, hmn⟩, q⟩
      exact h m n hmn q
    · intro h m n hmn q
      exact h ⟨⟨⟨m, n⟩, hmn⟩, q⟩
  rw [hset]
  refine dense_iInter_of_isOpen (fun i => ?_)
    (fun i => dense_setOf_intCast_mul_add_ne _ _ i.1.2 _)
  exact isOpen_ne_fun (by fun_prop) continuous_const

/-- **Any genus.**  On a closed surface without marked points the class with the complex periods `α`
on a basis `e` of the first homology is irrational exactly when no non-trivial integral combination
of the periods is rational. -/
theorem isIrrational_surfaceOfPeriods_iff (F : ExtendedSurface) {n : ℕ}
    (b : Fin n → F.surface.carrier) (hb : ∀ x : F.surface.carrier, ∃! i, b i ∈ connectedComponent x)
    {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℤ (Checks.CGPState.FirstHomology F.surface.carrier)) (α : ι → ℂ) :
    (Checks.CGPState.surfaceOfPeriods r F b hb (Checks.CGPState.periods F e α)).IsIrrational ↔
      ∀ c : ι → ℤ, c ≠ 0 → ∀ q : ℚ, ∑ i, (c i : ℂ) * α i ≠ q :=
  Checks.CGPState.forall_periodHom_surfaceOfPeriods_ne_iff r F b hb e α

/-- **Irrational classes are generic on every closed surface**: the families of complex periods on a
basis of the first homology which give an irrational class are dense. -/
theorem dense_setOf_isIrrational_surfaceOfPeriods (F : ExtendedSurface) {n : ℕ}
    (b : Fin n → F.surface.carrier) (hb : ∀ x : F.surface.carrier, ∃! i, b i ∈ connectedComponent x)
    {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℤ (Checks.CGPState.FirstHomology F.surface.carrier)) :
    Dense {α : ι → ℂ | (Checks.CGPState.surfaceOfPeriods r F b hb
      (Checks.CGPState.periods F e α)).IsIrrational} := by
  simpa only [isIrrational_surfaceOfPeriods_iff] using Checks.CGPState.dense_setOf_forall_sum_ne

/-- **Real and failing examples of every genus.**  On a closed surface of genus `g` without marked
points there are irrational classes; for `g ≥ 1` the class `0` is not irrational, since the surface
has non-zero homology classes. -/
theorem exists_isIrrational_genus (r g : ℕ) :
    (∃ S : DecoratedSurface r, Surface.IsOfType S.surface.carrier g 0 0 ∧ S.marks = ∅ ∧
      S.IsIrrational) ∧
    (g ≠ 0 → ∃ S : DecoratedSurface r, Surface.IsOfType S.surface.carrier g 0 0 ∧ S.marks = ∅ ∧
      S.periodHom = 0 ∧ ¬ S.IsIrrational) := by
  let M : ClosedOrientedManifold 2 :=
    { carrier := Surface.standard g
      compactSpace := isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
      orientation := Surface.standardOrientation g }
  have hM : Surface.IsOfType M.carrier g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard g))
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℝ M
  obtain ⟨L, hL⟩ := LinearMap.BilinForm.exists_isLagrangian β
  have := hM.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨e⟩ := hM.nonempty_addEquiv_abelianization_of_closed x
  let e' := Module.Basis.ofEquivFun
    ((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      x).symm.trans e).toIntLinearEquiv
  have hx : ∀ y : M.carrier, ∃! i : Fin 1, (fun _ => x) i ∈ connectedComponent y := fun y =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩
  refine ⟨?_, fun hg => ?_⟩
  · obtain ⟨α, hα⟩ :=
      (dense_setOf_isIrrational_surfaceOfPeriods (r := r) ⟨M, L, β, hβ, hL⟩ _ hx e').nonempty
    exact ⟨_, hM, rfl, hα⟩
  · let F : ExtendedSurface := ⟨M, L, β, hβ, hL⟩
    have h0 : (Checks.CGPState.surfaceOfPeriods r F _ hx 0).periodHom = 0 :=
      (Checks.CGPState.periodHom_surfaceOfPeriods r F _ hx 0).trans (LinearMap.zero_comp _)
    refine ⟨_, hM, rfl, h0, fun h => h ((Checks.CGPState.complHomology r M).symm
      (e' ⟨0, by omega⟩)) ((LinearEquiv.map_ne_zero_iff _).2 (e'.ne_zero _)) 0 ?_⟩
    refine (LinearMap.congr_fun h0 _).trans ?_
    rw [Rat.cast_zero]
    rfl

end CGP.IrrationalClassSanity
