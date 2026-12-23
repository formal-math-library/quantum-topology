import Canon.GroupTheory.LowerCentralGraded
import Canon.Lemmas.GroupTheory.HeisenbergSeries

/-!
# Tests for the graded Lie algebra of the lower central series

The bracket of two classes is the class of the commutator, torsion disappears over the
rationals, and for the integral Heisenberg group the parts of degree one and two do not vanish,
with the sign of the commutator `x y x⁻¹ y⁻¹`.
-/

namespace Group.LowerCentralGraded.Sanity

open scoped TensorProduct commutatorElement

attribute [local instance] commGroupQuot

open Witnesses

section General

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The bracket of the classes of `x` and `y` is the class of `x y x⁻¹ y⁻¹`. -/
theorem lie_classOf (p q : ℕ+) (g : term G p) (h : term G q) :
    ⁅classOf R p g.1 g.2, classOf R q h.1 h.2⁆ =
      classOf R (p + q) ⁅(g : G), (h : G)⁆ (commutator_mem g.2 h.2 (natPred_add p q).le) :=
  bracketHom_cls R p q g h

/-- The classes form a homomorphism. -/
theorem classOf_mul_apply (k : ℕ+) (g h : term G k) :
    classOf R k (g * h).1 (g * h).2 = classOf R k g.1 g.2 + classOf R k h.1 h.2 :=
  cls_mul R g h

/-- The class of an element of the next term is zero. -/
theorem classOf_eq_zero_of_mem (k : ℕ+) (g : term G k)
    (h : (g : G) ∈ (⊤ : Subgroup G).lowerCentralSeries k) : classOf R k g.1 g.2 = 0 :=
  cls_eq_zero R h

/-- A class lies in the part of its degree. -/
theorem classOf_mem_degreePart (k : ℕ+) (g : term G k) : classOf R k g.1 g.2 ∈ degreePart R G k :=
  ⟨_, rfl⟩

/-- Different degrees meet in zero. -/
theorem disjoint_degreePart {j k : ℕ+} (h : j ≠ k) :
    Disjoint (degreePart R G j) (degreePart R G k) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have e : (DirectSum.component R ℕ+ (fun k => R ⊗[ℤ] Piece G k) j) (incl R G j a) = a :=
    DFinsupp.single_eq_same
  have e' : (DirectSum.component R ℕ+ (fun k => R ⊗[ℤ] Piece G k) j) (incl R G k b) = 0 := by
    rw [DirectSum.component]
    exact DFinsupp.single_eq_of_ne h
  rw [hb, e] at e'
  rw [e', map_zero]

/-- The parts of all degrees span. -/
theorem iSup_degreePart : ⨆ k, degreePart R G k = ⊤ :=
  eq_top_iff.2 fun x _ => induction_incl R x (Submodule.zero_mem _)
    (fun k a => Submodule.mem_iSup_of_mem k ⟨a, rfl⟩) fun _ _ => Submodule.add_mem _

/-- The first term is the whole group. -/
theorem term_one : term G 1 = ⊤ := rfl

/-- In a commutative group there is nothing in degree two. -/
theorem classOf_two_eq_zero (A : Type*) [CommGroup A] (g : term A 2) :
    classOf R 2 g.1 g.2 = 0 := by
  have h : (g : A) = 1 := by
    have h' : (⊤ : Subgroup A).lowerCentralSeries 1 ≤ ⊥ :=
      Subgroup.commutator_le.2 fun x _ y _ => by simp [commutatorElement_def]
    exact Subgroup.mem_bot.1 (h' g.2)
  exact cls_eq_zero R (by rw [h]; exact one_mem _)

/-- The bracket of the Lie algebra is `lieBracket`, and on classes it is the class of the
commutator. -/
theorem lieBracket_classOf (p q : ℕ+) (g : term G p) (h : term G q) :
    lieBracket R G (classOf R p g.1 g.2) (classOf R q h.1 h.2) =
      classOf R (p + q) ⁅(g : G), (h : G)⁆ (commutator_mem g.2 h.2 (natPred_add p q).le) :=
  lie_classOf R p q g h

end General

/-- Over the rationals an element of finite order has class zero. -/
theorem classOf_eq_zero_of_sq {G : Type*} [Group G] (g : G) (hg : g ^ 2 = 1) :
    classOf ℚ 1 g (Subgroup.mem_top g) = 0 := by
  have h : classOf ℚ 1 g (Subgroup.mem_top g) +
      classOf ℚ 1 g (Subgroup.mem_top g) = 0 := by
    refine (classOf_mul_apply ℚ 1 ⟨g, Subgroup.mem_top g⟩ ⟨g, Subgroup.mem_top g⟩).symm.trans ?_
    exact cls_eq_zero ℚ (by
      change g * g ∈ _
      rw [← pow_two, hg]
      exact one_mem _)
  rw [← two_smul ℚ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The first coordinate on the abelianised Heisenberg group, with rational values. -/
noncomputable def firstCoord : ℚ ⊗[ℤ] Piece Heisenberg 1 →ₗ[ℚ] ℚ :=
  LinearMap.liftBaseChange ℚ (MonoidHom.toAdditiveLeft (QuotientGroup.lift (nextTerm Heisenberg 1)
    firstHom fun _ hg => firstHom_eq_one (Subgroup.mem_subgroupOf.1 hg))).toIntLinearMap

/-- The central coordinate on the commutator subgroup, with rational values. -/
noncomputable def centralCoord : ℚ ⊗[ℤ] Piece Heisenberg 2 →ₗ[ℚ] ℚ :=
  LinearMap.liftBaseChange ℚ (MonoidHom.toAdditiveLeft (QuotientGroup.lift (nextTerm Heisenberg 2)
    centralHom fun _ hg => centralHom_eq_one (Subgroup.mem_subgroupOf.1 hg))).toIntLinearMap

/-- The projection to the part of one degree. -/
noncomputable def proj (k : ℕ+) :
    LowerCentralGraded ℚ Heisenberg →ₗ[ℚ] ℚ ⊗[ℤ] Piece Heisenberg k :=
  DirectSum.component ℚ ℕ+ (fun k => ℚ ⊗[ℤ] Piece Heisenberg k) k

/-- The projection undoes the inclusion. -/
theorem proj_incl (k : ℕ+) (a : ℚ ⊗[ℤ] Piece Heisenberg k) :
    proj k (incl ℚ Heisenberg k a) = a :=
  DFinsupp.single_eq_same

/-- The class of the first generator has first coordinate `1`. -/
theorem firstCoord_classOf_X :
    firstCoord (proj 1 (classOf ℚ 1 X (Subgroup.mem_top X))) = 1 := by
  unfold classOf cls
  rw [proj_incl, firstCoord]
  erw [LinearMap.liftBaseChange_tmul, one_smul]
  exact Int.cast_one

/-- The bracket of the two generators has central coordinate `1`. -/
theorem centralCoord_lie_X_Y :
    centralCoord (proj (1 + 1)
      ⁅classOf ℚ 1 X (Subgroup.mem_top X), classOf ℚ 1 Y (Subgroup.mem_top Y)⁆) = 1 := by
  rw [lie_classOf ℚ 1 1 ⟨X, Subgroup.mem_top X⟩ ⟨Y, Subgroup.mem_top Y⟩, classOf, cls, proj_incl]
  change centralCoord (1 ⊗ₜ Additive.ofMul (QuotientGroup.mk _)) = 1
  rw [centralCoord, LinearMap.liftBaseChange_tmul, one_smul]
  change ((⁅X, Y⁆ : Heisenberg).c : ℚ) = 1
  simp [X, Y, commutatorElement_def]

/-- A class of degree one that is not zero has not degree two. -/
theorem classOf_X_notMem_degreePart_two :
    classOf ℚ 1 X (Subgroup.mem_top X) ∉ degreePart ℚ Heisenberg 2 := by
  intro h
  have h0 : classOf ℚ 1 X (Subgroup.mem_top X) = 0 :=
    Submodule.disjoint_def.1 (disjoint_degreePart ℚ (by decide)) _
      (classOf_mem_degreePart ℚ 1 ⟨X, Subgroup.mem_top X⟩) h
  have h1 := firstCoord_classOf_X
  rw [h0, map_zero, map_zero] at h1
  exact zero_ne_one h1

/-- Some group has a non-zero class of degree one. -/
theorem exists_classOf_ne_zero :
    ∃ g : term Heisenberg 1, classOf ℚ 1 g.1 g.2 ≠ 0 :=
  ⟨⟨X, Subgroup.mem_top X⟩, fun h0 => by
    have h1 := firstCoord_classOf_X
    rw [h0, map_zero, map_zero] at h1
    exact zero_ne_one h1⟩

end Group.LowerCentralGraded.Sanity
