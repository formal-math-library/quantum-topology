/-
Tests for Witt equivalence of metric groups.
-/
import Canon.Algebra.QuadraticForm.WittEquivalence
import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Algebra.QuadraticForm.MetricGroup.Sanity

/-!
# Tests for Witt equivalence of metric groups

Over the units of any field: the relation does not depend on the anisotropic metric groups
chosen, it is an equivalence relation compatible with orthogonal sums, and it has three other
descriptions, namely `MetricGroup.WittEquiv` (through a chosen maximal isotropic subgroup),
a common m-subquotient, and stable equivalence. The class of the trivial group consists of the
hyperbolic metric groups.

Over `ℂˣ`: the hyperbolic plane is equivalent, and not isometric, to the trivial group; the
semion is equivalent neither to the trivial group nor to its inverse, which has the same
underlying group.
-/

namespace MetricGroupWittSanity

open MetricGroupExamples MetricGroupSanity QuadraticMap

universe u v

section General

variable {k : Type v} [Field k]

/-! ### Independence of the representatives -/

/-- Every metric group has an anisotropic metric group, so the definition is never vacuous. -/
theorem exists_isAnisotropicSubquotientOf (G : MetricGroup.{u} kˣ) :
    ∃ A : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G :=
  GaussSumWitt.exists_isAnisotropicSubquotientOf G

/-- The condition does not depend on the representatives: two metric groups are Witt equivalent
exactly when all of their anisotropic metric groups are isometric. -/
theorem isWittEquivalent_iff_forall (G H : MetricGroup.{u} kˣ) :
    G.IsWittEquivalent H ↔ ∀ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G →
      B.IsAnisotropicSubquotientOf H → Nonempty (A.form.IsometryEquiv B.form) := by
  constructor
  · rintro ⟨A', B', hA', hB', ⟨e⟩⟩ A B hA hB
    obtain ⟨f⟩ := isAnisotropicSubquotientOf_unique hA hA'
    obtain ⟨g⟩ := isAnisotropicSubquotientOf_unique hB' hB
    exact ⟨(f.trans e).trans g⟩
  · intro h
    obtain ⟨A, hA⟩ := exists_isAnisotropicSubquotientOf G
    obtain ⟨B, hB⟩ := exists_isAnisotropicSubquotientOf H
    exact ⟨A, B, hA, hB, h A B hA hB⟩

/-- Two metric groups are Witt equivalent exactly when one metric group is an anisotropic metric
group of both. -/
theorem isWittEquivalent_iff_exists_common (G H : MetricGroup.{u} kˣ) :
    G.IsWittEquivalent H ↔ ∃ A : MetricGroup.{u} kˣ,
      A.IsAnisotropicSubquotientOf G ∧ A.IsAnisotropicSubquotientOf H := by
  constructor
  · rintro ⟨A, B, hA, ⟨L, hL, ⟨f⟩⟩, ⟨e⟩⟩
    exact ⟨A, hA, L, hL, ⟨e.trans f⟩⟩
  · rintro ⟨A, hA, hA'⟩
    exact ⟨A, A, hA, hA', ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- Witt equivalence is the relation `MetricGroup.WittEquiv`, which compares the quotients by a
maximal isotropic subgroup chosen once and for all in each group. -/
theorem isWittEquivalent_iff_wittEquiv (G H : MetricGroup.{u} kˣ) :
    G.IsWittEquivalent H ↔ G.WittEquiv H :=
  GaussSumWitt.wittEquiv_iff_exists.symm

/-! ### An equivalence relation -/

/-- Witt equivalence is reflexive. -/
theorem isWittEquivalent_refl (G : MetricGroup.{u} kˣ) : G.IsWittEquivalent G := by
  obtain ⟨A, hA⟩ := exists_isAnisotropicSubquotientOf G
  exact ⟨A, A, hA, hA, ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- Witt equivalence is symmetric. -/
theorem isWittEquivalent_symm {G H : MetricGroup.{u} kˣ} (h : G.IsWittEquivalent H) :
    H.IsWittEquivalent G := by
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := h
  exact ⟨B, A, hB, hA, ⟨e.symm⟩⟩

/-- Witt equivalence is transitive. -/
theorem isWittEquivalent_trans {G H K : MetricGroup.{u} kˣ} (h₁ : G.IsWittEquivalent H)
    (h₂ : H.IsWittEquivalent K) : G.IsWittEquivalent K := by
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := h₁
  obtain ⟨B', C, hB', hC, ⟨f⟩⟩ := h₂
  obtain ⟨g⟩ := isAnisotropicSubquotientOf_unique hB hB'
  exact ⟨A, C, hA, hC, ⟨(e.trans g).trans f⟩⟩

/-! ### Stable equivalence, m-subquotients and orthogonal sums -/

/-- Isometric metric groups are stably equivalent. -/
theorem stableEquiv_of_isometryEquiv {G H : MetricGroup.{u} kˣ}
    (e : G.form.IsometryEquiv H.form) : G.StableEquiv H :=
  ⟨MetricGroup.trivial, MetricGroup.trivial, GaussSumWitt.trivial_isHyperbolic,
    GaussSumWitt.trivial_isHyperbolic, ⟨e.prod (QuadraticMap.IsometryEquiv.refl _)⟩⟩

/-- Two metric groups are Witt equivalent exactly when they become isometric after adding
hyperbolic metric groups to them. -/
theorem isWittEquivalent_iff_stableEquiv (G H : MetricGroup.{u} kˣ) :
    G.IsWittEquivalent H ↔ G.StableEquiv H :=
  (isWittEquivalent_iff_wittEquiv G H).trans
    ⟨GaussSumWitt.stableEquiv_of_wittEquiv, GaussSumWitt.wittEquiv_of_stableEquiv⟩

/-- Isometric metric groups are Witt equivalent. -/
theorem isWittEquivalent_of_isometryEquiv {G H : MetricGroup.{u} kˣ}
    (e : G.form.IsometryEquiv H.form) : G.IsWittEquivalent H :=
  (isWittEquivalent_iff_stableEquiv G H).mpr (stableEquiv_of_isometryEquiv e)

/-- A metric group is stably equivalent to each of its m-subquotients. -/
theorem stableEquiv_of_isMSubquotientOf {A G : MetricGroup.{u} kˣ} (h : A.IsMSubquotientOf G) :
    G.StableEquiv A := by
  obtain ⟨I, hI, ⟨e⟩⟩ := h
  have s := (MetricGroup.stableSetoid.{u} kˣ).iseqv
  exact s.trans (GaussSumWitt.stableEquiv_subquotient G I hI)
    (stableEquiv_of_isometryEquiv (G := { toPreMetricGroup := G.subquotient I hI
                                          polarNondegenerate :=
                                            GaussSumWitt.subquotient_polarNondegenerate G I hI })
      e.symm)

/-- Two metric groups are Witt equivalent exactly when they have isomorphic m-subquotients
(Lemma A.32 of the source). -/
theorem isWittEquivalent_iff_exists_isMSubquotientOf (G H : MetricGroup.{u} kˣ) :
    G.IsWittEquivalent H ↔
      ∃ A : MetricGroup.{u} kˣ, A.IsMSubquotientOf G ∧ A.IsMSubquotientOf H := by
  constructor
  · intro h
    obtain ⟨A, hA, hA'⟩ := (isWittEquivalent_iff_exists_common G H).mp h
    exact ⟨A, isAnisotropicSubquotientOf_isMSubquotientOf hA,
      isAnisotropicSubquotientOf_isMSubquotientOf hA'⟩
  · rintro ⟨A, hA, hA'⟩
    have s := (MetricGroup.stableSetoid.{u} kˣ).iseqv
    exact (isWittEquivalent_iff_stableEquiv G H).mpr
      (s.trans (stableEquiv_of_isMSubquotientOf hA) (s.symm (stableEquiv_of_isMSubquotientOf hA')))

/-- Witt equivalence is compatible with orthogonal sums. -/
theorem isWittEquivalent_prod {G G' H H' : MetricGroup.{u} kˣ} (hG : G.IsWittEquivalent G')
    (hH : H.IsWittEquivalent H') : (G.prod H).IsWittEquivalent (G'.prod H') := by
  rw [isWittEquivalent_iff_stableEquiv] at hG hH ⊢
  have key : ∀ a a' b b' : WittGroup.{u} kˣ, a = a' → b = b' → a + b = a' + b' :=
    fun _ _ _ _ h₁ h₂ => congrArg₂ (· + ·) h₁ h₂
  exact Quotient.exact (s := MetricGroup.stableSetoid.{u} kˣ)
    (key (Quotient.mk _ G) (Quotient.mk _ G') (Quotient.mk _ H) (Quotient.mk _ H')
      (Quotient.sound hG) (Quotient.sound hH))

/-- The metric groups Witt equivalent to the trivial one are the hyperbolic ones, those with a
Lagrangian subgroup. -/
theorem isWittEquivalent_trivial_iff_isHyperbolic (G : MetricGroup.{u} kˣ) :
    G.IsWittEquivalent MetricGroup.trivial ↔ G.form.IsHyperbolic := by
  rw [isWittEquivalent_iff_stableEquiv]
  constructor
  · rintro ⟨K, L, hK, hL, ⟨e⟩⟩
    exact GaussSumWitt.isHyperbolic_of_isHyperbolic_prod G K hK
      (GaussSumWitt.isHyperbolic_of_isometryEquiv e
        (GaussSumWitt.isHyperbolic_prod GaussSumWitt.trivial_isHyperbolic hL))
  · intro h
    exact ⟨MetricGroup.trivial, G, GaussSumWitt.trivial_isHyperbolic, h,
      ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩⟩

/-- The orthogonal sum of a metric group `(G, q)` and its inverse `(G, q⁻¹)` is Witt equivalent
to the trivial group. -/
theorem prod_neg_isWittEquivalent_trivial (G : MetricGroup.{u} kˣ) :
    (G.prod G.neg).IsWittEquivalent MetricGroup.trivial := by
  rw [isWittEquivalent_iff_stableEquiv]
  have key : ∀ a : WittGroup.{u} kˣ, a + -a = 0 := add_neg_cancel
  exact Quotient.exact (s := MetricGroup.stableSetoid.{u} kˣ) (key (Quotient.mk _ G))

/-- Adding a hyperbolic metric group does not change the Witt class. -/
theorem prod_isWittEquivalent_of_isHyperbolic (G : MetricGroup.{u} kˣ) {K : MetricGroup.{u} kˣ}
    (hK : K.form.IsHyperbolic) : (G.prod K).IsWittEquivalent G := by
  have key : ∀ a b : WittGroup.{u} kˣ, b = 0 → a + b = a := fun a _ h => by rw [h, add_zero]
  exact (isWittEquivalent_iff_stableEquiv _ G).mpr
    (Quotient.exact (s := MetricGroup.stableSetoid.{u} kˣ)
      (key (Quotient.mk _ G) (Quotient.mk _ K)
        (Quotient.sound ((isWittEquivalent_iff_stableEquiv K _).mp
          ((isWittEquivalent_trivial_iff_isHyperbolic K).mpr hK)))))

end General

/-! ### Examples over `ℂˣ` -/

/-- The trivial metric group is its own anisotropic metric group. -/
theorem trivMetric_isAnisotropicSubquotientOf_trivMetric :
    trivMetric.IsAnisotropicSubquotientOf trivMetric :=
  ⟨⊥, ⟨isotropic_bot _, fun _ _ _ x _ =>
    (Submodule.mem_bot ℤ).mpr (Subsingleton.elim (α := PUnit) x 0)⟩, ⟨isometryBot _⟩⟩

/-- The hyperbolic plane `((ℤ/2)², (-1)^{xy})` is Witt equivalent to the trivial group. -/
theorem hypMetric_isWittEquivalent_trivMetric : hypMetric.IsWittEquivalent trivMetric :=
  ⟨trivMetric, trivMetric, trivMetric_isAnisotropicSubquotientOf_hypMetric,
    trivMetric_isAnisotropicSubquotientOf_trivMetric, ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- The trivial group is Witt equivalent to the hyperbolic plane. -/
theorem trivMetric_isWittEquivalent_hypMetric : trivMetric.IsWittEquivalent hypMetric :=
  ⟨trivMetric, trivMetric, trivMetric_isAnisotropicSubquotientOf_trivMetric,
    trivMetric_isAnisotropicSubquotientOf_hypMetric, ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

/-- The hyperbolic plane and the trivial group are not isometric, so Witt equivalence is coarser
than isometry. -/
theorem hypMetric_not_isometric_trivMetric :
    IsEmpty (hypMetric.form.IsometryEquiv trivMetric.form) :=
  ⟨fun e => absurd (show ((1, 0) : ZMod 2 × ZMod 2) = 0 from
    e.injective (Subsingleton.elim (α := PUnit) _ _)) (by decide)⟩

/-- The semion `(ℤ/2, i^{x²})` is not Witt equivalent to the trivial group. -/
theorem semMetric_not_isWittEquivalent_trivMetric : ¬ semMetric.IsWittEquivalent trivMetric :=
  fun h => by
    obtain ⟨e⟩ := (isWittEquivalent_iff_forall _ _).mp h semMetric trivMetric
      semMetric_isAnisotropicSubquotientOf_semMetric
      trivMetric_isAnisotropicSubquotientOf_trivMetric
    have h1 : (1 : ZMod 2) = 0 := e.injective (Subsingleton.elim (α := PUnit) _ _)
    exact absurd h1 (by decide)

/-- The inverse `(ℤ/2, (-i)^{x²})` of the semion is its own anisotropic metric group. -/
theorem neg_semMetric_isAnisotropicSubquotientOf :
    semMetric.neg.IsAnisotropicSubquotientOf semMetric.neg := by
  refine ⟨⊥, ⟨isotropic_bot _, fun K hK _ x hx => ?_⟩, ⟨isometryBot _⟩⟩
  have h0 : semForm x = 0 := neg_eq_zero.mp (hK x hx)
  have h1 := (apply_eq_zero_iff semG semForm (fun _ => rfl) x).mp h0
  exact (Submodule.mem_bot ℤ).mpr ((by decide : ∀ x : ZMod 2, semG x = 1 → x = 0) x h1)

/-- The semion `(ℤ/2, i^{x²})` and its inverse `(ℤ/2, (-i)^{x²})` are not Witt equivalent,
although both are anisotropic with the same underlying group: the isomorphism has to carry one
form to the other. -/
theorem semMetric_not_isWittEquivalent_neg : ¬ semMetric.IsWittEquivalent semMetric.neg :=
  fun h => by
    obtain ⟨e⟩ := (isWittEquivalent_iff_forall _ _).mp h semMetric semMetric.neg
      semMetric_isAnisotropicSubquotientOf_semMetric neg_semMetric_isAnisotropicSubquotientOf
    have he : e (1 : ZMod 2) = (1 : ZMod 2) :=
      (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) _ fun h0 =>
        absurd (show (1 : ZMod 2) = 0 from e.injective (h0.trans (map_zero e).symm)) (by decide)
    have h1 : -semForm (e (1 : ZMod 2)) = semForm 1 := e.map_app (1 : ZMod 2)
    rw [he] at h1
    have h2 : (gaussUnit (semG 1))⁻¹ = gaussUnit (semG 1) := congrArg Additive.toMul h1
    rw [← map_inv] at h2
    exact absurd (gaussUnit_injective h2) (by decide)

/-- The orthogonal sum of the semion and the hyperbolic plane, a group with eight elements, is
Witt equivalent to the semion. -/
theorem semMetric_prod_hypMetric_isWittEquivalent :
    (semMetric.prod hypMetric).IsWittEquivalent semMetric :=
  prod_isWittEquivalent_of_isHyperbolic semMetric hypForm_isHyperbolic

/-- The orthogonal sum of the semion and its inverse is Witt equivalent to the trivial group. -/
theorem semMetric_prod_neg_isWittEquivalent_trivMetric :
    (semMetric.prod semMetric.neg).IsWittEquivalent trivMetric :=
  prod_neg_isWittEquivalent_trivial semMetric

end MetricGroupWittSanity
