import Canon.AlgebraicGeometry.Stack.BunG.Stability

noncomputable section

universe u v w

open CategoryTheory Limits MeasureTheory AlgebraicGeometry
open scoped ENNReal

attribute [local instance] Over.grpObjMkPullbackSnd

namespace StabilitySanity

/-- `µ([v]) = 1/|Aut v|`: the mass of an isomorphism class is the inverse order of the
automorphism group of a representative. Catches a mass `|Aut v|` or a counting measure.
Catalogue: rt-con-canonical-counting-measure. -/
theorem groupoidMeasure_singleton {C : Type v} [Category.{w} C] (x : Skeleton C) :
    groupoidMeasure C {x} = (ENat.card (Aut ((fromSkeleton C).obj x)) : ℝ≥0∞)⁻¹ := by
  rw [groupoidMeasure, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_eq_single x (fun y hy => by simp [hy])]
  simp

/-- The one-object groupoid `pt/G` of a finite group `G` has total mass `|G|⁻¹`.
Catches a mass `|Aut v|` (no inverse) and a measure counting isomorphism classes only.
Catalogue: rt-con-canonical-counting-measure. -/
theorem groupoidMeasure_singleObj_univ (G : Type) [Group G] [Fintype G] :
    groupoidMeasure (SingleObj G) Set.univ = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hu : (Set.univ : Set (Skeleton (SingleObj G))) = {toSkeleton (SingleObj.star G)} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨trivial, fun y _ => Quotient.inductionOn y fun _ => rfl⟩
  have hc : ENat.card (Aut ((fromSkeleton (SingleObj G)).obj (toSkeleton (SingleObj.star G)))) =
      ENat.card G := ENat.card_congr (Groupoid.isoEquivHom _ _)
  rw [hu, groupoidMeasure, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_eq_single (toSkeleton (SingleObj.star G)) (fun y hy => by simp [hy]),
    Measure.smul_apply, hc]
  simp

/-- A point with infinite automorphism group has mass `0`: `pt/G` for an infinite group `G`.
Catches `Nat.card` (which is `0` on infinite types, giving mass `∞`).
Catalogue: rt-con-canonical-counting-measure. -/
theorem groupoidMeasure_singleObj_univ_infinite (G : Type) [Group G] [Infinite G] :
    groupoidMeasure (SingleObj G) Set.univ = 0 := by
  have hu : (Set.univ : Set (Skeleton (SingleObj G))) = {toSkeleton (SingleObj.star G)} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨trivial, fun y _ => Quotient.inductionOn y fun _ => rfl⟩
  have hc : ENat.card (Aut ((fromSkeleton (SingleObj G)).obj (toSkeleton (SingleObj.star G)))) =
      ENat.card G := ENat.card_congr (Groupoid.isoEquivHom _ _)
  rw [hu, groupoidMeasure, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_eq_single (toSkeleton (SingleObj.star G)) (fun y hy => by simp [hy]),
    Measure.smul_apply, hc]
  simp

/-- When `𝒳` is a scheme (every point has trivial automorphism group) every point has mass `1`.
Catches a normalisation other than `1/|Aut v|` (e.g. a probability measure).
Catalogue: rt-con-canonical-counting-measure. -/
theorem groupoidMeasure_singleton_of_subsingleton {C : Type v} [Category.{w} C]
    (h : ∀ v : C, Subsingleton (Aut v)) (x : Skeleton C) : groupoidMeasure C {x} = 1 := by
  have hc : ENat.card (Aut ((fromSkeleton C).obj x)) = 1 :=
    ENat.card_eq_one_iff_unique.mpr ⟨⟨⟨Iso.refl _⟩, fun a => (h _).elim a _⟩⟩
  rw [groupoidMeasure, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_eq_single x (fun y hy => by simp [hy])]
  simp [hc]

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {q : X ⟶ Spec R} {𝒢 : Over X} [GrpObj 𝒢]
  (D : Bun.StabilityDatum q 𝒢)

/-- A geometric point with a reduction of degree `⟨2ρ_P, deg E_P⟩ = 0` is not stable. Catches
stability with strict inequality `> 0` (i.e. semistability) and a sign flip.
Catalogue: rt-def-stable-bundle. -/
theorem not_isStable_of_reduction_deg_zero {b : Bun q 𝒢} (hb : b.base.left.IsGeometricPoint)
    (j : D.Idx) (r : Bun.Induction q (D.incl j)) (l : Bun.Induction q (D.twoRho j))
    (hr : Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ b))
    (hl : Nonempty ((⟨l.base, l.torsor⟩ : Bun q (D.parabolic j)) ≅ ⟨r.base, r.torsor⟩))
    (h0 : D.deg ⟨l.base, l.induced⟩ = 0) : ¬ D.IsStable b :=
  fun hs => hs b (𝟙 b) hb ⟨j, r, l, hr, hl, h0.ge⟩

/-- A geometric point with a reduction of positive degree `⟨2ρ_P, deg E_P⟩ > 0` is not
semistable. Catches a sign flip in the degree condition.
Catalogue: rt-def-stable-bundle. -/
theorem not_isSemistable_of_reduction_deg_pos {b : Bun q 𝒢}
    (hb : b.base.left.IsGeometricPoint)
    (j : D.Idx) (r : Bun.Induction q (D.incl j)) (l : Bun.Induction q (D.twoRho j))
    (hr : Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ b))
    (hl : Nonempty ((⟨l.base, l.torsor⟩ : Bun q (D.parabolic j)) ≅ ⟨r.base, r.torsor⟩))
    (hpos : 0 < D.deg ⟨l.base, l.induced⟩) : ¬ D.IsSemistable b :=
  fun hs => hs b (𝟙 b) hb ⟨j, r, l, hr, hl, by omega⟩

/-- Stable implies semistable. Catches exchanging the strict and non-strict inequalities.
Catalogue: rt-def-stable-bundle. -/
theorem isSemistable_of_isStable {a : Bun q 𝒢} (h : D.IsStable a) : D.IsSemistable a :=
  fun b f hb ⟨j, r, l, hr, hl, hd⟩ => h b f hb ⟨j, r, l, hr, hl, by omega⟩

/-- For a datum with no subgroups (empty `D.Idx`) every bundle is stable. Catches a definition
that asks for the existence of a reduction.
Catalogue: rt-def-stable-bundle. -/
theorem isStable_of_isEmpty [IsEmpty D.Idx] (a : Bun q 𝒢) : D.IsStable a :=
  fun _ _ _ ⟨j, _⟩ => isEmptyElim j

/-- The stable locus is a substack: stable families pull back to stable families. Catches a
condition on reductions over the base `T` of the family instead of over its geometric points.
Catalogue: rt-def-stable-bundle. -/
theorem isStable_of_hom {a b : Bun q 𝒢} (f : b ⟶ a) (h : D.IsStable a) : D.IsStable b :=
  fun c g hc => h c (g ≫ f) hc

/-- The degree law at work: at a geometric point, a reduction whose induced line bundle has a
section (so degree `0`, by `deg_eq_zero_of_section`) destabilises. Catches a degree with no law
at the trivial line bundle (`deg := fun _ => -1` made every family stable).
Catalogue: rt-def-stable-bundle. -/
theorem not_isStable_of_reduction_section {b : Bun q 𝒢} (hb : b.base.left.IsGeometricPoint)
    (j : D.Idx) (r : Bun.Induction q (D.incl j)) (l : Bun.Induction q (D.twoRho j))
    (hr : Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ b))
    (hl : Nonempty ((⟨l.base, l.torsor⟩ : Bun q (D.parabolic j)) ≅ ⟨r.base, r.torsor⟩))
    (hlb : l.base.left.IsGeometricPoint) (s : (Over.pullback q).obj l.base ⟶ l.induced.tot)
    (hs : s ≫ l.induced.proj = 𝟙 _) : ¬ D.IsStable b :=
  not_isStable_of_reduction_deg_zero D hb j r l hr hl
    (D.deg_eq_zero_of_section ⟨l.base, l.induced⟩ hlb s hs)

/-- A line bundle with a section at a geometric point rules out every non-zero constant
degree. Catches the degenerate data `deg := fun _ => c`, `c ≠ 0`.
Catalogue: rt-def-stable-bundle. -/
theorem not_forall_deg_eq_of_section (a : Pic q) (ha : a.base.left.IsGeometricPoint)
    (s : (Over.pullback q).obj a.base ⟶ a.torsor.tot) (hs : s ≫ a.torsor.proj = 𝟙 _) {c : ℤ}
    (hc : c ≠ 0) : ¬ ∀ b, D.deg b = c :=
  fun h => hc ((h a).symm.trans (D.deg_eq_zero_of_section a ha s hs))

/-- A family all of whose geometric points have a reduction of degree `0` lies in the unstable
locus: *unstable* means *not stable*, not *not semistable* (footnote 15).
Catalogue: rt-def-unstable-locus-bun-g. -/
theorem mem_unstableLocus_of_forall_deg_zero {a : Bun q 𝒢}
    (h : ∀ (b : Bun q 𝒢) (_ : b ⟶ a), b.base.left.IsGeometricPoint →
      ∃ (j : D.Idx) (r : Bun.Induction q (D.incl j)) (l : Bun.Induction q (D.twoRho j)),
        Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ b) ∧
        Nonempty ((⟨l.base, l.torsor⟩ : Bun q (D.parabolic j)) ≅ ⟨r.base, r.torsor⟩) ∧
        D.deg ⟨l.base, l.induced⟩ = 0) : D.unstableLocus a := by
  intro b f hb
  obtain ⟨j, r, l, hr, hl, h0⟩ := h b f hb
  exact ⟨j, r, l, hr, hl, h0.ge⟩

/-- The unstable locus is a substack: unstable families pull back to unstable families. Catches
the unstable locus taken as the complement of the stable locus on families (a family with one
unstable point is not in the closed substack).
Catalogue: rt-def-unstable-locus-bun-g. -/
theorem unstableLocus_of_hom {a b : Bun q 𝒢} (f : b ⟶ a) (h : D.unstableLocus a) :
    D.unstableLocus b :=
  fun c g hc => h c (g ≫ f) hc

/-- At a geometric point, unstable bundles are not stable.
Catalogue: rt-def-unstable-locus-bun-g. -/
theorem not_isStable_of_mem_unstableLocus {a : Bun q 𝒢} (ha : a.base.left.IsGeometricPoint)
    (h : D.unstableLocus a) : ¬ D.IsStable a :=
  fun hs => hs a (𝟙 a) ha (h a (𝟙 a) ha)

/-- With no proper parabolics no geometric point is unstable.
Catalogue: rt-def-unstable-locus-bun-g. -/
theorem not_isGeometricPoint_of_mem_unstableLocus [IsEmpty D.Idx] {a : Bun q 𝒢}
    (h : D.unstableLocus a) : ¬ a.base.left.IsGeometricPoint := fun ha => by
  obtain ⟨j, _⟩ := h a (𝟙 a) ha
  exact isEmptyElim j

/-- `Spec ℚ` is not a geometric point: `ℚ` is not algebraically closed (`-1` is not a square).
Catches a definition dropping the algebraic-closure clause (any field, or any point).
Catalogue: rt-def-stable-bundle. -/
theorem not_isGeometricPoint_spec_rat : ¬ (Spec (.of ℚ)).IsGeometricPoint := by
  rintro ⟨K, _, _, ⟨e⟩⟩
  have eK : ℚ ≃+* K := (Scheme.Spec.preimageIso e).unop.commRingCatIsoToRingEquiv.symm
  have : IsAlgClosed ℚ := IsAlgClosed.of_ringEquiv K ℚ eK.symm
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  nlinarith [mul_self_nonneg z]

/-- `Spec K` of an algebraically closed field `K` is a geometric point.
Catches a definition that no scheme satisfies.
Catalogue: rt-def-stable-bundle. -/
theorem isGeometricPoint_spec_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    (Spec (.of K)).IsGeometricPoint :=
  ⟨K, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- The empty scheme is not a geometric point. Catches a definition satisfied by the empty
scheme (e.g. `Spec` of the zero ring, or a universally quantified condition on points).
Catalogue: rt-def-stable-bundle. -/
theorem not_isGeometricPoint_empty : ¬ (∅ : Scheme.{u}).IsGeometricPoint := by
  rintro ⟨K, _, _, ⟨e⟩⟩
  obtain ⟨x⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact PEmpty.elim (e.inv.base x)

end StabilitySanity
