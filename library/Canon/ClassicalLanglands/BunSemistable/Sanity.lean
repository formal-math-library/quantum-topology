import Canon.ClassicalLanglands.BunSemistable
import Canon.ClassicalLanglands.BunSemistable.Witnesses.AssociatedBundles
import Canon.ClassicalLanglands.ProjectiveLine.Sanity
import Canon.Lemmas.ClassicalLanglands.Semistable.Commutative
import Canon.Lemmas.ClassicalLanglands.Semistable.FieldExtension
import Canon.Lemmas.ClassicalLanglands.Semistable.MultiplicativeLie
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Canon.Lemmas.FurtherNotions.Semistable.TangentBundle
import Canon.Lemmas.FurtherNotions.Semistable.UnstableBundle
import Canon.Lemmas.FurtherProofs.SemistableCriterion.TrivialBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.BaseChange
import Canon.RingTheory.HopfAlgebra.Radical.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for semistable bundles

A bundle of a connected reductive group is semistable exactly if the tangent bundle of `P/Q` along
every reduction to a parabolic subgroup `Q` has degree at least zero, which is Ramanathan's
condition, and exactly if its adjoint bundle has no subsheaf of positive degree. A bundle of `SL_n`
is semistable exactly if its vector bundle has no subsheaf of positive degree, the classical notion,
and exactly if it is semistable as a family over a point.

A family of bundles of a connected reductive group, over any field of characteristic zero, is
semistable exactly if the adjoint bundles of its members have no subsheaves of positive degree. Over
an algebraically closed field it is so exactly if its members are semistable under the given group.

Every bundle of the multiplicative group on a curve is semistable, and so is the trivial bundle of
`GL₂`, while a bundle of `GL₂` with a reduction to the diagonal torus in which the root line has
degree `1` is not, and neither is its family over a point. The trivial bundle of `GL₂` does have
reductions of negative degree. On the projective line there are semistable families of bundles of
`GL₂` and others over every field of characteristic zero. A family over the empty scheme is
semistable. The notion is one for reductive groups: no bundle of the additive group is semistable.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open TopologicalSpace HopfAlgebra LanglandsSpectral Module
open scoped TensorProduct MonObj

universe u

namespace ClassicalLanglands.BunSemistableSanity

/-- A family over the empty scheme is semistable. -/
theorem isSemistable_of_isEmpty {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {C : Over (Spec (CommRingCat.of k))}
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    [IsEmpty a.base.left] : a.IsSemistable := fun K _ _ _ _ s _ _ _ ↦
  have ⟨x⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  isEmptyElim (s.left x)

/-- The bundle `M` of rank `r` on the curve of `X` over the field `K` has the degree `d`. -/
def HasDegree {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left]
    (M : (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left.Modules) (r : ℕ) (d : ℤ) : Prop :=
  (Scheme.Modules.det M r).HasLineDegree (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d

section Reductive

variable {k K H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
  [Algebra k K] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
  [IsSmoothProjectiveCurve (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left]

/-- The tangent bundle of `P/Q` along a reduction of `P` to the subgroup `Q`, given by `π`, has the
degree `d`: it is the bundle of the torsor `R` of `Q` and the representation `𝔤/𝔮`. -/
def HasTangentDegree {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (π : H →ₐc[k] H') (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))) (d : ℤ) : Prop :=
  HasDegree (R.associatedBundle (lieQuotient π)) (finrank k (lieQuotient π)) d

/-- **Ramanathan's condition**: a bundle `P` of a connected reductive group is semistable exactly if
for every reduction to a parabolic subgroup `Q` the tangent bundle of `P/Q` along the reduction has
degree at least zero. -/
theorem isSemistable_iff_tangent (hH : IsReductive k H) :
    P.IsSemistable (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left ↔
      ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] (π : H →ₐc[k] H')
        (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) _), IsParabolic π →
          TorsorMapAlong π R P → ∀ d, HasTangentDegree π R d → 0 ≤ d := by
  refine (and_iff_right hH).trans ⟨fun h H' _ _ _ π R hπ w d hd ↦ ?_,
    fun h H' _ _ _ π R q hπ hq hqa d hd ↦ ?_⟩
  · exact neg_nonpos.1 (h H' π R w.hom hπ w.hom_proj w.act_hom _
      ((SchemeTorsor.hasLineDegree_lieQuotient_iff hH hπ.1 w).1 hd))
  · exact neg_nonneg.1 (h H' π R hπ ⟨q, hq, hqa⟩ _
      ((SchemeTorsor.hasLineDegree_lieQuotient_iff hH hπ.1 ⟨q, hq, hqa⟩).2 (by rwa [neg_neg])))

/-- **The adjoint bundle**: a bundle of a connected reductive group is semistable exactly if its
adjoint bundle, of degree zero, has no subsheaf of positive degree. -/
theorem isSemistable_iff_adjoint (hH : IsReductive k H) :
    P.IsSemistable (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left ↔
      ∀ (F : (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left.Modules) (i : F ⟶ P.adjointBundle)
        (r : ℕ), Mono i → Scheme.Modules.IsLocallyFreeOfRank r F → ∀ d, HasDegree F r d → d ≤ 0 :=
  (and_iff_right hH).trans (FurtherNotions.Semistable.forall_parabolic_nonpos_iff hH P)

end Reductive

section Family

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} (a : Bun X ((Spec (.of H)).asOver (Spec (.of k))))

include hH

/-- **The adjoint bundles of the members**: a family of bundles of a connected reductive group over
a field of characteristic zero is semistable exactly if the adjoint bundle has no subsheaf of
positive degree on the curves over the points of the base in algebraically closed fields. -/
theorem isSemistable_family_iff_adjoint : a.IsSemistable ↔
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
      (s : Over.mk b ⟶ a.base) [IsSmoothProjectiveCurve (snd X (Over.mk b)).left]
      (F : (X ⊗ Over.mk b).left.Modules) (i : F ⟶ (a.torsor.pullback (X ◁ s)).adjointBundle)
      (r : ℕ), Mono i → Scheme.Modules.IsLocallyFreeOfRank r F →
        ∀ d, (Scheme.Modules.det F r).HasLineDegree (snd X (Over.mk b)).left d → d ≤ 0 :=
  (a.isSemistable_iff_hasSemistableAdjoint hH).trans
    ⟨fun h K _ _ b s _ ↦ (h K b s).2, fun h K _ _ b s _ ↦ ⟨hH, h K b s⟩⟩

/-- **Over an algebraically closed field** the members are semistable as bundles of the given
group. -/
theorem isSemistable_family_iff [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] : a.IsSemistable ↔
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
      (s : Over.mk b ⟶ a.base) [IsSmoothProjectiveCurve (snd X (Over.mk b)).left],
      (a.torsor.pullback (X ◁ s)).IsSemistable (snd X (Over.mk b)).left :=
  (a.isSemistable_iff_hasSemistableAdjoint hH).trans ⟨fun h K _ _ b s _ ↦ (h K b s).isSemistable,
    fun h K _ _ b s _ ↦ (SchemeTorsor.isSemistable_iff_hasSemistableAdjoint _).1 (h K b s)⟩

end Family

section Curve

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {Y C : Over (Spec (CommRingCat.of k))}
  {K : Type} [Field K] [IsAlgClosed K] (f : Y.left ⟶ Spec (CommRingCat.of K))
  [IsSmoothProjectiveCurve f]

/-- Every bundle of the multiplicative group on a curve is semistable. -/
theorem isSemistable_gm (P : SchemeTorsor (SplitTorus.scheme k ℤ) Y) : P.IsSemistable f :=
  (P.hasSemistableAdjoint_of_isCocomm (RadicalSanity.isReductive_gm k) f le_rfl
    (multiplicativeLieBasis k)).isSemistable

omit [IsAlgClosed k] in
/-- Every family of bundles of the multiplicative group on a curve is semistable, over any field of
characteristic zero. -/
theorem isSemistable_gm_family (a : Bun C (SplitTorus.scheme k ℤ)) : a.IsSemistable :=
  have h := RadicalSanity.isReductive_gm k
  (a.isSemistable_iff_hasSemistableAdjoint h).2
    (a.hasSemistableAdjoint_of_isCocomm h le_rfl (multiplicativeLieBasis k))

/-- Every bundle of the trivial group on a curve is semistable: its adjoint bundle is zero. -/
theorem isSemistable_trivialGroup
    (P : SchemeTorsor ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))) Y) :
    P.IsSemistable f :=
  (P.hasSemistableAdjoint_of_isCocomm (LanglandsSatake.isReductive_field k) f zero_le_one
    (trivialLieBasis k)).isSemistable

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

omit [IsAlgClosed K] in
/-- The notion is one for reductive groups: no bundle of the additive group is semistable. -/
theorem not_isSemistable_ga
    (P : SchemeTorsor ((Spec (CommRingCat.of (Polynomial k))).asOver (Spec (CommRingCat.of k))) Y) :
    ¬ P.IsSemistable f := fun h ↦ RadicalSanity.not_isReductive_ga k h.1

end Curve

section GeneralLinear

open GLTwoBorelTorus FurtherNotions.SemistableBundles

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

/-- **The trivial bundle of `GL₂` is semistable**, though its adjoint bundle has rank four. -/
theorem isSemistable_trivial {Y : Over (Spec (CommRingCat.of k))} {K : Type} [Field K]
    [IsAlgClosed K] (f : Y.left ⟶ Spec (CommRingCat.of K)) [IsSmoothProjectiveCurve f] :
    (SchemeTorsor.trivial (glGroup (k := k)) Y).IsSemistable f :=
  (SchemeTorsor.hasSemistableAdjoint_of_section (LanglandsSatake.isReductive_glTwo k)
    (σ := lift (𝟙 Y) (toUnit Y ≫ η)) (lift_fst _ _) f).isSemistable

variable (C : Over (Spec (CommRingCat.of k)))

omit [IsAlgClosed k] in
/-- The trivial bundle of `GL₂` is semistable as a family over a point, over any field of
characteristic zero. -/
theorem isSemistable_trivialPoint : (Bun.trivialPoint C (glGroup (k := k))).IsSemistable :=
  have h := LanglandsSatake.isReductive_glTwo k
  (Bun.isSemistable_iff_hasSemistableAdjoint h _).2 (Bun.hasSemistableAdjoint_trivialPoint h C)

variable [IsSmoothProjectiveCurve C.hom]

variable {C} in
/-- A bundle of `GL₂` with a reduction to the diagonal torus in which the line of the root has
positive degree is not semistable. -/
theorem not_isSemistable_of_reduction {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    {F : SchemeTorsor (SplitTorus.scheme k (ℤ × ℤ)) (C ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {E : SchemeTorsor glGroup (C ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    (w : TorsorMapAlong (diagTorus k) F E)
    (hL : Scheme.Modules.IsLocallyFreeOfRank 1 (F.associatedBundle (FDComod.character k root)))
    {d : ℤ} (hd : HasDegree (F.associatedBundle (FDComod.character k root)) 1 d) (hpos : 0 < d) :
    ¬ E.IsSemistable (snd C ((Spec (.of K)).asOver (Spec (.of k)))).left := fun h ↦ by
  obtain ⟨i, hi⟩ := SchemeTorsor.exists_mono_characterLine (diagTorus k) w.hom w.hom_proj w.act_hom
    (unitTangent_ne_zero 0 1) coact_unitTangent
  exact ((isSemistable_iff_adjoint E h.1).1 h _ i 1 hi hL d hd).not_gt hpos

/-- **On every curve there is a bundle of `GL₂` that is not semistable**, and its family over a point
is not semistable either. -/
theorem exists_not_isSemistable :
    ∃ E : SchemeTorsor glGroup (C ⊗ (Spec (.of k)).asOver (Spec (.of k))),
      ¬ E.IsSemistable (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left ∧
        ¬ Bun.IsSemistable (⟨(Spec (.of k)).asOver (Spec (.of k)), E⟩ : Bun C glGroup) := by
  obtain ⟨E, H', _, _, _, π, R, w, hπ, d, hpos, hd⟩ := exists_positiveReduction C
  have hE : ¬ E.IsSemistable (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left :=
    fun h ↦ (h.2 H' π R w.hom hπ w.hom_proj w.act_hom d hd).not_gt hpos
  let m : SchemeTorsor.MapOver (C ◁ 𝟙 _) E E := .idMap E (MonoidalCategory.whiskerLeft_id _ _)
  have e := (Bun.isSemistable_iff_hasSemistableAdjoint (LanglandsSatake.isReductive_glTwo k)
    ⟨(Spec (.of k)).asOver (Spec (.of k)), E⟩).1
  exact ⟨E, hE, fun h ↦ hE ((e h k _ (𝟙 _)).isSemistable.of_iso (SchemeTorsor.isoPullback m.hom m.isPullback m.act_hom).symm)⟩

/-- **Semistable bundles do have reductions of negative degree** to parabolic subgroups: on every
curve the trivial bundle of `GL₂` has one. -/
theorem exists_isSemistable_reduction_neg :
    ∃ E : SchemeTorsor glGroup (C ⊗ (Spec (.of k)).asOver (Spec (.of k))),
      E.IsSemistable (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left ∧
      ∃ (H' : Type) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
        (π : G k →ₐc[k] H') (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) _)
        (_ : TorsorMapAlong π R E), IsParabolic π ∧
          ∃ d < 0, HasDegree R.adjointBundle (finrank k (PointDerivation k H')) d := by
  obtain ⟨H', _, _, _, π, R, w, hπ, hd⟩ := exists_negativeReduction C
  exact ⟨_, isSemistable_trivial _, H', _, _, ‹_›, π, R, w, hπ, hd⟩

end GeneralLinear

section AnyField

open GLTwoBorelTorus FurtherNotions.SemistableBundles

/-- The projective line over a field is a smooth projective curve over every larger field. -/
theorem isSmoothProjectiveCurve_line {k K : Type u} [Field k] [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    IsSmoothProjectiveCurve (snd (projectiveLine k) (Over.mk b)).left := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let _ : Algebra k K := φ.hom.toAlgebra
  have := ProjectiveLineSanity.isSmoothProjectiveCurve k
  have := (ProjectiveLineSanity.isSmoothProjectiveCurve K).connectedSpace
  let e := (SatakeTheory.Transforms.isPullback_lineBaseMap k K).isoPullback
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact
    { toSmoothOfRelativeDimension := hst.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
      toIsProper := inferInstanceAs (IsProper (Limits.pullback.snd _ _))
      connectedSpace := e.hom.homeomorph.surjective.connectedSpace e.hom.continuous }

/-- **Over every field of characteristic zero**, such as `ℚ`, there are families of bundles of `GL₂`
on the projective line that are not semistable, and families that are. -/
theorem exists_projectiveLine (k : Type) [Field k] [CharZero k] :
    (∃ a : Bun (projectiveLine k) glGroup, ¬ a.IsSemistable) ∧
      ∃ a : Bun (projectiveLine k) glGroup, a.IsSemistable := by
  refine ⟨?_, _, isSemistable_trivialPoint _⟩
  let b : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have hf := isSmoothProjectiveCurve_line b
  let f : (projectiveLine k ⊗ Over.mk b).left ⟶ Spec (.of (AlgebraicClosure k)) :=
    (snd (projectiveLine k) (Over.mk b)).left
  have : IsMonHom (algHomEquivSpec (diagTorus k : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) :=
    BorelTorus.isMonHom_algHomEquivSpec (diagTorus k)
  have := CurveBridge.isIntegral f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (projectiveLine k ⊗ Over.mk b).left :=
    QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := (projectiveLine k ⊗ Over.mk b).left))
  obtain ⟨F, E, q, hq, heq, hdeg⟩ := SchemeTorsor.exists_reduction_degree f
    (algHomEquivSpec (diagTorus k : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)))
    ⟨y, hy⟩ (AddMonoidHom.fst ℤ ℤ)
  let m : SchemeTorsor.MapOver (projectiveLine k ◁ 𝟙 _) E E :=
    .idMap E (MonoidalCategory.whiskerLeft_id _ _)
  let e := SchemeTorsor.isoPullback m.hom m.isPullback m.act_hom
  obtain ⟨i, hi⟩ := SchemeTorsor.exists_mono_characterLine (diagTorus k) (q ≫ e.hom.hom)
    (by rw [Category.assoc, e.hom.hom_proj, hq])
    (by rw [reassoc_of% heq, e.hom.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]) (unitTangent_ne_zero 0 1) coact_unitTangent
  exact ⟨⟨Over.mk b, E⟩, fun h ↦ absurd (((Bun.isSemistable_iff_hasSemistableAdjoint
    (LanglandsSatake.isReductive_glTwo k) _).1 h _ b (𝟙 _)).2 _ i 1 hi (hdeg root).1 1
      (hdeg root).2) (by norm_num)⟩

end AnyField

section SpecialLinear

open FurtherNotions

variable {n : ℕ} {C : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve C.hom]
  {K : Type} [Field K] [IsAlgClosed K] [Algebra ℂ K]
  (E : SchemeTorsor ((Spec (.of (SpecialLinearFunctions ℂ (n + 1)))).asOver (Spec (.of ℂ)))
    (C ⊗ (Spec (.of K)).asOver (Spec (.of ℂ))))

/-- **A family of `SL_n`-bundles over a point is semistable exactly if its member is.** -/
theorem isSemistable_point_iff :
    Bun.IsSemistable (⟨(Spec (.of K)).asOver (Spec (.of ℂ)), E⟩ : Bun C _) ↔
      E.IsSemistable (snd C ((Spec (.of K)).asOver (Spec (.of ℂ)))).left := by
  have := SemistableBundles.isDomain_functions n
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact (Bun.isSemistable_iff_hasSemistableAdjoint (SemistableBundles.isReductive n) _).trans
    ((SemistableBundles.isSemistable_point_iff (SemistableBundles.isReductive n)
      (SemistableBundles.isIrreducible_blocks n) E).trans
        E.isSemistable_iff_hasSemistableAdjoint.symm)

/-- **The classical notion for vector bundles with trivial determinant**: an `SL_n`-bundle is
semistable exactly if the bundle of its standard representation has no subsheaf of positive
degree. -/
theorem isSemistable_iff_standard :
    E.IsSemistable (snd C ((Spec (.of K)).asOver (Spec (.of ℂ)))).left ↔
      ∀ (F : (C ⊗ (Spec (.of K)).asOver (Spec (.of ℂ))).left.Modules)
        (i : F ⟶ E.associatedBundle (SemistableBundles.standard (n + 1))) (r : ℕ), Mono i →
          Scheme.Modules.IsLocallyFreeOfRank r F → ∀ d, (Scheme.Modules.det F r).HasLineDegree
            (snd C ((Spec (.of K)).asOver (Spec (.of ℂ)))).left d → d ≤ 0 :=
  have := SemistableBundles.isDomain_functions n
  E.isSemistable_iff_hasSemistableAdjoint.trans (SemistableBundles.isSemistable_iff_standard E)

end SpecialLinear

end ClassicalLanglands.BunSemistableSanity

end
