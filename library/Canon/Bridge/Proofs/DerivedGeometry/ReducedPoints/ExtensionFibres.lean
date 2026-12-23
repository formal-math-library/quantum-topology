import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.IndexOverObjects
import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointExtension
import Canon.Lemmas.DerivedGeometry.ReducedPoints.SubalgebraReflection
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.PullbackHomotopyInverse

/-!
# Points over reduced algebras of finite type, extended along arrows, at a reduced algebra

Let a prestack `Y` take the cocone of the subalgebras of finite type of a reduced algebra `A` to
a colimit.  The arrows out of its points over reduced algebras of finite type into `A`, sent to
`Y` by a point extension, are weakly equivalent to the points over `A`: they are the points over
the indices, these move to the subalgebras, and shrinking the arrows compares them with the end of
the cocone.

## Main results

* `ReducedPoints.isWeakEquivalence_fibreMap_pointExtension`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open DerivedGeometry

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k] (Y : Prestack k) (A : CommAlgCat.{u} k)

/-- The points over the reduced algebras of finite type. -/
abbrev finitePoints : SSet.{u + 1} :=
  Prestack.restrictedPoints Y (fgReducedMap k)

/-- The algebra of such a point. -/
abbrev finitePointsBase : finitePoints Y ⟶ nerve (fgReduced k).FullSubcategory :=
  Prestack.restrictedPoints.base Y (fgReducedMap k)

/-- The diagram of the algebras of such points. -/
abbrev finiteDiagram : finitePoints Y ⟶ animatedAlgebras k :=
  Prestack.restrictedPoints.point Y (fgReducedMap k) ≫ Y.proj

/-- The points with an arrow to `A`, among pairs of a point and an object over `A`. -/
abbrev overFibre : SSet.{u + 1} :=
  pullback (finitePointsBase Y)
    (InfinityCat.overObjects.base (fgReducedMap k) (discreteAlgebra A))

/-- The pairs of a point and an arrow out of its algebra to `A`. -/
abbrev extensionFibre : SSet.{u + 1} :=
  pullback (arrowsFrom.target (finiteDiagram Y)) (SSet.const (X := Δ[0]) (discreteAlgebra A))

theorem finiteDiagram_eq : finiteDiagram Y = finitePointsBase Y ≫ fgReducedMap k :=
  Prestack.restrictedPoints.point_proj Y _

/-- The arrow of a point with an object over `A`. -/
def overFibreArrow :
    overFibre Y A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  curry ((β_ Δ[1] _).hom ≫ InfinityCat.overObjects.homotopy (pullback.snd _ _))

theorem lift_const_zero_braiding (Z : SSet.{u + 1}) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ (β_ Δ[1] Z).hom = SSet.ι₀ := by
  ext <;> rfl

theorem lift_const_one_braiding (Z : SSet.{u + 1}) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ (β_ Δ[1] Z).hom = SSet.ι₁ := by
  ext <;> rfl

theorem overFibreArrow_source :
    overFibreArrow Y A ≫ InfinityCat.arrowSource _ = pullback.fst _ _ ≫ finiteDiagram Y := by
  rw [overFibreArrow, InfinityCat.arrowSource_eq, SSet.curry_comp_evalAt,
    reassoc_of% lift_const_zero_braiding, InfinityCat.overObjects.ι₀_homotopy,
    ← pullback.condition, Category.assoc, finiteDiagram_eq]

theorem overFibreArrow_target :
    overFibreArrow Y A ≫ InfinityCat.arrowTarget _ = SSet.const (discreteAlgebra A) := by
  rw [overFibreArrow, InfinityCat.arrowTarget_eq, SSet.curry_comp_evalAt,
    reassoc_of% lift_const_one_braiding, InfinityCat.overObjects.ι₁_homotopy]

theorem range_overFibre_le :
    SSet.Subcomplex.range (lift (pullback.fst _ _) (overFibreArrow Y A)) ≤
      arrowsFrom (finiteDiagram Y) := by
  rintro d _ ⟨x, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (overFibreArrow_source Y A) d) x).symm

/-- A point with an object over `A` gives a pair of the point and the arrow. -/
def toExtensionFibre : overFibre Y A ⟶ extensionFibre Y A :=
  pullback.lift (SSet.Subcomplex.lift _ (range_overFibre_le Y A))
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [arrowsFrom.target, SSet.Subcomplex.lift_ι_assoc, lift_snd_assoc, overFibreArrow_target,
        SSet.comp_const])

theorem toExtensionFibre_base :
    toExtensionFibre Y A ≫ pullback.fst _ _ ≫ arrowsFrom.base _ = pullback.fst _ _ := by
  rw [toExtensionFibre, pullback.lift_fst_assoc, arrowsFrom.base,
    SSet.Subcomplex.lift_ι_assoc, lift_fst]

theorem toExtensionFibre_arrow :
    toExtensionFibre Y A ≫ pullback.fst _ _ ≫ arrowsFrom.arrow _ = overFibreArrow Y A := by
  rw [toExtensionFibre, pullback.lift_fst_assoc, arrowsFrom.arrow,
    SSet.Subcomplex.lift_ι_assoc, lift_snd]

/-- A pair of a point and an arrow to `A` gives an object over `A`. -/
def ofExtensionFibre : extensionFibre Y A ⟶ overFibre Y A :=
  pullback.lift (pullback.fst _ _ ≫ arrowsFrom.base _)
    (InfinityCat.overObjects.mk (pullback.fst _ _ ≫ arrowsFrom.base _ ≫ finitePointsBase Y)
      ((β_ _ Δ[1]).hom ≫ uncurry (pullback.fst _ _ ≫ arrowsFrom.arrow _))
      (by
        have e : SSet.ι₀ ≫ (β_ (extensionFibre Y A) Δ[1]).hom =
            lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
          ext <;> rfl
        have hsrc : arrowsFrom.arrow (finiteDiagram Y) ≫ InfinityCat.arrowSource _ =
            arrowsFrom.base _ ≫ finiteDiagram Y := by
          ext d x
          exact x.2.symm
        rw [reassoc_of% e, ← SSet.curry_comp_evalAt, curry_uncurry, Category.assoc,
          ← InfinityCat.arrowSource_eq, hsrc]
        exact (congrArg (fun t => pullback.fst _ _ ≫ arrowsFrom.base _ ≫ t)
          (finiteDiagram_eq Y)).trans (by simp only [Category.assoc]))
      (by
        have e : SSet.ι₁ ≫ (β_ (extensionFibre Y A) Δ[1]).hom =
            lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
          ext <;> rfl
        rw [reassoc_of% e, ← SSet.curry_comp_evalAt, curry_uncurry, Category.assoc,
          ← InfinityCat.arrowTarget_eq, Category.assoc]
        exact pullback.condition.trans (SSet.comp_const _ _)))
    (by rw [InfinityCat.overObjects.mk_base, Category.assoc])

/-- Objects over `A` with a point are pairs of a point and an arrow to `A`. -/
theorem isIso_toExtensionFibre : IsIso (toExtensionFibre Y A) := by
  refine ⟨ofExtensionFibre Y A, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [Category.assoc, ofExtensionFibre, pullback.lift_fst, toExtensionFibre_base,
      Category.id_comp]
  · rw [Category.assoc, ofExtensionFibre, pullback.lift_snd, Category.id_comp]
    refine InfinityCat.overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, InfinityCat.overObjects.mk_base, ← Category.assoc (pullback.fst _ _),
        ← Category.assoc (toExtensionFibre Y A), toExtensionFibre_base, pullback.condition]
    · rw [InfinityCat.overObjects.homotopy_comp, InfinityCat.overObjects.homotopy_mk,
        BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
        toExtensionFibre_arrow, overFibreArrow, uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [← cancel_mono (arrowsFrom (finiteDiagram Y)).ι, Category.assoc, Category.assoc,
      Category.id_comp, toExtensionFibre, pullback.lift_fst_assoc, SSet.Subcomplex.lift_ι,
      comp_lift]
    refine Eq.trans ?_ (lift_comp_fst_snd _)
    congr 1
    · rw [ofExtensionFibre, pullback.lift_fst, Category.assoc]
    · rw [overFibreArrow, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
        ← InfinityCat.overObjects.homotopy_comp, ofExtensionFibre, pullback.lift_snd,
        InfinityCat.overObjects.homotopy_mk, SymmetricCategory.symmetry_assoc, curry_uncurry,
        Category.assoc]

/-- The points over the indices. -/
abbrev indexPoints : SSet.{u + 1} :=
  pullback (finitePointsBase Y) (indexBase A)

/-- A point over an index, with the map of its algebra to `A`. -/
def indicesToFibre : indexPoints Y A ⟶ extensionFibre Y A :=
  pullback.map _ _ _ _ (𝟙 _) (indexToOverObjects A) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (indexToOverObjects_base A).symm) ≫
    toExtensionFibre Y A

theorem indicesToFibre_base :
    indicesToFibre Y A ≫ pullback.fst _ _ ≫ arrowsFrom.base _ = pullback.fst _ _ := by
  rw [indicesToFibre, Category.assoc, toExtensionFibre_base, pullback.lift_fst, Category.comp_id]

theorem indicesToFibre_arrow :
    uncurry (indicesToFibre Y A ≫ pullback.fst _ _ ≫ arrowsFrom.arrow _) =
      (β_ Δ[1] _).hom ≫ pullback.snd _ _ ▷ Δ[1] ≫ indexCocone A := by
  rw [indicesToFibre, Category.assoc, toExtensionFibre_arrow, overFibreArrow, ← curry_natural_left,
    uncurry_curry, BraidedCategory.braiding_naturality_right_assoc,
    ← InfinityCat.overObjects.homotopy_comp, pullback.lift_snd,
    InfinityCat.overObjects.homotopy_comp, indexToOverObjects,
    InfinityCat.overObjects.homotopy_mk]

/-- The points over the indices are the pairs of a point and an arrow to `A`. -/
theorem isWeakEquivalence_indicesToFibre :
    HigherCat.IsWeakEquivalence (indicesToFibre Y A) := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ := exists_inverse_indexToOverObjects A
  have := isIso_toExtensionFibre Y A
  exact (SSet.isWeakEquivalence_pullback_map_of_inverse (finitePointsBase Y)
    (indexToOverObjects A) (indexToOverObjects_base A) g hg Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ).comp
    (HigherCat.isWeakEquivalence_of_isIso _)

/-- **The extension at a reduced algebra.**  If `Y` takes the subalgebras of finite type of a
reduced algebra `A` to a colimit, a point extension from the reduced algebras of finite type is a
weak equivalence on the fibres over `A`. -/
theorem isWeakEquivalence_fibreMap_pointExtension [IsReduced A]
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀))
    {ev : (arrowsFrom (finiteDiagram Y) : SSet.{u + 1}) ⟶ Y.points}
    (h : Prestack.IsPointExtension (Prestack.restrictedPoints.point Y (fgReducedMap k)) ev) :
    HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap ev h.1 (SSet.const (X := Δ[0]) (discreteAlgebra A))) := by
  let K := (nerve (SubIndex A) : SSet.{u + 1})
  let g := (snd (Δ[0] : SSet.{u + 1}) K ≫ subMap A)
  let h₀ := g ▷ Δ[1] ≫ indexCocone A
  have hπ : SSet.leftFibrations (pullback.snd (finitePointsBase Y) (indexBase A)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _)
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (isPullback_fibreProduct Y.proj (fgReducedMap k)) Y.property)
  let S := pullback (pullback.snd (finitePointsBase Y) (indexBase A)) (subMap A)
  let z : S ⟶ indexPoints Y A := pullback.fst _ _
  let π : S ⟶ (Δ[0] : SSet.{u + 1}) ⊗ K :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _)
  have hπg : π ≫ g = pullback.snd _ _ ≫ subMap A := lift_snd_assoc _ _ _
  let a : S ⟶ Y.points :=
    z ≫ pullback.fst _ _ ≫ Prestack.restrictedPoints.point Y (fgReducedMap k)
  have ha : a ≫ Y.proj = (π ≫ SSet.ι₀) ≫ h₀ := by
    have hend : (π ≫ SSet.ι₀) ≫ h₀ = z ≫ pullback.snd _ _ ≫ indexBase A ≫ fgReducedMap k := by
      rw [Category.assoc, SSet.ι₀_comp_assoc, ι₀_indexCocone, reassoc_of% hπg]
      exact (pullback.condition_assoc _).symm
    rw [hend]
    change (z ≫ pullback.fst _ _ ≫ Prestack.restrictedPoints.point Y _) ≫ Y.proj = _
    rw [Category.assoc, Category.assoc, Prestack.restrictedPoints.point_proj,
      pullback.condition_assoc]
  -- the points over the subalgebras are the start of the cocone
  let e : S ⟶ pullback (pullback.snd Y.proj h₀) SSet.ι₀ :=
    pullback.lift (pullback.lift a (π ≫ SSet.ι₀) ha) π (pullback.lift_snd _ _ _)
  have hstart : (pullback.fst (pullback.snd Y.proj h₀) SSet.ι₀ ≫ pullback.fst Y.proj h₀) ≫
      Y.proj = (pullback.snd _ _ ≫ g ≫ indexBase A) ≫ fgReducedMap k := by
    rw [Category.assoc, pullback.condition, pullback.condition_assoc, SSet.ι₀_comp_assoc,
      ι₀_indexCocone]
    simp only [Category.assoc]
  have sqK : IsPullback (Prestack.restrictedPoints.point Y (fgReducedMap k)) (finitePointsBase Y)
      Y.proj (fgReducedMap k) := isPullback_fibreProduct Y.proj (fgReducedMap k)
  let e' : pullback (pullback.snd Y.proj h₀) SSet.ι₀ ⟶ S :=
    pullback.lift (pullback.lift (sqK.lift _ _ hstart) (pullback.snd _ _ ≫ g)
      (by rw [sqK.lift_snd]; simp only [g, Category.assoc]))
      (pullback.snd _ _ ≫ snd _ _) (by rw [pullback.lift_snd, Category.assoc])
  have hee' : e ≫ e' = 𝟙 S := by
    refine pullback.hom_ext (pullback.hom_ext (sqK.hom_ext ?_ ?_) ?_) ?_
    · simp only [e, e', Category.assoc, pullback.lift_fst_assoc, sqK.lift_fst,
        Category.id_comp, pullback.lift_fst]
      rfl
    · simp only [e, e', Category.assoc, pullback.lift_fst_assoc, sqK.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp]
      rw [reassoc_of% hπg, ← pullback.condition_assoc, ← pullback.condition]
    · simp only [e, e', Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp]
      rw [hπg, pullback.condition]
    · simp only [e, e', Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.id_comp]
      exact lift_snd _ _
  have he'e : e' ≫ e = 𝟙 _ := by
    have hπ' : e' ≫ π = pullback.snd _ _ := by
      refine CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      simp only [π, e', Category.assoc, lift_snd, pullback.lift_snd]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [e, Category.assoc, pullback.lift_fst, Category.id_comp]
      simp only [a, z, e', pullback.lift_fst_assoc]
      exact sqK.lift_fst _ _ _
    · simp only [e, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      rw [reassoc_of% hπ', pullback.condition]
    · simp only [e, Category.assoc, pullback.lift_snd, Category.id_comp, hπ']
  have : IsIso e := ⟨e', hee', he'e⟩
  have hz : HigherCat.IsWeakEquivalence z := isWeakEquivalence_fst_subMap A hπ
  -- the shrinking of the arrows runs from the start of the cocone to its end
  let ψ : S ⟶ (arrowsFrom (finiteDiagram Y) : SSet.{u + 1}) :=
    z ≫ indicesToFibre Y A ≫ pullback.fst _ _
  have hψ : (ψ ▷ Δ[1] ≫ arrowsFrom.shrink _ ≫ ev) ≫ Y.proj = π ▷ Δ[1] ≫ h₀ := by
    rw [Category.assoc, Category.assoc, h.1, arrowsFrom.shrink_target,
      BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]
    have : ψ ≫ arrowsFrom.arrow (finiteDiagram Y) =
        z ≫ indicesToFibre Y A ≫ pullback.fst _ _ ≫ arrowsFrom.arrow _ := by
      simp only [ψ, Category.assoc]
    rw [this, uncurry_natural_left, indicesToFibre_arrow,
      BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hπg, pullback.condition]
  let G : S ⊗ Δ[1] ⟶ pullback Y.proj h₀ :=
    pullback.lift (ψ ▷ Δ[1] ≫ arrowsFrom.shrink _ ≫ ev) (π ▷ Δ[1]) hψ
  have hG₀ : SSet.ι₀ ≫ G = e ≫ pullback.fst _ _ := by
    rw [pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.ι₀_comp_assoc,
        arrowsFrom.ι₀_shrink_assoc, h.2]
      simp only [ψ, a, Category.assoc]
      rw [reassoc_of% indicesToFibre_base]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, SSet.ι₀_comp]
  have hc : SSet.ι₁ ≫ h₀ = fst _ _ ≫ SSet.const (X := Δ[0]) (discreteAlgebra A) := by
    rw [SSet.ι₁_comp_assoc, ι₁_indexCocone, SSet.comp_const, SSet.comp_const]
  let φ : S ⟶ pullback Y.proj (SSet.const (X := Δ[0]) (discreteAlgebra A)) :=
    z ≫ indicesToFibre Y A ≫ SSet.pullbackFibreMap ev h.1 _
  let m : S ⟶ pullback Y.proj (SSet.const (X := Δ[0]) (discreteAlgebra A)) ⊗ K :=
    lift φ (pullback.snd _ _)
  have hG₁ : SSet.ι₁ ≫ G = m ≫ SSet.Eventual.constEnd Y.proj hc := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, SSet.Eventual.constEnd_fst,
        lift_fst_assoc, SSet.ι₁_comp_assoc, arrowsFrom.ι₁_shrink_assoc]
      simp only [φ, ψ, Category.assoc, SSet.pullbackFibreMap_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd,
        SSet.Eventual.constEnd, pullback.lift_snd, SSet.ι₁_comp, ← Category.assoc]
      refine congrArg (· ≫ SSet.ι₁) (CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
      rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have hmc : HigherCat.IsWeakEquivalence (m ≫ SSet.Eventual.constEnd Y.proj hc) :=
    ((HigherCat.isWeakEquivalence_of_isIso e).comp hw).of_homotopyClass_eq
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (SSet.RelativeMorphism.Homotopy.mk G hG₀ hG₁
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim))))
  have hz' : SSet.leftFibrations (pullback.snd Y.proj h₀) := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback Y.proj h₀) Y.property
  have hm : HigherCat.IsWeakEquivalence m :=
    (SSet.Eventual.isWeakEquivalence_end hz'
      (SSet.Eventual.isPullback_constEnd Y.proj hc)).of_comp_right hmc
  have hK : HigherCat.IsWeakEquivalence (toUnit K) := by
    have h := CobordismProgram.isWeakEquivalence_of_sSet
      (SSet.isContractible_of_finite_nullhomotopic (exists_homotopy_const_sub A))
    rw [toUnit_unique (toUnit _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ toUnit _)]
    exact h.comp SSet.Eventual.isWeakEquivalence_toUnit_point
  have hφ : HigherCat.IsWeakEquivalence φ := by
    have := hm.comp (SSet.Eventual.isWeakEquivalence_fst_of_contractible
      (pullback Y.proj (SSet.const (X := Δ[0]) (discreteAlgebra A))) hK
      (nerveEquiv.symm (AsSmall.up.obj ⟨⊥, Subalgebra.fg_bot⟩)))
    rwa [lift_fst] at this
  exact (isWeakEquivalence_indicesToFibre Y A).of_comp_left (hz.of_comp_left hφ)

end ReducedPoints
