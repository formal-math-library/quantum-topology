import Canon.Lemmas.DerivedGeometry.SmoothPoints.EdgeMap
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibrePullback
import Canon.Lemmas.InfinityCat.LeftFibrationFactor

/-!
# Affines smooth over a prestack above those smooth over its target

Let `f : Z ⟶ Y` be a map of prestacks.  If a point of `Z` passes through an affine smooth over `Z`
and its image through an affine smooth over `Y`, then it passes through an affine smooth over `Z`
that maps to the latter over `f`, the fibre product of the two over `Y`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, 4.1.

## Main results

* `DerivedGeometry.Prestack.exists_coproduct_leg`: the fibre product over `Y` of an affine smooth
  over it and any affine.
* `DerivedGeometry.Prestack.exists_chart_over_map`: the affines over `f`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet (edgeClass)

noncomputable section

/-- An equivalence reflects coproducts. -/
theorem CategoryTheory.exists_coproduct_of_isEquivalence {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.IsEquivalence] {a b : C} {c : D} {u₁ : F.obj a ⟶ c} {u₂ : F.obj b ⟶ c}
    (hc : ∀ (z : D) (p₁ : F.obj a ⟶ z) (p₂ : F.obj b ⟶ z), ∃! t, u₁ ≫ t = p₁ ∧ u₂ ≫ t = p₂) :
    ∃ (m : C) (i₁ : a ⟶ m) (i₂ : b ⟶ m) (j : c ≅ F.obj m), u₂ ≫ j.hom = F.map i₂ ∧
      ∀ (z : C) (p₁ : a ⟶ z) (p₂ : b ⟶ z), ∃! t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂ :=
  let j := F.objObjPreimageIso c
  ⟨_, F.preimage (u₁ ≫ j.inv), F.preimage (u₂ ≫ j.inv), j.symm, (F.map_preimage _).symm,
    existsUnique_of_fullyFaithful F _ _ j (by simp) (by simp) hc⟩

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- A smooth point and any point of a prestack have a coproduct, smooth over the second one. -/
theorem IsSmoothPoint.exists_coproduct_leg {x : Y.points _⦋0⦌} (hx : IsSmoothPoint Y x)
    (y : Y.points _⦋0⦌) :
    ∃ (c : Y.points _⦋0⦌) (a : Edge x c) (b : Edge y c),
      animatedAlgebras.IsSmooth (Y.proj.app _ b.edge) ∧
      ∀ (z : Y.points _⦋0⦌) (p₁ : hoObj x ⟶ hoObj z) (p₂ : hoObj y ⟶ hoObj z),
        ∃! t : hoObj c ⟶ hoObj z, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂ := by
  have := animatedAlgebras.quasicategory k
  have := (Y.property : leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hsl (p : Y.points _⦋0⦌) : ∃ (Q : SSet.{u + 1}) (ρ : Q ⟶ Y.points) (_ : Quasicategory Q)
      (ι : Q _⦋0⦌), leftFibrations ρ ∧ IsStronglyInitial ι ∧ (IsSmoothPoint Y p →
        IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e} ρ) ∧ ρ.app _ ι = p := by
    obtain ⟨ι, hι, h⟩ := exists_slice_vertex p
    exact ⟨_, _, inferInstance, ι, altSlice.leftFibrations_forget _, hι, id, h⟩
  obtain ⟨Q₁, ρ₁, _, ι₁, hρ₁, hι₁, h, rfl⟩ := hsl x
  obtain ⟨Q₂, ρ₂, _, ι₂, hρ₂, hι₂, -, rfl⟩ := hsl y
  obtain ⟨v, a, b, -, hb, hc⟩ := IsAffineMorphismWith.exists_coproduct_leg isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property hρ₁ hρ₂ (h hx) hι₁ hι₂
  exact ⟨_, a, b, hb, hc⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- **An affine smooth over a prestack and any affine over it have a coproduct among dg points,
smooth over the second one.** -/
theorem exists_coproduct_leg (x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (d : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : Edge x.1 d) (b : Edge y d),
      animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _ b.edge) ∧
      ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj x.1 ⟶ hoObj z) (p₂ : hoObj y ⟶ hoObj z),
        ∃! t : hoObj d ⟶ hoObj z, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂ := by
  have := animatedAlgebras.quasicategory k
  have := (Y.property : leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hte : InfinityCat.IsEquivalence (dgPoints.point Y) := isEquivalence_dgPoints_fst hT Y
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := hte.1
  have := isEquivalence_hoFunctor_map hte
  obtain ⟨c, a₀, b₀, hb, hc⟩ := (isSmoothPoint_of_mem_smoothPoints x).exists_coproduct_leg
    ((dgPoints.point Y).app _ y)
  obtain ⟨m, i₁, i₂, j, hj, hm⟩ := exists_coproduct_of_isEquivalence
    (hoFunctor.map (dgPoints.point Y)).toFunctor (a := hoObj x.1) (b := hoObj y) (c := hoObj c)
    (u₁ := edgeClass a₀) (u₂ := edgeClass b₀) fun z => hc z.as.as
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1})) (y := m.as.as) i₁
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1})) (y := m.as.as) i₂
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := Y.points) (x := c)
    (y := (dgPoints.point Y).app _ m.as.as) j.hom
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff b₀ e (b.map (dgPoints.point Y))).2
    ((congrArg (edgeClass b₀ ≫ ·) he).trans hj)
  have h : IsInvertibleEdge e := (isInvertibleEdge_iff_isIso_class e).2
    ⟨j.inv, (congrArg (· ≫ j.inv) he).trans j.hom_inv_id,
      (congrArg (j.inv ≫ ·) he).trans j.inv_hom_id⟩
  refine ⟨m.as.as, a, b, ?_, fun z => hm (hoObj z)⟩
  exact animatedAlgebras.IsSmooth.comp (e₀₁ := b₀.map Y.proj) (e₁₂ := e.map Y.proj)
    (e₀₂ := (b.map (dgPoints.point Y)).map Y.proj) (s.map Y.proj) hb
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (h.map Y.proj))

/-- **A point with charts over the prestack and over its target has a chart over both.** -/
theorem exists_chart_over_map [Algebra ℚ k] (f : Z ⟶ Y) {w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (c : SmoothChartAt Y ((dgPointsMap f).app _ w)) (c' : SmoothChartAt Z w) :
    ∃ (D : SmoothChartAt Z w) (e : Edge c.chart.1 ((dgPointsMap f).app _ D.chart.1)),
      Nonempty (Edge.CompStruct e (D.edge.map (dgPointsMap f)) c.edge) := by
  have := quasicategory_dgPoints Y
  have hq (X : Prestack k) : leftFibrations (dgPoints.algebra X) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) (isPullback_dgPoints X)
      X.property
  obtain ⟨d, a, b, hb, hd⟩ := exists_coproduct_leg hT c.chart ((dgPointsMap f).app _ c'.chart.1)
  obtain ⟨t, ⟨hta, htb⟩, -⟩ := hd ((dgPointsMap f).app _ w) (edgeClass c.edge)
    (edgeClass (c'.edge.map (dgPointsMap f)))
  obtain ⟨t, rfl⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1})) t
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff b t _).2 htb
  obtain ⟨l, hl₁, hl⟩ := (hq Z).exists_lift_edge c'.chart.1 ((dgPoints.algebra Y).app _ b.edge)
    (b.map (dgPoints.algebra Y)).src_eq
  obtain ⟨r, ε, -, -, hr⟩ := (hq Y).exists_factor (hq Z) (dgPointsMap_algebra f)
    (Edge.mk l hl₁ rfl) c'.edge hl τ
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1}))
    (edgeClass a ≫ edgeClass ε)
  have hs : IsSmoothPoint Z ((dgPoints.point Z).app _ ((dgPoints Z : SSet.{u + 1}).δ 0 l)) := by
    refine IsSmoothPoint.of_isSmooth_edge hT (isSmoothPoint_of_mem_smoothPoints c'.chart)
      ((Edge.mk l hl₁ rfl : Edge c'.chart.1 _).map (dgPoints.point Z)) ?_
    exact (congrArg animatedAlgebras.IsSmooth (l.2.trans
      ((congrArg ((toAnimated k).app (op ⦋1⦌)) hl).trans b.edge.2.symm))).mpr hb
  refine ⟨⟨⟨_, mem_smoothPoints_of_isSmoothPoint hs⟩, r, edgeMap r, algebraEdge_edgeMap r⟩, e,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [he, Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 hr, hta]

end DerivedGeometry.Prestack
