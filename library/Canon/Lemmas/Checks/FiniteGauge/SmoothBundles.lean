/-
Over a smooth manifold the smooth and the topological principal bundles with finite structure group
form equivalent categories.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.FiniteGauge.SmoothPrincipalBundle
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Manifold.LocalHomeomorph
import Mathlib.CategoryTheory.Equivalence

/-!
# Smooth and topological principal bundles

Over a manifold `M` a principal bundle with finite structure group `Γ` is, for Freed and Quinn, a
manifold with a free right action of `Γ` whose quotient is `M`, and a morphism is a smooth map that
commutes with the action and induces the identity of `M`.  `FiniteGauge.PrincipalBundleB` has a
topological space in place of the manifold and continuous maps in place of the smooth ones.

The groupoid is the same: forgetting the smooth structures is an equivalence of categories.  The
total space of a topological bundle has the charts lifted from the base, for which the group acts by
smooth maps, and a continuous map over the base is smooth.

## Main definitions

* `Checks.GaugeTheory.SmoothBundle Γ I M`: the category of smooth principal bundles.
* `Checks.GaugeTheory.SmoothBundle.toTopological Γ I M`: the functor that forgets the smooth
  structures.

## Main results

* `Checks.GaugeTheory.SmoothBundle.exists_isSmoothPrincipalBundle`: the total space of a bundle over
  a manifold is a manifold.
* `Checks.GaugeTheory.SmoothBundle.isEquivalence_toTopological`: the functor is an equivalence.
-/

universe u v

open CategoryTheory FiniteGauge
open scoped Manifold ContDiff

noncomputable section

namespace Checks.GaugeTheory

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A smooth principal bundle with finite structure group `Γ` over the manifold `M`: a manifold with
a free right action of `Γ` by smooth maps and `M` as its quotient. -/
structure SmoothBundle (Γ : Type v) [Group Γ] [Finite Γ] (I : ModelWithCorners ℝ E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The total space. -/
  TotalSpace : Type (max u v)
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The charts of the total space. -/
  [chartedSpace : ChartedSpace H TotalSpace]
  /-- The total space is a smooth manifold. -/
  [isManifold : IsManifold I ∞ TotalSpace]
  /-- The right action of the group. -/
  [mulAction : MulAction Γᵐᵒᵖ TotalSpace]
  /-- The projection onto the base. -/
  proj : TotalSpace → M
  /-- The action is free and smooth, and the base is the quotient. -/
  isSmoothPrincipalBundle : IsSmoothPrincipalBundle Γ I I proj

namespace SmoothBundle

variable {Γ : Type v} [Group Γ] [Finite Γ] {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The total space of a smooth bundle is a topological space. -/
instance instTopologicalSpaceTotalSpace (P : SmoothBundle Γ I M) : TopologicalSpace P.TotalSpace :=
  P.topologicalSpace

/-- The total space of a smooth bundle has charts. -/
instance instChartedSpaceTotalSpace (P : SmoothBundle Γ I M) : ChartedSpace H P.TotalSpace :=
  P.chartedSpace

/-- The total space of a smooth bundle is a manifold. -/
instance instIsManifoldTotalSpace (P : SmoothBundle Γ I M) : IsManifold I ∞ P.TotalSpace :=
  P.isManifold

/-- The group acts on the total space of a smooth bundle. -/
instance instMulActionTotalSpace (P : SmoothBundle Γ I M) : MulAction Γᵐᵒᵖ P.TotalSpace :=
  P.mulAction

/-- A morphism of smooth principal bundles: a smooth map of the total spaces that commutes with the
action of the group and induces the identity of the base. -/
structure Hom (P Q : SmoothBundle Γ I M) where
  /-- The map of the total spaces. -/
  toFun : P.TotalSpace → Q.TotalSpace
  /-- The map is smooth. -/
  contMDiff : ContMDiff I I ∞ toFun
  /-- The map commutes with the action. -/
  map_smul : ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), toFun (g • p) = g • toFun p
  /-- The map induces the identity of the base. -/
  proj_toFun : ∀ p, Q.proj (toFun p) = P.proj p

/-- Smooth principal bundles and their morphisms form a category. -/
instance category : Category (SmoothBundle Γ I M) where
  Hom := Hom
  id P := ⟨id, contMDiff_id, fun _ _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.contMDiff.comp f.contMDiff,
    fun a p => (congrArg g.toFun (f.map_smul a p)).trans (g.map_smul a _),
    fun p => (g.proj_toFun _).trans (f.proj_toFun p)⟩

/-- The projection of a smooth principal bundle is the quotient by a free, properly discontinuous
action. -/
theorem isQuotientCoveringMap (P : SmoothBundle Γ I M) : IsQuotientCoveringMap P.proj Γᵐᵒᵖ where
  toIsQuotientMap :=
    have h := P.isSmoothPrincipalBundle
    h.isLocalDiffeomorph.isOpenMap.isQuotientMap h.isLocalDiffeomorph.contMDiff.continuous
      h.surjective
  continuous_const_smul g := (P.isSmoothPrincipalBundle.contMDiff_smul g).continuous
  apply_eq_iff_mem_orbit := P.isSmoothPrincipalBundle.apply_eq_iff_mem_orbit _ _
  disjoint e := by
    have h := P.isSmoothPrincipalBundle
    obtain ⟨Φ, hΦ, hΦeq⟩ := h.isLocalDiffeomorph e
    refine ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun g ⟨_, ⟨x, hx, rfl⟩, hy⟩ => ?_⟩
    refine h.eq_one_of_smul_eq g x (Φ.injOn hy hx ?_)
    rw [← hΦeq hy, ← hΦeq hx]
    exact (h.apply_eq_iff_mem_orbit _ _).mpr ⟨g, rfl⟩

variable (Γ I M) in
/-- The functor from the smooth to the topological principal bundles that forgets the smooth
structures. -/
def toTopological : SmoothBundle Γ I M ⥤ FiniteGauge.PrincipalBundleB Γ M where
  obj P := ⟨P.TotalSpace, P.proj, P.isQuotientCoveringMap⟩
  map f := ⟨f.toFun, f.contMDiff.continuous, f.map_smul, f.proj_toFun⟩

/-- A morphism of smooth bundles is determined by its map of the total spaces. -/
instance faithful_toTopological : (toTopological Γ I M).Faithful where
  map_injective {P Q} f g h := by
    have h' : Hom.toFun f = Hom.toFun g := congrArg FiniteGauge.PrincipalBundleB.Hom.toFun h
    cases f
    cases g
    subst h'
    rfl

/-- A continuous map of the total spaces of smooth bundles over the identity of the base is
smooth. -/
theorem contMDiff_of_continuous {P Q : SmoothBundle Γ I M} {F : P.TotalSpace → Q.TotalSpace}
    (hF : Continuous F) (h : ∀ p, Q.proj (F p) = P.proj p) : ContMDiff I I ∞ F := by
  have e : Q.proj ∘ F = P.proj := funext h
  exact (Q.isSmoothPrincipalBundle.isLocalDiffeomorph.contMDiff_comp_iff_left hF).1
    (e ▸ P.isSmoothPrincipalBundle.isLocalDiffeomorph.contMDiff)

/-- Every morphism of the topological bundles is smooth. -/
instance full_toTopological : (toTopological Γ I M).Full where
  map_surjective f := ⟨⟨f.toFun, contMDiff_of_continuous f.continuous_toFun f.proj_toFun,
    f.map_smul', f.proj_toFun⟩, rfl⟩

/-- **The total space of a bundle over a manifold is a manifold**, on which the group acts by smooth
maps and whose projection is a local diffeomorphism. -/
theorem exists_isSmoothPrincipalBundle (P : FiniteGauge.PrincipalBundleB Γ M) :
    ∃ (_ : ChartedSpace H P.TotalSpace) (_ : IsManifold I ∞ P.TotalSpace),
      IsSmoothPrincipalBundle Γ I I P.proj := by
  have hp : IsLocalHomeomorph P.proj := P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
  let c : ChartedSpace H P.TotalSpace := hp.pullbackChartedSpace
  have hm : IsManifold I ∞ P.TotalSpace := hp.isManifold_pullbackChartedSpace I ∞
  have hd : IsLocalDiffeomorph I I ∞ P.proj := hp.isLocalDiffeomorph_pullbackChartedSpace I ∞
  refine ⟨c, hm, fun g => ?_, fun g p h => P.isQuotientCoveringMap.eq_one_of_smul_eq h,
    P.isQuotientCoveringMap.surjective, hd,
    fun p q => P.isQuotientCoveringMap.apply_eq_iff_mem_orbit⟩
  have hg : P.proj ∘ (fun p => g • p) = P.proj := funext fun p => P.isQuotientCoveringMap.map_smul g
  refine (hd.contMDiff_comp_iff_left (P.isQuotientCoveringMap.continuous_const_smul g)).1 ?_
  rw [hg]
  exact hd.contMDiff

/-- Every topological principal bundle over a manifold comes from a smooth one. -/
instance essSurj_toTopological : (toTopological Γ I M).EssSurj where
  mem_essImage P := by
    obtain ⟨_, _, h⟩ := exists_isSmoothPrincipalBundle (I := I) P
    exact ⟨⟨P.TotalSpace, P.proj, h⟩, ⟨Iso.refl P⟩⟩

/-- **Smooth and topological principal bundles form the same groupoid**: over a manifold, forgetting
the smooth structures is an equivalence of categories. -/
instance isEquivalence_toTopological : (toTopological Γ I M).IsEquivalence where

end SmoothBundle

end Checks.GaugeTheory
