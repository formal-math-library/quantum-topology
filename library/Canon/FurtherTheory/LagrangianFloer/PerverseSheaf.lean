/-
The perverse sheaf of a pair of complex Lagrangians with spin structures.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.RootCover
import Canon.FurtherTheory.LagrangianFloer.VanishingPullback
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The perverse sheaf of an intersection of complex Lagrangians

Let `L₀` and `L₁` be complex Lagrangians with spin structures in a complex symplectic manifold.
Bussi's perverse sheaf on their intersection is glued from the vanishing cycles of the functions of
`L₀`-charts, twisted by the double covers which compare the spin structures.  A complex of sheaves
is this perverse sheaf if it has isomorphisms to these vanishing cycles which are natural in the
chart.

Two `L₀`-charts near a point are members of one holomorphic family of `L₀`-charts.  The vanishing
cycles of the function of a family, of the parameter and the point together, restrict to those of
each member, and so they identify the vanishing cycles of the members with each other.  Therefore
naturality is asked for families, with respect to restrictions and changes of parameters.

## Main definitions

* `FurtherTheory.LagrangianFloer.LZeroChartFamily.vanishingCycles F k`: the twisted vanishing cycles
  of a family of `L₀`-charts.
* `FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k hj K`: the complex `K` is the perverse
  sheaf of the pair.
-/

open CategoryTheory Limits TopologicalSpace Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section InverseImage

variable (k : Type) [Ring k] {X S S' : TopCat.{0}}

/-- The isomorphisms, in the derived category, from the inverse image of a complex `K` of sheaves on
`X` along a map `x : S ⟶ X` to a complex `V` of sheaves on `S`. -/
def InverseImageIso (x : S ⟶ X) (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ)
    (V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ) : Type _ :=
  DerivedCategory.Q.obj (inverseImage k x K) ≅ DerivedCategory.Q.obj V

variable {k} {x : S ⟶ X} {x' : S' ⟶ X} {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
  {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
  {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ}

/-- The isomorphism `θ'` on `S'` is the inverse image of the isomorphism `θ` on `S`, along a map `c`
of spaces over `X` and a map `p` from the inverse image of `V` to `V'`. -/
def InverseImageIso.IsCompatible (θ : InverseImageIso k x K V) (θ' : InverseImageIso k x' K V')
    (c : S' ⟶ S) (hc : c ≫ x = x') (p : inverseImage k c V ⟶ V') : Prop :=
  DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (sheafPullbackComp k c x ≪≫
      eqToIso (by rw [hc])) (ComplexShape.up ℤ)).hom.app K) ≫ Iso.hom θ' =
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapDerivedCategoryFactors.inv.app _ ≫
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapDerivedCategory.map (Iso.hom θ) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map p

/-- A map from the inverse image of a complex, after a shift. -/
def inverseImageShift {c : S' ⟶ S} (p : inverseImage k c V ⟶ V') (a : ℤ) :
    inverseImage k c (V⟦a⟧) ⟶ V'⟦a⟧ :=
  (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapHomologicalComplex
    (ComplexShape.up ℤ)).commShiftIso a).hom.app V ≫ p⟦a⟧'

end InverseImage

variable {n : ℕ} {L : LagrangianPair n}

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- The functions of the charts, as a holomorphic function on the base of the family. -/
def potentialMap : C^ω⟮𝓘(ℂ, Coord d × Coord n), F.base; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun z => F.potential z.1, fun z => (F.analyticOn_potential z.1 z.2).contDiffAt.contMDiffAt.comp z
    contMDiff_subtype_val.contMDiffAt⟩

/-- The pairs of a parameter and a critical point of the function of its chart. -/
def critical : Set F.base :=
  {z | differential (F.chart z.1.1).potential z.1.2 = 0}

theorem potentialMap_eq_zero : ∀ z ∈ F.critical, F.potentialMap z = 0 := fun z hz =>
  (F.chart z.1.1).potential_eq_zero _ z.2 hz

/-- The vanishing cycles of the functions of a family of charts, twisted by the double cover of the
family: for a single chart, the perverse sheaf of vanishing cycles `φ_f[-1](k[n])` on the critical
points of `f : U → ℂ`, where `n = dim U`, twisted by `Q`. -/
def vanishingCycles (k : Type) [CommRing k] :
    CochainComplex ((TopCat.of F.critical).Sheaf (ModuleCat.{0} k)) ℤ :=
  (LagrangianFloer.vanishingCycles k F.potentialMap F.isDoubleCovering
    F.potentialMap_eq_zero)⟦(n : ℤ) - 1⟧

end LZeroChartFamily

/-- The chart `c'` is the restriction of the chart `c` to a smaller open set: its isomorphism `h`
and its function `f` are restrictions of those of `c`. -/
def LZeroChart.IsRestriction (c' c : LZeroChart L) : Prop :=
  c'.toChart.source ⊆ c.toChart.source ∧ EqOn c'.toChart c.toChart c'.toChart.source ∧
    EqOn c'.potential c.potential c'.base

/-- The maps from a family of charts `F'` to a family `F`: the changes of parameters, holomorphic
where the chart of `F'` is not empty, for which every chart of `F'` is a restriction of the chart of
`F` with the new parameter. -/
def LZeroChartFamily.Hom {d' d : ℕ} (F' : LZeroChartFamily L d')
    (F : LZeroChartFamily L d) : Type :=
  {param : Coord d' → Coord d //
    (∀ t, (F'.chart t).toChart.source.Nonempty → AnalyticAt ℂ param t) ∧
      ∀ t, (F'.chart t).IsRestriction (F.chart (param t))}

/-- The map `j` identifies the space `X` with the intersection of the two Lagrangians. -/
def IsIntersection (L : LagrangianPair n) {X : Type} [TopologicalSpace X] (j : X → L.ambient) :
    Prop :=
  IsEmbedding j ∧ range j = L.fst.carrier ∩ L.snd.carrier

namespace IsIntersection

variable {X : Type} [TopologicalSpace X] {j : X → L.ambient} (hj : IsIntersection L j)
include hj

theorem isEmbedding : IsEmbedding j :=
  hj.1

theorem range_eq : range j = L.fst.carrier ∩ L.snd.carrier :=
  hj.2

end IsIntersection

theorem LZeroChart.isOpen_base (c : LZeroChart L) : IsOpen c.base :=
  c.toChart.open_target.preimage (f := fun q : Coord n => (q, (0 : Coord n))) (by fun_prop)

namespace LZeroChart.IsRestriction

variable {c' c : LZeroChart L} (h : c'.IsRestriction c)
include h

theorem source_subset : c'.toChart.source ⊆ c.toChart.source :=
  h.1

theorem eqOn : EqOn c'.toChart c.toChart c'.toChart.source :=
  h.2.1

theorem potential_eqOn : EqOn c'.potential c.potential c'.base :=
  h.2.2

theorem mem_target {a : Coord n × Coord n} (ha : a ∈ c'.toChart.target) : a ∈ c.toChart.target := by
  rw [← c'.toChart.right_inv ha, h.eqOn (c'.toChart.map_target ha)]
  exact c.toChart.map_source (h.source_subset (c'.toChart.map_target ha))

theorem symm_eq {a : Coord n × Coord n} (ha : a ∈ c'.toChart.target) :
    c'.toChart.symm a = c.toChart.symm a := by
  have := c.toChart.left_inv (h.source_subset (c'.toChart.map_target ha))
  rw [← h.eqOn (c'.toChart.map_target ha), c'.toChart.right_inv ha] at this
  exact this.symm

theorem differential_eq {q : Coord n} (hq : q ∈ c'.base) :
    differential c'.potential q = differential c.potential q := by
  have e : c'.potential =ᶠ[𝓝 q] c.potential :=
    Filter.eventually_of_mem (c'.isOpen_base.mem_nhds hq) h.potential_eqOn
  funext i
  rw [differential, differential, e.fderiv_eq]

theorem projectionDeriv_eq {Λ : SpinLagrangian L.isSymplectic} {x : Λ.carrier}
    (hx : x.1 ∈ c'.toChart.source)
    (v : TangentSpace 𝓘(ℂ, Coord n) x) : c'.projectionDeriv x v = c.projectionDeriv x v := by
  have e : (fun y : Λ.carrier => (c'.toChart y).1) =ᶠ[𝓝 x] fun y => (c.toChart y).1 :=
    Filter.eventually_of_mem ((c'.toChart.open_source.preimage continuous_subtype_val).mem_nhds hx)
      fun y hy => congrArg Prod.fst (h.eqOn hy)
  exact congrArg (fun f : Coord n →L[ℂ] Coord n => f v) e.mfderiv_eq

theorem isRoot {ϑ : Bundle.TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)}
    (h₀ : ϑ.proj.1.1 ∈ c'.toChart.source) (h₁ : ϑ.proj.2.1 ∈ c'.toChart.source)
    (hϑ : c'.IsRoot ϑ) : c.IsRoot ϑ := fun s v w hvw => hϑ s v w fun i => by
  rw [h.projectionDeriv_eq h₀, h.projectionDeriv_eq h₁, hvw]

end LZeroChart.IsRestriction

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

theorem symm_mem_inter (z : F.critical) :
    (F.chart z.1.1.1).toChart.symm (z.1.1.2, 0) ∈ L.fst.carrier ∩ L.snd.carrier := by
  refine ⟨(F.zeroPoint z.1).2, ?_⟩
  rw [(F.chart z.1.1.1).mem_snd_iff _ ((F.chart z.1.1.1).toChart.map_target z.1.2),
    (F.chart z.1.1.1).toChart.right_inv z.1.2]
  exact (show differential _ _ = 0 from z.2).symm

variable {X : TopCat.{0}} {j : X → L.ambient} (hj : IsIntersection L j)

/-- The point of the intersection under a critical point. -/
def toIntersection : TopCat.of F.critical ⟶ X :=
  TopCat.ofHom ⟨fun z => hj.isEmbedding.toHomeomorph.symm
    ⟨(F.chart z.1.1.1).toChart.symm (z.1.1.2, 0), hj.range_eq ▸ F.symm_mem_inter z⟩,
    hj.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp (F.zeroPoint.continuous.comp
        continuous_subtype_val)).subtype_mk _)⟩

theorem apply_toIntersection (z : F.critical) :
    j (F.toIntersection hj z) = (F.chart z.1.1.1).toChart.symm (z.1.1.2, 0) :=
  congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨(F.chart z.1.1.1).toChart.symm (z.1.1.2, 0), hj.range_eq ▸ F.symm_mem_inter z⟩)

namespace Hom

variable {F} {d' : ℕ} {F' : LZeroChartFamily L d'} (g : F'.Hom F)

/-- The change of parameters. -/
def param : Coord d' → Coord d :=
  g.1

theorem analyticAt_param (t : Coord d') (ht : (F'.chart t).toChart.source.Nonempty) :
    AnalyticAt ℂ g.param t :=
  g.2.1 t ht

theorem isRestriction (t : Coord d') : (F'.chart t).IsRestriction (F.chart (g.param t)) :=
  g.2.2 t

/-- The map of bases. -/
def baseMap : C(F'.base, F.base) where
  toFun z := ⟨(g.param z.1.1, z.1.2), (g.isRestriction _).mem_target z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (g := g.param) (f := fun z : F'.base => z.1.1)
      (g.analyticAt_param z.1.1 ⟨_, (F'.chart z.1.1).toChart.map_target z.2⟩).continuousAt
      (by fun_prop)

theorem mapsTo_critical : MapsTo g.baseMap F'.critical F.critical := fun z hz =>
  ((g.isRestriction _).differential_eq z.2).symm.trans hz

/-- The map of critical sets. -/
def criticalMap : TopCat.of F'.critical ⟶ TopCat.of F.critical :=
  restrictMap g.baseMap g.mapsTo_critical

theorem criticalMap_toIntersection :
    g.criticalMap ≫ F.toIntersection hj = F'.toIntersection hj := by
  ext z : 1
  refine hj.isEmbedding.injective ?_
  rw [F'.apply_toIntersection hj z]
  refine (F.apply_toIntersection hj (g.criticalMap z)).trans ?_
  exact ((g.isRestriction _).symm_eq z.1.2).symm

theorem zeroPoint_baseMap (z : F'.base) : F.zeroPoint (g.baseMap z) = F'.zeroPoint z :=
  Subtype.ext ((g.isRestriction _).symm_eq z.2).symm

theorem graphPoint_baseMap (z : F'.base) : F.graphPoint (g.baseMap z) = F'.graphPoint z := by
  refine Subtype.ext ?_
  show (F.chart (g.param z.1.1)).toChart.symm
    (z.1.2, differential (F.chart (g.param z.1.1)).potential z.1.2) = _
  rw [← (g.isRestriction _).differential_eq z.2]
  exact ((g.isRestriction _).symm_eq ((F'.chart z.1.1).graph_mem _ z.2)).symm

/-- The map of double covers. -/
def rootMap : C(F'.rootCover, F.rootCover) where
  toFun p := ⟨(g.baseMap p.1.1, p.1.2), by
    rw [g.zeroPoint_baseMap, g.graphPoint_baseMap]; exact p.2.1,
    (g.isRestriction _).isRoot (by
      rw [p.2.1]
      exact (F'.chart p.1.1.1.1).toChart.map_target p.1.1.2) (by
      rw [p.2.1]
      exact (F'.chart p.1.1.1.1).toChart.map_target ((F'.chart _).graph_mem _ p.1.1.2)) p.2.2⟩
  continuous_toFun := ((g.baseMap.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- Pullback of the vanishing cycles along a map of families. -/
def vanishingCyclesPullback (k : Type) [CommRing k] :
    inverseImage k g.criticalMap (F.vanishingCycles k) ⟶ F'.vanishingCycles k :=
  inverseImageShift (LagrangianFloer.vanishingCyclesPullback k g.baseMap g.rootMap
    (fun z => (g.isRestriction _).potential_eqOn z.2) g.mapsTo_critical (fun _ => rfl)
    fun _ _ h h' => Subtype.ext (Prod.ext h (congrArg (fun p : F.rootCover => p.1.2) h')))
    ((n : ℤ) - 1)

end Hom

end LZeroChartFamily

/-- The complex `K` of sheaves on the intersection `X` of `L₀` and `L₁` is Bussi's perverse sheaf of
the pair: for every `L₀`-chart, its restriction is isomorphic to the perverse sheaf of vanishing
cycles of the function of the chart, pulled back to `X` and twisted by the double cover of the
chart, and these isomorphisms are natural.

See more: abouzaid-manolescu-sheaf-theoretic-model p.26
See more: abouzaid-manolescu-sheaf-theoretic-model p.25
Convention: the sheaf is characterised, not constructed; natural means for restrictions and parameter changes of holomorphic families of `L₀`-charts, which fixes the gluing, as two charts near a point lie in one family; the twist is in the coefficients; charts cover `X`; any commutative ring replaces `ℤ`. -/
def IsPerverseSheafOfPair (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → L.ambient}
    (hj : IsIntersection L j) (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))) : Prop :=
  (∀ x : X, ∃ c : LZeroChart L, j x ∈ c.toChart.source) ∧
    ∃ θ : ∀ {d : ℕ} (F : LZeroChartFamily L d),
        InverseImageIso k (F.toIntersection hj) K.obj (F.vanishingCycles k),
      ∀ {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : F'.Hom F),
        (θ F).IsCompatible (θ F') g.criticalMap (g.criticalMap_toIntersection hj)
          (g.vanishingCyclesPullback k)

end FurtherTheory.LagrangianFloer

end
