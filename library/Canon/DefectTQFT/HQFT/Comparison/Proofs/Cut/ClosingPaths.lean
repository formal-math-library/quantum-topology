/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RimGauge

/-!
# Closing paths over the long sides of the coupons

Two choices of closing paths give holonomies that differ by a gauge, and a homotopy off the graph
moves the classes of the paths there to those of the map of the filling.  Over the long sides of
the coupons closing paths are chosen that go along the side to the pole first.

## Main results

* `FurtherProofs.HQFTComparison.holonomyDegree_gauge_classes`: the change of the closing paths.
* `FurtherProofs.HQFTComparison.pathClass_map_mul_evalAt`: the classes of paths off the graph.
* `FurtherProofs.HQFTComparison.pathClass_track_longSide`: the classes along a long side.
* `FurtherProofs.HQFTComparison.exists_paths_edge`: the paths over the long sides.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **Other closing paths are a gauge.** -/
theorem holonomyDegree_gauge_classes (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x) {W : Type}
    [TopologicalSpace W] (f : C(W, X)) (η η' : ∀ p, Path (f p) x) (m : W → G) :
    (holonomyDegree φ f η).gauge
        (fun p => (pathClass φ γ (η p))⁻¹ * pathClass φ γ (η' p) * m p) =
      (holonomyDegree φ f η').gauge m := by
  unfold PathDegree.gauge
  congr 1
  funext a b p
  show _ * holonomy φ f (η a) (η b) p * _ = _ * holonomy φ f (η' a) (η' b) p * _
  simp only [holonomy, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_symm]
  group

/-- **The classes of paths off the graph** are those of the map of the filling, between the classes
of a homotopy to it at the ends. -/
theorem pathClass_map_mul_evalAt (γ : ∀ z, Path x z) {W : Type} [TopologicalSpace W]
    (g : C(W, P.bare.W)) (f : C(W, X))
    (H : (f.restrict (supportFree P g)).Homotopy (pulledMap P g)) {u v : supportFree P g}
    (q : Path (u : W) v) {u' v' : ↥P.graph.supportᶜ} (q' : Path u' v')
    (hq : ∀ t, g (q t) = q' t) :
    pathClass φ γ (q.map f.continuous) * pathClass φ γ (H.evalAt v) =
      pathClass φ γ (H.evalAt u) * (mapDegree φ γ P.map).deg q' := by
  have hS : ∀ t, q t ∈ supportFree P g := fun t => by
    show g (q t) ∈ P.graph.supportᶜ
    rw [hq t]
    exact (q' t).2
  let qS : Path u v := ⟨⟨fun t => ⟨q t, hS t⟩, by fun_prop⟩, Subtype.ext q.source,
    Subtype.ext q.target⟩
  have h := mapDegree_mul_evalAt φ γ H qS
  rw [← pathClass_eq_mapDegree φ γ (f.restrict (supportFree P g)) (q.map f.continuous) qS
      fun _ => rfl,
    show (mapDegree φ γ (pulledMap P g)).deg qS = (mapDegree φ γ P.map).deg q' from
      (pathClass_eq_mapDegree φ γ (pulledMap P g) (qS.map (pulledMap P g).continuous) qS
        fun _ => rfl).symm.trans (pathClass_eq_mapDegree φ γ P.map _ q' fun t =>
          congrArg P.map (Subtype.ext (hq t)))] at h
  exact h

section Edge

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The long side of a coupon through a pole. -/
def longSide (d : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ box ∧ p.2 = (poleBox d).2}

theorem starConvex_longSide (d : Bool) : StarConvex ℝ (poleBox d) (longSide d) := by
  rintro p ⟨hp, hz⟩ a b ha hb hab
  refine ⟨((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)))
    (poleBox_mem d) hp ha hb hab, ?_⟩
  rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hz, ← add_smul, hab, one_smul]

theorem coupon_longSide_notMem (c : Fin Γ.coupons) {d : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ longSide d) :
    Γ.coupon c p ∈ Γ.supportᶜ :=
  Γ.coupon_notMem c hp.1 (by rw [hp.2]; cases d <;> simp [poleBox])

theorem longSide_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (d : Bool) :
    ((u, (poleBox d).2) : ℝ × ℝ × ℝ) ∈ longSide d :=
  ⟨⟨hu, (poleBox_mem d).2⟩, rfl⟩

theorem boxMix_longSide {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (d : Bool) (t : I) :
    boxMix (u, (poleBox d).2) (poleBox d) t ∈ longSide d := by
  refine ⟨boxMix_mem (longSide_mem hu d).1 (poleBox_mem d) t, ?_⟩
  rw [boxMix, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, ← add_smul, sub_add_cancel, one_smul]

/-- The curve along a long side to its pole. -/
def sideCurve (c : Fin Γ.coupons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (d : Bool)
    {v : ↥Γ.supportᶜ} (hv : (v : W.W) = Γ.coupon c (u, (poleBox d).2)) :
    Path v ⟨rimVertex Γ (.inl (c, d)), rimVertex_mem Γ _⟩ :=
  (boxCurve Γ (Γ.isBoxEmbedding_coupon c) (longSide_mem hu d).1 (poleBox_mem d) fun t =>
    coupon_longSide_notMem Γ c (boxMix_longSide hu d t)).cast (Subtype.ext hv) (Subtype.ext rfl)

theorem sideCurve_mem (c : Fin Γ.coupons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (d : Bool)
    {v : ↥Γ.supportᶜ} (hv : (v : W.W) = Γ.coupon c (u, (poleBox d).2)) (t : I) :
    (sideCurve Γ c hu d hv t : W.W) ∈ Γ.coupon c '' longSide d :=
  ⟨_, boxMix_longSide hu d t, rfl⟩

end Edge

/-- **A track on a long side** carries the class of a homotopy to the map of the filling along the
side to its pole. -/
theorem pathClass_track_longSide (γ : ∀ z, Path x z) {W : Type} [TopologicalSpace W]
    (g : C(W, P.bare.W)) (f : C(W, X))
    (H : (f.restrict (supportFree P g)).Homotopy (pulledMap P g)) (c : Fin P.graph.coupons)
    (d : Bool) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) {y z : supportFree P g}
    (hy : g y = P.graph.coupon c (u₀, (poleBox d).2))
    (hz : g z = rimVertex P.graph (.inl (c, d))) (τ : Path (y : W) z)
    (hτ : ∀ t, ∃ u ∈ Icc (0 : ℝ) 1, g (τ t) = P.graph.coupon c (u, (poleBox d).2)) :
    pathClass φ γ (τ.map f.continuous) * pathClass φ γ (H.evalAt z) =
      pathClass φ γ (H.evalAt y) *
        (mapDegree φ γ P.map).deg (sideCurve P.graph c hu₀ d (v := ⟨g y, y.2⟩) hy) := by
  choose u hu hτu using hτ
  obtain ⟨τ', hτ'⟩ := exists_placedPath (g := g) τ
    (fun t => hτu t ▸ coupon_longSide_notMem P.graph c (longSide_mem (hu t) d)) ⟨g y, y.2⟩
    ⟨rimVertex P.graph (.inl (c, d)), rimVertex_mem P.graph _⟩ rfl hz
  rw [pathClass_map_mul_evalAt γ g f H τ τ' hτ', deg_eq_of_mem_image P.graph (mapDegree φ γ P.map)
    (P.graph.isBoxEmbedding_coupon c) (starConvex_longSide d) (fun _ h => h.1)
    (fun _ h => coupon_longSide_notMem P.graph c h) τ' _ rfl rfl
    (fun t => ⟨_, longSide_mem (hu t) d, (hτu t).symm.trans (hτ' t)⟩)
    (sideCurve_mem P.graph c hu₀ d _)]

variable [PathConnectedSpace X]

/-- **Closing paths over the long sides**: at the ends of the slits those of the rim, over a long
side along it to the pole first. -/
theorem exists_paths_edge (P : Filling S φ) :
    ∃ r : ∀ y : ↥P.graph.supportᶜ, Path (P.map y) x,
      (∀ (y : ↥P.graph.supportᶜ) a b, (y : P.bare.W) = rimVertex P.graph (.inr (a, b)) →
        (r y).Homotopic (rimPath P y)) ∧
      ∀ c (d : Bool), ∀ u ∈ Ioo (0 : ℝ) 1, ∀ (y : ↥P.graph.supportᶜ),
        (y : P.bare.W) = P.graph.coupon c (u, (poleBox d).2) →
        ∀ q : Path y ⟨rimVertex P.graph (.inl (c, d)), rimVertex_mem P.graph _⟩,
          (∀ t, (q t : P.bare.W) = P.graph.coupon c (boxMix (u, (poleBox d).2) (poleBox d) t)) →
            (r y).Homotopic ((q.map P.map.continuous).trans
              (rimPath P ⟨rimVertex P.graph (.inl (c, d)), rimVertex_mem P.graph _⟩)) := by
  classical
  let r : ∀ y : ↥P.graph.supportᶜ, Path (P.map y) x := fun y =>
    if h : ∃ z : Fin P.graph.coupons × Bool × ℝ, z.2.2 ∈ Ioo (0 : ℝ) 1 ∧
        (y : P.bare.W) = P.graph.coupon z.1 (z.2.2, (poleBox z.2.1).2) then
      ((sideCurve P.graph h.choose.1 (Ioo_subset_Icc_self h.choose_spec.1) h.choose.2.1
        h.choose_spec.2).map P.map.continuous).trans (rimPath P _)
    else rimPath P y
  refine ⟨r, fun y a b hy => ?_, fun c d u hu y hy q hq => ?_⟩
  · rw [show r y = rimPath P y from dif_neg ?_]
    rintro ⟨⟨c, d, u⟩, hu, e⟩
    exact arc_ne_coupon P.graph (endBox_mem b) (longSide_mem (Ioo_subset_Icc_self hu) d).1
      (by simp [endBox]) (by simp [endBox]) (hy.symm.trans e)
  · have hex : ∃ z : Fin P.graph.coupons × Bool × ℝ, z.2.2 ∈ Ioo (0 : ℝ) 1 ∧
        (y : P.bare.W) = P.graph.coupon z.1 (z.2.2, (poleBox z.2.1).2) := ⟨(c, d, u), hu, hy⟩
    rw [show r y = _ from dif_pos hex]
    have hz : hex.choose = (c, d, u) := by
      obtain ⟨hu', e⟩ := hex.choose_spec
      have m := (longSide_mem (Ioo_subset_Icc_self hu') hex.choose.2.1).1
      have m' := (longSide_mem (Ioo_subset_Icc_self hu) d).1
      have hc : hex.choose.1 = c := by_contra fun h =>
        (P.graph.coupon_disjoint _ _ h).ne_of_mem (mem_image_of_mem _ m) (mem_image_of_mem _ m')
          (e.symm.trans hy)
      obtain ⟨U, -, hU, -, hi, -⟩ := P.graph.isBoxEmbedding_coupon c
      have := e.symm.trans hy
      rw [hc] at this
      obtain ⟨hs, hzz⟩ := Prod.mk.inj (hi (hU m) (hU m') this)
      refine Prod.ext hc (Prod.ext ?_ hs)
      have := congrArg Prod.snd hzz
      revert this
      cases hex.choose.2.1 <;> cases d <;> norm_num [poleBox]
    have key : ∀ (z : Fin P.graph.coupons × Bool × ℝ) (h₁ : z.2.2 ∈ Icc (0 : ℝ) 1)
        (h₂ : (y : P.bare.W) = P.graph.coupon z.1 (z.2.2, (poleBox z.2.1).2)), z = (c, d, u) →
          (((sideCurve P.graph z.1 h₁ z.2.1 h₂).map P.map.continuous).trans (rimPath P _)).Homotopic
            ((q.map P.map.continuous).trans
              (rimPath P ⟨rimVertex P.graph (.inl (c, d)), rimVertex_mem P.graph _⟩)) := by
      rintro _ h₁ h₂ rfl
      rw [show sideCurve P.graph c h₁ d h₂ = q from
        Path.ext (funext fun t => Subtype.ext (hq t).symm)]
    exact key _ _ _ hz

end FurtherProofs.HQFTComparison

end
