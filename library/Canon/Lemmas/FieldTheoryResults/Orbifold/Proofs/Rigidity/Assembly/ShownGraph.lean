/-
A dual graph that shows pieces in regular coordinates has the map of its system.
-/
import Canon.Lemmas.DefectTQFT.RT.Reframe
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.UprightPieces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown

/-!
# Dual graphs that show pieces

When a graph with the legs of a dual graph shows pieces in regular coordinates, upright squares
with legs that start straight in their prisms, these are the piece of the model moved: a graph with
the same figure has the map of the system with its colours.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.IsPiecedBy`: graphs that show pieces.
* `FieldTheoryResults.Orbifold.Rigidity.legParam_mate`: the two sides of a ribbon.
* `FieldTheoryResults.Orbifold.Rigidity.isGraphMap_of_shownGraph`: the map is that of the system.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.MappingCylinder

noncomputable section

universe w₁ w' v u

namespace FieldTheoryResults.Orbifold.Rigidity

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {F F' : BordismB.ClosedOrientedManifold 2} {X : BordismB F F'} {τ : OrderedTriangulation F}
  {τ' : OrderedTriangulation F'} {t : BordismTriangulation X τ τ'}
  {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- A distance from the coupon of a face is a parameter of its ribbon. -/
theorem legParam_mem (a : Fin (orbifoldSystem t).card × Fin 4) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : legParam G ribbonAt a l ∈ Icc (0 : ℝ) 1 := by
  unfold legParam
  obtain ⟨h0, h1⟩ := hl
  cases (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) <;>
    simp [level, outward] <;> constructor <;> linarith

/-- Every parameter of the ribbon of a face is a distance from its coupon. -/
theorem exists_legParam_eq (a : Fin (orbifoldSystem t).card × Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ l ∈ Icc (0 : ℝ) 1, legParam G ribbonAt a l = s := by
  unfold legParam
  obtain ⟨h0, h1⟩ := hs
  cases (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)
  · exact ⟨s, ⟨h0, h1⟩, by simp [level, outward]⟩
  · exact ⟨1 - s, ⟨by linarith, by linarith⟩, by simp [level, outward]⟩

/-- The end of a leg at the coupon of its tetrahedron. -/
theorem leg_mem (hG : HasDualLegs G ribbonAt couponAt)
    (a : Fin (orbifoldSystem t).card × Fin 4) :
    (legRibbon G ribbonAt a,
      G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) ∈
        G.diagram.graph.legs (couponAt.symm (orbifoldTet t a.1))
          ((orbifoldSystem t).outgoing a) :=
  mem_legs_of_face hG (couponAt.apply_symm_apply _)

/-- **The two sides of a ribbon between two tetrahedra** are counted from its two ends. -/
theorem legParam_mate (hG : HasDualLegs G ribbonAt couponAt)
    {a b : Fin (orbifoldSystem t).card × Fin 4} (h : (orbifoldSystem t).mate a = some b) (l : ℝ) :
    legRibbon G ribbonAt b = legRibbon G ribbonAt a ∧
      legParam G ribbonAt b l = legParam G ribbonAt a (1 - l) := by
  have hr : legRibbon G ribbonAt b = legRibbon G ribbonAt a :=
    congrArg ribbonAt.symm ((triangle_eq_iff a b).2 (Or.inr h)).symm
  refine ⟨hr, ?_⟩
  have hb := leg_mem hG b
  have ha := leg_mem hG a
  rw [hr] at hb
  have hne : (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing b) =
      !(G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) := by
    refine Bool.eq_not.2 fun e => ?_
    refine G.diagram.graph.legs_disjoint (couponAt.symm (orbifoldTet t b.1))
      ((orbifoldSystem t).outgoing b) (couponAt.symm (orbifoldTet t a.1))
      ((orbifoldSystem t).outgoing a) (fun e' => ((mate_orbifoldSystem t a b).1 h).1
        (couponAt.symm.injective (congrArg Prod.fst e'))) hb ?_
    rw [e]
    exact ha
  unfold legParam
  rw [hr, hne]
  cases (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) <;>
    simp [level, outward]

/-- The ribbon to a free face ends outside the open cube. -/
theorem legParam_free_notMem (hG : HasDualLegs G ribbonAt couponAt)
    {a : Fin (orbifoldSystem t).card × Fin 4} (h : (orbifoldSystem t).mate a = none) :
    G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a 1) ∉ openCube := by
  obtain ⟨top, p, -, -, -, hp, -⟩ := G.diagram.free_end _ (isFree_of_mate_eq_none hG h)
  intro hc
  have e : legParam G ribbonAt a 1 =
      level (G.diagram.graph.dir (legRibbon G ribbonAt a) == (orbifoldSystem t).outgoing a) := by
    unfold legParam
    cases G.diagram.graph.dir (legRibbon G ribbonAt a) <;> cases (orbifoldSystem t).outgoing a <;>
      simp [level, outward]
  rw [e] at hc
  replace hp : G.diagram.strand (legRibbon G ribbonAt a)
      (level (G.diagram.graph.dir (legRibbon G ribbonAt a) == (orbifoldSystem t).outgoing a)) =
        (p.1.1, p.1.2, level top) := hp
  rw [hp] at hc
  obtain ⟨-, h0, h1⟩ := hc
  cases top <;> simp [level] at h0 h1

/-- The points of a ribbon between coupons, or short of a free end, lie in the open cube. -/
theorem strand_legParam_mem (hG : HasDualLegs G ribbonAt couponAt)
    (a : Fin (orbifoldSystem t).card × Fin 4) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (h : (orbifoldSystem t).mate a = none → l < 1) :
    G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube := by
  refine G.diagram.strand_mem_openCube _ _ (legParam_mem a hl) fun e' he heq => ?_
  have hend := leg_mem hG a
  by_cases hee : e' = (G.diagram.graph.dir (legRibbon G ribbonAt a) ==
      !(orbifoldSystem t).outgoing a)
  · exact (hee ▸ he).2 _ _ hend
  have hl1 : l = 1 := by
    obtain rfl := Bool.eq_not.2 hee
    revert heq
    unfold legParam
    cases (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) <;>
      simp [level, outward]
    intro heq
    linarith
  obtain hm | ⟨b, hm⟩ := ((orbifoldSystem t).mate a).eq_none_or_eq_some
  · exact (h hm).ne hl1
  · obtain ⟨hr, hp⟩ := legParam_mate hG hm 0
    have hb := leg_mem hG b
    have e : level (G.diagram.graph.dir (legRibbon G ribbonAt b) ==
        !(orbifoldSystem t).outgoing b) = level e' :=
      calc level (G.diagram.graph.dir (legRibbon G ribbonAt b) ==
            !(orbifoldSystem t).outgoing b) = legParam G ribbonAt b 0 := by simp [legParam]
        _ = legParam G ribbonAt a 1 := by rw [hp, sub_zero]
        _ = level e' := hl1 ▸ heq
    rw [level_injective e, hr] at hb
    exact he.2 _ _ hb

/-- **The graph `G` shows pieces** in the charts `T`: its coupons are upright squares `κ` with
rows run anew by `h`, and up to its crossing, `v a` away from the coupon, each ribbon has the
directions of the leg `γ`, `f` of a piece on that square. -/
structure IsPiecedBy (G : CobordismGraph (S := R) (S' := R') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier)
    (κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ)
    (γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ)
    (v : Fin (orbifoldSystem t).card × Fin 4 → ℝ) : Prop where
  /-- The squares are upright. -/
  upright : ∀ a, IsUprightSquare (κ a)
  /-- The rows are run forwards. -/
  rows : ∀ a, IsRowMap (h a)
  /-- The rows are run from end to end. -/
  ends : ∀ a, ∀ b ∈ Icc (0 : ℝ) 1, h a (0, b) = 0 ∧ h a (1, b) = 1
  /-- The squares are the coupons. -/
  coupon : ∀ (hn : G.nhd.Nonempty) a, ∀ q ∈ unitSquare,
    G.chart hn (G.diagram.plaque (couponAt.symm (orbifoldTet t a)) q) =
      T a (κ a (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2))
  /-- The legs are legs of pieces. -/
  leg : ∀ a j, IsPieceLeg (κ a ∘ rowMap (h a)) j (γ a j) (f a j)
  /-- The crossings are inside the ribbons, where the two sides meet. -/
  crossing : ∀ a, v a ∈ Ioc (0 : ℝ) 1 ∧ ∀ b, (orbifoldSystem t).mate a = some b → v a + v b = 1
  /-- The crossing of a free face is the free end. -/
  free : ∀ a, (orbifoldSystem t).mate a = none → v a = 1
  /-- A leg is the ribbon from the coupon to the crossing with its directions. -/
  shown : ∀ (hn : G.nhd.Nonempty) (a : Fin (orbifoldSystem t).card) (j : Fin 4), ∃ θ : ℝ → ℝ,
    ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = v (a, j) ∧
    ∀ u ∈ Ico (0 : ℝ) 1,
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt (a, j))
            (legParam G ribbonAt (a, j) (θ u)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt (a, j))) •
            deriv (G.diagram.strand (legRibbon G ribbonAt (a, j)))
              (legParam G ribbonAt (a, j) (θ u)))
          (G.diagram.framing (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) (θ u)))
          () =
        pointRays (T a) (γ a j u)
          (outward ((orbifoldSystem t).positive a == isUpper j) • deriv (γ a j) u) (f a j u) ()

variable {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
  {h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ}

/-- Short of the crossing a point of a ribbon has the directions of a point of a leg. -/
theorem IsPiecedBy.exists_rays (hs : IsPiecedBy G ribbonAt couponAt T κ h γ f v)
    (hn : G.nhd.Nonempty)
    (a : Fin (orbifoldSystem t).card × Fin 4) {l : ℝ} (hl : l ∈ Ico 0 (v a)) :
    ∃ u ∈ Ico (0 : ℝ) 1,
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
            (legParam G ribbonAt a l))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
            deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a l))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) () =
        pointRays (T a.1) (γ a.1 a.2 u)
          (outward ((orbifoldSystem t).positive a.1 == isUpper a.2) • deriv (γ a.1 a.2) u)
          (f a.1 a.2 u) () := by
  obtain ⟨ϑ, hϑc, -, hϑ0, hϑ1, hrays⟩ := hs.shown hn a.1 a.2
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hϑc
    (show l ∈ Icc (ϑ 0) (ϑ 1) by rw [hϑ0, hϑ1]; exact Ico_subset_Icc_self hl)
  have hu1 : u < 1 := hu.2.lt_of_ne fun h => by
    rw [h, hϑ1] at hl
    exact lt_irrefl _ hl.2
  exact ⟨u, ⟨hu.1, hu1⟩, hrays u ⟨hu.1, hu1⟩⟩

end Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ} {h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ}

/-- **The figure of a shown graph** is that of its squares, legs and crossings. -/
theorem figure_eq_of_shownGraph (hG : HasDualLegs G ribbonAt couponAt)
    {e : W.carrier ≃ₜ W.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    (d : ((orbifoldSystem t).map e hB).DualData C)
    (hobj : ∀ a, G.diagram.colouring.ribbon (legRibbon G ribbonAt a) = d.obj a)
    (hcoupon : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) =
      Arrow.mk (d.coupon ((orbifoldTet t).symm (couponAt c))))
    (hs : IsPiecedBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ h γ f v)
    (hcross : ∀ (hn : G.nhd.Nonempty) a b, (orbifoldSystem t).mate a = some b →
      (orbifoldSystem t).outgoing a = true →
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
            (legParam G ribbonAt a (v a)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
            deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
        pointRays (((orbifoldSystem t).map e hB).sew a b) 0 (0, 0, 1) (1, 0, 0) ()) :
    G.figure =
      (⨆ a, Figure.image (𝓡∂ (2 + 1)) (((orbifoldSystem t).map e hB).chart a)
        (shownFigure (((orbifoldSystem t).map e hB).positive a) (fun j => d.obj (a, j))
          (Arrow.mk (d.coupon a)) (κ a ∘ rowMap (h a)) (γ a) (f a))) ⊔
      ⨆ (a) (b) (_ : ((orbifoldSystem t).map e hB).mate a = some b ∧
        ((orbifoldSystem t).map e hB).outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) (((orbifoldSystem t).map e hB).sew a b)
          (crossFigure (d.obj a)) := by
  have hv : ∀ a, v a ∈ Icc (0 : ℝ) 1 := fun a => Ioc_subset_Icc_self (hs.crossing a).1
  refine Eq.trans (figure_eq_shown (T := (orbifoldSystem t).map e hB) (G := G) (d := d)
    (β := fun a => κ a ∘ rowMap (h a)) (γ := γ) (f := f)
    (couponAt.trans (orbifoldTet t).symm) hcoupon (fun hn c => ?_)
    (fun a j u hu => ?_) (fun a b hm ho => ?_) (fun hn ρ s hs' hc => ?_)) ?_
  · refine IsSameCoupon.trans ?_ (isSameCoupon_rowMap
      (fun p => ((orbifoldSystem t).map e hB).chart _ (κ _ p)) (hs.rows _)
      (fun b hb => (hs.ends _ b hb).1) (fun b hb => (hs.ends _ b hb).2) _)
    have e' : (fun p : unitSquare => G.chart hn (G.diagram.plaque c p)) = fun p : unitSquare =>
        ((orbifoldSystem t).map e hB).chart ((orbifoldTet t).symm (couponAt c))
          (κ ((orbifoldTet t).symm (couponAt c)) ((p : ℝ × ℝ).1,
            if (orbifoldSystem t).positive ((orbifoldTet t).symm (couponAt c)) then (p : ℝ × ℝ).2
            else 1 - (p : ℝ × ℝ).2)) := funext fun p => by
      have := hs.coupon hn ((orbifoldTet t).symm (couponAt c)) p p.2
      rwa [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at this
    rw [e']
    exact IsSameCoupon.refl _
  · have hn : G.nhd.Nonempty := ⟨_, strand_mem_nhd G _
      (legParam_mem _ (left_mem_Icc.2 zero_le_one)) (strand_legParam_mem hG (a, j)
        (left_mem_Icc.2 zero_le_one) fun _ => zero_lt_one)⟩
    obtain ⟨ϑ, -, hmono, hϑ0, hϑ1, hrays⟩ := hs.shown hn a j
    have hu' := Ico_subset_Icc_self hu
    have hlo : 0 ≤ ϑ u := hϑ0 ▸ hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hu' hu.1
    have hhi : ϑ u < v (a, j) := hϑ1 ▸ hmono hu' (right_mem_Icc.2 zero_le_one) hu.2
    have hl : ϑ u ∈ Icc (0 : ℝ) 1 := ⟨hlo, hhi.le.trans (hv _).2⟩
    refine ⟨hn, legRibbon G ribbonAt (a, j), _, legParam_mem _ hl,
      strand_legParam_mem hG _ hl fun _ => hhi.trans_le (hv _).2, ?_⟩
    rw [hobj]
    exact pointRays_recolour (hrays u hu) _
  · have hm' : (orbifoldSystem t).mate a = some b := hm
    have hmem := strand_legParam_mem hG a (hv a) fun hne => by simp [hne] at hm'
    have hn : G.nhd.Nonempty := ⟨_, strand_mem_nhd G _ (legParam_mem a (hv a)) hmem⟩
    exact ⟨hn, legRibbon G ribbonAt a, _, legParam_mem a (hv a), hmem,
      (congrArg (pointRays _ _ _ _) (hobj a)).trans (pointRays_recolour (hcross hn a b hm ho) _)⟩
  · obtain ⟨a, ha⟩ := exists_eq_triangle (ribbonAt ρ)
    obtain rfl : legRibbon G ribbonAt a = ρ := by
      rw [legRibbon, ha, Equiv.symm_apply_apply]
    obtain ⟨l, hl, rfl⟩ := exists_legParam_eq (G := G) (ribbonAt := ribbonAt) a hs'
    rcases lt_trichotomy l (v a) with hlt | heq | hgt
    · obtain ⟨u, hu, e'⟩ := hs.exists_rays hn a ⟨hl.1, hlt⟩
      exact Or.inl ⟨a.1, a.2, u, hu, by rw [hobj]; exact pointRays_recolour e' _⟩
    · subst heq
      obtain hm | ⟨b, hm⟩ := ((orbifoldSystem t).mate a).eq_none_or_eq_some
      · rw [hs.free a hm] at hc
        exact absurd hc (legParam_free_notMem hG hm)
      · cases ho : (orbifoldSystem t).outgoing a
        · obtain ⟨hr, hp⟩ := legParam_mate hG hm (v b)
          have hob : (orbifoldSystem t).outgoing b = true := by
            simpa [ho] using (orbifoldSystem t).outgoing_mate hm
          refine Or.inr ⟨b, a, ⟨(orbifoldSystem t).mate_symm _ _ hm, hob⟩, ?_⟩
          rw [show v a = 1 - v b by linarith [(hs.crossing a).2 b hm], ← hp, ← hr, hobj]
          exact pointRays_recolour (hcross hn b a ((orbifoldSystem t).mate_symm _ _ hm) hob) _
        · refine Or.inr ⟨a, b, ⟨hm, ho⟩, ?_⟩
          rw [hobj]
          exact pointRays_recolour (hcross hn a b hm ho) _
    · obtain hm | ⟨b, hm⟩ := ((orbifoldSystem t).mate a).eq_none_or_eq_some
      · linarith [hs.free a hm, hl.2]
      · obtain ⟨hr, hp⟩ := legParam_mate hG hm (1 - l)
        have hsum := (hs.crossing a).2 b hm
        obtain ⟨u, hu, e'⟩ := hs.exists_rays hn b (l := 1 - l) ⟨by linarith [hl.2], by linarith⟩
        rw [hp, sub_sub_cancel] at e'
        refine Or.inl ⟨b.1, b.2, u, hu, ?_⟩
        rw [← hr, hobj]
        exact pointRays_recolour e' _
  · rfl

/-- **A graph that shows pieces has the map of the system**: a graph with the same figure that ends
at marked points on which the system ends smoothly has the map. -/
theorem isGraphMap_of_shownGraph {L : Type w₁} [Category.{w'} L] {obj : DecoratedSurface C → L}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    (hG : HasDualLegs G ribbonAt couponAt) (d : (orbifoldSystem t).DualData C)
    (hobj : ∀ a, G.diagram.colouring.ribbon (legRibbon G ribbonAt a) = d.obj a)
    (hcoupon : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) =
      Arrow.mk (d.coupon ((orbifoldTet t).symm (couponAt c))))
    {m : Set (MarkedPoint C R.surface)} {hfin : m.Finite} {hinj : InjOn MarkedPoint.pt m}
    {m' : Set (MarkedPoint C R'.surface)} {hfin' : m'.Finite} {hinj' : InjOn MarkedPoint.pt m'}
    {e : W.carrier ≃ₜ W.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    {q : ℝ → R.surface.carrier → R.surface.carrier}
    {q' : ℝ → R'.surface.carrier → R'.surface.carrier}
    (hq : IsSmoothingTrack (withMarks R m hfin hinj) q)
    (hq' : IsSmoothingTrack (withMarks R' m' hfin' hinj') q')
    (hin : ∀ y, e (W.inEnd y) = W.inEnd (q 1 y))
    (hout : ∀ y, e (W.outEnd y) = W.outEnd (q' 1 y))
    (hd : (d.map e hB).MarksMatch (S := withMarks R m hfin hinj)
      (S' := withMarks R' m' hfin' hinj'))
    (hsew : ∀ a b, (orbifoldSystem t).mate a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (((orbifoldSystem t).map e hB).sew a b) 0)
    (hcol : ∀ a, (orbifoldSystem t).mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → R.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → R'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.outCollar (Manifold.halfLineMk s, g (u, v)))
    (hshown : IsPiecedBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ h γ f v)
    (hreg : ∀ a, ∀ p ∈ κ a '' unitSquare ∪ ⋃ j, γ a j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (((orbifoldSystem t).map e hB).chart a) p ∧
        (if (orbifoldSystem t).positive a then
            Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (((orbifoldSystem t).map e hB).chart a) p)
    (hcross : ∀ (hn : G.nhd.Nonempty) a b, (orbifoldSystem t).mate a = some b →
      (orbifoldSystem t).outgoing a = true →
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
            (legParam G ribbonAt a (v a)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
            deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
        pointRays (((orbifoldSystem t).map e hB).sew a b) 0 (0, 0, 1) (1, 0, 0) ())
    (G₀ : CobordismGraph (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') W)
    (hfigure : G.figure = G₀.figure) (n : ℤ) :
    d.IsGraphMap (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') map n
      (map (⟨W, G₀, n⟩ :
        DecoratedCobordism (withMarks R m hfin hinj) (withMarks R' m' hfin' hinj'))) := by
  have hport : ∀ a j, γ a j 0 = κ a (rowMap (h a) (portPoint j)) := fun a j => by
    rw [((hshown.leg a j).start.self_of_nhdsWithin self_mem_Ici).1]
    simp [prism, portLine, portPoint]
  refine isGraphMap_of_shownPieces (d := d) (S := withMarks R m hfin hinj)
    (S' := withMarks R' m' hfin' hinj') hq hq' hin hout hd hsew hcol
    (β := fun a => κ a ∘ rowMap (h a)) (γ := γ) (f := f)
    (fun a => (isMovedTo_model (hshown.upright a) (hshown.rows a)
      (fun j => hport a j ▸ (hshown.leg a j).quarter 0 (left_mem_Icc.2 zero_le_one))
      (hshown.leg a)).symm)
    (fun a p hp => hreg a p ?_) G₀
    (hfigure.symm.trans (figure_eq_of_shownGraph hG (d.map e hB) hobj hcoupon hshown hcross))
  rcases hp with ⟨p, hp, rfl⟩ | hp
  · exact Or.inl ⟨_, (hshown.rows a).rowMap_mem hp, rfl⟩
  · exact Or.inr hp

end FieldTheoryResults.Orbifold.Rigidity

end
