import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExchangedTori
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.ExistsCylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.Negated
import Canon.Lemmas.FurtherTheory.GraphHQFT.WoundTorus
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare

/-!
# Tests for cylinders over coloured `G`-surfaces

Every coloured surface has a cylinder (`exists_cylinder`), and it is unique (`between`).

* The graph consists of the segments over the marked points (`mem_support_iff`), with their
  directions (`source_tip`, `target_tip`).
* The class of maps and the colours are those of the projection (`mapClass_eq`, `colour_track`),
  and nothing changes along the segments over the base points (`elem_segment`, `iso_segment`).
* Without marked points the cylinders are those of homotopy quantum field theory
  (`nonempty_cylinder_ofXCobordism`).  The product of a torus and an interval, with a map that runs
  along a loop over the interval, is one if and only if the loop is null-homotopic
  (`nonempty_cylinder_woundTorus_iff`).
* Products with another identification of an end or of its colours are no cylinders
  (`isEmpty_cylinder_exchanged`, `isEmpty_cylinder_negated`).
-/

namespace FurtherTheory.GraphHQFT.CylinderSanity

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open RibbonGraphB (level)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Every coloured surface has a cylinder.** -/
theorem exists_cylinder (M : ColouredSurface S φ) :
    ∃ W : ColouredCobordism M M, Nonempty W.Cylinder :=
  M.exists_cylinder

variable {M : ColouredSurface S φ} {W W' : ColouredCobordism M M} (K : W.Cylinder)

include K in
/-- In a cylinder both copies of a point are joined by the segment over it. -/
theorem joined_source_target (m : M.M) : Joined (W.source.toFun m) (W.target.toFun m) :=
  ⟨{ toFun := fun t => K.toDiffeomorph (m, t)
     continuous_toFun := K.toDiffeomorph.continuous.comp (by fun_prop)
     source' := (K.source_eq m).symm
     target' := (K.target_eq m).symm }⟩

/-- The graph in a cylinder consists of the segments over the marked points. -/
theorem mem_support_iff {m : M.M} {t : I} :
    K.toDiffeomorph (m, t) ∈ W.graph.support ↔ m ∈ M.marks := by
  have : IsEmpty (Fin W.graph.coupons) := K.coupons_eq ▸ Fin.isEmpty
  simp only [RibbonGraph.support, iUnion_of_empty, empty_union, mem_iUnion]
  constructor
  · rintro ⟨r, ⟨s, t', z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩
    obtain ⟨a, rfl⟩ := K.arc.surjective r
    have h' := K.toDiffeomorph.injective (h.symm.trans (K.arc_eq a ⟨t', ht⟩))
    obtain rfl : m = a := congrArg Prod.fst h'
    exact a.2
  · intro hm
    refine ⟨K.arc ⟨m, hm⟩, (1 / 2, (if M.sign ⟨m, hm⟩ then t else σ t : I), 0),
      ⟨rfl, Subtype.mem _, rfl⟩, (K.arc_eq ⟨m, hm⟩ _).trans ?_⟩
    cases M.sign ⟨m, hm⟩ <;> simp

/-- The arc over a marked point of sign `+` runs towards the source, as its end `false` is there. -/
theorem source_tip (a : M.marks) : W.source.tip a = (K.arc a, !M.sign a) := by
  refine W.graph.end_injective ((W.source.toFun_mark a).symm.trans ((K.source_eq a).trans ?_))
  refine Eq.trans ?_ (K.arc_eq a ⟨level (!M.sign a), RibbonGraph.level_mem _⟩).symm
  cases M.sign a <;> simp [level]

/-- The other end of the arc over a marked point is at the same marked point of the target. -/
theorem target_tip (a : M.marks) : W.target.tip a = (K.arc a, M.sign a) := by
  refine W.graph.end_injective ((W.target.toFun_mark a).symm.trans ((K.target_eq a).trans ?_))
  refine Eq.trans ?_ (K.arc_eq a ⟨level (M.sign a), RibbonGraph.level_mem _⟩).symm
  cases M.sign a <;> simp [level]

include K in
/-- All base points of a cylinder are on its boundary. -/
theorem points_eq : W.points = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨⟨m, t⟩, rfl⟩ := K.toDiffeomorph.surjective p
  have hc : IsPreconnected (range fun s : I => K.toDiffeomorph (m, s)) :=
    isPreconnected_range (K.toDiffeomorph.continuous.comp (by fun_prop))
  have h := W.source.mem_boundary m
  rw [K.source_eq] at h
  exact disjoint_left.1 (W.point_mem _ hp).2.1
    (hc.subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩) h

/-- The projection of a cylinder to the surface, off the graph. -/
noncomputable def proj : C(↥W.graph.supportᶜ, ↥M.marksᶜ) :=
  ⟨fun w => ⟨(K.toDiffeomorph.symm w).1, fun h => w.2 <|
    K.toDiffeomorph.apply_symm_apply w ▸ (mem_support_iff K).2 h⟩,
    (continuous_fst.comp (K.toDiffeomorph.symm.continuous.comp
      continuous_subtype_val)).subtype_mk _⟩

theorem proj_mem : MapsTo (proj K) (Subtype.val ⁻¹' (boundaryPoints W.space ∪ W.points))
    (Subtype.val ⁻¹' M.basepoints) := fun w hw => by
  rw [mem_preimage, points_eq K, union_empty] at hw
  change (K.toDiffeomorph.symm w).1 ∈ M.basepoints
  rcases hw with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
  · obtain ⟨m, hm, rfl⟩ := W.source.image_basepoints.symm.subset hb
    rw [← h]
    change (K.toDiffeomorph.symm (W.source.toFun m)).1 ∈ _
    rwa [K.source_eq, K.toDiffeomorph.symm_apply_apply]
  · obtain ⟨m, hm, rfl⟩ := W.target.image_basepoints.symm.subset hb
    rw [← h]
    change (K.toDiffeomorph.symm (W.target.toFun m)).1 ∈ _
    rwa [K.target_eq, K.toDiffeomorph.symm_apply_apply]

/-- The class of maps on a cylinder is that of the projection to the surface. -/
theorem mapClass_eq : W.mapClass = M.mapClass.comap (proj K) (proj_mem K) := by
  obtain ⟨g, h, H⟩ := K.mapClass_eq
  refine h.2.symm.trans (Eq.trans ?_ (congrArg _ g.2))
  exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w =>
    H (proj K w) _ w (K.toDiffeomorph.apply_symm_apply w).symm))

/-- The element of a detour in a cylinder is that of its projection. -/
theorem elem_eq {p : M.Point} {q q' : W.Point} {β' : W.Detour q q'} {β : M.Loop p}
    (h : ProjectsDetour K.toDiffeomorph β' β) :
    GGraph.elem φ β' = MarkedSurface.elem φ β := by
  obtain ⟨δ', δ, rfl, rfl, hδ⟩ := h
  obtain ⟨⟨g, hg⟩, ⟨f, hf⟩, H⟩ := K.mapClass_eq
  unfold GGraph.elem MarkedSurface.elem
  rw [← hg, ← hf]
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ))) ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    H (δ t) (K.toDiffeomorph.symm (δ' t)).2 _ (by rw [← hδ]; simp)))

/-- The segment over a base point. -/
noncomputable def segment (p : M.Point) : Path (W.source.point p).1 (W.target.point p).1 where
  toFun t := ⟨K.toDiffeomorph (p.1, t), fun h => p.1.2 ((mem_support_iff K).1 h)⟩
  continuous_toFun := (K.toDiffeomorph.continuous.comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (K.source_eq _).symm
  target' := Subtype.ext (K.target_eq _).symm

/-- The map to `X` is null-homotopic on the segment over a base point. -/
theorem elem_segment (p : M.Point) :
    GGraph.elem φ (p := W.source.point p) (q := W.target.point p) (.mk (segment K p)) = 1 := by
  refine (elem_eq K ⟨_, .refl _, rfl, rfl, fun t => ?_⟩).trans (MarkedSurface.elem_refl φ (p := p))
  exact congrArg Prod.fst (K.toDiffeomorph.symm_apply_apply _)

/-- The manifold of a cylinder is a cylinder over the surface without its marked points. -/
noncomputable def bareCylinder : M.bare.Cylinder
    { W.space with
      charMap := .const _ PUnit.unit
      charMap_basepoint₀ := fun _ _ => rfl
      charMap_basepoint₁ := fun _ _ => rfl } where
  toDiffeomorph := K.toDiffeomorph
  base₀ :=
    { toDiffeomorph := W.source.toDiffeomorph
      isPreserving := W.source.isPreserving
      image_basepoints := W.source.image_basepoints
      charMap_comp := fun _ => rfl }
  base₁ :=
    { toDiffeomorph := W.target.toDiffeomorph
      isPreserving := W.target.isPreserving
      image_basepoints := W.target.image_basepoints
      charMap_comp := fun _ => rfl }
  zero m := (K.source_eq m).symm
  one m := (K.target_eq m).symm
  charMap_basepoint _ _ _ := rfl

/-! ### Uniqueness -/

/-- **The cylinder over a coloured surface is unique.**  This diffeomorphism between two cylinders
preserves the orientation, the identifications of both ends, the arcs with their framings and the
class of maps. -/
noncomputable def between (K : W.Cylinder) (K' : W'.Cylinder) :
    W.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.space.W :=
  K.toDiffeomorph.symm.trans K'.toDiffeomorph

variable (K' : W'.Cylinder)

theorem between_apply (m : M.M) (t : I) :
    between K K' (K.toDiffeomorph (m, t)) = K'.toDiffeomorph (m, t) :=
  congrArg K'.toDiffeomorph (K.toDiffeomorph.symm_apply_apply _)

theorem isPreserving_between :
    W.space.orientation.IsPreserving W'.space.orientation (between K K') := by
  have h := (bareCylinder K').isPreserving_diffeomorphOfStandard.comp
    ((bareCylinder K).isPreserving_diffeomorphOfStandard.symm (by simp) _)
      ((bareCylinder K').diffeomorphOfStandard.mdifferentiable (by simp))
        ((bareCylinder K).diffeomorphOfStandard.symm.mdifferentiable (by simp))
  convert h using 2
  exact funext fun w => (congrArg K'.toDiffeomorph
    (M.bare.cylinderData.toDiffeomorph.symm_apply_apply _)).symm

theorem between_source (m : M.M) : between K K' (W.source.toFun m) = W'.source.toFun m := by
  rw [K.source_eq, K'.source_eq, between_apply]

theorem between_target (m : M.M) : between K K' (W.target.toFun m) = W'.target.toFun m := by
  rw [K.target_eq, K'.target_eq, between_apply]

/-- The arcs over a marked point correspond to each other, with their directions. -/
theorem between_arc (a : M.marks) (t : I) :
    between K K' (W.graph.rise (.inl (K.arc a)) (1 / 2, t) 0) =
      W'.graph.rise (.inl (K'.arc a)) (1 / 2, t) 0 := by
  rw [K.arc_eq, K'.arc_eq, between_apply]

/-- The framings of these arcs correspond to each other, up to the direction of the arcs. -/
theorem between_framing (a : M.marks) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun z => (K'.toDiffeomorph.symm
        (between K K' (W.graph.rise (.inl (K.arc a)) (1 / 2, t) z))).1) 0 1 =
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun z => (K'.toDiffeomorph.symm
        (W'.graph.rise (.inl (K'.arc a)) (1 / 2, t) z)).1) 0 1 := by
  obtain ⟨c, hc, h⟩ := K.framing_eq a t ht
  obtain ⟨c', hc', h'⟩ := K'.framing_eq a t ht
  have key {u v w : EuclideanSpace ℝ (Fin 2)} (hu : u = c • w) (hv : v = c' • w) :
      u = (c / c') • v := by rw [hu, hv, smul_smul, div_mul_cancel₀ _ hc'.ne']
  exact ⟨c / c', div_pos hc hc', key ((congrArg (fun f : ℝ → M.M =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1 : EuclideanSpace ℝ (Fin 2))) (funext fun z =>
      congrArg Prod.fst (K'.toDiffeomorph.symm_apply_apply _))).trans h) h'⟩

theorem between_mapClass : ∃ (g : W.mapClass.Rep) (g' : W'.mapClass.Rep),
    ∀ (w : ↥W.graph.supportᶜ) (w' : ↥W'.graph.supportᶜ), (w' : W'.space.W) = between K K' w →
      g'.1.1 w' = g.1.1 w := by
  obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = M.mapClass := Quotient.exists_rep _
  refine ⟨⟨g.comap (proj K) (proj_mem K), by rw [mapClass_eq K, ← hg]; rfl⟩,
    ⟨g.comap (proj K') (proj_mem K'), by rw [mapClass_eq K', ← hg]; rfl⟩, fun w w' h =>
      congrArg g.1 (Subtype.ext ?_)⟩
  change (K'.toDiffeomorph.symm w').1 = (K.toDiffeomorph.symm w).1
  rw [h]
  exact congrArg Prod.fst (K'.toDiffeomorph.symm_apply_apply _)

/-! ### Colours -/

/-- The colour of a marked point is that of the arc over it, at both ends. -/
theorem colour_track (K : W.Cylinder) {p : M.Point} {a : M.marks} (γ : M.Track p a) :
    W.colouring.colour (W.source.track γ) = M.colour γ ∧
      W.colouring.colour (W.target.track γ) = M.colour γ :=
  ⟨(K.source_colourIso γ _ (W.source.mapsTrack_iff.2 rfl)).choose.symm,
    (K.target_colourIso γ _ (W.target.mapsTrack_iff.2 rfl)).choose.symm⟩

/-- The projection of a detour, followed by a track of an arc, is the product of the projections. -/
theorem projectsTrack_trans {p : M.Point} {q q' : W.Point} {r : Fin W.graph.arcs} {a : M.marks}
    {β' : W.Detour q q'} {β : M.Loop p} (hβ : ProjectsDetour K.toDiffeomorph β' β)
    {τ : W.Track q' (.inl r)} {γ : M.Track p a} (h : ProjectsTrack K.toDiffeomorph τ γ) :
    ProjectsTrack K.toDiffeomorph (q := q) (β'.trans τ) (γ.comp β) := by
  obtain ⟨b', b, rfl, rfl, hb⟩ := hβ
  obtain ⟨δ', δ, t, ht, rfl, rfl, h₁, h₂⟩ := h
  have ht' : (t : ℝ) < 1 := ht
  let b₀ : Path (p.1 : M.M) p.1 := b.map continuous_subtype_val
  have hm : ((1 + t : ℝ) / 2) ∈ I := ⟨by linarith [t.2.1], by linarith⟩
  have he : (b'.trans δ') ⟨_, hm⟩ = δ' t := by
    rw [trans_apply_of_le b' δ' (by change (1 / 2 : ℝ) ≤ (1 + t) / 2; linarith [t.2.1])]
    exact congrArg δ' (Subtype.ext (by change 2 * ((1 + t : ℝ) / 2) - 1 = t; ring))
  refine ⟨b'.trans δ', δ.comp b, ⟨_, hm⟩,
    Subtype.coe_lt_coe.1 (by change (1 + t : ℝ) / 2 < 1; linarith), rfl, rfl, fun s hs => ?_,
    fun s hs => ?_⟩
  · have hs : (s : ℝ) ≤ (1 + t) / 2 := hs
    change (K.toDiffeomorph.symm ((b'.trans δ') s)).1 = (b₀.trans δ.1) s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h₀
    · exact hb _
    · exact h₁ _ (Subtype.coe_le_coe.1 (by change 2 * (s : ℝ) - 1 ≤ t; linarith))
  · have hs : (1 + t : ℝ) / 2 ≤ s := hs
    have hs' : (1 / 2 : ℝ) ≤ s := by linarith [t.2.1]
    change _ ∧ (_ → K.toDiffeomorph ((b₀.trans δ.1) s, _) ∈ _)
    rw [he, trans_apply_of_le b' δ' hs', trans_apply_of_le b₀ δ.1 hs']
    refine (h₂ _ (Subtype.coe_le_coe.1 (by change (t : ℝ) ≤ 2 * s - 1; linarith))).imp_right
      fun h₃ h₄ => h₃ (Subtype.coe_lt_coe.1 ?_)
    have h₄ : (s : ℝ) < 1 := h₄
    change 2 * (s : ℝ) - 1 < 1
    linarith

/-- A track of a marked point is the projection of the track of the arc that it determines at the
outgoing end. -/
theorem projectsTrack_target {p : M.Point} {q : W.Point} {r : Fin W.graph.arcs} {a : M.marks}
    {γ : M.Track p a} {τ : W.Track q (.inl r)} (h : MarkedSurface.MapsTrack W.target.toFun γ τ) :
    ProjectsTrack K.toDiffeomorph τ γ := by
  obtain ⟨δ, δ', t, ht, hδ, hδ', h₁, h₂⟩ := h
  have h₃ : ∀ s ≤ t, K.toDiffeomorph.symm (δ' s) = (δ.1 s, 1) := fun s hs => by
    rw [h₁ s hs, K.target_eq, K.toDiffeomorph.symm_apply_apply]
  refine ⟨δ', δ, t, ht, hδ', hδ, fun s hs => congrArg Prod.fst (h₃ s hs), fun s hs =>
    (h₂ s hs).imp_right fun h h' => ?_⟩
  rw [h₃ t le_rfl, ← K.target_eq]
  exact h h'

/-- **The colours do not change along the segment over a base point**: the isomorphism of the
colours of the tracks that begin at its ends is the unit of the action. -/
theorem iso_segment {p : M.Point} {a : M.marks} {γ : M.Track p a}
    {τ : W.Track (W.target.point p) (.inl (K.arc a))}
    (h : MarkedSurface.MapsTrack W.target.toFun γ τ)
    {β : Path (W.source.point p).1 (W.target.point p).1}
    (hβ : ∀ t, (β t : W.space.W) = K.toDiffeomorph (p.1, t))
    (h₁ : GGraph.elem φ (p := W.source.point p) (q := W.target.point p) (.mk β) = 1) :
    ∃ e, W.colouring.iso (p := W.source.point p) (.mk β) τ _ rfl 1 h₁ =
      eqToIso e ≪≫ (S.action.unitIso.app (W.colouring.colour τ)).symm := by
  have hp : ProjectsDetour (q := W.source.point p) (q' := W.target.point p) K.toDiffeomorph (.mk β)
      (.refl p.1) := ⟨_, .refl _, rfl, rfl, fun t => by
    rw [hβ]
    exact congrArg Prod.fst (K.toDiffeomorph.symm_apply_apply _)⟩
  have hτ := projectsTrack_target K h
  have hτ' := projectsTrack_trans K hp hτ
  rw [MarkedSurface.Track.comp_refl] at hτ'
  have e := K.colour_eq _ _ hτ
  have e' := K.colour_eq _ _ hτ'
  have H := K.iso_eq _ _ hp _ _ hτ _ _ hτ' rfl γ.comp_refl 1 h₁ (MarkedSurface.elem_refl φ)
  rw [M.iso_refl] at H
  refine ⟨e'.trans e.symm, ?_⟩
  have key : ∀ {A B B' : C} (e : B = A) (e' : B' = A) (f : B' ≅ (S.action.F 1).obj B),
      f ≍ (S.action.unitIso.app A).symm →
        f = eqToIso (e'.trans e.symm) ≪≫ (S.action.unitIso.app B).symm := by
    rintro _ _ _ rfl rfl f hf
    rw [eq_of_heq hf]
    ext
    simp
  exact key e e' _ H

/-- **Non-example.**  If the isomorphisms of the colours at one end of a cylinder are multiplied by
`-1`, then it is no cylinder. -/
theorem isEmpty_cylinder_negated (K : W.Cylinder) {p : M.Point} {a : M.marks} (γ : M.Track p a)
    (h : 𝟙 (M.colour γ) ≠ -𝟙 (M.colour γ)) : IsEmpty W.negated.Cylinder := by
  refine ⟨fun K' => h ?_⟩
  have hτ := W.target.mapsTrack_iff (γ := γ).2 rfl
  obtain ⟨e, he⟩ := K.target_colourIso γ _ hτ
  obtain ⟨e', he'⟩ := K'.target_colourIso γ _ hτ
  have h₁ : eqToIso e = -eqToIso e := he'.symm.trans (congrArg Neg.neg he)
  have h₂ := congrArg (fun f => f.hom ≫ eqToHom e.symm) h₁
  simpa using h₂

/-! ### Surfaces without marked points -/

/-- The cylinders over surfaces without marked points are those of homotopy quantum field theory. -/
theorem nonempty_cylinder_ofXCobordism {L : XManifold.{0} X x 2} {V : XCobordism.{0} X x 2}
    (K : L.Cylinder V) :
    Nonempty (ColouredCobordism.ofXCobordism S φ V K.base₀ K.base₁).Cylinder := by
  let P := ColouredCobordism.ofXCobordism S φ V K.base₀ K.base₁
  let q (w : ↥P.graph.supportᶜ) : L.M × I := K.toDiffeomorph.symm w.1
  have hq : Continuous q := K.toDiffeomorph.symm.continuous.comp continuous_subtype_val
  have hb : ∀ w : ↥P.graph.supportᶜ, w.1 ∈ boundaryPoints P.space ∪ ∅ →
      (q w).1 ∈ L.basepoints := by
    rintro ⟨_, hw⟩ ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | h)
    · obtain ⟨m, hm, rfl⟩ := K.base₀.image_basepoints.symm.subset hb
      exact (congrArg Prod.fst ((congrArg K.toDiffeomorph.symm (K.zero m).symm).trans
        (K.toDiffeomorph.symm_apply_apply _))).symm ▸ hm
    · obtain ⟨m, hm, rfl⟩ := K.base₁.image_basepoints.symm.subset hb
      exact (congrArg Prod.fst ((congrArg K.toDiffeomorph.symm (K.one m).symm).trans
        (K.toDiffeomorph.symm_apply_apply _))).symm ▸ hm
    · exact h.elim
  have h₀ : ∀ m, V.charMap (K.toDiffeomorph (m, 0)) = L.charMap m := fun m =>
    (congrArg V.charMap (K.zero m)).trans (K.base₀.charMap_comp m)
  exact ⟨{
    toDiffeomorph := K.toDiffeomorph
    source_eq := fun m => (K.zero m).symm
    target_eq := fun m => (K.one m).symm
    coupons_eq := rfl
    arc := Equiv.equivOfIsEmpty (↥(∅ : Set L.M)) (Fin 0)
    arc_eq := fun a => a.2.elim
    framing_eq := fun a => a.2.elim
    mapClass_eq := ⟨⟨_, rfl⟩, ⟨⟨L.charMap.comp ⟨fun w => (q w).1, continuous_fst.comp hq⟩,
      fun w hw => L.charMap_basepoint _ (hb w hw)⟩, Quotient.sound ⟨{
        toFun := fun z => V.charMap (K.toDiffeomorph ((q z.2).1, z.1 * (q z.2).2))
        continuous_toFun :=
          V.charMap.continuous.comp (K.toDiffeomorph.continuous.comp (by fun_prop))
        map_zero_left := fun w => by simpa using h₀ _
        map_one_left := fun w => by
          rw [one_mul]
          exact congrArg V.charMap (K.toDiffeomorph.apply_symm_apply w.1)
        prop' := fun t w hw => (K.charMap_basepoint _ (hb w hw) _).trans
          (L.charMap_basepoint _ (hb w hw)).symm }⟩⟩, fun m t w hw => congrArg L.charMap
            (congrArg Prod.fst ((congrArg K.toDiffeomorph.symm hw).trans
              (K.toDiffeomorph.symm_apply_apply _)))⟩
    colour_eq := fun {_ _ a} => a.2.elim
    iso_eq := fun {_ _ _ a} => a.2.elim
    source_colourIso := fun {_ _ a} => a.2.elim
    target_colourIso := fun {_ _ a} => a.2.elim }⟩

/-- **The map of a cylinder is null-homotopic on the segments over the base points.**  If it runs
along a loop `α` over the interval, the product of the torus and the interval is a cylinder if and
only if `α` is null-homotopic. -/
theorem nonempty_cylinder_woundTorus_iff (α : Path x x) :
    Nonempty (woundTorus S φ α).Cylinder ↔ α.Homotopic (.refl x) := by
  let T := DefectTQFT.SurfaceModel.torusX x
  constructor
  · rintro ⟨K⟩
    let p : (ColouredSurface.ofXManifold S φ T).Point := ⟨⟨(0 : Manifold.FlatTorus 2), id⟩, rfl⟩
    let θ (t : I) : I := (pair (M := T) (K.toDiffeomorph (p.1.1, t))).1
    have hθ : Continuous θ :=
      (pair (M := T)).continuous.fst.comp (K.toDiffeomorph.continuous.comp (by fun_prop))
    have h₀ : θ 0 = 0 := congrArg (fun w => (pair (M := T) w).1) (K.source_eq p.1.1).symm
    have h₁ : θ 1 = 1 := congrArg (fun w => (pair (M := T) w).1) (K.target_eq p.1.1).symm
    have h : Path.Homotopic.Quotient.mk (α.reparam θ hθ h₀ h₁) = .refl x :=
      congrArg (fun a => FundamentalGroup.toPath (MulOpposite.unop a))
        (φ.injective ((elem_segment K p).trans (map_one φ).symm))
    exact .trans ⟨.reparam α θ hθ h₀ h₁⟩ (Path.Homotopic.Quotient.eq.1 h)
  · rintro ⟨H⟩
    exact ⟨{
      toDiffeomorph := T.cylinderData.toDiffeomorph
      source_eq := fun _ => rfl
      target_eq := fun _ => rfl
      coupons_eq := rfl
      arc := Equiv.equivOfIsEmpty (↥(∅ : Set T.M)) (Fin 0)
      arc_eq := fun a => a.2.elim
      framing_eq := fun a => a.2.elim
      mapClass_eq := ⟨⟨_, rfl⟩, ⟨⟨.const _ x, fun _ _ => rfl⟩, Quotient.sound ⟨{
        toFun := fun z => H.symm (z.1, (pair (M := T) z.2.1).1)
        continuous_toFun := by fun_prop
        map_zero_left := fun w => by simp
        map_one_left := fun w => by simp; rfl
        prop' := fun t w hw => by
          have h : (pair (M := T) w.1).1 = 0 ∨ (pair (M := T) w.1).1 = 1 := by
            rcases hw with (⟨m, -, h⟩ | ⟨m, -, h⟩) | h
            exacts [.inl (h ▸ rfl), .inr (h ▸ rfl), h.elim]
          rcases h with h | h <;> simp [h] }⟩⟩, fun _ _ _ _ => rfl⟩
      colour_eq := fun {_ _ a} => a.2.elim
      iso_eq := fun {_ _ _ a} => a.2.elim
      source_colourIso := fun {_ _ a} => a.2.elim
      target_colourIso := fun {_ _ a} => a.2.elim }⟩

/-- **Non-example.**  If both components of a surface are exchanged at one end, its product with an
interval is no cylinder. -/
theorem isEmpty_cylinder_exchanged : IsEmpty (exchanged S φ).Cylinder :=
  ⟨fun K => not_joined_exchanged S φ (.inl (0 : Manifold.FlatTorus 2)) (joined_source_target K _)⟩

end FurtherTheory.GraphHQFT.CylinderSanity
