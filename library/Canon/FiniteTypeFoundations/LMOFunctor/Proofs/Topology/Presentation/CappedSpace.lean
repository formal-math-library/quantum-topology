/-
A bottom-top tangle capped with the outside of the standard one.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.OuterBall
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenGluing
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.MatchedCollars
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Manifold.Orientation.Euclidean

/-!
# The capped space of a tangle

The interior of the manifold of a bottom-top tangle, glued to the complement in the sphere of the
deep part of the standard exterior by matched collars, is a closed orientable topological
3-manifold which holds the outside of the cube and the standard tubes as an open set; its first
homology vanishes for homology cubes.

## Main results

* `FiniteTypeFoundations.exists_cappedSpace`.
-/

open Set Topology TopManifold Metric SingularHomology AlgebraicTopology
open scoped unitInterval Manifold

noncomputable section

namespace FiniteTypeFoundations

open BottomTopTangle LocalDegree

variable {g f : ℕ}

/-- The complement in the sphere of the deep part of the standard exterior. -/
private def sphereNear (c : (standardTangle g f).RimCollar) (r : ℝ) : Set Canon.SphereThree :=
  ((fun y : standardCube => Canon.toSphereThree (y : Space)) '' (c.near r)ᶜ)ᶜ

private theorem isOpen_sphereNear (c : (standardTangle g f).RimCollar) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : IsOpen (sphereNear c r) := by
  have : CompactSpace standardCube := cubeCobordism.compactSpace
  exact ((c.isOpen_near hr hr1).isClosed_compl.isCompact.image
    (Canon.continuous_toSphereThree.comp continuous_subtype_val)).isClosed.isOpen_compl

private theorem mem_sphereNear_iff (c : (standardTangle g f).RimCollar) (r : ℝ)
    (y : standardCube) : Canon.toSphereThree (y : Space) ∈ sphereNear c r ↔ y ∈ c.near r := by
  refine ⟨fun h => not_not.1 fun hn => h ⟨y, hn, rfl⟩, fun hy => ?_⟩
  rintro ⟨z, hz, e⟩
  exact hz (Subtype.ext (Canon.toSphereThree_injective e) ▸ hy)

private theorem notMem_openCube_iff (y : standardCube) :
    (y : Space) ∉ openCube ↔ ∃ q : modelSurface 0 0, cubeParam q = y := by
  refine ⟨fun h => ⟨⟨y, mem_modelSurface_zero.2 ⟨y.2, h⟩⟩, rfl⟩, ?_⟩
  rintro ⟨q, rfl⟩
  exact (mem_modelSurface_zero.1 q.2).2

private theorem compl_openCube_subset_sphereNear (c : (standardTangle g f).RimCollar) {r : ℝ}
    (hr : 0 < r) : (Canon.toSphereThree '' openCube)ᶜ ⊆ sphereNear c r := by
  rintro _ hp ⟨y, hy, rfl⟩
  obtain ⟨q, rfl⟩ := (notMem_openCube_iff y).1 fun h => hp ⟨_, h, rfl⟩
  exact hy (c.param_mem_near hr q)

/-- A point of the interior has a chart. -/
private theorem exists_chart_interior {M : Type} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (x : ↥(manifoldInterior 3 M)) :
    ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 3 M) (EuclideanSpace ℝ (Fin 3)),
      x ∈ e.source := by
  have : Nonempty ↥(manifoldInterior 3 M) := ⟨x⟩
  rcases hM.2.2 x.1 with ⟨Φ, hΦ⟩ | ⟨hn, Φ, hΦ, h0⟩
  · exact ⟨((LocalDegree.isOpen_manifoldInterior hM).isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph _).trans Φ, mem_univ _, hΦ⟩
  · exact absurd ((mem_boundary_iff_of_mem_source Φ hΦ).2 h0) x.2

/-- The interior matched with the standard one near the boundary and the tubes. -/
private theorem exists_matchInterior (T : BottomTopTangle g f)
    (c₀ : (standardTangle g f).RimCollar) (c : T.RimCollar) :
    ∃ (G : ↥(manifoldInterior 3 T.carrier ∩ c.near 1) → Space)
      (φ : ↥(c.near 1) → standardCube),
      IsOpenEmbedding G ∧ Continuous φ ∧ Function.Injective φ ∧
      (∀ y h, G ⟨y, h⟩ = (φ ⟨y, h.2⟩ : Space)) ∧
      (∀ y : ↥(c.near 1), φ y ∈ c₀.near 1) ∧
      (∀ (y : ↥(c.near 1)) r, (y : T.carrier) ∈ c.near r ↔ φ y ∈ c₀.near r) ∧
      (∀ y : ↥(c.near 1),
        (y : T.carrier) ∈ manifoldInterior 3 T.carrier ↔ (φ y : Space) ∈ openCube) ∧
      (∀ z ∈ c₀.near 1, ∃ y, φ y = z) ∧
      (∀ q h, φ ⟨T.param q, h⟩ = cubeParam q) ∧
      ∀ (a : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
        ∀ h, φ ⟨T.tube a p, h⟩ = standardArcTube a p := by
  obtain ⟨e, he, hnear, hpar⟩ := c.exists_match c₀
  have hsub : ∀ y ∈ c.near 1, y ∈ range c.chart := fun y ⟨x, _, e⟩ => ⟨x, e⟩
  let φ : ↥(c.near 1) → standardCube := fun y => (e ⟨y, hsub y y.2⟩).1
  have hφc : Continuous φ := by
    have h := continuous_subtype_val.comp (e.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun y : ↥(c.near 1) => hsub y y.2))
    exact h
  have hφi : Function.Injective φ := fun y y' h => by
    have h' := congrArg Subtype.val (e.injective (Subtype.ext h))
    exact Subtype.ext h'
  have hint : ∀ y : ↥(c.near 1),
      (y : T.carrier) ∈ manifoldInterior 3 T.carrier ↔ (φ y : Space) ∈ openCube := fun y => by
    refine ⟨fun hy => not_not.1 fun hn => ?_, fun hy {_} hb => ?_⟩
    · obtain ⟨q, hq⟩ := (notMem_openCube_iff _).1 hn
      exact hy (T.range_param.subset ⟨q, ((hpar ⟨y, hsub y y.2⟩ q).2 hq.symm).symm⟩)
    · obtain ⟨q, hq⟩ := T.range_param.symm.subset hb
      exact (notMem_openCube_iff _).2 ⟨q, ((hpar ⟨y, hsub y y.2⟩ q).1 hq.symm).symm⟩ hy
  let G : ↥(manifoldInterior 3 T.carrier ∩ c.near 1) → Space := fun y => (φ ⟨y, y.2.2⟩ : Space)
  have hV : IsOpen (manifoldInterior 3 T.carrier ∩ c.near 1) :=
    (LocalDegree.isOpen_manifoldInterior T.isTopologicalManifold).inter
      (c.isOpen_near one_pos le_rfl)
  refine ⟨G, φ, (isOpenEmbedding_interior_of_injective (isTopologicalManifold_euclideanSpace)
    (fun y => ?_) (continuous_subtype_val.comp (hφc.comp (continuous_subtype_val.subtype_mk _)))
    fun y y' h => ?_).1, hφc, hφi, fun _ _ => rfl,
    fun y => (hnear 1 ⟨y, hsub y y.2⟩).1 y.2, fun y r => hnear r ⟨y, hsub y y.2⟩, hint,
    fun z hz => ?_, fun q h => ?_, fun a p hp h => ?_⟩
  · obtain ⟨d, hd⟩ := exists_chart_interior T.isTopologicalManifold ⟨y, y.2.1⟩
    have : Nonempty ↥(manifoldInterior 3 T.carrier ∩ c.near 1) := ⟨y⟩
    have hi : IsOpenEmbedding (inclusion (inter_subset_left :
        manifoldInterior 3 T.carrier ∩ c.near 1 ⊆ manifoldInterior 3 T.carrier)) :=
      IsOpenEmbedding.of_comp _
        (LocalDegree.isOpen_manifoldInterior T.isTopologicalManifold).isOpenEmbedding_subtypeVal
        hV.isOpenEmbedding_subtypeVal
    exact ⟨(hi.toOpenPartialHomeomorph _).trans d, mem_univ _, hd⟩
  · exact Subtype.ext (congrArg Subtype.val (hφi (Subtype.ext h)) :)
  · obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨⟨c.chart x, x, hx, rfl⟩, he x⟩
  · exact ((hpar ⟨_, hsub _ h⟩ q).1 rfl)
  · obtain ⟨t, w⟩ := p
    exact he (Sum.inl (a, t, ⟨w, mem_closedBall_zero_iff.2 hp⟩))

/-- **The capped space of a tangle.** -/
theorem exists_cappedSpace (T : BottomTopTangle g f) :
    ∃ (X : Type) (_ : TopologicalSpace X) (P : Set Canon.SphereThree)
      (a : Canon.SphereThree → X) (j : C(T.carrier, X)),
      CompactSpace X ∧ T2Space X ∧ ConnectedSpace X ∧
      (∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ e.source) ∧
      Nonempty (TopManifold.Orientation 3 X) ∧
      IsOpen P ∧ (Canon.toSphereThree '' openCube)ᶜ ⊆ P ∧
      (∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
        Canon.toSphereThree (standardArcTube i p : Space) ∈ P) ∧
      IsOpenEmbedding (P.domRestrict a) ∧
      IsEmbedding j ∧ range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ ∧
      (∀ q : modelSurface 0 0, j (T.param q) = a (Canon.toSphereThree q)) ∧
      (∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
        j (T.tube i p) = a (Canon.toSphereThree (standardArcTube i p : Space))) ∧
      (T.toCobordism.IsHomologyCube → Subsingleton (integralH1 X)) := by
  classical
  obtain ⟨c₀⟩ := (standardTangle g f).nonempty_rimCollar
  obtain ⟨c⟩ := T.nonempty_rimCollar
  obtain ⟨G, φ, hG, hφc, hφi, hGφ, hφ1, hφr, hφint, hφs, hφparam, hφtube⟩ :=
    exists_matchInterior T c₀ c
  have hM := T.isTopologicalManifold
  have := hM.t2Space
  have := T.compactSpace
  have := T.connectedSpace
  have := regularSpace_of_manifold hM
  have hI : IsOpen (manifoldInterior 3 T.carrier) := LocalDegree.isOpen_manifoldInterior hM
  set P := sphereNear c₀ 1
  have hP : IsOpen P := isOpen_sphereNear c₀ one_pos le_rfl
  have hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P := compl_openCube_subset_sphereNear c₀ one_pos
  let B := ↥(manifoldInterior 3 T.carrier)
  let V : Set B := Subtype.val ⁻¹' c.near 1
  have hV : IsOpen V := (c.isOpen_near one_pos le_rfl).preimage continuous_subtype_val
  have hGP : ∀ y : V, Canon.toSphereThree (G ⟨y.1.1, y.1.2, y.2⟩) ∈ P := fun y =>
    mem_of_eq_of_mem (congrArg Canon.toSphereThree (hGφ y.1.1 ⟨y.1.2, y.2⟩))
      ((mem_sphereNear_iff c₀ 1 _).2 (hφ1 _))
  let G' : V → P := fun y => ⟨_, hGP y⟩
  have hG' : IsOpenEmbedding G' := by
    refine IsOpenEmbedding.of_comp _ hP.isOpenEmbedding_subtypeVal ?_
    refine Canon.isOpenEmbedding_toSphereThree.comp (hG.comp (IsOpenEmbedding.of_comp
      (fun y : V => (⟨y.1.1, y.1.2, y.2⟩ : ↥(manifoldInterior 3 T.carrier ∩ c.near 1)))
      ((hI.inter (c.isOpen_near one_pos le_rfl)).isOpenEmbedding_subtypeVal) ?_))
    exact hI.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  obtain ⟨X, _, a', b, ha', hb, hab, hglue⟩ := exists_openGluing hV hG'
  have hG'v : ∀ (y : B) (h : y ∈ V),
      (G' ⟨y, h⟩ : Canon.SphereThree) = Canon.toSphereThree (φ ⟨y.1, h⟩ : Space) :=
    fun y h => congrArg Canon.toSphereThree (hGφ _ _)
  -- the sphere and the tangle
  have hN : Canon.SphereThree.northPole ∈ P :=
    hout fun ⟨x, _, e⟩ => Canon.toSphereThree_ne_northPole x e
  let a : Canon.SphereThree → X := fun p =>
    if h : p ∈ P then a' ⟨p, h⟩ else a' ⟨_, hN⟩
  have ha : ∀ (p) (h : p ∈ P), a p = a' ⟨p, h⟩ := fun p h => dif_pos h
  have haP : IsOpenEmbedding (P.domRestrict a) := by
    rw [show P.domRestrict a = a' from funext fun p => ha p.1 p.2]
    exact ha'
  have hcov : ∀ y : T.carrier, y ∈ manifoldInterior 3 T.carrier ∨ y ∈ c.near 1 := fun y => by
    by_cases hy : y ∈ manifoldBoundary 3 T.carrier
    · obtain ⟨q, rfl⟩ := T.range_param.symm.subset hy
      exact Or.inr (c.param_mem_near one_pos q)
    · exact Or.inl fun {_} => hy
  have hnearP : ∀ y : ↥(c.near 1), Canon.toSphereThree (φ y : Space) ∈ P := fun y =>
    (mem_sphereNear_iff c₀ 1 _).2 (hφ1 y)
  let j₀ : T.carrier → X := fun y =>
    if h : y ∈ manifoldInterior 3 T.carrier then b ⟨y, h⟩
    else a' ⟨_, hnearP ⟨y, (hcov y).resolve_left h⟩⟩
  have hjI : ∀ (y) (h : y ∈ manifoldInterior 3 T.carrier), j₀ y = b ⟨y, h⟩ := fun y h =>
    dif_pos (c := y ∈ manifoldInterior 3 T.carrier) h
  have hjN : ∀ y : ↥(c.near 1), j₀ y = a' ⟨_, hnearP y⟩ := fun y => by
    by_cases h : (y : T.carrier) ∈ manifoldInterior 3 T.carrier
    · rw [hjI _ h]
      exact ((hglue _ ⟨y, h⟩).2
        ⟨y.2, Subtype.ext (congrArg Canon.toSphereThree (hGφ _ _))⟩).symm
    · exact dif_neg h
  have hjc : Continuous j₀ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases hcov y with hy | hy
    · refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hI.mem_nhds hy))
      exact hb.continuous.congr fun z => (hjI z z.2).symm
    · refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
        ((c.isOpen_near one_pos le_rfl).mem_nhds hy))
      refine (ha'.continuous.comp ((Canon.continuous_toSphereThree.comp
        (continuous_subtype_val.comp hφc)).subtype_mk hnearP)).congr fun z => (hjN z).symm
  let j : C(T.carrier, X) := ⟨j₀, hjc⟩
  have hjq : ∀ q, j (T.param q) = a (Canon.toSphereThree q) := fun q => by
    have hq : Canon.toSphereThree q ∈ P := hout
      fun ⟨x, hx, e⟩ => (mem_modelSurface_zero.1 q.2).2 (Canon.toSphereThree_injective e ▸ hx)
    show j₀ (T.param q) = _
    rw [hjN ⟨_, c.param_mem_near one_pos q⟩, ha _ hq]
    exact congrArg a' (Subtype.ext
      (congrArg (fun z : standardCube => Canon.toSphereThree (z : Space)) (hφparam q _)))
  have hji : Function.Injective j := by
    intro y y' (e : j₀ y = j₀ y')
    have key : ∀ (y y' : T.carrier) (h : y ∈ manifoldInterior 3 T.carrier),
        y' ∉ manifoldInterior 3 T.carrier → j₀ y ≠ j₀ y' := fun y y' h h' e => by
      have hn := (hcov y').resolve_left h'
      rw [hjI y h, hjN ⟨y', hn⟩, eq_comm] at e
      obtain ⟨hy, hGy⟩ := (hglue _ ⟨y, h⟩).1 e
      have e' : (φ ⟨y, hy⟩ : Space) = (φ ⟨y', hn⟩ : Space) :=
        (hGφ y ⟨h, hy⟩).symm.trans (Canon.toSphereThree_injective (congrArg Subtype.val hGy))
      have e'' : y = y' := congrArg Subtype.val (hφi (Subtype.ext e'))
      subst e''
      exact h' h
    by_cases h : y ∈ manifoldInterior 3 T.carrier <;>
      by_cases h' : y' ∈ manifoldInterior 3 T.carrier
    · rw [hjI y h, hjI y' h'] at e
      exact congrArg Subtype.val (hb.injective e)
    · exact absurd e (key y y' h h')
    · exact absurd e.symm (key y' y h' h)
    · rw [hjN ⟨y, (hcov y).resolve_left h⟩, hjN ⟨y', (hcov y').resolve_left h'⟩] at e
      exact congrArg Subtype.val (hφi (Subtype.ext
        (Canon.toSphereThree_injective (congrArg Subtype.val (ha'.injective e)))))
  -- a point of the sphere in the cube is a point of the tangle
  have hain : ∀ (p) (h : p ∈ P), p ∈ Canon.toSphereThree '' standardCube →
      a' ⟨p, h⟩ ∈ range j := by
    rintro _ h ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hφs ⟨x, hx⟩ ((mem_sphereNear_iff c₀ 1 ⟨x, hx⟩).1 h)
    refine ⟨y, ?_⟩
    show j₀ y = _
    rw [hjN]
    exact congrArg a' (Subtype.ext
      (congrArg (fun z : standardCube => Canon.toSphereThree (z : Space)) hy))
  have hbj : range b ⊆ range j := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y.1, hjI y.1 y.2⟩
  have hall : range j ∪ a '' (Canon.toSphereThree '' openCube)ᶜ = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases hab.symm.subset (mem_univ z) with ⟨⟨p, hp⟩, rfl⟩ | h
    · by_cases hc : p ∈ Canon.toSphereThree '' openCube
      · obtain ⟨x, hx, rfl⟩ := hc
        exact Or.inl (hain _ hp ⟨x, ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩, rfl⟩)
      · exact Or.inr ⟨p, hc, ha p hp⟩
    · exact Or.inl (hbj h)
  have hrange : range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, rfl⟩ ⟨p, hp, e⟩
      have hpP : p ∈ P := hout fun ⟨x, hx, hxp⟩ => hp ⟨x, ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩, hxp⟩
      rw [ha p hpP] at e
      change a' _ = j₀ y at e
      rcases hcov y with h | h
      · rw [hjI y h] at e
        obtain ⟨hy, hGy⟩ := (hglue _ ⟨y, h⟩).1 e
        have e' := (hG'v _ hy).symm.trans (congrArg Subtype.val hGy)
        exact hp ⟨_, (φ ⟨y, hy⟩).2, e'⟩
      · rw [hjN ⟨y, h⟩] at e
        exact hp ⟨_, (φ ⟨y, h⟩).2, (congrArg Subtype.val (ha'.injective e)).symm⟩
    · rcases hall.symm.subset (mem_univ z) with h | ⟨p, hp, rfl⟩
      · exact h
      · rw [ha p (hout hp)]
        exact hain p _ (not_not.1 fun hn => hz ⟨p, hn, rfl⟩)
  -- the topology
  have : CompactSpace X := by
    refine ⟨?_⟩
    rw [← hall]
    refine (isCompact_range j.continuous).union ?_
    have hK : IsCompact (Canon.toSphereThree '' openCube)ᶜ :=
      (Canon.isOpenEmbedding_toSphereThree.isOpenMap _ (by
        rw [show openCube = interior standardCube from interior_standardCube.symm]
        exact isOpen_interior)).isClosed_compl.isCompact
    exact hK.image_of_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 haP.continuous).mono hout)
  have sep : ∀ (y : B) (p : P), b y ∉ range a' → a' p ∉ range b →
      ∃ U W, IsOpen U ∧ IsOpen W ∧ a' p ∈ U ∧ b y ∈ W ∧ Disjoint U W := by
    intro y p hy hp
    have hhalf : IsClosed (c.chart '' {x | height x ≤ 1 / 2}) :=
      ((isClosed_le (Continuous.sumElim continuous_const
        (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact.image
          c.chart.continuous).isClosed
    refine ⟨a' '' (Subtype.val ⁻¹' sphereNear c₀ (1 / 2)),
      b '' (Subtype.val ⁻¹' (c.chart '' {x | height x ≤ 1 / 2})ᶜ),
      ha'.isOpenMap _ ((isOpen_sphereNear c₀ one_half_pos (by norm_num)).preimage
        continuous_subtype_val),
      hb.isOpenMap _ (hhalf.isOpen_compl.preimage continuous_subtype_val),
      ⟨p, ?_, rfl⟩, ⟨y, ?_, rfl⟩, disjoint_left.2 ?_⟩
    · refine compl_openCube_subset_sphereNear c₀ one_half_pos fun ⟨x, hx, e⟩ => hp ?_
      have hxc : x ∈ standardCube := ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
      obtain ⟨z, hz⟩ := hφs ⟨x, hxc⟩ ((mem_sphereNear_iff c₀ 1 ⟨x, hxc⟩).1 (e ▸ p.2 :))
      have hzI : (z : T.carrier) ∈ manifoldInterior 3 T.carrier :=
        (hφint z).2 (by rw [hz]; exact hx)
      refine ⟨⟨z, hzI⟩, ((hglue p _).2 ⟨z.2, Subtype.ext ((hG'v _ _).trans ?_)⟩).symm⟩
      exact (congrArg (fun z : standardCube => Canon.toSphereThree (z : Space)) hz).trans e
    · rintro ⟨x, hx, e⟩
      refine hy ⟨G' ⟨y, x, lt_of_le_of_lt (show height x ≤ 1 / 2 from hx) one_half_lt_one, e⟩,
        (hglue _ y).2 ⟨_, rfl⟩⟩
    · rintro _ ⟨p', hp', rfl⟩ ⟨y', hy', e⟩
      obtain ⟨h, hGy⟩ := (hglue p' y').1 e.symm
      refine hy' ?_
      have e' := (hG'v _ h).symm.trans (congrArg Subtype.val hGy)
      rw [mem_preimage, ← e', mem_sphereNear_iff, ← hφr] at hp'
      exact image_mono (fun x (hx : height x < 1 / 2) => le_of_lt hx) hp'
  have : T2Space X := by
    refine ⟨fun u v huv => ?_⟩
    have inside : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {i : Y → X}, IsOpenEmbedding i →
        u ∈ range i → v ∈ range i →
        ∃ U W, IsOpen U ∧ IsOpen W ∧ u ∈ U ∧ v ∈ W ∧ Disjoint U W := by
      rintro Y _ _ i hi ⟨p, rfl⟩ ⟨q, rfl⟩
      obtain ⟨U, W, hU, hW, hp, hq, hd⟩ := t2_separation fun e : p = q => huv (congrArg i e)
      exact ⟨i '' U, i '' W, hi.isOpenMap U hU, hi.isOpenMap W hW, mem_image_of_mem i hp,
        mem_image_of_mem i hq, hd.image hi.injective.injOn (subset_univ _) (subset_univ _)⟩
    by_cases hua : u ∈ range a' <;> by_cases hva : v ∈ range a'
    · exact inside ha' hua hva
    · obtain ⟨w, rfl⟩ := (hab.symm.subset (mem_univ v)).resolve_left hva
      by_cases hub : u ∈ range b
      · exact inside hb hub (mem_range_self w)
      · obtain ⟨p, rfl⟩ := hua
        exact sep w p hva hub
    · obtain ⟨w, rfl⟩ := (hab.symm.subset (mem_univ u)).resolve_left hua
      by_cases hvb : v ∈ range b
      · exact inside hb (mem_range_self w) hvb
      · obtain ⟨p, rfl⟩ := hva
        obtain ⟨U, W, hU, hW, hv, hu, hd⟩ := sep w p hua hvb
        exact ⟨W, U, hW, hU, hu, hv, hd.symm⟩
    · exact inside hb ((hab.symm.subset (mem_univ u)).resolve_left hua)
        ((hab.symm.subset (mem_univ v)).resolve_left hva)
  have hchart : ∀ z : X,
      ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), z ∈ e.source := fun z => by
    rcases hab.symm.subset (mem_univ z) with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · have : Nonempty P := ⟨p⟩
      refine ⟨(ha'.toOpenPartialHomeomorph _).symm.trans
        ((hP.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
          (chartAt (EuclideanSpace ℝ (Fin 3)) (p : Canon.SphereThree))),
        show a' p ∈ (ha'.toOpenPartialHomeomorph _).target by
          rw [ha'.toOpenPartialHomeomorph_target]; exact mem_range_self p, mem_univ _, ?_⟩
      show ((ha'.toOpenPartialHomeomorph _).symm (a' p) : Canon.SphereThree) ∈
        (chartAt (EuclideanSpace ℝ (Fin 3)) (p : Canon.SphereThree)).source
      rw [ha'.toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source _ _
    · obtain ⟨e, he⟩ := exists_chart_interior hM y
      have : Nonempty B := ⟨y⟩
      exact ⟨(hb.toOpenPartialHomeomorph _).symm.trans e,
        show b y ∈ (hb.toOpenPartialHomeomorph _).target by
          rw [hb.toOpenPartialHomeomorph_target]; exact mem_range_self y,
        show (hb.toOpenPartialHomeomorph _).symm (b y) ∈ e.source by
          rwa [hb.toOpenPartialHomeomorph_left_inv]⟩
  have := secondCountableTopology_of_compactSpace_of_forall_exists_chart hchart
  have hX : IsTopologicalManifold 3 X :=
    isTopologicalManifold_of_forall_exists_euclidean_chart hchart
  -- the outer ball
  obtain ⟨β, hβ, hβd, hβo, hβc⟩ := exists_outerBall
    (C := Subtype.val '' ((c₀.near 1)ᶜ : Set standardCube)) (by
      have : CompactSpace standardCube := cubeCobordism.compactSpace
      exact (c₀.isOpen_near one_pos le_rfl).isClosed_compl.isCompact.image continuous_subtype_val)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact not_not.1 fun hn => by
        obtain ⟨q, rfl⟩ := (notMem_openCube_iff y).1 hn
        exact hy (c₀.param_mem_near one_pos q))
  rw [← image_comp] at hβd
  have hβP : ∀ v, β v ∈ P := fun v h => disjoint_left.1 hβd (mem_range_self v) h
  let bB : Space → X := fun v => a' ⟨β v, hβP v⟩
  have hbB : IsOpenEmbedding bB :=
    ha'.comp (IsOpenEmbedding.of_comp _ hP.isOpenEmbedding_subtypeVal hβ)
  have hjU : j '' manifoldInterior 3 T.carrier = range b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, (hjI y hy).symm⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨y.1, y.2, hjI y.1 y.2⟩
  have hbb : ∀ (p) (h : p ∈ P), a' ⟨p, h⟩ ∈ range b ↔ p ∈ Canon.toSphereThree '' openCube := by
    intro p h
    constructor
    · rintro ⟨y, e⟩
      obtain ⟨hy, hGy⟩ := (hglue _ y).1 e.symm
      have e' := (hG'v _ hy).symm.trans (congrArg Subtype.val hGy)
      exact ⟨_, (hφint ⟨y.1, hy⟩).1 y.2, e'⟩
    · rintro ⟨x, hx, rfl⟩
      have hxc : x ∈ standardCube := ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
      obtain ⟨z, hz⟩ := hφs ⟨x, hxc⟩ ((mem_sphereNear_iff c₀ 1 ⟨x, hxc⟩).1 h)
      have hzI : (z : T.carrier) ∈ manifoldInterior 3 T.carrier :=
        (hφint z).2 (by rw [hz]; exact hx)
      exact ⟨⟨z, hzI⟩, ((hglue _ _).2 ⟨z.2, Subtype.ext ((hG'v _ _).trans
        (congrArg (fun z : standardCube => Canon.toSphereThree (z : Space)) hz))⟩).symm⟩
  have hcover : range b ∪ range bB = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases hab.symm.subset (mem_univ z) with ⟨⟨p, hp⟩, rfl⟩ | h
    · by_cases hc : p ∈ Canon.toSphereThree '' openCube
      · exact Or.inl ((hbb p hp).2 hc)
      · obtain ⟨v, rfl⟩ := hβo hc
        exact Or.inr ⟨v, rfl⟩
    · exact Or.inl h
  have hlayer : IsPathConnected (range bB ∩ range b) := by
    let L := range β ∩ Canon.toSphereThree '' openCube
    have : PathConnectedSpace L := isPathConnected_iff_pathConnectedSpace.1 hβc
    have hLP : ∀ p ∈ L, p ∈ P := fun p ⟨⟨v, hv⟩, _⟩ => hv ▸ hβP v
    have e : range bB ∩ range b = range fun p : L => a' ⟨p, hLP p p.2⟩ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨v, rfl⟩, h⟩
        exact ⟨⟨β v, mem_range_self v, (hbb _ (hβP v)).1 h⟩, rfl⟩
      · rintro _ ⟨⟨p, ⟨v, rfl⟩, h⟩, rfl⟩
        exact ⟨⟨v, rfl⟩, (hbb _ (hβP v)).2 h⟩
    rw [e]
    exact isPathConnected_range (ha'.continuous.comp (continuous_subtype_val.subtype_mk _))
  have : PathConnectedSpace B := hM.pathConnectedSpace_manifoldInterior
  have : PathConnectedSpace X := pathConnectedSpace_iff_univ.2 (hcover ▸
    (isPathConnected_range hb.continuous).union (isPathConnected_range hbB.continuous)
      (inter_comm (range bB) (range b) ▸ hlayer.nonempty))
  refine ⟨X, inferInstance, P, a, j, inferInstance, inferInstance, inferInstance, hchart, ?_, hP,
    hout, fun i p hp => ?_, haP, (j.continuous.isClosedEmbedding hji).isEmbedding, hrange, hjq,
    fun i p hp => ?_, fun hT => ?_⟩
  · obtain ⟨oS⟩ : Nonempty (TopManifold.Orientation (Module.finrank ℝ Space) Space) :=
      Manifold.isOrientableB_iff_nonempty_orientation.1 ⟨Manifold.Orientation.euclidean 3⟩
    rw [finrank_euclideanSpace_fin] at oS
    have hS : IsTopologicalManifold 3 Space := isTopologicalManifold_euclideanSpace
    have hSI : manifoldInterior 3 Space = univ :=
      eq_univ_of_forall fun u => fun {_} hu => boundary_euclideanSpace.subset hu
    refine nonempty_orientation_of_openCover hX (isFamilyOn_localClass T.orientation hM)
      (hSI ▸ isFamilyOn_localClass oS hS) (φ := j) ?_ hbB (C := fun _ : Unit => univ)
      (fun _ => isOpen_univ) (fun _ => ⟨(), trivial⟩) (fun _ _ _ _ _ => rfl) (fun _ => ?_) ?_
    · rw [show (manifoldInterior 3 T.carrier).domRestrict j = b from
        funext fun y => hjI y.1 y.2]
      exact hb
    · rw [univ_inter, hjU]
      have h := hlayer.isConnected.isPreconnected
      rw [inter_comm, ← image_preimage_eq_inter_range] at h
      exact hbB.isInducing.isPreconnected_image.1 h
    · rw [hjU, hcover]
      exact eq_univ_of_forall fun u => fun {_} hu =>
        (boundary_eq_empty_of_forall_exists_chart hchart).subset hu
  · exact (mem_sphereNear_iff c₀ 1 _).2
      ⟨Sum.inl (i, p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), zero_lt_one (α := ℝ), rfl⟩
  · have h : T.tube i p ∈ c.near 1 :=
      ⟨Sum.inl (i, p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), zero_lt_one (α := ℝ), rfl⟩
    show j₀ _ = _
    have h₀ : Canon.toSphereThree (standardArcTube i p : Space) ∈ P := (mem_sphereNear_iff c₀ 1 _).2
      ⟨Sum.inl (i, p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), zero_lt_one (α := ℝ), rfl⟩
    rw [hjN ⟨_, h⟩, ha _ h₀]
    exact congrArg a' (Subtype.ext
      (congrArg (fun z : standardCube => Canon.toSphereThree (z : Space)) (hφtube i p hp h)))
  · have : Subsingleton (integralH1 T.carrier) :=
      subsingleton_of_isHomologyCube hT one_ne_zero
    have : Subsingleton (integralH1 Space) :=
      subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _
    have e := integralH1.range_map_sup_range_map_eq_top (f := ⟨bB, hbB.continuous⟩)
      (g := ⟨b, hb.continuous⟩) hbB hb (by rw [union_comm]; exact hcover) hlayer
    have h1 : integralH1.map ⟨bB, hbB.continuous⟩ = 0 :=
      LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
    have h2 : integralH1.map ⟨b, hb.continuous⟩ = 0 := by
      rw [show (⟨b, hb.continuous⟩ : C(B, X)) = j.comp ⟨Subtype.val, continuous_subtype_val⟩ from
        ContinuousMap.ext fun y => (hjI y.1 y.2).symm, integralH1.map_comp]
      exact LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, Subsingleton.elim (integralH1.map _ x) 0, map_zero,
          LinearMap.zero_apply]
    rw [h1, h2, LinearMap.range_zero, LinearMap.range_zero, sup_idem] at e
    exact ⟨fun x y => by
      have hx : x ∈ (⊥ : Submodule ℤ (integralH1 X)) := e ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule ℤ (integralH1 X)) := e ▸ Submodule.mem_top
      rw [(Submodule.mem_bot ℤ).1 hx, (Submodule.mem_bot ℤ).1 hy]⟩

end FiniteTypeFoundations

end
