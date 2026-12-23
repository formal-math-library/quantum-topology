/-
Spheres bound balls below a simply connected covering exhausted by balls.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Irreducibility below a cover exhausted by balls

Let `q : V → M` be a simply connected covering of a 3-manifold, with `V` exhausted by closed
balls.  A bicollared sphere of a connected covering space `M'` of `M` lifts to `V`, where it lies
in the inside of a ball and so bounds a ball by Alexander's theorem.  A deck transformation which
is not the identity has no fixed point, so by Brouwer it maps no closed ball into itself; hence
it moves the lifted ball off itself and the ball embeds in `M'`.

## Main results

* `Manifold3.exists_ball_of_bicollar_of_isBallExhausted`
* `Manifold3.isIrreducible_of_isBallExhausted`
-/

open Set Metric Topology

namespace Manifold3

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [TopologicalSpace V] [T2Space V]

omit [T2Space V] in
/-- A continuous map of a space into itself which maps an embedded closed 3-ball into itself has a
fixed point. -/
theorem exists_fixedPoint_of_mapsTo_range {f : closedBall (0 : E3) 1 → V} (hf : IsEmbedding f)
    {g : V → V} (hg : Continuous g) (hmaps : ∀ x ∈ range f, g x ∈ range f) : ∃ x, g x = x := by
  classical
  let G : closedBall (0 : E3) 1 → closedBall (0 : E3) 1 := fun y =>
    hf.toHomeomorph.symm ⟨g (f y), hmaps _ (mem_range_self y)⟩
  have hG : Continuous G :=
    hf.toHomeomorph.symm.continuous.comp ((hg.comp hf.continuous).subtype_mk _)
  let F : E3 → E3 := fun y => if h : y ∈ closedBall (0 : E3) 1 then (G ⟨y, h⟩).1 else 0
  have hF : ∀ y : closedBall (0 : E3) 1, F y = (G y).1 := fun y => dif_pos y.2
  obtain ⟨y, hy, hyF⟩ := Canon.exists_fixedPoint_closedBall (F := F)
    (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hG).congr fun y => (hF y).symm))
    fun y hy => by rw [hF ⟨y, hy⟩]; exact (G ⟨y, hy⟩).2
  refine ⟨f ⟨y, hy⟩, ?_⟩
  have h1 : G ⟨y, hy⟩ = ⟨y, hy⟩ := Subtype.ext ((hF ⟨y, hy⟩).symm.trans hyF)
  conv_rhs => rw [← h1]
  exact (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply
    ⟨g (f ⟨y, hy⟩), hmaps _ (mem_range_self _)⟩)).symm

omit [T2Space V] in
/-- In a space exhausted by balls which locally embeds in space, every bicollared sphere bounds a
ball. -/
theorem exists_ball_of_bicollar_of_isBallExhausted
    (hV : Canon.IsBallExhausted 3 (univ : Set V))
    (hloc : ∀ x : V, ∃ (O : Set V) (ψ : V → E3), IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O)
    {c : sphere (0 : E3) 1 × ℝ → V} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E3) 1 → V, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : E3)‖ < 1}) ∧
        f '' {x | ‖(x : E3)‖ = 1} = range fun s => c (s, 0) := by
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨b, hb, -, hCb⟩ := hV (c '' (univ ×ˢ Icc (-1 : ℝ) 1)) (subset_univ _)
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous)
  -- the collar, squeezed into the part of the ball
  let sq : ℝ → ℝ := fun t => (Homeomorph.unitBall t : ball (0 : ℝ) 1)
  have hsq : IsOpenEmbedding sq :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have hsq1 : ∀ t, sq t ∈ Icc (-1 : ℝ) 1 := fun t => by
    have h := (Homeomorph.unitBall t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2.le⟩
  let d : sphere (0 : E3) 1 × ℝ → V := fun p => c (p.1, sq p.2)
  have hd : IsOpenEmbedding d := hc.comp (IsOpenEmbedding.id.prodMap hsq)
  have hdb : ∀ p, d p ∈ range b := fun p => hCb ⟨_, ⟨trivial, hsq1 p.2⟩, rfl⟩
  let G : sphere (0 : E3) 1 × ℝ → E3 := fun p => (hb.toHomeomorph.symm ⟨d p, hdb p⟩).1
  have hG : IsOpenEmbedding G := by
    refine isOpenEmbedding_of_continuous_of_injective (F := E3) rfl
      (fun x => ⟨OpenPartialHomeomorph.refl E3, trivial⟩)
      (continuous_subtype_val.comp (hb.toHomeomorph.symm.continuous.comp
        (hd.continuous.subtype_mk hdb))) fun p r h => ?_
    exact hd.injective (congrArg Subtype.val (hb.toHomeomorph.symm.injective (Subtype.ext h)))
  have hGball : ∀ p, G p ∈ ball (0 : E3) 1 := fun p => by
    rw [← interior_closedBall (0 : E3) one_ne_zero]
    exact interior_maximal (range_subset_iff.2 fun p => (hb.toHomeomorph.symm ⟨d p, hdb p⟩).2)
      hG.isOpen_range (mem_range_self p)
  let c₁ : sphere (0 : E3) 1 × ℝ → ball (0 : E3) 1 := fun p => ⟨G p, hGball p⟩
  have hc₁ : IsOpenEmbedding c₁ :=
    IsOpenEmbedding.of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal hG
  have hball := forall_bicollar_exists_ball_of_homeomorph Homeomorph.unitBall
    (fun c hc => exists_ball_of_bicollar_euclidean hc) c₁ hc₁
  let incl : ball (0 : E3) 1 → closedBall (0 : E3) 1 := Set.inclusion ball_subset_closedBall
  let j : ball (0 : E3) 1 → V := b ∘ incl
  have hjopen : IsOpen (b '' {x | ‖(x : E3)‖ < 1}) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    classical
    let U : Set (closedBall (0 : E3) 1) := {x | ‖(x : E3)‖ < 1}
    -- a smaller ball about the point, inside the open ball
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (0 : E3)) (ε := 1)) v.1
      (mem_ball_zero_iff.2 hv)
    have hmem : ∀ u : closedBall (0 : E3) 1,
        v.1 + (ε / 2) • u.1 ∈ ball (0 : E3) 1 := fun u => hεb <| by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      calc ε / 2 * ‖u.1‖ ≤ ε / 2 * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 u.2) (half_pos hε).le
        _ < ε := by linarith
    let a : closedBall (0 : E3) 1 → closedBall (0 : E3) 1 := fun u =>
      ⟨v.1 + (ε / 2) • u.1, ball_subset_closedBall (hmem u)⟩
    have : CompactSpace (closedBall (0 : E3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have ha : IsEmbedding a :=
      (Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _) fun u w h =>
        Subtype.ext (smul_right_injective E3 (half_pos hε).ne'
          (add_left_cancel (congrArg Subtype.val h)))).isEmbedding
    have h0 : a ⟨0, mem_closedBall_self zero_le_one⟩ = v := Subtype.ext (by simp [a])
    have := Canon.mem_nhds_of_ball_image hloc (hb.comp ha) (A := b '' {x | ‖(x : E3)‖ < 1})
      (range_subset_iff.2 fun u => ⟨a u, mem_ball_zero_iff.1 (hmem u), rfl⟩)
      ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    rwa [Function.comp_apply, h0] at this
  have hj : IsOpenEmbedding j := by
    have hincl : IsEmbedding incl := IsEmbedding.inclusion _
    refine ⟨hb.comp hincl, ?_⟩
    convert hjopen using 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨incl x, mem_ball_zero_iff.1 x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_ball_zero_iff.2 hx⟩, rfl⟩
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_image hball hj
  refine ⟨f, hf, hfo, hfS.trans ?_⟩
  rw [← range_comp]
  refine congrArg range (funext fun s => ?_)
  show b _ = c (s, 0)
  exact (congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply ⟨d (s, 0), hdb _⟩)).trans
    (by simp [d, sq])

/-- **Irreducibility below a cover exhausted by balls.**  A path-connected Hausdorff covering
space of a 3-manifold with a simply connected covering exhausted by balls is irreducible. -/
theorem isIrreducible_of_isBallExhausted {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [T2Space M'] [PathConnectedSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M]
    [SimplyConnectedSpace V] [LocallyPathConnectedSpace V] {p : M' → M} (hp : IsCoveringMap p)
    {q : V → M} (hq : IsCoveringMap q) (hqs : Function.Surjective q)
    (hV : Canon.IsBallExhausted 3 (univ : Set V)) : IsIrreducible M' := by
  intro c hc
  have : SimplyConnectedSpace (sphere (0 : E3) 1 × ℝ) := simplyConnectedSpace_sphere_prod_real
  have : LocallyPathConnectedSpace (sphere (0 : E3) 1 × ℝ) :=
    locallyPathConnectedSpace_sphere_prod_real
  let a₀ : sphere (0 : E3) 1 × ℝ := (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  -- the projection to the intermediate space
  obtain ⟨e₀, he₀⟩ := hqs (p (c a₀))
  obtain ⟨r, ⟨hre, hrq⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ e₀ (c a₀) he₀.symm
  have hrq' : ∀ z, p (r z) = q z := congrFun hrq
  have hrlh : IsLocalHomeomorph r :=
    IsLocalHomeomorph.of_comp (by rw [show p ∘ r = q from hrq]; exact hq.isLocalHomeomorph)
      hp.isLocalHomeomorph r.continuous
  obtain ⟨d, ⟨hd0, hdq⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨p ∘ c, hp.continuous.comp hc.continuous⟩ a₀ e₀ he₀
  have hdr : ∀ a, r (d a) = c a := congrFun <| hp.eq_of_comp_eq (r.continuous.comp d.continuous)
    hc.continuous (funext fun a => (hrq' (d a)).trans (congrFun hdq a)) a₀ ((congrArg r hd0).trans hre)
  have hdemb : IsOpenEmbedding d := hrlh.isOpenEmbedding_of_comp
    (by rw [show r ∘ d = c from funext hdr]; exact hc) d.continuous
  have hloc : ∀ x : V, ∃ (O : Set V) (ψ : V → E3),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O := fun x => by
    obtain ⟨e, hxe, hqe⟩ := hq.isLocalHomeomorph x
    let φ := chartAt (EuclideanHalfSpace 3) (q x)
    refine ⟨(e.trans φ).source, fun y => (e.trans φ y).1, (e.trans φ).open_source,
      ⟨hxe, ?_⟩, continuous_subtype_val.comp_continuousOn (e.trans φ).continuousOn,
      fun y hy z hz h => (e.trans φ).injOn hy hz (Subtype.ext h)⟩
    show e x ∈ φ.source
    rw [← show q x = e x from congrFun hqe x]
    exact mem_chart_source _ _
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_of_bicollar_of_isBallExhausted hV hloc hdemb
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := f '' {x | ‖(x : E3)‖ < 1}
  set S := f '' {x | ‖(x : E3)‖ = 1}
  have hinj : Function.Injective (r ∘ f) := by
    intro x y hxy
    by_contra hne
    have hne' : f x ≠ f y := fun h => hne (hf.injective h)
    -- the deck transformation carrying one point to the other, and its inverse
    have hq' : q (f y) = q (f x) := by
      rw [← hrq' (f x), ← hrq' (f y)]
      exact congrArg p hxy.symm
    obtain ⟨g, ⟨hgx, hgq⟩, -⟩ :=
      hq.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ (f x) (f y) hq'
    obtain ⟨g', ⟨hgy, hg'q⟩, -⟩ :=
      hq.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ (f y) (f x) hq'.symm
    have hgg : ∀ z, g' (g z) = z := congrFun <| hq.eq_of_comp_eq
      (g'.continuous.comp g.continuous) continuous_id
      (funext fun z => (congrFun hg'q (g z)).trans (congrFun hgq z)) (f x) ((congrArg g' hgx).trans hgy)
    have hgg' : ∀ z, g (g' z) = z := congrFun <| hq.eq_of_comp_eq
      (g.continuous.comp g'.continuous) continuous_id
      (funext fun z => (congrFun hgq (g' z)).trans (congrFun hg'q z)) (f y) ((congrArg g hgy).trans hgx)
    have hrg : ∀ z, r (g z) = r z := congrFun <| hp.eq_of_comp_eq
      (r.continuous.comp g.continuous) r.continuous
      (funext fun z => (hrq' (g z)).trans ((congrFun hgq z).trans (hrq' z).symm))
      (f x) ((congrArg r hgx).trans hxy.symm)
    have hfree : ∀ z, g z ≠ z := fun z hz => hne' <| by
      have h := congrFun (hq.eq_of_comp_eq g.continuous continuous_id
        (funext fun w => congrFun hgq w) z hz) (f x)
      rw [hgx] at h
      exact h.symm
    have hfree' : ∀ z, g' z ≠ z := fun z hz => hfree z (by conv_lhs => rw [← hz, hgg'])
    let γ : V ≃ₜ V := ⟨⟨g, g', hgg, hgg'⟩, g.continuous, g'.continuous⟩
    -- it moves the sphere off itself
    have hSS' : Disjoint S (γ '' S) := by
      rw [Set.disjoint_left, hfS]
      rintro _ ⟨a, rfl⟩ ⟨_, ⟨b, rfl⟩, hb⟩
      have h : c (b, 0) = c (a, 0) := by
        rw [← hdr, ← hdr]
        exact (hrg _).symm.trans (congrArg r hb)
      obtain rfl : b = a := (Prod.ext_iff.1 (hc.injective h)).1
      exact hfree _ hb
    have hcl : closure D ⊆ D ∪ S := by
      rw [← range_eq_image_union_image f]
      exact closure_minimal (image_subset_range _ _) (isCompact_range hfc).isClosed
    have hcl' : closure (γ '' D) ⊆ γ '' D ∪ γ '' S := by
      rw [← γ.image_closure, ← image_union]
      exact image_mono hcl
    have hrange : range f = D ∪ S := range_eq_image_union_image f
    have hDcl : range f ⊆ closure D := range_subset_closure_image hfc
    have hSD : S ⊆ closure D := (image_subset_range _ _).trans hDcl
    have hne : D.Nonempty := ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
    have huniv : D ∪ γ '' D ≠ univ := by
      intro h
      have hcpt : IsCompact (univ : Set V) := by
        have : (univ : Set V) = range f ∪ γ '' range f :=
          (univ_subset_iff.1 (h.ge.trans (union_subset_union (image_subset_range _ _)
            (image_mono (image_subset_range _ _))))).symm
        rw [this]
        exact (isCompact_range hfc).union ((isCompact_range hfc).image γ.continuous)
      obtain ⟨b, hb, -, hbC⟩ := hV univ subset_rfl hcpt
      obtain ⟨z, hz⟩ :=
        exists_fixedPoint_of_mapsTo_range hb g.continuous fun z _ => hbC (mem_univ _)
      exact hfree z hz
    have hfix : ∀ k : V → V, Continuous k → (∀ z, k z ≠ z) → ¬ k '' D ⊆ D := fun k hk hk' h => by
      obtain ⟨z, hz⟩ := exists_fixedPoint_of_mapsTo_range hf hk fun z hz => by
        have h1 : k z ∈ closure (k '' D) :=
          image_closure_subset_closure_image hk ⟨z, hDcl hz, rfl⟩
        exact closure_minimal (h.trans (image_subset_range _ _)) (isCompact_range hfc).isClosed h1
      exact hk' z hz
    have hdisj : Disjoint D (γ '' D) := by
      rcases subset_or_subset_or_disjoint_of_closure_subset hfo (γ.isOpenMap _ hfo)
        (isPreconnected_image_lt hfc) ((isPreconnected_image_lt hfc).image γ γ.continuous.continuousOn)
        (isPreconnected_image_eq hfc) ((isPreconnected_image_eq hfc).image γ γ.continuous.continuousOn)
        hcl hcl' hSS' hne huniv with h | h | h
      · refine absurd ?_ (hfix g' g'.continuous hfree')
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := h hz
        rw [show g' (γ w) = w from hgg w]
        exact hw
      · exact absurd h (hfix g g.continuous hfree)
      · exact h
    have hy : f y ∈ range f := mem_range_self y
    have hy' : f y ∈ γ '' range f := ⟨f x, mem_range_self x, hgx⟩
    rw [hrange] at hy hy'
    rw [image_union] at hy'
    rcases hy with h1 | h1 <;> rcases hy' with h2 | h2
    · exact Set.disjoint_left.1 hdisj h1 h2
    · have : f y ∈ closure (γ '' D) := by
        rw [← γ.image_closure]
        exact image_mono hSD h2
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 this D hfo h1
      exact Set.disjoint_left.1 hdisj hz1 hz2
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hSD h1) _ (γ.isOpenMap _ hfo) h2
      exact Set.disjoint_left.1 hdisj hz2 hz1
    · exact Set.disjoint_left.1 hSS' h1 h2
  refine ⟨r ∘ f, (Continuous.isClosedEmbedding (r.continuous.comp hfc) hinj).isEmbedding, ?_, ?_⟩
  · rw [image_comp]
    exact hrlh.isOpenMap _ hfo
  · rw [image_comp, show f '' {x | ‖(x : E3)‖ = 1} = _ from hfS, ← range_comp]
    exact congrArg range (funext fun s => hdr (s, 0))

end Manifold3
