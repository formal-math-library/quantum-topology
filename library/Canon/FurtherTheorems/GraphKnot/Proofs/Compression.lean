/-
The piece next to a knot compresses along one of its tori.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Filling
import Canon.Bridge.Proofs.Surface.Saturation
import Canon.Lemmas.Covering.SimplyConnectedSubset
import Canon.FurtherTheorems.GraphKnot.Proofs.Linking
import Canon.FurtherTheorems.GraphKnot.Proofs.Model

/-!
# The piece next to the knot compresses

The tori that bound the piece next to a knot are incompressible behind the piece.  They cannot all
be incompressible in the piece itself, since the 3-sphere is simply connected.

## Main results

* `FurtherTheorems.GraphKnot.IsRoot.exists_compression`
-/

noncomputable section

open Set Topology Function
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open scoped Manifold

namespace FurtherTheorems.GraphKnot

variable {κ : Type*} {L U : Set SphereThree} {c : κ → Torus × ℝ → SphereThree}
  {V : κ → Set SphereThree}

/-- **A torus about the piece next to the knot compresses in the piece.**  Some essential curve of
one of the tori is null-homotopic in the closed piece. -/
theorem IsRoot.exists_compression [Finite κ] [Nonempty κ] (h : IsRoot L U c V) :
    ∃ (i : κ) (γ : C(Circle, Torus)) (d : C(Circle, closure U)), ¬ γ.Nullhomotopic ∧
      d.Nullhomotopic ∧ ∀ z, (d z : SphereThree) = c i (γ z, 0) := by
  have := Fintype.ofFinite κ
  by_contra! H
  -- the tori together form a collared surface
  let m : (Σ _ : κ, Torus × ℝ) → SphereThree := fun p => c p.1 p.2
  have hm : IsOpenEmbedding m := by
    refine .of_continuous_injective_isOpenMap
      (continuous_sigma fun i => (h.isOpenEmbedding i).continuous) ?_
      (isOpenMap_sigma.2 fun i => (h.isOpenEmbedding i).isOpenMap)
    rintro ⟨i, p⟩ ⟨k, q⟩ hpq
    obtain rfl : i = k := by
      by_contra hik
      exact disjoint_left.1 (h.disjoint hik) ⟨p, rfl⟩ ⟨q, hpq.symm⟩
    exact congrArg _ ((h.isOpenEmbedding i).injective hpq)
  let f : (Σ _ : κ, Torus) → SphereThree := fun p => c p.1 (p.2, 0)
  have hf : IsEmbedding f := by
    refine (Continuous.isClosedEmbedding (continuous_sigma fun i =>
      (h.isOpenEmbedding i).continuous.comp (by fun_prop)) fun p q hpq => ?_).isEmbedding
    have := hm.injective (a₁ := ⟨p.1, p.2, 0⟩) (a₂ := ⟨q.1, q.2, 0⟩) hpq
    obtain ⟨i, x⟩ := p
    obtain ⟨k, y⟩ := q
    simp only [Sigma.mk.injEq] at this
    obtain ⟨rfl, h2⟩ := this
    simpa using h2
  let E : (Σ _ : κ, Torus) ≃ₜ range f := hf.toHomeomorph
  let C : TwoSidedCut SphereThree :=
    { surface := range f
      collar := fun p => m (Homeomorph.sigmaProdDistrib (E.symm p.1, p.2))
      isCompact := isCompact_range hf.continuous
      isOpenEmbedding := hm.comp (Homeomorph.sigmaProdDistrib.isOpenEmbedding.comp
        (E.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
      collar_zero := fun s => congrArg Subtype.val (E.apply_symm_apply s) }
  -- a closed curve on the surface runs on one of the tori
  have lift (γ : C(Circle, range f)) (hγ : ¬ γ.Nullhomotopic) : ∃ (i : κ) (γ' : C(Circle, Torus)),
      ¬ γ'.Nullhomotopic ∧ ∀ z, (γ z : SphereThree) = c i (γ' z, 0) := by
    obtain ⟨i, g, hg, hgE⟩ := (E.symm.continuous.comp γ.continuous).exists_lift_sigma
    have hEγ : ∀ z, γ z = E ⟨i, g z⟩ := fun z => by
      rw [← E.symm_apply_eq]
      exact congrFun hgE z
    refine ⟨i, ⟨g, hg⟩, fun h0 => hγ ?_, fun z => congrArg Subtype.val (hEγ z)⟩
    have h1 := h0.comp_right (⟨fun y => E ⟨i, y⟩, E.continuous.comp continuous_sigmaMk⟩ :
      C(Torus, range f))
    convert h1 using 1
    exact ContinuousMap.ext hEγ
  have hside : ∀ i y, c i (y, 0) ∈ ⋃ k, V k := fun i y =>
    mem_iUnion.2 ⟨i, (h.mem_side_iff i _).2 le_rfl⟩
  have hsub : range f ⊆ (⋃ i, V i) ∩ closure U := by
    rintro _ ⟨p, rfl⟩
    exact ⟨hside _ _, (h.mem_closure_iff _ _).2 le_rfl⟩
  have hinj := CyclicSurgery.injective_map_of_sides (X := SphereThree) (fun x O hO => by
      obtain ⟨N, hN, hxN, hNO, hs⟩ := ChartedSpace.exists_simplyConnectedSpace_subset
        (EuclideanSpace ℝ (Fin 3)) (isOpen_interior (s := O)) (mem_interior_iff_mem_nhds.2 hO)
      exact ⟨N, hN, hxN, hNO.trans interior_subset, hs⟩) C
    (isClosed_iUnion_of_finite h.isClosed_side) (isClosed_closure (s := U)) ?_ hsub ?_ ?_ ?_ ?_ ?_
  · -- the 3-sphere is simply connected, the tori are not
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨i⟩ := ‹Nonempty κ›
    let γ : C(Circle, range f) :=
      ⟨fun z => E ⟨i, z, 1⟩, E.continuous.comp (continuous_sigmaMk.comp (by fun_prop))⟩
    let r : C(range f, Circle) := ⟨fun y => (E.symm y).2.1,
      continuous_fst.comp ((continuous_sigma fun _ => continuous_id).comp E.symm.continuous)⟩
    have h1 := ((TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).1 hinj γ
      (Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace _)).comp_right r
    have h2 : r.comp γ = ContinuousMap.id Circle := ContinuousMap.ext fun z => by simp [r, γ]
    rw [h2, ← Circle.degree_eq_zero_iff_nullhomotopic, Circle.degree_id] at h1
    exact one_ne_zero h1
  · refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => subset_closure ?_
    rwa [← h.compl_iUnion_side]
  · rintro x ⟨hx, hxU⟩
    rcases h.mem_closure.1 hxU with h1 | ⟨i, y, rfl⟩
    · rw [← h.compl_iUnion_side] at h1
      exact (h1 hx).elim
    · exact ⟨⟨i, y⟩, rfl⟩
  · exact fun s t ht => mem_iUnion.2 ⟨_, (h.mem_side_iff _ _).2 ht⟩
  · exact fun s t ht => (h.mem_closure_iff _ _).2 ht
  · -- the tori are incompressible behind the piece
    refine (TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).2 fun γ hγn =>
      by_contra fun hγ => ?_
    obtain ⟨i, γ', hγ', hγc⟩ := lift γ hγ
    have hiV : ∀ z, c i (z, 0) ∈ V i := fun z => (h.mem_side_iff i _).2 le_rfl
    obtain ⟨r, hr⟩ : ∃ r : C(↥(⋃ k, V k), V i), ∀ x : ↥(⋃ k, V k), (x : SphereThree) ∈ V i →
        (r x : SphereThree) = x := by
      have hcl : IsClopen {x : ↥(⋃ k, V k) | (x : SphereThree) ∈ V i} := by
        refine ⟨(h.isClosed_side i).preimage continuous_subtype_val, isClosed_compl_iff.1 ?_⟩
        convert (isClosed_iUnion_of_finite fun k : {k // k ≠ i} => h.isClosed_side k).preimage
          (continuous_subtype_val (p := (· ∈ ⋃ k, V k))) using 1
        ext ⟨x, hx⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_iUnion, Subtype.exists]
        refine ⟨fun hxi => ⟨k, fun hki => hxi (hki ▸ hk), hk⟩, fun ⟨l, hl, hxl⟩ hxi =>
          disjoint_left.1 (h.disjoint_side hl) hxl hxi⟩
      classical
      have hr (x : ↥(⋃ k, V k)) : (if (x : SphereThree) ∈ V i then ↑x else c i (1, 0)) ∈ V i := by
        split_ifs with hx
        exacts [hx, hiV _]
      exact ⟨⟨fun x => ⟨_, hr x⟩, (continuous_subtype_val.if
        (fun x hx => ((isClopen_iff_frontier_eq_empty.1 hcl).subset hx).elim)
        continuous_const).subtype_mk hr⟩, fun x hx => if_pos hx⟩
    refine hγ' (h.isOuterIncompressible i (V i) (h.isClosed_side i) (h.frontier_side_subset i)
      (h.mem_side_iff i) γ' _ (fun z => ?_) (hγn.comp_right r))
    refine (hr _ ?_).trans (hγc z)
    exact (hγc z).symm ▸ hiV _
  · -- and they are incompressible in the piece, as was assumed
    refine (TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).2 fun γ hγn =>
      by_contra fun hγ => ?_
    obtain ⟨i, γ', hγ', hγc⟩ := lift γ hγ
    obtain ⟨z, hz⟩ := H i γ' _ hγ' hγn
    exact hz (hγc z)

/-- One of the solid tori that fill the rest of the 3-sphere is linked with none of the others. -/
theorem IsRefilled.exists_not_isLinked [Finite κ] [Nonempty κ] {j : C(closure U, SphereThree)}
    {s : κ → Circle × ℂ → SphereThree} (h : IsRefilled L U c j s) (hR : IsRoot L U c V) :
    ∃ i, ∀ k ≠ i, IsLinked (range fun z => s i (z, 0)) (range fun z => s k (z, 0)) →
      ¬ IsLinked (range fun z => s k (z, 0)) (range fun z => s i (z, 0)) := by
  obtain ⟨i, γ, d, hγ, hd, hdc⟩ := hR.exists_compression
  refine ⟨i, fun k hki h1 h2 => hγ ?_⟩
  let C := range fun z => s i (z, 0)
  let D := range fun z => s k (z, 0)
  have hcore : ∀ l x, s l (x, 0) ∉ range j := fun l x hx => by
    rw [h.range_eq] at hx
    exact hx (mem_iUnion.2 ⟨l, _, by simp, rfl⟩)
  have hJ (x : closure U) : j x ∈ (C ∪ D)ᶜ := by
    rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    exacts [hcore i y ⟨x, hy.symm⟩, hcore k y ⟨x, hy.symm⟩]
  let J : C(closure U, ↥(C ∪ D)ᶜ) := ⟨fun x => ⟨j x, hJ x⟩, j.continuous.subtype_mk hJ⟩
  -- the torus is the boundary of the solid torus
  have ha : IsEmbedding fun y : Torus => (c i (y, 0) : SphereThree) :=
    (hR.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have haU (y : Torus) : c i (y, 0) ∈ closure U := (hR.mem_closure_iff i _).2 le_rfl
  have hja : IsEmbedding fun y : Torus => j ⟨c i (y, 0), haU y⟩ :=
    h.isEmbedding.comp (ha.codRestrict _ haU)
  have hb : IsEmbedding fun y : Torus => s i (y.1, (y.2 : ℂ)) :=
    (h.isOpenEmbedding i).isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal)
  have hab : (range fun y : Torus => j ⟨c i (y, 0), haU y⟩) =
      range fun y : Torus => s i (y.1, (y.2 : ℂ)) := by
    rw [h.torus_eq]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy⟩, rfl⟩
      exact ⟨y, congrArg j (Subtype.ext hy)⟩
  let β : Torus ≃ₜ Torus :=
    hja.toHomeomorph.trans ((Homeomorph.setCongr hab).trans hb.toHomeomorph.symm)
  have hβ (y : Torus) : s i ((β y).1, ((β y).2 : ℂ)) = j ⟨c i (y, 0), haU y⟩ :=
    congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hab (hja.toHomeomorph y)))
  have := (nullhomotopic_of_isLinked (h.isOpenEmbedding i) (C := C) (D := D) rfl (fun p _ hp => by
      obtain ⟨y, hy⟩ := hp
      exact disjoint_left.1 (h.disjoint hki) ⟨_, hy⟩ ⟨p, rfl⟩) h1 h2
    ((β : C(Torus, Torus)).comp γ) (J.comp d) (fun z => ?_) (hd.comp_right J)).comp_right
      (β.symm : C(Torus, Torus))
  · convert this using 1
    exact ContinuousMap.ext fun z => (β.symm_apply_apply _).symm
  · exact (congrArg j (Subtype.ext (hdc z))).trans (hβ _).symm

/-- **Several tori about the piece next to the knot.**  If the piece is bounded by more than one
torus, then the knot and the solid tori go to a circle and its meridians. -/
theorem IsRoot.exists_isRefilled_ring [Finite κ] [Nontrivial κ] (h : IsRoot L U c V)
    (hS : Nonempty (SeifertFibration ↥(U \ L))) {f : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (hL : L = range fun z => f (z, 0)) :
    ∃ j s, IsRefilled L U c j s ∧ j '' (Subtype.val ⁻¹' L) = {y | firstCoord y = 0} ∧
      ∀ i, ∃ z, ‖z‖ < 1 ∧ (range fun w => s i (w, 0)) = {y | secondCoord y = z} := by
  obtain ⟨j, s, hj, hst⟩ := h.exists_isRefilled_standard hS hf hL
  obtain ⟨i, hi⟩ := hj.exists_not_isLinked h
  rcases hst with ⟨a, b, hab, ha, hb, -, hs⟩ | hst | ⟨k, hk, -, hs⟩
  · obtain ⟨k, hki⟩ := exists_ne i
    have hd : Disjoint (range fun z => s i (z, 0)) (range fun z => s k (z, 0)) :=
      (hj.disjoint hki.symm).mono (range_subset_iff.2 fun z => mem_range_self _)
        (range_subset_iff.2 fun z => mem_range_self _)
    obtain ⟨p, hp⟩ := hs i
    obtain ⟨q, hq⟩ := hs k
    have := hi k hki
    rw [hp, hq] at this hd
    exact (this (isLinked_linearOrbit hab ha hb hd) (isLinked_linearOrbit hab ha hb hd.symm)).elim
  · exact ⟨j, s, hj, hst⟩
  · rcases eq_or_ne i k with rfl | hik
    · obtain ⟨l, hl⟩ := exists_ne i
      obtain ⟨z, hz, hlz⟩ := hs l hl
      have := hi l hl
      rw [hk, hlz] at this
      exact (this (isLinked_ring_key hz) (isLinked_key_ring hz)).elim
    · obtain ⟨z, hz, hiz⟩ := hs i hik
      have := hi k hik.symm
      rw [hk, hiz] at this
      exact (this (isLinked_key_ring hz) (isLinked_ring_key hz)).elim

end FurtherTheorems.GraphKnot
