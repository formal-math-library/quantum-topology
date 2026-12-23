/-
Local relations between surfaces in the holes of a picture.
-/
import Canon.BarNatan.Bracket.EmbeddedCob3Local
import Canon.BarNatan.PlanarAlgebra.Placing
import Canon.Lemmas.BarNatan.ArcDrawing.HoleCylinder
import Canon.Lemmas.BarNatan.PlanarRelations
import Canon.Lemmas.BarNatan.Underlying.Stack

/-!
# Local relations in the holes of a picture

The open cylinder is placed over a hole of a picture by a smooth embedding. So a closed component of
a surface in a hole is a closed component of the placed surface, and a window of the open cylinder
becomes a window of the larger cylinder. Hence the local relations between surfaces in a hole hold
between the placed surfaces.

## Main definitions and results

* `RefinedNotions.ArcPicture.isWindow_place`: windows.
* `RefinedNotions.ArcPicture.exists_component_surface`: closed components.
* `RefinedNotions.ArcPicture.killsRel_placingl`: the local relations.
-/

open CategoryTheory Set Metric Manifold BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions

namespace ArcPicture

/-! ### Windows -/

/-- The inverse of `shrink` takes the open unit disc to the open disc of radius `2`. -/
theorem norm_expand_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖expand z‖ < 2 := by
  have h := expand_spec hz.le
  refine h.1.lt_of_ne fun h' => ?_
  have h1 := congrArg norm h.2
  rw [norm_shrink, radialStep_of_ge h'.ge] at h1
  linarith

/-- On the open disc the inverse of `shrink` is smooth, with bijective derivatives. -/
theorem contDiffAt_expand {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ expand z ∧ Function.Bijective (fderiv ℝ expand z) := by
  have hb : ∀ w ∈ ball (0 : ℂ) 2, Function.Bijective (fderiv ℝ shrink w) := fun w hw => by
    have h : Function.Surjective (fderiv ℝ shrink w) := fun v =>
      exists_fderiv_shrink_eq fun h => absurd h (norm_shrink_lt_one (mem_ball_zero_iff.1 hw)).ne
    exact ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℝ shrink w : ℂ →ₗ[ℝ] ℂ))).2 h, h⟩
  have hi := contDiffOn_invFunOn_of_bijective_fderiv isOpen_ball contDiff_shrink.contDiffOn
    (shrink_injOn.mono ball_subset_closedBall) hb
  have hm : ∀ {y : ℂ}, y ∈ ball (0 : ℂ) 1 → expand y ∈ ball (0 : ℂ) 2 ∧ shrink (expand y) = y :=
    fun hy => ⟨mem_ball_zero_iff.2 (norm_expand_lt (mem_ball_zero_iff.1 hy)),
      (expand_spec (mem_ball_zero_iff.1 hy).le).2⟩
  have hz' := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
  have hs : ContDiffAt ℝ ∞ expand z := by
    refine ContDiffOn.contDiffAt (s := ball 0 1) (ContDiffOn.congr (hi.2.mono fun y hy =>
      ⟨_, (hm hy).1, (hm hy).2⟩) fun y hy => ?_) hz'
    have h := Function.invFunOn_pos (f := shrink) (s := ball 0 2) (b := y)
      ⟨_, (hm hy).1, (hm hy).2⟩
    exact shrink_injOn (ball_subset_closedBall (hm hy).1) (ball_subset_closedBall h.1)
      ((hm hy).2.trans h.2.symm)
  refine ⟨hs, ?_⟩
  have h1 := (contDiff_shrink.differentiable (by simp) (expand z)).hasFDerivAt.comp z
    (hs.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (shrink ∘ expand) (ContinuousLinearMap.id ℝ ℂ) z := by
    refine (hasFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hz'] with y hy using (hm hy).2
  have h : Function.Injective (fderiv ℝ expand z) := fun u v huv => by
    have h4 := congrArg (fderiv ℝ shrink (expand z)) huv
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1.unique h2] at h4
  exact ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ expand z : ℂ →ₗ[ℝ] ℂ))).1 h⟩

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p) {i : Fin d}

/-- The open cylinder is placed into itself. -/
theorem place_mem {q : ℂ × ℝ} (hq : q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    P.place i q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  ⟨mem_ball_zero_iff.2 (P.norm_hole_lt_one i (by
    linarith [norm_expand_lt (mem_ball_zero_iff.1 hq.1)])), hq.2⟩

/-- Windows of the open cylinder are placed into the holes. -/
theorem isWindow_place {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (interior solidCylinder) e) :
    IsWindow (interior solidCylinder) (P.place i ∘ e) := by
  have hm : ∀ q, e q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q => by
    rw [← ComparisonTheorems.WehrliEmbedded.interior_solidCylinder]
    exact he.range_subset (mem_range_self q)
  have hu := fun q => contDiffAt_expand (mem_ball_zero_iff.1 (hm q).1)
  have hu' : ContDiff ℝ ∞ fun q => expand (e q).1 := contDiff_iff_contDiffAt.2 fun q =>
    (hu q).1.comp q (contDiff_fst.comp he.contDiff).contDiffAt
  have hw := P.isWindow_hole i
  refine ⟨hw.contDiff.comp (hu'.prodMk (contDiff_snd.comp he.contDiff)), fun q q' h => ?_,
    fun q => ?_, ?_⟩
  · have hs := fun q => prod_mono ball_subset_closedBall Ioo_subset_Icc_self (hm q)
    exact he.injective (P.injOn_place i (hs q) (hs q') h)
  · have h1 := ((hu q).1.differentiableAt (by simp)).hasFDerivAt.prodMap (e q)
      (hasFDerivAt_id (e q).2)
    have h2 := (hw.contDiff.differentiable (by simp) _).hasFDerivAt.comp q
      (h1.comp q (he.contDiff.differentiable (by simp) q).hasFDerivAt)
    have h3 : fderiv ℝ (P.place i ∘ e) q = _ := h2.fderiv
    rw [h3]
    exact (hw.bijective_fderiv _).comp
      (((hu q).2.prodMap Function.bijective_id).comp (he.bijective_fderiv q))
  · rintro _ ⟨q, rfl⟩
    rw [ComparisonTheorems.WehrliEmbedded.interior_solidCylinder]
    exact P.place_mem (hm q)

/-! ### Components -/

variable {C E : Fin d → Set (ℂ × ℝ)} {D K : Set (ℂ × ℝ)}

/-- The part of the placed surface over the interior of a hole. -/
theorem place_mem_surface_iff (hC : ∀ j, C j ⊆ solidCylinder) {q : ℂ × ℝ}
    (hq : q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) : P.place i q ∈ P.surface C ↔ q ∈ C i := by
  have hq' : q ∈ solidCylinder := prod_mono ball_subset_closedBall Ioo_subset_Icc_self hq
  rw [P.surface_eq hC]
  refine ⟨fun h => ?_, fun h => Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩)⟩
  rcases h with h | h
  · obtain ⟨j, hj⟩ := P.exists_eq_of_place_mem_strands hq' h.1
    have h1 := mem_ball_zero_iff.1 hq.1
    rw [congrArg Prod.fst hj, norm_markedPoint] at h1
    exact absurd h1 (lt_irrefl _)
  · obtain ⟨j, x, hx, h⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := P.eq_of_place_eq (hC j hx) hq' h
    exact hx

/-- **A part of a surface in a hole is left out.** -/
theorem surface_sdiff (hC : ∀ j, C j ⊆ solidCylinder) (hK : K ⊆ ball 0 1 ×ˢ Ioo 0 1)
    (hi : E i = C i \ K) (hj : ∀ j ≠ i, E j = C j) :
    P.surface E = P.surface C \ P.place i '' K := by
  have hE : ∀ j, E j ⊆ C j := fun j => by
    rcases eq_or_ne j i with rfl | h
    exacts [hi.trans_subset sdiff_subset, (hj j h).subset]
  ext q
  constructor
  · intro h
    have hq : q ∈ P.surface C := by
      rw [P.surface_eq fun j => (hE j).trans (hC j)] at h
      rw [P.surface_eq hC]
      exact h.imp_right (iUnion_mono (fun j => image_mono (hE j)) ·)
    refine ⟨hq, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have h1 := (P.place_mem_surface_iff (fun j => (hE j).trans (hC j)) (hK hx)).1 h
    rw [hi] at h1
    exact h1.2 hx
  · rintro ⟨h, hn⟩
    rw [P.surface_eq hC] at h
    rw [P.surface_eq fun j => (hE j).trans (hC j)]
    refine h.imp_right fun h => ?_
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 h
    refine mem_iUnion.2 ⟨j, x, ?_, rfl⟩
    rcases eq_or_ne j i with rfl | h
    · exact hi ▸ ⟨hx, fun hxK => hn (mem_image_of_mem _ hxK)⟩
    · exact hj j h ▸ hx

variable {S S' : Fin d → Set ℂ} {x : ℂ × ℝ}

/-- **A closed component of a surface in a hole** is a closed component of the placed surface. -/
theorem connectedComponentIn_surface
    (hC : ∀ j, IsCobordism (range (markedPoint (ks j))) (S' j) (S j) (C j)) (hx : x ∈ C i)
    (hK : connectedComponentIn (C i) x ⊆ ball 0 1 ×ˢ Ioo 0 1) :
    connectedComponentIn (P.surface C) (P.place i x) =
      P.place i '' connectedComponentIn (C i) x := by
  have hs := fun j => (hC j).2.2.2.1
  have hc := fun j => (hC j).2.2.1
  have := locallyConnectedSpace_of_isCobordism (hC i)
  set K := connectedComponentIn (C i) x with hKdef
  have hKp : K ∈ pieces (C i) := ⟨x, hx, rfl⟩
  have hKC : K ⊆ C i := subset_of_mem_pieces hKp
  have h1 := P.surface_sdiff hs hK (Function.update_self i (C i \ K) C) fun j hj =>
    Function.update_of_ne hj _ _
  have h2 : IsClosed (P.surface C \ P.place i '' K) := by
    rw [← h1]
    refine (P.isCompact_surface (fun j => ?_) fun j => ?_).isClosed <;>
      rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact sdiff_subset.trans (hs j)
    · rw [Function.update_of_ne hj]
      exact hs j
    · rw [Function.update_self]
      exact isClosed_sdiff_of_mem_pieces (hc j).isClosed hKp
    · rw [Function.update_of_ne hj]
      exact (hc j).isClosed
  have hcont := (P.continuousOn_place i).mono (hKC.trans (hs i))
  have h3 : IsCompact (P.place i '' K) := ((hc i).of_isClosed_subset (isClosed_of_mem_pieces
    (hc i).isClosed hKp) hKC).image_of_continuousOn hcont
  have hm : P.place i x ∈ P.place i '' K := mem_image_of_mem _ (mem_connectedComponentIn hx)
  have hsub : P.place i '' K ⊆ P.surface C := by
    rw [P.surface_eq hs]
    exact (image_mono hKC).trans ((subset_iUnion (fun j => P.place j '' C j) i).trans
      subset_union_right)
  rw [← union_sdiff_cancel hsub, connectedComponentIn_union_left h3.isClosed h2
    disjoint_sdiff_right hm]
  exact (isPreconnected_connectedComponentIn.image _ hcont).connectedComponentIn hm

/-- A closed component of the surface in one of the holes may be left out before or after the
placing. -/
theorem exists_component_surface (hC : ∀ j, IsCobordism (range (markedPoint (ks j))) (S' j) (S j)
      (Function.update C i D j)) (hx : x ∈ D)
    (hK : connectedComponentIn D x ⊆ ball 0 1 ×ˢ Ioo 0 1) :
    ∃ y ∈ P.surface (Function.update C i D),
      connectedComponentIn (P.surface (Function.update C i D)) y ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧
      Nonempty (connectedComponentIn (P.surface (Function.update C i D)) y ≃ₜ
        connectedComponentIn D x) ∧
      P.surface (Function.update C i (D \ connectedComponentIn D x)) =
        P.surface (Function.update C i D) \
          connectedComponentIn (P.surface (Function.update C i D)) y := by
  have hD : Function.update C i D i = D := Function.update_self i D C
  have hxm := hK (mem_connectedComponentIn hx)
  have h := P.connectedComponentIn_surface hC (i := i) (x := x) (by rwa [hD]) (by rwa [hD])
  rw [hD] at h
  obtain ⟨f⟩ := P.nonempty_homeomorph_place i (hK.trans
    (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
  refine ⟨P.place i x, (P.place_mem_surface_iff (fun j => (hC j).2.2.2.1) hxm).2 (by rwa [hD]), ?_⟩
  rw [h]
  refine ⟨image_subset_iff.2 fun q hq => P.place_mem (hK hq), ⟨f.symm⟩,
    P.surface_sdiff (fun j => (hC j).2.2.2.1) hK (by simp) fun j hj => by simp [hj]⟩

/-! ### The local relations -/

/-- Placing into the holes, modulo the local relations. -/
def placingl : (∀ i, EmbeddedCob3 (range (markedPoint (ks i)))) ⥤ EmbeddedCob3l (range p) :=
  P.placing ⋙ Free.embedding ℤ (EmbeddedCob3 (range p)) ⋙ EmbeddedCob3l.quotient (range p)

section Slot

variable {S S' : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))}

/-- One of several surfaces is replaced. -/
theorem isCobordism_update (hC : ∀ i, IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) (C i))
    (hv : ∀ i, IsVertical (C i)) (hD : IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) D)
    (hDv : IsVertical D) (j : Fin d) :
    IsCobordism (range (markedPoint (ks j))) (EmbeddedCob3.curve (S' j)) (EmbeddedCob3.curve (S j))
      (Function.update C i D j) ∧ IsVertical (Function.update C i D j) := by
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact ⟨hD, hDv⟩
  · rw [Function.update_of_ne hj]
    exact ⟨hC j, hv j⟩

/-- A surface placed into one of the holes, in terms of the multilinear extension. -/
theorem slotSum_placingl (hC : ∀ i, IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) (C i))
    (hv : ∀ i, IsVertical (C i)) (hD : IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) D)
    (hDv : IsVertical D) :
    slotSum P.placingl i (fun i => homMk (C i) (hC i) (hv i)) (freeMk (homMk D hD hDv)) =
      EmbeddedCob3l.homMk (P.placeMk (fun j => (isCobordism_update hC hv hD hDv j).1)
        fun j => (isCobordism_update hC hv hD hDv j).2) := by
  refine (slotSum_map P.placingl i _ _).trans ?_
  have h : Function.update (fun i => homMk (C i) (hC i) (hv i)) i (homMk D hD hDv) =
      fun j => (homMk (Function.update C i D j) (isCobordism_update hC hv hD hDv j).1
        (isCobordism_update hC hv hD hDv j).2 : S j ⟶ S' j) := funext fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact congrArg (Quotient.mk _) (Subtype.ext (Function.update_self j D C).symm)
    · rw [Function.update_of_ne hj]
      exact congrArg (Quotient.mk _) (Subtype.ext (Function.update_of_ne hj ..).symm)
  rw [h]
  exact congrArg EmbeddedCob3l.homMk (P.placeMap_homMk _ _)

/-- **The local relations in a hole** hold in the whole cylinder. -/
theorem slotSum_placingl_eq (hC : ∀ i, IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) (C i))
    (hv : ∀ i, IsVertical (C i)) {x x' : freeOf (S i) ⟶ freeOf (S' i)}
    (hx : sphereRel x x' ∨ EmbeddedCob3.torusRel x x' ∨ EmbeddedCob3.fourTubeRel x x') :
    slotSum P.placingl i (fun i => homMk (C i) (hC i) (hv i)) (x - x') = 0 := by
  set F : (freeOf (S i) ⟶ freeOf (S' i)) →+ (P.placingl.obj S ⟶ P.placingl.obj S') :=
    AddMonoidHom.mk' (slotSum P.placingl i fun i => homMk (C i) (hC i) (hv i))
      (slotSum_add P.placingl i _)
  suffices h : x - x' ∈ F.ker from h
  rcases hx with hx | hx | hx <;> refine (AddSubgroup.closure_le _).2 ?_ hx
  · rintro _ ⟨D, hD, hDv, ⟨x, hxD, hK, ⟨e⟩⟩, rfl⟩
    obtain ⟨y, hy, hyK, ⟨f⟩, -⟩ := P.exists_component_surface
      (fun j => (isCobordism_update hC hv hD hDv j).1) hxD hK
    refine (P.slotSum_placingl hC hv hD hDv).trans
      ((EmbeddedCob3l.quotient_map_eq (Or.inl ?_)).trans ((EmbeddedCob3l.quotient _).map_zero _ _))
    exact AddSubgroup.subset_closure ⟨_, _, _, ⟨y, hy, hyK, ⟨f.trans e⟩⟩, sub_zero _⟩
  · rintro _ ⟨D, x, hD, hDv, hD', hDv', hK, ⟨e⟩, rfl⟩
    have h' := isCobordism_update hC hv hD' hDv'
    obtain ⟨y, hy, hyK, ⟨f⟩, hyD⟩ := P.exists_component_surface
      (fun j => (isCobordism_update hC hv hD hDv j).1)
      (connectedComponentIn_nonempty_iff.1 ⟨_, (e.symm 0).2⟩) hK
    have h1 := P.isCobordism_surface fun j => (h' j).1
    have h2 := P.isVertical_surface (fun j => (h' j).1.2.2.2.1) fun j => (h' j).2
    rw [hyD] at h1 h2
    refine (map_sub F _ _).trans (sub_eq_zero.2 (((P.slotSum_placingl hC hv hD hDv).trans
      (((EmbeddedCob3l.quotient_map_eq (x' := (2 : ℤ) • freeMk (homMk _ h1 h2))
        (Or.inr (Or.inl ?_))).trans (EmbeddedCob3l.quotient _).map_zsmul).trans
          (congrArg ((2 : ℤ) • ·) ((P.slotSum_placingl hC hv hD' hDv').trans ?_).symm))).trans
            (map_zsmul F 2 _).symm))
    · exact AddSubgroup.subset_closure ⟨_, _, _, _, h1, h2, hyK, ⟨f.trans e⟩, rfl⟩
    · exact congrArg EmbeddedCob3l.homMk (congrArg (Quotient.mk _) (Subtype.ext hyD))
  · rintro _ ⟨D, e, hD, hDv, ⟨he1, he2, he3, he4⟩, heD, heD', rfl⟩
    have h := fun k => isCobordism_update hC hv (hD k) (hDv k)
    have hs := fun k => P.slotSum_placingl hC hv (hD k) (hDv k)
    have hK : ∀ q, e q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q => by
      rw [← ComparisonTheorems.WehrliEmbedded.interior_solidCylinder]
      exact he4 (mem_range_self q)
    have hw := P.isWindow_place (i := i) ⟨he1, he2, he3, he4⟩
    have h1 := fun k => P.isCobordism_surface fun j => (h k j).1
    have h2 := fun k => P.isVertical_surface (fun j => (h k j).1.2.2.2.1) fun j => (h k j).2
    have key : EmbeddedCob3l.homMk (homMk (S := P.placeObj S) (S' := P.placeObj S') _
          (h1 0) (h2 0)) + EmbeddedCob3l.homMk (homMk _ (h1 2) (h2 2)) =
        EmbeddedCob3l.homMk (homMk _ (h1 1) (h2 1)) +
          EmbeddedCob3l.homMk (homMk _ (h1 3) (h2 3)) := by
      refine ((EmbeddedCob3l.quotient _).map_add.symm.trans (EmbeddedCob3l.quotient_map_eq
        (Or.inr (Or.inr ?_)))).trans (EmbeddedCob3l.quotient _).map_add
      refine AddSubgroup.subset_closure ⟨fun k => P.surface (Function.update C i (D k)),
        P.place i ∘ e, h1, h2, ⟨hw.contDiff, hw.injective, hw.bijective_fderiv, hw.range_subset⟩,
        fun k q hq => ?_, fun k => ?_, rfl⟩
      · refine (P.place_mem_surface_iff (fun j => (h k j).1.2.2.2.1) (hK _)).trans ?_
        rw [Function.update_self]
        exact heD k q hq
      · have hk := fun k => P.surface_sdiff (i := i) (K := e '' closedBall 0 4)
          (E := Function.update C i (D k \ e '' closedBall 0 4)) (fun j => (h k j).1.2.2.2.1)
          (image_subset_iff.2 fun q _ => hK q) (by simp) fun j hj => by simp [hj]
        rw [image_comp, ← hk, ← hk, heD' k]
    exact (map_sub F _ _).trans (sub_eq_zero.2 (((map_add F _ _).trans
      ((congrArg₂ (· + ·) (hs 0) (hs 2)).trans key)).trans
        ((map_add F _ _).trans (congrArg₂ (· + ·) (hs 1) (hs 3))).symm))

end Slot

/-- **Placing into the holes respects the local relations**, also between formal combinations and
inside of stacks. -/
theorem killsRel_placingl :
    KillsRel (fun i => EmbeddedCob3.localRel (range (markedPoint (ks i)))) P.placingl := by
  refine killsRel_of_gen _ (fun i (S S' : EmbeddedCob3 (range (markedPoint (ks i)))) =>
    {z : freeOf S ⟶ freeOf S' | ∃ x x' : freeOf S ⟶ freeOf S',
      (sphereRel x x' ∨ EmbeddedCob3.torusRel x x' ∨ EmbeddedCob3.fourTubeRel x x') ∧ z = x - x'})
    (fun i X Y f g => ?_) _ ?_
  · have h : {y | ∃ (S S' : EmbeddedCob3 (range (markedPoint (ks i)))) (a : X ⟶ freeOf S)
        (x x' : freeOf S ⟶ freeOf S') (b : freeOf S' ⟶ Y), (sphereRel x x' ∨
          EmbeddedCob3.torusRel x x' ∨ EmbeddedCob3.fourTubeRel x x') ∧ y = a ≫ (x - x') ≫ b} =
        {y | ∃ (X' Y' : Free ℤ (EmbeddedCob3 (range (markedPoint (ks i))))) (a : X ⟶ X')
          (x : X' ⟶ Y') (b : Y' ⟶ Y), (∃ x₁ x₂ : freeOf X' ⟶ freeOf Y', (sphereRel x₁ x₂ ∨
            EmbeddedCob3.torusRel x₁ x₂ ∨ EmbeddedCob3.fourTubeRel x₁ x₂) ∧ x = x₁ - x₂) ∧
            y = a ≫ x ≫ b} := by
      ext y
      constructor
      · rintro ⟨S, S', a, x, x', b, hx, rfl⟩
        exact ⟨freeOf S, freeOf S', a, x - x', b, ⟨x, x', hx, rfl⟩, rfl⟩
      · rintro ⟨S, S', a, _, b, ⟨x, x', hx, rfl⟩, rfl⟩
        exact ⟨S, S', a, x, x', b, hx, rfl⟩
    unfold EmbeddedCob3.localRel idealRel
    rw [h]
    rfl
  · rintro i S S' c _ ⟨x, x', hx, rfl⟩
    obtain ⟨C, hC, hv, rfl⟩ := exists_eq_homMk c
    exact P.slotSum_placingl_eq hC hv hx

end ArcPicture

end RefinedNotions
