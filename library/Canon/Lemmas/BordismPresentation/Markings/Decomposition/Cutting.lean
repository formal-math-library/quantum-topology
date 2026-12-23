/-
Cutting a surface into pairs of pants, and joining two such cuttings along a circle.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.BordismPresentation.Markings.PieceType.SideModel
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.UnionDisc
import Canon.Surface.Curve

/-!
# Cuttings into pairs of pants

A cutting of a surface is a finite family of curves of its planar points with one map of the
standard pair of pants for each piece between them, injective on the interior and on each circle.

## Main definitions

* `BordismPresentation.Markings.PantsCutting`: the curves and the maps.
* `BordismPresentation.Markings.pantsCircle`: the circles of the standard pair of pants.

## Main results

* `BordismPresentation.Markings.nonempty_cutting_of_pants`: a single piece.
* `BordismPresentation.Markings.nonempty_cutting_union`: two surfaces with a common circle.
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold

namespace BordismPresentation.Markings

variable {P : Type*} [TopologicalSpace P]

/-- Curves and maps of the standard pair of pants which cut a surface into pairs of pants. -/
structure PantsCutting (P : Type*) [TopologicalSpace P] where
  /-- The curves. -/
  curves : Set (Set P)
  /-- The maps. -/
  maps : Set (ℂ → P)
  finite_curves : curves.Finite
  isSimpleClosedCurve : ∀ c ∈ curves, IsSimpleClosedCurve c
  pairwise_disjoint : curves.Pairwise Disjoint
  isPlanarAt : ∀ c ∈ curves, ∀ x ∈ c, IsPlanarAt x
  continuousOn : ∀ ψ ∈ maps, ContinuousOn ψ (Planar.holedDisc 2 Planar.pantsHoles)
  injOn : ∀ ψ ∈ maps, InjOn ψ (Planar.openHoledDisc 2 Planar.pantsHoles)
  isOpen_image : ∀ ψ ∈ maps, IsOpen (ψ '' Planar.openHoledDisc 2 Planar.pantsHoles)
  image_subset : ∀ ψ ∈ maps, ψ '' Planar.openHoledDisc 2 Planar.pantsHoles ⊆
    {x | IsPlanarAt x ∧ x ∉ ⋃₀ curves}
  eq_of_inter_nonempty : ∀ ψ ∈ maps, ∀ ψ' ∈ maps,
    ((ψ '' Planar.openHoledDisc 2 Planar.pantsHoles) ∩
      ψ' '' Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty → ψ = ψ'
  cover : ∀ x, IsPlanarAt x → x ∉ ⋃₀ curves →
    ∃ ψ ∈ maps, x ∈ ψ '' Planar.openHoledDisc 2 Planar.pantsHoles
  injOn_circle : ∀ ψ ∈ maps, ∀ C ∈ Planar.circles 2 Planar.pantsHoles, InjOn ψ C
  circle : ∀ ψ ∈ maps, ∀ C ∈ Planar.circles 2 Planar.pantsHoles,
    ψ '' C ∈ curves ∨ ∀ x ∈ ψ '' C, ¬ IsPlanarAt x

/-- A point of the standard pair of pants is planar exactly in its interior. -/
theorem isPlanarAt_pants_iff (p : PantsModel.Pants) :
    IsPlanarAt p ↔ (p : ℂ) ∈ Planar.openHoledDisc 2 Planar.pantsHoles := by
  have h := Set.ext_iff.1 (boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2)
    (S := PantsModel.Pants) finrank_euclideanSpace_fin) p
  rw [PantsModel.boundary_eq, mem_preimage, mem_ofPred_eq, mem_sdiff] at h
  rw [← PantsModel.inner_eq]
  exact ⟨fun hp => by_contra fun hi => h.1 ⟨p.2, hi⟩ hp,
    fun hi => by_contra fun hp => (h.2 hp).2 hi⟩

/-- The circles of the standard pair of pants. -/
def pantsCircle (k : Fin 3) (z : Circle) : PantsModel.Pants :=
  PantsModel.lift (sideModel k z)

/-- A point of a side circle lies in the pair of pants and not in its interior. -/
theorem sideModel_mem (k : Fin 3) (z : Circle) :
    sideModel k z ∈ PantsModel.pants.carrier := by
  rw [PantsModel.carrier_eq]
  exact sideModel_mem_closedPants k ⟨(Circle.norm_coe z).ge, by rw [Circle.norm_coe]; norm_num⟩

/-- The circles of the pair of pants are continuous. -/
theorem continuous_pantsCircle (k : Fin 3) : Continuous (pantsCircle k) :=
  PantsModel.continuousOn_lift.comp_continuous
    ((continuousOn_sideModel k).comp_continuous continuous_subtype_val
      fun z => Circle.coe_ne_zero z) (sideModel_mem k)

/-- The circles of the pair of pants are embedded. -/
theorem injective_pantsCircle (k : Fin 3) : Injective (pantsCircle k) := fun z w h =>
  Subtype.ext (injective_sideModel k
    (PantsModel.injOn_lift (sideModel_mem k z) (sideModel_mem k w) h))

/-- The circles of the pair of pants are disjoint. -/
theorem disjoint_pantsCircle :
    Pairwise fun k l => Disjoint (range (pantsCircle k)) (range (pantsCircle l)) := by
  intro k l hkl
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have hb : ∀ u : Circle, (u : ℂ) ∈ closedBand := fun u =>
    ⟨(Circle.norm_coe u).ge, by rw [Circle.norm_coe]; norm_num⟩
  exact hkl (eq_of_sideModel_eq (hb z) (hb w)
    (PantsModel.injOn_lift (sideModel_mem k z) (sideModel_mem l w) h.symm))

/-- A circle of the pants in the plane is one of them. -/
theorem exists_eq_image_sphere {C : Set ℂ} (hC : C ∈ Planar.circles 2 Planar.pantsHoles) :
    ∃ k, C = range fun z : Circle => sideModel k z := by
  rw [circles_eq_range_sideModel] at hC
  obtain ⟨k, rfl⟩ := hC
  refine ⟨k, ?_⟩
  ext x
  exact ⟨fun ⟨w, hw, e⟩ => ⟨⟨w, by simpa [Submonoid.unitSphere] using hw⟩, e⟩,
    fun ⟨z, e⟩ => ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), e⟩⟩

/-- The circles of the pair of pants are not planar. -/
theorem not_isPlanarAt_pantsCircle (k : Fin 3) (z : Circle) :
    ¬ IsPlanarAt (pantsCircle k z) := by
  rw [isPlanarAt_pants_iff, pantsCircle, PantsModel.val_lift (sideModel_mem k z)]
  intro h
  rw [Planar.mem_openHoledDisc_pants] at h
  fin_cases k
  · have := norm_sideModel_zero (z : ℂ)
    rw [Circle.norm_coe] at this
    simp only [Fin.zero_eta] at h
    linarith [h.1]
  · have := norm_sideModel_one (z : ℂ)
    rw [Circle.norm_coe] at this
    simp only [Fin.mk_one] at h
    linarith [h.2.1]
  · have := norm_sideModel_two (z : ℂ)
    rw [Circle.norm_coe] at this
    simp only [Fin.reduceFinMk] at h
    linarith [h.2.2]

variable [T2Space P]

/-- A map of the pair of pants onto a surface cut along finitely many curves, injective on the
interior and on each circle, is a cutting. -/
theorem nonempty_cutting_of_pants (q : PantsModel.Pants → P) (hq : Continuous q)
    (hqi : InjOn q {p | IsPlanarAt p}) {C : Set (Set P)} (hC : C.Finite)
    (hCc : ∀ c ∈ C, IsSimpleClosedCurve c) (hCd : C.Pairwise Disjoint)
    (hCp : ∀ c ∈ C, ∀ x ∈ c, IsPlanarAt x)
    (himg : q '' {p | IsPlanarAt p} = {x | IsPlanarAt x ∧ x ∉ ⋃₀ C})
    (hcirc : ∀ k, Injective (q ∘ pantsCircle k) ∧
      (range (q ∘ pantsCircle k) ∈ C ∨ ∀ z, ¬ IsPlanarAt (q (pantsCircle k z)))) :
    Nonempty (PantsCutting P) := by
  set ψ : ℂ → P := q ∘ PantsModel.lift with hψ
  have hopen : ψ '' Planar.openHoledDisc 2 Planar.pantsHoles =
      {x | IsPlanarAt x ∧ x ∉ ⋃₀ C} := by
    rw [← himg, hψ, image_comp, ← PantsModel.inner_eq,
      PantsModel.lift_image PantsModel.pants.inner_subset_carrier]
    refine congrArg (q '' ·) ?_
    ext p
    rw [mem_preimage, mem_ofPred_eq, isPlanarAt_pants_iff, PantsModel.inner_eq]
  have hCl : IsClosed (⋃₀ C) := by
    rw [sUnion_eq_biUnion]
    exact hC.isClosed_biUnion fun c hc => by
      obtain ⟨γ, hγ, rfl⟩ := hCc c hc
      exact (isCompact_range hγ.continuous).isClosed
  have hrange : ∀ k, (ψ '' range fun z : Circle => sideModel k z) = range (q ∘ pantsCircle k) :=
    fun k => by rw [← range_comp]; rfl
  refine ⟨{
    curves := C
    maps := {ψ}
    finite_curves := hC
    isSimpleClosedCurve := hCc
    pairwise_disjoint := hCd
    isPlanarAt := hCp
    continuousOn := ?_
    injOn := ?_
    isOpen_image := ?_
    image_subset := ?_
    eq_of_inter_nonempty := fun a ha b hb _ => ha.trans hb.symm
    cover := fun x hx hxC => ⟨ψ, rfl, hopen.symm ▸ ⟨hx, hxC⟩⟩
    injOn_circle := ?_
    circle := ?_ }⟩
  · rintro _ rfl
    rw [← PantsModel.carrier_eq]
    exact hq.comp_continuousOn PantsModel.continuousOn_lift
  · rintro _ rfl z hz w hw h
    rw [← PantsModel.inner_eq] at hz hw
    have hp : ∀ u ∈ PantsModel.pants.inner, IsPlanarAt (PantsModel.lift u) := fun u hu => by
      rw [isPlanarAt_pants_iff, PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hu),
        ← PantsModel.inner_eq]
      exact hu
    exact PantsModel.injOn_lift (PantsModel.pants.inner_subset_carrier hz)
      (PantsModel.pants.inner_subset_carrier hw) (hqi (hp z hz) (hp w hw) h)
  · rintro _ rfl
    rw [hopen]
    exact isOpen_setOf_isPlanarAt.inter hCl.isOpen_compl
  · rintro _ rfl
    exact hopen.subset
  · rintro _ rfl D hD
    obtain ⟨k, rfl⟩ := exists_eq_image_sphere hD
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
    exact congrArg (fun u : Circle => sideModel k u) ((hcirc k).1 h)
  · rintro _ rfl D hD
    obtain ⟨k, rfl⟩ := exists_eq_image_sphere hD
    refine (hcirc k).2.imp (fun h => (hrange k).symm ▸ h) fun h x hx => ?_
    rw [hrange] at hx
    obtain ⟨z, rfl⟩ := hx
    exact h z

/-- Two closed parts of a surface which meet in a circle of boundary points of both, planar in
the surface: their cuttings and the circle give a cutting of the surface. -/
theorem nonempty_cutting_union {A B : Set P} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) {c : Circle → P} (hint : A ∩ B = range c) (hc : Continuous c)
    (hci : Injective c) (hcp : ∀ z, IsPlanarAt (c z))
    (hAc : ∀ x : A, (x : P) ∈ range c → ¬ IsPlanarAt x)
    (hBc : ∀ x : B, (x : P) ∈ range c → ¬ IsPlanarAt x) (cA : PantsCutting A)
    (cB : PantsCutting B) : Nonempty (PantsCutting P) := by
  classical
  let O := Planar.openHoledDisc 2 Planar.pantsHoles
  -- off the other part a point is as in the surface
  have key : ∀ (A B : Set P), IsClosed B → A ∪ B = univ → A ∩ B = range c →
      (∀ x : A, (x : P) ∈ range c → ¬ IsPlanarAt x) → ∀ x : A,
      (IsPlanarAt x ↔ IsPlanarAt (x : P) ∧ (x : P) ∉ range c) := by
    intro A B hB hAB hint hAc x
    by_cases hx : (x : P) ∈ range c
    · exact iff_of_false (hAc x hx) fun h => h.2 hx
    have hxB : (x : P) ∈ Bᶜ := fun h => hx (hint ▸ ⟨x.2, h⟩)
    have hsub : Bᶜ ⊆ A := fun y hy => (hAB.symm.subset (mem_univ y)).resolve_right hy
    have hi : IsOpenEmbedding (inclusion hsub) :=
      ⟨IsEmbedding.inclusion hsub, by
        rw [range_inclusion]
        exact hB.isOpen_compl.preimage continuous_subtype_val⟩
    rw [and_iff_left hx, show x = inclusion hsub ⟨x, hxB⟩ from rfl,
      isPlanarAt_iff_of_isOpenEmbedding hi,
      ← isPlanarAt_iff_of_isOpenEmbedding hB.isOpen_compl.isOpenEmbedding_subtypeVal]
  have kA := key A B hB hAB hint hAc
  have kB := key B A hA (union_comm A B ▸ hAB) (inter_comm A B ▸ hint) hBc
  have hcl : IsClosed (range c) := (isCompact_range hc).isClosed
  have hopen : ∀ {A B : Set P}, IsClosed B → A ∪ B = univ → A ∩ B = range c → ∀ {W : Set A},
      IsOpen W → (∀ x ∈ W, (x : P) ∉ range c) → IsOpen (Subtype.val '' W) := by
    intro A B hB hAB hint W hW hWc
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    rw [show Subtype.val '' (Subtype.val ⁻¹' W' : Set A) = W' ∩ Bᶜ from ?_]
    · exact hW'.inter hB.isOpen_compl
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, fun h => hWc x hx (hint ▸ ⟨x.2, h⟩)⟩
    · rintro ⟨hy, hyB⟩
      exact ⟨⟨y, (hAB.symm.subset (mem_univ y)).resolve_right hyB⟩, hy, rfl⟩
  let C : Set (Set P) := insert (range c)
    ((fun d : Set A => Subtype.val '' d) '' cA.curves ∪ (fun d : Set B => Subtype.val '' d) ''
      cB.curves)
  have hC : ∀ x : A, (x : P) ∈ ⋃₀ C ↔ (x : P) ∈ range c ∨ x ∈ ⋃₀ cA.curves := by
    intro x
    constructor
    · rintro ⟨_, rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨d, hd, Subtype.val_injective.mem_set_image.1 hx⟩
      · obtain ⟨y, -, hy⟩ := hx
        exact Or.inl (hint ▸ ⟨x.2, hy ▸ y.2⟩)
    · rintro (h | ⟨d, hd, hx⟩)
      · exact ⟨_, mem_insert _ _, h⟩
      · exact ⟨_, mem_insert_of_mem _ (Or.inl ⟨d, hd, rfl⟩), mem_image_of_mem _ hx⟩
  have hC' : ∀ x : B, (x : P) ∈ ⋃₀ C ↔ (x : P) ∈ range c ∨ x ∈ ⋃₀ cB.curves := by
    intro x
    constructor
    · rintro ⟨_, rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩, hx⟩
      · exact Or.inl hx
      · obtain ⟨y, -, hy⟩ := hx
        exact Or.inl (hint ▸ ⟨hy ▸ y.2, x.2⟩)
      · exact Or.inr ⟨d, hd, Subtype.val_injective.mem_set_image.1 hx⟩
    · rintro (h | ⟨d, hd, hx⟩)
      · exact ⟨_, mem_insert _ _, h⟩
      · exact ⟨_, mem_insert_of_mem _ (Or.inr ⟨d, hd, rfl⟩), mem_image_of_mem _ hx⟩
  have hAcur : ∀ d ∈ cA.curves, ∀ x ∈ d, IsPlanarAt (x : P) ∧ (x : P) ∉ range c :=
    fun d hd x hx => (kA x).1 (cA.isPlanarAt d hd x hx)
  have hBcur : ∀ d ∈ cB.curves, ∀ x ∈ d, IsPlanarAt (x : P) ∧ (x : P) ∉ range c :=
    fun d hd x hx => (kB x).1 (cB.isPlanarAt d hd x hx)
  refine ⟨{
    curves := C
    maps := (fun ψ : ℂ → A => Subtype.val ∘ ψ) '' cA.maps ∪
      (fun ψ : ℂ → B => Subtype.val ∘ ψ) '' cB.maps
    finite_curves := ((cA.finite_curves.image _).union (cB.finite_curves.image _)).insert _
    isSimpleClosedCurve := ?_
    pairwise_disjoint := ?_
    isPlanarAt := ?_
    continuousOn := ?_
    injOn := ?_
    isOpen_image := ?_
    image_subset := ?_
    eq_of_inter_nonempty := ?_
    cover := ?_
    injOn_circle := ?_
    circle := ?_ }⟩
  · rintro _ (rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨c, (hc.isClosedEmbedding hci).isEmbedding, rfl⟩
    · obtain ⟨γ, hγ, rfl⟩ := cA.isSimpleClosedCurve d hd
      exact ⟨_, IsEmbedding.subtypeVal.comp hγ, range_comp _ _⟩
    · obtain ⟨γ, hγ, rfl⟩ := cB.isSimpleClosedCurve d hd
      exact ⟨_, IsEmbedding.subtypeVal.comp hγ, range_comp _ _⟩
  · refine pairwise_insert_of_symm.2 ⟨?_, ?_⟩
    · rintro _ (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) _ (⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩) hne
      · exact (disjoint_image_iff Subtype.val_injective).2
          (cA.pairwise_disjoint hd hd' fun e => hne (e ▸ rfl))
      · refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
        exact (hAcur d hd x hx).2 (hint ▸ ⟨x.2, hy ▸ y.2⟩)
      · refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
        exact (hBcur d hd x hx).2 (hint ▸ ⟨hy ▸ y.2, x.2⟩)
      · exact (disjoint_image_iff Subtype.val_injective).2
          (cB.pairwise_disjoint hd hd' fun e => hne (e ▸ rfl))
    · rintro _ (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) - <;> refine disjoint_right.2 ?_ <;>
        rintro _ ⟨x, hx, rfl⟩
      exacts [(hAcur d hd x hx).2, (hBcur d hd x hx).2]
  · rintro _ (rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) x hx
    · obtain ⟨z, rfl⟩ := hx
      exact hcp z
    · obtain ⟨y, hy, rfl⟩ := hx
      exact (hAcur d hd y hy).1
    · obtain ⟨y, hy, rfl⟩ := hx
      exact (hBcur d hd y hy).1
  · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩)
    exacts [continuous_subtype_val.comp_continuousOn (cA.continuousOn ψ hψ),
      continuous_subtype_val.comp_continuousOn (cB.continuousOn ψ hψ)]
  · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩)
    exacts [Subtype.val_injective.comp_injOn (cA.injOn ψ hψ),
      Subtype.val_injective.comp_injOn (cB.injOn ψ hψ)]
  · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> rw [image_comp]
    exacts [hopen hB hAB hint (cA.isOpen_image ψ hψ) fun x hx =>
        ((kA x).1 (cA.image_subset ψ hψ hx).1).2,
      hopen hA (union_comm A B ▸ hAB) (inter_comm A B ▸ hint) (cB.isOpen_image ψ hψ) fun x hx =>
        ((kB x).1 (cB.image_subset ψ hψ hx).1).2]
  · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> rw [image_comp] <;> rintro _ ⟨x, hx, rfl⟩
    · obtain ⟨h1, h2⟩ := cA.image_subset ψ hψ hx
      exact ⟨((kA x).1 h1).1, fun h => ((hC x).1 h).elim ((kA x).1 h1).2 h2⟩
    · obtain ⟨h1, h2⟩ := cB.image_subset ψ hψ hx
      exact ⟨((kB x).1 h1).1, fun h => ((hC' x).1 h).elim ((kB x).1 h1).2 h2⟩
  · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) _ (⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩) <;>
      rw [image_comp, image_comp] <;> rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, e⟩
    · rw [cA.eq_of_inter_nonempty ψ hψ χ hχ ⟨x, hx, Subtype.val_injective e ▸ hy⟩]
    · exact absurd (hint ▸ ⟨x.2, e ▸ y.2⟩) ((kA x).1 (cA.image_subset ψ hψ hx).1).2
    · exact absurd (hint ▸ ⟨e ▸ y.2, x.2⟩) ((kB x).1 (cB.image_subset ψ hψ hx).1).2
    · rw [cB.eq_of_inter_nonempty ψ hψ χ hχ ⟨x, hx, Subtype.val_injective e ▸ hy⟩]
  · intro x hx hxC
    have hxc : x ∉ range c := fun h => hxC ⟨_, mem_insert _ _, h⟩
    rcases hAB.symm.subset (mem_univ x) with h | h
    · obtain ⟨ψ, hψ, w, hw, hwx⟩ := cA.cover ⟨x, h⟩ ((kA _).2 ⟨hx, hxc⟩)
        fun h' => hxC ((hC ⟨x, h⟩).2 (Or.inr h'))
      exact ⟨_, Or.inl ⟨ψ, hψ, rfl⟩, w, hw, congrArg Subtype.val hwx⟩
    · obtain ⟨ψ, hψ, w, hw, hwx⟩ := cB.cover ⟨x, h⟩ ((kB _).2 ⟨hx, hxc⟩)
        fun h' => hxC ((hC' ⟨x, h⟩).2 (Or.inr h'))
      exact ⟨_, Or.inr ⟨ψ, hψ, rfl⟩, w, hw, congrArg Subtype.val hwx⟩
  · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) D hD
    exacts [Subtype.val_injective.comp_injOn (cA.injOn_circle ψ hψ D hD),
      Subtype.val_injective.comp_injOn (cB.injOn_circle ψ hψ D hD)]
  · -- a boundary circle of a part is the new curve or a boundary circle of the surface
    have step : ∀ {A : Set P}, (∀ x : A, (IsPlanarAt x ↔ IsPlanarAt (x : P) ∧ (x : P) ∉ range c)) →
        ∀ {ψ : ℂ → A} {D : Set ℂ}, IsPreconnected D → InjOn ψ D → ContinuousOn ψ D →
        (∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = D) →
        (∀ x ∈ ψ '' D, ¬ IsPlanarAt x) →
        (Subtype.val ∘ ψ) '' D ∈ C ∨ ∀ y ∈ (Subtype.val ∘ ψ) '' D, ¬ IsPlanarAt y := by
      rintro A k ψ D hDc hDi hψc ⟨γ, hγ, hγi, rfl⟩ hnp
      have hδc : Continuous fun z => (ψ (γ z) : P) :=
        continuous_subtype_val.comp (hψc.comp_continuous hγ mem_range_self)
      by_cases hsub : (Subtype.val ∘ ψ) '' range γ ⊆ range c
      · refine Or.inl (mem_insert_iff.2 (Or.inl ?_))
        rw [← range_comp] at hsub ⊢
        exact range_eq_of_subset hc hci hδc
          (fun z w h => hγi (hDi (mem_range_self z) (mem_range_self w) (Subtype.val_injective h)))
          hsub
      · refine Or.inr ?_
        have hsub2 : (Subtype.val ∘ ψ) '' range γ ⊆ range c ∪ {y | ¬ IsPlanarAt y} := by
          rintro _ ⟨w, hw, rfl⟩
          refine or_iff_not_imp_left.2 fun h hp => hnp _ (mem_image_of_mem ψ hw) ((k _).2 ⟨hp, h⟩)
        have hd : range c ∩ {y | ¬ IsPlanarAt y} = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_range, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨⟨z, rfl⟩, h⟩
          exact h (hcp z)
        have hconn : IsPreconnected ((Subtype.val ∘ ψ) '' range γ) :=
          hDc.image _ (continuous_subtype_val.comp_continuousOn hψc)
        refine fun y hy => ((isPreconnected_iff_subset_of_disjoint_closed.1 hconn) _ _ hcl
          (show IsClosed {y : P | ¬ IsPlanarAt y} from isOpen_setOf_isPlanarAt.isClosed_compl)
          hsub2 (by rw [hd, inter_empty])
          |>.resolve_left hsub) hy
    have hcirc : ∀ D ∈ Planar.circles 2 Planar.pantsHoles,
        ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = D := fun D hD => by
      obtain ⟨k, rfl⟩ := exists_eq_image_sphere hD
      exact ⟨_, (continuousOn_sideModel k).comp_continuous continuous_subtype_val
        fun z => Circle.coe_ne_zero z, (injective_sideModel k).comp Subtype.val_injective, rfl⟩
    have hsubD : ∀ D ∈ Planar.circles 2 Planar.pantsHoles,
        D ⊆ Planar.holedDisc 2 Planar.pantsHoles := fun D hD => by
      obtain ⟨k, rfl⟩ := exists_eq_image_sphere hD
      rintro _ ⟨z, rfl⟩
      exact PantsModel.carrier_eq ▸ sideModel_mem k z
    have hpre : ∀ D ∈ Planar.circles 2 Planar.pantsHoles, IsPreconnected D := fun D hD => by
      obtain ⟨γ, hγ, -, rfl⟩ := hcirc D hD
      exact isPreconnected_range hγ
    rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) D hD
    · rcases cA.circle ψ hψ D hD with h | h
      · exact Or.inl (mem_insert_of_mem _ (Or.inl ⟨_, h, (image_comp _ _ _).symm⟩))
      · exact step kA (hpre D hD) (cA.injOn_circle ψ hψ D hD)
          ((cA.continuousOn ψ hψ).mono (hsubD D hD)) (hcirc D hD) h
    · rcases cB.circle ψ hψ D hD with h | h
      · exact Or.inl (mem_insert_of_mem _ (Or.inr ⟨_, h, (image_comp _ _ _).symm⟩))
      · exact step kB (hpre D hD) (cB.injOn_circle ψ hψ D hD)
          ((cB.continuousOn ψ hψ).mono (hsubD D hD)) (hcirc D hD) h

end BordismPresentation.Markings
