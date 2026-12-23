/-
Two world sheets cut along the same circle are isomorphic.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces

/-!
# Uniqueness of cut world sheets

Two sheets cut along the same circle, with the same fields, are identified by the map that
respects the rest and the caps; it is an isomorphism of world sheets.

## Main results

* `DefectTQFT.FRS.CircleCut.exists_iso`: the isomorphism.
-/

open CategoryTheory Set Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- If `g` carries the points of a local parametrisation to those of another one, its differential
carries the differential of the one to that of the other. -/
theorem mfderiv_comp_eq_of_eventuallyEq {E H M N P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
    [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {j : M → N} {j' : M → P}
    {g : N → P} {x : M} {y : N} (hy : j x = y) (hj : MDifferentiableAt I (𝓡∂ 2) j x)
    (hg : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g y) (h : g ∘ j =ᶠ[𝓝 x] j') (v : TangentSpace I x) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) g y (mfderiv I (𝓡∂ 2) j x v) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv I (𝓡∂ 2) j' x v := by
  subst hy
  rw [← h.mfderiv_eq]
  exact (mfderiv_comp_apply x hg hj v).symm

/-- A germ that is a positive multiple of the image of a vector goes to one that is a positive
multiple of the image of that vector in the other space. -/
theorem exists_pos_smul_germ {N P : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] {g : N → P} {y₀ y : N} {z : P}
    {vec : TangentSpace (𝓡∂ 2) y} {vec' : TangentSpace (𝓡∂ 2) z} {a a' : EuclideanSpace ℝ (Fin 2)}
    (hy : y = y₀) (h : ∃ c > (0 : ℝ), tangentCoord vec = c • a)
    (h' : ∃ c > (0 : ℝ), tangentCoord vec' = c • a')
    (hga : (mfderiv (𝓡∂ 2) (𝓡∂ 2) g y₀ a : EuclideanSpace ℝ (Fin 2)) = a') :
    ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) g y vec) = c • tangentCoord vec' := by
  subst hy
  obtain ⟨c, hc, hcv⟩ := h
  obtain ⟨c', hc', hcv'⟩ := h'
  refine ⟨c / c', div_pos hc hc', ?_⟩
  have e : vec = c • (show TangentSpace (𝓡∂ 2) y from a) := hcv
  rw [hcv', smul_smul, div_mul_cancel₀ c hc'.ne', e]
  exact (map_smul _ c _).trans (congrArg (c • ·) hga)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace CircleCut

/-- **Cut sheets are unique.** -/
theorem exists_iso (hf : IsCircleCollar X f ε) (Y Y' : CircleCut X f ε i j i' j' φ φ') :
    ∃ g : WorldSheet.Iso Y.sheet Y'.sheet,
      (∀ x ∉ f '' equator, g.toDiffeomorph (Y.rest x) = Y'.rest x) ∧
        ∀ b, ∀ p ∈ sphereCap ε b, g.toDiffeomorph (Y.cap b p) = Y'.cap b p := by
  classical
  -- the map of points
  let P := {x // x ∉ f '' equator} ⊕ Σ b, {p // p ∈ sphereCap ε b}
  let q : ∀ Y : CircleCut X f ε i j i' j' φ φ', P → Y.sheet.carrier := fun Y =>
    Sum.elim (fun x => Y.rest x.1) fun z => Y.cap z.1 z.2.1
  have hsurj : ∀ Y : CircleCut X f ε i j i' j' φ φ', Surjective (q Y) := fun Y y => by
    rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
    exacts [⟨Sum.inl ⟨x, hx⟩, e⟩, ⟨Sum.inr ⟨b, p, hp⟩, e⟩]
  have hk : ∀ a c, q Y a = q Y c ↔ q Y' a = q Y' c := by
    rintro (⟨x, hx⟩ | ⟨b, p, hp⟩) (⟨x', hx'⟩ | ⟨b', p', hp'⟩)
    · exact (Y.rest_injOn.eq_iff hx hx').trans (Y'.rest_injOn.eq_iff hx hx').symm
    · exact (Y.overlap x hx b' p' hp').trans (Y'.overlap x hx b' p' hp').symm
    · exact eq_comm.trans (((Y.overlap x' hx' b p hp).trans
        (Y'.overlap x' hx' b p hp).symm).trans eq_comm)
    · constructor <;> intro e
      · obtain ⟨rfl, rfl⟩ := Y.cap_injective b b' p p' hp hp' e
        rfl
      · obtain ⟨rfl, rfl⟩ := Y'.cap_injective b b' p p' hp hp' e
        rfl
  let g : Y.sheet.carrier → Y'.sheet.carrier := fun y => q Y' (surjInv (hsurj Y) y)
  have hgq : ∀ a, g (q Y a) = q Y' a := fun a => (hk _ _).1 (surjInv_eq (hsurj Y) (q Y a))
  have hrest : ∀ x ∉ f '' equator, g (Y.rest x) = Y'.rest x := fun x hx => hgq (Sum.inl ⟨x, hx⟩)
  have hcap : ∀ b, ∀ p ∈ sphereCap ε b, g (Y.cap b p) = Y'.cap b p :=
    fun b p hp => hgq (Sum.inr ⟨b, p, hp⟩)
  have hbij : Bijective g := by
    refine ⟨fun y₁ y₂ e => ?_, fun z => ?_⟩
    · obtain ⟨a₁, rfl⟩ := hsurj Y y₁
      obtain ⟨a₂, rfl⟩ := hsurj Y y₂
      rw [hgq, hgq] at e
      exact (hk _ _).2 e
    · obtain ⟨a, rfl⟩ := hsurj Y' z
      exact ⟨q Y a, hgq a⟩
  -- near the points of the pieces it is the map between the pieces
  have hnr : ∀ x ∉ f '' equator, g ∘ Y.rest =ᶠ[𝓝 x] Y'.rest := fun x hx =>
    Filter.mem_of_superset (hf.isClosed_circle.isOpen_compl.mem_nhds hx) hrest
  have hnc : ∀ b, ∀ p ∈ sphereCap ε b,
      g ∘ Y.cap b ∘ spacePoint =ᶠ[𝓝 (ofSpace p)] Y'.cap b ∘ spacePoint := fun b p hp =>
    (eventually_mem_sphereCap b hp).mono fun y hy => hcap b _ hy
  have hsp : ∀ b, ∀ p ∈ sphereCap ε b, (Y.cap b ∘ spacePoint) (ofSpace p) = Y.cap b p :=
    fun b p hp => congrArg (Y.cap b) (spacePoint_ofSpace hp.1)
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g := fun y => by
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Y.isLocalDiffeomorphAt_rest hf hx) (Y'.isLocalDiffeomorphAt_rest hf hx) (hnr x hx)
    · exact hsp b p hp ▸ Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Y.isLocalDiffeomorphAt_cap b hp) (Y'.isLocalDiffeomorphAt_cap b hp) (hnc b p hp)
  have hd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g y := fun y =>
    (hloc y).mdifferentiableAt (by simp)
  have hdcap : ∀ b, ∀ p ∈ sphereCap ε b, ∀ v : ℝ × ℝ × ℝ,
      p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (Y.cap b p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) p v) :
          EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y'.cap b) p v := fun b p hp v hv => by
    rw [← Y.mfderiv_cap b hp hv, ← Y'.mfderiv_cap b hp hv]
    exact mfderiv_comp_eq_of_eventuallyEq (hsp b p hp)
      ((Y.isLocalDiffeomorphAt_cap b hp).mdifferentiableAt (by simp)) (hd _) (hnc b p hp) _
  have hpres : Y.sheet.orientation.Preserves Y'.sheet.orientation g := fun y => by
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact Manifold.Orientation.PreservesAt.of_comp_right (Y.rest_smooth x hx).2.1
        ((Y'.rest_smooth x hx).2.1.congr_of_eventuallyEq (hnr x hx).symm) (hd _)
        ((Y.rest_smooth x hx).1.mdifferentiableAt (by simp))
    · obtain ⟨v, w, hv, hw, hdet⟩ := exists_det3_pos (show sqLength p = 1 from hp.1)
      refine preservesAt_of_isPositivePair
        ((Y.cap_positive b p hp).2 v w hv hw hdet) ?_
      have h' := (Y'.cap_positive b p hp).2 v w hv hw hdet
      rw [← hcap b p hp] at h'
      convert h' using 1
      exacts [hdcap b p hp v hv, hdcap b p hp w hw]
  have hpole : ∀ b, pole b ∈ sphereCap ε b := fun b => by
    obtain ⟨hε, -⟩ := hf.width
    refine ⟨?_, ?_⟩
    · show _ = (1 : ℝ)
      cases b <;> simp [pole]
    · cases b <;> simp [pole, side] <;> linarith
  -- the insertions
  have hold : ∀ b, X.bulkPt b ∉ f '' equator := hf.bulk_notMem
  have hold' : ∀ b, X.bdryPt b ∉ f '' equator := fun b h => by
    obtain ⟨p, hp, e⟩ := h
    have hint := hf.interior ⟨p, ⟨hp.1, by rw [hp.2, abs_zero]; exact hf.width.1⟩, rfl⟩
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot
      ⟨e ▸ hint, X.bdryPt_boundary b⟩
  let G : Y.sheet.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y'.sheet.carrier :=
    hloc.diffeomorphOfBijective hbij
  refine ⟨{ toDiffeomorph := G
            preserves := hpres
            bulkEquiv := Y.bulkEquiv.symm.trans Y'.bulkEquiv
            map_bulkPt := ?_
            map_bulkVec := ?_
            bulkLeft_eq := ?_
            bulkRight_eq := ?_
            bulkField_eq := ?_
            bdryEquiv := Y.bdryEquiv.symm.trans Y'.bdryEquiv
            map_bdryPt := ?_
            map_bdryVec := ?_
            bdryColour_eq := ?_
            bdrySource_eq := ?_
            bdryTarget_eq := ?_
            bdryField_eq := ?_
            segmentLabel_eq := ?_ }, hrest, hcap⟩
  all_goals first
    | (intro c; obtain ⟨c, rfl⟩ := Y.bulkEquiv.surjective c;
       generalize h : (Y.bulkEquiv.symm.trans Y'.bulkEquiv) (Y.bulkEquiv c) = d;
       rw [Equiv.trans_apply, Equiv.symm_apply_apply] at h; subst h)
    | (intro c; obtain ⟨c, rfl⟩ := Y.bdryEquiv.surjective c;
       generalize h : (Y.bdryEquiv.symm.trans Y'.bdryEquiv) (Y.bdryEquiv c) = d;
       rw [Equiv.trans_apply, Equiv.symm_apply_apply] at h; subst h)
    | skip
  · rcases c with b | b
    · rw [(Y.bulk_old b).1, (Y'.bulk_old b).1]
      exact hrest _ (hold b)
    · rw [(Y.bulk_new b).1, (Y'.bulk_new b).1]
      exact hcap b _ (hpole b)
  · rcases c with b | b
    · exact exists_pos_smul_germ (Y.bulk_old b).1 (Y.bulk_old b).2.1 (Y'.bulk_old b).2.1
        (mfderiv_comp_eq_of_eventuallyEq rfl ((Y.rest_smooth _ (hold b)).1.mdifferentiableAt
          (by simp)) (hd _) (hnr _ (hold b)) _)
    · exact exists_pos_smul_germ (Y.bulk_new b).1 (Y.bulk_new b).2 (Y'.bulk_new b).2
        (hdcap b _ (hpole b) _ (by cases b <;> simp [pole]))
  · rcases c with b | b
    · exact (Y'.bulk_old b).2.2.1.trans (Y.bulk_old b).2.2.1.symm
    · cases b
      exacts [Y'.lower_field.1.trans Y.lower_field.1.symm,
        Y'.upper_field.1.trans Y.upper_field.1.symm]
  · rcases c with b | b
    · exact (Y'.bulk_old b).2.2.2.1.trans (Y.bulk_old b).2.2.2.1.symm
    · cases b
      exacts [Y'.lower_field.2.1.trans Y.lower_field.2.1.symm,
        Y'.upper_field.2.1.trans Y.upper_field.2.1.symm]
  · rcases c with b | b
    · exact (Y'.bulk_old b).2.2.2.2.trans (Y.bulk_old b).2.2.2.2.symm
    · cases b
      exacts [Y'.lower_field.2.2.trans Y.lower_field.2.2.symm,
        Y'.upper_field.2.2.trans Y.upper_field.2.2.symm]
  · rw [(Y.bdry_old c).1, (Y'.bdry_old c).1]
    exact hrest _ (hold' c)
  · exact exists_pos_smul_germ (Y.bdry_old c).1 (Y.bdry_old c).2.1 (Y'.bdry_old c).2.1
      (mfderiv_comp_eq_of_eventuallyEq rfl ((Y.rest_smooth _ (hold' c)).1.mdifferentiableAt
        (by simp)) (hd _) (hnr _ (hold' c)) _)
  · exact (Y'.bdry_old c).2.2.1.trans (Y.bdry_old c).2.2.1.symm
  · exact (Y'.bdry_old c).2.2.2.1.trans (Y.bdry_old c).2.2.2.1.symm
  · exact (Y'.bdry_old c).2.2.2.2.1.trans (Y.bdry_old c).2.2.2.2.1.symm
  · exact (Y'.bdry_old c).2.2.2.2.2.trans (Y.bdry_old c).2.2.2.2.2.symm
  · rintro ⟨y, hyb, hyi⟩ ⟨z, hz⟩ (e : g y = z)
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · have hxb := ((Y.rest_smooth x hx).2.2).1 hyb
      have hxi : x ∉ range X.bdryPt := by
        rintro ⟨c, rfl⟩
        exact hyi ⟨Y.bdryEquiv c, (Y.bdry_old c).1⟩
      exact (Y'.segment_old ⟨x, hxb, hxi⟩ ⟨z, hz⟩ ((hrest x hx).symm.trans e)).trans
        (Y.segment_old ⟨x, hxb, hxi⟩ _ rfl).symm
    · exact absurd hyb fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨(Y.cap_positive b p hp).1, h⟩

end CircleCut

end DefectTQFT.FRS

end
