import Canon.DGGPR.CobordismOperations.Sanity
import Canon.DGGPR.StateSpace.BichromeFunctor.Witnesses.Category
import Canon.DGGPR.StateSpace.Sanity
import Canon.Lemmas.CGP.VanishingPeriod

/-!
# Tests for symmetric monoidal functors on admissible bichrome cobordisms

* Examples: the constant functor; the functor of the state spaces without projective colours, a line
  for the surfaces without points, where the weights count; the diffeomorphism classes.
* Each law is needed: a scalar that counts the weights, products which depend on the Lagrangian
  subspaces and another unit give a functor only when they are trivial.
* Red edges count: the scalar `a` for the cobordisms with red edges and `1` for the others is a
  functor if and only if `a² = a`.
* On the cobordisms without red edges it is a symmetric monoidal functor on decorated cobordisms.
* The notion is that of a braided monoidal functor on the category of admissible bichrome
  cobordisms.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis (GraphCob)
open scoped TensorProduct

universe w' w v u

namespace DGGPR.BichromeFunctorTest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {V : Type w} [Category.{w'} V] [MonoidalCategory V]
  [SymmetricCategory V]

section Scalars

/-- **Scalars**: a scalar for each cobordism is a functor when it is multiplicative for composites
and disjoint unions and one on mapping cylinders. -/
theorem isBichromeTQFT_scalar (x : ∀ S T : DecoratedSurface C, BichromeCobordism i S T → End (𝟙_ V))
    (h1 : ∀ S T f (M : BichromeCobordism i S T), M.IsMappingCylinder f → x S T M = 𝟙 _)
    (hc : ∀ R S T (M : BichromeCobordism i R S) (N : BichromeCobordism i S T)
      (X : BichromeCobordism i R T), M.toDecorated.IsGluing N.toDecorated X.toDecorated →
        x R T X = x R S M ≫ x S T N)
    (hu : ∀ S T S' T' (M : BichromeCobordism i S T) (N : BichromeCobordism i S' T')
      (X : BichromeCobordism i (S.sum S') (T.sum T')),
      M.toDecorated.IsDisjointUnion N.toDecorated ((X.toDecorated.relabelIn
        (SurfaceIso.blueSum S S').symm).relabelOut (SurfaceIso.blueSum T T')) →
          x _ _ X = x S T M ≫ x S' T' N) :
    IsBichromeTQFT (i := i) (fun _ => 𝟙_ V) (fun {S T} M _ => x S T M)
      (fun _ _ => λ_ _) (Iso.refl _) where
  map_comp _ _ _ _ _ _ hX := hc _ _ _ _ _ _ hX
  μ_natural M M' X _ _ _ hX := by
    rw [BichromeCobordism.cast_eq_relabel] at hX
    rw [hu _ _ _ _ _ _ _ hX]
    simp [MonoidalCategory.tensorHom_def, unitors_inv_equal, unitors_equal]
  map_congr {S T} M N _ _ e := by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl T)
    obtain ⟨Z, hZ⟩ := M.exists_isGluing (.ofBlue i I)
    rw [hc _ _ _ M (.ofBlue i I) N (StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hZ
      ((DecoratedCobordism.gluing_refl hI.blue hZ).trans e)), h1 _ _ _ (.ofBlue i I) hI.blue,
      Category.comp_id]
  map_id _ _ _ hI := h1 _ _ _ _ hI
  associativity _ _ _ _ _ hA := by simp [h1 _ _ _ _ hA, unitors_equal]
  left_unitality _ _ _ hA := by simp [h1 _ _ _ _ hA]
  right_unitality _ _ _ hA := by simp [h1 _ _ _ _ hA, unitors_equal]
  braided _ _ _ _ hA := by
    rw [h1 _ _ _ _ hA, Category.comp_id, braiding_leftUnitor, unitors_equal]

/-- **The constant functor** at the unit. -/
theorem isBichromeTQFT_const :
    IsBichromeTQFT (i := i) (fun _ => 𝟙_ V) (fun _ _ => 𝟙 _) (fun _ _ => λ_ _) (Iso.refl _) :=
  isBichromeTQFT_scalar (fun _ _ _ => 𝟙 _) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => (Category.comp_id _).symm)
    fun _ _ _ _ _ _ _ _ => (Category.comp_id _).symm

open Manifold.FlatTorus DecoratedCobordism CobordismGraph CobordismOperationsTest

/-- Along the torus three different Lagrangian lines shift the weight of a composite by one. -/
theorem isGluing_torusCylinder : (torusCylinder (C := C) (windingClassOne_ne_zero ℝ)
      (windingClassTwo_ne_zero ℝ) 0).IsGluing
    (torusCylinder (windingClassTwo_ne_zero ℝ) CGP.windingClassSum_ne_zero 0)
    (torusCylinder (windingClassOne_ne_zero ℝ) CGP.windingClassSum_ne_zero 1) := by
  obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_self_cylinder (BordismB.cylinder flatTorus)
  refine ⟨j₁, j₂, hj, eq_union_image_of_empty (support_withoutRibbons rfl rfl _)
    (support_withoutRibbons rfl rfl _) (support_withoutRibbons rfl rfl _) _ _,
    eq_union_image_of_empty (Set.eq_empty_of_forall_notMem fun z hz =>
      (congrArg Prod.fst (figure_withoutRibbons rfl rfl _)).le hz.1)
      (congrArg Prod.fst (figure_withoutRibbons rfl rfl _))
      (congrArg Prod.fst (figure_withoutRibbons rfl rfl _)) _ _,
    eq_union_image_of_empty (congrArg Prod.snd (figure_withoutRibbons rfl rfl _))
      (congrArg Prod.snd (figure_withoutRibbons rfl rfl _))
      (congrArg Prod.snd (figure_withoutRibbons rfl rfl _)) _ _, _,
    isIntersectionForm_flatTorus_periodForm ℝ, ?_⟩
  have hμ := LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
    (periodForm_windingClassOne_windingClassTwo ℝ)
  have e (L) : (BordismB.cylinder flatTorus).pushLagrangian L = L := cylinder_pushLagrangian _ _
  have e' (L) : (BordismB.cylinder flatTorus).pullLagrangian L = L := cylinder_pullLagrangian _ _
  exact (congrArg (0 + 0 - ·) ((congrArg₂ (fun A B => (periodForm ℝ).maslovIndexB A _ B)
    (e _) (e' _)).trans hμ)).symm

/-- A cylinder over the torus is admissible. -/
theorem isAdmissible_torusCylinder
    {u v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hv : v ≠ 0) (n : ℤ) : (BichromeCobordism.ofBlue i (torusCylinder hu hv n)).IsAdmissible :=
  BichromeCobordism.isAdmissible_ofBlue_iff.2 fun x hx =>
    (CGP.not_disjoint_connectedComponent_cylinder_flatTorus x hx).elim

/-- **Composites**: their weights are corrected by a Maslov index, so a scalar cannot count them. -/
theorem isBichromeTQFT_weight_iff (a : Aut (𝟙_ V)) :
    IsBichromeTQFT (i := i) (fun _ => 𝟙_ V) (fun M _ => (a ^ M.toDecorated.weight).hom)
      (fun _ _ => λ_ _) (Iso.refl _) ↔ a = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have e := h.map_comp _ _ _ (isAdmissible_torusCylinder _ _ _) (isAdmissible_torusCylinder _ _ _)
      (isAdmissible_torusCylinder _ _ _) isGluing_torusCylinder.blue
    have e : (a ^ (1 : ℤ)).hom = (a ^ (0 : ℤ)).hom ≫ (a ^ (0 : ℤ)).hom := e
    rw [zpow_one, zpow_zero] at e
    exact Iso.ext (e.trans (Category.comp_id _))
  · rintro rfl
    simp only [one_zpow]
    exact isBichromeTQFT_const

open Classical in
/-- **Products**: a factor for two Lagrangian subspaces with vanishing periods is not natural. -/
theorem isBichromeTQFT_lagrangian_iff (a : 𝟙_ V ≅ 𝟙_ V) :
    IsBichromeTQFT (i := i) (fun _ => 𝟙_ V) (fun _ _ => 𝟙 _) (fun S T => λ_ _ ≪≫
      if HasVanishingPeriod S.lagrangian ∧ HasVanishingPeriod T.lagrangian then a else Iso.refl _)
      (Iso.refl _) ↔ a = Iso.refl _ := by
  refine ⟨fun h => ?_, ?_⟩
  · have hu := windingClassTwo_ne_zero ℝ
    have hw := windingClassOne_add_sqrt_two_smul_ne_zero
    let M := BichromeCobordism.ofBlue i (torusCylinder hw hu 0)
    have hM : M.IsAdmissible := isAdmissible_torusCylinder hw hu 0
    obtain ⟨X, hX, hU⟩ := M.exists_isDisjointUnion M
    have e := h.μ_natural M M X hM hM (hX hM hM) (by rwa [BichromeCobordism.cast_eq_relabel])
    rw [if_pos, if_neg] at e
    · exact Iso.ext ((cancel_epi (λ_ (𝟙_ V)).hom).1 (by simpa using e))
    · exact fun h => not_hasVanishingPeriod_span_irrational h.1
    · exact ⟨hasVanishingPeriod_span_windingClassTwo, hasVanishingPeriod_span_windingClassTwo⟩
  · rintro rfl
    simp only [ite_self, Iso.trans_refl]
    exact isBichromeTQFT_const

/-- **Units**: the laws fix the isomorphism for the empty surface. -/
theorem isBichromeTQFT_unit_iff (e : 𝟙_ V ≅ 𝟙_ V) :
    IsBichromeTQFT (i := i) (fun _ => 𝟙_ V) (fun _ _ => 𝟙 _) (fun _ _ => λ_ _) e ↔
      e = Iso.refl _ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨L, hL, hL'⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.emptySum (DecoratedSurface.empty (C := C)))
    have h := h.left_unitality _ _ (BichromeCobordism.isAdmissible_ofBlue_iff.2 hL) hL'.blue
    exact Iso.ext ((cancel_epi (ρ_ (𝟙_ V)).hom).1 (by simpa [unitors_equal] using h.symm))
  · rintro rfl
    exact isBichromeTQFT_const

end Scalars

section Red

open StateSpaceTest BichromeColour

/-- A composite is blue when its two pieces are: red edges do not lie in the middle surface. -/
theorem isBlue_of_isGluing {R S T : DecoratedSurface C} {M : BichromeCobordism i R S}
    {N : BichromeCobordism i S T} {X : BichromeCobordism i R T}
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    X.IsBlue ↔ M.IsBlue ∧ N.IsBlue := by
  obtain ⟨j₁, j₂, hg, hs, hfig, -⟩ := h
  refine ⟨fun h => ?_, fun ⟨hM, hN⟩ r hr => ?_⟩
  · rw [isBlue_iff] at h
    exact ⟨(isBlue_iff M).2 fun z hz => h _ (hfig.ge (.inl ⟨z, hz, rfl⟩)).1,
      (isBlue_iff N).2 fun z hz => h _ (hfig.ge (.inr ⟨z, hz, rfl⟩)).1⟩
  · let G := X.toDecorated.graph
    have hc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : G.diagram.strand r s ∈ openCube ∩ G.nhd := by
      have h := G.diagram.strand_mem_openCube r s (Ioo_subset_Icc_self hs) fun e _ => by
        cases e
        exacts [hs.1.ne', hs.2.ne]
      exact ⟨h, G.support_subset_nhd
        ⟨.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ (Ioo_subset_Icc_self hs)⟩), h⟩⟩
    have hne : G.nhd.Nonempty := ⟨_, (hc (1 / 2) ⟨by norm_num, by norm_num⟩).2⟩
    have hinj : InjOn (fun s => G.chart hne (G.diagram.strand r s)) (Ioo 0 1) := by
      intro s hs t ht h
      rcases (G.diagram.strand_injective r r s t (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
        (G.injOn_chart hne (hc s hs).2 (hc t ht).2 h)).2 with h | ⟨-, h⟩
      · exact h
      · exact absurd h (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩).ne
    obtain ⟨_, ⟨s, hs', rfl⟩, hz⟩ := ((Ioo_infinite zero_lt_one).image hinj).exists_notMem_finite
      ((S.blue.finite_marks.image MarkedPoint.pt).image (j₁ ∘ M.toDecorated.toBordismB.outEnd))
    have hz' := (G.mem_figure_fst_iff _).2 ⟨hne, _, ⟨r, s, Ioo_subset_Icc_self hs', 1, one_pos, 1,
      one_pos, 0, rfl⟩, (hc s hs').1, rfl⟩
    rcases hfig.le ⟨hz', fun h => hz (DecoratedCobordism.fst_mem_of_mem_range_seam hg G hs hz' h)⟩
      with ⟨z, h, e⟩ | ⟨z, h, e⟩
    · exact (isBlue_iff M).1 hM z h ((congrArg (fun z => z.2.2.2) e).trans hr)
    · exact (isBlue_iff N).1 hN z h ((congrArg (fun z => z.2.2.2) e).trans hr)

/-- A disjoint union is blue when its two parts are. -/
theorem isBlue_of_isDisjointUnion {S T S' T' : DecoratedSurface C} {M : BichromeCobordism i S T}
    {N : BichromeCobordism i S' T'} {X : BichromeCobordism i (S.sum S') (T.sum T')}
    (h : M.toDecorated.IsDisjointUnion N.toDecorated ((X.toDecorated.relabelIn
      (SurfaceIso.blueSum S S').symm).relabelOut (SurfaceIso.blueSum T T'))) :
    X.IsBlue ↔ M.IsBlue ∧ N.IsBlue := by
  obtain ⟨ψ, -, h, -⟩ := h
  have h : X.toDecorated.graph.figure.1 = _ := h
  rw [isBlue_iff, isBlue_iff, isBlue_iff, h]
  refine ⟨fun h => ⟨fun z hz => h _ (.inl ⟨z, hz, rfl⟩), fun z hz => h _ (.inr ⟨z, hz, rfl⟩)⟩, ?_⟩
  rintro ⟨hM, hN⟩ _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  exacts [hM z hz, hN z hz]

/-- The 3-sphere with a red circle beside a blue one of a projective colour. -/
theorem exists_isAdmissible_not_isBlue {P : C} (hP : Projective P) :
    ∃ W : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty,
      W.IsAdmissible ∧ ¬ W.IsBlue := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  have h (X : BichromeColour C) (hX : X = red C ∨ ∃ V, X = blue V) :
      IsBichrome i (Diagram.roundAnnulus X true) := by
    refine ⟨fun _ => hX, fun b hb => ?_, fun c => c.elim0⟩
    obtain ⟨top, a, ha, -⟩ := (Diagram.roundAnnulus X true).free_end b hb
    cases top <;> exact ha.elim
  have hR := h _ (.inl rfl)
  have hB := h _ (.inr ⟨P, rfl⟩)
  have hG := IsBichrome.union (D := (Diagram.roundAnnulus (red C) true).moveBy
      (Block.shrinkLow (1 / 8)) (Block.det_shrinkLow_pos hδ) (Block.shrinkLow_mem_openSquare hδ))
    (D' := (Diagram.roundAnnulus (blue P) true).moveBy
      (Block.shrinkHigh (1 / 8)) (Block.det_shrinkHigh_pos hδ) (Block.shrinkHigh_mem_openSquare hδ))
    (X := Boundary.empty) (Y := Boundary.empty)
    ⟨hR.ribbon, hR.boundary, hR.coupon⟩ ⟨hB.ribbon, hB.boundary, hB.coupon⟩
    (CobordismGraph.disjoint_support_moveBy
        (sphereCobordism (Diagram.roundAnnulus (red C) true) 0).graph
        (sphereCobordism (Diagram.roundAnnulus (blue P) true) 0).graph hδ)
    (by simp [Boundary.moveBy, Boundary.empty]) (by simp [Boundary.moveBy, Boundary.empty])
  refine ⟨bichromeSphere hG 0, fun x _ => ?_, fun h => h (0 : Fin 2) rfl⟩
  have hc (s : ℝ) : ((bichromeSphere hG 0).toDecorated.graph.diagram.strand (1 : Fin 2) s) ∈
      openCube := Block.tube_const_mem_openCube (Block.shrinkHigh_mem_openSquare hδ)
    (roundStrand_mem_openCube s)
  exact ⟨_, ((bichromeSphere hG 0).toDecorated.graph.mem_figure_fst_iff _).2 ⟨⟨0, trivial⟩, _,
    ⟨(1 : Fin 2), 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, hc 0, rfl⟩,
    (connectedSpace_sphere.isPreconnected_univ.subset_connectedComponent trivial) trivial, P, hP,
    rfl⟩

variable [Nontrivial C]

/-- Mapping cylinders are blue. -/
theorem isBlue_of_isMappingCylinder {S T : DecoratedSurface C} {f}
    {M : BichromeCobordism i S T} (h : M.IsMappingCylinder f) : M.IsBlue := by
  obtain ⟨ψ, -, h, -⟩ := h
  refine (isBlue_iff M).2 fun z hz => ?_
  rw [h] at hz
  obtain ⟨_, ⟨p, -, rfl⟩, t, -, a, -, b, -, c, rfl⟩ := hz
  exact (red_ne_blue p.colour).symm

open Classical in
/-- **Red edges count**: the scalar `a` for the cobordisms with red edges and `1` for the others is
a symmetric monoidal functor if and only if `a² = a`. -/
theorem isBichromeTQFT_red_iff {P : C} (hP : Projective P)
    (a : 𝟙_ V ⟶ 𝟙_ V) :
    IsBichromeTQFT (i := i) (fun _ => 𝟙_ V) (fun M _ => if M.IsBlue then 𝟙 _ else a)
      (fun _ _ => λ_ _) (Iso.refl _) ↔ a ≫ a = a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨W, hW, hb⟩ := exists_isAdmissible_not_isBlue (i := i) hP
    obtain ⟨X, hX⟩ := W.exists_isGluing W
    have e := h.map_comp _ _ _ hW hW (hW.of_isGluing hW hX) hX
    rw [if_neg hb, if_neg fun h => hb ((isBlue_of_isGluing hX).1 h).1] at e
    exact e.symm
  · have key {p q r : Prop} (hr : r ↔ p ∧ q) : (if r then 𝟙 (𝟙_ V) else a) =
        (if p then 𝟙 _ else a) ≫ (if q then 𝟙 _ else a) := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hr, hp, hq, h]
    exact isBichromeTQFT_scalar _ (fun _ _ _ _ h => if_pos (isBlue_of_isMappingCylinder h))
      (fun _ _ _ _ _ _ h => key (isBlue_of_isGluing h))
      fun _ _ _ _ _ _ _ h => key (isBlue_of_isDisjointUnion h)

end Red

section NoProjective

open StateSpaceTest EmptyTheory

variable {δ : ℂ}

/-- Mapping cylinders transport the value. -/
theorem weightMap_of_isMappingCylinder {S T : DecoratedSurface C} {g : SurfaceIso S T}
    {A : BichromeCobordism i S T} (h : A.IsAdmissible) (hA : A.IsMappingCylinder g.toDiffeomorph)
    {B : DecoratedCobordism S T} (hB : B.IsMappingCylinder g.toDiffeomorph) :
    ModuleCat.ofHom (weightMap i δ A h) = EmptyTheory.map B := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun hT => ?_)
  have hS : PLift (IsEmpty S.surface.carrier) := ⟨⟨fun s => hT.down.false (g.toDiffeomorph s)⟩⟩
  have hw : A.toDecorated.weight = 0 := hA.choose_spec.2.2
  show δ ^ A.toDecorated.weight * linMap A.toDecorated x hT = linMap B x hT
  rw [hw, zpow_zero, one_mul, linMap_of_isMappingCylinder hB x hS hT]
  exact linMap_of_isMappingCylinder hA x hS hT

/-- The weights of two pieces are added, unless the composite has points. -/
theorem weightMap_comp (hδ : δ ≠ 0) {R S T : DecoratedSurface C} {M : BichromeCobordism i R S}
    {N : BichromeCobordism i S T} {X : BichromeCobordism i R T} (hM : M.IsAdmissible)
    (hN : N.IsAdmissible) (hX : X.IsAdmissible)
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    weightMap i δ X hX = weightMap i δ N hN ∘ₗ weightMap i δ M hM := by
  have e : linMap X.toDecorated = linMap N.toDecorated ∘ₗ linMap M.toDecorated :=
    LinearMap.ext (linMap_gluing h)
  have e' : weightMap i δ N hN ∘ₗ weightMap i δ M hM =
      δ ^ (M.toDecorated.weight + N.toDecorated.weight) •
        (linMap N.toDecorated ∘ₗ linMap M.toDecorated) := by
    rw [zpow_add₀ hδ, mul_comm]
    exact (LinearMap.smul_comp _ _ _).trans ((congrArg (_ • ·) (LinearMap.comp_smul _ _ _)).trans
      (smul_smul _ _ _))
  rw [e']
  show δ ^ X.toDecorated.weight • linMap X.toDecorated = _
  by_cases hX : IsEmpty X.toDecorated.toBordismB.carrier
  · have : IsEmpty S.blue.surface.carrier := by
      obtain ⟨j₁, -⟩ := h
      exact ⟨fun s => hX.false (j₁ (M.toDecorated.toBordismB.outEnd s))⟩
    rw [h.weight_eq_add, e]
  · have h0 : linMap X.toDecorated = 0 := LinearMap.ext (linMap_of_not_isEmpty _ hX)
    rw [← e, h0, smul_zero, smul_zero]

/-- The weights of two parts of a disjoint union are added. -/
theorem weightMap_sum (hδ : δ ≠ 0) {S T S' T' : DecoratedSurface C} {M : BichromeCobordism i S T}
    {N : BichromeCobordism i S' T'} {X : BichromeCobordism i (S.sum S') (T.sum T')}
    (hM : M.IsAdmissible) (hN : N.IsAdmissible) (hX : X.IsAdmissible)
    (h : M.toDecorated.IsDisjointUnion N.toDecorated ((X.toDecorated.relabelIn
        (SurfaceIso.blueSum S S').symm).relabelOut (SurfaceIso.blueSum T T')))
    (x : EmptyTheory.Space S) (y : EmptyTheory.Space S') :
    tensor T T' (weightMap i δ M hM x ⊗ₜ[ℂ] weightMap i δ N hN y) =
      weightMap i δ X hX (tensor S S' (x ⊗ₜ[ℂ] y)) := by
  have e : tensor T T' (linMap M.toDecorated x ⊗ₜ[ℂ] linMap N.toDecorated y) =
    linMap X.toDecorated (tensor S S' (x ⊗ₜ[ℂ] y)) := linMap_sum h x y
  have hw : X.toDecorated.weight = M.toDecorated.weight + N.toDecorated.weight :=
    h.choose_spec.2.2.2
  show tensor T T' ((δ ^ M.toDecorated.weight • linMap M.toDecorated x) ⊗ₜ[ℂ]
    (δ ^ N.toDecorated.weight • linMap N.toDecorated y)) =
      δ ^ X.toDecorated.weight • linMap X.toDecorated (tensor S S' (x ⊗ₜ[ℂ] y))
  rw [TensorProduct.smul_tmul_smul, map_smul, ← zpow_add₀ hδ, ← hw, ← e]

/-- **Example**: a line for the surfaces without points and zero for the others, where weights count
by `δ`, is a symmetric monoidal functor. Without projective colours it is the functor of the state
spaces. -/
theorem isBichromeTQFT_weightMap (hδ : δ ≠ 0) :
    IsBichromeTQFT (i := i) EmptyTheory.obj (fun M h => ModuleCat.ofHom (weightMap i δ M h))
      EmptyTheory.mul EmptyTheory.unit where
  map_comp M₁ M₂ X h₁ h₂ h hX := ModuleCat.hom_ext (weightMap_comp hδ h₁ h₂ h hX)
  μ_natural M M' X hM hM' hX hU := by
    rw [BichromeCobordism.cast_eq_relabel] at hU
    exact ModuleCat.MonoidalCategory.tensor_ext fun x y => weightMap_sum hδ hM hM' hX hU x y
  map_congr M N _ _ := by
    rintro ⟨ψ, -, -, hw⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show δ ^ M.toDecorated.weight • linMap M.toDecorated x =
      δ ^ N.toDecorated.weight • linMap N.toDecorated x
    rw [hw, linMap_congr _ _ ψ ψ.surjective]
  map_id S I h hI := by
    obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl S)
    exact (weightMap_of_isMappingCylinder h hI hA).trans (EmptyTheory.isGraphFunctor.map_id S A hA)
  associativity S T U A h hA := by
    obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumAssoc S T U)
    rw [weightMap_of_isMappingCylinder h hA hB]
    exact EmptyTheory.isGraphFunctor.associativity S T U B hB
  left_unitality S A h hA := by
    obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.emptySum S)
    rw [weightMap_of_isMappingCylinder h hA hB]
    exact EmptyTheory.isGraphFunctor.left_unitality S B hB
  right_unitality S A h hA := by
    obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty S)
    rw [weightMap_of_isMappingCylinder h hA hB]
    exact EmptyTheory.isGraphFunctor.right_unitality S B hB
  braided S T A h hA := by
    obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumComm S T)
    rw [weightMap_of_isMappingCylinder h hA hB]
    exact EmptyTheory.isGraphFunctor.braided S T B hB

end NoProjective

section Category

open BichromeCob

/-- **Comparison**: a braided monoidal functor on the category of admissible bichrome cobordisms
gives data with the laws. -/
theorem isBichromeTQFT_of_functor (G : BichromeCob i ⥤ V) [G.Braided] :
    IsBichromeTQFT (i := i) (fun S => G.obj ⟨S⟩)
      (fun {S T} M h => G.map (homMk (S := ⟨S⟩) (T := ⟨T⟩) M h))
      (fun S T => Functor.Monoidal.μIso G ⟨S⟩ ⟨T⟩) (Functor.Monoidal.εIso G) where
  map_comp {S T U} M₁ M₂ X h₁ h₂ h hX := by
    rw [← G.map_comp, homMk_comp (S := ⟨S⟩) (T := ⟨T⟩) (U := ⟨U⟩) h₁ h₂ h hX]
  μ_natural {S T S' T'} M M' X hM hM' hX hU := by
    rw [BichromeCobordism.cast_eq_relabel] at hU
    refine (Functor.LaxMonoidal.μ_natural G (homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM)
      (homMk (S := ⟨S'⟩) (T := ⟨T'⟩) M' hM')).trans ?_
    exact congrArg (fun f => Functor.LaxMonoidal.μ G _ _ ≫ G.map f)
      (homMk_tensor (S := ⟨S⟩) (T := ⟨T⟩) (S' := ⟨S'⟩) (T' := ⟨T'⟩) hM hM' hX hU)
  map_congr M M' _ _ h := congrArg G.map (Subtype.ext (GraphCob.homMk_congr h))
  map_id S I h hI := by
    rw [← isoMk_hom_eq_homMk (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) h hI]
    exact G.map_id _
  associativity S T U A h hA := by
    rw [← isoMk_hom_eq_homMk (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
      (SurfaceIso.sumAssoc S T U) h hA]
    exact Functor.LaxMonoidal.associativity G (⟨S⟩ : BichromeCob i) ⟨T⟩ ⟨U⟩
  left_unitality S A h hA := by
    rw [← isoMk_hom_eq_homMk (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩)
      (SurfaceIso.emptySum S) h hA]
    exact Functor.LaxMonoidal.left_unitality G (⟨S⟩ : BichromeCob i)
  right_unitality S A h hA := by
    rw [← isoMk_hom_eq_homMk (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩)
      (SurfaceIso.sumEmpty S) h hA]
    exact Functor.LaxMonoidal.right_unitality G (⟨S⟩ : BichromeCob i)
  braided S T A h hA := by
    rw [← isoMk_hom_eq_homMk (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩) (SurfaceIso.sumComm S T) h hA]
    exact Functor.LaxBraided.braided (F := G) (⟨S⟩ : BichromeCob i) ⟨T⟩

/-- **The universal example**: every admissible bichrome cobordism goes to its diffeomorphism class,
in the category of all coloured cobordisms. -/
theorem exists_isBichromeTQFT_homMk :
    ∃ ε, IsBichromeTQFT (i := i) (fun S => (⟨S.blue⟩ : GraphCob (BichromeColour C)))
      (fun {S T} M _ => GraphCob.homMk (S := ⟨S.blue⟩) (T := ⟨T.blue⟩) M.toDecorated)
      (fun S T => GraphCob.isoMk (S := ⟨S.blue.sum T.blue⟩) (T := ⟨(S.sum T).blue⟩)
        (SurfaceIso.blueSum S T).symm) ε :=
  ⟨_, isBichromeTQFT_of_functor (incl (i := i))⟩

variable {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- **Restriction**: on the cobordisms without red edges it is a symmetric monoidal functor. -/
theorem isAdmissibleTQFT_ofBlue (h : IsBichromeTQFT obj map μ ε) : IsAdmissibleTQFT obj
    (fun M hM => map (.ofBlue i M) (BichromeCobordism.isAdmissible_ofBlue_iff.2 hM)) μ ε where
  map_comp _ _ _ _ _ _ hX := h.map_comp _ _ _ _ _ _ hX.blue
  μ_natural _ _ X _ _ _ hX := h.μ_natural _ _ (.ofBlue i X) _ _ _ (by
    rw [BichromeCobordism.cast_eq_relabel]
    exact hX.blue)
  map_congr _ _ _ _ e := h.map_congr _ _ _ _ e.blue
  map_id S _ _ hA := h.map_id S _ _ hA.blue
  associativity S T U _ _ hA := h.associativity S T U _ _ hA.blue
  left_unitality S _ _ hA := h.left_unitality S _ _ hA.blue
  right_unitality S _ _ hA := h.right_unitality S _ _ hA.blue
  braided S T _ _ hA := h.braided S T _ _ hA.blue

/-- The functor of data with the laws. -/
def toFunctor (h : IsBichromeTQFT obj map μ ε) : BichromeCob i ⥤ V where
  obj S := obj S.surface
  map f := map f.2.choose f.2.choose_spec.1
  map_id S := by
    obtain ⟨I, hI, hI'⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl S.surface)
    have hI := (BichromeCobordism.isAdmissible_ofBlue_iff (i := i)).2 hI
    refine (h.map_congr _ _ _ hI ?_).trans (h.map_id _ _ hI hI'.blue)
    exact Quotient.exact ((𝟙 S : S ⟶ S).2.choose_spec.2.trans (congrArg Subtype.val
      (isoMk_hom_eq_homMk (SurfaceIso.refl S.surface) (M := .ofBlue i I) hI hI'.blue)))
  map_comp f g := by
    obtain ⟨X, hX⟩ := f.2.choose.exists_isGluing g.2.choose
    have hX' := f.2.choose_spec.1.of_isGluing g.2.choose_spec.1 hX
    refine (h.map_congr _ _ _ hX' (Quotient.exact ((f ≫ g).2.choose_spec.2.trans ?_))).trans
      (h.map_comp _ _ _ _ _ hX' hX)
    exact (congrArg₂ (· ≫ ·) f.2.choose_spec.2 g.2.choose_spec.2).symm.trans
      (GraphCob.homMk_comp hX)

/-- Its values. -/
theorem toFunctor_map_homMk (h : IsBichromeTQFT obj map μ ε) {S T : BichromeCob i}
    (M : BichromeCobordism i S.surface T.surface) (hM : M.IsAdmissible) :
    (toFunctor h).map (homMk M hM) = map M hM :=
  h.map_congr _ _ _ hM (Quotient.exact (homMk M hM).2.choose_spec.2)

/-- **Comparison**: data with the laws are a braided monoidal functor on the category of admissible
bichrome cobordisms. -/
theorem exists_braided_toFunctor (h : IsBichromeTQFT obj map μ ε) :
    ∃ c : (toFunctor h).CoreMonoidal,
      (∀ S T : BichromeCob i, (c.μIso S T).hom ≫ (toFunctor h).map (β_ S T).hom =
        (β_ (obj S.surface) (obj T.surface)).hom ≫ (c.μIso T S).hom) ∧
      c.εIso = ε ∧ ∀ S T : BichromeCob i, c.μIso S T = μ S.surface T.surface := by
  let G := toFunctor h
  have hnat : ∀ {S T S' T' : BichromeCob i} (f : S ⟶ T) (g : S' ⟶ T'),
      (G.map f ⊗ₘ G.map g) ≫ (μ T.surface T'.surface).hom =
        (μ S.surface S'.surface).hom ≫ G.map (f ⊗ₘ g) := by
    intro S T S' T' f g
    obtain ⟨M, hM, rfl⟩ := exists_homMk f
    obtain ⟨N, hN, rfl⟩ := exists_homMk g
    obtain ⟨X, hX, hU⟩ := M.exists_isDisjointUnion N
    have hX := hX hM hN
    rw [homMk_tensor hM hN hX hU, toFunctor_map_homMk, toFunctor_map_homMk]
    refine (h.μ_natural M N X hM hN hX ?_).trans (congrArg (_ ≫ ·) (toFunctor_map_homMk
      (S := S ⊗ S') (T := T ⊗ T') h X hX).symm)
    rwa [BichromeCobordism.cast_eq_relabel]
  have hiso : ∀ {S T : BichromeCob i} (g : SurfaceIso S.surface T.surface)
      {A : DecoratedCobordism S.surface T.surface} (hA : A.IsAdmissible)
      (_ : A.IsMappingCylinder g.toDiffeomorph), G.map (isoMk g).hom = map (.ofBlue i A)
        (BichromeCobordism.isAdmissible_ofBlue_iff.2 hA) := by
    intro S T g A hA hA'
    have hA := (BichromeCobordism.isAdmissible_ofBlue_iff (i := i)).2 hA
    rw [isoMk_hom_eq_homMk g (M := .ofBlue i A) hA hA'.blue]
    exact toFunctor_map_homMk _ _ hA
  refine ⟨{ εIso := ε
            μIso := fun S T => μ S.surface T.surface
            μIso_hom_natural_left := fun {X Y} f Z => ?_
            μIso_hom_natural_right := fun {X Y} Z f => ?_
            associativity := fun X Y Z => ?_
            left_unitality := fun X => ?_
            right_unitality := fun X => ?_ }, fun S T => ?_, rfl, fun _ _ => rfl⟩
  · have := hnat f (𝟙 Z)
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
  · have := hnat (𝟙 Z) f
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
  · obtain ⟨A, hA, hA'⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.sumAssoc X.surface Y.surface Z.surface)
    exact (congrArg (_ ≫ _ ≫ ·) (hiso (S := (X ⊗ Y) ⊗ Z) (T := X ⊗ Y ⊗ Z) _ hA hA')).trans
      (h.associativity _ _ _ _ _ hA'.blue)
  · obtain ⟨A, hA, hA'⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.emptySum X.surface)
    exact (h.left_unitality _ (.ofBlue i A) _ hA'.blue).trans
      (congrArg (_ ≫ _ ≫ ·) (hiso (S := 𝟙_ _ ⊗ X) (T := X) _ hA hA')).symm
  · obtain ⟨A, hA, hA'⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.sumEmpty X.surface)
    exact (h.right_unitality _ (.ofBlue i A) _ hA'.blue).trans
      (congrArg (_ ≫ _ ≫ ·) (hiso (S := X ⊗ 𝟙_ _) (T := X) _ hA hA')).symm
  · obtain ⟨A, hA, hA'⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.sumComm S.surface T.surface)
    exact (congrArg (_ ≫ ·) (hiso (S := S ⊗ T) (T := T ⊗ S) _ hA hA')).trans
      (h.braided _ _ _ _ hA'.blue)

end Category

end DGGPR.BichromeFunctorTest

end
