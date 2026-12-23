/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollarSplit
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueGlue
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel

/-!
# Stacking fillings of cylinders

A collar of a base makes an X-cobordism a gluing of the cylinder over the base and itself, up to
a change of its map relative to the boundary.  So, if all fillings of every cobordism have one
linear map, fillings of cylinders stack: the linear map of a filling absorbs the linear map of a
filling of the cylinder as a composite.

## Main results

* `DefectTQFT.SurgeryHQFT.IsFillingValue.stack₀`, `IsFillingValue.stack₁`.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open Set Function Manifold Topology
open scoped Manifold ContDiff

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- Homotopies on two pieces of a space that end at their inclusions, agree where they meet and
are stationary over a set change a map relative to that set. -/
theorem exists_homotopicRel_of_pieces {K₁ K₂ W : Type*} {X : Type*} [TopologicalSpace K₁]
    [CompactSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂] [TopologicalSpace W] [T2Space W]
    [TopologicalSpace X] {a₁ : C(K₁, W)} {a₂ : C(K₂, W)} (ha₁ : Injective a₁) (ha₂ : Injective a₂)
    (hcov : ∀ y, y ∈ range a₁ ∨ y ∈ range a₂) (P₁ : C(unitInterval × K₁, W))
    (P₂ : C(unitInterval × K₂, W)) (h₁ : ∀ p, P₁ (1, p) = a₁ p) (h₂ : ∀ q, P₂ (1, q) = a₂ q)
    (hmeet : ∀ s p q, a₁ p = a₂ q → P₁ (s, p) = P₂ (s, q)) {B : Set W}
    (hB₁ : ∀ s p, a₁ p ∈ B → P₁ (s, p) = a₁ p) (hB₂ : ∀ s q, a₂ q ∈ B → P₂ (s, q) = a₂ q)
    (f : C(W, X)) :
    ∃ g : C(W, X), (∀ p, g (a₁ p) = f (P₁ (0, p))) ∧ (∀ q, g (a₂ q) = f (P₂ (0, q))) ∧
      g.HomotopicRel f B := by
  let π : C((unitInterval × K₁) ⊕ (unitInterval × K₂), unitInterval × W) :=
    ⟨Sum.elim (fun z => (z.1, a₁ z.2)) fun z => (z.1, a₂ z.2),
      (continuous_fst.prodMk (a₁.continuous.comp continuous_snd)).sumElim
        (continuous_fst.prodMk (a₂.continuous.comp continuous_snd))⟩
  let h : C((unitInterval × K₁) ⊕ (unitInterval × K₂), W) :=
    ⟨Sum.elim P₁ P₂, P₁.continuous.sumElim P₂.continuous⟩
  have hπs : Surjective π := fun ⟨s, y⟩ => by
    rcases hcov y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl (s, p), rfl⟩, ⟨.inr (s, q), rfl⟩]
  have hfac : FactorsThrough h π := by
    rintro (⟨s, p⟩ | ⟨s, q⟩) (⟨s', p'⟩ | ⟨s', q'⟩) e <;> obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    · exact congrArg (fun p => P₁ (s, p)) (ha₁ e)
    · exact hmeet s p q' e
    · exact (hmeet s p' q e.symm).symm
    · exact congrArg (fun q => P₂ (s, q)) (ha₂ e)
  have hπ : IsQuotientMap π := IsQuotientMap.of_surjective_continuous hπs π.continuous
  let L : C(unitInterval × W, W) := hπ.lift h hfac
  have hL : ∀ z, L (π z) = h z := fun z => DFunLike.congr_fun (hπ.lift_comp h hfac) z
  refine ⟨⟨fun y => f (L (0, y)), by fun_prop⟩, fun p => congrArg f (hL (.inl (0, p))),
    fun q => congrArg f (hL (.inr (0, q))), ⟨{
      toContinuousMap := f.comp L
      map_zero_left := fun _ => rfl
      map_one_left := fun y => ?_
      prop' := fun s y hy => ?_ }⟩⟩
  · rcases hcov y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [congrArg f ((hL (.inl (1, p))).trans (h₁ p)),
      congrArg f ((hL (.inr (1, q))).trans (h₂ q))]
  · rcases hcov y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact congrArg f (((hL (.inl (s, p))).trans (hB₁ s p hy)).trans
        ((hL (.inl (0, p))).trans (hB₁ 0 p hy)).symm)
    · exact congrArg f (((hL (.inr (s, q))).trans (hB₂ s q hy)).trans
        ((hL (.inr (0, q))).trans (hB₂ 0 q hy)).symm)

/-- The Maslov index vanishes when the form vanishes on the middle subspace and this is the first
or the last one. -/
theorem maslovIndexB_eq_zero_of_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β : LinearMap.BilinForm ℝ V) {A B D : Submodule ℝ V}
    (hB : ∀ u ∈ B, ∀ u' ∈ B, β u u' = 0) (h : A = B ∨ D = B) : β.maslovIndexB A B D = 0 := by
  have h0 : LinearMap.BilinForm.maslovForm β A B D = 0 := by
    ext ⟨⟨u, u'⟩, hu⟩
    have hu' := hu
    simp only [LinearMap.BilinForm.maslovDomain, Submodule.mem_inf, Submodule.mem_prod,
      Submodule.mem_comap, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hu'
    have hsum : u + u' ∈ B := by
      rcases h with rfl | rfl
      exacts [add_mem hu'.1.1 hu'.1.2, hu'.2]
    simpa [LinearMap.BilinForm.maslovForm] using hB u' hu'.1.2 _ hsum
  have hn : -(0 : QuadraticForm ℝ (LinearMap.BilinForm.maslovDomain A B D)) = 0 :=
    QuadraticMap.ext fun _ => neg_zero
  rw [LinearMap.BilinForm.maslovIndexB, h0, ← sigPos_neg]
  exact sub_eq_zero.2 (congrArg (fun Q => (sigPos Q : ℤ)) hn.symm)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A map that agrees with the map of a cobordism on the boundary gives the same bases. -/
theorem exists_xHomeomorph_withCharMap {W : WeightedXCobordism X x} {g : C(W.toXCobordism.W, X)}
    (g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x)
    (h₀ : ∀ m, g (W.toXCobordism.incl₀ m) = W.toXCobordism.charMap (W.toXCobordism.incl₀ m))
    (h₁ : ∀ m, g (W.toXCobordism.incl₁ m) = W.toXCobordism.charMap (W.toXCobordism.incl₁ m)) :
    ∃ (e₀ : W.base₀.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₀.toXManifold)
      (e₁ : W.base₁.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₁.toXManifold),
      (∀ m, e₀.toDiffeomorph m = m) ∧ (∀ m, e₁.toDiffeomorph m = m) ∧
      RespectsLagrangian W.base₀ (withCharMap W g g₀ g₁).base₀ e₀ ∧
      RespectsLagrangian W.base₁ (withCharMap W g g₀ g₁).base₁ e₁ :=
  ⟨{ toDiffeomorph := (XManifold.XHomeomorph.refl W.base₀.toXManifold).toDiffeomorph
     isPreserving := (XManifold.XHomeomorph.refl W.base₀.toXManifold).isPreserving
     image_basepoints := (XManifold.XHomeomorph.refl W.base₀.toXManifold).image_basepoints
     charMap_comp := h₀ },
   { toDiffeomorph := (XManifold.XHomeomorph.refl W.base₁.toXManifold).toDiffeomorph
     isPreserving := (XManifold.XHomeomorph.refl W.base₁.toXManifold).isPreserving
     image_basepoints := (XManifold.XHomeomorph.refl W.base₁.toXManifold).image_basepoints
     charMap_comp := h₁ }, fun _ => rfl, fun _ => rfl, respectsLagrangian_refl W.base₀,
    respectsLagrangian_refl W.base₁⟩

/-- The weighted cylinder carries its subspace to itself. -/
theorem pushLagrangian_weightedCylinder (M : ExtendedXSurface X x) :
    (weightedCylinder M).pushLagrangian = M.lagrangian :=
  (congrArg (fun f => (Submodule.comap f M.lagrangian).map _)
    (SurfaceModel.map_incl_eq x M.toXManifold)).trans
      (SurfaceModel.map_comap_retract _ (SurfaceModel.cylProj x M.toXManifold)
        (ContinuousMap.ext fun _ => rfl) M.lagrangian)

/-- The weighted cylinder carries its subspace back to itself. -/
theorem pullLagrangian_weightedCylinder (M : ExtendedXSurface X x) :
    (weightedCylinder M).pullLagrangian = M.lagrangian :=
  (congrArg (fun f => (Submodule.comap f M.lagrangian).map _)
    (SurfaceModel.map_incl_eq x M.toXManifold).symm).trans
      (SurfaceModel.map_comap_retract _ (SurfaceModel.cylProj x M.toXManifold)
        (ContinuousMap.ext fun _ => rfl) M.lagrangian)

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory}
  {N : NeutralBraiding A} {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ η) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
  (hone : ∀ (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F F' : Filling W.toXCobordism a b)
    (v v' : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)),
    IsFillingValue φ c N hN map F v → IsFillingValue φ c N hN map F' v' → v = v')
  (W : WeightedXCobordism X x)

include hZ hdim hone

open Classical in
/-- A change of the map with the same holonomy that is a gluing of two fillings composes their
linear maps. -/
theorem eq_comp_of_gluing {W₀ W₁ : WeightedXCobordism X x} {g : C(W.toXCobordism.W, X)}
    {g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x}
    {g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x}
    (hg : g.HomotopicRel W.toXCobordism.charMap ((𝓡∂ 3).boundary W.toXCobordism.W))
    {f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀}
    {E₀ : W₀.base₀.toXManifold.XHomeomorph W.base₀.toXManifold}
    {E₁ : W₁.base₁.toXManifold.XHomeomorph W.base₁.toXManifold}
    {e₀ : W.base₀.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₀.toXManifold}
    {e₁ : W.base₁.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₁.toXManifold}
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (r₀ : RespectsLagrangian W.base₀ (withCharMap W g g₀ g₁).base₀ e₀)
    (r₁ : RespectsLagrangian W.base₁ (withCharMap W g g₀ g₁).base₁ e₁)
    (D : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism
      (withCharMap W g g₀ g₁).toXCobordism f)
    (hE₀ : ∀ m, D.base₀.toDiffeomorph m = e₀.toDiffeomorph (E₀.toDiffeomorph m))
    (hE₁ : ∀ m, D.base₁.toDiffeomorph m = e₁.toDiffeomorph (E₁.toDiffeomorph m))
    (s₀ : RespectsLagrangian W₀.base₀ W.base₀ E₀) (s₁ : RespectsLagrangian W₁.base₁ W.base₁ E₁)
    (hf : RespectsLagrangian W₀.base₁ W₁.base₀ f)
    (hw : ∀ _ : RespectsLagrangian W₀.base₀ (withCharMap W g g₀ g₁).base₀ D.base₀,
      ∀ _ : RespectsLagrangian W₁.base₁ (withCharMap W g g₀ g₁).base₁ D.base₁,
      WeightedXCobordism.IsGluing W₀ W₁ (withCharMap W g g₀ g₁) ⟨f, hf⟩ D)
    {a : Mark x W₀.base₀.toXManifold} {b : Mark x W₀.base₁.toXManifold}
    {b' : Mark x W₁.base₀.toXManifold} {d : Mark x W₁.base₁.toXManifold}
    {a' : Mark x W.base₀.toXManifold} {d' : Mark x W.base₁.toXManifold}
    (i : Mark.Iso E₀ a a') (l : Mark.Iso f b b') (j : Mark.Iso E₁ d d')
    {F₀ : Filling W₀.toXCobordism a b} {F₁ : Filling W₁.toXCobordism b' d}
    {F : Filling W.toXCobordism a' d'}
    {v₀ : obj (markSurface φ c W₀.base₀ a) →ₗ[k] obj (markSurface φ c W₀.base₁ b)}
    {v₁ : obj (markSurface φ c W₁.base₀ b') →ₗ[k] obj (markSurface φ c W₁.base₁ d)}
    {v : obj (markSurface φ c W.base₀ a') →ₗ[k] obj (markSurface φ c W.base₁ d')}
    (hv₀ : IsFillingValue φ c N hN map F₀ v₀) (hv₁ : IsFillingValue φ c N hN map F₁ v₁)
    (hv : IsFillingValue φ c N hN map F v) :
    v ∘ₗ (markTransport φ c hZ i (Or.inr s₀)).toLinearMap =
      (markTransport φ c hZ j (Or.inr s₁)).toLinearMap ∘ₗ
        (v₁ ∘ₗ ((markTransport φ c hZ (M := W₀.base₁) (N := W₁.base₀) l (Or.inr hf)).toLinearMap
          ∘ₗ v₀)) := by
  obtain ⟨δ, hA, hδ⟩ := SameHolonomy.of_homotopicRel hg
  -- the marks of the changed map
  let i' : Mark.Iso e₀ a' (a'.push e₀) := Mark.pushIso e₀ a'
  let j' : Mark.Iso e₁ d' (d'.push e₁) := Mark.pushIso e₁ d'
  have rD₀ : RespectsLagrangian W₀.base₀ (withCharMap W g g₀ g₁).base₀ D.base₀ := by
    unfold RespectsLagrangian at s₀ r₀ ⊢
    rw [← s₀, ← r₀, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
    exact congrArg (fun q : C(_, _) => Submodule.map (singularCohomologyB.map ℝ ℝ 1 q) _)
      (ContinuousMap.ext hE₀)
  have rD₁ : RespectsLagrangian W₁.base₁ (withCharMap W g g₀ g₁).base₁ D.base₁ := by
    unfold RespectsLagrangian at s₁ r₁ ⊢
    rw [← s₁, ← r₁, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
    exact congrArg (fun q : C(_, _) => Submodule.map (singularCohomologyB.map ℝ ℝ 1 q) _)
      (ContinuousMap.ext hE₁)
  let i'' : Mark.Iso D.base₀ a (a'.push e₀) := (i.trans i').ofEq fun m => hE₀ m
  let j'' : Mark.Iso D.base₁ d (d'.push e₁) := (j.trans j').ofEq fun m => hE₁ m
  have hv₀' : ∀ F₀' : Filling W₀.toXCobordism a b, IsFillingValue φ c N hN map F₀' v₀ := fun F₀' =>
    by
    obtain ⟨v₀', h'⟩ := exists_isFillingValue φ c N hN map F₀'
    rwa [hone W₀ F₀ F₀' v₀ v₀' hv₀ h']
  obtain ⟨F', v', hv', e⟩ := IsFillingValue.exists_glue hZ D (Or.inr rD₀) (Or.inr rD₁)
    (Or.inr hf) (Or.inr ⟨hf, hw rD₀ rD₁⟩) i'' l j'' hdim hv₀' F₀ hv₁
  have hA' : ∀ p ∈ range W.toXCobordism.incl₀ ∪ range W.toXCobordism.incl₁,
      ∃ h : W.toXCobordism.charMap p = g p, ((δ p).cast rfl h.symm).Homotopic (Path.refl (g p)) :=
    fun p hp => hA p (W.toXCobordism.range_union ▸ hp)
  obtain ⟨v'', hv''⟩ := exists_isFillingValue (W := withCharMap W g g₀ g₁) φ c N hN map
    (F.transfer δ hA' he₀ he₁ i' j')
  have e' := IsFillingValue.transfer hZ δ hA' hδ he₀ he₁ (Or.inr r₀) (Or.inr r₁) i' j' hv hv''
  rw [hone _ _ _ _ _ hv'' hv'] at e'
  have t₀ := markTransport_trans φ c hZ hE₀ i i' i'' (Or.inr s₀) (Or.inr r₀) (Or.inr rD₀)
  have t₁ := markTransport_trans φ c hZ hE₁ j j' j'' (Or.inr s₁) (Or.inr r₁) (Or.inr rD₁)
  refine LinearMap.ext fun z =>
    (markTransport φ c hZ j' (Or.inr r₁)).injective ((LinearMap.congr_fun e' _).symm.trans ?_)
  exact (congrArg v' (LinearEquiv.congr_fun t₀ z).symm).trans
    ((LinearMap.congr_fun e z).trans (LinearEquiv.congr_fun t₁ _))

open Classical in
/-- **A filling of the cylinder over the incoming base stacks.** -/
theorem IsFillingValue.stack₀ {a a' : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} {F : Filling W.toXCobordism a b}
    {K : Filling W.toXCobordism.xBase₀.cylinderCobordism a' a}
    {F' : Filling W.toXCobordism a' b}
    {v : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    {vK : obj (markSurface φ c W.base₀ a') →ₗ[k] obj (markSurface φ c W.base₀ a)}
    {v' : obj (markSurface φ c W.base₀ a') →ₗ[k] obj (markSurface φ c W.base₁ b)}
    (hv : IsFillingValue φ c N hN map F v)
    (hK : IsFillingValue (W := weightedCylinder W.base₀) φ c N hN map K vK)
    (hv' : IsFillingValue φ c N hN map F' v') : v' = v ∘ₗ vK := by
  let V := W.toXCobordism
  obtain ⟨cl, hloc, hinj, hc0⟩ := V.exists_baseCollar₀
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := V.exists_collarEmbedding₀ hloc hinj hc0
  obtain ⟨σ, H, hσs, hσinj, -, hσr, hσ0, hH0, hH1, hHc, hHout, hσo⟩ :=
    Canon.exists_collarPushMap hloc hinj
  have hcc : Continuous cl := hloc.contMDiff.continuous
  have hout : ∀ m, V.incl₁ m ∉ range cl := notMem_range_collar hloc hc0
    (V.range_union ▸ subset_union_right) V.disjoint_range
  have hσ1 : ∀ m, σ (V.incl₁ m) = V.incl₁ m := fun m =>
    (hH1 _).symm.trans (hHout 1 _ (hout m))
  let C := V.xBase₀.cylinderCobordism
  let pr : C(C.W, Icc (0 : ℝ) 1 × V.base₀.M) :=
    ⟨fun q => ProdOverHalfSpace.toProd (m := 2)
      (show InstantonFloer.OrientedCylinder.Space 2 V.base₀.M from q),
      (ModelChange.homeomorph _ _ _).symm.continuous⟩
  have hjpr : ∀ q, j q = cl (halfLineMk ((pr q).1 : ℝ), (pr q).2) := fun q =>
    hj (pr q).1 (pr q).2
  let P₁ : C(unitInterval × C.W, V.W) :=
    ⟨fun z => cl (halfLineMk ((z.1 : ℝ) * (pr z.2).1), (pr z.2).2),
      hcc.comp ((continuous_halfLineMk.comp ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp (pr.continuous.comp continuous_snd))))).prodMk
          (continuous_snd.comp (pr.continuous.comp continuous_snd)))⟩
  -- where the halves meet
  have hlt : ∀ q, σ q ∉ cl '' {p | halfLineCoord p.1 < 1} := fun q =>
    hσr.subset (mem_range_self q)
  have htop : ∀ p q, j p = σ q → ((pr p).1 : ℝ) = 1 ∧ q = cl (halfLineMk 0, (pr p).2) :=
    fun p q e => by
      have h1 : ((pr p).1 : ℝ) = 1 := le_antisymm (pr p).1.2.2 (not_lt.1 fun h => hlt q
        ⟨(halfLineMk ((pr p).1 : ℝ), (pr p).2),
          (halfLineCoord_mk_of_nonneg (pr p).1.2.1).trans_lt h, (hjpr p).symm.trans e⟩)
      refine ⟨h1, hσinj (e.symm.trans ?_)⟩
      rw [hjpr, h1, hσ0]
  have hcov : ∀ y, y ∈ range j ∨ y ∈ range σ := fun y => by
    by_cases hy : y ∈ cl '' {p | halfLineCoord p.1 < 1}
    · obtain ⟨p, hp, rfl⟩ := hy
      exact Or.inl ⟨V.xBase₀.slice ⟨halfLineCoord p.1, halfLineCoord_nonneg _, le_of_lt hp⟩ p.2,
        (hj _ _).trans (congrArg cl (Prod.ext (halfLineMk_coord p.1) rfl))⟩
    · exact Or.inr (hσr.symm.subset hy)
  obtain ⟨g, hgj, hgσ, hrel⟩ := exists_homotopicRel_of_pieces (a₁ := ⟨j, hjs.continuous⟩)
    (a₂ := ⟨σ, hσs.continuous⟩) hjinj hσinj hcov P₁ H
    (fun p => by
      show cl (halfLineMk ((1 : unitInterval) * ((pr p).1 : ℝ)), (pr p).2) = j p
      rw [Icc.coe_one, one_mul, hjpr]) hH1
    (fun s p q e => by
      obtain ⟨h1, rfl⟩ := htop p q e
      show cl (halfLineMk ((s : ℝ) * (pr p).1), (pr p).2) = _
      rw [hHc, h1, mul_one])
    (B := (𝓡∂ 3).boundary V.W)
    (fun s p hp => by
      show cl (halfLineMk ((s : ℝ) * (pr p).1), (pr p).2) = j p
      have h0 := halfLineCoord_eq_zero_of_mem_boundary hloc (q := (halfLineMk ((pr p).1 : ℝ),
        (pr p).2)) (hjpr p ▸ hp)
      rw [halfLineCoord_mk_of_nonneg (pr p).1.2.1] at h0
      rw [hjpr, h0, mul_zero])
    (fun s q hq => by
      rcases V.range_union.symm.subset hq with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine (hlt q ⟨(halfLineMk 0, m), ?_, (hc0 m).trans hm⟩).elim
        simp
      · obtain rfl : q = V.incl₁ m := hσinj (hm.symm.trans (hσ1 m).symm)
        exact (hHout s _ (hout m)).trans (hσ1 m).symm)
    V.charMap
  have hgB : ∀ y ∈ (𝓡∂ 3).boundary V.W, g y = V.charMap y := fun y hy => by
    obtain ⟨F⟩ := hrel
    exact F.fst_eq_snd hy
  have hb₀ : ∀ m, g (V.incl₀ m) = V.charMap (V.incl₀ m) := fun m =>
    hgB _ (V.range_union.subset (Or.inl ⟨m, rfl⟩))
  have hb₁ : ∀ m, g (V.incl₁ m) = V.charMap (V.incl₁ m) := fun m =>
    hgB _ (V.range_union.subset (Or.inr ⟨m, rfl⟩))
  let g₀ : ∀ p ∈ V.base₀.basepoints, g (V.incl₀ p) = x := fun p hp =>
    (hb₀ p).trans (V.charMap_basepoint₀ p hp)
  let g₁ : ∀ p ∈ V.base₁.basepoints, g (V.incl₁ p) = x := fun p hp =>
    (hb₁ p).trans (V.charMap_basepoint₁ p hp)
  obtain ⟨e₀, e₁, he₀, he₁, r₀, r₁⟩ := exists_xHomeomorph_withCharMap g₀ g₁ hb₀ hb₁
  let D : HQFT.XCobordism.Gluing C V (withCharMap W g g₀ g₁).toXCobordism
      (XManifold.XHomeomorph.refl V.xBase₀) :=
    { j₀ := j
      j₁ := σ
      isClosedEmbedding₀ := hjs.continuous.isClosedEmbedding hjinj
      isClosedEmbedding₁ := hσs.continuous.isClosedEmbedding hσinj
      contMDiff₀ := hjs
      contMDiff₁ := hσs
      isPreserving₀ := hjp
      isPreserving₁ := (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 fun y => hσo _ y
      glue := fun m => (hj ⊤ m).trans ((hσ0 m).symm.trans (congrArg σ (hc0 m)))
      range_inter := by
        refine subset_antisymm ?_ ?_
        · rintro y ⟨⟨p, rfl⟩, ⟨q, e⟩⟩
          obtain ⟨h1, -⟩ := htop p q e.symm
          refine ⟨(pr p).2, (hj ⊤ _).trans (Eq.symm ((hjpr p).trans ?_))⟩
          rw [h1]
          rfl
        · rintro y ⟨m, rfl⟩
          exact ⟨⟨_, rfl⟩, ⟨V.incl₀ m, (congrArg σ (hc0 m)).symm.trans
            ((hσ0 m).trans (hj ⊤ m).symm)⟩⟩
      range_union := eq_univ_of_forall hcov
      base₀ := e₀
      base₁ := e₁
      incl₀_comp := fun m => ((hj ⊥ m).trans (hc0 m)).trans
        (congrArg V.incl₀ (he₀ m).symm)
      incl₁_comp := fun m => (hσ1 m).trans (congrArg V.incl₁ (he₁ m).symm)
      charMap₀ := fun p => (hgj p).trans (congrArg V.charMap (by
        show cl (halfLineMk ((0 : unitInterval) * ((pr p).1 : ℝ)), (pr p).2) = V.incl₀ (pr p).2
        rw [Icc.coe_zero, zero_mul, hc0]))
      charMap₁ := fun q => (hgσ q).trans (congrArg V.charMap (hH0 q)) }
  have key := eq_comp_of_gluing hZ hdim hone W (W₀ := weightedCylinder W.base₀) (W₁ := W) hrel
    (E₀ := XManifold.XHomeomorph.refl W.base₀.toXManifold)
    (E₁ := XManifold.XHomeomorph.refl W.base₁.toXManifold) he₀ he₁ r₀ r₁ D
    (fun _ => rfl) (fun _ => rfl) (respectsLagrangian_refl W.base₀)
    (respectsLagrangian_refl W.base₁) (respectsLagrangian_refl W.base₀)
    (fun h₀ h₁ => by
      obtain ⟨β, hβ, hL⟩ := W.isLagrangian₀
      refine ⟨h₀, h₁, β, hβ, ?_⟩
      show W.weight = 0 + W.weight - _
      rw [pushLagrangian_weightedCylinder]
      erw [maslovIndexB_eq_zero_of_isotropic β hL.1 (Or.inl rfl)]
      simp)
    (Mark.Iso.refl a') (Mark.Iso.refl a) (Mark.Iso.refl b) hK hv hv'
  erw [markTransport_refl, markTransport_refl, markTransport_refl] at key
  exact key

open Classical in
/-- **A filling of the cylinder over the outgoing base stacks.** -/
theorem IsFillingValue.stack₁ {a : Mark x W.base₀.toXManifold}
    {b b' : Mark x W.base₁.toXManifold} {F : Filling W.toXCobordism a b}
    {K : Filling W.toXCobordism.xBase₁.cylinderCobordism b b'}
    {F' : Filling W.toXCobordism a b'}
    {v : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b)}
    {vK : obj (markSurface φ c W.base₁ b) →ₗ[k] obj (markSurface φ c W.base₁ b')}
    {v' : obj (markSurface φ c W.base₀ a) →ₗ[k] obj (markSurface φ c W.base₁ b')}
    (hv : IsFillingValue φ c N hN map F v)
    (hK : IsFillingValue (W := weightedCylinder W.base₁) φ c N hN map K vK)
    (hv' : IsFillingValue φ c N hN map F' v') : v' = vK ∘ₗ v := by
  let V := W.toXCobordism
  obtain ⟨cl, hloc, hinj, hc0⟩ := V.exists_baseCollar₁
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := V.exists_collarEmbedding₁ hloc hinj hc0
  obtain ⟨σ, H, hσs, hσinj, -, hσr, hσ0, hH0, hH1, hHc, hHout, hσo⟩ :=
    Canon.exists_collarPushMap hloc hinj
  have hcc : Continuous cl := hloc.contMDiff.continuous
  have hout : ∀ m, V.incl₀ m ∉ range cl := notMem_range_collar hloc hc0
    (V.range_union ▸ subset_union_left) V.disjoint_range.symm
  have hσ1 : ∀ m, σ (V.incl₀ m) = V.incl₀ m := fun m =>
    (hH1 _).symm.trans (hHout 1 _ (hout m))
  let C := V.xBase₁.cylinderCobordism
  let pr : C(C.W, Icc (0 : ℝ) 1 × V.base₁.M) :=
    ⟨fun q => ProdOverHalfSpace.toProd (m := 2)
      (show InstantonFloer.OrientedCylinder.Space 2 V.base₁.M from q),
      (ModelChange.homeomorph _ _ _).symm.continuous⟩
  have hjpr : ∀ q, j q = cl (halfLineMk (1 - ((pr q).1 : ℝ)), (pr q).2) := fun q =>
    hj (pr q).1 (pr q).2
  let P₁ : C(unitInterval × C.W, V.W) :=
    ⟨fun z => cl (halfLineMk ((z.1 : ℝ) * (1 - (pr z.2).1)), (pr z.2).2),
      hcc.comp ((continuous_halfLineMk.comp ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (continuous_subtype_val.comp
          (continuous_fst.comp (pr.continuous.comp continuous_snd)))))).prodMk
          (continuous_snd.comp (pr.continuous.comp continuous_snd)))⟩
  -- where the halves meet
  have hlt : ∀ q, σ q ∉ cl '' {p | halfLineCoord p.1 < 1} := fun q =>
    hσr.subset (mem_range_self q)
  have htop : ∀ p q, j p = σ q → ((pr p).1 : ℝ) = 0 ∧ q = cl (halfLineMk 0, (pr p).2) :=
    fun p q e => by
      have h1 : ((pr p).1 : ℝ) = 0 := le_antisymm (not_lt.1 fun h => hlt q
        ⟨(halfLineMk (1 - ((pr p).1 : ℝ)), (pr p).2),
          (halfLineCoord_mk_of_nonneg (sub_nonneg.2 (pr p).1.2.2)).trans_lt (sub_lt_self _ h),
          (hjpr p).symm.trans e⟩) (pr p).1.2.1
      refine ⟨h1, hσinj (e.symm.trans ?_)⟩
      rw [hjpr, h1, sub_zero, hσ0]
  have hcov : ∀ y, y ∈ range σ ∨ y ∈ range j := fun y => by
    by_cases hy : y ∈ cl '' {p | halfLineCoord p.1 < 1}
    · obtain ⟨p, hp, rfl⟩ := hy
      exact Or.inr ⟨V.xBase₁.slice ⟨1 - halfLineCoord p.1, sub_nonneg.2 (le_of_lt hp),
        sub_le_self _ (halfLineCoord_nonneg _)⟩ p.2, (hj _ _).trans (congrArg cl
          (Prod.ext (by simp only [sub_sub_cancel, halfLineMk_coord]) rfl))⟩
    · exact Or.inl (hσr.symm.subset hy)
  obtain ⟨g, hgσ, hgj, hrel⟩ := exists_homotopicRel_of_pieces (a₁ := ⟨σ, hσs.continuous⟩)
    (a₂ := ⟨j, hjs.continuous⟩) hσinj hjinj hcov H P₁ hH1
    (fun p => by
      show cl (halfLineMk ((1 : unitInterval) * (1 - (pr p).1 : ℝ)), (pr p).2) = j p
      rw [Icc.coe_one, one_mul, hjpr])
    (fun s q p e => by
      obtain ⟨h1, rfl⟩ := htop p q e.symm
      show _ = cl (halfLineMk ((s : ℝ) * (1 - (pr p).1)), (pr p).2)
      rw [hHc, h1, sub_zero, mul_one])
    (B := (𝓡∂ 3).boundary V.W)
    (fun s q hq => by
      rcases V.range_union.symm.subset hq with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain rfl : q = V.incl₀ m := hσinj (hm.symm.trans (hσ1 m).symm)
        exact (hHout s _ (hout m)).trans (hσ1 m).symm
      · refine (hlt q ⟨(halfLineMk 0, m), ?_, (hc0 m).trans hm⟩).elim
        simp)
    (fun s p hp => by
      show cl (halfLineMk ((s : ℝ) * (1 - (pr p).1)), (pr p).2) = j p
      have h0 := halfLineCoord_eq_zero_of_mem_boundary hloc (q := (halfLineMk (1 - ((pr p).1 : ℝ)),
        (pr p).2)) (hjpr p ▸ hp)
      rw [halfLineCoord_mk_of_nonneg (sub_nonneg.2 (pr p).1.2.2)] at h0
      rw [hjpr, h0, mul_zero])
    V.charMap
  have hgB : ∀ y ∈ (𝓡∂ 3).boundary V.W, g y = V.charMap y := fun y hy => by
    obtain ⟨F⟩ := hrel
    exact F.fst_eq_snd hy
  have hb₀ : ∀ m, g (V.incl₀ m) = V.charMap (V.incl₀ m) := fun m =>
    hgB _ (V.range_union.subset (Or.inl ⟨m, rfl⟩))
  have hb₁ : ∀ m, g (V.incl₁ m) = V.charMap (V.incl₁ m) := fun m =>
    hgB _ (V.range_union.subset (Or.inr ⟨m, rfl⟩))
  let g₀ : ∀ p ∈ V.base₀.basepoints, g (V.incl₀ p) = x := fun p hp =>
    (hb₀ p).trans (V.charMap_basepoint₀ p hp)
  let g₁ : ∀ p ∈ V.base₁.basepoints, g (V.incl₁ p) = x := fun p hp =>
    (hb₁ p).trans (V.charMap_basepoint₁ p hp)
  obtain ⟨e₀, e₁, he₀, he₁, r₀, r₁⟩ := exists_xHomeomorph_withCharMap g₀ g₁ hb₀ hb₁
  let D : HQFT.XCobordism.Gluing V C (withCharMap W g g₀ g₁).toXCobordism
      (XManifold.XHomeomorph.refl V.xBase₁) :=
    { j₀ := σ
      j₁ := j
      isClosedEmbedding₀ := hσs.continuous.isClosedEmbedding hσinj
      isClosedEmbedding₁ := hjs.continuous.isClosedEmbedding hjinj
      contMDiff₀ := hσs
      contMDiff₁ := hjs
      isPreserving₀ := (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 fun y => hσo _ y
      isPreserving₁ := hjp
      glue := fun m => (congrArg σ (hc0 m)).symm.trans ((hσ0 m).trans (Eq.symm
        ((hj ⊥ m).trans (congrArg (fun t : ℝ => cl (halfLineMk t, m)) (sub_zero (1 : ℝ))))))
      range_inter := by
        refine subset_antisymm ?_ ?_
        · rintro y ⟨⟨q, rfl⟩, ⟨p, e⟩⟩
          obtain ⟨-, hq⟩ := htop p q e
          exact ⟨(pr p).2, congrArg σ ((hc0 _).symm.trans hq.symm)⟩
        · rintro y ⟨m, rfl⟩
          exact ⟨⟨_, rfl⟩, ⟨V.xBase₁.slice ⊥ m, Eq.symm ((congrArg σ (hc0 m)).symm.trans
            ((hσ0 m).trans (Eq.symm ((hj ⊥ m).trans
              (congrArg (fun t : ℝ => cl (halfLineMk t, m)) (sub_zero (1 : ℝ)))))))⟩⟩
      range_union := eq_univ_of_forall hcov
      base₀ := e₀
      base₁ := e₁
      incl₀_comp := fun m => (hσ1 m).trans (congrArg V.incl₀ (he₀ m).symm)
      incl₁_comp := fun m => ((hj ⊤ m).trans
        ((congrArg (fun t : ℝ => cl (halfLineMk t, m)) (sub_self (1 : ℝ))).trans (hc0 m))).trans
        (congrArg V.incl₁ (he₁ m).symm)
      charMap₀ := fun q => (hgσ q).trans (congrArg V.charMap (hH0 q))
      charMap₁ := fun p => (hgj p).trans (congrArg V.charMap (by
        show cl (halfLineMk ((0 : unitInterval) * (1 - (pr p).1 : ℝ)), (pr p).2) =
          V.incl₁ (pr p).2
        rw [Icc.coe_zero, zero_mul, hc0])) }
  have key := eq_comp_of_gluing hZ hdim hone W (W₀ := W) (W₁ := weightedCylinder W.base₁) hrel
    (E₀ := XManifold.XHomeomorph.refl W.base₀.toXManifold)
    (E₁ := XManifold.XHomeomorph.refl W.base₁.toXManifold) he₀ he₁ r₀ r₁ D
    (fun _ => rfl) (fun _ => rfl) (respectsLagrangian_refl W.base₀)
    (respectsLagrangian_refl W.base₁) (respectsLagrangian_refl W.base₁)
    (fun h₀ h₁ => by
      obtain ⟨β, hβ, hL⟩ := W.isLagrangian₁
      refine ⟨h₀, h₁, β, hβ, ?_⟩
      show W.weight = W.weight + 0 - _
      rw [pullLagrangian_weightedCylinder]
      erw [respectsLagrangian_refl W.base₁, maslovIndexB_eq_zero_of_isotropic β hL.1 (Or.inr rfl)]
      simp)
    (Mark.Iso.refl a) (Mark.Iso.refl b) (Mark.Iso.refl b') hv hK hv'
  erw [markTransport_refl, markTransport_refl, markTransport_refl] at key
  exact key

end DefectTQFT.SurgeryHQFT

end
