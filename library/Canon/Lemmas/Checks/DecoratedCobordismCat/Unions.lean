/-
Maps on disjoint unions of decorated cobordisms.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.Checks.DecoratedCobordismCat.MappingCylinders
import Canon.Lemmas.DGGPR.LawsHold.Natural

/-!
# Maps on disjoint unions of decorated cobordisms

The figure and the class of a disjoint union are carried along a map as soon as those of the two
pieces are.  Hence the associativity, the symmetry and the unit of the disjoint union of surfaces
carry disjoint unions of decorated cobordisms to disjoint unions.

## Main results

* `Checks.Cob.map_figure_union`, `Checks.Cob.isPullbackOn_union`: figures and classes along a map.
* `Checks.Cob.isDisjointUnion_reading_assoc`, `Checks.Cob.isDisjointUnion_reading_comm`,
  `Checks.Cob.isDisjointUnion_reading_empty`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP CGP.DecoratedCobordism Set

noncomputable section

namespace Checks.Cob

variable {r : ℕ} [NeZero r] {S₁ S₂ S₃ T₁ T₂ T₃ : DecoratedSurface r}
  {M₁ : DecoratedCobordism S₁ T₁} {M₂ : DecoratedCobordism S₂ T₂} {M₃ : DecoratedCobordism S₃ T₃}
  {X : DecoratedCobordism (S₁.sum S₂) (T₁.sum T₂)}
  {ψ : (M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    X.toBordismB.carrier}

/-- The inclusion of the first piece is differentiable. -/
theorem mdifferentiable_inl : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inl) :=
  fun _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _)

/-- The inclusion of the second piece is differentiable. -/
theorem mdifferentiable_inr : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inr) :=
  fun _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _)

/-- The image of the figure of a disjoint union consists of the images of the two figures. -/
theorem map_figure_union
    (h₁ : X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1)
    (h₂ : X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2)
    {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]
    {a : X.toBordismB.carrier → Z} (ha : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a) :
    (X.graph.figure.map a).1 = (M₁.graph.figure.map (a ∘ ψ ∘ Sum.inl)).1 ∪
        (M₂.graph.figure.map (a ∘ ψ ∘ Sum.inr)).1 ∧
      (X.graph.figure.map a).2 = (M₁.graph.figure.map (a ∘ ψ ∘ Sum.inl)).2 ∪
        (M₂.graph.figure.map (a ∘ ψ ∘ Sum.inr)).2 := by
  rw [← ManifoldFigure.map_map _ a _ (fun z _ => mdifferentiable_inl z.1) fun z _ => ha _,
    ← ManifoldFigure.map_map _ a _ (fun z _ => mdifferentiable_inr z.1) fun z _ => ha _]
  exact ⟨(congrArg (image _) h₁).trans (image_union _ _ _),
    (congrArg (image _) h₂).trans (image_union _ _ _)⟩

/-- A class which pulls back to the classes of the two pieces pulls back to the class of their
disjoint union. -/
theorem isPullbackOn_union
    (hψ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    (h₁ : X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1)
    (h₂ : X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2)
    (hl : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ψ ∘ Sum.inl)
      M₁.cohomologyClass X.cohomologyClass)
    (hr : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ψ ∘ Sum.inr)
      M₂.cohomologyClass X.cohomologyClass)
    {Z : Type} [TopologicalSpace Z] {P : Set Z} {B : Set ↥Pᶜ}
    {c : relativeCohomology ℤ ↥Pᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) B 1}
    {a : X.toBordismB.carrier → Z} (ha : Continuous a)
    (hal : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (a ∘ ψ ∘ Sum.inl) M₁.cohomologyClass c)
    (har : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (a ∘ ψ ∘ Sum.inr) M₂.cohomologyClass c) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 a
      X.cohomologyClass c := by
  obtain ⟨ι₁, hι₁, hv₁, hc₁⟩ := hl
  obtain ⟨ι₂, hι₂, hv₂, hc₂⟩ := hr
  obtain ⟨κ₁, hκ₁, hu₁, hd₁⟩ := hal
  obtain ⟨κ₂, hκ₂, hu₂, hd₂⟩ := har
  have hs := support_eq_of_figure_eq hψ h₁ h₂
  -- every point outside the graph lies in one of the pieces, outside its graph
  have key : ∀ w : ↥(X.graph.support)ᶜ, (∃ x, ι₁ x = w) ∨ ∃ x, ι₂ x = w := by
    intro w
    obtain ⟨x | x, hx⟩ := ψ.surjective w.1
    · exact Or.inl ⟨⟨x, fun h => w.2 (hs.superset (Or.inl ⟨x, h, hx⟩))⟩,
        Subtype.ext ((hv₁ _).trans hx)⟩
    · exact Or.inr ⟨⟨x, fun h => w.2 (hs.superset (Or.inr ⟨x, h, hx⟩))⟩,
        Subtype.ext ((hv₂ _).trans hx)⟩
  have e₁ : ∀ x, a (ι₁ x) = κ₁ x := fun x => (congrArg a (hv₁ x)).trans (hu₁ x).symm
  have e₂ : ∀ x, a (ι₂ x) = κ₂ x := fun x => (congrArg a (hv₂ x)).trans (hu₂ x).symm
  have hP : ∀ w : ↥(X.graph.support)ᶜ, a w ∈ Pᶜ := by
    intro w
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := key w
    · exact e₁ x ▸ (κ₁ x).2
    · exact e₂ x ▸ (κ₂ x).2
  let Q : C(↥(X.graph.support)ᶜ, ↥Pᶜ) :=
    ⟨fun w => ⟨a w, hP w⟩, (ha.comp continuous_subtype_val).subtype_mk _⟩
  have hQ₁ : Q.comp ι₁ = κ₁ := ContinuousMap.ext fun x => Subtype.ext (e₁ x)
  have hQ₂ : Q.comp ι₂ = κ₂ := ContinuousMap.ext fun x => Subtype.ext (e₂ x)
  have hQ : MapsTo Q X.graph.basePoints B := by
    intro w hw
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := key w
    · exact congrFun (congrArg DFunLike.coe hQ₁) x ▸
        hκ₁ (mem_basePoints_of_inl_mem hψ (hv₁ x) hw)
    · exact congrFun (congrArg DFunLike.coe hQ₂) x ▸
        hκ₂ (mem_basePoints_of_inr_mem hψ (hv₂ x) hw)
  refine ⟨Q, hQ, fun _ => rfl, sub_eq_zero.1
    (eq_zero_of_map_inl_inr hψ h₁ h₂ hv₁ hv₂ hι₁ hι₂ _ ?_ ?_)⟩
  · rw [map_sub, sub_eq_zero, hc₁, relativeCohomology.map_map ℤ _ 1 Q ι₁ hQ hι₁ _ (hQ.comp hι₁),
      relativeCohomology.map_congr ℤ _ 1 _ hκ₁ hQ₁, hd₁]
  · rw [map_sub, sub_eq_zero, hc₂, relativeCohomology.map_map ℤ _ 1 Q ι₂ hQ hι₂ _ (hQ.comp hι₂),
      relativeCohomology.map_congr ℤ _ 1 _ hκ₂ hQ₂, hd₂]

/-- Three bordisms have one disjoint union, up to the associativity of the disjoint union of
surfaces. -/
theorem exists_isBordismEquiv_assoc {m : ℕ} {F₁ F₂ F₃ G₁ G₂ G₃ : ClosedOrientedManifold m}
    {W₁ : BordismB F₁ G₁} {W₂ : BordismB F₂ G₂} {W₃ : BordismB F₃ G₃}
    {A : BordismB (F₁.sum F₂) (G₁.sum G₂)} {B : BordismB (F₂.sum F₃) (G₂.sum G₃)}
    {Y : BordismB (F₁.sum (F₂.sum F₃)) (G₁.sum (G₂.sum G₃))}
    {a : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ A.carrier}
    {b : (W₂.sum W₃).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier}
    {y : (W₁.sum B).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Y.carrier}
    (ha : IsBordismEquiv (W₁.sum W₂) A a) (hb : IsBordismEquiv (W₂.sum W₃) B b)
    (hy : IsBordismEquiv (W₁.sum B) Y y) :
    ∃ θ : (A.sum W₃).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Y.carrier,
      IsBordismEquiv (A.sum W₃) ((Y.relabelIn (ClosedOrientedManifold.sumAssoc F₁ F₂ F₃)
        (ClosedOrientedManifold.preserves_sumAssoc _ _ _)).relabelOut
          (ClosedOrientedManifold.sumAssoc G₁ G₂ G₃).symm
          (ClosedOrientedManifold.preserves_sumAssoc_symm _ _ _)) θ ∧
      (θ ∘ Sum.inl) ∘ a ∘ Sum.inl = y ∘ Sum.inl ∧
      (θ ∘ Sum.inl) ∘ a ∘ Sum.inr = (y ∘ Sum.inr) ∘ b ∘ Sum.inl ∧
      θ ∘ Sum.inr = (y ∘ Sum.inr) ∘ b ∘ Sum.inr := by
  let α := Diffeomorph.sumAssoc (𝓡∂ (m + 1)) W₁.carrier ∞ W₂.carrier W₃.carrier
  have k₁ := DGGPR.isBordismEquiv_sumCongr ha.symm (isBordismEquiv_refl W₃)
  have k₂ := DGGPR.isBordismEquiv_relabelOut (DGGPR.isBordismEquiv_relabelIn
    ((DGGPR.isBordismEquiv_sumCongr (isBordismEquiv_refl W₁) hb).trans hy)
    (ClosedOrientedManifold.sumAssoc F₁ F₂ F₃) (ClosedOrientedManifold.preserves_sumAssoc _ _ _))
    (ClosedOrientedManifold.sumAssoc G₁ G₂ G₃).symm
    (ClosedOrientedManifold.preserves_sumAssoc_symm _ _ _)
  have k₃ : IsBordismEquiv ((W₁.sum W₂).sum W₃) (((W₁.sum (W₂.sum W₃)).relabelIn
      (ClosedOrientedManifold.sumAssoc F₁ F₂ F₃)
      (ClosedOrientedManifold.preserves_sumAssoc _ _ _)).relabelOut
        (ClosedOrientedManifold.sumAssoc G₁ G₂ G₃).symm
        (ClosedOrientedManifold.preserves_sumAssoc_symm _ _ _)) α := by
    refine DGGPR.isBordismEquiv_of_forall (Manifold.Orientation.preserves_sumAssoc _ _ _) ?_ ?_ <;>
      rintro ⟨t, (x | x) | x⟩ <;> rfl
  refine ⟨_, (k₁.trans k₃).trans k₂, funext fun x => ?_, funext fun x => ?_, rfl⟩
  · exact congrArg (fun z => y (Sum.map id b (α (Sum.inl z)))) (a.symm_apply_apply _)
  · exact congrArg (fun z => y (Sum.map id b (α (Sum.inl z)))) (a.symm_apply_apply _)

/-- **Three decorated cobordisms have one disjoint union**, up to the associativity of the disjoint
union of surfaces. -/
theorem isDisjointUnion_reading_assoc {A : DecoratedCobordism (S₁.sum S₂) (T₁.sum T₂)}
    {B : DecoratedCobordism (S₂.sum S₃) (T₂.sum T₃)}
    {Y : DecoratedCobordism (S₁.sum (S₂.sum S₃)) (T₁.sum (T₂.sum T₃))}
    (hA : M₁.IsDisjointUnion M₂ A) (hB : M₂.IsDisjointUnion M₃ B) (hY : M₁.IsDisjointUnion B Y) :
    A.IsDisjointUnion M₃ (reading (.sumAssoc S₁ S₂ S₃) (.sumAssoc T₁ T₂ T₃) Y) := by
  have hid := isPullbackOn_id_reading (.sumAssoc S₁ S₂ S₃) (.sumAssoc T₁ T₂ T₃) Y
  obtain ⟨a, ha, ha₁, ha₂, hal, har, hwa⟩ := hA
  obtain ⟨b, hb, hb₁, hb₂, hbl, hbr, hwb⟩ := hB
  obtain ⟨y, hy, hy₁, hy₂, hyl, hyr, hwy⟩ := hY
  obtain ⟨θ, hθ, e₁, e₂, e₃⟩ := exists_isBordismEquiv_assoc ha hb hy
  have fA := map_figure_union ha₁ ha₂ (a := θ ∘ Sum.inl) fun _ =>
    (Manifold.mdifferentiableAt_comp_inl θ _).2 (θ.mdifferentiable (by simp) _)
  have fB := map_figure_union hb₁ hb₂ (a := y ∘ Sum.inr) mdifferentiable_inr
  rw [e₁, e₂] at fA
  have g₁ : Y.graph.figure.1 = (A.graph.figure.map (θ ∘ Sum.inl)).1 ∪
      (M₃.graph.figure.map (θ ∘ Sum.inr)).1 := by
    rw [fA.1, e₃, union_assoc]
    exact hy₁.trans (congrArg (_ ∪ ·) fB.1)
  have g₂ : Y.graph.figure.2 = (A.graph.figure.map (θ ∘ Sum.inl)).2 ∪
      (M₃.graph.figure.map (θ ∘ Sum.inr)).2 := by
    rw [fA.2, e₃, union_assoc]
    exact hy₂.trans (congrArg (_ ∪ ·) fB.2)
  have c₁ := isPullbackOn_union ha ha₁ ha₂ hal har (θ.continuous.comp continuous_inl)
    (e₁ ▸ hyl) (e₂ ▸ hbl.trans hyr)
  have c₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (θ ∘ Sum.inr) M₃.cohomologyClass Y.cohomologyClass := e₃ ▸ hbr.trans hyr
  exact ⟨θ, hθ, g₁, g₂, c₁.trans hid, c₂.trans hid, hwy.trans (by rw [hwa, hwb, add_assoc])⟩

/-- **Two decorated cobordisms have one disjoint union**, up to the symmetry of the disjoint union
of surfaces. -/
theorem isDisjointUnion_reading_comm {Y : DecoratedCobordism (S₂.sum S₁) (T₂.sum T₁)}
    (hY : M₂.IsDisjointUnion M₁ Y) :
    M₁.IsDisjointUnion M₂ (reading (.sumComm S₁ S₂) (.sumComm T₁ T₂) Y) := by
  have hid := isPullbackOn_id_reading (.sumComm S₁ S₂) (.sumComm T₁ T₂) Y
  obtain ⟨y, hy, hy₁, hy₂, hyl, hyr, hwy⟩ := hY
  let σ := Diffeomorph.sumComm (𝓡∂ (2 + 1)) M₁.toBordismB.carrier ∞ M₂.toBordismB.carrier
  have k₁ := DGGPR.isBordismEquiv_relabelOut (DGGPR.isBordismEquiv_relabelIn hy
    (SurfaceIso.sumComm S₁ S₂).toDiffeomorph (SurfaceIso.sumComm S₁ S₂).preserves)
    (SurfaceIso.sumComm T₁ T₂).symm.toDiffeomorph (SurfaceIso.sumComm T₁ T₂).symm.preserves
  have k₂ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB)
      (((M₂.toBordismB.sum M₁.toBordismB).relabelIn (SurfaceIso.sumComm S₁ S₂).toDiffeomorph
        (SurfaceIso.sumComm S₁ S₂).preserves).relabelOut
          (SurfaceIso.sumComm T₁ T₂).symm.toDiffeomorph
          (SurfaceIso.sumComm T₁ T₂).symm.preserves) σ := by
    refine DGGPR.isBordismEquiv_of_forall (Manifold.Orientation.preserves_sumSwap _ _) ?_ ?_ <;>
      rintro ⟨t, x | x⟩ <;> rfl
  exact ⟨σ.trans y, k₂.trans k₁, hy₁.trans (union_comm _ _), hy₂.trans (union_comm _ _),
    hyr.trans hid, hyl.trans hid, hwy.trans (add_comm _ _)⟩

/-- **A decorated cobordism is its disjoint union with the identity of the empty surface**, up to
the unit of the disjoint union of surfaces. -/
theorem isDisjointUnion_reading_empty (M : DecoratedCobordism S₁ T₁)
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞)) :
    M.IsDisjointUnion I (reading (.sumEmpty S₁) (.sumEmpty T₁) M) := by
  have hid := isPullbackOn_id_reading (.sumEmpty S₁) (.sumEmpty T₁) M
  have hw : I.weight = 0 := hI.choose_spec.2.2.2
  have hE := hI.isEmpty
  let σ : (M.toBordismB.sum I.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    M.toBordismB.carrier := Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞
  have k : IsBordismEquiv (M.toBordismB.sum I.toBordismB)
      ((M.toBordismB.relabelIn (SurfaceIso.sumEmpty S₁).toDiffeomorph
        (SurfaceIso.sumEmpty S₁).preserves).relabelOut (SurfaceIso.sumEmpty T₁).symm.toDiffeomorph
          (SurfaceIso.sumEmpty T₁).symm.preserves) σ := by
    refine DGGPR.isBordismEquiv_of_forall (Manifold.Orientation.preserves_sumEmpty _ _) ?_ ?_ <;>
      rintro ⟨t, x | x⟩ <;> first | rfl | exact isEmptyElim x
  have g : M.graph.figure.map (σ ∘ Sum.inl) = M.graph.figure := ManifoldFigure.map_id _
  have g₁ : M.graph.figure.1 = (M.graph.figure.map (σ ∘ Sum.inl)).1 ∪
      (I.graph.figure.map (σ ∘ Sum.inr)).1 := by
    rw [g, eq_comm, union_eq_left]
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim w.1
  have g₂ : M.graph.figure.2 = (M.graph.figure.map (σ ∘ Sum.inl)).2 ∪
      (I.graph.figure.map (σ ∘ Sum.inr)).2 := by
    rw [g, eq_comm, union_eq_left]
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
  refine ⟨σ, k, g₁, g₂, hid, ?_, (add_zero _).symm.trans (congrArg _ hw.symm)⟩
  exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x => isEmptyElim x.1,
    fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩

end Checks.Cob
