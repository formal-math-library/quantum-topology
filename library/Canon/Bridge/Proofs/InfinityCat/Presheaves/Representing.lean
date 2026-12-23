import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.FibreHomSpace
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Corepresentable
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# Functors with a universal element corepresent evaluation

Let `f : X ⟶ E` be a functor and `η : e ⟶ f x` a universal arrow from `e` to `f`.  Suppose `e`
detects colimits of constant diagrams: a family of arrows out of `e`, indexed by a slice of `X`
over `d` from `x`, whose map to `Map(e, f d)` is a weak equivalence is a colimit cocone.  Then
`(f, η)` corepresents evaluation at `x`: the comparison with the pointwise left extension of `e`
from `x` is invertible, its components being maps between two colimits of one diagram.  For `e`
the point of the spaces this is the Yoneda lemma for a given representable functor.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2.

## Main results

* `InfinityCat.exists_cls_sliceCylinder_eq`: the colimit cocone of an extension from a vertex, as
  composite of the unit and the image of the maps out of the vertex.
* `InfinityCat.exists_universalArrow_evalAt_of_isUniversalArrow`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage homOfVertex diagramVertex)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase toSlice)
open InfinityCat.KanExtensions (HasColimitsAlong IsExtendedAt sliceCylinder)

universe u

noncomputable section

namespace InfinityCat

open MapSpace

variable {X E : SSet.{u}}

/-- The projection of the slice cylinder of the collage is the collapsing cylinder of the slice. -/
theorem whiskerRight_sliceCylinder_proj (x d : X _⦋0⦌) :
    toSlice (SSet.const x : Δ[0] ⟶ X) d ▷ Δ[1] ≫
        sliceCylinder (IsSource _) ((inclBase (SSet.const x : Δ[0] ⟶ X)).app _ d) ≫ proj _ =
      ((SSet.baseChange.complex (SSet.const x : Δ[0] ⟶ X) (SSet.overVertex.forget d)).ι ≫
        fst _ _) ▷ Δ[1] ≫ altSliceOver.slimCocone d := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ ↦ ?_
  change X.map _ z.1.1.1 = X.map _ (X.map _ z.1.1.1)
  rw [← Functor.map_comp_apply]
  refine congrArg (fun g ↦ X.map g z.1.1.1) (Quiver.Hom.unop_inj ?_)
  ext i : 3
  exact (SSet.overVertex.collapseExtend_castSucc _ i).symm

variable [SSet.Quasicategory X] [SSet.Quasicategory E]

/-- For a map out of the collage of a vertex `x` with value `e` on the source, the cylinder over
the slice at `d` is a family of arrows from `e` whose class is that of the unit followed by the
image of the arrows `x ⟶ d`, which form a space weakly equivalent to the slice. -/
theorem exists_cls_sliceCylinder_eq (x d : X _⦋0⦌) {e : E _⦋0⦌}
    {G : mapCollage (SSet.const x : Δ[0] ⟶ X) ⟶ E} (hG : inclSource _ ≫ G = SSet.const e)
    {η : SSet.Edge e ((inclBase _ ≫ G).app _ x)}
    (hη : η.edge = SSet.yonedaEquiv
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        inclSource _ ▷ Δ[1] ≫ toBase _ ≫ G)) :
    ∃ (ψ : (SSet.baseChange.complex (SSet.const x : Δ[0] ⟶ X) (SSet.overVertex.forget d) :
        SSet.{u}) ⟶ SSet.mapSpace X x d),
      Canon.IsWeakEquivalence ψ ∧
      ∃ (k₀ : SSet.ι₀ ≫ toSlice (SSet.const x : Δ[0] ⟶ X) d ▷ Δ[1] ≫
          sliceCylinder (IsSource _) ((inclBase _).app _ d) ≫ G = SSet.const e)
        (k₁ : SSet.ι₁ ≫ toSlice (SSet.const x : Δ[0] ⟶ X) d ▷ Δ[1] ≫
          sliceCylinder (IsSource _) ((inclBase _).app _ d) ≫ G =
            SSet.const ((inclBase _ ≫ G).app _ d)),
        MapEdge.cls _ k₀ k₁ = edgeCls η _ ≫ imageCls (inclBase _ ≫ G) ψ := by
  let j : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let M := (SSet.baseChange.complex j (SSet.overVertex.forget d) : SSet.{u})
  let N : (SSet.baseChange.complex j (SSet.overVertex.forget d)).toSSet ⟶
      SSet.overVertex d := (SSet.baseChange.complex j (SSet.overVertex.forget d)).ι ≫ fst _ _
  let V := SSet.vertexFibre (SSet.overVertex.forget d) j
  have hN : N ≫ SSet.overVertex.forget d = SSet.const x := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact z.2
  let π : M ⟶ (V : SSet.{u}) := (SSet.isPullback_vertexFibre _ j).lift N
    (SSet.stdSimplex.isTerminalObj₀.from M) (by rw [hN, SSet.comp_const])
  have hπ : π ≫ V.ι = N := (SSet.isPullback_vertexFibre _ j).lift_fst _ _ _
  have : IsIso π := by
    have : ∀ m, IsIso (π.app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · intro z z' h
      refine Subtype.ext (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
      have h' := congrArg (V.ι.app m) h
      rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hπ] at h'
    · intro v
      let c : (Δ[0] : SSet.{u}).obj m := (SSet.stdSimplex.isTerminalObj₀.from (V : SSet.{u})).app m v
      have hc : (SSet.overVertex.forget d).app m v.1 = j.app m c :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (SSet.isPullback_vertexFibre _ j).w m) v
      refine ⟨⟨(v.1, c), hc⟩, ?_⟩
      refine Subtype.ext ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hπ m) _)
  obtain ⟨φ, hφ, hφw⟩ := KanExtensions.exists_fibre_toHomSpace x d (σ := j) rfl
  refine ⟨π ≫ φ, (Canon.IsWeakEquivalence.of_isIso π).comp hφw, ?_⟩
  let c : M ⊗ Δ[1] ⟶ mapCollage j := toSlice j d ▷ Δ[1] ≫
    sliceCylinder (IsSource j) ((inclBase j).app _ d)
  have hc₀ : SSet.ι₀ ≫ c = SSet.stdSimplex.isTerminalObj₀.from M ≫ inclSource j := by
    simp only [c]
    rw [SSet.ι₀_comp_assoc, KanExtensions.ι₀_sliceCylinder, ← Category.assoc, Category.assoc]
    refine (SSet.mapCollage.toSlice_forget j d).trans ?_
    rw [← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc₁ : SSet.ι₁ ≫ c = SSet.const ((inclBase j).app _ d) := by
    simp only [c]
    rw [SSet.ι₁_comp_assoc, KanExtensions.ι₁_sliceCylinder, SSet.comp_const]
  have hψ : MapSpace.family (π ≫ φ) = c ≫ proj j := by
    rw [MapSpace.family, whiskerRight_comp_mapSpaceEval,
      show lift (snd M Δ[1]) (fst M Δ[1]) = (β_ M Δ[1]).hom from rfl]
    refine (congrArg ((β_ M Δ[1]).hom ≫ ·) (SSet.homSpaceCylinder_comp π φ)).trans ?_
    rw [← BraidedCategory.braiding_naturality_left_assoc, hφ, ← comp_whiskerRight_assoc, hπ]
    exact (whiskerRight_sliceCylinder_proj x d).symm.trans (Category.assoc _ _ _).symm
  have k₀ : SSet.ι₀ ≫ c ≫ G = SSet.const e := by
    rw [reassoc_of% hc₀, hG, SSet.comp_const]
  have k₁ : SSet.ι₁ ≫ c ≫ G = SSet.const ((inclBase j ≫ G).app _ d) := by
    rw [reassoc_of% hc₁, SSet.const_comp]
    rfl
  refine ⟨by simpa only [c, Category.assoc] using k₀, by simpa only [c, Category.assoc] using k₁,
    ?_⟩
  let Φ : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ E := c ▷ Δ[1] ≫ toBase j ≫ G
  let b : M ⊗ Δ[1] ⟶ E := fst M Δ[1] ≫ SSet.const ((inclBase j ≫ G).app _ d)
  have hb₀ : SSet.ι₀ ≫ b = SSet.const ((inclBase j ≫ G).app _ d) := by
    simp only [b]; rw [SSet.ι₀_fst_assoc]
  have hb₁ : SSet.ι₁ ≫ b = SSet.const ((inclBase j ≫ G).app _ d) := by
    simp only [b]; rw [SSet.ι₁_fst_assoc]
  have sq := MapEdge.cls_square Φ (c ≫ G) b
    (snd M Δ[1] ≫ SSet.yonedaEquiv.symm η.edge)
    (family (π ≫ φ) ≫ inclBase j ≫ G)
    k₀ k₁ hb₀ hb₁ (ι₀_snd_edge η M) (ι₁_snd_edge η M)
    (by rw [← Category.assoc, ι₀_family, SSet.const_comp])
    (by rw [← Category.assoc, ι₁_family, SSet.const_comp])
    (by
      simp only [Φ]
      rw [SSet.ι₀_comp_assoc, reassoc_of% SSet.mapCollage.ι₀_toBase])
    (by
      simp only [Φ, b]
      rw [← comp_whiskerRight_assoc, hc₁,
        show (SSet.const ((inclBase j).app _ d) : M ⟶ mapCollage j) =
          SSet.const d ≫ inclBase j from (SSet.const_comp _ _).symm,
        comp_whiskerRight_assoc, reassoc_of% SSet.mapCollage.inclBase_toBase,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, SSet.comp_const, SSet.const_comp,
        SSet.comp_const])
    (by
      simp only [Φ]
      rw [← comp_whiskerRight_assoc, hc₀, hη, Equiv.symm_apply_apply, comp_whiskerRight_assoc]
      simp only [← Category.assoc]
      congr 3)
    (by
      simp only [Φ]
      rw [SSet.ι₁_comp_assoc, reassoc_of% SSet.mapCollage.ι₁_toBase, reassoc_of% hψ])
  rw [show MapEdge.cls b hb₀ hb₁ = 𝟙 _ from MapEdge.cls_fst _ hb₀ hb₁, Category.comp_id] at sq
  simpa only [c, Category.assoc, edgeCls, imageCls] using sq

/-- If `η : e ⟶ f x` is universal for `f` and `e` detects colimits of constant diagrams on the
slices out of `x`, then `(f, η)` is universal for evaluation at `x`. -/
theorem exists_universalArrow_evalAt_of_isUniversalArrow (x : X _⦋0⦌) (f : X ⟶ E) {e : E _⦋0⦌}
    (η : SSet.Edge e (f.app _ x)) (hη : IsUniversalArrow f η)
    (hcol : ∀ F : Δ[0] ⟶ E, HasColimitsAlong (SSet.const x) F)
    (hgen : ∀ (d : X _⦋0⦌)
      (χ : (SSet.baseChange.complex (SSet.const x : Δ[0] ⟶ X) (SSet.overVertex.forget d) :
        SSet.{u}) ⟶ SSet.mapSpace E e (f.app _ d)),
        Canon.IsWeakEquivalence χ → SSet.IsColimitCylinder (family χ) (f.app _ d)) :
    ∃ ψ : SSet.Edge e ((SSet.evalAt E x).app _ (diagramVertex f)),
      ψ.edge = η.edge ∧ IsUniversalArrow (SSet.evalAt E x) ψ := by
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have := SSet.mapCollage.quasicategory (SSet.const x : Δ[0] ⟶ X)
  obtain ⟨G, hGs, hGext, θ, hθ, hu⟩ := exists_universalArrow_evalAt x hcol e
  let g := inclBase (SSet.const x : Δ[0] ⟶ X) ≫ G
  have hfx : (SSet.evalAt E x).app _ (diagramVertex f) = f.app _ x :=
    SSet.evalAt_app_diagramVertex f x
  let ψ : SSet.Edge e ((SSet.evalAt E x).app _ (diagramVertex f)) :=
    SSet.Edge.mk η.edge η.src_eq (η.tgt_eq.trans hfx.symm)
  obtain ⟨γ, ⟨s⟩⟩ := hu.exists_compStruct ψ
  refine ⟨ψ, rfl, IsUniversalArrow.of_compStruct s ?_ hu⟩
  -- the components of the comparison are invertible
  refine (isInvertibleEdge_iff_isEquivalenceEdge γ).2
    (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' γ.edge) rfl
      ((SSet.isEquivalenceEdge_iff_evalVertex γ.edge).2 fun d ↦ ?_))
  let θ' : SSet.Edge e (g.app _ x) :=
    SSet.Edge.mk θ.edge θ.src_eq (θ.tgt_eq.trans (SSet.evalAt_app_diagramVertex g x))
  obtain ⟨π, hπ, k₀, k₁, hk⟩ := exists_cls_sliceCylinder_eq x d hGs (η := θ') hθ
  let a : ∀ k : X _⦋0⦌, SSet.Edge (g.app _ k) (f.app _ k) := fun k ↦
    SSet.Edge.mk (γ.map (SSet.evalAt E k)).edge
      ((γ.map (SSet.evalAt E k)).src_eq.trans (SSet.evalAt_app_diagramVertex g k))
      ((γ.map (SSet.evalAt E k)).tgt_eq.trans (SSet.evalAt_app_diagramVertex f k))
  have sx : SSet.Edge.CompStruct θ' (a x) η :=
    SSet.Edge.CompStruct.mk s.simplex s.d₂ s.d₀ s.d₁
  let h : X ⊗ Δ[1] ⟶ E := uncurry (SSet.yonedaEquiv.symm γ.edge)
  have hat : ∀ k : X _⦋0⦌, lift (SSet.const k) (𝟙 Δ[1]) ≫ h =
      SSet.yonedaEquiv.symm (a k).edge := fun k ↦ by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    show _ = (SSet.evalAt E k).app _ γ.edge
    rw [← SSet.yonedaEquiv.apply_symm_apply γ.edge, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    simp only [h, SSet.evalAt, uncurry_eq]
    simp only [← Category.assoc]
    congr 1
  have h₀ : SSet.ι₀ ≫ h = g := by
    have e := congrArg SSet.yonedaEquiv.symm γ.src_eq
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at e
    simp only [diagramVertex, Equiv.symm_apply_apply] at e
    have e' := congrArg (fun k ↦ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ uncurry k) e
    rw [uncurry_curry, uncurry_natural_left, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp] at e'
    refine Eq.trans ?_ e'
    simp only [h, ← Category.assoc]
    congr 1
  have h₁ : SSet.ι₁ ≫ h = f := by
    have e := congrArg SSet.yonedaEquiv.symm γ.tgt_eq
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at e
    simp only [diagramVertex, Equiv.symm_apply_apply] at e
    have e' := congrArg (fun k ↦ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ uncurry k) e
    rw [uncurry_curry, uncurry_natural_left, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp] at e'
    refine Eq.trans ?_ e'
    simp only [h, ← Category.assoc]
    congr 1
  let M := (SSet.baseChange.complex (SSet.const x : Δ[0] ⟶ X) (SSet.overVertex.forget d) :
    SSet.{u})
  -- naturality of the comparison in the arrows out of `x`
  have nat : imageCls g π ≫ edgeCls (a d) M = edgeCls (a x) M ≫ imageCls f π :=
    MapEdge.cls_square (family π ▷ Δ[1] ≫ h) (family π ≫ g)
      (snd M Δ[1] ≫ SSet.yonedaEquiv.symm (a d).edge)
      (snd M Δ[1] ≫ SSet.yonedaEquiv.symm (a x).edge) (family π ≫ f)
      (by rw [← Category.assoc, ι₀_family, SSet.const_comp])
      (by rw [← Category.assoc, ι₁_family, SSet.const_comp])
      (ι₀_snd_edge (a d) M) (ι₁_snd_edge (a d) M) (ι₀_snd_edge (a x) M) (ι₁_snd_edge (a x) M)
      (by rw [← Category.assoc, ι₀_family, SSet.const_comp])
      (by rw [← Category.assoc, ι₁_family, SSet.const_comp])
      (by rw [SSet.ι₀_comp_assoc, h₀])
      (by
        rw [← comp_whiskerRight_assoc, ι₁_family, ← hat d, ← Category.assoc (snd M Δ[1])]
        congr 1)
      (by
        rw [← comp_whiskerRight_assoc, ι₀_family, ← hat x, ← Category.assoc (snd M Δ[1])]
        congr 1)
      (by rw [SSet.ι₁_comp_assoc, h₁])
  obtain ⟨φ, hφ, hφe⟩ := hη d
  obtain ⟨φ', ⟨l⟩, ⟨r⟩⟩ := hφe
  have hw : Canon.IsWeakEquivalence (π ≫ φ) :=
    hπ.comp (Canon.IsWeakEquivalence.of_homotopy_inverse φ φ' l r)
  have tri : MapEdge.cls _ k₀ k₁ ≫ edgeCls (a d) M = MapSpace.cls (π ≫ φ) := by
    rw [hk, Category.assoc, nat, ← Category.assoc, edgeCls_comp sx, IsComparisonMap.cls_comp hφ]
  obtain ⟨T, hT₂, hT₀, hT₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 tri
  refine SSet.isEquivalenceEdge_of_edge_eq (e := a d) rfl
    (SSet.IsColimitCylinder.isEquivalenceEdge_of_triangle T (a d) ?_ ?_ hT₀)
  · rw [hT₂]
    exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ (hGext d)
  · rw [hT₁]
    exact hgen d _ hw

end InfinityCat
