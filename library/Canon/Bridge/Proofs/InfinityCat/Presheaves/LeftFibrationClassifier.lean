import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Collage
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Extension
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointSlice
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UnderObjectsFibre
import Canon.Bridge.Proofs.InfinityCat.Sifted.LeftBaseChange
import Canon.InfinityFoundations.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Small left fibrations are classified by functors to spaces

Let `p : E ⟶ B` be a left fibration with small fibres over a quasicategory.  The left
Kan extension of the constant functor at the point along `p` classifies `p`: its value at `b` is
the colimit of the point on the slice of `E` over `b`, in which the fibre over `b` is cofinal, so
the space of maps from the point to it is the fibre.

See more: Lurie, *Higher topos theory*, Propositions 4.1.2.15 and 4.3.3.10, Corollary 4.4.4.9.

## Main results

* `SSet.overVertex.rightAnodyne_const_idVertex`
* `SSet.mapCollage.const_whiskerRight_sliceCylinder`
* `InfinityFoundations.exists_isClassifiedBySpaces_of_small_fibre`
* `InfinityFoundations.exists_isClassifiedBySpaces`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe w u

noncomputable section

namespace SSet

/-- The degenerate edge is right anodyne in the slice over a vertex. -/
theorem overVertex.rightAnodyne_const_idVertex {X : SSet.{u}} (x : X _⦋0⦌) :
    rightAnodyne (SSet.const (overVertex.idVertex x) : Δ[0] ⟶ overVertex x) := by
  let Q : X _⦋0⦌ → Prop := fun _ ↦ True
  let W : (overVertex x).Subcomplex := overVertex.fullSlice x Q
  have hW : IsIso W.ι := by
    have : ∀ m, IsIso (W.ι.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun _ _ h ↦ Subtype.ext h, fun z ↦ ⟨⟨z, fun _ ↦ trivial⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  let i : (Δ[0] : SSet.{u}) ⟶ (W : SSet.{u}) := overVertex.idPoint (Q := Q) trivial
  have hr := overVertex.rightAnodyne_idPoint (x := x) (Q := Q) trivial
  have hi : IsIso (Subcomplex.toRange i) := by
    have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
    infer_instance
  have he : (SSet.const (overVertex.idVertex x) : Δ[0] ⟶ overVertex x) =
      (Subcomplex.toRange i ≫ (Subcomplex.range i).ι) ≫ W.ι := by
    rw [Subcomplex.toRange_ι]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const, yonedaEquiv_comp]
    have hi₀ : yonedaEquiv i = ⟨overVertex.idVertex x, overVertex.idVertex_mem trivial⟩ :=
      Equiv.apply_symm_apply _ _
    rw [hi₀]
    rfl
  rw [he]
  exact MorphismProperty.comp_mem _ _ _
    (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hr)
    (MorphismProperty.of_isIso _ _)

namespace mapCollage

open InfinityCat.KanExtensions in
/-- On a fibre the cylinder over the slice at the image vertex is the cylinder of the unit. -/
theorem const_whiskerRight_sliceCylinder {C D : SSet.{u}} (f : C ⟶ D) (b : D _⦋0⦌) {K : SSet.{u}}
    (i : K ⟶ C) (a : K ⟶ (baseChange.complex f (overVertex.forget b) : SSet.{u}))
    (ha₁ : a ≫ (baseChange.complex f (overVertex.forget b)).ι ≫ fst _ _ =
      SSet.const (overVertex.idVertex b))
    (ha₂ : a ≫ (baseChange.complex f (overVertex.forget b)).ι ≫ snd _ _ = i) :
    a ▷ Δ[1] ≫ toSlice f b ▷ Δ[1] ≫ sliceCylinder (IsSource f) ((inclBase f).app _ b) =
      i ▷ Δ[1] ≫ inclSource f ▷ Δ[1] ≫ toBase f := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  obtain ⟨z, t⟩ := w
  have hz₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ha₁ m) z
  have hz₂ := ConcreteCategory.congr_hom (NatTrans.congr_app ha₂ m) z
  have h₁ : (a.app m z).1.1.1 = D.map (overVertex.extendLast
      (SimplexCategory.const m.unop ⦋0⦌ 0)).op (D.map (SimplexCategory.σ 0).op b) :=
    congrArg Subtype.val hz₁
  have h₂ : (a.app m z).1.2 = i.app m z := hz₂
  have hc : ∀ j : Fin (m.unop.len + 1),
      (overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).toOrderHom j =
        if (stdSimplex.asOrderHom t) j = 0 then j.castSucc else Fin.last _ :=
    fun _ ↦ rfl
  refine Simplex.eq_of ?_ (stdSimplex.ext _ _ fun j ↦ ?_) fun k g h h' ↦ ?_
  · change D.map (overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).op
      (a.app m z).1.1.1 = f.app m (i.app m z)
    have h₀ : f.app m (a.app m z).1.2 =
        D.map (overVertex.initialFace m.unop).op (a.app m z).1.1.1 := (a.app m z).2.symm
    rw [← h₂, h₀, h₁]
    simp only [← Functor.map_comp_apply]
    exact congrArg (fun g ↦ D.map g b)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · change (imageCylinder.lastTime m.unop).toOrderHom
      ((overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).toOrderHom j) =
        max 0 (stdSimplex.asOrderHom t j)
    rw [hc]
    split_ifs with ht
    · rw [imageCylinder.lastTime_castSucc, ht, max_self]
    · rw [imageCylinder.lastTime_last, max_eq_right (Fin.zero_le _),
        (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left ht]
  · change C.map _ (a.app m z).1.2 = C.map g (i.app m z)
    rw [h₂]
    refine congrArg (C.map · (i.app m z)) (Quiver.Hom.unop_inj ?_)
    ext l : 3
    refine Fin.castSucc_injective _ ?_
    have hl : max 0 (stdSimplex.asOrderHom t (g.unop.toOrderHom l)) = 0 := h' l
    have e : (overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).toOrderHom
        (g.unop.toOrderHom l) = (g.unop.toOrderHom l).castSucc :=
      (hc _).trans (if_pos (le_antisymm ((le_max_right _ _).trans_eq hl) (Fin.zero_le _)))
    exact (Fin.castSucc_castPred _ (fun hlast ↦
      Fin.castSucc_ne_last _ (e.symm.trans hlast))).trans e

end mapCollage

end SSet

namespace InfinityFoundations

open InfinityCat

/-- **A left fibration with small fibres over a quasicategory is classified by a functor to
spaces.** -/
theorem exists_isClassifiedBySpaces_of_small_fibre {B E : SSet.{w + 1}} [SSet.Quasicategory B]
    (p : E ⟶ B) (hp : SSet.leftFibrations p)
    [∀ b n, Small.{w} ((fibre p b : SSet.{w + 1}).obj n)] :
    ∃ F : B ⟶ SSet.kanComplexNerve.{w}, IsClassifiedBySpaces p F := by
  have := hp.innerFibration
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have := SSet.mapCollage.quasicategory p
  let pt : SSet.kanComplexNerve.{w} _⦋0⦌ := SSet.kanComplexNerve.point
  -- the fibres in the slices
  have hfib : ∀ b : B _⦋0⦌,
      ∃ a : (fibre p b : SSet.{w + 1}) ⟶
          (SSet.baseChange.complex p (SSet.overVertex.forget b) : SSet.{w + 1}),
        Mono a ∧ SSet.rightAnodyne a ∧
        a ≫ (SSet.baseChange.complex p (SSet.overVertex.forget b)).ι ≫ fst _ _ =
          SSet.const (SSet.overVertex.idVertex b) ∧
        a ≫ (SSet.baseChange.complex p (SSet.overVertex.forget b)).ι ≫ snd _ _ =
          (fibre p b).ι := by
    intro b
    have h : (SSet.const (SSet.overVertex.idVertex b) : Δ[0] ⟶ SSet.overVertex b) ≫
        SSet.overVertex.forget b = SSet.const b := by
      rw [SSet.const_comp, SSet.overVertex.forget_idVertex]
    have hr := hp.preservesRightAnodyne _ (SSet.const b) (SSet.overVertex.forget b) h
      (SSet.overVertex.rightAnodyne_const_idVertex b)
    let e := (SSet.baseChange.isPullback p (SSet.const b : Δ[0] ⟶ B))
    let a₀ := e.lift (fibre p b).ι (SSet.stdSimplex.isTerminalObj₀.from _)
      (isPullback_fibre p b).w
    have : IsIso a₀ := by
      have hz : a₀ = ((isPullback_fibre p b).isoIsPullback _ _ e).hom :=
        e.hom_ext (by rw [e.lift_fst, IsPullback.isoIsPullback_hom_fst])
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hz]
      infer_instance
    have ha₂ : (a₀ ≫ SSet.baseChange.map p _ h) ≫
        (SSet.baseChange.complex p (SSet.overVertex.forget b)).ι ≫ snd _ _ = (fibre p b).ι := by
      refine Eq.trans ?_ (e.lift_fst (fibre p b).ι (SSet.stdSimplex.isTerminalObj₀.from _)
        (isPullback_fibre p b).w)
      rfl
    exact ⟨a₀ ≫ SSet.baseChange.map p _ h, mono_of_mono_fac ha₂, MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isIso _ _) hr,
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, ha₂⟩
  -- the colimits of the point on the slices
  have hcol : KanExtensions.HasColimitsAlong p (SSet.const pt) := by
    intro b
    obtain ⟨a, _, ha, -, -⟩ := hfib b
    have := hp.kanComplex_vertexFibre b
    obtain ⟨z, θ, -, hθ⟩ := exists_weakEquivalence_pointFamily (fibre p b : SSet.{w + 1})
    obtain ⟨k, hk₀, hk₁, hka⟩ := SSet.exists_cylinder_extension_rightAnodyne a ha
      (SSet.const pt) (k' := MapSpace.family θ) (z := z)
      (by rw [MapSpace.ι₀_family, SSet.comp_const]) (MapSpace.ι₁_family θ)
    refine ⟨k, z, by rw [hk₀, SSet.comp_const, SSet.comp_const],
      (SSet.IsColimitCylinder.precomp_iff_rightAnodyne hk₁ a ha).1 ?_⟩
    rw [hka]
    exact isColimitCocone_iff_isColimitCylinder.1 hθ
  obtain ⟨G, hG, hGcol⟩ := KanExtensions.exists_extension (P := SSet.mapCollage.IsSource p)
    ((SSet.mapCollage.sourceIso p).inv ≫ SSet.const pt) (fun x hx ↦ by
      rw [← KanExtensions.exists_eq_inclBase p x hx]
      exact hcol.exists_colimit x.base)
  have hGs : SSet.mapCollage.inclSource p ≫ G = SSet.const pt := by
    rw [← SSet.mapCollage.sourceIso_hom_ι, Category.assoc, hG, Iso.hom_inv_id_assoc]
  let F : B ⟶ SSet.kanComplexNerve.{w} := SSet.mapCollage.inclBase p ≫ G
  let h : E ⊗ Δ[1] ⟶ SSet.kanComplexNerve.{w} :=
    SSet.mapCollage.inclSource p ▷ Δ[1] ≫ SSet.mapCollage.toBase p ≫ G
  have h₀ : SSet.ι₀ ≫ h = SSet.const pt := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% SSet.mapCollage.ι₀_toBase, hGs]
  have h₁ : SSet.ι₁ ≫ h = p ≫ F := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% SSet.mapCollage.ι₁_toBase,
      SSet.mapCollage.inclSource_proj_assoc]
  obtain ⟨f, hf⟩ := altSlice.exists_family_eq h h₀
  have hfp : p ≫ F = f ≫ pointedSpacesProjection := by
    rw [← h₁, ← hf, altSlice.ι₁_family]
    rfl
  let χ : E ⟶ classifiedFibration F := pullback.lift p f hfp
  have hχ : χ ≫ classifiedFibration.proj F = p := pullback.lift_fst _ _ _
  have hF : SSet.leftFibrations (classifiedFibration.proj F) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback F pointedSpacesProjection).flip (altSlice.leftFibrations_forget _)
  refine ⟨F, hp, χ, hp.isEquivalenceOver_of_fibrewise hF χ hχ fun b ↦ ?_⟩
  obtain ⟨a, _, ha, ha₁, ha₂⟩ := hfib b
  have := hp.kanComplex_vertexFibre b
  let φ := pullback.map p (SSet.const (X := Δ[0]) b) (classifiedFibration.proj F) (SSet.const b) χ
    (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hχ.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  -- the fibre of the classified fibration is the mapping space
  let Pb : SSet.{w + 1} := pullback (classifiedFibration.proj F) (SSet.const (X := Δ[0]) b)
  let j : Pb ⟶ altSlice (SSet.const pt : Δ[0] ⟶ SSet.kanComplexNerve.{w}) :=
    pullback.fst _ _ ≫ pullback.snd F pointedSpacesProjection
  have hPb : IsPullback j (pullback.snd _ _) (altSlice.forget _) (SSet.const (F.app _ b)) := by
    have e := (IsPullback.of_hasPullback (classifiedFibration.proj F)
      (SSet.const (X := Δ[0]) b)).paste_horiz
        (IsPullback.of_hasPullback F pointedSpacesProjection).flip
    rwa [SSet.const_comp] at e
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq (a := pt) (b := F.app _ b) (altSlice.family j)
    (altSlice.ι₀_family j) (by rw [altSlice.ι₁_family, hPb.w, SSet.comp_const])
  have : IsIso θ := by
    obtain ⟨f', hf'⟩ := altSlice.exists_family_eq
      (mapSpaceEval SSet.kanComplexNerve.{w} pt (F.app _ b)) MapSpace.ι₀_eval
    let ψ := hPb.lift f' (SSet.stdSimplex.isTerminalObj₀.from _)
      (by rw [← altSlice.ι₁_family, hf', MapSpace.ι₁_eval, SSet.comp_const])
    refine ⟨ψ, hPb.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), ?_⟩
    · refine altSlice.family_injective ?_
      rw [Category.assoc, hPb.lift_fst, altSlice.family_comp, hf', Category.id_comp, ← hθ]
      rfl
    · refine InfinityCat.MapSpace.family_injective ?_
      rw [MapSpace.family_comp, hθ, ← altSlice.family_comp, hPb.lift_fst, hf', MapSpace.family_id]
  let e := (isPullback_fibre p b).isoPullback
  let ρ : (fibre p b : SSet.{w + 1}) ⟶ SSet.mapSpace SSet.kanComplexNerve.{w} pt (F.app _ b) :=
    e.hom ≫ φ ≫ θ
  have hρ : MapSpace.family ρ = (fibre p b).ι ▷ Δ[1] ≫ h := by
    have hj : e.hom ≫ φ ≫ j = (fibre p b).ι ≫ f := by
      have hφ : φ ≫ pullback.fst (classifiedFibration.proj F) (SSet.const (X := Δ[0]) b) =
          pullback.fst p _ ≫ χ := pullback.lift_fst _ _ _
      have hχ₂ : χ ≫ pullback.snd F pointedSpacesProjection = f := pullback.lift_snd _ _ _
      calc e.hom ≫ φ ≫ j
          = (e.hom ≫ pullback.fst p (SSet.const b)) ≫ χ ≫
              pullback.snd F pointedSpacesProjection := by
            exact (congrArg (e.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ pullback.snd F pointedSpacesProjection) hφ).trans
                (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm
        _ = (fibre p b).ι ≫ f := by
            rw [hχ₂, (isPullback_fibre p b).isoPullback_hom_fst]
    rw [show ρ = (e.hom ≫ φ) ≫ θ from (Category.assoc _ _ _).symm, MapSpace.family_comp, hθ,
      ← altSlice.family_comp, Category.assoc, hj, altSlice.family_comp, hf]
  have hcolb : IsColimitCocone (MapSpace.family ρ) (F.app _ b) := by
    have hk := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso
      (SSet.mapCollage.toSlice p b) (hGcol _ (KanExtensions.not_isSource_inclBase p b))
    have hk₁ : SSet.ι₁ ≫ SSet.mapCollage.toSlice p b ▷ Δ[1] ≫
        KanExtensions.sliceCylinder (SSet.mapCollage.IsSource p) ((SSet.mapCollage.inclBase p).app _ b) ≫
          G = SSet.const (F.app _ b) := by
      rw [SSet.ι₁_comp_assoc, reassoc_of% KanExtensions.ι₁_sliceCylinder, SSet.const_comp,
        SSet.comp_const]
      rfl
    have := (SSet.IsColimitCylinder.precomp_iff_rightAnodyne hk₁ a ha).2 hk
    rw [isColimitCocone_iff_isColimitCylinder, hρ]
    rwa [reassoc_of% SSet.mapCollage.const_whiskerRight_sliceCylinder p b (fibre p b).ι a ha₁ ha₂]
      at this
  have hw := isWeakEquivalence_of_isColimitCocone_pointFamily _ ρ hcolb
  have he := HigherCat.isWeakEquivalence_of_isIso θ
  exact he.of_comp_right (HigherCat.IsWeakEquivalence.of_comp_left (f := e.hom) (g := φ ≫ θ)
    (HigherCat.isWeakEquivalence_of_isIso _) hw)

/-- A left fibration with small sets of simplices over a quasicategory is classified by a functor
to spaces. -/
theorem exists_isClassifiedBySpaces {B E : SSet.{w + 1}} [SSet.Quasicategory B] (p : E ⟶ B)
    (hp : SSet.leftFibrations p) [∀ n, Small.{w} (E.obj n)] :
    ∃ F : B ⟶ SSet.kanComplexNerve.{w}, IsClassifiedBySpaces p F :=
  have : ∀ b n, Small.{w} ((fibre p b : SSet.{w + 1}).obj n) := fun _ _ ↦
    small_of_injective (f := fun z ↦ z.1) Subtype.val_injective
  exists_isClassifiedBySpaces_of_small_fibre p hp

end InfinityFoundations
