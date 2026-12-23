import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u v' u'

open CategoryTheory Limits Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

variable {X Y Z U W : Scheme.{u}} (A : Type u') [Category.{v'} A]

/-- For étale `j`, restriction `j^*` is left adjoint to the direct image `j_*`. -/
theorem nonempty_adjunction_etaleDirectImage (j : U ⟶ X) [Etale j] :
    Nonempty ((Functor.whiskeringLeft _ _ A).obj j.etaleCompose.op ⊣ j.etaleDirectImage A) :=
  ⟨(MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance
    trivial).op.whiskerLeft A⟩

/-- `(π_* P)(V) = P(V ×_X Y)`, the fibre product with its second projection. -/
theorem etaleDirectImage_obj_obj (π : Y ⟶ X) (P : Y.Etaleᵒᵖ ⥤ A) (V : X.Etale) :
    ((π.etaleDirectImage A).obj P).obj (op V) =
      P.obj (op (MorphismProperty.Over.mk ⊤ (pullback.snd V.hom π) inferInstance)) :=
  rfl

/-- Base change along `𝟙 X` is the identity, by uniqueness of right adjoints of
`map (𝟙 X) ≅ 𝟭`. -/
noncomputable def etaleBaseChangeIdIso : Hom.etaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ (𝟙 X) inferInstance
    trivial).ofNatIsoLeft
      (MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale) ⊤ X)).rightAdjointUniq
    Adjunction.id

/-- Degenerate case: the direct image along `𝟙 X` is the identity, `(𝟙 X)_* ≅ 𝟭`. -/
theorem nonempty_etaleDirectImage_id_iso : Nonempty (Hom.etaleDirectImage A (𝟙 X) ≅ 𝟭 _) :=
  ⟨(Functor.whiskeringLeft _ _ A).mapIso (NatIso.op etaleBaseChangeIdIso).symm ≪≫ Iso.refl _⟩

/-- Direct images compose: `(π ∘ σ)_* ≅ π_* σ_*`. -/
theorem nonempty_etaleDirectImage_comp_iso (σ : W ⟶ Y) (π : Y ⟶ X) :
    Nonempty (Hom.etaleDirectImage A (σ ≫ π) ≅ σ.etaleDirectImage A ⋙ π.etaleDirectImage A) :=
  ⟨(Functor.whiskeringLeft _ _ A).mapIso
    (NatIso.op (MorphismProperty.Over.pullbackComp σ π)).symm⟩

/-- Witness: for étale `π` every presheaf has a left Kan extension along base change, which is a
left adjoint (`(mapPullbackAdj π).op`), so each costructured-arrow category has a terminal one. -/
theorem hasLeftKanExtension_etaleBaseChange_op_of_etale (π : Y ⟶ X) [Etale π]
    (P : X.Etaleᵒᵖ ⥤ A) : π.etaleBaseChange.op.HasLeftKanExtension P := by
  have hL : π.etaleBaseChange.op.IsLeftAdjoint :=
    (MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ π inferInstance
      trivial).op.isLeftAdjoint
  have := isLeftAdjoint_iff_hasTerminal_costructuredArrow.1 hL
  have : π.etaleBaseChange.op.HasPointwiseLeftKanExtension P := fun _ ↦ inferInstance
  infer_instance

/-- Witness: for étale `j`, every presheaf with values in `AddCommGrpCat.{u+1}` has a left Kan
extension along `j_et`; the costructured-arrow categories are `u+1`-small with `u`-small homs. -/
theorem hasLeftKanExtension_etaleCompose_op (j : U ⟶ X) [Etale j]
    (P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : j.etaleCompose.op.HasLeftKanExtension P := by
  have : HasColimitsOfSize.{u, u + 1} AddCommGrpCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} _
  infer_instance

/-- Witness: for any `π`, every presheaf with values in `AddCommGrpCat.{u+1}` has a left Kan
extension along base change. -/
theorem hasLeftKanExtension_etaleBaseChange_op (π : Y ⟶ X)
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : π.etaleBaseChange.op.HasLeftKanExtension P := by
  have : HasColimitsOfSize.{u, u + 1} AddCommGrpCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} _
  infer_instance

/-- The inverse image presheaf functor is left adjoint to the direct image. -/
theorem nonempty_adjunction_etaleInverseImagePresheaf (π : Y ⟶ X)
    [∀ P : X.Etaleᵒᵖ ⥤ A, π.etaleBaseChange.op.HasLeftKanExtension P] :
    Nonempty (π.etaleInverseImagePresheaf A ⊣ π.etaleDirectImage A) :=
  ⟨π.etaleBaseChange.op.lanAdjunction A⟩

/-- For étale `π`, the inverse image presheaf is the restriction `P ∘ π_et`. -/
theorem nonempty_etaleInverseImagePresheaf_iso_of_etale (π : Y ⟶ X) [Etale π]
    [∀ P : X.Etaleᵒᵖ ⥤ A, π.etaleBaseChange.op.HasLeftKanExtension P] (P : X.Etaleᵒᵖ ⥤ A) :
    Nonempty ((π.etaleInverseImagePresheaf A).obj P ≅ π.etaleCompose.op ⋙ P) :=
  ⟨((π.etaleBaseChange.op.lanAdjunction A).leftAdjointUniq
    ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ π inferInstance
      trivial).op.whiskerLeft A)).app P⟩

/-- The witnesses discharge the hypotheses of `π^*` for étale `π` with abelian-group coefficients:
for étale `π`, `P'` is the restriction `P ∘ π_et`. -/
theorem nonempty_etaleInverseImagePresheaf_iso_of_etale_addCommGrpCat (π : Y ⟶ X) [Etale π]
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Nonempty ((@Hom.etaleInverseImagePresheaf _ _ _ _ π
      (hasLeftKanExtension_etaleBaseChange_op_of_etale _ π)).obj P ≅ π.etaleCompose.op ⋙ P) :=
  @nonempty_etaleInverseImagePresheaf_iso_of_etale _ _ _ _ π _
    (hasLeftKanExtension_etaleBaseChange_op_of_etale _ π) P

/-- Maps of sheaves `π^* F → G` are maps of presheaves `F → π_* G`. -/
theorem nonempty_etaleInverseImage_homEquiv (π : Y ⟶ X)
    [HasWeakSheafify (smallEtaleTopology Y) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, π.etaleBaseChange.op.HasLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology X) A) (G : Sheaf (smallEtaleTopology Y) A) :
    Nonempty (((π.etaleInverseImage A).obj F ⟶ G) ≃
      (F.obj ⟶ (π.etaleDirectImage A).obj G.obj)) :=
  ⟨((sheafificationAdjunction _ A).homEquiv _ _).trans
    ((π.etaleBaseChange.op.lanAdjunction A).homEquiv _ _)⟩

/-- For étale `π`, `π^* F` is the sheafification of the restriction of `F`. -/
theorem nonempty_etaleInverseImage_iso_of_etale (π : Y ⟶ X) [Etale π]
    [HasWeakSheafify (smallEtaleTopology Y) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, π.etaleBaseChange.op.HasLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology X) A) :
    Nonempty ((π.etaleInverseImage A).obj F ≅
      (presheafToSheaf _ A).obj (π.etaleCompose.op ⋙ F.obj)) :=
  ⟨(presheafToSheaf _ A).mapIso (((π.etaleBaseChange.op.lanAdjunction A).leftAdjointUniq
    ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ π inferInstance
      trivial).op.whiskerLeft A)).app F.obj)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The stalk map sends the germ of `s ∈ P(V ×_X Y)` at `(V, v̄)` to its germ at
`(V ×_X Y, (v̄, ȳ))`. -/
theorem toPresheafFiber_directImageStalkMap (π : Y ⟶ X) (y : Y.GeometricPoint)
    (P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (V : X.Etale)
    (v : (pointSmallEtale (y.map π).hom).fiber.obj V) :
    (pointSmallEtale (y.map π).hom).toPresheafFiber V v ((π.etaleDirectImage _).obj P) ≫
        π.directImageStalkMap _ y P =
      (pointSmallEtale y.hom).toPresheafFiber (π.etaleBaseChange.obj V)
        (Over.homMk (pullback.lift v.left y.hom (Over.w v)) (pullback.lift_snd _ _ _)) P :=
  GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The stalk map `(π_* P)_x̄ → P_ȳ` is natural in the presheaf `P`. -/
theorem directImageStalkMap_naturality [HasColimitsOfSize.{u, u} A] (π : Y ⟶ X)
    (y : Y.GeometricPoint) {P Q : Y.Etaleᵒᵖ ⥤ A} (g : P ⟶ Q) :
    (pointSmallEtale (y.map π).hom).presheafFiber.map ((π.etaleDirectImage A).map g) ≫
        π.directImageStalkMap A y Q =
      π.directImageStalkMap A y P ≫ (pointSmallEtale y.hom).presheafFiber.map g := by
  ext V v
  simp only [Hom.directImageStalkMap, Over.mk_left, Functor.id_obj, Functor.const_obj_obj,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

/-- The projection `V ×_Y Y ⟶ V` of étale `Y`-schemes (base change along `𝟙 Y`). -/
noncomputable def etaleBaseChangeIdFst (V : Y.Etale) : (Hom.etaleBaseChange (𝟙 Y)).obj V ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom (𝟙 Y))
    (pullback.condition.trans (Category.comp_id _)) trivial

set_option backward.isDefEq.respectTransparency false in
lemma etaleBaseChangeIdFst_naturality {V V' : Y.Etale} (f : V ⟶ V') :
    (Hom.etaleBaseChange (𝟙 Y)).map f ≫ etaleBaseChangeIdFst V' = etaleBaseChangeIdFst V ≫ f := by
  apply MorphismProperty.Over.Hom.ext
  change ((Hom.etaleBaseChange (𝟙 Y)).map f).left ≫ pullback.fst V'.hom (𝟙 Y) =
    pullback.fst V.hom (𝟙 Y) ≫ f.left
  simp only [MorphismProperty.Over.pullback_map_left]
  simp only [Functor.id_obj, Functor.const_obj_obj, limit.lift_π, PullbackCone.mk_π_app]

set_option backward.isDefEq.respectTransparency false in
lemma etaleBaseChangeIdFst_base (V : Y.Etale) :
    (Hom.etaleBaseChange (𝟙 Y)).map (etaleBaseChangeIdFst V) =
      etaleBaseChangeIdFst ((Hom.etaleBaseChange (𝟙 Y)).obj V) := by
  apply MorphismProperty.Over.Hom.ext
  change ((Hom.etaleBaseChange (𝟙 Y)).map (etaleBaseChangeIdFst V)).left =
    pullback.fst ((Hom.etaleBaseChange (𝟙 Y)).obj V).hom (𝟙 Y)
  simp only [MorphismProperty.Over.pullback_map_left]
  apply pullback.hom_ext
  · simp only [etaleBaseChangeIdFst, Functor.id_obj, Functor.const_obj_obj,
      MorphismProperty.Over.homMk_hom, Over.homMk_left, limit.lift_π, PullbackCone.mk_π_app]
  · simp only [limit.lift_π, PullbackCone.mk_π_app]
    exact (pullback.condition.trans (Category.comp_id _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate case: along `π = 𝟙 Y` the stalk map `(π_* P)_ȳ → P_ȳ` is an isomorphism; its inverse
sends the germ of `s ∈ P(V)` at `(V, v̄)` to the germ of `s|_{V ×_Y Y}` at `(V, v̄)`. -/
theorem isIso_directImageStalkMap_id [HasColimitsOfSize.{u, u} A] (y : Y.GeometricPoint)
    (P : Y.Etaleᵒᵖ ⥤ A) : IsIso (Hom.directImageStalkMap A (𝟙 Y) y P) := by
  let Φ := pointSmallEtale (y.map (𝟙 Y)).hom
  let Ψ := pointSmallEtale y.hom
  let pt (V : Y.Etale) (v : Ψ.fiber.obj V) : Φ.fiber.obj V :=
    Over.homMk (show Spec (.of y.field) ⟶ V.left from v.left) (by
      change _ = y.hom ≫ 𝟙 Y
      rw [Category.comp_id]; exact Over.w v)
  let ψ : Ψ.presheafFiber.obj P ⟶ Φ.presheafFiber.obj ((Hom.etaleDirectImage A (𝟙 Y)).obj P) :=
    Ψ.presheafFiberDesc
      (fun V v ↦ P.map (etaleBaseChangeIdFst V).op ≫
        Φ.toPresheafFiber V (pt V v) ((Hom.etaleDirectImage A (𝟙 Y)).obj P))
      (fun V V' f v ↦ by
        have hpt : Φ.fiber.map f (pt V v) = pt V' (Ψ.fiber.map f v) := rfl
        rw [← hpt, ← Φ.toPresheafFiber_w, ← P.map_comp_assoc]
        change _ = P.map _ ≫ P.map ((Hom.etaleBaseChange (𝟙 Y)).map f).op ≫ _
        rw [← P.map_comp_assoc, ← op_comp, ← op_comp, etaleBaseChangeIdFst_naturality])
  have hφ (V : Y.Etale) (v : Φ.fiber.obj V) :
      Φ.toPresheafFiber V v ((Hom.etaleDirectImage A (𝟙 Y)).obj P) ≫
        Hom.directImageStalkMap A (𝟙 Y) y P =
      Ψ.toPresheafFiber ((Hom.etaleBaseChange (𝟙 Y)).obj V)
        (Over.homMk (pullback.lift v.left y.hom (Over.w v)) (pullback.lift_snd _ _ _)) P :=
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _
  have hψ (V : Y.Etale) (v : Ψ.fiber.obj V) :
      Ψ.toPresheafFiber V v P ≫ ψ = P.map (etaleBaseChangeIdFst V).op ≫
        Φ.toPresheafFiber V (pt V v) ((Hom.etaleDirectImage A (𝟙 Y)).obj P) :=
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _
  refine ⟨ψ, Φ.presheafFiber_hom_ext fun V v ↦ ?_, Ψ.presheafFiber_hom_ext fun V v ↦ ?_⟩
  · rw [← Category.assoc, hφ, hψ, Category.comp_id, ← etaleBaseChangeIdFst_base]
    refine (Φ.toPresheafFiber_w (etaleBaseChangeIdFst V) _
      ((Hom.etaleDirectImage A (𝟙 Y)).obj P)).trans ?_
    congr 1
    apply Over.OverMorphism.ext
    change pullback.lift v.left y.hom (Over.w v) ≫ pullback.fst V.hom (𝟙 Y) = v.left
    exact pullback.lift_fst _ _ _
  · rw [← Category.assoc, hψ, Category.assoc, hφ, Category.comp_id]
    refine (Ψ.toPresheafFiber_w (etaleBaseChangeIdFst V) _ P).trans ?_
    congr 1
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

/-- Maps of sheaves `j_! F → G` are maps of presheaves `F → j^* G` (`j_! ⊣ j^*`). -/
theorem nonempty_etaleExtensionByZero_homEquiv (j : U ⟶ X) [Etale j]
    [HasWeakSheafify (smallEtaleTopology X) A]
    [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology U) A) (G : Sheaf (smallEtaleTopology X) A) :
    Nonempty (((j.etaleExtensionByZero A).obj F ⟶ G) ≃ (F.obj ⟶ j.etaleCompose.op ⋙ G.obj)) :=
  ⟨((sheafificationAdjunction _ A).homEquiv _ _).trans
    ((j.etaleCompose.op.lanAdjunction A).homEquiv _ _)⟩

/-- `P_!(V)` is initial (zero) when `V → X` factors through no étale `U`-scheme. -/
theorem nonempty_isInitial_etaleExtensionByZeroPresheaf (j : U ⟶ X) [Etale j]
    [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasPointwiseLeftKanExtension P]
    (P : U.Etaleᵒᵖ ⥤ A) (V : X.Etale) (hV : ∀ W : U.Etale, IsEmpty (V ⟶ j.etaleCompose.obj W)) :
    Nonempty (IsInitial (((j.etaleExtensionByZeroPresheaf A).obj P).obj (op V))) := by
  have h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    (j.etaleCompose.op.leftKanExtension P) (j.etaleCompose.op.leftKanExtensionUnit P) (op V)
  have : IsEmpty (CostructuredArrow j.etaleCompose.op (op V)) :=
    ⟨fun c ↦ (hV c.left.unop).false c.hom.unop⟩
  exact ⟨IsInitial.ofUniqueHom
    (fun T ↦ h.desc ⟨T, ⟨fun c ↦ isEmptyElim c, fun c ↦ isEmptyElim c⟩⟩)
    (fun T f ↦ h.hom_ext (fun c ↦ isEmptyElim c))⟩

/-- Test, stalk form: for an open immersion `j : U ⟶ X` and a geometric point `x̄` of `X` outside
`j(U)`, the stalk `(j_! F)_x̄` is initial (zero). The stalk of a sheafification is the stalk of the
presheaf, and no étale neighbourhood of `x̄` factors through `U`. -/
theorem nonempty_isInitial_sheafFiber_etaleExtensionByZero [HasColimitsOfSize.{u, u} A]
    [HasProducts.{u} A] [HasWeakSheafify (smallEtaleTopology X) A] (j : U ⟶ X)
    [IsOpenImmersion j] [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasPointwiseLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology U) A) (x : X.GeometricPoint)
    (hx : x.hom.base default ∉ Set.range j.base) :
    Nonempty (IsInitial (((pointSmallEtale x.hom).sheafFiber (A := A)).obj
      ((j.etaleExtensionByZero A).obj F))) := by
  set Φ := pointSmallEtale x.hom
  set P := (j.etaleExtensionByZeroPresheaf A).obj F.obj
  have h0 (V : X.Etale) (v : Φ.fiber.obj V) : IsInitial (P.obj (op V)) := by
    refine (nonempty_isInitial_etaleExtensionByZeroPresheaf A j F.obj V
      fun W ↦ ⟨fun g ↦ ?_⟩).some
    apply hx
    let v' : Spec (.of x.field) ⟶ V.left := v.left
    have h1 : g.left ≫ W.hom ≫ j = V.hom := MorphismProperty.Over.w g
    have h2 : v' ≫ V.hom = x.hom := Over.w v
    refine ⟨(v' ≫ g.left ≫ W.hom).base default, ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, h1, h2]
  have hP : IsInitial (Φ.presheafFiber.obj P) :=
    IsInitial.ofUniqueHom (fun T ↦ Φ.presheafFiberDesc (fun V v ↦ (h0 V v).to T)
      (fun _ V' f v ↦ (h0 V' (Φ.fiber.map f v)).hom_ext _ _))
      (fun T f ↦ Φ.presheafFiber_hom_ext fun V v ↦ (h0 V v).hom_ext _ _)
  exact ⟨hP.ofIso ((Φ.presheafToSheafCompSheafFiberIso A).app P).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- General étale `j`: two `X`-maps `g, g' : V → j(W)` whose composites `V → W → U` differ give
different maps `P(W) → P_!(V)` for the constant presheaf `P = G`, `G ≠ 0`: `P_!(V)` has one summand
per `X`-map `V → U` (for an open immersion there is at most one such map). -/
theorem etaleExtensionByZeroPresheaf_unit_map_ne (j : U ⟶ X) [Etale j] [HasZeroMorphisms A]
    [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasPointwiseLeftKanExtension P]
    (G : A) (hG : ¬ IsZero G) {V : X.Etale} {W : U.Etale} (g g' : V ⟶ j.etaleCompose.obj W)
    (hg : g.left ≫ W.hom ≠ g'.left ≫ W.hom) :
    (j.etaleCompose.op.leftKanExtensionUnit ((Functor.const _).obj G)).app (op W) ≫
        ((j.etaleExtensionByZeroPresheaf A).obj ((Functor.const _).obj G)).map g.op ≠
      (j.etaleCompose.op.leftKanExtensionUnit ((Functor.const _).obj G)).app (op W) ≫
        ((j.etaleExtensionByZeroPresheaf A).obj ((Functor.const _).obj G)).map g'.op := by
  classical
  intro heq
  set P : U.Etaleᵒᵖ ⥤ A := (Functor.const _).obj G
  have h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    (j.etaleCompose.op.leftKanExtension P) (j.etaleCompose.op.leftKanExtensionUnit P) (op V)
  have hw {c c' : CostructuredArrow j.etaleCompose.op (op V)} (f : c ⟶ c') :
      c.hom.unop.left ≫ c.left.unop.hom = c'.hom.unop.left ≫ c'.left.unop.hom := by
    have h1 := congrArg (fun k ↦ k.unop.left) (CostructuredArrow.w f)
    dsimp at h1
    rw [← h1, MorphismProperty.Comma.comp_left, Category.assoc]
    congr 1
    exact MorphismProperty.Over.w f.left.unop
  let s : Cocone (CostructuredArrow.proj j.etaleCompose.op (op V) ⋙ P) :=
    { pt := G
      ι :=
        { app := fun c ↦ if c.hom.unop.left ≫ c.left.unop.hom = g.left ≫ W.hom then 𝟙 G else 0
          naturality := fun c c' f ↦ by
            dsimp [P]
            rw [hw f, Category.id_comp, Category.comp_id] } }
  have e1 : ((j.etaleCompose.op.leftKanExtensionUnit P).app (op W) ≫
      ((j.etaleExtensionByZeroPresheaf A).obj P).map g.op) ≫ h.desc s = 𝟙 G :=
    (h.fac s (CostructuredArrow.mk (Y := op W) g.op)).trans (if_pos rfl)
  have e2 : ((j.etaleCompose.op.leftKanExtensionUnit P).app (op W) ≫
      ((j.etaleExtensionByZeroPresheaf A).obj P).map g'.op) ≫ h.desc s = 0 :=
    (h.fac s (CostructuredArrow.mk (Y := op W) g'.op)).trans (if_neg (Ne.symm hg))
  rw [heq, e2] at e1
  exact hG ((IsZero.iff_id_eq_zero G).2 e1.symm)

/-- `F_Z` is the kernel of the unit `F → j_* j^* F` of the restriction to `X ∖ Z`. -/
theorem etaleSectionsWithSupport_eq_kernel [HasZeroMorphisms A]
    [HasLimitsOfShape WalkingParallelPair A] (Z : Closeds X) :
    X.etaleSectionsWithSupport A Z = kernel ((MorphismProperty.Over.mapPullbackAdj
      @AlgebraicGeometry.Etale ⊤ (Scheme.Opens.ι Z.compl) inferInstance trivial).op.whiskerLeft
        A).unit :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An empty étale `X`-scheme is covered by the empty sieve. -/
lemma bot_mem_smallEtaleTopology (V : X.Etale) [IsEmpty V.left] :
    ⊥ ∈ smallEtaleTopology X V := by
  let 𝒰 : Cover.{u} (precoverage @AlgebraicGeometry.Etale) V.left :=
    ⟨PreZeroHypercover.empty _, by
      rw [PreZeroHypercover.presieve₀_empty]; exact bot_mem_precoverage _ _⟩
  let _ : 𝒰.Over X := ⟨fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i⟩
  refine (mem_smallGrothendieckTopology (P := @AlgebraicGeometry.Etale) V ⊥).2
    ⟨𝒰, inferInstance, fun i ↦ PEmpty.elim i, ?_⟩
  rintro _ _ ⟨i⟩
  exact PEmpty.elim i

set_option backward.isDefEq.respectTransparency false in
/-- Test, `Z = X`: a sheaf has all its sections supported in `X`, `F_X ≅ F` (the unit lands in
sections over empty schemes, which are terminal for a sheaf). -/
theorem nonempty_etaleSectionsWithSupport_iso_of_eq_top [HasZeroMorphisms A]
    [HasLimitsOfShape WalkingParallelPair A] (Z : Closeds X) (hZ : Z = ⊤)
    (F : Sheaf (smallEtaleTopology X) A) :
    Nonempty ((X.etaleSectionsWithSupport A Z).obj F.obj ≅ F.obj) := by
  subst hZ
  set η := ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤
    (Scheme.Opens.ι (⊤ : Closeds X).compl) inferInstance trivial).op.whiskerLeft A).unit
  have : IsEmpty ((⊤ : Closeds X).compl : X.Opens) := ⟨fun x ↦ x.2 trivial⟩
  have h0 : η.app F.obj = 0 := by
    ext V
    apply IsZero.eq_of_tgt
    have : IsEmpty ↥(pullback (C := Scheme) V.unop.hom (Scheme.Opens.ι (⊤ : Closeds X).compl)) :=
      ⟨fun p ↦ isEmptyElim
        ((pullback.snd V.unop.hom (Scheme.Opens.ι (⊤ : Closeds X).compl)).base p)⟩
    exact (Sheaf.isTerminalOfBotCover F _ (@bot_mem_smallEtaleTopology X _ this)).isZero
  have := kernel.ι_of_zero (f := ((CategoryTheory.evaluation _ _).obj F.obj).map η) h0
  exact ⟨PreservesKernel.iso ((CategoryTheory.evaluation _ _).obj F.obj) η ≪≫ asIso (kernel.ι _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Test, `Z = ∅`: no nonzero section is supported in the empty set, `F_∅ = 0` (the unit is an
isomorphism when `X ∖ Z = X`). -/
theorem isZero_etaleSectionsWithSupport_bot [HasZeroMorphisms A]
    [HasLimitsOfShape WalkingParallelPair A] (P : X.Etaleᵒᵖ ⥤ A) :
    IsZero ((X.etaleSectionsWithSupport A ⊥).obj P) := by
  have : IsIso (Scheme.Opens.ι (⊥ : Closeds X).compl) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
      rw [Scheme.Opens.opensRange_ι]; ext; simp)
  set adj := MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤
    (Scheme.Opens.ι (⊥ : Closeds X).compl) inferInstance trivial
  have hc (V : X.Etale) : IsIso (adj.counit.app V) := by
    have : IsIso ((MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X).map
        (adj.counit.app V)) := by
      change IsIso (pullback.fst V.hom (Scheme.Opens.ι (⊥ : Closeds X).compl))
      infer_instance
    exact isIso_of_reflects_iso _ (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X)
  have hη : IsIso ((adj.op.whiskerLeft A).unit.app P) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    simp only [Adjunction.whiskerLeft_unit_app_app]
    dsimp [Adjunction.op]
    infer_instance
  have : Mono (((CategoryTheory.evaluation _ _).obj P).map (adj.op.whiskerLeft A).unit) :=
    inferInstanceAs (Mono ((adj.op.whiskerLeft A).unit.app P))
  exact IsZero.of_iso (isZero_kernel_of_mono (((CategoryTheory.evaluation _ _).obj P).map
    (adj.op.whiskerLeft A).unit)) (PreservesKernel.iso ((CategoryTheory.evaluation _ _).obj P) _)

/-- Maps `i^! F → G` are maps `F_Z → i_* G` (`i^!` is `i^*` of `F_Z`). -/
theorem nonempty_etaleExceptionalInverseImage_homEquiv (i : Z ⟶ X) [IsClosedImmersion i]
    [HasZeroMorphisms A] [HasLimitsOfShape WalkingParallelPair A]
    [HasWeakSheafify (smallEtaleTopology Z) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology X) A) (G : Sheaf (smallEtaleTopology Z) A) :
    Nonempty (((i.etaleExceptionalInverseImage A).obj F ⟶ G) ≃
      ((X.etaleSectionsWithSupport A ⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩).obj
        F.obj ⟶ (i.etaleDirectImage A).obj G.obj)) :=
  ⟨((sheafificationAdjunction _ A).homEquiv _ _).trans
    ((i.etaleBaseChange.op.lanAdjunction A).homEquiv _ _)⟩

/-- `i^! F` is the sheafified inverse image of `F_Z`, not of `F`. -/
theorem etaleExceptionalInverseImage_obj (i : Z ⟶ X) [IsClosedImmersion i]
    [HasZeroMorphisms A] [HasLimitsOfShape WalkingParallelPair A]
    [HasWeakSheafify (smallEtaleTopology Z) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.etaleExceptionalInverseImage A).obj F = (presheafToSheaf _ A).obj
      ((i.etaleInverseImagePresheaf A).obj ((X.etaleSectionsWithSupport A
        ⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩).obj F.obj)) :=
  rfl

/-- Degenerate case: along `i = 𝟙 X`, `i^! F ≅ F` for a sheaf `F`. -/
theorem nonempty_etaleExceptionalInverseImage_id_iso [HasZeroMorphisms A]
    [HasLimitsOfShape WalkingParallelPair A] [HasWeakSheafify (smallEtaleTopology X) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, (Hom.etaleBaseChange (𝟙 X)).op.HasLeftKanExtension P]
    (F : Sheaf (smallEtaleTopology X) A) :
    Nonempty ((Hom.etaleExceptionalInverseImage A (𝟙 X)).obj F ≅ F) := by
  obtain ⟨e₁⟩ := nonempty_etaleSectionsWithSupport_iso_of_eq_top A
    ⟨Set.range (𝟙 X : X ⟶ X).base, (𝟙 X : X ⟶ X).isClosedEmbedding.isClosed_range⟩
    (Closeds.ext (by simp)) F
  let e₂ := ((Hom.etaleBaseChange (𝟙 X)).op.lanAdjunction A).leftAdjointUniq
    ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ (𝟙 X) inferInstance
      trivial).op.whiskerLeft A)
  let e₃ : (Functor.whiskeringLeft _ _ A).obj (Hom.etaleCompose (𝟙 X)).op ≅ 𝟭 _ :=
    (Functor.whiskeringLeft _ _ A).mapIso
      (NatIso.op (MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale) ⊤ X)).symm
  exact ⟨(presheafToSheaf _ A).mapIso
    ((Hom.etaleInverseImagePresheaf A (𝟙 X)).mapIso e₁ ≪≫ e₂.app F.obj ≪≫ e₃.app F.obj) ≪≫
      asIso ((sheafificationAdjunction _ A).counit.app F)⟩

/-- Every étale sheaf on an empty scheme is terminal (each étale `Z`-scheme is empty, so
every value is terminal). -/
noncomputable def isTerminalSheafOfIsEmpty [IsEmpty Z] (G : Sheaf (smallEtaleTopology Z) A) :
    IsTerminal G :=
  have hV (V : Z.Etale) : IsTerminal (G.obj.obj (op V)) :=
    have : IsEmpty V.left := ⟨fun p ↦ isEmptyElim (show Z from V.hom.base p)⟩
    Sheaf.isTerminalOfBotCover G V (bot_mem_smallEtaleTopology V)
  IsTerminal.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      { app := fun V ↦ (hV V.unop).from _
        naturality := fun _ _ _ ↦ (hV _).hom_ext _ _ })
    (fun _ _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ (hV V.unop).hom_ext _ _)))

section Gluing

variable (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]
  (h : IsCompl (Set.range j.base) (Set.range i.base))
  [HasWeakSheafify (smallEtaleTopology Z) A]
  [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P]

/-- Every `ρ : F₁ → i^* j_* F₂` is a gluing triple with components `F₁`, `F₂`, `ρ`. -/
theorem exists_etaleGluingTriple (F₁ : Sheaf (smallEtaleTopology Z) A)
    (F₂ : Sheaf (smallEtaleTopology U) A)
    (ρ : F₁ ⟶ (presheafToSheaf _ A).obj
      ((i.etaleInverseImagePresheaf A).obj ((j.etaleDirectImage A).obj F₂.obj))) :
    ∃ T : EtaleGluingTriple A j i h, T.left = F₁ ∧ T.right = F₂ ∧ HEq T.hom ρ :=
  ⟨⟨F₁, F₂, ρ⟩, rfl, rfl, HEq.rfl⟩

/-- A morphism `(τ₁, τ₂)` of gluing triples satisfies `ρ' ∘ τ₁ = (i^* j_* τ₂) ∘ ρ`. -/
theorem etaleGluingTriple_hom_w {T T' : EtaleGluingTriple A j i h} (f : T ⟶ T') :
    f.left ≫ T'.hom = T.hom ≫ (presheafToSheaf _ A).map ((i.etaleInverseImagePresheaf A).map
      ((j.etaleDirectImage A).map ((sheafToPresheaf _ A).map f.right))) :=
  f.w

/-- The unit `F → j_* j^* F` of restriction to `U`, on underlying presheaves. -/
noncomputable def etaleRestrictionUnit [HasWeakSheafify (smallEtaleTopology U) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, j.etaleBaseChange.op.HasLeftKanExtension P] :
    sheafToPresheaf (smallEtaleTopology X) A ⟶
      j.etaleInverseImage A ⋙ sheafToPresheaf _ A ⋙ j.etaleDirectImage A :=
  Functor.whiskerLeft (sheafToPresheaf _ A) ((j.etaleBaseChange.op.lanAdjunction A).unit ≫
    Functor.whiskerLeft (j.etaleInverseImagePresheaf A)
      (Functor.whiskerRight (sheafificationAdjunction _ A).unit (j.etaleDirectImage A)))

/-- A sheaf `F` on `X_et` gives the gluing triple `(i^* F, j^* F, i^*(F → j_* j^* F))`,
functorially in `F`. -/
theorem exists_etaleGluingTriple_functor [HasWeakSheafify (smallEtaleTopology U) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, j.etaleBaseChange.op.HasLeftKanExtension P] :
    ∃ Φ : Sheaf (smallEtaleTopology X) A ⥤ EtaleGluingTriple A j i h,
      Φ ⋙ Comma.fst _ _ = i.etaleInverseImage A ∧ Φ ⋙ Comma.snd _ _ = j.etaleInverseImage A := by
  let α := Functor.whiskerRight (etaleRestrictionUnit A j)
    (i.etaleInverseImagePresheaf A ⋙ presheafToSheaf (smallEtaleTopology Z) A)
  exact ⟨{ obj F := ⟨(i.etaleInverseImage A).obj F, (j.etaleInverseImage A).obj F, α.app F⟩
           map f := ⟨(i.etaleInverseImage A).map f, (j.etaleInverseImage A).map f,
             α.naturality f⟩
           map_id F := Comma.hom_ext _ _ ((i.etaleInverseImage A).map_id F)
             ((j.etaleInverseImage A).map_id F)
           map_comp f g := Comma.hom_ext _ _ ((i.etaleInverseImage A).map_comp f g)
             ((j.etaleInverseImage A).map_comp f g) },
    rfl, rfl⟩

/-- Degenerate decomposition `Z = ∅`: a gluing triple is determined by its sheaf `F₂` on `U`,
`(F₁, F₂, ρ) ↦ F₂` is an equivalence `Tr(X, U, ∅) ≌ Sh(U_et)` (every sheaf on `∅_et` is
terminal). -/
theorem isEquivalence_etaleGluingTriple_snd_of_isEmpty [IsEmpty Z] :
    Functor.IsEquivalence (C := EtaleGluingTriple A j i h) (Comma.snd _ _) := by
  have hT := isTerminalSheafOfIsEmpty (Z := Z) A
  have : Functor.Faithful (C := EtaleGluingTriple A j i h) (Comma.snd _ _) :=
    ⟨fun {_ _} _ _ e ↦ Comma.hom_ext _ _ ((hT _).hom_ext _ _) e⟩
  have : Functor.Full (C := EtaleGluingTriple A j i h) (Comma.snd _ _) :=
    ⟨fun {_ T'} g ↦ ⟨{ left := (hT T'.left).from _, right := g, w := (hT _).hom_ext _ _ }, rfl⟩⟩
  have : Functor.EssSurj (C := EtaleGluingTriple A j i h) (Comma.snd _ _) :=
    ⟨fun F ↦ ⟨⟨_, F, 𝟙 _⟩, ⟨Iso.refl _⟩⟩⟩
  exact {}

end Gluing

/-- Degenerate case: the empty scheme carries no constructible sheaf. -/
theorem not_isConstructibleEtale_of_isEmpty [IsEmpty X]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : ¬ X.IsConstructibleEtale F := by
  rintro ⟨⟨V, ⟨x, -⟩, -⟩, -⟩
  exact isEmptyElim x

/-- A sheaf with an infinite stalk is not constructible. -/
theorem not_isConstructibleEtale_of_infinite (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (x : X.GeometricPoint)
    (hx : Infinite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)) :
    ¬ X.IsConstructibleEtale F := fun hF ↦ by
  have := hF.2 x
  exact not_finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)

/-- Positive case: the zero sheaf (constant `PUnit`) on a nonempty scheme is constructible. -/
theorem isConstructibleEtale_zero [Nonempty X] :
    X.IsConstructibleEtale ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of PUnit)) := by
  have h0 : IsZero ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of PUnit)) :=
    (presheafToSheaf _ _).map_isZero
      (Functor.isZero _ fun _ ↦ AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit))
  have h1 := (sheafToPresheaf _ _).map_isZero h0
  refine ⟨⟨⊤, ⟨Classical.arbitrary X, trivial⟩, ⊤, GrothendieckTopology.top_mem _ _,
    fun W f _ ↦ ⟨AddCommGrpCat.of PUnit, ⟨IsZero.iso (Functor.isZero _ fun V ↦ h1.obj _) ?_⟩⟩⟩,
    fun x ↦ ?_⟩
  · exact ((sheafToPresheaf _ _).map_isZero ((presheafToSheaf _ _).map_isZero
      (Functor.isZero _ fun _ ↦ AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit))))
  · have := AddCommGrpCat.isZero_iff_subsingleton.1
      (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).map_isZero h0)
    exact Finite.of_subsingleton

/-- A sieve on an étale `X`-scheme `V` covers iff the images of its members cover `V`. -/
lemma mem_smallEtaleTopology_iff_forall_exists {V : X.Etale} (S : Sieve V) :
    S ∈ smallEtaleTopology X V ↔
      ∀ x : V.left, ∃ (Z : X.Etale) (g : Z ⟶ V), S g ∧ x ∈ Set.range g.left := by
  have hS : Sieve.ofArrows (fun a : Σ Z : X.Etale, {g : Z ⟶ V // S g} ↦ a.1)
      (fun a ↦ a.2.1) = S := by
    apply le_antisymm
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨a⟩
      exact a.2.2
    · intro Z g hg
      exact Sieve.ofArrows_mk _ _ (⟨Z, ⟨g, hg⟩⟩ : Σ Z : X.Etale, {g : Z ⟶ V // S g})
  have h := ofArrows_mem_smallEtaleTopology_iff
    (fun a : Σ Z : X.Etale, {g : Z ⟶ V // S g} ↦ a.2.1)
  rw [hS] at h
  rw [h]
  constructor
  · intro h x
    have hx : x ∈ ⋃ a : Σ Z : X.Etale, {g : Z ⟶ V // S g}, Set.range a.2.1.left := by
      rw [h]; trivial
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    exact ⟨a.1, a.2.1, a.2.2, ha⟩
  · intro h
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨Z, g, hg, hx⟩ := h x
    exact Set.mem_iUnion.2 ⟨⟨Z, g, hg⟩, hx⟩

/-- `j_et` lifts coverings (a covering of `j(W)` is a covering of `W`). -/
instance isCocontinuous_etaleCompose (j : U ⟶ X) [Etale j] :
    j.etaleCompose.IsCocontinuous (smallEtaleTopology U) (smallEtaleTopology X) where
  cover_lift {W} S hS := by
    rw [mem_smallEtaleTopology_iff_forall_exists] at hS ⊢
    intro x
    obtain ⟨Z, g, hg, hx⟩ := hS x
    have : Etale g.left := inferInstance
    let Z' : U.Etale := MorphismProperty.Over.mk ⊤ (g.left ≫ W.hom)
      (MorphismProperty.comp_mem @AlgebraicGeometry.Etale g.left W.hom this W.prop)
    let g' : Z' ⟶ W := MorphismProperty.Over.homMk g.left rfl trivial
    refine ⟨Z', g', ?_, hx⟩
    let e : j.etaleCompose.obj Z' ⟶ Z := MorphismProperty.Over.homMk (𝟙 Z.left) (by
      change 𝟙 Z.left ≫ Z.hom = (g.left ≫ W.hom) ≫ j
      rw [Category.id_comp, Category.assoc]
      exact (MorphismProperty.Over.w g).symm) trivial
    have he : j.etaleCompose.map g' = e ≫ g := by
      apply MorphismProperty.Over.Hom.ext
      change g.left = 𝟙 _ ≫ g.left
      rw [Category.id_comp]
    change S (j.etaleCompose.map g')
    rw [he]
    exact S.downward_closed hg e

/-- `j_et` sends coverings to coverings. -/
lemma coverPreserving_etaleCompose (j : U ⟶ X) [Etale j] :
    CoverPreserving (smallEtaleTopology U) (smallEtaleTopology X) j.etaleCompose where
  cover_preserve {W S} hS := by
    rw [mem_smallEtaleTopology_iff_forall_exists] at hS ⊢
    intro x
    obtain ⟨Z, g, hg, hx⟩ := hS x
    exact ⟨_, j.etaleCompose.map g, S.image_mem_functorPushforward _ hg, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- `j_et` preserves compatible families. -/
lemma compatiblePreserving_etaleCompose (j : U ⟶ X) [Etale j] :
    CompatiblePreserving (smallEtaleTopology X) j.etaleCompose where
  compatible {F Z _ x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    have hl : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left :=
      congrArg (fun k ↦ k.left) h
    let W' : U.Etale := MorphismProperty.Over.mk ⊤ (f₁.left ≫ Y₁.hom) inferInstance
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl trivial
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left (by
      change _ = f₁.left ≫ Y₁.hom
      rw [← MorphismProperty.Over.w g₁, ← MorphismProperty.Over.w g₂, ← Category.assoc,
        ← Category.assoc, hl]) trivial
    let e : j.etaleCompose.obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ W.hom = (f₁.left ≫ Y₁.hom) ≫ j
      rw [Category.id_comp, Category.assoc, ← MorphismProperty.Over.w f₁]
      rfl)
    have h₁ : e.inv ≫ j.etaleCompose.map g₁' = f₁ := by
      apply MorphismProperty.Over.Hom.ext
      change 𝟙 _ ≫ f₁.left = f₁.left
      rw [Category.id_comp]
    have h₂ : e.inv ≫ j.etaleCompose.map g₂' = f₂ := by
      apply MorphismProperty.Over.Hom.ext
      change 𝟙 _ ≫ f₂.left = f₂.left
      rw [Category.id_comp]
    have key : F.obj.map e.inv.op (F.obj.map (j.etaleCompose.map g₁').op (x g₁ hg₁)) =
        F.obj.map e.inv.op (F.obj.map (j.etaleCompose.map g₂').op (x g₂ hg₂)) :=
      congrArg (F.obj.map e.inv.op) (hx g₁' g₂' hg₁ hg₂ (MorphismProperty.Over.Hom.ext hl))
    rw [← h₁, ← h₂, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact key

/-- `j_et` is continuous. -/
instance isContinuous_etaleCompose (j : U ⟶ X) [Etale j] :
    j.etaleCompose.IsContinuous (smallEtaleTopology U) (smallEtaleTopology X) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_etaleCompose j)
    (coverPreserving_etaleCompose j)

/-- For étale `j`, every presheaf has a right Kan extension along `j_et`, which is a
right adjoint (`(mapPullbackAdj j).op`), so each structured-arrow category has an initial one. -/
theorem hasPointwiseRightKanExtension_etaleCompose_op (j : U ⟶ X) [Etale j]
    (P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) : j.etaleCompose.op.HasPointwiseRightKanExtension P := by
  have hR : j.etaleCompose.op.IsRightAdjoint :=
    (MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance
      trivial).op.isRightAdjoint
  have := isRightAdjoint_iff_hasInitial_structuredArrow.1 hR
  exact fun _ ↦ inferInstance

/-- Restricting the constant sheaf `M` along an étale `j` gives the constant sheaf `M`. -/
noncomputable def etaleComposeConstantSheafIso (j : U ⟶ X) [Etale j] (M : AddCommGrpCat.{u}) :
    j.etaleCompose.op ⋙ ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M).obj ≅
      ((constantSheaf (smallEtaleTopology U) AddCommGrpCat.{u}).obj M).obj :=
  have := hasPointwiseRightKanExtension_etaleCompose_op j
  let c : j.etaleCompose.op ⋙ (Functor.const X.Etaleᵒᵖ).obj M ≅
      (Functor.const U.Etaleᵒᵖ).obj M :=
    NatIso.ofComponents (fun _ ↦ Iso.refl M) (fun _ ↦ rfl)
  (sheafToPresheaf _ _).mapIso
    (((j.etaleCompose.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u}
      (smallEtaleTopology U) (smallEtaleTopology X)).app ((Functor.const _).obj M)).symm ≪≫
    (presheafToSheaf _ _).mapIso c)

/-- The stalk of the constant sheaf `M` at a geometric point is `M`. -/
noncomputable def sheafFiberConstantSheafIso (x : X.GeometricPoint) (M : AddCommGrpCat.{u}) :
    ((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M) ≅ M :=
  let c : (CategoryOfElements.π (pointSmallEtale x.hom).fiber).op ⋙
      (Functor.const X.Etaleᵒᵖ).obj M ≅ (Functor.const _).obj M :=
    NatIso.ofComponents (fun _ ↦ Iso.refl M) (fun _ ↦ rfl)
  ((pointSmallEtale x.hom).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).app
    ((Functor.const _).obj M) ≪≫ HasColimit.isoOfNatIso c ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone _ M⟩

/-- On a nonempty scheme, the constant sheaf of a finite abelian group is
constructible. -/
theorem isConstructibleEtale_constantSheaf [Nonempty X] (M : AddCommGrpCat.{u}) [Finite M] :
    X.IsConstructibleEtale ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M) :=
  ⟨⟨⊤, ⟨Classical.arbitrary X, trivial⟩, ⊤, GrothendieckTopology.top_mem _ _,
    fun W _ _ ↦ ⟨M, ⟨etaleComposeConstantSheafIso (W.hom ≫ (⊤ : X.Opens).ι) M⟩⟩⟩,
    fun x ↦ Finite.of_equiv M
      (sheafFiberConstantSheafIso x M).addCommGroupIsoToAddEquiv.toEquiv.symm⟩

/-- At a nonzero model, the constant sheaf `ℤ/2` on a nonempty scheme is
constructible. -/
theorem isConstructibleEtale_constantSheaf_zmodTwo [Nonempty X] :
    X.IsConstructibleEtale ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod 2)))) :=
  isConstructibleEtale_constantSheaf _

/-- The base change of the empty étale `Spec 𝔽₂`-scheme along `𝟙` is empty (it maps to
`∅`). Catches a base change that forgets `U` (constant at `Y`).
Catalogue: nt-def-direct-image-pushforward-presheaf. -/
theorem isEmpty_left_etaleBaseChange_id_obj_emptyTo :
    IsEmpty ((Hom.etaleBaseChange (𝟙 (Spec (CommRingCat.of (ZMod 2))))).obj
      (MorphismProperty.Over.mk ⊤ (Scheme.emptyTo (Spec (CommRingCat.of (ZMod 2))))
        inferInstance)).left :=
  ⟨fun p ↦ isEmptyElim ((pullback.fst (Scheme.emptyTo _) (𝟙 _)).base p)⟩

/-- `j_et` sends the empty étale `Spec 𝔽₂`-scheme to an empty scheme, for `j = 𝟙`.
Catches a `j_et` that forgets `W` (constant at `j`).
Catalogue: nt-def-extension-by-zero. -/
theorem isEmpty_left_etaleCompose_id_obj_emptyTo :
    IsEmpty ((Hom.etaleCompose (𝟙 (Spec (CommRingCat.of (ZMod 2))))).obj
      (MorphismProperty.Over.mk ⊤ (Scheme.emptyTo (Spec (CommRingCat.of (ZMod 2))))
        inferInstance)).left :=
  ⟨fun p ↦ isEmptyElim (show (∅ : Scheme) from p)⟩

/-- For `P = Hom(-, ∅)` on `(Spec 𝔽₂)_et`, `(𝟙_* P)(∅) = P(∅ ×_{Spec 𝔽₂} Spec 𝔽₂)` has a
point (the projection to `∅`). Catches `(π_* P)(U) = P(Y)` for every `U`.
Catalogue: nt-def-direct-image-pushforward-presheaf. -/
theorem nonempty_etaleDirectImage_id_yoneda_emptyTo :
    Nonempty (((Hom.etaleDirectImage (Type) (𝟙 (Spec (CommRingCat.of (ZMod 2))))).obj
      (yoneda.obj (MorphismProperty.Over.mk ⊤ (Scheme.emptyTo (Spec (CommRingCat.of (ZMod 2))))
        inferInstance))).obj
      (op (MorphismProperty.Over.mk ⊤ (Scheme.emptyTo (Spec (CommRingCat.of (ZMod 2))))
        inferInstance))) :=
  ⟨MorphismProperty.Over.homMk (pullback.fst _ _) (pullback.condition.trans (Category.comp_id _))
    trivial⟩

/-- For `j : ∅ → Spec 𝔽₂` and the constant `Prop`-valued presheaf `True`, `P_!(Spec 𝔽₂)`
is `False` (no `X`-map `Spec 𝔽₂ → ∅`). Catches `P_! = j_* P`, whose value is `True`.
Catalogue: nt-con-extension-by-zero. -/
theorem etaleExtensionByZeroPresheaf_emptyTo_const_true_obj_eq_false :
    ((Hom.etaleExtensionByZeroPresheaf Prop
        (Scheme.emptyTo (Spec (CommRingCat.of (ZMod 2))))).obj
      ((Functor.const (∅ : Scheme.{0}).Etaleᵒᵖ).obj True)).obj
      (op (MorphismProperty.Over.mk ⊤ (𝟙 (Spec (CommRingCat.of (ZMod 2)))) inferInstance)) =
        False := by
  obtain ⟨h⟩ := nonempty_isInitial_etaleExtensionByZeroPresheaf Prop
    (Scheme.emptyTo (Spec (CommRingCat.of (ZMod 2)))) ((Functor.const _).obj True)
    (MorphismProperty.Over.mk ⊤ (𝟙 (Spec (CommRingCat.of (ZMod 2)))) inferInstance)
    fun W ↦ ⟨fun g ↦ isEmptyElim (α := ((∅ : Scheme.{0}) : Type))
      ((g.left ≫ W.hom).base (Classical.arbitrary (Spec (CommRingCat.of (ZMod 2)))))⟩
  exact propext ⟨fun hx ↦ (h.to False).down.down hx, False.elim⟩

/-- No section of the constant presheaf `ℤ/2` on `(Spec 𝔽₂)_et` is supported in `∅`.
Catches a support condition that is dropped (`F_Z = F`).
Catalogue: nt-def-sections-of-a-sheaf-supported-in-a-closed-subscheme. -/
theorem isZero_etaleSectionsWithSupport_bot_const_zmod_two :
    IsZero ((Scheme.etaleSectionsWithSupport AddCommGrpCat.{0}
      (⊥ : Closeds (Spec (CommRingCat.of (ZMod 2))))).obj
        ((Functor.const _).obj (AddCommGrpCat.of (ZMod 2)))) :=
  isZero_etaleSectionsWithSupport_bot _ _

/-- For `Spec \bar{ℚ} = j(Spec \bar{ℚ}) ⊔ i(∅)`, the first component `F₁` of every gluing triple
is a sheaf on `Z = ∅`, hence terminal. Catches a triple whose arrow runs the other way, with `F₁`
a sheaf on `U`.
Catalogue: nt-def-gluing-data-for-a-sheaf-on-a-closed-open-decomposition. -/
theorem nonempty_isTerminal_left_etaleGluingTriple_emptyTo :
    ∀ T : @EtaleGluingTriple (Spec (CommRingCat.of (AlgebraicClosure ℚ))) ∅
      (Spec (CommRingCat.of (AlgebraicClosure ℚ))) AddCommGrpCat.{0} _ (𝟙 _) (Scheme.emptyTo _)
      _ _
      (by
        constructor
        · rw [Set.disjoint_iff]
          rintro _ ⟨-, ⟨y, -⟩⟩
          exact isEmptyElim y
        · rw [codisjoint_iff]
          exact Set.eq_univ_of_forall fun x ↦ Or.inl ⟨x, rfl⟩)
      _ (fun P ↦ by
        have hL := (MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤
          (Scheme.emptyTo (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) inferInstance
          trivial).op.isLeftAdjoint
        have := isLeftAdjoint_iff_hasTerminal_costructuredArrow.1 hL
        have : (Hom.etaleBaseChange (Scheme.emptyTo (Spec (CommRingCat.of
          (AlgebraicClosure ℚ))))).op.HasPointwiseLeftKanExtension P :=
          fun Y ↦ @hasColimit_of_domain_hasTerminal _ _ _ _ (this Y) _
        infer_instance),
    Nonempty (IsTerminal T.left) :=
  fun T ↦ ⟨isTerminalSheafOfIsEmpty _ T.left⟩

/-- Test, `Type`-valued: for `j : ∅ → Spec \bar{ℚ}` and any sheaf `F` of sets on `∅`, the stalk
of `j_! F` at the geometric point `𝟙` is initial (empty). Catches `j_! F = a(j_* F)`, whose stalk
is that of `V ↦ F(V ×_X ∅) = *`, a point; for abelian groups both stalks are zero.
Catalogue: nt-def-extension-by-zero. -/
theorem nonempty_isInitial_sheafFiber_etaleExtensionByZero_emptyTo_types :
    ∀ F : Sheaf (smallEtaleTopology (∅ : Scheme.{0})) (Type 1),
      Nonempty (IsInitial
        (((pointSmallEtale (𝟙 (Spec (CommRingCat.of (AlgebraicClosure ℚ))))).sheafFiber
          (A := Type 1)).obj ((Hom.etaleExtensionByZero (Type 1) (Scheme.emptyTo _)).obj F))) :=
  fun F ↦ nonempty_isInitial_sheafFiber_etaleExtensionByZero (Type 1) (Scheme.emptyTo _) F
    ⟨AlgebraicClosure ℚ, 𝟙 _⟩ (by rintro ⟨y, -⟩; exact isEmptyElim y)

end AlgebraicGeometry.Scheme

namespace CategoryTheory

/-- An adic system with `M_1 = 0` is zero: `ker f_{m+1} = ℓ^{m+1} M_{m+2}` (the field `exact`) and
`f_{m+1}` lands in `0`, so `M_{m+2} = ℓ^{2m+2} M_{m+2} = 0`. -/
theorem AdicSystem.isZero_obj_of_isZero_obj_one {ℓ : ℕ} (M : AdicSystem AddCommGrpCat.{0} ℓ)
    (h : IsZero (M.obj 1)) (n : ℕ) : IsZero (M.obj n) := by
  have key (m : ℕ) (hm : IsZero (M.obj (m + 1))) : IsZero (M.obj (m + 2)) := by
    have := AddCommGrpCat.isZero_iff_subsingleton.1 hm
    suffices hx : ∀ x : M.obj (m + 2), x = 0 from
      AddCommGrpCat.isZero_iff_subsingleton.2 ⟨fun a b ↦ by rw [hx a, hx b]⟩
    intro x
    have hex := (ShortComplex.ab_exact_iff _).1 (M.exact (m + 1))
    obtain ⟨y, rfl⟩ := hex x (Subsingleton.elim _ _)
    obtain ⟨z, rfl⟩ := hex y (Subsingleton.elim _ _)
    have ht := congrArg (fun g ↦ g (((ℓ : ℤ) ^ m) • z)) (M.torsion (m + 2))
    change ((ℓ : ℤ) ^ (m + 2)) • (((ℓ : ℤ) ^ m) • z) = 0 at ht
    change ((ℓ : ℤ) ^ (m + 1)) • (((ℓ : ℤ) ^ (m + 1)) • z) = 0
    rw [smul_smul, ← pow_add] at ht ⊢
    rwa [show m + 1 + (m + 1) = m + 2 + m by omega]
  induction n with
  | zero => simpa only [IsZero.iff_id_eq_zero, pow_zero, one_smul] using M.torsion 0
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ m => exact key m ih

/-- The zero `ℤ_ℓ`-sheaf on a point, `M_n = 0`. -/
def zeroAdicSystem (ℓ : ℕ) : AdicSystem AddCommGrpCat.{0} ℓ where
  obj _ := AddCommGrpCat.of PUnit
  transition _ := 0
  torsion _ := (AddCommGrpCat.isZero_of_subsingleton _).eq_of_src _ _
  transition_w _ := (AddCommGrpCat.isZero_of_subsingleton _).eq_of_src _ _
  exact _ := ShortComplex.exact_of_isZero_X₂ _ (AddCommGrpCat.isZero_of_subsingleton _)
  epi _ := (AddCommGrpCat.isZero_of_subsingleton _).epi _

/-- Degenerate case: the zero `ℤ_ℓ`-sheaf is flat. -/
theorem zeroAdicSystem_isFlat (ℓ : ℕ) : (zeroAdicSystem ℓ).IsFlat := fun _ _ ↦
  ⟨(AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)).eq_of_src _ _,
    ShortComplex.exact_of_isZero_X₂ _
      (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit))⟩

/-- The terms of the torsion `ℤ_2`-sheaf `ℤ/2` on a point. -/
def zmodTwoObj : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of (ZMod 1)
  | _ + 1 => AddCommGrpCat.of (ZMod 2)

/-- The transition maps of `ℤ/2`. -/
def zmodTwoTransition : (n : ℕ) → zmodTwoObj (n + 1) ⟶ zmodTwoObj n
  | 0 => 0
  | _ + 1 => 𝟙 _

lemma zmodTwo_smul_id (n : ℕ) :
    (((2 : ℕ) : ℤ) ^ (n + 1)) • 𝟙 (AddCommGrpCat.of (ZMod 2)) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext x
  simp only [Nat.cast_ofNat, AddCommGrpCat.hom_zsmul, AddCommGrpCat.hom_id,
    AddMonoidHom.smul_apply, AddMonoidHom.id_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat, h2,
    ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul,
    AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]

/-- `ℤ/2` as a `ℤ_2`-sheaf on a point (`M_0 = 0`, `M_n = ℤ/2`, identity transitions). -/
def zmodTwoAdicSystem : AdicSystem AddCommGrpCat.{0} 2 where
  obj := zmodTwoObj
  transition := zmodTwoTransition
  torsion
    | 0 => (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (ZMod 1))).eq_of_src _ _
    | n + 1 => zmodTwo_smul_id n
  transition_w
    | 0 => (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (ZMod 1))).eq_of_tgt _ _
    | n + 1 => by
      change _ ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact zmodTwo_smul_id n
  exact
    | 0 => (ShortComplex.ab_exact_iff _).2 fun x _ ↦ ⟨x, by simp⟩
    | n + 1 => (ShortComplex.ab_exact_iff _).2 fun x hx ↦ ⟨0, by
      change x = 0 at hx
      simp only [Nat.cast_ofNat, AddCommGrpCat.hom_zsmul, AddCommGrpCat.hom_id,
        AddMonoidHom.smul_apply, AddMonoidHom.id_apply, smul_zero, hx]⟩
  epi
    | 0 => (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (ZMod 1))).epi _
    | n + 1 => show Epi (𝟙 _) from inferInstance

/-- Non-instance: the torsion `ℤ_2`-sheaf `ℤ/2` is not flat (`ker 2 ≠ 2 M_2` on `M_2 = ℤ/2`). -/
theorem zmodTwoAdicSystem_not_isFlat : ¬ zmodTwoAdicSystem.IsFlat := by
  intro hF
  obtain ⟨w, hw⟩ := hF 1 1
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 hw (show ZMod 2 from 1) (by
    change ((2 : ℕ) : ℤ) ^ 1 • (1 : ZMod 2) = 0
    decide)
  have key : ∀ z : ZMod 2, ((2 : ℕ) : ℤ) ^ 1 • z ≠ 1 := by decide
  exact key y hy

/-- The term `M_n = ℤ/ℓ^n` of the constant `ℤ_ℓ`-sheaf. -/
abbrev zmodPowObj (ℓ n : ℕ) : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod (ℓ ^ n))

/-- The reduction map `ℤ/ℓ^{n+1} → ℤ/ℓ^n`. -/
def zmodPowTransition (ℓ n : ℕ) : zmodPowObj ℓ (n + 1) ⟶ zmodPowObj ℓ n :=
  AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom

lemma zmodPowTransition_intCast (ℓ n : ℕ) (k : ℤ) :
    zmodPowTransition ℓ n (k : ZMod (ℓ ^ (n + 1))) = (k : ZMod (ℓ ^ n)) :=
  map_intCast (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))) k

lemma zmodPow_smul_id (ℓ n : ℕ) : ((ℓ ^ n : ℕ) : ℤ) • 𝟙 (zmodPowObj ℓ n) = 0 := by
  ext x
  change ((ℓ ^ n : ℕ) : ℤ) • x = 0
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- The constant `ℤ_ℓ`-sheaf on a point, `M_n = ℤ/ℓ^n` with the reductions mod `ℓ^n`. -/
def zmodPowAdicSystem (ℓ : ℕ) : AdicSystem AddCommGrpCat.{0} ℓ where
  obj := zmodPowObj ℓ
  transition := zmodPowTransition ℓ
  torsion n := by exact_mod_cast zmodPow_smul_id ℓ n
  transition_w n := by
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change zmodPowTransition ℓ n (((ℓ : ℤ) ^ n) • (k : ZMod (ℓ ^ (n + 1)))) = 0
    rw [zsmul_eq_mul, ← Int.cast_mul, zmodPowTransition_intCast, Int.cast_mul]
    have : (((ℓ : ℤ) ^ n : ℤ) : ZMod (ℓ ^ n)) = 0 := by
      exact_mod_cast ZMod.natCast_self (ℓ ^ n)
    rw [this, zero_mul]
  exact n := (ShortComplex.ab_exact_iff _).2 fun x hx ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change zmodPowTransition ℓ n (k : ZMod (ℓ ^ (n + 1))) = 0 at hx
    rw [zmodPowTransition_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨q, rfl⟩ := hx
    refine ⟨(q : ZMod (ℓ ^ (n + 1))), ?_⟩
    change ((ℓ : ℤ) ^ n) • (q : ZMod (ℓ ^ (n + 1))) = _
    rw [zsmul_eq_mul]
    push_cast
    rfl
  epi n := (AddCommGrpCat.epi_iff_surjective _).2
    (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))))

/-- The constant `ℤ_ℓ`-sheaf `(ℤ/ℓ^n)_n` is flat for `ℓ ≠ 0`: on `ℤ/ℓ^{n+s}` the kernel of
multiplication by `ℓ^n` is `ℓ^s ℤ/ℓ^{n+s}`. -/
theorem zmodPowAdicSystem_isFlat (ℓ : ℕ) (hℓ : ℓ ≠ 0) : (zmodPowAdicSystem ℓ).IsFlat := by
  intro n s
  have hw : ((ℓ ^ s : ℤ) • 𝟙 (zmodPowObj ℓ (n + s))) ≫ ((ℓ ^ n : ℤ) • 𝟙 (zmodPowObj ℓ (n + s)))
      = 0 := by
    ext x
    change ((ℓ : ℤ) ^ n) • (((ℓ : ℤ) ^ s) • x) = 0
    rw [smul_smul, ← pow_add]
    exact_mod_cast congrArg (fun f : zmodPowObj ℓ (n + s) ⟶ zmodPowObj ℓ (n + s) ↦ f x)
      (zmodPow_smul_id ℓ (n + s))
  refine ⟨hw, (ShortComplex.ab_exact_iff _).2 fun x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  change ((ℓ : ℤ) ^ n) • (k : ZMod (ℓ ^ (n + s))) = 0 at hx
  rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow,
    pow_add] at hx
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (pow_ne_zero n (Int.natCast_ne_zero.2 hℓ))).1 hx
  refine ⟨(q : ZMod (ℓ ^ (n + s))), ?_⟩
  change ((ℓ : ℤ) ^ s) • (q : ZMod (ℓ ^ (n + s))) = _
  rw [zsmul_eq_mul, hq]
  push_cast
  rfl

/-- The constant `ℤ_2`-sheaf `ℤ_2 = (ℤ/2^n)_n` on a point, the standard `ℤ_ℓ`-sheaf of Milne,
*Lectures on étale cohomology*, §19, p. 124, at `ℓ = 2`. -/
def twoAdicIntegersSystem : AdicSystem AddCommGrpCat.{0} 2 := zmodPowAdicSystem 2

/-- The constant `ℤ_2`-sheaf is flat. -/
theorem twoAdicIntegersSystem_isFlat : twoAdicIntegersSystem.IsFlat :=
  zmodPowAdicSystem_isFlat 2 two_ne_zero

/-- Some `ℤ_2`-sheaf is not flat (`ℤ/2` on a point). Catches a definition of `IsFlat` that every
adic system satisfies.
Catalogue: nt-def-flat-sheaf-of-modules. -/
theorem exists_adicSystem_not_isFlat : ∃ M : AdicSystem AddCommGrpCat.{0} 2, ¬ M.IsFlat :=
  ⟨zmodTwoAdicSystem, zmodTwoAdicSystem_not_isFlat⟩

end CategoryTheory
