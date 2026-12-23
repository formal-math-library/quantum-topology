import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.CotangentSpaces
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.UniversalMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSectionFinal
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.LeftFibrationHom
import Canon.Lemmas.FurtherNotions.DerivationExamples.PairFibration

/-!
# Initial deformations of the points of an affine prestack

Let `Y` be a prestack whose points have an initial object, so that `Y` is affine.  The deformations
of each point of `Y` along split square-zero extensions have an initial object: the cotangent space
of `Y` at the point.

## Main results

* `ComplementaryLemmas.DeformationTheory.leftFibrations_pointAndPair`: the left fibration of deformations.
* `ComplementaryLemmas.DeformationTheory.isFinalOver_zeroDeformation`: deformations along zero modules.
* `ComplementaryLemmas.DeformationTheory.exists_isStronglyInitial_deformationsAt`: initial deformations.
* `ComplementaryLemmas.DeformationTheory.hasCotangentSpaces_spec`: affine prestacks have cotangent spaces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {P D : SSet.{u}}

/-- A simplex of a standard simplex outside the boundary starts at the vertex `0`. -/
theorem map_const_zero_of_notMem_boundary {n m : ℕ} {b : (Δ[n + 1] : SSet.{u}) _⦋m⦌}
    (hb : b ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op b = (boundaryVertex n 0).1 := by
  obtain ⟨i, hi⟩ := not_not.1 hb 0
  exact SSet.stdSimplex.ext _ _ fun _ => le_antisymm
    (((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)

/-- A family of paths starts at the starts of the paths. -/
theorem ι₀_cylinderOf {Z W : SSet.{u}} (f : Z ⟶ (ihom Δ[1]).obj W) :
    ι₀ ≫ cylinderOf f = f ≫ SSet.evalAt W (stdSimplex.obj₀Equiv.symm 0) := by
  rw [cylinderOf, uncurry_eq]
  rfl

/-- A family of paths ends at the ends of the paths. -/
theorem ι₁_cylinderOf {Z W : SSet.{u}} (f : Z ⟶ (ihom Δ[1]).obj W) :
    ι₁ ≫ cylinderOf f = f ≫ SSet.evalAt W (stdSimplex.obj₀Equiv.symm 1) := by
  rw [cylinderOf, uncurry_eq]
  rfl

/-- If `P` and `D` have initial objects, so have the arrows of `P` with an end in `D`. -/
theorem exists_isStronglyInitial_arrows {a : P _⦋0⦌} (ha : IsStronglyInitial a) (d : D ⟶ P)
    {o : D _⦋0⦌} (ho : IsStronglyInitial o) :
    ∃ v : (Limits.pullback (SSet.evalAt P (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) d : SSet.{u})
      _⦋0⦌, IsStronglyInitial v := by
  obtain ⟨e⟩ := ha.nonempty_edge (d.app _ o)
  have hsq := IsPullback.of_hasPullback (SSet.evalAt P (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) d
  obtain ⟨v, hv₁, hv₂⟩ := exists_app_of_isPullback hsq (SSet.diagramVertex
    (SSet.yonedaEquiv.symm e.edge)) o (by
      rw [SSet.evalAt_app_diagramVertex, SSet.Edge.yonedaEquiv_symm_app_one])
  refine ⟨v, fun n σ hσ => ?_⟩
  obtain ⟨g₀, hg₀⟩ := ha n (σ ≫ Limits.pullback.fst _ _ ≫ SSet.evalAt P
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
      rw [NatTrans.comp_app_apply, hσ, NatTrans.comp_app_apply, hv₁,
        SSet.evalAt_app_diagramVertex, SSet.Edge.yonedaEquiv_symm_app_zero])
  obtain ⟨τ, hτ⟩ := ho n (σ ≫ Limits.pullback.snd _ _) (by
    rw [NatTrans.comp_app_apply, hσ, hv₂])
  obtain ⟨F, hF₀, hF₁, hF⟩ := ha.exists_extension_ends (S := ∂Δ[n + 1])
    (cylinderOf (σ ≫ Limits.pullback.fst _ _)) g₀ (τ ≫ d)
    (by rw [ι₀_cylinderOf, hg₀, Category.assoc])
    (by rw [ι₁_cylinderOf, Category.assoc, Limits.pullback.condition, ← Category.assoc, ← hτ,
      Category.assoc])
    fun m b hb => by
      rw [map_const_zero_of_notMem_boundary hb]
      refine (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hg₀).trans ?_
      rw [NatTrans.comp_app_apply, hσ, NatTrans.comp_app_apply, hv₁,
        SSet.evalAt_app_diagramVertex, SSet.Edge.yonedaEquiv_symm_app_zero]
  refine ⟨Limits.pullback.lift (pathsOf F) τ ?_, Limits.pullback.hom_ext ?_ ?_⟩
  · rw [← ι₁_cylinderOf, cylinderOf_pathsOf, hF₁]
  · rw [Category.assoc, Limits.pullback.lift_fst, comp_pathsOf, hF, pathsOf_cylinderOf]
  · rw [Category.assoc, Limits.pullback.lift_snd, hτ]

/-- A map along which every vertex has a final lift preserves initial vertices. -/
theorem isStronglyInitial_app_of_final_lifts {E D : SSet.{u}} {q : E ⟶ D}
    (hq : ∀ d : D _⦋0⦌, ∃ e, q.app _ e = d ∧ IsFinalOver q e) {v : E _⦋0⦌}
    (hv : IsStronglyInitial v) : IsStronglyInitial (q.app _ v) := by
  classical
  choose s hs hf using hq
  intro n τ hτ
  obtain ⟨σ, hσ, hσq⟩ := IsFinalOver.exists_extension_vertices (π := q)
    (fun b => if b = boundaryVertex n 0 then v else s (τ.app _ b)) τ
    (fun b => by
      split_ifs with h
      · rw [h, hτ]
      · exact hs _)
    fun m b hb => by
      have h : (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌
          (Fin.last (m + 1))).op b ≠ boundaryVertex n 0 := fun h => by
        have hb' := (stdSimplex.mem_nonDegenerate_iff_strictMono _).1
          ((Subcomplex.mem_nonDegenerate_iff _ b).1 hb)
        have h₁ := hb' (Fin.last_pos (n := m))
        refine (Fin.not_lt_zero _) (h₁.trans_eq ?_)
        exact congrArg (fun x : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ => x.1 0) h
      rw [if_neg h]
      exact hf _
  obtain ⟨l, hl⟩ := hv n σ ((hσ _).trans (if_pos rfl))
  exact ⟨l ≫ q, by rw [← Category.assoc, hl, hσq]⟩

/-- A vertex over a final one is final over the base of a pullback. -/
theorem isFinalOver_of_isPullback {E' E D' D : SSet.{u}} {t : E' ⟶ E} {q' : E' ⟶ D'} {q : E ⟶ D}
    {g : D' ⟶ D} (sq : IsPullback t q' q g) {e : E' _⦋0⦌} (he : IsFinalOver q (t.app _ e)) :
    IsFinalOver q' e := by
  intro n σ τ hστ hσ
  obtain ⟨l, hl, hlq⟩ := he n (σ ≫ t) (τ ≫ g)
    (by rw [Category.assoc, sq.w, ← Category.assoc, hστ, Category.assoc])
    (by rw [NatTrans.comp_app_apply, hσ])
  refine ⟨sq.lift l τ hlq, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hl]
  · rw [Category.assoc, sq.lift_snd, hστ]

/-- The value of a family of maps at a vertex. -/
theorem lift_const_comp_uncurry {K X Z : SSet.{u}} (f : Z ⟶ (ihom K).obj X) (a : K _⦋0⦌) :
    lift (SSet.const a) (𝟙 Z) ≫ uncurry f = f ≫ SSet.evalAt X a := by
  rw [uncurry_eq]
  rfl

end

variable {k : Type u} [CommRing k]

variable (k) in
/-- The square-zero extension of an algebra by the zero module is the algebra. -/
theorem zeroSection_augmentation :
    Cotangent.zeroSection k ≫ augmentation k = curry (snd _ _) := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)), augmentation,
    Category.assoc, Category.assoc, ← NatTrans.naturality, ← Category.assoc (splitExtension k),
    splitExtension_comp, ← Category.assoc, Cotangent.zeroSection_squareZeroTriangle,
    Category.assoc, curry_pre_app, ← curry_natural_left, ← curry_natural_right]
  rfl

variable (Y : Prestack k)

/-- The deformed point and the pair of a deformation. -/
def pointAndPair : deformations Y ⟶ Limits.pullback Y.proj (animatedModules.toAlgebra k) :=
  Limits.pullback.lift (deformations.point Y) (deformations.pair Y) (deformations.point_proj Y)

/-- The deformed point. -/
theorem pointAndPair_fst : pointAndPair Y ≫ Limits.pullback.fst _ _ = deformations.point Y :=
  Limits.pullback.lift_fst _ _ _

/-- The pair. -/
theorem pointAndPair_snd : pointAndPair Y ≫ Limits.pullback.snd _ _ = deformations.pair Y :=
  Limits.pullback.lift_snd _ _ _

/-- The deformations form a left fibration over the deformed points with a module. -/
theorem leftFibrations_pointAndPair : leftFibrations (pointAndPair Y) := by
  intro A B j hj
  refine ⟨fun {f g} sq => ?_⟩
  let o : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const o
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  have hi : ∀ {Z X : SSet.{u + 1}} (G : Z ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
      i ▷ Z ≫ uncurry G = snd _ _ ≫ G ≫ SSet.evalAt X o := by
    intro Z X G
    rw [← lift_const_comp_uncurry, ← Category.assoc]
    congr 1
  have h₁ : f ≫ deformations.point Y = j ≫ g ≫ Limits.pullback.fst _ _ := by
    rw [← pointAndPair_fst, ← Category.assoc, sq.w, Category.assoc]
  have h₂ : f ≫ deformations.pair Y = j ≫ g ≫ Limits.pullback.snd _ _ := by
    rw [← pointAndPair_snd, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨L, hL, hu, hv⟩ := Y.property.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    (uncurry (g ≫ Limits.pullback.snd _ _ ≫ augmentation k)) (snd _ _ ≫ g ≫ Limits.pullback.fst _ _)
    (uncurry (f ≫ Limits.pullback.fst _ _))
    (by
      rw [hi, Category.assoc, Category.assoc, Category.assoc, Category.assoc, augmentation_target,
        Limits.pullback.condition])
    (by
      rw [← uncurry_natural_right, Category.assoc, Limits.pullback.condition, ← Category.assoc f,
        h₂, ← uncurry_natural_left, Category.assoc, Category.assoc])
    (by rw [hi, Category.assoc, h₁, whiskerLeft_snd_assoc])
  have h₃ : curry L ≫ SSet.evalAt _ o = g ≫ Limits.pullback.fst _ _ := by
    have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ ·)
      ((hi (curry L)).symm.trans ((congrArg (i ▷ B ≫ ·) (uncurry_curry L)).trans hu))
    simpa only [lift_snd_assoc, Category.id_comp] using h
  refine ⟨⟨Limits.pullback.lift (curry L) (g ≫ Limits.pullback.snd _ _) ?_,
    Limits.pullback.hom_ext ?_ ?_, Limits.pullback.hom_ext ?_ ?_⟩⟩
  · rw [← curry_natural_right, hL, curry_uncurry, Category.assoc]
  · rw [Category.assoc, Limits.pullback.lift_fst, ← curry_natural_left, hv, curry_uncurry]
  · rw [Category.assoc, Limits.pullback.lift_snd, ← h₂]
  · rw [Category.assoc, pointAndPair_fst, deformations.point, Limits.pullback.lift_fst_assoc, h₃]
  · rw [Category.assoc, pointAndPair_snd, Limits.pullback.lift_snd]

/-- The deformation of a point along the zero module. -/
def zeroDeformation : Y.points ⟶ deformations Y :=
  Limits.pullback.lift (curry (snd _ _)) (Y.proj ≫ Cotangent.zeroSection k) (by
    rw [Category.assoc, zeroSection_augmentation, ← curry_natural_left, ← curry_natural_right]
    rfl)

/-- The point that the deformation along the zero module deforms. -/
theorem zeroDeformation_point : zeroDeformation Y ≫ deformations.point Y = 𝟙 _ := by
  rw [zeroDeformation, deformations.point, Limits.pullback.lift_fst_assoc,
    ← lift_const_comp_uncurry, uncurry_curry, lift_snd]

/-- **Deformations along zero modules are final** among those over the deformed points. -/
theorem isFinalOver_zeroDeformation (y : Y.points _⦋0⦌) :
    IsFinalOver (deformations.point Y) ((zeroDeformation Y).app _ y) := by
  have := Cotangent.quasicategory_animatedAlgebras k
  have : InnerFibration Y.proj := Y.property.innerFibration
  intro n σ τ hστ hσ
  obtain ⟨M, hM, hMA⟩ := Cotangent.isFinalOver_zeroSection (Y.proj.app _ y) n
    (σ ≫ deformations.pair Y) (τ ≫ Y.proj)
    (by rw [Category.assoc, ← deformations.point_proj, ← Category.assoc, hστ, Category.assoc])
    (by
      rw [NatTrans.comp_app_apply, hσ, ← NatTrans.comp_app_apply, zeroDeformation,
        Limits.pullback.lift_snd, NatTrans.comp_app_apply])
  obtain ⟨l, hl, hl₁, hlv⟩ := exists_lift_homotopy_one (p := Y.proj) ∂Δ[n + 1]
    (fun b => by simp [SSet.boundary_obj_eq_univ]) (uncurry (σ ≫ Limits.pullback.fst _ _)) τ
    (uncurry (M ≫ augmentation k))
    (by rw [lift_const_comp_uncurry, Category.assoc, hστ])
    (by
      rw [← uncurry_natural_right, Category.assoc, Limits.pullback.condition, ← Category.assoc,
        ← hM, Category.assoc, uncurry_natural_left])
    (by rw [lift_const_comp_uncurry, Category.assoc, augmentation_target, hMA])
    fun m b _ hb => by
      have hb' : (⟨(Δ[n + 1] : SSet.{u + 1}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b, by
            simp [SSet.boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) =
          boundaryVertex n (Fin.last (n + 1)) := by
        obtain ⟨i, hi⟩ := not_not.1 hb (Fin.last (n + 1))
        exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last i))))
      refine ⟨(SSet.Edge.InvStruct.invStructId y).ofEq
        (((SSet.Edge.id_edge _).trans (SSet.yonedaEquiv_const_one _).symm).trans
          (congrArg SSet.yonedaEquiv ?_))⟩
      rw [hb', SSet.EdgeExtension.lift_const_uncurry, NatTrans.comp_app_apply, hσ,
        ← NatTrans.comp_app_apply, zeroDeformation, Limits.pullback.lift_fst,
        ← SSet.EdgeExtension.lift_const_uncurry, uncurry_curry, lift_snd]
  refine ⟨Limits.pullback.lift (curry l) M ?_, Limits.pullback.hom_ext ?_ ?_, ?_⟩
  · rw [← curry_natural_right, hlv, curry_uncurry]
  · rw [Category.assoc, Limits.pullback.lift_fst, ← curry_natural_left, hl, curry_uncurry]
  · rw [Category.assoc, Limits.pullback.lift_snd, hM]
  · rw [deformations.point, Limits.pullback.lift_fst_assoc, ← lift_const_comp_uncurry,
      uncurry_curry, hl₁]

/-- The points of a prestack form a quasicategory. -/
theorem quasicategory_points : Quasicategory Y.points := by
  have := Cotangent.quasicategory_animatedAlgebras k
  have : InnerFibration Y.proj := Y.property.innerFibration
  exact quasicategory_of_innerFibration Y.proj

/-- Deformations carry along equivalences of the deformed points. -/
theorem isIsofibration_point : InfinityCat.IsIsofibration (deformations.point Y) := by
  have := quasicategory_points Y
  have h₁ : InfinityCat.IsIsofibration (Limits.pullback.fst Y.proj (animatedModules.toAlgebra k)) :=
    (isIsofibration_toAlgebra k).of_isPullback (IsPullback.of_hasPullback _ _).flip
  have := h₁.1
  have h₂ : InfinityCat.IsIsofibration (pointAndPair Y) :=
    isIsofibration_of_isCoCartesianFibration
      (isCoCartesianFibration_of_leftFibrations (leftFibrations_pointAndPair Y))
  rw [← pointAndPair_fst]
  exact h₂.trans h₁

variable {Y} {a : Y.points _⦋0⦌}

/-- **The deformations of each point of an affine prestack have an initial object.** -/
theorem exists_isStronglyInitial_deformationsAt (ha : IsStronglyInitial a) (y : Y.points _⦋0⦌) :
    ∃ v : (deformationsAt Y y) _⦋0⦌, IsStronglyInitial v := by
  have := quasicategory_points Y
  obtain ⟨o, ho, hoy⟩ := exists_slice_vertex y
  let d := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
  have hd : leftFibrations d := altSlice.leftFibrations_forget _
  obtain ⟨n₀, hn₀⟩ := exists_isStronglyInitial_arrows ha d ho
  let r := Limits.pullback.fst (SSet.evalAt Y.points (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) d ≫
    (ihom Δ[1]).map Y.proj
  have hr : leftFibrations r := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hd)
    (leftFibrations_ihom_map Y.property _)
  have sq := IsPullback.of_hasPullback (deformations.point Y) d
  have hsq : IsPullback (Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _) (by rw [Category.assoc, sq.w]))
      (Limits.pullback.fst (deformations.point Y) d ≫ deformations.pair Y) r (augmentation k) := by
    refine IsPullback.paste_vert (IsPullback.of_right ?_ (Limits.pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback _ _).flip) (IsPullback.of_hasPullback _ _)
    rw [Limits.pullback.lift_snd]
    exact sq.flip
  obtain ⟨e, he⟩ := (exists_isStronglyInitial_iff_of_iso hsq.isoPullback).2
    ((exists_isStronglyInitial_pullback_iff hr hn₀ (augmentation k)).2
      (exists_isStronglyInitial_underObjects_augmentation k _))
  let q := Limits.pullback.snd (deformations.point Y) d
  have hq : InfinityCat.IsIsofibration q := by
    have := quasicategory_of_leftFibrations hd
    exact (isIsofibration_point Y).of_isPullback sq
  obtain ⟨hE, hD, hin, hlift⟩ := hq
  have hqe : IsStronglyInitial (q.app _ e) := isStronglyInitial_app_of_final_lifts (fun δ => by
    obtain ⟨w, hw, hwδ⟩ := exists_app_of_isPullback sq
      ((zeroDeformation Y).app _ (d.app _ δ)) δ (by
        rw [← NatTrans.comp_app_apply, zeroDeformation_point]
        rfl)
    exact ⟨w, hwδ, isFinalOver_of_isPullback sq (hw ▸ isFinalOver_zeroDeformation Y _)⟩) he
  obtain ⟨f, hf⟩ := hqe.exists_invStruct ho
  obtain ⟨v, e', ⟨I⟩, he'⟩ := hlift _ _ f hf
  have hv : IsStronglyInitial v := he.of_invStruct I
  have hqv : q.app _ v = o := by
    have h := (e'.map q).tgt_eq
    rw [Edge.map_edge, he', f.tgt_eq] at h
    exact h.symm
  have hi : IsInitialOver q v := hv.isInitialOver (hqv.symm ▸ ho)
  let t : Limits.pullback (deformations.point Y) d ⟶ deformations Y := Limits.pullback.fst _ _
  have ht : (deformations.point Y).app _ (t.app _ v) = y := by
    rw [← NatTrans.comp_app_apply, sq.w, NatTrans.comp_app_apply]
    exact (congrArg _ hqv).trans hoy
  refine ⟨⟨t.app _ v, (vertex_mem_fibre_iff _ _ _).2 ht⟩, fun n σ hσ => ?_⟩
  have hσy : (σ ≫ (InfinityCat.fibre (deformations.point Y) y).ι) ≫ deformations.point Y =
      SSet.const o ≫ d := by
    rw [Category.assoc, InfinityCat.fibre_ι_comp, comp_const, const_comp, hoy]
  obtain ⟨l, hl, hlq⟩ := hi n (Limits.pullback.lift _ _ hσy) (SSet.const o)
    (by rw [Limits.pullback.lift_snd, comp_const]) (by
      refine app_ext_of_isPullback sq ?_ ?_
      · rw [← NatTrans.comp_app_apply, Limits.pullback.lift_fst, NatTrans.comp_app_apply, hσ]
        rfl
      · rw [← NatTrans.comp_app_apply, Limits.pullback.lift_snd, SSet.const_app_vertex]
        exact hqv.symm)
  have hly : (l ≫ t) ≫ deformations.point Y = SSet.const y := by
    rw [Category.assoc, sq.w, ← Category.assoc, hlq, const_comp, hoy]
  refine ⟨Subcomplex.lift (l ≫ t) (InfinityCat.range_le_fibre _ _ _ hly),
    (cancel_mono (InfinityCat.fibre _ _).ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hl, Limits.pullback.lift_fst]

/-- **Affine prestacks have connective cotangent spaces.** -/
theorem hasCotangentSpaces_of_isStronglyInitial (ha : IsStronglyInitial a) :
    HasCotangentSpaces Y 0 :=
  hasCotangentSpaces_zero_iff.2 (exists_isStronglyInitial_deformationsAt ha)

/-- The spectrum of an animated algebra has connective cotangent spaces. -/
theorem hasCotangentSpaces_spec (A : (animatedAlgebras k) _⦋0⦌) :
    HasCotangentSpaces (Prestack.Spec A) 0 :=
  hasCotangentSpaces_of_isStronglyInitial (HomInitial.isStronglyInitial_identity A)

end ComplementaryLemmas.DeformationTheory

end
