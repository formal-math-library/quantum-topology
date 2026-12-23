import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.DerivedGeometry.SimplicialQCoh.Sanity
import Canon.InfinityCat.AlgebraObjects.Sanity
import Canon.InfinityCat.NDelta.Sanity
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical

/-!
# Tests of the monoidal pullback over an arbitrary commutative ring

Monoidal pullback is strictly functorial, lies over `N(Δᵒᵖ)`, and takes at a point the value at
the image of the point.  A prestack without points has a tuple of sheaves over each vertex of
`N(Δᵒᵖ)`, and the pullback keeps tuples over different vertices apart.  Pullback is a monoidal
functor along every map of prestacks, underlying a symmetric monoidal one; it takes tuples of
structure sheaves to tuples of structure sheaves and is pullback on the underlying
infinity-categories.  Over every simplicial set over `N(Fin_*)` it carries coCartesian edges to
coCartesian edges, and over `N(Fin_*)` itself it is the symmetric monoidal functor of pullback.
Along the identity of the spectrum of a nonzero algebra the zero sheaf does not become a unit;
along the map from the empty prestack it becomes the structure sheaf.  Along the inclusions of the
two points of the constant prestack with two points it picks out the sheaf of that point, so it
depends on the map.
-/

namespace DerivedGeometry.SimplicialMonoidalPullbackSanity

universe u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat (homVertexEquiv NDelta)

variable {k : Type u} [CommRing k]

/-- On the symmetric monoidal infinity-categories monoidal pullback is pullback. -/
theorem qcMonoidalPullback_fst {X Y : Prestack k} (f : X ⟶ Y) :
    Prestack.qcMonoidalPullback f ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ Prestack.qcPullback f :=
  Limits.pullback.lift_fst _ _ _

/-- Monoidal pullback along the identity changes nothing. -/
theorem qcMonoidalPullback_id (Y : Prestack k) : Prestack.qcMonoidalPullback (𝟙 Y) = 𝟙 _ := by
  apply Limits.pullback.hom_ext
  · rw [qcMonoidalPullback_fst, SimplicialQCohSanity.qcPullback_id, Category.comp_id,
      Category.id_comp]
  · exact (Prestack.qcMonoidalPullback_proj (𝟙 Y)).trans (Category.id_comp _).symm

/-- Monoidal pullback along a composite is the composite, in the opposite order. -/
theorem qcMonoidalPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.qcMonoidalPullback (f ≫ g) =
      Prestack.qcMonoidalPullback g ≫ Prestack.qcMonoidalPullback f := by
  apply Limits.pullback.hom_ext
  · rw [qcMonoidalPullback_fst, Category.assoc, qcMonoidalPullback_fst, ← Category.assoc,
      SimplicialQCohSanity.qcPullback_comp, ← Category.assoc, qcMonoidalPullback_fst]
  · exact (Prestack.qcMonoidalPullback_proj (f ≫ g)).trans
      (((congrArg _ (Prestack.qcMonoidalPullback_proj f)).trans
        (Prestack.qcMonoidalPullback_proj g)).symm.trans (Category.assoc _ _ _).symm)

section Base

/-! ### Over any base

Instead of `N(Δᵒᵖ)` any simplicial set `S` over `N(Fin_*)` may be given.  For `N(Fin_*)` itself
monoidal pullback is pullback as a symmetric monoidal functor. -/

variable {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Over InfinityCat.NFin.{u + 1})

/-- If no base is given, it is `N(Δᵒᵖ)` with the cut functor. -/
theorem qcMonoidalPullback_none :
    Prestack.qcMonoidalPullback f =
      Prestack.qcMonoidalPullback f (some (Over.mk (NDelta.cut.{u + 1} 1))) := rfl

/-- On the symmetric monoidal infinity-categories monoidal pullback over `S` is pullback. -/
theorem qcMonoidalPullback_some_fst :
    Prestack.qcMonoidalPullback f (some S) ≫ Limits.pullback.fst (Prestack.qcProj X) S.hom =
      Limits.pullback.fst (Prestack.qcProj Y) S.hom ≫ Prestack.qcPullback f :=
  Limits.pullback.lift_fst _ _ _

/-- Monoidal pullback over `S` lies over `S`. -/
theorem qcMonoidalPullback_some_snd :
    Prestack.qcMonoidalPullback f (some S) ≫ Limits.pullback.snd (Prestack.qcProj X) S.hom =
      Limits.pullback.snd (Prestack.qcProj Y) S.hom :=
  Limits.pullback.lift_snd _ _ _

/-- Monoidal pullback over `S` carries coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_qcMonoidalPullback
    (e : (Limits.pullback (Prestack.qcProj Y) S.hom : SSet.{u + 1}) _⦋1⦌)
    (he : InfinityCat.IsCoCartesianEdge (Limits.pullback.snd (Prestack.qcProj Y) S.hom) e) :
    InfinityCat.IsCoCartesianEdge (Limits.pullback.snd (Prestack.qcProj X) S.hom)
      ((Prestack.qcMonoidalPullback f (some S)).app _ e) := by
  have hY := Prestack.isSymmetricMonoidal_qcProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k) Y
  refine InfinityCat.IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  exact (congrArg (fun φ : Limits.pullback (Prestack.qcProj Y) S.hom ⟶
      (Prestack.QCTensor X : SSet.{u + 1}) =>
    InfinityCat.IsCoCartesianEdge (Prestack.qcProj X) (φ.app _ e))
    (qcMonoidalPullback_some_fst f S)).mpr ((FurtherTheory.QCPullback.isSymMonFunctor f).2 _
      ((InfinityCat.Straightening.isCoCartesianEdge_app_iff_of_isPullback
        hY.isCoCartesianFibration
          (IsPullback.of_hasPullback (Prestack.qcProj Y) S.hom) e).2 he))

/-- Over `N(Fin_*)` itself monoidal pullback is the symmetric monoidal functor of pullback, the
symmetric monoidal infinity-categories being unchanged up to isomorphism. -/
theorem isSymMonFunctor_qcMonoidalPullback :
    InfinityCat.IsSymMonFunctor (Limits.pullback.snd (Prestack.qcProj Y) (𝟙 _))
        (Limits.pullback.snd (Prestack.qcProj X) (𝟙 _))
        (Prestack.qcMonoidalPullback f (some (Over.mk (𝟙 _)))) ∧
      ∃ (eY : Limits.pullback (Prestack.qcProj Y) (𝟙 _) ≅ (Prestack.QCTensor Y : SSet.{u + 1}))
        (eX : Limits.pullback (Prestack.qcProj X) (𝟙 _) ≅ (Prestack.QCTensor X : SSet.{u + 1})),
        eY.hom ≫ Prestack.qcProj Y = Limits.pullback.snd _ _ ∧
        eX.hom ≫ Prestack.qcProj X = Limits.pullback.snd _ _ ∧
        Prestack.qcPullback f =
          eY.inv ≫ Prestack.qcMonoidalPullback f (some (Over.mk (𝟙 _))) ≫ eX.hom := by
  refine ⟨⟨qcMonoidalPullback_some_snd f (Over.mk (𝟙 _)),
      isCoCartesianEdge_qcMonoidalPullback f (Over.mk (𝟙 _))⟩,
    asIso (Limits.pullback.fst _ _), asIso (Limits.pullback.fst _ _), ?_, ?_, ?_⟩
  · exact Limits.pullback.condition.trans (Category.comp_id _)
  · exact Limits.pullback.condition.trans (Category.comp_id _)
  · rw [Iso.eq_inv_comp]
    exact (qcMonoidalPullback_some_fst f (Over.mk (𝟙 _))).symm

/-- Monoidal pullback is compatible with the change of base along every map over `N(Fin_*)`. -/
theorem qcMonoidalPullback_some_map {T : Over InfinityCat.NFin.{u + 1}} (h : T ⟶ S) :
    Prestack.qcMonoidalPullback f (some T) ≫
        Limits.pullback.map (Prestack.qcProj X) T.hom (Prestack.qcProj X) S.hom (𝟙 _) h.left (𝟙 _)
          (by simp) (by simp) =
      Limits.pullback.map (Prestack.qcProj Y) T.hom (Prestack.qcProj Y) S.hom (𝟙 _) h.left (𝟙 _)
          (by simp) (by simp) ≫
        Prestack.qcMonoidalPullback f (some S) := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, qcMonoidalPullback_some_fst,
      Category.comp_id, Category.assoc, qcMonoidalPullback_some_fst, Limits.pullback.lift_fst_assoc,
      Category.comp_id]
  · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, qcMonoidalPullback_some_snd,
      Category.assoc, qcMonoidalPullback_some_snd, Limits.pullback.lift_snd]

end Base

/-- The value of a pulled back tuple at a point is the value at the image of the point. -/
theorem qcMonoidalPullback_value {X Y : Prestack k} (f : X ⟶ Y)
    (a : (InfinityCat.associativeMonoidalTotal (Prestack.qcProj Y)) _⦋0⦌)
    (x : (Prestack.simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌) :
    ((homVertexEquiv _ _).symm ((Limits.pullback.fst (Prestack.qcProj X) _).app _
        ((Prestack.qcMonoidalPullback f).app _ a)).1.1).app _ x =
      ((homVertexEquiv _ _).symm
        ((Limits.pullback.fst (Prestack.qcProj Y) _).app _ a).1.1).app _
          ((Prestack.simplicialPointsMap f).app _ x) := by
  have h : (Limits.pullback.fst (Prestack.qcProj X) _).app _
      ((Prestack.qcMonoidalPullback f).app _ a) =
        (Prestack.qcPullback f).app _ ((Limits.pullback.fst (Prestack.qcProj Y) _).app _ a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (qcMonoidalPullback_fst f) (op ⦋0⦌)) a
  rw [h]
  exact SimplicialQCohSanity.qcPullback_value f _ x

/-- A prestack without points has a tuple of sheaves over each vertex of `N(Δᵒᵖ)`. -/
theorem exists_vertex_over (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌))
    (v : (NDelta.{u + 1} 1) _⦋0⦌) :
    ∃ a, (InfinityCat.associativeMonoidal (Prestack.qcProj Y)).app _ a = v := by
  obtain ⟨x, hx, -⟩ := SimplicialQCohSanity.existsUnique_vertex_of_isEmpty Y hY
    ((NDelta.cut.{u + 1} 1).app _ v)
  have h : yonedaEquiv.symm x ≫ Prestack.qcProj Y =
      yonedaEquiv.symm v ≫ NDelta.cut.{u + 1} 1 := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hx]
  refine ⟨yonedaEquiv (Limits.pullback.lift _ _ h), ?_⟩
  refine ((SSet.yonedaEquiv_comp _ _).symm).trans ?_
  exact (congrArg SSet.yonedaEquiv (Limits.pullback.lift_snd _ _ h)).trans
    (Equiv.apply_symm_apply _ v)

/-- There is a prestack on which pullback along the identity separates two tuples of sheaves of
different lengths. -/
theorem exists_separated :
    ∃ (Y : Prestack k) (a b : (InfinityCat.associativeMonoidalTotal (Prestack.qcProj Y)) _⦋0⦌),
      (Prestack.qcMonoidalPullback (𝟙 Y)).app _ a ≠
        (Prestack.qcMonoidalPullback (𝟙 Y)).app _ b := by
  obtain ⟨Y, hY⟩ := SimplicialQCohSanity.exists_empty (k := k)
  obtain ⟨a, ha⟩ := exists_vertex_over Y hY (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨b, hb⟩ := exists_vertex_over Y hY (NDelta.pt fun _ => ⦋1⦌)
  refine ⟨Y, a, b, fun h => ?_⟩
  rw [qcMonoidalPullback_id] at h
  have h' : a = b := h
  rw [h'] at ha
  have h01 := InfinityCat.NDeltaSanity.pt_injective (ha.symm.trans hb)
  exact absurd (congrArg SimplexCategory.len (congrFun h01 0)) (by simp)

/-- Along every map of prestacks pullback of sheaves is a monoidal functor. -/
theorem isMonoidalFunctor_qcMonoidalPullback {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.IsMonoidalFunctor (InfinityCat.associativeMonoidal (Prestack.qcProj Y))
      (InfinityCat.associativeMonoidal (Prestack.qcProj X)) (Prestack.qcMonoidalPullback f) :=
  Prestack.isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k) f

/-- Pullback along every map of prestacks is symmetric monoidal: monoidal pullback forgets no
more than the symmetry. -/
theorem isSymMonFunctor_qcPullback {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.IsSymMonFunctor (Prestack.qcProj Y) (Prestack.qcProj X) (Prestack.qcPullback f) :=
  FurtherTheory.QCPullback.isSymMonFunctor f

/-- For every length, the tuple of copies of the structure sheaf over `[n]` goes to the tuple of
copies of the structure sheaf of the source over `[n]`. -/
theorem qcMonoidalPullback_structureSheaves {X Y : Prestack k} (f : X ⟶ Y) (n : ℕ) :
    ∃ a : (InfinityCat.associativeMonoidalTotal (Prestack.qcProj Y)) _⦋0⦌,
      ((Limits.pullback.fst (Prestack.qcProj Y) _).app _ a).1 =
          (homVertexEquiv _ _ (SimplicialQCohSanity.unitFamily Y n),
            InfinityCat.NFin.pt.{u + 1} n) ∧
        (InfinityCat.associativeMonoidal (Prestack.qcProj X)).app _
            ((Prestack.qcMonoidalPullback f).app _ a) = NDelta.pt (fun _ => ⦋n⦌) ∧
        ((Limits.pullback.fst (Prestack.qcProj X) _).app _
            ((Prestack.qcMonoidalPullback f).app _ a)).1 =
          (homVertexEquiv _ _ (SimplicialQCohSanity.unitFamily X n),
            InfinityCat.NFin.pt.{u + 1} n) := by
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ :=
    InfinityCat.AlgebraObjectsSanity.existsUnique_vertex_associativeMonoidalTotal
      (Prestack.qcProj Y) ⟨_, SimplicialQCohSanity.structureSheaf_mem Y n⟩
      (NDelta.pt.{u + 1} fun _ : Fin 1 => ⦋n⦌) (by
        rw [InfinityCat.NDelta.cut_pt]
        exact congrArg InfinityCat.NFin.pt (by simp [InfinityCat.DeltaN.numCells]))
  refine ⟨a, congrArg Subtype.val ha, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.qcMonoidalPullback_proj f)
      (op ⦋0⦌)) a).trans ha'
  · have h : (Limits.pullback.fst (Prestack.qcProj X) _).app _
        ((Prestack.qcMonoidalPullback f).app _ a) =
          (Prestack.qcPullback f).app _ ((Limits.pullback.fst (Prestack.qcProj Y) _).app _ a) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (qcMonoidalPullback_fst f) (op ⦋0⦌)) a
    rw [h, ha]
    exact SimplicialQCohSanity.qcPullback_structureSheaf f n

/-- On the underlying infinity-categories, which are those of sheaves, monoidal pullback is
pullback of sheaves. -/
theorem qcMonoidalPullback_underlying {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.fibreMap (Prestack.qcMonoidalPullback f) (Prestack.qcMonoidalPullback_proj f)
          (NDelta.corolla.{u + 1} 1) ≫ InfinityCat.associativeUnderlying (Prestack.qcProj X) =
        InfinityCat.associativeUnderlying (Prestack.qcProj Y) ≫
          InfinityCat.fibreMap (Prestack.qcPullback f) (Prestack.qcPullback_proj f)
            (InfinityCat.NFin.pt.{u + 1} 1) ∧
      IsIso (InfinityCat.associativeUnderlying (Prestack.qcProj Y)) := by
  refine ⟨(cancel_mono (InfinityCat.underlying (Prestack.qcProj X)).ι).1 ?_,
    InfinityCat.isIso_associativeUnderlying _⟩
  simp only [InfinityCat.associativeUnderlying, InfinityCat.fibreMap, Category.assoc,
    Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [qcMonoidalPullback_fst]

/-- On the spectrum of a nonzero algebra there are a structure sheaf and a zero sheaf over `[1]`.
Pullback along the identity keeps the one a unit and the other none; pullback along the map from
the empty prestack sends both to one sheaf. -/
theorem exists_identity_nonunit_and_empty_collapse (A : CommAlgCat.{u} k) [Nontrivial A] :
    ∃ (X Y : Prestack k) (f : X ⟶ Y)
      (a b : (InfinityCat.associativeMonoidalTotal (Prestack.qcProj Y)) _⦋0⦌),
      InfinityCat.IsUnitVertex (Prestack.qcProj Y)
        ((Limits.pullback.fst (Prestack.qcProj Y) _).app _
          ((Prestack.qcMonoidalPullback (𝟙 Y)).app _ a)) ∧
      ¬ InfinityCat.IsUnitVertex (Prestack.qcProj Y)
        ((Limits.pullback.fst (Prestack.qcProj Y) _).app _
          ((Prestack.qcMonoidalPullback (𝟙 Y)).app _ b)) ∧
      (Prestack.qcMonoidalPullback f).app _ a = (Prestack.qcMonoidalPullback f).app _ b := by
  let Y := Prestack.Spec ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A)))
  obtain ⟨O, Z, hO, hZ, -⟩ := SimplicialQCohSanity.exists_unit_and_not_unit (k := k) A
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ :=
    InfinityCat.AlgebraObjectsSanity.existsUnique_vertex_associativeMonoidalTotal
      (Prestack.qcProj Y) O.1 (NDelta.corolla.{u + 1} 1)
      (((SimplicialQCohSanity.mem_QC_iff Y O.1).1 O.2).trans InfinityCat.cut_corolla.symm)
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ :=
    InfinityCat.AlgebraObjectsSanity.existsUnique_vertex_associativeMonoidalTotal
      (Prestack.qcProj Y) Z.1 (NDelta.corolla.{u + 1} 1)
      (((SimplicialQCohSanity.mem_QC_iff Y Z.1).1 Z.2).trans InfinityCat.cut_corolla.symm)
  obtain ⟨X, f, hX⟩ := Prestack.exists_hom_of_isEmpty Y
  refine ⟨X, Y, f, a, b, ?_, ?_, ?_⟩
  · rw [qcMonoidalPullback_id]
    exact ha.symm ▸ hO
  · rw [qcMonoidalPullback_id]
    exact fun h => hZ (hb ▸ h)
  · have hpa := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.qcMonoidalPullback_proj f) (op ⦋0⦌)) a).trans ha'
    have hpb := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.qcMonoidalPullback_proj f) (op ⦋0⦌)) b).trans hb'
    refine InfinityCat.app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_
      (hpa.trans hpb.symm)
    have hc : ∀ c : (InfinityCat.associativeMonoidalTotal (Prestack.qcProj X)) _⦋0⦌,
        (Prestack.qcProj X).app _ ((Limits.pullback.fst (Prestack.qcProj X) _).app _ c) =
          (NDelta.cut.{u + 1} 1).app _
            ((InfinityCat.associativeMonoidal (Prestack.qcProj X)).app _ c) := fun c =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.pullback.condition :
        Limits.pullback.fst (Prestack.qcProj X) (NDelta.cut.{u + 1} 1) ≫ Prestack.qcProj X =
          Limits.pullback.snd (Prestack.qcProj X) (NDelta.cut.{u + 1} 1) ≫ NDelta.cut.{u + 1} 1)
        (op ⦋0⦌)) c
    refine (SimplicialQCohSanity.existsUnique_vertex_of_isEmpty X hX _).unique (hc _) ?_
    rw [hc]
    exact congrArg _ (hpb.trans hpa.symm)

open MonoidalCategory CartesianMonoidalCategory in
/-- On the constant prestack with two points there is a sheaf that is the structure sheaf at one
point and the zero sheaf at the other: pullback along the one inclusion of the point gives a unit
and pullback along the other gives none. -/
theorem exists_pullback_depends_on_map [Nontrivial k] :
    ∃ (Y : Prestack k) (f g : Prestack.point k ⟶ Y)
      (a : (InfinityCat.associativeMonoidalTotal (Prestack.qcProj Y)) _⦋0⦌),
      InfinityCat.IsUnitVertex (Prestack.qcProj (Prestack.point k))
        ((Limits.pullback.fst (Prestack.qcProj (Prestack.point k)) _).app _
          ((Prestack.qcMonoidalPullback f).app _ a)) ∧
      ¬ InfinityCat.IsUnitVertex (Prestack.qcProj (Prestack.point k))
        ((Limits.pullback.fst (Prestack.qcProj (Prestack.point k)) _).app _
          ((Prestack.qcMonoidalPullback g).app _ a)) := by
  let Y := Prestack.PrestackFibreProductSanity.twoPoints k
  let P : SSet.{u + 1} := Prestack.simplicialPointsOf Y
  let ι : Bool → Fin 1 → Type u := fun b _ => bif b then PEmpty.{u + 1} else PUnit.{u + 1}
  let c : P ⟶ nerve (Discrete (ULift.{u + 1} Bool)) :=
    (Prestack.simplicialPointsOf Y).ι ≫ fst _ _ ≫ Limits.pullback.snd _ _
  let which : ∀ {d : SimplexCategoryᵒᵖ}, P.obj d → Bool := fun {d} x =>
    ((c.app d x).obj 0).as.down
  have hwhich : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : P.obj d),
      which (P.map θ x) = which x := fun {d d'} θ x => by
    have hn : c.app d' (P.map θ x) = (nerve _).map θ (c.app d x) :=
      NatTrans.naturality_apply c θ x
    change ((c.app d' (P.map θ x)).obj 0).as.down = _
    rw [hn]
    exact congrArg ULift.down
      (Discrete.eq_of_hom ((c.app d x).map (homOfLE (Fin.zero_le _)))).symm
  let s : P ⟶ simplicialModuleFamily k :=
    { app := fun d => ↾fun x => (SimplicialModuleTuple.freeSection (ι (which x))).app d
        ((Prestack.simplicialPointsOf.algebra Y).app d x)
      naturality := fun d d' θ => by
        ext x
        change (SimplicialModuleTuple.freeSection (ι (which (P.map θ x)))).app d'
          ((Prestack.simplicialPointsOf.algebra Y).app d' (P.map θ x)) =
            (simplicialModuleFamily k).map θ
              ((SimplicialModuleTuple.freeSection (ι (which x))).app d
                ((Prestack.simplicialPointsOf.algebra Y).app d x))
        rw [hwhich θ x, NatTrans.naturality_apply, NatTrans.naturality_apply] }
  obtain ⟨h, hh, hhc⟩ := InfinityCat.exists_hom_coCartesianSections
    (q := simplicialModuleFamilyProj k)
    (g := Prestack.simplicialPointsOf.algebra Y ▷ InfinityCat.NFin.{u + 1})
    (L := (Δ[0] : SSet.{u + 1})) (fst _ _ ≫ s) (SSet.const (InfinityCat.NFin.pt.{u + 1} 1))
    (SSet.hom_ext fun d => by
      ext ⟨x, z⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (SimplicialModuleTuple.freeSection_proj (ι (which x))) d)
        ((Prestack.simplicialPointsOf.algebra Y).app d x))
    fun e _ => SimplicialModuleTuple.isCoCartesianEdge_freeSection _ _
  have hpull : ∀ b : Bool, h ≫ Prestack.qcPullback (Prestack.PrestackFibreProductSanity.sect k b) =
      SimplicialModuleTuple.freeSheaves (ι b) (Prestack.point k) := fun b => by
    refine InfinityCat.coCartesianFamilies_hom_ext ?_ ?_
    · refine Eq.trans ?_
        (SimplicialModuleTuple.exists_freeSheaves (ι b) (Prestack.point k)).choose_spec.1.symm
      have hf : Prestack.qcPullback (Prestack.PrestackFibreProductSanity.sect k b) ≫
          (Prestack.QCTensor (Prestack.point k)).ι ≫ fst _ _ =
            ((Prestack.QCTensor Y).ι ≫ fst _ _) ≫ (MonoidalClosed.pre (Prestack.simplicialPointsMap
              (Prestack.PrestackFibreProductSanity.sect k b))).app (simplicialModuleFamily k) := by
        rw [reassoc_of% (SimplicialQCohSanity.qcPullback_ι
          (Prestack.PrestackFibreProductSanity.sect k b)), whiskerRight_fst, Category.assoc]
      refine (congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans
        (congrArg (h ≫ ·) hf))).trans ?_
      refine (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm).trans ?_
      refine (MonoidalClosed.uncurry_pre_app _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) hh).trans (SSet.hom_ext fun d => ?_)
      ext ⟨x, z⟩
      have hb : which ((Prestack.simplicialPointsMap
          (Prestack.PrestackFibreProductSanity.sect k b)).app d x) = b := by
        refine congrArg (fun v : (nerve (Discrete (ULift.{u + 1} Bool))).obj d =>
          (v.obj 0).as.down) (ConcreteCategory.congr_hom (NatTrans.congr_app
            (Limits.pullback.lift_snd (f := stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
              (g := stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u + 1} Bool))))
              (𝟙 _) (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b))))
              (stdSimplex.isTerminalObj₀.hom_ext _ _)) d) x.1.1)
      change (SimplicialModuleTuple.freeSection (ι (which ((Prestack.simplicialPointsMap
          (Prestack.PrestackFibreProductSanity.sect k b)).app d x)))).app d
          ((Prestack.simplicialPointsOf.algebra Y).app d ((Prestack.simplicialPointsMap
            (Prestack.PrestackFibreProductSanity.sect k b)).app d x)) =
        (SimplicialModuleTuple.freeSection (ι b)).app d
          ((Prestack.simplicialPointsOf.algebra (Prestack.point k)).app d x)
      rw [hb]
      exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Prestack.simplicialPointsMap_algebra (Prestack.PrestackFibreProductSanity.sect k b)) d) x)
    · exact ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·)
        (Prestack.qcPullback_proj _)).trans hhc)).trans
          (SimplicialModuleTuple.freeSheaves_proj (ι b) _).symm
  obtain ⟨a, ⟨ha, -⟩, -⟩ :=
    InfinityCat.AlgebraObjectsSanity.existsUnique_vertex_associativeMonoidalTotal
      (Prestack.qcProj Y) (SSet.yonedaEquiv h) (NDelta.corolla.{u + 1} 1)
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hhc).trans ((SSet.yonedaEquiv_const _).trans
          InfinityCat.cut_corolla.symm)))
  have hval : ∀ b : Bool, (Limits.pullback.fst (Prestack.qcProj (Prestack.point k)) _).app _
      ((Prestack.qcMonoidalPullback (Prestack.PrestackFibreProductSanity.sect k b)).app _ a) =
        SSet.yonedaEquiv (SimplicialModuleTuple.freeSheaves (ι b) (Prestack.point k)) := fun b => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (qcMonoidalPullback_fst (Prestack.PrestackFibreProductSanity.sect k b)) (op ⦋0⦌)) a).trans ?_
    refine (congrArg ((Prestack.qcPullback (Prestack.PrestackFibreProductSanity.sect k b)).app
      (op ⦋0⦌)) ha).trans ?_
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hpull b))
  refine ⟨Y, Prestack.PrestackFibreProductSanity.sect k false,
    Prestack.PrestackFibreProductSanity.sect k true, a, ?_, ?_⟩
  · rw [hval false]
    exact SimplicialModuleTuple.isUnitVertex_freeSheaves _
  · rw [hval true]
    obtain ⟨y, hy⟩ : ∃ y : (Prestack.simplicialPointsOf (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
        (Prestack.simplicialPointsOf.algebra (Prestack.point k)).app _ y =
          nerveEquiv.symm ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj
            (CommAlgCat.of k k)) :=
      ⟨⟨((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ _, _), rfl⟩, rfl⟩
    exact SimplicialModuleTuple.not_isUnitVertex_zeroSheaf y hy rfl

end DerivedGeometry.SimplicialMonoidalPullbackSanity
