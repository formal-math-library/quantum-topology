import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalClass
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.ProperPushforward.PointForms

/-!
# Top forms into the homology of the dualising sheaf at affine opens

Let `D : X ⟶ T` be a map, `Q` a sheaf on `T` with a map `a : D^* Q ⟶ ω` and at each affine open
`y` of `X` let the differentials be the first homology of `Q` at `D y`, naturally, and let the
homology of `Q` there be that of an algebra, naturally.  Then the product of the classes of the
differentials followed by `a` maps the top forms at `y` to the homology of `ω` in degree `d`,
linearly and naturally, and bijectively where the algebra has exterior homology and `a` is
bijective in degree `d`.  This is the trace of the diagonal in Verdier's computation of the
dualising sheaf.

## Main results

* `DerivedGeometry.Prestack.isIso_ring_sheafHomologyIn_map`: maps of sheaves fix the rings;
* `DerivedGeometry.Prestack.exists_diagonalForms`: the maps of top forms.
-/

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map on homology of the class of an edge of single modules. -/
theorem singleHomologyIn_map_homMk (n : ℤ) {v w : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge v w) :
    (singleHomologyIn k n).map (HomotopyCategory.homMk e.toTruncated) =
      SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap e) :=
  HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj
    (singleModules k : SSet.{u + 1})) (fun v => (SemifreePair.ofVertex v).ringHomologyIn n)
    (fun e => SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
    (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp
      (SSet.Edge.CompStruct.ofTruncated h)) e.toTruncated

/-- The rings of homology of single modules do not depend on the degree. -/
theorem singleHomologyIn_ring (n : ℤ) :
    singleHomologyIn k n ⋙ RingModule.ringFunctor (k := k) =
      singleHomologyIn k 0 ⋙ RingModule.ringFunctor := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun v w e => ?_
  have h₁ := congrArg RingModule.Hom.ring (singleHomologyIn_map_homMk n (SSet.Edge.ofTruncated e))
  have h₀ := congrArg RingModule.Hom.ring (singleHomologyIn_map_homMk 0 (SSet.Edge.ofTruncated e))
  exact (h₁.trans h₀.symm).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Algebra ℚ k] in
/-- Edges of single modules with one simplex give one map on homology. -/
theorem ringHomologyMapIn_edgeMap_congr (n : ℤ) {a b a' b' : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    (t : SSet.Edge a b) (t' : SSet.Edge a' b') (ha : a = a') (hb : b = b')
    (h : t.edge = t'.edge) :
    SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap t) =
      eqToHom (congrArg (fun v => (SemifreePair.ofVertex v).ringHomologyIn n) ha) ≫
        SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap t') ≫
          eqToHom (congrArg (fun v => (SemifreePair.ofVertex v).ringHomologyIn n) hb.symm) := by
  subst ha hb
  obtain rfl : t = t' := SSet.Edge.ext h
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Algebra ℚ k] in
/-- The map of modules of the map of an equality is bijective. -/
theorem RingModule.bijective_eqToHom_map {M N : RingModule k} (h : M = N) :
    Function.Bijective (eqToHom h).map := by
  subst h
  exact Function.bijective_id

namespace Prestack

/-- A map of sheaves is invertible on the rings of homology at a point. -/
theorem isIso_ring_sheafHomologyIn_map {Y : Prestack k} (n : ℤ)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {F F' : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory} (φ : F ⟶ F') :
    IsIso ((sheafHomologyIn n Y).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})) y)) φ)).ring := by
  obtain ⟨R, hR⟩ := exists_vertexOf_eq ((dgPoints.algebra Y).app _ y)
  have h₀ : IsIso ((homologyAt Y y).map φ).ring := by
    have h := homologyAt_map_ring (R := R) hR.symm φ
    have : IsIso (eqToHom (sheafHomology_ring (R := R) hR.symm F).symm ≫
        ((homologyAt Y y).map φ).ring) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (eqToHom (sheafHomology_ring (R := R) hR.symm F).symm) _
  have h := Functor.congr_hom (singleHomologyIn_ring (k := k) n)
    ((mapHomotopyCategory ((SSet.truncation 2).map (qcohSingle Y))).map
      ((hoPair _ _).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})) y)) φ)))
  simp only [Functor.comp_map, RingModule.ringFunctor_map] at h
  show IsIso ((singleHomologyIn k n).map _).ring
  rw [h]
  have : IsIso ((singleHomologyIn k 0).map ((mapHomotopyCategory
      ((SSet.truncation 2).map (qcohSingle Y))).map
        ((hoPair _ _).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})) y)) φ)))).ring := h₀
  have hi : ∀ {a b c d : CommAlgCat.{u} k} (p : a = b) (g : b ⟶ c) (q : c = d), IsIso g →
      IsIso (eqToHom p ≫ g ≫ eqToHom q) := by
    rintro a b c d rfl g rfl hg
    simpa using hg
  exact hi _ _ _ this

section Transfer

variable {X T : Prestack k} (D : X ⟶ T) {Q : (QCoh T : SSet.{u + 1}) _⦋0⦌}
  {ω : (QCoh X : SSet.{u + 1}) _⦋0⦌}
  (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
      ((underlyingPullback D).app _ Q) ⟶
    HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1})) ω)
  (n : ℤ)

/-- The values of `Q` at images of points are those of the pullback. -/
theorem qcohSingle_app_pullback {m : SimplexCategoryᵒᵖ} (σ : (dgPoints X : SSet.{u + 1}).obj m)
    (F : (QCoh T : SSet.{u + 1}).obj m) :
    (qcohSingle X).app m (σ, (underlyingPullback D).app m F) =
      (qcohSingle T).app m ((dgPointsMap D).app m σ, F) :=
  congrArg (fun g => g.app m (σ, F)) (whiskerLeft_qcohSingle D)

/-- The homology of `Q` at the image of a point is that of the pullback at the point. -/
theorem sheafHomologyIn_pullback_obj (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    (sheafHomologyIn n T).obj (.mk ((dgPointsMap D).app _ y), .mk Q) =
      (sheafHomologyIn n X).obj (.mk y, .mk ((underlyingPullback D).app _ Q)) :=
  (congrArg (fun v : (singleModules k : SSet.{u + 1}) _⦋0⦌ =>
    (SemifreePair.ofVertex v).ringHomologyIn n) (qcohSingle_app_pullback D y Q)).symm

/-- The map on homology at a point of a map out of a pullback. -/
def pullbackHomologyMap (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    (sheafHomologyIn n T).obj (.mk ((dgPointsMap D).app _ y), .mk Q) ⟶
      (sheafHomologyIn n X).obj (.mk y, .mk ω) :=
  eqToHom (sheafHomologyIn_pullback_obj D n y) ≫
    (sheafHomologyIn n X).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) y)) a)

/-- The map is invertible on rings. -/
theorem isIso_ring_pullbackHomologyMap (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    IsIso (pullbackHomologyMap D a n y).ring := by
  have := isIso_ring_sheafHomologyIn_map n y a
  have : IsIso (eqToHom (sheafHomologyIn_pullback_obj D (Q := Q) n y)).ring :=
    (RingModule.ringFunctor (k := k)).map_isIso (eqToHom (sheafHomologyIn_pullback_obj D n y))
  exact IsIso.comp_isIso' this ‹_›

set_option maxHeartbeats 800000 in
/-- The homology of a pullback along a map of points is that of `Q` along its image. -/
theorem sheafHomologyIn_map_pointClass_pullback {y y' : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y y') :
    (sheafHomologyIn n X).map (pointClass e ((underlyingPullback D).app _ Q)) =
      eqToHom (sheafHomologyIn_pullback_obj D n y).symm ≫
        (sheafHomologyIn n T).map (pointClass (e.map (dgPointsMap D)) Q) ≫
          eqToHom (sheafHomologyIn_pullback_obj D n y') := by
  have hσ : (QCoh X : SSet.{u + 1}).σ 0 ((underlyingPullback D).app _ Q) =
      (underlyingPullback D).app _ ((QCoh T : SSet.{u + 1}).σ 0 Q) :=
    (SSet.σ_naturality_apply (underlyingPullback D) 0 Q).symm
  have hT := sheafHomologyIn_map_pointClass (T := T) n (e.map (dgPointsMap D)) Q
  have hX := sheafHomologyIn_map_pointClass (T := X) n e ((underlyingPullback D).app _ Q)
  have hc := ringHomologyMapIn_edgeMap_congr n ((pointPairEdge (T := X) e _).map (qcohSingle X))
    ((pointPairEdge (T := T) (e.map (dgPointsMap D)) Q).map (qcohSingle T))
    (qcohSingle_app_pullback D y Q) (qcohSingle_app_pullback D y' Q)
    ((congrArg (fun G => (qcohSingle X).app _ (e.edge, G)) hσ).trans
      (qcohSingle_app_pullback D e.edge ((QCoh T : SSet.{u + 1}).σ 0 Q)))
  exact hX.trans (hc.trans (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hT.symm))

/-- A map of sheaves commutes with a map of points. -/
theorem sheafHomologyIn_map_interchange {y y' : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y y') :
    (sheafHomologyIn n X).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
        (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) y)) a) ≫
      (sheafHomologyIn n X).map (pointClass e ω) =
    (sheafHomologyIn n X).map (pointClass e ((underlyingPullback D).app _ Q)) ≫
      (sheafHomologyIn n X).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
        (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) y')) a) :=
  ((sheafHomologyIn n X).map_comp _ _).symm.trans ((congrArg (sheafHomologyIn n X).map
    (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
        ((sheafHomologyIn n X).map_comp _ _))

/-- The map is natural in the point. -/
theorem pullbackHomologyMap_natural {y y' : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y y') :
    pullbackHomologyMap D a n y ≫ (sheafHomologyIn n X).map (pointClass e ω) =
      (sheafHomologyIn n T).map (pointClass (e.map (dgPointsMap D)) Q) ≫
        pullbackHomologyMap D a n y' := by
  refine (Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·)
    ((sheafHomologyIn_map_interchange D a n e).trans (congrArg (· ≫ _)
      (sheafHomologyIn_map_pointClass_pullback D n e)))).trans ?_)
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end Transfer

/-- The maps of rings along a map of points do not depend on the degree. -/
theorem sheafHomologyIn_map_pointClass_ring_eq {T : Prestack k} (m n : ℤ)
    {y y' : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    (Q : (QCoh T : SSet.{u + 1}) _⦋0⦌) (x : ((sheafHomologyIn m T).obj (.mk y, .mk Q)).ring) :
    ((sheafHomologyIn m T).map (pointClass e Q)).ring.hom x =
      ((sheafHomologyIn n T).map (pointClass e Q)).ring.hom x :=
  (sheafHomologyIn_map_pointClass_ring m e Q x).trans
    (sheafHomologyIn_map_pointClass_ring n e Q x).symm

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- **The top forms into the homology of the dualising sheaf.** The products of the classes of
the differentials, followed by `a`, are linear, natural in the points, and bijective where the
algebra has exterior homology over the ring and `a` is bijective in degree `d`. -/
theorem exists_diagonalForms {X T : Prestack k} (D : X ⟶ T) {Q : (QCoh T : SSet.{u + 1}) _⦋0⦌}
    {ω : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
        ((underlyingPullback D).app _ Q) ⟶
      HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1})) ω)
    (d : ℕ) {ι : Type v} (y : ι → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (ν : ∀ i, Ω[((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring⁄k]
      ≃ₗ[((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring]
        ((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).module)
    (hν : ∀ (i j : ι) (e : SSet.Edge (y i) (y j)) x,
      ((sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap D)) Q)).map
          (ν i (KaehlerDifferential.D k _ x)) =
        ν j (KaehlerDifferential.D k _
          (((sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap D)) Q)).ring.hom x)))
    (B : ι → CommDGAlgCat.{u} k)
    (φ : ∀ i, ((sheafHomologyIn 0 T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring →+*
      (B i).homologyZero)
    (κ : ∀ i (n : ℤ), ((sheafHomologyIn n T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).module
      ≃+ (B i).homologyModule n)
    (hκ : ∀ i (n : ℤ)
      (r : ((sheafHomologyIn n T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring) x,
      κ i n (r • x) = φ i r • κ i n x)
    (hκe : ∀ (i j : ι) (e : SSet.Edge (y i) (y j)), ∃ f : B i ⟶ B j,
      (∀ (n : ℤ) x,
        κ j n (((sheafHomologyIn n T).map (pointClass (e.map (dgPointsMap D)) Q)).map x) =
          CommDGAlgCat.homologyModuleMap f n (κ i n x)) ∧
      ∀ r, φ j (((sheafHomologyIn 0 T).map (pointClass (e.map (dgPointsMap D)) Q)).ring.hom r) =
        CommDGAlgCat.homologyZeroMap f (φ i r)) :
    ∃ L : ∀ i, canonicalModule k ((sheafHomologyIn (d : ℤ) X).obj (.mk (y i), .mk ω)).ring d →+
        ((sheafHomologyIn (d : ℤ) X).obj (.mk (y i), .mk ω)).module,
      (∀ i (r : ((sheafHomologyIn (d : ℤ) X).obj (.mk (y i), .mk ω)).ring) w,
        L i (r • w) = r • L i w) ∧
      (∀ (i j : ι) (e : SSet.Edge (y i) (y j)) w,
        ((sheafHomologyIn (d : ℤ) X).map (pointClass e ω)).map (L i w) =
          L j (canonicalModuleMap
            ((sheafHomologyIn (d : ℤ) X).map (pointClass e ω)).ring.hom d w)) ∧
      ∀ i, Function.Bijective (φ i) →
        (∃ (e : Module.Basis (Fin d) (B i).homologyZero ((B i).homologyModule 1))
          (t : Module.Basis Unit (B i).homologyZero ((B i).homologyModule (d : ℤ))),
          t () = ProperPushforward.classProduct e) →
        Function.Bijective ((sheafHomologyIn (d : ℤ) X).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
          (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) (y i))) a)).map →
        Function.Bijective (L i) := by
  let : Invertible (2 : k) := (Invertible.map (algebraMap ℚ k) (2 : ℚ)).copy _
    (map_ofNat (algebraMap ℚ k) 2).symm
  let P := fun i =>
    (sheafHomologyIn (d : ℤ) T).obj (.mk ((dgPointsMap D).app _ (y i)), .mk Q)
  let A : ∀ i, (⟨(P i).ring, (P i).module⟩ : RingModule k) ⟶
      (sheafHomologyIn (d : ℤ) X).obj (.mk (y i), .mk ω) :=
    fun i => pullbackHomologyMap D a (d : ℤ) (y i)
  have hA : ∀ i, IsIso (A i).ring := fun i => isIso_ring_pullbackHomologyMap D a (d : ℤ) (y i)
  let L := fun i => @ProperPushforward.pointForms k _ (B i) (P i).ring _ (P i).module _ d (φ i)
    (A i) (hA i) _ (ν i) (κ i 1) (hκ i 1) (κ i (d : ℤ)) (hκ i (d : ℤ))
  refine ⟨fun i => (L i).toAddMonoidHom, fun i r w => (L i).map_smul r w, fun i j e w => ?_,
    fun i hφ ⟨b, t, ht⟩ ha => ?_⟩
  · obtain ⟨f, hf, hf₀⟩ := hκe i j e
    let u := (sheafHomologyIn (d : ℤ) T).map (pointClass (e.map (dgPointsMap D)) Q)
    let u₁ := (sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap D)) Q)
    exact @ProperPushforward.pointForms_natural k _ (B i) (B j) (P i).ring (P j).ring _
      (P i).module _
      (P j).module _ _ d (φ i) (φ j) (A i) (hA i) _ (ν i) (κ i 1) (hκ i 1) (κ i (d : ℤ))
      (hκ i (d : ℤ)) (A j) (hA j) (ν j) (κ j 1) (hκ j 1) (κ j (d : ℤ)) (hκ j (d : ℤ))
      ((sheafHomologyIn (d : ℤ) X).map (pointClass e ω))
      u (pullbackHomologyMap_natural D a (d : ℤ) e) u₁.map
      (fun s x => (u₁.map_smul s x).trans (congrArg (· • u₁.map x)
        (sheafHomologyIn_map_pointClass_ring_eq 1 (d : ℤ) (e.map (dgPointsMap D)) Q s)))
      (fun s => (hν i j e s).trans (congrArg (fun c => ν j (KaehlerDifferential.D k _ c))
        (sheafHomologyIn_map_pointClass_ring_eq 1 (d : ℤ) (e.map (dgPointsMap D)) Q s)))
      f (fun s => (congrArg (φ j)
        (sheafHomologyIn_map_pointClass_ring_eq (d : ℤ) 0 (e.map (dgPointsMap D)) Q s)).trans
          (hf₀ s))
      (hf 1) (hf (d : ℤ)) w
  · refine @ProperPushforward.bijective_pointForms k _ (B i) (P i).ring _ (P i).module _ d (φ i)
      (A i) (hA i) _ (ν i) (κ i 1) (hκ i 1) (κ i (d : ℤ)) (hκ i (d : ℤ)) hφ ?_ b t ht
    exact ha.comp (RingModule.bijective_eqToHom_map (sheafHomologyIn_pullback_obj D (d : ℤ) (y i)))


end Prestack

end DerivedGeometry

end
