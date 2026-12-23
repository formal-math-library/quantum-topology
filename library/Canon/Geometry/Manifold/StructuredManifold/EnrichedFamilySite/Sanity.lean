import Canon.Geometry.Manifold.StructuredManifold.EnrichedFamilySite
import Canon.Lemmas.Manifold.StructuredFamilyManifolds

/-!
# Tests for the enriched site of families of manifolds

The points over a one-point parameter space are the morphisms of families, compatibly with
composition and identities. The translations of the plane along a line of parameters are a point
which is not constant, while a morphism out of the product with the line whose map of bases moves
with the parameter is no element of the smooth set. The inclusion of cartesian spaces into manifolds is full and faithful
and does not depend on the chosen injections. Every cover generates a covering sieve, and the
topology is the least one with this property.
-/

namespace Manifold

namespace StructuredSite

namespace EnrichedFamilySiteTest

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {S : StructuredSite} {d : ℕ}

/-- The inclusion of cartesian spaces is the identity on maps, read in the coordinates of the
spaces, and every smooth map between two of them occurs exactly once. -/
theorem toManifolds_fullyFaithful {A B : CartesianSpace} :
    (∀ (f : A ⟶ B) (x : A.toManifold),
        B.toManifoldDiffeo (CartesianSpace.toManifolds.map f x) = f (A.toManifoldDiffeo x)) ∧
      Function.Bijective (CartesianSpace.toManifolds.map : (A ⟶ B) → _) := by
  refine ⟨fun f x => B.toManifoldDiffeo.apply_symm_apply _, fun f g h => ?_, fun k => ?_⟩
  · refine ContMDiffMap.ext fun a => ?_
    have hv : ∀ k : A ⟶ B, k a =
        B.toManifoldDiffeo (CartesianSpace.toManifolds.map k (A.toManifoldDiffeo.symm a)) :=
      fun k => ((B.toManifoldDiffeo.apply_symm_apply _).trans
        (congrArg k (A.toManifoldDiffeo.apply_symm_apply a))).symm
    exact (hv f).trans ((congrArg B.toManifoldDiffeo
      (DFunLike.congr_fun h (A.toManifoldDiffeo.symm a))).trans (hv g).symm)
  · refine ⟨(⟨fun a => B.toManifoldDiffeo (k (A.toManifoldDiffeo.symm a)),
      B.toManifoldDiffeo.contMDiff.comp (k.contMDiff.comp A.toManifoldDiffeo.symm.contMDiff)⟩ :
        C^∞⟮𝓡 A.dim, A.carrier; 𝓡 B.dim, B.carrier⟯), ContMDiffMap.ext fun x => ?_⟩
    exact (B.toManifoldDiffeo.symm_apply_apply _).trans
      (congrArg k (A.toManifoldDiffeo.symm_apply_apply x))

/-- Any functor to manifolds that is naturally diffeomorphic to the inclusion of cartesian spaces,
as one given by other injections is, is isomorphic to the chosen one. -/
theorem toManifolds_unique (J : CartesianSpace ⥤ SmallSmoothManifoldCat)
    (e : ∀ A, Diffeomorph (𝓡 (J.obj A).dim) (𝓡 A.dim) (J.obj A) A.carrier ∞)
    (he : ∀ {A B : CartesianSpace} (f : A ⟶ B) (x : J.obj A), e B (J.map f x) = f (e A x)) :
    Nonempty (J ≅ CartesianSpace.toManifolds) := by
  refine ⟨NatIso.ofComponents (fun A =>
    { hom := ⟨_, ((e A).trans A.toManifoldDiffeo.symm).contMDiff⟩
      inv := ⟨_, (A.toManifoldDiffeo.trans (e A).symm).contMDiff⟩
      hom_inv_id := ContMDiffMap.ext fun x =>
        (congrArg (e A).symm (A.toManifoldDiffeo.apply_symm_apply _)).trans
          ((e A).symm_apply_apply x)
      inv_hom_id := ContMDiffMap.ext fun x =>
        (congrArg A.toManifoldDiffeo.symm ((e A).apply_symm_apply _)).trans
          (A.toManifoldDiffeo.symm_apply_apply x) }) fun {A B} f => ContMDiffMap.ext fun x => ?_⟩
  exact congrArg B.toManifoldDiffeo.symm
    ((he f x).trans (congrArg f (A.toManifoldDiffeo.apply_symm_apply (e A x)).symm))

/-- A morphism of families, as a point that does not depend on the parameter. -/
def constPoint {X Y : S.FEmb d} (ψ : X ⟶ Y) (L : S.StCart) : FEmb.Point X Y L :=
  ⟨X.prodFamilyFst L ≫ ψ, ψ.base, rfl⟩

/-- Constant points compose as morphisms of families do, and identities are constant. -/
theorem constPoint_comp {X Y Z : S.FEmb d} (ψ : X ⟶ Y) (ψ' : Y ⟶ Z) (L : S.StCart) :
    (constPoint ψ L).comp (constPoint ψ' L) = constPoint (ψ ≫ ψ') L ∧
      FEmb.Point.id X L = constPoint (𝟙 X) L := by
  refine ⟨FEmb.Point.ext ?_ ?_, FEmb.Point.ext (Category.comp_id _).symm (Category.comp_id _).symm⟩
  · change prod.lift (prod.fst ≫ ψ.total) _ ≫ prod.fst ≫ ψ'.total = prod.fst ≫ ψ.total ≫ ψ'.total
    rw [prod.lift_fst_assoc, Category.assoc]
  · change prod.lift (prod.fst ≫ ψ.base) _ ≫ prod.fst ≫ ψ'.base = prod.fst ≫ ψ.base ≫ ψ'.base
    rw [prod.lift_fst_assoc, Category.assoc]

/-- Over a parameter space which is terminal the points are exactly the morphisms of families. -/
theorem constPoint_bijective {X Y : S.FEmb d} (L : S.StCart) (hL : IsTerminal L.obj) :
    Function.Bijective (fun ψ : X ⟶ Y => constPoint ψ L) := by
  let s (A : S.Obj) : A ⟶ A ⨯ L.obj := prod.lift (𝟙 A) (hL.from A)
  have hs (A : S.Obj) : prod.fst ≫ s A = 𝟙 (A ⨯ L.obj) :=
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (hL.hom_ext _ _)
  constructor
  · intro ψ ψ' h
    ext
    · have h' := congrArg (fun φ : FEmb.Point X Y L => s X.total ≫ φ.1.total) h
      change s _ ≫ prod.fst ≫ ψ.total = s _ ≫ prod.fst ≫ ψ'.total at h'
      rwa [prod.lift_fst_assoc, prod.lift_fst_assoc, Category.id_comp, Category.id_comp] at h'
    · have h' := congrArg (fun φ : FEmb.Point X Y L => s X.base ≫ φ.1.base) h
      change s _ ≫ prod.fst ≫ ψ.base = s _ ≫ prod.fst ≫ ψ'.base at h'
      rwa [prod.lift_fst_assoc, prod.lift_fst_assoc, Category.id_comp, Category.id_comp] at h'
  · intro φ
    let σ : X ⟶ X.prodFamily L :=
      { total := prod.lift (𝟙 X.total) (hL.from _)
        base := prod.lift (𝟙 X.base) (hL.from _)
        isFiberwiseOpenEmbedding :=
          (isFiberwiseOpenEmbedding_id X.proj).lift (hL.hom_ext _ _) }
    exact ⟨σ ≫ φ.1, FEmb.Point.ext
      ((Category.assoc _ _ _).symm.trans (by erw [hs]; exact Category.id_comp _))
      ((Category.assoc _ _ _).symm.trans (by erw [hs]; exact Category.id_comp _))⟩

/-- The hom objects of the enriched site are presheaves of points, restricted along the maps of
parameters. -/
theorem hom_fembBar (X Y : S.FEmb d) {A B : CartesianSpace} (f : A ⟶ B) :
    ∃ (_ : ((S.fembBar d).1.Hom X Y).obj (op B) = FEmb.Point X Y (S.cartesianSpaces.obj B)),
      ∀ φ : FEmb.Point X Y (S.cartesianSpaces.obj B),
        (show FEmb.Point X Y (S.cartesianSpaces.obj A) from
          ((S.fembBar d).1.Hom X Y).map f.op φ) = φ.restrict (S.cartesianSpaces.map f) :=
  ⟨rfl, fun _ => rfl⟩

/-- Composition in the enriched site takes constant points to constant points of the composite,
and its identities are the constant points of identities. -/
theorem comp_fembBar {X Y Z : S.FEmb d} (ψ : X ⟶ Y) (ψ' : Y ⟶ Z) (A : CartesianSpace) :
    ((S.fembBar d).1.comp X Y Z).app (op A)
        (constPoint ψ (S.cartesianSpaces.obj A), constPoint ψ' (S.cartesianSpaces.obj A)) =
      constPoint (ψ ≫ ψ') (S.cartesianSpaces.obj A) ∧
      ((S.fembBar d).1.id X).app (op A) PUnit.unit = constPoint (𝟙 X) (S.cartesianSpaces.obj A) :=
  ⟨(constPoint_comp ψ ψ' _).1, (constPoint_comp ψ ψ' _).2⟩

/-- The translation of the plane along a line of parameters, on total spaces. -/
def planeShift : (planeMan ⨯ line : SmallSmoothManifoldCat) ⟶ planeMan :=
  ⟨fun z => planePoint (planeCoord 0 ((prod.fst : planeMan ⨯ line ⟶ planeMan) z) +
      lineCoord ((prod.snd : planeMan ⨯ line ⟶ line) z))
      (planeCoord 1 ((prod.fst : planeMan ⨯ line ⟶ planeMan) z)),
    contMDiff_planePoint_comp
      (((contMDiff_planeCoord 0).comp (prod.fst : planeMan ⨯ line ⟶ planeMan).contMDiff).add
        (contMDiff_lineCoord.comp (prod.snd : planeMan ⨯ line ⟶ line).contMDiff))
      ((contMDiff_planeCoord 1).comp (prod.fst : planeMan ⨯ line ⟶ planeMan).contMDiff)⟩

/-- The translation back. -/
def planeShiftBack : (planeMan ⨯ line : SmallSmoothManifoldCat) ⟶ planeMan :=
  ⟨fun z => planePoint (planeCoord 0 ((prod.fst : planeMan ⨯ line ⟶ planeMan) z) -
      lineCoord ((prod.snd : planeMan ⨯ line ⟶ line) z))
      (planeCoord 1 ((prod.fst : planeMan ⨯ line ⟶ planeMan) z)),
    contMDiff_planePoint_comp
      (((contMDiff_planeCoord 0).comp (prod.fst : planeMan ⨯ line ⟶ planeMan).contMDiff).sub
        (contMDiff_lineCoord.comp (prod.snd : planeMan ⨯ line ⟶ line).contMDiff))
      ((contMDiff_planeCoord 1).comp (prod.fst : planeMan ⨯ line ⟶ planeMan).contMDiff)⟩

/-- A map out of the point has the value of its point. -/
theorem pt_lift_apply {M N : SmallSmoothManifoldCat} (x : M) (y : N) :
    (prod.fst : M ⨯ N ⟶ M) ((prod.lift (pt x) (pt y) : point ⟶ M ⨯ N) default) = x ∧
      (prod.snd : M ⨯ N ⟶ N) ((prod.lift (pt x) (pt y) : point ⟶ M ⨯ N) default) = y :=
  ⟨DFunLike.congr_fun (prod.lift_fst (pt x) (pt y)) default,
    DFunLike.congr_fun (prod.lift_snd (pt x) (pt y)) default⟩

/-- The translations are an automorphism of the plane times the line, over the line. -/
def planeShiftIso : (planeMan ⨯ line : SmallSmoothManifoldCat) ≅ planeMan ⨯ line where
  hom := prod.lift planeShift prod.snd
  inv := prod.lift planeShiftBack prod.snd
  hom_inv_id := by
    refine prod.hom_ext (ContMDiffMap.ext fun z => ?_)
      (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.id_comp])
    have h₁ := DFunLike.congr_fun (prod.lift_fst planeShift prod.snd) z
    have h₂ := DFunLike.congr_fun (prod.lift_snd planeShift
      (prod.snd : planeMan ⨯ line ⟶ line)) z
    rw [Category.assoc, prod.lift_fst, Category.id_comp]
    change planePoint (planeCoord 0 _ - lineCoord _) (planeCoord 1 _) = _
    erw [h₁, h₂]
    change planePoint (planeCoord 0 (planePoint _ _) - _) (planeCoord 1 (planePoint _ _)) = _
    rw [planeCoord_planePoint_zero, planeCoord_planePoint_one, add_sub_cancel_right,
      planePoint_planeCoord]
  inv_hom_id := by
    refine prod.hom_ext (ContMDiffMap.ext fun z => ?_)
      (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.id_comp])
    have h₁ := DFunLike.congr_fun (prod.lift_fst planeShiftBack prod.snd) z
    have h₂ := DFunLike.congr_fun (prod.lift_snd planeShiftBack
      (prod.snd : planeMan ⨯ line ⟶ line)) z
    rw [Category.assoc, prod.lift_fst, Category.id_comp]
    change planePoint (planeCoord 0 _ + lineCoord _) (planeCoord 1 _) = _
    erw [h₁, h₂]
    change planePoint (planeCoord 0 (planePoint _ _) + _) (planeCoord 1 (planePoint _ _)) = _
    rw [planeCoord_planePoint_zero, planeCoord_planePoint_one, sub_add_cancel,
      planePoint_planeCoord]

/-- Example: the translations of the plane, parametrised by the line, are a point, and it is not
constant. -/
theorem exists_point_not_constant :
    ∃ φ : FEmb.Point planePointFamily planePointFamily lineCart,
      φ.1.total = planeShift ∧ ∀ ψ : planePointFamily ⟶ planePointFamily,
        φ ≠ constPoint ψ lineCart := by
  let q : (planeMan ⨯ line : SmallSmoothManifoldCat) ⟶ point ⨯ line :=
    prod.map planeToPoint (𝟙 line)
  have hq : planeShiftIso.hom ≫ q = q :=
    prod.hom_ext (isTerminalPoint.hom_ext _ _)
      (by rw [Category.assoc, prod.map_snd, Category.comp_id]; exact prod.lift_snd _ _)
  let e : planePointFamily.prodFamily lineCart ⟶ planePointFamily.prodFamily lineCart :=
    { total := planeShiftIso.hom
      base := 𝟙 _
      isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding (S := manifolds)
        hq (@isStructuredOpenEmbedding_of_iso manifolds.Obj _ _ (planeMan ⨯ line) (planeMan ⨯ line) _
          (Iso.isIso_hom (C := manifolds.Obj) planeShiftIso)) }
  let φ : FEmb.Point planePointFamily planePointFamily lineCart :=
    ⟨e ≫ planePointFamily.prodFamilyFst lineCart, 𝟙 _,
      (Category.id_comp _).trans (Category.comp_id _).symm⟩
  refine ⟨φ, prod.lift_fst planeShift (prod.snd : planeMan ⨯ line ⟶ line), fun ψ hψ => ?_⟩
  let ψ₀ : (planeMan : SmallSmoothManifoldCat) ⟶ planeMan := ψ.total
  have hψ₀ : planeShift = prod.fst ≫ ψ₀ :=
    (prod.lift_fst planeShift (prod.snd : planeMan ⨯ line ⟶ line)).symm.trans
      (congrArg (fun χ : FEmb.Point planePointFamily planePointFamily lineCart => χ.1.total) hψ)
  have hval : ∀ (t : ℝ), ψ₀ (planePoint 0 0) = planePoint t 0 := fun t => by
    have h := DFunLike.congr_fun hψ₀
      ((prod.lift (pt (planePoint 0 0)) (pt (linePoint t)) : point ⟶ planeMan ⨯ line) default)
    have h' : (planeShift ((prod.lift (pt (planePoint 0 0)) (pt (linePoint t)) :
        point ⟶ planeMan ⨯ line) default)) =
      ψ₀ ((prod.fst : planeMan ⨯ line ⟶ planeMan)
        ((prod.lift (pt (planePoint 0 0)) (pt (linePoint t)) : point ⟶ planeMan ⨯ line)
          default)) := h
    obtain ⟨e₁, e₂⟩ := pt_lift_apply (planePoint 0 0) (linePoint t)
    rw [e₁] at h'
    rw [← h']
    change planePoint _ _ = _
    rw [e₁, e₂, planeCoord_planePoint_zero, planeCoord_planePoint_one, lineCoord_linePoint,
      zero_add]
  have h01 := congrArg (planeCoord 0) ((hval 0).symm.trans (hval 1))
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_zero] at h01
  exact zero_ne_one h01

/-- Euclidean `n`-space as a cartesian space. -/
abbrev euclidean (n : ℕ) : CartesianSpace where
  dim := n
  carrier := ⊤
  diffeomorphic := ⟨
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))) _).1 contMDiff_id }⟩

/-- The smooth set of morphisms is not constant: not every point over the line is the restriction
of a point over the one-point space. -/
theorem hom_map_not_surjective :
    ∃ (A B : CartesianSpace) (f : A ⟶ B), ¬ Function.Surjective
      (((manifolds.fembBar 2).1.Hom planePointFamily planePointFamily).map f.op) := by
  obtain ⟨φ, hφ, -⟩ := exists_point_not_constant
  let c : euclidean 1 ⟶ euclidean 0 := ContMDiffMap.const ⟨0, trivial⟩
  refine ⟨euclidean 1, euclidean 0, c, fun hsurj => ?_⟩
  let M : SmallSmoothManifoldCat := (euclidean 1).toManifold
  let a₀ : M ⟶ line := ⟨fun x => lineDiffeo.symm ((euclidean 1).toManifoldDiffeo x).1,
    lineDiffeo.symm.contMDiff.comp
      (contMDiff_subtype_val.comp (euclidean 1).toManifoldDiffeo.contMDiff)⟩
  let a : manifolds.cartesianSpaces.obj (euclidean 1) ⟶ lineCart := ObjectProperty.homMk a₀
  obtain ⟨χ, hχ⟩ := hsurj (φ.restrict a)
  let χ' : FEmb.Point planePointFamily planePointFamily
      (manifolds.cartesianSpaces.obj (euclidean 0)) := χ
  let χ₀ : (planeMan ⨯ (euclidean 0).toManifold : SmallSmoothManifoldCat) ⟶ planeMan :=
    χ'.1.total
  let c₀ : M ⟶ (euclidean 0).toManifold := CartesianSpace.toManifolds.map c
  have h₀ : (prod.lift prod.fst (prod.snd ≫ c₀) :
      planeMan ⨯ M ⟶ planeMan ⨯ (euclidean 0).toManifold) ≫ χ₀ =
      prod.lift prod.fst (prod.snd ≫ a₀) ≫ planeShift :=
    (congrArg (fun φ' : FEmb.Point planePointFamily planePointFamily
      (manifolds.cartesianSpaces.obj (euclidean 1)) => φ'.1.total) hχ).trans
      (congrArg (fun k : (planeMan ⨯ line : SmallSmoothManifoldCat) ⟶ planeMan =>
        (prod.lift prod.fst (prod.snd ≫ a₀) : planeMan ⨯ M ⟶ planeMan ⨯ line) ≫ k) hφ)
  have h₁ : ∀ x : M, χ₀ ((prod.lift (pt (planePoint 0 0)) (pt (c₀ x)) :
      point ⟶ planeMan ⨯ (euclidean 0).toManifold) default) =
      planeShift ((prod.lift (pt (planePoint 0 0)) (pt (a₀ x)) :
        point ⟶ planeMan ⨯ line) default) := fun x => by
    have h := congrArg (fun k : (planeMan ⨯ M : SmallSmoothManifoldCat) ⟶ planeMan =>
      (prod.lift (pt (planePoint 0 0)) (pt x) : point ⟶ planeMan ⨯ M) ≫ k) h₀
    simp only [prod.comp_lift_assoc, prod.lift_fst, prod.lift_snd_assoc, pt_comp] at h
    exact DFunLike.congr_fun h default
  let x (t : ℝ) : M :=
    (euclidean 1).toManifoldDiffeo.symm ⟨EuclideanSpace.single (0 : Fin 1) t, trivial⟩
  have hx : ∀ t, lineCoord (a₀ (x t)) = t := fun t => by
    change lineCoord (lineDiffeo.symm ((euclidean 1).toManifoldDiffeo
      ((euclidean 1).toManifoldDiffeo.symm _)).1) = t
    rw [Diffeomorph.apply_symm_apply]
    exact lineCoord_linePoint t
  have hc : c₀ (x 0) = c₀ (x 1) := rfl
  have h := congrArg (planeCoord 0) ((h₁ (x 0)).symm.trans ((congrArg (fun y => χ₀
    ((prod.lift (pt (planePoint 0 0)) (pt y) :
      point ⟶ planeMan ⨯ (euclidean 0).toManifold) default)) hc).trans (h₁ (x 1))))
  change planeCoord 0 (planePoint _ _) = planeCoord 0 (planePoint _ _) at h
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_zero,
    (pt_lift_apply _ (a₀ (x 0))).1, (pt_lift_apply _ (a₀ (x 0))).2, (pt_lift_apply _ (a₀ (x 1))).1,
    (pt_lift_apply _ (a₀ (x 1))).2, hx, hx, planeCoord_planePoint_zero, zero_add, zero_add] at h
  exact zero_ne_one h

/-- In the enriched site a moving map of bases gives no element: over some parameter space a
morphism of families out of the product is not among the elements of the smooth set. -/
theorem hom_moving_base_not_mem :
    ∃ (A : CartesianSpace) (ψ : planePointFamily.prodFamily (manifolds.cartesianSpaces.obj A) ⟶
        planePointFamily.prodFamily lineCart),
      ∀ χ : ((manifolds.fembBar 2).1.Hom planePointFamily
        (planePointFamily.prodFamily lineCart)).obj (op A),
        (show FEmb.Point planePointFamily (planePointFamily.prodFamily lineCart)
          (manifolds.cartesianSpaces.obj A) from χ).1 ≠ ψ := by
  let M : SmallSmoothManifoldCat := (euclidean 1).toManifold
  let a₀ : M ⟶ line := ⟨fun x => lineDiffeo.symm ((euclidean 1).toManifoldDiffeo x).1,
    lineDiffeo.symm.contMDiff.comp
      (contMDiff_subtype_val.comp (euclidean 1).toManifoldDiffeo.contMDiff)⟩
  let a : manifolds.cartesianSpaces.obj (euclidean 1) ⟶ lineCart := ObjectProperty.homMk a₀
  refine ⟨euclidean 1, FEmb.pairing (planePointFamily.prodFamilyFst _) a, fun χ' hχ => ?_⟩
  let χ : FEmb.Point planePointFamily (planePointFamily.prodFamily lineCart)
    (manifolds.cartesianSpaces.obj (euclidean 1)) := χ'
  obtain ⟨u', hu'⟩ := χ.2
  let u : (point : SmallSmoothManifoldCat) ⟶ point ⨯ line := u'
  have hu : (prod.lift prod.fst (prod.snd ≫ a₀) : point ⨯ M ⟶ point ⨯ line) = prod.fst ≫ u :=
    (congrArg (fun ψ : planePointFamily.prodFamily
      (manifolds.cartesianSpaces.obj (euclidean 1)) ⟶ planePointFamily.prodFamily lineCart =>
        ψ.base) hχ).symm.trans hu'
  have h : ∀ x : M, a₀ x = (prod.snd : point ⨯ line ⟶ line) (u default) := fun x => by
    have h' := congrArg (fun k : (point ⨯ M : SmallSmoothManifoldCat) ⟶ point ⨯ line =>
      (prod.lift (𝟙 point) (pt x) : point ⟶ point ⨯ M) ≫ k ≫ prod.snd) hu
    simp only [Category.assoc, prod.lift_snd, prod.lift_snd_assoc, prod.lift_fst_assoc,
      Category.id_comp, pt_comp] at h'
    exact DFunLike.congr_fun h' default
  let x (t : ℝ) : M :=
    (euclidean 1).toManifoldDiffeo.symm ⟨EuclideanSpace.single (0 : Fin 1) t, trivial⟩
  have hx : ∀ t, lineCoord (a₀ (x t)) = t := fun t => by
    change lineCoord (lineDiffeo.symm ((euclidean 1).toManifoldDiffeo
      ((euclidean 1).toManifoldDiffeo.symm _)).1) = t
    rw [Diffeomorph.apply_symm_apply]
    exact lineCoord_linePoint t
  have h01 := congrArg lineCoord ((h (x 0)).trans (h (x 1)).symm)
  rw [hx, hx] at h01
  exact zero_ne_one h01

/-- In the enriched site every morphism of families gives an element over every parameter space,
whether its map of bases is invertible or not. -/
theorem hom_mem_of_hom (X Y : manifolds.FEmb 1) (ψ : X ⟶ Y) (A : CartesianSpace) :
    ∃ χ : ((manifolds.fembBar 1).1.Hom X Y).obj (op A),
      (show FEmb.Point X Y (manifolds.cartesianSpaces.obj A) from χ).1.base =
        prod.fst ≫ ψ.base :=
  ⟨constPoint ψ (manifolds.cartesianSpaces.obj A), rfl⟩

/-- Every cover generates a covering sieve. -/
theorem generate_mem_topology (X : S.FEmb d) (R : Presieve X)
    (hR : R ∈ (FEmb.precoverage S d).coverings X) :
    Sieve.generate R ∈ (S.fembBar d).2 X :=
  Precoverage.generate_mem_toGrothendieck hR

/-- The topology is below every topology in which the covers generate covering sieves. -/
theorem topology_le (K : GrothendieckTopology (S.FEmb d))
    (hK : ∀ (X : S.FEmb d) (R : Presieve X),
      R ∈ (FEmb.precoverage S d).coverings X → Sieve.generate R ∈ K X) :
    (S.fembBar d).2 ≤ K := by
  intro X T hT
  induction hT with
  | of X R hR => exact hK X R hR
  | top X => exact K.top_mem X
  | pullback X T _ Y f ih => exact K.pullback_stable f ih
  | transitive X T R _ _ ih ih' => exact K.transitive ih R ih'

/-- A family with empty total space over the line is covered by the empty sieve, so the topology
is not the trivial one. -/
theorem bot_mem_topology :
    ∃ X : manifolds.FEmb 1, X.base = line ∧ (⊥ : Sieve X) ∈ (manifolds.fembBar 1).2 X := by
  have : IsEmpty (subObj line ⊥) := ⟨fun x => (subDiffeo line ⊥ x).2.elim⟩
  let X : manifolds.FEmb 1 :=
    ⟨subObj line ⊥, line, subIncl line ⊥, fun x => isEmptyElim (α := subObj line ⊥) x,
      lineCart.property⟩
  refine ⟨X, rfl, ?_⟩
  rw [← Sieve.generate_bot]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨fun _ _ hR => hR.elim, fun x => isEmptyElim (α := subObj line ⊥) x⟩

end

end EnrichedFamilySiteTest

end StructuredSite

end Manifold
