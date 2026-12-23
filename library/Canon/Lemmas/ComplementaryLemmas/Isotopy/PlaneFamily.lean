import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Canon.Lemmas.Manifold.StructuredPlane
import Canon.Lemmas.Manifold.StructuredTangentLift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Families of self-embeddings of the plane

The points `M → FEmb(ℝ², ℝ²)` of the site of ordinary smooth manifolds are smooth families of
injective maps of the plane with the parameter space `M`. This file provides

* the shears `(x, y) ↦ (x, y + g(m, x))` for a smooth function `g` on `M × ℝ` (`shear`);
* the image of a point of the plane as a function of the parameter (`track`) and the map of the
  plane for a fixed parameter (`slice`), with their rules for composites and restrictions;
* for an injective smooth map of the plane, a point of every vertical line at which the derivative
  along the line does not vanish (`exists_deriv_ne_zero`).
-/

open CategoryTheory Limits StructuredManifoldSite
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PlaneFamily

variable {M M' : SmallSmoothManifoldCat}

variable (M) in
/-- The families of self-embeddings of the plane with the parameter space `M`. -/
abbrev Family : Type :=
  FEmb.BarPoint planeOverPoint planeOverPoint (show manSite.C from M)

/-- The map of a family. -/
def Family.map (φ : Family M) : (planeMan ⨯ M : SmallSmoothManifoldCat) ⟶ planeMan :=
  φ.total

/-- Restriction of a family to another parameter space. -/
def Family.pullback (φ : Family M) (a : M' ⟶ M) : Family M' :=
  FEmb.BarPoint.restrict (show (show manSite.C from M') ⟶ (show manSite.C from M) from a) φ

/-! ### Points of the product of the plane with the parameter space -/

/-- The point of the plane of a point of its product with `M`. -/
def proj₁ (z : (planeMan ⨯ M : SmallSmoothManifoldCat)) : planeMan :=
  (prod.fst : planeMan ⨯ M ⟶ planeMan) z

/-- The point of `M` of a point of the product of the plane with `M`. -/
def proj₂ (z : (planeMan ⨯ M : SmallSmoothManifoldCat)) : M :=
  (prod.snd : planeMan ⨯ M ⟶ M) z

/-- The point of the product of the plane with `M` that belongs to two points. -/
def pair (w : planeMan) (m : M) : (planeMan ⨯ M : SmallSmoothManifoldCat) :=
  (prod.lift (pt w) (pt m) : point ⟶ planeMan ⨯ M) default

theorem proj₁_pair (w : planeMan) (m : M) : proj₁ (pair w m) = w :=
  DFunLike.congr_fun (prod.lift_fst (pt w) (pt m)) default

theorem proj₂_pair (w : planeMan) (m : M) : proj₂ (pair w m) = m :=
  DFunLike.congr_fun (prod.lift_snd (pt w) (pt m)) default

theorem eq_pair (z : (planeMan ⨯ M : SmallSmoothManifoldCat)) : z = pair (proj₁ z) (proj₂ z) := by
  have h : pt z = prod.lift (pt (proj₁ z)) (pt (proj₂ z)) := by
    apply prod.hom_ext
    · rw [prod.lift_fst, pt_comp]; rfl
    · rw [prod.lift_snd, pt_comp]; rfl
  exact DFunLike.congr_fun h default

/-! ### Shears -/

/-- The map `(x, y), m ↦ (x, y + g(m, x))`. -/
def shearMap (g : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    (planeMan ⨯ M : SmallSmoothManifoldCat) ⟶ planeMan :=
  ⟨fun z => planePoint (planeCoord 0 (proj₁ z))
      (planeCoord 1 (proj₁ z) + g (proj₂ z, planeCoord 0 (proj₁ z))), by
    have h₁ : ContMDiff (𝓡 (planeMan ⨯ M : SmallSmoothManifoldCat).dim) (𝓡 2) ∞ (proj₁ (M := M)) :=
      (prod.fst : planeMan ⨯ M ⟶ planeMan).contMDiff
    have h₂ : ContMDiff (𝓡 (planeMan ⨯ M : SmallSmoothManifoldCat).dim) (𝓡 M.dim) ∞
        (proj₂ (M := M)) := (prod.snd : planeMan ⨯ M ⟶ M).contMDiff
    exact contMDiff_planePoint_comp ((contMDiff_planeCoord 0).comp h₁)
      (((contMDiff_planeCoord 1).comp h₁).add
        (g.contMDiff.comp (h₂.prodMk ((contMDiff_planeCoord 0).comp h₁))))⟩

theorem shearMap_apply (g : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (z : (planeMan ⨯ M : SmallSmoothManifoldCat)) :
    shearMap g z = planePoint (planeCoord 0 (proj₁ z))
      (planeCoord 1 (proj₁ z) + g (proj₂ z, planeCoord 0 (proj₁ z))) :=
  rfl

theorem shearMap_zero :
    shearMap (0 : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) = prod.fst :=
  ContMDiffMap.ext fun z => by
    refine (shearMap_apply 0 z).trans ?_
    rw [ContMDiffMap.coe_zero, Pi.zero_apply, add_zero, planePoint_planeCoord]
    rfl

theorem lift_shearMap_comp (g g' : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    prod.lift (shearMap g) prod.snd ≫ shearMap g' = shearMap (g + g') :=
  ContMDiffMap.ext fun z => by
    have h₁ : proj₁ ((prod.lift (shearMap g) prod.snd : planeMan ⨯ M ⟶ planeMan ⨯ M) z) =
        shearMap g z := DFunLike.congr_fun (prod.lift_fst (shearMap g) prod.snd) z
    have h₂ : proj₂ ((prod.lift (shearMap g) prod.snd : planeMan ⨯ M ⟶ planeMan ⨯ M) z) = proj₂ z :=
      DFunLike.congr_fun (prod.lift_snd (shearMap g) prod.snd) z
    refine (shearMap_apply g' _).trans ?_
    rw [h₁, h₂, shearMap_apply, shearMap_apply, planeCoord_planePoint_zero,
      planeCoord_planePoint_one, add_assoc]
    rfl

/-- The shears are automorphisms of the product of the plane with `M`. -/
def shearIso (g : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    (planeMan ⨯ M : SmallSmoothManifoldCat) ≅ planeMan ⨯ M where
  hom := prod.lift (shearMap g) prod.snd
  inv := prod.lift (shearMap (-g)) prod.snd
  hom_inv_id := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, lift_shearMap_comp, add_neg_cancel, shearMap_zero,
      Category.id_comp])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.id_comp])
  inv_hom_id := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, lift_shearMap_comp, neg_add_cancel, shearMap_zero,
      Category.id_comp])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.id_comp])

/-- The family of the shears `(x, y) ↦ (x, y + g(m, x))`. -/
def shear (g : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) : Family M where
  base := 𝟙 _
  total := shearMap g
  isPoint := by
    let q : (planeMan ⨯ M : SmallSmoothManifoldCat) ⟶ point ⨯ M := prod.map planeToPoint (𝟙 M)
    have hq : (shearIso g).hom ≫ q = q ≫ 𝟙 _ := prod.hom_ext (isTerminalPoint.hom_ext _ _)
      (by rw [Category.assoc, prod.map_snd, Category.comp_id, Category.comp_id, prod.map_snd,
        Category.comp_id]; exact prod.lift_snd _ _)
    have hp : IsPullback ((shearIso g).hom ≫ prod.fst) q planeToPoint (𝟙 _ ≫ prod.fst) :=
      (IsPullback.of_horiz_isIso ⟨hq⟩).paste_horiz
        (isPullback_prodFst (S := manSite) planeToPoint M)
    have hs : (shearIso g).hom ≫ prod.fst = shearMap g := prod.lift_fst _ _
    rw [hs, Category.id_comp, ← Category.comp_id prod.fst] at hp
    exact ⟨hp.w, openEmbeddingSquare_of_isPullback (S := manSite) _ hp⟩

/-- A family of shears restricts to the family of shears of the restricted function. -/
theorem shear_pullback {g : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯}
    {g' : C^∞⟮(𝓡 M'.dim).prod 𝓘(ℝ, ℝ), M' × ℝ; 𝓘(ℝ, ℝ), ℝ⟯} {a : M' ⟶ M}
    (h : ∀ m t, g (a m, t) = g' (m, t)) : (shear g).pullback a = shear g' := by
  have key : prod.map (𝟙 planeMan) a ≫ shearMap g = shearMap g' := ContMDiffMap.ext fun z => by
    have h₁ : proj₁ ((prod.map (𝟙 planeMan) a : planeMan ⨯ M' ⟶ planeMan ⨯ M) z) = proj₁ z :=
      DFunLike.congr_fun ((prod.map_fst (𝟙 planeMan) a).trans (Category.comp_id _)) z
    have h₂ : proj₂ ((prod.map (𝟙 planeMan) a : planeMan ⨯ M' ⟶ planeMan ⨯ M) z) = a (proj₂ z) :=
      DFunLike.congr_fun (prod.map_snd (𝟙 planeMan) a) z
    refine (shearMap_apply g _).trans ?_
    rw [h₁, h₂, h]
    rfl
  exact FEmb.BarPoint.ext rfl key

/-! ### The image of a point and the map for a fixed parameter -/

/-- The image of a point of the plane under a family of maps, as a function of the parameter. -/
def track (φ : Family M) (p : planeMan) : M ⟶ planeMan :=
  (prod.lift (ContMDiffMap.const p : M ⟶ planeMan) (𝟙 M) : M ⟶ planeMan ⨯ M) ≫ φ.map

/-- The map of the plane that a family of maps gives for a fixed parameter. -/
def slice (φ : Family M) (m : M) : planeMan ⟶ planeMan :=
  (prod.lift (𝟙 planeMan) (ContMDiffMap.const m : planeMan ⟶ M) : planeMan ⟶ planeMan ⨯ M) ≫ φ.map

theorem track_apply (φ : Family M) (w : planeMan) (m : M) : track φ w m = φ.map (pair w m) := by
  refine congrArg φ.map ((eq_pair _).trans (congrArg₂ pair ?_ ?_))
  · exact DFunLike.congr_fun (prod.lift_fst (ContMDiffMap.const w : M ⟶ planeMan) (𝟙 M)) m
  · exact DFunLike.congr_fun (prod.lift_snd (ContMDiffMap.const w : M ⟶ planeMan) (𝟙 M)) m

theorem slice_apply (φ : Family M) (w : planeMan) (m : M) : slice φ m w = φ.map (pair w m) := by
  refine congrArg φ.map ((eq_pair _).trans (congrArg₂ pair ?_ ?_))
  · exact DFunLike.congr_fun (prod.lift_fst (𝟙 planeMan) (ContMDiffMap.const m : planeMan ⟶ M)) w
  · exact DFunLike.congr_fun (prod.lift_snd (𝟙 planeMan) (ContMDiffMap.const m : planeMan ⟶ M)) w

theorem track_pullback (φ : Family M) (a : M' ⟶ M) (p : planeMan) :
    track (φ.pullback a) p = a ≫ track φ p := by
  have h : (prod.lift (ContMDiffMap.const p : M' ⟶ planeMan) (𝟙 M') : M' ⟶ planeMan ⨯ M') ≫
      prod.map (𝟙 planeMan) a =
      a ≫ (prod.lift (ContMDiffMap.const p : M ⟶ planeMan) (𝟙 M) : M ⟶ planeMan ⨯ M) := by
    rw [prod.lift_map, prod.comp_lift, Category.comp_id, Category.id_comp, Category.comp_id]
    rfl
  exact ((Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ φ.map) h)).trans
    (Category.assoc _ _ _)

theorem slice_pullback (φ : Family M) (a : M' ⟶ M) (m : M') :
    slice (φ.pullback a) m = slice φ (a m) :=
  ContMDiffMap.ext fun w => by
    rw [slice_apply, ← track_apply, track_pullback, slice_apply, ← track_apply]
    rfl

theorem track_comp (φ ψ : Family M) (w : planeMan) (m : M) :
    track (M := M) (φ.comp ψ) w m = slice ψ m (track φ w m) := by
  rw [track_apply, slice_apply, track_apply]
  refine congrArg ψ.map ((eq_pair _).trans (congrArg₂ pair ?_ ?_))
  · exact DFunLike.congr_fun (prod.lift_fst φ.map prod.snd) (pair w m)
  · exact (DFunLike.congr_fun (prod.lift_snd φ.map prod.snd) (pair w m)).trans (proj₂_pair w m)

theorem track_shear (g : C^∞⟮(𝓡 M.dim).prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a b : ℝ) (m : M) :
    track (shear g) (planePoint a b) m = planePoint a (b + g (m, a)) := by
  rw [track_apply]
  refine (shearMap_apply g _).trans ?_
  rw [proj₁_pair, proj₂_pair, planeCoord_planePoint_zero, planeCoord_planePoint_one]

/-- The maps of a family of self-embeddings of the plane are injective. -/
theorem slice_injective (φ : Family M) (m : M) : Function.Injective (slice φ m) := by
  intro w w' h
  rw [slice_apply, slice_apply] at h
  let q : (planeMan ⨯ M : SmallSmoothManifoldCat) ⟶ point ⨯ M := prod.map planeToPoint (𝟙 M)
  have h₁ : pt (pair w m) ≫ φ.map = pt (pair w' m) ≫ φ.map := by
    rw [pt_comp, pt_comp, h]
  have h₂ : pt (pair w m) ≫ q = pt (pair w' m) ≫ q := by
    refine prod.hom_ext (isTerminalPoint.hom_ext _ _) ?_
    rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, pt_comp, pt_comp]
    exact congrArg pt ((proj₂_pair w m).trans (proj₂_pair w' m).symm)
  obtain ⟨e, hφ⟩ := φ.isPoint
  obtain ⟨P, a, b, ha, -, -, huniv⟩ := hφ (pt (pair w m) ≫ q) (pt (pair w m) ≫ φ.map)
    (isTerminalPoint.hom_ext _ _)
  obtain ⟨u, hu, hu'⟩ := huniv (𝟙 point) (pt (pair w m)) (Category.id_comp _) (Category.id_comp _)
  obtain ⟨v, hv, hv'⟩ := huniv (𝟙 point) (pt (pair w' m)) ((Category.id_comp _).trans h₂)
    ((Category.id_comp _).trans h₁)
  have := ha.mono
  have h₃ : pt (pair w m) = pt (pair w' m) :=
    hu'.symm.trans ((congrArg (fun k => k ≫ b) ((cancel_mono a).1 (hu.trans hv.symm))).trans hv')
  rw [← proj₁_pair w m, ← proj₁_pair w' m]
  exact congrArg proj₁ (DFunLike.congr_fun h₃ default)

/-! ### Vertical lines -/

/-- The coordinates of the image of a vertical line are smooth. -/
theorem contDiff_planeCoord_comp (u : planeMan ⟶ planeMan) (d : Fin 2) (a : ℝ) :
    ContDiff ℝ ∞ fun y => planeCoord d (u (planePoint a y)) := by
  have h : ContDiff ℝ ∞ fun y : ℝ => (WithLp.toLp 2 ![a, y] : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
  exact ((contMDiff_planeCoord d).comp (u.contMDiff.comp
    (planeDiffeo.symm.contMDiff.comp h.contMDiff))).contDiff

/-- An injective smooth map of the plane does not contract a vertical line: the derivative of one of
its coordinates along the line is not zero somewhere. -/
theorem exists_deriv_ne_zero {u : planeMan ⟶ planeMan} (hu : Function.Injective u) (a : ℝ) :
    ∃ (d : Fin 2) (y : ℝ), deriv (fun y => planeCoord d (u (planePoint a y))) y ≠ 0 := by
  by_contra! h
  have hconst (d : Fin 2) := is_const_of_deriv_eq_zero
    ((contDiff_planeCoord_comp u d a).differentiable (by simp)) (h d) 0 1
  have := hu ((planePoint_planeCoord _).symm.trans ((congrArg₂ planePoint (hconst 0)
    (hconst 1)).trans (planePoint_planeCoord _)))
  have h01 := congrArg (planeCoord 1) this
  rw [planeCoord_planePoint_one, planeCoord_planePoint_one] at h01
  exact zero_ne_one h01

end ComplementaryLemmas.PlaneFamily
