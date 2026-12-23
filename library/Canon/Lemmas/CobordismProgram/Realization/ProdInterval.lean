import Canon.Lemmas.CobordismProgram.Realization.ChainWeights
import Canon.Lemmas.SSet.RealizationComponents
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Realization of the product with an interval

The realizations of the two projections give a homeomorphism `|Y ⊗ Δ[1]| ≅ |Y| × I`, natural in
the simplicial set `Y`. For a simplex it is a continuous bijection from a compact space to a
Hausdorff one, because a point is determined by a weight on the product of the two vertex sets
that is carried by a chain, and such a weight by its marginals. The inverse for a general `Y` is
glued from the simplices, the interval being locally compact.

## Main results

* `base`, `height`: the two coordinates, with their naturality and their values at both ends.
* `prodInterval`: the homeomorphism, with `prodInterval_naturality` for it and
  `prodInterval_symm_naturality` for its inverse.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

namespace CobordismProgram.Realization

open SSet

variable {X Y : SSet.{u}}

/-- The realization of the first projection of `Y ⊗ Δ[1]`. -/
noncomputable def base (Y : SSet.{u}) : C(|Y ⊗ Δ[1]|, |Y|) :=
  (toTop.map (fst Y Δ[1])).hom

/-- The realization of the second projection of `Y ⊗ Δ[1]`, with values in the unit interval. -/
noncomputable def height (Y : SSet.{u}) : C(|Y ⊗ Δ[1]|, unitInterval) :=
  (ContinuousMap.mk ULift.down continuous_uliftDown).comp
    (toTop.map (snd Y Δ[1]) ≫ stdSimplex.toTopObjIsoI.hom).hom

/-- The two coordinates of the realization of `Y ⊗ Δ[1]`. -/
noncomputable def coords (Y : SSet.{u}) : C(|Y ⊗ Δ[1]|, |Y| × unitInterval) :=
  (base Y).prodMk (height Y)

/-- In a standard simplex the characteristic map of a simplex is the affine map of its
vertices. -/
theorem toTopHomeo_toTopSimplexMap {n m : SimplexCategory} (f : n ⟶ m)
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    m.toTopHomeo (toTopSimplexMap (X := stdSimplex.{u}.obj m) (stdSimplex.objEquiv.symm f) z) =
      _root_.stdSimplex.map f z := by
  have h : yonedaEquiv.symm (stdSimplex.objEquiv.{u}.symm f) =
      (stdSimplex : SimplexCategory ⥤ SSet.{u}).map f :=
    yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_map f).symm
  rw [toTopSimplexMap_apply, h]
  exact (SimplexCategory.toTopHomeo_naturality_apply f _).trans
    (congrArg _ (n.toTopHomeo.apply_symm_apply z))

/-- The first coordinate of a point of a characteristic map. -/
theorem base_toTopSimplexMap {m : SimplexCategory} (p : (Y ⊗ Δ[1]).obj (op m))
    (z : _root_.stdSimplex ℝ (Fin (m.len + 1))) :
    base Y (toTopSimplexMap p z) = toTopSimplexMap p.1 z :=
  toTop_map_toTopSimplexMap (fst Y Δ[1]) p z

/-- The second coordinate of a point of a characteristic map. -/
theorem height_toTopSimplexMap {m : SimplexCategory} (p : (Y ⊗ Δ[1]).obj (op m))
    (z : _root_.stdSimplex ℝ (Fin (m.len + 1))) :
    height Y (toTopSimplexMap p z) = stdSimplexHomeomorphUnitInterval
      (_root_.stdSimplex.map (stdSimplex.objEquiv p.2).toOrderHom z) := by
  change ULift.down (stdSimplex.toTopObjIsoI.hom (toTop.map (snd Y Δ[1]) (toTopSimplexMap p z))) = _
  rw [toTop_map_toTopSimplexMap]
  change stdSimplexHomeomorphUnitInterval (⦋1⦌.toTopHomeo (toTopSimplexMap p.2 z)) = _
  have h := toTopHomeo_toTopSimplexMap.{u} (stdSimplex.objEquiv p.2) z
  rw [Equiv.symm_apply_apply] at h
  exact congrArg _ h

/-- The first coordinate is natural. -/
theorem base_whiskerRight (f : X ⟶ Y) (p : |X ⊗ Δ[1]|) :
    base Y (toTop.map (f ▷ Δ[1]) p) = toTop.map f (base X p) := by
  have h : toTop.map (f ▷ Δ[1]) ≫ toTop.map (fst Y Δ[1]) =
      toTop.map (fst X Δ[1]) ≫ toTop.map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, CartesianMonoidalCategory.whiskerRight_fst]
  exact ConcreteCategory.congr_hom h p

/-- The second coordinate is natural. -/
theorem height_whiskerRight (f : X ⟶ Y) (p : |X ⊗ Δ[1]|) :
    height Y (toTop.map (f ▷ Δ[1]) p) = height X p := by
  have h : toTop.map (f ▷ Δ[1]) ≫ toTop.map (snd Y Δ[1]) = toTop.map (snd X Δ[1]) := by
    rw [← Functor.map_comp, CartesianMonoidalCategory.whiskerRight_snd]
  exact congrArg (fun q ↦ ULift.down (stdSimplex.toTopObjIsoI.hom q))
    (ConcreteCategory.congr_hom h p)

/-- The start of the cylinder projects to the identity. -/
theorem base_ι₀ (p : |Y|) : base Y (toTop.map ι₀ p) = p := by
  have h : toTop.map ι₀ ≫ toTop.map (fst Y Δ[1]) = 𝟙 _ := by
    rw [← Functor.map_comp, ι₀_fst, toTop.map_id]
  exact ConcreteCategory.congr_hom h p

/-- The finish of the cylinder projects to the identity. -/
theorem base_ι₁ (p : |Y|) : base Y (toTop.map ι₁ p) = p := by
  have h : toTop.map ι₁ ≫ toTop.map (fst Y Δ[1]) = 𝟙 _ := by
    rw [← Functor.map_comp, ι₁_fst, toTop.map_id]
  exact ConcreteCategory.congr_hom h p

/-- The start of the cylinder is at height `0`. -/
theorem height_ι₀ (p : |Y|) : height Y (toTop.map ι₀ p) = 0 := by
  obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq p
  rw [toTop_map_toTopSimplexMap, height_toTopSimplexMap]
  exact Subtype.ext (map_apply_eq_zero (fun _ ↦ (0 : Fin 2)) z fun _ h ↦ absurd h (by decide))

/-- The finish of the cylinder is at height `1`. -/
theorem height_ι₁ (p : |Y|) : height Y (toTop.map ι₁ p) = 1 := by
  obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq p
  rw [toTop_map_toTopSimplexMap, height_toTopSimplexMap]
  refine Subtype.ext ?_
  change _root_.stdSimplex.map (fun _ ↦ (1 : Fin 2)) z 1 = 1
  rw [map_apply_eq_sum, ← _root_.stdSimplex.sum_eq_one z]
  simp

section Simplex

variable {n : ℕ}

/-- The point of `|Δ[n] ⊗ Δ[1]|` with weights `z` on the vertices of a monotone path. -/
noncomputable def point {m : ℕ} (x : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (z : _root_.stdSimplex ℝ (Fin (m + 1))) : |(Δ[n] ⊗ Δ[1] : SSet.{u})| :=
  toTopSimplexMap (prodStdSimplex.objEquiv.symm x) z

/-- Every point of `|Δ[n] ⊗ Δ[1]|` lies on a monotone path. -/
theorem exists_point_eq (q : |(Δ[n] ⊗ Δ[1] : SSet.{u})|) :
    ∃ (m : ℕ) (x : Fin (m + 1) →o Fin (n + 1) × Fin 2) (z : _), point x z = q := by
  obtain ⟨k, p, z, rfl⟩ := exists_toTopSimplexMap_eq q
  induction k using SimplexCategory.rec with
  | _ m => exact ⟨m, prodStdSimplex.objEquiv p, z, by rw [point, Equiv.symm_apply_apply]⟩

/-- Composing a path with a monotone map pushes the weights forward. -/
theorem point_comp {q m : ℕ} (x : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (g : Fin (q + 1) →o Fin (m + 1)) (z : _root_.stdSimplex ℝ (Fin (q + 1))) :
    point.{u} (x.comp g) z = point x (_root_.stdSimplex.map g z) := by
  let γ : ⦋q⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk g
  have h : prodStdSimplex.objEquiv.{u}.symm (x.comp g) =
      (Δ[n] ⊗ Δ[1] : SSet.{u}).map γ.op (prodStdSimplex.objEquiv.symm x) := by
    rw [Equiv.symm_apply_eq, ← prodStdSimplex.objEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  rw [point, point, h, toTopSimplexMap_map]
  rfl

/-- A point on a path is the point of the injective presentation of its weight. -/
theorem point_eq_of_map_eq {m r : ℕ} (x : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (z : _root_.stdSimplex ℝ (Fin (m + 1))) (y : Fin (r + 1) →o Fin (n + 1) × Fin 2)
    (v : _root_.stdSimplex ℝ (Fin (r + 1))) (hy : Function.Injective y)
    (hv : _root_.stdSimplex.map y v = _root_.stdSimplex.map x z)
    (hrange : ∀ p, 0 < _root_.stdSimplex.map x z p → p ∈ Set.range y) :
    point.{u} x z = point y v := by
  obtain ⟨q, β, γ, z', rfl, rfl, h⟩ := exists_factor x z y v hy hv hrange
  rw [← point_comp, ← point_comp, h]

variable (n) in
/-- The two coordinates on `|Δ[n] ⊗ Δ[1]|`, the first in the topological simplex. -/
noncomputable def simplexCoords :
    C(|(Δ[n] ⊗ Δ[1] : SSet.{u})|, _root_.stdSimplex ℝ (Fin (n + 1)) × unitInterval) :=
  ((⦋n⦌.toTopHomeo : C(_, _)).comp (base Δ[n])).prodMk (height Δ[n])

/-- The coordinates of a point are the marginals of its weight. -/
theorem simplexCoords_point {m : ℕ} (x : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (z : _root_.stdSimplex ℝ (Fin (m + 1))) :
    simplexCoords.{u} n (point x z) =
      (_root_.stdSimplex.map Prod.fst (_root_.stdSimplex.map x z),
        stdSimplexHomeomorphUnitInterval
          (_root_.stdSimplex.map Prod.snd (_root_.stdSimplex.map x z))) := by
  rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
  refine Prod.ext ?_ (height_toTopSimplexMap _ z)
  change ⦋n⦌.toTopHomeo (base Δ[n] (point x z)) = _
  rw [point, base_toTopSimplexMap]
  exact toTopHomeo_toTopSimplexMap.{u} (SimplexCategory.Hom.mk (OrderHom.fst.comp x)) z

/-- A point of `|Δ[n] ⊗ Δ[1]|` is determined by its coordinates. -/
theorem simplexCoords_injective : Function.Injective (simplexCoords.{u} n) := by
  intro p q h
  obtain ⟨m, x, z, rfl⟩ := exists_point_eq p
  obtain ⟨m', x', z', rfl⟩ := exists_point_eq q
  rw [simplexCoords_point, simplexCoords_point, Prod.mk.injEq] at h
  have hw := eq_of_marginals (isChainWeight_map x z) (isChainWeight_map x' z') h.1
    (stdSimplexHomeomorphUnitInterval.injective h.2)
  obtain ⟨r, y, v, -, hy, hv, hrange⟩ := exists_injective_presentation (isChainWeight_map x z)
  rw [point_eq_of_map_eq x z y v hy hv hrange,
    point_eq_of_map_eq x' z' y v hy (hv.trans hw) (hw ▸ hrange)]

/-- Every pair of coordinates is taken. -/
theorem simplexCoords_surjective : Function.Surjective (simplexCoords.{u} n) := by
  rintro ⟨t, s⟩
  obtain ⟨w, hw, h₁, h₂⟩ := exists_marginals t (stdSimplexHomeomorphUnitInterval.symm s)
  obtain ⟨r, y, v, -, -, hv, -⟩ := exists_injective_presentation hw
  exact ⟨point y v, by rw [simplexCoords_point, hv, h₁, h₂, Homeomorph.apply_symm_apply]⟩

/-- The realization of `Δ[n] ⊗ Δ[1]` is compact, a finite union of simplices. -/
theorem compactSpace_realization_prod : CompactSpace |(Δ[n] ⊗ Δ[1] : SSet.{u})| := by
  have (r : Fin ((n + 1) * 2)) : Finite (Fin ((r : ℕ) + 1) →o Fin (n + 1) × Fin 2) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨?_⟩
  convert isCompact_iUnion fun i : Σ r : Fin ((n + 1) * 2), Fin ((r : ℕ) + 1) →o
      Fin (n + 1) × Fin 2 ↦ isCompact_range
        (toTopSimplexMap (prodStdSimplex.objEquiv.{u}.symm i.2)).continuous
  refine (Set.eq_univ_of_forall fun q ↦ ?_).symm
  obtain ⟨m, x, z, rfl⟩ := exists_point_eq q
  obtain ⟨r, y, v, hr, hy, hv, hrange⟩ := exists_injective_presentation (isChainWeight_map x z)
  exact Set.mem_iUnion.2 ⟨⟨⟨r, hr⟩, y⟩, v, (point_eq_of_map_eq x z y v hy hv hrange).symm⟩

variable (n) in
/-- The homeomorphism `|Δ[n] ⊗ Δ[1]| ≅ Δⁿ × I`. -/
noncomputable def simplexHomeo :
    |(Δ[n] ⊗ Δ[1] : SSet.{u})| ≃ₜ _root_.stdSimplex ℝ (Fin (n + 1)) × unitInterval :=
  haveI := compactSpace_realization_prod.{u} (n := n)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨simplexCoords_injective.{u} (n := n), simplexCoords_surjective⟩)
    (simplexCoords n).continuous

/-- The inverse homeomorphisms commute with the maps of simplices. -/
theorem simplexHomeo_symm_map {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : _root_.stdSimplex ℝ (Fin (m + 1))) (r : unitInterval) :
    (simplexHomeo.{u} n).symm (_root_.stdSimplex.map f z, r) =
      toTop.map ((stdSimplex : SimplexCategory ⥤ SSet.{u}).map f ▷ Δ[1])
        ((simplexHomeo m).symm (z, r)) := by
  apply (simplexHomeo n).injective
  rw [Homeomorph.apply_symm_apply]
  obtain ⟨p, hp⟩ := (simplexHomeo.{u} m).surjective (z, r)
  rw [← hp, Homeomorph.symm_apply_apply]
  change simplexCoords m p = _ at hp
  refine Eq.symm (Prod.ext ?_ ((height_whiskerRight _ p).trans (congrArg Prod.snd hp :)))
  change ⦋n⦌.toTopHomeo (base Δ[n] (toTop.map _ p)) = _
  rw [base_whiskerRight]
  exact (SimplexCategory.toTopHomeo_naturality_apply f _).trans
    (congrArg (fun q ↦ _root_.stdSimplex.map f q) (congrArg Prod.fst hp :))

end Simplex

variable (Y) in
/-- The homotopy from the start to the finish of the cylinder over each simplex of `Y`. -/
noncomputable def simplexPaths :
    Y ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, |Y ⊗ Δ[1]|)) where
  app k := ↾fun y ↦ (TopCat.toSSetObjEquiv _ _).symm
    (((toTop.map (yonedaEquiv.symm y ▷ Δ[1])).hom).comp
      ((simplexHomeo k.unop.len).symm : C(_, _))).curry
  naturality := by
    rintro ⟨k⟩ ⟨l⟩ f
    ext y
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z r
    change toTop.map (yonedaEquiv.symm (Y.map f y) ▷ Δ[1]) ((simplexHomeo l.len).symm (z, r)) =
      toTop.map (yonedaEquiv.symm y ▷ Δ[1])
        ((simplexHomeo k.len).symm (_root_.stdSimplex.map f.unop z, r))
    have e : SSet.yonedaEquiv.symm (Y.map f y) =
        (stdSimplex : SimplexCategory ⥤ SSet.{u}).map f.unop ≫ SSet.yonedaEquiv.symm y :=
      SSet.yonedaEquiv.symm_apply_eq.2
        (((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_map _))).trans
          (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _)).symm
    rw [simplexHomeo_symm_map.{u} f.unop z r, e, comp_whiskerRight, Functor.map_comp]
    rfl

variable (Y) in
/-- The inverse of the coordinates on `|Y ⊗ Δ[1]|`. -/
noncomputable def coordsInv : C(|Y| × unitInterval, |Y ⊗ Δ[1]|) :=
  ((sSetTopAdj.homEquiv _ _).symm (simplexPaths Y)).hom.uncurry

/-- The inverse coordinates on a characteristic map. -/
theorem coordsInv_toTopSimplexMap {m : ℕ} (y : Y _⦋m⦌)
    (z : _root_.stdSimplex ℝ (Fin (m + 1))) (r : unitInterval) :
    coordsInv Y (toTopSimplexMap y z, r) =
      toTop.map (yonedaEquiv.symm y ▷ Δ[1]) ((simplexHomeo m).symm (z, r)) := by
  have h := (sSetTopAdj.homEquiv _ _).apply_symm_apply (simplexPaths Y)
  rw [Adjunction.homEquiv_unit] at h
  exact DFunLike.congr_fun (DFunLike.congr_fun
    (congrArg (TopCat.toSSetObjEquiv _ _)
      (ConcreteCategory.congr_hom (congr_app h (op ⦋m⦌)) y)) z) r

/-- The coordinates are a left inverse of `coordsInv`. -/
theorem coords_coordsInv (q : |Y| × unitInterval) : coords Y (coordsInv Y q) = q := by
  obtain ⟨p, r⟩ := q
  obtain ⟨k, y, z, rfl⟩ := exists_toTopSimplexMap_eq p
  induction k using SimplexCategory.rec with
  | _ m =>
    have h := (simplexHomeo.{u} m).apply_symm_apply (z, r)
    rw [coordsInv_toTopSimplexMap]
    refine Prod.ext ?_ ((height_whiskerRight _ _).trans (congrArg Prod.snd h :))
    change base Y (toTop.map _ _) = toTopSimplexMap y z
    rw [base_whiskerRight, toTopSimplexMap_apply]
    exact congrArg (toTop.map (yonedaEquiv.symm y))
      ((Homeomorph.eq_symm_apply _).2 (congrArg Prod.fst h :))

/-- `coordsInv` is a left inverse of the coordinates. -/
theorem coordsInv_coords (q : |Y ⊗ Δ[1]|) : coordsInv Y (coords Y q) = q := by
  obtain ⟨k, p, z, rfl⟩ := exists_toTopSimplexMap_eq q
  induction k using SimplexCategory.rec with
  | _ m =>
    change coordsInv Y (base Y _, height Y _) = _
    rw [base_toTopSimplexMap, height_toTopSimplexMap, coordsInv_toTopSimplexMap]
    let d : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋m⦌ := ⟨stdSimplex.objEquiv.symm (𝟙 _), p.2⟩
    have hd : (simplexHomeo m).symm (z, stdSimplexHomeomorphUnitInterval
        (_root_.stdSimplex.map (stdSimplex.objEquiv p.2).toOrderHom z)) = toTopSimplexMap d z := by
      refine (Homeomorph.symm_apply_eq _).2 (Prod.ext ?_ (height_toTopSimplexMap d z).symm)
      change z = ⦋m⦌.toTopHomeo (base Δ[m] (toTopSimplexMap d z))
      rw [base_toTopSimplexMap]
      exact ((toTopHomeo_toTopSimplexMap (𝟙 ⦋m⦌) z).trans (_root_.stdSimplex.map_id_apply z)).symm
    rw [hd, toTop_map_toTopSimplexMap]
    exact congrArg (fun q ↦ toTopSimplexMap q z) (Prod.ext
      (show SSet.yonedaEquiv (SSet.yonedaEquiv.symm p.1) = p.1 from
        SSet.yonedaEquiv.apply_symm_apply p.1) rfl :
      ((SSet.yonedaEquiv.symm p.1 ▷ Δ[1]).app (op ⦋m⦌)) d = p)

variable (Y) in
/-- The realizations of the projections give `|Y ⊗ Δ[1]| ≅ |Y| × I`. -/
noncomputable def prodInterval : |Y ⊗ Δ[1]| ≃ₜ |Y| × unitInterval where
  toFun := coords Y
  invFun := coordsInv Y
  left_inv := coordsInv_coords
  right_inv := coords_coordsInv
  continuous_toFun := (coords Y).continuous
  continuous_invFun := (coordsInv Y).continuous

/-- The homeomorphism is natural. -/
theorem prodInterval_naturality (f : X ⟶ Y) (p : |X ⊗ Δ[1]|) :
    prodInterval Y (toTop.map (f ▷ Δ[1]) p) =
      (toTop.map f (prodInterval X p).1, (prodInterval X p).2) :=
  Prod.ext (base_whiskerRight f p) (height_whiskerRight f p)

/-- The inverse homeomorphism is natural. -/
theorem prodInterval_symm_naturality (f : X ⟶ Y) (p : |X|) (r : unitInterval) :
    (prodInterval Y).symm (toTop.map f p, r) =
      toTop.map (f ▷ Δ[1]) ((prodInterval X).symm (p, r)) := by
  rw [Homeomorph.symm_apply_eq, prodInterval_naturality, Homeomorph.apply_symm_apply]

/-- The start of the cylinder lies over `0`. -/
theorem prodInterval_symm_zero (p : |Y|) : (prodInterval Y).symm (p, 0) = toTop.map ι₀ p :=
  (Homeomorph.symm_apply_eq _).2 (Prod.ext (base_ι₀ p).symm (height_ι₀ p).symm)

/-- The finish of the cylinder lies over `1`. -/
theorem prodInterval_symm_one (p : |Y|) : (prodInterval Y).symm (p, 1) = toTop.map ι₁ p :=
  (Homeomorph.symm_apply_eq _).2 (Prod.ext (base_ι₁ p).symm (height_ι₁ p).symm)

end CobordismProgram.Realization
