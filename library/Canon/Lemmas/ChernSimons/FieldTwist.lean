/-
Fields on product bundles pulled back by a map of the base and a function to the group.
-/
import Canon.Lemmas.Bordism.CircleProductCut
import Canon.Lemmas.ChernSimons.FieldProduct
import Canon.Lemmas.ChernSimons.FieldRestriction
import Canon.Lemmas.ChernSimons.FieldTorus
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# Twisted product fields

For a group of units, a smooth map `p` of a manifold into `N` and a smooth function `g` to the
units give the bundle map `(x, a) ↦ (p x, g x * a)` of product bundles, and so pull every
connection over `N` back to a field.  These fields have disjoint unions.  Over the cylinder on
the torus they are pulled back from the torus, and their boundary fields consist of two copies
with opposite orientations.

## Main results

* `ChernSimons.UnitsTwist.surfaceField`, `ChernSimons.UnitsTwist.threeField`: the fields.
* `ChernSimons.UnitsTwist.isUnion_sum`: disjoint unions of three-manifold fields.
* `ChernSimons.UnitsTwist.isUnion_ends`: the boundary field of the cylinder.
* `ChernSimons.UnitsTwist.not_exists_iso_cylinder_dx`: connections that no isomorphism over the
  identity relates.
* `ChernSimons.UnitsTwist.exists_iso_cylinder_gauge`,
  `ChernSimons.UnitsTwist.not_exists_iso_cylinder_inv`: a gauge transformation is an isomorphism
  in one direction only.
-/

open Bundle MulOpposite Set Function Manifold
open ChernSimons.UnitsTorus ChernSimons.UnitsGauge
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UnitsTwist

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {EN HN N : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EY HY Y : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]

/-- The bundle map `(x, a) ↦ (p x, g x * a)` of product bundles. -/
abbrev twist (p : X → N) (g : X → Rˣ) (q : (PrincipalBundle.productUnits X R).E) :
    (PrincipalBundle.productUnits N R).E :=
  (p q.1, g q.1 * q.2)

variable {R}

omit [IsManifold IN ∞ N] [IsManifold IX ∞ X] in
/-- The bundle map of a smooth map and a smooth function is smooth. -/
theorem contMDiff_twist {p : X → N} {g : X → Rˣ} (hp : ContMDiff IX IN ∞ p)
    (hg : ContMDiff IX 𝓘(ℝ, R) ∞ g) :
    ContMDiff (IX.prod 𝓘(ℝ, R)) (IN.prod 𝓘(ℝ, R)) ∞ (twist R p g) :=
  (hp.comp contMDiff_fst).prodMk ((hg.comp contMDiff_fst).mul contMDiff_snd)

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
/-- The bundle map is equivariant. -/
theorem twist_smul (p : X → N) (g : X → Rˣ) (a : Rˣ) (q : (PrincipalBundle.productUnits X R).E) :
    twist R p g (op a • q) = op a • twist R p g q :=
  Prod.ext rfl (mul_assoc (g q.1) q.2 a).symm

variable (IX) in
/-- The form pulled back by the bundle map. -/
abbrev form (Θ : ∀ q : (PrincipalBundle.productUnits N R).E,
      TangentSpace (IN.prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
    (p : X → N) (g : X → Rˣ) (q : (PrincipalBundle.productUnits X R).E) :
    TangentSpace (IX.prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ :=
  Θ (twist R p g q) ∘L mfderiv (IX.prod 𝓘(ℝ, R)) (IN.prod 𝓘(ℝ, R)) (twist R p g) q

variable {Θ : ∀ q : (PrincipalBundle.productUnits N R).E,
    TangentSpace (IN.prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ}
  {p : X → N} {g : X → Rˣ}

/-- The pullback of a connection is a connection. -/
theorem isConnection_form
    (hΘ : (PrincipalBundle.productUnits N R).IsConnection 𝓘(ℝ, R) (IN.prod 𝓘(ℝ, R))
      (PrincipalBundle.isSmooth_productUnits N R IN) Θ)
    (hp : ContMDiff IX IN ∞ p) (hg : ContMDiff IX 𝓘(ℝ, R) ∞ g) :
    (PrincipalBundle.productUnits X R).IsConnection 𝓘(ℝ, R) (IX.prod 𝓘(ℝ, R))
      (PrincipalBundle.isSmooth_productUnits X R IX) (form IX Θ p g) :=
  PrincipalBundle.isConnection_comp_mfderiv
    (PrincipalBundle.isSmooth_productUnits X R IX) (contMDiff_twist hp hg) (twist_smul p g) hΘ

omit [IsManifold IN ∞ N] [IsManifold IX ∞ X] in
/-- The bundle map pulls the connection back to the pullback. -/
theorem twist_mem (hp : ContMDiff IX IN ∞ p) (hg : ContMDiff IX 𝓘(ℝ, R) ∞ g) :
    twist R p g ∈ PrincipalBundle.connectionMaps Θ (form IX Θ p g) :=
  ⟨contMDiff_twist hp hg, twist_smul p g, fun _ => rfl⟩

omit [IsManifold IN ∞ N] [IsManifold IX ∞ X] [IsManifold IY ∞ Y] in
/-- An equivariant map over a map of bases pulls a pullback back to a pullback. -/
theorem mem_form_of_comp (hp : ContMDiff IX IN ∞ p) (hg : ContMDiff IX 𝓘(ℝ, R) ∞ g)
    {φ : (PrincipalBundle.productUnits Y R).E → (PrincipalBundle.productUnits X R).E}
    (hφ : ContMDiff (IY.prod 𝓘(ℝ, R)) (IX.prod 𝓘(ℝ, R)) ∞ φ)
    (hφg : ∀ (a : Rˣ) q, φ (op a • q) = op a • φ q) {p' : Y → N} {g' : Y → Rˣ}
    (h : twist R p g ∘ φ = twist R p' g') :
    φ ∈ PrincipalBundle.connectionMaps (form IX Θ p g) (form IY Θ p' g') := by
  refine ⟨hφ, hφg, fun q => ?_⟩
  have h1 := comp_mfderiv_comp ((contMDiff_twist hp hg).mdifferentiable (by simp))
    (hφ.mdifferentiable (by simp)) Θ q
  rw [h] at h1
  exact h1.symm

omit [IsManifold IN ∞ N] [IsManifold IX ∞ X] [IsManifold IY ∞ Y] in
/-- The product of a map of bases with the identity pulls a pullback back to a pullback. -/
theorem prodMap_mem (hp : ContMDiff IX IN ∞ p) (hg : ContMDiff IX 𝓘(ℝ, R) ∞ g) {f : Y → X}
    (hf : ContMDiff IY IX ∞ f) :
    (Prod.map f id : (PrincipalBundle.productUnits Y R).E →
        (PrincipalBundle.productUnits X R).E) ∈
      PrincipalBundle.connectionMaps (form IX Θ p g) (form IY Θ (p ∘ f) (g ∘ f)) :=
  mem_form_of_comp hp hg (hf.prodMap contMDiff_id) (fun _ _ => rfl) rfl

section Fields

variable {Θ : ∀ q : (PrincipalBundle.productUnits N R).E,
    TangentSpace (IN.prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ}
  (hΘ : (PrincipalBundle.productUnits N R).IsConnection 𝓘(ℝ, R) (IN.prod 𝓘(ℝ, R))
      (PrincipalBundle.isSmooth_productUnits N R IN) Θ)

variable (R) in
/-- The pulled back field on a surface. -/
@[reducible] def surfaceField (M : BordismB.ClosedOrientedManifold 2) {p : M.carrier → N}
    {g : M.carrier → Rˣ} (hp : ContMDiff (𝓡 2) IN ∞ p) (hg : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ g) :
    SurfaceField 𝓘(ℝ, R) Rˣ where
  surface := M
  EQ := EuclideanSpace ℝ (Fin 2) × R
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) R
  IQ := (𝓡 2).prod 𝓘(ℝ, R)
  bundle := PrincipalBundle.productUnits M.carrier R
  isSmooth := PrincipalBundle.isSmooth_productUnits M.carrier R (𝓡 2)
  connection := form (𝓡 2) Θ p g
  isConnection := isConnection_form hΘ hp hg

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

variable (R) in
/-- The pulled back field on a three-manifold with the boundary surface `M`. -/
@[reducible] def threeField (o : Manifold.Orientation (𝓡∂ 3) X)
    (M : BordismB.ClosedOrientedManifold 2) {j : M.carrier → X}
    (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : M.orientation.IsBoundary j o) {p : X → N}
    {g : X → Rˣ} (hp : ContMDiff (𝓡∂ 3) IN ∞ p) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, R) ∞ g) :
    ThreeManifoldField 𝓘(ℝ, R) Rˣ where
  carrier := X
  orientation := o
  EP := EuclideanSpace ℝ (Fin 3) × R
  HP := ModelProd (EuclideanHalfSpace 3) R
  IP := (𝓡∂ 3).prod 𝓘(ℝ, R)
  bundle := PrincipalBundle.productUnits X R
  isSmooth := PrincipalBundle.isSmooth_productUnits X R (𝓡∂ 3)
  connection := form (𝓡∂ 3) Θ p g
  isConnection := isConnection_form hΘ hp hg
  boundary := surfaceField R hΘ M (hp.comp hj) (hg.comp hj)
  incl := j
  contMDiff_incl := hj
  isBoundary := hbd
  restriction := Prod.map j id
  mem_connectionMaps := prodMap_mem hp hg hj
  proj_restriction _ := rfl

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [T2Space X₁] [CompactSpace X₁]
  [ChartedSpace (EuclideanHalfSpace 3) X₁] [IsManifold (𝓡∂ 3) ∞ X₁]
  [TopologicalSpace X₂] [T2Space X₂] [CompactSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 3) X₂] [IsManifold (𝓡∂ 3) ∞ X₂]
  {o₁ : Manifold.Orientation (𝓡∂ 3) X₁} {o₂ : Manifold.Orientation (𝓡∂ 3) X₂}
  {M₁ M₂ : BordismB.ClosedOrientedManifold 2} {j₁ : M₁.carrier → X₁} {j₂ : M₂.carrier → X₂}
  (hj₁ : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j₁) (hj₂ : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j₂)
  (hb₁ : M₁.orientation.IsBoundary j₁ o₁) (hb₂ : M₂.orientation.IsBoundary j₂ o₂)
  {p₁ : X₁ → N} {p₂ : X₂ → N} {g₁ : X₁ → Rˣ} {g₂ : X₂ → Rˣ}
  (hp₁ : ContMDiff (𝓡∂ 3) IN ∞ p₁) (hp₂ : ContMDiff (𝓡∂ 3) IN ∞ p₂)
  (hg₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, R) ∞ g₁) (hg₂ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, R) ∞ g₂)

/-- The field on the disjoint union of two three-manifolds. -/
@[reducible] def sumField : ThreeManifoldField 𝓘(ℝ, R) Rˣ :=
  threeField R hΘ (o₁.sum o₂) (M₁.sum M₂) (j := Sum.map j₁ j₂) (hj₁.sumMap hj₂)
    (hb₁.sumMap hb₂) (hp₁.sumElim hp₂) (hg₁.sumElim hg₂)

/-- The inclusion of the first part. -/
@[reducible] def inlHom : ThreeManifoldField.Hom (threeField R hΘ o₁ M₁ hj₁ hb₁ hp₁ hg₁)
    (sumField hΘ hj₁ hj₂ hb₁ hb₂ hp₁ hp₂ hg₁ hg₂) where
  base := Sum.inl
  contMDiff_base := ContMDiff.inl
  injective_base := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  map := Prod.map Sum.inl id
  mem_connectionMaps := prodMap_mem (hp₁.sumElim hp₂) (hg₁.sumElim hg₂) ContMDiff.inl
  proj_map _ := rfl
  boundary :=
    { base := Sum.inl
      contMDiff_base := ContMDiff.inl
      injective_base := Sum.inl_injective
      preserves := Manifold.Orientation.preserves_inl _ _
      map := Prod.map Sum.inl id
      mem_connectionMaps := prodMap_mem ((hp₁.sumElim hp₂).comp (hj₁.sumMap hj₂))
        ((hg₁.sumElim hg₂).comp (hj₁.sumMap hj₂)) ContMDiff.inl
      proj_map := fun _ => rfl }
  incl_boundary := rfl
  restriction_boundary := rfl

/-- The inclusion of the second part. -/
@[reducible] def inrHom : ThreeManifoldField.Hom (threeField R hΘ o₂ M₂ hj₂ hb₂ hp₂ hg₂)
    (sumField hΘ hj₁ hj₂ hb₁ hb₂ hp₁ hp₂ hg₁ hg₂) where
  base := Sum.inr
  contMDiff_base := ContMDiff.inr
  injective_base := Sum.inr_injective
  preserves := Manifold.Orientation.preserves_inr _ _
  map := Prod.map Sum.inr id
  mem_connectionMaps := prodMap_mem (hp₁.sumElim hp₂) (hg₁.sumElim hg₂) ContMDiff.inr
  proj_map _ := rfl
  boundary :=
    { base := Sum.inr
      contMDiff_base := ContMDiff.inr
      injective_base := Sum.inr_injective
      preserves := Manifold.Orientation.preserves_inr _ _
      map := Prod.map Sum.inr id
      mem_connectionMaps := prodMap_mem ((hp₁.sumElim hp₂).comp (hj₁.sumMap hj₂))
        ((hg₁.sumElim hg₂).comp (hj₁.sumMap hj₂)) ContMDiff.inr
      proj_map := fun _ => rfl }
  incl_boundary := rfl
  restriction_boundary := rfl

/-- The two inclusions make a disjoint union of fields. -/
theorem isUnion_sum : ThreeManifoldField.IsUnion
    (inlHom hΘ hj₁ hj₂ hb₁ hb₂ hp₁ hp₂ hg₁ hg₂) (inrHom hΘ hj₁ hj₂ hb₁ hb₂ hp₁ hp₂ hg₁ hg₂) :=
  ⟨isCompl_range_inl_range_inr, isCompl_range_inl_range_inr,
    ThreeManifoldField.bijective_map_of_isCompl
      (h₁ := inlHom hΘ hj₁ hj₂ hb₁ hb₂ hp₁ hp₂ hg₁ hg₂)
      (h₂ := inrHom hΘ hj₁ hj₂ hb₁ hb₂ hp₁ hp₂ hg₁ hg₂) isCompl_range_inl_range_inr⟩

end Fields

/-- The torus with its orientation. -/
abbrev torus : BordismB.ClosedOrientedManifold 2 := ⟨FlatTorus 2, FlatTorus.orientation 2⟩

/-- The cylinder over the torus, with boundary two copies of it. -/
abbrev Cylinder : Type := (BordismB.cylinder torus).bendIn.carrier

/-- The projection of the cylinder to the torus. -/
abbrev side (x : Cylinder) : FlatTorus 2 := (BordismB.cylinderDiffeomorph torus x).2

/-- The projection is smooth. -/
theorem contMDiff_side : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ side :=
  contMDiff_snd.comp (BordismB.cylinderDiffeomorph torus).contMDiff

/-- On both ends the projection is the identity. -/
theorem side_outEnd :
    side ∘ (BordismB.cylinder torus).bendIn.outEnd = Sum.elim id id := by
  funext y
  rcases y with y | y
  · exact congrArg Prod.snd (BordismB.CircleProduct.cylinder_ends torus y).1
  · exact congrArg Prod.snd (BordismB.CircleProduct.cylinder_ends torus y).2

/-- The field on the cylinder pulled back from the connection `A` of the torus by `u`. -/
@[reducible] def cylinderField (A : (torusUnits R).Connection) {u : FlatTorus 2 → Rˣ}
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ u) : ThreeManifoldField 𝓘(ℝ, R) Rˣ :=
  threeField R (N := FlatTorus 2) (IN := 𝓡 2) A.2 (BordismB.cylinder torus).bendIn.orientation
    (torus.sum torus.reverse) (BordismB.cylinder torus).bendIn.contMDiff_outEnd
    (BordismB.cylinder torus).bendIn.isBoundary_outEnd_of_empty
    (g := u ∘ side) contMDiff_side (hu.comp contMDiff_side)

variable (R) in
/-- The field on the cylinder pulled back from a connection of the torus. -/
@[reducible] def plainField (A : (torusUnits R).Connection) : ThreeManifoldField 𝓘(ℝ, R) Rˣ :=
  cylinderField A (u := fun _ => 1) contMDiff_const

/-- An end of the cylinder as a map from the torus bundle to the boundary bundle. -/
theorem end_mem {A : (torusUnits R).Connection} {e : FlatTorus 2 → (torus.sum torus.reverse).carrier}
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hside : Sum.elim id id ∘ e = id) :
    (Prod.map e id : (torusUnits R).bundle.E → (plainField R A).boundary.bundle.E) ∈
      PrincipalBundle.connectionMaps (plainField R A).boundary.connection A.1 := by
  have hpj := contMDiff_side.comp (BordismB.cylinder torus).bendIn.contMDiff_outEnd
  refine ⟨he.prodMap contMDiff_id, fun _ _ => rfl, fun q => ?_⟩
  have hφ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R)) ∞
      (Prod.map e id : (product R).E →
        (PrincipalBundle.productUnits (torus.sum torus.reverse).carrier R).E) :=
    he.prodMap contMDiff_id
  have h1 := comp_mfderiv_comp
    ((contMDiff_twist hpj (contMDiff_const (c := (1 : Rˣ)))).mdifferentiable (by simp))
    (hφ.mdifferentiable (by simp)) A.1 q
  have hid : twist R (side ∘ (BordismB.cylinder torus).bendIn.outEnd) (fun _ => (1 : Rˣ)) ∘
      Prod.map e id = (id : (product R).E → (product R).E) :=
    funext fun q => Prod.ext ((congrFun side_outEnd (e q.1)).trans (congrFun hside q.1))
      (one_mul q.2)
  rw [hid, mfderiv_id] at h1
  exact h1.symm.trans (ContinuousLinearMap.comp_id _)

/-- The two ends of the cylinder as maps of fields. -/
@[reducible] def topEnd (A : (torusUnits R).Connection) :
    SurfaceField.Hom ((torusUnits R).field A) (plainField R A).boundary where
  base := Sum.inl
  contMDiff_base := ContMDiff.inl
  injective_base := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  map := Prod.map Sum.inl id
  mem_connectionMaps := end_mem ContMDiff.inl rfl
  proj_map _ := rfl

/-- The second end, with the opposite orientation. -/
@[reducible] def bottomEnd (A : (torusUnits R).Connection) :
    SurfaceField.Hom ((torusUnits R).field A).reverse (plainField R A).boundary where
  base := Sum.inr
  contMDiff_base := ContMDiff.inr
  injective_base := Sum.inr_injective
  preserves := Manifold.Orientation.preserves_inr _ _
  map := Prod.map Sum.inr id
  mem_connectionMaps := end_mem ContMDiff.inr rfl
  proj_map _ := rfl

/-- The boundary field of the cylinder over a torus field is that field and its reversal. -/
theorem isUnion_ends (A : (torusUnits R).Connection) :
    SurfaceField.IsUnion (topEnd A) (bottomEnd A) :=
  isCompl_range_inl_range_inr

/-- No isomorphism over the identity relates the cylinder fields of `dx` and of zero. -/
theorem not_exists_iso_cylinder_dx :
    ¬ ∃ k : ThreeManifoldField.Iso (plainField ℝ dx) (plainField ℝ (zero ℝ)), ⇑k.base = id := by
  rintro ⟨k, hk⟩
  let γ := twist ℝ side (fun _ => (1 : ℝˣ)) ∘
    k.map ∘ (plainField ℝ dx).restriction ∘ (topEnd dx).map
  have hγ : γ ∈ PrincipalBundle.connectionMaps (zero ℝ).1 dx.1 :=
    PrincipalBundle.comp_mem_connectionMaps (twist_mem contMDiff_side contMDiff_const)
      (PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps
        (PrincipalBundle.comp_mem_connectionMaps (plainField ℝ dx).mem_connectionMaps
          (topEnd dx).mem_connectionMaps))
  let h : SurfaceField.Hom ((torusUnits ℝ).field dx) ((torusUnits ℝ).field (zero ℝ)) :=
    { base := id
      contMDiff_base := contMDiff_id
      injective_base := injective_id
      preserves := Manifold.Orientation.Preserves.id _
      map := γ
      mem_connectionMaps := hγ
      proj_map := fun q =>
        (congrArg side ((k.proj_map _).trans (congrFun hk _))).trans
          (congrFun side_outEnd (Sum.inl q.1)) }
  obtain ⟨i, hi, -⟩ := h.exists_iso_iff.2 surjective_id
  exact not_exists_iso_dx ⟨i, hi⟩

/-- The exponential of the wave. -/
def expWave (x : FlatTorus 2) : ℝˣ := Units.mk0 (Real.exp (wave x)) (Real.exp_ne_zero _)

/-- The exponential of the wave is smooth. -/
theorem contMDiff_expWave : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ expWave :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    (Real.contDiff_exp.contMDiff.comp contMDiff_wave)

/-- The exponential of the wave squared is not constant, so it does not fix the product
connection. -/
theorem not_fixes_expWave_sq :
    twist ℝ (id : FlatTorus 2 → FlatTorus 2) (fun x => expWave x * expWave x) ∉
      PrincipalBundle.connectionMaps (Q := product ℝ) (P := product ℝ) (zero ℝ).1 (zero ℝ).1 := by
  intro h
  let φ := leftMul (fun x => expWave x * expWave x) (contMDiff_expWave.mul contMDiff_expWave)
  obtain ⟨c, -, hc⟩ := (isPullback_zero_iff φ).1 (funext fun q => (h.2.2 q).symm)
  have := preconnectedSpace_torus
  have e : ∀ x, Real.exp (wave x) * Real.exp (wave x) = (c (FlatTorus.proj 0) : ℝ) := fun x => by
    have h1 : expWave x * expWave x * 1 = (1 : ℝˣ) * c x :=
      congrArg Prod.snd (hc ((x, 1) : (product ℝ).E))
    have hx : c x = c (FlatTorus.proj 0) :=
      c.isLocallyConstant.apply_eq_of_preconnectedSpace x (FlatTorus.proj 0)
    rw [hx] at h1
    simpa [expWave] using congrArg Units.val h1
  have h1 := (e (FlatTorus.proj (EuclideanSpace.single 0 (1 / 4)))).trans
    (e (FlatTorus.proj 0)).symm
  rw [← Real.exp_add, ← Real.exp_add] at h1
  have h2 := Real.exp_injective h1
  rw [wave_proj, wave_proj] at h2
  simp at h2
  rw [show 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two] at h2
  norm_num at h2

/-- The gauge transformation `exp ∘ wave` is an isomorphism from the field it pulls back to the
product field. -/
theorem exists_iso_cylinder_gauge :
    ∃ k : ThreeManifoldField.Iso (cylinderField (zero ℝ) contMDiff_expWave)
        (plainField ℝ (zero ℝ)),
      ⇑k.base = id ∧ k.map = fun q => (q.1, expWave (side q.1) * q.2) := by
  obtain ⟨k, hk, -⟩ := ThreeManifoldField.existsUnique_iso_of_map
    (W' := cylinderField (zero ℝ) contMDiff_expWave) (W := plainField ℝ (zero ℝ))
    (Diffeomorph.refl (𝓡∂ 3) _ ∞) (Manifold.Orientation.Preserves.id _)
    (φ := twist ℝ id (expWave ∘ side))
    (mem_form_of_comp contMDiff_side (contMDiff_const.comp contMDiff_side)
      (contMDiff_twist contMDiff_id (contMDiff_expWave.comp contMDiff_side)) (twist_smul _ _)
      (funext fun q => Prod.ext rfl (one_mul _)))
    fun _ => rfl
  exact ⟨k, hk⟩

/-- The inverse gauge transformation is no isomorphism in the same direction: connections are
pulled back, not pushed forward. -/
theorem not_exists_iso_cylinder_inv :
    ¬ ∃ k : ThreeManifoldField.Iso (cylinderField (zero ℝ) contMDiff_expWave)
        (plainField ℝ (zero ℝ)),
      ⇑k.base = id ∧ k.map = fun q => (q.1, (expWave (side q.1))⁻¹ * q.2) := by
  rintro ⟨k, hb, hm⟩
  obtain ⟨l, hlb, hlm⟩ := exists_iso_cylinder_gauge
  obtain ⟨k', hkb', -, hkk'⟩ := k.exists_inverse
  let F := plainField ℝ (zero ℝ)
  let γ := twist ℝ side (fun _ => (1 : ℝˣ)) ∘
    (k'.trans l).map ∘ F.restriction ∘ (topEnd (zero ℝ)).map
  have hγ : γ ∈ PrincipalBundle.connectionMaps (zero ℝ).1 (zero ℝ).1 :=
    PrincipalBundle.comp_mem_connectionMaps (twist_mem contMDiff_side contMDiff_const)
      (PrincipalBundle.comp_mem_connectionMaps (k'.trans l).mem_connectionMaps
        (PrincipalBundle.comp_mem_connectionMaps F.mem_connectionMaps
          (topEnd (zero ℝ)).mem_connectionMaps))
  have hk' : ∀ q, k'.map q = (q.1, expWave (side q.1) * q.2) := fun q => by
    have h1 : (((k'.map q).1, (expWave (side (k'.map q).1))⁻¹ * (k'.map q).2) :
        (PrincipalBundle.productUnits Cylinder ℝ).E) = q :=
      (congrFun hm (k'.map q)).symm.trans (hkk' q)
    have h2 : (k'.map q).1 = q.1 := by
      have h := congrArg (fun r : (PrincipalBundle.productUnits Cylinder ℝ).E => r.1) h1
      exact h
    refine Prod.ext h2 ?_
    have h3 : (expWave (side (k'.map q).1))⁻¹ * (k'.map q).2 = q.2 := by
      have h := congrArg (fun r : (PrincipalBundle.productUnits Cylinder ℝ).E => r.2) h1
      exact h
    rw [h2, inv_mul_eq_iff_eq_mul] at h3
    exact h3
  refine not_fixes_expWave_sq ?_
  convert hγ using 1
  funext q
  have hs : side ((BordismB.cylinder torus).bendIn.outEnd (Sum.inl q.1)) = q.1 :=
    congrFun side_outEnd (Sum.inl q.1)
  show (q.1, expWave q.1 * expWave q.1 * q.2) = twist ℝ side (fun _ => (1 : ℝˣ))
    (l.map (k'.map ((BordismB.cylinder torus).bendIn.outEnd (Sum.inl q.1), q.2)))
  rw [hk', hlm]
  refine Prod.ext hs.symm ?_
  show _ = 1 * (expWave (side _) * (expWave (side _) * q.2))
  simp only [hs, one_mul, mul_assoc]

end ChernSimons.UnitsTwist
