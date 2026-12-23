/-
Every product with the circle exists, and the products are compatible with gluing and with
disjoint unions.
-/
import Canon.Bordism.CircleReduction
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Bordism.CircleCylinder
import Canon.Lemmas.Bordism.CircleGluing
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CircleSlice
import Canon.Lemmas.Bordism.CircleSum
import Canon.Lemmas.Bordism.CircleWeight
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.TorusIntersectionForm

/-!
# Products with the circle exist

For every closed oriented 1-manifold `M` there is an extended surface which is the product
`M × S¹`, and for two such and every surface `Y` between the 1-manifolds there is an extended
bordism which is the product `Y × S¹`, unique up to a diffeomorphism which respects the collars.
The weight of a gluing of two such products is zero, so that a gluing of products is a product.

## Main definitions and results

* `BordismB.flatTorusExtended`: the flat torus with the line of the second winding class.
* `BordismB.CircleChart M`: an extended surface identified with `M × S¹`; there is one for every
  `M` (`BordismB.nonempty_circleChart`).
* `BordismB.CircleChart.bordism a b Y`: the product `Y × S¹` between two of them.
* `BordismB.ExtendedBordismB.IsCircleProduct.exists_diffeomorph`: two products of equivalent
  surfaces are diffeomorphic near the collars.
* `BordismB.ExtendedBordismB.IsCircleProduct.weight_eq_zero_of_isGluing`: a gluing of two products
  has weight zero, and `BordismB.ExtendedBordismB.IsCircleProduct.of_isGluing`: it is a product.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB.CircleWitness Manifold.FlatTorus

noncomputable section

namespace BordismB

/-- The flat torus `ℝ² / ℤ²` with the line of the second winding class, the classes whose period
along the first side of the unit square vanishes: an extended surface. -/
def flatTorusExtended : ExtendedSurface where
  surface := flatTorus
  lagrangian := Submodule.span ℝ {windingClassTwo ℝ}
  isLagrangian := ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
    isLagrangian_periodForm_span_singleton (windingClassTwo_ne_zero ℝ)⟩

/-- An extended surface identified with the product of the closed oriented 1-manifold `M` and the
circle, with its Lagrangian subspace. -/
structure CircleChart (M : ClosedOrientedManifold 1) where
  /-- The extended surface. -/
  surface : ExtendedSurface
  /-- The identification with `M × S¹`. -/
  prod : surface.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle
  /-- It is an identification of products. -/
  isProd : surface.surface.IsCircleProduct surface.lagrangian M prod

namespace CircleChart

/-- The flat torus as the product of the circle with the circle. -/
def flat : CircleChart circle :=
  ⟨flatTorusExtended, circleProd, preserves_circleProd, (ker_map_circleSlice ℝ).symm⟩

/-- The empty surface as the product of the empty 1-manifold with the circle. -/
abbrev empty : CircleChart (ClosedOrientedManifold.empty 1) where
  surface := ExtendedSurface.empty
  prod := emptyProd
  isProd := by
    refine ⟨fun x => isEmptyElim x, ?_⟩
    have := subsingleton_singularCohomology_of_isEmpty ℝ ℝ
      (X := ExtendedSurface.empty.surface.carrier) 1
    ext c
    rw [Subsingleton.elim c 0]
    simp

variable {M N : ClosedOrientedManifold 1}

/-- The disjoint union of two products with the circle. -/
abbrev sum (a : CircleChart M) (b : CircleChart N) : CircleChart (M.sum N) where
  surface := a.surface.sum b.surface
  prod := sumCircleProd a.prod b.prod
  isProd := by
    refine ⟨preserves_sumCircleProd a.isProd.1 b.isProd.1, ?_⟩
    have h := ker_map_slice_sumCircleProd a.prod b.prod
    rw [← a.isProd.2, ← b.isProd.2] at h
    exact h.symm

/-- The first factor may be replaced by a diffeomorphic one. -/
def relabel (a : CircleChart M) (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hσ : M.orientation.Preserves N.orientation σ) : CircleChart N where
  surface := a.surface
  prod := a.prod.trans (Manifold.prodCongrDiffeomorph σ (Diffeomorph.refl (𝓡 1) Circle ∞))
  isProd := ⟨Manifold.Orientation.Preserves.diffeomorph_trans a.isProd.1
    (Manifold.Orientation.Preserves.prodMap hσ
      (Manifold.Orientation.preserves_diffeomorph_refl Surface.circleOrientation)
      (σ.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))),
    a.isProd.2.trans (ker_map_slice_trans_prodCongr a.prod σ).symm⟩

end CircleChart

/-- **Every closed oriented 1-manifold has a product with the circle**: it is a disjoint union of
circles, and the flat torus is the product of one circle with the circle. -/
theorem nonempty_circleChart (M : ClosedOrientedManifold 1) : Nonempty (CircleChart M) := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  exact ClosedOrientedManifold.induction_on_circles (P := fun M => Nonempty (CircleChart M)) circle
    (fun _ _ φ hφ ⟨a⟩ => ⟨a.relabel φ hφ⟩) ⟨CircleChart.empty⟩
    (fun _ ⟨a⟩ => ⟨CircleChart.flat.sum a⟩) M

/-- A chosen product with the circle for every closed oriented 1-manifold. -/
def circleChart (M : ClosedOrientedManifold 1) : CircleChart M :=
  (nonempty_circleChart M).some

namespace CircleChart

variable {M N P : ClosedOrientedManifold 1}

/-- The product `Y × S¹` as an extended bordism between two products with the circle. -/
def bordism (a : CircleChart M) (b : CircleChart N) (Y : BordismB M N) :
    ExtendedBordismB a.surface b.surface where
  toBordismB := prodCircleBordism Y a.prod a.isProd.1 b.prod b.isProd.1
  weight := 0

/-- The extended bordism `bordism a b Y` is the product of `Y` with the circle. -/
theorem isCircleProduct_bordism (a : CircleChart M) (b : CircleChart N) (Y : BordismB M N) :
    (a.bordism b Y).IsCircleProduct Y a.prod b.prod :=
  ⟨rfl, CircleBordism.toProd Y, CircleBordism.preserves_toProd Y,
    ⟨1, one_pos, fun t p _ => toProd_inCollar_prodCircleBordism Y a.prod a.isProd.1 b.prod
      b.isProd.1 t p⟩,
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y a.prod a.isProd.1 b.prod
      b.isProd.1 t q⟩⟩

/-- The cylinder over a product with the circle is the product of the cylinder. -/
theorem isCircleProduct_cylinder (a : CircleChart M) :
    (ExtendedBordismB.cylinder a.surface.surface a.surface.isLagrangian
      a.surface.isLagrangian).IsCircleProduct (BordismB.cylinder M) a.prod a.prod :=
  ⟨rfl, cylinderCircleProd a.prod, preserves_cylinderCircleProd a.isProd.1,
    ⟨1, one_pos, fun t p _ => cylinderCircleProd_inCollar a.prod t p⟩,
    ⟨1, one_pos, fun t q _ => cylinderCircleProd_outCollar a.prod t q⟩⟩

/-- The mapping cylinder of a diffeomorphism which is `σ` times the identity of the circle is the
product of the mapping cylinder of `σ` with the circle. -/
theorem isCircleProduct_mappingCylinder (a : CircleChart M) (b : CircleChart N)
    (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hσ : M.orientation.Preserves N.orientation σ)
    (F : a.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ b.surface.surface.carrier)
    (hF : a.surface.surface.orientation.Preserves b.surface.surface.orientation F)
    (hσF : ∀ p, b.prod (F p) = (σ (a.prod p).1, (a.prod p).2)) :
    (ExtendedBordismB.mappingCylinder F hF).IsCircleProduct
      ((BordismB.cylinder N).relabelIn σ hσ) a.prod b.prod := by
  refine ⟨rfl, cylinderCircleProd b.prod, preserves_cylinderCircleProd b.isProd.1,
    ⟨1, one_pos, fun t p _ => ?_⟩,
    ⟨1, one_pos, fun t q _ => cylinderCircleProd_outCollar b.prod t q⟩⟩
  refine (cylinderCircleProd_inCollar b.prod t (F p)).trans ?_
  rw [hσF]
  rfl

end CircleChart

namespace ExtendedBordismB.IsCircleProduct

variable {M N P : ClosedOrientedManifold 1} {T T' T'' : ExtendedSurface}

/-- Two products with the circle of equivalent surfaces, with the same identifications of the
ends, have one map in every theory: they differ by a diffeomorphism which respects the collars. -/
theorem map_eq {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
    (Z : ExtendedTQFTB V) {W W' : ExtendedBordismB T T'} {Y Y' : BordismB M N}
    {e : T.surface.carrier → M.carrier × Circle} {e' : T'.surface.carrier → N.carrier × Circle}
    (h : W.IsCircleProduct Y e e') (h' : W'.IsCircleProduct Y' e e') (hY : Y.Equiv Y') :
    Z.map W = Z.map W' := by
  obtain ⟨hw, ψ, hψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  obtain ⟨hw', ψ', hψ', ⟨δ, hδ, hin'⟩, ⟨δ', hδ', hout'⟩⟩ := h'
  obtain ⟨φ, hφ, ⟨η, hη, hφin⟩, ⟨η', hη', hφout⟩⟩ := hY
  have hprod : (Y.orientation.prod Surface.circleOrientation).Preserves
      (Y'.orientation.prod Surface.circleOrientation)
      (Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
    Manifold.Orientation.Preserves.prodMap hφ
      (Manifold.Orientation.preserves_diffeomorph_refl Surface.circleOrientation)
      (φ.mdifferentiable (by simp)) ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
  refine Z.map_congr W W'
    ((ψ.trans (Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl (𝓡 1) Circle ∞))).trans ψ'.symm)
    (Manifold.Orientation.Preserves.diffeomorph_trans
      (Manifold.Orientation.Preserves.diffeomorph_trans hψ hprod) hψ'.diffeomorph_symm)
    ⟨min ε (min δ η), lt_min hε (lt_min hδ hη), fun q hq => ?_⟩
    ⟨min ε' (min δ' η'), lt_min hε' (lt_min hδ' hη'), fun q hq => ?_⟩ (hw.trans hw'.symm)
  · have h₂ : q.1.1 0 < δ := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    have h₃ : q.1.1 0 < η := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
    change ψ'.symm (Prod.map φ id (ψ (W.toBordismB.inCollar q))) = _
    refine ψ'.injective ?_
    change ψ' (ψ'.symm _) = ψ' _
    rw [ψ'.apply_symm_apply, hin q.1 q.2 (lt_of_lt_of_le hq (min_le_left _ _)), hin' q.1 q.2 h₂]
    exact Prod.ext (hφin (q.1, (e q.2).1) h₃) rfl
  · have h₂ : q.1.1 0 < δ' := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    have h₃ : q.1.1 0 < η' := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
    change ψ'.symm (Prod.map φ id (ψ (W.toBordismB.outCollar q))) = _
    refine ψ'.injective ?_
    change ψ' (ψ'.symm _) = ψ' _
    rw [ψ'.apply_symm_apply, hout q.1 q.2 (lt_of_lt_of_le hq (min_le_left _ _)),
      hout' q.1 q.2 h₂]
    exact Prod.ext (hφout (q.1, (e' q.2).1) h₃) rfl

/-- The product of two surfaces glued is the gluing of the products: a gluing, of weight zero, of
`Y₁ × S¹` and `Y₂ × S¹` is the product of a gluing of `Y₁` and `Y₂` with the circle. -/
theorem of_isGluing {W₁ : ExtendedBordismB T T'} {W₂ : ExtendedBordismB T' T''}
    {X : ExtendedBordismB T T''} {Y₁ : BordismB M N} {Y₂ : BordismB N P} {Y : BordismB M P}
    {e : T.surface.carrier → M.carrier × Circle}
    {e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    {e'' : T''.surface.carrier → P.carrier × Circle}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    {k₁ : Y₁.carrier → Y.carrier} {k₂ : Y₂.carrier → Y.carrier}
    (h₁ : W₁.IsCircleProduct Y₁ e e') (h₂ : W₂.IsCircleProduct Y₂ e' e'')
    (hX : BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂)
    (hY : BordismB.IsGluing Y₁ Y₂ Y k₁ k₂) (hw : X.weight = 0) :
    X.IsCircleProduct Y e e'' := by
  obtain ⟨-, ψ₁, hψ₁, ⟨ε₁, hε₁, hin₁⟩, hout₁⟩ := h₁
  obtain ⟨-, ψ₂, hψ₂, hin₂, ⟨ε₂, hε₂, hout₂⟩⟩ := h₂
  obtain ⟨ψ, hψ, hl, hr⟩ := hX.exists_diffeomorph_prodCircle hY hψ₁ hψ₂ hout₁ hin₂
  obtain ⟨δ, hδ, hXin⟩ := hX.exists_inCollar
  obtain ⟨δ', hδ', hXout⟩ := hX.exists_outCollar
  obtain ⟨η, hη, hYin⟩ := hY.exists_inCollar
  obtain ⟨η', hη', hYout⟩ := hY.exists_outCollar
  refine ⟨hw, ψ, hψ, ⟨min ε₁ (min δ η), lt_min hε₁ (lt_min hδ hη), fun t p ht => ?_⟩,
    ⟨min ε₂ (min δ' η'), lt_min hε₂ (lt_min hδ' hη'), fun t q ht => ?_⟩⟩
  · have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht₂ : t.1 0 < δ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht₃ : t.1 0 < η := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    rw [← hXin (t, p) ht₂, hl, hin₁ t p ht₁]
    exact Prod.ext (hYin (t, (e p).1) ht₃) rfl
  · have ht₁ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht₂ : t.1 0 < δ' := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht₃ : t.1 0 < η' := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    rw [← hXout (t, q) ht₂, hr, hout₂ t q ht₁]
    exact Prod.ext (hYout (t, (e'' q).1) ht₃) rfl

/-- **A gluing of two products with the circle has weight zero**: the three subspaces of its
Maslov index are invariant under the conjugation of the circle. -/
theorem weight_eq_zero_of_isGluing {W₁ : ExtendedBordismB T T'} {W₂ : ExtendedBordismB T' T''}
    {X : ExtendedBordismB T T''} {Y₁ : BordismB M N} {Y₂ : BordismB N P}
    {e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    {e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    {e'' : T''.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ P.carrier × Circle}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    (hT : T.surface.IsCircleProduct T.lagrangian M e)
    (hT' : T'.surface.IsCircleProduct T'.lagrangian N e')
    (hT'' : T''.surface.IsCircleProduct T''.lagrangian P e'')
    (h₁ : W₁.IsCircleProduct Y₁ e e') (h₂ : W₂.IsCircleProduct Y₂ e' e'')
    (hX : W₁.IsGluing W₂ X j₁ j₂) : X.weight = 0 := by
  obtain ⟨hw₁, ψ₁, -, ⟨ε₁, hε₁, hin₁⟩, ⟨ε₁', hε₁', hout₁⟩⟩ := h₁
  obtain ⟨hw₂, ψ₂, -, ⟨ε₂, hε₂, hin₂⟩, ⟨ε₂', hε₂', hout₂⟩⟩ := h₂
  obtain ⟨-, β, hβ, hw⟩ := hX
  have h0 := maslovIndexB_prodCircle_eq_zero ψ₁ ψ₂ e hT'.1 e''
    (fun p => hin₁ _ p (halfLineMk_zero_lt hε₁)) (fun q => hout₁ _ q (halfLineMk_zero_lt hε₁'))
    (fun p => hin₂ _ p (halfLineMk_zero_lt hε₂)) (fun q => hout₂ _ q (halfLineMk_zero_lt hε₂'))
    (f := ⟨fun x => e.symm (x, 1), e.symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩) (fun _ => rfl)
    (f' := ⟨fun x => e'.symm (x, 1), e'.symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩) (fun _ => rfl)
    (f'' := ⟨fun x => e''.symm (x, 1), e''.symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩) (fun _ => rfl) hβ
  rw [← hT.2, ← hT'.2, ← hT''.2] at h0
  rw [hw, hw₁, hw₂, h0, add_zero, sub_zero]

end ExtendedBordismB.IsCircleProduct

end BordismB
