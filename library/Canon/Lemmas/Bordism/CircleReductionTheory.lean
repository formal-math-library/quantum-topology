/-
The reduction of a theory on extended surfaces along the circle, as a two-dimensional theory.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.OfBraided
import Canon.Lemmas.CategoryTheory.ModuleCatDual

/-!
# The reduction along the circle is a two-dimensional theory

For a theory `Z` on extended surfaces, `M ↦ V (M × S¹)` and `Y ↦ Z (Y × S¹)` form a symmetric
monoidal functor on the category of closed oriented 1-manifolds and classes of surfaces (Atiyah's
axioms for it follow from those of `Z`).  The map of `Y × S¹` depends only on the class of `Y`,
since two such products differ by a diffeomorphism; it composes, since a gluing of products has
weight zero and is a product; it respects disjoint unions and the canonical isomorphisms, since
their mapping cylinders are products.

## Main definitions and results

* `BordismB.ExtendedTQFTB.circleMap Z f a b`: the map of the class `f` times the circle.
* `BordismB.ExtendedTQFTB.circleReductionTQFT Z`: the reduced theory, and
  `BordismB.ExtendedTQFTB.isCircleReduction_circleReductionTQFT`: it is a reduction of `Z`.
* `BordismB.ExtendedTQFTB.IsCircleReduction.nonempty_hom`: two reductions of `Z` have a morphism
  between them.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace ExtendedTQFTB

section Maps

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) {M N P M' N' : ClosedOrientedManifold 1}

/-- The map of the class `f` of surfaces times the circle, between two products with the
circle. -/
def circleMap (f : M ⟶ N) (a : CircleChart M) (b : CircleChart N) :
    V a.surface →ₗ[ℂ] V b.surface :=
  Quotient.lift (fun Y : BordismB M N => Z.map (a.bordism b Y))
    (fun Y Y' h => (a.isCircleProduct_bordism b Y).map_eq Z (a.isCircleProduct_bordism b Y') h) f

/-- Every product of a surface in the class with the circle has that map. -/
theorem circleMap_mk {a : CircleChart M} {b : CircleChart N}
    {W : ExtendedBordismB a.surface b.surface} {Y : BordismB M N}
    (h : W.IsCircleProduct Y a.prod b.prod) : Z.circleMap (Hom.mk Y) a b = Z.map W :=
  (a.isCircleProduct_bordism b Y).map_eq Z h ((equiv_equivalence M N).refl Y)

/-- The class of the cylinder times the circle acts by the identity. -/
theorem circleMap_id (a : CircleChart M) : Z.circleMap (𝟙 M) a a = LinearMap.id :=
  (Z.circleMap_mk a.isCircleProduct_cylinder).trans (Z.map_cylinder a.surface)

/-- The maps of classes times the circle compose. -/
theorem circleMap_comp (f : M ⟶ N) (g : N ⟶ P) (a : CircleChart M) (b : CircleChart N)
    (c : CircleChart P) :
    Z.circleMap g b c ∘ₗ Z.circleMap f a b = Z.circleMap (f ≫ g) a c := by
  obtain ⟨Y₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨Y₂, rfl⟩ := Hom.exists_rep g
  have h₁ := a.isCircleProduct_bordism b Y₁
  have h₂ := b.isCircleProduct_bordism c Y₂
  obtain ⟨β, hβ, -⟩ := b.surface.isLagrangian
  obtain ⟨X₀, j₁, j₂, hX₀⟩ :=
    BordismB.exists_isGluing (a.bordism b Y₁).toBordismB (b.bordism c Y₂).toBordismB
  let X : ExtendedBordismB a.surface c.surface :=
    ⟨X₀, (a.bordism b Y₁).weight + (b.bordism c Y₂).weight -
      β.maslovIndexB ((a.bordism b Y₁).toBordismB.pushLagrangian a.surface.lagrangian)
        b.surface.lagrangian ((b.bordism c Y₂).toBordismB.pullLagrangian c.surface.lagrangian)⟩
  have hX : (a.bordism b Y₁).IsGluing (b.bordism c Y₂) X j₁ j₂ := ⟨hX₀, β, hβ, rfl⟩
  have h := h₁.of_isGluing h₂ hX.1 (isGluing_glue Y₁ Y₂)
    (h₁.weight_eq_zero_of_isGluing a.isProd b.isProd c.isProd h₂ hX)
  have hcomp : ((Hom.mk Y₁ : M ⟶ N) ≫ (Hom.mk Y₂ : N ⟶ P) : M ⟶ P) =
      (Hom.mk (glue Y₁ Y₂) : M ⟶ P) :=
    Hom.mk_comp_mk_eq_of_isGluing (isGluing_glue Y₁ Y₂)
  rw [hcomp, Z.circleMap_mk h, Z.map_gluing _ _ _ _ _ hX]
  rfl

/-- The maps of classes times the circle compose, applied to a vector. -/
theorem circleMap_circleMap (f : M ⟶ N) (g : N ⟶ P) (a : CircleChart M) (b : CircleChart N)
    (c : CircleChart P) (x : V a.surface) :
    Z.circleMap g b c (Z.circleMap f a b x) = Z.circleMap (f ≫ g) a c x :=
  LinearMap.congr_fun (Z.circleMap_comp f g a b c) x

/-- A change of the product with the circle. -/
def circleEquiv (a b : CircleChart M) : V a.surface ≃ₗ[ℂ] V b.surface :=
  LinearEquiv.ofLinearMap (Z.circleMap (𝟙 M) a b) (Z.circleMap (𝟙 M) b a)
    (by rw [Z.circleMap_comp, Category.comp_id, Z.circleMap_id])
    (by rw [Z.circleMap_comp, Category.comp_id, Z.circleMap_id])

/-- The change of the product is the map of the cylinder times the circle. -/
theorem circleEquiv_apply (a b : CircleChart M) (x : V a.surface) :
    Z.circleEquiv a b x = Z.circleMap (𝟙 M) a b x :=
  rfl

/-- The maps of classes times the circle are natural for disjoint unions. -/
theorem circleMap_tensor (f : M ⟶ N) (g : M' ⟶ N') (a : CircleChart M) (b : CircleChart N)
    (a' : CircleChart M') (b' : CircleChart N') (x : V a.surface) (y : V a'.surface) :
    Z.tensor b.surface b'.surface (Z.circleMap f a b x ⊗ₜ[ℂ] Z.circleMap g a' b' y) =
      Z.circleMap (Hom.tensor f g) (a.sum a') (b.sum b')
        (Z.tensor a.surface a'.surface (x ⊗ₜ[ℂ] y)) := by
  obtain ⟨Y, rfl⟩ := Hom.exists_rep f
  obtain ⟨Y', rfl⟩ := Hom.exists_rep g
  have hsum : ((a.bordism b Y).sum (a'.bordism b' Y')).IsCircleProduct (Y.sum Y')
      (a.sum a').prod (b.sum b').prod := by
    obtain ⟨hw, ψ, hψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := a.isCircleProduct_bordism b Y
    obtain ⟨hw₂, ψ₂, hψ₂, ⟨ε₂, hε₂, hin₂⟩, ⟨ε₂', hε₂', hout₂⟩⟩ :=
      a'.isCircleProduct_bordism b' Y'
    refine ⟨?_, sumCircleMap ψ ψ₂, preserves_sumCircleMap hψ hψ₂,
      ⟨min ε ε₂, lt_min hε hε₂, ?_⟩, ⟨min ε' ε₂', lt_min hε' hε₂', ?_⟩⟩
    · show (a.bordism b Y).weight + (a'.bordism b' Y').weight = 0
      rw [hw, hw₂, add_zero]
    · rintro t (p | p) ht
      · exact congrArg (fun x : Y.carrier × Circle => ((Sum.inl x.1 : Y.carrier ⊕ Y'.carrier), x.2))
          (hin t p (lt_of_lt_of_le ht (min_le_left _ _)))
      · exact congrArg (fun x : Y'.carrier × Circle =>
          ((Sum.inr x.1 : Y.carrier ⊕ Y'.carrier), x.2))
          (hin₂ t p (lt_of_lt_of_le ht (min_le_right _ _)))
    · rintro t (q | q) ht
      · exact congrArg (fun x : Y.carrier × Circle => ((Sum.inl x.1 : Y.carrier ⊕ Y'.carrier), x.2))
          (hout t q (lt_of_lt_of_le ht (min_le_left _ _)))
      · exact congrArg (fun x : Y'.carrier × Circle =>
          ((Sum.inr x.1 : Y.carrier ⊕ Y'.carrier), x.2))
          (hout₂ t q (lt_of_lt_of_le ht (min_le_right _ _)))
  rw [Z.circleMap_mk (a.isCircleProduct_bordism b Y),
    Z.circleMap_mk (a'.isCircleProduct_bordism b' Y'), Hom.mk_tensor_mk, Z.circleMap_mk hsum]
  exact (Z.map_sum (a.bordism b Y) (a'.bordism b' Y') x y).symm

/-- The class of a diffeomorphism times the circle acts by the mapping cylinder of the product
diffeomorphism. -/
theorem circleMap_ofDiffeo (a : CircleChart M) (b : CircleChart N)
    (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hσ : M.orientation.Preserves N.orientation σ)
    (F : a.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ b.surface.surface.carrier)
    (hF : a.surface.surface.orientation.Preserves b.surface.surface.orientation F)
    (hσF : ∀ p, b.prod (F p) = (σ (a.prod p).1, (a.prod p).2)) :
    Z.circleMap (Hom.ofDiffeo σ hσ) a b = Z.map (ExtendedBordismB.mappingCylinder F hF) := by
  have h : Hom.ofDiffeo σ hσ = Hom.mk ((BordismB.cylinder N).relabelIn σ hσ) :=
    Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder σ hσ)
  rw [h]
  exact Z.circleMap_mk (a.isCircleProduct_mappingCylinder b σ hσ F hF hσF)

end Maps

section Coherence

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) {M N P M' N' X Y W : ClosedOrientedManifold 1}

/-- The comparison `V a ⊗ V b → V c` for a product `c` of `M ⊔ N` with the circle. -/
def circleTensor (a : CircleChart M) (b : CircleChart N) (c : CircleChart (M.sum N)) :
    V a.surface ⊗[ℂ] V b.surface ≃ₗ[ℂ] V c.surface :=
  Z.tensor a.surface b.surface ≪≫ₗ Z.circleEquiv (a.sum b) c

/-- The comparison of products with the circle, on a pure tensor. -/
theorem circleTensor_tmul (a : CircleChart M) (b : CircleChart N) (c : CircleChart (M.sum N))
    (x : V a.surface) (y : V b.surface) :
    Z.circleTensor a b c (x ⊗ₜ[ℂ] y) =
      Z.circleMap (𝟙 (M.sum N)) (a.sum b) c (Z.tensor a.surface b.surface (x ⊗ₜ[ℂ] y)) :=
  rfl

/-- The disjoint union of two identities is the identity. -/
theorem tensor_id_id (M N : ClosedOrientedManifold 1) : Hom.tensor (𝟙 M) (𝟙 N) = 𝟙 (M.sum N) :=
  Hom.id_tensor_id M N

/-- The comparisons are natural in both variables. -/
theorem circleTensor_circleMap (f : M ⟶ N) (g : M' ⟶ N') (a : CircleChart M) (b : CircleChart N)
    (a' : CircleChart M') (b' : CircleChart N') (c : CircleChart (M.sum M'))
    (d : CircleChart (N.sum N')) (x : V a.surface) (y : V a'.surface) :
    Z.circleTensor b b' d (Z.circleMap f a b x ⊗ₜ[ℂ] Z.circleMap g a' b' y) =
      Z.circleMap (Hom.tensor f g) c d (Z.circleTensor a a' c (x ⊗ₜ[ℂ] y)) := by
  rw [circleTensor_tmul, circleTensor_tmul, circleMap_tensor, circleMap_circleMap,
    circleMap_circleMap, Category.comp_id, Category.id_comp]

/-- The identity times the circle fixes every vector. -/
theorem circleMap_id_apply (a : CircleChart M) (x : V a.surface) :
    Z.circleMap (𝟙 M) a a x = x :=
  LinearMap.congr_fun (Z.circleMap_id a) x

/-- The comparisons are natural in the first variable. -/
theorem circleTensor_circleMap_left (f : M ⟶ N) (a : CircleChart M) (b : CircleChart N)
    (r : CircleChart X) (c : CircleChart (M.sum X)) (d : CircleChart (N.sum X)) (x : V a.surface)
    (y : V r.surface) :
    Z.circleTensor b r d (Z.circleMap f a b x ⊗ₜ[ℂ] y) =
      Z.circleMap (Hom.tensor f (𝟙 X)) c d (Z.circleTensor a r c (x ⊗ₜ[ℂ] y)) := by
  rw [← Z.circleTensor_circleMap f (𝟙 X) a b r r c d, circleMap_id_apply]

/-- The comparisons are natural in the second variable. -/
theorem circleTensor_circleMap_right (f : M ⟶ N) (r : CircleChart X) (a : CircleChart M)
    (b : CircleChart N) (c : CircleChart (X.sum M)) (d : CircleChart (X.sum N)) (x : V r.surface)
    (y : V a.surface) :
    Z.circleTensor r b d (x ⊗ₜ[ℂ] Z.circleMap f a b y) =
      Z.circleMap (Hom.tensor (𝟙 X) f) c d (Z.circleTensor r a c (x ⊗ₜ[ℂ] y)) := by
  rw [← Z.circleTensor_circleMap (𝟙 X) f r r a b c d, circleMap_id_apply]

/-- The comparisons are compatible with the associators. -/
theorem circleTensor_assoc (a : CircleChart X) (b : CircleChart Y) (r : CircleChart W)
    (ab : CircleChart (X.sum Y)) (br : CircleChart (Y.sum W))
    (c : CircleChart ((X.sum Y).sum W)) (d : CircleChart (X.sum (Y.sum W)))
    (x : V a.surface) (y : V b.surface) (z : V r.surface) :
    Z.circleMap (Hom.ofDiffeo (sumAssoc X Y W) (preserves_sumAssoc X Y W)) c d
        (Z.circleTensor ab r c (Z.circleTensor a b ab (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      Z.circleTensor a br d (x ⊗ₜ[ℂ] Z.circleTensor b r br (y ⊗ₜ[ℂ] z)) := by
  have hα := Z.circleMap_ofDiffeo ((a.sum b).sum r) (a.sum (b.sum r)) (sumAssoc X Y W)
    (preserves_sumAssoc X Y W) (sumAssoc a.surface.surface b.surface.surface r.surface.surface)
    (preserves_sumAssoc _ _ _) (by rintro ((p | p) | p) <;> rfl)
  rw [circleTensor_tmul Z a b ab, circleTensor_tmul Z b r br,
    Z.circleTensor_circleMap_left (𝟙 _) (a.sum b) ab r ((a.sum b).sum r) c,
    Z.circleTensor_circleMap_right (𝟙 _) a (b.sum r) br (a.sum (b.sum r)) d,
    circleTensor_tmul Z (a.sum b) r ((a.sum b).sum r),
    circleTensor_tmul Z a (b.sum r) (a.sum (b.sum r)), circleMap_id_apply, circleMap_id_apply]
  refine Eq.trans ?_ (congrArg _ (Z.map_associator a.surface b.surface r.surface x y z))
  rw [← hα, circleMap_circleMap]
  refine Eq.trans ?_ (Z.circleMap_circleMap _ _ _ _ _ _).symm
  rw [tensor_id_id, tensor_id_id, Category.id_comp, Category.comp_id]

/-- The comparisons are compatible with the left unitors. -/
theorem circleTensor_left_unit (r : CircleChart X)
    (o : CircleChart (ClosedOrientedManifold.empty 1))
    (c : CircleChart ((ClosedOrientedManifold.empty 1).sum X)) (t : ℂ) (x : V r.surface) :
    Z.circleMap (Hom.ofDiffeo (emptySum X) (preserves_emptySum X)) c r
        (Z.circleTensor o r c
          (Z.circleMap (𝟙 _) CircleChart.empty o (Z.unit.symm t) ⊗ₜ[ℂ] x)) = t • x := by
  have hl := Z.circleMap_ofDiffeo (CircleChart.empty.sum r) r (emptySum X) (preserves_emptySum X)
    (emptySum r.surface.surface) (preserves_emptySum _) (by
      rintro (p | p)
      · exact (IsEmpty.false (α := ExtendedSurface.empty.surface.carrier) p).elim
      · rfl)
  have h : Z.circleMap (Hom.ofDiffeo (emptySum X) (preserves_emptySum X))
      (CircleChart.empty.sum r) r
        (Z.tensor CircleChart.empty.surface r.surface (Z.unit.symm t ⊗ₜ[ℂ] x)) = t • x := by
    rw [hl]
    refine (Z.map_leftUnitor r.surface (Z.unit.symm t) x).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  rw [Z.circleTensor_circleMap_left (𝟙 _) CircleChart.empty o r (CircleChart.empty.sum r) c,
    circleTensor_tmul, circleMap_id_apply, circleMap_circleMap]
  rw [tensor_id_id, Category.id_comp]
  exact h

/-- The comparisons are compatible with the right unitors. -/
theorem circleTensor_right_unit (r : CircleChart X)
    (o : CircleChart (ClosedOrientedManifold.empty 1))
    (c : CircleChart (X.sum (ClosedOrientedManifold.empty 1))) (t : ℂ) (x : V r.surface) :
    Z.circleMap (Hom.ofDiffeo (sumEmpty X) (preserves_sumEmpty X)) c r
        (Z.circleTensor r o c
          (x ⊗ₜ[ℂ] Z.circleMap (𝟙 _) CircleChart.empty o (Z.unit.symm t))) = t • x := by
  have hr := Z.circleMap_ofDiffeo (r.sum CircleChart.empty) r (sumEmpty X) (preserves_sumEmpty X)
    (sumEmpty r.surface.surface) (preserves_sumEmpty _) (by
      rintro (p | p)
      · rfl
      · exact (IsEmpty.false (α := ExtendedSurface.empty.surface.carrier) p).elim)
  have h : Z.circleMap (Hom.ofDiffeo (sumEmpty X) (preserves_sumEmpty X))
      (r.sum CircleChart.empty) r
        (Z.tensor r.surface CircleChart.empty.surface (x ⊗ₜ[ℂ] Z.unit.symm t)) = t • x := by
    rw [hr]
    refine (Z.map_rightUnitor r.surface x (Z.unit.symm t)).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  rw [Z.circleTensor_circleMap_right (𝟙 _) r CircleChart.empty o (r.sum CircleChart.empty) c,
    circleTensor_tmul, circleMap_id_apply, circleMap_circleMap]
  rw [tensor_id_id, Category.id_comp]
  exact h

/-- The comparisons are compatible with the symmetries. -/
theorem circleTensor_comm (a : CircleChart M) (b : CircleChart N) (c : CircleChart (M.sum N))
    (d : CircleChart (N.sum M)) (x : V a.surface) (y : V b.surface) :
    Z.circleMap (Hom.ofDiffeo (sumComm M N) (preserves_sumComm M N)) c d
        (Z.circleTensor a b c (x ⊗ₜ[ℂ] y)) = Z.circleTensor b a d (y ⊗ₜ[ℂ] x) := by
  have hb := Z.circleMap_ofDiffeo (a.sum b) (b.sum a) (sumComm M N) (preserves_sumComm M N)
    (sumComm a.surface.surface b.surface.surface) (preserves_sumComm _ _)
    (by rintro (p | p) <;> rfl)
  rw [circleTensor_tmul, circleTensor_tmul, circleMap_circleMap, Category.id_comp]
  refine Eq.trans ?_ (congrArg _ (Z.map_braiding a.surface b.surface x y))
  rw [← hb]
  refine Eq.trans ?_ (Z.circleMap_circleMap _ _ _ _ _ _).symm
  rw [Category.comp_id]

end Coherence

section Theory

variable {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V)

/-- The functor `M ↦ V (M × S¹)`, `Y ↦ Z (Y × S¹)`, on the chosen products. -/
def circleFunctor : ClosedOrientedManifold 1 ⥤ ModuleCat.{0} ℂ where
  obj M := ModuleCat.of ℂ (V (circleChart M).surface)
  map {M N} f := ModuleCat.ofHom (Z.circleMap f (circleChart M) (circleChart N))
  map_id M := by rw [Z.circleMap_id]; rfl
  map_comp f g := by
    rw [← Z.circleMap_comp f g _ (circleChart _) _]
    rfl

/-- The monoidal structure of the reduced theory. -/
def circleCore : (Z.circleFunctor).CoreMonoidal where
  εIso := (Z.unit.symm ≪≫ₗ Z.circleEquiv CircleChart.empty
    (circleChart (ClosedOrientedManifold.empty 1))).toModuleIso
  μIso M N :=
    (Z.circleTensor (circleChart M) (circleChart N) (circleChart (M.sum N))).toModuleIso
  μIso_hom_natural_left {M N} f X :=
    ModuleCat.hom_ext (TensorProduct.ext' fun x y => Z.circleTensor_circleMap_left f
      (circleChart M) (circleChart N) (circleChart X) (circleChart (M.sum X))
      (circleChart (N.sum X)) x y)
  μIso_hom_natural_right {M N} X f :=
    ModuleCat.hom_ext (TensorProduct.ext' fun x y => Z.circleTensor_circleMap_right f
      (circleChart X) (circleChart M) (circleChart N) (circleChart (X.sum M))
      (circleChart (X.sum N)) x y)
  associativity X Y W :=
    ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => Z.circleTensor_assoc
      (circleChart X) (circleChart Y) (circleChart W) (circleChart (X.sum Y))
      (circleChart (Y.sum W)) (circleChart ((X.sum Y).sum W)) (circleChart (X.sum (Y.sum W)))
      x y z)
  left_unitality X :=
    ModuleCat.hom_ext (TensorProduct.ext' fun t x => (Z.circleTensor_left_unit (circleChart X)
      (circleChart (ClosedOrientedManifold.empty 1))
      (circleChart ((ClosedOrientedManifold.empty 1).sum X)) t x).symm)
  right_unitality X :=
    ModuleCat.hom_ext (TensorProduct.ext' fun x t => (Z.circleTensor_right_unit (circleChart X)
      (circleChart (ClosedOrientedManifold.empty 1))
      (circleChart (X.sum (ClosedOrientedManifold.empty 1))) t x).symm)

/-- **The reduction of `Z` along the circle**, the two-dimensional theory `M ↦ V (M × S¹)`,
`Y ↦ Z (Y × S¹)`. -/
def circleReductionTQFT : TQFT 1 (ModuleCat.{0} ℂ) :=
  .ofBraided Z.circleFunctor
    { Z.circleCore.toMonoidal with
      braided := fun M N => ModuleCat.hom_ext (TensorProduct.ext' fun x y => Z.circleTensor_comm
        (circleChart M) (circleChart N) (circleChart (M.sum N)) (circleChart (N.sum M)) x y) }

/-- **The reduced theory is a reduction of `Z`**: the identifications are the changes of the
product with the circle. -/
theorem isCircleReduction_circleReductionTQFT : Z.IsCircleReduction Z.circleReductionTQFT := by
  refine ⟨fun M T e h => Z.circleEquiv (circleChart M) ⟨T, e, h⟩, ?_, ?_⟩
  · intro M N T T' e e' h h' Y W hW
    have key : ∀ x : V (circleChart M).surface,
        Z.map W (Z.circleMap (𝟙 M) (circleChart M) ⟨T, e, h⟩ x) =
          Z.circleMap (𝟙 N) (circleChart N) ⟨T', e', h'⟩
            (Z.circleMap (Hom.mk Y : M ⟶ N) (circleChart M) (circleChart N) x) := by
      intro x
      rw [← Z.circleMap_mk (a := ⟨T, e, h⟩) (b := ⟨T', e', h'⟩) hW]
      refine (Z.circleMap_circleMap _ _ _ _ _ _).trans ?_
      rw [Z.circleMap_circleMap, Category.comp_id]
      exact congrArg (fun f : M ⟶ N => Z.circleMap f _ _ x)
          (Category.id_comp (show M ⟶ N from Hom.mk Y))
    exact LinearMap.ext key
  · intro M N T T' e e' e'' h h' h'' hl hr
    have he : e'' = sumCircleProd e e' := Diffeomorph.ext fun p => by
      rcases p with p | p
      · exact hl p
      · exact hr p
    subst he
    have key : ∀ (x : V (circleChart M).surface) (y : V (circleChart N).surface),
        Z.circleMap (𝟙 (M.sum N)) (circleChart (M.sum N))
            ((⟨T, e, h⟩ : CircleChart M).sum ⟨T', e', h'⟩)
            (Z.circleTensor (circleChart M) (circleChart N) (circleChart (M.sum N))
              (x ⊗ₜ[ℂ] y)) =
          Z.tensor T T' (Z.circleMap (𝟙 M) (circleChart M) ⟨T, e, h⟩ x ⊗ₜ[ℂ]
            Z.circleMap (𝟙 N) (circleChart N) ⟨T', e', h'⟩ y) := by
      intro x y
      rw [circleTensor_tmul, circleMap_circleMap, Category.comp_id,
        Z.circleMap_tensor (𝟙 M) (𝟙 N) (circleChart M) ⟨T, e, h⟩ (circleChart N) ⟨T', e', h'⟩,
        tensor_id_id]
    exact TensorProduct.ext' key

end Theory

section Uniqueness

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  {Z : ExtendedTQFTB V} {R R' : TQFT 1 (ModuleCat.{0} ℂ)}

open Functor.LaxMonoidal in
/-- **The reduction is unique**: between two reductions of `Z` there is a morphism of theories,
through the state spaces of the products with the circle. -/
theorem IsCircleReduction.nonempty_hom (h : Z.IsCircleReduction R) (h' : Z.IsCircleReduction R') :
    Nonempty (R ⟶ R') := by
  obtain ⟨ι, hnat, hmon⟩ := h
  obtain ⟨ι', hnat', hmon'⟩ := h'
  let η : ∀ M, R.obj M ≃ₗ[ℂ] R'.obj M := fun M =>
    ι M _ _ (circleChart M).isProd ≪≫ₗ (ι' M _ _ (circleChart M).isProd).symm
  have hι : ∀ (M N : ClosedOrientedManifold 1) (Y : BordismB M N) (a : CircleChart M)
      (b : CircleChart N) (x : R.obj M),
      Z.circleMap (Hom.mk Y : M ⟶ N) a b (ι M _ _ a.isProd x) =
        ι N _ _ b.isProd ((R.map (Hom.mk Y : M ⟶ N)).hom x) := by
    intro M N Y a b x
    rw [Z.circleMap_mk (a.isCircleProduct_bordism b Y)]
    exact LinearMap.congr_fun
      (hnat M N _ _ a.prod b.prod a.isProd b.isProd Y _ (a.isCircleProduct_bordism b Y)) x
  have hι' : ∀ (M N : ClosedOrientedManifold 1) (Y : BordismB M N) (a : CircleChart M)
      (b : CircleChart N) (x : R'.obj M),
      Z.circleMap (Hom.mk Y : M ⟶ N) a b (ι' M _ _ a.isProd x) =
        ι' N _ _ b.isProd ((R'.map (Hom.mk Y : M ⟶ N)).hom x) := by
    intro M N Y a b x
    rw [Z.circleMap_mk (a.isCircleProduct_bordism b Y)]
    exact LinearMap.congr_fun
      (hnat' M N _ _ a.prod b.prod a.isProd b.isProd Y _ (a.isCircleProduct_bordism b Y)) x
  have hη : ∀ (M : ClosedOrientedManifold 1) (a : CircleChart M) (x : R.obj M),
      ι' M _ _ a.isProd (η M x) = ι M _ _ a.isProd x := by
    intro M a x
    have h1 : Z.circleMap (𝟙 M) (circleChart M) a (ι M _ _ (circleChart M).isProd x) =
        ι M _ _ a.isProd ((R.map (𝟙 M)).hom x) :=
      hι M M (BordismB.cylinder M) (circleChart M) a x
    have h2 : Z.circleMap (𝟙 M) (circleChart M) a (ι' M _ _ (circleChart M).isProd (η M x)) =
        ι' M _ _ a.isProd ((R'.map (𝟙 M)).hom (η M x)) :=
      hι' M M (BordismB.cylinder M) (circleChart M) a (η M x)
    rw [R'.map_id] at h2
    rw [R.map_id] at h1
    refine h2.symm.trans (Eq.trans ?_ h1)
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _)
  have hnatη : ∀ (M N : ClosedOrientedManifold 1) (Y : BordismB M N) (x : R.obj M),
      η N ((R.map (Hom.mk Y : M ⟶ N)).hom x) = (R'.map (Hom.mk Y : M ⟶ N)).hom (η M x) := by
    intro M N Y x
    refine (ι' N _ _ (circleChart N).isProd).injective ?_
    rw [hη, ← hι M N Y (circleChart M) (circleChart N), ← hι' M N Y (circleChart M) (circleChart N),
      hη]
  have hμ : ∀ (M N : ClosedOrientedManifold 1) (x : R.obj M) (y : R.obj N),
      η (M.sum N) ((μ R.toFunctor M N).hom (x ⊗ₜ[ℂ] y)) =
        (μ R'.toFunctor M N).hom (η M x ⊗ₜ[ℂ] η N y) := by
    intro M N x y
    let a := circleChart M
    let b := circleChart N
    refine (ι' (M.sum N) _ _ (a.sum b).isProd).injective ?_
    have h1 := LinearMap.congr_fun (hmon M N _ _ a.prod b.prod (a.sum b).prod a.isProd b.isProd
      (a.sum b).isProd (fun _ => rfl) (fun _ => rfl)) (x ⊗ₜ[ℂ] y)
    have h2 := LinearMap.congr_fun (hmon' M N _ _ a.prod b.prod (a.sum b).prod a.isProd b.isProd
      (a.sum b).isProd (fun _ => rfl) (fun _ => rfl)) (η M x ⊗ₜ[ℂ] η N y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    rw [hη, h1]
    refine Eq.trans ?_ h2.symm
    show Z.tensor a.surface b.surface (ι M _ _ a.isProd x ⊗ₜ[ℂ] ι N _ _ b.isProd y) =
      Z.tensor a.surface b.surface (ι' M _ _ a.isProd (η M x) ⊗ₜ[ℂ] ι' N _ _ b.isProd (η N y))
    rw [hη M a, hη N b]
  have hε : η (ClosedOrientedManifold.empty 1) ((ε R.toFunctor).hom (1 : ℂ)) =
      (ε R'.toFunctor).hom (1 : ℂ) := by
    let X := ClosedOrientedManifold.empty 1
    let u := η X ((ε R.toFunctor).hom (1 : ℂ))
    have hunit : ∀ (S : TQFT 1 (ModuleCat.{0} ℂ)) (v : S.obj X),
        (S.map (λ_ X).hom).hom ((μ S.toFunctor X X).hom ((ε S.toFunctor).hom (1 : ℂ) ⊗ₜ[ℂ] v)) =
          v := by
      intro S v
      have h := congrArg (fun f => f.hom ((1 : ℂ) ⊗ₜ[ℂ] v))
        (Functor.LaxMonoidal.left_unitality S.toFunctor X)
      exact h.symm.trans (one_smul ℂ v)
    obtain ⟨Y, hY⟩ := Hom.exists_rep ((λ_ X).hom)
    have hu : (R'.map (λ_ X).hom).hom ((μ R'.toFunctor X X).hom (u ⊗ₜ[ℂ] u)) = u := by
      rw [← hμ, ← hY]
      refine (hnatη _ _ Y _).symm.trans ?_
      rw [hY]
      exact congrArg _ (hunit R _)
    have hεiso : IsIso (ε R'.toFunctor) := R'.isIso_ε
    obtain ⟨c, hc⟩ := (asIso (ε R'.toFunctor)).toLinearEquiv.surjective u
    have hc' : u = c • (ε R'.toFunctor).hom (1 : ℂ) := by
      rw [← hc]
      refine Eq.trans ?_ (map_smul (ε R'.toFunctor).hom c (1 : ℂ))
      exact congrArg _ (mul_one c).symm
    have hsq : c • u = u := by
      refine Eq.trans ?_ hu
      refine Eq.trans ?_ (congrArg (fun w : R'.obj X => (R'.map (λ_ X).hom).hom
        ((μ R'.toFunctor X X).hom (w ⊗ₜ[ℂ] u))) hc').symm
      exact ((congrArg (c • ·) (hunit R' u)).symm.trans ((congrArg _
        (map_smul (μ R'.toFunctor X X).hom c _)).trans
          (map_smul (R'.map (λ_ X).hom).hom c _)).symm).trans rfl
    have hu0 : u ≠ 0 := by
      intro h0
      have h1 : (asIso (ε R.toFunctor)).toLinearEquiv (1 : ℂ) = 0 := (η X).map_eq_zero_iff.1 h0
      exact one_ne_zero (α := ℂ) ((LinearEquiv.map_eq_zero_iff _).1 h1)
    have hc1 : c = 1 := smul_left_injective ℂ hu0 (hsq.trans (one_smul ℂ u).symm)
    exact hc'.trans (by rw [hc1, one_smul])
  let τ : R.toFunctor ⟶ R'.toFunctor :=
    { app := fun M => ModuleCat.ofHom (η M).toLinearMap
      naturality := fun M N f => by
        obtain ⟨Y, rfl⟩ := Hom.exists_rep f
        exact ModuleCat.hom_ext (LinearMap.ext fun x => hnatη M N Y x) }
  have hτ : NatTrans.IsMonoidal τ :=
    { unit := ModuleCat.hom_ext (LinearMap.ext_ring hε)
      tensor := fun M N => ModuleCat.hom_ext (TensorProduct.ext' fun x y => hμ M N x y) }
  exact ⟨InducedCategory.homMk ⟨τ, hτ⟩⟩

end Uniqueness

end ExtendedTQFTB

end BordismB
