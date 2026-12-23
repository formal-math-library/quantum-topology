/-
The value of a field theory on the complement of the tube about a sphere.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereComplement
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereNeck
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveAlgebra
import Canon.Lemmas.Bordism.CircleClass
import Canon.Lemmas.Bordism.CircleDomain
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The complement of the tube about a sphere, in a field theory

Let two 3-dimensional bordisms `V` and `U` form the closed manifold `K` with the sphere as neck.
The value of a theory on the complement of the tube about this sphere in `K × S¹` is the product of
`V × S¹` in the sphere algebra, followed by `U × S¹`.  It is symmetric in the two sides, since the
circle may be turned about.

## Main definitions

* `RefinedNotions.outCircle he V`, `RefinedNotions.inCircle he U`: the products with the circle.

## Main results

* `RefinedNotions.exists_complement`: the value on the complement of the tube.
* `RefinedNotions.complement_comm`: its symmetry.
-/

open Set Function CategoryTheory MonoidalCategory Functor.LaxMonoidal BordismB
  BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace RefinedNotions

/-- A drawn bordism times the circle is drawn over the product. -/
theorem isDrawn_prodCircle {m : ℕ} {M N : ClosedOrientedManifold m}
    {S S' : ClosedOrientedManifold (m + 1)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
    {V : BordismB M N} {Q : Set X} {a : M.carrier → X} {b : N.carrier → X}
    (h : IsDrawn o V Q a b) (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle)
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    IsDrawn (I := I.prod (𝓡 1)) (o.prod Surface.circleOrientation)
      (prodCircleBordism V e he e' he') (Q ×ˢ univ) (fun x => (a (e x).1, (e x).2))
      fun y => (b (e' y).1, (e' y).2) := by
  obtain ⟨ι, hι, rfl, ha, hb⟩ := h
  exact ⟨circleInclusion V ι, hι.prodCircle e he e' he', range_circleInclusion,
    fun x => (circleInclusion_inEnd e he e' he' x).trans (congrArg (·, (e x).2) (ha _)),
    fun y => (circleInclusion_outEnd e he e' he' y).trans (congrArg (·, (e' y).2) (hb _))⟩

variable {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) {Y K : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- The product with the circle of a bordism from the empty surface to the sphere. -/
def outCircle (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (V : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)) :
    BordismB (ClosedOrientedManifold.empty 3) Y :=
  prodCircleBordism V (emptyCircleProd 2) (fun x => isEmptyElim x) e he

/-- The product with the circle of a bordism from the sphere to the empty surface. -/
def inCircle (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (U : BordismB (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.empty 2)) :
    BordismB Y (ClosedOrientedManifold.empty 3) :=
  prodCircleBordism U e he (emptyCircleProd 2) fun x => isEmptyElim x

/-- **The value of the complement of a tube.** -/
theorem exists_complement (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hP : IsSphereTimesPants P e ι)
    {V : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)}
    {U : BordismB (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.empty 2)}
    {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}
    (h : IsNeck (N := ClosedOrientedManifold.sphere 2) K β V U) {δ : ℝ} (hδ : |δ| = 1) :
    ∃ (C : BordismB Y (ClosedOrientedManifold.empty 3))
      (b : (ClosedOrientedManifold.empty 3).carrier → K.carrier × Circle),
      IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) C
        (sphereTube β '' {q | ‖q.2‖ < 1})ᶜ
        (fun y => sphereTube β ((e y).1, δ • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) b ∧
      ∀ v : Z.obj Y, (Z.map (Hom.mk C : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom v =
        (Z.map (Hom.mk (inCircle he U) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
          (product Z (Hom.mk P : Y ⊗ Y ⟶ Y)
            (vector Z (Hom.mk (outCircle he V) : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)) v) := by
  obtain ⟨hβ, S, T, a, b, hV, hU, hS, hT, hd, hcov⟩ := h
  have hβ' : IsSphereBand K β := hβ
  have hf := Manifold.Orientation.Preserves.diffeomorph_symm
    (ClosedOrientedManifold.preserves_emptySum Y)
  obtain ⟨D, hD, hDd⟩ := exists_comp_legs hβ' he hS hP hδ (A := outCircle he V)
    (isDrawn_prodCircle hV (emptyCircleProd 2) (fun x => isEmptyElim x) e he) hf
  obtain ⟨C, hC, hCd⟩ := exists_comp_ring hβ' he hS hT hd hcov hDd (B := inCircle he U)
    (isDrawn_prodCircle hU e he (emptyCircleProd 2) fun x => isEmptyElim x)
  refine ⟨C, _, hCd, fun v => ?_⟩
  rw [← hC, ← hD]
  refine (map_comp_apply Z _ _ v).trans (congrArg _ ((map_comp_apply Z _ _ v).trans
    (congrArg _ ?_)))
  exact TQFT.map_mk_sum_cylinder_apply Z (outCircle he V) hf v

/-- Conjugation of the circle, over a closed manifold with the opposite orientation. -/
def turn (K : ClosedOrientedManifold 3) : K.reverse.carrier × Circle → K.carrier × Circle :=
  Prod.map id Inv.inv

/-- Conjugation of the circle preserves orientation over the opposite orientation. -/
theorem turn_spec (K : ClosedOrientedManifold 3) (q : K.reverse.carrier × Circle) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ (turn K) q ∧
      (K.reverse.orientation.prod Surface.circleOrientation).PreservesAt
        (K.orientation.prod Surface.circleOrientation) (turn K) q := by
  let g : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    Diffeomorph.mk (_root_.Equiv.inv Circle) (contMDiff_inv (𝓡 1) ∞) (contMDiff_inv (𝓡 1) ∞)
  have hK : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : K.reverse.carrier → K.carrier) :=
    (Diffeomorph.refl (𝓡 3) K.carrier ∞).isLocalDiffeomorph
  refine ⟨IsLocalDiffeomorphAt.prodMap (hK q.1) (g.isLocalDiffeomorph q.2), ?_⟩
  have h1 : K.reverse.orientation.prod Surface.circleOrientation =
      K.orientation.prod (-Surface.circleOrientation) :=
    (Manifold.Orientation.neg_prod _ _).trans (Manifold.Orientation.prod_neg _ _).symm
  show Manifold.Orientation.PreservesAt (K.reverse.orientation.prod Surface.circleOrientation) _ _ _
  rw [h1]
  exact Manifold.Orientation.PreservesAt.prodMap (K.orientation.preservesAt_id q.1)
    (Manifold.Orientation.preservesAt_neg_left_iff.2 (Surface.reverses_circleOrientation_inv q.2))
    mdifferentiableAt_id (g.contMDiff.mdifferentiableAt (by simp))

/-- **The numbers of the complement are symmetric in its two sides.** -/
theorem complement_comm (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hP : IsSphereTimesPants P e ι)
    (V V' : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
    (v : Z.obj Y) :
    (Z.map (Hom.mk (inCircle he V'.reverse) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
        (product Z (Hom.mk P : Y ⊗ Y ⟶ Y)
          (vector Z (Hom.mk (outCircle he V) : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)) v) =
      (Z.map (Hom.mk (inCircle he V.reverse) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
        (product Z (Hom.mk P : Y ⊗ Y ⟶ Y)
          (vector Z (Hom.mk (outCircle he V') : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)) v) := by
  have : Nonempty (ClosedOrientedManifold.sphere 2).carrier :=
    (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 3)) (x := 0)).2 zero_le_one
      |>.to_subtype
  obtain ⟨K, β, h⟩ := exists_isNeck V V'.reverse
  obtain ⟨C, b, hC, hv⟩ := exists_complement Z he hP h (δ := 1) abs_one
  obtain ⟨C', b', hC', hv'⟩ := exists_complement Z he hP h.reverse (δ := -1) (by norm_num)
  rw [← hv, ← hv']
  refine congrArg (fun f : Y ⟶ 𝟙_ (ClosedOrientedManifold 3) => (Z.map f).hom v) ?_
  have ht : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      turn K (sphereTube (K := K.reverse) (fun p => β (-p.1, p.2)) q) =
        sphereTube β (q.1, -q.2) := fun q => Prod.ext rfl (Circle.exp_neg _).symm
  refine hC.mk_eq_mk ((hC'.map (F := turn K) isOpen_univ (subset_univ _)
    (injective_id.prodMap inv_injective).injOn fun q _ => turn_spec K q).congr ?_
      (funext fun y => ?_) (funext fun y => isEmptyElim y))
  · rw [image_compl_eq (f := turn K) ⟨injective_id.prodMap inv_injective,
      surjective_id.prodMap inv_surjective⟩, image_image]
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(q.1, -q.2), (norm_neg q.2).trans_lt hq, (ht q).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(q.1, -q.2), (norm_neg q.2).trans_lt hq, (ht _).trans (by rw [neg_neg])⟩
  · refine (ht _).trans ?_
    simp

end RefinedNotions
