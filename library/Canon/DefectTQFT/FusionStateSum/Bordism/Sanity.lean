import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.Lemmas.DefectTQFT.TuraevViro.UnitModel
import Canon.Lemmas.FurtherTheory.DefectTQFT.BordismLines
import Canon.Lemmas.FurtherTheory.DefectTQFT.BordismStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation
import Canon.Lemmas.FurtherTheory.DefectTQFT.SphereStateSum
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.LensBordism
import Canon.Lemmas.FurtherTheory.TuraevViro.ClosedManifolds
import Canon.Lemmas.FurtherTheory.TuraevViro.Gluing

/-!
# Tests of the state sum of a triangulated bordism

* A family that has two members in one class of simple objects, or none, has no state sum, nor has a
  category that is not finite semisimple.
* For a category of non-zero dimension the state sum is the relative state sum of the complex, and
  on a closed manifold it is the invariant of Barrett and Westbury.
* In other bases of the spaces of the triangles the matrix is conjugated by invertible matrices that
  do not depend on the bordism.
* If the unit object is the only simple object, every entry is one.
* The 3-sphere has the inverse of the dimension, triangulated with five or with six vertices.
* The state sum of a triangulated gluing of two bordisms is the product of those of the two.
* For the graded vector spaces of a finite group a bordism between 2-spheres has rank one.  With a
  3-cocycle as associator the state sum of a cylinder is a projection, of rank eight for the torus
  and the permutations of three letters, and that of a closed manifold is the invariant of Dijkgraaf
  and Witten, which tells the two orientations of the lens space `L(4, 1)` apart.
-/

noncomputable section

namespace FurtherTheory.BordismStateSumSanity

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
  DefectTQFT.UnitModel BordismStateSum StateSumBases

universe u v₁ u₁

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- **A class twice.**  If two of the objects are isomorphic the state sum is zero. -/
theorem stateSum_eq_zero_of_iso {i j : Fin N} (hij : i ≠ j) (e : (S i : C) ≅ S j) :
    t.stateSum S = 0 :=
  funext fun _ => funext fun _ => if_neg fun h => hij ((h.2 _ (S i).2).unique ⟨Iso.refl _⟩ ⟨e⟩)

/-- **A missing class.**  If a simple object is isomorphic to none of the objects the state sum is
zero. -/
theorem stateSum_eq_zero_of_forall {Z : C} (hZ : IsSimpleObject k Z)
    (h : ∀ j, IsEmpty (Z ≅ (S j : C))) : t.stateSum S = 0 :=
  funext fun _ => funext fun _ => if_neg fun hS =>
    let ⟨j, ⟨e⟩, _⟩ := hS.2 Z hZ
    (h j).false e

/-- **Not semisimple.**  For a category that is not finite semisimple the state sum is zero. -/
theorem stateSum_eq_zero_of_not (h : ¬ IsFiniteSemisimpleSpherical k C) : t.stateSum S = 0 :=
  funext fun _ => funext fun _ => if_neg fun h' => h h'.1

variable (S) in
/-- The relative state sum of the complex of a triangulated bordism. -/
abbrev relativeSum : Matrix (τ₂.Colouring k S) (τ₁.Colouring k S) k :=
  relativeStateSum k S Finset.univ t.toTriangulation.complex.toPreAbstractSimplicialComplex
    (fun _ => Finset.univ) (t.toTriangulation.signedOrderings fun s => -t.sign s)
    τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
    τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.outVertex

variable (S) in
open Classical in
/-- The formula of the state sum with the bases `b` of the spaces of the triangles. -/
abbrev sumIn (b : ∀ x y z : {Z : C // IsSimpleObject k Z}, Module.Basis
      (Fin (Module.finrank k ((StateSum.categoryModel k C).H x y z))) k
      ((StateSum.categoryModel k C).H x y z)) : Matrix (τ₂.Colouring k S) (τ₁.Colouring k S) k :=
  fun c₂ c₁ => IsAdditiveSpherical.categoryDim k C ^ τ₂.toTriangulation.numVertices /
      (∏ᶠ e, StateSum.sphericalTrace k (S (c₂.1 e).1 : C) (𝟙 _)) *
    ((IsAdditiveSpherical.categoryDim k C)⁻¹ ^ t.toTriangulation.numVertices *
      ∑ c : t.Colouring k S, if Restricts t.inVertex c c₁ ∧ Restricts t.outVertex c c₂ then
        (∏ᶠ e, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)) *
          ∏ᶠ σ, (StateSum.categoryModel k C).tetrahedronWeight b
            (t.toTriangulation.signedOrderings fun s => -t.sign s) (fun e => S (c.1 e).1) c.2 σ
      else 0)

/-- The triangulation of the bordism `V` restricts to that of the part `W`, which `j` puts into
`V`: the vertices are carried to vertices in their order, simplices to simplices. -/
abbrev IsPart {X' Y' : BordismB.ClosedOrientedManifold 2} {V : BordismB X' Y'}
    {τ₁' : OrderedTriangulation X'} {τ₂' : OrderedTriangulation Y'}
    (s : BordismTriangulation V τ₁' τ₂') (j : W.carrier → V.carrier) : Prop :=
  ∃ f : Fin t.toTriangulation.numVertices → Fin s.toTriangulation.numVertices, StrictMono f ∧
    (∀ σ ∈ t.toTriangulation.faces, σ.image f ∈ s.toTriangulation.faces) ∧
    ∀ (y : t.toTriangulation.complex.stdRealization)
      (y' : s.toTriangulation.complex.stdRealization), (∀ v, y'.1 (f v) = y.1 v) →
        s.toTriangulation.toHomeomorph y' = j (t.toTriangulation.toHomeomorph y)

section Complete

variable (hC : IsFiniteSemisimpleSpherical k C)
  (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
  (hD : IsAdditiveSpherical.categoryDim k C ≠ 0)

include hC hS hD

/-- **The state sum of the complex.**  For a category of non-zero dimension the state sum is that of
the complex of the triangulation relative to its ends, which leaves out the weights of the outgoing
end. -/
theorem stateSum_eq_relativeStateSum : t.stateSum S = relativeSum S t :=
  BordismStateSum.stateSum_eq_relativeStateSum t hC hS hD

open Classical in
/-- **Other bases.**  With bases `b` of the spaces of the triangles in place of Mathlib's the
formula gives the state sum conjugated by invertible matrices, which depend only on the surfaces at
the ends and their triangulations. -/
theorem exists_conjugate (b : ∀ x y z : {Z : C // IsSimpleObject k Z}, Module.Basis
      (Fin (Module.finrank k ((StateSum.categoryModel k C).H x y z))) k
      ((StateSum.categoryModel k C).H x y z)) :
    ∃ M : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
        (Matrix (τ.Colouring k S) (τ.Colouring k S) k)ˣ,
      ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
        {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂),
        sumIn S t b = (M τ₂).val * t.stateSum S * (M τ₁)⁻¹.val := by
  let b₀ : TriangleBases k C := fun _ _ _ => Module.finBasis k _
  refine ⟨fun τ => ⟨baseChange b₀ b (IsPositiveTriangle τ), baseChange b b₀ (IsPositiveTriangle τ),
    baseChange_mul_baseChange _ _ _, baseChange_mul_baseChange _ _ _⟩,
    fun {X Y W τ₁ τ₂} t => funext fun c₂ => funext fun c₁ => ?_⟩
  have h := stateSumIn_eq_mul (S := S)
    (K := t.toTriangulation.complex.toPreAbstractSimplicialComplex) (A := fun _ => Finset.univ)
    (K₀ := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex) (A₀ := fun _ => Finset.univ)
    (K₁ := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex) (A₁ := fun _ => Finset.univ)
    b₀ b Finset.univ (isOrientedWithEnds (t := t))
  rw [transpose_baseChange b₀ b _ (IsPositiveTriangle τ₁) exists_isInput_in,
    show (fun s => ∃ σ, IsInput _ σ _) = IsPositiveTriangle τ₂ from
      funext fun s => propext (exists_isInput_out s)] at h
  refine (sum_colouring_eq_stateSumIn t hC hS hD b _ c₂ c₁).trans ?_
  rw [h, stateSum_eq_matrix hC hD hS]
  rfl

/-- **Closed manifolds.**  The state sum of a closed manifold is the invariant of Barrett and
Westbury of its complex, with the tetrahedra ordered against the orientation as positive ones. -/
theorem stateSum_eq_invariant [IsEmpty X.carrier] [IsEmpty Y.carrier]
    (hK : t.toTriangulation.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (c₂ : τ₂.Colouring k S) (c₁ : τ₁.Colouring k S) :
    t.stateSum S c₂ c₁ = StateSum.invariant k (Set.range S)
      t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (t.toTriangulation.signedOrderings fun s => -t.sign s) := by
  obtain ⟨o, ho⟩ := exists_orientation t
  have hP := o.negSigns.isOrientation_positiveOrderings hK
  rw [BordismStateSum.stateSum_eq_relativeStateSum t hC hS hD]
  refine relativeStateSum_eq_invariant_of_isEmpty (numVertices_eq_zero τ₁) (numVertices_eq_zero τ₂)
    (injective_of_existsUnique hS) (existsUnique_mem_range hS) hK
    t.toTriangulation.singleton_mem ?_ _ _ _ _ c₁ c₂
  rw [← ho]
  exact hP

/-- **The 3-sphere** as the boundary of the 4-simplex. -/
theorem stateSum_sphere (c₂ c₁ : (EmptyModel.triangulation
    (BordismB.ClosedOrientedManifold.empty 2)).Colouring k S) :
    SphereModel.bordism.stateSum S c₂ c₁ = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  have hd := categoryDim_eq_of_existsUnique hS
  rw [stateSum_eq_relativeStateSum SphereModel.bordism hC hS hD, hd]
  exact relativeStateSum_sphere hC hS (hd ▸ hD) c₂ c₁

/-- **The 3-sphere** as the suspension of the boundary of a tetrahedron: with another number of
vertices, edges and tetrahedra it has the same value. -/
theorem stateSum_suspension (c₂ c₁ : (EmptyModel.triangulation
    (BordismB.ClosedOrientedManifold.empty 2)).Colouring k S) :
    suspension.stateSum S c₂ c₁ = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  have hd := categoryDim_eq_of_existsUnique hS
  rw [stateSum_eq_relativeStateSum suspension hC hS hD, hd]
  exact relativeStateSum_suspendedSphere hC hS (hd ▸ hD) c₂ c₁

/-- **The gluing law.**  The state sum of a triangulated gluing of two bordisms is the product of
those of the two, if the gluing has their triangulations as parts. -/
theorem stateSum_gluing {Z : BordismB.ClosedOrientedManifold 2} {W' : BordismB Y Z}
    {V : BordismB X Z} {j : W.carrier → V.carrier} {j' : W'.carrier → V.carrier}
    (hV : BordismB.IsGluing W W' V j j') {τ₃ : OrderedTriangulation Z}
    {t' : BordismTriangulation W' τ₂ τ₃} {s : BordismTriangulation V τ₁ τ₃} (h : IsPart t s j)
    (h' : IsPart t' s j') : s.stateSum S = t'.stateSum S * t.stateSum S :=
  have ⟨_, h1, h2, h3⟩ := h
  have ⟨_, h1', h2', h3'⟩ := h'
  FurtherTheory.stateSum_gluing hV (j₁ := j) (j₂ := j') ⟨hV.injective_left, h1, h2, h3⟩
    ⟨hV.injective_right, h1', h2', h3'⟩ S hC hD hS

end Complete

/-- **One simple object.**  If every simple object is isomorphic to the unit object, every entry is
one. -/
theorem stateSum_unit (hC : IsFiniteSemisimpleSpherical k C)
    (hD : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hJ : ∀ Y : C, IsSimpleObject k Y → Nonempty (Y ≅ 𝟙_ C))
    (c₂ : τ₂.Colouring k (unitFamily k (C := C))) (c₁ : τ₁.Colouring k (unitFamily k (C := C))) :
    t.stateSum (unitFamily k) c₂ c₁ = 1 := by
  rw [BordismStateSum.stateSum_eq_relativeStateSum t hC
    (fun Y hY => ⟨0, hJ Y hY, fun i _ => Subsingleton.elim _ _⟩) hD]
  exact relativeStateSum_unit k _ _ _ _ _ _ c₂ c₁

/-- **Bordisms between 2-spheres.**  For the graded vector spaces of a finite group the state sum of
a triangulated bordism between two 2-spheres, each the boundary of a tetrahedron, has rank one. -/
theorem rank_stateSum_sphere {k : Type u} [Field k] [CharZero k] {G : Type v₁} [Group G] [Finite G]
    {n : ℕ} (f : Fin n ≃ G) {W : BordismB (BordismB.ClosedOrientedManifold.sphere 2)
      (BordismB.ClosedOrientedManifold.sphere 2)}
    (t : BordismTriangulation W SphereModel.surface SphereModel.surface) :
    (t.stateSum (Lines.family k f)).rank = 1 := by
  have hD : IsAdditiveSpherical.categoryDim k
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) ≠ 0 := by
    rw [VecG.additiveCategoryDim_eq_card]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [BordismStateSum.stateSum_eq_relativeStateSum t VecG.isFiniteSemisimpleSpherical
    (existsUnique_iso_family f) hD]
  exact rank_relativeStateSum_sphere f t

section GradedVectorSpaces

open FiniteGauge groupCohomology GradedLines

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α) {n : ℕ}
  (f : Fin n ≃ G)

/-- The state sum for graded vector spaces in Mathlib's bases. -/
theorem stateSum_eq_matrix : t.stateSum (family (invertedCocycle α hα) f) =
    (basisCoordinates (family (invertedCocycle α hα) f) fun _ _ _ =>
      Module.finBasis ℂ _).matrix t :=
  have h := isTuraevViroTQFT_dwTQFT hα f
  FurtherTheory.stateSum_eq_matrix h.1 h.2.1 h.2.2.1 t

/-- **Cylinders.**  For the vector spaces graded by a finite group, with the associator
`α(z⁻¹, y⁻¹, x⁻¹)` of a 3-cocycle `α`, the state sum of a triangulated cylinder is a projection. -/
theorem stateSum_cylinder_mul_self {W : BordismB X X} (t : BordismTriangulation W τ₁ τ₁)
    (hW : BordismB.Hom.mk W = 𝟙 X) :
    t.stateSum (family (invertedCocycle α hα) f) * t.stateSum (family (invertedCocycle α hα) f) =
      t.stateSum (family (invertedCocycle α hα) f) := by
  rw [stateSum_eq_matrix t hα f]
  exact (computes_dwTQFT hα f _).matrix_mul_self t hW

/-- **The torus.**  For the vector spaces graded by the permutations of three letters the state sum
of a triangulated cylinder over the torus has rank eight, the number of the simple objects of the
centre. -/
theorem rank_stateSum_torus (f : Fin 6 ≃ Equiv.Perm (Fin 3))
    {W : BordismB BordismB.flatTorus BordismB.flatTorus}
    {τ : OrderedTriangulation BordismB.flatTorus} (t : BordismTriangulation W τ τ)
    (hW : BordismB.Hom.mk W = 𝟙 BordismB.flatTorus) :
    (t.stateSum (family (invertedCocycle _ isMulCocycle₃_one) f)).rank = 8 := by
  rw [stateSum_eq_matrix t isMulCocycle₃_one f]
  exact ((computes_dwTQFT isMulCocycle₃_one f _).rank_matrix t hW).trans
    StateSpace₃.finrank_flatTorus_of_one_perm_three

/-- **Closed manifolds.**  For the same categories the state sum of a connected closed manifold is
its invariant of Dijkgraaf and Witten. -/
theorem isDijkgraafWittenInvariant₃_stateSum {W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)} [ConnectedSpace W.carrier]
    {τ₁ τ₂ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)}
    (t : BordismTriangulation W τ₁ τ₂) (c₂ : τ₂.Colouring ℂ (family (invertedCocycle α hα) f))
    (c₁ : τ₁.Colouring ℂ (family (invertedCocycle α hα) f)) :
    IsDijkgraafWittenInvariant₃ α hα W.orientation
      (t.stateSum (family (invertedCocycle α hα) f) c₂ c₁) := by
  obtain ⟨o, ho⟩ := exists_orientation t
  have h := isDijkgraafWittenInvariant₃_twistedPartitionFunction_of_bordism hα W o
    (by have := t.isFundamentalCycle; rwa [← ho] at this)
  rw [← dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ _ _ hα,
    ← relativeStateSum_eq_dijkgraafWitten t hα f o ho c₂ c₁] at h
  rwa [stateSum_eq_matrix t hα f]

/-- **The orientation.**  For the cyclic group of order four and a cocycle the lens space `L(4, 1)`
has the state sum `(1 + i) / 2`, and with the signs of the other orientation it would have
`(1 - i) / 2`. -/
theorem stateSum_lens (f : Fin n ≃ Multiplicative (ZMod 4))
    {τ₁ τ₂ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)}
    (t : BordismTriangulation LensFourOne.bordism τ₁ τ₂)
    (c₂ : τ₂.Colouring ℂ (family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f))
    (c₁ : τ₁.Colouring ℂ (family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f)) :
    t.stateSum (family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f) c₂ c₁ =
      (1 + Complex.I) / 2 :=
  (LensFourOne.isDijkgraafWittenInvariant₃_bordism_iff _).1
    (isDijkgraafWittenInvariant₃_stateSum _ f t c₂ c₁)

end GradedVectorSpaces

end FurtherTheory.BordismStateSumSanity

end
