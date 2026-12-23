/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Theory

/-!
# A state sum theory in the colourings of marks

Multiplied by the weights of the colourings, the embeddings and projectors of a state sum theory
are coordinates on the colourings of all marks, in which cobordisms act by the values of fillings.

## Main definitions

* `DefectTQFT.MarkCoordinates`: such coordinates.

## Main results

* `DefectTQFT.IsStateSumTheory.nonempty_markCoordinates`: every state sum theory has them.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum Matrix
open PreAbstractSimplicialComplex
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

section Structure

variable (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) (H : HQFT.{u} X x 2 k)

/-- Coordinates of the spaces of a theory on the colourings of all marks: they are injective with
the range of a projector, the value of a filled cylinder, cobordisms act by the values of
fillings followed by the projector, X-homeomorphisms carry colourings along, disjoint unions give
products and the coordinate of an empty surface is the identification with the field. -/
structure MarkCoordinates where
  /-- The coordinates. -/
  coord : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), H.space M →ₗ[k] (m.Col φ R → k)
  /-- The projector. -/
  proj : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Matrix (m.Col φ R) (m.Col φ R) k
  injective : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Function.Injective (coord m)
  proj_mul_self : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), proj m * proj m = proj m
  proj_mulVec_coord : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) y,
    proj m *ᵥ coord m y = coord m y
  exists_coord_eq : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) (v : m.Col φ R → k),
    ∃ y, coord m y = proj m *ᵥ v
  exists_filling : ∀ {M : XManifold.{u} X x 2} (m : Mark x M),
    ∃ (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
      (Z : Filling W (m.push Cy.base₀) (m.push Cy.base₁)),
      proj m = (Z.value φ R).submatrix ((Mark.pushIso Cy.base₁ m).colEquiv φ R)
        ((Mark.pushIso Cy.base₀ m).colEquiv φ R)
  coord_τ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b) (y : H.space W.xBase₀),
    coord b (H.τ W y) = (proj b * F.value φ R) *ᵥ coord a y
  coord_act : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M) (y : H.space M),
    coord (m.push f) (H.act f y) = coord m y ∘ ((Mark.pushIso f m).colEquiv φ R).symm
  coord_union : ∀ {M N L : XManifold.{u} X x 2} (D : M.DisjointUnion N L) (a : Mark x M)
    (b : Mark x N) (y : H.space M) (z : H.space N),
    coord (a.union D b) ((H.tensorIso D).symm (y ⊗ₜ z)) = fun c =>
      coord a y (a.unionColEquiv D b φ R c).1 * coord b z (a.unionColEquiv D b φ R c).2
  coord_empty : ∀ {M : XManifold.{u} X x 2} (hM : IsEmpty M.M) (m : Mark x M) (y : H.space M)
    (c : m.Col φ R), coord m y c = H.unitIso M hM y

end Structure

variable {φ : FundamentalGroup.Concat X x ≃* G} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}

/-- **A state sum theory has coordinates on the colourings of marks.** -/
theorem IsStateSumTheory.nonempty_markCoordinates {hγ : γ.IsGFusion k}
    {hS : ∀ a, γ.IsRepresentativeSimples k a (S a)}
    {H : HQFT.{u} X x 2 k} (hH : IsStateSumTheory (gradedSimples hS) γ φ H) :
    Nonempty (MarkCoordinates φ (Reps.ofFamily hγ n S hS) H) := by
  classical
  obtain ⟨hX, -, hD, -, e, hact, hunion, hunit, hτ⟩ := hH
  have := hX.1
  let w : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), m.Col φ (Reps.ofFamily hγ n S hS) → k :=
    fun m c => gradedWeight hS m.T (m.colGraded hγ hS c)
  have hw : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) c, w m c ≠ 0 := fun m c =>
    gradedWeight_ne_zero hS hγ hD m.T _
  let co : ∀ {M : XManifold.{u} X x 2} (m : Mark x M),
      H.space M →ₗ[k] (m.Col φ (Reps.ofFamily hγ n S hS) → k) :=
    fun {M} m => LinearMap.pi fun c => w m c • (LinearMap.proj (m.colGraded hγ hS c)).comp
      ((stateSpace (gradedSimples hS) φ M m.T m.path).subtype.comp
        (e M m.T m.isOfClass m.path).toLinearMap)
  have hco : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) y c,
      co m y c = w m c * (e M m.T m.isOfClass m.path y).1 (m.colGraded hγ hS c) :=
    fun _ _ _ => rfl
  -- a rescaled matrix in the two coordinates
  have hZ : ∀ {M N : XManifold.{u} X x 2} (a : Mark x M) (b : Mark x N)
      {P : Matrix (b.Col φ (Reps.ofFamily hγ n S hS)) (a.Col φ (Reps.ofFamily hγ n S hS)) k}
      {Q : Matrix (GradedColouring (gradedSimples hS) b.T _)
        (GradedColouring (gradedSimples hS) a.T _) k},
      (∀ c d, Q (b.colGraded hγ hS c) (a.colGraded hγ hS d) = (w b c)⁻¹ * P c d * w a d) →
      ∀ v, (P *ᵥ fun d => w a d * v (a.colGraded hγ hS d)) =
        fun c => w b c * (Q *ᵥ v) (b.colGraded hγ hS c) := by
    intro M N a b P Q hQ v
    funext c
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Fintype.sum_equiv (a.colGraded hγ hS) _ _ fun d => ?_
    rw [hQ, mul_assoc ((w b c)⁻¹ * _), mul_assoc (w b c)⁻¹, mul_inv_cancel_left₀ (hw b c)]
  have hτ' : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F : Filling W a b) (y : H.space W.xBase₀),
      co b (H.τ W y) = F.value φ (Reps.ofFamily hγ n S hS) *ᵥ co a y := fun {W a b} F y =>
    (funext fun c => congrArg (w b c * ·) (congrFun (hτ W a.T b.T a.isOfClass b.isOfClass a.path
      b.path F.toCobordismTriangulation F.path F.isOfClass F.path₀ F.path₁ y) _)).trans
      (hZ a b (fun c d => F.gradedStateSum_eq_value hD (edgeDegree_eq_inv_edgeLabel _ _ _)
        (edgeDegree_eq_inv_edgeLabel _ _ _) c d) _).symm
  have hact' : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M) (y : H.space M)
      (c : m.Col φ (Reps.ofFamily hγ n S hS)),
      co (m.push f) (H.act f y) ((Mark.pushIso f m).colEquiv φ _ c) = co m y c := by
    intro M N f m y c
    let i := Mark.pushIso f m
    have h := i.restricts_colGraded (hγ := hγ) (hS := hS) c
    rw [hco, hco, hact M N f m.T (m.push f).T m.isOfClass (m.push f).isOfClass m.path
      (m.push f).path i.e ⟨i.e.injective, i.lt, fun s => (i.mem_iff s).2, i.apply⟩ i.path _ _ h y]
    exact congrArg (· * _) (i.gradedWeight_eq h)
  -- the projector is the value of a cylinder
  let F : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Filling M.cylinderCobordism m m :=
    fun {M} m => (nonempty_filling M.cylinderCobordism m m).some
  let Z : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Filling M.cylinderCobordism
      (m.push M.cylinderData.base₀) (m.push M.cylinderData.base₁) := fun {M} m =>
    Filling.ofCylinder m M.cylinderData (F m).toCobordismTriangulation (F m).path (F m).isOfClass
      (F m).path₀ (F m).path₁
  let P : ∀ {M : XManifold.{u} X x 2} (m : Mark x M),
      Matrix (m.Col φ (Reps.ofFamily hγ n S hS)) (m.Col φ (Reps.ofFamily hγ n S hS)) k :=
    fun {M} m => ((Z m).value φ (Reps.ofFamily hγ n S hS)).submatrix
      ((Mark.pushIso M.cylinderData.base₁ m).colEquiv φ _)
      ((Mark.pushIso M.cylinderData.base₀ m).colEquiv φ _)
  have hPco : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) y, P m *ᵥ co m y = co m y := by
    intro M m y
    have h := hτ' (Z m) (H.act M.cylinderData.base₀ y)
    rw [show H.τ M.cylinderCobordism (H.act M.cylinderData.base₀ y) =
      H.act M.cylinderData.base₁ y from LinearMap.congr_fun (H.τ_cylinder M.cylinderData) y] at h
    funext c
    rw [← hact' M.cylinderData.base₁ m y c, h]
    simp only [P, mulVec, dotProduct, submatrix_apply]
    exact Fintype.sum_equiv ((Mark.pushIso M.cylinderData.base₀ m).colEquiv φ _) _ _ fun d => by
      rw [hact']
  have hrange : ∀ {M : XManifold.{u} X x 2} (m : Mark x M)
      (v : m.Col φ (Reps.ofFamily hγ n S hS) → k), ∃ y, co m y = P m *ᵥ v := by
    intro M m v
    obtain ⟨u, rfl⟩ : ∃ u, (fun d => w m d * u (m.colGraded hγ hS d)) = v :=
      ⟨fun d => (w m ((m.colGraded hγ hS).symm d))⁻¹ * v ((m.colGraded hγ hS).symm d),
        funext fun d => by simp [hw m d]⟩
    have hQ := hZ m m (Filling.gradedStateSum_eq_value_ofCylinder (hγ := hγ) (hS := hS) (φ := φ) m
      M.cylinderData (F m).toCobordismTriangulation (F m).path (F m).isOfClass (F m).path₀
      (F m).path₁ hD) u
    have hmem := range_gradedStateSum_le (hS := hS) (φ := φ) (m := m) (Cy := M.cylinderData)
      (F := (F m).toCobordismTriangulation) (F m).isOfClass (F m).path₀ (F m).path₁
      (LinearMap.mem_range_self _ u)
    refine ⟨(e M m.T m.isOfClass m.path).symm ⟨_, hmem⟩, funext fun c => ?_⟩
    rw [hco, LinearEquiv.apply_symm_apply]
    exact (congrFun hQ c).symm
  refine ⟨{
    coord := co
    proj := P
    injective := fun {M} m y y' h => (e M m.T m.isOfClass m.path).injective <| Subtype.ext <|
      funext fun d => by
        obtain ⟨c, rfl⟩ := (m.colGraded hγ hS).surjective d
        exact mul_left_cancel₀ (hw m c) (congrFun h c)
    proj_mul_self := fun {M} m => Matrix.toLin'.injective <| LinearMap.ext fun v => by
      obtain ⟨y, hy⟩ := hrange m v
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← hy, hPco]
    proj_mulVec_coord := hPco
    exists_coord_eq := hrange
    exists_filling := fun {M} m => ⟨M.cylinderCobordism, M.cylinderData, Z m, rfl⟩
    coord_τ := fun {W a b} F y => by
      rw [← mulVec_mulVec, ← hτ', hPco]
    coord_act := fun {M N} f m y => by
      funext d
      obtain ⟨c, rfl⟩ := ((Mark.pushIso f m).colEquiv φ (Reps.ofFamily hγ n S hS)).surjective d
      rw [Function.comp_apply, Equiv.symm_apply_apply, hact']
    coord_union := fun {M N L} D a b y z => by
      funext c
      have hi : IsSubtriangulation D.i a.T (a.union D b).T (a.unionInl D b) :=
        ⟨(a.strictMono_unionInl D b).injective, fun _ _ h _ => a.strictMono_unionInl D b h,
          fun _ hs => a.image_unionInl_mem D b hs, unionTriangulation_apply_inl D a b⟩
      have hj : IsSubtriangulation D.j b.T (a.union D b).T (a.unionInr D b) :=
        ⟨(a.strictMono_unionInr D b).injective, fun _ _ h _ => a.strictMono_unionInr D b h,
          fun _ hs => a.image_unionInr_mem D b hs, unionTriangulation_apply_inr D a b⟩
      have hra : Restricts (a.unionInl D b) ((a.union D b).colGraded hγ hS c)
          (a.colGraded hγ hS (a.unionColEquiv D b φ _ c).1) := by
        refine ⟨fun e e' he => ?_, fun t t' ht => ?_⟩
        · obtain rfl : e' = OrdEdge.push (a.isOrdEmbedding_unionInl D b) e := Subtype.ext he
          exact (Mark.restrictCol_label (a.isOrdEmbedding_unionInl D b)
            (fun e => a.union_deg_inl D b φ _ _ e.2.2) c e).symm
        · obtain rfl : t' = OrdTriangle.push (a.isOrdEmbedding_unionInl D b) t := Subtype.ext ht
          rfl
      have hrb : Restricts (a.unionInr D b) ((a.union D b).colGraded hγ hS c)
          (b.colGraded hγ hS (a.unionColEquiv D b φ _ c).2) := by
        refine ⟨fun e e' he => ?_, fun t t' ht => ?_⟩
        · obtain rfl : e' = OrdEdge.push (a.isOrdEmbedding_unionInr D b) e := Subtype.ext he
          exact (Mark.restrictCol_label (a.isOrdEmbedding_unionInr D b)
            (fun e => a.union_deg_inr D b φ _ _ e.2.2) c e).symm
        · obtain rfl : t' = OrdTriangle.push (a.isOrdEmbedding_unionInr D b) t := Subtype.ext ht
          rfl
      obtain ⟨iso, hl, hr⟩ := Mark.exists_unionIso_of_path D a b (a.union D b) hi hj
        (a.union_path_inl D b) (a.union_path_inr D b)
      rw [hco, hco, hco, show w (a.union D b) c = w a (a.unionColEquiv D b φ _ c).1 *
          w b (a.unionColEquiv D b φ _ c).2 from
          gradedWeight_union D a b (a.union D b) iso hi hj hl hr hra hrb,
        mul_mul_mul_comm]
      exact congrArg _ (hunion M N L D a.T b.T (a.union D b).T a.isOfClass b.isOfClass
        (a.union D b).isOfClass a.path b.path (a.union D b).path _ _ hi hj
        (a.union_path_inl D b) (a.union_path_inr D b) _ _ _ hra hrb y z)
    coord_empty := fun {M} hM m y c => by
      rw [hco, show w m c = 1 from gradedWeight_of_isEmpty m.T _, one_mul]
      exact hunit M m.T m.isOfClass m.path hM y _ }⟩

end DefectTQFT

end
