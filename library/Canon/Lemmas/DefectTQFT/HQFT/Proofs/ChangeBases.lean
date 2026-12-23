/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Theory.Coordinates
import Canon.Lemmas.HQFT.StateSum.Proofs.ChangeBases

/-!
# The state sum theory in other dual pairs

The matrices of a change of the dual pairs of morphisms are natural for X-homeomorphisms and
multiplicative on disjoint unions.  So coordinates of a theory on the colourings of marks for one
choice of the dual pairs give coordinates for every other choice: the state sum theory does not
depend on it.

## Main results

* `DefectTQFT.MarkCoordinates.nonempty_rebase`: the coordinates for another choice of the dual
  pairs.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex Matrix
open HQFT HQFT.StateSum
open _root_.StateSum (tracePairing sphericalTrace)
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

namespace HQFT.StateSum.Mark

variable {φ : FundamentalGroup.Concat X x ≃* G}
  {R : Reps k γ} {B : ∀ a b c : R.Label, ℕ → (R.obj b ⟶ R.obj a ⊗ R.obj c)}
  {B' : ∀ a b c : R.Label, ℕ → (R.obj a ⊗ R.obj c ⟶ R.obj b)}
  {M N L : XManifold.{u} X x 2} {m : Mark x M} {m' : Mark x N}

/-- The coordinates of states are kept by restriction along an embedding of marks. -/
theorem triangleCoeff_restrict {ι : Fin m.T.numVertices → Fin m'.T.numVertices}
    (hι : IsOrdEmbedding ι m.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex)
    (hdeg : ∀ e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m'.deg φ (ι e.1.1) (ι e.1.2) = m.deg φ e.1.1 e.1.2)
    {s : Set (Fin 3 → Fin m.T.numVertices)} {s' : Set (Fin 3 → Fin m'.T.numVertices)}
    (hs : ∀ p, ι ∘ p ∈ s' ↔ p ∈ s) (ℓ : m'.EdgeColouring φ R)
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) (i j : ℕ) :
    m.triangleCoeff φ R B B' s (restrictLabelling hι hdeg ℓ) t i j =
      m'.triangleCoeff φ R B B' s' ℓ (OrdTriangle.push hι t) i j := by
  have hp : ι ∘ ![t.1.1, t.1.2.1, t.1.2.2] = ![ι t.1.1, ι t.1.2.1, ι t.1.2.2] :=
    funext fun i => by fin_cases i <;> rfl
  unfold triangleCoeff
  rw [label_restrictLabelling, label_restrictLabelling, label_restrictLabelling, ← hs, hp]
  rfl

/-- **The change of the dual pairs is natural** for isomorphisms of marks. -/
theorem Iso.changeBases_colEquiv {f : M.XHomeomorph N} (i : Mark.Iso f m m')
    {s : Set (Fin 3 → Fin m.T.numVertices)} {s' : Set (Fin 3 → Fin m'.T.numVertices)}
    (hs : ∀ p, i.e ∘ p ∈ s' ↔ p ∈ s) (d c : m.Col φ R) :
    m'.changeBases φ R B B' s' (i.colEquiv φ R d) (i.colEquiv φ R c) =
      m.changeBases φ R B B' s d c := by
  classical
  obtain ⟨d, rfl⟩ := (i.colEquiv φ R).symm.surjective d
  obtain ⟨c, rfl⟩ := (i.colEquiv φ R).symm.surjective c
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hiff : ((i.colEquiv φ R).symm c).1 = ((i.colEquiv φ R).symm d).1 ↔ c.1 = d.1 := by
    refine ⟨fun h => funext fun e => ?_, fun h =>
      congrArg (restrictLabelling i.isOrdEmbedding fun e => i.deg_eq φ e.2.2) h⟩
    obtain ⟨e, rfl⟩ := i.exists_push_edge e
    exact Fin.ext (congrArg Fin.val (congrFun h e) :)
  unfold changeBases
  refine if_congr hiff.symm ?_ rfl
  refine (finprod_eq_of_bijective (OrdTriangle.push i.isOrdEmbedding)
    ⟨OrdTriangle.push_injective _, i.exists_push_triangle⟩ fun t => ?_).symm
  exact triangleCoeff_restrict i.isOrdEmbedding (fun e => i.deg_eq φ e.2.2) hs d.1 t _ _

/-- **The change of the dual pairs is multiplicative** on disjoint unions. -/
theorem changeBases_union (D : M.DisjointUnion N L) (m : Mark x M) (m' : Mark x N)
    {s : Set (Fin 3 → Fin (m.union D m').T.numVertices)} {s₁ : Set (Fin 3 → Fin m.T.numVertices)}
    {s₂ : Set (Fin 3 → Fin m'.T.numVertices)} (hs₁ : ∀ p, m.unionInl D m' ∘ p ∈ s ↔ p ∈ s₁)
    (hs₂ : ∀ p, m.unionInr D m' ∘ p ∈ s ↔ p ∈ s₂) (d c : (m.union D m').Col φ R) :
    (m.union D m').changeBases φ R B B' s d c =
      m.changeBases φ R B B' s₁ (m.unionFst D m' φ R d) (m.unionFst D m' φ R c) *
        m'.changeBases φ R B B' s₂ (m.unionSnd D m' φ R d) (m.unionSnd D m' φ R c) := by
  classical
  unfold changeBases
  by_cases h : c.1 = d.1
  · have h₁ : (m.unionFst D m' φ R c).1 = (m.unionFst D m' φ R d).1 :=
      congrArg (restrictLabelling (m.isOrdEmbedding_unionInl D m')
        fun e => m.union_deg_inl D m' φ _ _ e.2.2) h
    have h₂ : (m.unionSnd D m' φ R c).1 = (m.unionSnd D m' φ R d).1 :=
      congrArg (restrictLabelling (m.isOrdEmbedding_unionInr D m')
        fun e => m.union_deg_inr D m' φ _ _ e.2.2) h
    rw [if_pos h, if_pos h₁, if_pos h₂]
    have : Finite m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
    have : Finite m'.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
    let := Fintype.ofFinite m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
    let := Fintype.ofFinite m'.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
    rw [← finprod_eq_of_bijective _ (m.bijective_unionTriangle D m') fun _ => rfl,
      finprod_eq_prod_of_fintype, Fintype.prod_sum_type, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun t _ => (triangleCoeff_restrict (m.isOrdEmbedding_unionInl D m')
        (fun e => m.union_deg_inl D m' φ _ _ e.2.2) hs₁ d.1 t _ _).symm)
      (Finset.prod_congr rfl fun t _ => (triangleCoeff_restrict (m.isOrdEmbedding_unionInr D m')
        (fun e => m.union_deg_inr D m' φ _ _ e.2.2) hs₂ d.1 t _ _).symm)
  · rw [if_neg h]
    by_cases h₁ : (m.unionFst D m' φ R c).1 = (m.unionFst D m' φ R d).1
    · rw [if_neg (c := (m.unionSnd D m' φ R c).1 = _), mul_zero]
      refine fun h₂ => h (funext fun e => ?_)
      obtain ⟨e | e, rfl⟩ := (m.bijective_unionEdge D m').2 e
      · exact Fin.ext (congrArg Fin.val (congrFun h₁ e) :)
      · exact Fin.ext (congrArg Fin.val (congrFun h₂ e) :)
    · rw [if_neg h₁, zero_mul]

/-- The marks of the empty surface have only one colouring. -/
theorem subsingleton_col [IsEmpty M.M] (m : Mark x M) : Subsingleton (m.Col φ R) := by
  have : IsEmpty (Fin m.T.numVertices) := ⟨fun v => IsEmpty.false (m.T.vertex v)⟩
  exact ⟨fun c d => col_ext (fun e => (IsEmpty.false e.1.1).elim)
    fun t => (IsEmpty.false t.1.1).elim⟩

/-- On the empty surface the change of the dual pairs is the unit matrix. -/
theorem changeBases_of_isEmpty [IsEmpty M.M] (m : Mark x M) (s : Set (Fin 3 → Fin m.T.numVertices))
    (c : m.Col φ R) : m.changeBases φ R B B' s c c = 1 := by
  have : IsEmpty m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    ⟨fun t => IsEmpty.false (m.T.vertex t.1.1)⟩
  rw [changeBases, if_pos rfl, finprod_of_isEmpty]

end HQFT.StateSum.Mark

namespace DefectTQFT.MarkCoordinates

variable {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ} {H : HQFT.{u} X x 2 k}
  {B : ∀ a b c : R.Label, ℕ → (R.obj b ⟶ R.obj a ⊗ R.obj c)}
  {B' : ∀ a b c : R.Label, ℕ → (R.obj a ⊗ R.obj c ⟶ R.obj b)}
  (hB : ∀ a b c, IsDualPair (tracePairing (sphericalTrace k) (R.obj b) (R.obj a ⊗ R.obj c))
    (fun i : Fin (R.rank a b c) => B a b c i) (fun i => B' a b c i))
  (h0 : ∀ a b c i, R.rank a b c ≤ i → B a b c i = 0)
  (h0' : ∀ a b c i, R.rank a b c ≤ i → B' a b c i = 0)

/-- **The coordinates for another choice of the dual pairs.** -/
theorem nonempty_rebase (Co : MarkCoordinates φ R H) :
    Nonempty (MarkCoordinates φ (R.rebase hB h0 h0') H) := by
  classical
  let U : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Matrix (m.Col φ R) (m.Col φ R) k := fun m =>
    m.changeBases φ R B B' m.negativeTrianglesᶜ
  let V : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Matrix (m.Col φ R) (m.Col φ R) k := fun m =>
    (m.changeBases φ R B B' m.negativeTriangles)ᵀ
  have hVU : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), V m * U m = 1 := fun m => by
    refine mul_eq_one_comm.1 ?_
    have := m.changeBases_mul_transpose φ m.negativeTrianglesᶜ hB
    rwa [compl_compl] at this
  have hU : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) v, V m *ᵥ (U m *ᵥ v) = v := fun m v => by
    rw [mulVec_mulVec, hVU, one_mulVec]
  let co : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), H.space M →ₗ[k] (m.Col φ R → k) := fun m =>
    (U m).mulVecLin.comp (Co.coord m)
  let P : ∀ {M : XManifold.{u} X x 2} (m : Mark x M), Matrix (m.Col φ R) (m.Col φ R) k := fun m =>
    U m * Co.proj m * V m
  have hP : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) v,
      P m *ᵥ (U m *ᵥ v) = U m *ᵥ (Co.proj m *ᵥ v) := fun m v => by
    rw [← mulVec_mulVec, hU, mulVec_mulVec]
  have hUpush : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M),
      (U (m.push f)).submatrix ((Mark.pushIso f m).colEquiv φ R)
        ((Mark.pushIso f m).colEquiv φ R) = U m := fun f m =>
    Matrix.ext fun d c => (Mark.pushIso f m).changeBases_colEquiv
      (fun p => not_congr ((Mark.pushIso f m).mem_negativeTriangles_iff p)) d c
  have hVpush : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M),
      (V (m.push f)).submatrix ((Mark.pushIso f m).colEquiv φ R)
        ((Mark.pushIso f m).colEquiv φ R) = V m := fun f m =>
    Matrix.ext fun d c => (Mark.pushIso f m).changeBases_colEquiv
      (fun p => (Mark.pushIso f m).mem_negativeTriangles_iff p) c d
  have hrange : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) (v : m.Col φ R → k),
      ∃ y, co m y = P m *ᵥ v := fun m v => by
    obtain ⟨y, hy⟩ := Co.exists_coord_eq m (V m *ᵥ v)
    refine ⟨y, (congrArg (U m *ᵥ ·) hy).trans ?_⟩
    rw [mulVec_mulVec, mulVec_mulVec]
  have hfill : ∀ {M : XManifold.{u} X x 2} (m : Mark x M),
      ∃ (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
        (Z : Filling W (m.push Cy.base₀) (m.push Cy.base₁)),
        P m = Matrix.submatrix (U (m.push Cy.base₁) * Z.value φ R * V (m.push Cy.base₀))
          ((Mark.pushIso Cy.base₁ m).colEquiv φ R) ((Mark.pushIso Cy.base₀ m).colEquiv φ R) := by
    intro M m
    obtain ⟨W, Cy, Z, hZ⟩ := Co.exists_filling m
    refine ⟨W, Cy, Z, ?_⟩
    rw [← submatrix_mul_equiv _ _ _ ((Mark.pushIso Cy.base₀ m).colEquiv φ R), hVpush,
      ← submatrix_mul_equiv _ _ _ ((Mark.pushIso Cy.base₁ m).colEquiv φ R), hUpush, ← hZ]
  have hτ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F : Filling W a b) (y : H.space W.xBase₀),
      co b (H.τ W y) = (P b * (U b * F.value φ R * V a)) *ᵥ co a y := fun {W a b} F y => by
    have h : (U b * F.value φ R * V a) *ᵥ co a y = U b *ᵥ (F.value φ R *ᵥ Co.coord a y) := by
      rw [mulVec_mulVec, ← hU a (Co.coord a y), mulVec_mulVec]
      rfl
    rw [← mulVec_mulVec, h, hP, mulVec_mulVec (Co.coord a y)]
    exact congrArg (U b *ᵥ ·) (Co.coord_τ F y)
  have hact : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M) (y : H.space M),
      co (m.push f) (H.act f y) = co m y ∘ ((Mark.pushIso f m).colEquiv φ R).symm := by
    intro M N f m y
    show U (m.push f) *ᵥ Co.coord (m.push f) (H.act f y) = (U m *ᵥ Co.coord m y) ∘ _
    rw [Co.coord_act, ← hUpush f m, submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
  have hunion : ∀ {M N L : XManifold.{u} X x 2} (D : M.DisjointUnion N L) (a : Mark x M)
      (b : Mark x N) (y : H.space M) (z : H.space N),
      co (a.union D b) ((H.tensorIso D).symm (y ⊗ₜ z)) = fun c =>
        co a y (a.unionColEquiv D b φ R c).1 * co b z (a.unionColEquiv D b φ R c).2 := by
    intro M N L D a b y z
    funext c
    show ∑ c', U (a.union D b) c c' * Co.coord (a.union D b) ((H.tensorIso D).symm (y ⊗ₜ z)) c' =
      (∑ d, U a _ d * Co.coord a y d) * ∑ d, U b _ d * Co.coord b z d
    rw [Co.coord_union, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (a.unionColEquiv D b φ R) _ _ fun c' => ?_
    simp only [U]
    rw [Mark.changeBases_union D a b
      (fun p => not_congr (a.unionInl_mem_negativeTriangles_iff D b p))
      (fun p => not_congr (a.unionInr_mem_negativeTriangles_iff D b p))]
    exact mul_mul_mul_comm _ _ _ _
  have hempty : ∀ {M : XManifold.{u} X x 2} (hM : IsEmpty M.M) (m : Mark x M) (y : H.space M)
      (c : m.Col φ R), co m y c = H.unitIso M hM y := by
    intro M hM m y c
    have := m.subsingleton_col (φ := φ) (R := R)
    show ∑ c', U m c c' * Co.coord m y c' = _
    rw [Finset.sum_eq_single c (fun c' _ h => absurd (Subsingleton.elim c' c) h)
      fun h => absurd (Finset.mem_univ c) h, Co.coord_empty hM]
    exact (congrArg (· * _) (m.changeBases_of_isEmpty _ c)).trans (one_mul _)
  refine ⟨{
    coord := co
    proj := P
    injective := fun m y y' h => Co.injective m (by
      rw [← hU m (Co.coord m y), ← hU m (Co.coord m y')]
      exact congrArg (V m *ᵥ ·) h)
    proj_mul_self := fun m => ?_
    proj_mulVec_coord := fun m y =>
      (hP m _).trans (congrArg (U m *ᵥ ·) (Co.proj_mulVec_coord m y))
    exists_coord_eq := hrange
    exists_filling := fun m => ?_
    coord_τ := fun F y => by
      rw [F.value_rebase φ hB h0 h0']
      exact hτ F y
    coord_act := hact
    coord_union := hunion
    coord_empty := hempty }⟩
  · show U m * Co.proj m * V m * (U m * Co.proj m * V m) = U m * Co.proj m * V m
    rw [Matrix.mul_assoc (U m * Co.proj m), ← Matrix.mul_assoc (V m), ← Matrix.mul_assoc (V m), hVU,
      Matrix.one_mul, Matrix.mul_assoc (U m), ← Matrix.mul_assoc (Co.proj m), Co.proj_mul_self,
      Matrix.mul_assoc]
  · obtain ⟨W, Cy, Z, hZ⟩ := hfill m
    exact ⟨W, Cy, Z, by rw [Z.value_rebase φ hB h0 h0']; exact hZ⟩

/-- **The coordinates for the chosen dual bases** from those for any dual pairs. -/
theorem nonempty_ofFamily (Co : MarkCoordinates φ R H) (hγ : γ.IsGFusion k) :
    Nonempty (MarkCoordinates φ (Reps.ofFamily hγ R.n R.S R.isRepresentative) H) :=
  let R' := Reps.ofFamily hγ R.n R.S R.isRepresentative
  nonempty_rebase (R := R) (B := R'.B) (B' := R'.B') R'.isDualPair R'.B_eq_zero R'.B'_eq_zero Co

end DefectTQFT.MarkCoordinates

end
