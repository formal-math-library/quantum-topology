/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Ends
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.TrivialGroup
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours

/-!
# The value of a filling is the relative state sum of Turaev–Viro

Over a trivial group the colourings of a mark are those of its triangulation by the simple
objects.  The value of a filling leaves the weights of the vertices and edges of the incoming end
out, the state sum of its triangulation those of the outgoing end, so the two are conjugate by
these weights.

## Main definitions

* `HQFT.StateSum.Mark.colEquivSurface`
* `HQFT.StateSum.boundaryWeight`

## Main statements

* `HQFT.StateSum.Filling.value_mul_boundaryWeight`
* `HQFT.StateSum.Filling.stateSum_eq_value`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Subsingleton G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

/-- The neutral representatives as simple objects. -/
abbrev neutralSimples : Fin (n 1) → {Y : C // IsSimpleObject k Y} :=
  fun i => ⟨S 1 i, (hS 1).end_scalar i⟩

/-- The colourings of a mark are those of its triangulation by the simple objects. -/
def Mark.colEquivSurface {M : XManifold.{u} X x 2} (m : Mark x M) :
    m.Col φ (Reps.ofFamily hγ n S hS) ≃ SurfaceColouring (neutralSimples hS) m.T :=
  (m.colEquivSimples _).trans (Equiv.sigmaCongr
    (Equiv.piCongrRight fun _ => (Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j).symm)
    fun _ => Equiv.refl _)

/-- The simple object of an edge in the two colourings. -/
theorem Mark.colEquivSurface_edge {M : XManifold.{u} X x 2} (m : Mark x M)
    (c : m.Col φ (Reps.ofFamily hγ n S hS))
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ((m.colEquivSurface φ hγ hS c).1 e : Fin (n 1)) = (m.colEquivSimples _ c).1 e :=
  rfl

/-- The state of a triangle in the two colourings. -/
theorem Mark.colEquivSurface_triangle {M : XManifold.{u} X x 2} (m : Mark x M)
    (c : m.Col φ (Reps.ofFamily hγ n S hS))
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ((m.colEquivSurface φ hγ hS c).2 t : ℕ) = (c.2 t : ℕ) :=
  rfl

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

open Classical in
/-- The frozen weights multiply to the weights of the edges outside the incoming end if the
colouring restricts to the two given ones and to zero otherwise. -/
theorem Filling.prod_weights_eq (F : Filling W m₀ m₁)
    (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS))
    (c : Colouring k (neutralSimples hS) F.T.complex.toPreAbstractSimplicialComplex
      fun _ => (Finset.univ : Finset (Fin (n 1)))) :
    (∏ᶠ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        F.triangleWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ t.1.1 t.1.2.1 t.1.2.2 (c.2 t)) *
      ∏ᶠ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
        F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e.1.1 e.1.2 ⟨1, (c.1 e).1⟩ =
      if Restricts F.ι₀ c (m₀.colEquivSurface φ hγ hS c₀) ∧
          Restricts F.ι₁ c (m₁.colEquivSurface φ hγ hS c₁) then
        ∏ᶠ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          if ∃ e₀ : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
              e.1 = (F.ι₀ e₀.1.1, F.ι₀ e₀.1.2) then 1
          else _root_.StateSum.sphericalTrace k (S 1 (c.1 e).1) (𝟙 _)
      else 0 := by
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite F.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  let := Fintype.ofFinite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have hinjE : ∀ {N : ℕ} {M : XManifold.{u} X x 2} (m : Mark x M)
      {ι : Fin m.T.numVertices → Fin N}, Function.Injective ι →
      Function.Injective fun e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
        (ι e.1.1, ι e.1.2) := fun m ι hι e e' h =>
    Subtype.ext (Prod.ext (hι (congrArg Prod.fst h)) (hι (congrArg Prod.snd h)))
  have hinjT : ∀ {N : ℕ} {M : XManifold.{u} X x 2} (m : Mark x M)
      {ι : Fin m.T.numVertices → Fin N}, Function.Injective ι →
      Function.Injective fun t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
        (ι t.1.1, ι t.1.2.1, ι t.1.2.2) := fun m ι hι t t' h =>
    Subtype.ext (Prod.ext (hι (congrArg Prod.fst h)) (Prod.ext
      (hι (congrArg (fun p => p.2.1) h)) (hι (congrArg (fun p => p.2.2) h))))
  -- the weights on the triangles and edges
  have hw₀ : ∀ t t', t'.1 = (F.ι₀ t.1.1, F.ι₀ t.1.2.1, F.ι₀ t.1.2.2) →
      F.triangleWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ t'.1.1 t'.1.2.1 t'.1.2.2 (c.2 t') =
        if (c.2 t' : ℕ) = c₀.2 t then 1 else 0 := fun t t' h => by
    rw [Filling.triangleWeight, show (t'.1.1, t'.1.2.1, t'.1.2.2) = _ from h,
      (hinjT m₀ F.injective₀).extend_apply]
  have hw₁ : ∀ t t', t'.1 = (F.ι₁ t.1.1, F.ι₁ t.1.2.1, F.ι₁ t.1.2.2) →
      F.triangleWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ t'.1.1 t'.1.2.1 t'.1.2.2 (c.2 t') =
        if (c.2 t' : ℕ) = c₁.2 t then 1 else 0 := fun t t' h => by
    rw [Filling.triangleWeight, show (t'.1.1, t'.1.2.1, t'.1.2.2) = _ from h,
      Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst hr),
      (hinjT m₁ F.injective₁).extend_apply]
  have he₀ : ∀ e e', e'.1 = (F.ι₀ e.1.1, F.ι₀ e.1.2) →
      F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e'.1.1 e'.1.2 ⟨1, (c.1 e').1⟩ =
        if (c.1 e').1 = ((m₀.colEquivSurface φ hγ hS c₀).1 e).1 then 1 else 0 := fun e e' h => by
    refine (F.edgeWeight_simples φ (Reps.ofFamily hγ n S hS) c₀ c₁ _ _ (c.1 e').1).trans ?_
    rw [show (e'.1.1, e'.1.2) = _ from h,
      (hinjE m₀ F.injective₀).extend_apply, m₀.colEquivSurface_edge φ hγ hS]
    split_ifs <;> first | rfl | contradiction
  have he₁ : ∀ e e', e'.1 = (F.ι₁ e.1.1, F.ι₁ e.1.2) →
      F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e'.1.1 e'.1.2 ⟨1, (c.1 e').1⟩ =
        if (c.1 e').1 = ((m₁.colEquivSurface φ hγ hS c₁).1 e).1 then
          _root_.StateSum.sphericalTrace k (S 1 (c.1 e').1) (𝟙 _) else 0 := fun e e' h => by
    refine (F.edgeWeight_simples φ (Reps.ofFamily hγ n S hS) c₀ c₁ _ _ (c.1 e').1).trans ?_
    rw [show (e'.1.1, e'.1.2) = _ from h,
      Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst hr),
      (hinjE m₁ F.injective₁).extend_apply, m₁.colEquivSurface_edge φ hγ hS]
    rfl
  simp only [finprod_eq_prod_of_fintype]
  split_ifs with h
  · obtain ⟨⟨hE₀, hT₀⟩, hE₁, hT₁⟩ := h
    rw [Finset.prod_eq_one fun t _ => ?_, one_mul]
    · refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h₀ : ∃ e₀ : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          e.1 = (F.ι₀ e₀.1.1, F.ι₀ e₀.1.2)
      · obtain ⟨e₀, h₀'⟩ := h₀
        rw [if_pos ⟨e₀, h₀'⟩, he₀ e₀ e h₀', if_pos (hE₀ e₀ e h₀')]
      rw [if_neg h₀]
      by_cases h₁ : ∃ e₁ : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          e.1 = (F.ι₁ e₁.1.1, F.ι₁ e₁.1.2)
      · obtain ⟨e₁, h₁'⟩ := h₁
        rw [he₁ e₁ e h₁', if_pos (hE₁ e₁ e h₁')]
      refine (F.edgeWeight_simples φ (Reps.ofFamily hγ n S hS) c₀ c₁ _ _ (c.1 e).1).trans ?_
      rw [Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => h₀ ⟨r, hr.symm⟩,
        Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => h₁ ⟨r, hr.symm⟩]
      rfl
    · by_cases h₀ : ∃ r : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          t.1 = (F.ι₀ r.1.1, F.ι₀ r.1.2.1, F.ι₀ r.1.2.2)
      · obtain ⟨r, hr⟩ := h₀
        rw [hw₀ r t hr, if_pos ((hT₀ r t hr).trans (m₀.colEquivSurface_triangle φ hγ hS c₀ r))]
      by_cases h₁ : ∃ r : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          t.1 = (F.ι₁ r.1.1, F.ι₁ r.1.2.1, F.ι₁ r.1.2.2)
      · obtain ⟨r, hr⟩ := h₁
        rw [hw₁ r t hr, if_pos ((hT₁ r t hr).trans (m₁.colEquivSurface_triangle φ hγ hS c₁ r))]
      rw [Filling.triangleWeight, Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => h₀ ⟨r, hr.symm⟩,
        Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => h₁ ⟨r, hr.symm⟩]
  · simp only [Restricts, not_and_or, not_forall] at h
    rcases h with (⟨e, e', he, hne⟩ | ⟨t, t', ht, hne⟩) | ⟨e, e', he, hne⟩ | ⟨t, t', ht, hne⟩
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e')
        ((he₀ e e' he).trans (if_neg hne)))
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t')
        ((hw₀ t t' ht).trans (if_neg hne))) _
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e')
        ((he₁ e e' he).trans (if_neg hne)))
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t')
        ((hw₁ t t' ht).trans (if_neg hne))) _

/-- The weights of a coloured triangulated surface: `D⁻¹` for every vertex and the dimension of
the object for every edge. -/
def boundaryWeight {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (c : SurfaceColouring (neutralSimples hS) T) : k :=
  (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ T.numVertices *
    ∏ᶠ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      _root_.StateSum.sphericalTrace k (S 1 (c.1 e).1) (𝟙 _)

open Classical in
/-- The value of a filling is the state sum of its triangulation read from the outgoing end to
the incoming one. -/
theorem Filling.value_eq_relativeStateSum (F : Filling W m₀ m₁)
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ =
      relativeStateSum k (neutralSimples hS) Finset.univ
        F.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        (F.T.signedOrderings fun s => -F.sign s)
        m₁.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) F.ι₁
        m₀.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) F.ι₀
        (m₀.colEquivSurface φ hγ hS c₀) (m₁.colEquivSurface φ hγ hS c₁) := by
  rw [F.value_ofFamily φ hγ hS c₁ c₀]
  unfold relativeStateSum
  rw [colourDim_univ]
  refine congrArg₂ (· * ·) (congrArg (fun j : ℕ => (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^
    (j - m₀.T.numVertices)) (Fintype.card_fin F.T.numVertices).symm |>.trans
      (congrArg (fun j : ℕ => (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^
        (Fintype.card (Fin F.T.numVertices) - j)) (Fintype.card_fin m₀.T.numVertices).symm)) ?_
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  rw [← finsum_eq_sum_of_fintype]
  let eℓ : (F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (n 1)) ≃
      (F.T.complex.toPreAbstractSimplicialComplex.OrdEdge →
        {j : Fin (n 1) // j ∈ (Finset.univ : Finset (Fin (n 1)))}) :=
    Equiv.piCongrRight fun _ => (Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j).symm
  let e : (Σ ℓ : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (n 1),
      ∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle, Fin (Module.finrank k
        (S 1 (ℓ t.edge1) ⟶ S 1 (ℓ t.edge0) ⊗ S 1 (ℓ t.edge2)))) ≃
      Colouring k (neutralSimples hS) F.T.complex.toPreAbstractSimplicialComplex
        fun _ => (Finset.univ : Finset (Fin (n 1))) :=
    Equiv.sigmaCongr eℓ fun _ => Equiv.refl _
  refine Eq.trans ?_ (finsum_comp_equiv e)
  let := Fintype.ofFinite (F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (n 1))
  let := fun ℓ : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (n 1) =>
    Fintype.ofFinite (∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      Fin (Module.finrank k (S 1 (ℓ t.edge1) ⟶ S 1 (ℓ t.edge0) ⊗ S 1 (ℓ t.edge2))))
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc]
  refine Eq.trans (congrArg _ (F.prod_weights_eq φ hγ hS c₀ c₁ (e ⟨ℓ, s⟩))) ?_
  split_ifs with h h' h'
  exacts [rfl, absurd h.symm h', absurd h'.symm h, mul_zero _]

/-- **Over a trivial group the value of a filling is the state sum of its triangulation,
conjugated by the weights of the ends.** -/
theorem Filling.value_mul_boundaryWeight (F : Filling W m₀ m₁)
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
        boundaryWeight hS m₀.T (m₀.colEquivSurface φ hγ hS c₀) =
      F.toCobordismTriangulation.stateSum (neutralSimples hS)
          (m₁.colEquivSurface φ hγ hS c₁) (m₀.colEquivSurface φ hγ hS c₀) *
        boundaryWeight hS m₁.T (m₁.colEquivSurface φ hγ hS c₁) := by
  have hle : ∀ {N U : ℕ} {ι : Fin U → Fin N}, Function.Injective ι →
      Fintype.card (Fin U) ≤ Fintype.card (Fin N) := fun h => Fintype.card_le_of_injective _ h
  have key := relativeStateSum_exchange (neutralSimples hS)
    Finset.univ (fun _ => Finset.univ)
    (F.T.signedOrderings fun s => -F.sign s) (fun _ => Finset.univ) F.ι₁
    (fun _ => Finset.univ) F.ι₀
    (endEdge (L := m₁.T.complex.toPreAbstractSimplicialComplex)
      (K := F.T.complex.toPreAbstractSimplicialComplex) F.injective₁ F.lt₁ F.mem₁) (fun _ => rfl)
    (endEdge (L := m₀.T.complex.toPreAbstractSimplicialComplex)
      (K := F.T.complex.toPreAbstractSimplicialComplex) F.injective₀ F.lt₀ F.mem₀) (fun _ => rfl)
    (hle F.injective₁) (hle F.injective₀)
    (m₀.colEquivSurface φ hγ hS c₀) (m₁.colEquivSurface φ hγ hS c₁)
  rw [colourDim_univ, Fintype.card_fin, Fintype.card_fin] at key
  rw [F.value_eq_relativeStateSum φ hγ hS c₁ c₀, CobordismTriangulation.stateSum,
    FurtherTheory.fusionStateSum_of_subsingleton
      (FurtherTheory.isSemisimpleSpherical_of_isGFusion hγ)
      fun _ hX => FurtherTheory.existsUnique_iso_neutral hS hX]
  exact key

/-- The weights of coloured surfaces are not zero. -/
theorem boundaryWeight_ne_zero (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (c : SurfaceColouring (neutralSimples hS) T) :
    boundaryWeight hS T c ≠ 0 := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdEdge
  rw [boundaryWeight, finprod_eq_prod_of_fintype]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hD)) (Finset.prod_ne_zero_iff.2 fun e _ => ?_)
  have h : IsSimpleObject k (S 1 (c.1 e).1) := (hS 1).end_scalar _
  rw [_root_.StateSum.sphericalTrace_id]
  exact hγ.scalarDim_ne_zero h.id_ne_zero fun f => by
    obtain ⟨a, ha⟩ := h.exists_smul_id_eq f
    exact ⟨a, ha.symm⟩

/-- An entry of the state sum of the triangulation of a filling is that of the value conjugated
by the weights of the ends. -/
theorem Filling.stateSum_eq_value (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    (F : Filling W m₀ m₁) (c₁ : SurfaceColouring (neutralSimples hS) m₁.T)
    (c₀ : SurfaceColouring (neutralSimples hS) m₀.T) :
    F.toCobordismTriangulation.stateSum (neutralSimples hS) c₁ c₀ =
      (boundaryWeight hS m₁.T c₁)⁻¹ * (F.value φ (Reps.ofFamily hγ n S hS)).submatrix
          (m₁.colEquivSurface φ hγ hS).symm (m₀.colEquivSurface φ hγ hS).symm c₁ c₀ *
        boundaryWeight hS m₀.T c₀ := by
  obtain ⟨c₁, rfl⟩ := (m₁.colEquivSurface φ hγ hS).surjective c₁
  obtain ⟨c₀, rfl⟩ := (m₀.colEquivSurface φ hγ hS).surjective c₀
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc,
    F.value_mul_boundaryWeight φ hγ hS, mul_left_comm,
    inv_mul_cancel₀ (boundaryWeight_ne_zero hS hγ hD _ _), mul_one]

end HQFT.StateSum

end
