/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Ends
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TriangulatedBoundary
import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.Lemmas.DefectTQFT.HQFT.BasisReps
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# The value of a filling is the relative state sum with holonomies

When the degrees of a mark are the inverses of given holonomies, its colourings are those of its
triangulation by the representatives of these degrees.  The value of a filling with such ends is
then the state sum of its triangulation with the holonomies, read from the outgoing end, so the
two are conjugate by the weights of the vertices and edges of the ends.

## Main definitions

* `HQFT.StateSum.gradedSimples`, `HQFT.StateSum.Mark.colEquivGraded`
* `HQFT.StateSum.gradedWeight`

## Main statements

* `HQFT.StateSum.Filling.orientedGradedStateSum_eq_value`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

/-- The representatives of all degrees as simple objects. -/
abbrev gradedSimples : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y} :=
  fun a i => ⟨S a i, (hS a).end_scalar i⟩

include hγ in
/-- The state sum with holonomies is the weighted sum over the allowed colourings. -/
theorem orientedGradedStateSum_eq_relativeStateSum {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (sign : T.Simplex 3 → ℤˣ)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) {n₀ n₁ : ℕ}
    (K₀ : PreAbstractSimplicialComplex (Fin n₀)) (α₀ : K₀.OrdEdge → G)
    (f₀ : Fin n₀ → Fin T.numVertices) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
    (α₁ : K₁.OrdEdge → G) (f₁ : Fin n₁ → Fin T.numVertices) :
    orientedGradedStateSum (gradedSimples hS) T sign α K₀ α₀ f₀ K₁ α₁ f₁ =
      relativeStateSum k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2)
        ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
        T.complex.toPreAbstractSimplicialComplex (allowed n α)
        (T.signedOrderings fun s => -sign s) K₀ (allowed n α₀) f₀ K₁ (allowed n α₁) f₁ :=
  FurtherTheory.fusionStateSum_eq (FurtherTheory.isGradedColours_of_isGFusion hγ hS) ..

/-- The allowed colours of an edge are those of the inverse of its holonomy. -/
theorem mem_allowed_iff {E : Type*} {α : E → G} {e : E} {j : Σ a, Fin (n a)} :
    j ∈ allowed n α e ↔ j.1 = (α e)⁻¹ := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
    rfl
  · obtain ⟨a, i⟩ := j
    rintro rfl
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)

/-- An injective map of vertices is injective on edges. -/
theorem injective_edge_pair {U N : ℕ} {K : PreAbstractSimplicialComplex (Fin U)}
    {ι : Fin U → Fin N} (hι : Function.Injective ι) :
    Function.Injective fun e : K.OrdEdge => (ι e.1.1, ι e.1.2) := fun _ _ h =>
  Subtype.ext (Prod.ext (hι (congrArg Prod.fst h)) (hι (congrArg Prod.snd h)))

/-- A sum over the labellings and the states is a sum over the colourings. -/
theorem finsum_colouring {J : Type*} {T : J → {Y : C // IsSimpleObject k Y}} {V : Type}
    [LinearOrder V] [Fintype V] {K : PreAbstractSimplicialComplex V} {A : K.OrdEdge → Finset J}
    (f : ∀ ℓ : ∀ e, {j // j ∈ A e}, (∀ t : K.OrdTriangle, Fin (Module.finrank k
      ((_root_.StateSum.categoryModel k C).H (T (ℓ t.edge0).1) (T (ℓ t.edge1).1)
        (T (ℓ t.edge2).1)))) → k)
    (g : (∀ e, {j // j ∈ A e}) → k) :
    (∑ᶠ ℓ, (∑ᶠ s, f ℓ s) * g ℓ) = ∑ c : Colouring k T K A, f c.1 c.2 * g c.1 := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTriangle
  rw [← finsum_eq_sum_of_fintype (fun c : Colouring k T K A => f c.1 c.2 * g c.1)]
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact (Fintype.sum_sigma fun c : Colouring k T K A => f c.1 c.2 * g c.1).symm.trans
    (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl)

variable {φ}

/-- The representatives of the degree of an edge are its allowed colours. -/
def Mark.edgeEquivGraded {M : XManifold.{u} X x 2} (m : Mark x M)
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : ∀ e, m.deg φ e.1.1 e.1.2 = (α e)⁻¹)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    Fin (n (m.deg φ e.1.1 e.1.2)) ≃ {j : Σ a, Fin (n a) // j ∈ allowed n α e} :=
  Equiv.ofBijective (fun i => ⟨⟨m.deg φ e.1.1 e.1.2, i⟩, mem_allowed_iff.2 (hα e)⟩)
    ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2, fun j =>
      ⟨Fin.cast (congrArg n ((mem_allowed_iff.1 j.2).trans (hα e).symm)) j.1.2, Subtype.ext
        (Sigma.ext ((mem_allowed_iff.1 j.2).trans (hα e).symm).symm ((Fin.heq_ext_iff
          (congrArg n ((mem_allowed_iff.1 j.2).trans (hα e).symm).symm)).2 rfl))⟩⟩

/-- The colourings of a mark are those of its triangulation by the representatives of the
inverses of the holonomies. -/
def Mark.colEquivGraded {M : XManifold.{u} X x 2} (m : Mark x M)
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : ∀ e, m.deg φ e.1.1 e.1.2 = (α e)⁻¹) :
    m.Col φ (Reps.ofFamily hγ n S hS) ≃ GradedColouring (gradedSimples hS) m.T α :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun e => m.edgeEquivGraded hα e) fun _ => Equiv.refl _

/-- The object of an edge in the two colourings. -/
theorem Mark.colEquivGraded_edge {M : XManifold.{u} X x 2} (m : Mark x M)
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : ∀ e, m.deg φ e.1.1 e.1.2 = (α e)⁻¹) (c : m.Col φ (Reps.ofFamily hγ n S hS))
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ((m.colEquivGraded hγ hS hα c).1 e).1 = m.label φ (Reps.ofFamily hγ n S hS) c.1 e :=
  rfl

/-- The state of a triangle in the two colourings. -/
theorem Mark.colEquivGraded_triangle {M : XManifold.{u} X x 2} (m : Mark x M)
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : ∀ e, m.deg φ e.1.1 e.1.2 = (α e)⁻¹) (c : m.Col φ (Reps.ofFamily hγ n S hS))
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ((m.colEquivGraded hγ hS hα c).2 t : ℕ) = (c.2 t : ℕ) :=
  rfl

/-- The weights of a coloured surface: the inverse of the dimension of the neutral component for
every vertex and the dimension of the object for every edge. -/
def gradedWeight {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (c : GradedColouring (gradedSimples hS) T α) : k :=
  (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ T.numVertices *
    ∏ᶠ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      _root_.StateSum.sphericalTrace k (S (c.1 e).1.1 (c.1 e).1.2) (𝟙 _)

/-- The weights of coloured surfaces are not zero. -/
theorem gradedWeight_ne_zero (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (c : GradedColouring (gradedSimples hS) T α) : gradedWeight hS T c ≠ 0 := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdEdge
  rw [gradedWeight, finprod_eq_prod_of_fintype]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hD)) (Finset.prod_ne_zero_iff.2 fun e _ => ?_)
  have h : IsSimpleObject k (S (c.1 e).1.1 (c.1 e).1.2) := (hS _).end_scalar _
  rw [_root_.StateSum.sphericalTrace_id]
  exact hγ.scalarDim_ne_zero h.id_ne_zero fun f => by
    obtain ⟨a, ha⟩ := h.exists_smul_id_eq f
    exact ⟨a, ha.symm⟩

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁) {α₀ : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
  {α₁ : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
  {β : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
  (hα₀ : ∀ e, m₀.deg φ e.1.1 e.1.2 = (α₀ e)⁻¹) (hα₁ : ∀ e, m₁.deg φ e.1.1 e.1.2 = (α₁ e)⁻¹)
  (hβ : ∀ e, F.deg φ e.1.1 e.1.2 = (β e)⁻¹)

open Classical in
include hβ in
/-- The weight of a label vanishes outside the allowed colours of its edge. -/
theorem Filling.edgeWeight_eq_zero (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS))
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS))
    (e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (j : Σ a, Fin (n a)) (hj : j ∉ allowed n β e) :
    F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e.1.1 e.1.2 j = 0 := by
  replace hj : j.1 ≠ F.deg φ e.1.1 e.1.2 := fun h => hj (mem_allowed_iff.2 (h.trans (hβ e)))
  unfold Filling.edgeWeight
  by_cases h₀ : ∃ r : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (F.ι₀ r.1.1, F.ι₀ r.1.2) = (e.1.1, e.1.2)
  · obtain ⟨r, hr⟩ := h₀
    rw [← hr, (injective_edge_pair F.injective₀).extend_apply]
    exact if_neg fun h => hj (by
      rw [h, ← show F.deg φ (F.ι₀ r.1.1) (F.ι₀ r.1.2) = F.deg φ e.1.1 e.1.2 from
        congrArg (fun p => F.deg φ p.1 p.2) hr, F.deg_ι₀ φ r.2.2]
      rfl)
  rw [Function.extend_apply' _ _ _ h₀]
  by_cases h₁ : ∃ r : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (F.ι₁ r.1.1, F.ι₁ r.1.2) = (e.1.1, e.1.2)
  · obtain ⟨r, hr⟩ := h₁
    rw [← hr, (injective_edge_pair F.injective₁).extend_apply]
    exact if_neg fun h => hj (by
      rw [h, ← show F.deg φ (F.ι₁ r.1.1) (F.ι₁ r.1.2) = F.deg φ e.1.1 e.1.2 from
        congrArg (fun p => F.deg φ p.1 p.2) hr, F.deg_ι₁ φ r.2.2]
      rfl)
  rw [Function.extend_apply' _ _ _ h₁]
  exact if_neg hj

open Classical in
include hβ in
/-- The frozen weights multiply to the weights of the edges outside the incoming end if the
colouring restricts to the two given ones and to zero otherwise. -/
theorem Filling.prod_weights_eq_graded (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS))
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS))
    (c : GradedColouring (gradedSimples hS) F.T β) :
    (∏ᶠ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        F.triangleWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ t.1.1 t.1.2.1 t.1.2.2 (c.2 t)) *
      ∏ᶠ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
        F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e.1.1 e.1.2 (c.1 e).1 =
      if Restricts F.ι₀ c (m₀.colEquivGraded hγ hS hα₀ c₀) ∧
          Restricts F.ι₁ c (m₁.colEquivGraded hγ hS hα₁ c₁) then
        ∏ᶠ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          if ∃ e₀ : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
              e.1 = (F.ι₀ e₀.1.1, F.ι₀ e₀.1.2) then 1
          else _root_.StateSum.sphericalTrace k (S (c.1 e).1.1 (c.1 e).1.2) (𝟙 _)
      else 0 := by
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite F.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  let := Fintype.ofFinite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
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
      F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e'.1.1 e'.1.2 (c.1 e').1 =
        if (c.1 e').1 = ((m₀.colEquivGraded hγ hS hα₀ c₀).1 e).1 then 1 else 0 := fun e e' h => by
    rw [Filling.edgeWeight, show (e'.1.1, e'.1.2) = _ from h,
      (injective_edge_pair F.injective₀).extend_apply, m₀.colEquivGraded_edge hγ hS hα₀]
    split_ifs <;> first | rfl | contradiction
  have he₁ : ∀ e e', e'.1 = (F.ι₁ e.1.1, F.ι₁ e.1.2) →
      F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e'.1.1 e'.1.2 (c.1 e').1 =
        if (c.1 e').1 = ((m₁.colEquivGraded hγ hS hα₁ c₁).1 e).1 then
          _root_.StateSum.sphericalTrace k (S (c.1 e').1.1 (c.1 e').1.2) (𝟙 _) else 0 :=
    fun e e' h => by
    rw [Filling.edgeWeight, show (e'.1.1, e'.1.2) = _ from h,
      Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst hr),
      (injective_edge_pair F.injective₁).extend_apply, m₁.colEquivGraded_edge hγ hS hα₁]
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
      rw [Filling.edgeWeight, Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => h₀ ⟨r, hr.symm⟩,
        Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => h₁ ⟨r, hr.symm⟩,
        if_pos ((mem_allowed_iff.1 (c.1 e).2).trans (hβ e).symm)]
      rfl
    · by_cases h₀ : ∃ r : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          t.1 = (F.ι₀ r.1.1, F.ι₀ r.1.2.1, F.ι₀ r.1.2.2)
      · obtain ⟨r, hr⟩ := h₀
        rw [hw₀ r t hr, if_pos ((hT₀ r t hr).trans (m₀.colEquivGraded_triangle hγ hS hα₀ c₀ r))]
      by_cases h₁ : ∃ r : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          t.1 = (F.ι₁ r.1.1, F.ι₁ r.1.2.1, F.ι₁ r.1.2.2)
      · obtain ⟨r, hr⟩ := h₁
        rw [hw₁ r t hr, if_pos ((hT₁ r t hr).trans (m₁.colEquivGraded_triangle hγ hS hα₁ c₁ r))]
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

open Classical in
include hβ in
/-- The value of a filling is the state sum of its triangulation read from the outgoing end to
the incoming one. -/
theorem Filling.value_eq_orientedGradedStateSum
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ =
      orientedGradedStateSum (gradedSimples hS) F.T F.sign β
        m₁.T.complex.toPreAbstractSimplicialComplex α₁ F.ι₁
        m₀.T.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
        (m₀.colEquivGraded hγ hS hα₀ c₀) (m₁.colEquivGraded hγ hS hα₁ c₁) := by
  have hK : ∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, IsFaceOf t σ := fun t => by
    obtain ⟨s, hs, hts, hcard⟩ := F.T.exists_tetrahedron_superset t.verts_mem
    obtain ⟨w, hws, hwt⟩ : ∃ w ∈ s, w ∉ t.verts := by
      by_contra h
      push Not at h
      have := Finset.card_le_card h
      rw [t.card_verts, hcard] at this
      omega
    obtain ⟨σ, -, hσ⟩ := exists_tetrahedron_of_insert t hwt
      ((F.T.complex.isRelLowerSet_faces hs).2
        (Finset.insert_subset hws hts) (Finset.insert_nonempty _ _))
    exact ⟨σ, hσ⟩
  rw [orientedGradedStateSum_eq_relativeStateSum hγ hS]
  unfold Filling.value relativeStateSum
  rw [Reps.positionalSum_ofFamily_allowed hγ hS hK (allowed n β) _ _
    (fun e j hj => F.edgeWeight_eq_zero hγ hS hβ c₀ c₁ e j hj), colourDim_map]
  refine congrArg₂ (· * ·) (by rw [Fintype.card_fin, Fintype.card_fin]; rfl) ?_
  refine (finsum_colouring (T := fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2)
    (A := allowed n β) _ _).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [mul_assoc]
  refine Eq.trans (congrArg _ (F.prod_weights_eq_graded hγ hS hα₀ hα₁ hβ c₀ c₁ c)) ?_
  split_ifs with h h' h'
  exacts [rfl, absurd h.symm h', absurd h'.symm h, mul_zero _]

include hβ in
/-- **The state sum of the triangulation of a filling with its holonomies is its value,
conjugated by the weights of the ends.** -/
theorem Filling.orientedGradedStateSum_eq_value
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    orientedGradedStateSum (gradedSimples hS) F.T F.sign β
        m₀.T.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
        m₁.T.complex.toPreAbstractSimplicialComplex α₁ F.ι₁
        (m₁.colEquivGraded hγ hS hα₁ c₁) (m₀.colEquivGraded hγ hS hα₀ c₀) =
      (gradedWeight hS m₁.T (m₁.colEquivGraded hγ hS hα₁ c₁))⁻¹ *
          F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
        gradedWeight hS m₀.T (m₀.colEquivGraded hγ hS hα₀ c₀) := by
  have hle : ∀ {N U : ℕ} {ι : Fin U → Fin N}, Function.Injective ι →
      Fintype.card (Fin U) ≤ Fintype.card (Fin N) := fun h => Fintype.card_le_of_injective _ h
  have key := relativeStateSum_exchange (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2)
    ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩) (allowed n β)
    (F.T.signedOrderings fun s => -F.sign s) (allowed n α₁) F.ι₁
    (allowed n α₀) F.ι₀
    (endEdge (L := m₁.T.complex.toPreAbstractSimplicialComplex)
      (K := F.T.complex.toPreAbstractSimplicialComplex) F.injective₁ F.lt₁ F.mem₁) (fun _ => rfl)
    (endEdge (L := m₀.T.complex.toPreAbstractSimplicialComplex)
      (K := F.T.complex.toPreAbstractSimplicialComplex) F.injective₀ F.lt₀ F.mem₀) (fun _ => rfl)
    (hle F.injective₁) (hle F.injective₀)
    (m₀.colEquivGraded hγ hS hα₀ c₀) (m₁.colEquivGraded hγ hS hα₁ c₁)
  rw [colourDim_map, Fintype.card_fin, Fintype.card_fin] at key
  rw [mul_assoc, F.value_eq_orientedGradedStateSum hγ hS hα₀ hα₁ hβ c₁ c₀]
  have key' : orientedGradedStateSum (gradedSimples hS) F.T F.sign β
        m₁.T.complex.toPreAbstractSimplicialComplex α₁ F.ι₁
        m₀.T.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
        (m₀.colEquivGraded hγ hS hα₀ c₀) (m₁.colEquivGraded hγ hS hα₁ c₁) *
          gradedWeight hS m₀.T (m₀.colEquivGraded hγ hS hα₀ c₀) =
      orientedGradedStateSum (gradedSimples hS) F.T F.sign β
        m₀.T.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
        m₁.T.complex.toPreAbstractSimplicialComplex α₁ F.ι₁
        (m₁.colEquivGraded hγ hS hα₁ c₁) (m₀.colEquivGraded hγ hS hα₀ c₀) *
          gradedWeight hS m₁.T (m₁.colEquivGraded hγ hS hα₁ c₁) := by
    rw [orientedGradedStateSum_eq_relativeStateSum hγ hS,
      orientedGradedStateSum_eq_relativeStateSum hγ hS]
    exact key
  rw [key', mul_left_comm, inv_mul_cancel₀ (gradedWeight_ne_zero hS hγ hD m₁.T _), mul_one]

end HQFT.StateSum

end
