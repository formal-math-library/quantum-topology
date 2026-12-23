/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimTriangulation
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RimValue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.StateSum
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# A system with frozen rim and the state sum of a triangulation relative to its ends

The indicator of the colourings `c₀`, `c₁` at the middles of two subcomplexes turns the sum of the
system of a triangulation into the entry at `(c₁, c₀)` of its state sum relative to these ends,
times the weights of the vertices and edges of the outgoing one.

## Main definitions

* `FieldTheoryResults.RimSystem.endsFrozen`: the indicator of two colourings at their middles.

## Main results

* `FieldTheoryResults.RimSystem.rimValue_endsFrozen`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function Set
open FieldTheoryResults.HQFTComparison (rimValue)
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT HQFT.StateSum
open scoped Classical

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

variable {W : Type} [TopologicalSpace W] (U : TriangulationB W) {n₀ n₁ : ℕ}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {α₀ : K₀.OrdEdge → G}
  (f₀ : Fin n₀ → Fin U.numVertices) {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {α₁ : K₁.OrdEdge → G} (f₁ : Fin n₁ → Fin U.numVertices)

/-- The indicator of the colouring `c` at the middles of the subcomplex carried in by `f`. -/
def IsEndValue {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {α : K.OrdEdge → G}
    (f : Fin m → Fin U.numVertices)
    (c : Colouring k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K (allowed n α))
    (χ : W → Σ a, Fin (n a)) (s : W → ℕ) : Prop :=
  (∀ (e : K.OrdEdge) (e' : U.complex.toPreAbstractSimplicialComplex.OrdEdge),
      e'.1 = (f e.1.1, f e.1.2) → χ (edgePoint U e') = (c.1 e).1) ∧
    ∀ (t : K.OrdTriangle) (t' : U.complex.toPreAbstractSimplicialComplex.OrdTriangle),
      t'.1 = (f t.1.1, f t.1.2.1, f t.1.2.2) → s (trianglePoint U t') = c.2 t

/-- The indicator of two colourings at the middles of the two subcomplexes. -/
def endsFrozen
    (c₀ : Colouring k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K₀ (allowed n α₀))
    (c₁ : Colouring k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K₁ (allowed n α₁))
    (χ : W → Σ a, Fin (n a)) (s : W → ℕ) : k :=
  if IsEndValue hS U f₀ c₀ χ s ∧ IsEndValue hS U f₁ c₁ χ s then 1 else 0

variable {U} in
/-- Values extended from a colouring are those of an end exactly when it restricts to it. -/
theorem restricts_iff (hi : Injective (edgePoint U)) (hf : Injective (trianglePoint U)) {m : ℕ}
    {K : PreAbstractSimplicialComplex (Fin m)} {α : K.OrdEdge → G}
    (f : Fin m → Fin U.numVertices)
    (c : Colouring k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K (allowed n α))
    {A : U.complex.toPreAbstractSimplicialComplex.OrdEdge → Finset (Σ a, Fin (n a))}
    (l : U.complex.toPreAbstractSimplicialComplex.OrdEdge → Σ a, Fin (n a))
    (r : U.complex.toPreAbstractSimplicialComplex.OrdTriangle → ℕ) (b : W → Σ a, Fin (n a))
    (b' : W → ℕ) (hl : ∀ e, l e ∈ A e)
    {hr : ∀ t, r t < Module.finrank k ((_root_.StateSum.categoryModel k C).H
      (gradedSimples hS (l t.edge0).1 (l t.edge0).2) (gradedSimples hS (l t.edge1).1 (l t.edge1).2)
      (gradedSimples hS (l t.edge2).1 (l t.edge2).2))} :
    IsEndValue hS U f c (extend (edgePoint U) l b) (extend (trianglePoint U) r b') ↔
      Restricts (S := fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) (K := _) (A := A) f
        ⟨fun e => ⟨l e, hl e⟩, fun t => ⟨r t, hr t⟩⟩ c :=
  and_congr
    (forall_congr' fun e => forall_congr' fun e' => forall_congr' fun _ => by
      rw [hi.extend_apply])
    (forall_congr' fun t => forall_congr' fun t' => forall_congr' fun _ => by
      rw [hf.extend_apply])

variable {U} [Nonempty (Reps.ofFamily hγ n S hS).Label]

/-- **The sum with frozen ends on a triangulation** is the entry of its relative state sum times
the weights of the outgoing end. -/
theorem rimValue_endsFrozen (ε : U.Simplex 3 → ℤˣ)
    {deg : Fin U.numVertices → Fin U.numVertices → G}
    {β : U.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hβ : ∀ e, deg e.1.1 e.1.2 = (β e)⁻¹)
    (g₁ : K₁.OrdEdge ↪ U.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (hg₁ : ∀ e, (g₁ e).1 = (f₁ e.1.1, f₁ e.1.2)) (hn : n₁ ≤ U.numVertices)
    (c₀ : Colouring k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K₀ (allowed n α₀))
    (c₁ : Colouring k (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K₁ (allowed n α₁)) :
    rimValue (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
        (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun a b c => Finset.range ((Reps.ofFamily hγ n S hS).rank a b c))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
        (endsFrozen hS U f₀ f₁ c₀ c₁) U ε deg =
      orientedGradedStateSum (gradedSimples hS) U ε β K₀ α₀ f₀ K₁ α₁ f₁ c₁ c₀ *
        ((PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ n₁ *
          ∏ᶠ e, _root_.StateSum.sphericalTrace k (S (c₁.1 e).1.1 (c₁.1 e).1.2) (𝟙 _)) := by
  have key := relativeStateSum_mul_outgoing (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2)
    ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩) (allowed n β)
    (U.signedOrderings fun s => -ε s)
    (allowed n α₀) f₀ (allowed n α₁) f₁ g₁ hg₁ (by simpa using hn) c₁ c₀
  rw [colourDim_map, Fintype.card_fin, Fintype.card_fin] at key
  rw [orientedGradedStateSum_eq_relativeStateSum hγ hS]
  refine Eq.trans ?_ key.symm
  unfold rimValue
  refine congrArg _ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hcol : ∀ e : U.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (Reps.ofFamily hγ n S hS).labelsOfDegree (deg e.1.1 e.1.2) = allowed n β e :=
    fun e => by
      rw [hβ e]
      rfl
  have hi := injective_edgePoint U
  have hf := injective_trianglePoint U
  refine Finset.sum_bij'
    (fun x hx => ⟨fun e => ⟨x.1 e,
        hcol e ▸ Fintype.mem_piFinset.1 (Finset.mem_sigma.1 hx).1 e⟩,
      fun t => ⟨x.2 t, Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_sigma.1 hx).2 t)⟩⟩)
    (fun c _ => ⟨fun e => (c.1 e).1, fun t => c.2 t⟩) (fun _ _ => Finset.mem_univ _)
    (fun c _ => Finset.mem_sigma.2 ⟨Fintype.mem_piFinset.2 fun e =>
      (hcol e).symm ▸ (c.1 e).2, Fintype.mem_piFinset.2 fun t =>
        Finset.mem_range.2 (c.2 t).2⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun x hx => ?_
  obtain ⟨l, r⟩ := x
  have hl : ∀ e, l e ∈ allowed n β e := fun e =>
    hcol e ▸ Fintype.mem_piFinset.1 (Finset.mem_sigma.1 hx).1 e
  have hr : ∀ t, r t < (Reps.ofFamily hγ n S hS).rank (l t.edge0) (l t.edge1) (l t.edge2) :=
    fun t => Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_sigma.1 hx).2 t)
  have hend {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {α : K.OrdEdge → G}
      (f : Fin m → Fin U.numVertices) (c : Colouring k
        (fun j : Σ a, Fin (n a) => gradedSimples hS j.1 j.2) K (allowed n α)) :=
    restricts_iff hS hi hf f c (A := allowed n β) l r
      (fun _ => Classical.arbitrary (Reps.ofFamily hγ n S hS).Label)
      (fun _ => Classical.arbitrary ℕ) hl (hr := hr)
  by_cases h : IsEndValue hS U f₀ c₀
      (extend (edgePoint U) l fun _ => Classical.arbitrary (Reps.ofFamily hγ n S hS).Label)
      (extend (trianglePoint U) r fun _ => Classical.arbitrary ℕ) ∧
    IsEndValue hS U f₁ c₁
      (extend (edgePoint U) l fun _ => Classical.arbitrary (Reps.ofFamily hγ n S hS).Label)
      (extend (trianglePoint U) r fun _ => Classical.arbitrary ℕ)
  · refine (congrArg _ (congrArg (· * _) (if_pos h))).trans
      (Eq.trans ?_ (if_pos ⟨(hend f₀ c₀).1 h.1,
        (hend f₁ c₁).1 h.2⟩).symm)
    refine ((congrArg _ (one_mul _)).trans (mul_comm _ _)).trans (congrArg₂ (· * ·)
      (Eq.trans (Finset.prod_congr rfl fun σ' _ => ?_) (finprod_eq_prod_of_fintype _).symm)
      ((finprod_eq_prod_of_fintype _).symm.trans (finprod_congr fun e => rfl)))
    exact (Reps.tetrahedronWeight_eq_tetScalar hγ hS _ l _ rfl (fun t => ⟨r t, hr t⟩) σ').symm
  · exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (if_neg h) _)).trans
      (if_neg fun h' => h ⟨(hend f₀ c₀).2 h'.1,
        (hend f₁ c₁).2 h'.2⟩).symm

variable {B : Set W} {T : TetraSystem W B} {σ : Fin T.card ≃ U.Simplex 3}
  (hσ : ∀ t, (σ t).toSingular = T.cell t) (hcover : ∀ s ∈ U.faces, ∃ t, s ⊆ (σ t).1)
  (ρ : PathDegree W G)

end FieldTheoryResults.RimSystem

end
