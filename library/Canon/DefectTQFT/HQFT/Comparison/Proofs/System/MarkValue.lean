/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkEnds
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimReps
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimValue
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.FillingValue
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RimInvariance

/-!
# A system whose rim is two marks has the value of a filling

With the degrees of paths to the base point that extend those of two marks, a glued oriented
system whose free faces are the triangles of the marks has, with their colourings frozen, the
value of every filling at these colourings, times the weights of the incoming mark.

## Main definitions

* `FieldTheoryResults.RimSystem.pathsDegree`: the degrees of paths for paths to the base point at all points.
* `FieldTheoryResults.RimSystem.markFrozen`: the indicator of two colourings of marks at their middles.

## Main results

* `FieldTheoryResults.RimSystem.rimValue_markFrozen`: the sum on the triangulation of a filling.
* `FieldTheoryResults.RimSystem.exists_paths_extending`: paths at all points that extend those of marks.
* `FieldTheoryResults.RimSystem.systemSumWith_markFrozen`: the value of a system.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function Set HQFT
  HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.HQFTComparison (rimValue)
open scoped Manifold Classical

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degrees of paths for paths to the base point at all points: their holonomies. -/
def pathsDegree {M : Type} [TopologicalSpace M] (g : C(M, X)) (η : ∀ p, Path (g p) x) :
    PathDegree M G where
  deg {a b} p := holonomy φ g (η a) (η b) p
  deg_congr h := holonomy_congr φ g (.refl _) (.refl _) h
  deg_trans {a b c} p q := holonomy_trans φ g (η a) (η b) (η c) p q

/-- On the edges of a triangulation they are the edge degrees of the paths at its vertices. -/
theorem onEdges_pathsDegree {M : Type} [TopologicalSpace M] (g : C(M, X))
    (η : ∀ p, Path (g p) x) (U : TriangulationB M) :
    (pathsDegree φ g η).onEdges U = edgeDegree φ U g fun a => η (U.vertex a) := rfl

variable {W : XCobordism.{0} X x 2} {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

section Frozen

variable (R : Reps k γ)

/-- The values at the middles carried into the cobordism are those of a colouring of a mark. -/
def IsMarkValue {M : XManifold.{0} X x 2} (m : Mark x M) (incl : M.M → W.W) (c : m.Col φ R)
    (χ : W.W → R.Label) (s : W.W → ℕ) : Prop :=
  (∀ e, χ (incl (edgePoint m.T e)) = m.label φ R c.1 e) ∧
    ∀ t, s (incl (trianglePoint m.T t)) = c.2 t

/-- The indicator of colourings of marks of the two bases at their middles. -/
def markFrozen {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (c₀ : m₀.Col φ R)
    (c₁ : m₁.Col φ R) (χ : W.W → R.Label) (s : W.W → ℕ) : k :=
  if IsMarkValue φ R m₁ W.incl₁ c₁ χ s ∧ IsMarkValue φ R m₀ W.incl₀ c₀ χ s then 1 else 0

/-- The indicator sees the boundary only. -/
theorem isRimFunctional_markFrozen {B : Set W.W} (hB : B = (𝓡∂ 3).boundary W.W)
    {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) :
    IsRimFunctional B (markFrozen φ R c₀ c₁) := fun χ χ' s s' h h' => by
  have h₀ : ∀ p, W.incl₀ p ∈ B := fun p => hB ▸ W.range_union.subset (Or.inl ⟨p, rfl⟩)
  have h₁ : ∀ p, W.incl₁ p ∈ B := fun p => hB ▸ W.range_union.subset (Or.inr ⟨p, rfl⟩)
  refine if_congr (and_congr (and_congr (forall_congr' fun e => ?_) (forall_congr' fun t => ?_))
    (and_congr (forall_congr' fun e => ?_) (forall_congr' fun t => ?_))) rfl rfl
  exacts [Eq.congr_left (h (h₁ _)), Eq.congr_left (h' (h₁ _)), Eq.congr_left (h (h₀ _)),
    Eq.congr_left (h' (h₀ _))]

end Frozen

variable (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

/-- The two indicators agree on the ends of a triangulation. -/
theorem isEndValue_iff_isMarkValue {M : XManifold.{0} X x 2} {m : Mark x M}
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : ∀ e, m.deg φ e.1.1 e.1.2 = (α e)⁻¹) {incl : M.M → W.W} {U : TriangulationB W.W}
    {κ : Fin m.T.numVertices → Fin U.numVertices} (hκ : Function.Injective κ)
    (hlt : ∀ a b, a < b → {a, b} ∈ m.T.faces → κ a < κ b)
    (hmem : ∀ s ∈ m.T.faces, s.image κ ∈ U.faces)
    (happ : ∀ (y : m.T.complex.stdRealization) (y' : U.complex.stdRealization),
      (∀ u, (y' : Fin U.numVertices → ℝ) (κ u) = (y : Fin m.T.numVertices → ℝ) u) →
        U.toHomeomorph y' = incl (m.T.toHomeomorph y))
    (c : m.Col φ (Reps.ofFamily hγ n S hS)) (χ : W.W → (Reps.ofFamily hγ n S hS).Label)
    (s : W.W → ℕ) :
    IsEndValue hS U κ (m.colEquivGraded hγ hS hα c) χ s ↔
      IsMarkValue φ (Reps.ofFamily hγ n S hS) m incl c χ s := by
  refine and_congr ⟨fun h e => ?_, fun h e e' he => ?_⟩ ⟨fun h t => ?_, fun h t t' ht => ?_⟩
  · let e' : U.complex.toPreAbstractSimplicialComplex.OrdEdge :=
      ⟨(κ e.1.1, κ e.1.2), hlt _ _ e.2.1 e.2.2, by simpa using hmem _ e.2.2⟩
    rw [← edgePoint_mem_range hκ happ (e := e) (e' := e') rfl, h e e' rfl]
    rfl
  · rw [edgePoint_mem_range hκ happ he, h e]
    rfl
  · let t' : U.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
      ⟨(κ t.1.1, κ t.1.2.1, κ t.1.2.2), hlt _ _ t.2.1 t.edge2.2.2, hlt _ _ t.2.2.1 t.edge0.2.2,
        by simpa using hmem _ t.2.2.2⟩
    rw [← trianglePoint_mem_range hκ happ (f := t) (f' := t') rfl, h t t' rfl]
    rfl
  · rw [trianglePoint_mem_range hκ happ ht, h t]
    rfl

variable [Nonempty (Reps.ofFamily hγ n S hS).Label] {m₀ : Mark x W.xBase₀}
  {m₁ : Mark x W.xBase₁}

/-- **The frozen sum on the triangulation of a filling** is its value times the weights of the
incoming mark. -/
theorem rimValue_markFrozen (F : Filling W m₀ m₁) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS))
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) :
    rimValue (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
        (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun a b e => Finset.range ((Reps.ofFamily hγ n S hS).rank a b e))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
        (markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁) F.T F.sign (F.deg φ) =
      F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
        gradedWeight hS m₀.T
          (m₀.colEquivGraded hγ hS (α := fun e => (m₀.deg φ e.1.1 e.1.2)⁻¹)
            (fun _ => (inv_inv _).symm) c₀) := by
  have e₀ : ∀ e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m₀.deg φ e.1.1 e.1.2 = ((m₀.deg φ e.1.1 e.1.2)⁻¹)⁻¹ := fun e => (inv_inv _).symm
  have e₁ : ∀ e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m₁.deg φ e.1.1 e.1.2 = ((m₁.deg φ e.1.1 e.1.2)⁻¹)⁻¹ := fun e => (inv_inv _).symm
  have eF : ∀ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      F.deg φ e.1.1 e.1.2 = ((F.deg φ e.1.1 e.1.2)⁻¹)⁻¹ := fun e => (inv_inv _).symm
  let g₁ : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge ↪
      F.T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => ⟨(F.ι₀ e.1.1, F.ι₀ e.1.2), F.lt₀ _ _ e.2.1 e.2.2,
      by simpa using F.mem₀ _ e.2.2⟩, fun a b h =>
        Subtype.ext (Prod.ext (F.injective₀ (congrArg (fun z => z.1.1) h))
          (F.injective₀ (congrArg (fun z => z.1.2) h)))⟩
  have hΦ : markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁ = endsFrozen hS F.T F.ι₁ F.ι₀
      (m₁.colEquivGraded hγ hS e₁ c₁) (m₀.colEquivGraded hγ hS e₀ c₀) := by
    funext χ s
    exact if_congr (and_congr
      (isEndValue_iff_isMarkValue φ hγ hS e₁ F.injective₁ F.lt₁ F.mem₁ F.apply₁ c₁ χ s).symm
      (isEndValue_iff_isMarkValue φ hγ hS e₀ F.injective₀ F.lt₀ F.mem₀ F.apply₀ c₀ χ s).symm)
      rfl rfl
  rw [hΦ, rimValue_endsFrozen hγ hS F.ι₁ F.ι₀ F.sign eF g₁ (fun _ => rfl)
    (Fintype.card_fin m₀.T.numVertices ▸ Fintype.card_fin F.T.numVertices ▸
      Fintype.card_le_of_injective _ F.injective₀)]
  exact congrArg₂ (· * ·)
    (F.value_eq_orientedGradedStateSum hγ hS e₀ e₁ eF c₁ c₀).symm rfl

omit [Nonempty (Reps.ofFamily hγ n S hS).Label] in
/-- In a path connected target there are paths at all points that extend those of two marks. -/
theorem exists_paths_extending [PathConnectedSpace X] (m₀ : Mark x W.xBase₀)
    (m₁ : Mark x W.xBase₁) :
    ∃ η : ∀ p, Path (W.charMap p) x,
      (∀ v, ∃ h : W.xBase₀.charMap (m₀.T.vertex v) = W.charMap (W.incl₀ (m₀.T.vertex v)),
        ((η (W.incl₀ (m₀.T.vertex v))).cast h rfl).Homotopic (m₀.path v)) ∧
      ∀ v, ∃ h : W.xBase₁.charMap (m₁.T.vertex v) = W.charMap (W.incl₁ (m₁.T.vertex v)),
        ((η (W.incl₁ (m₁.T.vertex v))).cast h rfl).Homotopic (m₁.path v) := by
  have hex : ∀ p, ∃ q : Path (W.charMap p) x,
      (∀ v, W.incl₀ (m₀.T.vertex v) = p → ∃ h : W.xBase₀.charMap (m₀.T.vertex v) = W.charMap p,
        (q.cast h rfl).Homotopic (m₀.path v)) ∧
      ∀ v, W.incl₁ (m₁.T.vertex v) = p → ∃ h : W.xBase₁.charMap (m₁.T.vertex v) = W.charMap p,
        (q.cast h rfl).Homotopic (m₁.path v) := by
    intro p
    by_cases h₀ : ∃ v, W.incl₀ (m₀.T.vertex v) = p
    · obtain ⟨v, rfl⟩ := h₀
      refine ⟨(m₀.path v).cast rfl rfl, fun v' hv' => ?_, fun v' hv' =>
        absurd hv' fun h => Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h⟩⟩
      obtain rfl := m₀.T.vertex_injective (W.isClosedEmbedding₀.injective hv')
      exact ⟨rfl, .refl _⟩
    by_cases h₁ : ∃ v, W.incl₁ (m₁.T.vertex v) = p
    · obtain ⟨v, rfl⟩ := h₁
      refine ⟨(m₁.path v).cast rfl rfl, fun v' hv' => absurd ⟨v', hv'⟩ h₀, fun v' hv' => ?_⟩
      obtain rfl := m₁.T.vertex_injective (W.isClosedEmbedding₁.injective hv')
      exact ⟨rfl, .refl _⟩
    · exact ⟨PathConnectedSpace.somePath _ _, fun v hv => absurd ⟨v, hv⟩ h₀,
        fun v hv => absurd ⟨v, hv⟩ h₁⟩
  choose η hη₀ hη₁ using hex
  exact ⟨η, fun v => hη₀ _ v rfl, fun v => hη₁ _ v rfl⟩

/-- **A system whose rim is two marks has the value of a filling.** -/
theorem systemSumWith_markFrozen {B : Set W.W} (hB : B = (𝓡∂ 3).boundary W.W)
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) (η : ∀ p, Path (W.charMap p) x)
    (hη₀ : ∀ v, ∃ h : W.xBase₀.charMap (m₀.T.vertex v) = W.charMap (W.incl₀ (m₀.T.vertex v)),
      ((η (W.incl₀ (m₀.T.vertex v))).cast h rfl).Homotopic (m₀.path v))
    (hη₁ : ∀ v, ∃ h : W.xBase₁.charMap (m₁.T.vertex v) = W.charMap (W.incl₁ (m₁.T.vertex v)),
      ((η (W.incl₁ (m₁.T.vertex v))).cast h rfl).Homotopic (m₁.path v))
    {T : TetraSystem W.W B} (hT : T.IsGlued) (hor : T.IsOriented W.orientation.toOrientation)
    (hfree : Orbifold.freeFaces T = markFaces m₀ m₁) (F : Filling W m₀ m₁)
    (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) :
    systemSumWith (pathsDegree φ W.charMap η) T (Reps.ofFamily hγ n S hS).gp
        (Reps.ofFamily hγ n S hS).gn (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun a b e => Finset.range ((Reps.ofFamily hγ n S hS).rank a b e))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
        (markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁) =
      F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
        gradedWeight hS m₀.T
          (m₀.colEquivGraded hγ hS (α := fun e => (m₀.deg φ e.1.1 e.1.2)⁻¹)
            (fun _ => (inv_inv _).symm) c₀) := by
  obtain ⟨T', U, σ, κ₀, κ₁, hT', hsum, hσ, hcover, hε, hκ₀, hκ₁, hκ, hfull, h₀, h₁⟩ :=
    exists_markTriangulation (pathsDegree φ W.charMap η) hB (labelsOfDegree_nonempty _)
      (fun P h4 hsub => (Reps.ofFamily hγ n S hS).isPatternIdentity hγ hD ⟨_, h4⟩
        ⟨0, Finset.mem_compl.2 fun h0 => absurd (hsub h0) (by decide)⟩) hT hor hfree
  refine (hsum _ (isRimFunctional_markFrozen φ _ hB c₀ c₁)).symm.trans
    (Eq.trans ?_ (rimValue_markFrozen φ hγ hS F c₀ c₁))
  refine (systemSumWith_eq_sum_triangulation hσ hcover _ _ _ _ _ _ _ hT' _).trans ?_
  refine Eq.trans (congrArg (rimValue (W := W.W) (G := G) (Reps.ofFamily hγ n S hS).gp
    (Reps.ofFamily hγ n S hS).gn (Reps.ofFamily hγ n S hS).labelsOfDegree
    (fun a b e => Finset.range ((Reps.ofFamily hγ n S hS).rank a b e))
    (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
    (markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁) U
    (fun s => if T'.positive (σ.symm s) then -1 else 1)) (onEdges_pathsDegree φ W.charMap η U)) ?_
  refine FieldTheoryResults.HQFTComparison.eq_filling_of_isChangeInvariant φ
    (FieldTheoryResults.HQFTComparison.isChangeInvariant_rimValue (o := W.orientation.toOrientation)
      (isRimFunctional_markFrozen φ (Reps.ofFamily hγ n S hS) rfl c₀ c₁)
      (labelsOfDegree_nonempty _) fun _ hP hP' =>
        (Reps.ofFamily hγ n S hS).isPatternIdentity hγ hD hP hP') F hε hκ hfull
    (fun a b h _ => hκ₀ h) (fun a b h _ => hκ₁ h) h₀ h₁ (fun a => η (U.vertex a))
    (fun u => ?_) fun u => ?_
  · have e : U.vertex (κ₀ u) = W.incl₀ (m₀.T.vertex u) :=
      HQFT.StateSum.vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) h₀
        hκ₀.injective u
    rw [e]
    exact hη₀ u
  · have e : U.vertex (κ₁ u) = W.incl₁ (m₁.T.vertex u) :=
      HQFT.StateSum.vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) h₁
        hκ₁.injective u
    rw [e]
    exact hη₁ u

end FieldTheoryResults.RimSystem

end
