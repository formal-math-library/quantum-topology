/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSubdivision
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.HQFT.StateSum.Filling
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeEnds
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# A system whose rim is two marks becomes a triangulation with these marks as full ends

When the free faces of a glued oriented system of a cobordism are the triangles of marks of its
two bases, some triangulation has the same sums with all rim functionals, the fundamental signs,
and the two marks as full ends in their orders.

## Main definitions

* `FieldTheoryResults.RimSystem.markFaces`: the maps of the triangles of two marks.

## Main results

* `FieldTheoryResults.RimSystem.exists_markTriangulation`: the triangulation.
* `FieldTheoryResults.RimSystem.edgePoint_mem_range`, `FieldTheoryResults.RimSystem.trianglePoint_mem_range`:
  the middles of the ends lie on the boundary.
-/

open Function Set HQFT HQFT.StateSum AbstractSimplicialComplex
open StateSum (IsPatternIdentity)
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {X : Type*} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  (m₀ : Mark x W.xBase₀) (m₁ : Mark x W.xBase₁)

/-- The maps of the triangles of the marks of the two bases. -/
def markFaces : Set (stdSimplex ℝ (Fin 3) → W.W) :=
  range (fun r : m₀.T.Simplex 2 => W.incl₀ ∘ r.toSingular) ∪
    range fun r : m₁.T.Simplex 2 => W.incl₁ ∘ r.toSingular

variable {m₀ m₁} {B : Set W.W} {G : Type w'} [Group G] (ρ : PathDegree W.W G) {k : Type*}
  [Field k] {J I₀ : Type*} [Nonempty J] [Nonempty I₀] {gp gn : StateSum.TetWeights k J I₀}
  {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k} {c₀ : k}

/-- **A system whose rim is two marks has the sums of a triangulation with these marks as full
ends.** -/
theorem exists_markTriangulation (hB : B = (𝓡∂ 3).boundary W.W) (hcol : ∀ g, (col g).Nonempty)
    (hid : ∀ P : Finset (Fin 5), Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      IsPatternIdentity gp gn col st d c₀ P)
    {T : TetraSystem W.W B} (hT : T.IsGlued) (hor : T.IsOriented W.orientation.toOrientation)
    (hfree : Orbifold.freeFaces T = markFaces m₀ m₁) :
    ∃ (T' : TetraSystem W.W B) (U : TriangulationB W.W) (σ : Fin T'.card ≃ U.Simplex 3)
      (κ₀ : Fin m₀.T.numVertices → Fin U.numVertices)
      (κ₁ : Fin m₁.T.numVertices → Fin U.numVertices),
      T'.IsGlued ∧
      (∀ Φ, IsRimFunctional B Φ → systemSumWith ρ T' gp gn col st d c₀ Φ =
        systemSumWith ρ T gp gn col st d c₀ Φ) ∧
      (∀ t, (σ t).toSingular = T'.cell t) ∧ (∀ s ∈ U.faces, ∃ t, s ⊆ (σ t).1) ∧
      Manifold.IsFundamentalCycle W.orientation.toOrientation
        (U.signedChain fun s => if T'.positive (σ.symm s) then -1 else 1) ∧
      StrictMono κ₀ ∧ StrictMono κ₁ ∧
      Injective (Fin.addCases (motive := fun _ => Fin U.numVertices) κ₀ κ₁) ∧
      (∀ s, s.image (Fin.addCases (motive := fun _ => Fin U.numVertices) κ₀ κ₁) ∈ U.faces ↔
        s ∈ (m₀.T.sum m₁.T).faces) ∧
      (∀ (y : m₀.T.complex.stdRealization) (y' : U.complex.stdRealization),
        (∀ u, (y' : Fin U.numVertices → ℝ) (κ₀ u) = (y : Fin m₀.T.numVertices → ℝ) u) →
          U.toHomeomorph y' = W.incl₀ (m₀.T.toHomeomorph y)) ∧
      (∀ (y : m₁.T.complex.stdRealization) (y' : U.complex.stdRealization),
        (∀ u, (y' : Fin U.numVertices → ℝ) (κ₁ u) = (y : Fin m₁.T.numVertices → ℝ) u) →
          U.toHomeomorph y' = W.incl₁ (m₁.T.toHomeomorph y)) := by
  subst hB
  obtain ⟨ε₀, hε₀⟩ := m₀.isOfClass.exists_signedChain_isFundamentalCycle
    (toClosedSurface W.xBase₀).orientation (d := 1) finrank_euclideanSpace_fin
  obtain ⟨ε₁, hε₁⟩ := m₁.isOfClass.exists_signedChain_isFundamentalCycle
    (toClosedSurface W.xBase₁).orientation (d := 1) finrank_euclideanSpace_fin
  let τ : OrderedTriangulation (toClosedSurface W.xBase₀) := ⟨m₀.T, m₀.isOfClass, ε₀, hε₀⟩
  let τ' : OrderedTriangulation (toClosedSurface W.xBase₁) := ⟨m₁.T, m₁.isOfClass, ε₁, hε₁⟩
  let Wb := cobordismBordism W
  have hin : ∀ m : W.xBase₀.M, Wb.inEnd m = W.incl₀ m := cobordismBordism_inCollar W
  have hout : ∀ m : W.xBase₁.M, Wb.outEnd m = W.incl₁ m := cobordismBordism_outCollar W
  have hends : Orbifold.freeFaces T = Orbifold.endFaces Wb τ τ' := by
    rw [hfree, markFaces, Orbifold.endFaces]
    exact congrArg₂ (· ∪ ·) (congrArg range (funext fun r => funext fun q => (hin _).symm))
      (congrArg range (funext fun r => funext fun q => (hout _).symm))
  obtain ⟨T', U, σ, hT', hor', hF, hsum, hσ, hcover, hfull, hord⟩ :=
    exists_triangulation_systemSumWith W.orientation.toOrientation ρ rfl hcol
      (hends ▸ Orbifold.isSimplicialRim_endFaces Wb τ τ') hid hT hor
  obtain ⟨κ₀, κ₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
    Orbifold.exists_fullEnds (W := Wb) (τ := τ) (τ' := τ') hσ hcover (hF.trans hends) hfull hord
  set κ : Fin (m₀.T.numVertices + m₁.T.numVertices) → Fin U.numVertices :=
    Fin.addCases (motive := fun _ => Fin U.numVertices) κ₀ κ₁ with hκ
  have hl : ∀ a, κ (Fin.castAdd _ a) = κ₀ a := fun a => Fin.addCases_left a
  have hr : ∀ a, κ (Fin.natAdd _ a) = κ₁ a := fun a => Fin.addCases_right a
  refine ⟨T', U, σ, κ₀, κ₁, hT', hsum, hσ, hcover, ?_, h₁, h₂, fun a b e => ?_, fun s => ?_,
    fun y y' h => (h₇ y y' h).trans (hin _), fun y y' h => (h₈ y y' h).trans (hout _)⟩
  · refine (congrArg (Manifold.IsFundamentalCycle W.orientation.toOrientation) ?_).mpr hor'
    refine (σ.sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    simp only [Equiv.symm_apply_apply, TriangulationB.Simplex.toSSet, hσ]
    cases T'.positive t <;> rfl
  · induction a using Fin.addCases <;> induction b using Fin.addCases
    exacts [congrArg _ (h₁.injective ((hl _).symm.trans (e.trans (hl _)))),
      absurd ((hl _).symm.trans (e.trans (hr _))) (h₅ _ _),
      absurd ((hl _).symm.trans (e.symm.trans (hr _))) (h₅ _ _),
      congrArg _ (h₂.injective ((hr _).symm.trans (e.trans (hr _))))]
  · have hs₀ : ∀ t : Finset (Fin m₀.T.numVertices),
        (t.image (Fin.castAdd m₁.T.numVertices)).image κ = t.image κ₀ := fun t => by
      rw [Finset.image_image]
      exact congrArg (fun f => t.image f) (funext hl)
    have hs₁ : ∀ t : Finset (Fin m₁.T.numVertices),
        (t.image (Fin.natAdd m₀.T.numVertices)).image κ = t.image κ₁ := fun t => by
      rw [Finset.image_image]
      exact congrArg (fun f => t.image f) (funext hr)
    constructor
    · intro hs
      by_cases hside : ∀ a ∈ s, ∃ u, Fin.castAdd _ u = a
      · have e : (Finset.univ.filter fun u => Fin.castAdd _ u ∈ s).image (Fin.castAdd _) = s := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, hua⟩ => hua ▸ hu, fun ha => by
            obtain ⟨u, rfl⟩ := hside a ha
            exact ⟨u, ha, rfl⟩⟩
        rw [← e, hs₀] at hs
        rw [← e]
        exact (m₀.T.mem_sum_faces m₁.T).2 (Or.inl ⟨_, (h₃ _).1 hs, rfl⟩)
      · have hall : ∀ a ∈ s, ∃ u, Fin.natAdd _ u = a := fun a ha => by
          induction a using Fin.addCases with
          | right u => exact ⟨u, rfl⟩
          | left u =>
            push Not at hside
            obtain ⟨b, hb, hbne⟩ := hside
            induction b using Fin.addCases with
            | left v => exact absurd rfl (hbne v)
            | right v =>
              refine absurd ?_ (h₆ u v)
              refine U.down_closed _ hs _ ?_ (Finset.insert_nonempty _ _)
              exact Finset.insert_subset (hl u ▸ Finset.mem_image_of_mem κ ha)
                (Finset.singleton_subset_iff.2 (hr v ▸ Finset.mem_image_of_mem κ hb))
        have e : (Finset.univ.filter fun u => Fin.natAdd _ u ∈ s).image (Fin.natAdd _) = s := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, hua⟩ => hua ▸ hu, fun ha => by
            obtain ⟨u, rfl⟩ := hall a ha
            exact ⟨u, ha, rfl⟩⟩
        rw [← e, hs₁] at hs
        rw [← e]
        exact (m₀.T.mem_sum_faces m₁.T).2 (Or.inr ⟨_, (h₄ _).1 hs, rfl⟩)
    · intro hs
      rcases (m₀.T.mem_sum_faces m₁.T).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [hs₀]
        exact (h₃ t).2 ht
      · rw [hs₁]
        exact (h₄ t).2 ht

variable {U : TriangulationB W.W}

/-- The middles of the edges of a subcomplex carried onto a base lie in it. -/
theorem edgePoint_mem_range {Y : Type} [TopologicalSpace Y] {Q : TriangulationB Y} {incl : Y → W.W}
    {κ : Fin Q.numVertices → Fin U.numVertices} (hκ : Injective κ)
    (happ : ∀ (y : Q.complex.stdRealization) (y' : U.complex.stdRealization),
      (∀ u, (y' : Fin U.numVertices → ℝ) (κ u) = (y : Fin Q.numVertices → ℝ) u) →
        U.toHomeomorph y' = incl (Q.toHomeomorph y))
    {e : Q.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {e' : U.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (he : e'.1 = (κ e.1.1, κ e.1.2)) : edgePoint U e' = incl (edgePoint Q e) := by
  refine happ _ _ fun u => ?_
  have hf : (![e'.1.1, e'.1.2] : Fin 2 → Fin U.numVertices) = κ ∘ ![e.1.1, e.1.2] := by
    funext i
    rw [he]
    fin_cases i <;> rfl
  show (stdSimplex.map ![e'.1.1, e'.1.2] stdSimplex.barycenter : Fin U.numVertices → ℝ) (κ u) =
    (stdSimplex.map ![e.1.1, e.1.2] stdSimplex.barycenter : Fin Q.numVertices → ℝ) u
  rw [hf, ← stdSimplex.map_comp_apply]
  exact Orbifold.map_apply_of_injective hκ _ _

/-- The middles of the triangles of a subcomplex carried onto a base lie in it. -/
theorem trianglePoint_mem_range {Y : Type} [TopologicalSpace Y] {Q : TriangulationB Y}
    {incl : Y → W.W} {κ : Fin Q.numVertices → Fin U.numVertices} (hκ : Injective κ)
    (happ : ∀ (y : Q.complex.stdRealization) (y' : U.complex.stdRealization),
      (∀ u, (y' : Fin U.numVertices → ℝ) (κ u) = (y : Fin Q.numVertices → ℝ) u) →
        U.toHomeomorph y' = incl (Q.toHomeomorph y))
    {f : Q.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    {f' : U.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (hf' : f'.1 = (κ f.1.1, κ f.1.2.1, κ f.1.2.2)) :
    trianglePoint U f' = incl (trianglePoint Q f) := by
  refine happ _ _ fun u => ?_
  have hf : (![f'.1.1, f'.1.2.1, f'.1.2.2] : Fin 3 → Fin U.numVertices) =
      κ ∘ ![f.1.1, f.1.2.1, f.1.2.2] := by
    funext i
    rw [hf']
    fin_cases i <;> rfl
  show (stdSimplex.map ![f'.1.1, f'.1.2.1, f'.1.2.2] stdSimplex.barycenter :
      Fin U.numVertices → ℝ) (κ u) =
    (stdSimplex.map ![f.1.1, f.1.2.1, f.1.2.2] stdSimplex.barycenter :
      Fin Q.numVertices → ℝ) u
  rw [hf, ← stdSimplex.map_comp_apply]
  exact Orbifold.map_apply_of_injective hκ _ _

end FieldTheoryResults.RimSystem

end
