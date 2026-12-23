/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TriangulatedBoundary
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePrism
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RimValue

/-!
# The ordered faces of the cylinder in twelve tetrahedra

By the numbers of the vertices, the cylinder over the tetrahedral sphere has twelve edges in its
two ends and ten inside, eight triangles in its ends and twenty inside.  The signs of a
fundamental cycle have one of two patterns, and flat degrees come from a potential at the
vertices, all of which are neighbours of `0`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.edgeKeys_prismNamed`, `FieldTheoryResults.SurgeryHQFT.triangleKeys_prismNamed`,
  `FieldTheoryResults.SurgeryHQFT.tetKeys_prismNamed`: the ordered faces.
* `FieldTheoryResults.SurgeryHQFT.exists_sign_prismNamed`: the signs.
* `FieldTheoryResults.SurgeryHQFT.edgeDegree_spherePrism`: the potential.
-/

open Set Function AlgebraicTopology HQFT HQFT.StateSum FieldTheoryResults.HQFTComparison
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The edges in the ends. -/
def endEdges : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)}

/-- The edges inside. -/
def innerEdges : Finset (ℕ × ℕ) :=
  {(0, 4), (0, 5), (0, 6), (0, 7)} ∪
    ({(2, 5)} ∪ ({(2, 7)} ∪ ({(1, 7)} ∪ ({(1, 5)} ∪ ({(3, 7)} ∪ {(2, 6)})))))

/-- The triangles in the ends. -/
def endTriangles : Finset (ℕ × ℕ × ℕ) :=
  {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7)}

/-- The triangles inside. -/
def innerTriangles : Finset (ℕ × ℕ × ℕ) :=
  {(0, 4, 5), (0, 4, 6), (0, 4, 7), (0, 5, 6), (0, 5, 7), (0, 6, 7)} ∪
    ({(0, 2, 5)} ∪ ({(2, 5, 7), (0, 2, 7)} ∪ ({(1, 2, 7), (0, 1, 7)} ∪
      ({(1, 5, 7), (1, 2, 5), (0, 1, 5)} ∪
        ({(2, 3, 7), (1, 3, 7), (0, 3, 7)} ∪ {(2, 6, 7), (2, 5, 6), (0, 2, 6)})))))

/-- The tetrahedra with the sign of `0456`. -/
def evenTets : Finset (Fin 4 → ℕ) :=
  {![0, 4, 5, 6], ![0, 4, 6, 7], ![1, 2, 5, 7], ![0, 1, 5, 7], ![0, 1, 2, 5], ![0, 2, 3, 7]}

/-- The tetrahedra with the other sign. -/
def oddTets : Finset (Fin 4 → ℕ) :=
  {![0, 4, 5, 7], ![2, 5, 6, 7], ![0, 2, 6, 7], ![0, 2, 5, 6], ![1, 2, 3, 7], ![0, 1, 3, 7]}

/-- No edge of the cylinder joins `a` below `b`: in base eight, the number with the digits `a` and
`b` is one of `14`, `16`, `24`, `34`, `35` and `36`, the places of the ones in the mask. -/
def isMissing (a b : ℕ) : Bool :=
  Nat.testBit 0x70105000 (8 * a + b)

/-- The missing edges by the layers of their ends. -/
theorem isMissing_iff : ∀ u v : Fin (4 + 4), isMissing u v = true ↔
    (Equiv.swap 1 2 (Equiv.swap 5 6 u)).val < 4 ∧ 4 ≤ (Equiv.swap 1 2 (Equiv.swap 5 6 v)).val ∧
      (Equiv.swap 1 2 (Equiv.swap 5 6 v)).val < (Equiv.swap 1 2 (Equiv.swap 5 6 u)).val + 4 := by
  decide +kernel

/-- The projection to the sphere by numbers. -/
theorem val_prismProj (v : Fin (4 + 4)) : (TriangulationB.prismProj 4 v).val = v.val % 4 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · rw [TriangulationB.prismProj_castAdd, Fin.val_castAdd, Nat.mod_eq_of_lt i.2]
  · rw [TriangulationB.prismProj_natAdd, Fin.val_natAdd, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]

/-- **The faces by their vertices.** -/
theorem isPrismFace_iff {s : Finset (Fin (4 + 4))} : IsPrismFace s ↔ s.Nonempty ∧
    (∃ i < 4, ∀ v ∈ s, v.val % 4 ≠ i) ∧ ∀ u ∈ s, ∀ v ∈ s, isMissing u v = false := by
  refine and_congr ?_ (and_congr ?_ ⟨fun h u hu v hv => ?_, fun h a b ha hb => ?_⟩)
  · rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.image_eq_empty]
  · rw [Ne, Finset.eq_univ_iff_forall, not_forall]
    simp only [Finset.mem_image, not_exists, not_and, ← val_prismProj]
    exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, fun v hv e => h v hv (Fin.ext e)⟩,
      fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, fun v hv e => h v hv (congrArg Fin.val e)⟩⟩
  · by_contra hne
    obtain ⟨h₁, h₂, h₃⟩ := (isMissing_iff u v).1 (by simpa using hne)
    exact absurd h₃ (not_lt.2 ((Nat.le_sub_iff_add_le h₂).1 (Fin.le_def.1
      (h ⟨(middleSwap v).val - 4, Nat.sub_lt_left_of_lt_add h₂ (middleSwap v).2⟩
        ⟨(middleSwap u).val, h₁⟩
        (Finset.mem_image.2 ⟨v, hv, Fin.ext (Nat.add_sub_cancel' h₂).symm⟩)
        (Finset.mem_image.2 ⟨u, hu, rfl⟩)))))
  · obtain ⟨v, hv, ev⟩ := Finset.mem_image.1 ha
    obtain ⟨u, hu, eu⟩ := Finset.mem_image.1 hb
    by_contra hab
    refine Bool.false_ne_true ((h u hu v hv).symm.trans ((isMissing_iff u v).2 ?_))
    have ev' : Equiv.swap 1 2 (Equiv.swap 5 6 v) = Fin.natAdd 4 a := ev
    have eu' : Equiv.swap 1 2 (Equiv.swap 5 6 u) = Fin.castAdd 4 b := eu
    rw [ev', eu', Fin.val_natAdd, Fin.val_castAdd, add_comm 4]
    exact ⟨b.2, Nat.le_add_left 4 a, Nat.add_lt_add_right (not_le.1 hab) 4⟩

/-- A list of numbers of vertices has no missing edge and lies over a face of the sphere. -/
def prismTest (l : List ℕ) : Bool :=
  (l.all fun a => l.all fun b => !isMissing a b) &&
    (List.range 4).any fun i => l.all fun a => a % 4 != i

/-- A nonempty list that passes the test spans a face. -/
theorem isPrismFace_of_prismTest (l : List (Fin (4 + 4))) (hl : l ≠ [])
    (h : prismTest (l.map Fin.val) = true) : IsPrismFace l.toFinset := by
  simp only [prismTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, bne_iff_ne,
    Bool.not_eq_true'] at h
  exact isPrismFace_iff.2 ⟨List.toFinset_nonempty_iff l |>.2 hl, by simpa using h.2,
    fun u hu v hv => h.1 u (List.mem_toFinset.1 hu) v (List.mem_toFinset.1 hv)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  (h : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ M)

/-- The cylinder with the numbers as names. -/
abbrev prismNamed : NamedTriangulation (DefectTQFT.PrismSpace 2 M) ℕ :=
  ⟨spherePrism h, Fin.valEmbedding⟩

/-- The pairs of neighbours by numbers. -/
theorem image_prismEdges : ((Finset.univ : Finset (Fin (4 + 4) × Fin (4 + 4))).filter fun x =>
    x.1 < x.2 ∧ IsPrismFace {x.1, x.2}).image (fun x => (x.1.val, x.2.val)) =
      endEdges ∪ innerEdges := by
  have hT : ∀ x ∈ endEdges ∪ innerEdges, x.1 < x.2 ∧ x.2 < 8 ∧ prismTest [x.1, x.2] = true := by
    decide +kernel
  have hF : ((List.range 8).all fun b => (List.range b).all fun a =>
      isMissing a b || decide ((a, b) ∈ endEdges ∪ innerEdges)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hF
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, h⟩, rfl⟩
    exact (hF b b.2 a hab).resolve_left fun e => by
      simp [(isPrismFace_iff.1 h).2.2 a (by simp) b (by simp)] at e
  · intro hx
    obtain ⟨h₁, h₂, h₃⟩ := hT x hx
    exact ⟨(⟨x.1, h₁.trans h₂⟩, ⟨x.2, h₂⟩), ⟨h₁, by
      simpa using isPrismFace_of_prismTest [⟨x.1, h₁.trans h₂⟩, ⟨x.2, h₂⟩] (by simp) h₃⟩, rfl⟩

/-- **The ordered edges.** -/
theorem edgeKeys_prismNamed : edgeKeys (prismNamed h) = endEdges ∪ innerEdges := by
  rw [← image_prismEdges]
  ext x
  simp only [edgeKeys, Finset.mem_image, Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.1, ⟨e.2.1, (mem_spherePrism h).1 e.2.2⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hf⟩, rfl⟩
    exact ⟨⟨q, hq, (mem_spherePrism h).2 hf⟩, rfl⟩

/-- The triples spanning faces by numbers. -/
theorem image_prismTriangles :
    ((Finset.univ : Finset (Fin (4 + 4) × Fin (4 + 4) × Fin (4 + 4))).filter fun x =>
      x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ IsPrismFace {x.1, x.2.1, x.2.2}).image
      (fun x => (x.1.val, x.2.1.val, x.2.2.val)) = endTriangles ∪ innerTriangles := by
  have hT : ∀ x ∈ endTriangles ∪ innerTriangles, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 8 ∧
      prismTest [x.1, x.2.1, x.2.2] = true := by
    decide +kernel
  have hF : ((List.range 8).all fun c => (List.range c).all fun b => isMissing b c ||
      (List.range b).all fun a => isMissing a b || isMissing a c ||
        decide ((a, b, c) ∈ endTriangles ∪ innerTriangles)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hF
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨hab, hbc, h⟩, rfl⟩
    have hm := (isPrismFace_iff.1 h).2.2
    exact ((hF c c.2 b hbc).resolve_left (by simp [hm b (by simp) c (by simp)]) a
      hab).resolve_left (by simp [hm a (by simp) b (by simp), hm a (by simp) c (by simp)])
  · intro hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hT x hx
    have h₂' := h₂.trans h₃
    exact ⟨(⟨x.1, h₁.trans h₂'⟩, ⟨x.2.1, h₂'⟩, ⟨x.2.2, h₃⟩), ⟨h₁, h₂, by
      simpa using isPrismFace_of_prismTest [⟨x.1, h₁.trans h₂'⟩, ⟨x.2.1, h₂'⟩, ⟨x.2.2, h₃⟩]
        (by simp) h₄⟩, rfl⟩

/-- **The ordered triangles.** -/
theorem triangleKeys_prismNamed :
    triangleKeys (prismNamed h) = endTriangles ∪ innerTriangles := by
  rw [← image_prismTriangles]
  ext x
  simp only [triangleKeys, Finset.mem_image, Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.1, ⟨e.2.1, e.2.2.1, (mem_spherePrism h).1 e.2.2.2⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hq', hf⟩, rfl⟩
    exact ⟨⟨q, hq, hq', (mem_spherePrism h).2 hf⟩, rfl⟩

/-- The quadruples spanning faces by numbers. -/
theorem image_prismTets : ((Finset.univ :
      Finset (Fin (4 + 4) × Fin (4 + 4) × Fin (4 + 4) × Fin (4 + 4))).filter fun x =>
      x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
        IsPrismFace {x.1, x.2.1, x.2.2.1, x.2.2.2}).image
      (fun x => (![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val] : Fin 4 → ℕ)) =
    evenTets ∪ oddTets := by
  have hT : ∀ g ∈ evenTets ∪ oddTets, g 0 < g 1 ∧ g 1 < g 2 ∧ g 2 < g 3 ∧ g 3 < 8 ∧
      prismTest [g 0, g 1, g 2, g 3] = true := by
    decide +kernel
  have hF : ((List.range 8).all fun d => (List.range d).all fun c => isMissing c d ||
      (List.range c).all fun b => isMissing b c || isMissing b d ||
        (List.range b).all fun a => isMissing a b || isMissing a c || isMissing a d ||
          ((List.range 4).all fun i => a % 4 == i || b % 4 == i || c % 4 == i || d % 4 == i) ||
            decide (![a, b, c, d] ∈ evenTets ∪ oddTets)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hF
  ext g
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, ⟨hab, hbc, hcd, h⟩, rfl⟩
    obtain ⟨-, ⟨i, hi, hne⟩, hm⟩ := isPrismFace_iff.1 h
    refine ((((hF d d.2 c hcd).resolve_left (by simp [hm c (by simp) d (by simp)]) b
      hbc).resolve_left (by simp [hm b (by simp) c (by simp), hm b (by simp) d (by simp)]) a
      hab).resolve_left fun e => e.elim (by simp [hm a (by simp) b (by simp),
        hm a (by simp) c (by simp), hm a (by simp) d (by simp)]) fun e => ?_)
    have := e i hi
    simp [hne a (by simp), hne b (by simp), hne c (by simp), hne d (by simp)] at this
  · intro hg
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hT g hg
    have h₃' := h₃.trans h₄
    have h₂' := h₂.trans h₃'
    exact ⟨(⟨g 0, h₁.trans h₂'⟩, ⟨g 1, h₂'⟩, ⟨g 2, h₃'⟩, ⟨g 3, h₄⟩), ⟨h₁, h₂, h₃, by
      simpa using isPrismFace_of_prismTest [⟨g 0, h₁.trans h₂'⟩, ⟨g 1, h₂'⟩, ⟨g 2, h₃'⟩, ⟨g 3, h₄⟩]
        (by simp) h₅⟩, FinVec.etaExpand_eq g⟩

/-- **The ordered tetrahedra.** -/
theorem tetKeys_prismNamed : tetKeys (prismNamed h) = evenTets ∪ oddTets := by
  rw [← image_prismTets]
  ext g
  simp only [tetKeys, Finset.mem_image, Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.1, (mem_spherePrism h).1 x.2.2.2.2⟩, funext fun i => ?_⟩
    fin_cases i <;> rfl
  · rintro ⟨q, ⟨hq, hq', hq'', hf⟩, rfl⟩
    refine ⟨⟨q, hq, hq', hq'', (mem_spherePrism h).2 hf⟩, funext fun i => ?_⟩
    fin_cases i <;> rfl

/-- Every ordered edge of the cylinder spans a face with `0`. -/
theorem isPrismFace_insert_zero : ∀ a b : Fin (4 + 4), a < b → IsPrismFace {a, b} →
    IsPrismFace {0, a, b} := by
  have hF : ((List.range 8).all fun b => (List.range b).all fun a =>
      isMissing a b || prismTest [0, a, b]) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at hF
  intro a b hab h
  simpa using isPrismFace_of_prismTest [0, a, b] (by simp) ((hF b b.2 a hab).resolve_left
    (by simp [(isPrismFace_iff.1 h).2.2 a (by simp) b (by simp)]))

/-- **The degrees come from a potential.** -/
theorem edgeDegree_spherePrism {X : Type v'} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
    (φ : FundamentalGroup.Concat X x ≃* G) (g : C(DefectTQFT.PrismSpace 2 M, X))
    (γ : ∀ v, Path (g ((spherePrism h).vertex v)) x)
    (e : (spherePrism h).complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeDegree φ (spherePrism h) g γ e.1.1 e.1.2 =
      edgeDegree φ (spherePrism h) g γ (⟨0, Nat.succ_pos 7⟩ : Fin (4 + 4)) e.1.2 *
        (edgeDegree φ (spherePrism h) g γ (⟨0, Nat.succ_pos 7⟩ : Fin (4 + 4)) e.1.1)⁻¹ := by
  rw [edgeDegree_trans φ (spherePrism h) g γ (a := (⟨0, Nat.succ_pos 7⟩ : Fin (4 + 4)))
    (b := e.1.1) (c := e.1.2) ((mem_spherePrism h).2
      (isPrismFace_insert_zero _ _ e.2.1 ((mem_spherePrism h).1 e.2.2))), mul_inv_cancel_right]

/-- The sign of a tetrahedron, by numbers. -/
private theorem push_prismNamed_vertex (ε : (spherePrism h).Simplex 3 → ℤˣ)
    (u : (spherePrism h).Simplex 3) :
    push (prismNamed h).name (signedTuples (spherePrism h) ε) (Fin.val ∘ u.vertex) =
      (ε u : ℤ) := by
  have hj : Function.Injective (fun y : (spherePrism h).Simplex 3 × Equiv.Perm (Fin 4) =>
      (y.1.vertex : Fin 4 → _) ∘ ⇑y.2) := by
    rintro ⟨s, σ⟩ ⟨t, τ⟩ e
    have hs : s = t := Subtype.ext (Finset.coe_injective
      ((Finset.range_orderEmbOfFin s.1 s.2.2).symm.trans
        ((σ.surjective.range_comp s.vertex).symm.trans
          ((congrArg Set.range e).trans ((τ.surjective.range_comp t.vertex).trans
            (Finset.range_orderEmbOfFin t.1 t.2.2))))))
    subst hs
    exact congrArg (Prod.mk s) (Equiv.ext fun i => s.vertex.injective (congrFun e i))
  change push Fin.val (signedTuples (spherePrism h) ε) (Fin.val ∘ u.vertex) = (ε u : ℤ)
  simp only [push, signedTuples]
  refine (Function.Injective.extend_apply Fin.val_injective.comp_left _ _ _).trans ?_
  exact (hj.extend_apply _ _ (u, 1)).trans (by simp)

variable [T2Space M] [CompactSpace M]

/-- The signs of two tetrahedra with a common triangle, by numbers. -/
theorem sign_add_sign_eq_zero (ε : (spherePrism h).Simplex 3 → ℤˣ)
    (hε : singularChainBoundary (DefectTQFT.PrismSpace 2 M) 3 ((spherePrism h).signedChain ε) ∈
      singularChainsIn (DefectTQFT.PrismSpace 2 M)
        ((𝓡∂ 3).boundary (DefectTQFT.PrismSpace 2 M)) 2)
    (q q' : Fin 4 → Fin (4 + 4)) (i i' : Fin 4)
    (hq : StrictMono q ∧ IsPrismFace (Finset.univ.image q))
    (hq' : StrictMono q' ∧ IsPrismFace (Finset.univ.image q'))
    (hne : Finset.univ.image q ≠ Finset.univ.image q')
    (he : (Finset.univ.image q).erase (q i) = (Finset.univ.image q').erase (q' i')) :
    (-1) ^ (i : ℕ) * push (prismNamed h).name (signedTuples (spherePrism h) ε) (Fin.val ∘ q) +
      (-1) ^ (i' : ℕ) * push (prismNamed h).name (signedTuples (spherePrism h) ε) (Fin.val ∘ q')
        = 0 := by
  have mk : ∀ r : Fin 4 → Fin (4 + 4), StrictMono r → IsPrismFace (Finset.univ.image r) →
      ∃ s : (spherePrism h).Simplex 3, s.1 = Finset.univ.image r ∧ (s.vertex : Fin 4 → _) = r :=
    fun r hr hf => by
      have hc : (Finset.univ.image r).card = 3 + 1 := by
        rw [Finset.card_image_of_injective _ hr.injective, Finset.card_fin]
      exact ⟨⟨_, (mem_spherePrism h).2 hf, hc⟩, rfl,
        (Finset.orderEmbOfFin_unique hc (fun j => Finset.mem_image_of_mem r (Finset.mem_univ j))
          hr).symm⟩
  obtain ⟨s, hs, hv⟩ := mk q hq.1 hq.2
  obtain ⟨s', hs', hv'⟩ := mk q' hq'.1 hq'.2
  have hval : ∀ (u : (spherePrism h).Simplex 3),
      push (prismNamed h).name (signedTuples (spherePrism h) ε) (Fin.val ∘ u.vertex) =
        (ε u : ℤ) := push_prismNamed_vertex h ε
  have : T2Space (DefectTQFT.PrismSpace 2 M) := inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × M))
  have : CompactSpace (DefectTQFT.PrismSpace 2 M) :=
    inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1 × M))
  have := (spherePrism h).neg_one_pow_mul_add_eq_zero_of_boundary_mem ε hε
    (s := s) (s' := s') (i := i) (i' := i')
    (fun e => hne (hs ▸ hs' ▸ congrArg Subtype.val e))
    (by rw [hs, hs', hv, hv']; exact he)
  rwa [← hval s, ← hval s', hv, hv'] at this

/-- **The signs.**  Those of the even tetrahedra are one, those of the odd ones the opposite. -/
theorem exists_sign_prismNamed (ε : (spherePrism h).Simplex 3 → ℤˣ)
    (hε : singularChainBoundary (DefectTQFT.PrismSpace 2 M) 3 ((spherePrism h).signedChain ε) ∈
      singularChainsIn (DefectTQFT.PrismSpace 2 M)
        ((𝓡∂ 3).boundary (DefectTQFT.PrismSpace 2 M)) 2) :
    ∃ σ : Bool,
      (∀ g ∈ evenTets,
        decide (push (prismNamed h).name (signedTuples (spherePrism h) ε) g = -1) = σ) ∧
      ∀ g ∈ oddTets,
        decide (push (prismNamed h).name (signedTuples (spherePrism h) ε) g = -1) = !σ := by
  have rel := sign_add_sign_eq_zero h ε hε
  have h₁ := rel ![0, 4, 5, 6] ![0, 2, 5, 6] 1 1 (by decide) (by decide) (by decide) (by decide)
  have h₂ := rel ![0, 4, 5, 6] ![0, 4, 6, 7] 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₃ := rel ![0, 4, 5, 6] ![0, 4, 5, 7] 3 3 (by decide) (by decide) (by decide) (by decide)
  have h₄ := rel ![0, 4, 5, 7] ![0, 1, 5, 7] 1 1 (by decide) (by decide) (by decide) (by decide)
  have h₅ := rel ![0, 1, 5, 7] ![0, 1, 3, 7] 2 2 (by decide) (by decide) (by decide) (by decide)
  have h₆ := rel ![0, 1, 5, 7] ![0, 1, 2, 5] 3 2 (by decide) (by decide) (by decide) (by decide)
  have h₇ := rel ![0, 1, 5, 7] ![1, 2, 5, 7] 0 1 (by decide) (by decide) (by decide) (by decide)
  have h₈ := rel ![1, 2, 5, 7] ![2, 5, 6, 7] 0 2 (by decide) (by decide) (by decide) (by decide)
  have h₉ := rel ![1, 2, 5, 7] ![1, 2, 3, 7] 2 2 (by decide) (by decide) (by decide) (by decide)
  have h₁₀ := rel ![0, 2, 5, 6] ![0, 2, 6, 7] 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₁₁ := rel ![0, 2, 6, 7] ![0, 2, 3, 7] 2 2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s, hs, hv⟩ : ∃ s : (spherePrism h).Simplex 3, True ∧
      (Fin.val ∘ (s.vertex : Fin 4 → _) : Fin 4 → ℕ) = ![0, 4, 5, 6] := by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1
      ((tetKeys_prismNamed h).symm ▸ (by decide : ![0, 4, 5, 6] ∈ evenTets ∪ oddTets) :
        (![0, 4, 5, 6] : Fin 4 → ℕ) ∈ tetKeys (prismNamed h))
    obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun x
    refine ⟨s, trivial, ?_⟩
    rw [← hx, show (s.vertex : Fin 4 → _) = x.toFun from (Finset.orderEmbOfFin_unique s.2.2
      (fun i => by simp [hs]) (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i; exacts [x.2.1, x.2.2.1, x.2.2.2.1])).symm]
    rfl
  have h0 : push (prismNamed h).name (signedTuples (spherePrism h) ε) ![0, 4, 5, 6] = 1 ∨ push
      (prismNamed h).name (signedTuples (spherePrism h) ε) ![0, 4, 5, 6] = -1 := by
    have : push (prismNamed h).name (signedTuples (spherePrism h) ε) (Fin.val ∘ s.vertex) =
        (ε s : ℤ) := push_prismNamed_vertex h ε s
    rw [← hv, this]
    rcases Int.units_eq_one_or (ε s) with e | e <;> simp [e]
  have hval : ∀ a b c d : Fin (4 + 4),
      (Fin.val ∘ ![a, b, c, d] : Fin 4 → ℕ) = ![a.val, b.val, c.val, d.val] := fun a b c d =>
    funext fun i => by fin_cases i <;> rfl
  generalize push (prismNamed h).name (signedTuples (spherePrism h) ε) = w at *
  simp only [hval] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  refine ⟨decide (w ![0, 4, 5, 6] = -1), fun g hg => ?_, fun g hg => ?_⟩
  · simp only [evenTets, Finset.mem_insert, Finset.mem_singleton] at hg
    rw [decide_eq_decide]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [oddTets, Finset.mem_insert, Finset.mem_singleton] at hg
    rw [← decide_not, decide_eq_decide]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end FieldTheoryResults.SurgeryHQFT

end
