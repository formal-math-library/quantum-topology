/-
Tests for the relative fundamental cycles of surfaces.
-/
import Canon.Goldman.RelativeFundamentalCycle
import Canon.Lemmas.FurtherTheory.Goldman.BoundaryLoops
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Surface.StandardGenerators.BoundaryLoopsUnique
import Canon.Lemmas.Surface.StandardGenerators.BoundedSigns
import Canon.Lemmas.Surface.StandardGenerators.Existence
import Canon.Manifold.Orientation.Sum
import Canon.Surface.StandardGenerators.Sanity

/-!
# Tests for relative fundamental cycles

Every bounded surface type has such cycles: the chain of the relation of a standard system, and
then exactly the chains that differ from it by a boundary.  They give the intersection form: the
product of two characters takes on them the value on the handles.  With boundary they are the chains
bounded by the boundary loops, and without boundary those of the fundamental class.

The loops must be those of the surface: a surface without boundary has no cycle with a boundary
loop and one with boundary has none without; there are as many loops as boundary circles, and they
are unique up to order and conjugation; in positive genus neither the trivial loop nor the boundary
loop run backwards is one, but the opposite orientation has the inverse loops.  Only compact
connected surfaces have cycles, a disc beside a torus has none.  Without boundary the zero chain of
the torus is none, and a cycle for an orientation is none for the opposite one.
-/

namespace Goldman.RelativeFundamentalCycleSanity

open FundamentalGroup (Concat)
open scoped Manifold ContDiff

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The chain of the relation of a standard system represents the relative fundamental class. -/
theorem isRelativeFundamentalGroupCycle_relatorChain [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ} {a b : Fin g → Concat S x}
    {c : Fin r → Concat S x} (h : Surface.IsStandardGeneratorSystem o x a b c) :
    IsRelativeFundamentalGroupCycle o x c (relatorChain a b c) :=
  h.isRelativeFundamentalGroupCycle

/-- Surfaces of every genus and positive number of boundary circles have such a cycle. -/
theorem exists_isRelativeFundamentalGroupCycle (g r : ℕ) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace (EuclideanHalfSpace 2) T)
      (_ : IsManifold (𝓡∂ 2) ∞ T) (o : Manifold.Orientation (𝓡∂ 2) T) (x : T)
      (ℓ : Fin (r + 1) → Concat T x) (z : Concat T x × Concat T x →₀ ℤ),
      Surface.IsOfType T g (r + 1) 0 ∧ IsRelativeFundamentalGroupCycle o x ℓ z := by
  obtain ⟨T, t, ch, mf, o, x, a, b, c, hT, h⟩ :=
    Surface.exists_isStandardGeneratorSystem_bounded g r
  have := hT.t2Space
  have := hT.compactSpace
  have := hT.connectedSpace
  exact ⟨T, t, ch, mf, o, x, c, _, hT, h.isRelativeFundamentalGroupCycle⟩

/-- The chains of the class are those that differ by a boundary from the chain of the relation:
the class is unique. -/
theorem isRelativeFundamentalGroupCycle_iff_relatorChain [T2Space S] [CompactSpace S]
    [ConnectedSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
    {g r : ℕ} {a b : Fin g → Concat S x} {c : Fin r → Concat S x}
    (h : Surface.IsStandardGeneratorSystem o x a b c) (z : Concat S x × Concat S x →₀ ℤ) :
    IsRelativeFundamentalGroupCycle o x c z ↔
      z - relatorChain a b c ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ) :=
  h.isRelativeFundamentalGroupCycle_iff

/-- Two cycles with the same loops differ by a boundary. -/
theorem sub_mem_boundaries₂_of_isRelativeFundamentalGroupCycle [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {r : ℕ} {ℓ : Fin r → Concat S x}
    {z z' : Concat S x × Concat S x →₀ ℤ} (h : IsRelativeFundamentalGroupCycle o x ℓ z)
    (h' : IsRelativeFundamentalGroupCycle o x ℓ z') :
    z - z' ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ) :=
  h.sub_mem_boundaries₂ h'

/-- The domain of the notion: a compact oriented surface of genus `g` with `r` boundary circles is
Hausdorff and has standard systems of generators, and for each of them the cycles are the chains
that differ by a boundary from the chain of the relation. -/
theorem isRelativeFundamentalGroupCycle_iff_of_compactOriented {g r : ℕ}
    (σ : Surface.CompactOriented S g r) (x : S) :
    T2Space S ∧
      (∃ (a b : Fin g → Concat S x) (c : Fin r → Concat S x),
        Surface.IsStandardGeneratorSystem σ.orientation x a b c) ∧
      ∀ (a b : Fin g → Concat S x) (c : Fin r → Concat S x),
        Surface.IsStandardGeneratorSystem σ.orientation x a b c → ∀ z,
          (IsRelativeFundamentalGroupCycle σ.orientation x c z ↔
            z - relatorChain a b c ∈
              groupHomology.boundaries₂ (Rep.trivial ℤ (Concat S x) ℤ)) := by
  have := σ.isOfType.t2Space
  have := σ.isOfType.compactSpace
  have := σ.isOfType.connectedSpace
  exact ⟨inferInstance, σ.exists_isStandardGeneratorSystem x,
    fun a b c h z => h.isRelativeFundamentalGroupCycle_iff⟩

/-- On the disc the triangle on two trivial loops represents the class. -/
theorem isRelativeFundamentalGroupCycle_single :
    ∀ {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] (o : Manifold.Orientation (𝓡∂ 2) T) (x : T)
      (a b : Fin 0 → Concat T x) (c : Fin 1 → Concat T x),
      Surface.IsStandardGeneratorSystem o x a b c →
        IsRelativeFundamentalGroupCycle o x c (Finsupp.single (1, 1) 1) := by
  intro T _ _ _ _ _ _ o x a b c h
  have hc : c 0 = 1 := by
    simpa [List.ofFn_succ, commutatorPrefix] using h.isPresentedBySurfaceRelation.relation
  refine .of_d₂₁_eq h.exists_boundaryLoops ?_ fun e => absurd e one_ne_zero
  erw [groupHomology.d₂₁_single]
  simp [hc]

/-- The torus has such a cycle, without boundary loops. -/
theorem exists_isRelativeFundamentalGroupCycle_torus :
    ∃ (x : Manifold.TorusOverHalfSpace) (ℓ : Fin 0 → Concat Manifold.TorusOverHalfSpace x)
      (z : Concat Manifold.TorusOverHalfSpace x × Concat Manifold.TorusOverHalfSpace x →₀ ℤ),
      IsRelativeFundamentalGroupCycle Manifold.TorusOverHalfSpace.orientation x ℓ z := by
  obtain ⟨x, a, b, c, h⟩ := Surface.StandardGeneratorsSanity.exists_isStandardGeneratorSystem_torus
  have := Manifold.TorusOverHalfSpace.connectedSpace
  exact ⟨x, c, _, h.isRelativeFundamentalGroupCycle⟩

/-- Only compact connected surfaces have such cycles. -/
theorem isCompactConnected_of_isRelativeFundamentalGroupCycle [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {r : ℕ} {ℓ : Fin r → Concat S x}
    {z : Concat S x × Concat S x →₀ ℤ} (h : IsRelativeFundamentalGroupCycle o x ℓ z) :
    CompactSpace S ∧ ConnectedSpace S :=
  h.isCompactConnected

/-- Without boundary the cycles are the chains that represent the fundamental class. -/
theorem isRelativeFundamentalGroupCycle_iff_isFundamentalGroupCycle [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
    (ℓ : Fin 0 → Concat S x) (z : Concat S x × Concat S x →₀ ℤ) :
    IsRelativeFundamentalGroupCycle o x ℓ z ↔ IsFundamentalGroupCycle o x z := by
  refine ⟨fun h => h.isFundamentalGroupCycle, fun ⟨w, q, hw, hz⟩ => ?_⟩
  have := hw.compactSpace (d := 1)
  refine ⟨fun j => j.elim0, fun j => j.elim0, w, q, fun j => j.elim0, fun j => j.elim0, ?_,
    fun j => j.elim0, hw, ?_, fun j => j.elim0, hz⟩
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  · rw [hw.boundary_eq_zero, Fin.sum_univ_zero]

/-- On a surface with boundary the cycles are the chains bounded by the boundary loops. -/
theorem isRelativeFundamentalGroupCycle_iff_d₂₁ [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ} {a b : Fin g → Concat S x}
    {c : Fin (r + 1) → Concat S x} (h : Surface.IsStandardGeneratorSystem o x a b c)
    (z : Concat S x × Concat S x →₀ ℤ) :
    IsRelativeFundamentalGroupCycle o x c z ↔
      (groupHomology.d₂₁ (Rep.trivial ℤ (Concat S x) ℤ)).hom z = ∑ j, Finsupp.single (c j) 1 :=
  ⟨fun hz => hz.d₂₁_eq, fun hz =>
    .of_d₂₁_eq h.exists_boundaryLoops hz fun e => absurd e (Nat.succ_ne_zero r)⟩

/-- With one boundary circle the zero chain does not represent the class. -/
theorem not_isRelativeFundamentalGroupCycle_zero (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
    (ℓ : Fin 1 → Concat S x) : ¬ IsRelativeFundamentalGroupCycle o x ℓ 0 := fun h => by
  have h' := h.d₂₁_eq
  rw [map_zero, Fin.sum_univ_one, eq_comm, Finsupp.single_eq_zero] at h'
  exact one_ne_zero h'

/-- A surface without boundary has no boundary loop, whatever the chain. -/
theorem not_isRelativeFundamentalGroupCycle_of_boundaryless :
    ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] (o : Manifold.Orientation (𝓡∂ 2) T) (x : T),
      (𝓡∂ 2).boundary T = ∅ → ∀ (ℓ : Fin 1 → Concat T x) z,
        ¬ IsRelativeFundamentalGroupCycle o x ℓ z := by
  intro T _ _ _ o x hT ℓ z h
  obtain ⟨γ, hγ, -⟩ := h.exists_boundaryCircles
  exact absurd (hγ 0).2.2.2.1 (by rw [hT]; exact Set.notMem_empty _)

/-- A surface with boundary has no cycle without boundary loops. -/
theorem not_isRelativeFundamentalGroupCycle_of_boundary (o : Manifold.Orientation (𝓡∂ 2) S)
    (x : S) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) (ℓ : Fin 0 → Concat S x)
    (z : Concat S x × Concat S x →₀ ℤ) : ¬ IsRelativeFundamentalGroupCycle o x ℓ z := fun h => by
  obtain ⟨γ, -, -, hu, -⟩ := h.exists_boundaryCircles
  rw [← hu] at hp
  simp at hp

/-- The loops are boundary loops, run positively: in positive genus with one boundary circle
neither the trivial loop nor the inverse of the boundary loop has a cycle. -/
theorem not_isRelativeFundamentalGroupCycle_one_inv [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g : ℕ} (hg : 0 < g) {a b : Fin g → Concat S x}
    {c : Fin 1 → Concat S x} (h : Surface.IsStandardGeneratorSystem o x a b c) {w : Concat S x}
    (hw : w = 1 ∨ w = (c 0)⁻¹) (z : Concat S x × Concat S x →₀ ℤ) :
    ¬ IsRelativeFundamentalGroupCycle o x (fun _ : Fin 1 => w) z := fun h' =>
  h.not_boundaryLoop_one_inv hg hw h'.exists_boundaryCircles

/-- The boundary loops of a surface are unique up to their order and conjugation. -/
theorem exists_perm_isConj_of_isRelativeFundamentalGroupCycle [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ} {a b : Fin g → Concat S x}
    {c ℓ : Fin r → Concat S x} (h : Surface.IsStandardGeneratorSystem o x a b c)
    {z : Concat S x × Concat S x →₀ ℤ} (h' : IsRelativeFundamentalGroupCycle o x ℓ z) :
    ∃ s : Equiv.Perm (Fin r), ∀ j, IsConj (ℓ j) (c (s j)) :=
  h.exists_perm_isConj_boundary h'.exists_boundaryCircles

/-- There are as many loops as boundary circles. -/
theorem eq_of_isRelativeFundamentalGroupCycle (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
    {g r r' : ℕ} {a b : Fin g → Concat S x} {c : Fin r → Concat S x}
    (h : Surface.IsStandardGeneratorSystem o x a b c) {ℓ : Fin r' → Concat S x}
    {z : Concat S x × Concat S x →₀ ℤ} (h' : IsRelativeFundamentalGroupCycle o x ℓ z) :
    r' = r := by
  obtain ⟨γ, hγ, hd, hU, -⟩ := h.2.1
  obtain ⟨γ', hγ', hd', hU', -⟩ := h'.exists_boundaryCircles
  exact le_antisymm (FurtherTheory.le_of_boundaryCircles hγ hU hγ' hd')
    (FurtherTheory.le_of_boundaryCircles hγ' hU' hγ hd)

/-- The class gives the intersection form: the product of two characters, the first of which
vanishes on the boundary loops, takes on it the value `∑ (A aᵢ B bᵢ - A bᵢ B aᵢ)`. -/
theorem linearCombination_mul_of_isRelativeFundamentalGroupCycle [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ}
    {a b : Fin g → Concat S x} {c : Fin r → Concat S x}
    (h : Surface.IsStandardGeneratorSystem o x a b c) (A B : Concat S x →* Multiplicative ℤ)
    (hA : ∀ j, A (c j) = 1) {z : Concat S x × Concat S x →₀ ℤ}
    (h' : IsRelativeFundamentalGroupCycle o x c z) :
    Finsupp.linearCombination ℤ (fun uv => (A uv.1).toAdd * (B uv.2).toAdd) z =
      ∑ i, ((A (a i)).toAdd * (B (b i)).toAdd - (A (b i)).toAdd * (B (a i)).toAdd) := by
  rw [← FurtherTheory.linearCombination_mul_relatorChain A B a b hA, ← sub_eq_zero, ← map_sub]
  refine linearCombination_eq_zero_of_mem_boundaries₂
    (f := fun u v => (A u).toAdd * (B v).toAdd) (fun u v w => ?_)
    (h.sub_relatorChain_mem_boundaries₂ h')
  simp only [map_mul, toAdd_mul]
  ring

/-- The opposite orientation has the inverse boundary loops. -/
theorem isRelativeFundamentalGroupCycle_neg [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
    {r : ℕ} {ℓ : Fin r → Concat S x} {z : Concat S x × Concat S x →₀ ℤ}
    (h : IsRelativeFundamentalGroupCycle o x ℓ z) :
    IsRelativeFundamentalGroupCycle (-o) x (fun j => (ℓ j)⁻¹)
      (∑ j, (Finsupp.single (ℓ j, (ℓ j)⁻¹) 1 + Finsupp.single (1, 1) 1) - z) := by
  obtain ⟨_, _⟩ := h.isCompactConnected
  refine .of_d₂₁_eq (FurtherTheory.exists_boundaryCircles_reverse h.exists_boundaryCircles)
    (FurtherTheory.d₂₁_reverse h.d₂₁_eq) ?_
  rintro rfl
  rw [Fin.sum_univ_zero, zero_sub]
  exact FurtherTheory.isFundamentalGroupCycle_neg h.isFundamentalGroupCycle

/-- A disc beside a torus has no cycle, though the loop round the disc bounds a chain in its
trivial group. -/
theorem not_isRelativeFundamentalGroupCycle_sum_torus :
    ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] (o : Manifold.Orientation (𝓡∂ 2) T) (x : T)
      (ℓ : Fin 1 → Concat (T ⊕ Manifold.TorusOverHalfSpace) (Sum.inl x)) z,
      ¬ IsRelativeFundamentalGroupCycle (o.sum Manifold.TorusOverHalfSpace.orientation)
        (Sum.inl x) ℓ z := by
  intro T _ _ _ o x ℓ z h
  obtain ⟨-, -, -, q, -⟩ := h
  have : ConnectedSpace (T ⊕ Manifold.TorusOverHalfSpace) :=
    have : PathConnectedSpace (T ⊕ Manifold.TorusOverHalfSpace) :=
      ⟨⟨Sum.inl x⟩, fun y y' => ⟨(q y).symm.trans (q y')⟩⟩
    inferInstance
  rcases isClopen_iff.1 ⟨isClosed_range_inl (X := T) (Y := Manifold.TorusOverHalfSpace),
    isOpen_range_inl⟩ with he | he
  · exact Set.notMem_empty (Sum.inl x) (he ▸ Set.mem_range_self x)
  · obtain ⟨y, hy⟩ := (he ▸ Set.mem_univ (Sum.inr (Manifold.TorusOverHalfSpace.mk 1 1)) :
      (Sum.inr (Manifold.TorusOverHalfSpace.mk 1 1) : T ⊕ Manifold.TorusOverHalfSpace) ∈
        Set.range Sum.inl)
    exact Sum.inl_ne_inr hy

/-- The torus has no zero cycle: without boundary the chain is to represent the fundamental
class. -/
theorem not_isRelativeFundamentalGroupCycle_zero_torus :
    ∃ x : Manifold.TorusOverHalfSpace, ∀ ℓ : Fin 0 → Concat Manifold.TorusOverHalfSpace x,
      ¬ IsRelativeFundamentalGroupCycle Manifold.TorusOverHalfSpace.orientation x ℓ 0 := by
  obtain ⟨x, a, b, c, h⟩ := Surface.StandardGeneratorsSanity.exists_isStandardGeneratorSystem_torus
  refine ⟨x, fun ℓ h' => ?_⟩
  rw [show ℓ = c from Subsingleton.elim _ _] at h'
  have : IsManifold (𝓡∂ 2) 1 Manifold.TorusOverHalfSpace := IsManifold.of_le (n := ∞) (by simp)
  have hp := h.isPresentedBySurfaceRelation
  obtain ⟨A, hAa, hAb⟩ := hp.exists_monoidHom (fun _ => Multiplicative.ofAdd (1 : ℤ)) fun _ => 1
  obtain ⟨B, hBa, hBb⟩ := hp.exists_monoidHom (fun _ => (1 : Multiplicative ℤ))
    fun _ => Multiplicative.ofAdd (1 : ℤ)
  let f : Concat Manifold.TorusOverHalfSpace x → Concat Manifold.TorusOverHalfSpace x → ℤ :=
    fun u v => (A u).toAdd * (B v).toAdd
  have hf : ∀ u v w, f v w + f u (v * w) = f (u * v) w + f u v := fun u v w => by
    simp only [f, map_mul, toAdd_mul]
    ring
  have h1 : f 1 1 = 0 := mul_eq_zero.2 (.inl (congrArg Multiplicative.toAdd (map_one A)))
  have hab : Finsupp.linearCombination ℤ (fun uv => f uv.1 uv.2) (relatorChain a b c) = 1 := by
    rw [linearCombination_mul_relatorChain A B a b c]
    simp [hAa, hAb, hBa, hBb]
  have e := h'.isFundamentalGroupCycle.linearCombination_congr (h.2.2 rfl) hf h1
  rw [hab, map_zero] at e
  norm_num at e

/-- Without boundary the class sees the orientation: in positive genus a cycle for `o` is none for
`-o`. -/
theorem not_isRelativeFundamentalGroupCycle_neg [T2Space S] [CompactSpace S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g : ℕ}
    (hg : 0 < g) {a b : Fin g → Concat S x} {c : Fin 0 → Concat S x}
    (h : Surface.IsStandardGeneratorSystem o x a b c) :
    ¬ IsRelativeFundamentalGroupCycle (-o) x c (relatorChain a b c) := fun h' => by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  let i₀ : Fin g := ⟨0, hg⟩
  have hp := h.isPresentedBySurfaceRelation
  obtain ⟨A, hAa, hAb⟩ := hp.exists_monoidHom
    (fun i => Multiplicative.ofAdd (if i = i₀ then (1 : ℤ) else 0)) fun _ => 1
  obtain ⟨B, hBa, hBb⟩ := hp.exists_monoidHom (fun _ => (1 : Multiplicative ℤ))
    fun i => Multiplicative.ofAdd (if i = i₀ then (1 : ℤ) else 0)
  let f : Concat S x → Concat S x → ℤ := fun u v => (A u).toAdd * (B v).toAdd
  have hf : ∀ u v w, f v w + f u (v * w) = f (u * v) w + f u v := fun u v w => by
    simp only [f, map_mul, toAdd_mul]
    ring
  have h1 : f 1 1 = 0 := mul_eq_zero.2 (.inl (congrArg Multiplicative.toAdd (map_one A)))
  have hab : Finsupp.linearCombination ℤ (fun uv => f uv.1 uv.2) (relatorChain a b c) = 1 := by
    rw [linearCombination_mul_relatorChain A B a b c]
    simp [hAa, hAb, hBa, hBb]
  obtain ⟨w, q, hw, hc⟩ := h.2.2 rfl
  have hn : IsFundamentalGroupCycle (-o) x (-relatorChain a b c) :=
    ⟨-w, q, hw.neg, by
      rw [← Finsupp.lmapDomain_apply ℤ ℤ, map_neg, Finsupp.lmapDomain_apply, sub_neg_eq_add,
        neg_add_eq_sub, ← neg_sub]
      exact neg_mem hc⟩
  have e := h'.isFundamentalGroupCycle.linearCombination_congr hn hf h1
  rw [map_neg, hab] at e
  norm_num at e

end

end Goldman.RelativeFundamentalCycleSanity
