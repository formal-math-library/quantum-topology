/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.OrientationChain
import Canon.Bridge.Proofs.StateSum.FourManifold.OrientationTransport
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Transport of the signs of a triangulation relative to the boundary

An alternating chain of tuples is placed in two triangulations of an oriented manifold with
boundary, its faces at the first vertex going to closed faces in the boundary, and a map between
the complexes that is affine on the tuples is homotopic to the identity of the manifold relative
to the boundary.  If the chain goes to the chain of fundamental signs in the one triangulation it
does so in the other.

## Main results

* `TriangulationB.homologousRel_affineChain_of_homotopicRel`: at an inner point of the manifold
  the two affine chains are homologous.
* `TriangulationB.push_eq_orientationChain_of_homotopicRel`: transport, in any universe.
-/

open Function Set Topology Module AlgebraicTopology AbstractSimplicialComplex Canon.Stellar
  PreAbstractSimplicialComplex
open scoped Manifold

noncomputable section

universe u

namespace Canon.Stellar

/-- The affine chain of tuples placed in closed faces that lie in a set is carried by the set. -/
theorem affineChain_mem_singularChainsIn {U : Type} [DecidableEq U] {ι : Type} [Fintype ι]
    {L : AbstractSimplicialComplex ι} [Nonempty L.stdRealization] {m : ℕ} {p : U → ι → ℝ}
    {c : (Fin (m + 1) → U) →₀ ℤ} {S : Set L.stdRealization}
    (h : ∀ s ∈ c.support, InFace L p s ∧ ∃ b : Finset ι,
      (∀ y : L.stdRealization, (y : ι → ℝ) ∈ closedFace b → y ∈ S) ∧
        ∀ i, p (s i) ∈ closedFace b) :
    affineChain L p c ∈ singularChainsIn L.stdRealization S m := by
  classical
  refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  obtain ⟨hf, b, hb, hbs⟩ := h s hs
  refine hb _ ?_
  rw [toMap_affineSimplexIn hf]
  exact (convex_closedFace b).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => hbs i

/-- Pushing an alternating chain gives an alternating chain. -/
theorem push_swap {U V : Type*} {m : ℕ} {c : (Fin m → U) →₀ ℤ}
    (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ Equiv.swap i j) = -c) (φ : U → V) (i j : Fin m)
    (hij : i ≠ j) : (push φ c).mapDomain (· ∘ Equiv.swap i j) = -push φ c := by
  rw [push, ← Finsupp.mapDomain_comp,
    show ((· ∘ Equiv.swap i j) ∘ fun s : Fin m → U => φ ∘ s) =
      ((φ ∘ ·) ∘ (· ∘ Equiv.swap i j)) from rfl,
    Finsupp.mapDomain_comp, hc i j hij]
  exact map_neg (Finsupp.mapDomain.addMonoidHom _) c

end Canon.Stellar

namespace TriangulationB

/-- The point `1` of a closed face at one of its vertices. -/
private theorem single_mem_closedFace {N : ℕ} {M : Finset (Fin N)} {v : Fin N} (hv : v ∈ M) :
    (Pi.single v 1 : Fin N → ℝ) ∈ closedFace M :=
  ⟨single_mem_stdSimplex ℝ _, fun _ hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hv) _⟩

/-- The chain of the positive orderings of signs at an ordering of a tetrahedron. -/
theorem orientationChain_signedOrderings_vertex_comp {X : Type u} [TopologicalSpace X]
    {T : TriangulationB X} (ε : T.Simplex 3 → ℤˣ) (t : T.Simplex 3) (π : Equiv.Perm (Fin 4)) :
    orientationChain (T.signedOrderings ε) (t.vertex ∘ π) =
      (Equiv.Perm.sign π : ℤ) * (ε t : ℤ) := by
  classical
  have hmem : ∀ π : Equiv.Perm (Fin 4),
      t.vertex ∘ π ∈ T.signedOrderings ε ↔ Equiv.Perm.sign π = ε t := fun π => by
    constructor
    · rintro ⟨t', π', h, hs⟩
      obtain ⟨rfl, rfl⟩ := vertex_comp_inj h
      exact hs
    · exact fun h => ⟨t, π, rfl, h⟩
  rw [orientationChain_apply (Set.toFinite _), Function.comp_assoc, ← Equiv.Perm.coe_mul,
    if_congr (hmem π) rfl rfl, if_congr (hmem _) rfl rfl, map_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
    rcases Int.units_eq_one_or (ε t) with h' | h' <;> simp [h, h']

/-- The positive orderings are orderings of tetrahedra. -/
theorem injective_of_mem_signedOrderings {X : Type u} [TopologicalSpace X] {T : TriangulationB X}
    {ε : T.Simplex 3 → ℤˣ} {s : Fin 4 → Fin T.numVertices} (h : s ∈ T.signedOrderings ε) :
    Injective s ∧ Finset.univ.image s ∈ T.complex.faces := by
  obtain ⟨t, π, rfl, -⟩ := h
  exact ⟨t.vertex.injective.comp π.injective, (image_vertex_comp t π).symm ▸ t.2.1⟩

section LowestUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W} {T T' : TriangulationB W} {d : ℕ}
  [Nonempty T.complex.stdRealization] [Nonempty T'.complex.stdRealization]

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] in
/-- **Homologous affine chains.**  With the faces of an alternating chain placed in closed faces in
the boundary and a map, affine on the chain, that is homotopic to the identity of the manifold
relative to the boundary, the affine chains on the vertices in the two triangulations are
homologous relative to the complement of every inner point of the manifold. -/
theorem homologousRel_affineChain_of_homotopicRel {U : Type} [DecidableEq U]
    {z : (Fin (d + 2) → U) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    {φ : U → Fin T.numVertices} {ψ : U → Fin T'.numVertices}
    {p : U → Fin T.numVertices → ℝ} {q : U → Fin T'.numVertices → ℝ}
    (hp : ∀ s ∈ z.support, ∃ M ∈ T.complex.faces, ∀ i, φ (s i) ∈ M ∧ p (s i) ∈ closedFace M)
    (hq : ∀ s ∈ z.support, ∃ M ∈ T'.complex.faces, ∀ i, ψ (s i) ∈ M ∧ q (s i) ∈ closedFace M)
    (hbp : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T.numVertices),
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace b →
        T.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, φ (r i) ∈ b ∧ p (r i) ∈ closedFace b)
    (hbq : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T'.numVertices),
      (∀ y : T'.complex.stdRealization, (y : Fin T'.numVertices → ℝ) ∈ closedFace b →
        T'.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, ψ (r i) ∈ b ∧ q (r i) ∈ closedFace b)
    (c : C(T.complex.stdRealization, T'.complex.stdRealization))
    (hc : ∀ s ∈ z.support, ∀ (x : stdSimplex ℝ (Fin (d + 2))) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) = ∑ i, x i • p (s i) →
        (c y : Fin T'.numVertices → ℝ) = ∑ i, x i • q (s i))
    (hH : ContinuousMap.HomotopicRel (T.toHomeomorph : C(T.complex.stdRealization, W))
      ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c)
      (T.toHomeomorph ⁻¹' I.boundary W))
    {x : W} (hx : I.IsInteriorPoint x) :
    HomologousRel {x}ᶜ
      (singularChainPush (d + 1) (T.toHomeomorph : C(T.complex.stdRealization, W))
        (affineChain T.complex (fun v => Pi.single v 1) (push φ z)))
      (singularChainPush (d + 1) (T'.toHomeomorph : C(T'.complex.stdRealization, W))
        (affineChain T'.complex (fun v => Pi.single v 1) (push ψ z))) := by
  classical
  have hsub : I.boundary W ⊆ {x}ᶜ := fun y hy he => by
    rw [Set.mem_singleton_iff] at he
    subst he
    exact ((I.isInteriorPoint_iff_not_isBoundaryPoint y).1 hx) hy
  obtain ⟨F⟩ := hH
  obtain ⟨w₁, u₁, hu₁, hw₁⟩ := exists_boundary_affineChain_sub_of_swap hz
    (p := fun v => Pi.single (φ v) 1) (p' := p) (S := T.toHomeomorph ⁻¹' {x}ᶜ)
    (fun s hs => (hp s hs).imp fun M hM =>
      ⟨hM.1, fun i => ⟨single_mem_closedFace (hM.2 i).1, (hM.2 i).2⟩⟩)
    fun r hr => (hbp r hr).imp fun b hb =>
      ⟨fun y hy => hsub (hb.1 y hy), fun i => ⟨single_mem_closedFace (hb.2 i).1, (hb.2 i).2⟩⟩
  obtain ⟨w₂, u₂, hu₂, hw₂⟩ := exists_boundary_affineChain_sub_of_swap hz
    (p := q) (p' := fun v => Pi.single (ψ v) 1) (S := T'.toHomeomorph ⁻¹' {x}ᶜ)
    (fun s hs => (hq s hs).imp fun M hM =>
      ⟨hM.1, fun i => ⟨(hM.2 i).2, single_mem_closedFace (hM.2 i).1⟩⟩)
    fun r hr => (hbq r hr).imp fun b hb =>
      ⟨fun y hy => hsub (hb.1 y hy), fun i => ⟨(hb.2 i).2, single_mem_closedFace (hb.2 i).1⟩⟩
  have hpT : ∀ s ∈ z.support, InFace T.complex p s := fun s hs =>
    (hp s hs).imp fun M hM => ⟨hM.1, fun i => (hM.2 i).2⟩
  have hqT : ∀ s ∈ z.support, InFace T'.complex q s := fun s hs =>
    (hq s hs).imp fun M hM => ⟨hM.1, fun i => (hM.2 i).2⟩
  have hbd : affineChain T.complex p (z.mapDomain Fin.tail) ∈
      singularChainsIn T.complex.stdRealization (T.toHomeomorph ⁻¹' I.boundary W) d := by
    refine affineChain_mem_singularChainsIn fun r hr => ⟨?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
      exact (hpT s hs).comp Fin.succ
    · exact (hbp r hr).imp fun b hb => ⟨hb.1, fun i => (hb.2 i).2⟩
  have hprism : prismOperator F.toContinuousMap d (affineChain T.complex p (z.mapDomain Fin.tail)) ∈
      singularChainsIn W {x}ᶜ (d + 1) :=
    prismOperator_mem_singularChainsIn _ d
      (fun y hy t => hsub ((F.eq_fst t hy).symm ▸ hy)) hbd
  have hmem : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, W))
      {u : AlgebraicTopology.singularChain Y (d + 1)},
      u ∈ singularChainsIn Y (f ⁻¹' {x}ᶜ) (d + 1) →
        singularChainPush (d + 1) f u ∈ singularChainsIn W {x}ᶜ (d + 1) := fun f _ hu =>
    singularChainPush_mem_singularChainsIn (d + 1) f (fun y hy => hy) hu
  refine ⟨singularChainPush (d + 2) (T'.toHomeomorph : C(T'.complex.stdRealization, W)) w₂ +
      prismOperator F.toContinuousMap (d + 1) (affineChain T.complex p z) +
      singularChainPush (d + 2) (T.toHomeomorph : C(T.complex.stdRealization, W)) w₁,
    ((d + 2 : ℕ) : ℤ) •
        prismOperator F.toContinuousMap d (affineChain T.complex p (z.mapDomain Fin.tail)) -
      singularChainPush (d + 1) (T.toHomeomorph : C(T.complex.stdRealization, W)) u₁ -
      singularChainPush (d + 1) (T'.toHomeomorph : C(T'.complex.stdRealization, W)) u₂,
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hprism) (hmem _ hu₁))
      (hmem _ hu₂), ?_⟩
  have e₀ : homotopySlice F.toContinuousMap 0 =
      (T.toHomeomorph : C(T.complex.stdRealization, W)) :=
    ContinuousMap.ext F.apply_zero
  have e₁ : homotopySlice F.toContinuousMap 1 =
      (T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c :=
    ContinuousMap.ext F.apply_one
  have hb : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, W))
      (v : AlgebraicTopology.singularChain Y (d + 2))
      (c' : AlgebraicTopology.singularChain Y (d + 1)),
      singularChainBoundary Y (d + 2) v = c' →
        singularChainBoundary W (d + 2) (singularChainPush (d + 2) f v) =
          singularChainPush (d + 1) f c' := fun f v c' h => by
    rw [singularChainBoundary_singularChainPush, h]
    rfl
  rw [map_add, map_add, hb _ _ _ hw₁, hb _ _ _ hw₂, singularChainBoundary_prismOperator_succ,
    singularChainBoundary_affineChain_of_swap hz hpT, e₀, e₁, singularChainPush_comp,
    singularChainPush_affineChain c hpT hqT hc, affineChain_push, affineChain_push]
  simp only [map_add, map_sub, map_smul, comp_def]
  abel

omit [Nonempty T.complex.stdRealization] [Nonempty T'.complex.stdRealization] in
/-- The case of the lowest universe of `push_eq_orientationChain_of_homotopicRel`. -/
theorem push_eq_orientationChain_of_homotopicRel_aux {ε : T.Simplex 3 → ℤˣ}
    {ε' : T'.Simplex 3 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    {U : Type} [DecidableEq U] {z : (Fin 4 → U) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    {φ : U → Fin T.numVertices} {ψ : U → Fin T'.numVertices}
    {p : U → Fin T.numVertices → ℝ} {q : U → Fin T'.numVertices → ℝ}
    (hp : ∀ s ∈ z.support, ∃ M ∈ T.complex.faces, ∀ i, φ (s i) ∈ M ∧ p (s i) ∈ closedFace M)
    (hq : ∀ s ∈ z.support, ∃ M ∈ T'.complex.faces, ∀ i, ψ (s i) ∈ M ∧ q (s i) ∈ closedFace M)
    (hbp : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T.numVertices),
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace b →
        T.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, φ (r i) ∈ b ∧ p (r i) ∈ closedFace b)
    (hbq : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T'.numVertices),
      (∀ y : T'.complex.stdRealization, (y : Fin T'.numVertices → ℝ) ∈ closedFace b →
        T'.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, ψ (r i) ∈ b ∧ q (r i) ∈ closedFace b)
    (c : C(T.complex.stdRealization, T'.complex.stdRealization))
    (hc : ∀ s ∈ z.support, ∀ (x : stdSimplex ℝ (Fin 4)) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) = ∑ i, x i • p (s i) →
        (c y : Fin T'.numVertices → ℝ) = ∑ i, x i • q (s i))
    (hH : ContinuousMap.HomotopicRel (T.toHomeomorph : C(T.complex.stdRealization, W))
      ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c)
      (T.toHomeomorph ⁻¹' I.boundary W))
    (hψ : push ψ z = orientationChain (T'.signedOrderings ε')) :
    push φ z = orientationChain (T.signedOrderings ε) := by
  classical
  have hfaces : ∀ {X : TriangulationB W} {χ : U → Fin X.numVertices}
      {P : (U → Fin X.numVertices → ℝ)},
      (∀ s ∈ z.support, ∃ M ∈ X.complex.faces, ∀ i, χ (s i) ∈ M ∧ P (s i) ∈ closedFace M) →
      ∀ r ∈ (push χ z).support, Finset.univ.image r ∈ X.complex.faces := by
    intro X χ P h r hr
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push hr
    obtain ⟨M, hM, hMs⟩ := h s hs
    refine (X.complex.isRelLowerSet_faces hM).2 (fun v hv => ?_) (Finset.univ_nonempty.image _)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hMs i).1
  refine Finsupp.ext fun s => ?_
  by_cases h : Injective s ∧ Finset.univ.image s ∈ T.complex.faces
  · obtain ⟨t, π, rfl⟩ := exists_vertex_comp_eq h.1 h.2
    have : Nonempty T.complex.stdRealization :=
      ⟨T.toHomeomorph.symm (t.toSingular stdSimplex.barycenter)⟩
    have : Nonempty T'.complex.stdRealization :=
      ⟨T'.toHomeomorph.symm (t.toSingular stdSimplex.barycenter)⟩
    rw [apply_perm_of_swap (push_swap hz φ), orientationChain_signedOrderings_vertex_comp,
      apply_vertex_eq_sign_of_homologousRel (o := o) hε.1 (ε := ε) (ε' := ε')
        (fun t b hb hi => Manifold.IsLocalCycleAt.of_homologousRel (hε.2.2 _ hi)
          (homologousRel_signedChain_single ε t hb).symm)
        (fun t b hb hi => Manifold.IsLocalCycleAt.of_homologousRel (hε'.2.2 _ hi)
          (homologousRel_signedChain_single ε' t hb).symm)
        (push_swap hz φ) (push_swap hz ψ)
        (hfaces hp) (hfaces hq)
        (fun t' => by
          rw [hψ]
          simpa using orientationChain_signedOrderings_vertex_comp ε' t' 1)
        (fun x hx => homologousRel_affineChain_of_homotopicRel hz hp hq hbp hbq c hc hH hx) t]
  · have h1 : push φ z s = 0 := by
      by_contra e
      exact h ⟨by_contra fun hi => e (apply_eq_zero_of_swap (push_swap hz φ) hi),
        hfaces hp s (Finsupp.mem_support_iff.2 e)⟩
    rw [h1, orientationChain_apply (Set.toFinite _), if_neg fun hs =>
      h (injective_of_mem_signedOrderings hs), if_neg fun hs => h ?_, sub_zero]
    obtain ⟨hi, hf⟩ := injective_of_mem_signedOrderings hs
    rw [← Finset.image_image, Finset.image_univ_equiv] at hf
    exact ⟨hi.of_comp_right (Equiv.surjective _), hf⟩

end LowestUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W} {T T' : TriangulationB W}

/-- **Transport of fundamental signs relative to the boundary.**  An alternating chain with
placements `φ`, `ψ` of its vertices and positions `p`, `q` in two triangulations, its faces at the
first vertex placed in closed faces in the boundary, and a map `c` of the complexes affine on it
and homotopic to the identity of the manifold relative to the boundary: if `ψ` pushes it to the
chain of fundamental signs, so does `φ`. -/
theorem push_eq_orientationChain_of_homotopicRel {ε : T.Simplex 3 → ℤˣ}
    {ε' : T'.Simplex 3 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    {U : Type} [DecidableEq U] {z : (Fin 4 → U) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    {φ : U → Fin T.numVertices} {ψ : U → Fin T'.numVertices}
    {p : U → Fin T.numVertices → ℝ} {q : U → Fin T'.numVertices → ℝ}
    (hp : ∀ s ∈ z.support, ∃ M ∈ T.complex.faces, ∀ i, φ (s i) ∈ M ∧ p (s i) ∈ closedFace M)
    (hq : ∀ s ∈ z.support, ∃ M ∈ T'.complex.faces, ∀ i, ψ (s i) ∈ M ∧ q (s i) ∈ closedFace M)
    (hbp : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T.numVertices),
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace b →
        T.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, φ (r i) ∈ b ∧ p (r i) ∈ closedFace b)
    (hbq : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T'.numVertices),
      (∀ y : T'.complex.stdRealization, (y : Fin T'.numVertices → ℝ) ∈ closedFace b →
        T'.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, ψ (r i) ∈ b ∧ q (r i) ∈ closedFace b)
    (c : C(T.complex.stdRealization, T'.complex.stdRealization))
    (hc : ∀ s ∈ z.support, ∀ (x : stdSimplex ℝ (Fin 4)) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) = ∑ i, x i • p (s i) →
        (c y : Fin T'.numVertices → ℝ) = ∑ i, x i • q (s i))
    (hH : ContinuousMap.HomotopicRel (T.toHomeomorph : C(T.complex.stdRealization, W))
      ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c)
      (T.toHomeomorph ⁻¹' I.boundary W))
    (hψ : push ψ z = orientationChain (T'.signedOrderings ε')) :
    push φ z = orientationChain (T.signedOrderings ε) := by
  have := small_of_triangulationB T
  let e : Shrink.{0} W ≃ₜ W := (Shrink.homeomorph W).symm
  let _ := e.chartedSpacePullback (H := H)
  have := Homeomorph.isManifold_pullback (I := I) e 1
  obtain ⟨o₀, ho₀⟩ := Manifold.exists_orientation_comp (I := I) e (fun _ => rfl) o
  have hbd : ∀ y : W, y ∈ I.boundary W → e.symm y ∈ I.boundary (Shrink.{0} W) := fun y hy => by
    rw [Manifold.boundary_eq_of_chartAt_eq e fun _ => rfl, Set.mem_preimage, e.apply_symm_apply]
    exact hy
  obtain ⟨F⟩ := hH
  refine push_eq_orientationChain_of_homotopicRel_aux
    (T := { T with toHomeomorph := T.toHomeomorph.trans e.symm })
    (T' := { T' with toHomeomorph := T'.toHomeomorph.trans e.symm })
    ((signedChain_isFundamentalCycle_transfer_iff e (fun _ => rfl) ho₀ ε).1 hε)
    ((signedChain_isFundamentalCycle_transfer_iff e (fun _ => rfl) ho₀ ε').1 hε') hz hp hq
    (fun r hr => (hbp r hr).imp fun b hb => ⟨fun y hy => hbd _ (hb.1 y hy), hb.2⟩)
    (fun r hr => (hbq r hr).imp fun b hb => ⟨fun y hy => hbd _ (hb.1 y hy), hb.2⟩) c hc
    ⟨{ toFun := fun a => e.symm (F a)
       continuous_toFun := e.symm.continuous.comp F.continuous
       map_zero_left := fun y => congrArg e.symm (F.apply_zero y)
       map_one_left := fun y => congrArg e.symm (F.apply_one y)
       prop' := fun t y hy => congrArg e.symm (F.eq_fst t (show T.toHomeomorph y ∈ I.boundary W by
         have h := Set.mem_preimage.1 hy
         rw [Manifold.boundary_eq_of_chartAt_eq e fun _ => rfl, Set.mem_preimage] at h
         simpa using h)) }⟩ hψ

end TriangulationB

end
