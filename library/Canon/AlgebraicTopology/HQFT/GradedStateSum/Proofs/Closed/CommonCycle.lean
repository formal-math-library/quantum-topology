/-
The common oriented subdivision of two triangulations, for a manifold in any universe.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.CommonSubdivision
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# A common oriented subdivision with its positions

Two triangulations of an oriented manifold without boundary with fundamental orientations that are
joined by a piecewise linear homeomorphism homotopic to the identity have, up to renaming, a
common subdivision, positions of its vertices between which the homeomorphism is linear, and a
cycle that every choice in the carriers pushes to the two fundamental chains.  The manifold may
live in any universe; the transport of the fundamental chain is made in a model in the lowest one.

* `TriangulationB.isFundamental_of_isFundamentalCycle`: fundamental chains give fundamental
  orientations.
* `TriangulationB.exists_positioned_common_cycle`: the common subdivision with its positions.
-/

open Function Set Module AlgebraicTopology AbstractSimplicialComplex Canon.Stellar
open scoped Manifold

universe u

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

omit [FiniteDimensional ℝ E] in
/-- An orientation of a triangulation whose chain is a fundamental cycle is fundamental. -/
theorem isFundamental_of_isFundamentalCycle {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [BoundarylessManifold I M] {T : TriangulationB M}
    {o : Manifold.Orientation I M} {d : ℕ} {oT : T.Orientation d}
    (h : Manifold.IsFundamentalCycle o oT.singularChain) : oT.IsFundamental o :=
  ⟨h.1, fun s _ hb => Manifold.IsLocalCycleAt.of_homologousRel
    (h.2.2 _ BoundarylessManifold.isInteriorPoint)
    (homologousRel_signedChain_single oT.sign s fun i => (hb i).ne').symm⟩

variable {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  [BoundarylessManifold I W] {o : Manifold.Orientation I W} {T T' : TriangulationB W} {d : ℕ}
  {oT : T.Orientation (d + 1)} {oT' : T'.Orientation (d + 1)}

/-- **The common oriented subdivision with positions.**  A complex linked to `T'` and, renamed by
`e`, to `T`, with positions on which the homeomorphism is linear, carries a cycle that every
choice in the carriers pushes to the two fundamental chains. -/
theorem exists_positioned_common_cycle (hT : Manifold.IsFundamentalCycle o oT.singularChain)
    (hT' : Manifold.IsFundamentalCycle o oT'.singularChain)
    (hcard : ∀ M ∈ baseFaces T'.complex, M.card ≤ d + 2)
    (g : Canon.PLHomeomorph T'.complex T.complex)
    (G : C(T'.complex.stdRealization, T.complex.stdRealization))
    (hGg : ∀ y, (G y : Fin T.numVertices → ℝ) = g.toFun y)
    (hH : ContinuousMap.Homotopic (T'.toHomeomorph : C(T'.complex.stdRealization, W))
      ((T.toHomeomorph : C(T.complex.stdRealization, W)).comp G)) :
    ∃ (A : Set (Finset (Label (Fin T'.numVertices))))
      (e : Label (Fin T'.numVertices) → Label (Fin T.numVertices))
      (p : Label (Fin T'.numVertices) → Fin T'.numVertices → ℝ)
      (c : (Fin (d + 2) → Label (Fin T'.numVertices)) →₀ ℤ),
      Linked carrier (baseFaces T'.complex) (labelledFaces T'.complex) A ∧
      InjOn e (verts A) ∧
      Linked carrier (baseFaces T.complex) (labelledFaces T.complex) (Finset.image e '' A) ∧
      (∀ x ∈ verts A, p x ∈ Canon.closedSimplex (carrier x) ∧
        g.toFun (p x) ∈ Canon.closedSimplex (carrier (e x))) ∧
      (∀ s ∈ A, ∀ a : Label (Fin T'.numVertices) → ℝ, (∀ x ∈ s, 0 ≤ a x) → ∑ x ∈ s, a x = 1 →
        g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x)) ∧
      IsCycle A c ∧
      ∀ (φ : Label (Fin T'.numVertices) → Fin T'.numVertices)
        (ψ : Label (Fin T.numVertices) → Fin T.numVertices),
        (∀ x, φ x ∈ carrier x) → (∀ x, ψ x ∈ carrier x) →
          push φ c = topChain oT' ∧ push ψ (push e c) = topChain oT := by
  classical
  obtain ⟨A, e, p, hA', he, hA, hp, hlin, -⟩ := exists_common_subdivision g
  have hc' := hA'.carried_of_base
  have hc := hA.carried_of_base
  let φ₀ : Label (Fin T'.numVertices) → Fin T'.numVertices := fun x =>
    (carrier_nonempty x).choose
  have hφ₀ : ∀ x, φ₀ x ∈ carrier x := fun x => (carrier_nonempty x).choose_spec
  obtain ⟨c, hcA, hc₀⟩ := (hA'.bijOn_push hcard hφ₀).surjOn
    (isCycle_topChain (Nat.succ_ne_zero d) oT')
  refine ⟨A, e, p, c, hA', he, hA, hp, hlin, hcA, fun φ ψ hφ hψ => ?_⟩
  have hφc : push φ c = topChain oT' :=
    (hcA.push_eq_push hcard hc' (fun x _ => hφ x) fun x _ => hφ₀ x).trans hc₀
  refine ⟨hφc, ?_⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · have hsimp : IsEmpty (T.Simplex (d + 1)) :=
      ⟨fun s => hW.false (s.toSingular stdSimplex.barycenter)⟩
    have hN : IsEmpty (Fin T'.numVertices) := ⟨fun v => hW.false
      (Simplex.toSingular (T := T') (d := 0) ⟨{v}, T'.singleton_mem v, rfl⟩
        stdSimplex.barycenter)⟩
    have : IsEmpty (Label (Fin T'.numVertices)) :=
      ⟨fun x => hN.false (carrier_nonempty x).choose⟩
    have h0 : c = 0 := Finsupp.ext fun s => isEmptyElim (s 0)
    simp [h0, push_zero, topChain]
  -- the model in the lowest universe
  let e₀ : T.complex.stdRealization ≃ₜ W := T.toHomeomorph
  let _ := e₀.chartedSpacePullback (H := H)
  have := Homeomorph.isManifold_pullback (I := I) e₀ 1
  have : BoundarylessManifold I T.complex.stdRealization := ⟨fun y =>
    (Manifold.isInteriorPoint_iff_of_chartAt_eq e₀ (fun _ => rfl) y).2
      BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨o₀, ho₀⟩ := Manifold.exists_orientation_comp (I := I) e₀ (fun _ => rfl) o
  let S : TriangulationB T.complex.stdRealization :=
    { T with toHomeomorph := T.toHomeomorph.trans e₀.symm }
  let S' : TriangulationB T.complex.stdRealization :=
    { T' with toHomeomorph := T'.toHomeomorph.trans e₀.symm }
  let oS : S.Orientation (d + 1) := ⟨oT.sign, oT.boundary_eq_zero⟩
  let oS' : S'.Orientation (d + 1) := ⟨oT'.sign, oT'.boundary_eq_zero⟩
  have hS : oS.IsFundamental o₀ := isFundamental_of_isFundamentalCycle
    ((signedChain_isFundamentalCycle_transfer_iff e₀ (fun _ => rfl) ho₀ oT.sign).1 hT)
  have hS' : oS'.IsFundamental o₀ := isFundamental_of_isFundamentalCycle
    ((signedChain_isFundamentalCycle_transfer_iff e₀ (fun _ => rfl) ho₀ oT'.sign).1 hT')
  have : Nonempty S.complex.stdRealization := hW.map T.toHomeomorph.symm
  have : Nonempty S'.complex.stdRealization := hW.map T'.toHomeomorph.symm
  have hverts : ∀ s ∈ c.support, ∀ i, s i ∈ verts A := fun s hs i =>
    ⟨_, hcA.image_mem s hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  rw [push_push]
  refine hS.push_eq_topChain hS' hcA (φ := φ) (ψ := ψ ∘ e) (p := p)
    (q := fun x => g.toFun (p x)) (fun s hs => ?_) (fun s hs => ?_) G (fun s hs x y hy => ?_)
    ((ContinuousMap.Homotopic.refl (e₀.symm : C(W, T.complex.stdRealization))).comp hH) hφc
  · refine ⟨(Finset.univ.image s).biUnion carrier,
      ((hc' _ (hcA.image_mem s hs)).resolve_left ?_), fun i => ?_⟩
    · exact Finset.Nonempty.ne_empty ((Finset.univ_nonempty.image s).biUnion
        fun x _ => carrier_nonempty x)
    · have hi : carrier (s i) ⊆ (Finset.univ.image s).biUnion carrier :=
        Finset.subset_biUnion_of_mem carrier (Finset.mem_image_of_mem s (Finset.mem_univ i))
      obtain ⟨hps, hp0⟩ := (hp _ (hverts s hs i)).1
      exact ⟨hi (hφ _), hps, fun v hv => hp0 v fun h => hv (hi h)⟩
  · refine ⟨((Finset.univ.image s).image e).biUnion carrier,
      ((hc _ (mem_image_of_mem _ (hcA.image_mem s hs))).resolve_left ?_), fun i => ?_⟩
    · exact Finset.Nonempty.ne_empty (((Finset.univ_nonempty.image s).image e).biUnion
        fun x _ => carrier_nonempty x)
    · have hi : carrier (e (s i)) ⊆ ((Finset.univ.image s).image e).biUnion carrier :=
        Finset.subset_biUnion_of_mem carrier
          (Finset.mem_image_of_mem e (Finset.mem_image_of_mem s (Finset.mem_univ i)))
      obtain ⟨hqs, hq0⟩ := (hp _ (hverts s hs i)).2
      exact ⟨hi (hψ _), hqs, fun v hv => hq0 v fun h => hv (hi h)⟩
  · have hinj := hcA.injective_of_mem_support hs
    let a : Label (Fin T'.numVertices) → ℝ := Function.extend s x 0
    have ha : ∀ i, a (s i) = x i := fun i => hinj.extend_apply _ _ i
    have hsum : ∀ {Y : Type} [AddCommMonoid Y] [Module ℝ Y] (f : Label (Fin T'.numVertices) → Y),
        ∑ l ∈ Finset.univ.image s, a l • f l = ∑ i, x i • f (s i) := fun f => by
      rw [Finset.sum_image fun i _ j _ h => hinj h]
      exact Finset.sum_congr rfl fun i _ => by rw [ha]
    have h1 : ∑ l ∈ Finset.univ.image s, a l = 1 := by
      rw [Finset.sum_image fun i _ j _ h => hinj h]
      exact (Finset.sum_congr rfl fun i _ => ha i).trans x.2.2
    have h := hlin _ (hcA.image_mem s hs) a (fun l hl => ?_) h1
    · rw [hsum, hsum] at h
      rw [hGg, hy]
      exact h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
      exact (ha i).symm ▸ x.2.1 i

end TriangulationB
