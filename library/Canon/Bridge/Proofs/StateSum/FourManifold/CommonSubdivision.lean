import Canon.Bridge.Proofs.StateSum.FourManifold.OrientationTransport
import Canon.Bridge.Proofs.Stellar.LinkedCycles

/-!
# The common oriented subdivision of two triangulations

Two triangulations of an oriented manifold that are joined by a piecewise linear homeomorphism
homotopic to the identity of the manifold have, up to renaming, a common subdivision with
positions of its vertices between which the homeomorphism is linear, and with one cycle, which
every choice in the carriers pushes to the fundamental chain on either side.

## Main results

* `TriangulationB.Orientation.IsFundamental.exists_common_cycle`: the subdivision and its cycle.
-/

open Function Set Module AlgebraicTopology AbstractSimplicialComplex Canon.Stellar
open scoped Manifold

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W]

/-- The faces of a triangulation of a manifold have at most one vertex more than the dimension. -/
theorem card_le_of_mem_baseFaces (T : TriangulationB W) {d : ℕ} (hd : finrank ℝ E = d)
    (I : ModelWithCorners ℝ E H) {M : Finset (Fin T.numVertices)}
    (hM : M ∈ baseFaces T.complex) : M.card ≤ d + 1 := by
  rcases hM with rfl | hM
  · simp
  obtain ⟨k, hk⟩ : ∃ k, M.card = k + 1 :=
    ⟨M.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem M hM))).symm⟩
  have := Simplex.le_finrank I (T := T) ⟨M, hM, hk⟩
  omega

variable [IsManifold I 1 W] [T2Space W] [BoundarylessManifold I W] {o : Manifold.Orientation I W}
  {T T' : TriangulationB W} {d : ℕ} {oT : T.Orientation (d + 1)} {oT' : T'.Orientation (d + 1)}

/-- **The common oriented subdivision.** A complex linked to `T'` and, renamed by `e`, to `T`, with
positions `p` on whose simplices `g` is linear and whose supports on either side are the carriers,
carries a cycle pushed to the fundamental chains by every choice in the carriers. -/
theorem Orientation.IsFundamental.exists_common_cycle (hT : oT.IsFundamental o)
    (hT' : oT'.IsFundamental o) (g : Canon.PLHomeomorph T'.complex T.complex)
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
      (∀ x ∈ verts A, (∀ w, w ∈ carrier x ↔ p x w ≠ 0) ∧
        ∀ v, v ∈ carrier (e x) ↔ g.toFun (p x) v ≠ 0) ∧
      IsCycle A c ∧
      (∀ φ : Label (Fin T'.numVertices) → Fin T'.numVertices, (∀ x, φ x ∈ carrier x) →
        push φ c = topChain oT') ∧
      ∀ ψ : Label (Fin T.numVertices) → Fin T.numVertices, (∀ x, ψ x ∈ carrier x) →
        push ψ (push e c) = topChain oT := by
  classical
  obtain ⟨A, e, p, hA', he, hA, hp, hlin, hsupp⟩ := exists_common_subdivision g
  have hdim' : ∀ M ∈ baseFaces T'.complex, M.card ≤ d + 1 + 1 := fun M hM =>
    T'.card_le_of_mem_baseFaces hT'.1 I hM
  have hc' := hA'.carried_of_base
  have hc := hA.carried_of_base
  let φ₀ : Label (Fin T'.numVertices) → Fin T'.numVertices := fun x =>
    (carrier_nonempty x).choose
  have hφ₀ : ∀ x, φ₀ x ∈ carrier x := fun x => (carrier_nonempty x).choose_spec
  obtain ⟨c, hcA, hc₀⟩ := (hA'.bijOn_push hdim' hφ₀).surjOn
    (isCycle_topChain (Nat.succ_ne_zero d) oT')
  have hφ : ∀ φ : Label (Fin T'.numVertices) → Fin T'.numVertices, (∀ x, φ x ∈ carrier x) →
      push φ c = topChain oT' := fun φ hφ =>
    (hcA.push_eq_push hdim' hc' (fun x _ => hφ x) fun x _ => hφ₀ x).trans hc₀
  refine ⟨A, e, p, c, hA', he, hA, hp, hlin, hsupp, hcA, hφ, fun ψ hψ => ?_⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · have hsimp : ∀ (S : TriangulationB W), IsEmpty (S.Simplex (d + 1)) := fun S =>
      ⟨fun s => hW.false (s.toSingular stdSimplex.barycenter)⟩
    have hN : IsEmpty (Fin T'.numVertices) := ⟨fun v => hW.false
      (Simplex.toSingular (T := T') (d := 0) ⟨{v}, T'.singleton_mem v, rfl⟩
        stdSimplex.barycenter)⟩
    have : IsEmpty (Label (Fin T'.numVertices)) :=
      ⟨fun x => hN.false (carrier_nonempty x).choose⟩
    have h0 : c = 0 := Finsupp.ext fun s => isEmptyElim (s 0)
    simp [h0, push_zero, topChain]
  have : Nonempty T.complex.stdRealization := hW.map T.toHomeomorph.symm
  have : Nonempty T'.complex.stdRealization := hW.map T'.toHomeomorph.symm
  have hverts : ∀ s ∈ c.support, ∀ i, s i ∈ verts A := fun s hs i =>
    ⟨_, hcA.image_mem s hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  rw [push_push]
  refine hT.push_eq_topChain hT' hcA (φ := φ₀) (p := p) (q := fun x => g.toFun (p x))
    (fun s hs => ?_) (fun s hs => ?_) G (fun s hs x y hy => ?_) hH (hφ φ₀ hφ₀)
  · refine ⟨(Finset.univ.image s).biUnion carrier,
      ((hc' _ (hcA.image_mem s hs)).resolve_left ?_), fun i => ?_⟩
    · exact Finset.Nonempty.ne_empty ((Finset.univ_nonempty.image s).biUnion
        fun x _ => carrier_nonempty x)
    · have hi : carrier (s i) ⊆ (Finset.univ.image s).biUnion carrier :=
        Finset.subset_biUnion_of_mem carrier (Finset.mem_image_of_mem s (Finset.mem_univ i))
      obtain ⟨hps, hp0⟩ := (hp _ (hverts s hs i)).1
      exact ⟨hi (hφ₀ _), hps, fun v hv => hp0 v fun h => hv (hi h)⟩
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
