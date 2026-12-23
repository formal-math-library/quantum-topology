import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Families of zero-dimensional bordisms are finite sets of sections

A family of zero-dimensional bordisms over a simplex is compact and its projection to the simplex
is a covering map with finite fibres. So it is the union of the graphs of finitely many continuous
maps of the simplex into `ℝ^∞` which have pairwise disjoint graphs; conversely every such finite
set of maps, each labelled, is a family of bordisms, with exactly one framing.

## Main definitions

* `CobordismGeneral.DimensionZero.Sect`: the continuous maps into finitely many coordinates.
* `CobordismGeneral.DimensionZero.Sect.LiesIn`: the graph of a map lies in a set.

## Main results

* `CobordismGeneral.DimensionZero.existsUnique_liesIn`: through each point of a family exactly one
  graph lies in it.
* `CobordismGeneral.DimensionZero.finite_liesIn`: there are finitely many of them.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

noncomputable section

namespace CobordismGeneral.DimensionZero

/-- A continuous map of a simplex into `ℝ^∞` with values in finitely many coordinates. -/
@[ext]
structure Sect (l : ℕ) where
  /-- The map. -/
  toFun : C(Canon.TopologicalSimplex l, ℕ → ℝ)
  /-- Its values lie in the first `N` coordinates for some `N`. -/
  exists_bound : ∃ N, ∀ t j, N ≤ j → toFun t j = 0

/-- A point of the ambient space of dimension zero over a parameter. -/
def pos {l : ℕ} (e : ℕ → ℝ) (t : Canon.TopologicalSimplex l) : Point 0 l :=
  ((e, fun i => i.elim0), t)

/-- A point is the point with its heights over its parameter. -/
theorem pos_fst {l : ℕ} (p : Point 0 l) : pos p.1.1 p.2 = p :=
  Prod.ext (Prod.ext rfl (funext fun i => i.elim0)) rfl

/-- Forming points is continuous. -/
theorem continuous_pos {l : ℕ} {X : Type*} [TopologicalSpace X] {e : X → ℕ → ℝ}
    {t : X → Canon.TopologicalSimplex l} (he : Continuous e) (ht : Continuous t) :
    Continuous fun x => pos (e x) (t x) :=
  (he.prodMk continuous_const).prodMk ht

namespace Sect

variable {l : ℕ}

/-- The graph of a map. -/
def graph (s : Sect l) : Set (Point 0 l) := range fun t => pos (s.toFun t) t

/-- A point lies on the graph exactly when its heights are the value at its parameter. -/
theorem mem_graph {s : Sect l} {p : Point 0 l} : p ∈ s.graph ↔ s.toFun p.2 = p.1.1 :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl,
    fun h => ⟨p.2, by
      change pos (s.toFun p.2) p.2 = p
      rw [h]; exact pos_fst p⟩⟩

/-- The graph of a map lies in a set. -/
def LiesIn (s : Sect l) (M : Set (Point 0 l)) : Prop :=
  ∀ t, pos (s.toFun t) t ∈ M

/-- Composition with a map of simplices. -/
def pull {a b : SimplexCategory} (f : a ⟶ b) (s : Sect b.len) : Sect a.len where
  toFun := s.toFun.comp (Canon.TopologicalSimplex.map f)
  exists_bound := s.exists_bound.imp fun _ h _ => h _

/-- The value of a composite. -/
@[simp] theorem pull_toFun {a b : SimplexCategory} (f : a ⟶ b) (s : Sect b.len)
    (t : Canon.TopologicalSimplex a.len) :
    (s.pull f).toFun t = s.toFun (Canon.TopologicalSimplex.map f t) :=
  rfl

end Sect

section Covering

variable {l : ℕ} {k : Fin 0 → ℕ} {I : IntervalGrid k l} {M : Set (Point 0 l)}
  (hM : IsBordismFamily I M)

include hM

/-- A family of zero-dimensional bordisms is compact. -/
theorem isCompact_family : IsCompact M := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  have h := hM.proper univ isCompact_univ fun q _ i => i.elim0
  rwa [preimage_univ, inter_univ] at h

/-- The projection of a family to the simplex is a covering map. -/
theorem isCoveringMap_family : IsCoveringMap fun p : M => p.1.2 := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 (isCompact_family hM)
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hcont : Continuous fun p : M => p.1.2 := continuous_snd.comp continuous_subtype_val
  let π : M → ((Fin N → ℝ) × (Fin 0 → ℝ)) × Canon.TopologicalSimplex l :=
    fun p => (projLinear 0 N p.1.1, p.1.2)
  have hπ : ∀ p : M, inclPoint N (π p) = p.1 := fun p => inclPoint_projLinear (hN p.1 p.2)
  have hπc : Continuous π :=
    ((projLinear 0 N).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk hcont
  have hloc : IsLocalHomeomorph fun p : M => p.1.2 := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro p
    obtain ⟨Φ, L, hpΦ, hL, hfst, -, -, hmem⟩ :=
      hfam (π p) (show inclPoint N (π p) ∈ M from (hπ p).symm ▸ p.2)
    have hL0 : L = ⊥ := Submodule.finrank_eq_zero.1 hL
    have hval : ∀ q ∈ Φ.source, inclPoint N q ∈ M → Φ q = (0, q.2) := fun q hq hqM =>
      Prod.ext (by simpa [hL0] using (hmem q hq).1 hqM) (hfst q hq)
    refine ⟨π ⁻¹' Φ.source, (Φ.open_source.preimage hπc).mem_nhds hpΦ,
      .of_continuous_injective_isOpenMap (hcont.comp continuous_subtype_val) ?_
        (IsOpenMap.of_nhds_le ?_)⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ (h : x.1.2 = y.1.2)
      have ex := hval _ hx ((hπ x).symm ▸ x.2)
      have ey := hval _ hy ((hπ y).symm ▸ y.2)
      have e : π x = π y := Φ.injOn hx hy (ex.trans ((congrArg (Prod.mk 0) h).trans ey.symm))
      exact Subtype.ext (Subtype.ext ((hπ x).symm.trans ((congrArg (inclPoint N) e).trans (hπ y))))
    intro x V hV
    rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hV
    obtain ⟨V₁, hV₁, hsub₁⟩ := hV
    rw [nhds_subtype_eq_comap, mem_comap] at hV₁
    obtain ⟨V₀, hV₀, hsub₀⟩ := hV₁
    have ex := hval _ x.2 ((hπ x.1).symm ▸ x.1.2)
    -- the section through the point, and the parameters where it stays in `V₀` and in the chart
    let g := fun s => Φ.symm ((0 : (Fin N → ℝ) × (Fin 0 → ℝ)), s)
    have hg0 : g x.1.1.2 = π x.1 := by
      change Φ.symm ((0 : (Fin N → ℝ) × (Fin 0 → ℝ)), (π x.1).2) = _
      rw [← ex, Φ.left_inv x.2]
    have hgT : ∀ᶠ s in 𝓝 x.1.1.2, ((0 : (Fin N → ℝ) × (Fin 0 → ℝ)), s) ∈ Φ.target := by
      refine (Continuous.prodMk_right _).continuousAt.eventually_mem (Φ.open_target.mem_nhds ?_)
      rw [show x.1.1.2 = (π x.1).2 from rfl, ← ex]
      exact Φ.map_source x.2
    have hgc : ContinuousAt (fun s => inclPoint N (g s)) x.1.1.2 := by
      refine (continuous_inclPoint N).continuousAt.comp ((Φ.continuousAt_symm ?_).comp
        (Continuous.prodMk_right _).continuousAt)
      exact hgT.self_of_nhds
    have hgV : ∀ᶠ s in 𝓝 x.1.1.2, inclPoint N (g s) ∈ V₀ :=
      hgc.eventually_mem (by rw [hg0, hπ]; exact hV₀)
    filter_upwards [hgT, hgV] with s hs hsV
    have hsrc : g s ∈ Φ.source := Φ.map_target hs
    have hΦ : Φ (g s) = (0, s) := Φ.right_inv hs
    have hM' : inclPoint N (g s) ∈ M := (hmem _ hsrc).2 (by rw [hΦ]; exact zero_mem L)
    have hπg : π ⟨_, hM'⟩ = g s := inclPoint_injective (hπ ⟨_, hM'⟩)
    have hs2 : (g s).2 = s := (hfst _ hsrc).symm.trans (congrArg Prod.snd hΦ)
    have := hsub₁ (a := ⟨⟨_, hM'⟩, show π ⟨_, hM'⟩ ∈ Φ.source from hπg.symm ▸ hsrc⟩)
      (hsub₀ (a := ⟨_, hM'⟩) hsV)
    simpa [inclPoint, hs2] using this
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (IsCoveringMapOn.of_isLocalHomeomorphOn hcont hloc.isLocalHomeomorphOn)

/-- A family has finitely many points over each parameter. -/
theorem finite_family_fibre (t : Canon.TopologicalSimplex l) : {p : M | p.1.2 = t}.Finite := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 (isCompact_family hM)
  exact ((isClosed_singleton.preimage
      (continuous_snd.comp continuous_subtype_val)).isCompact).finite
    (isDiscrete_iff_discreteTopology.2 (isCoveringMap_family hM t).discreteTopology_fiber)

/-- **Through each point of a family exactly one graph lies in it.** -/
theorem existsUnique_liesIn {p : Point 0 l} (hp : p ∈ M) :
    ∃! s : Sect l, s.LiesIn M ∧ s.toFun p.2 = p.1.1 := by
  have : Nonempty (Canon.TopologicalSimplex l) := ⟨p.2⟩
  have : ContractibleSpace (Canon.TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).contractibleSpace ⟨_, p.2.2⟩
  have : LocallyPathConnectedSpace (Canon.TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).locallyPathConnectedSpace
  obtain ⟨N, hN, -⟩ := hM.exists_chart
  obtain ⟨F, ⟨h₁, h₂⟩, hu⟩ :=
    (isCoveringMap_family hM).existsUnique_continuousMap_lifts (.id _) p.2 ⟨p, hp⟩ rfl
  let s : Sect l :=
    { toFun := ⟨fun t => (F t).1.1.1, by fun_prop⟩
      exists_bound := ⟨N, fun t j hj => hN _ (F t).2 j hj⟩ }
  have hs : ∀ t, pos (s.toFun t) t = (F t).1 := fun t => by
    conv_lhs => arg 2; rw [← show (F t).1.2 = t from congrFun h₂ t]
    exact pos_fst (F t).1
  refine ⟨s, ⟨fun t => (hs t).symm ▸ (F t).2, ?_⟩, fun s' ⟨hs', hp'⟩ => ?_⟩
  · change (F p.2).1.1.1 = p.1.1
    rw [h₁]
  · have hG := hu ⟨fun t => ⟨pos (s'.toFun t) t, hs' t⟩,
        (continuous_pos s'.toFun.continuous continuous_id).subtype_mk _⟩
      ⟨Subtype.ext (show pos (s'.toFun p.2) p.2 = p by rw [hp']; exact pos_fst p), rfl⟩
    refine Sect.ext (ContinuousMap.ext fun t => ?_)
    change s'.toFun t = (F t).1.1.1
    rw [← hG]
    rfl

/-- Two graphs in a family which meet are equal. -/
theorem liesIn_eq {s s' : Sect l} (hs : s.LiesIn M) (hs' : s'.LiesIn M)
    {t : Canon.TopologicalSimplex l} (h : s.toFun t = s'.toFun t) : s = s' :=
  (existsUnique_liesIn hM (hs t)).unique ⟨hs, rfl⟩ ⟨hs', h.symm⟩

/-- **Finitely many graphs lie in a family.** -/
theorem finite_liesIn : {s : Sect l | s.LiesIn M}.Finite := by
  let t₀ : Canon.TopologicalSimplex l := stdSimplex.vertex 0
  have hf := finite_family_fibre hM t₀
  have : Finite {p : M | p.1.2 = t₀} := hf.to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun s : {s : Sect l | s.LiesIn M} =>
      (⟨⟨pos (s.1.toFun t₀) t₀, s.2 t₀⟩, rfl⟩ : {p : M | p.1.2 = t₀})) fun s s' h => ?_)
  have e : pos (s.1.toFun t₀) t₀ = pos (s'.1.toFun t₀) t₀ :=
    congrArg (fun p => p.1.1) h
  exact Subtype.ext (liesIn_eq hM s.2 s'.2 (congrArg (fun p : Point 0 l => p.1.1) e))

end Covering

end CobordismGeneral.DimensionZero
