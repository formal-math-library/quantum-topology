import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegDisc

/-!
# The edge from a marked point runs through a disc

In a disc round a marked point in which a marked graph has no other vertex and lies on a radius and
on a closed set off it, the edge from the marked point runs along the whole radius.

## Main results

* `BordismPresentation.StringNets.IsMarkedGraph.isRun_leg`: the run.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u a

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U P : Set S} {I : Type a} {v : I → ℝ → S} {V : I → C}

omit [Preadditive C] in
/-- An edge with different ends does not meet itself. -/
theorem injOn_edge (G : ColouredGraph C σ U) {e : Fin G.numEdges} (he : G.source e ≠ G.target e) :
    InjOn (G.edge e) (Icc 0 1) := fun x hx y hy hxy => by
  by_cases hx' : x ∈ Ioo (0 : ℝ) 1
  · exact (eq_of_edge_eq G hx' hy hxy).2.symm
  by_cases hy' : y ∈ Ioo (0 : ℝ) 1
  · exact (eq_of_edge_eq G hy' hx hxy.symm).2
  have h : G.edge e 0 ≠ G.edge e 1 := fun h => he <| G.vertex_injective <| by
    rwa [← G.edge_zero, ← G.edge_one]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx0 <;>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | hy0
  exacts [rfl, (h hxy).elim, (hy' hy0).elim, (h hxy.symm).elim, rfl, (hy' hy0).elim,
    (hx' hx0).elim, (hx' hx0).elim, (hx' hx0).elim]

/-- The points of the radius that runs straight up. -/
theorem combination_radius (r : ℝ) :
    ((1 - r : ℝ) : ℂ) * squareCentre + (r : ℂ) * ⟨1 / 2, 1⟩ = ⟨1 / 2, 1 / 2 + r / 2⟩ := by
  apply Complex.ext <;> simp <;> ring

/-- **The edge from a marked point runs along the radius** on which it begins. -/
theorem IsMarkedGraph.isRun_leg [T2Space S] {G : ColouredGraph C σ U}
    (hG : IsMarkedGraph P v V G.toGraphData) {g : ℂ → S} (hd : IsEmbeddedDisc σ univ g) {i : I}
    (hc : g squareCentre = v i 0) {K : Set ℂ} (hK : IsClosed K) (hKs : K ⊆ unitSquare)
    (hdis : Disjoint K (segment ℝ squareCentre ⟨1 / 2, 1⟩))
    (hv : ∀ w, G.vertex w ∈ g '' unitSquare → G.vertex w = v i 0)
    (hs : G.support ∩ g '' unitSquare ⊆ g '' (segment ℝ squareCentre ⟨1 / 2, 1⟩ ∪ K)) :
    IsRun G.toGraphData g squareCentre ⟨1 / 2, 1⟩ (V i) := by
  obtain ⟨p, e, hp, hpe, -, hX, ε, hε, ψ, h0, -, -, -, hψ⟩ := hG.leg i
  have he0 : G.edge e 0 = g squareCentre := by rw [hc, ← hψ 0 ⟨le_rfl, hε.1.le⟩, h0]
  have htgt : G.target e ≠ p := fun h => by simpa [hpe] using (G.mem_halfEdges p (e, false)).2 h
  have hcont := continuousOn_graph_edge G e
  have hinj := injOn_edge G fun h => htgt
    (h.symm.trans ((G.mem_halfEdges p (e, true)).1 (by simp [hpe])))
  -- the radius
  let γ : ℝ → ℂ := fun r => ((1 - r : ℝ) : ℂ) * squareCentre + (r : ℂ) * ⟨1 / 2, 1⟩
  have hγ : ∀ r, γ r = ⟨1 / 2, 1 / 2 + r / 2⟩ := combination_radius
  have hseg : segment ℝ squareCentre ⟨1 / 2, 1⟩ = γ '' Icc 0 1 := by
    rw [segment_eq_image]
    exact image_congr fun r _ => by simp only [Complex.real_smul, γ]
  have hsq : segment ℝ squareCentre ⟨1 / 2, 1⟩ ⊆ unitSquare :=
    isPiece_unitSquare.convex.segment_subset (openUnitSquare_subset squareCentre_mem)
      (by constructor <;> constructor <;> norm_num)
  have hγo : ∀ r ∈ Ico (0 : ℝ) 1, γ r ∈ openUnitSquare := fun r hr => by
    rw [hγ]
    exact ⟨by constructor <;> norm_num, by constructor <;> dsimp only <;> linarith [hr.1, hr.2]⟩
  have hγs : ∀ {r}, r < 1 → MapsTo γ (Icc 0 r) unitSquare := fun hr t ht =>
    openUnitSquare_subset (hγo t ⟨ht.1, ht.2.trans_lt hr⟩)
  have hγc : Continuous γ := by fun_prop
  -- the edge does not stop on it
  have key : ∀ r ∈ Ico (0 : ℝ) 1, g (γ r) ∈ G.edge e '' Icc 0 1 := fun r hr => by
    by_contra hn
    let O : Set ℂ := openUnitSquare ∩ Kᶜ ∩ {z | z.im < 1 / 2 + r / 2}
    have hO : IsOpen (g '' O) := isOpen_image_disc hd ((isOpen_openUnitSquare.inter
      hK.isOpen_compl).inter (isOpen_lt Complex.continuous_im continuous_const)) fun z hz => hz.1.1
    have hC : IsClosed (g '' (γ '' Icc 0 r)) := ((isCompact_Icc.image hγc).image_of_continuousOn
      ((continuousOn_disc hd).mono (hγs hr.2).image_subset)).isClosed
    have h1 : G.edge e '' Icc 0 1 ⊆ g '' O ∪ (g '' (γ '' Icc 0 r))ᶜ := fun y hy => by
      refine or_iff_not_imp_right.2 fun h => ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := notMem_compl_iff.1 h
      refine ⟨γ x, ⟨⟨hγo x ⟨hx.1, hx.2.trans_lt hr.2⟩, fun h' => disjoint_left.1 hdis h'
        (hseg ▸ ⟨x, ⟨hx.1, hx.2.trans hr.2.le⟩, rfl⟩)⟩, ?_⟩, rfl⟩
      have hxr : x < r := hx.2.lt_of_ne fun h' => hn (h' ▸ hy)
      show (γ x).im < _
      rw [hγ]
      show 1 / 2 + x / 2 < _
      linarith
    have h2 : G.edge e '' Icc 0 1 ∩ (g '' O ∩ (g '' (γ '' Icc 0 r))ᶜ) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, ⟨z, hz, h⟩, h'⟩
      have hzs := openUnitSquare_subset hz.1.1
      obtain ⟨z', hz', h''⟩ := hs ⟨edge_mem_support _ e ht, z, hzs, h⟩
      obtain rfl : z' = z := hd.injOn (union_subset hsq hKs hz') hzs (h''.trans h.symm)
      obtain ⟨x, hx, rfl⟩ := hseg ▸ hz'.resolve_right hz.1.2
      have hxr : (γ x).im < _ := hz.2
      rw [hγ] at hxr
      exact h' ⟨_, ⟨x, ⟨hx.1, by dsimp only at hxr; linarith⟩, rfl⟩, h''⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_Icc.image _ hcont) _ _ hO
      hC.isOpen_compl h1 h2 with h | h
    · obtain ⟨z, hz, hz'⟩ := h ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [G.edge_one] at hz'
      exact htgt (G.vertex_injective
        ((hv _ ⟨z, openUnitSquare_subset hz.1.1, hz'⟩).trans hp.symm))
    · refine h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨_, ⟨0, ⟨le_rfl, hr.1⟩, rfl⟩, ?_⟩
      rw [he0, hγ, zero_div, add_zero]
  intro s u hs0 hsu hu
  let φ := Function.invFunOn (G.edge e) (Icc 0 1) ∘ g ∘ γ
  have hu0 : 0 ≤ u := (hs0.trans hsu).le
  have hk : ∀ r ∈ Icc 0 u, g (γ r) ∈ G.edge e '' Icc 0 1 := fun r hr =>
    key r ⟨hr.1, hr.2.trans_lt hu⟩
  have hφ : ∀ r ∈ Icc 0 u, φ r ∈ Icc (0 : ℝ) 1 ∧ G.edge e (φ r) = g (γ r) := fun r hr =>
    ⟨Function.invFunOn_mem (hk r hr), Function.invFunOn_eq (hk r hr)⟩
  have hφ0 : φ 0 = 0 := hinj (hφ 0 ⟨le_rfl, hu0⟩).1 ⟨le_rfl, zero_le_one⟩ (by
    rw [(hφ 0 ⟨le_rfl, hu0⟩).2, he0, hγ, zero_div, add_zero])
  have hφc : ContinuousOn φ (Icc 0 u) := (continuousOn_invFunOn_of_isCompact isCompact_Icc hcont
    hinj).comp ((continuousOn_disc hd).comp hγc.continuousOn (hγs hu)) hk
  have hφi : InjOn φ (Icc 0 u) := fun x hx y hy hxy => by
    have h1 := hd.injOn (hγs hu hx) (hγs hu hy) ((hφ x hx).2.symm.trans (hxy ▸ (hφ y hy).2))
    rw [hγ, hγ] at h1
    have h2 : 1 / 2 + x / 2 = 1 / 2 + y / 2 := congrArg Complex.im h1
    linarith
  have hm := hφc.strictMonoOn_of_injOn_Icc hu0 (hφ0.trans_le (hφ u ⟨hu0, le_rfl⟩).1.1) hφi
  have hsub : Icc s u ⊆ Icc 0 u := Icc_subset_Icc_left hs0.le
  exact ⟨e, φ, hX, hm.mono hsub, hφc.mono hsub, fun r hr => (hφ r (hsub hr)).1,
    fun r hr => (hφ r (hsub hr)).2⟩

end BordismPresentation.StringNets
