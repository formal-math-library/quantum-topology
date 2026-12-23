/-
Surgery on an edge between two disk-leaves, one of which is trivial, gives back the link.
-/
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.YTreeCompare
import Canon.Lemmas.Clasper.SurgeryEquivalent
import Canon.Lemmas.Clasper.TreeCount

/-!
# A trivial disk-leaf at an edge

The proposition of Habiro that surgery on a tree clasper with a trivial disk-leaf gives back the
link, for the trees of degree one, in every oriented Hausdorff manifold, with or without
boundary, and for every system of solid tori and every map that realises the surgery: the
realisation transported from the standard edge fixes the strands through the other disk-leaf,
and two realisations through one system give equivalent links.

## Main results

* `Clasper.IsAtlas.exists_isTubeExchange_fix_of_trivial`: a realisation which fixes the link.
* `Clasper.Link.IsSurgery.equivalent_of_trivial_diskLeaf`: the result is equivalent to the link.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- For an edge between two disk-leaves of which `γ` misses one, some map which realises the
surgery along the solid tori of an atlas, and is the identity outside a compact subset of the
neighbourhood covered by it, fixes every point of `γ`. -/
theorem IsAtlas.exists_isTubeExchange_fix_of_trivial [CompleteSpace E] {γ : Set M}
    {leaf : Fin 0 → Set M} {diskLeaf : Fin 2 → Set M} {node : Fin 0 → Set M}
    {edge : Fin 1 → Set M} {ends : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool}
    {twist : Fin 1 → Bool} {χ : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {κ : Fin 1 × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {d : Fin 2} (hd : diskLeaf d ∩ γ = ∅) :
    ∃ (f : M → M) (ν : Fin 1 × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ ⋃ c, χ c '' chartDomain c ∧ ∀ p, p ∉ K → f p = p) ∧
        IsTubeExchange o κ ν f ∧ ∀ p ∈ γ, f p = p := by
  wlog hd1 : d = 1 generalizing leaf diskLeaf node edge ends twist χ d
  · -- exchange the two disk-leaves
    let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let σ : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 ≃ Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 :=
      (Equiv.refl _).sumCongr (π.sumCongr (Equiv.refl _))
    have hσ : ∀ x, Sum.map (Equiv.refl (Fin 0)) (Sum.map π (Prod.map (Equiv.refl (Fin 0)) id)) x
        = σ x := by
      rintro (l | d | ⟨v, k⟩) <;> rfl
    have h' := h.relabel (ends' := σ.trans ends) (twist' := twist) (edge' := edge)
      (Equiv.refl _) π (Equiv.refl _) (fun x y => by rw [hσ, hσ]; rfl)
      (fun x => by rw [hσ]; rfl) (fun x => by rw [hσ]; rfl)
    have hd0 : d = 0 := by
      revert hd1
      fin_cases d <;> simp
    have hκ' : ∀ x t w, ‖w‖ ≤ 1 → κ ((σ.trans ends) x) (t, w) =
        χ (Sum.map (Equiv.refl (Fin 0)) (Sum.map π (Equiv.refl (Fin 0))) (endConstituent x))
          (slotRot (endSlot x) (stdTube (t, w))) := by
      intro x t w hw
      rw [Equiv.trans_apply, hκ _ t w hw]
      rcases x with l | d' | ⟨v, k⟩
      · exact l.elim0
      · rfl
      · exact v.elim0
    obtain ⟨f, ν, ⟨K, hK, hKN, hfK⟩, hex, hfix⟩ := this h' hκ' (d := (1 : Fin 2))
      (by rw [hd0] at hd; simpa [π] using hd) rfl
    refine ⟨f, ν, ⟨K, hK, hKN.trans (iUnion_subset fun c => ?_), hfK⟩, hex, hfix⟩
    rcases c with l | d' | v
    · exact l.elim0
    · exact subset_iUnion_of_subset (Sum.inr (Sum.inl (π d'))) subset_rfl
    · exact v.elim0
  subst hd1
  obtain ⟨leaf₀, diskLeaf₀, node₀, edge₀, χ₀, κ₀, ν₀, f₀, K, hA₀, hκ₀, hex, hK, hKN, hfK, h0⟩ :=
    exists_isAtlas_isTubeExchange_edge (twist 0) ends
  have htw : twist = fun _ => twist 0 := funext fun e => congrArg twist (Subsingleton.elim e 0)
  rw [htw] at h
  obtain ⟨f, ν, ⟨K', hK', hK'N, hfK'⟩, hex', hfix⟩ :=
    hA₀.exists_isTubeExchange_of_isAtlas h (ends.symm (0, false)) hκ₀ hex hK hKN hfK hκ
  refine ⟨f, ν, ⟨K', hK', hK'N, hfK'⟩, hex', fun y hy => ?_⟩
  by_cases hyK : y ∈ K'
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hK'N hyK)
    rcases c with l | d | v
    · exact l.elim0
    · obtain ⟨F, hF, hmem⟩ := h.2.2.2.2.2.2.2.2.2 d
      have hpF := (hmem p hp).1 hy
      fin_cases d
      · exact hfix _ p hp (h0 p (hF _ hpF))
      · exfalso
        have hn2 : ‖p.2‖ ≤ 29 / 10 := by linarith [hF _ hpF]
        have hc : ((0 : ℝ), p.2) ∈ stdDisc := by
          refine ⟨rfl, hn2, fun k => (Complex.re_le_norm _).trans ?_⟩
          rw [norm_mul, Complex.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
          linarith [hF _ hpF]
        refine (eq_empty_iff_forall_notMem.1 hd) (χ (Sum.inr (Sum.inl 1)) (0, p.2)) ⟨?_, ?_⟩
        · rw [h.2.2.2.1 1]
          exact mem_image_of_mem _ hc
        · exact (hmem _ (stdDisc_subset_diskLeafDomain hc)).2 hpF
    · exact v.elim0
  · exact hfK' y hyK

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- **Surgery on an edge with a trivial disk-leaf gives back the link**, up to equivalence,
whatever system of solid tori and whatever realising map define the result. -/
theorem IsSurgery.equivalent_of_trivial_diskLeaf {γ γ' : Link I M P c}
    {G : GraphClasper o γ.carrier} (hl : G.numLeaves = 0) (hn : G.numNodes = 0)
    (he : G.numEdges = 1) {d : Fin G.numDiskLeaves} (hd : G.diskLeaf d ∩ γ.carrier = ∅)
    (h : γ.IsSurgery G γ') : γ'.Equivalent γ := by
  obtain ⟨f, ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hfK⟩, -, hex⟩, harc, hcirc⟩ := h
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  dsimp only at hl hn he κ ν hκ hex d hd ⊢
  subst hl hn he
  have hnd : nd = 2 := by
    obtain ⟨ends, -, -, -⟩ := hat
    have := Fintype.card_congr ends
    simpa using this
  subst hnd
  obtain ⟨ends, twist, χ, hA, hN, hκf⟩ := id hκ
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos
    (by rw [hA.finrank_eq (Sum.inr (Sum.inl d))]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f₁, ν₁, ⟨K₁, hK₁, hKN₁, hfK₁⟩, hex₁, hfix⟩ :=
    hA.exists_isTubeExchange_fix_of_trivial hκf hd
  exact equivalent_of_isTubeRegluing (γ₁ := γ') (γ₂ := γ) hκ hex hex₁ hK hKN hfK hK₁
    (hN ▸ hKN₁) hfK₁ harc hcirc (fun i t => (hfix _ (γ.arc_mem_carrier i t)).symm)
    fun j s => (hfix _ (γ.circle_mem_carrier j s)).symm

/-- A tree clasper of degree one without leaves has one edge. -/
theorem IsSurgery.equivalent_of_trivial_diskLeaf_of_isTree {γ γ' : Link I M P c}
    {T : GraphClasper o γ.carrier} (hT : T.IsTree) (hS : T.IsStrict) (hk : T.degree = 1)
    {d : Fin T.numDiskLeaves} (hd : T.diskLeaf d ∩ γ.carrier = ∅)
    (h : γ.IsSurgery T γ') : γ'.Equivalent γ := by
  have hn : T.numNodes = 0 := by simpa [GraphClasper.degree] using hk
  have h2 := hT.numEdges_add_one
  have h3 := hT.numDiskLeaves_eq hS
  exact h.equivalent_of_trivial_diskLeaf hS.2 hn (by have := hS.2; omega) hd

end Link

end Clasper
