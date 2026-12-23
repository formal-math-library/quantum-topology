/-
Nice smooth diagrams on the surface of a smooth diagram.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.SystemDiagram

/-!
# Nice smooth diagrams

The algorithm of Sarkar and Wang, run on the smooth system of circles of a smooth diagram, ends
in smooth upper circles on the same collared surface which still bound discs on their side.  So
every smooth diagram gives a nice and admissible smooth diagram with the same lower circles, the
same basepoints and the same collar.

## Main results

* `FloerAnalysis.Diag.exists_isSmoothDiagram_nice`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A nice system of smooth circles on an embedded Heegaard surface is reached from every one, the
lower circles, the basepoints and the singular discs of the upper circles kept. -/
theorem exists_nice_system {H : PointedHeegaardDiagram} {ι : H.surface → M} {H₁ H₂ : Set M}
    {α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M} (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) (hα : ∀ i, range (α i) = ι '' H.curves.alpha i)
    (hβ : ∀ i, range (β i) = ι '' H.curves.beta i)
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
      (ι ∘ H.curves.base)) :
    ∃ c, c.alpha = H.curves.alpha ∧ c.base = H.curves.base ∧ (∃ H', H.IsCurveChange c H') ∧
      (∀ i, Bridge.BoundsSingularDisc H₂ (ι '' c.beta i)) ∧ c.IsNice H.orientation := by
  have hιT : ∀ x, ι x ∈ H₂ := fun x => (hr ▸ mem_range_self x : ι x ∈ H₁ ∩ H₂).2
  let Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop :=
    fun c => c.alpha = H.curves.alpha ∧ c.base = H.curves.base ∧ (∃ H', H.IsCurveChange c H') ∧
      ∃ β', Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β'
          (ι ∘ H.curves.base) ∧ ∀ i, range (β' i) = ι '' c.beta i
  -- an isotopy that fixes the basepoints keeps the discs
  have hpush : ∀ c, Good c → ∀ (Φ : ℝ → H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H.surface),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × H.surface => Φ p.1 p.2) →
      (∀ z, Φ 0 z = z) →
      ∀ d, (∃ H'', H.IsCurveChange d H'') → d.alpha = c.alpha → d.base = c.base →
        (∀ i, d.beta i = Φ 1 '' c.beta i) → Good d := by
    intro c ⟨hca, hcb, hch, β₁, hD₁, hb₁⟩ Φ hΦ h0 d ⟨H'', hd⟩ hda hdb hdβ
    obtain ⟨β₂, hD₂, hb₂⟩ := Bridge.exists_diagram_of_system hι hr hα hD₁ hd (hda.trans hca)
      (hdb.trans hcb) fun i => by
        obtain ⟨_, _, hβc, -⟩ := hch
        obtain ⟨f, hf, hfr⟩ := hβc i
        rw [hdβ]
        refine Bridge.BoundsSingularDisc.of_homotopy hι hιT (Φ := fun t => Φ t) hΦ.continuous h0
          (Φ 1).toHomeomorph.isEmbedding hf.isEmbedding hfr ?_
        rw [← hb₁]
        exact Bridge.boundsSingularDisc_of_attaching (hD₁.upper_isEmbedding i)
          (hD₁.upper_bounds i)
    exact ⟨hda.trans hca, hdb.trans hcb, ⟨H'', hd⟩, β₂, hD₂, hb₂⟩
  obtain ⟨c, ⟨hca, hcb, hch, β', hD', hb'⟩, hn⟩ := H.exists_isNice_of_closed
    (Fin.elim0 : Fin 0 → H.surface) Good (fun c hc => ⟨fun i => i.elim0, hc.2.2.1⟩)
    (fun c hgood χ => by
      obtain ⟨H', hc⟩ := hgood.2.2.1
      obtain ⟨d, H'', f, -, hd, -, hf, hiso, hbeta⟩ :=
        PointedHeegaardDiagram.exists_fingerMove_addBases (fun i : Fin 0 => i.elim0) hc χ
      obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hiso
      refine ⟨d, hpush c hgood Φ hΦ h0 d ⟨H'', hd⟩ hf.alpha_eq (funext fun l => ?_) hbeta, hf⟩
      have := congrFun hf.base_eq (Fin.castAdd 0 l)
      simpa [CurveSystem.addBases, CurveSystem.base_triple] using this)
    (fun c hgood site => by
      obtain ⟨H', hc⟩ := hgood.2.2.1
      obtain ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', rfl⟩ := hc
      set Hc : PointedHeegaardDiagram := { H with
        curves := c
        alpha_circle := hα'
        beta_circle := hβ'
        alpha_disjoint := hαd'
        beta_disjoint := hβd'
        isTransverse := ht'
        base_mem_complement := hw'
        existsUnique_base_alpha := hwα'
        existsUnique_base_beta := hwβ' }
      let s := site.ofAddBases
      obtain ⟨H'', hd, -⟩ := PointedHeegaardDiagram.exists_slideMove_of_site Hc s
      obtain ⟨δ, hδ, -, Φ, hΦ, h0, hw, ho, ha, hβs⟩ := s.exists_push hβd'
      obtain ⟨H₃, hc₃, -⟩ := Hc.exists_betaMove_of_push (d := s.parallelSystem δ) hΦ h0 hw
        (by rw [hβs]; rfl) (by
          have h := Hc.isTransverse.image_beta (Φ 1) ho ha
          rwa [hβs] at h)
      obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, rfl⟩ := hc₃
      obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩ := hd
      have hp : Good (s.parallelSystem δ) := hpush c hgood Φ hΦ h0 _
        ⟨_, ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, rfl⟩⟩ rfl rfl fun i => (congrFun hβs i).symm
      obtain ⟨-, hpb, -, β₁, hD₁, hb₁⟩ := hp
      have hsl := s.isHandleslide_parallel hβd' hδ
      rcases hsl.2 with ⟨-, hbeq⟩ | ⟨hsl, -⟩
      · refine ⟨s.slidSystem, ⟨hgood.1, hgood.2.1, ⟨_, ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩⟩,
          β₁, hD₁, fun i => ?_⟩, rfl⟩
        rw [hb₁, hbeq]
      · obtain ⟨β₂, -, hD₂, hb₂⟩ := Bridge.exists_handleslide hι hr hα hD₁ (d := s.slidSystem)
          ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩ hgood.1 hpb hgood.2.1 hb₁ hsl
        exact ⟨s.slidSystem, ⟨hgood.1, hgood.2.1, ⟨_, ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩⟩,
          β₂, hD₂, hb₂⟩, rfl⟩)
    ⟨rfl, rfl, ⟨H, H.isCurveChange_self⟩, β, hD, hβ⟩
  refine ⟨c, hca, hcb, hch, fun i => ?_, PointedHeegaardDiagram.isNice_of_addBases hn⟩
  rw [← hb']
  exact Bridge.boundsSingularDisc_of_attaching (hD'.upper_isEmbedding i) (hD'.upper_bounds i)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every smooth diagram gives a smooth diagram with the same collar, lower circles and
basepoints which is nice and admissible. -/
theorem exists_isSmoothDiagram_nice {o : Manifold.Orientation (𝓡 3) M}
    (P : PointedHeegaardDiagram) [ConnectedSpace P.surface]
    {oX : Manifold.Orientation (𝓡 2) P.surface} {C : P.surface × ℝ → M} {H₁ H₂ : Set M}
    {a b : Fin (P.genus + P.numBasepoints - 1) → Circle → P.surface}
    (h : IsSmoothDiagram o P.genus P.numBasepoints oX C H₁ H₂ a b P.curves.base)
    (ha : ∀ i, range (a i) = P.curves.alpha i) (hb : ∀ j, range (b j) = P.curves.beta j) :
    ∃ a' b' : Fin (P.genus + P.numBasepoints - 1) → Circle → P.surface,
      IsSmoothDiagram o P.genus P.numBasepoints oX C H₁ H₂ a' b' P.curves.base ∧
      (∀ i, range (a' i) = P.curves.alpha i) ∧
      Manifold3.IsNiceDiagram (H₁ ∩ H₂) (fun i => level C ∘ a' i) (fun j => level C ∘ b' j)
        (range (level C ∘ P.curves.base)) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a' i) (fun j => level C ∘ b' j)
        (range (level C ∘ P.curves.base)) := by
  have hι := h.isEmbedding_level
  have hS := h.isPointed.isHeegaardSplitting
  have hα : ∀ i, range (level C ∘ a i) = level C '' P.curves.alpha i := fun i => by
    rw [range_comp, ha]
  obtain ⟨c, hca, hcb, ⟨H', hc⟩, hdisc, hn⟩ := exists_nice_system hι h.range_eq hα
    (β := fun j => level C ∘ b j) (fun j => by rw [range_comp, hb]) h.isPointed
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, rfl⟩ := hc
  let Hc : PointedHeegaardDiagram := { P with
    curves := c
    alpha_circle := p₁
    beta_circle := p₂
    alpha_disjoint := p₃
    beta_disjoint := p₄
    isTransverse := p₅
    base_mem_complement := p₆
    existsUnique_base_alpha := p₇
    existsUnique_base_beta := p₈ }
  have hon : ∀ {s : Set P.surface}, level C '' s ⊆ H₁ ∩ H₂ := fun {s} =>
    h.range_eq ▸ image_subset_range _ _
  have : ConnectedSpace Hc.surface := ‹ConnectedSpace P.surface›
  obtain ⟨_, a', b', h', ha', hb'⟩ := exists_isSmoothDiagram_of_system o Hc h.isLocalDiffeomorph
    h.injective hS h.mem_fst_iff h.mem_snd_iff h.range_eq (fun i γ hγ hγr => by
      have hs : Bridge.BoundsSingularDisc H₁ (level C '' P.curves.alpha i) := hα i ▸
        Bridge.boundsSingularDisc_of_attaching (h.isPointed.lower_isEmbedding i)
          (h.isPointed.lower_bounds i)
      replace hγr : range γ = level C '' P.curves.alpha i := hγr.trans (by rw [← hca])
      obtain ⟨F, hF, hFT, hFe⟩ := hs γ hγ hγr
      exact Bridge.exists_attachingDisc hS hγ (hγr ▸ hon) hF (range_subset_iff.2 hFT) hFe)
    fun i γ hγ hγr => by
      obtain ⟨F, hF, hFT, hFe⟩ := hdisc i γ hγ hγr
      exact Bridge.exists_attachingDisc hS.symm hγ (inter_comm H₁ H₂ ▸ hγr ▸ hon) hF
        (range_subset_iff.2 hFT) hFe
  replace h' : IsSmoothDiagram o P.genus P.numBasepoints oX C H₁ H₂ a' b' c.base :=
    { h' with preserves := h.preserves }
  have hA : Manifold3.circleSet (fun i => level C ∘ a' i) = level C '' c.alphaUnion := by
    rw [CurveSystem.alphaUnion, image_iUnion]
    exact iUnion_congr fun i => by rw [range_comp, ha']
  have hB : Manifold3.circleSet (fun i => level C ∘ b' i) = level C '' c.betaUnion := by
    rw [CurveSystem.betaUnion, image_iUnion]
    exact iUnion_congr fun i => by rw [range_comp, hb']
  refine ⟨a', b', hcb ▸ h', fun i => (ha' i).trans (congrFun hca i), ?_, ?_⟩ <;>
    rw [← h.range_eq, range_comp, ← hcb]
  · exact CurveSystem.isNiceDiagram_of_isNice hι p₅ Hc.finite_crossings hn hA hB Subset.rfl
  · exact CurveSystem.isAdmissibleDiagram_of_isAdmissible hι p₅ (Hc.isAdmissible_of_isNice hn)
      hA hB Subset.rfl

end FloerAnalysis.Diag

end
