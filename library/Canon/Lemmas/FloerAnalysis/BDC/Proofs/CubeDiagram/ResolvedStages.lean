/-
The codes of the resolutions of embedded diagrams.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexAdmissible
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedMeets
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedTransport

/-!
# The codes of all resolutions

When every resolution of strips on one surface is by an embedding of the surface a Heegaard
diagram of some manifold, and the code is admissible, the resolved strips leave crossings on
every circle, one stage after another, and the code without the crossings left out is a code of
each embedded diagram.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main results

* `FloerAnalysis.BDC.meetsCircles_keptSet`: crossings on every circle at every resolution.
* `FloerAnalysis.BDC.exists_isCellCode_keptSet`: the code of every resolution.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode endColour)

variable {X : Type*} [TopologicalSpace X] {m g : ℕ} {a b : Fin g × Circle → X} {w : X}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → X}
  {c : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ} {arc : Fin m × ZMod 4 → ℝ → X}
  {hc : IsDartCode edge circ}

/-- The circles are by some embedding of the surface a Heegaard diagram. -/
def HasDiagram (a b : Fin g × Circle → X) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (f : X → Y) (H₁ H₂ : Set Y)
    (a₀ b₀ : Fin g → Circle → Y), IsEmbedding f ∧ range f = H₁ ∩ H₂ ∧
      Manifold3.IsHeegaardDiagram g H₁ H₂ a₀ b₀ ∧ f ∘ a = uncurry a₀ ∧
      ∀ i, range (b₀ i) = f '' range fun u => b (i, u)

/-- Cells do not depend on the parameters of the circles. -/
theorem CellModel.congr_upper {S : Set X} {c : Fin m → OpenPartialHomeomorph S ℂ}
    (C : CellModel S a b w edge circ P pt c arc) {b' : Fin g × Circle → X}
    (hb : ∀ i, range (fun u => b' (i, u)) = range fun u => b (i, u)) :
    CellModel S a b' w edge circ P pt c arc := by
  have e : range b' = range b := range_eq_of_forall hb
  refine
    { C with
      readOff := C.readOff.congr (fun _ => rfl) hb
      subset := e ▸ C.subset
      arc_mem := fun d t ht => ?_
      cover := e ▸ C.cover
      strip := ?_, region_mem := ?_, near_arc := ?_, face := ?_, cell := ?_ }
  · have := C.arc_mem d t ht
    cases hcol : endColour d <;> simpa [hcol, e] using this
  · rw [e]; exact C.strip
  · rw [e]; exact C.region_mem
  · rw [e]; exact C.near_arc
  · rw [e]; exact C.face
  · rw [e]; exact C.cell

/-- A resolution on the surface of an embedded diagram leaves a crossing on every circle. -/
theorem IsResolution.meetsCircles_of_hasDiagram {o : Fin m × ZMod 4} {L k N : ℕ} {γ : ℝ → X}
    {t₀ t₁ : ℝ} (R : IsResolution univ a b w P pt c arc hc o L k N γ t₀ t₁)
    (hadm : IsAdmissibleCode edge P) {a' : Fin g × Circle → X} (hD : HasDiagram a' b)
    (ha : range a' = resolvedLower hc o a arc k γ t₀ t₁) :
    MeetsCircles circ (outsideArc hc o k) := by
  obtain ⟨Y, _, _, f, H₁, H₂, a₀, b₀, hf, hrange, h, hfa, hfb⟩ := hD
  choose b' hb' using fun q : Fin g × Circle =>
    image_subset_range f _ ((hfb q.1).subset ⟨q.2, rfl⟩)
  have hb : ∀ i, range (fun u => b' (i, u)) = range fun u => b (i, u) := fun i => by
    refine image_injective.2 hf.injective ?_
    rw [← range_comp, ← hfb]
    exact congrArg range (funext fun u => hb' (i, u))
  have eb : range b' = range b := range_eq_of_forall hb
  have R' : IsResolution univ a b' w P pt c arc hc o L k N γ t₀ t₁ :=
    { R with cells := R.cells.congr_upper hb, inner := eb ▸ R.inner }
  have key : ∀ (S : Set Y) (c' : Fin m → OpenPartialHomeomorph S ℂ),
      IsResolution S (f ∘ a) (uncurry b₀) (f w) P (f ∘ pt) c' (fun d t => f (arc d t)) hc o L k N
        (fun t => f (γ t)) t₀ t₁ → S = H₁ ∩ H₂ → MeetsCircles circ (outsideArc hc o k) := by
    rintro S c' hres rfl
    refine hres.meetsCircles_outsideArc hadm h ?_
    rw [← hfa, range_comp, ha]
    simp only [resolvedLower, deletedPart_image, range_comp f a, image_union,
      image_sdiff hf.injective, image_image]
  have R'' := R'.image hf
  rw [show f ∘ b' = uncurry b₀ from funext hb'] at R''
  exact key _ _ R'' (image_univ.trans hrange)

variable {ι : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ} {γ : ι → ℝ → X} {t₀ t₁ : ι → ℝ}
  (hR : ∀ j, IsResolution univ a b w P pt c arc hc (o j) (L j) (k j) (N j) (γ j) (t₀ j) (t₁ j))
  (hdist : Injective fun j => circ ((o j).1, false)) (hgood : IsRigidBase edge P)
  (hmeet : ∀ e i, ∃ p, circ (p, e) = i) (hadm : IsAdmissibleCode edge P) [T2Space X] [Nonempty ι]

include hR hdist hgood hmeet hadm

/-- The first stage leaves crossings on every circle. -/
theorem meetsCircles_outsideArcs (T : Finset ι) :
    ∀ (A : Finset ι → Fin g × Circle → X), (∀ T' ⊆ T, IsCarried univ b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' fun _ => false) (outsideArcs hc o k T') (A T') ∧
        HasDiagram (A T') b) →
      MeetsCircles circ (outsideArcs hc o k T) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun A _ e p => ⟨p, fun j hj => absurd hj (Finset.notMem_empty j), rfl⟩
  | insert j T hj ih =>
    intro A hA
    have hsub := Finset.subset_insert j T
    have hM := ih A fun T' hT' => hA T' (hT'.trans hsub)
    obtain ⟨m₁, e₁, he₁, hr₁⟩ : ∃ (m₁ : ℕ) (e₁ : Fin m₁ → Fin m),
        Injective e₁ ∧ range e₁ = outsideArcs hc o k T :=
      ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc o k T)).symm,
        Subtype.val_injective.comp (Equiv.injective _),
        by rw [EquivLike.range_comp, Subtype.range_coe]⟩
    have hK₁ : MeetsCircles circ (range e₁) := hr₁ ▸ hM
    obtain ⟨c₁, arc₁, C₁, hreg⟩ := exists_cellModel_outsideArcs hR hdist hgood hmeet T A
      (fun T' hT' => (hA T' (hT'.trans hsub)).1) e₁ he₁ hK₁ hr₁
    obtain ⟨oj, s₀, s₁, hpos, hRj, hdel, -⟩ := exists_resolution_outsideArcs hR hdist hgood
      (hA T hsub).1.range_eq he₁ hK₁ hr₁ C₁ hj (hreg j hj)
    have hM₂ := hRj.meetsCircles_of_hasDiagram
      (isAdmissibleCode_outsideArcs (fun i => (hR i).strip) hdist hgood hadm T e₁ he₁ hK₁ hr₁)
      (hA _ subset_rfl).2 (by
        rw [(hA _ subset_rfl).1.range_eq, resolvedLower, hdel, (hA T hsub).1.range_eq,
          ← cubeLower_insert hR hdist hj]
        rfl)
    intro v p
    obtain ⟨_, ⟨q₁, rfl⟩, hq₁⟩ := hK₁ v p
    obtain ⟨q, hq, hqc⟩ := hM₂ v q₁
    refine ⟨e₁ q, fun i hi => ?_, hqc.trans hq₁⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact fun n h1 h2 e => hq n h1 h2 (he₁ ((congrArg Prod.fst (hpos n)).trans e))
    · exact (hr₁ ▸ (⟨q, rfl⟩ : e₁ q ∈ range e₁) : e₁ q ∈ outsideArcs hc o k T) i hi

/-- **Every resolution leaves crossings on every circle.** -/
theorem meetsCircles_keptSet {T : Finset ι} {s : ι → Bool}
    (A : Finset ι → Fin g × Circle → X) (hA : ∀ T' ⊆ T, IsCarried univ b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' s) (keptSet hc o L k T' s) (A T') ∧
        HasDiagram (A T') b) :
    MeetsCircles circ (keptSet hc o L k T s) := by
  classical
  have h := fun j => (hR j).strip
  set F := T.filter fun j => s j = false with hF
  have hFT : F ⊆ T := Finset.filter_subset _ _
  have hsF : ∀ T' ⊆ F, ∀ j ∈ T', s j = false := fun T' hT' j hj =>
    (Finset.mem_filter.1 (hT' hj)).2
  have hM := meetsCircles_outsideArcs hR hdist hgood hmeet hadm F A fun T' hT' =>
    ⟨((hA T' (hT'.trans hFT)).1).of_false (hsF T' hT'), (hA T' (hT'.trans hFT)).2⟩
  obtain ⟨m₁, e₁, he₁, hr₁⟩ : ∃ (m₁ : ℕ) (e₁ : Fin m₁ → Fin m),
      Injective e₁ ∧ range e₁ = outsideArcs hc o k F :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc o k F)).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hK₁ : MeetsCircles circ (range e₁) := hr₁ ▸ hM
  obtain ⟨c₁, arc₁, o₂, r₀, r₁, T₂, up, -, hRm, hdistm, hup, hstage⟩ :=
    exists_secondStage hR hdist hgood hmeet A (fun T' hT' => (hA T' hT').1) he₁ hK₁ hr₁
  cases isEmpty_or_nonempty {j // j ∉ F}
  · have hT : ∀ j ∈ T, s j = false := fun j hj => by
      by_contra hs
      exact isEmptyElim (⟨j, fun hjF => hs (hsF F subset_rfl j hjF)⟩ : {j // j ∉ F})
    refine hM.mono fun p hp j hj => ⟨fun _ => hp j (Finset.mem_filter.2 ⟨hj, hT j hj⟩),
      fun hs => ?_⟩
    rw [hT j hj] at hs
    exact absurd hs (by decide)
  have hgood₁ := (rigid_and_submatrix h hdist hgood F e₁ he₁ hK₁ hr₁).1
  have hM₂ := meetsCircles_outsideArcs hRm hdistm
    (hgood₁.mirror (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁))
    (exists_circ_eq hK₁ rfl hmeet)
    ((isAdmissibleCode_mirror (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁).edge_edge).2
      (isAdmissibleCode_outsideArcs h hdist hgood hadm F e₁ he₁ hK₁ hr₁))
    T₂ (fun T' => A (up T'))
    fun T' hT' => ⟨(hstage T' hT').2.2, (hA _ (hstage T' hT').1).2⟩
  intro v p
  obtain ⟨_, ⟨q₁, rfl⟩, hq₁⟩ := hK₁ v p
  obtain ⟨q, hq, hqc⟩ := hM₂ v q₁
  exact ⟨e₁ q, hup ▸ ((hstage T₂ subset_rfl).2.1 q).1 hq, hqc.trans hq₁⟩

omit hadm in
/-- **The code of every resolution of embedded diagrams.** -/
theorem exists_isCellCode_keptSet {T : Finset ι} {s : ι → Bool}
    (A : Finset ι → Fin g × Circle → X) (hA : ∀ T' ⊆ T, IsCarried univ b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' s) (keptSet hc o L k T' s) (A T') ∧
        HasDiagram (A T') b)
    {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) {H₁ H₂ : Set Y}
    (hrange : range f = H₁ ∩ H₂) {a₀ b₀ : Fin g → Circle → Y}
    (ha : ∀ i, range (a₀ i) = f '' range fun u => A T (i, u))
    (hb : ∀ i, range (b₀ i) = f '' range fun u => b (i, u))
    {m' : ℕ} (e : Fin m' → Fin m) (he : Injective e) (hK : MeetsCircles circ (range e))
    (hr : range e = keptSet hc o L k T s) :
    IsCellCode (H₁ ∩ H₂) (uncurry a₀) (uncurry b₀) (f w) (deleteEdge e hK (hc := hc))
      (fun p => circ (e p.1, p.2)) (deleteBase hc e P) := by
  obtain ⟨c', hR'⟩ := exists_isReadOff_keptSet hR hdist hgood hmeet A
    (fun T' hT' => (hA T' hT').1) e he hK hr
  exact hR'.isCellCode_of_embedding hf hrange ha hb

end FloerAnalysis.BDC

end
