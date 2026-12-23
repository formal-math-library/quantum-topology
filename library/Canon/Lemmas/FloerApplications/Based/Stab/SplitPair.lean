/-
Split stabilisations of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Canon.FloerAnalysis.Domain

/-!
# Split stabilisations of based diagrams

A based diagram with one basepoint is split stabilised by another when the other is, off pieces
that lie in the regions of the basepoints, a biholomorphic copy of it together with one further
pair of circles that are the axes of a holomorphic coordinate at their one common point.  The
tori and generators of the second are then those of the first with the new crossing added, and
the new piece without its circles lies in the region of the basepoint.

## Main definitions

* `FarFloer.Based.BasedDiagram.baseRegion`: the regions of the basepoints.
* `FarFloer.Based.BasedDiagram.recount`: the diagram with the number of circles rewritten.
* `FarFloer.Based.IsSplitStabilisation`: split stabilisations.
* `FarFloer.Based.IsSplitStabilisation.generatorEquiv`: the bijection of the generators.

## Main results

* `FarFloer.Based.IsSplitStabilisation.torus_lower`: the new tori are glued.
* `FarFloer.Based.IsSplitStabilisation.mem_baseRegion_new`: the new piece is in the base region.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Based

namespace BasedDiagram

/-- The regions of the basepoints. -/
def baseRegion (B : BasedDiagram) : Set B.Surface :=
  ⋃ m, connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ B.upper)) (B.w m)

/-- The diagram with the number of circles written as an equal number. -/
@[reducible] def recount (B : BasedDiagram) {n : ℕ} (h : B.d = n) : BasedDiagram where
  genus := B.genus
  k := B.k
  d := n
  d_pos := h ▸ B.d_pos
  Surface := B.Surface
  isOfType := B.isOfType
  lower i := B.lower (Fin.cast h.symm i)
  upper i := B.upper (Fin.cast h.symm i)
  w := B.w
  lower_isSmoothEmbedding _ := B.lower_isSmoothEmbedding _
  upper_isSmoothEmbedding _ := B.upper_isSmoothEmbedding _
  lower_disjoint _ _ hij := B.lower_disjoint fun he => hij (Fin.cast_injective _ he)
  upper_disjoint _ _ hij := B.upper_disjoint fun he => hij (Fin.cast_injective _ he)
  transverse _ _ := B.transverse _ _
  w_injective := B.w_injective
  w_notMem := by subst h; exact B.w_notMem
  lower_component := by subst h; exact B.lower_component
  upper_component := by subst h; exact B.upper_component

/-- Rewriting the number of circles does not change the diagram. -/
theorem recount_eq (B : BasedDiagram) {n : ℕ} (h : B.d = n) : B.recount h = B := by
  subst h
  rfl

/-- In the regions of the basepoints lie no circles. -/
theorem baseRegion_subset (B : BasedDiagram) :
    B.baseRegion ⊆ offCurves (range ∘ B.lower) (range ∘ B.upper) :=
  iUnion_subset fun _ => connectedComponentIn_subset _ _

/-- The regions of the basepoints are open. -/
theorem isOpen_baseRegion (B : BasedDiagram) : IsOpen B.baseRegion := by
  have : LocallyConnectedSpace B.Surface := ChartedSpace.locallyConnectedSpace ℂ B.Surface
  have hc : IsOpen (offCurves (range ∘ B.lower) (range ∘ B.upper)) :=
    ((isClosed_iUnion_of_finite fun i => (B.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (B.isClosed_circles i).2)).isOpen_compl
  exact isOpen_iUnion fun _ => hc.connectedComponentIn

/-- With one basepoint its region is the base region. -/
theorem baseRegion_eq (B : BasedDiagram) (hk : B.k = 1) (m : Fin B.k) :
    B.baseRegion =
      connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ B.upper)) (B.w m) := by
  have : Subsingleton (Fin B.k) := by rw [hk]; infer_instance
  exact Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i m])
    (subset_iUnion (fun i => connectedComponentIn _ (B.w i)) m)

/-- A function on the regions has one value on the base region of a single basepoint. -/
theorem eq_on_baseRegion (B : BasedDiagram) (hk : B.k = 1) {F : B.Surface → ℤ}
    (hF : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ B.upper)) p,
        F q = F p)
    {p : B.Surface} (hp : p ∈ B.baseRegion) (m : Fin B.k) : F p = F (B.w m) := by
  rw [B.baseRegion_eq hk m] at hp
  exact hF _ (connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩) p hp

end BasedDiagram

variable {B B' : BasedDiagram}

/-- The diagram `B'` is a *split stabilisation* of `B` along the partial biholomorphism `f` and
the open set `W`, with the circles numbered by `σ` and `τ`, those of `none` being new and meeting
at `c`, and the compact core `K`: outside `K`, and outside the two pieces, there are only points
of the regions of the basepoints. -/
structure IsSplitStabilisation (B B' : BasedDiagram)
    (f : OpenPartialHomeomorph B.Surface B'.Surface) (W : Set B'.Surface)
    (σ τ : Option (Fin B.d) ≃ Fin B'.d) (c : B'.Surface) (K : Set B.Surface) : Prop where
  /-- There is one basepoint. -/
  k_eq : B.k = 1
  /-- So there is on the stabilised diagram. -/
  k_eq' : B'.k = 1
  /-- The map is holomorphic. -/
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source
  /-- Its inverse is holomorphic. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target
  /-- The two pieces are disjoint. -/
  disjoint : Disjoint f.target W
  /-- The new piece is open. -/
  isOpen : IsOpen W
  /-- The old lower circles go onto circles. -/
  lower_old : ∀ k, f '' range (B.lower k) = range (B'.lower (σ (some k)))
  /-- Likewise the upper circles. -/
  upper_old : ∀ k, f '' range (B.upper k) = range (B'.upper (τ (some k)))
  /-- The new lower circle lies in the piece. -/
  lower_new : range (B'.lower (σ none)) ⊆ W
  /-- So does the new upper circle. -/
  upper_new : range (B'.upper (τ none)) ⊆ W
  /-- They meet at `c` alone. -/
  inter_eq : range (B'.lower (σ none)) ∩ range (B'.upper (τ none)) = {c}
  /-- They are thin. -/
  interior_eq : interior (range (B'.lower (σ none)) ∪ range (B'.upper (τ none))) = ∅
  /-- The piece without them is connected. -/
  isPreconnected : IsPreconnected (W \ (range (B'.lower (σ none)) ∪ range (B'.upper (τ none))))
  /-- It escapes every compact subset of the piece. -/
  not_subset_compact : ∀ C ⊆ W, IsCompact C →
    ¬ W \ (range (B'.lower (σ none)) ∪ range (B'.upper (τ none))) ⊆ C
  /-- A holomorphic coordinate has them as its axes. -/
  exists_crossingCoord : ∃ φ, Stab.IsCrossingCoord φ W
    (range (B'.lower (σ none))) (range (B'.upper (τ none))) c
  /-- The core is compact. -/
  isCompact : IsCompact K
  /-- It lies in the domain. -/
  subset_source : K ⊆ f.source
  /-- It has the circles in its interior. -/
  circles_subset : (⋃ k, range (B.lower k)) ∪ (⋃ k, range (B.upper k)) ⊆ interior K
  /-- The points outside the core are in the base region. -/
  base_of_notMem : ∀ p ∉ K, p ∈ B.baseRegion
  /-- The points outside the two pieces are in the base region. -/
  base_of_notMem' : ∀ p ∉ f.target ∪ W, p ∈ B'.baseRegion
  /-- The map keeps the base regions. -/
  base_iff : ∀ p ∈ f.source, f p ∈ B'.baseRegion ↔ p ∈ B.baseRegion

namespace IsSplitStabilisation

variable {f : OpenPartialHomeomorph B.Surface B'.Surface} {W : Set B'.Surface}
  {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)

include h

omit h in
/-- The stabilised diagram has one circle more in each family. -/
theorem d_eq (σ : Option (Fin B.d) ≃ Fin B'.d) : B'.d = B.d + 1 := by
  simpa using (Fintype.card_congr σ).symm

/-- The old circles lie in the domain. -/
theorem circles_source (k : Fin B.d) :
    range (B.lower k) ⊆ f.source ∧ range (B.upper k) ⊆ f.source :=
  ⟨((subset_iUnion (fun j => range (B.lower j)) k).trans subset_union_left).trans
      (h.circles_subset.trans (interior_subset.trans h.subset_source)),
    ((subset_iUnion (fun j => range (B.upper j)) k).trans subset_union_right).trans
      (h.circles_subset.trans (interior_subset.trans h.subset_source))⟩

/-- The torus of the stabilised lower family is glued. -/
theorem torus_lower : torus (range ∘ (B'.recount (d_eq σ)).lower) =
    torus (Fin.cons (range (B'.lower (σ none))) fun k => f '' range (B.lower k)) := by
  let π : Equiv.Perm (Fin (B.d + 1)) := ((finSuccEquiv B.d).trans σ).trans (finCongr (d_eq σ))
  rw [← torus_comp_perm (range ∘ (B'.recount (d_eq σ)).lower) π]
  congr 1
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [π, BasedDiagram.recount]
  · simp [π, BasedDiagram.recount, h.lower_old]

/-- The torus of the stabilised upper family is glued. -/
theorem torus_upper : torus (range ∘ (B'.recount (d_eq σ)).upper) =
    torus (Fin.cons (range (B'.upper (τ none))) fun k => f '' range (B.upper k)) := by
  let π : Equiv.Perm (Fin (B.d + 1)) := ((finSuccEquiv B.d).trans τ).trans (finCongr (d_eq σ))
  rw [← torus_comp_perm (range ∘ (B'.recount (d_eq σ)).upper) π]
  congr 1
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [π, BasedDiagram.recount]
  · simp [π, BasedDiagram.recount, h.upper_old]

/-- The generators of the stabilised diagram are the glued ones. -/
theorem inter_tori : torus (range ∘ (B'.recount (d_eq σ)).lower) ∩
      torus (range ∘ (B'.recount (d_eq σ)).upper) =
    (fun x => Stab.gluePoint f (x, c)) ''
      (torus (range ∘ B.lower) ∩ torus (range ∘ B.upper)) := by
  rw [h.torus_lower, h.torus_upper]
  exact Stab.torus_cons_inter h.disjoint (fun k => (h.circles_source k).1)
    (fun k => (h.circles_source k).2) h.lower_new h.upper_new h.inter_eq

/-- The crossing lies in the piece. -/
theorem mem_new : c ∈ range (B'.lower (σ none)) ∧ c ∈ range (B'.upper (τ none)) :=
  (h.inter_eq ▸ mem_singleton c : c ∈ range (B'.lower (σ none)) ∩ range (B'.upper (τ none)))

/-- **The generators correspond**, by adding the new crossing. -/
def generatorEquiv : B.Generator ≃ (B'.recount (d_eq σ)).Generator :=
  Equiv.ofBijective
    (fun x => ⟨Stab.gluePoint f (x.1, c), h.inter_tori.ge ⟨x.1, x.2, rfl⟩⟩) <| by
    refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
    · have hmem : ∀ z : B.Generator, (z.1, c) ∈ Stab.piece B.d f W := fun z =>
        Stab.mem_piece_of_mem_torus (fun k => (h.circles_source k).1) z.2.1
          (h.lower_new h.mem_new.1)
      exact (Prod.mk.inj
        (Stab.injOn_gluePoint h.disjoint (hmem x) (hmem y) (congrArg Subtype.val hxy))).1
    · obtain ⟨x, hx, hxy⟩ := h.inter_tori.le y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The bijection adds the crossing. -/
theorem coe_generatorEquiv (x : B.Generator) :
    (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) =
      Stab.gluePoint f (x.1, c) :=
  rfl

/-- A circle of the stabilised diagram is an image or new. -/
theorem circles_cases {p : B'.Surface} {i : Fin B'.d}
    (hp : p ∈ range (B'.lower i) ∨ p ∈ range (B'.upper i)) :
    p ∈ f.target ∨ p ∈ range (B'.lower (σ none)) ∪ range (B'.upper (τ none)) := by
  rcases hp with hp | hp
  · rcases hi : σ.symm i with _ | k <;> rw [Equiv.symm_apply_eq] at hi <;> subst hi
    · exact Or.inr (Or.inl hp)
    · rw [← h.lower_old] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inl (f.map_source ((h.circles_source k).1 hq))
  · rcases hi : τ.symm i with _ | k <;> rw [Equiv.symm_apply_eq] at hi <;> subst hi
    · exact Or.inr (Or.inr hp)
    · rw [← h.upper_old] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inl (f.map_source ((h.circles_source k).2 hq))

/-- The piece without the new circles is off all circles. -/
theorem new_subset_offCurves : W \ (range (B'.lower (σ none)) ∪ range (B'.upper (τ none))) ⊆
    offCurves (range ∘ B'.lower) (range ∘ B'.upper) := by
  rintro p ⟨hpW, hp⟩ (hl | hu)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hl
    rcases h.circles_cases (Or.inl hi) with ht | ht
    exacts [disjoint_left.1 h.disjoint ht hpW, hp ht]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    rcases h.circles_cases (Or.inr hi) with ht | ht
    exacts [disjoint_left.1 h.disjoint ht hpW, hp ht]

/-- **The new piece without its circles lies in the base region.** -/
theorem mem_baseRegion_new :
    W \ (range (B'.lower (σ none)) ∪ range (B'.upper (τ none))) ⊆ B'.baseRegion := by
  set N := W \ (range (B'.lower (σ none)) ∪ range (B'.upper (τ none))) with hN
  intro p hp
  obtain ⟨q, hq, hqW⟩ : ∃ q ∈ closure N, q ∉ W := by
    by_contra hall
    push Not at hall
    exact h.not_subset_compact (closure N) hall isClosed_closure.isCompact subset_closure
  have hqt : q ∉ f.target := fun ht => by
    obtain ⟨r, hrt, hrN⟩ := mem_closure_iff.1 hq _ f.open_target ht
    exact disjoint_left.1 h.disjoint hrt hrN.1
  obtain ⟨r, hrb, hrN⟩ := mem_closure_iff.1 hq _ B'.isOpen_baseRegion
    (h.base_of_notMem' q fun hh => hh.elim hqt hqW)
  obtain ⟨m, hm⟩ := mem_iUnion.1 hrb
  refine mem_iUnion.2 ⟨m, ?_⟩
  rw [connectedComponentIn_eq hm]
  exact h.isPreconnected.subset_connectedComponentIn hrN h.new_subset_offCurves hp

/-- Off the two pieces, and off the image of the core, only points of the base region lie off
the circles. -/
theorem mem_baseRegion_of_notMem_image {p : B'.Surface}
    (hp : p ∈ offCurves (range ∘ B'.lower) (range ∘ B'.upper)) (hK : p ∉ f '' K) :
    p ∈ B'.baseRegion := by
  by_cases ht : p ∈ f.target
  · have hs := f.map_target ht
    rw [← f.right_inv ht, h.base_iff _ hs]
    exact h.base_of_notMem _ fun hk => hK ⟨_, hk, f.right_inv ht⟩
  by_cases hW : p ∈ W
  · exact h.mem_baseRegion_new ⟨hW, fun hc => hc.elim
      (fun hl => hp (Or.inl (mem_iUnion.2 ⟨_, hl⟩)))
        fun hu => hp (Or.inr (mem_iUnion.2 ⟨_, hu⟩))⟩
  exact h.base_of_notMem' p fun hh => hh.elim ht hW

/-- There is a point of the domain outside the core. -/
theorem nonempty_source_diff : (f.source \ K).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
  have hKs : K = f.source := h.subset_source.antisymm hne
  have huniv : f.source = univ := by
    refine (isClopen_iff.1 ⟨hKs ▸ h.isCompact.isClosed, f.open_source⟩).resolve_left
      fun he => ?_
    exact Set.notMem_empty _ (he ▸ (h.circles_source ⟨0, B.d_pos⟩).1 ⟨1, rfl⟩)
  have htuniv : f.target = univ := by
    refine (isClopen_iff.1 ⟨?_, f.open_target⟩).resolve_left fun he => ?_
    · rw [← f.image_source_eq_target, huniv]
      exact (isCompact_univ.image_of_continuousOn (huniv ▸ f.continuousOn)).isClosed
    · exact Set.notMem_empty _ (he ▸ f.map_source
        (show B.w ⟨0, by rw [h.k_eq]; exact one_pos⟩ ∈ f.source from huniv ▸ mem_univ _))
  exact disjoint_left.1 h.disjoint (htuniv ▸ mem_univ c) (h.lower_new h.mem_new.1)

end IsSplitStabilisation

end FarFloer.Based

end
