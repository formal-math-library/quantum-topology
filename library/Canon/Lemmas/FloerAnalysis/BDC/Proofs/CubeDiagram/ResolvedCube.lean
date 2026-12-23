/-
The code of a diagram with several resolved strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedPersists

/-!
# The code of a diagram with several resolved strips

Crosscuts of the first squares of strips on different circles resolve any set of the strips, each
in one of two ways.  When each of the systems of circles so obtained has cells, the code without
the crossings of the arcs left out is read off it: the strips are resolved one after another,
first those that lose their first arc and then, in the mirror, the others.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main results

* `FloerAnalysis.BDC.exists_cellModel_outsideArcs`: the strips that lose their first arc.
* `FloerAnalysis.BDC.exists_secondStage`: the other strips in the mirror of that stage.
* `FloerAnalysis.BDC.exists_isReadOff_keptSet`: the code of every resolution.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ}

/-- The part of the lower circle left out at a strip by either choice. -/
def choicePart (hc : IsDartCode edge circ) (o : Fin m × ZMod 4)
    (arc : Fin m × ZMod 4 → ℝ → Y) (L k : ℕ) (t₀ t₁ : ℝ) (s : Bool) : Set Y :=
  bif s then secondPart hc o arc L k t₀ t₁ else deletedPart hc o arc k t₀ t₁

/-- The lower circles after the strips of a set are resolved. -/
def cubeLower {ι : Type*} (hc : IsDartCode edge circ) (o : ι → Fin m × ZMod 4)
    (a : Fin g × Circle → Y) (arc : Fin m × ZMod 4 → ℝ → Y) (L k : ι → ℕ) (γ : ι → ℝ → Y)
    (t₀ t₁ : ι → ℝ) (T : Finset ι) (s : ι → Bool) : Set Y :=
  (range a \ ⋃ j ∈ T, choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) (s j)) ∪
    ⋃ j ∈ T, γ j '' Icc 0 1

/-- Lower circles with a given range through the crossings of a set, which give cells to every
code that is read off them. -/
structure IsCarried (S : Set Y) (b : Fin g × Circle → Y) (w : Y) (circ : Fin m × Bool → Fin g)
    (pt : Fin m → Y) (C : Set Y) (K : Set (Fin m)) (a' : Fin g × Circle → Y) : Prop where
  /-- Their range. -/
  range_eq : range a' = C
  /-- The crossings of the set stay on their circles. -/
  circles : ∀ p ∈ K, ∃ u, a' (circ (p, false), u) = pt p
  /-- Codes read off them have cells. -/
  cells : ∀ {m' : ℕ} (edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4) (circ' : Fin m' × Bool → Fin g)
    (P' : Finset (Fin m' × ZMod 4)) (pt' : Fin m' → Y)
    (c' : Fin m' → OpenPartialHomeomorph S ℂ), IsReadOff S a' b w edge' circ' P' pt' c' →
    (∀ e i, ∃ p, circ' (p, e) = i) → ∃ arc', CellModel S a' b w edge' circ' P' pt' c' arc'

/-- A numbering of a set that meets every circle with a crossing reaches every circle, if all
circles have crossings. -/
theorem exists_circ_eq {K : Set (Fin m)} {m' : ℕ} {e : Fin m' → Fin m} (hK : MeetsCircles circ K)
    (hr : range e = K) (hmeet : ∀ e i, ∃ p, circ (p, e) = i) (v : Bool) (i : Fin g) :
    ∃ p, circ (e p, v) = i := by
  obtain ⟨p, rfl⟩ := hmeet v i
  obtain ⟨q, hq, hqc⟩ := hK v p
  obtain ⟨q', rfl⟩ := (hr ▸ hq : q ∈ range e)
  exact ⟨q', hqc⟩

/-- The basepoint of the code with all its crossings kept. -/
theorem mem_deleteBase_of_surjective {m' : ℕ} {e : Fin m' → Fin m} (he : Surjective e)
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (d : Fin m' × ZMod 4) :
    d ∈ deleteBase hc e P ↔ liftDart e d ∈ P := by
  classical
  have hall : ∀ p, p ∈ range e := he
  have hstart : ∀ u : Fin m × ZMod 4, start hc (range e) u = u := fun u => start_of_mem (hall _)
  have hnext : skipNext hc (range e) = faceNext edge :=
    funext fun u => by rw [skipNext, last_eq (hall _)]
  simp only [deleteBase, Finset.mem_filter, Finset.mem_univ, true_and, hstart, hnext]
  constructor
  · rintro ⟨x, hx, -, n, hn⟩
    rw [← hn]
    clear hn
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (hsat _).2 ih
  · intro hd
    cases hcol : endColour (liftDart e d)
    · refine ⟨facePrev edge (liftDart e d), (hsat _).1 ?_, ?_, 1, ?_⟩
      · rwa [faceNext_facePrev hc]
      · rw [endColour_facePrev hc, hcol]
        rfl
      · exact faceNext_facePrev hc _
    · exact ⟨_, hd, hcol, 0, rfl⟩

/-- A code that is read off circles is read off others with the same points, renumbered. -/
theorem IsReadOff.reindex (h : IsReadOff S a b w edge circ P pt c)
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) {m' : ℕ} {e : Fin m' → Fin m} (he : Bijective e)
    (hR : MeetsCircles circ (range e)) {a' : Fin g × Circle → Y} (ha : range a' = range a)
    (hcirc : ∀ p, ∃ u, a' (circ (p, false), u) = pt p) :
    IsReadOff S a' b w (deleteEdge e hR (hc := hc)) (fun p => circ (e p.1, p.2))
      (deleteBase hc e P) (pt ∘ e) (c ∘ e) := by
  have hlift : ∀ d, liftDart e (deleteEdge e hR (hc := hc) d) = edge (liftDart e d) := fun d =>
    (lift_deleteEdge (hc := hc) e hR d).trans (far_eq (he.2 _))
  have hnext : ∀ d, liftDart e (faceNext (deleteEdge e hR (hc := hc)) d) =
      faceNext edge (liftDart e d) := fun d => by
    rw [liftDart_faceNext (hc := hc) hR, skipNext, last_eq (show _ ∈ range e from he.2 _)]
  have hbase := fun d => mem_deleteBase_of_surjective (hc := hc) he.2 hsat d
  have hrange : range (pt ∘ e) = range pt := he.2.range_comp pt
  refine ⟨⟨h.crossings.1.comp he.1, fun y => ?_⟩, fun p => ⟨hcirc (e p), (h.circles (e p)).2⟩,
    fun p => ?_, fun p q => h.coherent (e p) (e q), fun d => ?_, ⟨?_, fun d => ?_⟩,
    fun d hd => ?_, fun y hy hw => ?_⟩
  · rw [hrange, ha]
    exact h.crossings.2 y
  · rw [ha]
    exact h.chart (e p)
  · obtain ⟨-, hne, H, h1, h2, h3, h4, h5, h6, h7⟩ := h.strips (liftDart e d)
    refine ⟨(isDartCode_deleteEdge (hc := hc) e hR he.1).edge_edge d, fun q => hne ?_, H, h1,
      h2, ?_, fun t ht => ?_, h5, ?_, fun s hs => ⟨(h7 s hs).1, ?_, fun t ht => ?_⟩⟩
    · exact (hlift d).symm.trans (congrArg (liftDart e) q)
    · rw [h3, ← hlift]
      rfl
    · rw [ha, hrange]
      exact h4 t ht
    · rw [← hlift] at h6
      exact h6
    · have := (h7 s hs).2.1
      rw [← hnext] at this
      exact this
    · rw [ha]
      exact (h7 s hs).2.2 t ht
  · rw [ha]
    exact h.base.1
  · rw [hbase, ha]
    exact h.base.2 (liftDart e d)
  · rw [ha]
    exact h.disc (liftDart e d) (mt (hbase d).2 hd)
  · rw [ha] at hy hw ⊢
    obtain ⟨d, hd⟩ := h.exists_corner y hy hw
    obtain ⟨p, hp⟩ := he.2 d.1
    exact ⟨(p, d.2), by show cornerSet (c (e p)) d.2 ⊆ _; rwa [hp]⟩

variable {ι : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ} {γ : ι → ℝ → Y} {t₀ t₁ : ι → ℝ}
  (hR : ∀ j, IsResolution S a b w P pt c arc hc (o j) (L j) (k j) (N j) (γ j) (t₀ j) (t₁ j))
  (hdist : Injective fun j => circ ((o j).1, false))

include hR

/-- A point left out at a strip is on a lower arc of its circle or a crossing. -/
theorem choicePart_cases {j : ι} {s : Bool} {y : Y}
    (hy : y ∈ choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) s) :
    (∃ d, endColour d = false ∧ circ (d.1, false) = circ ((o j).1, false) ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, y = arc d t) ∨ y ∈ range pt := by
  cases s
  · rcases (hR j).mem_deletedPart hy with ⟨d, hd, t, ht, e⟩ | ⟨p, -, e⟩
    · refine Or.inl ⟨d, (hR j).colour_of_isFirstArc hd, ?_, t, ht, e⟩
      obtain ⟨i, -, rfl | rfl⟩ := hd <;> exact (hR j).strip.circ_pt _
    · exact Or.inr ⟨p, e.symm⟩
  · rcases (hR j).mirror.mem_deletedPart hy with ⟨d, hd, t, ht, e⟩ | ⟨p, -, e⟩
    · refine Or.inl ⟨mirrorEnd d, ?_, ?_, t, ht, e⟩
      · rw [endColour_mirrorEnd]
        exact (hR j).mirror.colour_of_isFirstArc hd
      · obtain ⟨i, -, rfl | rfl⟩ := hd <;>
          exact ((hR j).mirror.strip.circ_pt _).trans ((hR j).strip.circ_pt _)
    · exact Or.inr ⟨p, e.symm⟩

include hdist

/-- What is left out at one strip avoids the arcs of the circle of another. -/
theorem arc_notMem_choicePart {i j : ι} (hij : i ≠ j) (s : Bool) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    arc (pos hc (o i) n) t ∉ choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) s := by
  intro hy
  rcases choicePart_cases hR hy with ⟨d, hcol, hd, t', ht', e⟩ | hp
  · refine hij (hdist ((((hR i).strip.circ_pt n).symm.trans ?_).trans hd))
    rcases (hR i).cells.eq_of_arc_eq ht ht' e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · have h := hc.circ_edge (pos hc (o i) n)
      rw [show endColour (pos hc (o i) n) = false from
        (colour_pos hc (o i) n).trans (hR i).strip.colour] at h
      exact h.symm
  · exact (hR i).cells.arc_notMem _ t ht hp

/-- What is left out at one strip avoids the crosscut of another. -/
theorem disjoint_crosscut_choicePart {i j : ι} (hij : i ≠ j) (s : Bool) :
    Disjoint (γ i '' Icc 0 1) (choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) s) := by
  refine disjoint_left.2 fun y hγ hy => ?_
  rcases choicePart_cases hR hy with ⟨d, hcol, hd, t, ht, rfl⟩ | ⟨p, rfl⟩
  · refine (hR i).arc_notMem_crosscut (fun hfirst => hij (hdist (Eq.trans ?_ hd)))
      (Ioo_subset_Icc_self ht) hγ
    obtain ⟨n, -, rfl | rfl⟩ := hfirst <;> exact ((hR i).strip.circ_pt _).symm
  · exact (hR i).pt_notMem_crosscut p hγ

/-- The arcs of the circle of an unresolved strip stay. -/
theorem arc_mem_cubeLower {T : Finset ι} {s : ι → Bool} {i : ι} (hi : i ∉ T) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    arc (pos hc (o i) n) t ∈ cubeLower hc o a arc L k γ t₀ t₁ T s := by
  refine Or.inl ⟨?_, ?_⟩
  · have := (hR i).cells.arc_mem (pos hc (o i) n) t (Ioo_subset_Icc_self ht)
    rwa [show endColour (pos hc (o i) n) = false from
      (colour_pos hc (o i) n).trans (hR i).strip.colour] at this
  · simp only [mem_iUnion, not_exists]
    exact fun j hj => arc_notMem_choicePart hR hdist (fun (e : i = j) => hi (e ▸ hj)) _ n ht

/-- One strip more. -/
theorem cubeLower_insert [DecidableEq ι] {T : Finset ι} {s : ι → Bool} {j : ι} (hj : j ∉ T) :
    (cubeLower hc o a arc L k γ t₀ t₁ T s \
        choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) (s j)) ∪ γ j '' Icc 0 1 =
      cubeLower hc o a arc L k γ t₀ t₁ (insert j T) s := by
  simp only [cubeLower, Finset.set_biUnion_insert]
  have hd : Disjoint (⋃ i ∈ T, γ i '' Icc 0 1)
      (choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) (s j)) := by
    simp only [disjoint_iUnion_left]
    exact fun i hi => disjoint_crosscut_choicePart hR hdist (fun e : i = j => hj (e ▸ hi)) _
  rw [Set.union_sdiff_distrib, Set.sdiff_sdiff, hd.sdiff_eq_left, union_assoc,
    union_comm (⋃ i ∈ T, γ i '' Icc 0 1), union_comm (⋃ i ∈ T, choicePart _ _ _ _ _ _ _ _)]

variable (hgood : IsRigidBase edge P) [T2Space Y]

include hgood

/-- **An unresolved strip in the code without some first arcs**: it has the same crosscut, and
either choice leaves out the same part. -/
theorem exists_resolution_outsideArcs {T : Finset ι} {a₁ : Fin g × Circle → Y}
    (ha₁ : range a₁ = cubeLower hc o a arc L k γ t₀ t₁ T fun _ => false) {m₁ : ℕ}
    {e₁ : Fin m₁ → Fin m} (he₁ : Injective e₁) (hK₁ : MeetsCircles circ (range e₁))
    (hr₁ : range e₁ = outsideArcs hc o k T) {c₁ : Fin m₁ → OpenPartialHomeomorph S ℂ}
    {arc₁ : Fin m₁ × ZMod 4 → ℝ → Y}
    (C₁ : CellModel S a₁ b w (deleteEdge e₁ hK₁ (hc := hc)) (fun p => circ (e₁ p.1, p.2))
      (deleteBase hc e₁ P) (pt ∘ e₁) c₁ arc₁) {i : ι} (hi : i ∉ T)
    (hreg : ∀ u, liftDart e₁ u = corner hc (o i) (k i) 0 →
      cornerRegion (range a₁ ∪ range b) c₁ u =
        cornerRegion (range a ∪ range b) c (corner hc (o i) (k i) 0)) :
    ∃ o' t₀' t₁',
      (∀ n, liftDart e₁ (pos (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁) o' n) =
        pos hc (o i) n) ∧
      IsResolution S a₁ b w (deleteBase hc e₁ P) (pt ∘ e₁) c₁ arc₁
        (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁) o' (L i) (k i) (N i) (γ i) t₀' t₁' ∧
      deletedPart (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁) o' arc₁ (k i) t₀' t₁' =
        deletedPart hc (o i) arc (k i) (t₀ i) (t₁ i) ∧
      secondPart (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁) o' arc₁ (L i) (k i) t₀' t₁' =
        secondPart hc (o i) arc (L i) (k i) (t₀ i) (t₁ i) := by
  classical
  have h := fun j => (hR j).strip
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁
  have hd₁ : IsDeletable hc (range e₁) P := by
    have := hr₁ ▸ hK₁
    rw [hr₁]
    exact isDeletable_outsideArcs h hdist this hgood.sat (hgood.four hc)
  have hkeep := pt_mem_range h hdist hi hr₁
  obtain ⟨o', ho'⟩ := exists_liftDart_eq (u := o i) (hkeep 0)
  have hpos := lift_pos (hR := hK₁) (hc' := hc₁) ho' hkeep
  obtain ⟨t₀', t₁', hR', hdel, hsec⟩ := (hR i).exists_persists C₁
    (IsStrip.persists (hR := hK₁) (hc' := hc₁) ho' hkeep (h i) he₁ hd₁)
    (rigid_and_submatrix h hdist hgood T e₁ he₁ hK₁ hr₁).1.sat hpos
    (fun n t ht => ha₁ ▸ arc_mem_cubeLower hR hdist hi n ht)
    (hreg _ (lift_corner (hc' := hc₁) ho' hkeep _ _))
  exact ⟨o', t₀', t₁', hpos, hR', hdel, hsec⟩

variable (hmeet : ∀ e i, ∃ p, circ (p, e) = i)

include hmeet

/-- **The strips that lose their first arc.**  The code without these arcs is read off the
resolved circles, and it keeps the first squares of the other strips. -/
theorem exists_cellModel_outsideArcs [Nonempty ι] (T : Finset ι) :
    ∀ (A : Finset ι → Fin g × Circle → Y), (∀ T' ⊆ T, IsCarried S b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' fun _ => false) (outsideArcs hc o k T') (A T')) →
    ∀ {m₁ : ℕ} (e : Fin m₁ → Fin m), Injective e →
    ∀ (hK : MeetsCircles circ (range e)), range e = outsideArcs hc o k T →
      ∃ c' arc', CellModel S (A T) b w (deleteEdge e hK (hc := hc))
          (fun p => circ (e p.1, p.2)) (deleteBase hc e P) (pt ∘ e) c' arc' ∧
        ∀ i ∉ T, ∀ u, liftDart e u = corner hc (o i) (k i) 0 →
          cornerRegion (range (A T) ∪ range b) c' u =
            cornerRegion (range a ∪ range b) c (corner hc (o i) (k i) 0) := by
  classical
  have h := fun j => (hR j).strip
  have C : CellModel S a b w edge circ P pt c arc := (hR (Classical.arbitrary ι)).cells
  induction T using Finset.induction_on with
  | empty =>
    intro A hA m₁ e he hK hr
    have hsur : Surjective e := fun p =>
      show p ∈ range e by rw [hr]; simp [outsideArcs]
    have hA₀ := hA ∅ subset_rfl
    have ha : range (A ∅) = range a := by simp [hA₀.range_eq, cubeLower]
    have hro := C.readOff.reindex (hc := hc) hgood.sat ⟨he, hsur⟩ hK ha fun p =>
      hA₀.circles p (by simp [outsideArcs])
    obtain ⟨arc', hC'⟩ :=
      hA₀.cells _ _ _ _ _ hro (exists_circ_eq hK rfl hmeet)
    refine ⟨_, arc', hC', fun i _ u hu => ?_⟩
    rw [ha, ← hu]
    rfl
  | insert j T hj ih =>
    intro A hA m₂ e he hK hr
    obtain ⟨m₁, e₁, e₂, he₁, hK₁, o₁, -, hd₂, rfl, he₂, hr₁, hpt₁, hr₂, hedge, hbase⟩ :=
      exists_step h hdist hgood hj he hK hr fun e₁ he₁ hK₁ hr₁ =>
        (rigid_and_submatrix h hdist hgood T e₁ he₁ hK₁ hr₁).1
    obtain ⟨c₁, arc₁, C₁, hreg₁⟩ :=
      ih A (fun T' hT' => hA T' (hT'.trans (Finset.subset_insert _ _))) e₁ he₁ hK₁ hr₁
    set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁
    have hA₁ := hA T (Finset.subset_insert _ _)
    have hleft := fun i (hi : i ∉ T) =>
      exists_resolution_outsideArcs hR hdist hgood hA₁.range_eq he₁ hK₁ hr₁ C₁ hi (hreg₁ i hi)
    obtain ⟨oj, s₀, s₁, hposj, hRj, hdelj, -⟩ := hleft j hj
    have hr₂' : range e₂ = outsideArc hc₁ oj (k j) := by
      rw [hr₂]
      have hq : ∀ n, Gadget.pt hc₁ oj n = Gadget.pt hc₁ o₁ n := fun n =>
        he₁ ((congrArg Prod.fst (hposj n)).trans (hpt₁ n).symm)
      simp only [outsideArc, hq]
    have hA₂ := hA (insert j T) subset_rfl
    have ha : range (A (insert j T)) =
        resolvedLower hc₁ oj (A T) arc₁ (k j) (γ j) s₀ s₁ := by
      rw [hA₂.range_eq, resolvedLower, hdelj, hA₁.range_eq,
        ← cubeLower_insert hR hdist hj]
      rfl
    have hmem : ∀ p, e₁ (e₂ p) ∈ outsideArcs hc o k (insert j T) := fun p => hr ▸ ⟨p, rfl⟩
    obtain ⟨c₂, hro, -, hun⟩ := hRj.exists_isReadOff_deleteEdge he₂ hr₂' hd₂ ha
      (fun p => hA₂.circles _ (hmem p))
    rw [hedge, hbase] at hro
    obtain ⟨arc₂, C₂⟩ :=
      hA₂.cells _ _ _ _ _ hro (exists_circ_eq hK rfl hmeet)
    refine ⟨c₂, arc₂, C₂, fun i hi u hu => ?_⟩
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨oi, r₀, r₁, hposi, hRi, -, -⟩ := hleft i hi.2
    have hu₁ : liftDart e₂ u = corner hc₁ oi (k i) 0 := by
      refine liftDart_injective he₁ ?_
      rw [corner_zero, hposi, ← corner_zero]
      exact hu
    rw [hun u ?_ fun x hx hfirst => ?_, hu₁]
    · exact hreg₁ i hi.2 _ (by rw [corner_zero, hposi, ← corner_zero])
    · rw [hu₁]
      exact hRi.strip.off 1 le_rfl hRi.strip.one_le _ (by simp [square])
    · rw [hu₁, hRi.faceOf_square.1] at hx
      have hxc : circ (e₁ x.1, false) = circ (e₁ oi.1, false) := by
        rcases mem_square_iff.1 hx with rfl | rfl | rfl | rfl <;> exact hRi.strip.circ_pt _
      have hjc : circ (e₁ x.1, false) = circ (e₁ oj.1, false) := by
        obtain ⟨n, -, rfl | rfl⟩ := hfirst <;> exact hRj.strip.circ_pt _
      have ei : e₁ oi.1 = (o i).1 := congrArg Prod.fst (hposi 0)
      have ej : e₁ oj.1 = (o j).1 := congrArg Prod.fst (hposj 0)
      rw [ei] at hxc
      rw [ej] at hjc
      exact hi.1 (hdist (hxc.symm.trans hjc))

omit hR hdist hgood [T2Space Y] hmeet in
/-- Where every strip of the set loses its first arc, the circles are those of that stage. -/
theorem IsCarried.of_false {T : Finset ι} {s : ι → Bool} (hs : ∀ j ∈ T, s j = false)
    {a' : Fin g × Circle → Y}
    (h : IsCarried S b w circ pt (cubeLower hc o a arc L k γ t₀ t₁ T s) (keptSet hc o L k T s)
      a') :
    IsCarried S b w circ pt (cubeLower hc o a arc L k γ t₀ t₁ T fun _ => false)
      (outsideArcs hc o k T) a' := by
  have hC : cubeLower hc o a arc L k γ t₀ t₁ T (fun _ => false) =
      cubeLower hc o a arc L k γ t₀ t₁ T s := by
    simp only [cubeLower]
    exact congrArg (fun X => (range a \ X) ∪ _) (iUnion₂_congr fun j hj => by rw [hs j hj])
  have hk : outsideArcs hc o k T = keptSet hc o L k T s := by
    ext p
    exact ⟨fun hp j hj => ⟨fun _ => hp j hj, fun hb => by simp [hs j hj] at hb⟩,
      fun hp j hj => (hp j hj).1 (hs j hj)⟩
  rw [hC, hk]
  exact h

/-- **The second stage**: in the mirror of the code without the first arcs of the strips with
bit `false` the others are strips that lose their first arc, and the circles of every resolution
are carried there. -/
theorem exists_secondStage {T : Finset ι} {s : ι → Bool}
    (A : Finset ι → Fin g × Circle → Y) (hA : ∀ T' ⊆ T, IsCarried S b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' s) (keptSet hc o L k T' s) (A T')) {m₁ : ℕ}
    {e₁ : Fin m₁ → Fin m} (he₁ : Injective e₁) (hK₁ : MeetsCircles circ (range e₁))
    (hr₁ : range e₁ = outsideArcs hc o k (T.filter fun j => s j = false)) [Nonempty ι] :
    ∃ (c₁ : Fin m₁ → OpenPartialHomeomorph S ℂ) (arc₁ : Fin m₁ × ZMod 4 → ℝ → Y)
      (o₂ : {j // j ∉ T.filter fun j => s j = false} → Fin m₁ × ZMod 4)
      (r₀ r₁ : {j // j ∉ T.filter fun j => s j = false} → ℝ)
      (T₂ : Finset {j // j ∉ T.filter fun j => s j = false})
      (up : Finset {j // j ∉ T.filter fun j => s j = false} → Finset ι),
      CellModel S (A (T.filter fun j => s j = false)) b w (deleteEdge e₁ hK₁ (hc := hc))
        (fun p => circ (e₁ p.1, p.2)) (deleteBase hc e₁ P) (pt ∘ e₁) c₁ arc₁ ∧
      (∀ i, IsResolution S (A (T.filter fun j => s j = false)) b w
        (mirrorBase (deleteBase hc e₁ P)) (pt ∘ e₁) (fun p => mirrorChart (c₁ p))
        (fun d => arc₁ (mirrorEnd d))
        (isDartCode_mirror (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁)) (o₂ i) (L i)
        (L i - k i) (N i) (fun t => γ i (1 - t)) (r₁ i) (r₀ i)) ∧
      (Injective fun i => circ (e₁ (o₂ i).1, false)) ∧ up T₂ = T ∧
      ∀ T' ⊆ T₂, up T' ⊆ T ∧
        (∀ q, q ∈ outsideArcs (isDartCode_mirror (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁))
          o₂ (fun i => L i - k i) T' ↔ e₁ q ∈ keptSet hc o L k (up T') s) ∧
        IsCarried S b w (fun p => circ (e₁ p.1, p.2)) (pt ∘ e₁)
          (cubeLower (isDartCode_mirror (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁)) o₂
            (A (T.filter fun j => s j = false)) (fun d => arc₁ (mirrorEnd d)) (fun i => L i)
            (fun i => L i - k i) (fun i t => γ i (1 - t)) r₁ r₀ T' fun _ => false)
          (outsideArcs (isDartCode_mirror (isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁)) o₂
            (fun i => L i - k i) T') (A (up T')) := by
  classical
  have h := fun j => (hR j).strip
  set F := T.filter fun j => s j = false with hF
  have hFT : F ⊆ T := Finset.filter_subset _ _
  have hsF : ∀ T' ⊆ F, ∀ j ∈ T', s j = false := fun T' hT' j hj =>
    (Finset.mem_filter.1 (hT' hj)).2
  have hA₁ : ∀ T' ⊆ F, IsCarried S b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' fun _ => false) (outsideArcs hc o k T') (A T') :=
    fun T' hT' => (hA T' (hT'.trans hFT)).of_false (hsF T' hT')
  obtain ⟨c₁, arc₁, C₁, hreg₁⟩ :=
    exists_cellModel_outsideArcs hR hdist hgood hmeet F A hA₁ e₁ he₁ hK₁ hr₁
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁
  -- the other strips in the smaller code
  have hleft := fun i : {j // j ∉ F} => exists_resolution_outsideArcs hR hdist hgood
    (hA₁ F subset_rfl).range_eq he₁ hK₁ hr₁ C₁ i.2 (hreg₁ i i.2)
  choose o₁ r₀ r₁ hpos₁ hR₁ _hdel₁ hsec₁ using hleft
  have hRm := fun i => (hR₁ i).mirror
  have hdistm : Injective fun i : {j // j ∉ F} =>
      circ (e₁ (mirrorDart hc₁ (o₁ i) (k i)).1, false) := by
    intro i j hij
    refine Subtype.ext (hdist ?_)
    have q : ∀ i : {j // j ∉ F}, circ (e₁ (mirrorDart hc₁ (o₁ i) (k i)).1, false) =
        circ ((o i).1, false) := fun i => by
      rw [show e₁ (mirrorDart hc₁ (o₁ i) (k i)).1 = Gadget.pt hc (o i) (k i) from
        congrArg Prod.fst (hpos₁ i (k i))]
      exact (h i).circ_pt _
    exact (q i).symm.trans (hij.trans (q j))
  -- the kept crossings
  set T₂ : Finset {j // j ∉ F} := T.subtype fun j => j ∉ F with hT₂
  let up : Finset {j // j ∉ F} → Finset ι := fun T' => F ∪ T'.map (Embedding.subtype _)
  have hs₂ : ∀ i ∈ T₂, s i = true := fun i hi => by
    by_contra hs
    exact i.2 (Finset.mem_filter.2 ⟨Finset.mem_subtype.1 hi, Bool.eq_false_iff.2 hs⟩)
  have hkept : ∀ T' ⊆ T₂, ∀ q, q ∈ outsideArcs (isDartCode_mirror hc₁)
      (fun i => mirrorDart hc₁ (o₁ i) (k i)) (fun i => L i - k i) T' ↔
        e₁ q ∈ keptSet hc o L k (up T') s := by
    intro T' hT' q
    have hout : e₁ q ∈ outsideArcs hc o k F := hr₁ ▸ ⟨q, rfl⟩
    have harc : ∀ i : {j // j ∉ F}, q ∈ outsideArc (isDartCode_mirror hc₁)
        (mirrorDart hc₁ (o₁ i) (k i)) (L i - k i) ↔ e₁ q ∈ insideArc hc (o i) (L i) (k i) :=
      fun i => by
        rw [outsideArc_mirror _ (by have := (h i).lt_right; omega)]
        refine forall₃_congr fun n _ _ => not_congr ?_
        rw [show Gadget.pt hc (o i) n = e₁ (Gadget.pt hc₁ (o₁ i) n) from
          (congrArg Prod.fst (hpos₁ i n)).symm]
        exact he₁.eq_iff.symm
    constructor
    · intro hq j hj
      rcases Finset.mem_union.1 hj with hj | hj
      · exact ⟨fun _ => hout j hj, fun hs => by simp [hsF F subset_rfl j hj] at hs⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        refine ⟨fun hs => ?_, fun _ => (harc i).1 (hq i hi)⟩
        rw [Embedding.subtype_apply, hs₂ i (hT' hi)] at hs
        exact absurd hs (by decide)
    · intro hq i hi
      exact (harc i).2 ((hq i (Finset.mem_union_right _ (Finset.mem_map.2 ⟨i, hi, rfl⟩))).2
        (hs₂ i (hT' hi)))
  have hup : up T₂ = T := by
    rw [show up T₂ = F ∪ T₂.map (Embedding.subtype _) from rfl, hT₂, Finset.subtype_map, hF]
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hupT : ∀ T' ⊆ T₂, up T' ⊆ T := fun T' hT' =>
    (Finset.union_subset_union subset_rfl (Finset.map_subset_map.2 hT')).trans hup.subset
  -- the circles of the second stage
  have hA₂ : ∀ T' ⊆ T₂, IsCarried S b w (fun p => circ (e₁ p.1, p.2)) (pt ∘ e₁)
      (cubeLower (isDartCode_mirror hc₁) (fun i => mirrorDart hc₁ (o₁ i) (k i)) (A F)
        (fun d => arc₁ (mirrorEnd d)) (fun i => L i) (fun i => L i - k i)
        (fun i t => γ i (1 - t)) r₁ r₀ T' fun _ => false)
      (outsideArcs (isDartCode_mirror hc₁) (fun i => mirrorDart hc₁ (o₁ i) (k i))
        (fun i => L i - k i) T') (A (up T')) := by
    intro T' hT'
    have hU := hA (up T') (hupT T' hT')
    refine ⟨?_, fun q hq => hU.circles _ ((hkept T' hT' q).1 hq), hU.cells⟩
    rw [hU.range_eq]
    simp only [cubeLower]
    rw [show range (A F) = _ from (hA F hFT).range_eq]
    have himg : ∀ i : {j // j ∉ F},
        (fun t => γ i (1 - t)) '' Icc (0 : ℝ) 1 = γ i '' Icc 0 1 := fun i => by
      rw [show (fun t => γ i (1 - t)) = γ i ∘ fun t => 1 - t from rfl, image_comp,
        image_const_sub_Icc]
      norm_num
    have hpart : ∀ i : {j // j ∉ F}, i ∈ T' →
        choicePart (isDartCode_mirror hc₁) (mirrorDart hc₁ (o₁ i) (k i))
          (fun d => arc₁ (mirrorEnd d)) (L i) (L i - k i) (r₁ i) (r₀ i) false =
        choicePart hc (o i) arc (L i) (k i) (t₀ i) (t₁ i) (s i) := fun i hi => by
      rw [hs₂ i (hT' hi)]
      exact hsec₁ i
    have hdisj : Disjoint (⋃ j ∈ F, γ j '' Icc 0 1)
        (⋃ i ∈ T', choicePart hc (o i.1) arc (L i) (k i) (t₀ i) (t₁ i) (s i)) := by
      simp only [disjoint_iUnion_left, disjoint_iUnion_right]
      exact fun i _ j hj => disjoint_crosscut_choicePart hR hdist
        (fun e : j = i.1 => i.2 (e ▸ hj)) _
    simp only [cubeLower, himg, iUnion₂_congr hpart]
    simp only [up, Finset.set_biUnion_union, Finset.map_eq_image, Finset.set_biUnion_finset_image,
      Embedding.subtype_apply]
    rw [Set.union_sdiff_distrib, Set.sdiff_sdiff, hdisj.sdiff_eq_left, union_assoc]
  exact ⟨c₁, arc₁, fun i => mirrorDart hc₁ (o₁ i) (k i), r₀, r₁, T₂, up, C₁, hRm, hdistm, hup,
    fun T' hT' => ⟨hupT T' hT', hkept T' hT', hA₂ T' hT'⟩⟩

/-- **The code of every resolution**: the strips of the set with bit `true` lose their second
arc, the others their first. -/
theorem exists_isReadOff_keptSet [Nonempty ι] {T : Finset ι} {s : ι → Bool}
    (A : Finset ι → Fin g × Circle → Y) (hA : ∀ T' ⊆ T, IsCarried S b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T' s) (keptSet hc o L k T' s) (A T'))
    {m' : ℕ} (e : Fin m' → Fin m) (he : Injective e) (hK : MeetsCircles circ (range e))
    (hr : range e = keptSet hc o L k T s) :
    ∃ c', IsReadOff S (A T) b w (deleteEdge e hK (hc := hc)) (fun p => circ (e p.1, p.2))
      (deleteBase hc e P) (pt ∘ e) c' := by
  classical
  have h := fun j => (hR j).strip
  set F := T.filter fun j => s j = false with hF
  have hFT : F ⊆ T := Finset.filter_subset _ _
  have hsF : ∀ T' ⊆ F, ∀ j ∈ T', s j = false := fun T' hT' j hj => (Finset.mem_filter.1 (hT' hj)).2
  have hsub : range e ⊆ outsideArcs hc o k F := fun p hp j hj => by
    rw [hr] at hp
    exact (hp j (hFT hj)).1 (hsF F subset_rfl j hj)
  obtain ⟨m₁, e₁, he₁, hr₁⟩ : ∃ (m₁ : ℕ) (e₁ : Fin m₁ → Fin m),
      Injective e₁ ∧ range e₁ = outsideArcs hc o k F :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc o k F)).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hK₁ : MeetsCircles circ (range e₁) := hr₁ ▸ hK.mono hsub
  obtain ⟨c₁, arc₁, o₂, r₀, r₁, T₂, up, C₁, hRm, hdistm, hup, hstage⟩ :=
    exists_secondStage hR hdist hgood hmeet A hA he₁ hK₁ hr₁
  have hgood₁ := (rigid_and_submatrix h hdist hgood F e₁ he₁ hK₁ hr₁).1
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hK₁ he₁
  -- the second stage
  choose e₂ he₂' using fun q => show e q ∈ range e₁ from hr₁ ▸ hsub ⟨q, rfl⟩
  obtain rfl : e = e₁ ∘ e₂ := funext fun q => (he₂' q).symm
  have he₂ : Injective e₂ := he.of_comp
  have hK₂ := meetsCircles_of_comp hK
  have hr₂ : range e₂ = outsideArcs (isDartCode_mirror hc₁)
      o₂ (fun i => L i - k i) T₂ := by
    ext q
    rw [(hstage T₂ subset_rfl).2.1 q, hup, ← hr, range_comp, he₁.mem_set_image]
  obtain ⟨c₂, arc₂, C₂⟩ : ∃ c₂ arc₂, CellModel S (A T) b w
      (deleteEdge e₂ hK₂ (hc := isDartCode_mirror hc₁))
      (fun p => circ (e₁ (e₂ p.1), p.2))
      (deleteBase (isDartCode_mirror hc₁) e₂ (mirrorBase (deleteBase hc e₁ P)))
      ((pt ∘ e₁) ∘ e₂) c₂ arc₂ := by
    cases isEmpty_or_nonempty {j // j ∉ F}
    · have hT0 : T₂ = ∅ := Finset.eq_empty_of_isEmpty T₂
      have hFT' : T = F := Finset.Subset.antisymm (fun j hj => by
        by_contra hjF
        exact isEmptyElim (⟨j, hjF⟩ : {j // j ∉ F})) hFT
      have hsur : Surjective e₂ := fun p => show p ∈ range e₂ by
        rw [hr₂, hT0]; simp [outsideArcs]
      have hro := C₁.mirror.readOff.reindex (hc := isDartCode_mirror hc₁)
        (faceNext_mem_mirrorBase hc₁ hgood₁.sat) ⟨he₂, hsur⟩ hK₂ rfl
        fun p => (C₁.readOff.circles p).1
      obtain ⟨arc₂, hC₂⟩ := (hA F hFT).cells _ _ _ _ _ hro (exists_circ_eq hK rfl hmeet)
      exact ⟨_, arc₂, hFT'.symm ▸ hC₂⟩
    · obtain ⟨c₂, arc₂, C₂, -⟩ := exists_cellModel_outsideArcs hRm hdistm (hgood₁.mirror hc₁)
        (exists_circ_eq hK₁ rfl hmeet) T₂ (fun T' => A (up T'))
        (fun T' hT' => (hstage T' hT').2.2) e₂ he₂ hK₂ hr₂
      exact ⟨c₂, arc₂, by rw [← hup]; exact C₂⟩
  have hbase : mirrorBase (deleteBase (isDartCode_mirror hc₁) e₂
      (mirrorBase (deleteBase hc e₁ P))) = deleteBase hc (e₁ ∘ e₂) P := by
    rw [deleteBase_mirror (hc := hc₁) hK₂ he₂ hgood₁.sat, mirrorBase_mirrorBase]
    exact deleteBase_keptSet h hdist hgood.sat (hgood.four hc) he₁ he₂ hK₁ hr₁ hK hr
  have hedge : mirrorEdge (deleteEdge e₂ hK₂ (hc := isDartCode_mirror hc₁)) =
      deleteEdge (e₁ ∘ e₂) hK (hc := hc) := by
    rw [deleteEdge_mirror (hc := hc₁) hK₂ he₂, mirrorEdge_mirrorEdge]
    exact funext (deleteEdge_deleteEdge hK₁ he₁ hK₂ he₂)
  have hro := C₂.mirror.readOff
  rw [hedge, hbase] at hro
  exact ⟨_, hro⟩

end FloerAnalysis.BDC

end
