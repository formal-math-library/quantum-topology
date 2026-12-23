/-
The parallels of a series on one strand and its cable.
-/
import Canon.Aarhus.Proofs.ClosingPairsReads
import Canon.Jacobi.ParallelStrands
import Canon.Lemmas.Jacobi.Cabling.ChordBridge
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# Parallels and cables

An element of the algebra of chord diagrams on one strand gives, by closing it and cutting the
circle open at the start of the strand, a diagram on one interval. The parallels of that diagram
and the cable of the element are a pair.

## Main definitions and results

* `Aarhus.lineDiagram D`: the chord diagram `D` on one strand as a diagram on an interval.
* `Aarhus.openLine`: the interval diagram of a chord diagram on a circle.
* `Aarhus.parallel_mem_strandPairs`: parallels and cables form pairs.
-/

noncomputable section

namespace Aarhus

open Jacobi StrandChord ChordDiagram

variable {m : ℕ}

/-- The end points of a diagram on one strand from the top. -/
def linePoints (D : StrandChord.Diagram (Fin 1)) :
    List {x : Fin 1 × ℕ // x ∈ chordPoints D.chords} :=
  ((List.finRange (D.count 0)).reverse : List (Fin (D.count 0))).map fun h : Fin (D.count 0) =>
    ⟨((0 : Fin 1), (h : ℕ)), (D.mem_points_iff 0 h).2 h.isLt⟩

theorem pairwise_linePoints (D : StrandChord.Diagram (Fin 1)) :
    (linePoints D).Pairwise fun x y => y.1.2 < x.1.2 := by
  rw [linePoints, List.pairwise_map, List.pairwise_reverse]
  exact (List.pairwise_lt_finRange _).imp fun h => h

theorem nodup_linePoints (D : StrandChord.Diagram (Fin 1)) : (linePoints D).Nodup :=
  (pairwise_linePoints D).imp fun h e => h.ne' (by rw [e])

theorem mem_linePoints (D : StrandChord.Diagram (Fin 1))
    (x : {x : Fin 1 × ℕ // x ∈ chordPoints D.chords}) : x ∈ linePoints D := by
  obtain ⟨⟨a, h⟩, hx⟩ := x
  obtain rfl : a = 0 := Subsingleton.elim _ _
  exact List.mem_map.2 ⟨⟨h, (D.mem_points_iff 0 h).1 hx⟩,
    List.mem_reverse.2 (List.mem_finRange _), rfl⟩

/-- A chord diagram on one strand as a diagram on an interval. -/
def lineDiagram (D : StrandChord.Diagram (Fin 1)) : TangleDiagram Unit :=
  pairingTangle (partner D.chords) D.isChordSet_chords.partner_involutive
    D.isChordSet_chords.partner_ne (linePoints D) (nodup_linePoints D) (mem_linePoints D)

/-- A chord diagram on a circle cut open to an interval. -/
def openLine : ChordDiagram.Space ℂ 1 →ₗ[ℂ] TangleSpace ℂ (fun _ : Unit => SiteKind.interval) :=
  ((TangleSpace.connSum ℂ (fun _ : Unit => SiteKind.interval) () (Or.inl rfl)).flip
    (TangleSpace.of ℂ _ (TangleDiagram.empty Unit))).comp (ofChordSpace ℂ)

/-- Closing and cutting open gives the diagram on an interval. -/
theorem openLine_closure_of (D : StrandChord.Diagram (Fin 1)) :
    openLine (ChordAlgebra.closure ℂ [0] (ChordAlgebra.of ℂ (Fin 1) D)) =
      TangleSpace.of ℂ (fun _ : Unit => SiteKind.interval) (lineDiagram D) := by
  have ho0 : ∀ s : Fin 1, s ∈ ([0] : List (Fin 1)) := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self _
  have hinj0 := walkKey_injective ho0
  have hsort : ((linePoints D).map fun x => walkKey ([0] : List (Fin 1)) x.1).Pairwise
      (· < ·) := by
    rw [List.pairwise_map]
    refine (pairwise_linePoints D).imp fun {x y} h => ?_
    exact walkKey_lt_walkKey.2 (Or.inr ⟨by rw [Subsingleton.elim x.1.1 y.1.1], h⟩)
  have h1 : ofChordSpace ℂ (ChordAlgebra.closure ℂ [0] (ChordAlgebra.of ℂ (Fin 1) D)) =
      TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) (lineDiagram D) := by
    rw [ChordAlgebra.closure_of_eq_ofWords ℂ ho0 D]
    exact (ofChordSpace_ofWords_lineWord ℂ (isChordSet_image_walkKey ho0 D.isValid_chords)).trans
      (of_chordTangle_lineWord_image ℂ D.isChordSet_chords hinj0.injOn (linePoints D)
        (nodup_linePoints D) (mem_linePoints D) hsort _)
  rw [openLine, LinearMap.comp_apply, LinearMap.flip_apply, h1, TangleSpace.connSum_of_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := lineDiagram D)
    (E := TangleDiagram.unionAt () (lineDiagram D) (TangleDiagram.empty Unit))
    (Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Empty))
    (Equiv.sumEmpty (lineDiagram D).L Empty).symm ?_ ?_)
  · rintro (⟨v, -⟩ | i)
    · exact v.elim0
    · rfl
  · intro s
    cases s
    refine SiteKind.SameLegs.of_eq _ ?_
    exact List.append_nil _

/-- A lift of the diagram on an interval reads the lifting of the chord diagram. -/
theorem reads_liftLegs [NeZero m] (D : StrandChord.Diagram (Fin 1))
    (g : {x // x ∈ Raw.points D.chords} → Fin m) :
    Reads (StrandChord.Diagram.ofRaw
      (D.chords.image (Sym2.map (StrandChord.Diagram.cablePoint D.chords g))))
      ((lineDiagram D).liftLegs g) := by
  set φ := StrandChord.Diagram.cablePoint D.chords g with hφ
  set T := D.chords.image (Sym2.map φ) with hT
  have hφi : Function.Injective φ := StrandChord.Diagram.cablePoint_injective D.chords g
  have hTv : Raw.IsValid T := StrandChord.Diagram.isValid_of_mem_rawLifts _ D.isValid_chords
    (StrandChord.Diagram.image_cablePoint_mem_rawLifts (κ := Fin m) (0 : Fin 1) D.chords g)
  set ρ := Raw.rank (Raw.points T) with hρ
  have hψ : Set.InjOn (ρ ∘ φ) (Raw.points D.chords : Set (Fin 1 × ℕ)) :=
    (Raw.rank_injOn _).comp hφi.injOn fun a ha => by
      rw [Finset.mem_coe, hT, Raw.points_image]
      exact Finset.mem_image_of_mem _ (Finset.mem_coe.1 ha)
  refine ⟨inferInstanceAs (IsEmpty (Fin 0)),
    fun l => (chordsAt D.chords l.1).image (Sym2.map (ρ ∘ φ)), ?_, ?_⟩
  · intro (l : {x // x ∈ chordPoints D.chords}) (l' : {x // x ∈ chordPoints D.chords})
      (hne : l ≠ l')
    change _ ↔ (Sum.inr (partner D.chords l) :
      HalfEdge (Fin 0) {x // x ∈ chordPoints D.chords}) = Sum.inr l'
    refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
    dsimp only
    have hU := D.isChordSet_chords
    constructor
    · intro h
      obtain ⟨c, hc, hlc, e⟩ :=
        StrandChord.Diagram.exists_chordsAt_eq_of_isValid D.isValid_chords l.2
      obtain ⟨c', hc', hlc', e'⟩ :=
        StrandChord.Diagram.exists_chordsAt_eq_of_isValid D.isValid_chords l'.2
      simp only [e, e', Finset.image_singleton, Finset.singleton_inj] at h
      obtain rfl := Raw.map_injOn hψ hc hc' h
      have hp := mk_partner_mem D.chords l
      have := D.isValid_chords.eq_of_mem hp hc (Sym2.mem_mk_left _ _) hlc
      rw [← this, Sym2.mem_iff] at hlc'
      exact (hlc'.resolve_left fun e => hne (Subtype.ext e.symm)).symm |> Subtype.ext
    · rintro rfl
      simp only [hU.chordsAt_partner]
  · intro i
    set l := ((linePoints D).filter fun x => g x = i).map fun x => φ x.1 with hl
    have hmem : ∀ z, z ∈ l ↔ z ∈ Raw.points T ∧ z.1 = i := by
      intro z
      rw [hl, List.mem_map, hT, Raw.points_image, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x.1, x.2, rfl⟩, ?_⟩
        rw [hφ, StrandChord.Diagram.cablePoint_fst D.chords g x.2]
        simpa using (List.mem_filter.1 hx).2
      · rintro ⟨⟨y, hy, rfl⟩, hi⟩
        rw [hφ, StrandChord.Diagram.cablePoint_fst D.chords g hy] at hi
        exact ⟨⟨y, hy⟩, List.mem_filter.2 ⟨mem_linePoints D _, by simpa using hi⟩, rfl⟩
    have hord : l.Pairwise fun z w => w.2 < z.2 := by
      rw [hl, List.pairwise_map]
      exact (pairwise_linePoints D).filter _ |>.imp fun h => h
    refine Eq.trans ?_ (StrandChord.Diagram.strandLetters_ofRaw hTv i l hmem hord).symm
    rw [hl, List.map_map]
    change ((linePoints D).filter fun x => g x = i).map
      (fun x => (chordsAt D.chords x.1).image (Sym2.map (ρ ∘ φ))) = _
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    rw [hT, chordsAt_image hφi.injOn x.2, Finset.image_image, ← Sym2.map_comp]

/-- **Parallels and cables form pairs.** -/
theorem parallel_mem_strandPairs [NeZero m] (x : ChordAlgebra ℂ (Fin 1)) :
    (parallelStrands ℂ m (openLine (ChordAlgebra.closure ℂ [0] x)),
      ChordAlgebra.pull ℂ (fun _ : Fin m => some (0 : Fin 1)) x) ∈ strandPairs m := by
  have hx : x ∈ Submodule.span ℂ (Set.range (ChordAlgebra.of ℂ (Fin 1))) := by
    rw [ChordAlgebra.span_range_of]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl⟩ := hy
    rw [openLine_closure_of, ChordAlgebra.pull_of,
      StrandChord.Diagram.sum_map_lifts (fun _ : Fin m => some (0 : Fin 1)) D,
      StrandChord.Diagram.sum_rawLifts_const (0 : Fin 1) D.isValid_chords]
    rw [show parallelStrands ℂ m (TangleSpace.of ℂ _ (lineDiagram D)) =
      ∑ f : (lineDiagram D).L → Fin m,
        TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) ((lineDiagram D).liftLegs f) from
      TangleSpace.lift_of _ _ _ _ _ _ (lineDiagram D)]
    change ((∑ g : {x // x ∈ Raw.points D.chords} → Fin m,
      TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) ((lineDiagram D).liftLegs g)), _) ∈ _
    have h := Submodule.sum_mem (strandPairs m) (t := (Finset.univ :
      Finset ({x // x ∈ Raw.points D.chords} → Fin m))) fun g _ =>
        (reads_liftLegs D g).mem_strandPairs
    rw [← prod_mk_sum] at h
    exact h
  | zero => simp only [map_zero]; exact (strandPairs m).zero_mem
  | add a b _ _ ha hb => simp only [map_add, ← Prod.mk_add_mk]; exact add_mem ha hb
  | smul r a _ ha => simp only [map_smul, ← Prod.smul_mk]; exact Submodule.smul_mem _ r ha

end Aarhus

end
