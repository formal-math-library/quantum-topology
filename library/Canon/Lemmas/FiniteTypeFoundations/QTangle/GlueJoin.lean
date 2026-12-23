import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.Join.JoinSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Gluing strands of chord diagrams is joining intervals

A chord diagram on short strands that are glued end to end, none of them turned over, has as
Jacobi diagram the Jacobi diagram on the short strands with the pieces joined. On a component
that is a circle the pieces may be listed from any of them.

## Main results

* `FiniteTypeFoundations.chordsToJacobi_glue`: for chord diagrams.
* `FiniteTypeFoundations.completedChordsToJacobi_glue`: for formal series.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord StrandChord.Diagram Jacobi

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {p : ι → κ × ℕ} {closed : κ → Bool}
  {c : κ → List ι} (hp : Function.Injective p)
  (hc : IsJoining (skeletonKinds fun _ : ι => false) (skeletonKinds closed) c)
  (hsite : ∀ x, ∀ y ∈ c x, (p y).1 = x)
  (hord : ∀ x, ∃ l : List ι, (skeletonKinds closed x).SameLegs (c x) l ∧
    l.Pairwise fun a b => (p a).2 < (p b).2)
include hp hsite hord

/-- The Jacobi diagram of a glued diagram is the joined Jacobi diagram. -/
theorem chordTangle_glue_iso (D : StrandChord.Diagram ι) :
    TangleDiagram.Iso (skeletonKinds closed) ((chordTangle D).join c hc.toIsCutting)
      (chordTangle (D.glue p fun _ => false)) := by
  set M := 2 * D.degree with hM
  set φ := gluePt p (fun _ => false) M with hφ
  have hlt : ∀ z : {z // z ∈ Raw.points D.chords}, z.1.2 < M := fun z =>
    D.snd_lt_two_mul_degree z.2
  have hinj : Function.Injective fun z : {z // z ∈ Raw.points D.chords} => φ z.1 := fun a b h =>
    Subtype.ext (gluePt_injOn hp _ (hlt a) (hlt b) h)
  have hT : Raw.IsValid (D.chords.image (Sym2.map φ)) :=
    D.isValid_chords.image fun x hx y hy h =>
      gluePt_injOn hp _ (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy) h
  have hglue : TangleDiagram.Iso (skeletonKinds closed)
      (placedTangle (fun z : {z // z ∈ Raw.points D.chords} => φ z.1) partner
        (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords))
      (chordTangle (D.glue p fun _ => false)) := by
    refine chordTangle_ofRaw_iso (partner_involutive D.isValid_chords)
      (partner_ne D.isValid_chords) hinj hT (fun a => ?_) (fun z hz => ?_) _
    · exact Finset.mem_image.mpr ⟨_, mk_partner_mem a, rfl⟩
    · rw [Raw.points_image] at hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨⟨y, hy⟩, rfl⟩
  refine TangleDiagram.Iso.trans ?_ hglue
  refine TangleDiagram.Iso.of_pair (D := (chordTangle D).join c hc.toIsCutting)
    (E := placedTangle (fun z : {z // z ∈ Raw.points D.chords} => φ z.1) partner
      (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords))
    (Equiv.refl (Fin 0)) (Equiv.refl _) ?_ fun x => ?_
  · rintro (⟨v, _⟩ | (a : {z // z ∈ Raw.points D.chords}))
    · exact v.elim0
    · rfl
  · obtain ⟨l, hl, hpw⟩ := hord x
    change SiteKind.SameLegs _
      (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => φ z.1) x)
      (((c x).flatMap fun y =>
        sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) y).map id)
    rw [List.map_id]
    have hmem : ∀ y ∈ l, (p y).1 = x := fun y hy => hsite x y (hl.perm.mem_iff.mpr hy)
    have hflat : sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => φ z.1) x =
        l.flatMap fun y => sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) y := by
      refine eq_of_increasing (key := fun z : {z // z ∈ Raw.points D.chords} => φ z.1)
        (pairwise_sortByHeight hinj x) ?_ fun z => ?_
      · refine List.pairwise_flatMap.mpr ⟨fun y hy => ?_, hpw.imp_of_mem fun {a b} ha hb h => ?_⟩
        · refine (pairwise_sortByHeight Subtype.val_injective y).imp_of_mem fun {u v} hu hv h => ?_
          rw [mem_sortByHeight] at hu hv
          exact (gluePt_lt_iff hp _ (hlt u) (hlt v) (by rw [hu, hv])).mpr
            (Or.inr ⟨hu.trans hv.symm, h⟩)
        · intro u hu v hv
          rw [mem_sortByHeight] at hu hv
          refine (gluePt_lt_iff hp _ (hlt u) (hlt v) ?_).mpr (Or.inl ?_)
          · rw [hu, hv, hmem a ha, hmem b hb]
          · rw [hu, hv]
            exact h
      · rw [mem_sortByHeight, List.mem_flatMap]
        constructor
        · intro hz
          obtain ⟨x', hx'⟩ := hc.toIsCutting.cover z.1.1
          have e : x' = x := (hsite x' _ hx').symm.trans hz
          exact ⟨z.1.1, hl.perm.mem_iff.mp (e ▸ hx'), (mem_sortByHeight _).mpr rfl⟩
        · rintro ⟨y, hy, hzy⟩
          rw [mem_sortByHeight] at hzy
          exact (congrArg (fun t => (p t).1) hzy).trans (hmem y hy)
    rw [hflat]
    rcases hx : closed x with _ | _ <;> simp only [skeletonKinds, hx] at hl ⊢
    · exact SiteKind.SameLegs.of_eq _ (by rw [show (c x) = l from hl])
    · exact List.IsRotated.symm (List.IsRotated.flatMap hl _)

/-- **Gluing strands that are not turned is joining the intervals.** -/
theorem chordsToJacobi_glue (R : Type*) [CommRing R] (a : ChordAlgebra R ι) :
    chordsToJacobi R closed (ChordAlgebra.glue R p (fun _ => false) a) =
      joinSpace R hc (chordsToJacobi R (fun _ => false) a) := by
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    rw [map_smul, map_smul, map_smul, map_smul, ChordAlgebra.glue_of R hp,
      Diagram.glueSign_eq_one fun _ _ => rfl, one_smul, chordsToJacobi_of, chordsToJacobi_of,
      joinSpace_of]
    exact congrArg (r • ·) (TangleSpace.of_iso (chordTangle_glue_iso hp hc hsite hord D))

/-- Gluing strands that are not turned is joining the intervals, in every degree of a series. -/
theorem completedChordsToJacobi_glue (R : Type*) [CommRing R] (a : CompletedChordAlgebra R ι)
    (d : ℕ) :
    (completedChordsToJacobi R closed (CompletedChordAlgebra.glue R p (fun _ => false) a)).1 d =
      joinSpace R hc ((completedChordsToJacobi R (fun _ => false) a).1 d) := by
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    CompletedChordAlgebra.component_glue]
  exact chordsToJacobi_glue hp hc hsite hord R _

end FiniteTypeFoundations

end
