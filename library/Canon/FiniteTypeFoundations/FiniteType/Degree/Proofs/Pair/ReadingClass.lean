/-
A reading with names for the arcs presents a class.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordClass
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass

/-!
# Readings present classes

In a reading from the pairs of the bottom arcs to those of the top arcs with different names for
the arcs, the labels are constant on components, so every open component joins the two ends of one
arc.  So the word is that of a diagram of a tangle with standard ends, which presents a class.
Nothing is asked of the labels of the cups.

## Main results

* `FiniteTypeFoundations.exists_presentsWord_of_reading`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- **A reading with names for the arcs presents a class.** -/
theorem exists_presentsWord_of_reading {κ : Type*} [DecidableEq κ] (ν : ArcIndex g f → κ)
    (hν : Function.Injective ν) {W : List (Slab RibbonCat.sig)}
    (h : IsPath (pairSigns f) W (pairSigns g)) {new : List κ} {acc : List (ℤ × κ × κ)}
    (hread : readWord W (((List.finRange f).flatMap fun i => [Sum.inr i, Sum.inr i]).map ν) new =
      some (((List.finRange g).flatMap fun i => [Sum.inl i, Sum.inl i]).map ν, [], acc)) :
    ∃ x : CobordismClass g f, PresentsWord (pairSigns f) (pairSigns g) W x := by
  classical
  obtain ⟨t, ht⟩ := exists_boundarySigns_eq (pairSigns g)
  obtain ⟨b, hb⟩ := exists_boundarySigns_eq (pairSigns f)
  obtain ⟨n, D, hDW, hDt, hDb⟩ := exists_slabWord_eq (t := t) (b := b) (by rwa [ht, hb])
  set bot := ((List.finRange f).flatMap fun i => [Sum.inr i, Sum.inr i]).map ν with hbot
  rw [← hDW] at hread
  have hline : ∀ top, (pairEnds (lineNames ν top)).map Prod.fst =
      (if top then ((List.finRange g).flatMap fun i => [Sum.inl i, Sum.inl i])
        else ((List.finRange f).flatMap fun i => [Sum.inr i, Sum.inr i])).map ν := fun top => by
    cases top <;>
      simp [lineNames, pairEnds, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
  have hsigns : ∀ top, (pairEnds (lineNames ν top)).map Prod.snd =
      pairSigns (if top then g else f) := fun top => by
    rw [map_snd_pairEnds]
    cases top <;> simp [lineNames]
  have hcut : ∀ top, D.cutSigns (D.lineCut top) = (pairEnds (lineNames ν top)).map Prod.snd ∧
      ∀ p, D.labelAt bot new (D.lineCut top, p) =
        ((pairEnds (lineNames ν top)).map Prod.fst)[p]? := by
    intro top
    rw [hsigns, hline]
    cases top
    · refine ⟨by rw [QTangleDecomposition.lineCut, if_neg (by simp), D.cutSigns_length, hDb, hb]; rfl,
        fun p => ?_⟩
      simp [QTangleDecomposition.lineCut, QTangleDecomposition.labelAt, QTangleDecomposition.readBelow,
        QTangleDecomposition.slabsBelow_length, readWord, hbot]
    · refine ⟨by rw [QTangleDecomposition.lineCut, if_pos rfl, D.cutSigns_zero, hDt, ht]; rfl,
        fun p => ?_⟩
      simp [QTangleDecomposition.lineCut, QTangleDecomposition.labelAt, QTangleDecomposition.readBelow,
        QTangleDecomposition.slabsBelow_zero, hread]
  obtain ⟨hplace, -⟩ := D.places_of_pairs hcut
  -- every open component is one arc
  have hends : ∀ x : {x : Fin n // D.closed x = false}, ∃ i, D.entryPlace x = endPlace i false ∧
      D.exitPlace x = endPlace i true ∧
        ∀ s ∈ D.walk x, D.labelAt bot new s = some (ν i) := fun x => by
    obtain ⟨i, i', hii, hp, hp', hl⟩ := D.exists_ends_of_pairs hread hcut x.2
    obtain rfl := hν hii
    exact ⟨i, hp, hp', hl⟩
  choose a hen hex hlab using hends
  have ha : Function.Bijective a := by
    refine ⟨fun x y e => Subtype.ext ?_, fun i => ?_⟩
    · have h : (D.walk x).headD (0, 0) = (D.walk y).headD (0, 0) := by
        rw [D.head_eq_of_entryPlace x.2, D.head_eq_of_entryPlace y.2, hen, hen, e]
      exact (D.covers _ ((D.walk_nodup x.1).2 _ (D.walk_head_mem x.1))).unique
        (D.walk_head_mem x.1) (h ▸ D.walk_head_mem y.1)
    · obtain ⟨hm, hl, -⟩ := hplace i false
      obtain ⟨x, -, hx⟩ := D.exists_compAt hm
      have hcl : D.closed x = false := by
        by_contra hc
        have hb' := D.not_boundary_of_closed (by simpa using hc) hx
        revert hb'
        cases i.isTop <;> simp [QTangleDecomposition.lineCut]
      exact ⟨⟨x, hcl⟩, hν (Option.some.inj ((hlab ⟨x, hcl⟩ _ hx).symm.trans hl))⟩
  -- number the components
  let k := Fintype.card {x : Fin n // ¬D.closed x = false}
  let e : Fin n ≃ ArcIndex g f ⊕ Fin k := (Equiv.sumCompl fun x => D.closed x = false).symm.trans
    (Equiv.sumCongr (Equiv.ofBijective a ha) (Fintype.equivFin _))
  have hinl : ∀ i, ∃ x : {x : Fin n // D.closed x = false}, e.symm (.inl i) = x ∧ a x = i :=
    fun i => ⟨(Equiv.ofBijective a ha).symm i, rfl, Equiv.ofBijective_apply_symm_apply a ha i⟩
  obtain ⟨S, hS, hP⟩ := QTangleDecomposition.exists_presents_standard (D := D.renamed e)
    (fun u => show D.closed (e.symm u) = u.isRight by
      rcases u with i | c
      · obtain ⟨x, hx, -⟩ := hinl i
        rw [hx]
        exact x.2
      · exact Bool.not_eq_false _ |>.mp ((Fintype.equivFin _).symm c).2)
    (fun i => by
      obtain ⟨x, hx, rfl⟩ := hinl i
      exact (congrArg D.entryPlace hx).trans (hen x))
    (fun i => by
      obtain ⟨x, hx, rfl⟩ := hinl i
      exact (congrArg D.exitPlace hx).trans (hex x))
  obtain ⟨S', x, hS', hD', hx, -⟩ := hS.exists_presents_isPresentedClass hP
  refine ⟨x, ?_⟩
  have hw := PresentsWord.of_diagram hS' hD' hx
  have eb : boundarySigns (D.renamed e).bottom = pairSigns f := by
    show boundarySigns D.bottom = _
    rw [hDb, hb]
  have et : boundarySigns (D.renamed e).top = pairSigns g := by
    show boundarySigns D.top = _
    rw [hDt, ht]
  rw [eb, et] at hw
  exact (show (D.renamed e).slabWord = W from hDW) ▸ hw

end FiniteTypeFoundations

end
