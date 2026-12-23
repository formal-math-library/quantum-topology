/-
The Weyl groups at the punctures of an admissible surface act by runs.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.PunctureReflectionRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.TriangulationRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.WeylRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.TwoFaces
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Thrice.Monomial

/-!
# The Weyl groups of an admissible surface by runs

At a puncture a simple transposition is the run along a level cycle in a triangulation without
loops there, so it is a run in every triangulation without self-folded faces, and with it every
element of the product of the Weyl groups.  On the sphere with three punctures and `m = 2` only the
two constant elements are taken.

* `GarsideBaxter.DonaldsonThomas.isTrackedRun_weylImage`: the elements that are runs.
-/

open Cluster Filter FockGoncharov Surface Topology

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {F E : Type*} [Fintype F] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- At a special point every element acts trivially. -/
theorem isTrackedRun_weyl_of_mem_boundary [DecidableEq P] (hm : 0 < m) {p : P}
    (hp : (p : M) ∈ TopManifold.boundary 2 M) (u : Equiv.Perm (Fin m)) :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) =>
      IsWeylImage (Pi.mulSingle p u) L L' := by
  refine (isTrackedRun_weyl_one hm).congr fun K _ _ _ L _ L' => ?_
  refine and_congr_right fun _ => forall_congr' fun q => eventually_congr <|
    Eventually.of_forall fun z => and_congr_right fun _ => ?_
  by_cases hq : q = p
  · subst hq
    simp [hp]
  · simp [hq]

/-- **Every Weyl element is a run**; on the sphere with three punctures and
`m = 2`, the two constant ones. -/
theorem isTrackedRun_weylImage [ChartedSpace (EuclideanHalfSpace 2) M] {g b : ℕ}
    (hM : Surface.IsOfType M g b 0)
    (hboundary : ∀ x ∈ TopManifold.boundary 2 M,
      ∃ p ∈ P, p ∈ connectedComponentIn (TopManifold.boundary 2 M) x)
    (hpunctures : b = 0 → 2 ≤ P.card) (hm : 2 ≤ m)
    (hT : ∀ f, Function.Injective (T.side f))
    (w : P → Equiv.Perm (Fin m))
    (hw : g = 0 ∧ b = 0 ∧ P.card = 3 ∧ m = 2 → (∀ p, w p = 1) ∨ ∀ p, w p = Fin.revPerm) :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage w L L' := by
  classical
  by_cases hexc : g = 0 ∧ b = 0 ∧ P.card = 3 ∧ m = 2
  · rcases hw hexc with h | h
    · obtain rfl : w = 1 := funext h
      exact isTrackedRun_weyl_one (by omega)
    · obtain rfl : w = fun _ => Fin.revPerm := funext h
      obtain ⟨rfl, rfl, hP, rfl⟩ := hexc
      exact Thrice.isTrackedRun_weyl_revPerm hM hP hT
  refine isTrackedRun_weyl (by omega) (hasRegularMonodromies (by omega)) (fun p i j hij => ?_) w
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain rfl : i + 1 = j := hij
  by_cases hp : (p : M) ∈ TopManifold.boundary 2 M
  · exact isTrackedRun_weyl_of_mem_boundary (by omega) hp _
  · have hP : 2 ≤ P.card := by
      by_cases hb : b = 0
      · exact hpunctures hb
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2
          (mt hM.topManifold_boundary_eq_empty_iff.1 hb)
        obtain ⟨q, hq, hqx⟩ := hboundary x hx
        exact Finset.one_lt_card.2 ⟨p, p.2, q, hq,
          fun e => hp (e ▸ connectedComponentIn_subset _ _ hqx)⟩
    obtain ⟨T', hT', hloop, hrun⟩ := exists_loopFree_isTrackedRun hM hm hp hP T hT
    refine hrun.conj_id (by omega) (isTrackedRun_weylImage_swap hT' hp
      (fun f k l hk hl => hloop f k l (congrArg Subtype.val hk) (congrArg Subtype.val hl))
      (fun h2 f f' hne hall => hexc ?_) hj)
    obtain ⟨hg, hb, hc⟩ := eq_sphere_of_glued_pair hM hboundary hpunctures hne hall
    exact ⟨hg, hb, hc, h2⟩

end GarsideBaxter.DonaldsonThomas
