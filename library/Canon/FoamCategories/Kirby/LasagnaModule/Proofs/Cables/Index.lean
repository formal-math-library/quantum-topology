/-
The summands of cabled homology as values of a cabling functor at cables.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Levels
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Exchange
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionDegree
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.CabledBridge

/-!
# The cables of a class with entries `0` and `1`

At such a class the cable with `r` further pairs has half as many strands of each direction as the
alternating cable with `2 r` parallels more than the class.  The isomorphisms of the targets,
bidegree by bidegree, identify the values of a cabling functor there with the summands of cabled
homology.

## Main definitions and results

* `FoamCat.KirbyColour.levelTarget`: the target in the cable of an index.
* `FoamCat.KirbyColour.exists_indexIso`: the isomorphisms of the summands.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {c : (Fin n → ℕ) × (Fin n → ℕ)}

/-- The numbers of copies at an index are the halves of those of the parallels. -/
theorem halves_cableIndex {α : Fin n → ℤ} (hα : ∀ l, α l = 0 ∨ α l = 1) (q : ℤ × ℤ)
    (r : Fin n → ℕ) :
    (cableIndex α q r).1.1 = halves fun l => classWindings α l + 2 * r l := by
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
    rcases hα l with h | h <;> simp [cableIndex, halves, classWindings, h] <;> omega

/-- The target in a cable with the numbers of the halves. -/
def levelTarget (hc : c = halves m) : Parallel m ≃ Strand c :=
  (sortTarget m).trans (Equiv.cast (congrArg Strand hc.symm))

/-- It is a target. -/
theorem isTarget_levelTarget (hc : c = halves m) : IsTarget (levelTarget hc) := by
  subst hc
  exact fun a => isTarget_sortTarget m a

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {k : Type} [Field k] {A : Theory.{0} k 2}
  (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

include hfac in
/-- **The isomorphism of a target keeps the bidegree.** -/
theorem exists_targetPiece {f : Parallel m ≃ Strand c} (hf : IsTarget f) :
    ∃ e : ∀ d, A.space (framedCable T m) d ≃ₗ[k] A.space (cable T.toSphere c) d, ∀ d v,
      targetMap T hfac hf (DirectSum.of (fun d => A.space (framedCable T m) d) d v) =
        DirectSum.of (fun d => A.space (cable T.toSphere c) d) d (e d v) := by
  obtain ⟨P, hP⟩ := exists_isTargetMotion hf
  obtain ⟨e, e', he', he⟩ :=
    A.exists_motionEquiv_degree hP.motion (hP.isPlaced_start T) (hP.isPlaced_end T hf)
  exact ⟨e, fun d v => (LinearMap.congr_fun (targetMap_eq hfac hf hP he') _).trans (he d v)⟩

variable {Φ : MultilinearFunctor k n} {p : ℤ × ℤ}
  {d : (Fin n → ZMod 2) → ℤ × ℤ}

include hfac in
/-- **The values at the cables are the summands of cabled homology**, by the isomorphisms of the
targets. -/
theorem exists_indexIso {α : Fin n → ℤ} (hα : ∀ l, α l = 0 ∨ α l = 1) {q : ℤ × ℤ}
    (hq : q = p - d fun l => (classWindings α l : ZMod 2))
    (η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
      A.space (framedCable T m) (KirbyColour.cableDegree t m p d)) :
    ∃ e : ∀ r, ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k] cableSummand A T.toSphere α q r,
      ∀ r (t : Fin n → ℤ) (M : Fin n → ℕ)
        (ht : t = fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ))
        (hM : M = fun l => classWindings α l + 2 * r l)
        (hc : (cableIndex α q r).1.1 = halves M) y,
        lev (cableIndex α q r).1 (targetMap T hfac (isTarget_levelTarget hc)
            (DirectSum.of (fun s => A.space (framedCable T M) s)
              (KirbyColour.cableDegree t M p d) (η t M p y))) =
          DirectSum.lof k _ (cableSpace A T.toSphere α) (cableIndex α q r)
            (e r ((Φ.toFunctor.map (eqToHom (show powers k t M =
              cablePowers k (classWindings α) r by rw [ht, hM])) p).hom y)) := by
  have move : ∀ (r : Fin n → ℕ) (D : ℤ × ℤ), D = (cableIndex α q r).2 →
      ∀ (e₀ : ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k]
        A.space (cable T.toSphere (cableIndex α q r).1.1) D),
      ∃ e : ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k] cableSummand A T.toSphere α q r,
        ∀ y, lev (cableIndex α q r).1
            (DirectSum.of (fun s => A.space (cable T.toSphere (cableIndex α q r).1.1) s) D (e₀ y)) =
          DirectSum.lof k _ (cableSpace A T.toSphere α) (cableIndex α q r) (e y) := by
    rintro r D rfl e₀
    exact ⟨e₀, fun y => by
      rw [lev_of, DirectSum.lof_eq_of]⟩
  have hdeg : ∀ r : Fin n → ℕ,
      KirbyColour.cableDegree (fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ))
        (fun l => classWindings α l + 2 * r l) p d = (cableIndex α q r).2 := fun r => by
    have hpar : (fun l => ((classWindings α l + 2 * r l : ℕ) : ZMod 2)) =
        fun l => (classWindings α l : ZMod 2) := funext fun l => by
      simp [show (2 : ZMod 2) = 0 from rfl]
    rw [hq]
    simp only [KirbyColour.cableDegree, cableIndex, hpar]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Finset.sum_neg_distrib]
    ring
  choose e₀ he₀ using fun r => exists_targetPiece (A := A) hfac
    (isTarget_levelTarget (halves_cableIndex hα q r))
  choose e he using fun r => move r _ (hdeg r) ((η _ _ p).trans (e₀ r _))
  refine ⟨e, fun r t M ht hM hc y => ?_⟩
  subst ht hM
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, ← he, he₀]
  rfl

end FoamCat.KirbyColour

end
