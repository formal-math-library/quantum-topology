import Canon.Knot.MeridianComponent
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.ThreadedMeridian

/-!
# Tests of meridian components

Each circle of the Hopf link is a meridian of the other; a meridian links its component once up
to sign, so a component that does not link is none; the notion is one of isotopy classes.
-/

noncomputable section

open scoped Manifold
open Metric (sphere)

namespace Knot.MeridianComponentSanity

variable {n : ℕ}

/-- A component and the meridian of a tube around it. -/
theorem isMeridianComponent_meridianPair {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n) :
    (T.meridianPair i).IsMeridianComponent 1 0 := by
  let T' : Tube ((T.meridianPair i).component 0) :=
    { toFun := fun _ => T i
      contMDiff' := fun _ => T.contMDiff i
      periodic' := fun _ => T.periodic i
      mfderiv_injective' := fun _ => T.mfderiv_injective i
      injective' := fun a b _ _ _ _ h => ⟨Subsingleton.elim a b, (T.injective h).2⟩
      core' := fun _ => T.core i }
  refine ⟨one_ne_zero, T.meridianPair i, T', Link.IsotopicB.refl _, fun _ => rfl, fun k hk hk' => ?_⟩
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl
  exacts [absurd rfl hk', absurd rfl hk]

/-- Being a meridian depends on the isotopy class of the link alone. -/
theorem isMeridianComponent_of_isotopic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L L' : Link (𝓡 3) M n} {i j : Fin n}
    (h : L.IsotopicB L') (h' : L'.IsMeridianComponent i j) : L.IsMeridianComponent i j := by
  obtain ⟨hij, L₀, T, hiso, hc, hd⟩ := h'
  exact ⟨hij, L₀, T, h.trans hiso, hc, hd⟩

/-- A circle of the Hopf link is a meridian of the other. -/
theorem isMeridianComponent_complexHopf : Kirby.complexHopf.IsMeridianComponent 1 0 :=
  isMeridianComponent_of_isotopic (SphereTube.isotopic_meridianPair_complexHopf 0).symm
    (isMeridianComponent_meridianPair _ _)

/-- A meridian has linking number `1` or `-1` with its component. -/
theorem sphereLinkingNumber_eq_one_or_neg_one
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i j : Fin n}
    (h : L.IsMeridianComponent i j) :
    L.sphereLinkingNumber j i = 1 ∨ L.sphereLinkingNumber j i = -1 := by
  obtain ⟨hij, L₀, T, hiso, hc, -⟩ := h
  let f : Fin 2 ↪ Fin n :=
    ⟨![j, i], fun a b => by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
        rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
          simp [hij, Ne.symm hij]⟩
  have hP : L₀.sublink f = T.meridianPair 0 := Link.ext fun a t => by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl
    · exact (T.meridianPair_zero 0 t).symm
    · exact (hc t).trans rfl
  obtain ⟨ε, hε, -, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber 0
  have hlk : L.sphereLinkingNumber j i = ε := by
    rw [hiso.sphereLinkingNumber_eq, ← hm, ← hP, Link.sphereLinkingNumber_sublink]
    rfl
  rwa [hlk]

/-- A component with linking number zero is no meridian. -/
theorem not_isMeridianComponent_of_eq_zero
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i j : Fin n}
    (h : L.sphereLinkingNumber j i = 0) : ¬ L.IsMeridianComponent i j := fun hm => by
  have := sphereLinkingNumber_eq_one_or_neg_one hm
  omega

/-- No component is a meridian of itself. -/
theorem not_isMeridianComponent_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (L : Link (𝓡 3) M n) (i : Fin n) :
    ¬ L.IsMeridianComponent i i := fun h => h.1 rfl

/-- A meridian does not link a third component, which misses the disc that it bounds. -/
theorem sphereLinkingNumber_eq_zero
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i j k : Fin n}
    (h : L.IsMeridianComponent i j) (hki : k ≠ i) (hkj : k ≠ j) :
    L.sphereLinkingNumber k i = 0 := by
  obtain ⟨-, L₀, T, hiso, hc, hd⟩ := h
  rw [hiso.sphereLinkingNumber_eq]
  refine Link.sphereLinkingNumber_eq_zero_of_disc L₀ k i (d := fun w => T 0 (0, w))
    ((T.contMDiff 0).comp (contMDiff_const.prodMk contMDiff_id)) (fun t => (hc t).symm)
    fun w hw hr => ?_
  exact Set.disjoint_left.1 (hd k hki hkj)
    (Set.mem_iUnion.2 ⟨0, (0, w), ⟨Set.mem_univ _, hw⟩, rfl⟩) hr

/-- A meridian circle threaded by a push-off of its knot is no meridian component. -/
theorem not_isMeridianComponent_threaded : ¬ Threaded.link.IsMeridianComponent 1 0 := fun h => by
  have h2 := sphereLinkingNumber_eq_zero h (k := 2) (by decide) (by decide)
  rw [Threaded.sphereLinkingNumber_link] at h2
  exact one_ne_zero h2

end Knot.MeridianComponentSanity

end
