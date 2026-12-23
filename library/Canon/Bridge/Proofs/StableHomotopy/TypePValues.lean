import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Canon.Lemmas.StableHomotopy.EquivariantHomotopy
import Canon.Lemmas.StableHomotopy.ExpTorsor
import Canon.Lemmas.StableHomotopy.FiberLift
import Canon.Lemmas.StableHomotopy.FiberZero

/-!
# Values of Type P

The facts about torsors with involution of Type P that the proof of Freed–Hopkins, Theorem 7.30
uses: such a torsor has a fixed point and is free, so that a map with a value of Type P has no
monodromy, and the zero map into a target with `π_{m+1} = ℤ(1)`, inverted by the involution, has a
value of Type P on every fixed class.

## Main results

* `Complex.IsTypePTorsor.exists_fixed_point`, `Complex.IsTypePTorsor.action_injective`.
* `GSpectrum.Hom.loopMap_eq_one_of_hasTypePAt`: no monodromy.
* `GSpectrum.Hom.zero_hasTypePAt_of_periods`: the value of the zero map.
-/

open CategoryTheory

namespace Complex.IsTypePTorsor

variable {K M : Type*} [Group K] [Group M] {d : K →* M} {θ : M → M} {L : Set M}

/-- The involution of a torsor of Type P fixes one of its elements. -/
theorem exists_fixed_point (h : Complex.IsTypePTorsor d θ L) : ∃ x, x ∈ L ∧ θ x = x := by
  obtain ⟨r, κ, e, hr, -, -, he, h⟩ := h
  exact (Complex.existsUnique_fixed_of_bijOn_exp_fiber hr he fun x hx => (h x hx).1).exists

/-- The group acts freely on a torsor of Type P. -/
theorem action_injective (h : Complex.IsTypePTorsor d θ L) : Function.Injective d := by
  obtain ⟨x, hx, -⟩ := h.exists_fixed_point
  obtain ⟨r, κ, e, -, hκ, -, -, h'⟩ := h
  exact Complex.injective_of_map_mul_eq_add hκ fun a => ((h' x hx).2 a).2

end Complex.IsTypePTorsor

namespace GSpectrum.Hom

variable {A Y : GSpectrum.{0} ℤˣ}

/-- A map with a value of Type P has no monodromy: it is trivial on the loops of its source. -/
theorem loopMap_eq_one_of_hasTypePAt {p : A ⟶ Y} {m : ℤ}
    {s : A.toSequentialSpectrum.homotopyGroup m} (h : p.HasTypePAt m s)
    (v : A.toSequentialSpectrum.loop.homotopyGroup m) :
    SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap p.hom) m v = 1 :=
  Complex.IsTypePTorsor.action_injective h
    ((SequentialSpectrum.homotopyGroupMap_loopMap_comp p.hom m v).trans (map_one _).symm)

/-- The zero map has a value of Type P on a class fixed by the involution when `π_{m+1}` of the
target is the group of periods of the exponential, inverted by the involution. -/
theorem zero_hasTypePAt_of_periods (m : ℤ) (s : A.toSequentialSpectrum.homotopyGroup m)
    (κ : Y.toSequentialSpectrum.homotopyGroup (m + 1) →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (hinv : ∀ z : Y.toSequentialSpectrum.homotopyGroup (m + 1),
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (m + 1) z = z⁻¹)
    (hs : SequentialSpectrum.Hom.homotopyGroupMap (A.actMap (-1)) m s = s) :
    (0 : A ⟶ Y).HasTypePAt m s := by
  let ε := Y.toSequentialSpectrum.loopHomotopyGroupEquiv m
  obtain ⟨e, he, h⟩ := Complex.exists_bijOn_exp_fiber_of_fixed
    (SequentialSpectrum.fiberBoundary (Hom.hom (0 : A ⟶ Y)) m)
    (SequentialSpectrum.Hom.homotopyGroupMap ((0 : A ⟶ Y).fiberAct (-1)) m)
    {x | SequentialSpectrum.Hom.homotopyGroupMap
      (SequentialSpectrum.fiberProj (Hom.hom (0 : A ⟶ Y))) m x = s}
    (SequentialSpectrum.fiberBoundary_zero_injective A.toSequentialSpectrum
      Y.toSequentialSpectrum m) κ hκ hκr
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberZeroSection
      A.toSequentialSpectrum Y.toSequentialSpectrum) m s)
    (fun x => ⟨fun hx => (SequentialSpectrum.existsUnique_fiberBoundary_mul_fiberZeroSection
      m s x hx).exists, fun ⟨a, ha⟩ => ha ▸
        (SequentialSpectrum.homotopyGroupMap_fiberProj_fiberBoundary_mul _ m a _).trans
          (SequentialSpectrum.homotopyGroupMap_fiberProj_fiberZeroSection _ m s)⟩)
    (fun a => (SequentialSpectrum.homotopyGroupMap_fiberMap_fiberBoundary_mul m _ _ _ a _).trans
      (congrArg₂ (fun u v => SequentialSpectrum.fiberBoundary _ m u * v) (hinv a)
        ((SequentialSpectrum.homotopyGroupMap_fiberMap_fiberZeroSection _ _ _ m s).trans
          (congrArg _ hs))))
    (r := 1) one_pos
  refine ⟨1, κ.comp ε.toMonoidHom, e, one_pos, hκ.comp ε.injective, ?_, he,
    fun x hx => ⟨(h x hx).1, fun a => ?_⟩⟩
  · rw [← hκr]
    exact ε.surjective.range_comp κ
  · simpa [SequentialSpectrum.fiberBoundary, ε] using (h x hx).2 (ε a)

end GSpectrum.Hom
