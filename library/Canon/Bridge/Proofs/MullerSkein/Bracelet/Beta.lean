/-
Every class of a bracelet is the quantum bracelet of a smooth lamination.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Class
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Main

/-!
# Bracelet classes come from laminations

The curves of an integer lamination of a topological marked surface with a product of bracelet
factors are carried by an isotopy of the surface to the curves of a smooth lamination.  The bands
keep their classes and their exponents, so the class of the bracelet is the image of the quantum
bracelet of the smooth lamination.

## Main results

* `Canon.MarkedSurface.exists_lamination_of_isBraceletClass`.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein.MullerSkein.IsQuantumBracelet
open _root_.Skein

variable {S : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ}

/-- **Every class of a bracelet is the quantum bracelet of a smooth lamination**, read through a
homomorphism which sends a link to the class of its lifts.  The curves of this lamination are
pairwise not ambient isotopic relative to the marked points. -/
theorem exists_lamination_of_isBraceletClass (hS : S.BoundaryMarked)
    (hex : HasLiftExchange hS (Manifold.Orientation.ofOther S.orientation) v)
    (ψ : MullerAlgebra S R v →ₐ[R] MullerSkein
      (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hS (Manifold.Orientation.ofOther S.orientation) v L)
    {μ : Set S.carrier →₀ ℕ}
    {x : MullerSkein (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R (v ^ 2)}
    (hx : MullerSkein.IsBraceletClass (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R v μ x) :
    ∃ X : IntegerLamination S,
      (∀ i j, i ≠ j → ¬ _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier)
        (X.component i) (X.component j)) ∧
      x = ψ (X.quantumBracelet R v) := by
  classical
  obtain ⟨-, hμ, ⟨n, y, k, C, γ, η, r, T, hperm, hband, rfl, rfl⟩, huniq⟩ := hx
  obtain ⟨X, e, T', H, hH, hH0, hHM, hC, hcross⟩ :=
    exists_regular hS (Manifold.Orientation.ofOther S.orientation) hμ hperm hband
  have hmem : ∀ i, C i ∈ μ.support := fun i =>
    Finset.mem_toList.1 (hperm.subset (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hCinj : Function.Injective C :=
    List.nodup_ofFn.1 (hperm.nodup_iff.2 (Finset.nodup_toList _))
  have hAI : ∀ i, _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier) (C i)
      (X.component (e i)) := fun i => ⟨H, hH, hH0, hHM, (hC i).1⟩
  have hne : ∀ i j, i ≠ j → ¬ _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier)
      (X.component i) (X.component j) := by
    intro i j hij h
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    exact (hμ.2 _ (hmem a) _ (hmem b) (hCinj.ne fun hab => hij (congrArg e hab))).2
      (_root_.MarkedSurface.exists_isotopy_trans
        (_root_.MarkedSurface.exists_isotopy_trans (hAI a) h)
        (_root_.MarkedSurface.exists_isotopy_symm (hAI b)))
  refine ⟨X, hne, ?_⟩
  have hdisj : ∀ i, C i ∩ (S.marked : Set S.carrier) = ∅ ↔
      X.component (e i) ∩ (S.marked : Set S.carrier) = ∅ := fun i => by
    have hM : H 1 '' (S.marked : Set S.carrier) = (S.marked : Set S.carrier) :=
      (image_congr fun x hx => hHM 1 x hx).trans (image_id _)
    conv_rhs => rw [← (hC i).1, ← hM, ← image_inter (H 1).injective, image_eq_empty]
  have hprod : MullerSkein.IsQuantumBracelet.IsProduct (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R (v ^ 2) X.weightedImage
      (exponent (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier)
        (fun i => (μ (C i) : ℤ)) γ η)
      (List.ofFn fun i => if C i ∩ (S.marked : Set S.carrier) = ∅ then
        aeval (MullerSkein.mk (Manifold.Orientation.ofOther S.orientation) _ R (v ^ 2) (T i))
          (Chebyshev.C R (μ (C i) : ℕ))
        else MullerSkein.mk (Manifold.Orientation.ofOther S.orientation) _ R (v ^ 2) (T i) ^
          μ (C i)).prod := by
    refine ⟨k, fun i => X.component (e i), fun i => X.curve (e i), η, r, T', ?_, fun i =>
      ⟨(hC i).2.1, (hC i).2.2.2.1⟩, ?_, ?_⟩
    · refine (List.perm_ext_iff_of_nodup
        (List.nodup_ofFn.2 (X.component_injective.comp e.injective))
        (Finset.nodup_toList _)).2 fun D => ?_
      simp only [List.mem_ofFn, Finset.mem_toList, IntegerLamination.support_weightedImage,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [IntegerLamination.weightedImage_component, (hC i).2.2.1, (hC i).2.2.2.2.2,
        fun j => (hC j).2.2.1, hcross]
    · refine congrArg List.prod (List.ofFn_inj.2 (funext fun i => ?_))
      have hmk : MullerSkein.mk (Manifold.Orientation.ofOther S.orientation) _ R (v ^ 2) (T i) =
          MullerSkein.mk (Manifold.Orientation.ofOther S.orientation) _ R (v ^ 2) (T' i) :=
        congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) (hC i).2.2.2.2.1
      simp only [IntegerLamination.weightedImage_component, (hC i).2.2.1, hmk, hdisj i]
  have hcl := X.isBraceletClass_weightedImage hS hex ψ hψ hne
  rw [huniq _ _ ⟨k, C, γ, η, r, T, hperm, hband, rfl, rfl⟩, hcl.2.2.2 _ _ hprod]

end Canon.MarkedSurface

end
