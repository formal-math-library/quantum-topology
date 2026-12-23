import Canon.Bridge.Proofs.Export.FiniteType.ClosureClassPresented
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Reviewed
import Canon.Bridge.Proofs.Manifold3.YFiltration.Classes
import Canon.Export.FiniteType.FramedBraidClosure

/-!
# Surgery on framed braid closures and the classes of the older proofs

Surgery on a closure of a framed braid gives exactly the manifolds that the older closure
presents, and its homology spheres are the classes of the older closure.

## Main results

* `Export.exists_isFramedBraidClosure_isSurgery_iff`: the manifolds.
* `Export.isClosureClass_otherEquiv_mk`, `Export.exists_of_isClosureClass`: the classes.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

variable {n : ℕ} {β : Braid.BraidGroup n} {φ : Fin n → ℤ}
  {X : BordismB.ClosedOrientedManifold 3}

/-- Surgery on a framed closure of `β` gives the manifolds that the older closure presents. -/
theorem exists_isFramedBraidClosure_isSurgery_iff :
    (∃ (m : ℕ) (g : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L X.carrier X.orientation) ↔
      X.toOther ∈ ClosureSurgery.presented (Bridge.Braid.groupEquiv n β) φ := by
  rw [← ClosureSurgery.exists_isSurgery_closedBraid_iff]
  have hcycle : ∀ {w : List (Fin (n - 1) × Bool)}, Braid.BraidGroup.mk n (FreeGroup.mk w) = β →
      ∀ a b, (Braid.strandPerm w).SameCycle a b ↔
        (Braid.BraidGroup.toPerm n β).SameCycle a b := fun hw a b => by
    rw [Braid.strandPerm_eq_toPerm_inv, hw, Equiv.Perm.sameCycle_inv]
  constructor
  · rintro ⟨m, g, L, ⟨⟨w, f, L₀, hw, hB, hiso, hg⟩, hφ⟩, hS⟩
    refine ⟨m, w, f, L₀, L, hw, hB, hiso, fun c p hc => ?_, hS⟩
    obtain ⟨c₀, -, hu⟩ := hB.1 p
    rw [show c = c₀ from hu c hc, ← show g p = c₀ from hu (g p) ((hcycle hw _ _).2 (hg p)), hφ]
  · rintro ⟨m, w, f, L₀, L, hw, hB, hiso, hφ, hS⟩
    choose g hg using fun p => (hB.1 p).exists
    exact ⟨m, g, L, ⟨⟨w, f, L₀, hw, hB, hiso, fun p => (hcycle hw _ _).1 (hg p)⟩,
      fun p => hφ _ _ (hg p)⟩, hS⟩

/-- A homology sphere obtained by surgery on a framed closure has, in the older part of the library, a class
of the closure. -/
theorem isClosureClass_otherEquiv_mk (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
    (h : ∃ (m : ℕ) (g : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L X.carrier X.orientation) :
    Canon.BraidGroup.IsClosureClass (Bridge.Braid.groupEquiv n β) φ
      (Manifold3.HomologySphereClass.otherEquiv (Manifold3.HomologySphereClass.mk X hX)) :=
  isClosureClass_iff_presented.2 ⟨X.toOther, (Canon.OrientedHomologySphere.ofBundled X hX).2,
    exists_isFramedBraidClosure_isSurgery_iff.1 h, rfl⟩

/-- Every class of the older closure is that of a homology sphere obtained by surgery on a framed
closure. -/
theorem exists_of_isClosureClass {c : Canon.HomologySphereClass}
    (h : Canon.BraidGroup.IsClosureClass (Bridge.Braid.groupEquiv n β) φ c) :
    ∃ (W : BordismB.ClosedOrientedManifold 3)
      (hW : Manifold3.IsIntegralHomologySphere (𝓡 3) W.carrier),
      (∃ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough β g L.toLink ∧
           ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L W.carrier W.orientation) ∧
      Manifold3.HomologySphereClass.otherEquiv (Manifold3.HomologySphereClass.mk W hW) = c := by
  obtain ⟨Y, hY, hp, rfl⟩ := isClosureClass_iff_presented.1 h
  refine ⟨BordismB.ClosedOrientedManifold.ofOther Y,
    Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther ⟨Y, hY⟩,
    exists_isFramedBraidClosure_isSurgery_iff.2 ?_, ?_⟩
  · rwa [BordismB.ClosedOrientedManifold.toOther_ofOther]
  · rfl

end Export
