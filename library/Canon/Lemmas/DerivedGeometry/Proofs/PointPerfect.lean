import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeArtin
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# The point is a perfect Artin stack

The point over a field of characteristic zero is a quasi-compact scheme with affine diagonal, so
a perfect Artin stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.19.

## Main results

* `DerivedGeometry.Prestack.isPerfectArtinStack_pointPrestack`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

/-- **The point is a perfect Artin stack.** -/
theorem isPerfectArtinStack_pointPrestack (k : Type u) [Field k] [CharZero k] :
    IsPerfectArtinStack (point k) := by
  have := animatedAlgebras.quasicategory k
  have hdiag : HasAffineDiagonal (point k).proj := by
    let q : (point k).points ⟶ animatedAlgebras k := (point k).proj
    have : ∀ n, IsIso ((diagonal q).app n) := fun n => by
      rw [isIso_iff_bijective]
      exact ⟨fun a b h => congrArg (fun p => p.1.1) h,
        fun p => ⟨p.1.1, Subtype.ext (Prod.ext rfl p.2)⟩⟩
    have := NatIso.isIso_of_isIso_app (diagonal q)
    have : Quasicategory (point k).points := animatedAlgebras.quasicategory k
    have := quasicategory_of_iso (asIso (diagonal q))
    exact isAffineMorphism_of_iso (asIso (diagonal q))
  have hA := (isEquivalence_toAnimated k).isStronglyInitial_app
    (isStronglyInitial_groundSemifree k)
  have hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (point k).proj := by
    refine ⟨1, fun _ => Set.univ, fun _ => ⟨fun _ => ⟨⊤, fun _ _ =>
      ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_⟩, fun x _ => ⟨0, trivial⟩⟩
    refine ⟨⟨(toAnimated k).app _ (algebraVertex (groundSemifree k)), fun _ => trivial⟩,
      fun n σ hσ => ?_⟩
    obtain ⟨τ, hτ⟩ := hA n (σ ≫ (InfinityCat.fullSubcomplex (point k).points Set.univ).ι)
      (congrArg Subtype.val hσ)
    exact AffineOpens.exists_extension_of_mem σ τ hτ
  exact isPerfectArtinStack_of_isQuasiCompactScheme
    ⟨⟨(point k).2, fun _ _ _ => isLocalAlong_pointObj _,
      fun _ _ _ _ _ _ _ => isLocalAlong_pointObj _⟩, hcov⟩ hdiag

end DerivedGeometry.Prestack

end
