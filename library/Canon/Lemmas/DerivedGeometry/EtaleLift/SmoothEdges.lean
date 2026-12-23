import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothExtension
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance

/-!
# Smooth edges of animated algebras

When passing from dg algebras to animated algebras is an equivalence, every smooth algebra over
`π₀ A` is `π₀` of a smooth edge out of `A`.

* `DerivedGeometry.animatedAlgebras.exists_smooth_edge`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A smooth algebra over `π₀` of the animated algebra of a semifree algebra is `π₀` of a smooth
edge out of it. -/
theorem exists_smooth_algebraEdge (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    {B₀ : CommAlgCat.{u} k}
    (ψ : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) ⟶ B₀)
    (hψ : ψ.hom.toRingHom.Smooth) :
    ∃ (E : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (e : Edge ((toAnimated k).app _ (algebraVertex R)) ((toAnimated k).app _ (algebraVertex E)))
      (i : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex E))) ≅ B₀),
      IsSmooth e.edge ∧ nerve.homEquiv (e.map (piZero k)) ≫ i.hom = ψ := by
  obtain ⟨E, e₀, hE, hflat, hsm, he₀⟩ := exists_smooth_extension R.2
    (ψ.hom.toRingHom.comp (vertexPiZeroEquiv R).toRingHom)
    (RingHom.Smooth.respectsIso.2 _ _ hψ)
  obtain ⟨i, hi⟩ := exists_iso_algebraEdge (R := R) (E := ⟨E.total, hE⟩) E.incl ψ e₀ fun c => he₀ c
  refine ⟨⟨E.total, hE⟩, _, i, ?_, hi⟩
  refine (isSmooth_toAnimated_iff (algebraEdge (R := R) (S := ⟨E.total, hE⟩) E.incl).edge).2 ?_
  rw [simplexMap_algebraEdge]
  exact ⟨hflat, hsm⟩

/-- **Every smooth algebra over `π₀ A` is `π₀` of a smooth edge out of `A`.** -/
theorem exists_smooth_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k) _⦋0⦌) {B₀ : CommAlgCat.{u} k}
    (φ : nerveEquiv ((piZero k).app _ A) ⟶ B₀) (hφ : φ.hom.toRingHom.Smooth) :
    ∃ (B : (animatedAlgebras k) _⦋0⦌) (e : Edge A B) (i : nerveEquiv ((piZero k).app _ B) ≅ B₀),
      IsSmooth e.edge ∧ nerve.homEquiv (e.map (piZero k)) ≫ i.hom = φ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, ε, hε, -⟩ := exists_edge_toAnimated hT
  obtain ⟨R, hR⟩ : ∃ R, G.app _ A = algebraVertex R :=
    ⟨_, CoherentNerve.eq_vertexOf_obj (G.app _ A)⟩
  obtain ⟨I⟩ := (hε A).nonempty_invStruct
  obtain ⟨j, hj⟩ : ∃ j : Edge A ((toAnimated k).app _ (algebraVertex R)),
      InfinityCat.IsInvertibleEdge j := by
    rw [← hR]
    exact ⟨I.inv, ε A, ε A, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hji : IsIso (nerve.homEquiv (j.map (piZero k))) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hj.map _)
  obtain ⟨E, e, i, he, hi⟩ := exists_smooth_algebraEdge R
    (inv (nerve.homEquiv (j.map (piZero k))) ≫ φ)
    (RingHom.Smooth.respectsIso.2 _
      (CommAlgCat.algEquivOfIso (asIso (nerve.homEquiv (j.map (piZero k)))).symm).toRingEquiv hφ)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (animatedAlgebras k)) j.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff j e c).2 hc.symm
  refine ⟨_, c, i, IsSmooth.comp s (isSmooth_of_isInvertibleEdge j hj) he, ?_⟩
  rw [← nerve.homEquiv_comp (s.map (piZero k)), Category.assoc, hi, IsIso.hom_inv_id_assoc]

end DerivedGeometry.animatedAlgebras

end
