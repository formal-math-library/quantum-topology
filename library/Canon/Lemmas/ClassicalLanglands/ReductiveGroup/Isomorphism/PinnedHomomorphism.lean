/-
The homomorphism theorem for pinned groups.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Homomorphism
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic

/-!
# The homomorphism theorem for pinned groups

A map of the characters of two pinned connected reductive groups that matches simple roots and
coroots is induced by exactly one homomorphism of the groups that respects the root vectors of the
pinnings. The map need not be injective.

## Main result

* `HopfAlgebra.Pinning.existsUnique_bialgHom`
-/

noncomputable section

open RootPairing

universe u v

namespace HopfAlgebra.Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {H' : Type u} [CommRing H']
  [HopfAlgebra k H'] [ConnectedSpace (PrimeSpectrum H')] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X']
  [Module.Finite ℤ X'] {ι ι' : Type v} [Finite ι] [Finite ι'] {Y Y' : Type u} [AddCommGroup Y]
  [AddCommGroup Y'] {R : RootDatum ι X Y} {R' : RootDatum ι' X' Y'} [R.IsReduced] [R'.IsReduced]
  {b : R.Base} {b' : R'.Base} {P : Pinning k H X} {P' : Pinning k H' X'} (hH : IsReductive k H)
  (hH' : IsReductive k H') (hb : P.HasBasedRootDatum R b) (hb' : P'.HasBasedRootDatum R' b')
  (f : X' →+ X) (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (R'.root i) = R.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, R.coroot' (σ i) (f x) = R'.coroot' i x)

include hH hH' hb hb' hroot hcoroot

/-- **The homomorphism theorem for pinned groups.** -/
theorem existsUnique_bialgHom : ∃! Φ : H' →ₐc[k] H,
    (∀ a, P.torus (Φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P'.torus a)) ∧
      ∀ (i : b'.support) a, PointDerivation.toForm k H (P.rootVector (R.root (σ i))) (Φ a) =
        PointDerivation.toForm k H' (P'.rootVector (R'.root i)) a := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k H' := hH'.1
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  obtain ⟨_, _, _, -, _, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hH
  obtain ⟨_, _, _, -, _, ⟨F₀'⟩⟩ := hH'.exists_rootDecomposition P'.torus_surjective fun _ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P'.torus_surjective P'.isMaximalTorus
      hH'
  obtain ⟨T, hTe, -⟩ := P.exists_triangularFrame_borel F₀ hb
  obtain ⟨T', hTe', -⟩ := P'.exists_triangularFrame_borel F₀' hb'
  obtain ⟨Φ, ⟨hΦt, hΦe, -⟩, huniq⟩ := T.existsUnique_bialgHom T' f σ hroot hcoroot hH hH'
  refine ⟨Φ, ⟨fun a ↦ ?_, fun i a ↦ ?_⟩, fun Ψ hΨ ↦ huniq Ψ ?_⟩
  · refine DFunLike.congr_fun (eq_of_forall_characterForm_eq (φ := P.torus.comp Φ)
      (ψ := (AddMonoidAlgebra.mapDomainBialgHom k f).comp P'.torus) fun l c ↦ ?_) a
    simp only [BialgHom.comp_apply]
    rw [characterForm_mapDomainBialgHom, ← toForm_torusLie, ← toForm_torusLie]
    exact hΦt l c
  · have h := hΦe i a
    rwa [hTe, hTe'] at h
  · have ht : ∀ l a, PointDerivation.toForm k H (torusLie P.torus l) (Ψ a) =
        PointDerivation.toForm k H' (torusLie P'.torus (l.comp f)) a := fun l a ↦ by
      rw [toForm_torusLie, toForm_torusLie, hΨ.1, characterForm_mapDomainBialgHom]
    have he : ∀ i a, PointDerivation.toForm k H (T.e (σ i)) (Ψ a) =
        PointDerivation.toForm k H' (T'.e i) a := by
      rw [hTe, hTe']
      exact hΨ.2
    have hm : ∀ (ξ : PointDerivation k H) (η : PointDerivation k H'),
        (∀ a, PointDerivation.toForm k H ξ (Ψ a) = PointDerivation.toForm k H' η a) →
          PointDerivation.map Ψ ξ = η := fun ξ η h ↦
      PointDerivation.ext fun a ↦ (PointDerivation.toForm_map _ _ _).trans (h a)
    refine ⟨ht, he, fun i a ↦ ?_⟩
    rw [← T.map_f_eq T' f σ hcoroot Ψ (fun l ↦ hm _ _ (ht l)) (fun i ↦ hm _ _ (he i)) i,
      PointDerivation.toForm_map]

end HopfAlgebra.Pinning
