import Canon.AlgebraicTopology.EllipticCohomology.TMF
import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.MapsOfTheories

/-!
# A map of ring spectra determines the map of the theories that they represent

* `ComplementaryLemmas.RepresentedTheory.eq_of_spectrum_eq`: two maps of ring spectra with their theories
  are equal if the maps of ring spectra are.
-/

universe u

open CategoryTheory Opposite TopPair

namespace ComplementaryLemmas.RepresentedTheory

/-- Two maps `A ⟶ B` with the same map of ring spectra are equal: on a CW complex every class of
positive degree is the class of a map to a space of `A`, and the map of ring spectra says where it
goes. -/
theorem eq_of_spectrum_eq {A B : RepresentedTheory.{u}} {φ ψ : A ⟶ B}
    (h : Hom.spectrum φ = Hom.spectrum ψ) : φ = ψ := by
  refine Hom.ext h (MultiplicativeCohomologyTheory.Hom.ext (CohomologyTheory.Hom.ext ?_))
  refine MapsOfTheories.eq_of_agree_of_cw (Hom.theory φ).toHom.comm_δ (Hom.theory ψ).toHom.comm_δ 1
    fun n hn X hX x => ?_
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hn)
  obtain ⟨f, rfl⟩ := A.exists_cls rfl (by exact_mod_cast hn) X hX x
  let g : PairMap B.spectrum k (incl.obj X) :=
    ⟨(⟨(Hom.spectrum φ).hom.f k, (Hom.spectrum φ).hom.continuous_f k⟩ : C(_, _)).comp f.1,
      fun y => y.elim⟩
  exact (Hom.map_cls φ rfl f g fun _ => rfl).trans
    (Hom.map_cls ψ rfl f g fun x => congrArg (fun q => q.hom.f k (f.1 x)) h).symm

end ComplementaryLemmas.RepresentedTheory
