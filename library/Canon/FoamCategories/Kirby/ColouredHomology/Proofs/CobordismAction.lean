/-
Cabling functors of Khovanov homology act by cobordism maps.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.Lasagna.KhovanovTheory.Proofs.Existence

/-!
# The generators act by their cobordisms

A cabling functor takes each generator to the map of one shell over one surface that represents it.
In `gl₂` Khovanov–Rozansky homology all such shells have the same map, so every one of them gives
the value of the generator.

## Main results

* `FoamCat.KirbyColour.IsKhovanovCablingFunctor.isKhRTwo`: the algebra has the properties of `KhR₂`.
* `FoamCat.KirbyColour.IsKhovanovCablingFunctor.actsByCobordisms`: the generators act by their
  cobordisms.
-/

noncomputable section

open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}

omit [CharZero k] in
/-- Diagrams with equal maps take a class to the same image. -/
theorem IsShellImage.congr {K K' : Lasagna.SphereLink}
    {E E' : Lasagna.Diagram (fun _ : Unit => K) K'} {p q : ℤ × ℤ} {x : A.space K p}
    {y : A.space K' q} (hE : A.totalMap E = A.totalMap E') (h : IsShellImage E x y) :
    IsShellImage E' x y :=
  (A.totalMap_of E' p x).symm.trans ((LinearMap.congr_fun hE _).symm.trans h.totalMap_of_eq)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {Φ : MultilinearFunctor k n}

/-- The algebra of a cabling functor of Khovanov homology has the properties of `KhR₂`. -/
theorem IsKhovanovCablingFunctor.isKhRTwo (h : IsKhovanovCablingFunctor A T Φ) : A.IsKhRTwo :=
  Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra h.isFoamKhRAlgebra

/-- **The generators act by their cobordisms** in a cabling functor of Khovanov homology. -/
theorem IsKhovanovCablingFunctor.actsByCobordisms (h : IsKhovanovCablingFunctor A T Φ) :
    ActsByCobordisms A T Φ := by
  obtain ⟨_, -, hcap⟩ := exists_isHandleValue h.isKhRTwo
  have hU := hasUniqueGeneratorShells_of_cap h.isKhRTwo hcap T
  obtain ⟨η, hbirth, hdeath, hdot⟩ := h.exists_cableIso
  refine ⟨η, fun t m i j hj p x S hS E hE => ?_, fun t m i j hj p x S hS E hE => ?_,
    fun t m a p x => ?_⟩
  · obtain ⟨S', E', hS', hE', himage⟩ := hbirth t m i j hj
    exact (himage p x).congr (hU.birth m i j S' S E' E hS' hE' hS hE)
  · obtain ⟨S', E', hS', hE', himage⟩ := hdeath t m i j hj
    exact (himage p x).congr (hU.death m i j S' S E' E hS' hE' hS hE)
  · intro y S hS E hE
    obtain ⟨S', E', hS', hE', himage⟩ := hdot t m a
    rw [← two_smul k y]
    exact (himage p x).congr (hU.handle m a S' S E' E hS' hE' hS hE)

end FoamCat.KirbyColour

end
