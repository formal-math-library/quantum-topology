import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.MappingPrestack.OpenGluing
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# Maps out of a prestack covered by two Zariski opens

For two Zariski opens of a prestack that contain its points with values in fields and a left
fibration `W` into which maps descend along basic covers, maps into `W` out of the prestack form
the fibre product by paths of maps out of the opens over maps out of their intersection.

## Main results

* `DerivedGeometry.IsZariskiOpen.preimage`
* `DerivedGeometry.isEquivalenceOver_zariskiGluing`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
open SSet.ArrowRetraction

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X Z : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  {p : X ⟶ B}

/-- Zariski opens pull back along maps over the base. -/
theorem IsZariskiOpen.preimage {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P) (f : Z ⟶ X) :
    IsZariskiOpen π (f ≫ p) (f.app _ ⁻¹' P) := fun z ↦ by
  obtain ⟨W, hW⟩ := hP (f.app _ z)
  exact ⟨W, fun y e ↦ hW _ (e.map f)⟩

variable {N N₀ N₁ N₂ : Over B} {W : Over B}

/-- **Zariski gluing.** Maps out of a prestack covered by two Zariski opens are pairs of maps out
of the opens with a path on the intersection. -/
theorem isEquivalenceOver_zariskiGluing [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom)
    (hbasic : ∀ (s : B _⦋0⦌) (n : ℕ) (f : Fin n → pointRing π (𝟙 B) s),
      Ideal.span (Set.range f) = ⊤ →
        Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W)
    (hfield : ∀ (s : B _⦋0⦌) (q : PrimeSpectrum (pointRing π (𝟙 B) s)), ∃ (t : B _⦋0⦌)
      (e : SSet.Edge s t), IsField (pointRing π (𝟙 B) t) ∧ seenPrimes π e ⊆ {q})
    (hN : SSet.leftFibrations N.hom) {a : N₀ ⟶ N₁} {b : N₀ ⟶ N₂} {c : N₁ ⟶ N} {d : N₂ ⟶ N}
    [Mono c.left] [Mono d.left] (w : a ≫ c = b ≫ d)
    (hab : IsPullback a.left b.left c.left d.left) {P₁ P₂ : Set (N.left _⦋0⦌)}
    (h₁ : IsZariskiOpen π N.hom P₁) (h₂ : IsZariskiOpen π N.hom P₂)
    (hc : SSet.Subcomplex.range c.left = fullSubcomplex N.left P₁)
    (hd : SSet.Subcomplex.range d.left = fullSubcomplex N.left P₂)
    (hcov : ∀ x, IsField (pointRing π N.hom x) → x ∈ P₁ ∨ x ∈ P₂) :
    IsEquivalenceOver (mappingFibration N W).hom
      (pathFibreProduct (mappingFibration.precomp a W) (mappingFibration.precomp b W)).hom
      (pathFibreProduct.lift (mappingFibration.precomp c W) (mappingFibration.precomp d W)
        (by rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp', w])).left := by
  refine mappingFibration.isEquivalenceOver_openGluing hW w hab h₁.mem_of_edge
    h₂.mem_of_edge hc hd fun s ↦ ?_
  let T : Over B := Over.mk (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let q := ((arrowsOut N).obj T).hom
  let g : ((arrowsOut N).obj T).left ⟶ N.left := tripleEnd T.hom N.hom
  have hq : SSet.leftFibrations q :=
    SSet.leftHornInclusions.rlp.comp_mem _ _
      (MorphismProperty.pullback_snd _ _ (leftFibrations_sliceEnd s)) hN
  let P : Bool → Set (((arrowsOut N).obj T).left _⦋0⦌) :=
    fun i ↦ g.app _ ⁻¹' (if i then P₁ else P₂)
  have hP : ∀ i, IsZariskiOpen π q (P i) := fun i ↦ by
    cases i
    · exact h₂.preimage π g
    · exact h₁.preimage π g
  have hcov' : ∀ x, IsField (pointRing π q x) → ∃ i, x ∈ P i := fun x hx ↦
    (hcov (g.app _ x) hx).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  have e : (fullSubcomplex N.left (P₁ ∪ P₂)).preimage g = fullSubcomplex _ (⋃ i, P i) := by
    refine Subfunctor.ext (funext fun n ↦ Set.ext fun z ↦ ?_)
    change (∀ v, N.left.map _ (g.app n z) ∈ P₁ ∪ P₂) ↔ ∀ v, _ ∈ ⋃ i, P i
    refine forall_congr' fun v ↦ ?_
    rw [← NatTrans.naturality_apply, Set.mem_iUnion, Bool.exists_bool]
    exact Or.comm
  change Restricts (subι q ((fullSubcomplex N.left (P₁ ∪ P₂)).preimage g)) W
  rw [e]
  exact restricts_iUnion_of_isZariskiOpen π hW hbasic hfield hq P hP hcov'

end DerivedGeometry
