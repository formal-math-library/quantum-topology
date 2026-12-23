import Canon.AlgebraicTopology.EllipticCohomology.TMF
import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Classes

/-!
# Suspension in the theory of a ring spectrum

The structure maps of a ring spectrum `A` turn a map `X → Aₙ` into a map of the cylinder over `X`,
relative to its ends, to `Aₙ₊₁`. In the theory that `A` represents the class of this map is the
suspension of the class of the given map.

* `ComplementaryLemmas.RepresentedTheory.cls_suspend`: this equation.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.RepresentedTheory

open MapsOfTheories

variable (A : RepresentedTheory.{u}) {n : ℕ} {k : ℤ}

/-- The classes of the maps to a space of the spectrum. -/
def classes (h : (n : ℤ) = k) :
    Classes A.theory.toCohomologyTheory k (A.spectrum.obj.X n) (A.spectrum.obj.base n) :=
  ⟨A.cls h, A.map_cls h⟩

/-- The map `(x, t) ↦ s(t, f(x))` on the cylinder, where `s` is the structure map. -/
noncomputable def suspend {X : TopCat.{u}} (f : PairMap A.spectrum n (incl.obj X)) :
    PairMap A.spectrum (n + 1) (cylinder X) :=
  ⟨((FurtherTheory.underlyingSpectrum.obj A.spectrum).structMap n).comp
    ⟨fun q => (q.2, f.1 q.1), continuous_snd.prodMk (f.1.continuous.comp continuous_fst)⟩, by
      rintro ⟨x, _ | _⟩
      · exact (FurtherTheory.underlyingSpectrum.obj A.spectrum).structMap_zero n _
      · exact (FurtherTheory.underlyingSpectrum.obj A.spectrum).structMap_one n _⟩

/-- The class of this map is the suspension of the class of `f`. -/
theorem cls_suspend (h : (n : ℤ) = k) (h' : ((n + 1 : ℕ) : ℤ) = k + 1) {X : TopCat.{u}}
    (f : PairMap A.spectrum n (incl.obj X)) :
    A.cls h' (A.suspend f) = sus A.theory.toCohomologyTheory k X (A.cls h f) := by
  let c (b : Bool) : PairMap A.spectrum n (incl.obj X) :=
    ⟨if b then f.1 else .const _ (A.spectrum.obj.base n), fun y => y.elim⟩
  let b : PairMap A.spectrum n (incl.obj (cylinder X).snd) :=
    ⟨⟨fun q => (c q.2).1 q.1, continuous_prod_of_discrete_right.2 fun b => (c b).1.continuous⟩,
      fun y => y.elim⟩
  have hδ := A.δ_cls h h' (cylinder X) ⟨Prod.snd, continuous_snd⟩
    (f.1.comp ⟨Prod.fst, continuous_fst⟩) b (A.suspend f) (by
      rintro ⟨x, _ | _⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩) fun _ => rfl
  have hs (i : Bool) : pull A.theory.toCohomologyTheory k (slice X i) (A.cls h b) = A.cls h (c i) :=
    A.map_cls h (incl.map (slice X i)) b (c i) fun _ => rfl
  refine hδ.symm.trans ((bd_eq_sus _ k X (A.cls h b)).trans (congrArg _ ?_))
  refine (congrArg₂ (· - ·) (hs true) (hs false)).trans ?_
  exact (congrArg _ ((A.classes h).cls_eq_zero (c false) fun _ => rfl)).trans (sub_zero _)

end ComplementaryLemmas.RepresentedTheory
