import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineSquare
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus

/-!
# Pulling endomorphisms of sheaves back

Endomorphisms of a sheaf pull back to endomorphisms of any sheaf equal to its pullback, strictly
functorially.

## Main definitions and results

* `DerivedGeometry.Prestack.pullEnd`: the pullback of endomorphisms.
* `DerivedGeometry.Prestack.map_pullEnd`: functoriality.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S T : Prestack k}

/-- The pullback of endomorphisms of a sheaf to a sheaf equal to its pullback. -/
def pullEnd (f : S ⟶ T) {M : qcohHo.obj (op T)} {N : qcohHo.obj (op S)}
    (h : (sheafPullback f).obj M = N) (x : End M) : End N :=
  eqToHom h.symm ≫ (sheafPullback f).map x ≫ eqToHom h

variable {f : S ⟶ T} {M : qcohHo.obj (op T)} {N : qcohHo.obj (op S)}

/-- Pullback of endomorphisms is multiplicative. -/
theorem pullEnd_comp (h : (sheafPullback f).obj M = N) (x y : M ⟶ M) :
    (pullEnd f h x : N ⟶ N) ≫ pullEnd f h y = pullEnd f h (x ≫ y : M ⟶ M) := by
  subst h
  simp [pullEnd]

/-- Pullback of the identity. -/
theorem pullEnd_id (h : (sheafPullback f).obj M = N) : pullEnd f h (𝟙 M) = (𝟙 N : N ⟶ N) := by
  subst h
  simp [pullEnd]

/-- Pullback to equal sheaves differs by the equality. -/
theorem pullEnd_cast (h : (sheafPullback f).obj M = N) {N' : qcohHo.obj (op S)}
    (h' : (sheafPullback f).obj M = N') (x : End M) :
    pullEnd f h' x = eqToHom (h'.symm.trans h) ≫ (pullEnd f h x : N ⟶ N) ≫
      eqToHom (h.symm.trans h') := by
  subst h h'
  simp [pullEnd]

/-- **Pullback of endomorphisms is functorial.** -/
theorem map_pullEnd (g : R ⟶ S) (h : (sheafPullback f).obj M = N) (x : End M) {φ : R ⟶ T}
    (hφ : g ≫ f = φ) {N' : qcohHo.obj (op R)} (h' : (sheafPullback φ).obj M = N')
    (e : (sheafPullback g).obj N = N') :
    (sheafPullback g).map (pullEnd f h x) =
      eqToHom e ≫ (pullEnd φ h' x : N' ⟶ N') ≫ eqToHom e.symm := by
  subst hφ h h'
  simp only [pullEnd, CategoryTheory.Functor.congr_hom
    (sheafPullback_comp g f) x, Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_refl,
    eqToHom_trans_assoc, Category.id_comp, Category.comp_id]

/-- Pullback of endomorphisms in two steps. -/
theorem pullEnd_pullEnd (g : R ⟶ S) (h : (sheafPullback f).obj M = N) (x : End M) {φ : R ⟶ T}
    (hφ : g ≫ f = φ) {N' : qcohHo.obj (op R)} (h' : (sheafPullback φ).obj M = N')
    (e : (sheafPullback g).obj N = N') : pullEnd g e (pullEnd f h x) = pullEnd φ h' x := by
  rw [pullEnd, map_pullEnd g h x hφ h' e]
  simp

end DerivedGeometry.Prestack

end
