import Canon.Lemmas.ComplementaryLemmas.SequentialTower.SpectralObject

/-!
# The first page of the spectral sequence of a tower of spectra

The first page in terms of maps of spectra that are isomorphic to the maps of the tower.
-/

universe u

open CategoryTheory SequentialSpectrum Opposite

noncomputable section

namespace ComplementaryLemmas.SequentialTower

section Connecting

variable {E B E' B' : SequentialSpectrum.{u}} (p : E ⟶ B) (k k' : ℤ) (hk : 1 + k' = k)

/-- The connecting homomorphism of the homotopy fibre of a map of spectra. -/
def connecting : (group k).obj B ⟶ (group k').obj (fiber p) :=
  boundary k k' hk (Arrow.mk p)

variable {p}

/-- The connecting homomorphism is natural. -/
theorem map_connecting {p' : E' ⟶ B'} {a : E' ⟶ E} {b : B' ⟶ B} (w : p' ≫ b = a ≫ p) :
    (group k).map b ≫ connecting p k k' hk =
      connecting p' k k' hk ≫ (group k').map (fiberMap a b w) :=
  (fibers.boundary k k' hk).naturality (Arrow.homMk a b w.symm : Arrow.mk p' ⟶ Arrow.mk p)

end Connecting

variable (T : ℤᵒᵖ ⥤ SequentialSpectrum.{u}) {A B D : SequentialSpectrum.{u}} {f : A ⟶ B}
  {g : B ⟶ D}

/-- The first page at `(n, q)` is the homotopy group of degree `-q - n` of the homotopy fibre of a
map that is isomorphic to `T(n) ⟶ T(n - 1)`. -/
def firstPageIso (n m q k : ℤ) (h : m + 1 = n) (hk : -(n + q) = k)
    (β : Arrow.mk (Tower.towerMap T n m (by omega)) ≅ Arrow.mk g) :
    ((spectralSequence T).page 1).X (n, q) ≅ (group k).obj (fiber g) :=
  Tower.towerE₁Iso fibers T n m q k h hk ≪≫ (group k).mapIso (fiberFunctor.mapIso β)

/-- The first differential is the composite of the projection of one homotopy fibre and the
connecting homomorphism of the other. -/
theorem firstPageIso_d (n' n m q k k' : ℤ) (h' : n + 1 = n') (h : m + 1 = n) (hk : -(n + q) = k)
    (hk' : -(n' + q) = k') (α : Arrow.mk (Tower.towerMap T n' n (by omega)) ≅ Arrow.mk f)
    (β : Arrow.mk (Tower.towerMap T n m (by omega)) ≅ Arrow.mk g)
    (e : α.hom.right = β.hom.left) :
    ((spectralSequence T).page 1).d (n, q) (n', q) ≫ (firstPageIso T n' n q k' h' hk' α).hom =
      (firstPageIso T n m q k h hk β).hom ≫ (group k).map (fiberProj g) ≫
        connecting f k k' (by omega) := by
  have e₁ := Tower.towerE₁Iso_d fibers T n' n m q k k' h' h hk hk'
  have e₂ := Tower.pairBoundary_naturality fibers _ _ k k' (by omega) α.hom β.hom e
  have j {X X' P P' Q Q' : AddCommGrpCat.{u}} {d : X ⟶ X'} {a : X ⟶ P} {a' : X' ⟶ P'} {c : P ⟶ P'}
      {b : P ⟶ Q} {b' : P' ⟶ Q'} {c' : Q ⟶ Q'} (h₁ : d ≫ a' = a ≫ c) (h₂ : b ≫ c' = c ≫ b') :
      d ≫ a' ≫ b' = (a ≫ b) ≫ c' := by
    rw [reassoc_of% h₁, Category.assoc, h₂]
  exact j e₁ e₂

end ComplementaryLemmas.SequentialTower
