import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear

/-!
# Composing multilinear maps with semilinear maps

A graded multilinear map followed by a semilinear map of degree zero, or preceded by such maps in
each input, is graded multilinear over the composite map of algebras.

## Main definitions and results

* `DerivedGeometry.mapTuple`: semilinear maps applied to a tuple of homogeneous elements.
* `DerivedGeometry.IsGradedMultilinear.postcomp`, `DerivedGeometry.IsGradedMultilinear.precomp`.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A A' B B' : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
  {M : Fin p → DGModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj} {c s : ℤ}
  {f : (∀ a, (M a).Homog) → N.carrier}

/-- A graded multilinear map followed by a semilinear map of degree zero. -/
theorem IsGradedMultilinear.postcomp (hf : IsGradedMultilinear φ M S N c s f) {χ : B.obj ⟶ B'.obj}
    {N' : DGModule B'.obj} (L : N.carrier →+ N'.carrier)
    (hmem : ∀ {n : ℤ} {v : N.carrier}, v ∈ N.deg n → L v ∈ N'.deg n)
    (hsmul : ∀ (r : B.obj.carrier) (v : N.carrier), L (r • v) = χ.toAlgHom r • L v) :
    IsGradedMultilinear (φ ≫ χ) M S N' c s fun x => L (f x) where
  mem x := hmem (hf.mem x)
  congr h := congrArg L (hf.congr h)
  map_add ha x _ u v hu hv := by rw [hf.map_add ha x u v hu hv, _root_.map_add]
  map_smul ha x _ r hr := by
    rw [hf.map_smul ha x r hr, map_zsmul, hsmul]
    rfl

section Precomp

variable {χ : A'.obj ⟶ A.obj} {M' : Fin p → DGModule A'.obj}
  (L : ∀ a, (M' a).carrier →+ (M a).carrier)
  (hmem : ∀ (a : Fin p) {n : ℤ} {u : (M' a).carrier}, u ∈ (M' a).deg n → L a u ∈ (M a).deg n)

/-- Maps of degree zero applied to a tuple of homogeneous elements. -/
def mapTuple (x : ∀ a, (M' a).Homog) (a : Fin p) : (M a).Homog :=
  ⟨(x a).degree, L a (x a).val, hmem a (x a).mem⟩

/-- Applying maps to a tuple commutes with replacing one member. -/
lemma mapTuple_slot (x : ∀ a, (M' a).Homog) (a : Fin p) (z : (M' a).Homog) :
    mapTuple L hmem (DGModule.slot x a z) =
      DGModule.slot (mapTuple L hmem x) a ⟨z.degree, L a z.val, hmem a z.mem⟩ := by
  funext b
  rcases eq_or_ne b a with rfl | h
  · simp [mapTuple]
  · simp [mapTuple, h]

/-- A graded multilinear map preceded by semilinear maps of degree zero in each input. -/
theorem IsGradedMultilinear.precomp (hf : IsGradedMultilinear φ M S N c s f)
    (hsmul : ∀ (a : Fin p) (r : A'.obj.carrier) (u : (M' a).carrier),
      L a (r • u) = χ.toAlgHom r • L a u) :
    IsGradedMultilinear (χ ≫ φ) M' S N c s fun x => f (mapTuple L hmem x) where
  mem x := hf.mem (mapTuple L hmem x)
  congr h := hf.congr fun a ha => by simp only [mapTuple, h a ha]
  map_add {a} ha x n u v hu hv := by
    simp only [mapTuple_slot]
    have h := hf.map_add ha (mapTuple L hmem x) (L a u) (L a v) (hmem a hu) (hmem a hv)
    refine Eq.trans ?_ h
    congr 2
    exact DGModule.Homog.ext rfl (_root_.map_add (L a) u v)
  map_smul {a} ha x e r hr := by
    simp only [mapTuple_slot]
    refine Eq.trans ?_ (hf.map_smul ha (mapTuple L hmem x) (χ.toAlgHom r) (χ.map_mem hr))
    congr 2
    exact DGModule.Homog.ext rfl (hsmul a r (x a).val)

end Precomp

end DerivedGeometry
