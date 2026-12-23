/-
The maps of algebraic K-theory induced by ring homomorphisms.
-/
import Canon.AlgebraicTopology.KTheory.DiscreteRing
import Canon.Lemmas.ComplementaryLemmas.KTheory.StrictFunctor

/-!
# Ring homomorphisms induce maps of K-theory

A ring homomorphism, applied to the entries of idempotent matrices, keeps their block sums.  So it
induces a map of the K-theory spectra of the rings, compatibly with composition.

## Main results

All names are in `ComplementaryLemmas.RingKTheory`.

* `idempotentMap φ`: the functor on idempotent matrices; `isStrict_idempotentMap`.
* `kTheoryMap φ`: the induced map of K-theory spectra; `kTheoryMap_id`, `kTheoryMap_comp`.
-/

universe u

open CategoryTheory MonoidalCategory Idempotents Matrix Matrix.BlockCategory

noncomputable section

namespace ComplementaryLemmas.RingKTheory

open StrictKTheory

variable {R S T : Type u} [Ring R] [Ring S] [Ring T] (φ : R →+* S) (ψ : S →+* T)

/-- A ring homomorphism, applied to the entries of matrices. -/
def blockMap : BlockCategory R ⥤ BlockCategory S where
  obj X := ⟨X.len⟩
  map f := ofMatrix ((toMatrix f).map φ)
  map_id X := Matrix.map_one (n := Fin X.len) φ (map_zero φ) (map_one φ)
  map_comp f g := Matrix.map_mul (L := toMatrix f) (M := toMatrix g) (f := φ)

/-- Block sums of matrices are kept. -/
theorem map_blockSum {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) :
    (blockSum A B).map φ = blockSum (A.map φ) (B.map φ) := by
  rw [blockSum, blockSum, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero φ), Matrix.map_zero _ (map_zero φ)]

/-- Permutation matrices are kept. -/
theorem map_toMatrix {a b : ℕ} (e : Fin a ≃ Fin b) :
    (e.toPEquiv.toMatrix : Matrix (Fin a) (Fin b) R).map φ = e.toPEquiv.toMatrix := by
  ext i j
  rw [Matrix.map_apply, PEquiv.toMatrix_apply, PEquiv.toMatrix_apply, apply_ite φ, map_one,
    map_zero]

/-- A ring homomorphism, applied to the entries of idempotent matrices. -/
def karoubiMap : Karoubi (BlockCategory R) ⥤ Karoubi (BlockCategory S) where
  obj P := ⟨(blockMap φ).obj P.X, (blockMap φ).map P.p, by rw [← Functor.map_comp, P.idem]⟩
  map f := ⟨(blockMap φ).map f.f, by
    change (blockMap φ).map _ ≫ (blockMap φ).map f.f ≫ (blockMap φ).map _ = (blockMap φ).map f.f
    rw [← Functor.map_comp, ← Functor.map_comp, f.comm]⟩
  map_id P := rfl
  map_comp f g := Karoubi.hom_ext _ _ ((blockMap φ).map_comp f.f g.f)

/-- **A ring homomorphism, applied to the entries of matrices, as a functor `P(R) ⥤ P(S)`**. -/
def idempotentMap : IdempotentCategory R ⥤ IdempotentCategory S where
  obj P := ⟨(karoubiMap φ).obj P.obj⟩
  map f := ⟨(karoubiMap φ).map f.hom, by
    have : IsIso f.hom := f.property
    exact (inferInstance : IsIso ((karoubiMap φ).map f.hom))⟩
  map_id P := rfl
  map_comp f g := WideSubcategory.hom_ext _ ((karoubiMap φ).map_comp f.hom g.hom)

/-- Block sums of morphisms are kept. -/
theorem blockMap_tensorHom {X Y X' Y' : BlockCategory R} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockMap φ).map (f ⊗ₘ g) = ((blockMap φ).map f ⊗ₘ (blockMap φ).map g :
      (blockMap φ).obj X ⊗ (blockMap φ).obj Y ⟶ (blockMap φ).obj X' ⊗ (blockMap φ).obj Y') :=
  map_blockSum φ (toMatrix f) (toMatrix g)

/-- Two objects of the Karoubi envelope with the same object and the same idempotent agree. -/
theorem karoubi_mk_congr {C : Type*} [Category* C] {X : C} {p q : X ⟶ X} (h : p = q) {hp hq} :
    (⟨X, p, hp⟩ : Karoubi C) = ⟨X, q, hq⟩ := by
  subst h; rfl

/-- The sum of two idempotent matrices goes to the sum. -/
theorem karoubiMap_tensorObj (P Q : Karoubi (BlockCategory R)) :
    (karoubiMap φ).obj (P ⊗ Q) = (karoubiMap φ).obj P ⊗ (karoubiMap φ).obj Q :=
  karoubi_mk_congr (blockMap_tensorHom φ P.p Q.p)

/-- The unit goes to the unit. -/
theorem karoubiMap_tensorUnit : (karoubiMap φ).obj (𝟙_ _) = 𝟙_ (Karoubi (BlockCategory S)) :=
  karoubi_mk_congr ((blockMap φ).map_id ⟨0⟩)

/-- The matrix of a morphism between equal objects. -/
theorem conj_hom_f {P Q Q' P' : IdempotentCategory S} (h : P = Q) (g : Q ⟶ Q') (h' : Q' = P') :
    (eqToHom h ≫ g ≫ eqToHom h').hom.f =
      eqToHom (congrArg (fun Z : IdempotentCategory S => Z.obj.X) h) ≫ g.hom.f ≫
        eqToHom (congrArg (fun Z : IdempotentCategory S => Z.obj.X) h') := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The sum of two objects of `P(R)` goes to the sum. -/
theorem idempotentMap_tensorObj (P Q : IdempotentCategory R) :
    (idempotentMap φ).obj (P ⊗ Q) = (idempotentMap φ).obj P ⊗ (idempotentMap φ).obj Q :=
  WideSubcategory.ext (karoubiMap_tensorObj φ P.obj Q.obj)

/-- The functor on idempotent matrices is strict. -/
theorem isStrict_idempotentMap : IsStrict (idempotentMap φ) where
  unit := WideSubcategory.ext (karoubiMap_tensorUnit φ)
  tensor := idempotentMap_tensorObj φ
  map_tensor {P Q P' Q'} f g := by
    refine WideSubcategory.hom_ext _ (Karoubi.hom_ext _ _ ?_)
    refine (blockMap_tensorHom φ f.hom.f g.hom.f).trans (Eq.trans ?_
      (conj_hom_f (idempotentMap_tensorObj φ P Q)
        ((idempotentMap φ).map f ⊗ₘ (idempotentMap φ).map g)
        (idempotentMap_tensorObj φ P' Q').symm).symm)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_braiding P Q := by
    refine WideSubcategory.hom_ext _ (Karoubi.hom_ext _ _ ?_)
    refine Eq.trans ?_ (conj_hom_f (idempotentMap_tensorObj φ P Q)
      (β_ ((idempotentMap φ).obj P) ((idempotentMap φ).obj Q)).hom
      (idempotentMap_tensorObj φ Q P).symm).symm
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine ((blockMap φ).map_comp (P.obj.p ⊗ₘ Q.obj.p) (β_ P.obj.X Q.obj.X).hom).trans ?_
    exact congrArg₂ (· ≫ ·) (blockMap_tensorHom φ P.obj.p Q.obj.p)
      (map_toMatrix φ (finAddFlip : Fin (P.obj.X.len + Q.obj.X.len) ≃ _))

section Map

variable {R S T : Type} [Ring R] [Ring S] [Ring T] (φ : R →+* S) (ψ : S →+* T)

/-- **The map of K-theory spectra induced by a ring homomorphism**. -/
def kTheoryMap : Ring.kTheory R ⟶ Ring.kTheory S :=
  spectrumMap (isStrict_idempotentMap φ)

variable (R) in
/-- The identity induces the identity. -/
theorem kTheoryMap_id : kTheoryMap (RingHom.id R) = 𝟙 (Ring.kTheory R) := spectrumMap_id

/-- A composite induces the composite. -/
theorem kTheoryMap_comp : kTheoryMap (ψ.comp φ) = kTheoryMap φ ≫ kTheoryMap ψ :=
  spectrumMap_comp (isStrict_idempotentMap φ) (isStrict_idempotentMap ψ)

end Map

end ComplementaryLemmas.RingKTheory
