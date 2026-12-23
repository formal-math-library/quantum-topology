/-
A basis of the morphisms between tensor powers, along a full faithful linear monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Transport
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Partition bases along a full and faithful linear monoidal functor

Let `V` be an object of a linear monoidal category `C` with bases `b n m`, indexed by the
partition diagrams, of the morphisms `V^{⊗n} ⟶ V^{⊗m}`, and let `F : C ⥤ D` be a full and
faithful linear monoidal functor. Then `Functor.mapTensorPowBasis` is the family of bases of the
morphisms between the tensor powers of `F.obj V` that `F` gives, and each identity between basis
vectors in `C` that the structure `DeligneCategory` asks for (composition, tensoring with `V` on
either side, the braiding, the coevaluation and the evaluation) holds for the images.
-/

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

namespace CategoryTheory.Functor

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [CategoryTheory.Linear k D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Additive]
  [Functor.Linear k F] [F.Full] [F.Faithful] {V : C}
  (b : ∀ n m : ℕ, Module.Basis (PartitionDiagram n m) k (tensorPow V n ⟶ tensorPow V m))

/-- The bases of the morphisms between the tensor powers of `F.obj V` that bases of the morphisms
between the tensor powers of `V` give. -/
noncomputable def mapTensorPowBasis (n m : ℕ) :
    Module.Basis (PartitionDiagram n m) k (tensorPow (F.obj V) n ⟶ tensorPow (F.obj V) m) :=
  (b n m).map (F.mapTensorPowLinearEquiv V k n m)

/-- A vector of the image basis is the image of the basis vector. -/
theorem mapTensorPowBasis_apply {n m : ℕ} (p : PartitionDiagram n m) :
    F.mapTensorPowBasis b n m p = F.mapTensorPow V n m (b n m p) := by
  simp [mapTensorPowBasis, mapTensorPowLinearEquiv_apply]

/-- The multiplication table of the basis is carried over. -/
theorem mapTensorPowBasis_comp (t : k)
    (h : ∀ {n m l : ℕ} (p : PartitionDiagram n m) (q : PartitionDiagram m l),
      b n m p ≫ b m l q = t ^ p.loops q • b n l (p.comp q))
    {n m l : ℕ} (p : PartitionDiagram n m) (q : PartitionDiagram m l) :
    F.mapTensorPowBasis b n m p ≫ F.mapTensorPowBasis b m l q =
      t ^ p.loops q • F.mapTensorPowBasis b n l (p.comp q) := by
  rw [mapTensorPowBasis_apply, mapTensorPowBasis_apply, mapTensorPowBasis_apply,
    ← mapTensorPow_comp, h, ← mapTensorPowLinearEquiv_apply F V k, LinearEquiv.map_smul,
    mapTensorPowLinearEquiv_apply]

/-- A combination `𝟙 - c • b p` of the identity and a basis vector is carried to the same
combination of the identity and the image of the basis vector. -/
theorem mapTensorPow_id_sub_smul {n : ℕ} (c : k) (p : PartitionDiagram n n) :
    F.mapTensorPow V n n (𝟙 (tensorPow V n) - c • b n n p) =
      𝟙 (tensorPow (F.obj V) n) - c • F.mapTensorPowBasis b n n p := by
  rw [← mapTensorPowLinearEquiv_apply F V k, _root_.map_sub, LinearEquiv.map_smul,
    mapTensorPowLinearEquiv_apply, mapTensorPowLinearEquiv_apply, mapTensorPow_id,
    mapTensorPowBasis_apply]

omit [Preadditive C] [CategoryTheory.Linear k C] [Preadditive D] [CategoryTheory.Linear k D]
  [F.Additive] [Functor.Linear k F] [F.Full] [F.Faithful] in
/-- An image of `F.mapTensorPow V n n f` is an image of `F.map f`. -/
theorem exists_split_map_of_exists_split_mapTensorPow {n : ℕ}
    (f : tensorPow V n ⟶ tensorPow V n)
    (h : ∃ (X : D) (i : X ⟶ tensorPow (F.obj V) n) (r : tensorPow (F.obj V) n ⟶ X),
      i ≫ r = 𝟙 X ∧ r ≫ i = F.mapTensorPow V n n f) :
    ∃ (X : D) (i : X ⟶ F.obj (tensorPow V n)) (r : F.obj (tensorPow V n) ⟶ X),
      i ≫ r = 𝟙 X ∧ r ≫ i = F.map f := by
  obtain ⟨X, i, r, h₁, h₂⟩ := h
  refine ⟨X, i ≫ (F.tensorPowIso V n).hom, (F.tensorPowIso V n).inv ≫ r, ?_, ?_⟩
  · simp [h₁]
  · simp [reassoc_of% h₂, mapTensorPow]


/-- Tensoring a basis vector with `F.obj V` on the left. -/
theorem whiskerLeft_mapTensorPowBasis
    (h : ∀ {n m : ℕ} (p : PartitionDiagram n m),
      (V ◁ b n m p : tensorPow V (n + 1) ⟶ tensorPow V (m + 1)) = b (n + 1) (m + 1) p.whiskerLeft)
    {n m : ℕ} (p : PartitionDiagram n m) :
    (F.obj V ◁ F.mapTensorPowBasis b n m p :
        tensorPow (F.obj V) (n + 1) ⟶ tensorPow (F.obj V) (m + 1)) =
      F.mapTensorPowBasis b (n + 1) (m + 1) p.whiskerLeft := by
  rw [mapTensorPowBasis_apply, mapTensorPowBasis_apply, whiskerLeft_mapTensorPow, h]

/-- Tensoring a basis vector with `F.obj V` on the right. -/
theorem mapTensorPowBasis_whiskerRight
    (h : ∀ {n m : ℕ} (p : PartitionDiagram n m),
      (tensorPowSuccIso V n).inv ≫ b n m p ▷ V ≫ (tensorPowSuccIso V m).hom =
        b (n + 1) (m + 1) p.whiskerRight)
    {n m : ℕ} (p : PartitionDiagram n m) :
    (tensorPowSuccIso (F.obj V) n).inv ≫ F.mapTensorPowBasis b n m p ▷ F.obj V ≫
        (tensorPowSuccIso (F.obj V) m).hom =
      F.mapTensorPowBasis b (n + 1) (m + 1) p.whiskerRight := by
  rw [mapTensorPowBasis_apply, mapTensorPowBasis_apply, mapTensorPow_whiskerRight, h]

/-- The braiding of `F.obj V` with itself is the image of the basis vector of the crossing. -/
theorem braiding_mapTensorPowBasis [BraidedCategory C] [BraidedCategory D] (G : C ⥤ D)
    [G.Braided] [G.Additive] [Functor.Linear k G] [G.Full] [G.Faithful]
    (h : (V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv : tensorPow V 2 ⟶ tensorPow V 2) =
      b 2 2 PartitionDiagram.swap) :
    (G.obj V ◁ (ρ_ (G.obj V)).hom ≫ (β_ (G.obj V) (G.obj V)).hom ≫ G.obj V ◁ (ρ_ (G.obj V)).inv :
        tensorPow (G.obj V) 2 ⟶ tensorPow (G.obj V) 2) =
      G.mapTensorPowBasis b 2 2 PartitionDiagram.swap := by
  rw [mapTensorPowBasis_apply, braiding_mapTensorPow, h]

variable [ExactPairing V V]

/-- The coevaluation of the image of a duality of `V` with itself is the image of the basis
vector of the cup. -/
theorem coevaluation_mapTensorPowBasis
    (h : (η_ V V ≫ V ◁ (ρ_ V).inv : tensorPow V 0 ⟶ tensorPow V 2) = b 0 2 ⊤) :
    letI := Functor.Monoidal.mapExactPairing F V V
    (η_ (F.obj V) (F.obj V) ≫ F.obj V ◁ (ρ_ (F.obj V)).inv :
        tensorPow (F.obj V) 0 ⟶ tensorPow (F.obj V) 2) = F.mapTensorPowBasis b 0 2 ⊤ := by
  rw [mapTensorPowBasis_apply, ← h]
  exact coevaluation_mapTensorPow F V

/-- The evaluation of the image of a duality of `V` with itself is the image of the basis
vector of the cap. -/
theorem evaluation_mapTensorPowBasis
    (h : (V ◁ (ρ_ V).hom ≫ ε_ V V : tensorPow V 2 ⟶ tensorPow V 0) = b 2 0 ⊤) :
    letI := Functor.Monoidal.mapExactPairing F V V
    (F.obj V ◁ (ρ_ (F.obj V)).hom ≫ ε_ (F.obj V) (F.obj V) :
        tensorPow (F.obj V) 2 ⟶ tensorPow (F.obj V) 0) = F.mapTensorPowBasis b 2 0 ⊤ := by
  rw [mapTensorPowBasis_apply, ← h]
  exact evaluation_mapTensorPow F V

end CategoryTheory.Functor
