import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Symmetric

/-!
# Perfect matchings along a full and faithful linear monoidal functor

Let `F` be a full and faithful linear monoidal functor from the category of perfect matchings to a
linear monoidal category.  The morphisms between the tensor powers of the image of the generating
object are then the linear combinations of perfect matchings, with the operations on diagrams.
-/

universe v u w

namespace ComplementaryLemmas.MatchingCategory

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {t : k} {D : Type w} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] (F : MatchingCategory k t ⥤ D) [F.Monoidal] [F.Additive]
  [Functor.Linear k F] [F.Full] [F.Faithful]

/-- The morphisms between two tensor powers of the image of the generating object. -/
noncomputable def imageHom (n m : ℕ) : ({p : PartitionDiagram n m // IsMatching p} →₀ k) ≃ₗ[k]
    (tensorPow (F.obj (V k t)) n ⟶ tensorPow (F.obj (V k t)) m) :=
  (homEquivTensorPow k t n m).trans (F.mapTensorPowLinearEquiv (V k t) k n m)

theorem imageHom_apply {n m : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    imageHom F n m f = F.mapTensorPow (V k t) n m (ofMatchings f) :=
  rfl

theorem imageHom_identity (n : ℕ) :
    imageHom F n n ((Finsupp.single (PartitionDiagram.identity n) 1).subtypeDomain _) = 𝟙 _ := by
  rw [imageHom_apply, ofMatchings_identity, Functor.mapTensorPow_id]

theorem imageHom_comp {n m l : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k)
    (g : {p : PartitionDiagram m l // IsMatching p} →₀ k) :
    imageHom F n m f ≫ imageHom F m l g =
      imageHom F n l ((PartitionDiagram.linComp (fun p q => t ^ p.loops q)
        (f.mapDomain Subtype.val) (g.mapDomain Subtype.val)).subtypeDomain _) := by
  rw [imageHom_apply, imageHom_apply, imageHom_apply, ← Functor.mapTensorPow_comp,
    ofMatchings_comp]

theorem whiskerLeft_imageHom {n m : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    (F.obj (V k t) ◁ imageHom F n m f :
        tensorPow (F.obj (V k t)) (n + 1) ⟶ tensorPow (F.obj (V k t)) (m + 1)) =
      imageHom F (n + 1) (m + 1) (((f.mapDomain Subtype.val).mapDomain
        PartitionDiagram.whiskerLeft).subtypeDomain _) := by
  rw [imageHom_apply, imageHom_apply, Functor.whiskerLeft_mapTensorPow, whiskerLeft_ofMatchings]

theorem whiskerRight_imageHom {n m : ℕ} (f : {p : PartitionDiagram n m // IsMatching p} →₀ k) :
    (tensorPowSuccIso (F.obj (V k t)) n).inv ≫ imageHom F n m f ▷ F.obj (V k t) ≫
        (tensorPowSuccIso (F.obj (V k t)) m).hom =
      imageHom F (n + 1) (m + 1) (((f.mapDomain Subtype.val).mapDomain
        PartitionDiagram.whiskerRight).subtypeDomain _) := by
  rw [imageHom_apply, imageHom_apply, Functor.mapTensorPow_whiskerRight, whiskerRight_ofMatchings]

theorem coevaluation_imageHom :
    letI := Functor.Monoidal.mapExactPairing F (V k t) (V k t)
    (η_ (F.obj (V k t)) (F.obj (V k t)) ≫ F.obj (V k t) ◁ (ρ_ (F.obj (V k t))).inv :
        tensorPow (F.obj (V k t)) 0 ⟶ tensorPow (F.obj (V k t)) 2) =
      imageHom F 0 2 ((Finsupp.single ⊤ 1).subtypeDomain _) := by
  rw [imageHom_apply, ← coevaluation_ofMatchings]
  exact F.coevaluation_mapTensorPow (V k t)

theorem evaluation_imageHom :
    letI := Functor.Monoidal.mapExactPairing F (V k t) (V k t)
    (F.obj (V k t) ◁ (ρ_ (F.obj (V k t))).hom ≫ ε_ (F.obj (V k t)) (F.obj (V k t)) :
        tensorPow (F.obj (V k t)) 2 ⟶ tensorPow (F.obj (V k t)) 0) =
      imageHom F 2 0 ((Finsupp.single ⊤ 1).subtypeDomain _) := by
  rw [imageHom_apply, ← evaluation_ofMatchings]
  exact F.evaluation_mapTensorPow (V k t)

theorem braiding_imageHom {ε : k} [SymmetricCategory (MatchingCategory k t)] [BraidedCategory D]
    (G : MatchingCategory k t ⥤ D) [G.Braided] [G.Additive] [Functor.Linear k G] [G.Full]
    [G.Faithful]
    (h : (V k t ◁ (ρ_ (V k t)).hom ≫ (β_ (V k t) (V k t)).hom ≫ V k t ◁ (ρ_ (V k t)).inv :
        tensorPow (V k t) 2 ⟶ tensorPow (V k t) 2) =
      ε • ofMatchings ((Finsupp.single PartitionDiagram.swap 1).subtypeDomain _)) :
    (G.obj (V k t) ◁ (ρ_ (G.obj (V k t))).hom ≫ (β_ (G.obj (V k t)) (G.obj (V k t))).hom ≫
        G.obj (V k t) ◁ (ρ_ (G.obj (V k t))).inv :
        tensorPow (G.obj (V k t)) 2 ⟶ tensorPow (G.obj (V k t)) 2) =
      ε • imageHom G 2 2 ((Finsupp.single PartitionDiagram.swap 1).subtypeDomain _) := by
  rw [imageHom_apply, ← mapTensorPow_smul, ← h]
  exact Functor.braiding_mapTensorPow (V k t) G

end ComplementaryLemmas.MatchingCategory
