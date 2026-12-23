import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TensorHomology
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Coproducts with a fixed algebra keep étale and faithfully flat maps

A map of animated algebras with a model `φ` is étale or faithfully flat exactly when `φ` is so on
homology.  Coproduct with an algebra with model `Q` has the model `φ ⊗ Q`, so it keeps both.

## Main results

* `DerivedGeometry.isEtale_iff_of_modelledMap`,
  `DerivedGeometry.isFaithfullyFlat_iff_of_modelledMap`.
* `DerivedGeometry.isEtale_and_isFaithfullyFlat_translation`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
  SimplicialCategory CommDGAlgCat

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A property of edges invariant under invertible edges in the homotopy category is invariant
under isomorphisms there. -/
theorem iff_of_homMk_comm {C : SSet.{u}} [SSet.Quasicategory C] (P : C _⦋1⦌ → Prop)
    (hP : ∀ {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'} {i : SSet.Edge x' x}
      {j : SSet.Edge y y'}, InfinityCat.IsInvertibleEdge i → InfinityCat.IsInvertibleEdge j →
      HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) e'.toTruncated =
        HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) i.toTruncated ≫
          HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) e.toTruncated ≫
            HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) j.toTruncated →
      P e.edge → P e'.edge)
    {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj C) x ≅ HomotopyCategory.mk x')
    (b : HomotopyCategory.mk (V := (SSet.truncation 2).obj C) y ≅ HomotopyCategory.mk y')
    (h : HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) e.toTruncated ≫ b.hom =
      a.hom ≫ HomotopyCategory.homMk e'.toTruncated) :
    P e.edge ↔ P e'.edge := by
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq a.hom
  obtain ⟨i', hi'⟩ := TwoCells.exists_homMk_eq a.inv
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq b.hom
  obtain ⟨j', hj'⟩ := TwoCells.exists_homMk_eq b.inv
  have inv : ∀ {p q : C _⦋0⦌} (g : SSet.Edge p q) 
      {f : HomotopyCategory.mk (V := (SSet.truncation 2).obj C) p ⟶ HomotopyCategory.mk q},
      HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) g.toTruncated = f → IsIso f →
        InfinityCat.IsInvertibleEdge g := fun {p q} g {f} hg hf =>
    (isInvertibleEdge_iff_isIso_class g).2 (by rw [hg]; exact hf)
  refine ⟨hP (inv i' hi' inferInstance) (inv j hj inferInstance) ?_,
    hP (inv i hi inferInstance) (inv j' hj' inferInstance) ?_⟩
  · rw [hi', hj, h, Iso.inv_hom_id_assoc]
  · rw [hi, hj', ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of dg algebras of the edge of a map. -/
theorem simplexMap_edgeOfHom {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) :
    simplexMap ((edgeOfHom X Y (homOfMap φ)).edge : (DGAlgebra k).obj (op ⦋1⦌))
      (Fin.zero_le (1 : Fin 2)) = φ :=
  simplexMap_algebraEdge φ

variable [Algebra ℚ k]

variable {A B : (animatedAlgebras k) _⦋0⦌} (f : SSet.Edge A B) {X Y : (semifreeAlgebras k).Obj}
  (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) A ≅
    modelled X)
  (b : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) B ≅
    modelled Y)
  (φ : X.1 ⟶ Y.1)
  (h : HomotopyCategory.homMk f.toTruncated ≫ b.hom = a.hom ≫ modelledMap φ)

include h

/-- **A map with a model is étale exactly when the model is.** -/
theorem isEtale_iff_of_modelledMap :
    animatedAlgebras.IsEtale f.edge ↔ IsFlatMap φ ∧ (homologyZeroMap φ).Etale := by
  have := animatedAlgebras.quasicategory k
  let σ : (DGAlgebra k).obj (op ⦋1⦌) := (edgeOfHom X Y (homOfMap φ)).edge
  refine (iff_of_homMk_comm animatedAlgebras.IsEtale
    (fun hi hj e he => he.of_homMk_eq hi hj e)
    (e' := (edgeOfHom X Y (homOfMap φ)).map (toAnimated k)) a b h).trans
    ((isEtale_toAnimated_iff σ).trans ?_)
  rw [show simplexMap σ (Fin.zero_le (1 : Fin 2)) = φ from simplexMap_edgeOfHom φ]
  rfl

/-- **A map with a model is faithfully flat exactly when the model is.** -/
theorem isFaithfullyFlat_iff_of_modelledMap :
    animatedAlgebras.IsFaithfullyFlat f.edge ↔ IsFaithfullyFlatMap φ := by
  have := animatedAlgebras.quasicategory k
  let σ : (DGAlgebra k).obj (op ⦋1⦌) := (edgeOfHom X Y (homOfMap φ)).edge
  refine (iff_of_homMk_comm animatedAlgebras.IsFaithfullyFlat
    (fun hi hj e he => he.of_homMk_eq hi hj e)
    (e' := (edgeOfHom X Y (homOfMap φ)).map (toAnimated k)) a b h).trans
    ((isFaithfullyFlat_toAnimated_iff σ).trans ?_)
  rw [show simplexMap σ (Fin.zero_le (1 : Fin 2)) = φ from simplexMap_edgeOfHom φ]
  rfl

omit h

/-- **Coproduct with a fixed algebra keeps étale faithfully flat maps.** -/
theorem isEtale_and_isFaithfullyFlat_translation (hE : InfinityCat.IsEquivalence (toAnimated k))
    (s : (animatedAlgebras k) _⦋0⦌)
    (τ : animatedAlgebras k ⟶ pointTriples s (Over.mk (𝟙 (animatedAlgebras k))))
    (hτ : τ ≫ pointTriples.base s (Over.mk (𝟙 _)) = 𝟙 _)
    (hinit : ∀ a, IsInitialOver (pointTriples.base s (Over.mk (𝟙 _))) (τ.app _ a))
    (he : animatedAlgebras.IsEtale f.edge) (hff : animatedAlgebras.IsFaithfullyFlat f.edge) :
    animatedAlgebras.IsEtale (f.map (τ ≫ pointTriples.hom s (Over.mk (𝟙 _)))).edge ∧
      animatedAlgebras.IsFaithfullyFlat
        (f.map (τ ≫ pointTriples.hom s (Over.mk (𝟙 _)))).edge := by
  let E := f.map τ
  have hp : (E.map (pointTriples.point s)).edge = f.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) f.edge
  obtain ⟨Q, ⟨q⟩⟩ := exists_model hE s
  obtain ⟨R, ⟨r⟩⟩ := exists_model hE ((pointTriples.point s).app _ (τ.app _ A))
  obtain ⟨R', ⟨r'⟩⟩ := exists_model hE ((pointTriples.point s).app _ (τ.app _ B))
  obtain ⟨ψ, hψ⟩ := exists_modelledMap_eq hE
    (r.inv ≫ HomotopyCategory.homMk (E.map (pointTriples.point s)).toTruncated ≫ r'.hom)
  have hψ' : HomotopyCategory.homMk (E.map (pointTriples.point s)).toTruncated ≫ r'.hom =
      r.hom ≫ modelledMap ψ := by rw [hψ, Iso.hom_inv_id_assoc]
  obtain ⟨θ, hθ, hθl⟩ := exists_iso_tensor hE q (hinit A) r
  obtain ⟨θ', hθ', hθl'⟩ := exists_iso_tensor hE q (hinit B) r'
  have hn := iso_tensor_natural q (hinit A) E ψ hψ' hθ hθl hθ' hθl'
  rw [← hp] at he hff
  obtain ⟨hflat, het⟩ := (isEtale_iff_of_modelledMap _ r r' ψ hψ').1 he
  have hff' := (isFaithfullyFlat_iff_of_modelledMap _ r r' ψ hψ').1 hff
  exact ⟨(isEtale_iff_of_modelledMap (E.map (pointTriples.hom s (Over.mk (𝟙 _)))) θ θ' _ hn).2
      ⟨isFlatMap_tensor ψ Q.2 hflat, etale_homologyZeroMap_tensor ψ Q.2 hflat het⟩,
    (isFaithfullyFlat_iff_of_modelledMap (E.map (pointTriples.hom s (Over.mk (𝟙 _)))) θ θ' _ hn).2
      ⟨faithfullyFlat_homologyZeroMap_tensor ψ Q.2 hflat hff'.1,
        (isFlatMap_tensor ψ Q.2 hflat).2⟩⟩

end DerivedGeometry

end
