/-
Represented displayed categories move by Kelly products.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedEdges
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringFolds
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FoldKelly
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyEquiv

/-!
# Represented displayed categories and Kelly products

When the 1-morphisms over finite pointed sets are families of 1-morphisms between 2-vector spaces,
moving the 1-morphisms out of the unit along a map to `⟨1⟩` is a Kelly product.

## Main definitions

* `FurtherProofs.CatC.Skeleton.fibEquivalence`: objects are 1-morphisms from the unit.

## Main results

* `FurtherProofs.CatC.Skeleton.nonempty_pushFunctor_iso`: moving objects along maps of finite
  pointed sets is taking images.
* `FurtherProofs.CatC.Skeleton.exists_isKelly_represented`: objects move by Kelly products.
-/

open CategoryTheory HigherCat

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k l : SegalGamma}

/-- Scalars act on a string through a degenerate triangle. -/
theorem StringBicat.scalar_eq {e y : StringBicat Q m} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]
    (u : e ⟶ y) (z : ℂ) : scalar u z = actLeft u.source (z • 𝟙 (𝟙 e)) := by
  have key (V : Triangle (CatC.one.obj e) u.val u.val)
      (T : Triangle (CatC.one.obj e) u.val (comp (one e) u).val)
      (s : CatC.one.obj e ⟶ CatC.one.obj e) :
      V.map T (𝟙 _) (𝟙 _) ≫ T.map T s (𝟙 _) ≫ T.map V (𝟙 _) (𝟙 _) = V.map V s (𝟙 _) := by
    simp [Triangle.map_comp]
  exact key (Triangle.left u.source) (triangle (one e) u) (z • 𝟙 (𝟙 e))

namespace Skeleton

/-- The image of a vertex as an object of the bicategory of strings. -/
abbrev image {P : Type} [Preorder P] (x : Skeleton Q m P) (i : P) (r : m ⟶ k) : StringBicat Q k :=
  StringBicat.of ((Images.push r).obj (x.pt i))

variable {P : Type} [Preorder P] (x : Skeleton Q m P) (b : ∀ k, Simplices Q 0 k)
  (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))

/-- The objects over `i` and `r` are the 1-morphisms from the unit. -/
def fibEquivalence (i : P) (r : m ⟶ k) : (x.represented b sc).Fib i r ≌
    (StringBicat.of (b k) ⟶ x.image i r) :=
  (x.homFunctor b sc i r).asEquivalence.symm

/-- Moving objects along a map of finite pointed sets is taking images. -/
theorem nonempty_pushFunctor_iso
    (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l) {i : P} {r : m ⟶ k}
    {g : k ⟶ l} (F : (x.represented b sc).PushFunctor (le_refl i) r g) :
    Nonempty (F.functor ⋙ (x.fibEquivalence b sc i (r ≫ g)).functor ≅
      (x.fibEquivalence b sc i r).functor ⋙ (StringBicat.pushFunctor g).functor (hb g)
        (show (Images.push g).obj (x.image i r) = x.image i (r ≫ g) from rfl)) := by
  let S := x.homFunctor b sc i r
  let p : (StringBicat.of (b k) ⟶ x.image i r) ⥤ (StringBicat.of (b l) ⟶ x.image i (r ≫ g)) :=
    (StringBicat.pushFunctor g).functor (hb g) rfl
  let A := p ⋙ x.homFunctor b sc i (r ≫ g)
  obtain ⟨κ, -⟩ := Displayed.exists_iso_of_isCocart (h := le_refl i) (g := g) (S := S)
    (A := S ⋙ F.functor) (B := A) (a := fun u => F.arrow _)
    (b := fun u => ofMap (u := S.obj u) (w := A.obj u) (𝟙 _)) (fun u => F.isCocart _)
    (fun u => isCocart_ofMap _ (IsIso.id _)) (fun {u v} φ => F.naturality _) (fun {u v} φ => by
      refine (ofMap_comp_ofMap (g := 𝟙 k) (g' := g) (u := S.obj u) (w := S.obj v) (z := A.obj v) φ
        (𝟙 _)).trans (Eq.trans (congrArg ofMap ?_) (ofMap_comp_ofMap (g := g) (g' := 𝟙 l)
          (u := S.obj u) (w := A.obj u) (z := A.obj v) (𝟙 _) ((Images.push g).map φ)).symm)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let e := x.fibEquivalence b sc i r
  let e' := x.fibEquivalence b sc i (r ≫ g)
  exact ⟨Functor.isoWhiskerRight e.unitIso (F.functor ⋙ e'.functor) ≪≫
    Functor.isoWhiskerLeft e.functor (Functor.isoWhiskerRight κ e'.functor ≪≫
      Functor.isoWhiskerLeft p e'.counitIso)⟩

/-- The categories of 1-morphisms from the unit to the images of an object over `⟨m⟩` are linear,
and moving them along a map to `⟨1⟩` is a Kelly product. -/
theorem exists_isKelly_represented [HasEdgeFamilies Q] {b : ∀ k, StringBicat Q k}
    (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l)
    [Preadditive (b (1 : ℕ) ⟶ b (1 : ℕ))] [Linear ℂ (b (1 : ℕ) ⟶ b (1 : ℕ))]
    (hC : IsTwoVect (b (1 : ℕ))) {m : SegalGamma} (x : Skeleton Q m (Fin 1))
    {V : Displayed m (Fin 1)} (hV : V = x.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))) :
    ∃ (_ : ∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r))
      (_ : ∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)),
      (∀ {r : m ⟶ (1 : ℕ)} (x : V.Fib 0 r) (z : ℂ), z • 𝟙 x = V.scal x z) ∧
        ∀ {k : SegalGamma} (r : m ⟶ k) (g : k ⟶ (1 : ℕ)),
          ∃ (π : ∀ j : Fin k, V.PushFunctor (le_refl 0) r (SegalGamma.segalMorphism k j))
            (γ : V.PushFunctor (le_refl 0) r g)
            (q : (∀ j : Fin k, V.Fib 0 (r ≫ SegalGamma.segalMorphism k j)) ⥤ V.Fib 0 (r ≫ g)),
            Nonempty (Functor.pi' (fun j => (π j).functor) ⋙ q ≅ γ.functor) ∧
              IsKelly {j | g.hom.toFun j.succ ≠ 0} q := by
  subst hV
  let sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))) := fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))
  let F {k : SegalGamma} (r : m ⟶ k) := x.fibEquivalence b sc 0 r
  choose iP iL hs _ _ using fun r : m ⟶ (1 : ℕ) => hC.exists_linear (x.image 0 r)
  choose jP jL _ _ using fun r : m ⟶ (1 : ℕ) => exists_linear (F r).functor
  refine ⟨jP, jL, fun {r} u z => ?_, fun {k} r g => ?_⟩
  · let v : b (1 : ℕ) ⟶ x.image 0 r := ⟨u.1, u.2.1, u.2.2⟩
    have h : (x.represented b sc).scal u z = (F r).inverse.map (z • 𝟙 v) :=
      congrArg (x.homFunctor b sc 0 r).map ((StringBicat.scalar_eq v z).symm.trans (hs r v z).symm)
    refine Eq.trans ?_ h.symm
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  · let s := SegalGamma.segalMorphism k
    obtain ⟨q, ⟨e⟩, hq⟩ := (StringBicat.isFold hb g).exists_isKelly hC (y := x.image 0 r)
      (y₁ := fun j => x.image 0 (r ≫ s j)) (y' := x.image 0 (r ≫ g))
      (fun _ => rfl) rfl (fun j => hs _) (hs _)
    have π {l : SegalGamma} (g : k ⟶ l) : Nonempty
        ((x.represented b sc).PushFunctor (le_refl 0) r g) :=
      Displayed.nonempty_pushFunctor fun u =>
        ⟨x.imageOb sc hb g u, ofMap (𝟙 _), isCocart_ofMap _ (IsIso.id _)⟩
    have i₁ : Functor.pi' (fun j => (π (s j)).some.functor) ⋙
        Functor.pi (fun j => (F (r ≫ s j)).functor) ≅ (F r).functor ⋙ Functor.pi' fun j =>
          (StringBicat.pushFunctor (s j)).functor (hb _) rfl :=
      NatIso.pi' fun j => (x.nonempty_pushFunctor_iso b sc hb (π (s j)).some).some
    obtain ⟨i₂⟩ := x.nonempty_pushFunctor_iso b sc hb (π g).some
    refine ⟨fun j => (π (s j)).some, (π g).some, _, ⟨?_⟩,
      hq.of_isEquivalence (fun j => (F (r ≫ s j)).functor) (F (r ≫ g)).functor⟩
    exact Functor.isoWhiskerRight i₁ (q ⋙ (F (r ≫ g)).functor.inv) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (F r).functor e ≪≫ i₂.symm)
        (F (r ≫ g)).functor.inv ≪≫
      Functor.isoWhiskerLeft (π g).some.functor (F (r ≫ g)).functor.asEquivalence.unitIso.symm

end Skeleton

end FurtherProofs.CatC

end
