import Canon.Lemmas.Checks.InfinityCat.SemiInertArrows
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows
import Canon.Lemmas.SSet.ArrowTriangle

/-!
# Arrows of elements over a natural transformation

Let `α : G ⟶ G₀` be a transformation of functors `J ⥤ R`, such as the projections `A ⊕ N ⟶ A` of
the square-zero extensions of rings, and `F` a functor from `R` to sets.  An arrow of the nerve of
the elements of `F` that lies over an arrow of `α` is given by its source, an element of a set
`F(A ⊕ N)`.

## Main definitions and results

* `ComplementaryLemmas.ElementArrows.ofElements`, `isIso_ofElements`: arrows over `α` are elements.
* `ComplementaryLemmas.ElementArrows.ofElements_target`: the target of the arrow is the image.
-/

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat SSet.ArrowVertex

namespace ComplementaryLemmas.ElementArrows

/-- A simplex of a pullback is determined by its components. -/
theorem pullback_ext {A B C : SSet.{1}} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ}
    {a b : (pullback f g) _⦋n⦌} (h : (pullback.fst f g).app _ a = (pullback.fst f g).app _ b)
    (h' : (pullback.snd f g).app _ a = (pullback.snd f g).app _ b) : a = b :=
  yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h])
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h']))

/-- The map of nerves on objects. -/
theorem nerveMap_app_zero {E B : Type 1} [Category.{0} E] [Category.{0} B] (P : E ⥤ B) (x : E) :
    (nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm x) = (nerveEquiv.symm (P.obj x) : nerve B _⦋0⦌) :=
  ComposableArrows.ext₀ rfl

variable {J R : Type 1} [Category.{0} J] [Category.{0} R] {G G₀ : J ⥤ R} (α : G ⟶ G₀)
  (F : R ⥤ Type)

/-- Currying in the first variable is natural in the second. -/
theorem curry_comp_swap {A B : SSet.{1}} (f : A ⟶ B) {C : SSet.{1}} (h : B ⊗ Δ[1] ⟶ C) :
    f ≫ MonoidalClosed.curry (lift (snd Δ[1] B) (fst Δ[1] B) ≫ h) =
      MonoidalClosed.curry (lift (snd Δ[1] A) (fst Δ[1] A) ≫ f ▷ Δ[1] ≫ h) := by
  rw [← MonoidalClosed.curry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 2

/-- The arrows of `R` given by a natural transformation. -/
abbrev arrows : J ⥤ Arrow R where
  obj N := Arrow.mk (α.app N)
  map φ := Arrow.homMk (G.map φ) (G₀.map φ)

/-- On nerves, the arrows of `α` are given by the homotopy of `α`. -/
theorem nerveMap_arrows : nerveMap (arrows α) ≫ (Checks.SemiInertArrows.arrowIso R).hom =
    transformationArrow α := by
  change nerveMap (arrows α) ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _
  rw [curry_comp_swap, nerveMap_whiskerRight_nerveHomotopy]
  rfl

/-- The identification of the arrows of a nerve with the nerve of the arrows is natural. -/
theorem arrowIso_naturality {E : Type 1} [Category.{0} E] (P : E ⥤ R) :
    (Checks.SemiInertArrows.arrowIso E).hom ≫ (ihom Δ[1]).map (nerveMap P) =
      nerveMap P.mapArrow ≫ (Checks.SemiInertArrows.arrowIso R).hom := by
  change MonoidalClosed.curry _ ≫ _ = _ ≫ MonoidalClosed.curry _
  rw [curry_comp_swap, ← MonoidalClosed.curry_natural_right, Category.assoc,
    nerveHomotopy_whiskerRight, nerveMap_whiskerRight_nerveHomotopy]
  rfl

/-- The elements of `F` at the values of `G`. -/
abbrev value (G : J ⥤ R) : (G ⋙ F).Elements ⥤ F.Elements where
  obj x := F.elementsMk (G.obj x.1) x.2
  map φ := CategoryOfElements.homMk _ _ (G.map φ.1) φ.2

/-- An element of `F(A ⊕ N)` and its image in `F(A)`, as an arrow. -/
abbrev toArrow : (G ⋙ F).Elements ⥤ Arrow F.Elements where
  obj x := Arrow.mk (CategoryOfElements.homMk (F.elementsMk (G.obj x.1) x.2)
    (F.elementsMk (G₀.obj x.1) (F.map (α.app x.1) x.2)) (α.app x.1) rfl)
  map φ := Arrow.homMk ((value F G).map φ)
    ((NatTrans.mapElements (Functor.whiskerRight α F) ⋙ value F G₀).map φ)
    (Subtype.ext (α.naturality φ.1))
  map_id _ := Arrow.hom_ext _ _ (Subtype.ext (G.map_id _)) (Subtype.ext (G₀.map_id _))
  map_comp _ _ := Arrow.hom_ext _ _ (Subtype.ext (G.map_comp _ _)) (Subtype.ext (G₀.map_comp _ _))

/-- The arrows of elements over `α`, as a simplicial set. -/
abbrev arrowsOver : SSet.{1} :=
  pullback (transformationArrow α) ((ihom Δ[1]).map (nerveMap (CategoryOfElements.π F)))

/-- The arrow from an element of `F(A ⊕ N)` to its image in `F(A)`. -/
def ofElements : nerve (G ⋙ F).Elements ⟶ arrowsOver α F :=
  pullback.lift (nerveMap (CategoryOfElements.π (G ⋙ F)))
    (nerveMap (toArrow α F) ≫ (Checks.SemiInertArrows.arrowIso F.Elements).hom) (by
      rw [Category.assoc, arrowIso_naturality, ← nerveMap_arrows]
      rfl)

/-- The arrow of an element of `F(A ⊕ N)` lies over `A ⊕ N ⟶ A`. -/
theorem ofElements_fst : ofElements α F ≫ pullback.fst _ _ =
    nerveMap (CategoryOfElements.π (G ⋙ F)) :=
  pullback.lift_fst _ _ _

/-- The arrow of an element of `F(A ⊕ N)` is the one to its image in `F(A)`. -/
theorem ofElements_snd : ofElements α F ≫ pullback.snd _ _ =
    nerveMap (toArrow α F) ≫ (Checks.SemiInertArrows.arrowIso F.Elements).hom :=
  pullback.lift_snd _ _ _

/-- `ofElements_fst` on simplices. -/
theorem ofElements_fst_app (n : SimplexCategoryᵒᵖ) (s : (nerve (G ⋙ F).Elements).obj n) :
    (pullback.fst (transformationArrow α) ((ihom Δ[1]).map (nerveMap (CategoryOfElements.π F)))).app
      n ((ofElements α F).app n s) = (nerveMap (CategoryOfElements.π (G ⋙ F))).app n s :=
  congrArg (fun f => f.app n s) (ofElements_fst α F)

/-- `ofElements_snd` on simplices. -/
theorem ofElements_snd_app (n : SimplexCategoryᵒᵖ) (s : (nerve (G ⋙ F).Elements).obj n) :
    (pullback.snd (transformationArrow α) ((ihom Δ[1]).map (nerveMap (CategoryOfElements.π F)))).app
      n ((ofElements α F).app n s) = (Checks.SemiInertArrows.arrowIso F.Elements).hom.app n
        ((nerveMap (toArrow α F)).app n s) :=
  congrArg (fun f => f.app n s) (ofElements_snd α F)

/-- The target of the arrow of an element of `F(A ⊕ N)` is its image in `F(A)`. -/
theorem ofElements_target : ofElements α F ≫ pullback.snd _ _ ≫
    evalAt _ (stdSimplex.obj₀Equiv.symm 1) = nerveMap (toArrow α F ⋙ Arrow.rightFunc) := by
  rw [← Category.assoc, ofElements_snd, Category.assoc]
  exact congrArg (nerveMap (toArrow α F) ≫ ·) (transformationArrow_arrowEnd_one Arrow.leftToRight)

variable {α F} in
/-- Chains of arrows of elements are equal if their images and their first elements are. -/
theorem arrowChain_ext {n : ℕ} (s t : ComposableArrows (Arrow F.Elements) n)
    (h : s ⋙ (CategoryOfElements.π F).mapArrow = t ⋙ (CategoryOfElements.π F).mapArrow)
    (h₀ : (s.obj 0).left = (t.obj 0).left) : s = t := by
  have h₁ : s ⋙ Arrow.leftFunc = t ⋙ Arrow.leftFunc :=
    elementsChain_ext _ _ (congrArg (· ⋙ Arrow.leftFunc) h) h₀
  have hobj (i) : s.obj i = t.obj i := by
    have h₂ : (CategoryOfElements.π F).mapArrow.obj (s.obj i) =
      (CategoryOfElements.π F).mapArrow.obj (t.obj i) := Functor.congr_obj h i
    have h₃ : (s.obj i).left = (t.obj i).left := Functor.congr_obj h₁ i
    generalize s.obj i = a at *
    generalize t.obj i = b at *
    obtain ⟨x, ⟨B, y⟩, ⟨f, hf⟩⟩ := a
    obtain ⟨x', ⟨B', y'⟩, ⟨f', hf'⟩⟩ := b
    obtain rfl : x = x' := h₃
    obtain rfl : B = B' := congrArg Comma.right h₂
    obtain rfl : f = f' := Arrow.mk_injective x.1 B h₂
    obtain ⟨A, x⟩ := x
    change A ⟶ B at f
    obtain rfl : F.map f x = y := hf
    obtain rfl : F.map f x = y' := hf'
    rfl
  refine CategoryTheory.Functor.ext hobj fun i j f => ?_
  have h₄ : (CategoryOfElements.π F).mapArrow.map (s.map f) =
      (CategoryOfElements.π F).mapArrow.map
        (eqToHom (hobj i) ≫ t.map f ≫ eqToHom (hobj j).symm) := by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h f
  exact Arrow.hom_ext _ _ (Subtype.ext (congrArg CommaMorphism.left h₄))
    (Subtype.ext (congrArg CommaMorphism.right h₄))

/-- The arrows of elements over `α` are the elements of the sets `F(A ⊕ N)`. -/
instance isIso_ofElements : IsIso (ofElements α F) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ => (isIso_iff_bijective _).2 ⟨fun s t h => ?_,
    fun d => ?_⟩
  · change ComposableArrows (G ⋙ F).Elements Δ.unop.len at s t
    have h₁ : s ⋙ CategoryOfElements.π (G ⋙ F) = t ⋙ CategoryOfElements.π (G ⋙ F) :=
      (ofElements_fst_app α F Δ s).symm.trans ((congrArg ((pullback.fst _ _ :
        arrowsOver α F ⟶ _).app _) h).trans (ofElements_fst_app α F Δ t))
    have h₂ : s ⋙ toArrow α F = t ⋙ toArrow α F := by
      have := congrArg ((Checks.SemiInertArrows.arrowIso F.Elements).inv.app Δ)
        ((ofElements_snd_app α F Δ s).symm.trans ((congrArg ((pullback.snd _ _ :
          arrowsOver α F ⟶ _).app _) h).trans (ofElements_snd_app α F Δ t)))
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Iso.hom_inv_id] at this
      exact this
    refine elementsChain_ext s t h₁ ?_
    have e₁ : (s.obj 0).1 = (t.obj 0).1 := Functor.congr_obj h₁ 0
    have e₂ : ((toArrow α F).obj (s.obj 0)).left = ((toArrow α F).obj (t.obj 0)).left :=
      congrArg Comma.left (Functor.congr_obj h₂ 0)
    generalize s.obj 0 = x at *
    generalize t.obj 0 = y at *
    obtain ⟨N, x⟩ := x
    obtain ⟨N', y⟩ := y
    obtain rfl : N = N' := e₁
    exact congrArg (Sigma.mk N) (eq_of_heq (Sigma.mk.inj e₂).2)
  · obtain ⟨s, hs⟩ : ∃ s, (pullback.fst _ _ : arrowsOver α F ⟶ _).app _ d = s := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, (pullback.snd _ _ : arrowsOver α F ⟶ _).app _ d =
          (Checks.SemiInertArrows.arrowIso F.Elements).hom.app _ t :=
      ⟨(Checks.SemiInertArrows.arrowIso F.Elements).inv.app _ _, by
        rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]; rfl⟩
    have h : (nerveMap (arrows α)).app _ s =
        (nerveMap (CategoryOfElements.π F).mapArrow).app _ t := by
      have hc := congrArg (fun f => f.app _ d) (pullback.condition (f := transformationArrow α)
        (g := (ihom Δ[1]).map (nerveMap (CategoryOfElements.π F))))
      simp only [NatTrans.comp_app_apply, hs, ht] at hc
      rw [← nerveMap_arrows, ← NatTrans.comp_app_apply, arrowIso_naturality,
        NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hc
      have hi := congrArg ((Checks.SemiInertArrows.arrowIso R).inv.app _) hc
      simpa only [← NatTrans.comp_app_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        using hi
    change ComposableArrows J Δ.unop.len at s
    change ComposableArrows (Arrow F.Elements) Δ.unop.len at t
    change s ⋙ arrows α = t ⋙ (CategoryOfElements.π F).mapArrow at h
    obtain ⟨y, hy⟩ : ∃ y, (t.obj 0).left = F.elementsMk (G.obj (s.obj 0)) y := by
      have e : G.obj (s.obj 0) = (t.obj 0).left.1 := congrArg Comma.left (Functor.congr_obj h 0)
      exact ⟨e ▸ (t.obj 0).left.2, Sigma.ext e.symm (eqRec_heq e.symm (t.obj 0).left.2).symm⟩
    obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := G ⋙ F) s y
    refine ⟨z, ?_⟩
    have hzt : z ⋙ toArrow α F = t := by
      refine arrowChain_ext _ _ (Eq.trans (congrArg (· ⋙ arrows α) hz) h) ?_
      exact (congrArg (value F G).obj hz₀).trans hy.symm
    obtain ⟨n⟩ := Δ
    obtain ⟨n⟩ := n
    exact pullback_ext ((ofElements_fst_app α F _ z).trans (hz.trans hs.symm))
      ((ofElements_snd_app α F _ z).trans ((congrArg _ hzt).trans ht.symm))

end ComplementaryLemmas.ElementArrows

end
