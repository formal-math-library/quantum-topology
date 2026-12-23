import Canon.Lemmas.CategoryTheory.Sites.LocallyFlat

/-!
# Presheaves that come locally from a subcategory

Let `G : C ⥤ E` be a locally flat functor to a site. If the sections of a presheaf on `E` come
locally from sections on `C`, then the maps from the presheaf to a sheaf are the maps between the
restrictions to `C`.

## Main results

* `CategoryTheory.GrothendieckTopology.bijective_whiskerLeft_op`
* `CategoryTheory.representablyFlat_post`: flat functors to the objects over a given object.
-/

universe w v v' u u'

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {X : D} (G : C ⥤ Over X)
  [RepresentablyFlat G] (c : C)

/-- A flat functor to the objects over `X` is flat over every object. -/
theorem representablyFlat_post : RepresentablyFlat (Over.post (X := c) (G ⋙ Over.forget X)) where
  cofiltered Y := by
    let H := Over.post (X := c) (G ⋙ Over.forget X)
    let Y' : Over X := Over.mk (Y.hom ≫ (G.obj c).hom)
    let y : StructuredArrow Y' G := StructuredArrow.mk (Y := c) (Over.homMk Y.hom)
    let t (A : StructuredArrow Y H) : StructuredArrow Y' G :=
      StructuredArrow.mk (Y := A.right.left) (Over.homMk A.hom.left
        ((congrArg (A.hom.left ≫ ·) (Over.w (G.map A.right.hom))).symm.trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (G.obj c).hom) (Over.w A.hom)))))
    let s (A : StructuredArrow Y H) : t A ⟶ y := StructuredArrow.homMk A.right.hom
      (Over.OverMorphism.ext (Over.w A.hom))
    let m {A B : StructuredArrow Y H} (f : A ⟶ B) : t A ⟶ t B :=
      StructuredArrow.homMk f.right.left
        (Over.OverMorphism.ext (congrArg (·.left) (StructuredArrow.w f)))
    have ht {W : StructuredArrow Y' G} {A : StructuredArrow Y H} (a : W ⟶ t A) :
        W.hom.left ≫ (G.map a.right).left = A.hom.left := congrArg (·.left) (StructuredArrow.w a)
    have ht' {W : StructuredArrow Y' G} {A : StructuredArrow Y H} (a : W ⟶ t A) :
        W.hom.left ≫ (G.map (a.right ≫ A.right.hom)).left = Y.hom :=
      (congrArg (fun f ↦ W.hom.left ≫ f.left) (G.map_comp a.right A.right.hom)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ (G.map A.right.hom).left) (ht a)).trans (Over.w A.hom)
    have : Nonempty (StructuredArrow Y H) :=
      ⟨StructuredArrow.mk (Y := Over.mk (𝟙 c)) (Over.homMk Y.hom
        ((congrArg (fun f ↦ Y.hom ≫ f.left) (G.map_id c)).trans (Category.comp_id Y.hom)))⟩
    suffices IsCofilteredOrEmpty (StructuredArrow Y H) by constructor
    refine ⟨fun A B ↦ ?_, fun A B f g ↦ ?_⟩
    · obtain ⟨W, a, b, e⟩ := IsCofiltered.cospan (s A) (s B)
      have e' : a.right ≫ A.right.hom = b.right ≫ B.right.hom := congrArg (·.right) e
      exact ⟨StructuredArrow.mk (Y := Over.mk (a.right ≫ A.right.hom))
        (Over.homMk W.hom.left (ht' a)),
        StructuredArrow.homMk (Over.homMk a.right rfl) (Over.OverMorphism.ext (ht a)),
        StructuredArrow.homMk (Over.homMk b.right e'.symm) (Over.OverMorphism.ext (ht b)), trivial⟩
    · obtain ⟨W, a, e⟩ := IsCofilteredOrEmpty.cone_maps (m f) (m g)
      exact ⟨StructuredArrow.mk (Y := Over.mk (a.right ≫ A.right.hom))
        (Over.homMk W.hom.left (ht' a)),
        StructuredArrow.homMk (Over.homMk a.right rfl) (Over.OverMorphism.ext (ht a)),
        StructuredArrow.ext _ _ (Over.OverMorphism.ext (congrArg (·.right) e))⟩

end

namespace GrothendieckTopology

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C] {E : Type u'} [Category.{v'} E]
  [LocallySmall.{w} E] (G : C ⥤ E) {R : Type w} [Ring R] {T : GrothendieckTopology E}
  [IsLocallyFlat T G] [T.WEqualsLocallyBijective (ModuleCat.{w} R)] {A : Eᵒᵖ ⥤ ModuleCat.{w} R}

/-- Let the sections of a presheaf `A` come locally from sections on a subcategory, which vanish
locally on the subcategory if they vanish. Then the maps from `A` to a sheaf are the maps between
the restrictions to the subcategory. -/
theorem bijective_whiskerLeft_op
    (h₁ : ∀ (Y : E) (s : A.obj (op Y)), ∃ S ∈ T Y, ∀ ⦃Y' : E⦄ (a : Y' ⟶ Y), S a →
      ∃ (U : C) (g : Y' ⟶ G.obj U) (t : A.obj (op (G.obj U))), A.map a.op s = A.map g.op t)
    (h₂ : ∀ (U : C) (t : A.obj (op (G.obj U))) (Y : E) (g : Y ⟶ G.obj U), A.map g.op t = 0 →
      ∃ S ∈ T Y, ∀ ⦃Y' : E⦄ (a : Y' ⟶ Y), S a → ∃ (U' : C) (f : U' ⟶ U) (g' : Y' ⟶ G.obj U'),
        a ≫ g = g' ≫ G.map f ∧ A.map (G.map f).op t = 0)
    {L : Eᵒᵖ ⥤ ModuleCat.{w} R} (hL : Presheaf.IsSheaf T L) :
    Function.Bijective fun β : A ⟶ L ↦ Functor.whiskerLeft G.op β := by
  have := hasPointwiseLeftKanExtension_op G (G.op ⋙ A)
  let P := G.op.leftKanExtension (G.op ⋙ A)
  let η : G.op ⋙ A ⟶ G.op ⋙ P := G.op.leftKanExtensionUnit (G.op ⋙ A)
  let c : P ⟶ A := P.descOfIsLeftKanExtension η A (𝟙 _)
  have hc : η ≫ Functor.whiskerLeft G.op c = 𝟙 _ := P.descOfIsLeftKanExtension_fac η A (𝟙 _)
  have hc' {U : C} {Y : E} (a : Y ⟶ G.obj U) (t : A.obj (op (G.obj U))) :
      c.app (op Y) (P.map a.op (η.app (op U) t)) = A.map a.op t :=
    congr($(c.naturality a.op) (η.app (op U) t)).trans (congrArg (A.map a.op) congr(($hc).app _ t))
  have hη {U V : C} (f : U ⟶ V) (t : A.obj (op (G.obj V))) :
      P.map (G.map f).op (η.app (op V) t) = η.app (op U) (A.map (G.map f).op t) :=
    congr($(η.naturality f.op) t).symm
  have hW : T.W c := by
    refine (T.W_iff_isLocallyBijective c).2 ⟨⟨fun {Y} x y h ↦ ?_⟩, ⟨fun {Y} s ↦ ?_⟩⟩
    · refine IsLocallyFlat.mem G fun Z b _ ↦ ?_
      obtain ⟨U, a, t, ht⟩ := exists_map_unit_eq G η (P.map b.op (x - y))
      have h₀ : A.map a.op t = 0 := by
        rw [← hc', ht]
        refine (congr($(c.naturality b.op) (x - y))).trans ?_
        exact (congrArg (A.map b.op) ((map_sub _ x y).trans (sub_eq_zero.2 h))).trans (map_zero _)
      obtain ⟨S, hS, h'⟩ := h₂ _ t _ a h₀
      refine T.superset_covering (fun Z' r hr ↦ ?_) hS
      obtain ⟨U', k, g, hk, hd⟩ := h' r hr
      have h₃ : P.map (r ≫ b).op (x - y) = 0 := by
        rw [op_comp, Functor.map_comp_apply, ← ht, ← Functor.map_comp_apply, ← op_comp, hk, op_comp,
          Functor.map_comp_apply, hη, hd, map_zero, map_zero]
      rwa [map_sub, sub_eq_zero] at h₃
    · obtain ⟨S, hS, h⟩ := h₁ _ s
      refine T.superset_covering (fun Y' a ha ↦ ?_) hS
      obtain ⟨U, g, t, h⟩ := h a ha
      exact ⟨P.map g.op (η.app (op U) t), (hc' g t).trans h.symm⟩
  have e : (fun β : A ⟶ L ↦ Functor.whiskerLeft G.op β) =
      P.homEquivOfIsLeftKanExtension η L ∘ fun β ↦ c ≫ β := by
    funext β
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ Functor.whiskerLeft G.op β) hc.symm)
  rw [e]
  exact (Equiv.bijective _).comp (hW L hL)

end GrothendieckTopology

end CategoryTheory
