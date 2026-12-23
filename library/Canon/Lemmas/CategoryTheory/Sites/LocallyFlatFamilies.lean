import Canon.Lemmas.CategoryTheory.Sites.LocallyFlat
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Global sections and functors that are flat locally

Let `G` be a locally flat functor to a site. The global sections of a sheaf on this site are the
compatible families of sections over the values of `G`.
-/

universe w v v' u u'

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E] {T : GrothendieckTopology E}
  {G : C ⥤ E}

/-- A fully faithful functor to a site is locally flat, if its values cover the site. -/
instance [G.Full] [G.Faithful] [G.IsCoverDense T] : IsLocallyFlat T G where
  generate_mem Y := T.superset_covering (by
    rintro Z _ ⟨⟨c, a, b, rfl⟩⟩
    have : IsCofiltered (StructuredArrow (G.obj c) G) :=
      have := (StructuredArrow.mkIdInitial (T := G) (Y := c)).hasInitial
      IsCofiltered.of_hasInitial _
    exact ⟨G.obj c, a, b, this, rfl⟩) (Functor.IsCoverDense.is_cover Y)

/-- The global sections of a sheaf are the compatible families of sections over the values of a
locally flat functor. -/
theorem IsLocallyFlat.existsUnique_family [IsLocallyFlat T G] {K : Eᵒᵖ ⥤ Type w}
    (hK : Presieve.IsSheaf T K) {t : ∀ c, K.obj (op (G.obj c))}
    (ht : ∀ {c d : C} (f : c ⟶ d), K.map (G.map f).op (t d) = t c) :
    ∃! s : ∀ Y, K.obj (op Y), (∀ {Y Z : E} (f : Y ⟶ Z), K.map f.op (s Z) = s Y) ∧
      ∀ c, s (G.obj c) = t c := by
  have hm {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) (y : K.obj (op Z)) :
      K.map f.op (K.map g.op y) = K.map (f ≫ g).op y := by
    rw [op_comp, Functor.map_comp_apply]
  have key {Z : E} (hZ : IsCofiltered (StructuredArrow Z G)) {c d : C} (a : Z ⟶ G.obj c)
      (b : Z ⟶ G.obj d) : K.map a.op (t c) = K.map b.op (t d) := by
    obtain ⟨W, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs (StructuredArrow.mk a)
      (StructuredArrow.mk b)
    have hf : W.hom ≫ G.map f.right = a := StructuredArrow.w f
    have hg : W.hom ≫ G.map g.right = b := StructuredArrow.w g
    rw [← hf, ← hg, ← hm, ← hm]
    exact congrArg (K.map W.hom.op) ((ht f.right).trans (ht g.right).symm)
  let P (Y : E) (y : K.obj (op Y)) : Prop := ∀ (Z : E) (f : Z ⟶ Y) (c : C) (a : Z ⟶ G.obj c),
    IsCofiltered (StructuredArrow Z G) → K.map f.op y = K.map a.op (t c)
  have hP {Y : E} {y y' : K.obj (op Y)} (hy : P Y y) (hy' : P Y y') : y = y' := by
    refine (hK.isSeparated _ (generate_mem (G := G) Y)).ext ?_
    rintro Z' _ ⟨Z, b, f, hZ, rfl⟩
    obtain ⟨A⟩ := hZ.nonempty
    rw [← hm, ← hm, hy Z f _ A.hom hZ, hy' Z f _ A.hom hZ]
  have hP' (Y : E) : ∃ y, P Y y := by
    let R : Presieve Y := fun Z _ ↦ IsCofiltered (StructuredArrow Z G)
    let A {Z : E} (hZ : IsCofiltered (StructuredArrow Z G)) : StructuredArrow Z G :=
      hZ.nonempty.some
    let x : Presieve.FamilyOfElements K R := fun Z f hZ ↦ K.map (A hZ).hom.op (t _)
    obtain ⟨y, hy, -⟩ := (Presieve.isSheafFor_iff_generate R).2 (hK _ (generate_mem (G := G) Y)) x
      fun Y₁ Y₂ W g₁ g₂ f₁ f₂ h₁ h₂ _ ↦ hP
        (fun Z f c a hZ ↦ by rw [hm, hm]; exact key hZ _ _)
        (fun Z f c a hZ ↦ by rw [hm, hm]; exact key hZ _ _)
    exact ⟨y, fun Z f c a hZ ↦ (hy f hZ).trans (key hZ _ _)⟩
  choose s hs using hP'
  refine ⟨s, ⟨fun {Y Z} f ↦ hP (fun Z' g c a hZ ↦ ?_) (hs Y), fun c ↦
    hP (hs _) fun Z f d a hZ ↦ key hZ f a⟩, fun s' hs' ↦ funext fun Y ↦
      hP (fun Z f c a _ ↦ ?_) (hs Y)⟩
  · rw [hm]
    exact hs Z Z' _ c a hZ
  · rw [hs'.1, ← hs'.2, hs'.1]

end CategoryTheory.GrothendieckTopology
