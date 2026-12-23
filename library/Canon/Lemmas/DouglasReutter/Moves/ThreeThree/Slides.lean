/-
Slides past the words of two triangles.
-/
import Canon.Lemmas.DouglasReutter.Moves.Cells
import Canon.Lemmas.DouglasReutter.Moves.ThreeThree.Whisker

/-!
# Slides past the words of two triangles

A triangle slides past the two triangles of a tetrahedron one after the other.  So two composites
along the slides of the single triangles make up one composite along the slide of their word.

* `DouglasReutter.Moves.unslide_rightWord_left`, `DouglasReutter.Moves.unslide_leftWord_right`:
  the inverse slides of words of two triangles.
* `DouglasReutter.Moves.shortGen_rightWord_left`, `DouglasReutter.Moves.shortGen_leftWord_right`:
  the composites.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {a b c d e : B} {z : List B}

omit [Bicategory.Strict B] in
/-- Composites of two pairs of inverse 2-morphisms are inverse. -/
theorem comp_comp_eq_id {X Y : B} {f g i : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ i) (β' : i ⟶ g)
    (α' : g ⟶ f) (hβ : β ≫ β' = 𝟙 g) (hα : α ≫ α' = 𝟙 f) :
    (α ≫ β) ≫ β' ≫ α' = 𝟙 f := by
  rw [Category.assoc, ← Category.assoc β, hβ, Category.id_comp, hα]

omit [Bicategory.Strict B] in
/-- The order in which two composites along slides are reassociated. -/
theorem compose_shuffle {X Y : B} {f₀ f₁ f₂ f₃ f₄ g f₅ : X ⟶ Y} (U : f₀ ⟶ f₁) (S : f₁ ⟶ f₂)
    (W : f₂ ⟶ f₃) (T : f₃ ⟶ f₄) (V : f₄ ⟶ f₅) {L : f₀ ⟶ f₃} (U' : f₀ ⟶ f₁) (S' : f₁ ⟶ f₂)
    (W' : f₂ ⟶ f₃) (T' : f₂ ⟶ g) (W'' : g ⟶ f₄) (US : f₁ ⟶ g) {R : g ⟶ f₅}
    (hL : L = U ≫ S ≫ W) (hu : U = U') (hs : S = S') (hw : W = W') (hwt : W' ≫ T = T' ≫ W'')
    (hst : S' ≫ T' = US) (hR : R = W'' ≫ V) : L ≫ T ≫ V = U' ≫ US ≫ R := by
  subst hL hu hs hw hst hR
  rw [Category.assoc, Category.assoc, Category.assoc]
  congr 2
  rw [← Category.assoc W, hwt, Category.assoc]

section Left

variable {p o₃₅ r : B} (t : M.tensorObj b c ⟶ p) (t' : M.tensorObj a p ⟶ r)
  (s : M.tensorObj d e ⟶ o₃₅)

/-- The inverse slide of a triangle past the word `[0(123)]`. -/
theorem unslide_rightWord_left :
    unslide (rightWord t t') (tri s []) =
      ((unslide (tri t' []) (tri s [])).pre ((tri t [d, e]).tensL [a]) ≫
        ((unslide (tri t []) (tri s [])).tensL [a]).post (tri t' [o₃₅]) :
        Cell (slideTarget (rightWord t t') (tri s []))
          (slideSource (rightWord t t') (tri s []))) := by
  have h₁ : slide ((tri t []).tensL [a]) (tri s []) = (slide (tri t []) (tri s [])).tensL [a] :=
    eq_of_heq (slide_tensL [a] _ _)
  have h₂ : slide (rightWord t t') (tri s []) =
      ((slide ((tri t []).tensL [a]) (tri s [])).post (tri t' [o₃₅]) ≫
        (slide (tri t' []) (tri s [])).pre ((tri t [d, e]).tensL [a]) :
        Cell (slideSource (rightWord t t') (tri s []))
          (slideTarget (rightWord t t') (tri s []))) :=
    eq_of_heq ((slide_append_left _ _ _).trans HEq.rfl)
  rw [h₁] at h₂
  refine unslide_eq_of_slide_eq _ _ h₂ (comp_comp_eq_id _ _ _ _ ?_ ?_)
  · exact (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre _)
      (slideIso (tri t' []) (tri s [])).hom_inv_id).trans (Cell.pre_id _ _))
  · exact (Cell.post_comp _ _ _).symm.trans ((congrArg (fun w => Cell.post w _)
      ((tensL_comp [a] _ _).symm.trans ((congrArg (Cell.tensL [a])
        (slideIso (tri t []) (tri s [])).hom_inv_id).trans (tensL_id _ _)))).trans
          (Cell.post_id _ _))

/-- Two composites along the slides of the single triangles make one along their word. -/
theorem shortGen_rightWord_left {A : M.Word [r, d, e] z} {F : M.Word [r, o₃₅] z}
    {C₁ : M.Word [a, p, o₃₅] z} {C : M.Word [a, b, c, o₃₅] z}
    (u : Cell A (((tri s []).tensL [r]).append F)) (w : Cell ((tri t' [o₃₅]).append F) C₁)
    (v : Cell (((tri t [o₃₅]).tensL [a]).append C₁) C) :
    ((shortGen (p := tri t' []) (q := tri s []) u w).pre ((tri t [d, e]).tensL [a]) ≫
      ((((unslide (tri t []) (tri s [])).tensL [a]).post C₁ :
        Cell (((tri t [d, e]).tensL [a]).append (((tri s []).tensL [a, p]).append C₁))
          (((tri s []).tensL [a, b, c]).append (((tri t [o₃₅]).tensL [a]).append C₁))) ≫
      v.pre ((tri s []).tensL [a, b, c])) :
      Cell (((rightWord t t').tensR [d, e]).append A) (((tri s []).tensL [a, b, c]).append C)) =
    shortGen (p := rightWord t t') (q := tri s []) u
      ((w.pre ((tri t [o₃₅]).tensL [a]) :
        Cell (((rightWord t t').tensR [o₃₅]).append F) (((tri t [o₃₅]).tensL [a]).append C₁)) ≫
        v) := by
  let P₁ := (tri t [d, e]).tensL [a]
  let U₁ := (unslide (tri t []) (tri s [])).tensL [a]
  let U₂ := unslide (tri t' []) (tri s [])
  have hU : ((U₂.pre P₁).post F :
      Cell ((slideTarget (rightWord t t') (tri s [])).append F) _) ≫
      ((U₁.post (tri t' [o₃₅])).post F) = (unslide (rightWord t t') (tri s [])).post F :=
    (Cell.post_comp _ _ _).symm.trans
      (congrArg (fun x => Cell.post x F) (unslide_rightWord_left t t' s).symm)
  have hx : (U₁.post (tri t' [o₃₅])).post F = U₁.post ((tri t' [o₃₅]).append F) :=
    eq_of_heq (Cell.post_post _ _ _)
  have hu : (U₂.post F).pre P₁ = (U₂.pre P₁).post F := eq_of_heq (Cell.pre_post _ _ _).symm
  have hw : U₁.post ((tri t' [o₃₅]).append F) ≫
      w.pre (((tri s []).tensL [a, b, c]).append ((tri t [o₃₅]).tensL [a])) =
      (w.pre (P₁.append ((tri s []).tensL [a, p])) ≫ U₁.post C₁ : _) := Cell.exchange _ _
  have hu' : (u.pre (tri t' [d, e])).pre P₁ = u.pre ((rightWord t t').tensR [d, e]) :=
    eq_of_heq (Cell.pre_pre _ _ _)
  have hw' : (w.pre ((tri s []).tensL [a, p])).pre P₁ =
      w.pre (P₁.append ((tri s []).tensL [a, p])) := eq_of_heq (Cell.pre_pre _ _ _)
  have hw'' : (w.pre ((tri t [o₃₅]).tensL [a])).pre ((tri s []).tensL [a, b, c]) =
      w.pre (((tri s []).tensL [a, b, c]).append ((tri t [o₃₅]).tensL [a])) :=
    eq_of_heq (Cell.pre_pre _ _ _)
  exact compose_shuffle _ _ _ _ _ _ _ _ _ _ _
    ((Cell.pre_comp _ _ _).trans (congrArg (fun x => Cell.pre P₁ (u.pre (tri t' [d, e])) ≫ x)
      (Cell.pre_comp _ _ _)))
    hu' (hu.trans rfl) (hw'.trans rfl) hw.symm
    ((congrArg (fun x => (U₂.pre P₁).post F ≫ x) hx.symm).trans hU)
    ((Cell.pre_comp _ _ _).trans (congrArg (fun x => x ≫ v.pre ((tri s []).tensL [a, b, c])) hw''))

end Left

omit [Bicategory.Strict B] in
/-- The order in which two composites along slides are reassociated, on the other side. -/
theorem compose_shuffle' {X Y : B} {f₀ f₁ f₂ f₃ f₄ g f₅ : X ⟶ Y} (U : f₀ ⟶ f₁) (T : f₁ ⟶ f₂)
    (W : f₂ ⟶ f₃) (S : f₃ ⟶ f₄) (V : f₄ ⟶ f₅) {R : f₂ ⟶ f₅} (W' : f₂ ⟶ f₃) (S' : f₃ ⟶ f₄)
    (V' : f₄ ⟶ f₅) (W'' : f₁ ⟶ g) (T' : g ⟶ f₃) {US : g ⟶ f₄} {L : f₀ ⟶ g}
    (hR : R = W ≫ S ≫ V) (hw : W = W') (hs : S = S') (hv : V = V') (hwt : T ≫ W' = W'' ≫ T')
    (hts : T' ≫ S' = US) (hL : L = U ≫ W'') : U ≫ T ≫ R = L ≫ US ≫ V' := by
  subst hR hw hs hv hts hL
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc T, hwt, Category.assoc]

section Right

variable {o₂₄ r o₀₂ : B} (t : M.tensorObj a b ⟶ o₀₂) (s : M.tensorObj c d ⟶ o₂₄)
  (s' : M.tensorObj o₂₄ e ⟶ r)

/-- The inverse slide of the word `[(234)5]` past a triangle. -/
theorem unslide_leftWord_right :
    unslide (tri t []) (leftWord s s') =
      (((unslide (tri t []) (tri s [])).tensR [e]).post (tri s' [] |>.tensL [o₀₂]) ≫
        (unslide (tri t []) (tri s' [])).pre ((tri s [e]).tensL [a, b]) :
        Cell (slideTarget (tri t []) (leftWord s s'))
          (slideSource (tri t []) (leftWord s s'))) := by
  have h₁ : slide (tri t []) ((tri s []).tensR [e]) = (slide (tri t []) (tri s [])).tensR [e] :=
    eq_of_heq (slide_tensR [e] _ _)
  have h₂ : slide (tri t []) (leftWord s s') =
      ((slide (tri t []) (tri s' [])).pre ((tri s [e]).tensL [a, b]) ≫
        (slide (tri t []) ((tri s []).tensR [e])).post ((tri s' []).tensL [o₀₂]) :
        Cell (slideSource (tri t []) (leftWord s s'))
          (slideTarget (tri t []) (leftWord s s'))) :=
    eq_of_heq ((slide_append_right _ _ _).trans HEq.rfl)
  rw [h₁] at h₂
  refine unslide_eq_of_slide_eq _ _ h₂ (comp_comp_eq_id _ _ _ _ ?_ ?_)
  · exact (Cell.post_comp _ _ _).symm.trans ((congrArg (fun w => Cell.post w _)
      ((tensR_comp [e] _ _).symm.trans ((congrArg (fun w => Cell.tensR w [e])
        (slideIso (tri t []) (tri s [])).hom_inv_id).trans (Cell.tens_id [] [e] _)))).trans
          (Cell.post_id _ _))
  · exact (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre _)
      (slideIso (tri t []) (tri s' [])).hom_inv_id).trans (Cell.pre_id _ _))

/-- Two composites along the slides of the single triangles make one along their word, on the
other side. -/
theorem shortGen_leftWord_right {A : M.Word [o₀₂, c, d, e] z} {A₁ : M.Word [o₀₂, o₂₄, e] z}
    {F : M.Word [o₀₂, r] z} {C : M.Word [a, b, r] z}
    (u : Cell A (((tri s [e]).tensL [o₀₂]).append A₁))
    (w : Cell A₁ (((tri s' []).tensL [o₀₂]).append F)) (v : Cell ((tri t [r]).append F) C) :
    ((u.pre (tri t [c, d, e]) :
      Cell ((tri t [c, d, e]).append A)
        ((((tri t [c, d]).append ((tri s []).tensL [o₀₂])).tensR [e]).append A₁)) ≫
      (((unslide (tri t []) (tri s [])).tensR [e]).post A₁ :
        Cell _ (((tri s [e]).tensL [a, b]).append ((tri t [o₂₄, e]).append A₁))) ≫
      (shortGen (p := tri t []) (q := tri s' []) w v).pre ((tri s [e]).tensL [a, b]) :
      Cell ((tri t [c, d, e]).append A) (((leftWord s s').tensL [a, b]).append C)) =
    shortGen (p := tri t []) (q := leftWord s s')
      ((u ≫ w.pre ((tri s [e]).tensL [o₀₂])) :
        Cell A (((leftWord s s').tensL [o₀₂]).append F)) v := by
  let Q₁ := (tri s [e]).tensL [a, b]
  let U₁ := (unslide (tri t []) (tri s [])).tensR [e]
  let U₂ := unslide (tri t []) (tri s' [])
  have hU : ((U₁.post ((tri s' []).tensL [o₀₂])).post F) ≫ ((U₂.pre Q₁).post F) =
      (unslide (tri t []) (leftWord s s')).post F :=
    (Cell.post_comp _ _ _).symm.trans
      (congrArg (fun x => Cell.post x F) (unslide_leftWord_right t s s').symm)
  have hx : (U₁.post ((tri s' []).tensL [o₀₂])).post F =
      U₁.post (((tri s' []).tensL [o₀₂]).append F) := eq_of_heq (Cell.post_post _ _ _)
  have hw : U₁.post A₁ ≫ w.pre (Q₁.append (tri t [o₂₄, e])) =
      w.pre ((tri t [c, d, e]).append ((tri s [e]).tensL [o₀₂])) ≫
        U₁.post (((tri s' []).tensL [o₀₂]).append F) := Cell.exchange _ _
  have hw' : (w.pre (tri t [o₂₄, e])).pre Q₁ = w.pre (Q₁.append (tri t [o₂₄, e])) :=
    eq_of_heq (Cell.pre_pre _ _ _)
  have hs' : (U₂.post F).pre Q₁ = (U₂.pre Q₁).post F := eq_of_heq (Cell.pre_post _ _ _).symm
  have hv' : (v.pre ((tri s' []).tensL [a, b])).pre Q₁ =
      v.pre ((leftWord s s').tensL [a, b]) := eq_of_heq (Cell.pre_pre _ _ _)
  have hw'' : (w.pre ((tri s [e]).tensL [o₀₂])).pre (tri t [c, d, e]) =
      w.pre ((tri t [c, d, e]).append ((tri s [e]).tensL [o₀₂])) := eq_of_heq (Cell.pre_pre _ _ _)
  exact compose_shuffle' _ _ _ _ _ _ _ _ _ _
    ((Cell.pre_comp _ _ _).trans (congrArg (fun x => (w.pre (tri t [o₂₄, e])).pre Q₁ ≫ x)
      (Cell.pre_comp _ _ _)))
    hw' hs' hv' hw
    ((congrArg (fun x => x ≫ (U₂.pre Q₁).post F) hx.symm).trans hU)
    ((Cell.pre_comp _ _ _).trans (congrArg (fun x => u.pre (tri t [c, d, e]) ≫ x) hw''))

end Right

end DouglasReutter.Moves
