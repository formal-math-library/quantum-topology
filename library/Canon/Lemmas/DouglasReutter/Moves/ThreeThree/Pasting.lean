/-
The pastings of the two halves of the boundary of a 5-simplex.
-/
import Canon.Lemmas.DouglasReutter.Moves.ThreeThree.Slides

/-!
# The pastings of the two halves of the boundary of a 5-simplex

For a 5-simplex with vertices `0`, …, `5` the cells on the faces `0345`, `0235`, `0125` form one
2-morphism back from `[0(1(2(3(45))))]` to `[((((01)2)3)4)5]`, in two ways.  The cells of the
remaining faces of the three 4-simplices on either side paste in front of it, and the two pastings
are isotopic.

* `DouglasReutter.Moves.bigBack`, `DouglasReutter.Moves.bigBack_eq`: the common end.
* `DouglasReutter.Moves.headLeft`, `tailLeft`, `headRight`, `tailRight`: what surrounds the
  4-simplices `01345` and `01245`.
* `DouglasReutter.Moves.middleLeft_longPath`: the isotopy of the two pastings.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {a b c d e o02 o03 o04 o05 o13 o14 o15 o24 o25 o35 : B}
  {t012 : M.tensorObj a b ⟶ o02} {t013 : M.tensorObj a o13 ⟶ o03}
  {t014 : M.tensorObj a o14 ⟶ o04} {t015 : M.tensorObj a o15 ⟶ o05}
  {t023 : M.tensorObj o02 c ⟶ o03} {t024 : M.tensorObj o02 o24 ⟶ o04}
  {t025 : M.tensorObj o02 o25 ⟶ o05} {t034 : M.tensorObj o03 d ⟶ o04}
  {t035 : M.tensorObj o03 o35 ⟶ o05} {t045 : M.tensorObj o04 e ⟶ o05}
  {t123 : M.tensorObj b c ⟶ o13} {t124 : M.tensorObj b o24 ⟶ o14}
  {t125 : M.tensorObj b o25 ⟶ o15} {t134 : M.tensorObj o13 d ⟶ o14}
  {t135 : M.tensorObj o13 o35 ⟶ o15} {t145 : M.tensorObj o14 e ⟶ o15}
  {t234 : M.tensorObj c d ⟶ o24} {t235 : M.tensorObj c o35 ⟶ o25}
  {t245 : M.tensorObj o24 e ⟶ o25} {t345 : M.tensorObj d e ⟶ o35}

/-- The word `[((((01)2)3)4)5]`. -/
noncomputable abbrev firstWord (t012 : M.tensorObj a b ⟶ o02) (t023 : M.tensorObj o02 c ⟶ o03)
    (t034 : M.tensorObj o03 d ⟶ o04) (t045 : M.tensorObj o04 e ⟶ o05) :
    M.Word [a, b, c, d, e] [o05] :=
  ((leftWord t012 t023).tensR [d, e]).append (leftWord t034 t045)

/-- The word `[0(1(2(3(45))))]`. -/
noncomputable abbrev lastWord (t345 : M.tensorObj d e ⟶ o35) (t235 : M.tensorObj c o35 ⟶ o25)
    (t125 : M.tensorObj b o25 ⟶ o15) (t015 : M.tensorObj a o15 ⟶ o05) :
    M.Word [a, b, c, d, e] [o05] :=
  ((tri t345 []).tensL [a, b, c]).append (targetWord t235 t125 t015)

/-- The cells of `0125`, `0235`, `0345` back from the last word to the first, as a composite along
the slide past `[(012)3]`. -/
noncomputable def bigBack (b0345 : Cell (rightWord t345 t035) (leftWord t034 t045))
    (b0235 : Cell (rightWord t235 t025) (leftWord t023 t035))
    (b0125 : Cell (rightWord t125 t015) (leftWord t012 t025)) :
    Cell (lastWord t345 t235 t125 t015) (firstWord t012 t023 t034 t045) :=
  shortGenBack (p := leftWord t012 t023) (q := tri t345 []) (F' := tri t035 [])
    (A := leftWord t034 t045) (C := targetWord t235 t125 t015) b0345 (shortPathBack b0235 b0125)

omit [Bicategory.Strict B] in
/-- The order in which the two forms of the common end are compared. -/
theorem back_shuffle {X Y : B} {f₀ f₁ f₂ f₃ f₄ g f₅ : X ⟶ Y} (A₁ : f₀ ⟶ f₁) (A₂ : f₁ ⟶ f₂)
    (A₃ : f₂ ⟶ f₃) (Sa : f₃ ⟶ f₄) (Sb : f₄ ⟶ f₅) {f₆ : X ⟶ Y} (Z : f₅ ⟶ f₆) (Sa' : f₂ ⟶ g)
    (B' : g ⟶ f₄) {y : f₀ ⟶ f₃} {sl : f₃ ⟶ f₅} {sl' : f₁ ⟶ g} {x : g ⟶ f₆}
    (hy : y = A₁ ≫ A₂ ≫ A₃) (hs : sl = Sa ≫ Sb) (hs' : sl' = A₂ ≫ Sa')
    (hx : x = B' ≫ Sb ≫ Z) (hex : A₃ ≫ Sa = Sa' ≫ B') : y ≫ sl ≫ Z = A₁ ≫ sl' ≫ x := by
  subst hy hs hs' hx
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc A₃, hex, Category.assoc]

/-- The common end is also a composite along the slide past `[012]`. -/
theorem bigBack_eq (b0345 : Cell (rightWord t345 t035) (leftWord t034 t045))
    (b0235 : Cell (rightWord t235 t025) (leftWord t023 t035))
    (b0125 : Cell (rightWord t125 t015) (leftWord t012 t025)) :
    bigBack b0345 b0235 b0125 =
      shortGenBack (p := tri t012 []) (q := rightWord t345 t235) (F' := tri t025 [])
        (A := sourceWord t023 t034 t045) (C := rightWord t125 t015)
        (shortPathBack b0345 b0235) b0125 := by
  let qc := (tri t345 []).tensL [a, b, c]
  let qt := (tri t012 []).tensR [c, d, e]
  let T₁ := slide (tri t012 []) ((tri t345 []).tensL [c])
  let T₂ := slide (tri t012 []) (tri t235 [])
  let T₃ := slide (tri t023 []) (tri t345 [])
  have hs : slide (leftWord t012 t023) (tri t345 []) =
      (T₁.post (tri t023 [o35]) ≫ T₃.pre qt :
        Cell (slideSource (leftWord t012 t023) (tri t345 []))
          (slideTarget (leftWord t012 t023) (tri t345 []))) := by
    have e : slide ((tri t012 []).tensR [c]) (tri t345 []) = T₁ :=
      eq_of_heq (slide_tensR_tensL [c] _ _)
    exact (eq_of_heq (slide_append_left _ _ _)).trans (congrArg
      (fun x => Cell.post x (tri t023 [o35]) ≫ T₃.pre qt) e)
  have hs' : slide (tri t012 []) (rightWord t345 t235) =
      (T₂.pre qc ≫ T₁.post ((tri t235 []).tensL [o02]) :
        Cell (slideSource (tri t012 []) (rightWord t345 t235))
          (slideTarget (tri t012 []) (rightWord t345 t235))) :=
    eq_of_heq (slide_append_right _ _ _)
  refine back_shuffle ((b0125.pre ((tri t235 []).tensL [a, b])).pre qc)
    ((T₂.post (tri t025 [])).pre qc) ((b0235.pre (tri t012 [c, o35])).pre qc)
    ((T₁.post (tri t023 [o35])).post (tri t035 [])) ((T₃.pre qt).post (tri t035 []))
    (b0345.pre ((leftWord t012 t023).tensR [d, e]))
    (T₁.post (((tri t235 []).tensL [o02]).append (tri t025 [])))
    ((b0235.pre ((tri t345 []).tensL [o02, c])).pre qt)
    (sl' := (slide (tri t012 []) (rightWord t345 t235)).post (tri t025 []))
    (x := (shortPathBack b0345 b0235).pre qt)
    ((Cell.pre_comp _ _ _).trans (congrArg (fun x => _ ≫ x) (Cell.pre_comp _ _ _))) ?_ ?_ ?_ ?_
      |>.trans ?_
  · rw [hs]
    exact Cell.post_comp _ _ _
  · rw [hs']
    exact (Cell.post_comp _ _ _).trans (comp_congr (eq_of_heq (Cell.pre_post _ _ _))
      (eq_of_heq (Cell.post_post _ _ _)))
  · exact (Cell.pre_comp _ _ _).trans (comp_congr rfl ((Cell.pre_comp _ _ _).trans
      (comp_congr (eq_of_heq (Cell.pre_post _ _ _)).symm (eq_of_heq (Cell.pre_pre _ _ _)))))
  · exact (comp_congr (eq_of_heq (Cell.pre_pre _ _ _)) (eq_of_heq (Cell.post_post _ _ _))).trans
      ((Cell.exchange T₁ b0235).symm.trans
        (comp_congr rfl (eq_of_heq (Cell.pre_pre _ _ _)).symm))
  · exact comp_congr (eq_of_heq (Cell.pre_pre _ _ _)) rfl

/-- The cell of `0123` before the 4-simplex `01345`. -/
noncomputable def headLeft (a0123 : Cell (leftWord t012 t023) (rightWord t123 t013))
    (t034 : M.tensorObj o03 d ⟶ o04) (t045 : M.tensorObj o04 e ⟶ o05) :
    Cell (firstWord t012 t023 t034 t045)
      (((tri t123 [d, e]).tensL [a]).append (sourceWord t013 t034 t045)) :=
  (a0123.tensR [d, e]).post (leftWord t034 t045)

/-- The slide and the cell of `1235` after the 4-simplex `01345`. -/
noncomputable def tailLeft (t345 : M.tensorObj d e ⟶ o35) (t015 : M.tensorObj a o15 ⟶ o05)
    (a1235 : Cell (leftWord t123 t135) (rightWord t235 t125)) :
    Cell (((tri t123 [d, e]).tensL [a]).append (targetWord t345 t135 t015))
      (lastWord t345 t235 t125 t015) :=
  (((unslide (tri t123 []) (tri t345 [])).tensL [a]).post (rightWord t135 t015) :
    Cell (((tri t123 [d, e]).tensL [a]).append (targetWord t345 t135 t015))
      (((tri t345 []).tensL [a, b, c]).append
        (((tri t123 [o35]).tensL [a]).append (rightWord t135 t015)))) ≫
    ((a1235.tensL [a]).post (tri t015 [])).pre ((tri t345 []).tensL [a, b, c])

/-- The cell of `0234` and the slide before the 4-simplex `01245`. -/
noncomputable def headRight (t012 : M.tensorObj a b ⟶ o02)
    (a0234 : Cell (leftWord t023 t034) (rightWord t234 t024)) (t045 : M.tensorObj o04 e ⟶ o05) :
    Cell (firstWord t012 t023 t034 t045)
      (((tri t234 [e]).tensL [a, b]).append (sourceWord t012 t024 t045)) :=
  ((((a0234.tensR [e]).post (tri t045 [])).pre (tri t012 [c, d, e])) :
    Cell (firstWord t012 t023 t034 t045)
      ((((tri t012 [c, d]).append ((tri t234 []).tensL [o02])).tensR [e]).append
        ((tri t024 [e]).append (tri t045 [])))) ≫
    ((unslide (tri t012 []) (tri t234 [])).tensR [e]).post
      ((tri t024 [e]).append (tri t045 []))

/-- The cell of `2345` after the 4-simplex `01245`. -/
noncomputable def tailRight (a2345 : Cell (leftWord t234 t245) (rightWord t345 t235))
    (t125 : M.tensorObj b o25 ⟶ o15) (t015 : M.tensorObj a o15 ⟶ o05) :
    Cell (((tri t234 [e]).tensL [a, b]).append (targetWord t245 t125 t015))
      (lastWord t345 t235 t125 t015) :=
  (a2345.tensL [a, b]).post (rightWord t125 t015)

/-- Through the short side of `01345` the pasting is one composite along the slide. -/
theorem headLeft_shortPath_tailLeft (a0123 : Cell (leftWord t012 t023) (rightWord t123 t013))
    (e0345 : Cell (leftWord t034 t045) (rightWord t345 t035))
    (e0135 : Cell (leftWord t013 t035) (rightWord t135 t015))
    (a1235 : Cell (leftWord t123 t135) (rightWord t235 t125)) :
    headLeft a0123 t034 t045 ≫ (shortPath e0345 e0135).pre ((tri t123 [d, e]).tensL [a]) ≫
        tailLeft t345 t015 a1235 =
      shortGen (p := leftWord t012 t023) (q := tri t345 []) (F := tri t035 [])
        (A := leftWord t034 t045) (C := targetWord t235 t125 t015) e0345
        (longPath a0123 e0135 a1235) :=
  (comp_congr rfl (shortGen_rightWord_left t123 t013 t345 e0345 e0135
    ((a1235.tensL [a]).post (tri t015 [])))).trans (post_comp_shortGen a0123 _ _)

/-- Through the short side of `01245` the pasting is one composite along the slide. -/
theorem headRight_shortPath_tailRight (a0234 : Cell (leftWord t023 t034) (rightWord t234 t024))
    (e0245 : Cell (leftWord t024 t045) (rightWord t245 t025))
    (e0125 : Cell (leftWord t012 t025) (rightWord t125 t015))
    (a2345 : Cell (leftWord t234 t245) (rightWord t345 t235)) :
    headRight t012 a0234 t045 ≫ (shortPath e0245 e0125).pre ((tri t234 [e]).tensL [a, b]) ≫
        tailRight a2345 t125 t015 =
      shortGen (p := tri t012 []) (q := rightWord t345 t235) (F := tri t025 [])
        (A := sourceWord t023 t034 t045) (C := rightWord t125 t015)
        (longPath a0234 e0245 a2345) e0125 := by
  refine ((comp_assoc₃ _ _ _ _).trans (comp_congr (shortGen_leftWord_right t012 t234 t245
    ((a0234.tensR [e]).post (tri t045 [])) e0245 e0125) rfl)).trans ?_
  exact (shortGen_comp_post a2345 _ _).trans (congrArg (fun x => shortGen
    (p := tri t012 []) (q := rightWord t345 t235) (F := tri t025 [])
    (A := sourceWord t023 t034 t045) (C := rightWord t125 t015) x e0125) (Category.assoc _ _ _))

/-- What precedes the 4-simplex `12345`. -/
noncomputable def middleLeft (a0123 : Cell (leftWord t012 t023) (rightWord t123 t013))
    (a0134 : Cell (leftWord t013 t034) (rightWord t134 t014))
    (a0145 : Cell (leftWord t014 t045) (rightWord t145 t015)) :
    Cell (firstWord t012 t023 t034 t045)
      (((sourceWord t123 t134 t145).tensL [a]).append (tri t015 [])) :=
  headLeft a0123 t034 t045 ≫
    (((a0134.tensR [e]).post (tri t045 [])).pre ((tri t123 [d, e]).tensL [a]) :
      Cell (((tri t123 [d, e]).tensL [a]).append (sourceWord t013 t034 t045))
        (((tri t123 [d, e]).tensL [a]).append
          (((tri t134 [e]).tensL [a]).append (leftWord t014 t045)))) ≫
    ((a0145.pre ((tri t134 [e]).tensL [a])).pre ((tri t123 [d, e]).tensL [a]))

/-- What follows the 4-simplex `01234`. -/
noncomputable def middleRight (a0145 : Cell (leftWord t014 t045) (rightWord t145 t015))
    (a1245 : Cell (leftWord t124 t145) (rightWord t245 t125))
    (a2345 : Cell (leftWord t234 t245) (rightWord t345 t235)) :
    Cell (((targetWord t234 t124 t014).tensR [e]).append (tri t045 []))
      (lastWord t345 t235 t125 t015) :=
  ((a0145.pre ((tri t124 [e]).tensL [a])).pre ((tri t234 [e]).tensL [a, b]) :
      Cell (((targetWord t234 t124 t014).tensR [e]).append (tri t045 []))
        (((tri t234 [e]).tensL [a, b]).append
          (((tri t124 [e]).tensL [a]).append (rightWord t145 t015)))) ≫
    (((a1245.tensL [a]).post (tri t015 [])).pre ((tri t234 [e]).tensL [a, b]) :
      Cell (((tri t234 [e]).tensL [a, b]).append
          (((tri t124 [e]).tensL [a]).append (rightWord t145 t015)))
        (((tri t234 [e]).tensL [a, b]).append (targetWord t245 t125 t015))) ≫
    tailRight a2345 t125 t015

/-- Through the long side of `01345` the pasting ends in the short side of `12345`. -/
theorem headLeft_longPath_tailLeft (a0123 : Cell (leftWord t012 t023) (rightWord t123 t013))
    (a0134 : Cell (leftWord t013 t034) (rightWord t134 t014))
    (a0145 : Cell (leftWord t014 t045) (rightWord t145 t015))
    (a1345 : Cell (leftWord t134 t145) (rightWord t345 t135))
    (a1235 : Cell (leftWord t123 t135) (rightWord t235 t125)) :
    headLeft a0123 t034 t045 ≫ (longPath a0134 a0145 a1345).pre ((tri t123 [d, e]).tensL [a]) ≫
        tailLeft t345 t015 a1235 =
      middleLeft a0123 a0134 a0145 ≫
        ((shortPath a1345 a1235).tensL [a]).post (tri t015 []) := by
  refine long_shuffle _ _ _ _ _ _
    ((Cell.pre_comp _ _ _).trans (comp_congr rfl (Cell.pre_comp _ _ _))) ?_
  refine Eq.symm (((congrArg (fun x => Cell.post x (tri t015 [])) ((tensL_comp [a] _ _).trans
    (comp_congr rfl (tensL_comp [a] _ _)))).trans ((Cell.post_comp _ _ _).trans
      (comp_congr rfl (Cell.post_comp _ _ _)))).trans ?_)
  exact comp_congr
    ((congrArg (fun x => Cell.post x (tri t015 [])) (eq_of_heq (tensL_pre [a] _ _))).trans
      (eq_of_heq (Cell.pre_post _ _ _)))
    (comp_congr
      ((congrArg (fun x => Cell.post x (tri t015 [])) (eq_of_heq (tensL_post [a] _ _))).trans
        (eq_of_heq (Cell.post_post _ _ _)))
      ((congrArg (fun x => Cell.post x (tri t015 [])) (eq_of_heq (tensL_pre [a] _ _))).trans
        (eq_of_heq (Cell.pre_post _ _ _))))

/-- Through the long side of `01245` the pasting begins with the short side of `01234`. -/
theorem headRight_longPath_tailRight (a0234 : Cell (leftWord t023 t034) (rightWord t234 t024))
    (a0124 : Cell (leftWord t012 t024) (rightWord t124 t014))
    (a0145 : Cell (leftWord t014 t045) (rightWord t145 t015))
    (a1245 : Cell (leftWord t124 t145) (rightWord t245 t125))
    (a2345 : Cell (leftWord t234 t245) (rightWord t345 t235)) :
    headRight t012 a0234 t045 ≫ (longPath a0124 a0145 a1245).pre ((tri t234 [e]).tensL [a, b]) ≫
        tailRight a2345 t125 t015 =
      ((shortPath a0234 a0124).tensR [e]).post (tri t045 []) ≫
        middleRight a0145 a1245 a2345 := by
  refine long_shuffle' _ _ _ _ _ _ _
    ((Cell.pre_comp _ _ _).trans (comp_congr rfl (Cell.pre_comp _ _ _))) ?_
  refine Eq.trans ((congrArg (fun x => Cell.post x (tri t045 [])) ((tensR_comp [e] _ _).trans
    (comp_congr rfl (tensR_comp [e] _ _)))).trans ((Cell.post_comp _ _ _).trans
      (comp_congr rfl (Cell.post_comp _ _ _)))) ?_
  exact comp_congr
    ((congrArg (fun x => Cell.post x (tri t045 [])) (eq_of_heq (tensR_pre [e] _ _))).trans
      (eq_of_heq (Cell.pre_post _ _ _)))
    (comp_congr
      ((congrArg (fun x => Cell.post x (tri t045 [])) (eq_of_heq (tensR_post [e] _ _))).trans
        (eq_of_heq (Cell.post_post _ _ _)))
      ((congrArg (fun x => Cell.post x (tri t045 [])) (eq_of_heq (tensR_pre [e] _ _))).trans
        (eq_of_heq (Cell.pre_post _ _ _))))

/-- **The two pastings agree.** -/
theorem middleLeft_longPath (a0123 : Cell (leftWord t012 t023) (rightWord t123 t013))
    (a0134 : Cell (leftWord t013 t034) (rightWord t134 t014))
    (a0145 : Cell (leftWord t014 t045) (rightWord t145 t015))
    (a1234 : Cell (leftWord t123 t134) (rightWord t234 t124))
    (a1245 : Cell (leftWord t124 t145) (rightWord t245 t125))
    (a2345 : Cell (leftWord t234 t245) (rightWord t345 t235)) :
    middleLeft a0123 a0134 a0145 ≫
        ((longPath a1234 a1245 a2345).tensL [a]).post (tri t015 []) =
      ((longPath a0123 a0134 a1234).tensR [e]).post (tri t045 []) ≫
        middleRight a0145 a1245 a2345 := by
  refine paste_shuffle (C := ((a1234.tensR [e]).tensL [a]).post (rightWord t145 t015))
    (((a1234.tensR [e]).tensL [a]).post (leftWord t014 t045)) ?_ ?_ ?_
  · refine (((congrArg (fun x => Cell.post x (tri t015 [])) ((tensL_comp [a] _ _).trans
      (comp_congr rfl (tensL_comp [a] _ _)))).trans ((Cell.post_comp _ _ _).trans
        (comp_congr rfl (Cell.post_comp _ _ _)))).trans (comp_congr ?_ (comp_congr ?_ ?_)))
    · exact (congrArg (fun x => Cell.post x (tri t015 [])) (eq_of_heq (tensL_post [a] _ _))).trans
        (eq_of_heq (Cell.post_post _ _ _))
    · exact (congrArg (fun x => Cell.post x (tri t015 [])) (eq_of_heq (tensL_pre [a] _ _))).trans
        (eq_of_heq (Cell.pre_post _ _ _))
    · exact ((congrArg (fun x => Cell.post x (tri t015 [])) (eq_of_heq (tensL_post [a] _ _))).trans
        (eq_of_heq (Cell.post_post _ _ _))).trans (congrArg (fun x => Cell.post x
          (rightWord t125 t015)) (eq_of_heq (tensL_tensL [a] [b] _)))
  · refine (((congrArg (fun x => Cell.post x (tri t045 [])) ((tensR_comp [e] _ _).trans
      (comp_congr rfl (tensR_comp [e] _ _)))).trans ((Cell.post_comp _ _ _).trans
        (comp_congr rfl (Cell.post_comp _ _ _)))).trans (comp_congr ?_ (comp_congr ?_ ?_)))
    · exact ((congrArg (fun x => Cell.post x (tri t045 [])) (eq_of_heq (tensR_post [e] _ _))).trans
        (eq_of_heq (Cell.post_post _ _ _))).trans (congrArg (fun x => Cell.post x
          (leftWord t034 t045)) (eq_of_heq (tensR_tensR [d] [e] _)))
    · exact (congrArg (fun x => Cell.post x (tri t045 [])) (eq_of_heq (tensR_pre [e] _ _))).trans
        (eq_of_heq (Cell.pre_post _ _ _))
    · exact ((congrArg (fun x => Cell.post x (tri t045 [])) ((eq_of_heq (tensR_post [e] _ _)).trans
        (congrArg (fun x => Cell.post x (tri t014 [e]))
          (eq_of_heq ((tensR_tensL [a] [e] a1234).trans (tensL_tensR [a] [e] a1234).symm))))).trans
        (eq_of_heq (Cell.post_post _ _ _)))
  exact (comp_congr (eq_of_heq (Cell.pre_pre _ _ _)) rfl).trans
    (((Cell.exchange ((a1234.tensR [e]).tensL [a]) a0145).symm).trans
      (comp_congr rfl (eq_of_heq (Cell.pre_pre _ _ _)).symm))

end DouglasReutter.Moves
