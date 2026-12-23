/-
The foamation 2-functor from the categorified quantum group of gl_m to sl_n foams.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.FoamCategories.CategorifiedGl
import Canon.FoamCategories.NFoam
import Canon.FoamCategories.SkewHowe
import Canon.KacMoody.CompletedShift
import Canon.KacMoody.DividedPower.Letter
import Canon.Lemmas.QuantumGroup.IdempotentedLift

/-!
# Foamation

Queffelec and Rose send the categorified quantum group of `gl_m` to `sl_n` foams: a weight to
its sequence of labels, `E_i` and `F_i` to ladders with one rung of label `1`, and the
generating diagrams to explicit foams.

* `FoamCat.foamObj`: the sequence of a weight, the zero object when it is not `n`-bounded.
* `FoamCat.glDiagram`: the 2-morphism of a combination of diagrams.
* `FoamCat.rungWord`: the ladder of a word in `E_i` and `F_i`.
* `FoamCat.FoamK0`, `FoamCat.FoamK0Rat`, `FoamCat.foamClass`: classes of webs over
  `ℤ[q, q⁻¹]` and over `ℚ(q)`, `q` acting as the grading shift.
* `FoamCat.glUdotWord`: a word in `E_i` and `F_i` as an element of `U̇_q(gl_m)`.
* `FoamCat.glDivWord`: the 1-morphism of a product of divided powers of `E_i` and `F_i`.
* `FoamCat.IsDecategorification`: the maps on classes of a 2-functor.
* `FurtherTheory.Foamation.sourceGenerator`: a generator of Queffelec and Rose as a 2-morphism;
  `FurtherTheory.Foamation.sourceImage`: the foam that they assign to it.
* `FurtherTheory.Foamation.IsGradedTwoFunctor`: a linear 2-functor that commutes with shifts
  naturally, coherently and compatibly with composition.
* `FurtherTheory.Foamation.IsFoamationTwoFunctor`: a graded 2-functor with the values of
  Queffelec and Rose on their generators; `FoamCat.IsFoamation`: the same, its laws written out.
* `FurtherTheory.Foamation.ladderComposite`: the ladder of a word in the spider.
* `FurtherTheory.Foamation.LiftsSkewHowe`: on split Grothendieck groups a graded 2-functor is the
  skew Howe functor, each composite of ladders standing for the class of the same web.

The foams are given on any labels. Only their placement between two webs matters, and a web
that leaves the labels `{0, …, n}` is zero.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m : ℕ}

/-! ### Weights and words -/

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The object of `nFoam` of a weight of `gl_m`: the sequence of its entries when it is
`n`-bounded, zeros included, and otherwise the zero object. -/
def foamObj (lam : Fin m → ℤ) : NFoam k n :=
  sumsOf (FoamTwoCategory.obj (if h : IsBounded n lam then
    some (List.ofFn fun a => ⟨(lam a).toNat, by have := h a; omega⟩) else none))

/-- The simple roots of `gl_m`. -/
abbrev glRoot (m : ℕ) : Fin (m - 1) → Fin m → ℤ := (QuantumGroup.ReductiveDatum.gl m).root

/-- A vertex that fits no sequence of labels, so that a web containing it is zero. -/
def killStep : WebStep := .split 0 0

/-- The ladder of one letter `E_i` (`(1, i)`) or `F_i` (`(-1, i)`) at a weight: one rung of label
`1` if both ends are `n`-bounded, and otherwise a web that fits no sequence. -/
def rungLetter (l : Letter (Fin (m - 1))) (lam : Fin m → ℤ) : List WebStep :=
  if IsBounded n lam ∧ IsBounded n (act (glRoot m) l lam) then
    if l.1 = 1 then
      eRung ((labels lam).take l.2) (lam (leftUpright l.2)).toNat
        ((lam (rightUpright l.2)).toNat - 1) 1
    else
      fRung ((labels lam).take l.2) ((lam (leftUpright l.2)).toNat - 1)
        (lam (rightUpright l.2)).toNat 1
  else [killStep]

/-- The web of a word in `E_i` and `F_i` that starts at the weight `lam`: the ladders of its
letters one after the other. It leads to the zero object when a weight on the way is not
`n`-bounded.

The last letter acts first, as in both 2-categories. -/
def rungWord : List (Letter (Fin (m - 1))) → (Fin m → ℤ) → List WebStep
  | [], _ => []
  | l :: w, lam => rungLetter n l (wordAct (act (glRoot m)) w lam) ++ rungWord w lam

/-- A weight of `gl_m` as an object of the graded additive categorified quantum group. It is the
weight with the coordinates `λ_i - λ_{i+1}` in the copy of its sum of the 2-category of Cautis and
Lauda (`FoamCat.CautisLauda.exists_isIsomorphism_sourceGenerator`).

See more: queffelec-rose-athfraksl-n-foam p.51
Convention: a weight of `gl_m` is the weight of `sl_m` in the copy of its sum. -/
def glWeight (lam : Fin m → ℤ) : CategorifiedGl k m :=
  FormalSums.of ⟨KacMoody.U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
    (glQ k m) (glBubble k m) lam⟩

/-- The 1-morphism `w 1_λ{t}` of the graded additive categorified quantum group of a word `w` in
`E_i` and `F_i` and a shift `t`, as a formal sum with one summand. The 2-morphisms from `x 1_λ{s}`
to `y 1_λ{t}` are the combinations of diagrams of degree `s - t` modulo the relations
(`FoamCat.exists_eq_glMatrix`, `FoamCat.glMatrix_eq_glMatrix_iff`). Every 1-morphism is a finite
direct sum of these (`FoamCat.exists_iso_biproduct_glWord`). Composites are joined words with the
sum of the shifts, up to the isomorphism that the diagram `1` is
(`FoamCat.exists_inv_glMatrix_one`).

See more: khovanov-lauda-iii p.20
See more: queffelec-rose-athfraksl-n-foam p.51
See more: cautis-lauda-implicit-structure p.2
Convention: the last letter acts first; `{t}` is Khovanov–Lauda's shift, so that a 2-morphism from `{t}` to `{t'}` has degree `t - t'`; Queffelec–Rose and Cautis–Lauda write it `{-t}`. -/
def glWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) : glWeight k lam ⟶ glWeight k mu :=
  Shifted.oneSum (Shifted.Hom.mk (homMk w hw) t)

variable {k n}

open scoped Classical in
/-- The web `w{t}` between two objects of `nFoam` as a formal sum with one summand, or the
empty sum if `w` does not lead from the first to the second or the second is zero. -/
def webSum (a b : NFoam k n) (w : List WebStep) (t : ℤ) : a ⟶ b :=
  if h : wordAct (webAct n) w (eraseObject (FoamTwoCategory.label (underObj a))) =
        eraseObject (FoamTwoCategory.label (underObj b)) ∧
      eraseObject (FoamTwoCategory.label (underObj b)) ≠ none then
    Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web w h.1) t)
  else ⟨PEmpty, PEmpty.elim⟩

open scoped Classical in
/-- The matrix of 2-morphisms of `nFoam` all of whose entries are the foam `ρ`, with zero where
its class is not of the degree required. -/
def foamMatrix {a b : NFoam k n} (ρ : FoamCell k) (F G : a ⟶ b) : F ⟶ G := fun p q =>
  if h : FoamTwoCategory.foam (F.X p).1 (G.X q).1 ρ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) then ⟨_, h⟩
  else 0

/-- The 2-morphism of the categorified quantum group of `gl_m` given by a combination of diagrams
between two words: its class modulo the relations, and zero if it is not a combination of
diagrams between these words. Every 2-morphism between words is of this form, and two combinations
give the same one exactly when they differ by the relations (`FoamCat.exists_linearMap_glDiagram`).

See more: queffelec-rose-athfraksl-n-foam p.51
Convention: `γ` is a combination of diagrams in layers; outside the combinations from `f` to `g` the value `0` is a default. -/
def glDiagram {a b : CategorifiedGl.Diagrams k m} (f g : a ⟶ b)
    (γ : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))) : f ⟶ g :=
  KacMoody.Presented.cellOf f g γ

open scoped Classical in
/-- The matrix of 2-morphisms of the graded additive 2-category of `gl_m` all of whose entries
are the diagram `γ`, with zero where its class is not of the degree required. -/
def glMatrix {a b : FormalSums (Shifted (CategorifiedGl.Diagrams k m))}
    (γ : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))))
    (F G : a ⟶ b) : F ⟶ G := fun p q =>
  if h : glDiagram (F.X p).1 (G.X q).1 γ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) then ⟨_, h⟩
  else 0

/-! ### The foams of the generators -/

variable (k) (L : List ℕ) (a b c d : ℕ) (R : List ℕ)

/-- A dot on the rung of `E_i`, on the uprights `a`, `b + 1`. -/
def dotFoam : FoamCell k :=
  placed k (mergeWord L a 1) (L ++ [a]) (.dot 1 0) (b :: R) (splitWord (L ++ [a]) 1 b)

/-- The crossing of two rungs of one colour on the uprights `a`, `b + 2`: the rungs are joined
to a digon, which is capped and cupped, with two seam crossings on either side. -/
def crossSameFoam : FoamCell k :=
  (placed k (mergeWord L (a + 1) 1) L (.interchangeInv (.merge a 1) [] (.split 1 b)) R
      (splitWord (L ++ [a]) 1 (1 + b)) *
    whisk k [] (splitRight (L ++ [a]) 1 1 b) (mergeCoassoc k L a 1 1 (b :: R)) *
    placed k (mergeRight L a 1 1) (L ++ [a]) (.coassoc 1 1 b) R []) *
  whisk k (mergeWord L a 2) (splitWord (L ++ [a]) 2 b)
    (pieceCell k (L ++ [a]) (.cap 1 1) (b :: R) * pieceCell k (L ++ [a]) (.cup 1 1) (b :: R)) *
  (placed k (mergeRight L a 1 1) (L ++ [a]) (.assoc 1 1 b) R [] *
    whisk k [] (splitRight (L ++ [a]) 1 1 b) (mergeAssoc k L a 1 1 (b :: R)) *
    placed k (mergeWord L (a + 1) 1) L (.interchange (.merge a 1) [] (.split 1 b)) R
      (splitWord (L ++ [a]) 1 (1 + b)))

/-- The crossing from `E_i E_{i+1}` to `E_{i+1} E_i` on the uprights `a`, `b + 1`, `c + 1`: the
seam crossing on the middle sheet, and three exchanges of heights. -/
def crossUpFoam : FoamCell k :=
  whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
      (squareToN k (L ++ [a]) 1 1 b (c :: R)) *
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
      (.interchange (.split 1 b) [] (.split 1 c)) R [] *
    placed k [] L (.interchange (.merge a 1) [] (.merge b 1)) (c :: R)
      (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord (L ++ [a + 1]) b 1) L
      (.interchange (.merge a 1) (eraseZeros [b]) (.split 1 c)) R (splitWord (L ++ [a]) 1 b)

/-- The crossing from `E_{i+1} E_i` to `E_i E_{i+1}` on the uprights `a`, `b + 1`, `c + 1`. -/
def crossDownFoam : FoamCell k :=
  placed k (mergeWord (L ++ [a + 1]) b 1) L
      (.interchangeInv (.merge a 1) (eraseZeros [b]) (.split 1 c)) R (splitWord (L ++ [a]) 1 b) *
    placed k [] L (.interchangeInv (.merge a 1) [] (.merge b 1)) (c :: R)
      (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
      (.interchangeInv (.split 1 b) [] (.split 1 c)) R [] *
    whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
      (squareToI k (L ++ [a]) 1 1 b (c :: R))

/-- The crossing from `E_i E_j` to `E_j E_i` for `i + 1 < j`, on the uprights `a`, `b + 1` and,
after the labels `K`, `c`, `d + 1`: four exchanges of heights. -/
def crossFarFoam (K : List ℕ) : FoamCell k :=
  placed k (mergeWord L a 1) (L ++ [a]) (.interchange (.split 1 b) (eraseZeros K) (.merge c 1))
      (d :: R) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d) *
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) (L ++ [a])
      (.interchange (.split 1 b) (eraseZeros (K ++ [c])) (.split 1 d)) R [] *
    placed k [] L (.interchange (.merge a 1) (eraseZeros (b :: K)) (.merge c 1)) (d :: R)
      (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord (L ++ [a + 1, b] ++ K) c 1) L
      (.interchange (.merge a 1) (eraseZeros (b :: K ++ [c])) (.split 1 d)) R
      (splitWord (L ++ [a]) 1 b)

/-- The crossing from `E_j E_i` to `E_i E_j` for `i + 1 < j`. -/
def crossFarInvFoam (K : List ℕ) : FoamCell k :=
  placed k (mergeWord (L ++ [a + 1, b] ++ K) c 1) L
      (.interchangeInv (.merge a 1) (eraseZeros (b :: K ++ [c])) (.split 1 d)) R
      (splitWord (L ++ [a]) 1 b) *
    placed k [] L (.interchangeInv (.merge a 1) (eraseZeros (b :: K)) (.merge c 1)) (d :: R)
      (splitWord (L ++ [a, 1, b] ++ K ++ [c]) 1 d ++ splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1, b] ++ K) c 1) (L ++ [a])
      (.interchangeInv (.split 1 b) (eraseZeros (K ++ [c])) (.split 1 d)) R [] *
    placed k (mergeWord L a 1) (L ++ [a])
      (.interchangeInv (.split 1 b) (eraseZeros K) (.merge c 1))
      (d :: R) (splitWord (L ++ [a, b + 1] ++ K ++ [c]) 1 d)

/-- The foam `cupEF` on the uprights `a + 1`, `b`: a digon is cupped on the back sheet and its
facet of label `1` is zipped with the front sheet. -/
def cupEFFoam : FoamCell k :=
  placed k [] L (.cup a 1) (b :: R) [] *
    placed k (mergeWord L a 1) (L ++ [a]) (.zip 1 b) R (splitWord L a 1)

/-- The foam `capEF` on the uprights `a + 1`, `b`. -/
def capEFFoam : FoamCell k :=
  placed k (mergeWord L a 1) (L ++ [a]) (.unzip 1 b) R (splitWord L a 1) *
    placed k [] L (.cap a 1) (b :: R) []

/-- The foam `cupFE` on the uprights `a`, `b + 1`: a digon is cupped on the front sheet and its
facet of label `1` is zipped with the back sheet. -/
def cupFEFoam : FoamCell k :=
  placed k [] (L ++ [a]) (.cup 1 b) R [] *
    placed k (mergeWord (L ++ [a]) 1 b) L (.zip a 1) (b :: R) (splitWord (L ++ [a]) 1 b)

/-- The foam `capFE` on the uprights `a`, `b + 1`. -/
def capFEFoam : FoamCell k :=
  placed k (mergeWord (L ++ [a]) 1 b) L (.unzip a 1) (b :: R) (splitWord (L ++ [a]) 1 b) *
    placed k [] (L ++ [a]) (.cap 1 b) R []

/-- The foam of the crossing of `E_i` and `E_j` at a weight. -/
def crossFoam (i j : Fin (m - 1)) (lam : Fin m → ℤ) : FoamCell k :=
  let v := fun t => (labels lam).getD t 0
  let L := fun t => (labels lam).take t
  let R := fun t => (labels lam).drop (t + 2)
  if i = j then crossSameFoam k (L i) (v i) (v (i + 1) - 2) (R i)
  else if (j : ℕ) = i + 1 then
    crossUpFoam k (L i) (v i) (v (i + 1) - 1) (v (i + 2) - 1) (R j)
  else if (i : ℕ) = j + 1 then
    crossDownFoam k (L j) (v j) (v (j + 1) - 1) (v (j + 2) - 1) (R i)
  else if (i : ℕ) < j then
    crossFarFoam k (L i) (v i) (v (i + 1) - 1) (v j) (v (j + 1) - 1) (R j) ((L j).drop (i + 2))
  else crossFarInvFoam k (L j) (v j) (v (j + 1) - 1) (v i) (v (i + 1) - 1) (R i)
    ((L i).drop (j + 2))

variable {k}

/-! ### The 2-functor -/

/-- The isomorphisms `ι` of the images of words with their ladders carry the unit constraint of
`Φ` to the identity foam. -/
abbrev _root_.FurtherTheory.Foamation.RespectsUnit
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (ι : ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      Φ.map (glWord k w lam mu hw t) ≅
        webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t) : Prop :=
  ∀ lam, (ι [] lam lam rfl 0).inv ≫
      Φ.map₂ (glMatrix 1 (glWord k [] lam lam rfl 0) (𝟙 (glWeight k lam))) ≫
        (Φ.mapId (glWeight k lam)).hom =
    foamMatrix 1 (webSum _ _ (rungWord n [] lam) 0) (𝟙 (Φ.obj (glWeight k lam)))

/-- The isomorphisms `ι` of the images of words with their ladders carry the composition
constraint of `Φ` to the identity foam from the ladder of a concatenation to the composite of the
two ladders. -/
abbrev _root_.FurtherTheory.Foamation.RespectsComposition
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (ι : ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      Φ.map (glWord k w lam mu hw t) ≅
        webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t) : Prop :=
  ∀ w v lam mu nu (hw : wordAct (act (glRoot m)) w lam = mu)
      (hv : wordAct (act (glRoot m)) v mu = nu) (s t : ℤ),
    (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
      Φ.map₂ (glMatrix 1 (glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
        (glWord k w lam mu hw s ≫ glWord k v mu nu hv t)) ≫
      (Φ.mapComp (glWord k w lam mu hw s) (glWord k v mu nu hv t)).hom ≫
        (ι w lam mu hw s).hom ▷ Φ.map (glWord k v mu nu hv t) ≫
          webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) s ◁
            (ι v mu nu hv t).hom =
      foamMatrix 1 (webSum _ _ (rungWord n (v ++ w) lam) (s + t))
        (webSum _ _ (rungWord n w lam) s ≫ webSum _ _ (rungWord n v mu) t)

/-! ### Classes of webs -/

section Grothendieck

variable (k)

/-- The structure of `ℚ(q)` over `ℤ[T, T⁻¹]` in which `T`, the shift of `nFoam`, is
`q⁻¹`. -/
abbrev shiftAlgebra : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) :=
  (QuantumGroup.UdotOver.laurentEval (RatFunc ℚ) QuantumGroup.Udot.indeterminate⁻¹).toAlgebra

attribute [local instance] shiftAlgebra

/-- The split Grothendieck group of the category of 1-morphisms of `nFoam` between two objects,
a module over `ℤ[q, q⁻¹]` with `q` acting as the grading shift.  Over a field the images of
idempotents that are adjoined change nothing (`Supplements.exists_linearEquiv`).

See more: khovanov-lauda-iii p.42
See more: queffelec-rose-athfraksl-n-foam p.98
Convention: images of idempotents are adjoined, as in `SplitGrothendieck`, which over a field gives the same group; the variable `T` of `LaurentPolynomial ℤ` is the shift `{1}` of the library, the source's `q⁻¹`. -/
abbrev FoamK0 (a b : NFoam k n) : Type _ :=
  (SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted (NFoamDiagrams k n))) ⟶
    SplitGrothendieck.mk b.as

section Target

universe w v u'

variable {B : Type u'} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The split Grothendieck group of the category of 1-morphisms between two objects of a graded
additive 2-category, with scalars extended from `ℤ[q, q⁻¹]` to `ℚ(q)`. -/
def K0Rat (a b : FormalSums (Shifted B)) : Type _ :=
  TensorProduct (LaurentPolynomial ℤ) (RatFunc ℚ)
    ((SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b.as)

instance (a b : FormalSums (Shifted B)) : AddCommGroup (K0Rat a b) :=
  TensorProduct.addCommGroup

instance (a b : FormalSums (Shifted B)) : Module (RatFunc ℚ) (K0Rat a b) :=
  TensorProduct.leftModule

/-- The class over `ℚ(q)` of a 1-morphism of a graded additive 2-category, a formal sum of shifted
1-morphisms. -/
def K0Rat.of {a b : FormalSums (Shifted B)} (F : a ⟶ b) : K0Rat a b :=
  TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ)
    (KTheory.SplitK0.of ((Idempotents.toKaroubi _).obj F) :
      (SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b.as)

/-- An element of the split Grothendieck group, with coefficients in `ℤ[q, q⁻¹]`, as a class over
`ℚ(q)`. -/
def K0Rat.ofIntegral {a b : FormalSums (Shifted B)}
    (x : (SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b.as) :
    K0Rat a b :=
  TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ) x

/-- The composition of classes over `ℚ(q)`: the bilinear extension of the composition of the split
Grothendieck category. -/
def K0Rat.comp (a b c : FormalSums (Shifted B)) :
    K0Rat a b →ₗ[RatFunc ℚ] K0Rat b c →ₗ[RatFunc ℚ] K0Rat a c :=
  let o (x : FormalSums (Shifted B)) : SplitGrothendieck (Shifted B) := SplitGrothendieck.mk x.as
  LinearMap.liftBaseChange (M := o a ⟶ o b)
    (N := TensorProduct (LaurentPolynomial ℤ) (RatFunc ℚ) (o b ⟶ o c) →ₗ[RatFunc ℚ]
      TensorProduct (LaurentPolynomial ℤ) (RatFunc ℚ) (o a ⟶ o c)) (RatFunc ℚ)
    ((LinearMap.baseChangeHom (LaurentPolynomial ℤ) (RatFunc ℚ) _ _).comp
      (Linear.comp (S := LaurentPolynomial ℤ) (o a) (o b) (o c)))

end Target

/-- The split Grothendieck group of `nFoam` between two objects, that is, of the category of
1-morphisms with images of idempotents adjoined, with scalars extended from `ℤ[q, q⁻¹]` to `ℚ(q)`,
the field of `U̇_q`, as Khovanov and Lauda do for the categorified quantum group. Over a field the
idempotents change nothing: it is the split Grothendieck group of the category of 1-morphisms
itself, with scalars extended, by `Supplements.exists_linearEquiv_rat`.

See more: khovanov-lauda-iii p.43
See more: queffelec-rose-athfraksl-n-foam p.98
Convention: `q` is Queffelec–Rose's shift `q^d W`, `{-1}` in the library, so Khovanov–Lauda's `q = {1}` is `q⁻¹` here: their shifts have the opposite sign, and the relations of `U̇_q` are symmetric in `q` and `q⁻¹`; images of idempotents are adjoined first, as in `K₀(U̇)`: over a field the same group. -/
abbrev FoamK0Rat (a b : NFoam k n) : Type _ :=
  K0Rat a b

variable {k}

/-- The class over `ℤ[q, q⁻¹]` of a 1-morphism of `nFoam`, a formal sum of shifted webs. -/
def foamIntegralClass {a b : NFoam k n} (F : a ⟶ b) : FoamK0 k a b :=
  KTheory.SplitK0.of ((Idempotents.toKaroubi _).obj F)

/-- The class over `ℚ(q)` of a 1-morphism of `nFoam`, a formal sum of shifted webs. -/
def foamClass {a b : NFoam k n} (F : a ⟶ b) : FoamK0Rat k a b :=
  K0Rat.of F

end Grothendieck

/-- The element `w 1_λ` of `U̇_q(gl_m)` of a word `w` in `E_i` and `F_i`; the last letter acts
first. -/
def glUdotWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) : GlUdotHom lam mu :=
  QuantumGroup.UdotOver.divWord (QuantumGroup.glCartan m) (glRoot m)
    (QuantumGroup.ReductiveDatum.gl m).coroot (RatFunc ℚ) QuantumGroup.Udot.indeterminate
    (w.map fun l => (l.1, l.2, 1)) lam mu (by
      subst hw
      induction w with
      | nil => simp [QuantumGroup.Udot.wtDiv]
      | cons l w ih =>
        simp only [List.map_cons, wordAct_cons, act, ← ih]
        simp [QuantumGroup.Udot.wtDiv]
        abel)

/-- The morphisms from `λ` to `μ` of the integral form `AU̇` of `U̇_q(gl_m)`. -/
abbrev GlIntegralHom (lam mu : Fin m → ℤ) : Type _ :=
  QuantumGroup.AUdot.Hom (QuantumGroup.glCartan m) (glRoot m)
    (QuantumGroup.ReductiveDatum.gl m).coroot lam mu

variable (k) in
/-- The 1-morphism `E_s 1_λ{t}` of a signed sequence with divided powers `s` and a shift `t`, in the
idempotent completion of the graded additive categorified quantum group of `gl_m`. -/
def glDivWord (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hs : lam + QuantumGroup.Udot.wtDiv (glRoot m) s = mu) (t : ℤ) :
    Idempotents.Karoubi (glWeight k lam ⟶ glWeight k mu) :=
  have hα (i j : Fin (m - 1)) : (QuantumGroup.ReductiveDatum.gl m).coroot i (glRoot m j) =
      (QuantumGroup.glCartan m).cartan i j :=
    (QuantumGroup.ReductiveDatum.gl m).coroot_root i j
  have hQ0 (i : Fin (m - 1)) : glQ k m i i = 0 := if_pos rfl
  (KacMoody.U.completedShift k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m) hα hQ0 (glQ_isWeightedHomogeneous k) lam mu t).obj
    (KacMoody.U.dividedPower k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (QuantumGroup.glCartan m) hα hQ0 (glQ_isWeightedHomogeneous k) s lam mu hs)

section Target

universe w v u'

variable {B : Type u'} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The linear maps `γ` are the homomorphism from `U̇_q(gl_m)` to split Grothendieck groups that the
2-functor `Φ` gives: on the integral form `AU̇` they respect identities and products, have values
with coefficients in `ℤ[q, q⁻¹]` and take `q⁻ᵗ E_s 1_λ`, for each product of divided powers `E_s`
and each `t`, to the class of the image under `Φ` of the 1-morphism `E_s 1_λ{t}`. For the identity
2-functor they are the homomorphism of Khovanov and Lauda
(`FoamCat.exists_isDecategorification_id_iff`). A 2-functor that is additive and keeps the shifts of
identities has exactly one (`FoamCat.existsUnique_isDecategorification`).

See more: queffelec-rose-athfraksl-n-foam p.43
See more: khovanov-lauda-iii p.43
See more: queffelec-rose-athfraksl-n-foam p.34
Convention: gradings as in Queffelec–Rose, opposite to Khovanov–Lauda's: `q` is Queffelec–Rose's shift `{1}`, in the library `{-1}`, and Khovanov–Lauda's is `q⁻¹`, as the relations of `U̇_q` are symmetric; their `γ` is the case of `gl_m` and the identity, with scalars extended to `ℚ(q)` as in their (3.71). -/
structure IsDecategorification
    (Φ : Pseudofunctor (CategorifiedGl k m) (FormalSums (Shifted B)))
    (γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))) : Prop where
  /-- `1_λ` goes to the identity. -/
  map_one : ∀ lam, γ lam lam (QuantumGroup.AUdot.one _ _ _ lam : GlIntegralHom lam lam).1 =
    K0Rat.ofIntegral (𝟙 _)
  /-- Products go to composites. -/
  map_comp : ∀ lam mu nu (x : GlIntegralHom mu nu) (y : GlIntegralHom lam mu),
    γ lam nu (QuantumGroup.AUdot.comp _ _ _ lam mu nu x y).1 =
      K0Rat.comp _ _ _ (γ lam mu y.1) (γ mu nu x.1)
  /-- The integral form goes to classes with coefficients in `ℤ[q, q⁻¹]`. -/
  map_integral : ∀ lam mu (x : GlIntegralHom lam mu), γ lam mu x.1 ∈ Set.range K0Rat.ofIntegral
  /-- Products of divided powers go to the classes of their 1-morphisms, multiplication by `q⁻¹`
  to the shift by `1`. -/
  map_divWord : ∀ s lam mu hs (t : ℤ), γ lam mu ((LaurentPolynomial.T (-t) : LaurentPolynomial ℤ) •
      (QuantumGroup.AUdot.divWord _ _ _ s lam mu hs : GlIntegralHom lam mu)).1 =
    K0Rat.ofIntegral (KTheory.SplitK0.of (((Idempotents.functorExtension₂ _ _).obj
      (Φ.mapFunctor _ _)).obj (glDivWord k s lam mu hs t)))

end Target

end FoamCat

namespace FurtherTheory.Foamation

open FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### The generators of Queffelec and Rose and their images -/

variable (k) in
/-- The unit by which a generating diagram is multiplied to give the generator of Queffelec and
Rose of the same shape: the inverse of the sign `glBubble` for the cup `η'`, the sign for the cap
`ε'` and `1` for the other generators. -/
def sourceScalar : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)) → kˣ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) => (glBubble k m lam i)⁻¹
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) => glBubble k m lam i
  | _ => 1

variable (k) in
/-- The combination of diagrams that presents the generator of Queffelec and Rose with the shape of
the generating diagram `g`: that diagram multiplied by `sourceScalar`. -/
def sourceDiagram (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) :
    PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) :=
  (sourceScalar k g : k) • FreeAlgebra.ι k ([], g, [])

variable (k) in
/-- The generator of Queffelec and Rose with the shape of the generating diagram `g`, as a
2-morphism of the categorified quantum group of `gl_m` from its bottom boundary shifted by `s` to
its top boundary shifted by `t`, between the weight `λ` of its right region and the weight `μ` of
its left region: a dot on `E_i`, a crossing `E_i E_j ⇒ E_j E_i`, the cups `1 ⇒ F_i E_i` and
`1 ⇒ E_i F_i` and the caps `E_i F_i ⇒ 1` and `F_i E_i ⇒ 1`. The first four are the generating
diagrams `g` themselves, while `1 ⇒ E_i F_i` is the cup `η'` divided and `F_i E_i ⇒ 1` the cap
`ε'` multiplied by the sign `glBubble` at their weight, so that the dotted bubbles of degree zero
are identities, as the source asks. It is the generator of the source: the isomorphism of the
categorified quantum group of `gl_m` with copies of the 2-category `U_Q(sl_m)` of Cautis and Lauda
takes it to their generating diagram of the same shape
(`FoamCat.CautisLauda.exists_isIsomorphism_sourceGenerator`).

See more: queffelec-rose-athfraksl-n-foam p.33
See more: queffelec-rose-athfraksl-n-foam p.34
See more: queffelec-rose-athfraksl-n-foam p.39
Convention: dots and crossings of downward strands are left out, being mates of these; the presentation's own bubbles of degree zero are the signs `glBubble`, and this rescaling makes them identities; `0` unless `s - t` is the degree of the generator. -/
def sourceGenerator (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (mu : Fin m → ℤ) (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ) :
    glWord k (g.dom leftDom) (g.reg leftReg) mu hd s ⟶
      glWord k (g.cod leftCod) (g.reg leftReg) mu hc t :=
  glMatrix (sourceDiagram k g) _ _

variable (k) in
/-- The foam that Queffelec and Rose draw for each of their generators at the weight `λ` of its
right region, with `b = λ_{i+1}`: a dot on the rung, the seam crossings and exchanges of sheets,
`(-1)^(b+1)` times `cupFE`, `(-1)^b` times `capEF`, and `cupEF`, `capFE` with coefficient `1`. -/
def sourceFoam :
    Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)) → FoamCell k :=
  Sum.elim (fun (i, lam) =>
      dotFoam k ((labels lam).take i) (lam (leftUpright i)).toNat
        ((lam (rightUpright i)).toNat - 1) ((labels lam).drop (i + 2))) <|
    Sum.elim (fun (i, j, lam) => crossFoam k i j lam) <|
    Sum.elim (fun (i, lam) => (-1 : k) ^ ((lam (rightUpright i)).toNat + 1) •
      cupFEFoam k ((labels lam).take i) (lam (leftUpright i)).toNat
        ((lam (rightUpright i)).toNat - 1) ((labels lam).drop (i + 2))) <|
    Sum.elim (fun (i, lam) => (-1 : k) ^ (lam (rightUpright i)).toNat •
      capEFFoam k ((labels lam).take i) ((lam (leftUpright i)).toNat - 1)
        (lam (rightUpright i)).toNat ((labels lam).drop (i + 2))) <|
    Sum.elim (fun (i, lam) =>
      cupEFFoam k ((labels lam).take i) ((lam (leftUpright i)).toNat - 1)
        (lam (rightUpright i)).toNat ((labels lam).drop (i + 2)))
      fun (i, lam) =>
        capFEFoam k ((labels lam).take i) (lam (leftUpright i)).toNat
          ((lam (rightUpright i)).toNat - 1) ((labels lam).drop (i + 2))

/-- The image in `nFoam` of the generator `sourceGenerator g` of Queffelec and Rose, as a
2-morphism between the webs of its two sides with shifts `s` and `t`, on objects `a`, `b` that
stand for the weights of its right and left regions, by their formula: at the weight `λ` of the
right region, with `b = λ_{i+1}`, a dot goes to a dot on the rung, a crossing of one colour to
cap and cup between four seam crossings, other crossings to exchanges of the sheets, the cup
`1 ⇒ F_i E_i` to `(-1)^(b+1)` times `cupFE`, the cap `E_i F_i ⇒ 1` to `(-1)^b` times `capEF`, and
the cup `1 ⇒ E_i F_i` and the cap `F_i E_i ⇒ 1` to `cupEF` and `capFE` with coefficient `1`. It
is zero if a region is not `n`-bounded, as then one of the webs is the empty sum, and if `s - t`
is not the degree. There is a 2-functor with these values on the generators:
`FoamCat.exists_isFoamation`. The image of a crossing of one colour squares to zero, and a dot
slides through it up to the identity (`FurtherTheory.Foamation.crossImage_sq`,
`FurtherTheory.Foamation.crossImage_dot`).

See more: queffelec-rose-athfraksl-n-foam p.99
See more: queffelec-rose-athfraksl-n-foam p.100
See more: queffelec-rose-athfraksl-n-foam p.124
Convention: the sheet of the smaller index in back; `0` where a weight is not `n`-bounded, the degrees differ or `a`, `b` are not joined by the two webs, as when they are not the objects of those weights. -/
def sourceImage (a b : NFoam k n)
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) (s t : ℤ) :
    webSum a b (rungWord n (g.dom leftDom) (g.reg leftReg)) s ⟶
      webSum a b (rungWord n (g.cod leftCod) (g.reg leftReg)) t :=
  foamMatrix (sourceFoam k g) _ _

/-! ### Graded 2-functors -/

section Shift

universe w v u'

variable {B : Type u'} [Bicategory.{w, v} B] [∀ x y : B, Preadditive (x ⟶ y)] [Grading B]
  {a b c : FormalSums (Shifted B)}

attribute [local instance] Shifted.formalSumsHomShift

/-- Translating each summand of the left factor of a composite translates each summand of the
composite. -/
theorem shift_comp (F : a ⟶ b) (G : b ⟶ c) (t : ℤ) : (F⟦t⟧ ≫ G) = (F ≫ G)⟦t⟧ :=
  congrArg (Mat_.mk (F.ι × G.ι))
    (funext fun p => Prod.ext rfl (add_right_comm (F.X p.1).2 t (G.X p.2).2))

/-- Translating each summand of the right factor of a composite translates each summand of the
composite. -/
theorem comp_shift (F : a ⟶ b) (G : b ⟶ c) (t : ℤ) : F ≫ G⟦t⟧ = (F ≫ G)⟦t⟧ :=
  congrArg (Mat_.mk (F.ι × G.ι))
    (funext fun p => Prod.ext rfl (add_assoc (F.X p.1).2 (G.X p.2).2 t).symm)

end Shift

attribute [local instance] Shifted.formalSumsHomShift

/-- `Φ` is a 2-functor of graded additive `k`-linear 2-categories: on each category of
1-morphisms it is linear and additive and commutes with the grading shifts, by isomorphisms that
are natural, respect the zero and sum of shifts (`CategoryTheory.Functor.CommShift`) and are
compatible with the composition constraint when the left or the right factor of a composite is
shifted. As a 2-morphism from `f{t}` to `g{t'}` has degree `t - t'`, it preserves degrees. It is the
same to ask that the additive linear 2-functor `Φ` extends to the 2-morphisms of all degrees
(`FurtherTheory.Foamation.isGradedTwoFunctor_iff_exists_allDegrees`).

See more: queffelec-rose-athfraksl-n-foam p.46
See more: khovanov-lauda-iii p.39
Convention: shifts translate the summands of formal sums, so shifting a factor of a composite equals shifting the composite, the identifications being `shift_comp` and `comp_shift`. -/
structure IsGradedTwoFunctor (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)) : Prop where
  /-- The combination `r η + θ`, formed entry by entry, goes to the combination of the images. -/
  map₂_linear : ∀ {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G),
    (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
      ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1
  /-- Its functors between the categories of 1-morphisms take finite direct sums to direct
  sums. -/
  additive : ∀ a b : CategorifiedGl k m, (Φ.mapFunctor a b).Additive
  /-- It commutes with the grading shifts naturally, coherently and compatibly with
  composition. -/
  commShift : ∃ c : ∀ a b : CategorifiedGl k m, (Φ.mapFunctor a b).CommShift ℤ,
    (∀ (a b d : CategorifiedGl k m) (F : a ⟶ b) (G : b ⟶ d) (t : ℤ),
      Φ.map₂ (eqToHom (shift_comp F G t)) ≫ ((c a d).commShiftIso t).hom.app (F ≫ G) ≫
          ((Φ.mapComp F G).hom)⟦t⟧' =
        (Φ.mapComp (F⟦t⟧) G).hom ≫ ((c a b).commShiftIso t).hom.app F ▷ Φ.map G ≫
          eqToHom (shift_comp (Φ.map F) (Φ.map G) t)) ∧
    ∀ (a b d : CategorifiedGl k m) (F : a ⟶ b) (G : b ⟶ d) (t : ℤ),
      Φ.map₂ (eqToHom (comp_shift F G t)) ≫ ((c a d).commShiftIso t).hom.app (F ≫ G) ≫
          ((Φ.mapComp F G).hom)⟦t⟧' =
        (Φ.mapComp F (G⟦t⟧)).hom ≫ Φ.map F ◁ ((c b d).commShiftIso t).hom.app G ≫
          eqToHom (comp_shift (Φ.map F) (Φ.map G) t)

/-- A foamation 2-functor: a graded additive linear 2-functor from the categorified quantum group
of `gl_m` to `nFoam` that sends an `n`-bounded weight to its sequence and every other weight to
the zero object and, up to isomorphisms compatible with its unit and composition constraints, a
word in `E_i`, `F_i` with shift `t` to its ladder with shift `t`, which is the empty sum where a
weight on the way is not `n`-bounded, and each generator of Queffelec and Rose to their foam. Any
two of them are equivalent (`FurtherTheory.Foamation.IsFoamationTwoFunctor.nonempty_equivalence`).
On classes in the split Grothendieck groups each gives the skew Howe functor of Cautis, Kamnitzer
and Morrison, followed by the passage from webs to their classes
(`FurtherTheory.Foamation.exists_liftsSkewHowe`). Extended to images of idempotents, it sends a
product of divided powers, if the weights on the way are `n`-bounded, to the ladder whose rungs have
the exponents as labels (`FurtherTheory.ThickWebs.nonempty_divPow_iso`).

See more: queffelec-rose-athfraksl-n-foam p.99
See more: queffelec-rose-athfraksl-n-foam p.124
See more: ckm-webs-quantum-skew p.4
Convention: over any commutative ring, with one copy of `sl_m` for each sum of the labels; the values on the listed generators determine those on all diagrams. -/
structure IsFoamationTwoFunctor (n : ℕ) (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)) :
    Prop where
  /-- It is linear and additive and commutes with shifts. -/
  isGradedTwoFunctor : IsGradedTwoFunctor Φ
  /-- A weight goes to its sequence or to the zero object. -/
  obj_weight : ∀ lam, Φ.obj (glWeight k lam) = foamObj k n lam
  /-- The images of 1-morphisms and of the generators. -/
  images : ∃ ι : ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      Φ.map (glWord k w lam mu hw t) ≅
        webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t,
    RespectsUnit ι ∧ RespectsComposition ι ∧
    ∀ (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
        (mu : Fin m → ℤ)
        (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
        (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ),
      (ι (g.dom leftDom) (g.reg leftReg) mu hd s).inv ≫
        Φ.map₂ (sourceGenerator k g mu hd hc s t) ≫
          (ι (g.cod leftCod) (g.reg leftReg) mu hc t).hom =
        sourceImage (Φ.obj (glWeight k (g.reg leftReg))) (Φ.obj (glWeight k mu)) g s t

/-- A foamation, short for a foamation 2-functor, in the results on the complexes of links: a
2-representation of the categorified quantum group of `gl_m` on `nFoam`, linear on 2-morphisms,
additive on 1-morphisms and compatible with the grading shifts, that takes weights, words and
generators to the sequences, ladders and foams of Queffelec and Rose.  There is one for all `n` and
`m` and over every commutative ring (`FoamCat.exists_isFoamation`). Any two are equivalent
2-functors (`FoamCat.IsFoamation.nonempty_equivalence`).  It is a foamation 2-functor, with the laws
written out (`FoamCat.isFoamation_iff_isFoamationTwoFunctor`).

See more: queffelec-rose-athfraksl-n-foam p.99
See more: queffelec-rose-athfraksl-n-foam p.124
See more: ckm-webs-quantum-skew p.4
Convention: the same notion as `IsFoamationTwoFunctor`: the source's 2-representation, linear and additive, over any commutative ring, with one copy of `sl_m` for each sum of the labels; 2-morphisms preserve the degree, and shifts commute naturally and coherently. -/
structure _root_.FoamCat.IsFoamation (n : ℕ) (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)) :
    Prop where
  /-- It is linear and additive and commutes with shifts. -/
  isGradedTwoFunctor : IsGradedTwoFunctor Φ
  /-- A weight goes to its sequence or to the zero object. -/
  obj_weight : ∀ lam, Φ.obj (glWeight k lam) = foamObj k n lam
  /-- The images of 1-morphisms, compatible with units and composition, and of the generators. -/
  images : ∃ ι : ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
      Φ.map (glWord k w lam mu hw t) ≅
        webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t,
    (∀ lam, (ι [] lam lam rfl 0).inv ≫
        Φ.map₂ (glMatrix 1 (glWord k [] lam lam rfl 0) (𝟙 (glWeight k lam))) ≫
          (Φ.mapId (glWeight k lam)).hom =
      foamMatrix 1 (webSum _ _ (rungWord n [] lam) 0) (𝟙 (Φ.obj (glWeight k lam)))) ∧
    (∀ w v lam mu nu (hw : wordAct (act (glRoot m)) w lam = mu)
        (hv : wordAct (act (glRoot m)) v mu = nu) (s t : ℤ),
      (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
        Φ.map₂ (glMatrix 1 (glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
          (glWord k w lam mu hw s ≫ glWord k v mu nu hv t)) ≫
        (Φ.mapComp (glWord k w lam mu hw s) (glWord k v mu nu hv t)).hom ≫
          (ι w lam mu hw s).hom ▷ Φ.map (glWord k v mu nu hv t) ≫
            webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) s ◁
              (ι v mu nu hv t).hom =
        foamMatrix 1 (webSum _ _ (rungWord n (v ++ w) lam) (s + t))
          (webSum _ _ (rungWord n w lam) s ≫ webSum _ _ (rungWord n v mu) t)) ∧
    ∀ (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
        (mu : Fin m → ℤ)
        (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
        (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ),
      (ι (g.dom leftDom) (g.reg leftReg) mu hd s).inv ≫
        Φ.map₂ (sourceGenerator k g mu hd hc s t) ≫
          (ι (g.cod leftCod) (g.reg leftReg) mu hc t).hom =
        sourceImage (Φ.obj (glWeight k (g.reg leftReg))) (Φ.obj (glWeight k mu)) g s t

section

variable {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} (h : IsFoamation n Φ)
include h

/-- The maps of a foamation on 2-morphisms are linear. -/
theorem _root_.FoamCat.IsFoamation.map₂_linear {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k)
    (η θ ψ : F ⟶ G) (hψ : ∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) (p : (Φ.map F).ι)
    (q : (Φ.map G).ι) :
    (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1 :=
  h.isGradedTwoFunctor.map₂_linear r η θ ψ hψ p q

/-- The functors of a foamation between the categories of 1-morphisms are additive. -/
theorem _root_.FoamCat.IsFoamation.additive (a b : CategorifiedGl k m) :
    (Φ.mapFunctor a b).Additive :=
  h.isGradedTwoFunctor.additive a b

end

/-! ### Lifts of quantum skew Howe duality -/

variable (n) in
/-- The ladder of a word in `E_i` and `F_i` as a morphism of the spider: the single-rung ladders of
its letters one above the other, the last letter acting first; the empty word gives the vertical
strands at an `n`-bounded weight and zero at any other. Quantum skew Howe duality sends the word to
it (`FurtherTheory.Foamation.map_glUdotWord`).

See more: ckm-webs-quantum-skew p.3
See more: ckm-webs-quantum-skew p.23
Convention: rungs of label `1` only; a word through a weight that is not `n`-bounded gives `0`, as such weights are killed. -/
def ladderComposite : ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ),
    wordAct (act (glRoot m)) w lam = mu → (weightObj n lam ⟶ weightObj n mu)
  | [], lam, _, hw => if IsBounded n lam then eqToHom (congrArg (weightObj n) hw) else 0
  | l :: w, lam, mu, hw =>
    ladderComposite w lam _ rfl ≫ ladderRung n l.1 l.2 (wordAct (act (glRoot m)) w lam) mu hw

/-- `Φ` lifts the functor `S` of quantum skew Howe duality, that is, decategorifies to it: it is a
graded 2-functor that sends each weight to the object of its sequence of labels, the zero object
if it is not `n`-bounded, the maps `γ` are those that it gives on split Grothendieck groups, and
`γ` is `S` followed by the passage `ψ` from `sl_n` webs to classes in `nFoam`, which takes each
composite of one-rung ladders to the class of the same web. It is the same to ask that the image of
each word in `E_i` and `F_i` has the class of its ladder and that `γ` vanishes where `S` does
(`FurtherTheory.Foamation.liftsSkewHowe_iff`). For `n ≥ 2` and `m ≥ 1` there is such a 2-functor:
`FurtherProofs.exists_linear_foamation`.

See more: queffelec-rose-athfraksl-n-foam p.29
See more: ckm-webs-quantum-skew p.4
Convention: webs are read in `nFoam` through composites of one-rung ladders, whose span holds the image of `S`; that webs embed in the classes is not asked. -/
def LiftsSkewHowe (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n))
    (γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)))
    (S : SkewHoweFunctor n m) : Prop :=
  IsGradedTwoFunctor Φ ∧ (∀ lam, Φ.obj (glWeight k lam) = foamObj k n lam) ∧
  IsDecategorification Φ γ ∧
  ∃ ψ : ∀ lam mu : Fin m → ℤ, (weightObj n lam ⟶ weightObj n mu) →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)),
    (∀ w lam mu (hw : wordAct (act (glRoot m)) w lam = mu),
      ψ lam mu (ladderComposite n w lam mu hw) =
        foamClass (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
          (rungWord n w lam) 0)) ∧
    ∀ lam mu, γ lam mu = (ψ lam mu).comp (S.map lam mu)

end FurtherTheory.Foamation
