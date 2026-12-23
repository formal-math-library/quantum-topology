/-
The category of quiver Hecke algebras in the two parts of the library and the classes of divided powers.
-/
import Canon.Bridge.Proofs.Presented.GeneratorImage
import Canon.KacMoody.HalfDecategorification
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory

/-!
# The category `B` in the two parts of the library

The presentation of the monoidal category of quiver Hecke algebras by slices maps to the category
`KacMoody.B` generator by generator. On classes this gives ring maps from the Grothendieck rings
of the presentation to `KacMoody.B.K0` and `KacMoody.B.gradedK0`, which send the divided powers
to the divided powers.

## Main definitions

* `KacMoody.QuiverHeckeBridge.image`: the images of the generators.
* `KacMoody.QuiverHeckeBridge.k0Hom`, `KacMoody.QuiverHeckeBridge.gradedK0Hom`: the ring maps.

## Main statements

* `KacMoody.QuiverHeckeBridge.k0Hom_dividedPower`,
  `KacMoody.QuiverHeckeBridge.gradedK0Hom_dividedPower`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

universe u w

namespace PresentedBicategory

variable {X : Type*} {L : Type*} {G : Type*} {k : Type*} [CommRing k] {act : L → X → X}
  {reg : G → X} {dom cod : G → List L} {R : X → List L → List L → Set (PreCell k L G)}
  {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}

/-- A span of diagrams congruent to an idempotent one is idempotent. -/
theorem cell_idem_of_congr (e : f = g) {m n : PreCell k L G}
    {hm : m ∈ cells k act reg dom cod a.as f.1 f.1} {hn : n ∈ cells k act reg dom cod a.as g.1 g.1}
    (h : m - n ∈ ideal k act reg dom cod R a.as f.1 f.1)
    (hn' : cell g g n hn ≫ cell g g n hn = cell g g n hn) :
    cell f f m hm ≫ cell f f m hm = cell f f m hm := by
  subst e
  rw [cell_eq_cell_iff.2 h]
  exact hn'

/-- Summands cut out by congruent spans of diagrams have the same class. -/
theorem classOfIdem_cell_congr (e : f = g) {m n : PreCell k L G}
    {hm : m ∈ cells k act reg dom cod a.as f.1 f.1} {hn : n ∈ cells k act reg dom cod a.as g.1 g.1}
    (h : m - n ∈ ideal k act reg dom cod R a.as f.1 f.1)
    (he : cell f f m hm ≫ cell f f m hm = cell f f m hm)
    (he' : cell g g n hn ≫ cell g g n hn = cell g g n hn) :
    SplitGrothendieck.classOfIdem f (cell f f m hm) he =
      SplitGrothendieck.classOfIdem g (cell g g n hn) he' := by
  subst e
  exact SplitGrothendieck.classOfIdem_congr _ (cell_eq_cell_iff.2 h) _ _

/-- Shifted summands cut out by congruent spans of diagrams have the same class. -/
theorem classOfShiftedIdem_cell_congr [Grading (PresentedBicategory k act reg dom cod R)]
    (e : f = g) {t t' : ℤ} (ht : t = t') {m n : PreCell k L G}
    {hm : m ∈ cells k act reg dom cod a.as f.1 f.1} {hn : n ∈ cells k act reg dom cod a.as g.1 g.1}
    (h : m - n ∈ ideal k act reg dom cod R a.as f.1 f.1)
    (he : cell f f m hm ≫ cell f f m hm = cell f f m hm)
    (he' : cell g g n hn ≫ cell g g n hn = cell g g n hn)
    (hd : cell f f m hm ∈ Grading.deg f f 0) (hd' : cell g g n hn ∈ Grading.deg g g 0) :
    SplitGrothendieck.classOfShiftedIdem f t (cell f f m hm) he hd =
      SplitGrothendieck.classOfShiftedIdem g t' (cell g g n hn) he' hd' := by
  subst e ht
  exact SplitGrothendieck.classOfIdem_congr _ (Subtype.ext (cell_eq_cell_iff.2 h)) _ _

end PresentedBicategory

namespace KacMoody.QuiverHeckeBridge

variable {I : Type u} {k : Type w} [CommRing k] {Γ : Type*} [AddCommGroup Γ]
  (deg : Canon.QuiverHecke.Generator I → Γ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The image of a generator. -/
def generator : Canon.QuiverHecke.Generator I → PreCell k I (HalfGen I)
  | .dot i => halfDot k [] i []
  | .cross i j => halfCross k [] i j []

/-- The images of the generators of the presentation by slices. -/
def image : Canon.TwoPresentation.GeneratorImage (Canon.QuiverHecke.presentation deg Q)
    (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod where
  obj _ := ()
  letter := id
  act_obj _ _ := rfl
  map _ := generator
  map_mem _ g := by
    cases g with
    | dot i => simpa [Canon.QuiverHecke.Generator.source, Canon.QuiverHecke.Generator.target,
        generator] using halfDot_mem_cells (k := k) [] i []
    | cross i j => simpa [Canon.QuiverHecke.Generator.source, Canon.QuiverHecke.Generator.target,
        generator] using halfCross_mem_cells (k := k) [] i j []

/-- The image of a dot. -/
@[simp]
theorem onDiagrams_dotAt (x : PUnit.{1}) (l : List I) (i : I) (r : List I) :
    (image deg Q).onDiagrams x (Canon.QuiverHecke.dotAt k deg l i r) = halfDot k l i r := by
  refine ((image deg Q).onDiagrams_slice x l (.dot i) r).trans ?_
  simp [image, generator, halfDot, whisk_ι]

/-- The image of a crossing. -/
@[simp]
theorem onDiagrams_crossAt (x : PUnit.{1}) (l : List I) (i j : I) (r : List I) :
    (image deg Q).onDiagrams x (Canon.QuiverHecke.crossAt k deg l i j r) =
      halfCross k l i j r := by
  refine ((image deg Q).onDiagrams_slice x l (.cross i j) r).trans ?_
  simp [image, generator, halfCross, whisk_ι]

/-- The two values of a polynomial in two variables agree. -/
theorem evalPair_eq_evalTwo {A : Type*} [Ring A] [Algebra k A] (p : MvPolynomial (Fin 2) k)
    (x y : A) : Canon.KLR.evalPair p x y = KLRAlgebra.evalTwo p 1 x y := by
  simp [Canon.KLR.evalPair, KLRAlgebra.evalTwo]

/-- The two values of a divided difference agree. -/
theorem dividedDiff_eq_divDiff {A : Type*} [Ring A] [Algebra k A] (p : MvPolynomial (Fin 2) k)
    (x y z : A) : Canon.KLR.dividedDiff p x y z = KLRAlgebra.divDiff p 1 x y z := by
  simp [Canon.KLR.dividedDiff, KLRAlgebra.divDiff, Finset.sum_mul]

variable {Q} (hQ0 : ∀ i, Q i i = 0)

include hQ0 in
/-- An algebra map that takes dots and crossings to those of `B` takes the quiver Hecke relations
to relations of `B`. -/
theorem relation_mem_ideal (f : (Canon.QuiverHecke.quiver deg).DiagramAlgebra k →ₐ[k]
      PreCell k I (HalfGen I))
    (hd : ∀ l i r, f (Canon.QuiverHecke.dotAt k deg l i r) = halfDot k l i r)
    (hc : ∀ l i j r, f (Canon.QuiverHecke.crossAt k deg l i j r) = halfCross k l i j r)
    (x : PUnit.{1}) (s t : List I) (r : (Canon.QuiverHecke.quiver deg).DiagramAlgebra k)
    (h : Canon.QuiverHecke.Relation deg Q x s t r) :
    f r ∈ ideal k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod (fun _ x y => halfRel k Q x y) () s t := by
  have hm : ∀ {u v : List I} {ρ : PreCell k I (HalfGen I)}, ρ ∈ halfRel k Q u v →
      ρ ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod (fun _ x y => halfRel k Q x y) () u v :=
    halfRel_mem_ideal fun _ _ => subset_rfl
  cases h with
  | nilHeckeLeft i =>
    rw [map_sub, map_sub, map_mul, map_mul, map_one, hd, hd, hc]
    exact hm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
  | nilHeckeRight i =>
    rw [map_sub, map_sub, map_mul, map_mul, map_one, hd, hd, hc, ← neg_mem_iff]
    exact hm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by abel⟩))))))
  | dotSlideLeft hij =>
    rw [map_sub, map_mul, map_mul, hd, hd, hc]
    exact hm (Or.inr (Or.inr (Or.inl ⟨_, _, hij, rfl, rfl, rfl⟩)))
  | dotSlideRight hij =>
    rw [map_sub, map_mul, map_mul, hd, hd, hc]
    exact hm (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hij, rfl, rfl, rfl⟩))))
  | crossSquare i j =>
    rw [map_sub, map_mul, Canon.KLR.map_evalPair, hd, hd, hc, hc]
    rcases eq_or_ne i j with rfl | hij
    · exact hm (Or.inr (Or.inl ⟨i, rfl, rfl, by simp [hQ0, Canon.KLR.evalPair]⟩))
    · exact hm (Or.inl ⟨i, j, hij, rfl, rfl, by rw [evalPair_eq_evalTwo]⟩)
  | braid i j l hil =>
    simp only [map_sub, map_mul, hc]
    exact hm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, by
      rcases eq_or_ne i l with rfl | hne
      · exact Or.inr ⟨hil rfl, (hil rfl).symm⟩
      · exact Or.inl hne, rfl, rfl, rfl⟩)))))))
  | braidDifference hij =>
    simp only [map_sub, map_mul, Canon.KLR.map_dividedDiff, hd, hc]
    exact hm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, _, hij, rfl, rfl, by rw [dividedDiff_eq_divDiff]⟩)))))))

include hQ0 in
/-- The quiver Hecke relations go to relations of `B`. -/
theorem image_relation (x : PUnit.{1}) (s t : List I)
    (r : (Canon.QuiverHecke.quiver deg).DiagramAlgebra k)
    (h : Canon.QuiverHecke.Relation deg Q x s t r) :
    (image deg Q).onDiagrams x r ∈ ideal k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod (fun _ x y => halfRel k Q x y) ()
        (s.map id) (t.map id) :=
  (List.map_id s).symm ▸ (List.map_id t).symm ▸
    relation_mem_ideal deg hQ0 ((image deg Q).onDiagrams x) (onDiagrams_dotAt deg Q x)
      (onDiagrams_crossAt deg Q x) x s t r h

/-- The map of diagrams to `B`. -/
def diagramMap : Canon.TwoPresentation.DiagramMap (Canon.QuiverHecke.presentation deg Q)
    (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
    (fun _ x y => halfRel k Q x y) :=
  (image deg Q).toDiagramMap (image_relation deg hQ0)

/-- The staircases of the two parts of the library agree when the entries do. -/
theorem staircase_eq_nilStair {A : Type*} [Ring A] (x y : ℕ → A) (n : ℕ)
    (h : ∀ a < n, x a = y a) : Canon.staircase x n = KLRAlgebra.nilStair y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Canon.initialProduct x n * _ = KLRAlgebra.nilDots y n * _
    congr 1
    · clear ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        show Canon.initialProduct x m * x m = KLRAlgebra.nilDots y m * y m
        rw [ihm fun a ha => h a (by omega), h m (by omega)]
    · exact ih fun a ha => h a (by omega)

/-- The longest words of the two parts of the library agree when the entries do. -/
theorem longestWord_eq_nilLong {A : Type*} [Ring A] (x y : ℕ → A) (n : ℕ)
    (h : ∀ a, a + 1 < n → x a = y a) :
    Canon.longestWord x n = KLRAlgebra.nilLong y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show _ * Canon.descendingWord x n = _ * KLRAlgebra.nilCyc y n
    congr 1
    · exact ih fun a ha => h a (by omega)
    · clear ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        show x m * Canon.descendingWord x m = y m * KLRAlgebra.nilCyc y m
        rw [ihm fun a ha => h a (by omega), h m (by omega)]

/-- The combinations of diagrams from a word to itself, as a subring. -/
def endCells (v : List I) : Subring (PreCell k I (HalfGen I)) where
  carrier := cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
    HalfGen.cod () v v
  mul_mem' := mul_mem_cells
  one_mem' := one_mem_cells _ _
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

variable {deg}

variable (k) in
/-- The dot on the strand `a` among `m` strands of colour `i`, and zero beyond them. -/
def strandDot (i : I) (m a : ℕ) : endCells (k := k) (List.replicate m i) :=
  ⟨if a + 1 ≤ m then oneDot k i a (m - 1 - a) else 0, by
    split
    · exact oneDot_mem_cells i (by omega)
    · exact zero_mem _⟩

variable (k) in
/-- The crossing of the strands `a`, `a + 1` among `m` strands of colour `i`, and zero beyond
them. -/
def strandCross (i : I) (m a : ℕ) : endCells (k := k) (List.replicate m i) :=
  ⟨if a + 2 ≤ m then oneCross k i a (m - 2 - a) else 0, by
    split
    · exact oneCross_mem_cells i (by omega)
    · exact zero_mem _⟩

variable (Q) in
/-- The class of a combination of diagrams from a word to itself, as a ring homomorphism. -/
def endCellsClass (v : List I) : endCells (k := k) v →+*
    (End (halfWord v : (PresentedBicategory.mk () :
    PresentedBicategory k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()))ᵐᵒᵖ where
  toFun a := MulOpposite.op (cell _ _ a.1 a.2)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The staircase of dots followed by the longest word in the crossings is the idempotent of
`B` up to relations. -/
theorem staircase_mul_longestWord (i : I) (m : ℕ) :
    ((Canon.staircase (strandDot k i m) m * Canon.longestWord (strandCross k i m) m :
        endCells (k := k) (List.replicate m i)) : PreCell k I (HalfGen I)) -
        halfStair k i m * halfLong k i m ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k Q x y) () (List.replicate m i) (List.replicate m i) := by
  have hR : ∀ x y, halfRel k Q x y ⊆ (fun _ x y => halfRel k Q x y) () x y :=
    fun _ _ => subset_rfl
  refine (cell_eq_cell_iff (f := halfWord (List.replicate m i))
    (g := halfWord (List.replicate m i))
    (hm := (Canon.staircase (strandDot k i m) m * Canon.longestWord (strandCross k i m) m :
      endCells (k := k) (List.replicate m i)).2)
    (hn := mul_mem_cells (halfStair_mem_cells i m) (halfLong_mem_cells i m))).1
      (MulOpposite.op_injective ?_)
  show endCellsClass Q _ _ = _
  rw [map_mul, Canon.map_staircase, Canon.map_longestWord, ← cls_of_mem
      (mul_mem_cells (halfStair_mem_cells i m) (halfLong_mem_cells i m)),
    cls_mul (halfStair_mem_cells i m) (halfLong_mem_cells i m), cls_halfStair hR, cls_halfLong]
  refine congrArg₂ (· * ·) (staircase_eq_nilStair _ _ m fun a ha => ?_)
    (longestWord_eq_nilLong _ _ m fun a ha => ?_)
  · exact ((cls_of_mem (R := fun _ x y => halfRel k Q x y) (strandDot k i m a).2).symm).trans
      (congrArg (cls _ _) (if_pos ha))
  · exact ((cls_of_mem (R := fun _ x y => halfRel k Q x y) (strandCross k i m a).2).symm).trans
      (congrArg (cls _ _) (if_pos ha))

/-- The image of the staircase of dots and the longest word in the crossings. -/
theorem map_staircaseLongest (f : (Canon.QuiverHecke.quiver deg).DiagramAlgebra k →ₐ[k]
      PreCell k I (HalfGen I))
    (hd : ∀ l i r, f (Canon.QuiverHecke.dotAt k deg l i r) = halfDot k l i r)
    (hc : ∀ l i j r, f (Canon.QuiverHecke.crossAt k deg l i j r) = halfCross k l i j r)
    (i : I) (m : ℕ) :
    f (Canon.QuiverHecke.dividedIdempotent k deg i m) =
      ((Canon.staircase (strandDot k i m) m * Canon.longestWord (strandCross k i m) m :
        endCells (k := k) (List.replicate m i)) : PreCell k I (HalfGen I)) := by
  rw [Subring.coe_mul, ← Subring.coe_subtype, Canon.map_staircase, Canon.map_longestWord,
    Canon.QuiverHecke.dividedIdempotent, Canon.GradedTwoQuiver.staircaseLongest, map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (Canon.map_staircase f.toRingHom _ _).trans (congrArg (Canon.staircase · m) ?_)
    funext a
    show f _ = (if a + 1 ≤ m then oneDot k i a (m - 1 - a) else 0)
    unfold Canon.GradedTwoQuiver.onStrands
    split
    · exact hd _ _ _
    · exact map_zero f
  · refine (Canon.map_longestWord f.toRingHom _ _).trans (congrArg (Canon.longestWord · m) ?_)
    funext a
    show f _ = (if a + 2 ≤ m then oneCross k i a (m - 2 - a) else 0)
    unfold Canon.GradedTwoQuiver.onStrands
    split
    · exact hc _ _ _ _
    · exact map_zero f

variable (Q) in
/-- The image of the idempotent of a divided power is the idempotent of `B` up to relations. -/
theorem onDiagrams_dividedIdempotent (x : PUnit.{1}) (i : I) (m : ℕ) :
    (image deg Q).onDiagrams x (Canon.QuiverHecke.dividedIdempotent k deg i m) -
        halfStair k i m * halfLong k i m ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k Q x y) () (List.replicate m i) (List.replicate m i) :=
  (map_staircaseLongest ((image deg Q).onDiagrams x) (onDiagrams_dotAt deg Q x)
    (onDiagrams_crossAt deg Q x) i m).symm ▸ staircase_mul_longestWord i m

section Ungraded

variable {C : Canon.GeneralizedCartanMatrix I} (P : Canon.TwoKacMoodyParameters C k)

/-- The map of the Grothendieck rings. -/
def k0Hom : Canon.TwoPresentation.MonoidalK0Ring (Canon.quiverHeckeCategory P) →+*
    B.K0 k P.Q where
  toFun x := (diagramMap (fun _ => (0 : PUnit.{1})) P.Q_self).toPathMap.k0Map
    PUnit.unit PUnit.unit x
  map_one' := (diagramMap _ P.Q_self).toPathMap.k0Map_one PUnit.unit
  map_mul' x y := (diagramMap _ P.Q_self).toPathMap.k0Map_mul x y
  map_zero' := map_zero ((diagramMap _ P.Q_self).toPathMap.k0Map PUnit.unit PUnit.unit)
  map_add' x y := map_add ((diagramMap _ P.Q_self).toPathMap.k0Map PUnit.unit PUnit.unit) x y

/-- The divided powers go to the divided powers. -/
theorem k0Hom_dividedPower (i : I) (m : ℕ) :
    k0Hom P (Canon.TwoPresentation.K0.of (Canon.quiverHeckeDividedPower P i m)) =
      B.divClass k P.Q i m := by
  let deg₀ : Canon.QuiverHecke.Generator I → PUnit.{1} := fun _ => 0
  let F := diagramMap deg₀ P.Q_self
  let M : (Canon.QuiverHecke.presentation deg₀ P.Q).ShiftedPath PUnit.unit PUnit.unit :=
    ⟨List.replicate m i, Subsingleton.elim _ _, 0⟩
  have e : F.word M = (halfWord (List.replicate m i) :
      (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
        (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k P.Q x y) ⟶ _) :=
    Subtype.ext (List.map_id _)
  have hsub : F.hom PUnit.unit (Canon.QuiverHecke.dividedIdempotent k deg₀ i m) -
      halfStair k i m * halfLong k i m ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k P.Q x y) () (M.path.map id) (M.path.map id) := by
    rw [List.map_id]
    exact onDiagrams_dividedIdempotent (deg := deg₀) P.Q PUnit.unit i m
  have hn' := halfDivCell_comp_self (R := fun _ x y => halfRel k P.Q x y) (fun _ _ => subset_rfl)
    i m
  exact (F.toPathMap_k0Map_summand M _ _ _ (cell_idem_of_congr e hsub hn')).trans
    (classOfIdem_cell_congr e hsub _ hn')

end Ungraded

section Graded

variable {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k) (C : QuantumGroup.CartanDatum I)
  (hC : ∀ i j, C.pairing i j = D.dot i j)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (P.Q i j) (-(2 * C.pairing i j)))

include hC in
/-- The images of the generators have the degrees of the generators. -/
theorem respectsDegree :
    (diagramMap (Canon.QuiverHecke.Generator.degree D) P.Q_self).RespectsDegree
      (halfDeg C.pairing) :=
  Canon.TwoPresentation.GeneratorImage.respectsDegree
    (F := image (Canon.QuiverHecke.Generator.degree D) P.Q)
        (image_relation _ P.Q_self) fun _ g => by
    cases g with
    | dot i => exact mem_homogeneousPart_of_eq (halfDot_mem_homogeneousPart _ [] i []) (hC i i)
    | cross a b =>
      exact mem_homogeneousPart_of_eq (halfCross_mem_homogeneousPart _ [] a b [])
        (congrArg Neg.neg (hC a b))

/-- The path map to the graded category. -/
def gradedPathMap :
    letI := B.grading k P.Q C hQ
    Canon.TwoPresentation.PathMap (Canon.gradedQuiverHeckeCategory P) (Shifted (B k P.Q)) :=
  (diagramMap (Canon.QuiverHecke.Generator.degree D) P.Q_self).toShiftedPathMap _
    (respectsDegree P C hC)

/-- The map of the Grothendieck rings of the graded categories. -/
def gradedK0Hom :
    Canon.TwoPresentation.MonoidalK0Ring (Canon.gradedQuiverHeckeCategory P) →+*
      B.gradedK0 k P.Q C hQ :=
  letI := B.grading k P.Q C hQ
  { toFun := fun x => (gradedPathMap P C hC hQ).k0Map PUnit.unit PUnit.unit x
    map_one' := (gradedPathMap P C hC hQ).k0Map_one PUnit.unit
    map_mul' := fun x y => (gradedPathMap P C hC hQ).k0Map_mul x y
    map_zero' := map_zero ((gradedPathMap P C hC hQ).k0Map PUnit.unit PUnit.unit)
    map_add' := fun x y =>
      map_add ((gradedPathMap P C hC hQ).k0Map PUnit.unit PUnit.unit) x y }

/-- The map is linear over the Laurent polynomials. -/
theorem gradedK0Hom_smul (c : LaurentPolynomial ℤ)
    (x : Canon.TwoPresentation.MonoidalK0Ring (Canon.gradedQuiverHeckeCategory P)) :
    gradedK0Hom P C hC hQ (c • x) = c • gradedK0Hom P C hC hQ x := by
  refine Eq.trans ?_ ((diagramMap (Canon.QuiverHecke.Generator.degree D)
    P.Q_self).toShiftedPathMap_k0Map_smul _ (respectsDegree P C hC) c x)
  refine congrArg (gradedK0Hom P C hC hQ) ?_
  show Canon.TwoPresentation.K0.laurentIso.symm
      (Canon.TwoPresentation.K0.laurentIso.toRingHom c) •
    (show Canon.TwoPresentation.K0 (Canon.gradedQuiverHeckeCategory P) PUnit.unit PUnit.unit
      from x) = _
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  rfl

include hC in
/-- The divided powers go to the divided powers, for symmetrizers that agree. -/
theorem gradedK0Hom_dividedPower (hd : ∀ i, D.d i = C.d i) (i : I) (m : ℕ) :
    gradedK0Hom P C hC hQ
        (Canon.TwoPresentation.K0.of (Canon.gradedQuiverHeckeDividedPower P i m)) =
      B.gradedDivClass k P.Q C hQ i m := by
  let deg₁ := Canon.QuiverHecke.Generator.degree D
  let F := diagramMap deg₁ P.Q_self
  let M : (Canon.QuiverHecke.presentation deg₁ P.Q).ShiftedPath PUnit.unit PUnit.unit :=
    ⟨List.replicate m i, Subsingleton.elim _ _, (D.d i : ℤ) * m.choose 2⟩
  let : Grading (PresentedBicategory k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod fun _ x y => halfRel k P.Q x y) := B.grading k P.Q C hQ
  have e : F.word M = (halfWord (List.replicate m i) :
      (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
        (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k P.Q x y) ⟶ _) :=
    Subtype.ext (List.map_id _)
  have hsub : F.hom PUnit.unit (Canon.QuiverHecke.dividedIdempotent k deg₁ i m) -
      halfStair k i m * halfLong k i m ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k P.Q x y) () (M.path.map id) (M.path.map id) := by
    rw [List.map_id]
    exact onDiagrams_dividedIdempotent (deg := deg₁) P.Q PUnit.unit i m
  have hn' := halfDivCell_comp_self (R := fun _ x y => halfRel k P.Q x y) (fun _ _ => subset_rfl)
    i m
  have ht : M.shift = B.divShift C i m := by rw [B.divShift, ← hd]
  refine (F.toShiftedPathMap_k0Map_summand _ (respectsDegree P C hC) M _ _ _
    (cell_idem_of_congr e hsub hn') ?_).trans ?_
  · exact mk_mem_grading_deg _ _ _ (respectsDegree P C hC _ _ _ _ _ (by
      exact ((Canon.QuiverHecke.isNilHeckeStrand P.Q_self i).staircaseLongest_mem
        (fun _ => rfl) (fun _ => rfl) PUnit.unit m)))
  · exact classOfShiftedIdem_cell_congr e ht hsub _ _ _ _

end Graded

end KacMoody.QuiverHeckeBridge
