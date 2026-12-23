/-
The sliced diagram of the pairing drawing.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.Invariant
import Canon.Homfly.GraphBasis.Proofs.Count.PairingExpression

/-!
# The word of the pairing

The drawing of the pairing is cut into slices: the lower coupon, the minima of the upper loops, the
crossings of their right strands behind the lower loops, those of their left strands in front, the
maxima of the lower loops, each from the first hole to the last, and the upper coupon.  The scalar
of this word is the value of the expression.

## Main definitions

* `SkeinStructure.GraphBasis.lowerEnds`, `upperEnds`: the ends of the feet of the loops.
* `SkeinStructure.GraphBasis.cupSlice`, `rightSlice`, `leftSlice`, `capSlice`: the slices of one
  link, between the rows `lowerFeet`, `hookEnds`, `rightEnds`, `leftEnds`, `upperFeet`.
* `SkeinStructure.GraphBasis.linksWord U L`: the links of all holes, in four blocks.
* `SkeinStructure.GraphBasis.pairingWord R L f g`: the diagram.

## Main results

* `SkeinStructure.GraphBasis.sliced_pairingDiagram`: it is the diagram of the expression.
* `SkeinStructure.GraphBasis.diagramValue_pairingWord`: its value.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB (obj)
open RibbonDiagramB.OtherBridge (BracketedColour forgetBox sliced line ends_line
  exists_project_eq_eqToHom)

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u}

/-- The feet of a lower loop. -/
def lowerFeet (p : C × C) : List (TangleEnd C) := [(p.1, false), (p.1, true)]

/-- The ends of a link above its minimum. -/
def hookEnds (p : C × C) : List (TangleEnd C) :=
  [(p.1, false), (p.2, true), (p.2, false), (p.1, true)]

/-- The ends of a link above the crossing of the right strand. -/
def rightEnds (p : C × C) : List (TangleEnd C) :=
  [(p.1, false), (p.2, true), (p.1, true), (p.2, false)]

/-- The ends of a link above both crossings. -/
def leftEnds (p : C × C) : List (TangleEnd C) :=
  [(p.2, true), (p.1, false), (p.1, true), (p.2, false)]

/-- The feet of an upper loop. -/
def upperFeet (p : C × C) : List (TangleEnd C) := [(p.2, true), (p.2, false)]

/-- The ends of the feet of the lower loops. -/
def lowerEnds (L : List (C × C)) : List (TangleEnd C) := L.flatMap lowerFeet

/-- The ends of the feet of the upper loops. -/
def upperEnds (L : List (C × C)) : List (TangleEnd C) := L.flatMap upperFeet

section Slices

variable {K : List (TangleEnd C) → List (TangleEnd C) → Type w}

/-- The minimum of an upper loop. -/
def cupSlice (p : C × C) : Slice C K := ⟨[(p.1, false)], .cup (p.2, true), [(p.1, true)]⟩

/-- The right strand of an upper loop passes behind the lower loop. -/
def rightSlice (p : C × C) : Slice C K :=
  ⟨[(p.1, false), (p.2, true)], .crossing (p.2, false) (p.1, true) false, []⟩

/-- The left strand of an upper loop passes in front of the lower loop. -/
def leftSlice (p : C × C) : Slice C K :=
  ⟨[], .crossing (p.1, false) (p.2, true) false, [(p.1, true), (p.2, false)]⟩

/-- The maximum of a lower loop. -/
def capSlice (p : C × C) : Slice C K := ⟨[(p.2, true)], .cap (p.1, false), [(p.2, false)]⟩

/-- One slice for each hole from the left, to the right of the strands `U`, each with the ends
`src` on its bottom and `tgt` on its top. -/
def blockWord (src tgt : C × C → List (TangleEnd C)) (x : C × C → Slice C K) :
    List (TangleEnd C) → List (C × C) → List (Slice C K)
  | _, [] => []
  | U, p :: L => (x p).whisker U (L.flatMap src) :: blockWord src tgt x (U ++ tgt p) L

/-- The links of all holes, to the right of the strands `U`: the minima, the crossings of the
right strands, those of the left strands and the maxima. -/
def linksWord (U : List (TangleEnd C)) (L : List (C × C)) : List (Slice C K) :=
  blockWord lowerFeet hookEnds cupSlice U L ++ (blockWord hookEnds rightEnds rightSlice U L ++
    (blockWord rightEnds leftEnds leftSlice U L ++ blockWord leftEnds upperFeet capSlice U L))

variable {src tgt : C × C → List (TangleEnd C)} {x : C × C → Slice C K}

/-- A block runs between the rows of its ends. -/
theorem isPath_blockWord (hs : ∀ p, (x p).src = src p) (ht : ∀ p, (x p).tgt = tgt p) :
    ∀ (U : List (TangleEnd C)) (L : List (C × C)),
      IsPath (U ++ L.flatMap src) (blockWord src tgt x U L) (U ++ L.flatMap tgt)
  | _, [] => rfl
  | U, p :: L => by
    refine ⟨by simp [Slice.src_whisker, hs], ?_⟩
    simpa [Slice.tgt_whisker, ht] using isPath_blockWord hs ht (U ++ tgt p) L

/-- Strands on the left of a block. -/
theorem whisker_blockWord (V : List (TangleEnd C)) : ∀ (U : List (TangleEnd C)) (L : List (C × C)),
    (blockWord src tgt x U L).map (Slice.whisker · V []) = blockWord src tgt x (V ++ U) L
  | _, [] => rfl
  | U, p :: L => by
    rw [blockWord, List.map_cons, whisker_blockWord V, blockWord, List.append_assoc]
    simp [Slice.whisker]

/-- The row below a cup. -/
theorem src_cupSlice (p : C × C) : (cupSlice (K := K) p).src = lowerFeet p := rfl

/-- The row above a cup. -/
theorem tgt_cupSlice (p : C × C) : (cupSlice (K := K) p).tgt = hookEnds p := rfl

/-- The row below a right crossing. -/
theorem src_rightSlice (p : C × C) : (rightSlice (K := K) p).src = hookEnds p := rfl

/-- The row above a right crossing. -/
theorem tgt_rightSlice (p : C × C) : (rightSlice (K := K) p).tgt = rightEnds p := rfl

/-- The row below a left crossing. -/
theorem src_leftSlice (p : C × C) : (leftSlice (K := K) p).src = rightEnds p := rfl

/-- The row above a left crossing. -/
theorem tgt_leftSlice (p : C × C) : (leftSlice (K := K) p).tgt = leftEnds p := rfl

/-- The row below a cap. -/
theorem src_capSlice (p : C × C) : (capSlice (K := K) p).src = leftEnds p := rfl

/-- The row above a cap. -/
theorem tgt_capSlice (p : C × C) : (capSlice (K := K) p).tgt = upperFeet p := rfl

/-- The links run from the lower feet to the upper ones. -/
theorem isPath_linksWord (U : List (TangleEnd C)) (L : List (C × C)) :
    IsPath (U ++ lowerEnds L) (linksWord (K := K) U L) (U ++ upperEnds L) :=
  (isPath_blockWord src_cupSlice tgt_cupSlice U L).append
    ((isPath_blockWord src_rightSlice tgt_rightSlice U L).append
      ((isPath_blockWord src_leftSlice tgt_leftSlice U L).append
        (isPath_blockWord src_capSlice tgt_capSlice U L)))

/-- Strands on the left of the links. -/
theorem whisker_linksWord (V U : List (TangleEnd C)) (L : List (C × C)) :
    (linksWord (K := K) U L).map (Slice.whisker · V []) = linksWord (V ++ U) L := by
  simp [linksWord, whisker_blockWord]

/-- A block as a morphism. -/
def blockHom (hs : ∀ p, (x p).src = src p) (ht : ∀ p, (x p).tgt = tgt p) (L : List (C × C)) :
    (⟨L.flatMap src⟩ : DiagramCategory C K) ⟶ ⟨L.flatMap tgt⟩ :=
  homMk ⟨blockWord src tgt x [] L, isPath_blockWord hs ht [] L⟩

/-- A block is the tensor product of its first slice with the block of the other holes. -/
theorem blockHom_cons (hs : ∀ p, (x p).src = src p) (ht : ∀ p, (x p).tgt = tgt p) (p : C × C)
    (L : List (C × C)) :
    blockHom hs ht (p :: L) = (homMk (X := (⟨src p⟩ : DiagramCategory C K)) (Y := ⟨tgt p⟩)
      ⟨[x p], hs p, ht p⟩ ⊗ₘ blockHom hs ht L :) := by
  refine homMk_eq_of_slices (X := ⟨src p ++ L.flatMap src⟩) (Y := ⟨tgt p ++ L.flatMap tgt⟩) ?_
  simp [blockWord, whisker_blockWord]

/-- A whole link beside the links of the other holes is isotopic to the four blocks. -/
theorem wordIsotopic_linksWord (p : C × C) (L : List (C × C)) :
    WordIsotopic (lowerEnds (p :: L)) (upperEnds (p :: L))
      ([cupSlice p, rightSlice p, leftSlice p, capSlice p].map (Slice.whisker · [] (lowerEnds L)) ++
        (linksWord (K := K) [] L).map (Slice.whisker · (upperFeet p) []))
      (linksWord [] (p :: L)) := by
  have h : blockHom (K := K) src_cupSlice tgt_cupSlice (p :: L) ≫
      blockHom src_rightSlice tgt_rightSlice (p :: L) ≫
      blockHom src_leftSlice tgt_leftSlice (p :: L) ≫
      blockHom src_capSlice tgt_capSlice (p :: L) = _ :=
    (congrArg₂ (· ≫ ·) (blockHom_cons _ _ p L) (congrArg₂ (· ≫ ·) (blockHom_cons _ _ p L)
      (congrArg₂ (· ≫ ·) (blockHom_cons _ _ p L) (blockHom_cons _ _ p L)))).trans (by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom])
  exact ⟨_, _, Quotient.exact h.symm⟩

end Slices

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of the row of the lower feet. -/
theorem ends_lowerRow : ∀ L : List (C × C), RibbonDiagramB.ends (lowerRow L) = lowerEnds L
  | [] => rfl
  | p :: L => congrArg (lowerFeet p ++ ·) (ends_lowerRow L)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of the row of the upper feet. -/
theorem ends_upperRow : ∀ L : List (C × C), RibbonDiagramB.ends (upperRow L) = upperEnds L
  | [] => rfl
  | p :: L => congrArg (upperFeet p ++ ·) (ends_upperRow L)

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- The colour of the lower coupon, read between lists of ends. -/
def lowerBox (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (f : 𝟙_ C ⟶ obj R ⊗ obj (lowerRow L)) :
    CouponColour C [] (RibbonDiagramB.ends R ++ lowerEnds L) :=
  forgetBox ⟨.unit, R.tensor (lowerRow L), rfl,
    congrArg (RibbonDiagramB.ends R ++ ·) (ends_lowerRow L), f⟩

/-- The colour of the upper coupon, read between lists of ends. -/
def upperBox (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (g : obj R ⊗ obj (upperRow L) ⟶ 𝟙_ C) :
    CouponColour C (RibbonDiagramB.ends R ++ upperEnds L) [] :=
  forgetBox ⟨R.tensor (upperRow L), .unit,
    congrArg (RibbonDiagramB.ends R ++ ·) (ends_upperRow L), rfl, g⟩

/-- The diagram of the pairing: the lower coupon, the links and the upper coupon. -/
def pairingWord (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (f : 𝟙_ C ⟶ obj R ⊗ obj (lowerRow L)) (g : obj R ⊗ obj (upperRow L) ⟶ 𝟙_ C) :
    ClosedRibbonGraphDiagram C where
  slices := ⟨[], .coupon (lowerBox R L f), []⟩ :: (linksWord (RibbonDiagramB.ends R) L ++
    [⟨[], .coupon (upperBox R L g), []⟩])
  isPath := ⟨rfl, by
    simpa [Slice.tgt, Generator.tgt] using (isPath_linksWord (RibbonDiagramB.ends R) L).append
      (u := []) (w' := [⟨[], .coupon (upperBox R L g), []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])⟩

section Sliced

/-- The class `m` is that of a diagram with the slices `w`. -/
def IsWordOf {A B : DiagramCategory C (CouponColour C)} (w : List (Slice C (CouponColour C)))
    (m : A ⟶ B) : Prop :=
  ∃ d : SlicedTangle C (CouponColour C) A.ends B.ends, d.slices = w ∧ homMk d = m

variable {A B A' B' D : DiagramCategory C (CouponColour C)}
  {w w' : List (Slice C (CouponColour C))} {m : A ⟶ B}

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Composites have the concatenated word. -/
theorem IsWordOf.comp {m' : B ⟶ D} (h : IsWordOf w m) (h' : IsWordOf w' m') :
    IsWordOf (w ++ w') (m ≫ m') := by
  obtain ⟨d, rfl, rfl⟩ := h
  obtain ⟨e, rfl, rfl⟩ := h'
  exact ⟨d.comp e, rfl, rfl⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Tensor products have the whiskered words, the left factor first. -/
theorem IsWordOf.tensor {m' : A' ⟶ B'} (h : IsWordOf w m) (h' : IsWordOf w' m') :
    IsWordOf (w.map (Slice.whisker · [] A'.ends) ++ w'.map (Slice.whisker · B.ends []))
      (m ⊗ₘ m') := by
  obtain ⟨d, rfl, rfl⟩ := h
  obtain ⟨e, rfl, rfl⟩ := h'
  exact ⟨d.tensor e, rfl, rfl⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Equal words. -/
theorem IsWordOf.congr (e : w = w') (h : IsWordOf w m) : IsWordOf w' m :=
  e ▸ h

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Isotopic words present one class. -/
theorem IsWordOf.of_isotopic (e : WordIsotopic A.ends B.ends w w') (h : IsWordOf w m) :
    IsWordOf w' m := by
  obtain ⟨d, rfl, rfl⟩ := h
  obtain ⟨-, p, -⟩ := id e
  exact ⟨⟨w', p⟩, rfl, (homMk_eq_of_wordIsotopic e).symm⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Tensor products have the whiskered words, the right factor first. -/
theorem IsWordOf.tensor' {m' : A' ⟶ B'} (h : IsWordOf w m) (h' : IsWordOf w' m') :
    IsWordOf (w'.map (Slice.whisker · A.ends []) ++ w.map (Slice.whisker · [] B'.ends))
      (m ⊗ₘ m') := by
  obtain ⟨d, rfl, rfl⟩ := h
  obtain ⟨e, rfl, rfl⟩ := h'
  exact ⟨(e.whiskerLeft A.ends).comp (d.whiskerRight B'.ends), rfl,
    ((tensorHom_def' (homMk d) (homMk e)).trans rfl).symm⟩

/-- A rebracketing has the empty word. -/
theorem isWordOf_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    IsWordOf [] (sliced (RibbonDiagramB.struct s)) := by
  obtain ⟨h, hs⟩ := exists_project_eq_eqToHom (K := CouponColour C) s
  exact ⟨_, rfl, ((hs.trans (eqToHom_eq_homMk h)).symm :)⟩

/-- Vertical strands have the empty word. -/
theorem isWordOf_id (X : FreeMonoidalCategory (C × Bool)) :
    IsWordOf [] (sliced (RibbonDiagramB.id X)) :=
  ⟨SlicedTangle.id _, rfl, rfl⟩

/-- A crossing back of two strands is one crossing. -/
theorem isWordOf_crossingInv (a b : C × Bool) :
    IsWordOf [⟨[], .crossing b a false, []⟩]
      (sliced (RibbonDiagramB.crossingInv (.of a) (.of b))) := by
  refine ⟨crossingDiagram false (line (.of b)) (line (.of a)), ?_, rfl⟩
  show braidWord false [b] [a] = _
  simp [braidWord, passRight, Slice.whisker]

/-- A coupon is one slice. -/
theorem isWordOf_coupon {X Y : FreeMonoidalCategory (C × Bool)} {s t : List (TangleEnd C)}
    (hs : RibbonDiagramB.ends X = s) (ht : RibbonDiagramB.ends Y = t) (f : obj X ⟶ obj Y) :
    IsWordOf [⟨[], .coupon (forgetBox ⟨X, Y, hs, ht, f⟩), []⟩]
      (sliced (RibbonDiagramB.coupon X Y f)) := by
  obtain rfl : (line X).ends = s := (ends_line X).trans hs
  obtain rfl : (line Y).ends = t := (ends_line Y).trans ht
  refine ⟨_, ?_, rfl⟩
  simp [ofGenerator, forgetBox]

/-- The word of one link. -/
theorem isWordOf_ringDiagram (l m : C) :
    IsWordOf [cupSlice (l, m), rightSlice (l, m), leftSlice (l, m), capSlice (l, m)]
      (sliced (ringDiagram l m)) := by
  have hcup : IsWordOf [⟨[], .cup (m, true), []⟩] (sliced (RibbonDiagramB.cup m)) :=
    ⟨_, rfl, rfl⟩
  have hcap : IsWordOf [⟨[], .cap (l, false), []⟩] (sliced (RibbonDiagramB.cap l)) :=
    ⟨_, rfl, rfl⟩
  refine IsWordOf.congr ?_ (((isWordOf_id _).tensor (((isWordOf_struct _).comp
    (hcup.tensor (isWordOf_id _))).comp (isWordOf_struct _))).comp ((isWordOf_struct _).comp
      (((isWordOf_crossingInv _ _).tensor' (isWordOf_crossingInv _ _)).comp
        ((isWordOf_struct _).comp
        ((isWordOf_id _).tensor (((isWordOf_struct _).comp (hcap.tensor (isWordOf_id _))).comp
          (isWordOf_struct _)))))))
  simp [cupSlice, rightSlice, leftSlice, capSlice, Slice.whisker, ends_line]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The word of the links. -/
theorem isWordOf_ringsDiagram : ∀ L : List (C × C),
    IsWordOf (linksWord [] L) (sliced (ringsDiagram L))
  | [] => isWordOf_id _
  | p :: L => by
    have h := (isWordOf_ringDiagram p.1 p.2).tensor (isWordOf_ringsDiagram L)
    rw [ends_line, ends_lowerRow] at h
    refine IsWordOf.of_isotopic ?_ h
    show WordIsotopic (line (lowerRow (p :: L))).ends (line (upperRow (p :: L))).ends _ _
    rw [ends_line, ends_line, ends_lowerRow, ends_upperRow]
    exact wordIsotopic_linksWord p L

/-- The pairing word is a diagram of the expression of the pairing. -/
theorem sliced_pairingDiagram (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (f : 𝟙_ C ⟶ obj R ⊗ obj (lowerRow L)) (g : obj R ⊗ obj (upperRow L) ⟶ 𝟙_ C) :
    sliced (pairingDiagram R L f g) = homMk (X := 𝟙_ _) (Y := 𝟙_ _) (pairingWord R L f g) := by
  have h := (isWordOf_coupon (X := .unit) (Y := R.tensor (lowerRow L)) rfl
    (congrArg (RibbonDiagramB.ends R ++ ·) (ends_lowerRow L)) f).comp
      (((isWordOf_id R).tensor (isWordOf_ringsDiagram L)).comp
        (isWordOf_coupon (X := R.tensor (upperRow L)) (Y := .unit)
          (congrArg (RibbonDiagramB.ends R ++ ·) (ends_upperRow L)) rfl g))
  obtain ⟨d, hd, hm⟩ := h
  refine hm.symm.trans (homMk_eq_of_slices (hd.trans ?_))
  simp only [pairingWord, lowerBox, upperBox, List.map_nil, List.nil_append, ends_line,
    whisker_linksWord, List.append_nil]
  rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [HasScalarEnd_o k (𝟙_ C)]

/-- The value of the pairing word is the value of the two coupons through the links. -/
theorem diagramValue_pairingWord (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (f : 𝟙_ C ⟶ obj R ⊗ obj (lowerRow L)) (g : obj R ⊗ obj (upperRow L) ⟶ 𝟙_ C) :
    diagramValue k (pairingWord R L f g) • 𝟙 (𝟙_ C) = f ≫ obj R ◁ ringsMap L ≫ g :=
  (eval_eq_diagramValue _ _ (sliced_pairingDiagram R L f g)).symm.trans
    (eval_pairingDiagram (TensorCat.otherTwist C) R L f g)

end Sliced

end SkeinStructure.GraphBasis

end
