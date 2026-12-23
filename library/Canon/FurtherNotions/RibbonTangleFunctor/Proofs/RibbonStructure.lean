import Canon.Lemmas.FurtherTheory.TensorCat.RibbonTangles
import Canon.FurtherNotions.RibbonTangleFunctor.Proofs.Reading
import Canon.Published2.GraphRibbon

/-!
# The ribbon category of ribbon tangles

Reading ribbon tangles as expressions carries the braiding, the twist and the duals of rows over to
the category of words and classes of ribbon tangles.

## Main definitions

* `braided`, `rigid`, `fullTwist`: the braiding, the duals and the twist.

## Main result

* `isRibbon_fullTwist`: the category of words and classes of ribbon tangles is ribbon.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB TangleStacking Published2.GraphRibbon

universe v u

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Inverse expressions without coupons are read from inverse classes of tangles. -/
theorem exists_reads_iso {x y : TangObjCS V} {X Y : FreeMonoidalCategory (V × Bool)}
    (hx : word X = x) (hy : word Y = y) {E : RibbonDiagramB V X Y} {E' : RibbonDiagramB V Y X}
    (hE : E.IsTangle) (hE' : E'.IsTangle) (h₁ : (E.comp E').IsotopicB (.id X))
    (h₂ : (E'.comp E).IsotopicB (.id Y)) : ∃ f : x ≅ y, Reads f.hom (GraphCat.homMk E) := by
  obtain ⟨f, hf⟩ := exists_reads hx hy hE
  obtain ⟨f', hf'⟩ := exists_reads hy hx hE'
  exact ⟨⟨f, f', (Reads.eq_iff (hf.comp hf') (reads_id hx)).2 (GraphCat.Hom.sound h₁),
    (Reads.eq_iff (hf'.comp hf) (reads_id hy)).2 (GraphCat.Hom.sound h₂)⟩, hf⟩

/-! ### The braiding -/

/-- The crossing of the rows of two words is read from an isomorphism. -/
theorem exists_braiding (x y : TangObjCS V) :
    ∃ f : x ⊗ y ≅ y ⊗ x, Reads f.hom (β_ (tangleReading.obj x) (tangleReading.obj y)).hom :=
  exists_reads_iso (word_row_tensor x y) (word_row_tensor y x)
    (E := .crossing (row x) (row y)) (E' := .crossingInv (row x) (row y)) trivial trivial
    (.crossing_crossingInv _ _) (.crossingInv_crossing _ _)

/-- The category of words and classes of ribbon tangles is braided. -/
@[instance_reducible]
def braided : BraidedCategory (TangObjCS V) :=
  .ofFaithful tangleReading (fun x y => (exists_braiding x y).choose) fun x y =>
    (Reads.eq_iff ((reads_rowTensor x y).comp (reads_map (exists_braiding x y).choose.hom))
      ((exists_braiding x y).choose_spec.comp (reads_rowTensor y x))).1 (by simp)

attribute [local instance] braided

/-- The braiding of two words is read as the crossing of any rows of these words. -/
theorem reads_braiding {x y : TangObjCS V} {X Y : GraphCat V} (hX : word X = x) (hY : word Y = y) :
    Reads (β_ x y).hom (β_ X Y).hom := by
  obtain ⟨i, hi, hi'⟩ := exists_iso hX
  obtain ⟨j, hj, hj'⟩ := exists_iso hY
  have e : (β_ X Y).hom = (i.hom ⊗ₘ j.hom) ≫
      (β_ (tangleReading.obj x) (tangleReading.obj y)).hom ≫ (j.inv ⊗ₘ i.inv) := by
    rw [← BraidedCategory.braiding_naturality, ← Category.assoc]
    simp
  have e' : (𝟙 x ⊗ₘ 𝟙 y) ≫ (β_ x y).hom ≫ (𝟙 y ⊗ₘ 𝟙 x) = (β_ x y).hom := by simp
  rw [e, ← e']
  exact (hi.tensor hj).comp ((exists_braiding x y).choose_spec.comp (hj'.tensor hi'))

/-! ### The twist -/

/-- The full twist of the row of a word is read from an automorphism. -/
theorem exists_twist (x : TangObjCS V) :
    ∃ f : x ≅ x, Reads f.hom (ribbonStructure.twist.hom.app (tangleReading.obj x)) :=
  exists_reads_iso (word_row x) (word_row x) (E := .twist (row x)) (E' := .twistInv (row x))
    trivial trivial (.twist_twistInv _) (.twistInv_twist _)

/-- The full twists of words. -/
def fullTwist : 𝟭 (TangObjCS V) ≅ 𝟭 (TangObjCS V) :=
  NatIso.ofComponents (fun x => (exists_twist x).choose) fun {x y} f =>
    (Reads.eq_iff ((reads_map f).comp (exists_twist y).choose_spec)
      ((exists_twist x).choose_spec.comp (reads_map f))).2
      (ribbonStructure.twist.hom.naturality (tangleReading.map f))

/-- The full twist of a word is read as the full twist of every row of the word. -/
theorem reads_fullTwist {x : TangObjCS V} {X : GraphCat V} (hX : word X = x) :
    Reads (fullTwist.hom.app x) (ribbonStructure.twist.hom.app X) := by
  have h₀ : Reads (fullTwist.hom.app x) (ribbonStructure.twist.hom.app (tangleReading.obj x)) :=
    (exists_twist x).choose_spec
  obtain ⟨i, hi, hi'⟩ := exists_iso hX
  rw [(Iso.eq_comp_inv i).2 (ribbonStructure.twist.hom.naturality i.hom).symm]
  simpa using (hi.comp h₀).comp hi'

/-! ### The duals -/

/-- The dual of a word: the word of the dual of its row. -/
def dual (x : TangObjCS V) : TangObjCS V :=
  word (dualRow (row x))

/-- A word and its dual are a dual pair, with nested cups and caps. -/
theorem exists_pairing (x : TangObjCS V) : ∃ P : ExactPairing x (dual x),
    Reads P.coevaluation' (GraphCat.homMk (nestedCup (row x))) ∧
      Reads P.evaluation' (GraphCat.homMk (nestedCap (row x))) := by
  have hx : word (row x) = x := word_row x
  have hd : word (dualRow (row x)) = dual x := rfl
  obtain ⟨f, hf⟩ := exists_reads (x := 𝟙_ _) (y := x ⊗ dual x) (X := .unit)
    (Y := .tensor (row x) (dualRow (row x))) rfl (congrArg₂ (· ++ ·) hx hd)
    (FurtherTheory.RibbonTangles.isTangle_nestedCup (row x))
  obtain ⟨g, hg⟩ := exists_reads (x := dual x ⊗ x) (y := 𝟙_ _)
    (X := .tensor (dualRow (row x)) (row x)) (Y := .unit) (congrArg₂ (· ++ ·) hd hx) rfl
    (FurtherTheory.RibbonTangles.isTangle_nestedCap (row x))
  refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
  · exact (Reads.eq_iff ((hf.whiskerLeft hd).comp ((reads_associator hd hx hd).2.comp
      (hg.whiskerRight hd))) ((reads_rightUnitor hd).1.comp (reads_leftUnitor hd).2)).2
      (ExactPairing.coevaluation_evaluation (tangleReading.obj x) (tangleReading.obj x)ᘁ)
  · exact (Reads.eq_iff ((hf.whiskerRight hx).comp ((reads_associator hx hd hx).1.comp
      (hg.whiskerLeft hx))) ((reads_leftUnitor hx).1.comp (reads_rightUnitor hx).2)).2
      (ExactPairing.evaluation_coevaluation (tangleReading.obj x) (tangleReading.obj x)ᘁ)

/-- The category of words and classes of ribbon tangles has duals. -/
@[instance_reducible]
def rigid : RightRigidCategory (TangObjCS V) where
  rightDual x := { rightDual := dual x, exact := (exists_pairing x).choose }

attribute [local instance] rigid

/-- **The category of words and classes of ribbon tangles is a ribbon category.** -/
theorem isRibbon_fullTwist : TensorCat.IsRibbon (fullTwist (V := V)) := by
  have hr := (ribbonStructure (C := V)).isRibbon
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · exact (Reads.eq_iff (reads_fullTwist (word_row_tensor x y))
      ((reads_braiding (word_row x) (word_row y)).comp
        ((reads_braiding (word_row y) (word_row x)).comp
          ((reads_fullTwist (word_row x)).tensor (reads_fullTwist (word_row y)))))).2
      (hr.1 (tangleReading.obj x) (tangleReading.obj y))
  · have hx : word (row x) = x := word_row x
    have hd : word (dualRow (row x)) = dual x := rfl
    obtain ⟨hη, hε⟩ := (exists_pairing x).choose_spec
    exact (Reads.eq_iff ((reads_rightUnitor hd).2.comp ((hη.whiskerLeft hd).comp
      ((((reads_fullTwist hx).whiskerRight hd).whiskerLeft hd).comp
        ((reads_associator hd hx hd).2.comp ((hε.whiskerRight hd).comp
          (reads_leftUnitor hd).1))))) (reads_fullTwist hd)).2 (hr.2 (tangleReading.obj x))

end ComparisonTheorems.RibbonTangleFunctor

end
