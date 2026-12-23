import Canon.FoamCategories.Kirby.DottedTemperleyLieb
import Canon.FoamCategories.Kirby.DottedTemperleyLieb.Witnesses.LinearStructures
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Canon.Lemmas.FoamCategories.Kirby.DottedTLVanishing
import Canon.Lemmas.FoamCategories.Kirby.PolFunctor
import Canon.Lemmas.FoamCategories.Kirby.PolGraded
import Canon.Lemmas.FoamCategories.Kirby.UnknotCabling
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Equivalence
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MonoidalFunctor
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PolFaithful
import Canon.Lemmas.FurtherNotions.DoubledObjects
import Canon.Lemmas.FurtherNotions.ShiftLemma

/-!
# Tests for the dotted Temperley–Lieb category

* The objects are the tensor powers, with `cⁿ ⊗ cᵐ = cⁿ⁺ᵐ`; tensoring a dot puts it on the
  strand of its factor.
* The relations of the source hold, and a dotted circle vanishes when `2` is invertible.
* Two dots on two strands are a dotted cap over a dotted cup, and the morphisms of degree zero
  are spanned by the diagrams without dots.
* The representation on `n` strands has graded rank `(q + q⁻¹)ⁿ` and respects degrees.
* The representation on tensor powers of a two-dimensional space gives the values of the source,
  so that dots, turnbacks and identities are not zero and are different.
* A dot has degree `2` and no other, and so connects exactly the shifts that differ by `2`; all
  morphisms have even degrees that are not negative and keep the parity of the strands.
* Shifting preserves the category, the shifted morphisms recover the graded ones, a formal sum of
  shifts is a copower, and completing a second time gives an equivalent category.
* A shift is determined by the morphisms into it and out of it, and different shifted powers are
  not isomorphic.
* Over a field of characteristic zero the category has one addition only and, up to endomorphisms of
  the field, one action of the scalars; the scalars are the endomorphisms of the empty
  configuration, and the representation is faithful and linear on graded vector spaces.
* Additive functors keep the finite biproducts of shifted powers.
* Over such a field the annular category is equivalent to the category of curves and dotted
  surfaces in the annulus: powers are concentric circles, a circle that bounds a disc can be
  removed, and the tensor product places curves inside each other. A circle around the hole cannot
  be removed.
-/

noncomputable section

namespace FoamCat.DottedTL.Sanity

open CategoryTheory MonoidalCategory PresentedBicategory LaurentPolynomial

variable {k : Type} [CommRing k]

/-- The cup with `i` of the `n` strands on its left. -/
def cup {n : ℕ} (i : Fin (n + 1)) : DottedTL.obj k n ⟶ obj k (n + 2) :=
  gen .cup i (n - i) (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)

/-- The cap with `i` of the `n` remaining strands on its left. -/
def cap {n : ℕ} (i : Fin (n + 1)) : obj k (n + 2) ⟶ obj k n :=
  gen .cap i (n - i) (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)

variable (k)

/-- Every object is a tensor power of `c`. -/
theorem obj_surjective : Function.Surjective (obj k) := fun X =>
  ⟨X.1.length, Subtype.ext (eq_of_length_eq (by simp [obj, word]))⟩

/-- The tensor power is determined by its exponent. -/
theorem obj_injective : Function.Injective (obj k) := fun n m h => by
  have h' := congrArg (fun X : DottedTL k => X.1.length) h
  simpa [obj, word] using h'

/-- The tensor product adds exponents and `c⁰` is the unit. -/
theorem obj_tensor (n m : ℕ) :
    obj k n ⊗ obj k m = obj k (n + m) ∧ 𝟙_ (DottedTL k) = obj k 0 :=
  ⟨Subtype.ext (eq_of_length_eq (List.length_append.trans (by simp [obj, word, add_comm]))),
    Subtype.ext rfl⟩

/-- The two factors of a tensor product stand side by side, the second one first: a dot in the
second factor is on the left strand and a dot in the first on the right one. -/
theorem dot_tensor :
    (obj k 1 ◁ dot (0 : Fin 1)) ≍ dot (k := k) (0 : Fin 2) ∧
      (dot (0 : Fin 1) ▷ obj k 1) ≍ dot (k := k) (1 : Fin 2) := by
  have key : ∀ {f g f' g' : pt k ⟶ pt k} {m n : PreCell k Unit DottedTLGen} (_ : f = f')
      (_ : g = g') (_ : m = n) (hm) (hn), cell f g m hm ≍ cell f' g' n hn := by
    rintro f g f' g' m n rfl rfl rfl hm hn
    rfl
  constructor
  · refine (heq_of_eq (whiskerLeft_cell (a := pt k) (b := pt k) (c := pt k) _ _)).trans
      (key (Subtype.ext rfl) (Subtype.ext rfl) ?_ _ _)
    simp [diagram, layer, word, obj]
  · refine (heq_of_eq (cell_whiskerRight (a := pt k) (b := pt k) (c := pt k) _ _)).trans
      (key (Subtype.ext rfl) (Subtype.ext rfl) ?_ _ _)
    simp [diagram, layer, word, obj]

/-- One strand through a dot. -/
theorem dot_one : 0 + DottedTLGen.dot.dom + 0 = 1 := rfl

/-- One strand out of a dot. -/
theorem dot_one' : 0 + DottedTLGen.dot.cod + 0 = 1 := rfl

/-- Two strands below a cap. -/
theorem cap_two : 0 + DottedTLGen.cap.dom + 0 = 2 := rfl

/-- No strand above a cap. -/
theorem cap_zero : 0 + DottedTLGen.cap.cod + 0 = 0 := rfl

/-- No strand below a cup. -/
theorem cup_zero : 0 + DottedTLGen.cup.dom + 0 = 0 := rfl

/-- Two strands above a cup. -/
theorem cup_two : 0 + DottedTLGen.cup.cod + 0 = 2 := rfl

/-- A circle equals `2`. -/
theorem circle :
    gen (k := k) .cup 0 0 cup_zero cup_two ≫ gen .cap 0 0 cap_two cap_zero =
      (2 : k) • 𝟙 (obj k 0) :=
  cup_cap_self rfl rfl _ _ _ _

/-- Both zigzags are straight strands. -/
theorem zigzags :
    cup (k := k) (n := 1) 0 ≫ cap 1 = 𝟙 (obj k 1) ∧ cup (k := k) (n := 1) 1 ≫ cap 0 = 𝟙 (obj k 1) :=
  ⟨cup_cap_left rfl rfl _ _ _ _, cup_cap_right rfl rfl _ _ _ _⟩

/-- Two dots on a strand vanish. -/
theorem dot_dot : dot (k := k) (0 : Fin 1) ≫ dot 0 = 0 :=
  dot_dot_self _ _

/-- A dot slides around a cap and around a cup. -/
theorem dot_slides :
    dot (k := k) (0 : Fin 2) ≫ cap (n := 0) 0 = dot (1 : Fin 2) ≫ cap (n := 0) 0 ∧
      cup (k := k) (n := 0) 0 ≫ dot (0 : Fin 2) = cup (n := 0) 0 ≫ dot (1 : Fin 2) :=
  ⟨dot_slide_cap rfl rfl rfl rfl _ _ _ _ _ _, dot_slide_cup rfl rfl rfl rfl _ _ _ _ _ _⟩

/-- The sum of the dots on two strands is the sum of the two dotted turnbacks. -/
theorem neck :
    dot (k := k) (0 : Fin 2) + dot (1 : Fin 2) =
      dot (0 : Fin 2) ≫ cap (n := 0) 0 ≫ cup 0 + cap (n := 0) 0 ≫ cup 0 ≫ dot (0 : Fin 2) :=
  neck_cut rfl rfl rfl rfl _ _ _ _ _ _ _ _

/-- The identity that follows from the relations: dots on both of two strands factor through the
empty configuration, as a dotted cap and then a dotted cup. -/
theorem dots_on_both :
    dot (k := k) (0 : Fin 2) ≫ dot (1 : Fin 2) =
      (dot (0 : Fin 2) ≫ cap (n := 0) 0) ≫ cup (n := 0) 0 ≫ dot (0 : Fin 2) :=
  dot_dot_switch rfl rfl rfl rfl _ _ _ _ _ _ _ _

/-- A dotted circle vanishes when `2` is invertible. -/
theorem dotted_circle [Invertible (2 : k)] :
    cup (k := k) (n := 0) 0 ≫ dot (0 : Fin 2) ≫ cap 0 = 0 := by
  set D := cup (k := k) (n := 0) 0 ≫ dot (0 : Fin 2) ≫ cap 0 with hD
  have hs : cup (k := k) (n := 0) 0 ≫ dot (1 : Fin 2) ≫ cap 0 = D := by
    rw [hD, ← (dot_slides k).1]
  have h := congrArg (fun f => cup (k := k) (n := 0) 0 ≫ f ≫ cap 0) (neck k)
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at h
  have hc : cup (k := k) (n := 0) 0 ≫ cap 0 = (2 : k) • 𝟙 (obj k 0) := circle k
  rw [← hD, hs, reassoc_of% hc, hc] at h
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp, ← hD] at h
  have h2 : (2 : k) • D = 0 := by
    rw [two_smul] at h ⊢
    exact (add_eq_left.1 h.symm)
  calc D = (⅟(2 : k) * 2) • D := by rw [invOf_mul_self, one_smul]
    _ = 0 := by rw [mul_smul, h2, smul_zero]

/-- In the representation on tensor powers a dot sends `v₋` to `v₊` and kills `v₊`. -/
theorem pol_values (f : Bool → k) :
    ((pol k).map (dot (k := k) (0 : Fin 1))).hom f true = f false ∧
      ((pol k).map (dot (k := k) (0 : Fin 1))).hom f false = 0 := by
  constructor <;>
  · rw [show dot (k := k) (0 : Fin 1) = gen .dot 0 0 dot_one dot_one' from rfl, pol_gen]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom,
      DottedTLGen.cod, List.replicate, List.nil_append, List.cons_append, List.append_nil,
      ↓reduceDIte]
    rfl

/-- A dot is not zero. -/
theorem dot_ne_zero [Nontrivial k] : dot (k := k) (0 : Fin 1) ≠ 0 := by
  intro h
  have h1 := (pol_values k fun s => if s then 0 else 1).1
  rw [h, Functor.map_zero] at h1
  exact zero_ne_one (α := k) h1

/-- The empty configuration is not zero. -/
theorem id_ne_zero [Nontrivial k] : 𝟙 (obj k 0) ≠ 0 := by
  intro h
  have h1 : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 := by
    have h2 := congrArg (pol k).map h
    exact ((CategoryTheory.Functor.map_id (pol k) (obj k 0)).symm.trans h2).trans
      ((pol k).map_zero _ _)
  have h2 : (1 : k) = 0 :=
    congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k => g.hom (1 : k)) h1
  exact one_ne_zero h2

/-- A turnback is neither zero nor the identity of two strands. -/
theorem turnback_ne [Nontrivial k] :
    turnback (k := k) (0 : Fin 1) ≠ 0 ∧ turnback (k := k) (0 : Fin 1) ≠ 1 := by
  have hv : ∀ f : Bool → Bool → k,
      ((pol k).map (turnback (k := k) (0 : Fin 1))).hom f =
        fun s t => if s = t then 0 else f true false + f false true := by
    intro f
    rw [show turnback (k := k) (0 : Fin 1) =
      gen .cap 0 0 cap_two cap_zero ≫ gen .cup 0 0 cup_zero cup_two from rfl,
      Functor.map_comp, pol_gen, pol_gen]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom,
      DottedTLGen.cod, List.replicate, List.nil_append, List.cons_append, List.append_nil,
      ↓reduceDIte]
    funext s t
    cases s <;> cases t <;> rfl
  constructor <;> intro h
  · have h1 := congrFun₂ (hv fun s t => if s ∧ ¬ t then 1 else 0) true false
    rw [h, Functor.map_zero] at h1
    exact zero_ne_one (α := k) (h1.trans (by simp))
  · have h1 := congrFun₂ (hv fun s t => if s ∧ t then 1 else 0) true true
    rw [h, End.one_def, CategoryTheory.Functor.map_id] at h1
    exact one_ne_zero (α := k) h1

/-- Every local relation is a combination of diagrams between its two words, so that none is
ignored by the presentation, and its class is zero. -/
theorem relation_holds {n m : ℕ} {ρ : PreCell k Unit DottedTLGen}
    (h : Relation k (word n) (word m) ρ) :
    ∃ hc, cell (obj k n) (obj k m) ρ hc = 0 := by
  have mem : ρ ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target ()
      (word n) (word m) := by
    generalize hx : word n = x, hy : word m = y at h ⊢
    cases h
    · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (one_mem_cells _ _)
    · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (one_mem_cells _ _)
    · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (Submodule.smul_mem _ _ (one_mem_cells _ _))
    · exact prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact sub_mem (sub_mem (add_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
        (prod_mem_cells ⟨rfl, rfl, rfl, rfl⟩))
        (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact ⟨mem, cell_eq_zero_iff.2 (mem_ideal_of_mem h mem)⟩

/-- In the annular category a single summand carries the morphisms between shifted tensor
powers, and the dotted annulus from `q^t c` to `q^s c` with `t - s = 2` is not zero. -/
theorem annular_embedding [Nontrivial k] (t s : ℤ) (h : t - s = 2) :
    (∀ X Y : ShiftedDottedTL k, Function.Bijective
      (fun f : X ⟶ Y => ((Mat_.embedding _).map f :
        ((Mat_.embedding _).obj X : AnnularBarNatan k) ⟶ (Mat_.embedding _).obj Y))) ∧
    ((Mat_.embedding _).map (ShiftedDottedTL.gen (k := k) (t := t) (s := s) .dot 0 0 dot_one
      dot_one' h.symm) : ((Mat_.embedding _).obj (ShiftedDottedTL.obj k t 1) : AnnularBarNatan k) ⟶
        (Mat_.embedding _).obj (ShiftedDottedTL.obj k s 1)) ≠ 0 := by
  refine ⟨fun X Y => ⟨fun f g hfg => congrFun₂ hfg PUnit.unit PUnit.unit,
    fun g => ⟨g PUnit.unit PUnit.unit, ?_⟩⟩, fun h0 => ?_⟩
  · funext i j
    cases i
    cases j
    rfl
  · exact dot_ne_zero k (congrArg Subtype.val (congrFun₂ h0 PUnit.unit PUnit.unit))

/-- Every object of the annular category is a formal sum of shifted tensor powers. -/
theorem annular_objects (M : AnnularBarNatan k) :
    ∃ (t : M.ι → ℤ) (n : M.ι → ℕ), ∀ i, M.X i = ShiftedDottedTL.obj k (t i) (n i) := by
  refine ⟨fun i => (M.X i).2, fun i => (obj_surjective k (M.X i).1).choose, fun i => ?_⟩
  exact Bicategory.Shifted.Hom.ext (obj_surjective k (M.X i).1).choose_spec.symm rfl

/-- The empty formal sum is a zero object of the annular category. -/
theorem annular_hasZeroObject :
    ∀ (k : Type) [CommRing k],
      @Limits.HasZeroObject (AnnularBarNatan k).α (AnnularBarNatan k).str.1 := by
  intro k _
  refine ⟨⟨⟨PEmpty.{1}, PEmpty.elim⟩, ⟨fun M => ⟨⟨⟨fun i _ => i.elim⟩, fun f => ?_⟩⟩,
    fun M => ⟨⟨⟨fun _ i => i.elim⟩, fun f => ?_⟩⟩⟩⟩⟩ <;> funext a b
  · exact a.elim
  · exact b.elim

/-- A dot has degree `2`, a cup and a cap degree `0`. -/
theorem degrees :
    dot (k := k) (0 : Fin 1) ∈ Bicategory.Grading.deg (obj k 1) (obj k 1) 2 ∧
      cup (k := k) (n := 0) 0 ∈ Bicategory.Grading.deg (obj k 0) (obj k 2) 0 ∧
      cap (k := k) (n := 0) 0 ∈ Bicategory.Grading.deg (obj k 2) (obj k 0) 0 :=
  ⟨gen_mem_deg k .dot _ _ _ _, gen_mem_deg k .cup _ _ _ _, gen_mem_deg k .cap _ _ _ _⟩

/-- A dot is a morphism `q^t c ⟶ q^s c` exactly when `t - s = 2`. -/
theorem dot_shifted_iff [Nontrivial k] (t s : ℤ) :
    (∃ f : ShiftedDottedTL.obj k t 1 ⟶ ShiftedDottedTL.obj k s 1, f.1 = dot (0 : Fin 1)) ↔
      t - s = 2 := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hne
    have hf2 : dot (k := k) (0 : Fin 1) ∈ Bicategory.Grading.deg (obj k 1) (obj k 1) (t - s) :=
      hf ▸ f.2
    have hi : iSupIndep (Bicategory.Grading.deg (obj k 1) (obj k 1)) :=
      (Bicategory.Grading.isInternal (obj k 1) (obj k 1)).addSubgroup_iSupIndep
    have h0 := (AddSubgroup.disjoint_def.1 (hi.pairwiseDisjoint (Ne.symm hne))) (degrees k).1 hf2
    exact dot_ne_zero k h0
  · intro h
    exact ⟨ShiftedDottedTL.gen .dot 0 0 rfl rfl h.symm, rfl⟩

/-- The shift matters: no non-zero scalar joins `q^0` to `q^2` on the empty configuration. -/
theorem empty_shifted (f : ShiftedDottedTL.obj k 0 0 ⟶ ShiftedDottedTL.obj k 2 0) (c : k)
    (hf : f.1 = c • 𝟙 (obj k 0)) : f.1 = 0 := by
  have h0 : f.1 ∈ Bicategory.Grading.deg (obj k 0) (obj k 0) 0 :=
    hf ▸ ShiftedDottedTL.smul_mem_deg c (Bicategory.Grading.id_mem (obj k 0))
  have hi : iSupIndep (Bicategory.Grading.deg (obj k 0) (obj k 0)) :=
    (Bicategory.Grading.isInternal (obj k 0) (obj k 0)).addSubgroup_iSupIndep
  exact (AddSubgroup.disjoint_def.1 (hi.pairwiseDisjoint (show (0 : ℤ) - 2 ≠ 0 by decide))) f.2 h0

/-- Composition, sums and multiples of the morphisms between shifted powers are those of the
dotted Temperley–Lieb category, and a generator among strands is the one of that category. -/
theorem shifted_operations {t t' t'' : ℤ} {n n' n'' : ℕ} (c : k)
    (f g : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t' n')
    (h : ShiftedDottedTL.obj k t' n' ⟶ ShiftedDottedTL.obj k t'' n'') (e : DottedTLGen) (a b : ℕ)
    (hn : a + e.dom + b = n) (hm : a + e.cod + b = n') (hd : e.degree = t - t') :
    (f ≫ h).1 = f.1 ≫ h.1 ∧ (f + g).1 = f.1 + g.1 ∧ (c • f).1 = c • f.1 ∧
      Subtype.val (𝟙 (ShiftedDottedTL.obj k t n) : _ ⟶ _) = 𝟙 (obj k n) ∧
      (ShiftedDottedTL.gen (k := k) e a b hn hm hd).1 = gen e a b hn hm :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The functor that forgets the shifts. -/
def forgetShift : ShiftedDottedTL k ⥤ DottedTL k where
  obj X := X.1
  map f := f.1

/-- Forgetting the shifts is linear and loses no morphism. -/
theorem forgetShift_linear :
    (forgetShift k).Faithful ∧ (forgetShift k).Additive ∧ (forgetShift k).Linear k :=
  ⟨⟨fun h => Subtype.ext h⟩, ⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- Shifted powers are different for different shifts or exponents. -/
theorem shifted_obj_injective (t s : ℤ) (n m : ℕ)
    (h : ShiftedDottedTL.obj k t n = ShiftedDottedTL.obj k s m) : t = s ∧ n = m :=
  ⟨congrArg Prod.snd h, obj_injective k (congrArg Prod.fst h)⟩

/-- A nonzero morphism `q^t cⁿ ⟶ q^s cᵐ` has an even degree `t - s` that is not negative, and
`n` and `m` have the same parity. -/
theorem shifted_hom_degree {t s : ℤ} {n m : ℕ}
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) (hf : f ≠ 0) :
    Even (t - s) ∧ s ≤ t ∧ n % 2 = m % 2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact hf (ShiftedDottedTL.eq_zero_of_degree (.inl (Int.not_even_iff_odd.1 h)) f)
  · by_contra h
    exact hf (ShiftedDottedTL.eq_zero_of_degree (.inr (by omega)) f)
  · by_contra h
    exact hf (ShiftedDottedTL.eq_zero_of_parity h f)

/-- The representation on `n` strands has a basis of graded rank `(q + q⁻¹)ⁿ`, and a morphism
`q^t cⁿ ⟶ q^s cᵐ` raises the degrees of that basis by `t - s`. -/
theorem pol_degrees {n m : ℕ} {t s : ℤ}
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) :
    Function.Bijective (flat (k := k) n) ∧
      ∑ e : Fin n → Bool, (T (2 * (Kirby.Pol.weight e : ℤ) - n) : LaurentPolynomial ℤ) =
        (T 1 + T (-1)) ^ n ∧
      ∀ (F : (pol k).obj (obj k n)) (w : ℤ),
        (∀ e, flat n F e ≠ 0 → 2 * (Kirby.Pol.weight e : ℤ) - n = w) →
          ∀ e, flat m ((pol k).map f.1 F) e ≠ 0 →
            2 * (Kirby.Pol.weight e : ℤ) - m = w + (t - s) :=
  ⟨flat_bijective n, sum_T_weight n, ShiftedDottedTL.weight_of_flat_ne_zero f⟩

/-- A morphism between equally shifted powers is a combination of diagrams of cups and caps
alone: the part of degree zero is spanned by Temperley–Lieb diagrams. -/
theorem degree_zero_undotted {n m : ℕ} {t : ℤ}
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t m) :
    f.1 ∈ Submodule.span k {g : obj k n ⟶ obj k m |
      ∃ d hd, (∀ l ∈ d, l.2.1 ≠ DottedTLGen.dot) ∧ g = hom d hd} :=
  ShiftedDottedTL.mem_span_undotted f rfl

/-- The three generators join the powers of the source. -/
theorem shifted_generators (t : ℤ) :
    Nonempty (ShiftedDottedTL.obj k t 0 ⟶ ShiftedDottedTL.obj k t 2) ∧
      (ShiftedDottedTL.gen (k := k) (t := t) (s := t - 2) .dot 0 0 dot_one dot_one'
        (by simp [DottedTLGen.degree])).1 = dot (0 : Fin 1) :=
  ⟨⟨ShiftedDottedTL.gen .cup 0 0 cup_zero cup_two (sub_self t).symm⟩, rfl⟩

/-- The morphisms between two powers are the combinations of dotted planar diagrams. -/
theorem diagrams_span {n m : ℕ} (f : obj k n ⟶ obj k m) :
    f ∈ Submodule.span k {g : obj k n ⟶ obj k m | ∃ d hd, g = hom d hd} := by
  obtain ⟨c, hc, rfl⟩ := Hom₂.exists_mk f
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    exact Submodule.subset_span ⟨d, hd, rfl⟩
  | zero =>
    convert Submodule.zero_mem _
    exact cell_zero _ _
  | add a b ha hb iha ihb =>
    convert Submodule.add_mem _ iha ihb
    exact cell_add _ _
  | smul r a ha iha =>
    convert Submodule.smul_mem _ r iha
    exact cell_smul _ _

/-- In the representation a cap pairs `v₊` with `v₋` and a cup takes `1` to `v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
theorem cup_cap_values (f : Bool → Bool → k) (x : k) (s t : Bool) :
    ((pol k).map (cap (k := k) (n := 0) 0)).hom f = f true false + f false true ∧
      ((pol k).map (cup (k := k) (n := 0) 0)).hom x s t = if s = t then 0 else x := by
  constructor
  · rw [show cap (k := k) (n := 0) 0 = gen .cap 0 0 cap_two cap_zero from rfl, pol_gen]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom,
      DottedTLGen.cod, List.replicate, List.nil_append, List.cons_append, List.append_nil,
      ↓reduceDIte]
    rfl
  · rw [show cup (k := k) (n := 0) 0 = gen .cup 0 0 cup_zero cup_two from rfl, pol_gen]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom,
      DottedTLGen.cod, List.replicate, List.nil_append, List.cons_append, List.append_nil,
      ↓reduceDIte]
    cases s <;> cases t <;> rfl

/-- The shifted dots on the two strands of `q^t c²` are the dot on each of the two tensor
factors. -/
theorem shifted_dot_tensor (t : ℤ) :
    (obj k 1 ◁ dot (0 : Fin 1)) ≍ (ShiftedDottedTL.gen (k := k) (n := 2) (m := 2) (t := t)
        (s := t - 2) .dot 0 1 rfl rfl (by simp [DottedTLGen.degree])).1 ∧
      (dot (0 : Fin 1) ▷ obj k 1) ≍ (ShiftedDottedTL.gen (k := k) (n := 2) (m := 2) (t := t)
        (s := t - 2) .dot 1 0 rfl rfl (by simp [DottedTLGen.degree])).1 :=
  dot_tensor k

/-- The translation of the shifts by `s`. -/
def translate (s : ℤ) : ShiftedDottedTL k ⥤ ShiftedDottedTL k :=
  Bicategory.Shifted.translation _ _ s

/-- Shifting preserves the category: it raises the shifts by `s`, takes a generator to the same
generator and is bijective on morphisms. -/
theorem shift_preserves (s t t' : ℤ) {n m : ℕ} (g : DottedTLGen) (a b : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - t') :
    (translate k s).obj (ShiftedDottedTL.obj k t n) = ShiftedDottedTL.obj k (t + s) n ∧
      (translate k s).map (ShiftedDottedTL.gen (k := k) g a b hn hm hd) =
        ShiftedDottedTL.gen g a b hn hm (hd.trans (by ring)) ∧
      ∀ X Y : ShiftedDottedTL k, Function.Bijective ((translate k s).map : (X ⟶ Y) → _) :=
  ⟨rfl, rfl,
    (FurtherNotions.ShiftLemma.translationEquivalence _ _ s).fullyFaithfulFunctor.map_bijective⟩

/-- The shifts of the annular category add `s` to the shift of every summand and compose by
adding. -/
theorem annular_shift (M : AnnularBarNatan k) (s s' : ℤ) (i : M.ι) (t : ℤ) (n : ℕ)
    (h : M.X i = ShiftedDottedTL.obj k t n) :
    (((AnnularBarNatan k).str.2.2.2 s).obj M).X i = ShiftedDottedTL.obj k (t + s) n ∧
      ((AnnularBarNatan k).str.2.2.2 s').obj (((AnnularBarNatan k).str.2.2.2 s).obj M) =
        ((AnnularBarNatan k).str.2.2.2 (s + s')).obj M := by
  refine ⟨?_, ?_⟩
  · change (translate k s).obj (M.X i) = _
    rw [h]
    rfl
  · refine congrArg (fun f => (⟨M.ι, f⟩ : Mat_ (ShiftedDottedTL k))) (funext fun j => ?_)
    exact Bicategory.Shifted.Hom.ext rfl (add_assoc _ _ _)

/-- Nothing of the graded morphism spaces is lost: the morphisms of degree `j` from `cⁿ` to `cᵐ`
are those from `q^t cⁿ` to `q^(t-j) cᵐ`, and their sum over `j` is all of them. -/
theorem graded_recovered (t : ℤ) (n m : ℕ) :
    DirectSum.IsInternal (Bicategory.Grading.deg (obj k n) (obj k m)) ∧
      ∀ j : ℤ, Set.range (fun f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k (t - j) m =>
        f.1) = (Bicategory.Grading.deg (obj k n) (obj k m) j : Set (obj k n ⟶ obj k m)) :=
  ⟨Bicategory.Grading.isInternal _ _, fun j => Set.ext fun x => by
    have hj : t - (t - j) = j := by omega
    refine ⟨?_, fun hx => ⟨⟨x, Bicategory.Grading.mem_of_eq hj.symm hx⟩, rfl⟩⟩
    rintro ⟨f, rfl⟩
    exact Bicategory.Grading.mem_of_eq hj f.2⟩

/-- The formal sum of the shifts `q^(a i) cⁿ` is the copower of `cⁿ` with a graded space with a
basis in the degrees `a i`: its morphisms to `q^s cᵐ` are the families of morphisms `cⁿ ⟶ cᵐ`
of degrees `a i - s`. -/
theorem copower {ι : Type} [Fintype ι] (a : ι → ℤ) (s : ℤ) (n m : ℕ) :
    ∃ e : ((⟨ι, fun i => ShiftedDottedTL.obj k (a i) n⟩ : Mat_ (ShiftedDottedTL k)) ⟶
        (Mat_.embedding _).obj (ShiftedDottedTL.obj k s m)) ≃
        ∀ i, Bicategory.Grading.deg (obj k n) (obj k m) (a i - s),
      ∀ f i, ((e f i).1 : obj k n ⟶ obj k m) = (f i PUnit.unit).1 :=
  ⟨{ toFun := fun f i => f i PUnit.unit
     invFun := fun g i _ => g i
     left_inv := fun _ => funext fun _ => funext fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- The completion has what it was to adjoin, finite sums, and so completing it again gives an
equivalent category. -/
theorem completion_idempotent :
    Limits.HasFiniteBiproducts (Mat_ (ShiftedDottedTL k)) ∧
      (Mat_.embedding (Mat_ (ShiftedDottedTL k))).IsEquivalence := by
  let E := Mat_.embedding (Mat_ (ShiftedDottedTL k))
  have : E.EssSurj := ⟨fun M => ⟨Limits.biproduct M.X, ⟨E.mapBiproduct M.X ≪≫
    (Mat_.isoBiproductEmbedding M).symm⟩⟩⟩
  exact ⟨inferInstance, { }⟩

/-- Scalars act as the scalars do in the representation on graded spaces, and so a multiple of an
empty configuration determines its scalar. -/
theorem scalar_values {X Y : ShiftedDottedTL k} (c : k) (f : X ⟶ Y) (t : ℤ) :
    (pol k).map (c • f).1 = c • (pol k).map f.1 ∧
      Function.Injective fun c : k => c • 𝟙 (ShiftedDottedTL.obj k t 0) := by
  refine ⟨CategoryTheory.Functor.map_smul (F := pol k) (r := c) (f := f.1), fun a b h => ?_⟩
  have h1 := congrArg (fun g : ShiftedDottedTL.obj k t 0 ⟶ ShiftedDottedTL.obj k t 0 =>
    (pol k).map g.1) h
  have h2 : a • 𝟙 (ModuleCat.of k k) = b • 𝟙 (ModuleCat.of k k) :=
    (((pol k).map_smul a _).trans (congrArg (a • ·) ((pol k).map_id (obj k 0)))).symm.trans
      (h1.trans (((pol k).map_smul b _).trans (congrArg (b • ·) ((pol k).map_id (obj k 0)))))
  simpa using congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k => g.hom (1 : k)) h2

/-- The source's lemma on shifts: `Y` is the shift of `X` by `j` exactly when its covariant functor
is that of `X` with the degrees lowered by `j`, and exactly when its contravariant functor is that
of `X` with the degrees raised by `j`. -/
theorem shift_lemma (j : ℤ) (X Y : ShiftedDottedTL k) :
    List.TFAE [
      Nonempty (Y ≅ (translate k j).obj X),
      Nonempty (coyoneda.obj (.op Y) ≅ translate k (-j) ⋙ coyoneda.obj (.op X)),
      Nonempty (yoneda.obj Y ≅ (translate k (-j)).op ⋙ yoneda.obj X)] :=
  FurtherNotions.ShiftLemma.tfae j X Y

/-- The identity of `cⁿ` is an invertible morphism of degree `j` from `q^t cⁿ` to `q^(t+j) cⁿ`. -/
theorem shift_invertible (t j : ℤ) (n : ℕ) :
    ∃ e : ShiftedDottedTL.obj k t n ≅ (translate k (-j)).obj (ShiftedDottedTL.obj k (t + j) n),
      e.hom.1 = 𝟙 (obj k n) :=
  ⟨FurtherNotions.ShiftLemma.isoOfShiftEq (obj k n) (add_neg_cancel_right t j).symm, rfl⟩

/-- The identity of a tensor power is not zero. -/
theorem id_power_ne_zero [Nontrivial k] (n : ℕ) : 𝟙 (obj k n) ≠ 0 := by
  intro h
  have h1 := congrArg (pol k).map h
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
  obtain ⟨F, hF⟩ := (flat_bijective (k := k) n).2 fun _ => 1
  have h2 : F = 0 :=
    congrArg (fun g : (pol k).obj (obj k n) ⟶ (pol k).obj (obj k n) => g.hom F) h1
  rw [h2, map_zero] at hF
  exact zero_ne_one (α := k) (congrFun hF fun _ => true)

/-- An isomorphism has degree zero: different shifted powers are not isomorphic. -/
theorem shifted_iso_iff [Nontrivial k] (t s : ℤ) (n m : ℕ) :
    Nonempty (@Iso (ShiftedDottedTL k) (ShiftedDottedTL k).str.1 (ShiftedDottedTL.obj k t n)
      (ShiftedDottedTL.obj k s m)) ↔ t = s ∧ n = m := by
  refine ⟨fun ⟨(e : ShiftedDottedTL.obj k t n ≅ ShiftedDottedTL.obj k s m)⟩ => ?_, ?_⟩
  · have h1 : e.hom.1 ≫ e.inv.1 = 𝟙 (obj k n) := congrArg Subtype.val e.hom_inv_id
    have h2 : e.inv.1 ≫ e.hom.1 = 𝟙 (obj k m) := congrArg Subtype.val e.inv_hom_id
    have hf : e.hom ≠ 0 := fun h => id_power_ne_zero k n <| by
      rw [← h1, h]
      exact Limits.zero_comp
    have hg : e.inv ≠ 0 := fun h => id_power_ne_zero k m <| by
      rw [← h2, h]
      exact Limits.zero_comp
    refine ⟨le_antisymm (shifted_hom_degree k _ hg).2.1 (shifted_hom_degree k _ hf).2.1, ?_⟩
    let i : obj k n ≅ obj k m := ⟨e.hom.1, e.inv.1, h1, h2⟩
    have r := ((LinearEquiv.ofBijective _ (flat_bijective (k := k) n)).symm.trans
      (((pol k).mapIso i).toLinearEquiv.trans
        (LinearEquiv.ofBijective _ (flat_bijective (k := k) m)))).finrank_eq
    simpa using r
  · rintro ⟨rfl, rfl⟩
    exact ⟨Iso.refl _⟩

/-- The relation between the dots on two strands is an equation between sums of morphisms from
`q^t c²` to `q^s c²` with `t - s = 2`. -/
theorem shifted_neck (t s : ℤ) (h : 2 = t - s) :
    (ShiftedDottedTL.gen .dot 0 1 rfl rfl h + ShiftedDottedTL.gen .dot 1 0 rfl rfl h :
        ShiftedDottedTL.obj k t 2 ⟶ ShiftedDottedTL.obj k s 2) =
      ShiftedDottedTL.gen .dot 0 1 rfl rfl h ≫ ShiftedDottedTL.turnback s (0 : Fin 1) +
        ShiftedDottedTL.turnback t (0 : Fin 1) ≫ ShiftedDottedTL.gen .dot 0 1 rfl rfl h :=
  Subtype.ext ((neck k).trans (congrArg _ (Category.assoc _ _ _).symm))

/-- The source's recognition of finite biproducts: inclusions and projections exhibit one exactly
when the identity is the sum of their composites. -/
theorem biproduct_recognition {J : Type} [Fintype J] {X : J → ShiftedDottedTL k}
    (b : Limits.Bicone X) : Nonempty b.IsBilimit ↔ ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt :=
  ⟨fun ⟨h⟩ => Limits.IsBilimit.total h, fun h => ⟨Limits.isBilimitOfTotal b h⟩⟩

/-- Biproducts are absolute: every additive functor takes finite biproducts of shifted powers to
biproducts. -/
theorem biproduct_absolute {D : Type*} [Category* D] [Preadditive D] (F : ShiftedDottedTL k ⥤ D)
    [F.Additive] {J : Type} [Finite J] {X : J → ShiftedDottedTL k} (b : Limits.Bicone X)
    (hb : b.IsBilimit) : Nonempty (F.mapBicone b).IsBilimit :=
  ⟨Limits.isBilimitOfPreserves F hb⟩

/-- The addition of morphisms is determined by the category: over a field of characteristic zero
there is no other preadditive structure on it. -/
theorem additive_unique (k : Type) [Field k] [CharZero k] :
    Subsingleton (Preadditive (ShiftedDottedTL k)) := by
  refine FurtherNotions.DoubledObjects.subsingleton_preadditive fun ⟨X, t⟩ => ?_
  obtain ⟨n, rfl⟩ := obj_surjective k X
  let u (a n : ℕ) (h : a ≤ n) : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t (n + 2) :=
    ShiftedDottedTL.gen .cup a (n - a) (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) (sub_self t).symm
  let c (a n : ℕ) (h : a ≤ n) : ShiftedDottedTL.obj k t (n + 2) ⟶ ShiftedDottedTL.obj k t n :=
    ShiftedDottedTL.gen .cap a (n - a) (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) (sub_self t).symm
  have huc (a n : ℕ) (h : a ≤ n) : u a n h ≫ c a n h = (2 : k) • 𝟙 _ :=
    Subtype.ext (FurtherNotions.AnnularCob.cupAt_capAt_self a n h)
  exact ⟨_, FurtherNotions.DoubledObjects.exists_double_of_circles (k := k) (huc 0 n n.zero_le)
    (huc 0 (n + 2) (n + 2).zero_le) (huc 1 (n + 2) (by omega))
    (Subtype.ext (FurtherNotions.AnnularCob.cupAt_capAt_succ 0 (n + 2) (by omega) (by omega)))
    (Subtype.ext (FurtherNotions.AnnularCob.cupAt_succ_capAt 0 (n + 2) (by omega) (by omega)))⟩

/-- Over a field of characteristic zero the representation is faithful: the relations of the source
are all that hold between its dots, cups and caps. -/
theorem representation_faithful (k : Type) [Field k] [CharZero k] : (pol k).Faithful :=
  inferInstance

/-- The representation on the source's prototype, the graded vector spaces: the shifted powers have
the graded rank `q^t (q + q⁻¹)ⁿ`, sums and multiples of morphisms act by those of the maps, and
different morphisms by different maps. -/
theorem graded_representation (k : Type) [Field k] [CharZero k] :
    ∃ F : ShiftedDottedTL k ⥤ GradedObject ℤ (ModuleCat.{0} k), F.Faithful ∧
      (∀ {X Y : ShiftedDottedTL k} (c : k) (f g : X ⟶ Y) (d : ℤ),
        F.map (c • f + g) d = c • F.map f d + F.map g d) ∧
      ∀ (t : ℤ) (n : ℕ) (d : ℤ), (Module.finrank k (F.obj (ShiftedDottedTL.obj k t n) d) : ℤ) =
        ((T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ n).coeff d := by
  let P := KirbyColour.unknotFunctor (k := k)
  let F : ShiftedDottedTL k ⥤ GradedObject ℤ (ModuleCat.{0} k) :=
    { obj := fun X d => P.toFunctor.obj (fun _ => X) (0, d)
      map := fun f d => P.toFunctor.map (fun _ => f) (0, d)
      map_id := fun X => funext fun d => congrFun (P.toFunctor.map_id fun _ => X) (0, d)
      map_comp := fun {X Y Z} f g => funext fun d =>
        congrFun (P.toFunctor.map_comp (X := fun _ : Fin 1 => X) (Y := fun _ => Y)
          (Z := fun _ => Z) (fun _ => f) fun _ => g) (0, d) }
  refine ⟨F, ⟨fun {X Y f g} h => Subtype.ext ((pol k).map_injective ?_)⟩, fun c f g d => ?_,
    fun t n d => (KirbyColour.finrank_unknotFunctor t n (0, d)).trans (if_pos rfl)⟩
  · obtain ⟨t, n, rfl⟩ := KirbyColour.exists_obj_eq X
    let e := LinearEquiv.ofBijective _ (flat_bijective (k := k) n)
    have key : ((pol k).map f.1).hom ∘ₗ e.symm.toLinearMap =
        ((pol k).map g.1).hom ∘ₗ e.symm.toLinearMap := by
      refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
      have hx : e.symm (Pi.single x 1) ∈ KirbyColour.unknotPart (ShiftedDottedTL.obj k t n)
          (0, KirbyColour.monomialDegree t x) := by
        rw [KirbyColour.unknotPart, if_pos rfl, KirbyColour.mem_polPart_obj]
        intro y hy
        rw [show flat n (e.symm (Pi.single x 1)) = Pi.single x 1 from e.apply_symm_apply _] at hy
        rw [show y = x by by_contra h; exact hy (Pi.single_eq_of_ne h 1)]
      exact congrArg Subtype.val (congrArg (fun m => m.hom ⟨_, hx⟩)
        (congrFun h (KirbyColour.monomialDegree t x)))
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    rw [← e.symm_apply_apply v]
    exact LinearMap.congr_fun key (e v)
  · refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    change (pol k).map (c • f + g).1 v.1 = c • (pol k).map f.1 v.1 + (pol k).map g.1 v.1
    rw [show (c • f + g).1 = c • f.1 + g.1 from rfl, Functor.map_add, Functor.map_smul]
    rfl

/-- Over a field of characteristic zero the endomorphisms of a shifted empty configuration are the
scalars. -/
theorem end_empty (k : Type) [Field k] [CharZero k] (t : ℤ) :
    Function.Bijective fun c : k => c • 𝟙 (ShiftedDottedTL.obj k t 0) := by
  refine ⟨(scalar_values k (0 : k) (𝟙 (ShiftedDottedTL.obj k t 0)) t).2, fun f => ?_⟩
  let F : ModuleCat.of k k ⟶ ModuleCat.of k k := (pol k).map f.1
  refine ⟨F.hom 1, Subtype.ext ((pol k).map_injective ?_)⟩
  refine (CategoryTheory.Functor.map_smul (F := pol k) (r := F.hom 1) (f := 𝟙 (obj k 0))).trans ?_
  rw [CategoryTheory.Functor.map_id]
  refine ModuleCat.hom_ext (LinearMap.ext fun x : k => ?_)
  exact ((mul_comm (F.hom 1) x).trans (F.hom.map_smul x 1).symm).trans (congrArg F.hom (mul_one x))

/-- Over a field of characteristic zero the endomorphisms of one strand have the degrees of the
identity and of the dot: there are nonzero morphisms `q^t c ⟶ q^s c` exactly for `t - s` equal to
`0` or `2`. -/
theorem strand_hom_iff (k : Type) [Field k] [CharZero k] (t s : ℤ) :
    Nontrivial (ShiftedDottedTL.obj k t 1 ⟶ ShiftedDottedTL.obj k s 1) ↔ t = s ∨ t = s + 2 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : ShiftedDottedTL.obj k t 1 ⟶ ShiftedDottedTL.obj k s 1)
    obtain ⟨-, hts, -⟩ := shifted_hom_degree k f hf
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 1 → Bool, 2 * (Kirby.Pol.weight b : ℤ) - (1 : ℕ) =
        2 * (Kirby.Pol.weight a : ℤ) - (1 : ℕ) + (t - s) := by
      by_contra! hne
      let e := LinearEquiv.ofBijective _ (flat_bijective (k := k) 1)
      have h0 : ((pol k).map f.1).hom ∘ₗ e.symm.toLinearMap = 0 := by
        refine LinearMap.pi_ext' fun a => LinearMap.ext_ring (e.injective (funext fun b => ?_))
        by_contra hb
        refine hne a b ((pol_degrees k f).2.2 (e.symm (Pi.single a 1)) _ (fun a' ha' => ?_) b hb)
        rw [show flat 1 (e.symm (Pi.single a 1)) = Pi.single a 1 from e.apply_symm_apply _] at ha'
        rw [show a' = a by by_contra h; exact ha' (Pi.single_eq_of_ne h 1)]
      refine hf (Subtype.ext (FurtherNotions.AnnularCob.eq_zero_of_pol_map_eq_zero f.1
        (ModuleCat.hom_ext (LinearMap.ext fun F => ?_))))
      rw [← e.symm_apply_apply F]
      exact LinearMap.congr_fun h0 (e F)
    simp only [Kirby.Pol.weight, Fin.sum_univ_one] at hab
    split_ifs at hab <;> omega
  · rintro (rfl | rfl)
    · exact ⟨𝟙 _, 0, fun h => id_power_ne_zero k 1 (congrArg Subtype.val h)⟩
    · exact ⟨ShiftedDottedTL.gen .dot 0 0 rfl rfl (by simp [DottedTLGen.degree]), 0,
        fun h => dot_ne_zero k (congrArg Subtype.val h)⟩

/-- The shifts of the annular category are proper: a shift by a nonzero integer takes some object
to one that is not isomorphic to it. -/
theorem annular_shift_moves [Nontrivial k] (s : ℤ) (hs : s ≠ 0) :
    ∃ M : AnnularBarNatan k, IsEmpty (@Iso _ (AnnularBarNatan k).str.1
      (@Functor.obj _ (AnnularBarNatan k).str.1 _ (AnnularBarNatan k).str.1
        ((AnnularBarNatan k).str.2.2.2 s) M) M) := by
  refine ⟨(Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0), ⟨fun e => hs ?_⟩⟩
  let e' : (Mat_.embedding _).obj (ShiftedDottedTL.obj k (0 + s) 0) ≅
    (Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0) := e
  have := ((shifted_iso_iff k _ _ _ _).1 ⟨(Mat_.embedding (ShiftedDottedTL k)).preimageIso e'⟩).1
  rwa [zero_add] at this

/-- A circle around the hole cannot be removed: one strand is not the sum of the shifts of the
empty curve by `1` and by `-1`. -/
theorem essential_circle [Nontrivial k] :
    IsEmpty ((⟨PUnit, fun _ => ShiftedDottedTL.obj k 0 1⟩ : AnnularBarNatan k) ≅
      ⟨Bool, fun b => ShiftedDottedTL.obj k (if b then 1 else -1) 0⟩) := by
  refine ⟨fun e => id_power_ne_zero k 1 ?_⟩
  have h : e.hom = 0 := Mat_.hom_ext _ _ fun i j => by
    by_contra h
    exact absurd (shifted_hom_degree k _ h).2.2 (by decide)
  have h1 := e.hom_inv_id
  rw [h, Limits.zero_comp] at h1
  have h2 := congrArg Subtype.val (congrFun₂ h1 PUnit.unit PUnit.unit)
  rw [Mat_.id_apply_self] at h2
  exact h2.symm

/-- The tensor product of the annular category, that of formal sums of shifted powers. -/
@[reducible] def annularTensor : MonoidalCategory (AnnularBarNatan k) :=
  inferInstanceAs (MonoidalCategory
    (EndMonoidal (Bicategory.FormalSums.of (Bicategory.Shifted.mk (pt k)))))

/-- Formal sums are multiplied out, and the shifts and the numbers of circles are added. -/
theorem annular_tensor {ι κ : Type} [Fintype ι] [Fintype κ] (t : ι → ℤ) (n : ι → ℕ) (s : κ → ℤ)
    (m : κ → ℕ) :
    (annularTensor k).tensorObj ⟨ι, fun i => ShiftedDottedTL.obj k (t i) (n i)⟩
        ⟨κ, fun j => ShiftedDottedTL.obj k (s j) (m j)⟩ =
      ⟨ι × κ, fun i => ShiftedDottedTL.obj k (t i.1 + s i.2) (n i.1 + m i.2)⟩ :=
  congrArg (Mat_.mk (C := ShiftedDottedTL k) (ι × κ))
    (funext fun i => Prod.ext (obj_tensor k (n i.1) (m i.2)).1 rfl)

section Annulus

open FurtherNotions.AnnularCobordism TopologicalSpace Limits

/-- The formal sums of shifted curves in the annulus, with the matrices of combinations of dotted
surfaces modulo the relations of Bar-Natan. -/
abbrev Cobordisms (k : Type) [CommRing k] : Type 1 := Mat_ (ShiftedCurve k annulus)

/-- The source's proposition: over a field of characteristic zero the annular category is that of
curves and dotted surfaces in the annulus. The power `cⁿ` is the curve of `n` concentric circles,
and the shifts agree. -/
theorem annular_curves (k : Type) [Field k] [CharZero k] :
    ∃ E : AnnularBarNatan k ≌ Cobordisms k, E.functor.Additive ∧
      (∀ s : ℤ, Nonempty ((AnnularBarNatan k).str.2.2.2 s ⋙ E.functor ≅
        E.functor ⋙ (ShiftedCurve.translation s).mapMat_)) ∧
      ∀ (t : ℤ) (n : ℕ), Nonempty (E.functor.obj ⟨PUnit, fun _ => ShiftedDottedTL.obj k t n⟩ ≅
        ⟨PUnit, fun _ => ⟨roundCurve n, t⟩⟩) := by
  obtain ⟨E, i, h1, -, h2, -⟩ := exists_equivalence k
  exact ⟨E, h1, h2, fun t n => ⟨i t n⟩⟩

/-- The dot, the cup and the cap among strands are their surfaces of revolution around the hole, and
the tensor product places curves and surfaces inside each other. -/
theorem annular_surfaces (k : Type) [Field k] [CharZero k] :
    ∃ (F : DottedTL k ⥤ BarNatan k annulus) (i : ∀ n : ℕ, F.obj (obj k n) ≅ ⟨roundCurve n⟩),
      F.Full ∧ F.Faithful ∧ F.Linear k ∧ Nonempty (unmopFunctor (DottedTL k) ⋙ F).Monoidal ∧
        ∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = m),
          F.map (gen g a b hn hm) ≫ (i m).hom =
            (i n).hom ≫ (cls k (genSurface g a b hn hm) : Mor k _ _) := by
  obtain ⟨F, i, h1, h2, -, h3, h4, h5⟩ := exists_monoidalFunctor k
  exact ⟨F, i, h1, h2, h3, h4, h5⟩

/-- The morphism of a dotted surface between two curves in the annulus, where `t - s` is its
degree. -/
def surface {C D : Curve annulus} (W : DottedSurface C D) {t s : ℤ} (h : W.degree = t - s) :
    (⟨PUnit, fun _ => ⟨C, t⟩⟩ : Cobordisms k) ⟶ ⟨PUnit, fun _ => ⟨D, s⟩⟩ :=
  (Mat_.embedding _).map (ShiftedCurve.ofSurface W h)

/-- Neck cutting holds in the annular category: a surface `W` with a neck is the sum of the two
surfaces in which the neck is cut into two caps and one of them gets a dot. -/
theorem neck_cutting (E : AnnularBarNatan k ≌ Cobordisms k) [E.functor.Additive]
    {C D : Curve annulus} {W W₁ W₂ : DottedSurface C D} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab annulus) e) {p q : ℂ × ℝ} (hp : 0 < p.2) (hq : q.2 < 0)
    (hW : W.LooksLike e FurtherNotions.AnnularCobordism.neck ∅) (hW₁ : W₁.LooksLike e caps {p})
    (hW₂ : W₂.LooksLike e caps {q}) (h₁ : W.AgreeOff e W₁) (h₂ : W.AgreeOff e W₂) {t s : ℤ}
    (hd : W.degree = t - s) (hd₁ : W₁.degree = t - s) (hd₂ : W₂.degree = t - s) :
    E.inverse.map (surface k W hd) =
      E.inverse.map (surface k W₁ hd₁) + E.inverse.map (surface k W₂ hd₂) := by
  rw [← Functor.map_add]
  refine congrArg E.inverse.map (Mat_.hom_ext _ _ fun _ _ => Subtype.ext ?_)
  exact cls_eq_add_of_neck he hp hq hW hW₁ hW₂ h₁ h₂

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Circle removal: for a curve `D` in the annulus with a circle that bounds a disc away from the
rest `C`, the object of `D` is the sum of the shifts of that of `C` by `1` and by `-1`. -/
theorem circle_removal (k : Type) [Field k] [CharZero k] (E : AnnularBarNatan k ≌ Cobordisms k)
    [E.functor.Additive] {C D : Curve annulus} {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hM : Metric.closedBall p (2 * r) ⊆ annulus)
    (hC : Disjoint (Metric.closedBall p (2 * r)) C.carrier)
    (hD : D.carrier = C.carrier ∪ Metric.sphere p r) (t : ℤ) :
    Nonempty (E.inverse.obj ⟨PUnit, fun _ => ⟨D, t⟩⟩ ≅
      E.inverse.obj ⟨PUnit, fun _ => ⟨C, t + 1⟩⟩ ⊞
        E.inverse.obj ⟨PUnit, fun _ => ⟨C, t - 1⟩⟩) := by
  obtain ⟨i⟩ := nonempty_iso_biprod_of_circle (k := k) hr hM hC hD t
  have := preservesBinaryBiproducts_of_preservesBiproducts E.inverse
  exact ⟨E.inverse.mapIso i ≪≫ E.inverse.mapBiprod _ _⟩

end Annulus

end FoamCat.DottedTL.Sanity

namespace Supplements.DottedLinear

open CategoryTheory FoamCat

/-- The scalar action is determined by the category up to endomorphisms of the field: in every other
linear structure on it a scalar `c` acts as `φ c`, for ring endomorphisms `φ` that depend on the
parities of the shift and of the number of strands alone. -/
theorem linear_structures (k : Type) [Field k] [CharZero k] (L : Linear k (ShiftedDottedTL k)) :
    ∃ φ : ℤ → ℕ → k →+* k, (∀ t n, φ (t + 2) n = φ t n ∧ φ t (n + 2) = φ t n) ∧
      ∀ {t s : ℤ} {n m : ℕ} (c : k)
        (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m),
        (L.homModule _ _).smul c f = φ t n c • f :=
  exists_ringHom_of_linear k L

/-- Over every ring a multiple of an empty configuration vanishes for the scalar zero alone. -/
theorem smul_id_eq_zero_iff {k : Type} [CommRing k] (t : ℤ) (c : k) :
    c • 𝟙 (ShiftedDottedTL.obj k t 0) = 0 ↔ c = 0 :=
  ⟨fun h => (DottedTL.Sanity.scalar_values k c (𝟙 (ShiftedDottedTL.obj k t 0)) t).2
    (h.trans (zero_smul k _).symm), fun h => h ▸ zero_smul k _⟩

end Supplements.DottedLinear

end
