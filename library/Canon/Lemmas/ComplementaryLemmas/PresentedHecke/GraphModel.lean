import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphGenerators
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness

/-!
# The category of graphs satisfies the relations of the Soergel calculus

For a Demazure surjective realization the category of graphs satisfies all the relations of the
calculus, and different polynomials are different endomorphisms of the unit. So it is a model of the
calculus, `ComplementaryLemmas.GraphCategory.model`.
-/

universe u v w

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization
open scoped DirectSum

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-! ### The one-colour relations -/

section OneColour

variable (s : B)

/-- A start dot on the left input of a merging vertex disappears. -/
theorem unit_eq : (λ_ _).inv ≫ (generators P cs).startDot s ▷ (generators P cs).obj s ≫
    (generators P cs).merge s = 𝟙 _ := by
  refine ((IsClass.leftUnitor _).2.comp (((isClass_startDot s).whiskerRight _).comp
    (isClass_merge s))).eq_of_sub_mem (IsClass.id _) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word] using
    relation_mem_relationCombinations (IsDefiningRelation.unitLeft s)

/-- A start dot on the right input of a merging vertex disappears. -/
theorem unit_eq' : (ρ_ _).inv ≫ (generators P cs).obj s ◁ (generators P cs).startDot s ≫
    (generators P cs).merge s = 𝟙 _ := by
  refine ((IsClass.rightUnitor _).2.comp (((isClass_startDot s).whiskerLeft _).comp
    (isClass_merge s))).eq_of_sub_mem (IsClass.id _) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word] using
    relation_mem_relationCombinations (IsDefiningRelation.unitRight s)

/-- An end dot on the left output of a splitting vertex disappears. -/
theorem counit_eq : (generators P cs).split s ≫ (generators P cs).endDot s ▷
    (generators P cs).obj s ≫ (λ_ _).hom = 𝟙 _ := by
  refine ((isClass_split s).comp (((isClass_endDot s).whiskerRight _).comp
    (IsClass.leftUnitor _).1)).eq_of_sub_mem (IsClass.id _) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word] using
    relation_mem_relationCombinations (IsDefiningRelation.counitLeft s)

/-- An end dot on the right output of a splitting vertex disappears. -/
theorem counit_eq' : (generators P cs).split s ≫ (generators P cs).obj s ◁
    (generators P cs).endDot s ≫ (ρ_ _).hom = 𝟙 _ := by
  refine ((isClass_split s).comp (((isClass_endDot s).whiskerLeft _).comp
    (IsClass.rightUnitor _).1)).eq_of_sub_mem (IsClass.id _) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word] using
    relation_mem_relationCombinations (IsDefiningRelation.counitRight s)

/-- Merging is associative. -/
theorem assoc_eq : (generators P cs).merge s ▷ (generators P cs).obj s ≫
    (generators P cs).merge s = (α_ _ _ _).hom ≫
      (generators P cs).obj s ◁ (generators P cs).merge s ≫ (generators P cs).merge s := by
  refine (((isClass_merge s).whiskerRight _).comp (isClass_merge s)).eq_of_sub_mem
    ((IsClass.associator _ _ _).1.comp (((isClass_merge s).whiskerLeft _).comp
      (isClass_merge s))) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word, tensor_word] using
    relation_mem_relationCombinations (IsDefiningRelation.assoc s)

/-- Splitting is coassociative. -/
theorem coassoc_eq : (generators P cs).split s ≫ (generators P cs).split s ▷
    (generators P cs).obj s = (generators P cs).split s ≫
      (generators P cs).obj s ◁ (generators P cs).split s ≫ (α_ _ _ _).inv := by
  refine ((isClass_split s).comp ((isClass_split s).whiskerRight _)).eq_of_sub_mem
    ((isClass_split s).comp (((isClass_split s).whiskerLeft _).comp
      (IsClass.associator _ _ _).2)) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word, tensor_word] using
    relation_mem_relationCombinations (IsDefiningRelation.coassoc s)

/-- The Frobenius relation. -/
theorem frobenius_eq : (generators P cs).merge s ≫ (generators P cs).split s =
    (generators P cs).split s ▷ (generators P cs).obj s ≫ (α_ _ _ _).hom ≫
      (generators P cs).obj s ◁ (generators P cs).merge s := by
  symm
  refine (((isClass_split s).whiskerRight _).comp ((IsClass.associator _ _ _).1.comp
    ((isClass_merge s).whiskerLeft _))).eq_of_sub_mem
      ((isClass_merge s).comp (isClass_split s)) (by norm_num) ?_
  simpa [whisker_word, ← word_append, Layer.whisker, obj_word, tensor_word] using
    relation_mem_relationCombinations (IsDefiningRelation.frobeniusLeft s)

/-- The needle is zero. -/
theorem needle_eq : (generators P cs).split s ≫ (generators P cs).merge s = 0 := by
  refine ((isClass_split s).comp (isClass_merge s)).eq_zero ?_
  simpa [← word_append, obj_word] using
    relation_mem_relationCombinations (IsDefiningRelation.needle s)

/-- The barbell is the box holding the simple root. -/
theorem barbell_eq : (generators P cs).startDot s ≫ (generators P cs).endDot s =
    (generators P cs).box (SymmetricAlgebra.ι k _ (P.root s)) := by
  refine ((isClass_startDot s).comp (isClass_endDot s)).eq_of_sub_mem
    (isClass_box ⟨_, P.root_mem_doubledIntGrading s⟩) (by norm_num) ?_
  simpa [← word_append, unit_word] using
    relation_mem_relationCombinations (IsDefiningRelation.barbell s)

end OneColour

/-! ### Polynomial forcing -/

omit [IsDomain k] in
/-- Group elements keep the degree of polynomials. -/
theorem polyAction_mem_doubledIntGrading (x : W) {i : ℤ} {r : SymmetricAlgebra k (Dual k h)}
    (hr : r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    P.polyAction cs x r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i := by
  have hle : (LinearMap.range (SymmetricAlgebra.ι k (Dual k h))).map
      (P.polyAction cs x).toLinearMap ≤ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) := by
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    simp only [AlgHom.toLinearMap_apply, polyAction, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply, LinearMap.mem_range_self]
  have key : (SymmetricAlgebra.doubledIntGrading k (Dual k h) i).map
      (P.polyAction cs x).toLinearMap ≤ SymmetricAlgebra.doubledIntGrading k (Dual k h) i := by
    simp only [SymmetricAlgebra.doubledIntGrading, Submodule.map_iSup, Submodule.map_pow]
    exact iSup₂_mono fun n _ => pow_le_pow_left' hle n
  exact key (Submodule.mem_map_of_mem hr)

/-- A box of one degree may be moved through a strand, at the price of a broken strand. -/
theorem forcing_of_mem (hd : P.IsDemazureSurjective) (s : B) {i : ℤ}
    (f f' : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (g : SymmetricAlgebra.doubledIntGrading k (Dual k h) (i - 2))
    (hf : (f' : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f)
    (hg : SymmetricAlgebra.ι k _ (P.root s) * (g : SymmetricAlgebra k (Dual k h)) = f - f') :
    (λ_ _).inv ≫ ((generators P cs).box f : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ▷
        (generators P cs).obj s ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ (generators P cs).obj s ◁
          ((generators P cs).box f' : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ≫ (ρ_ _).hom +
        (generators P cs).endDot s ≫ ((generators P cs).box g : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ≫
          (generators P cs).startDot s := by
  have hL := ((IsClass.leftUnitor _).2.comp (((isClass_box (cs := cs) f).whiskerRight
    ((generators P cs).obj s)).comp (IsClass.leftUnitor _).1)).of_eq (n := i) (by simp)
      (d := word [⟨[], .box i f, [s]⟩]) (by simp [whisker_word, Layer.whisker, obj_word])
  have hR := ((IsClass.rightUnitor _).2.comp (((isClass_box (cs := cs) f').whiskerLeft
    ((generators P cs).obj s)).comp (IsClass.rightUnitor _).1)).of_eq (n := i) (by simp)
      (d := word [⟨[s], .box i f', []⟩]) (by simp [whisker_word, Layer.whisker, obj_word])
  have hG := ((isClass_endDot (P := P) (cs := cs) s).comp ((isClass_box (cs := cs) g).comp
    (isClass_startDot s))).of_eq (n := i) (by ring)
      (d := word [⟨[], .endDot s, []⟩, ⟨[], .box (i - 2) g, []⟩, ⟨[], .startDot s, []⟩])
        (by simp [← word_append])
  have h := ((hL.sub hR).sub hG).eq_zero (relation_mem_relationCombinations (cs := cs)
    (IsDefiningRelation.forcing s i f f' g (hd.root_ne_zero s) hf hg))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h)

omit [IsDomain k] in
/-- Group elements act on the homogeneous parts of a polynomial. -/
theorem decompose_polyAction (x : W) (f : SymmetricAlgebra k (Dual k h)) (i : ℤ) :
    (DirectSum.decompose (SymmetricAlgebra.doubledIntGrading k (Dual k h)) (P.polyAction cs x f) i :
        SymmetricAlgebra k (Dual k h)) =
      P.polyAction cs x
        (DirectSum.decompose (SymmetricAlgebra.doubledIntGrading k (Dual k h)) f i) := by
  induction f using DirectSum.Decomposition.inductionOn
    (SymmetricAlgebra.doubledIntGrading k (Dual k h)) with
  | zero => simp
  | @homogeneous j f =>
    rw [DirectSum.decompose_of_mem _ (polyAction_mem_doubledIntGrading (cs := cs) (P := P) x f.2),
      DirectSum.decompose_coe]
    by_cases hij : j = i
    · subst hij
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
      simp
  | add f g hf hg => simp [hf, hg]

/-- A box may be moved through a strand, at the price of a broken strand. -/
theorem forcing_eq (hd : P.IsDemazureSurjective) (s : B) (f g : SymmetricAlgebra k (Dual k h))
    (hg : SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f) :
    (λ_ _).inv ≫ ((generators P cs).box f : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ▷
        (generators P cs).obj s ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ (generators P cs).obj s ◁
          ((generators P cs).box (P.polyAction cs (cs.simple s) f) :
            𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ≫ (ρ_ _).hom +
        (generators P cs).endDot s ≫ ((generators P cs).box g : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ≫
          (generators P cs).startDot s := by
  classical
  let 𝒜 := SymmetricAlgebra.doubledIntGrading k (Dual k h)
  let S : Finset ℤ := (DirectSum.decompose 𝒜 f).support ∪
    (DirectSum.decompose 𝒜 g).support.image (· + 2)
  have hfS : f = ∑ i ∈ S, (DirectSum.decompose 𝒜 f i : SymmetricAlgebra k (Dual k h)) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 f]
    refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
    simpa using hi
  have hgS : g = ∑ i ∈ S, (DirectSum.decompose 𝒜 g (i - 2) : SymmetricAlgebra k (Dual k h)) := by
    calc
      g = ∑ j ∈ (DirectSum.decompose 𝒜 g).support,
          (DirectSum.decompose 𝒜 g j : SymmetricAlgebra k (Dual k h)) :=
        (DirectSum.sum_support_decompose 𝒜 g).symm
      _ = ∑ i ∈ (DirectSum.decompose 𝒜 g).support.image (· + 2),
          (DirectSum.decompose 𝒜 g (i - 2) : SymmetricAlgebra k (Dual k h)) := by
        rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
        exact Finset.sum_congr rfl fun j _ => congrArg
          (fun i => (DirectSum.decompose 𝒜 g i : SymmetricAlgebra k (Dual k h)))
          (add_sub_cancel_right j 2).symm
      _ = _ := Finset.sum_subset Finset.subset_union_right fun i _ hi => by
        have : i - 2 ∉ (DirectSum.decompose 𝒜 g).support := fun h' =>
          hi (Finset.mem_image.2 ⟨i - 2, h', by ring⟩)
        simpa using this
  have key : ∀ i, SymmetricAlgebra.ι k _ (P.root s) *
      (DirectSum.decompose 𝒜 g (i - 2) : SymmetricAlgebra k (Dual k h)) =
        DirectSum.decompose 𝒜 f i - P.polyAction cs (cs.simple s) (DirectSum.decompose 𝒜 f i) := by
    intro i
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (P.root_mem_doubledIntGrading s),
      add_sub_cancel, hg, DirectSum.decompose_sub, ← decompose_polyAction]
    rfl
  rw [hfS, hgS]
  generalize S = T
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h₁ := forcing_of_mem (cs := cs) hd s (DirectSum.decompose 𝒜 f i)
      ⟨_, polyAction_mem_doubledIntGrading (cs := cs) (P := P) (cs.simple s)
        (DirectSum.decompose 𝒜 f i).2⟩ (DirectSum.decompose 𝒜 g (i - 2)) rfl (key i)
    have hb : ∀ a b : SymmetricAlgebra k (Dual k h),
        ((generators P cs).box (a + b) : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) =
          (generators P cs).box a + (generators P cs).box b :=
      fun a b => map_add (generators P cs).box a b
    rw [map_add (P.polyAction cs (cs.simple s)), hb, hb, hb, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.comp_add, Preadditive.comp_add, h₁, ih]
    abel

/-! ### The relations in several colours -/

/-- A combination of graphs of two or three colours is zero if its localization matrix vanishes. -/
theorem multiColour_eq (hd : P.IsDemazureSurjective) (J : Finset B) (hJ : J.card = 2 ∨ J.card = 3)
    (hfin : Finite (Subgroup.closure (cs.simple '' (J : Set B)) : Subgroup W))
    {x y : List B} (hx : ∀ s ∈ x, s ∈ J) (hy : ∀ s ∈ y, s ∈ J) {n : ℤ} {m : ℕ} (c : Fin m → k)
    (ls : Fin m → List P.Layer) (hls : ∀ i, IsGraph (ls i) x y n ∧ UsesColours J (ls i))
    (hzero : ∀ e f : List Bool, e.length = x.length → f.length = y.length →
      matrixEntry cs e f (∑ i, c i • word (ls i)) = 0) :
    ∑ i, c i • (generators P cs).evalWord (ls i) x y = 0 := by
  refine (IsClass.sum Finset.univ fun i =>
    (isClass_evalWord (cs := cs) (hls i).1).smul (c i)).eq_zero ?_
  rw [wordObj_word, wordObj_word]
  exact relation_mem_relationCombinations (IsDefiningRelation.multiColour J hJ hfin
    (fun s _ => hd.root_ne_zero s) hx hy (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hls i, rfl⟩)) hzero)

/-! ### The localization matrix -/

/-- The localization matrix of a consequence of the relations vanishes. -/
theorem matrixEntry_eq_zero_of_mem_consequences (hd : P.IsDemazureSurjective) {x y : List B}
    {c : P.LayerAlgebra} (hc : c ∈ consequences P cs x y) {e f : List Bool}
    (he : e.length = x.length) (hf : f.length = y.length) : matrixEntry cs e f c = 0 := by
  induction hc using Submodule.iSup_induction' with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mem n c hc => exact matrixEntry_eq_zero_of_mem_relationCombinations hd hc he hf

/-- The entry at `(e, f)` of the localization matrix of a morphism. -/
def entry (hd : P.IsDemazureSurjective) {X Y : GraphCategory P cs} (e f : List Bool)
    (he : e.length = X.word.length) (hf : f.length = Y.word.length) :
    (X ⟶ Y) →ₗ[k] FractionRing (SymmetricAlgebra k (Dual k h)) :=
  Submodule.liftQ _ (matrixEntry cs e f ∘ₗ (combinations P X.word Y.word).subtype)
    fun _ hc => matrixEntry_eq_zero_of_mem_consequences hd hc he hf

/-- The localization matrix of a class is that of its combination of graphs. -/
theorem IsClass.entry_eq (hd : P.IsDemazureSurjective) {X Y : GraphCategory P cs}
    {e f : List Bool} (he : e.length = X.word.length) (hf : f.length = Y.word.length)
    {φ : X ⟶ Y} {n : ℤ} {c : P.LayerAlgebra} (hφ : IsClass φ n c) :
    entry hd e f he hf φ = matrixEntry cs e f c := by
  obtain ⟨hc, rfl⟩ := hφ
  rfl

/-- The localization matrix of a box is the polynomial. -/
theorem entry_box (hd : P.IsDemazureSurjective) (f : SymmetricAlgebra k (Dual k h)) :
    entry hd [] [] rfl rfl ((generators P cs).box f : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) =
      algebraMap _ (FractionRing (SymmetricAlgebra k (Dual k h))) f := by
  induction f using DirectSum.Decomposition.inductionOn
    (SymmetricAlgebra.doubledIntGrading k (Dual k h)) with
  | zero => rw [map_zero, map_zero, map_zero]
  | @homogeneous j f =>
    refine ((isClass_box f).entry_eq hd rfl rfl).trans ?_
    rw [matrixEntry_word]
    simp [wordEntry, bitLists, Layer.entry, Layer.top, Generator.top, Generator.entry,
      subexpression, fractionAction_one]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]

/-- Different polynomials are different endomorphisms of the unit. -/
theorem box_injective (hd : P.IsDemazureSurjective) : Function.Injective (generators P cs).box :=
  fun f g e => IsFractionRing.injective (SymmetricAlgebra k (Dual k h)) (FractionRing _) <| by
    rw [← entry_box (cs := cs) hd f, ← entry_box (cs := cs) hd g, e]

end ComplementaryLemmas.GraphModel
