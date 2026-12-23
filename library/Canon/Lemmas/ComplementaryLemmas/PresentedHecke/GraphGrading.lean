import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphModel
import Canon.RepresentationTheory.Soergel.Diagrammatic.Karoubi

/-!
# The grading of the category of graphs

The degrees of graphs grade the category of graphs: the relations are homogeneous, so a combination
of graphs vanishes exactly if each of its homogeneous parts does. The grading itself is
`ComplementaryLemmas.GraphCategory.grading`.

## Main definitions

* `ComplementaryLemmas.GraphModel.part`: the part of degree `n` of a combination of words of layers.
-/

universe u v w

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization
open scoped DirectSum

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-! ### Homogeneous parts of combinations of graphs -/

/-- The sum of the degrees of the layers of a graph is its degree. -/
theorem sum_degree_eq {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n) :
    (ls.map fun a => a.gen.degree).sum = n := by
  induction hls using IsGraph.induction with
  | nil x => rfl
  | cons a _ ih => rw [List.map_cons, List.sum_cons, ih]

/-- The part of degree `n` of a combination of words of layers. -/
def part (n : ℤ) : P.LayerAlgebra →ₗ[k] P.LayerAlgebra :=
  Finsupp.linearCombination k (fun ls : FreeMonoid P.Layer =>
    if (ls.toList.map fun a => a.gen.degree).sum = n then word ls.toList else 0) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The part of degree `n` of a word of layers. -/
theorem part_word (n : ℤ) (ls : List P.Layer) :
    part n (word ls) = if (ls.map fun a => a.gen.degree).sum = n then word ls else 0 := by
  simp only [part, word, MonoidAlgebra.of_apply, LinearMap.comp_apply]
  refine (Finsupp.linearCombination_single ..).trans ?_
  rw [one_smul]
  rfl

/-- The part of degree `n` of a combination of graphs of degree `m` is all of it or nothing. -/
theorem part_of_mem {x y : List B} {m : ℤ} (n : ℤ) {c : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations x y m) : part n c = if m = n then c else 0 := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]; split_ifs <;> simp
  | smul t a _ ha => rw [map_smul, ha]; split_ifs <;> simp
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    rw [part_word, sum_degree_eq hls]

variable [IsDomain k]

/-- The relations are homogeneous. -/
theorem mem_graphCombinations_of_isDefiningRelation {x y : List B} {n : ℤ} {c : P.LayerAlgebra}
    (hc : P.IsDefiningRelation cs x y n c) : c ∈ P.graphCombinations x y n := by
  have hw : ∀ {ls : List P.Layer} {x y : List B} {n : ℤ}, IsGraph ls x y n →
      word ls ∈ P.graphCombinations x y n := fun h => word_mem h
  cases hc with
  | interchange g g' y =>
    refine sub_mem (hw ?_) (hw ?_) <;>
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top]
  | boxAdd i f g =>
    refine sub_mem (sub_mem (hw ?_) (hw ?_)) (hw ?_) <;>
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree]
  | boxSMul i c f =>
    refine sub_mem (hw ?_) (Submodule.smul_mem _ _ (hw ?_)) <;>
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree]
  | boxOne =>
    refine sub_mem (hw ?_) (one_mem_graphCombinations _)
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  | forcing s i f f' g hs hf hg =>
    refine sub_mem (sub_mem (hw ?_) (hw ?_)) (hw ?_) <;>
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree]
  | unitLeft s | unitRight s | counitLeft s | counitRight s =>
    refine sub_mem (hw ?_) (one_mem_graphCombinations _)
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  | needle s =>
    refine hw ?_
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  | multiColour J hJ hfin hroot hx hy hc hzero =>
    refine Submodule.span_mono (Set.image_mono fun ls hls => hls.1) hc
  | _ =>
    refine sub_mem (hw ?_) (hw ?_) <;>
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree]

/-- The consequences of the relations in one degree are combinations of graphs of this degree. -/
theorem relationCombinations_le (x y : List B) (n : ℤ) :
    P.relationCombinations cs x y n ≤ P.graphCombinations x y n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, l, r, m, m₁, m₂, c, pre, post, hR, hpre, hpost, rfl, rfl⟩
  exact mul_mem_graphCombinations (mul_mem_graphCombinations hpre
    (whisker_mem_graphCombinations l r (mem_graphCombinations_of_isDefiningRelation hR)) rfl)
      hpost rfl

/-- The homogeneous parts of a consequence of the relations are consequences of the relations. -/
theorem part_mem_relationCombinations {x y : List B} (n : ℤ) {c : P.LayerAlgebra}
    (hc : c ∈ consequences P cs x y) : part n c ∈ P.relationCombinations cs x y n := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem m c hc =>
    rw [part_of_mem n (relationCombinations_le x y m hc)]
    split_ifs with h
    · exact h ▸ hc
    · exact zero_mem _

/-- A combination of graphs of one degree is zero exactly if it follows from the relations of this
degree. -/
theorem IsClass.eq_zero_iff {X Y : GraphCategory P cs} {f : X ⟶ Y} {n : ℤ} {c : P.LayerAlgebra}
    (hf : IsClass f n c) : f = 0 ↔ c ∈ P.relationCombinations cs X.word Y.word n := by
  refine ⟨fun h0 => ?_, hf.eq_zero⟩
  obtain ⟨hc, rfl⟩ := hf
  rw [← graph_zero, graph_eq_graph_iff, sub_zero] at h0
  simpa [part_of_mem n hc] using part_mem_relationCombinations n h0

/-! ### The grading -/

/-- The class of a combination of graphs of degree `d` has degree `d`. -/
theorem IsClass.mem_homogeneous {X Y : GraphCategory P cs} {f : X ⟶ Y} {d : ℤ} {c : P.LayerAlgebra}
    (hf : IsClass f d c) : f ∈ homogeneous X Y d :=
  ⟨c, hf.mem, hf.eq⟩

omit [IsDomain k] in
/-- The homogeneous parts of a combination of graphs are combinations of graphs. -/
theorem part_mem_combinations {x y : List B} (n : ℤ) {c : P.LayerAlgebra}
    (hc : c ∈ combinations P x y) : part n c ∈ combinations P x y := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem m c hc =>
    rw [part_of_mem n hc]
    split_ifs
    · exact mem_combinations hc
    · exact zero_mem _

/-- The part of degree `n` of a morphism. -/
def homPart (X Y : GraphCategory P cs) (n : ℤ) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) :=
  Submodule.mapQ _ _ ((part n).restrict fun _ hc => part_mem_combinations n hc)
    fun _ hc => mem_consequences (part_mem_relationCombinations n hc)

/-- The part of degree `n` of a morphism of degree `m` is all of it or nothing. -/
theorem homPart_of_mem {X Y : GraphCategory P cs} {f : X ⟶ Y} {m : ℤ} (n : ℤ)
    (hf : f ∈ homogeneous X Y m) : homPart X Y n f = if m = n then f else 0 := by
  obtain ⟨c, hc, rfl⟩ := hf
  have h : homPart X Y n (graph X Y c (mem_combinations hc)) =
      graph X Y (part n c) (part_mem_combinations n (mem_combinations hc)) := rfl
  rw [h, ← graph_zero, graph_congr (part_of_mem n hc)]
  · split_ifs <;> rfl
  · split_ifs
    · exact mem_combinations hc
    · exact zero_mem _

/-- Every morphism is uniquely a sum of morphisms of different degrees. -/
theorem isInternal_homogeneous (X Y : GraphCategory P cs) :
    DirectSum.IsInternal (homogeneous X Y) := by
  constructor
  · intro f g e
    ext n
    have key : ∀ f : ⨁ d, homogeneous X Y d,
        homPart X Y n (DirectSum.coeAddMonoidHom (homogeneous X Y) f) = f n := by
      intro f
      induction f using DirectSum.induction_on with
      | zero => simp
      | of d f =>
        rw [DirectSum.coeAddMonoidHom_of, homPart_of_mem n f.2]
        split_ifs with h
        · subst h; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
      | add f g hf hg => rw [map_add, map_add, hf, hg]; rfl
    rw [← key, ← key, e]
  · intro f
    obtain ⟨c, hc, rfl⟩ := exists_graph f
    induction hc using Submodule.iSup_induction' with
    | zero => exact ⟨0, by rw [map_zero, graph_zero]⟩
    | add a b ha hb iha ihb =>
      obtain ⟨f, hf⟩ := iha
      obtain ⟨g, hg⟩ := ihb
      exact ⟨f + g, (map_add _ f g).trans ((congrArg₂ (· + ·) hf hg).trans (graph_add a b ha hb))⟩
    | mem m c hc =>
      exact ⟨DirectSum.of _ m ⟨_, (IsClass.of_mem hc).mem_homogeneous⟩,
        DirectSum.coeAddMonoidHom_of _ _ _⟩

omit [IsDomain k] [Module.Free k h] [Module.Finite k h] in
/-- Linear forms have degree two. -/
theorem ι_mem_doubledIntGrading (x : Dual k h) :
    SymmetricAlgebra.ι k _ x ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num) <| by
    rw [pow_one]; exact LinearMap.mem_range_self _ x

/-- Identities have degree zero. -/
theorem id_mem (X : GraphCategory P cs) : 𝟙 X ∈ homogeneous X X 0 :=
  (IsClass.id X).mem_homogeneous

/-- Degrees add in compositions. -/
theorem comp_mem {X Y Z : GraphCategory P cs} {f : X ⟶ Y} {g : Y ⟶ Z} {d e : ℤ}
    (hf : f ∈ homogeneous X Y d) (hg : g ∈ homogeneous Y Z e) :
    f ≫ g ∈ homogeneous X Z (d + e) := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  exact ((IsClass.of_mem hc).comp (IsClass.of_mem hd)).mem_homogeneous

/-- Degrees add in tensor products. -/
theorem tensor_mem {X Y X' Y' : GraphCategory P cs} {f : X ⟶ Y} {g : X' ⟶ Y'} {d e : ℤ}
    (hf : f ∈ homogeneous X Y d) (hg : g ∈ homogeneous X' Y' e) :
    f ⊗ₘ g ∈ homogeneous (X ⊗ X') (Y ⊗ Y') (d + e) := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  exact (((IsClass.of_mem hc).whiskerRight _).comp
    ((IsClass.of_mem hd).whiskerLeft _)).mem_homogeneous

/-- The associators have degree zero. -/
theorem associator_mem (X Y Z : GraphCategory P cs) :
    (α_ X Y Z).hom ∈ homogeneous _ _ 0 ∧ (α_ X Y Z).inv ∈ homogeneous _ _ 0 :=
  ⟨(IsClass.associator X Y Z).1.mem_homogeneous, (IsClass.associator X Y Z).2.mem_homogeneous⟩

/-- The unitors have degree zero. -/
theorem unitors_mem (X : GraphCategory P cs) :
    (λ_ X).hom ∈ homogeneous _ _ 0 ∧ (λ_ X).inv ∈ homogeneous _ _ 0 ∧
      (ρ_ X).hom ∈ homogeneous _ _ 0 ∧ (ρ_ X).inv ∈ homogeneous _ _ 0 :=
  ⟨(IsClass.leftUnitor X).1.mem_homogeneous, (IsClass.leftUnitor X).2.mem_homogeneous,
    (IsClass.rightUnitor X).1.mem_homogeneous, (IsClass.rightUnitor X).2.mem_homogeneous⟩

/-- The box holding a linear form has degree two. -/
theorem box_mem (x : Dual k h) :
    ((generators P cs).box (SymmetricAlgebra.ι k _ x) : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) ∈
      homogeneous _ _ 2 :=
  (isClass_box ⟨_, ι_mem_doubledIntGrading x⟩).mem_homogeneous

end ComplementaryLemmas.GraphModel
