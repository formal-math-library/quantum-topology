import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.CharacterIso
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.OneColourHom

/-!
# Characters for the group with two elements

For the Coxeter group with one generator `s`, in a graded model of the Soergel calculus in which
every morphism is a combination of graphs, the object `B_s` is indecomposable and its character is
`H_s + v`, and the character of the unit is `H_1`.

## Main results

* `ComplementaryLemmas.SoergelCalculus.diagrammaticCharacter_unit`
* `ComplementaryLemmas.SoergelCalculus.diagrammaticCharacter_strand`
* `ComplementaryLemmas.SoergelCalculus.isIndecomposableSummand_strand`
-/

noncomputable section

universe u w

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial Idempotents

namespace ComplementaryLemmas.SoergelCalculus

/-! ### The group -/

section Group

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- With one generator, every element is trivial or the generator. -/
theorem eq_one_or_eq_simple [Subsingleton B] (s : B) (w : W) : w = 1 ∨ w = cs.simple s := by
  refine cs.simple_induction (p := fun w => w = 1 ∨ w = cs.simple s) w
    (fun i => Or.inr (by rw [Subsingleton.elim i s])) (Or.inl rfl) ?_
  rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp

/-- A reduced word of the trivial element is empty. -/
theorem eq_nil_of_isReduced {y : List B} (hy : cs.IsReduced y) (h1 : cs.wordProd y = 1) :
    y = [] :=
  List.eq_nil_of_length_eq_zero (hy.symm.trans (by rw [h1, cs.length_one]))

/-- With one generator, its only reduced word has one letter. -/
theorem eq_singleton_of_isReduced [Subsingleton B] {s : B} {y : List B} (hy : cs.IsReduced y)
    (h1 : cs.wordProd y = cs.simple s) : y = [s] := by
  have hl : y.length = 1 := hy.symm.trans (by rw [h1, cs.length_simple])
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hl
  rw [Subsingleton.elim t s]

/-- The trivial element is the least element of the Bruhat order. -/
theorem bruhatLE_one_left (y : W) : cs.BruhatLE 1 y := by
  induction hn : cs.length y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
  by_cases hy : y = 1
  · subst hy; exact Relation.ReflTransGen.refl
  · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hy
    exact (ih _ (hn ▸ hi) (y * cs.simple i) rfl).tail
      ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], hi⟩

/-- Only the trivial element lies below the trivial element. -/
theorem eq_one_of_bruhatLE {y : W} (hy : cs.BruhatLE y 1) : y = 1 := by
  rcases Relation.ReflTransGen.cases_tail hy with h | ⟨a, -, t, -, -, hlt⟩
  · exact h.symm
  · simp at hlt

end Group

/-! ### Lower morphisms -/

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel.{_, w} cs}

/-- No morphism factors through an object below the unit. -/
theorem cellularIdeal_one (X Y : D.C) :
    D.cellularIdeal {y | ¬cs.BruhatLE 1 y} (isBruhatIdeal_compl_ge cs 1) X Y = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨_, _, hy, _⟩ => (hy (bruhatLE_one_left cs _)).elim

/-- A morphism that factors through the unit lies below every element but the trivial one. -/
theorem comp_mem_cellularIdeal {w : W} (hw : w ≠ 1) {X Y : D.C} (a : X ⟶ 𝟙_ D.C) (b : 𝟙_ D.C ⟶ Y) :
    a ≫ b ∈ D.cellularIdeal {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w) X Y :=
  Submodule.subset_span ⟨[], cs.length_one, fun hy => hw (eq_one_of_bruhatLE cs hy), a, b, rfl⟩

/-- Below the generator there are only the morphisms that factor through the unit. -/
theorem cellularIdeal_simple_le [Subsingleton B] (s : B) {X Y : D.C} {N : Submodule k (X ⟶ Y)}
    (hN : ∀ (a : X ⟶ 𝟙_ D.C) (b : 𝟙_ D.C ⟶ Y), a ≫ b ∈ N) :
    D.cellularIdeal {y | ¬cs.BruhatLE (cs.simple s) y} (isBruhatIdeal_compl_ge cs (cs.simple s))
      X Y ≤ N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, hys, a, b, rfl⟩
  rcases eq_one_or_eq_simple cs s (cs.wordProd y) with h1 | h1
  · obtain rfl := eq_nil_of_isReduced cs hy h1
    exact hN a b
  · exact (hys (h1 ▸ Relation.ReflTransGen.refl)).elim

/-- An identity fixes everything. -/
theorem fixedBy_id (I : Set W) (hI : cs.IsBruhatIdeal I) (X Z : D.C) :
    fixedBy (D := D) I hI (𝟙 X) Z = ⊤ :=
  eq_top_iff.2 fun f _ => by
    change 𝟙 X ≫ f - f ∈ D.cellularIdeal I hI X Z
    rw [Category.id_comp, sub_self]
    exact zero_mem _

/-! ### Evaluation between two dots -/

omit [Module.Free k h] [Module.Finite k h] in
/-- The augmentation kills multiples of linear forms. -/
theorem algebraMapInv_mul_ι_mul (f g : SymmetricAlgebra k (Dual k h)) (x : Dual k h) :
    SymmetricAlgebra.algebraMapInv (f * (SymmetricAlgebra.ι k _ x * g)) = 0 := by
  rw [map_mul, map_mul, SymmetricAlgebra.algebraMapInv_ι, zero_mul, mul_zero]

/-- The boxes holding a multiple of the root of `s` by a polynomial without constant term. -/
def rootMultiples (D : P.DiagrammaticHeckeModel.{_, w} cs) (s : B) :
    Submodule k (𝟙_ D.C ⟶ 𝟙_ D.C) :=
  (LinearMap.ker (SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)).toLinearMap).map
    (boxLinear D ∘ₗ LinearMap.mulLeft k (SymmetricAlgebra.ι k _ (P.root s)))

/-- A multiple of the root without constant term. -/
theorem box_mem_rootMultiples {s : B} {f : SymmetricAlgebra k (Dual k h)}
    (hf : SymmetricAlgebra.algebraMapInv f = 0) :
    (D.gens.box (SymmetricAlgebra.ι k _ (P.root s) * f) : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈ rootMultiples D s :=
  ⟨f, hf, rfl⟩

/-- A scalar multiple of the root is no multiple without constant term. -/
theorem eq_zero_of_smul_box_mem {s : B} (hs : Function.Surjective (P.root s)) {c : k}
    (hc : c • (D.gens.box (SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈
      rootMultiples D s) : c = 0 := by
  obtain ⟨f, hf, e⟩ := hc
  have h1 : SymmetricAlgebra.ι k _ (P.root s) * f = c • SymmetricAlgebra.ι k _ (P.root s) :=
    D.box_injective (e.trans (map_smul (boxLinear D) c _).symm)
  have h2 : SymmetricAlgebra.ι k _ (P.root s) * (f - algebraMap k _ c) = 0 := by
    rw [mul_sub, h1, Algebra.smul_def, mul_comm, sub_self]
  have h3 := congrArg SymmetricAlgebra.algebraMapInv (root_mul_eq_zero P hs h2)
  rw [map_sub, AlgHom.commutes, map_zero, show SymmetricAlgebra.algebraMapInv f = 0 from hf,
    zero_sub, neg_eq_zero] at h3
  exact h3

/-! ### The unit -/

/-- A nonzero direct summand of an object whose only idempotents are zero and the identity is
isomorphic to it. -/
theorem nonempty_iso_of_retract {G : D.Grading} {X Y : Karoubi G.Shifted} (r : Retract X Y)
    (hX : ¬Limits.IsZero X) (hY : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) : Nonempty (X ≅ Y) := by
  rcases hY (r.r ≫ r.i) (by simp) with h0 | h1
  · refine (hX ((Limits.IsZero.iff_id_eq_zero _).2 ?_)).elim
    calc
      𝟙 X = (r.i ≫ r.r) ≫ r.i ≫ r.r := by simp
      _ = r.i ≫ (r.r ≫ r.i) ≫ r.r := by simp only [Category.assoc]
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
  · exact ⟨r.i, r.r, r.retract, h1⟩

/-- The morphisms from the unit to itself have graded rank `1`. -/
theorem gradedRank_unit [Nontrivial k] (hbox : Function.Surjective D.gens.box) (G : D.Grading) :
    D.gradedRank G (X := 𝟙_ D.C) (Y := 𝟙_ D.C) ⊤ ⊥ = T 0 := by
  have haug {φ : 𝟙_ D.C ⟶ 𝟙_ D.C} (hφ : φ ∈ D.augmentationMultiples (𝟙_ D.C) (𝟙_ D.C)) :
      φ ∈ (LinearMap.ker (SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)).toLinearMap).map
        (boxLinear D) := by
    refine (Submodule.span_le.2 ?_) hφ
    rintro _ ⟨r, ψ, hr, rfl⟩
    obtain ⟨f, rfl⟩ := hbox ψ
    refine ⟨f * r, by simp [show SymmetricAlgebra.algebraMapInv r = 0 from hr], ?_⟩
    have h1 := polyLeft_unit D.gens r
    simp only [SoergelGenerators.polyLeft] at h1
    rw [boxLinear_apply, ← box_comp_box]
    exact (congrArg (· ≫ (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C)) h1.symm).trans
      (by simp only [Category.assoc])
  have h1 := gradedRank_eq_sum (X := 𝟙_ D.C) (Y := 𝟙_ D.C) (N := ⊤) (L := ⊥) (ι := Unit) G
    (fun _ => 𝟙 _) (fun _ => 0) (fun _ => trivial) (fun _ => G.id_mem _) ?_ ?_ ?_
  · simpa using h1
  · exact (isGraded_augmentationMultiples G _ _).sup _ bot_le
  · intro φ _
    obtain ⟨f, rfl⟩ := hbox φ
    have h2 := polyLeft_comp_sub_mem f (𝟙 (𝟙_ D.C))
    rw [Category.comp_id, polyLeft_unit] at h2
    rw [← sub_add_cancel (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C)
      (SymmetricAlgebra.algebraMapInv f • 𝟙 (𝟙_ D.C))]
    exact add_mem (Submodule.mem_sup_right (Submodule.mem_sup_left h2))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)))
  · intro c hc
    rw [sup_bot_eq, Fintype.sum_unique] at hc
    obtain ⟨f, hf, h2⟩ := haug hc
    have h3 : f = algebraMap k _ (c ()) := D.box_injective (h2.trans (box_algebraMap _).symm)
    have h4 : SymmetricAlgebra.algebraMapInv f = 0 := hf
    rw [h3, AlgHom.commutes] at h4
    exact funext fun _ => h4

/-- The character of the unit is `H_1`. -/
theorem diagrammaticCharacter_unit [Nontrivial k] (hbox : Function.Surjective D.gens.box)
    (G : D.Grading) : D.diagrammaticCharacter G ((toKaroubi _).obj (⟨𝟙_ D.C, 0⟩ : G.Shifted)) =
      cs.iwahoriHeckeStandard _ 1 := by
  unfold DiagrammaticHeckeModel.diagrammaticCharacter
  rw [finsum_eq_single _ 1 fun w hw => ?_]
  · have h1 : ∀ c : List B, cs.IsReduced c → 1 = cs.wordProd c →
        D.gradedRank G (fixedBy _ (isBruhatIdeal_compl_ge cs 1) (𝟙 (𝟙_ D.C)) (D.word c))
          (D.cellularIdeal {y | ¬cs.BruhatLE 1 y} (isBruhatIdeal_compl_ge cs 1) _ _) = T 0 := by
      intro c hc h
      obtain rfl := eq_nil_of_isReduced cs hc h.symm
      rw [fixedBy_id, cellularIdeal_one]
      exact gradedRank_unit hbox G
    have h2 := (cs.exists_isReduced (1 : W)).choose_spec
    refine (congrArg (fun x => (T 0 : ℤ[T;T⁻¹]) • x) (congrArg (· • _) (h1 _ h2.1 h2.2))).trans ?_
    rw [T_zero, one_smul, one_smul]
  · have h1 (Z : D.C) : D.gradedRank G
        (fixedBy _ (isBruhatIdeal_compl_ge cs w) (𝟙 (𝟙_ D.C)) Z)
        (D.cellularIdeal {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w) _ _) = 0 := by
      refine gradedRank_eq_zero G fun φ _ => ?_
      rw [← Category.id_comp φ]
      exact Submodule.mem_sup_right (comp_mem_cellularIdeal hw _ _)
    exact (congrArg (· • _) (h1 _)).trans (zero_smul _ _)

/-- The unit is the object of the trivial element. -/
theorem isIndecomposableSummand_unit [IsDomain k] (hbox : Function.Surjective D.gens.box)
    (G : D.Grading) :
    D.IsIndecomposableSummand G 1 ((toKaroubi _).obj (⟨𝟙_ D.C, 0⟩ : G.Shifted)) := by
  refine ⟨⟨fun h0 => ?_, fun e he => ?_⟩, fun ω hω h1 => ?_, fun ω d hω => ?_⟩
  · have h1 : 𝟙 (𝟙_ D.C) = 0 := congrArg (fun f => f.f.1) (h0.eq_of_src (𝟙 _) 0)
    exact one_ne_zero (D.box_injective (((map_one D.gens.box).trans h1).trans
      (map_zero D.gens.box).symm))
  · obtain ⟨f, hf⟩ := hbox e.f.1
    have h1 : f * f = f := D.box_injective ((map_mul D.gens.box f f).trans
      ((congrArg₂ (· * ·) hf hf).trans ((congrArg (fun f => f.f.1) he).trans hf.symm)))
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h1 with rfl | rfl
    · exact Or.inl (Karoubi.hom_ext _ _ (Subtype.ext (hf.symm.trans (map_zero D.gens.box))))
    · exact Or.inr (Karoubi.hom_ext _ _ (Subtype.ext (hf.symm.trans (map_one D.gens.box))))
  · obtain rfl := eq_nil_of_isReduced cs hω h1.symm
    exact ⟨Retract.refl _⟩
  · rw [cs.length_one] at hω
    exact absurd hω (Nat.not_lt_zero _)

/-- The object of the trivial element has the character `H_1`. -/
theorem diagrammaticCharacter_of_isIndecomposableSummand_one [IsDomain k]
    (hbox : Function.Surjective D.gens.box) {G : D.Grading} {X : Karoubi G.Shifted}
    (hX : D.IsIndecomposableSummand G 1 X) :
    D.diagrammaticCharacter G X = cs.iwahoriHeckeStandard _ 1 := by
  obtain ⟨r⟩ := hX.2.1 [] cs.length_one cs.wordProd_nil.symm
  obtain ⟨e⟩ := nonempty_iso_of_retract r hX.1.1 (isIndecomposableSummand_unit hbox G).1.2
  exact (diagrammaticCharacter_congr e).trans (diagrammaticCharacter_unit hbox G)

/-! ### Characters -/

variable [Subsingleton B] (hD : IsSpannedByGraphs D) (hd : P.IsDemazureSurjective) (s : B)

include hD hd

/-- A morphism from a strand to the unit, closed by a start dot, is a multiple of the root. -/
theorem exists_startDot_comp_eq (φ : D.gens.obj s ⟶ 𝟙_ D.C) :
    ∃ f, D.gens.startDot s ≫ φ = D.gens.box (SymmetricAlgebra.ι k _ (P.root s) * f) := by
  obtain ⟨f, rfl⟩ := exists_endDot_comp hD hd s φ
  exact ⟨f, by rw [reassoc_of% D.barbell s, box_comp_box, mul_comm]⟩

/-- A polynomial multiple of positive degree, closed by a start dot. -/
theorem startDot_comp_mem_rootMultiples {φ : D.gens.obj s ⟶ 𝟙_ D.C}
    (hφ : φ ∈ D.augmentationMultiples (D.gens.obj s) (𝟙_ D.C)) :
    D.gens.startDot s ≫ φ ∈ rootMultiples D s := by
  refine (Submodule.span_le (p := (rootMultiples D s).comap
    (Linear.leftComp k _ (D.gens.startDot s)))).2 ?_ hφ
  rintro _ ⟨r, ψ, hr, rfl⟩
  obtain ⟨f, hf⟩ := exists_startDot_comp_eq hD hd s ψ
  have h1 : D.gens.startDot s ≫ D.gens.polyLeft r (D.gens.obj s) ≫ ψ =
      D.gens.box (SymmetricAlgebra.ι k _ (P.root s) * (f * r)) := by
    rw [← Category.assoc, startDot_comp_polyLeft, Category.assoc, hf, box_comp_box, mul_assoc]
  simp only [SoergelGenerators.polyLeft, Category.assoc] at h1
  have h2 : SymmetricAlgebra.algebraMapInv (f * r) = 0 := by rw [map_mul, hr, mul_zero]
  exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem h1 (box_mem_rootMultiples h2))

/-- The morphisms from a strand to the unit have graded rank `v`. -/
theorem gradedRank_endDot [Nontrivial k] (G : D.Grading) :
    D.gradedRank G (X := D.gens.obj s) (Y := 𝟙_ D.C) ⊤ ⊥ = T 1 := by
  have h1 := gradedRank_eq_sum (X := D.gens.obj s) (Y := 𝟙_ D.C) (N := ⊤) (L := ⊥) (ι := Unit) G
    (fun _ => D.gens.endDot s) (fun _ => 1) (fun _ => trivial) (fun _ => G.endDot_mem s) ?_ ?_ ?_
  · simpa using h1
  · exact (isGraded_augmentationMultiples G _ _).sup _ bot_le
  · intro φ _
    obtain ⟨f, rfl⟩ := exists_endDot_comp hD hd s φ
    rw [← polyLeft_comp_endDot, ← sub_add_cancel (_ ≫ _)
      (SymmetricAlgebra.algebraMapInv f • D.gens.endDot s)]
    exact add_mem (Submodule.mem_sup_right (Submodule.mem_sup_left (polyLeft_comp_sub_mem f _)))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)))
  · intro c hc
    rw [sup_bot_eq, Fintype.sum_unique] at hc
    have h1 := startDot_comp_mem_rootMultiples hD hd s hc
    rw [Linear.comp_smul, D.barbell] at h1
    exact funext fun _ => eq_zero_of_smul_box_mem (hd s).1 h1

/-- The endomorphisms of a strand modulo those that factor through the unit have graded rank `1`. -/
theorem gradedRank_strand [Nontrivial k] (G : D.Grading) :
    D.gradedRank G (X := D.gens.obj s) (Y := D.word [s]) ⊤
      (D.cellularIdeal {y | ¬cs.BruhatLE (cs.simple s) y}
        (isBruhatIdeal_compl_ge cs (cs.simple s)) _ _) = T 0 := by
  have hs : cs.simple s ≠ 1 := fun h1 => by simpa [h1] using cs.length_simple s
  let e : D.gens.obj s ⟶ D.word [s] := (ρ_ (D.gens.obj s)).inv
  have h1 := gradedRank_eq_sum (X := D.gens.obj s) (Y := D.word [s]) (N := ⊤)
    (L := D.cellularIdeal {y | ¬cs.BruhatLE (cs.simple s) y}
        (isBruhatIdeal_compl_ge cs (cs.simple s)) _ _) (ι := Unit) G
    (fun _ => e) (fun _ => 0) (fun _ => trivial) (fun _ => (G.unitors_mem _).2.2.2) ?_ ?_ ?_
  · simpa using h1
  · exact (isGraded_augmentationMultiples G _ _).sup _ (isGraded_cellularIdeal G _ _ _ _)
  · intro φ _
    obtain ⟨f, g, hfg⟩ := exists_polyLeft_add hD hd s (φ ≫ (ρ_ (D.gens.obj s)).hom)
    have h2 : φ = (D.gens.polyLeft f (D.gens.obj s) ≫ e - SymmetricAlgebra.algebraMapInv f • e) +
        D.gens.endDot s ≫ ((D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s ≫ e) +
          SymmetricAlgebra.algebraMapInv f • e := by
      have h3 : φ = (φ ≫ (ρ_ (D.gens.obj s)).hom) ≫ e :=
        ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (Iso.hom_inv_id _)).trans
          (Category.comp_id φ))).symm
      rw [h3, ← hfg, Preadditive.add_comp, Category.assoc, Category.assoc]
      abel
    rw [h2]
    exact add_mem (add_mem
      (Submodule.mem_sup_right (Submodule.mem_sup_left (polyLeft_comp_sub_mem f _)))
      (Submodule.mem_sup_right (Submodule.mem_sup_right (comp_mem_cellularIdeal hs _ _))))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)))
  · intro c hc
    let N := (rootMultiples D s).comap (Linear.leftComp k _ (D.gens.startDot s) ∘ₗ
      Linear.rightComp k (D.gens.obj s)
        (show D.word [s] ⟶ 𝟙_ D.C from (ρ_ (D.gens.obj s)).hom ≫ D.gens.endDot s))
    have h2 : D.augmentationMultiples (D.gens.obj s) (D.word [s]) ≤ N := fun φ hφ =>
      startDot_comp_mem_rootMultiples hD hd s (augmentationMultiples_comp_mem hφ _)
    have h3 : D.cellularIdeal {y | ¬cs.BruhatLE (cs.simple s) y}
        (isBruhatIdeal_compl_ge cs (cs.simple s)) (D.gens.obj s) (D.word [s]) ≤ N := by
      refine cellularIdeal_simple_le s fun a b => ?_
      let b' : 𝟙_ D.C ⟶ D.gens.obj s ⊗ 𝟙_ D.C := b
      obtain ⟨f, hf⟩ := exists_startDot_comp_eq hD hd s a
      obtain ⟨g, hg⟩ := exists_comp_startDot hD hd s (b' ≫ (ρ_ (D.gens.obj s)).hom)
      change D.gens.startDot s ≫ (a ≫ b') ≫ (ρ_ (D.gens.obj s)).hom ≫ D.gens.endDot s ∈
        rootMultiples D s
      have h5 : D.gens.startDot s ≫ (a ≫ b') ≫ (ρ_ (D.gens.obj s)).hom ≫ D.gens.endDot s =
          D.gens.box (SymmetricAlgebra.ι k _ (P.root s) *
            (g * (SymmetricAlgebra.ι k _ (P.root s) * f))) := by
        rw [Category.assoc, reassoc_of% hf, ← Category.assoc b', ← hg, Category.assoc, D.barbell,
          box_comp_box, box_comp_box, mul_assoc]
      rw [h5]
      exact box_mem_rootMultiples (algebraMapInv_mul_ι_mul _ _ _)
    have h4 := (sup_le h2 h3) hc
    rw [Fintype.sum_unique] at h4
    have h5 : D.gens.startDot s ≫ (c () • (ρ_ (D.gens.obj s)).inv) ≫ (ρ_ (D.gens.obj s)).hom ≫
        D.gens.endDot s ∈ rootMultiples D s := h4
    rw [Linear.smul_comp, Iso.inv_hom_id_assoc, Linear.comp_smul, D.barbell] at h5
    exact funext fun _ => eq_zero_of_smul_box_mem (hd s).1 h5

/-- The character of a strand is `H_s + v`. -/
theorem diagrammaticCharacter_strand [Nontrivial k] (G : D.Grading) :
    D.diagrammaticCharacter G ((toKaroubi _).obj (⟨D.gens.obj s, 0⟩ : G.Shifted)) =
      cs.iwahoriHeckeStandard _ (cs.simple s) +
        (T 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard _ 1 := by
  classical
  have hs : cs.simple s ≠ 1 := fun h1 => by simpa [h1] using cs.length_simple s
  unfold DiagrammaticHeckeModel.diagrammaticCharacter
  rw [finsum_eq_finsetSum_of_support_subset _ (s := {cs.simple s, 1})
    fun w _ => by simpa [or_comm] using eq_one_or_eq_simple cs s w, Finset.sum_pair hs]
  have h1 : ∀ c : List B, cs.IsReduced c → cs.simple s = cs.wordProd c →
      D.gradedRank G (fixedBy _ (isBruhatIdeal_compl_ge cs (cs.simple s)) (𝟙 (D.gens.obj s))
        (D.word c)) (D.cellularIdeal {y | ¬cs.BruhatLE (cs.simple s) y}
          (isBruhatIdeal_compl_ge cs (cs.simple s)) _ _) = T 0 := by
    intro c hc h
    obtain rfl := eq_singleton_of_isReduced cs hc h.symm
    rw [fixedBy_id]
    exact gradedRank_strand hD hd s G
  have h2 : ∀ c : List B, cs.IsReduced c → 1 = cs.wordProd c →
      D.gradedRank G (fixedBy _ (isBruhatIdeal_compl_ge cs 1) (𝟙 (D.gens.obj s))
        (D.word c)) (D.cellularIdeal {y | ¬cs.BruhatLE 1 y} (isBruhatIdeal_compl_ge cs 1) _ _) =
          T 1 := by
    intro c hc h
    obtain rfl := eq_nil_of_isReduced cs hc h.symm
    rw [fixedBy_id, cellularIdeal_one]
    exact gradedRank_endDot hD hd s G
  have h3 := (cs.exists_isReduced (cs.simple s)).choose_spec
  have h4 := (cs.exists_isReduced (1 : W)).choose_spec
  refine (congrArg (fun x => (T 0 : ℤ[T;T⁻¹]) • x) (congrArg₂ (· + ·)
    (congrArg (· • _) (h1 _ h3.1 h3.2)) (congrArg (· • _) (h2 _ h4.1 h4.2)))).trans ?_
  rw [T_zero, one_smul, one_smul]

/-! ### Indecomposability -/

omit [Subsingleton B] hD in
/-- A scalar multiple of the identity of a strand is zero only for the scalar zero. -/
theorem eq_zero_of_smul_id_eq_zero {c : k} (hc : c • 𝟙 (D.gens.obj s) = 0) : c = 0 := by
  refine eq_zero_of_smul_box_mem (D := D) (hd s).1 ?_
  have h1 : D.gens.startDot s ≫ (c • 𝟙 (D.gens.obj s)) ≫ D.gens.endDot s =
      c • (D.gens.box (SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, D.barbell]
  rw [← h1, hc, Limits.zero_comp, Limits.comp_zero]
  exact zero_mem _

/-- A strand is not zero, and its only idempotents of degree zero are zero and the identity. -/
theorem strand_indecomposable [IsDomain k] (G : D.Grading) :
    ¬Limits.IsZero ((toKaroubi _).obj (⟨D.gens.obj s, 0⟩ : G.Shifted)) ∧
      ∀ e : (toKaroubi _).obj (⟨D.gens.obj s, 0⟩ : G.Shifted) ⟶ (toKaroubi _).obj ⟨D.gens.obj s, 0⟩,
        e ≫ e = e → e = 0 ∨ e = 𝟙 _ := by
  refine ⟨fun h0 => ?_, fun e he => ?_⟩
  · have h1 := congrArg (fun f => f.f.1) (h0.eq_of_src (𝟙 _) 0)
    have h2 : (1 : k) • 𝟙 (D.gens.obj s) = 0 := (one_smul k _).trans h1
    exact one_ne_zero (eq_zero_of_smul_id_eq_zero hd s h2)
  · let φ : D.gens.obj s ⟶ D.gens.obj s := e.f.1
    have h1 : φ ∈ G.deg (D.gens.obj s) (D.gens.obj s) 0 := by
      have h0 : φ ∈ G.deg (D.gens.obj s) (D.gens.obj s) (0 - 0) := e.f.2
      rwa [sub_self] at h0
    obtain ⟨c, hc⟩ := exists_smul_id_of_mem_deg_zero G (trees_eq_top hD hd s [s]) h1
    have h2 : φ ≫ φ = φ := congrArg (fun f => f.f.1) he
    rw [hc, Linear.smul_comp, Category.id_comp, smul_smul, ← sub_eq_zero, ← sub_smul] at h2
    have h3 := sub_eq_zero.1 (eq_zero_of_smul_id_eq_zero hd s h2)
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h3 with rfl | rfl
    · exact Or.inl (Karoubi.hom_ext _ _ (Subtype.ext (hc.trans (zero_smul k _))))
    · exact Or.inr (Karoubi.hom_ext _ _ (Subtype.ext (hc.trans (one_smul k _))))

omit [Subsingleton B] hD hd in
/-- The objects of a colour and of its one-letter word are isomorphic. -/
def strandIso (G : D.Grading) : (toKaroubi _).obj (⟨D.gens.obj s, 0⟩ : G.Shifted) ≅
    (toKaroubi _).obj (⟨D.word [s], 0⟩ : G.Shifted) :=
  (toKaroubi _).mapIso
    { hom := ⟨(ρ_ (D.gens.obj s)).inv, by
        rw [sub_self]; exact (G.unitors_mem (D.gens.obj s)).2.2.2⟩
      inv := ⟨(ρ_ (D.gens.obj s)).hom, by
        rw [sub_self]; exact (G.unitors_mem (D.gens.obj s)).2.2.1⟩
      hom_inv_id := Subtype.ext (ρ_ (D.gens.obj s)).inv_hom_id
      inv_hom_id := Subtype.ext (ρ_ (D.gens.obj s)).hom_inv_id }

/-- A strand is no direct summand of a shifted unit. -/
theorem isEmpty_retract_unit [Nontrivial k] (G : D.Grading) (d : ℤ) :
    IsEmpty (Retract ((toKaroubi _).obj (⟨D.gens.obj s, 0⟩ : G.Shifted))
      ((toKaroubi _).obj (⟨𝟙_ D.C, d⟩ : G.Shifted))) := by
  refine ⟨fun r => one_ne_zero (α := k) (eq_zero_of_smul_box_mem (D := D) (s := s) (hd s).1 ?_)⟩
  let a : D.gens.obj s ⟶ 𝟙_ D.C := r.i.f.1
  let b : 𝟙_ D.C ⟶ D.gens.obj s := r.r.f.1
  have h1 : a ≫ b = 𝟙 (D.gens.obj s) := congrArg (fun f => f.f.1) r.retract
  obtain ⟨f, hf⟩ := exists_startDot_comp_eq hD hd s a
  obtain ⟨g, hg⟩ := exists_comp_startDot hD hd s b
  have h2 : D.gens.startDot s ≫ (a ≫ b) ≫ D.gens.endDot s =
      D.gens.box (SymmetricAlgebra.ι k _ (P.root s) *
        (g * (SymmetricAlgebra.ι k _ (P.root s) * f))) := by
    rw [Category.assoc, reassoc_of% hf, ← hg, Category.assoc, D.barbell, box_comp_box,
      box_comp_box, mul_assoc]
  rw [h1, Category.id_comp, D.barbell] at h2
  rw [one_smul, h2]
  exact box_mem_rootMultiples (algebraMapInv_mul_ι_mul _ _ _)

/-- The object of the generator is the strand. -/
theorem isIndecomposableSummand_strand [IsDomain k] (G : D.Grading) :
    D.IsIndecomposableSummand G (cs.simple s)
      ((toKaroubi _).obj (⟨D.gens.obj s, 0⟩ : G.Shifted)) := by
  refine ⟨strand_indecomposable hD hd s G, fun ω hω h1 => ?_, fun ω d hω => ?_⟩
  · obtain rfl := eq_singleton_of_isReduced cs hω h1.symm
    exact ⟨Retract.ofIso (strandIso s G)⟩
  · rw [cs.length_simple, Nat.lt_one_iff, List.length_eq_zero_iff] at hω
    subst hω
    exact isEmpty_retract_unit hD hd s G d

/-- The object of the generator has the character `H_s + v`. -/
theorem diagrammaticCharacter_of_isIndecomposableSummand_simple [IsDomain k] {G : D.Grading}
    {X : Karoubi G.Shifted} (hX : D.IsIndecomposableSummand G (cs.simple s) X) :
    D.diagrammaticCharacter G X = cs.iwahoriHeckeStandard _ (cs.simple s) +
      (T 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard _ 1 := by
  obtain ⟨r⟩ := hX.2.1 [s] (by simp [CoxeterSystem.IsReduced]) (by simp)
  obtain ⟨e⟩ := nonempty_iso_of_retract (r.trans (Retract.ofIso (strandIso s G).symm)) hX.1.1
    (strand_indecomposable hD hd s G).2
  rw [diagrammaticCharacter_congr e, diagrammaticCharacter_strand hD hd s G]

end ComplementaryLemmas.SoergelCalculus
