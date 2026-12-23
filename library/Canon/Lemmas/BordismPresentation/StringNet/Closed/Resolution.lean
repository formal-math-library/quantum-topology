import Canon.Lemmas.BordismPresentation.StringNet.Closed.WordTrace
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus
import Canon.Lemmas.BordismPresentation.StringNet.Words.Linear
import Canon.Lemmas.StringNet.LoopResolution
import Canon.Lemmas.StringNet.Project

/-!
# Resolution of parallel strands

In a spherical fusion category parallel strands are the sum, over the simple colours of one
strand and over dual bases of the vertices at its two ends, of the two vertices joined by that
strand.

## Main results

* `BordismPresentation.StringNets.sum_glueLines_eq_nestedTurnOn`: the resolution.
-/

open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine glueLines)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum

universe w v u

section Letter

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {o : ι → C} {flip : ι → ι} (P : LetterPairing o flip)

/-- Unbending is additive. -/
theorem LetterPairing.unbend_add {X V : List ι} (f g : listObj o X ⟶ listObj o V) :
    P.unbend (f + g) = P.unbend f + P.unbend g := by
  rw [LetterPairing.unbend, inWord_add, Preadditive.comp_add]
  rfl

/-- Unbending is homogeneous. -/
theorem LetterPairing.unbend_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X V : List ι} (c : k) (f : listObj o X ⟶ listObj o V) :
    P.unbend (c • f) = c • P.unbend f := by
  rw [LetterPairing.unbend, inWord_smul, Linear.comp_smul]
  rfl

/-- Unbending a linear combination of sums. -/
theorem LetterPairing.unbend_sum_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X V : List ι} {J : Type*} [Fintype J] {K : J → Type*} [∀ j, Fintype (K j)] (c : J → k)
    (f : ∀ j, K j → (listObj o X ⟶ listObj o V)) :
    P.unbend (∑ j, c j • ∑ t, f j t) = ∑ j, c j • ∑ t, P.unbend (f j t) := by
  let U : (listObj o X ⟶ listObj o V) →ₗ[k] (listObj o [] ⟶ listObj o (revFlip flip X ++ V)) :=
    { toFun := P.unbend, map_add' := P.unbend_add, map_smul' := P.unbend_smul }
  exact (map_sum U _ _).trans (Finset.sum_congr rfl fun j _ => by rw [map_smul, map_sum]; rfl)

end Letter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

section Trace

omit [Preadditive C] in
/-- The opposite of a word made of an opposite word and another. -/
theorem revFlip_revFlip_append (A X : List (C × Bool)) :
    revFlip opposite A ++ X = revFlip opposite (revFlip opposite X ++ A) := by
  rw [revFlip_append, linePairing.revFlip_revFlip']

omit [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- An endomorphism of an object next to the unit is one of the object. -/
theorem eq_conj_rightUnitor {X : C} (φ : X ⊗ 𝟙_ C ⟶ X ⊗ 𝟙_ C) :
    φ = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ φ ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by
  simp

omit [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- A trace over one letter, computed on objects. -/
theorem trace_letters {ι : Type*} {o : ι → C} {a a' : ι} (u : 𝟙_ C ⟶ o a' ⊗ o a)
    (e : o a' ⊗ o a ⟶ 𝟙_ C) (φ : o a ⟶ o a) (h h' : [a', a] = [a'] ++ ([a] ++ []))
    (d : [a', a] = [a', a]) :
    ((u ≫ o a' ◁ (ρ_ (o a)).inv : listObj o [] ⟶ listObj o [a', a]) ≫
        inWord [a'] [] h h' ((ρ_ (o a)).hom ≫ φ ≫ (ρ_ (o a)).inv : listObj o [a] ⟶ listObj o [a])) ≫
      (castIso o d).hom ≫
        (o a' ◁ (ρ_ (o a)).hom ≫ e : listObj o [a', a] ⟶ listObj o []) =
      u ≫ o a' ◁ φ ≫ e := by
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
    onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv,
    appIso_nil_inv]
  monoidal

omit [Preadditive C] in
/-- The trace over one leg that leaves is the left trace. -/
theorem wordTrace_out (X : C) (g : X ⟶ X) :
    linePairing.wordTrace [(X, true)] ((ρ_ X).hom ≫ g ≫ (ρ_ X).inv) =
      PivotalCategoryB.leftTrace g := by
  rw [LetterPairing.wordTrace, LetterPairing.unbend, cup_singleton,
    show linePairing.cap (revFlip opposite [(X, true)]) =
      linePairing.cap [opposite (X, true)] from rfl, cap_singleton]
  refine (trace_letters (o := lineLetter) (a := (X, true)) (a' := (X, false))
    (letterCoeval (X, true)) (letterEval (X, false)) g rfl rfl rfl).trans ?_
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv) ≫
    (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) = _
  simp [PivotalCategoryB.leftTrace]

omit [Preadditive C] in
/-- The trace over one leg that arrives is the left trace. -/
theorem wordTrace_in (X : C) (g : (Xᘁ : C) ⟶ (Xᘁ : C)) :
    linePairing.wordTrace [(X, false)] ((ρ_ (Xᘁ : C)).hom ≫ g ≫ (ρ_ (Xᘁ : C)).inv) =
      PivotalCategoryB.leftTrace g := by
  rw [LetterPairing.wordTrace, LetterPairing.unbend, cup_singleton,
    show linePairing.cap (revFlip opposite [(X, false)]) =
      linePairing.cap [opposite (X, false)] from rfl, cap_singleton]
  refine (trace_letters (o := lineLetter) (a := (X, false)) (a' := (X, true))
    (letterCoeval (X, false)) (letterEval (X, true)) g rfl rfl rfl).trans ?_
  have hp : (PivotalCategoryB.pivotalIso (Xᘁ : C)).inv =
      ((PivotalCategoryB.pivotalIso X).hom)ᘁ := by
    rw [← cancel_epi (PivotalCategoryB.pivotalIso (Xᘁ : C)).hom, Iso.hom_inv_id,
      PivotalCategoryB.pivotalIso_rightDual_hom_eq, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id]
  change η_ X (Xᘁ : C) ≫ X ◁ g ≫ (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = _
  rw [PivotalCategoryB.leftTrace, hp, whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← Category.assoc (η_ (Xᘁ : C)ᘁ _), coevaluation_comp_rightAdjointMate,
    Category.assoc]

/-- The trace over one leg is the trace of the endomorphism of its object. -/
theorem endScalar_wordTrace_singleton :
    ∀ (a : C × Bool) (φ : lineObj [a] ⟶ lineObj [a]),
      endScalar k (linePairing.wordTrace [a] φ) = PivotalCategoryB.scalarTrace k φ
  | (X, true), φ => by
    obtain ⟨g, rfl⟩ : ∃ g : X ⟶ X, φ = (ρ_ X).hom ≫ g ≫ (ρ_ X).inv :=
      ⟨(ρ_ X).inv ≫ φ ≫ (ρ_ X).hom, eq_conj_rightUnitor φ⟩
    erw [wordTrace_out]
    refine Eq.symm ((PivotalCategoryB.scalarTrace_comp_comm k (ρ_ X).hom
      (g ≫ (ρ_ X).inv)).trans ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  | (X, false), φ => by
    obtain ⟨g, rfl⟩ : ∃ g : (Xᘁ : C) ⟶ (Xᘁ : C), φ = (ρ_ _).hom ≫ g ≫ (ρ_ _).inv :=
      ⟨(ρ_ (Xᘁ : C)).inv ≫ φ ≫ (ρ_ (Xᘁ : C)).hom, eq_conj_rightUnitor φ⟩
    erw [wordTrace_in]
    refine Eq.symm ((PivotalCategoryB.scalarTrace_comp_comm k (ρ_ (Xᘁ : C)).hom
      (g ≫ (ρ_ (Xᘁ : C)).inv)).trans ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end Trace

section Fusion

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Completeness for objects isomorphic to the representatives of all the simple classes. -/
theorem sum_scalarDim_smul_comp_of_iso (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (Y : SimpleClass C → C) (e : SimpleClass C ≃ SimpleClass C) (ψ : ∀ i, Y i ≅ (e i).out)
    (X : C) {ι : SimpleClass C → Type*} [∀ i, Fintype (ι i)] (b : ∀ i, ι i → (Y i ⟶ X))
    (b' : ∀ i, ι i → (X ⟶ Y i))
    (hb : ∀ i, IsDualPair (tracePairing (scalarTraceForm k) (Y i) X) (b i) (b' i)) :
    ∑ i, PivotalCategoryB.scalarDim k (Y i) • ∑ t, b' i t ≫ b i t = 𝟙 X := by
  have hd : ∀ a, IsDualPair (tracePairing (scalarTraceForm k) a.out X)
      (fun t => (ψ (e.symm a) ≪≫ eqToIso (by rw [e.apply_symm_apply])).inv ≫ b (e.symm a) t)
      (fun t => b' (e.symm a) t ≫ (ψ (e.symm a) ≪≫ eqToIso (by rw [e.apply_symm_apply])).hom) :=
    fun a => by
      set θ := ψ (e.symm a) ≪≫ eqToIso (congrArg (fun c => c.out) (e.apply_symm_apply a))
      have := _root_.StringNet.isDualPair_tracePairing_symm k ((hb (e.symm a)).map_flip
        (q := tracePairing (scalarTraceForm k) X a.out)
        (Linear.homCongr k θ (Iso.refl X)).toLinearMap
        (Linear.homCongr k (Iso.refl X) θ).toLinearMap
        (LinearEquiv.surjective _) (LinearEquiv.surjective _) fun x y => by
          simp only [LinearEquiv.coe_coe, Linear.homCongr_apply, tracePairing_apply,
            scalarTraceForm_apply k hC.unit_end, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
            Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc]
          exact PivotalCategoryB.scalarTrace_comp_comm k _ _)
      simpa [Linear.homCongr_apply] using this
  have h := sum_scalarDim_smul_sum_comp k hC X _ _ hd
  rw [← Equiv.sum_comp e] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [PivotalCategoryB.scalarDim_eq_of_iso k (ψ i)]
  congr 1
  have key : ∀ a (ha : a = i), (∑ t, (b' a t ≫ b a t)) = ∑ t, b' i t ≫ b i t := by
    rintro _ rfl
    rfl
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (key _ (e.symm_apply_apply i)).symm

variable [IsSpherical C]

omit [IsAlgClosed k] in
/-- The dimension of a leg. -/
theorem scalarDim_lineObj_singleton (hC : IsFusion k C) :
    ∀ (X : C) (s : Bool), PivotalCategoryB.scalarDim k (lineObj [(X, s)]) =
      PivotalCategoryB.scalarDim k X
  | X, true => PivotalCategoryB.scalarDim_eq_of_iso k (ρ_ X)
  | X, false => (PivotalCategoryB.scalarDim_eq_of_iso k (ρ_ (Xᘁ : C))).trans
      (PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hC.unit_end X)

/-- **Parallel strands resolved**: the sum, over the colour `i` of one strand of either
direction and over dual bases at its ends, of the two vertices joined by it, each times the
dimension of `i`, is parallel strands. -/
theorem sum_glueLines_eq_nestedTurnOn (hC : IsFusion k C) [Fintype (SimpleClass C)] (s : Bool)
    (X : List (C × Bool)) {ι : SimpleClass C → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → (lineObj X ⟶ lineObj [(i.out, s)]))
    (g : ∀ i, ι i → (lineObj [(i.out, s)] ⟶ lineObj X))
    (hfg : ∀ i, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(i.out, s)]) (lineObj X))
      (g i) (f i)) :
    ∑ i, PivotalCategoryB.scalarDim k i.out • ∑ t, glueLines (oppositeLine X) [(i.out, s)] X
        (linePairing.unbend (f i t)) (linePairing.unbend (g i t)) = nestedTurnOn X := by
  obtain ⟨e, ⟨ψ⟩⟩ : ∃ e : SimpleClass C ≃ SimpleClass C,
      Nonempty (∀ i : SimpleClass C, lineObj [(i.out, s)] ≅ (e i).out) := by
    cases s
    · exact ⟨Function.Involutive.toPerm (SimpleClass.dual k)
        (fun i => SimpleClass.dual_dual k i), ⟨fun i => ρ_ _ ≪≫
          ((_root_.StringNet.nonempty_out_iso_rightDual_out_dual k hC
            (SimpleClass.dual k i)).some ≪≫
            eqToIso (congrArg (fun c => ((c.out)ᘁ : C)) (SimpleClass.dual_dual k i))).symm⟩⟩
    · exact ⟨Equiv.refl _, ⟨fun i => ρ_ _⟩⟩
  have h := sum_scalarDim_smul_comp_of_iso k hC _ e ψ (lineObj X) g f hfg
  simp only [scalarDim_lineObj_singleton k hC] at h
  have hk : oppositeLine X ++ X = oppositeLine X ++ (X ++ []) := by simp
  have hg : ∀ i t, glueLines (oppositeLine X) [(i.out, s)] X (linePairing.unbend (f i t))
      (linePairing.unbend (g i t)) =
        linePairing.cup X ≫ inWord (revFlip opposite X) [] hk hk (f i t ≫ g i t) := by
    intro i t
    refine (glueLines_eq _ _ _ _ _ rfl (by simp) (by simp)).trans ?_
    erw [LetterPairing.bend_unbend, Category.assoc, inWord_comp]
  refine (Finset.sum_congr rfl fun i _ => congrArg (PivotalCategoryB.scalarDim k i.out • ·)
    (Finset.sum_congr rfl fun t _ => hg i t)).trans ?_
  refine (linePairing.unbend_sum_smul (fun i => PivotalCategoryB.scalarDim k i.out)
    (fun i t => f i t ≫ g i t)).symm.trans ?_
  rw [nestedTurnOn_eq, h, LetterPairing.unbend, inWord_id_self]
  exact Category.comp_id _

end Fusion

end BordismPresentation.StringNets
