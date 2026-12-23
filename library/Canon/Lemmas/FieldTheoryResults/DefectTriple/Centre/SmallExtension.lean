/-
Families on a fibre of the lettered families from final pointed actions.
-/
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.StrictFinalColimit
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.BaseCones
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.AmalgamExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallFamilies

/-!
# A final pointed action is final on every fibre

Let `z` be a final inert-preserving map on small families that is `b` at the module colour.  A
family of inert-preserving maps on a fibre of the lettered families that are `b` at the module
colour extends over the simplices whose last member is `z` at every letter: on each letter by the
finality of `z`, on the families without letter as the value at no member is final, and from
there to the whole fibre (Lurie, *Higher algebra*, 4.7.1.34).

## Main results

* `FieldTheoryResults.DefectTriple.LetterFibre.exists_common_extension`, `exists_letter_extension`.
* `FieldTheoryResults.DefectTriple.LetterFibre.exists_final_fibre_extension`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed InfinityCat InfinityCat.KanExtension ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : V _⦋0⦌}

/-- The map of a pointed action. -/
abbrev smallMap (z : (smallSections q b : SSet.{u}) _⦋0⦌) : nerve SmallFamily.{u} ⟶ V :=
  lift (𝟙 _) (SSet.const z) ≫ uncurry (smallSections q b).ι

namespace LetterFibre

open SplitFamily

variable {S : Letters.{u}} {K : SSet.{u}} {K₀ : K.Subcomplex}

/-- The chains of families without letters. -/
abbrev commonChains (S : Letters.{u}) : (nerve (Stage S 0)).Subcomplex :=
  DefectTriple.chainsIn (InLetter (S := S) none)

/-- The chains of families with a given letter, if any. -/
abbrev letterChains (l : Fin S.down) : (nerve (Stage S 0)).Subcomplex :=
  DefectTriple.chainsIn (InLetter (some l))

/-- The chains of module colours. -/
abbrev moduleChains (S : Letters.{u}) : (nerve (Stage S 0)).Subcomplex :=
  DefectTriple.chainsIn fun x => x = moduleFibre S

/-- A family without letters has only module colours. -/
theorem letterOf_eq_none {x : Stage S 0} (hx : InLetter none x) (i : Pts x.obj) :
    letterOf x.obj i = none :=
  by_contra fun h => h (hx i h)

/-- The families without letters have every letter. -/
theorem commonChains_le (l : Fin S.down) : commonChains S ≤ letterChains l :=
  fun _ _ ⟨_, h⟩ => ⟨(), fun i => inLetter_of_forall (letterOf_eq_none (h i)) _⟩

/-- The module colour has no letter. -/
theorem moduleChains_le (S : Letters.{u}) : moduleChains S ≤ commonChains S :=
  fun _ _ ⟨_, h⟩ => ⟨(), fun i => by rw [h i]; exact inLetter_of_forall (fun _ => rfl) none⟩

/-- A chain of families without letters that is not one of module colours ends with the empty
family. -/
theorem memberCount_last_eq_zero {n : ℕ} {x : (nerve (Stage S 0)) _⦋n⦌}
    (hx : x ∈ (commonChains S).obj (op ⦋n⦌)) (hx' : x ∉ (moduleChains S).obj (op ⦋n⦌)) :
    memberCount ((x : ComposableArrows (Stage S 0) n).obj (Fin.last n)).obj = 0 := by
  let c : ComposableArrows (Stage S 0) n := x
  have hc : ∀ i, InLetter none (c.obj i) := hx.choose_spec
  have huniq : ∀ i (s j : Pts (c.obj i).obj), j = s := fun i s j =>
    isSmallFibre_of_stage_zero _ j s
      (iff_of_true (letterOf_eq_none (hc i) j) (letterOf_eq_none (hc i) s))
  rw [← card_pts]
  refine Fintype.card_eq_zero_iff.2 ⟨fun t => hx' ⟨(), fun i => ?_⟩⟩
  obtain ⟨l, s, -, hs, -⟩ := exists_fibreList_eq (c.map (homOfLE (Fin.le_last i))).hom
    (letterOf_eq_none (hc (Fin.last n)) t)
  exact eq_moduleFibre s (fun j => huniq i s j) hs

/-- The index of the empty family. -/
theorem stageBase_eq_zero {x : Stage S 0} (h : memberCount x.obj = 0) :
    (stageBase S 0).app (op ⦋0⦌) (nerveEquiv.symm x) = NFin.pt 0 :=
  ComposableArrows.ext₀ (congrArg FinPtd.of h)

variable [IsSymmetricMonoidal q]

/-- Maps with all vertices given extend over simplices that end with no member. -/
theorem exists_extension_of_last_empty {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ a : B _⦋0⦌, a ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ V) (v : B ⟶ NFin.{u})
    (hfv : f ≫ q = A.ι ≫ v)
    (hlast : ∀ (n : ℕ) (a : B _⦋n + 1⦌), a ∉ A.obj (op ⦋n + 1⦌) →
      v.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op a) = NFin.pt 0) :
    ∃ F : B ⟶ V, A.ι ≫ F = f ∧ F ≫ q = v :=
  IsFinalOver.exists_extension A hA f v hfv fun n a _ ha =>
    IsSymmetricMonoidal.isFinalOver_of_app_eq_zero inferInstance
      ((congrArg (fun φ : (A : SSet.{u}) ⟶ NFin.{u} => φ.app (op ⦋0⦌) ⟨_, hA _⟩) hfv).trans
        (hlast n a ha))

omit [IsSymmetricMonoidal q] in
/-- The values at the module colour lie over the indices. -/
theorem stageBase_moduleChains (hb : q.app _ b = NFin.pt 1) {d : SimplexCategoryᵒᵖ}
    {x : (nerve (Stage S 0)).obj d} (hx : x ∈ (moduleChains S).obj d) :
    q.app d (V.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) = (stageBase S 0).app d x := by
  rw [eq_const_of_forall_obj x hx.choose_spec]
  refine (NatTrans.naturality_apply q (SimplexCategory.const d.unop ⦋0⦌ 0).op b).trans (Eq.trans ?_
    (NatTrans.naturality_apply (stageBase S 0) (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (moduleFibre S))).symm)
  exact congrArg (fun p => NFin.{u}.map _ p) (hb.trans (ComposableArrows.ext₀ rfl))

variable (G₀ : nerve (LetterFibre S) ⊗ (K₀ : SSet.{u}) ⟶ V)

/-- The given family on the small families. -/
abbrev smallGiven : nerve (Stage S 0) ⊗ (K₀ : SSet.{u}) ⟶ V :=
  nerveMap (ObjectProperty.ι (InStage S 0)) ▷ _ ≫ G₀

variable {G₀}

omit [IsSymmetricMonoidal q] in
/-- The given family on the small families lies over the indices. -/
theorem smallGiven_comp (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap (fibreIndex S)) :
    smallGiven G₀ ≫ q = fst _ _ ≫ stageBase S 0 := by
  rw [Category.assoc, hG₀q]
  rfl

omit [IsSymmetricMonoidal q] in
/-- The given family at the module colour. -/
theorem smallGiven_moduleChains
    (hG₀b : lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 (K₀ : SSet.{u})) ≫ G₀ =
      SSet.const b)
    {d : SimplexCategoryᵒᵖ} {x : (nerve (Stage S 0)).obj d} (hx : x ∈ (moduleChains S).obj d)
    (t : (K₀ : SSet.{u}).obj d) :
    (smallGiven G₀).app d (x, t) = V.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b := by
  refine Eq.trans ?_ (congrArg (fun φ => φ.app d t) hG₀b)
  refine congrArg (fun y => G₀.app d (y, t)) ?_
  refine (congrArg ((nerveMap (ObjectProperty.ι (InStage S 0))).app d)
    (eq_const_of_forall_obj x hx.choose_spec)).trans ((NatTrans.naturality_apply _ _ _).trans ?_)
  exact congrArg (fun p => (nerve (LetterFibre S)).map _ p) (ComposableArrows.ext₀ rfl)

/-- **The families without letters.** -/
theorem exists_common_extension (hb : q.app _ b = NFin.pt 1)
    (hK₀ : ∀ k : K _⦋0⦌, k ∈ K₀.obj (op ⦋0⦌))
    (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap (fibreIndex S))
    (hG₀b : lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 (K₀ : SSet.{u})) ≫ G₀ =
      SSet.const b) :
    ∃ c : (commonChains S : SSet.{u}) ⊗ K ⟶ V,
      c ≫ q = fst _ _ ≫ (commonChains S).ι ≫ stageBase S 0 ∧
      (commonChains S : SSet.{u}) ◁ K₀.ι ≫ c = (commonChains S).ι ▷ _ ≫ smallGiven G₀ ∧
      ∀ d (z : ((commonChains S : SSet.{u}) ⊗ K).obj d), z.1.1 ∈ (moduleChains S).obj d →
        c.app d z = V.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b := by
  let B : SSet.{u} := (commonChains S : SSet.{u}) ⊗ K
  let P : B.Subcomplex := K₀.preimage (snd _ _)
  let Q : B.Subcomplex := (moduleChains S).preimage (fst _ _ ≫ (commonChains S).ι)
  let fP : (P : SSet.{u}) ⟶ V :=
    lift (P.ι ≫ fst _ _ ≫ (commonChains S).ι)
      (Subcomplex.lift (P.ι ≫ snd _ _) (by rintro d _ ⟨z, rfl⟩; exact z.2)) ≫ smallGiven G₀
  obtain ⟨f, hfP, hfQ⟩ := InfinityCat.exists_glue P Q (P ⊔ Q) le_rfl fP (SSet.const b)
    fun d z hP hQ => smallGiven_moduleChains hG₀b hQ ⟨z.2, hP⟩
  obtain ⟨c, hc, hcq⟩ := exists_extension_of_last_empty (q := q) (P ⊔ Q)
    (fun z => Or.inl (hK₀ z.2)) f (fst _ _ ≫ (commonChains S).ι ≫ stageBase S 0) (by
      ext d ⟨z, hz⟩
      rcases hz with hz | hz
      · exact (congrArg (q.app d) (hfP d z _ hz)).trans
          (congrArg (fun φ => φ.app d (z.1.1, ⟨z.2, hz⟩)) (smallGiven_comp hG₀q))
      · exact (congrArg (q.app d) (hfQ d z _ hz)).trans (stageBase_moduleChains hb hz))
    fun n a ha => by
      have h := memberCount_last_eq_zero a.1.2 fun h => ha (Or.inr h)
      refine Eq.trans ?_ (stageBase_eq_zero h)
      exact congrArg ((stageBase S 0).app _) (ComposableArrows.ext₀ rfl)
  refine ⟨c, hcq, ?_, fun d z hz => ?_⟩
  · ext d ⟨x, t⟩
    exact (congrArg (fun φ => φ.app d ⟨((x, t.1) : B.obj d), Or.inl t.2⟩) hc).trans
      (hfP d (x, t.1) _ t.2)
  · exact (congrArg (fun φ => φ.app d ⟨z, Or.inr hz⟩) hc).trans (hfQ d z _ hz)

omit [IsSymmetricMonoidal q] in
/-- **One letter, by finality.** -/
theorem exists_smallFamily_extension (hK₀ : ∀ k : K _⦋0⦌, k ∈ K₀.obj (op ⦋0⦌)) (l : Fin S.down)
    {z : (smallSections q b : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap (fibreIndex S))
    (hG₀l : ∀ t : (K₀ : SSet.{u}) _⦋0⦌, KeepsInert q (lift (𝟙 _) (SSet.const t) ≫ G₀))
    (hG₀b : lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 (K₀ : SSet.{u})) ≫ G₀ =
      SSet.const b)
    (hlast : ∀ (n : ℕ) (k : K _⦋n + 1⦌), k ∈ K.nonDegenerate (n + 1) →
      k ∉ K₀.obj (op ⦋n + 1⦌) →
        nerveMap (ObjectProperty.ι (InStage S 0)) ≫ lift (𝟙 _) (SSet.const
          (⟨K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op k, hK₀ _⟩ :
            (K₀ : SSet.{u}) _⦋0⦌)) ≫ G₀ = nerveMap (toSmall S) ≫ smallMap z) :
    ∃ G : nerve SmallFamily.{u} ⊗ K ⟶ V, G ≫ q = fst _ _ ≫ smallEnvelope ∧
      nerve SmallFamily.{u} ◁ K₀.ι ≫ G = nerveMap (ofSmall l) ▷ _ ≫ smallGiven G₀ ∧
      (SSet.const (nerveEquiv.symm smallModule.{u}) : Δ[0] ⟶ _) ▷ K ≫ G =
        fst _ _ ≫ SSet.const b := by
  have hm : (ofSmall l).obj smallModule = moduleFibre S :=
    eq_moduleFibre (x := (ofSmall l).obj smallModule) (0 : Fin 1)
      (fun j => Subsingleton.elim (α := Fin 1) _ _)
      ((letterOf_eq_none_iff _ _).2 (Set.mem_univ _))
  let F : nerve SmallFamily.{u} ⊗ (K₀ : SSet.{u}) ⟶ V :=
    nerveMap (ofSmall l) ▷ _ ≫ smallGiven G₀
  have hF : Subcomplex.range (curry F) ≤ smallSections q b := by
    refine range_curry_le_relativeSections F ?_ ?_ fun t e he => ?_
    · rw [Category.assoc, smallGiven_comp hG₀q]
      rfl
    · ext d ⟨p, t⟩
      refine Eq.trans (congrArg (fun y => G₀.app d (y, t)) ?_)
        (congrArg (fun φ => φ.app d t) hG₀b)
      refine Eq.trans (congrArg (fun y => (nerveMap (ObjectProperty.ι (InStage S 0))).app d y)
        (NatTrans.naturality_apply (nerveMap (ofSmall l))
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm smallModule.{u}))) ?_
      rw [NatTrans.naturality_apply]
      exact congrArg (fun p => (nerve (LetterFibre S)).map _ p)
        (ComposableArrows.ext₀ (congrArg (fun x : Stage S 0 => x.obj) hm))
    · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have hf : IsInertHom ((ofSmall l).map f).hom := (isInertHom_iff _).2 ((congrArg
        (IsCoCartesianEdge moduleEnvelope) ((congrArg ((nerveMap splitInclusion).app _)
          (nerveMap_app_mk₁ isSmall.ι f)).trans (nerveMap_app_mk₁ _ _))).mp he)
      refine (congrArg (IsCoCartesianEdge q) ?_).mp (hG₀l t _ hf)
      exact congrArg (fun y => G₀.app _ (y, _))
        ((congrArg ((nerveMap (ObjectProperty.ι (InStage S 0))).app _)
          (nerveMap_app_mk₁ (ofSmall l) f)).trans (nerveMap_app_mk₁ _ _)).symm
  obtain ⟨E, hE, -⟩ := IsFinalOver.exists_extension (π := stdSimplex.isTerminalObj₀.from _) K₀ hK₀
    (Subcomplex.lift (curry F) hF) (stdSimplex.isTerminalObj₀.from K)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n k hk hk₀ => by
      suffices e : (Subcomplex.lift (curry F) hF).app (op ⦋0⦌) ⟨_, hK₀ _⟩ = z from
        e.symm ▸ hz.isFinalOver_point
      refine Subtype.ext ((homVertexEquiv _ V).symm.injective ?_)
      refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (curry F) _).trans ?_
      rw [uncurry_curry]
      refine Eq.trans ?_ (homVertexEquiv_symm_app_eq_lift_comp_uncurry (smallSections q b).ι z).symm
      exact congrArg (nerveMap (ofSmall l) ≫ ·) (hlast n k hk hk₀)
  refine ⟨uncurry (E ≫ (smallSections q b).ι), ?_, ?_, ?_⟩
  · rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp, ← Category.assoc,
      whiskerLeft_fst]
  · rw [← uncurry_natural_left, ← Category.assoc, hE]
    exact uncurry_curry F
  · rw [uncurry_natural_left, ← whisker_exchange_assoc, whiskerRight_uncurry_relativeSections,
      whiskerLeft_fst_assoc]

/-- **The families with one letter.** -/
theorem exists_letter_extension (hK₀ : ∀ k : K _⦋0⦌, k ∈ K₀.obj (op ⦋0⦌)) (l : Fin S.down)
    {z : (smallSections q b : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap (fibreIndex S))
    (hG₀l : ∀ t : (K₀ : SSet.{u}) _⦋0⦌, KeepsInert q (lift (𝟙 _) (SSet.const t) ≫ G₀))
    (hG₀b : lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 (K₀ : SSet.{u})) ≫ G₀ =
      SSet.const b)
    (hlast : ∀ (n : ℕ) (k : K _⦋n + 1⦌), k ∈ K.nonDegenerate (n + 1) →
      k ∉ K₀.obj (op ⦋n + 1⦌) →
        nerveMap (ObjectProperty.ι (InStage S 0)) ≫ lift (𝟙 _) (SSet.const
          (⟨K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op k, hK₀ _⟩ :
            (K₀ : SSet.{u}) _⦋0⦌)) ≫ G₀ = nerveMap (toSmall S) ≫ smallMap z)
    (c : (commonChains S : SSet.{u}) ⊗ K ⟶ V)
    (hcq : c ≫ q = fst _ _ ≫ (commonChains S).ι ≫ stageBase S 0)
    (hc₀ : (commonChains S : SSet.{u}) ◁ K₀.ι ≫ c = (commonChains S).ι ▷ _ ≫ smallGiven G₀)
    (hcb : ∀ d (y : ((commonChains S : SSet.{u}) ⊗ K).obj d), y.1.1 ∈ (moduleChains S).obj d →
      c.app d y = V.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) :
    ∃ g : (letterChains l : SSet.{u}) ⊗ K ⟶ V,
      g ≫ q = (letterChains l).ι ▷ K ≫ fst _ _ ≫ stageBase S 0 ∧
      (letterChains l : SSet.{u}) ◁ K₀.ι ≫ g = (letterChains l).ι ▷ _ ≫ smallGiven G₀ ∧
      Subcomplex.homOfLE (commonChains_le l) ▷ K ≫ g = c := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨G, hGq, hG, hGb⟩ := exists_smallFamily_extension hK₀ l hz hG₀q hG₀l hG₀b hlast
  let w : (letterChains l : SSet.{u}) ⊗ K ⟶ V :=
    ((letterChains l).ι ≫ nerveMap (toSmall S)) ▷ K ≫ G
  have hwq : w ≫ q = fst _ _ ≫ (letterChains l).ι ≫ stageBase S 0 := by
    rw [Category.assoc, hGq, whiskerRight_fst_assoc, Category.assoc]
    rfl
  have hw₀ : (letterChains l : SSet.{u}) ◁ K₀.ι ≫ w =
      (letterChains l).ι ▷ _ ≫ smallGiven G₀ := by
    ext d ⟨⟨x, hx⟩, t⟩
    refine (congrArg (fun φ => φ.app d ((nerveMap (toSmall S)).app d x, t)) hG).trans ?_
    exact congrArg (fun y => (smallGiven G₀).app d (y, t))
      (nerveMap_ofSmall_toSmall l x hx.choose_spec)
  -- the homotopy on the families without letters
  let B : SSet.{u} := (commonChains S : SSet.{u}) ⊗ K
  let w' : B ⟶ V := Subcomplex.homOfLE (commonChains_le l) ▷ K ≫ w
  let A : B.Subcomplex :=
    K₀.preimage (snd _ _) ⊔ (moduleChains S).preimage (fst _ _ ≫ (commonChains S).ι)
  have hagree : A.ι ≫ c = A.ι ≫ w' := by
    ext d ⟨⟨⟨x, hx⟩, k⟩, h⟩
    rcases h with h | h
    · exact (congrArg (fun φ => φ.app d (⟨x, hx⟩, ⟨k, h⟩)) hc₀).trans
        (congrArg (fun φ => φ.app d (⟨x, commonChains_le l _ hx⟩, ⟨k, h⟩)) hw₀).symm
    · refine (hcb d (⟨x, hx⟩, k) h).trans (Eq.trans ?_ (congrArg (fun y => G.app d (y, k))
        (?_ : (SSet.const (nerveEquiv.symm smallModule.{u}) : Δ[0] ⟶ _).app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) =
          (nerveMap (toSmall S)).app d x)))
      · exact (congrArg (fun φ => φ.app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), k)) hGb).symm
      · rw [eq_const_of_forall_obj x h.choose_spec]
        refine Eq.trans ?_ (NatTrans.naturality_apply (nerveMap (toSmall S))
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm (moduleFibre S))).symm
        exact congrArg ((nerve SmallFamily.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
          (ComposableArrows.ext₀ rfl)
  obtain ⟨e, he, heA⟩ := endsUnion.exists_desc A.ι ![c, w'] (snd _ _ ≫ A.ι ≫ c) fun ε => by
    fin_cases ε
    · exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
    · exact ((lift_snd_assoc _ _ _).trans (Category.id_comp _)).trans hagree
  let v : (Δ[1] ⊗ B : SSet.{u}) ⟶ NFin.{u} :=
    snd _ _ ≫ fst _ _ ≫ (commonChains S).ι ≫ stageBase S 0
  obtain ⟨h, hh, hhq⟩ := exists_extension_of_last_empty (q := q) (endsUnion A.ι)
    (fun y => Or.inr ⟨(y.1, ⟨y.2, Or.inl (hK₀ y.2.2)⟩), rfl⟩) e v (by
      refine endsUnion.hom_ext _ (fun ε => ?_) ?_
      · rw [← Category.assoc, he, ← Category.assoc, endsUnion.ofEnd_ι, lift_snd_assoc,
          Category.id_comp]
        fin_cases ε
        · exact hcq
        · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hwq).trans (by
            rw [whiskerRight_fst_assoc]; rfl))
      · rw [← Category.assoc, heA, ← Category.assoc (endsUnion.ofCylinder A.ι),
          endsUnion.ofCylinder_ι, whiskerLeft_snd_assoc, Category.assoc, Category.assoc, hcq])
    fun n a ha => by
      have ha' : a.2 ∉ A.obj (op ⦋n + 1⦌) := fun h => ha (Or.inr ⟨(a.1, ⟨a.2, h⟩), rfl⟩)
      have h := memberCount_last_eq_zero a.2.1.2 fun h => ha' (Or.inr h)
      refine Eq.trans ?_ (stageBase_eq_zero h)
      exact congrArg ((stageBase S 0).app _) (ComposableArrows.ext₀ rfl)
  have hend : ∀ ε, endIncl ε B ≫ h = ![c, w'] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι A.ι ε, Category.assoc, hh, he]
  have hcyl : (Δ[1] : SSet.{u}) ◁ A.ι ≫ h = snd _ _ ≫ A.ι ≫ c := by
    rw [← endsUnion.ofCylinder_ι A.ι, Category.assoc, hh, heA]
  -- spread it over the families with the letter
  let D : SSet.{u} := (letterChains l : SSet.{u}) ⊗ K
  let A' : D.Subcomplex :=
    K₀.preimage (snd _ _) ⊔ (commonChains S).preimage (fst _ _ ≫ (letterChains l).ι)
  let T : SSet.{u} := Δ[1] ⊗ (A' : SSet.{u})
  let P : T.Subcomplex := K₀.preimage (snd _ _ ≫ A'.ι ≫ snd _ _)
  let Q : T.Subcomplex := (commonChains S).preimage (snd _ _ ≫ A'.ι ≫ fst _ _ ≫ (letterChains l).ι)
  let toB : (Q : SSet.{u}) ⟶ Δ[1] ⊗ B :=
    lift (Q.ι ≫ fst _ _) (lift (Subcomplex.lift
      (Q.ι ≫ snd _ _ ≫ A'.ι ≫ fst _ _ ≫ (letterChains l).ι)
      (by rintro d _ ⟨y, rfl⟩; exact y.2)) (Q.ι ≫ snd _ _ ≫ A'.ι ≫ snd _ _))
  obtain ⟨γ, hγP, hγQ⟩ := InfinityCat.exists_glue P Q ⊤
    (fun d y _ => y.2.2.elim Or.inl Or.inr) (P.ι ≫ snd _ _ ≫ A'.ι ≫ w) (toB ≫ h)
    fun d y hP hQ => by
      let y' : B.obj d := (⟨y.2.1.1.1, hQ⟩, y.2.1.2)
      refine Eq.trans ?_ (congrArg (fun φ => φ.app d (y.1, ⟨y', Or.inl hP⟩)) hcyl).symm
      exact (congrArg (fun φ => φ.app d ⟨y', Or.inl hP⟩) hagree).symm
  let g : T ⟶ V := Subcomplex.lift (B := ⊤) (𝟙 _) le_top ≫ γ
  have hgP : ∀ d (y : T.obj d), y.2.1.2 ∈ K₀.obj d → g.app d y = w.app d y.2.1 :=
    fun d y hy => hγP d y _ hy
  have hgQ : ∀ d (y : T.obj d) (hy : y.2.1.1.1 ∈ (commonChains S).obj d),
      g.app d y = h.app d (y.1, (⟨y.2.1.1.1, hy⟩, y.2.1.2)) := fun d y hy => hγQ d y _ hy
  obtain ⟨L, hLA, -, hLq⟩ := exists_lift_homotopy_one (p := q) A' (fun y => Or.inl (hK₀ y.2)) g w
    (snd _ _ ≫ fst _ _ ≫ (letterChains l).ι ≫ stageBase S 0) (by
      ext d y
      rcases y.2 with hy | hy
      · exact hgP d _ hy
      · refine (hgQ d (_, y) hy).trans ?_
        exact congrArg (fun φ => φ.app d (⟨y.1.1.1, hy⟩, y.1.2)) (hend 1))
    (by
      ext d y
      rcases y.2.2 with hy | hy
      · exact (congrArg (q.app d) (hgP d y hy)).trans (congrArg (fun φ => φ.app d y.2.1) hwq)
      · exact (congrArg (q.app d) (hgQ d y hy)).trans
          (congrArg (fun φ => φ.app d (y.1, (⟨y.2.1.1.1, hy⟩, y.2.1.2))) hhq))
    (by
      ext d y
      exact congrArg (fun φ => φ.app d y) hwq)
    fun n a _ _ => by
      refine ⟨(Edge.InvStruct.invStructId (w.app _
        (D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op a))).ofEq ?_⟩
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ g).symm
      refine Eq.trans ?_ (hgP _ _ (K₀.map _ (hK₀ _))).symm
      exact (σ_naturality_apply w 0 _).symm.trans
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => w.app _ (D.map r.op _)) (Subsingleton.elim _ _))
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 D) ≫ L, ?_, ?_, ?_⟩
  · rw [Category.assoc, hLq, lift_snd_assoc, Category.id_comp, whiskerRight_fst_assoc]
  · refine Eq.trans ?_ hw₀
    ext d ⟨x, t⟩
    exact (congrArg (fun φ => φ.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (A' : SSet.{u}) ⟶ Δ[1]).app d ⟨(x, t.1), Or.inl t.2⟩, ⟨(x, t.1), Or.inl t.2⟩)) hLA).trans
        (hgP d _ t.2)
  · ext d ⟨⟨x, hx⟩, k⟩
    let y : (A' : SSet.{u}).obj d := ⟨(⟨x, commonChains_le l _ hx⟩, k), Or.inr hx⟩
    refine (congrArg (fun φ => φ.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (A' : SSet.{u}) ⟶ Δ[1]).app d y, y)) hLA).trans ((hgQ d _ hx).trans ?_)
    exact congrArg (fun φ => φ.app d (⟨x, hx⟩, k)) (hend 0)

/-- **A final pointed action is final on the fibre.**  A family on the vertices and some more of
the parameters extends when the members at the last vertices of the new simplices are the final
pointed action at every letter. -/
theorem exists_final_fibre_extension (hb : q.app _ b = NFin.pt 1)
    (hK₀ : ∀ k : K _⦋0⦌, k ∈ K₀.obj (op ⦋0⦌))
    {z : (smallSections q b : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap (fibreIndex S))
    (hG₀l : ∀ t : (K₀ : SSet.{u}) _⦋0⦌, KeepsInert q (lift (𝟙 _) (SSet.const t) ≫ G₀))
    (hG₀b : lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 (K₀ : SSet.{u})) ≫ G₀ =
      SSet.const b)
    (hlast : ∀ (n : ℕ) (k : K _⦋n + 1⦌), k ∈ K.nonDegenerate (n + 1) →
      k ∉ K₀.obj (op ⦋n + 1⦌) →
        nerveMap (ObjectProperty.ι (InStage S 0)) ≫ lift (𝟙 _) (SSet.const
          (⟨K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op k, hK₀ _⟩ :
            (K₀ : SSet.{u}) _⦋0⦌)) ≫ G₀ = nerveMap (toSmall S) ≫ smallMap z) :
    ∃ G : nerve (LetterFibre S) ⊗ K ⟶ V,
      G ≫ q = fst _ _ ≫ nerveMap (fibreIndex S) ∧
      nerve (LetterFibre S) ◁ K₀.ι ≫ G = G₀ ∧
      (∀ t : K _⦋0⦌, KeepsInert q (lift (𝟙 _) (SSet.const t) ≫ G)) ∧
      lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 K) ≫ G = SSet.const b := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  obtain ⟨c, hcq, hc₀, hcb⟩ := exists_common_extension hb hK₀ hG₀q hG₀b
  choose gl hglq hgl₀ hglc using fun l =>
    exists_letter_extension hK₀ l hz hG₀q hG₀l hG₀b hlast c hcq hc₀ hcb
  let g : ∀ o, (DefectTriple.chainsIn (InLetter (S := S) o) : SSet.{u}) ⊗ K ⟶ V := fun o =>
    match o with
    | none => c
    | some l => gl l
  have hgc : ∀ o d (x : (nerve (Stage S 0)).obj d)
      (hx : x ∈ (DefectTriple.chainsIn (InLetter (S := S) o)).obj d)
      (hc : x ∈ (commonChains S).obj d) (t : K.obj d),
      (g o).app d (⟨x, hx⟩, t) = c.app d (⟨x, hc⟩, t) := by
    rintro (_ | l) d x hx hc t
    · rfl
    · exact congrArg (fun φ => φ.app d (⟨x, hc⟩, t)) (hglc l)
  obtain ⟨g', hg'q, hg'₀, hg'⟩ := exists_amalgam_extension (Z := InLetter (S := S))
    exists_inLetter (fun o o' x h ho ho' => inLetter_of_two h ho ho')
    (fun o _ _ e => inLetter_of_iso e) exists_coreflection_inLetter K₀ (smallGiven G₀)
    (fst _ _ ≫ stageBase S 0) ((smallGiven_comp hG₀q).trans (whiskerLeft_fst_assoc _ _ _).symm) g
    (fun o => by
      cases o
      · exact hcq.trans (whiskerRight_fst_assoc _ _ _).symm
      · exact hglq _)
    (fun o => by
      cases o
      · exact hc₀
      · exact hgl₀ _)
    fun o o' d x hx hx' t => by
      by_cases ho : o = o'
      · subst ho; rfl
      · have hc : x ∈ (commonChains S).obj d :=
          ⟨(), fun i => inLetter_of_two ho (hx.choose_spec i) (hx'.choose_spec i) none⟩
        exact (hgc o d x hx hc t).trans (hgc o' d x hx' hc t).symm
  obtain ⟨G, hGs, hG₀, hGq, hGl⟩ := exists_fibre_extension K₀ g' hg'q (fun t a e f hf _ => by
    have h := congrArg (fun φ => φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f, (K₀ : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ⟨t, hK₀ t⟩)) hg'₀
    refine (congrArg (IsCoCartesianEdge q) (Eq.trans ?_ h.symm)).mp (hG₀l ⟨t, hK₀ t⟩ f.hom hf)
    exact congrArg (fun y => G₀.app _ (y, _))
      (nerveMap_app_mk₁ (ObjectProperty.ι (InStage S 0)) f).symm) G₀ hG₀q hG₀l hg'₀.symm
  refine ⟨G, hGq, hG₀, hGl, ?_⟩
  ext d t
  let x : (nerve (Stage S 0)).obj d :=
    (nerve (Stage S 0)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (moduleFibre S))
  have hx : x ∈ (moduleChains S).obj d := ⟨(), fun _ => rfl⟩
  refine Eq.trans ?_ (hcb d (⟨x, moduleChains_le S _ hx⟩, t) hx)
  refine Eq.trans ?_ (congrArg (fun φ => φ.app d (⟨x, moduleChains_le S _ hx⟩, t)) (hg' none))
  refine Eq.trans ?_ (congrArg (fun φ => φ.app d (x, t)) hGs)
  refine congrArg (fun y => G.app d (y, t)) ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (nerveMap (ObjectProperty.ι (InStage S 0)))
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm (moduleFibre S))).symm
  exact congrArg ((nerve (LetterFibre S)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
    (ComposableArrows.ext₀ rfl)

end LetterFibre

end FieldTheoryResults.DefectTriple

end
