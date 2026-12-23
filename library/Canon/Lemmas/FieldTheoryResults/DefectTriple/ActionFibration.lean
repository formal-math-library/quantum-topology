/-
Functors of two variables are right fibred over their algebra part and the core at the module
colour.
-/
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.FieldTheoryResults.DefectTriple.PairRightFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitEdge
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitExtension

/-!
# Actions over their algebras

Functors of two variables on the envelope of left modules, seen over an equivalence of their
values at the module colour and their values at the algebra colours, form a right fibration:
actions on a given algebra pull back along maps of the acting algebra, uniquely (Lurie, *Higher
algebra*, 4.2.3.2).

## Main results

* `FieldTheoryResults.DefectTriple.isRightFibration_restrictCore`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- Functors of two variables restrict to the split families. -/
def restrictToSplit :
    (FunBitensor moduleEnvelope p q : SSet.{u}) ⟶ (splitSections p q : SSet.{u}) :=
  SectionKan.restrict (q := q) (splitPairs E) rfl fun _ hs _ _ he he' => hs _ _ he he'

variable (E) in
/-- The algebra part of the split pairs inside all pairs with a family of algebra colours. -/
def algebraPartMap :
    (algebraPart E : SSet.{u}) ⟶ nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E where
  app d := ↾fun k => (ObjectProperty.lift hasNoModulePoint
    ((k.1.1 : ComposableArrows SplitFamily.{u} d.unop.len) ⋙ splitInclusion)
    (fun i => Set.eq_empty_iff_forall_notMem.2
      (k.2 (SimplexCategory.const ⦋0⦌ d.unop i) : IsAlgebraFamily _)), k.1.2)
  naturality _ _ _ := rfl

variable (E) in
/-- The algebra part lies in the pairs with a family of algebra colours. -/
theorem algebraPartMap_comp :
    algebraPartMap E ≫ nerveMap algebraInclusion ▷ E = (algebraPart E).ι ≫ splitPairs E :=
  rfl

/-- Functors of two variables on the families of algebra colours restrict to the split ones. -/
def restrictToSplitAlgebra :
    (FunBitensor algebraEnvelope p q : SSet.{u}) ⟶ (algebraSections p q : SSet.{u}) :=
  SectionKan.restrict (q := q) (algebraPartMap E) rfl fun s hs _ e he he' => by
    rw [homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply]
    obtain ⟨⟨ef, e'⟩, hk⟩ := (⟨(algebraPartMap E).app (op ⦋1⦌) e, rfl⟩ :
      ∃ z, (algebraPartMap E).app (op ⦋1⦌) e = z)
    rw [← algebraPartMap_comp, NatTrans.comp_app_apply, hk] at he he'
    rw [hk]
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective ef
    refine hs _ _ ((isCoCartesianEdge_algebraEnvelope_iff f).2 ?_) he'
    change IsCoCartesianEdge moduleEnvelope
      ((nerveMap algebraInclusion).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) at he
    rwa [CategoryTheory.nerveMap_app_mk₁] at he

/-- Restriction to the split families, as maps. -/
theorem restrictToSplit_ι : restrictToSplit p q ≫ (splitSections p q).ι =
    (FunBitensor moduleEnvelope p q).ι ≫ (pre (splitPairs E)).app V :=
  SectionKan.restrict_ι (q := q) _ _ _

/-- Restriction to the split families and then to the algebra part, as maps. -/
theorem restrictSplitToAlgebra_ι : restrictSplitToAlgebra p q ≫ (algebraSections p q).ι =
    (splitSections p q).ι ≫ (pre (algebraPart E).ι).app V :=
  SectionKan.restrict_ι (q := q) _ _ _

/-- Restriction from the algebra colours to the split ones, as maps. -/
theorem restrictToSplitAlgebra_ι : restrictToSplitAlgebra p q ≫ (algebraSections p q).ι =
    (FunBitensor algebraEnvelope p q).ι ≫ (pre (algebraPartMap E)).app V :=
  SectionKan.restrict_ι (q := q) _ _ _

/-- Restriction of split functors to the module colour, as maps. -/
theorem restrictSplitToModule_ι : restrictSplitToModule p q ≫ (FunTensor p q).ι =
    (splitSections p q).ι ≫ (pre (moduleSplitInclusion E)).app V :=
  SectionKan.restrict_ι (q := q) _ _ _

/-- Restriction to the algebra colours, as maps. -/
theorem restrictToAlgebraFamilies_ι :
    restrictToAlgebraFamilies p q ≫ (FunBitensor algebraEnvelope p q).ι =
      (FunBitensor moduleEnvelope p q).ι ≫ (pre (nerveMap algebraInclusion.{u} ▷ E)).app V :=
  SectionKan.restrict_ι (q := q) _ _ _

/-- The restriction to the module colour through the split families. -/
theorem restrictToSplit_restrictSplitToModule :
    restrictToSplit p q ≫ restrictSplitToModule p q = restrictToModuleColour p q := by
  refine (cancel_mono (FunTensor p q).ι).1 ?_
  rw [Category.assoc, restrictSplitToModule_ι, reassoc_of% restrictToSplit_ι,
    restrictToModuleColour_ι, ← NatTrans.comp_app, ← pre_map, moduleSplitInclusion_splitPairs]

/-- The restriction to the algebra part through the families of algebra colours. -/
theorem restrictToSplit_restrictSplitToAlgebra :
    restrictToSplit p q ≫ restrictSplitToAlgebra p q =
      restrictToAlgebraFamilies p q ≫ restrictToSplitAlgebra p q := by
  refine (cancel_mono (algebraSections p q).ι).1 ?_
  rw [Category.assoc, Category.assoc, restrictSplitToAlgebra_ι, restrictToSplitAlgebra_ι,
    reassoc_of% restrictToSplit_ι, reassoc_of% restrictToAlgebraFamilies_ι, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← pre_map, ← pre_map, algebraPartMap_comp]

/-- An invertible edge at every simplex of the core. -/
theorem isInvertibleEdge_core_app {X T : SSet.{u}} [Quasicategory X]
    (g : T ⟶ (InfinityCat.core X : SSet.{u})) (e : T _⦋1⦌) :
    X.IsInvertibleEdge ((g ≫ (InfinityCat.core X).ι).app _ e) := by
  have h := (isInvertibleEdge_iff_edge _).1 ((g.app _ e).2 (𝟙 _))
  rwa [Edge.mk'_edge, op_id, Functor.map_id_apply] at h

/-- Maps on the split pairs, on the pairs of algebra colours and on all pairs over a part glue to
the union product of the split part. -/
theorem exists_hom_splitUnion {T : SSet.{u}} (T' : T.Subcomplex)
    (S₁ : (nerve SplitFamily.{u} ⊗ E) ⊗ T ⟶ V)
    (S₂ : (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E) ⊗ T ⟶ V)
    (S₀ : (nerve ModuleFamily.{u} ⊗ E) ⊗ (T' : SSet.{u}) ⟶ V)
    (hs₁ : splitPairs E ▷ (T' : SSet.{u}) ≫ S₀ = (nerve SplitFamily.{u} ⊗ E) ◁ T'.ι ≫ S₁)
    (hs₂ : nerveMap algebraInclusion.{u} ▷ E ▷ (T' : SSet.{u}) ≫ S₀ =
      (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E) ◁ T'.ι ≫ S₂)
    (hS₁₂ : (algebraPart E).ι ▷ T ≫ S₁ = algebraPartMap E ▷ T ≫ S₂) :
    ∃ S : ((splitPart E).unionProd T' : SSet.{u}) ⟶ V,
      (∀ d (a : (nerve SplitFamily.{u}).obj d) (e : E.obj d) (b : T.obj d)
        (hm : (((nerveMap splitInclusion.{u}).app d a, e), b) ∈
          ((splitPart E).unionProd T').obj d), S.app d ⟨_, hm⟩ = S₁.app d ((a, e), b)) ∧
      (∀ d (a : (nerve hasNoModulePoint.{u}.FullSubcategory).obj d) (e : E.obj d) (b : T.obj d)
        (hm : (((nerveMap algebraInclusion.{u}).app d a, e), b) ∈
          ((splitPart E).unionProd T').obj d), S.app d ⟨_, hm⟩ = S₂.app d ((a, e), b)) ∧
      ∀ d (x : (nerve ModuleFamily.{u} ⊗ E).obj d) (b : (T' : SSet.{u}).obj d)
        (hm : (x, b.1) ∈ ((splitPart E).unionProd T').obj d),
        S.app d ⟨_, hm⟩ = S₀.app d (x, b) := by
  let M : SSet.{u} := nerve ModuleFamily.{u} ⊗ E
  have hi₁ : Mono (nerveMap splitInclusion.{u}) := mono_nerveMap_of_faithful _ fun _ _ h =>
    ObjectProperty.FullSubcategory.ext h
  have hi₂ : Mono (nerveMap algebraInclusion.{u}) := mono_nerveMap_of_faithful _ fun _ _ h =>
    ObjectProperty.FullSubcategory.ext h
  let K₁ := Subcomplex.range (nerveMap splitInclusion.{u})
  let K₂ := Subcomplex.range (nerveMap algebraInclusion.{u})
  let F₁ : (M ⊗ T : SSet.{u}).Subcomplex := K₁.preimage (fst _ _ ≫ fst _ _)
  let F₂ : (M ⊗ T : SSet.{u}).Subcomplex := K₂.preimage (fst _ _ ≫ fst _ _)
  let F₀ : (M ⊗ T : SSet.{u}).Subcomplex := T'.preimage (snd _ _)
  obtain ⟨y₁, hy₁⟩ := exists_fac_mono (nerveMap splitInclusion.{u})
    (F₁.ι ≫ fst _ _ ≫ fst _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨y₂, hy₂⟩ := exists_fac_mono (nerveMap algebraInclusion.{u})
    (F₂.ι ≫ fst _ _ ≫ fst _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨G, hG₁, hG₂⟩ := exists_desc_sup F₁ F₂
    (lift (lift y₁ (F₁.ι ≫ fst _ _ ≫ snd _ _)) (F₁.ι ≫ snd _ _) ≫ S₁)
    (lift (lift y₂ (F₂.ι ≫ fst _ _ ≫ snd _ _)) (F₂.ι ≫ snd _ _) ≫ S₂) (fun d x h₁ h₂ => by
      obtain ⟨⟨w, e⟩, b⟩ := x
      have e₁ : (nerveMap splitInclusion.{u}).app d (y₁.app d ⟨((w, e), b), h₁⟩) = w :=
        congrArg (fun φ : (F₁ : SSet.{u}) ⟶ _ => φ.app d ⟨((w, e), b), h₁⟩) hy₁
      have e₂ : (nerveMap algebraInclusion.{u}).app d (y₂.app d ⟨((w, e), b), h₂⟩) = w :=
        congrArg (fun φ : (F₂ : SSet.{u}) ⟶ _ => φ.app d ⟨((w, e), b), h₂⟩) hy₂
      change S₁.app d ((y₁.app d ⟨((w, e), b), h₁⟩, e), b) =
        S₂.app d ((y₂.app d ⟨((w, e), b), h₂⟩, e), b)
      generalize y₁.app d ⟨((w, e), b), h₁⟩ = a₁ at e₁ ⊢
      have hk : (a₁, e) ∈ (algebraPart E).obj d := mem_algebraPart E fun i => fun j hj => by
        have ho := congrArg (fun F : ComposableArrows ModuleFamily.{u} d.unop.len => F.obj i)
          (e₁.trans e₂.symm)
        have hempty : (((nerveMap algebraInclusion.{u}).app d
            (y₂.app d ⟨((w, e), b), h₂⟩) : ComposableArrows ModuleFamily.{u} d.unop.len).obj
              i).points.2 = ∅ :=
          ((y₂.app d ⟨((w, e), b), h₂⟩ :
            ComposableArrows hasNoModulePoint.{u}.FullSubcategory d.unop.len).obj i).property
        exact Set.eq_empty_iff_forall_notMem.1
          ((congrArg (fun X : ModuleFamily.{u} => X.points.2 = ∅) ho).mpr hempty) j hj
      have e₃ : ((algebraPartMap E).app d ⟨(a₁, e), hk⟩).1 = y₂.app d ⟨((w, e), b), h₂⟩ :=
        (mono_iff_injective ((nerveMap algebraInclusion.{u}).app d)).1 inferInstance
          ((congrArg (fun φ : (algebraPart E : SSet.{u}) ⟶ M => (φ.app d ⟨(a₁, e), hk⟩).1)
            (algebraPartMap_comp E)).trans (e₁.trans e₂.symm))
      refine Eq.trans ?_ (congrArg (fun a => S₂.app d ((a, e), b)) e₃)
      exact congrArg (fun φ : (algebraPart E : SSet.{u}) ⊗ T ⟶ V =>
        φ.app d (⟨(a₁, e), hk⟩, b)) hS₁₂)
  obtain ⟨G', hG'₁, hG'₂⟩ := exists_desc_sup (F₁ ⊔ F₂) F₀ G
    (lift (F₀.ι ≫ fst _ _) (Subcomplex.lift (F₀.ι ≫ snd _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)) ≫ S₀) (fun d x h h₀ => by
      obtain ⟨⟨w, e⟩, b⟩ := x
      rcases id h with h₁ | h₂
      · rw [hG₁ d _ h₁]
        have e₁ : (nerveMap splitInclusion.{u}).app d (y₁.app d ⟨((w, e), b), h₁⟩) = w :=
          congrArg (fun φ : (F₁ : SSet.{u}) ⟶ _ => φ.app d ⟨((w, e), b), h₁⟩) hy₁
        refine Eq.trans ?_ (congrArg (fun a => S₀.app d ((a, e), ⟨b, h₀⟩)) e₁)
        exact (congrArg (fun φ => φ.app d ((y₁.app d ⟨((w, e), b), h₁⟩, e), ⟨b, h₀⟩)) hs₁).symm
      · rw [hG₂ d _ h₂]
        have e₂ : (nerveMap algebraInclusion.{u}).app d (y₂.app d ⟨((w, e), b), h₂⟩) = w :=
          congrArg (fun φ : (F₂ : SSet.{u}) ⟶ _ => φ.app d ⟨((w, e), b), h₂⟩) hy₂
        refine Eq.trans ?_ (congrArg (fun a => S₀.app d ((a, e), ⟨b, h₀⟩)) e₂)
        exact (congrArg (fun φ => φ.app d ((y₂.app d ⟨((w, e), b), h₂⟩, e), ⟨b, h₀⟩)) hs₂).symm)
  have hle : (splitPart E).unionProd T' ≤ F₁ ⊔ F₂ ⊔ F₀ := fun d x hx => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h | h
    exacts [Or.inr h, Or.inl (Or.inl h), Or.inl (Or.inr h)]
  refine ⟨Subcomplex.homOfLE hle ≫ G', fun d a e b hm => ?_, fun d a e b hm => ?_,
    fun d x b hm => hG'₂ d _ (show (x, b.1) ∈ F₀.obj d from b.2)⟩
  · have h₁ : (((nerveMap splitInclusion.{u}).app d a, e), b) ∈ F₁.obj d := ⟨a, rfl⟩
    refine ((hG'₁ d _ (Or.inl h₁)).trans (hG₁ d _ h₁)).trans ?_
    exact congrArg (fun a => S₁.app d ((a, e), b))
      ((mono_iff_injective ((nerveMap splitInclusion.{u}).app d)).1 inferInstance
        (congrArg (fun φ : (F₁ : SSet.{u}) ⟶ _ => φ.app d ⟨_, h₁⟩) hy₁))
  · have h₂ : (((nerveMap algebraInclusion.{u}).app d a, e), b) ∈ F₂.obj d := ⟨a, rfl⟩
    refine ((hG'₁ d _ (Or.inr h₂)).trans (hG₂ d _ h₂)).trans ?_
    exact congrArg (fun a => S₂.app d ((a, e), b))
      ((mono_iff_injective ((nerveMap algebraInclusion.{u}).app d)).1 inferInstance
        (congrArg (fun φ : (F₂ : SSet.{u}) ⟶ _ => φ.app d ⟨_, h₂⟩) hy₂))

/-- A filler on split families and the algebra colours of a horn extends to all families. -/
theorem exists_action_filler [IsSymmetricMonoidal q] [Quasicategory E] (hp : InnerFibration p)
    {T : SSet.{u}} (T' : T.Subcomplex)
    (σ₀ : (T' : SSet.{u}) ⟶ (FunBitensor moduleEnvelope p q : SSet.{u}))
    (s : T ⟶ (splitSections p q : SSet.{u}))
    (t : T ⟶ (FunBitensor algebraEnvelope p q : SSet.{u}))
    (hs : T'.ι ≫ s = σ₀ ≫ restrictToSplit p q)
    (ht : T'.ι ≫ t = σ₀ ≫ restrictToAlgebraFamilies p q)
    (hst : s ≫ restrictSplitToAlgebra p q = t ≫ restrictToSplitAlgebra p q) :
    ∃ σ : T ⟶ (FunBitensor moduleEnvelope p q : SSet.{u}), T'.ι ≫ σ = σ₀ ∧
      σ ≫ restrictToSplit p q = s ∧ σ ≫ restrictToAlgebraFamilies p q = t := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let M : SSet.{u} := nerve ModuleFamily.{u} ⊗ E
  let i₁ : nerve SplitFamily.{u} ⊗ E ⟶ M := splitPairs E
  let i₂ : nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E ⟶ M := nerveMap algebraInclusion ▷ E
  let S₁ : (nerve SplitFamily.{u} ⊗ E) ⊗ T ⟶ V := uncurry (s ≫ (splitSections p q).ι)
  let S₂ : (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E) ⊗ T ⟶ V :=
    uncurry (t ≫ (FunBitensor algebraEnvelope p q).ι)
  let S₀ : M ⊗ (T' : SSet.{u}) ⟶ V := uncurry (σ₀ ≫ (FunBitensor moduleEnvelope p q).ι)
  have hs₁ : i₁ ▷ (T' : SSet.{u}) ≫ S₀ =
      (nerve SplitFamily.{u} ⊗ E) ◁ T'.ι ≫ S₁ := by
    rw [← SectionKan.uncurry_pre, ← uncurry_natural_left]
    refine congrArg uncurry ?_
    rw [reassoc_of% hs, restrictToSplit_ι, Category.assoc]
  have hs₂ : i₂ ▷ (T' : SSet.{u}) ≫ S₀ =
      (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E) ◁ T'.ι ≫ S₂ := by
    rw [← SectionKan.uncurry_pre, ← uncurry_natural_left]
    refine congrArg uncurry ?_
    rw [reassoc_of% ht, restrictToAlgebraFamilies_ι, Category.assoc]
  have hS₁₂ : (algebraPart E).ι ▷ T ≫ S₁ = algebraPartMap E ▷ T ≫ S₂ := by
    rw [← SectionKan.uncurry_pre, ← SectionKan.uncurry_pre]
    refine congrArg uncurry ?_
    rw [Category.assoc, ← restrictSplitToAlgebra_ι, Category.assoc, ← restrictToSplitAlgebra_ι,
      reassoc_of% hst]
  obtain ⟨S, hGs₁, hGs₂, hGs₀⟩ := exists_hom_splitUnion T' S₁ S₂ S₀ hs₁ hs₂ hS₁₂
  obtain ⟨L, hL, hLq, hLc⟩ := exists_extension_splitPart p hp hq T' S
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨w, e⟩, b⟩, hx⟩ => by
      change q.app d (S.app d ⟨((w, e), b), hx⟩) = (smashProj moduleEnvelope p).app d (w, e)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h | h
      · refine (congrArg (fun v => q.app d v) (hGs₀ d (w, e) ⟨b, h⟩ hx)).trans ?_
        exact congrArg (fun φ => φ.app d ((w, e), (⟨b, h⟩ : (T' : SSet.{u}).obj d)))
          (uncurry_sections_comp (σ₀ ≫ Subcomplex.homOfLE (inf_le_left :
            FunBitensor moduleEnvelope p q ≤ sections q (smashProj moduleEnvelope p))))
      · obtain ⟨a, rfl⟩ := h
        refine (congrArg (fun v => q.app d v) (hGs₁ d a e b hx)).trans ?_
        exact congrArg (fun φ => φ.app d ((a, e), b)) (uncurry_sections_comp
          (s ≫ Subcomplex.homOfLE (inf_le_left : splitSections p q ≤ sections q (splitProj p))))
      · obtain ⟨a, rfl⟩ := h
        refine (congrArg (fun v => q.app d v) (hGs₂ d a e b hx)).trans ?_
        exact congrArg (fun φ => φ.app d ((a, e), b)) (uncurry_sections_comp
          (t ≫ Subcomplex.homOfLE (inf_le_left :
            FunBitensor algebraEnvelope p q ≤ sections q (smashProj algebraEnvelope p)))))
    (fun b ef e' hm he he' => by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hm with h | h | h
      · have hb : b ∈ T'.obj (op ⦋0⦌) := by
          exact (congrArg (· ∈ T'.obj _) (δ_comp_σ_self_apply (0 : Fin 1) b)).mp
            (T'.map (SimplexCategory.δ (0 : Fin 2)).op h)
        exact (congrArg (IsCoCartesianEdge q) ((hGs₀ _ (ef, e')
          ((T' : SSet.{u}).σ 0 ⟨b, hb⟩) hm).trans
          (uncurry_app_σ (σ₀ ≫ (FunBitensor moduleEnvelope p q).ι) (ef, e')
            (⟨b, hb⟩ : (T' : SSet.{u}).obj (op ⦋0⦌))))).mpr
          ((vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ ⟨b, hb⟩).2.2 ef e' he he')
      · obtain ⟨a, rfl⟩ := h
        exact (congrArg (IsCoCartesianEdge q) ((hGs₁ _ a e' (T.σ 0 b) hm).trans
          (uncurry_app_σ (s ≫ (splitSections p q).ι) (a, e') b))).mpr
          ((vertex_mem_fullSubcomplex_iff _).1 (s.app _ b).2.2 (a, e') he he')
      · obtain ⟨a, rfl⟩ := h
        obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective a
        refine (congrArg (IsCoCartesianEdge q) ((hGs₂ _ _ e' (T.σ 0 b) hm).trans
          (uncurry_app_σ (t ≫ (FunBitensor algebraEnvelope p q).ι)
            (ComposableArrows.mk₁ f, e') b))).mpr
          ((vertex_mem_fullSubcomplex_iff _).1 (t.app _ b).2.2 _ e'
            ((isCoCartesianEdge_algebraEnvelope_iff f).2 ?_) he')
        exact (CategoryTheory.nerveMap_app_mk₁ algebraInclusion f) ▸ he)
  obtain ⟨g, hg⟩ := exists_hom_sections (π := q) (u := smashProj moduleEnvelope p) L hLq
  have hr : Subcomplex.range (g ≫ (sections q (smashProj moduleEnvelope p)).ι) ≤
      FunBitensor moduleEnvelope p q := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun b e e' he he' => ?_)
    · rintro d _ ⟨x, rfl⟩
      exact (g.app d x).2
    · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hLc b e e' he he')
      exact (congrArg (fun φ : M ⊗ T ⟶ V => φ.app (op ⦋1⦌) ((e, e'), T.σ 0 b)) hg).symm.trans
        (uncurry_app_σ _ _ _)
  refine ⟨Subcomplex.lift _ hr, ?_, ?_, ?_⟩
  · refine (cancel_mono (FunBitensor moduleEnvelope p q).ι).1 (uncurry_injective ?_)
    rw [Category.assoc, Subcomplex.lift_ι, uncurry_natural_left, hg]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ => ?_
    have hm : (x, b.1) ∈ ((splitPart E).unionProd T').obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl b.2)
    exact (congrArg (fun φ => φ.app d (⟨(x, b.1), hm⟩ :
      ((splitPart E).unionProd T' : SSet.{u}).obj d)) hL).trans (hGs₀ d x b hm)
  · refine (cancel_mono (splitSections p q).ι).1 (uncurry_injective ?_)
    rw [Category.assoc, restrictToSplit_ι, Subcomplex.lift_ι_assoc, SectionKan.uncurry_pre, hg]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨a, e⟩, b⟩ => ?_
    have hm : (((nerveMap splitInclusion.{u}).app d a, e), b) ∈
        ((splitPart E).unionProd T').obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl ⟨a, rfl⟩))
    exact (congrArg (fun φ => φ.app d (⟨_, hm⟩ :
      ((splitPart E).unionProd T' : SSet.{u}).obj d)) hL).trans (hGs₁ d a e b hm)
  · refine (cancel_mono (FunBitensor algebraEnvelope p q).ι).1 (uncurry_injective ?_)
    rw [Category.assoc, restrictToAlgebraFamilies_ι, Subcomplex.lift_ι_assoc,
      SectionKan.uncurry_pre, hg]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨a, e⟩, b⟩ => ?_
    have hm : (((nerveMap algebraInclusion.{u}).app d a, e), b) ∈
        ((splitPart E).unionProd T').obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr ⟨a, rfl⟩))
    exact (congrArg (fun φ => φ.app d (⟨_, hm⟩ :
      ((splitPart E).unionProd T' : SSet.{u}).obj d)) hL).trans (hGs₂ d a e b hm)

/-- **Actions are right fibred over their algebras and the core at the module colour.** -/
theorem isRightFibration_restrictCore [IsSymmetricMonoidal q] [Quasicategory E]
    (hp : InnerFibration p) :
    InfinityCat.IsRightFibration (lift
      (pullback.snd (restrictToModuleColour p q) (InfinityCat.core (FunTensor p q : SSet.{u})).ι)
      (pullback.fst (restrictToModuleColour p q) (InfinityCat.core (FunTensor p q : SSet.{u})).ι ≫
        restrictToAlgebraFamilies p q)) := by
  intro n i hi σ₀ τ w
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := SectionKan.quasicategory_fullSections q (splitProj p)
    (coCartesianPairs p q (splitPairs E))
  have := SectionKan.quasicategory_fullSections q ((algebraPart E).ι ≫ splitProj p)
    (coCartesianPairs p q ((algebraPart E).ι ≫ splitPairs E))
  have : Quasicategory (FunTensor p q : SSet.{u}) := SectionKan.quasicategory_fullSections q p
    {x | IsSymMonFunctor p q ((homVertexEquiv E V).symm x)}
  let C := InfinityCat.core (FunTensor p q : SSet.{u})
  let π₁ := pullback.fst (restrictToModuleColour p q) C.ι
  let π₂ := pullback.snd (restrictToModuleColour p q) C.ι
  have w₁ : σ₀ ≫ π₂ = Λ[n + 1, i].ι ≫ τ ≫ fst _ _ := by
    have := congrArg (· ≫ fst _ _) w
    simpa using this
  have w₂ : σ₀ ≫ π₁ ≫ restrictToAlgebraFamilies p q = Λ[n + 1, i].ι ≫ τ ≫ snd _ _ := by
    have := congrArg (· ≫ snd _ _) w
    simpa using this
  obtain ⟨s, hs₀, hs⟩ := exists_hornFiller_of_pair (restrictSplitToAlgebra p q)
    (restrictSplitToModule p q) (innerFibration_restrictSplit p q)
    (fun x _ f hf => exists_invertible_lift_restrictSplit p q hq x f hf)
    (isCartesianEdge_restrictSplitToAlgebra p q hp)
    (fun y _ f => exists_edge_restrictSplitToAlgebra p q hp y f) hi
    (σ₀ ≫ π₁ ≫ restrictToSplit p q)
    (lift (τ ≫ snd _ _ ≫ restrictToSplitAlgebra p q) (τ ≫ fst _ _ ≫ C.ι))
    (fun e => by
      rw [lift_snd, ← Category.assoc]
      exact isInvertibleEdge_core_app _ e)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, restrictToSplit_restrictSplitToAlgebra]
        rw [reassoc_of% w₂]
      · simp only [Category.assoc, lift_snd, restrictToSplit_restrictSplitToModule]
        rw [show π₁ ≫ restrictToModuleColour p q = π₂ ≫ C.ι from pullback.condition,
          reassoc_of% w₁])
  obtain ⟨σ, hσ₀, hσs, hσt⟩ := exists_action_filler p q hp Λ[n + 1, i] (σ₀ ≫ π₁) s (τ ≫ snd _ _)
    (by rw [hs₀, Category.assoc]) (by rw [Category.assoc, w₂])
    (by
      have := congrArg (· ≫ fst _ _) hs
      simpa using this)
  have hσb : σ ≫ restrictToModuleColour p q = (τ ≫ fst _ _) ≫ C.ι := by
    rw [← restrictToSplit_restrictSplitToModule, reassoc_of% hσs]
    have := congrArg (· ≫ snd _ _) hs
    simpa using this
  refine ⟨pullback.lift σ (τ ≫ fst _ _) hσb, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hσ₀]
    · rw [Category.assoc, pullback.lift_snd, w₁]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, pullback.lift_snd]
    · rw [Category.assoc, lift_snd, pullback.lift_fst_assoc, hσt]

end FieldTheoryResults.DefectTriple

end
