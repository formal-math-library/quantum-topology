/-
The trivial action of a monoidal infinity-category.
-/
import Canon.Lemmas.FurtherTheory.LeftTensored.BaseChange
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.InfinityCat.CommutativeModules.Product
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.InducedAction

/-!
# The trivial action of a monoidal infinity-category

A monoidal infinity-category `q : B ⟶ N(Δᵒᵖ)` acts on every infinity-category `N` by `b ⊗ x = x`: this
is the projection `B × N ⟶ B`.  If `A` acts on `M` from the right, this action commutes with that of
`A`, so it induces actions of `B` on relative tensor products.  The trivial action is one, and every
other one has a section over `B`.

## Main definitions and results

* `ComplementaryLemmas.TrivialAction.isLeftTensored_prodRight`: the product of a tensored infinity-category
  with an infinity-category.
* `ComplementaryLemmas.TrivialAction.isLeftTensored_fst`: the trivial action.
* `ComplementaryLemmas.TrivialAction.isActionFunctor_snd`: every object acts by the identity functor.
* `ComplementaryLemmas.TrivialAction.trivialOnModule`: the trivial action on a module over `A`.
* `ComplementaryLemmas.TrivialAction.isInducedModuleAction_fst`: the trivial action is induced by it.
* `ComplementaryLemmas.TrivialAction.exists_section_of_isInducedModuleAction`: induced actions have
  sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FurtherTheory

noncomputable section

namespace ComplementaryLemmas.TrivialAction

variable {A B M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-! ### Products with an infinity-category -/

/-- The components of a coCartesian edge of a product with an infinity-category. -/
theorem isCoCartesianEdge_components (hq : IsCoCartesianFibration q) [Quasicategory N]
    {e : (B ⊗ N : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (fst B N ≫ q) e) :
    IsCoCartesianEdge q e.1 ∧ N.IsInvertibleEdge e.2 := by
  have h := SectionKan.isCoCartesianFibration_fst_comp (N := N) hq
  have hlift (x : (B ⊗ N : SSet.{u}) _⦋0⦌) (f) (hf : (NDelta.{u} 1).δ 1 f = (fst B N ≫ q).app _ x) :
      ∃ a : (B ⊗ N : SSet.{u}) _⦋1⦌, (B ⊗ N : SSet.{u}).δ 1 a = x ∧ (fst B N ≫ q).app _ a = f ∧
        IsCoCartesianEdge q a.1 ∧ N.IsInvertibleEdge a.2 := by
    obtain ⟨a, ha₁, ha, hc⟩ := hq.2 x.1 f hf
    exact ⟨(a, N.σ 0 x.2), Prod.ext ha₁ (δ_comp_σ_succ_apply (i := 0) x.2), ha, hc,
      ⟨(Edge.InvStruct.invStructId x.2).ofEq rfl⟩⟩
  refine ⟨isCoCartesianEdge_map_of_exists_lift h.1 hq.1 (fst B N) (fun x f hf => ?_) he,
    isInvertibleEdge_snd_of_isCoCartesianEdge (S := NDelta.{u} 1) (e := (q.app _ e.1, e.2))
      (isCoCartesianEdge_map_of_exists_lift h.1 (innerFibration_fst _ N) (q ▷ N)
        (fun x f hf => ?_) he)⟩
  · obtain ⟨a, h₁, h₂, h₃, h₄⟩ := hlift x f hf
    exact ⟨a, h₁, h₂, SectionKan.isCoCartesianEdge_fst_comp h₃ h₄, h₃⟩
  · obtain ⟨a, h₁, h₂, h₃, h₄⟩ := hlift x f hf
    exact ⟨a, h₁, h₂, SectionKan.isCoCartesianEdge_fst_comp h₃ h₄,
      isCoCartesianEdge_fst_of_invertible h₄⟩

/-- **A trivial factor.**  The product of a tensored infinity-category with an infinity-category, on
which the action is trivial, is tensored. -/
theorem isLeftTensored_prodRight (h : IsLeftTensored p r) (N : SSet.{u}) [Quasicategory N] :
    IsLeftTensored p (fst M N ≫ r) := by
  have hrp := h.isCoCartesianFibration
  have hseg (s : M ⊗ N ⟶ NDelta.{u} 1) (hs : s = fst M N ≫ r ≫ p) (n : ℕ) :
      ∃ F : (fibre s (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre s (NDelta.pt fun _ => ⦋0⦌),
        IsAssociatedFunctor s (NDelta.lastVertexEdge n) F ∧
          IsEquivalence (lift (fibreMap (q := p) (fst M N ≫ r)
            ((Category.assoc _ _ _).trans hs.symm) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) := by
    subst hs
    obtain ⟨F, hF, hL⟩ := h.segal n
    refine ⟨_, hF.prodRight N, ?_⟩
    refine (congrArg IsEquivalence ?_).mp ((hL.whiskerRight N).iso_comp_iso
      (SectionKan.fibreFstCompIso (r ≫ p) N (NDelta.pt fun _ => ⦋n⦌))
      (α_ _ _ _ ≪≫ whiskerLeftIso _
        (SectionKan.fibreFstCompIso (r ≫ p) N (NDelta.pt fun _ => ⦋0⦌)).symm))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (fibre p _).ι]
      simp [SectionKan.fibreFstCompIso, fibreMap]
    · simp [SectionKan.fibreFstCompIso]
  have hr := h.isIsofibration
  refine ⟨h.isDeltaMonoidal, ?_, ?_, fun e he => ?_, hseg _ (Category.assoc _ _ _)⟩
  · obtain ⟨hM, hA, hi, hl⟩ := hr
    have := quasicategory_tensorObj M N
    refine ⟨this, hA,
      ⟨innerFibrations.comp_mem _ _ (innerFibration_fst M N).mem hi.mem⟩, fun x y f hf => ?_⟩
    obtain ⟨x', a, ⟨ha⟩, hy⟩ := hl x.1 y f hf
    let e : Edge (X := (M ⊗ N : SSet.{u})) x (x', x.2) :=
      ⟨(a.edge, (Edge.id x.2).edge), Prod.ext a.src_eq (Edge.id x.2).src_eq,
        Prod.ext a.tgt_eq (Edge.id x.2).tgt_eq⟩
    have he : IsInvertibleEdge e := IsInvertibleEdge.of_prod
      (isInvertibleEdge_of_edge_eq (f := a) rfl (CoreKan.isInvertibleEdge_of_invStruct ha))
      (isInvertibleEdge_of_edge_eq (f := Edge.id x.2) rfl (isInvertibleEdge_id x.2))
    exact ⟨(x', x.2), e, he.nonempty_invStruct, hy⟩
  · rw [Category.assoc]
    exact SectionKan.isCoCartesianFibration_fst_comp hrp
  · rw [Category.assoc] at he
    exact h.isCoCartesianEdge_map _ (isCoCartesianEdge_components hrp he).1

/-- A monoidal infinity-category acts on the point. -/
theorem isLeftTensored_id (hq : IsDeltaMonoidal 1 q) : IsLeftTensored q (𝟙 B) := by
  have h := hq.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := h.1
  have : Quasicategory B := quasicategory_of_innerFibration q
  have hseg (s : B ⟶ NDelta.{u} 1) (hs : s = q) (n : ℕ) :
      ∃ F : (fibre s (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre s (NDelta.pt fun _ => ⦋0⦌),
        IsAssociatedFunctor s (NDelta.lastVertexEdge n) F ∧
          IsEquivalence (lift (fibreMap (q := q) (𝟙 B)
            ((Category.id_comp q).trans hs.symm) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) := by
    subst hs
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration h
      (NDelta.lastVertexEdge n)
    let X : SSet.{u} := fibre s (NDelta.pt fun _ => ⦋n⦌)
    let Z : SSet.{u} := fibre s (NDelta.pt fun _ => ⦋0⦌)
    have : Quasicategory X := quasicategory_fibre s _
    have : Quasicategory Z := quasicategory_fibre s _
    have := quasicategory_tensorObj X Z
    have h₀ := (isEquivalence_of_isIso (β_ X Z).hom).comp
      (LeftTensored.isEquivalence_snd_fibre_zero hq X)
    refine ⟨F, hF, h₀.of_comp_right ?_⟩
    rw [braiding_hom_snd, lift_fst]
    refine (congrArg IsEquivalence ?_).mp (isEquivalence_of_isIso (𝟙 X))
    rw [← cancel_mono (fibre s _).ι]
    simp [fibreMap, X]
  refine ⟨hq, isIsofibration_of_isCoCartesianFibration (isCoCartesianFibration_id _),
    (Category.id_comp q).symm ▸ h, fun e he => ?_, hseg _ (Category.id_comp q)⟩
  rw [Category.id_comp] at he
  exact he

/-- **The trivial action** of a monoidal infinity-category on an infinity-category. -/
theorem isLeftTensored_fst (hq : IsDeltaMonoidal 1 q) (N : SSet.{u}) [Quasicategory N] :
    IsLeftTensored q (fst B N) := by
  have h := isLeftTensored_prodRight (isLeftTensored_id hq) N
  rwa [Category.comp_id] at h

/-- A tensored infinity-category with a further factor on the left. -/
theorem isLeftTensored_snd (h : IsLeftTensored p r) (B : SSet.{u}) [Quasicategory B] :
    IsLeftTensored p (snd B M ≫ r) :=
  LeftTensored.isLeftTensored_of_isPullback (t := (β_ B M).hom) h.isDeltaMonoidal
    (isLeftTensored_prodRight h B) ⟨Category.id_comp p, fun _ he => he⟩
    (IsPullback.of_horiz_isIso ⟨by simp⟩)

/-! ### The objects over the empty family -/

variable (b : (fibre q (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) _⦋0⦌)

/-- The objects of `N`, with the empty family. -/
def emptyFamily (N : SSet.{u}) : N ⟶ (tensoredUnderlying q (fst B N) : SSet.{u}) :=
  lift (SSet.const b) (𝟙 N) ≫ (SectionKan.fibreFstCompIso q N _).inv

theorem emptyFamily_ι_snd (N : SSet.{u}) :
    emptyFamily b N ≫ (tensoredUnderlying q (fst B N)).ι ≫ snd B N = 𝟙 N := by
  simp [emptyFamily, SectionKan.fibreFstCompIso]

theorem emptyFamily_ι_fst (N : SSet.{u}) :
    emptyFamily b N ≫ (tensoredUnderlying q (fst B N)).ι ≫ fst B N =
      SSet.const ((fibre q _).ι.app _ b) := by
  simp [emptyFamily, SectionKan.fibreFstCompIso]

/-- The objects over the empty family are those of `N`. -/
theorem isEquivalence_emptyFamily (hq : IsDeltaMonoidal 1 q) (N : SSet.{u}) [Quasicategory N] :
    IsEquivalence (emptyFamily b N) := by
  have h := LeftTensored.isEquivalence_snd_fibre_zero hq N
  obtain ⟨_, _, -⟩ := id h
  refine IsEquivalence.comp (h.of_comp_right ?_) (isEquivalence_of_isIso _)
  rw [lift_snd]
  exact isEquivalence_of_isIso _

/-- In the trivial action every object acts by the identity functor. -/
theorem isActionFunctor_snd (hq : IsDeltaMonoidal 1 q) (N : SSet.{u}) [Quasicategory N] :
    IsActionFunctor q (fst B N) (snd _ _) := by
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq.isCoCartesianFibration
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq.isCoCartesianFibration
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  refine ⟨_, _, hF.prodRight N, hD.prodRight N, ?_⟩
  let e := SectionKan.fibreFstCompIso q N (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  obtain ⟨-, -, G, h, -⟩ := LeftTensored.isEquivalence_snd_fibre_zero hq N
  have hG : AreNaturallyEquivalent (𝟙 _) (e.hom ≫ snd _ _ ≫ G ≫ e.inv) := by
    simpa using (h.comp_left e.hom).comp_right e.inv
  refine (congrArg (AreNaturallyEquivalent _) (lift_snd _ _)).mpr ?_
  have := (SectionKan.isCoCartesianFibration_fst_comp (N := N) hq.isCoCartesianFibration).1
  have := quasicategory_fibre (fst B N ≫ q) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  have hF' := hG.comp_left ((SectionKan.fibreFstCompIso q N _).hom ≫ F ▷ N ≫ e.inv)
  have hD' := hG.comp_left ((SectionKan.fibreFstCompIso q N _).hom ≫ D ▷ N ≫ e.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerRight_snd_assoc, Category.comp_id]
    at hF' hD'
  exact hD'.trans hF'.symm

/-! ### The trivial action on a module -/

variable (hq : IsDeltaMonoidal 1 q) (hr : IsLeftTensored (reversedMonoidal p) r)

/-- **The trivial action on a module.**  `B` acts on the infinity-category `M`, on which `A` acts
from the right, by leaving every object as it is. -/
def trivialOnModule : ActionOnModule q p r where
  total := B ⊗ M
  toLeft := fst B M
  toRight := snd B M ≫ r
  isLeftTensored := by
    have := hr.isIsofibration.1
    exact isLeftTensored_fst hq M
  isRightTensored := by
    have := (isLeftTensored_id hq).isIsofibration.1
    exact isLeftTensored_snd hr B
  isInvertibleEdge_toRight e he := by
    have := hr.isIsofibration.1
    have := hr.isIsofibration.2.1
    exact (isInvertibleEdge_iff_edge _).2 (LocalizationExistence.isInvertibleEdge_app r
      (isCoCartesianEdge_components hq.isCoCartesianFibration he).2)
  isInvertibleEdge_toLeft e he := by
    have := (isLeftTensored_id hq).isIsofibration.1
    exact (isInvertibleEdge_iff_edge _).2 (isCoCartesianEdge_components (q := r ≫ p) (N := B)
      (e := (e.2, e.1)) (RightTensored.isCoCartesianFibration hr) (IsCoCartesianEdge.of_isPullback
        (t := (β_ M B).hom) (g := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) he)).2
  underlying := emptyFamily b M
  underlying_toRight := by
    rw [← Category.assoc (Subcomplex.ι _), ← Category.assoc, emptyFamily_ι_snd, Category.id_comp]
  isEquivalence_underlying := by
    have := hr.isIsofibration.1
    exact isEquivalence_emptyFamily b hq M

/-! ### Actions induced by the trivial action -/

variable {S T : SSet.{u}} {l : N ⟶ A}

variable (B r l) in
/-- The bar construction of the trivial action. -/
def barIso : pullback (snd B M ≫ r) l ≅ B ⊗ pullback r l where
  hom := lift (pullback.fst _ _ ≫ fst B M) (pullback.lift (pullback.fst _ _ ≫ snd B M)
    (pullback.snd _ _) (by rw [Category.assoc, pullback.condition]))
  inv := pullback.lift (B ◁ pullback.fst r l) (snd _ _ ≫ pullback.snd r l)
    (by rw [whiskerLeft_snd_assoc, Category.assoc, pullback.condition])
  hom_inv_id := by
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
      simp [pullback.lift_fst, pullback.lift_snd]
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (pullback.hom_ext ?_ ?_) <;>
      simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]

theorem barIso_inv_fst : (barIso B r l).inv ≫ pullback.fst _ _ ≫ fst B M = fst B _ := by
  simp [barIso, pullback.lift_fst_assoc]

/-- An action induced by the trivial action has a section. -/
theorem exists_section_of_isInducedModuleAction {P : pullback r l ⟶ T} {t : S ⟶ B}
    (h : IsInducedModuleAction (trivialOnModule b hq hr) P t) (x : (pullback r l : SSet.{u}) _⦋0⦌) :
    ∃ s : B ⟶ S, s ≫ t = 𝟙 B := by
  obtain ⟨-, Q, hQ, -⟩ := h
  change pullback (snd B M ≫ r) l ⟶ S at Q
  have h : Q ≫ t = pullback.fst (snd B M ≫ r) l ≫ fst B M := hQ.1
  exact ⟨lift (𝟙 B) (SSet.const x) ≫ (barIso B r l).inv ≫ Q, by
    rw [Category.assoc, Category.assoc, h, barIso_inv_fst, lift_fst]⟩

/-- **The trivial action is induced by the trivial action**, along every functor. -/
theorem isInducedModuleAction_fst [Quasicategory N] [Quasicategory T] (P : pullback r l ⟶ T) :
    IsInducedModuleAction (trivialOnModule b hq hr) P (fst B T) := by
  have hpull : Quasicategory (pullback r l : SSet.{u}) :=
    have : InnerFibration (pullback.snd r l) :=
      ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback r l) hr.isIsofibration.2.2.1.mem⟩
    quasicategory_of_innerFibration (pullback.snd r l)
  let Q : pullback (snd B M ≫ r) l ⟶ B ⊗ T := (barIso B r l).hom ≫ B ◁ P
  have h₁ : Q ≫ fst B T = pullback.fst (snd B M ≫ r) l ≫ fst B M := by
    simp [Q, barIso]
  have h₂ : IsLinearFunctor q (pullback.fst (snd B M ≫ r) l ≫ fst B M) (fst B T) Q := by
    refine ⟨h₁, fun e he => ?_⟩
    have h := isCoCartesianEdge_components (N := pullback r l) (e := (barIso B r l).hom.app _ e)
      hq.isCoCartesianFibration (IsCoCartesianEdge.of_isPullback
        (t := (barIso B r l).inv) (g := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by
          rw [Category.assoc, reassoc_of% barIso_inv_fst (B := B) (r := r) (l := l),
            Category.comp_id]⟩) (by rwa [← NatTrans.comp_app_apply, Iso.hom_inv_id]))
    exact SectionKan.isCoCartesianEdge_fst_comp h.1 (LocalizationExistence.isInvertibleEdge_app P h.2)
  refine ⟨isLeftTensored_fst hq T, Q, h₂, emptyFamily b T, isEquivalence_emptyFamily b hq T, ?_⟩
  have h₃ : (trivialOnModule b hq hr).barUnderlying l ≫ h₂.underlying = P ≫ emptyFamily b T := by
    refine (cancel_mono (tensoredUnderlying q (fst B T)).ι).1 ?_
    let m : pullback r l ⟶ pullback (snd B M ≫ r) l :=
      pullback.map r l (snd B M ≫ r) l (emptyFamily b M ≫ (tensoredUnderlying q (fst B M)).ι) (𝟙 N)
        (𝟙 A) ((Category.comp_id r).trans (trivialOnModule b hq hr).underlying_toRight.symm)
        (by rw [Category.comp_id, Category.id_comp])
    have hm₁ : m ≫ pullback.fst (snd B M ≫ r) l = pullback.fst r l ≫ emptyFamily b M ≫
        (tensoredUnderlying q (fst B M)).ι := pullback.lift_fst _ _ _
    have hm₂ : m ≫ pullback.snd (snd B M ≫ r) l = pullback.snd r l :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hm : m ≫ (barIso B r l).hom = lift (SSet.const ((fibre q _).ι.app _ b)) (𝟙 _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (pullback.hom_ext ?_ ?_)
      · simp [barIso, reassoc_of% hm₁, emptyFamily_ι_fst]
      · simp [barIso, reassoc_of% hm₁, emptyFamily_ι_snd, pullback.lift_fst]
      · simp [barIso, hm₂, pullback.lift_snd]
    change m ≫ Q = (P ≫ emptyFamily b T) ≫ (tensoredUnderlying q (fst B T)).ι
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [Q, reassoc_of% hm, emptyFamily_ι_fst]
    · simp [Q, reassoc_of% hm, emptyFamily_ι_snd]
  exact (congrArg (AreNaturallyEquivalent · _) h₃).mpr (areNaturallyEquivalent_refl _)

end ComplementaryLemmas.TrivialAction
