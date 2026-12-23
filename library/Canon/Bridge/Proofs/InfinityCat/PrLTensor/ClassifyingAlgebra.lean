import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ProductLift
import Canon.Bridge.Proofs.InfinityCat.Rigid.DiagramMonoidal
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Presentably symmetric monoidal infinity-categories are algebras in presentable ones

A presentably symmetric monoidal infinity-category is classified by a diagram on pointed finite
sets.  Rewritten with products of copies of its underlying infinity-category as values this is a
diagram of operators, and so comes from a section of the operad of presentable
infinity-categories that takes inert maps to coCartesian edges: a commutative algebra, whose
diagram classifies the given symmetric monoidal infinity-category.

See more: Lurie, *Higher algebra*, Propositions 2.4.1.5 and 4.8.1.15, Remark 4.8.1.9.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_classifyingDiagram`.
* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_classifyingAlgebra`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- The lift of pointed finite sets to the next universe has an inverse. -/
theorem NFin.exists_inv_ofULift :
    ∃ j : NFin.{u + 1} ⟶ SSet.uliftFunctor.{u + 1, u}.obj NFin.{u},
      j ≫ NFin.ofULift = 𝟙 _ ∧ NFin.ofULift ≫ j = 𝟙 _ := by
  refine ⟨{ app := fun d => ↾fun x =>
              ⟨(x : (nerve FinPtd.{u + 1}).obj d) ⋙ FinPtd.changeUniverse⟩
            naturality := fun _ _ _ => rfl }, ?_, ?_⟩
  · ext d x
    rfl
  · ext d x
    rfl

/-- A map over the base that preserves coCartesian edges commutes with transports. -/
theorem natEquiv_fibreMap_comp_associated {S X Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {f : X ⟶ Y} (hf : f ≫ q = p)
    (hpres : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (f.app _ a)) {s t : S _⦋0⦌}
    (a : Edge s t) {F : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hF : IsAssociatedFunctor p a F) {P : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hP : IsAssociatedFunctor q a P) :
    NatEquiv (fibreMap f hf s ≫ P) (F ≫ fibreMap f hf t) := by
  have := hp.1
  have := quasicategory_fibre p s
  obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF
  refine Straightening.natEquiv_comp_of_transformation hq hP (h := h ≫ f) ⟨?_, fun x => ?_⟩ ?_ ?_
  · rw [Category.assoc, hf, hh]
  · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hpres _ (hc x))
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  · rw [reassoc_of% h₀, fibreMap, Subcomplex.lift_ι]
  · rw [reassoc_of% h₁, Category.assoc, fibreMap, Subcomplex.lift_ι]

/-- **The diagram that classifies a coCartesian fibration gives its transports.** -/
theorem IsCoCartesianFibration.exists_classifyingDiagram {X S : SSet.{u}} [Quasicategory S]
    {p : X ⟶ S} (hp : IsCoCartesianFibration p) :
    ∃ (F₀ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}) (f : catElements F₀ ⟶ X),
      IsClassifyingEquivalence F₀ p f ∧
      ∃ α : ∀ s : S _⦋0⦌, (CatInfty.obj (F₀.app _ (ULift.up s))).obj ⟶ (fibre p s : SSet.{u}),
        (∀ s, IsEquivalence (α s)) ∧
        ∀ (s t : S _⦋0⦌) (a : Edge s t) (P : (fibre p s : SSet.{u}) ⟶ fibre p t),
          IsAssociatedFunctor p a P →
            NatEquiv (α s ≫ P) ((CatInfty.functor ((liftedEdge a).map F₀)).hom ≫ α t) := by
  obtain ⟨F₀, f, hF₀⟩ := exists_isClassifyingEquivalence hp
  have hE := isCoCartesianFibration_catElementsProj F₀
  obtain ⟨hf, hpres, -⟩ := CatTransfer.exists_inverse_preserving hE hp hF₀.2
  have := hE.1
  have := hp.1
  refine ⟨F₀, f, hF₀, fun s => elements.fibreInclusion CatObj.forget F₀ s ≫ fibreMap f hf s,
    fun s => (isEquivalence_fibreInclusion F₀ s).comp (hF₀.2.isEquivalence_fibreMap s),
    fun s t a P hP => ?_⟩
  have : Quasicategory (elements.value CatObj.forget F₀ s) :=
    (isEquivalence_fibreInclusion F₀ s).1
  have : Quasicategory (fibre (catElements.proj F₀) t : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F, hF⟩ := hE.exists_isAssociatedFunctor a
  have h₁ := natEquiv_comp_left (elements.fibreInclusion CatObj.forget F₀ s)
    (natEquiv_fibreMap_comp_associated hE hp hf hpres a hF hP)
  have h₂ := natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent
    (areNaturallyEquivalent_fibreInclusion_comp_associated F₀ a F hF)) (fibreMap f hf t)
  exact natEquiv_trans h₁ h₂

namespace SymmetricMonoidalInfinityCategory

variable (A : SymmetricMonoidalInfinityCategory.{u})

/-- **A presentably symmetric monoidal infinity-category is classified by a commutative algebra
among presentable infinity-categories.** -/
theorem exists_classifyingAlgebra (hA : A.IsPresentablySymmetricMonoidal.{w}) :
    ∃ (B : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
      (c : catElements (PrLTensor.algebraDiagram B) ⟶ A.total),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) A.proj c := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨F₀, f, hF₀, α, hα, hnat⟩ :=
    A.isSymmetricMonoidal.isCoCartesianFibration.exists_classifyingDiagram
  obtain ⟨s, hs, -, hinert, hsF⟩ := A.exists_operators_section hA F₀ α hα hnat
  obtain ⟨t, ht, htc, htF, -⟩ := PrLTensor.exists_lift_productOperators s
  obtain ⟨j, hj, hj'⟩ := NFin.exists_inv_ofULift.{u}
  rw [hs] at ht
  let F : NFin.{u + 1} ⟶ PrLTensor.{w, u} := j ≫ t
  have hFp : F ≫ PrLTensor.proj = 𝟙 _ := by rw [Category.assoc, ht, hj]
  have hF : IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} F := by
    refine ⟨hFp, fun e he => ⟨?_, ?_⟩⟩
    · rw [← NatTrans.comp_app_apply, hFp]
      exact he.1
    · refine htc _ (hinert _ ?_)
      exact (congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) hj).mpr he.1
  let B : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨homVertexEquiv NFin.{u + 1} _ F,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv NFin.{u + 1} _) hFp),
      (vertex_mem_fullSubcomplex_iff _).2 (by
        change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
        rw [Equiv.symm_apply_apply]
        exact hF)⟩
  have hB : PrLTensor.algebraDiagram B = t ≫ PrLTensor.inclusion ≫ CatInftyTimes.product := by
    change NFin.ofULift ≫ algebraSection _ B ≫ _ = _
    rw [show algebraSection PrLTensor.proj.{w, u} B = F from
      (homVertexEquiv _ _).symm_apply_apply _]
    simp only [F, Category.assoc, reassoc_of% hj']
  have hd : AreNaturallyEquivalent (PrLTensor.algebraDiagram B) F₀ :=
    hB ▸ htF.trans (areNaturallyEquivalent_of_natEquiv hsF)
  obtain ⟨g, hg⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hd.symm
  exact ⟨B, g ≫ f, hF₀.1,
    CatTransfer.isEquivalenceOver_comp (isCoCartesianFibration_catElementsProj _) hF₀.1 hg
      hF₀.2⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
