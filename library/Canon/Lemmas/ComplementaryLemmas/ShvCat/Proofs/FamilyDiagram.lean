import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ClassifyingAlgebra
import Canon.Lemmas.ComplementaryLemmas.ShvCat.Proofs.FamilyOperations

/-!
# A family of presentably symmetric monoidal infinity-categories as a diagram of presentable ones

A family of presentably symmetric monoidal infinity-categories over a quasicategory `K` is
classified by a diagram of infinity-categories on the product of `K` with the pointed finite sets.
If base change between its members preserves colimits, then this diagram comes from the operad of
presentable infinity-categories, with coCartesian edges over the inert maps.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Remark 4.8.1.9.

## Main results

* `ComplementaryLemmas.FamilyAlgebras.exists_familyDiagram`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.LocalizationExistence CobordismGeneral.Localisation

noncomputable section

namespace ComplementaryLemmas.FamilyAlgebras

variable {X K : SSet.{u}} {q : X ⟶ K ⊗ NFin.{u}} [Quasicategory K] {hq : IsCoCartesianFamily q}

/-- **A family of presentably symmetric monoidal infinity-categories is classified by a diagram in
the operad of presentable ones**, if base change between its members preserves colimits. -/
theorem exists_familyDiagram
    (hC : ∀ s, (familyMember hq s).IsPresentablySymmetricMonoidal.{w})
    (hT : ∀ {s t : K _⦋0⦌} (f : Edge s t),
      ∃ T, IsAssociatedFunctor q (pairEdge f (Edge.id (NFin.pt.{u} 1))) T ∧
        SSet.PreservesSmallColimits.{w}
          (memberMap q (x := (s, NFin.pt 1)) (y := (t, NFin.pt 1)) T)) :
    ∃ (d : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ NFin.{u}) ⟶ PrLTensor.{w, u})
      (c : catElements (d ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) ⟶ X),
      IsClassifyingEquivalence (d ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) q c ∧
      d ≫ PrLTensor.proj = SSet.uliftFunctor.map (snd K NFin.{u}) ≫ NFin.ofULift ∧
      ∀ (s : K _⦋0⦌) {v v' : NFin.{u} _⦋0⦌} (a : Edge v v'), NFin.IsInertEdge a.edge →
        IsCoCartesianEdge PrLTensor.proj.{w, u}
          (d.app _ (liftedEdge (pairEdge (Edge.id s) a)).edge) := by
  have := quasicategory_tensor_NFin K
  have := Straightening.quasicategory_catInfty.{u}
  have hq' := hq.1
  have := hq'.1
  have hc := fun s => (hq.2 s).isCoCartesianFibration
  have := fun s => (hc s).1
  have : ∀ s v, Quasicategory (fibre (familyFibreProj q s) v : SSet.{u}) :=
    fun _ _ => quasicategory_fibre _ _
  have : ∀ v : CatInfty.{u} _⦋0⦌, Quasicategory (CatInfty.obj v).obj := fun v =>
    (CatInfty.obj v).property
  choose G hG hE' using fun s => (hq.2 s).segal
  have hE : ∀ s n, IsEquivalence (piSSetLift (G s n)) := fun s n =>
    isEquivalence_piSSetLift_of_pi_lift (hE' s n)
  obtain ⟨F₀, f₀, hF₀, α, hα, hnat⟩ := hq'.exists_classifyingDiagram
  let L : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ NFin.{u})
  let card : NFin.{u} _⦋0⦌ → ℕ := fun v => (nerveEquiv v).card
  have hpt : ∀ v : NFin.{u} _⦋0⦌, v = NFin.pt (card v) :=
    fun v => (nerveEquiv.symm_apply_apply v).symm
  let P : K _⦋0⦌ → ℕ → CatObj.{u} := fun s n => CatFamily.productObj
    (PresentableFamily.toCatFamily ((familyMember hq s).powerFamily (hC s) n))
  have : ∀ s n, Quasicategory (P s n).carrier := fun s n => (hE s n).2.1
  let E' : ∀ s v, (fibre (familyFibreProj q s) v : SSet.{u}) ⟶ (P s (card v)).carrier :=
    fun s v => eqToHom (congrArg (fun v => (fibre (familyFibreProj q s) v : SSet.{u})) (hpt v)) ≫
      piSSetLift (G s (card v))
  have hE'' : ∀ s n, E' s (NFin.pt n) = piSSetLift (G s n) := fun s n =>
    Category.id_comp (piSSetLift (G s n))
  let ψ : ∀ k : L _⦋0⦌, (CatInfty.obj (F₀.app _ k)).obj ⟶ (P k.down.1 (card k.down.2)).carrier :=
    fun k => α k.down ≫ (memberFibreIso q k.down).inv ≫ E' k.down.1 k.down.2
  have hψ : ∀ k, IsEquivalence (ψ k) := fun ⟨s, v⟩ => by
    obtain ⟨n, rfl⟩ : ∃ n, v = NFin.pt n := ⟨_, hpt v⟩
    refine (hα _).comp ((isEquivalence_of_isIso _).comp ?_)
    change IsEquivalence (E' s (NFin.pt n))
    rw [hE'']
    exact hE s n
  have hedge : ∀ {s t : K _⦋0⦌} {n m : ℕ}
      (e : Edge (X := L) (ULift.up (s, NFin.pt.{u} n)) (ULift.up (t, NFin.pt m))),
      ∃ (f : Edge s t) (g : FinPtd.of.{u} n ⟶ FinPtd.of m),
        e = liftedEdge (pairEdge f (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m))) := by
    intro s t n m e
    let f : Edge s t := Edge.mk e.edge.down.1
      (congrArg (fun k : L _⦋0⦌ => k.down.1) e.src_eq)
      (congrArg (fun k : L _⦋0⦌ => k.down.1) e.tgt_eq)
    let a : Edge (NFin.pt.{u} n) (NFin.pt m) := Edge.mk e.edge.down.2
      (congrArg (fun k : L _⦋0⦌ => k.down.2) e.src_eq)
      (congrArg (fun k : L _⦋0⦌ => k.down.2) e.tgt_eq)
    refine ⟨f, nerve.homEquiv a, Edge.ext ?_⟩
    exact (congrArg (fun z : Edge (NFin.pt.{u} n) (NFin.pt m) =>
      (liftedEdge (pairEdge f z)).edge) (nerve.homEquiv.symm_apply_apply a)).symm
  have hmk : ∀ {s t : K _⦋0⦌} (f : Edge s t) {n m : ℕ} (g : FinPtd.of.{u} n ⟶ FinPtd.of m),
      (SSet.uliftFunctor.{u + 1, u}.map (snd K NFin.{u}) ≫ NFin.ofULift).app (op ⦋1⦌)
        (liftedEdge (pairEdge f (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m)))).edge =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} n ⟶ FinPtd.of m from g) := by
    intro s t f n m g
    refine ComposableArrows.ext₁ rfl rfl ?_
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hψ' : ∀ s n, ψ (ULift.up (s, NFin.pt n)) =
      α (s, NFin.pt n) ≫ (memberFibreIso q (s, NFin.pt n)).inv ≫ piSSetLift (G s n) := fun s n =>
    congrArg (fun z => α (s, NFin.pt n) ≫ (memberFibreIso q (s, NFin.pt n)).inv ≫ z) (hE'' s n)
  have hiso : ∀ {A B B' C C' D : SSet.{u}} (a : A ⟶ B) (i : B' ≅ B) (F : B ⟶ C) (i' : C' ≅ C)
      (E : C' ⟶ D), (a ≫ F) ≫ i'.inv ≫ E = (a ≫ i.inv) ≫ (i.hom ≫ F ≫ i'.inv) ≫ E := by
    intros
    simp
  have key : ∀ {s t : K _⦋0⦌} (f : Edge s t) {n m : ℕ} (g : FinPtd.of.{u} n ⟶ FinPtd.of m)
      (F : (fibre q (s, NFin.pt n) : SSet.{u}) ⟶ (fibre q (t, NFin.pt m) : SSet.{u})),
      IsAssociatedFunctor q (pairEdge f (nerve.edgeMk g)) F →
      ∀ o : PresentableFamily.toCatFamily ((familyMember hq s).powerFamily (hC s) n) ⟶
          PresentableFamily.toCatFamily ((familyMember hq t).powerFamily (hC t) m),
        AreNaturallyEquivalent
          (memberMap q (x := (s, NFin.pt n)) (y := (t, NFin.pt m)) F ≫ piSSetLift (G t m))
          (piSSetLift (G s n) ≫ CatFamily.productHom o) →
        AreNaturallyEquivalent ((CatInfty.functor ((liftedEdge (pairEdge f (nerve.edgeMk g :
          Edge (NFin.pt.{u} n) (NFin.pt m)))).map F₀)).hom ≫ ψ (ULift.up (t, NFin.pt m)))
          (ψ (ULift.up (s, NFin.pt n)) ≫ CatFamily.productHom o) := by
    intro s t f n m g F hF o hFo
    have : Quasicategory (fibre q (t, NFin.pt m) : SSet.{u}) := quasicategory_fibre q _
    have h₁ := (areNaturallyEquivalent_of_natEquiv (hnat _ _ _ F hF)).symm.comp_right
      ((memberFibreIso q (t, NFin.pt m)).inv ≫ piSSetLift (G t m))
    have h₂ := hFo.comp_left (α (s, NFin.pt n) ≫ (memberFibreIso q (s, NFin.pt n)).inv)
    refine (congrArg₂ (fun a b => AreNaturallyEquivalent ((CatInfty.functor ((liftedEdge
      (pairEdge f (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m)))).map F₀)).hom ≫ a)
        (b ≫ CatFamily.productHom o)) (hψ' t m) (hψ' s n)).mpr ?_
    exact h₁.trans ((congrArg (fun z => AreNaturallyEquivalent z _)
      (hiso _ (memberFibreIso q (s, NFin.pt n)) F (memberFibreIso q (t, NFin.pt m)) _)).mpr h₂)
  obtain ⟨d, hd, -, hdF, hdc⟩ := PrLTensor.exists_lift_of_equivalences F₀
    (SSet.uliftFunctor.{u + 1, u}.map (snd K NFin.{u}) ≫ NFin.ofULift)
    (fun k : L _⦋0⦌ => (familyMember hq k.down.1).powerFamily (hC k.down.1) (card k.down.2))
    (fun k => ComposableArrows.ext₀ rfl) ψ hψ (fun {k l} e => by
      obtain ⟨s, v⟩ := k
      obtain ⟨t, v'⟩ := l
      obtain ⟨n, rfl⟩ : ∃ n, v = NFin.pt n := ⟨_, hpt v⟩
      obtain ⟨m, rfl⟩ : ∃ m, v' = NFin.pt m := ⟨_, hpt v'⟩
      obtain ⟨f, g, rfl⟩ := hedge e
      obtain ⟨T, hTf, hTc⟩ := hT f
      obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
        (pairEdge f (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m)))
      obtain ⟨o, rfl, hom, hFo⟩ := exists_isMultilinear_memberMap hC hG hE f hTf hTc g hF
      exact ⟨o, hom, hmk f _, key f _ F hF o hFo⟩)
  obtain ⟨g, hg⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hdF.symm
  refine ⟨d, g ≫ f₀, ⟨hF₀.1, CatTransfer.isEquivalenceOver_comp
    (isCoCartesianFibration_catElementsProj _) hF₀.1 hg hF₀.2⟩, hd, fun s v v' a ha => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, v = NFin.pt n := ⟨_, hpt v⟩
  obtain ⟨m, rfl⟩ : ∃ m, v' = NFin.pt m := ⟨_, hpt v'⟩
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective (C := FinPtd.{u}) (x := FinPtd.of.{u} n)
    (y := FinPtd.of.{u} m) a
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
    (pairEdge (Edge.id s) (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m)))
  obtain ⟨o, ho, rfl, hFo⟩ :=
    SymmetricMonoidalInfinityCategory.exists_universal_of_inert (C := familyMember hq s)
      (hG s) (hC s) g _ (isAssociatedFunctor_memberMap s _ hF) ha
  exact hdc _ o ho (hmk _ _) (key _ _ F hF o.1 hFo)

end ComplementaryLemmas.FamilyAlgebras
