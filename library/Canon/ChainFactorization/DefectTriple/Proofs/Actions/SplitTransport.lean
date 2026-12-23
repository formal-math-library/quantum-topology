/-
Modules in two variables as sections on split families of the power along single cubes.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ActionTransport
import Canon.Lemmas.ChainFactorization.Powers.Currying
import Canon.Lemmas.ChainFactorization.Powers.FullCurrying
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.PairTransport
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.SplitKeeping

/-!
# Modules in two variables as sections on split families

By restriction to split families and single cubes and by currying, the functors of two variables on
the colours of left modules and the little cubes are the sections on split families of the power
along the single cubes that keep coCartesian morphisms; the same holds for the algebra colours,
and the functors on the little cubes are the fibre of this power over one point.  The restrictions
to the algebra colours and to the module colour correspond (Lurie, *Higher algebra*, 2.2.4.9 and
4.2.1.13).

## Main results

* `FieldTheoryResults.DefectTriple.exists_bitensorCurrying`: functors of two variables as sections.
* `FieldTheoryResults.DefectTriple.exists_tensorCurrying`: functors of one variable as the fibre.
* `FieldTheoryResults.DefectTriple.exists_splitTransport`: the three comparisons, their values and their
  compatibility.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {E₁ : E.Subcomplex}

/-- The power along `E₁` on the diagrams that send coCartesian edges to coCartesian edges. -/
private abbrev partPowers (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (E₁ : E.Subcomplex) :
    (powers q (smashPairing (E₁.ι ≫ p))).Subcomplex :=
  markedPowers q (smashPairing (E₁.ι ≫ p))
    {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1}

/-- Its map to pointed finite sets. -/
private abbrev partPowers.proj (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (E₁ : E.Subcomplex) :
    (partPowers p q E₁ : SSet.{u}) ⟶ NFin.{u} :=
  markedPowers.proj q (smashPairing (E₁.ι ≫ p))
    {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1}

/-- The smash product with one point does nothing. -/
private theorem lift_const_smashPairing (r : E ⟶ NFin.{u}) :
    lift (𝟙 E) (SSet.const (NFin.pt 1)) ≫ smashPairing r = r := by
  have h : moduleInclusion E ≫ smashProj moduleEnvelope r = r := by
    have e : restrictToModuleColour r (𝟙 NFin.{u}) = restrictToModuleColour r (𝟙 NFin.{u}) := rfl
    delta restrictToModuleColour at e
    generalize_proofs at e
    first
      | assumption
      | exact Eq.symm (by assumption)
  have hz : moduleEnvelope.{u}.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{u}) =
      NFin.pt 1 := ComposableArrows.ext₀ rfl
  refine Eq.trans ?_ h
  rw [← hz]
  ext d t
  rfl

section Currying

variable (σE : E ⟶ (E₁ : SSet.{u})) (H : E ⊗ Δ[1] ⟶ E)
  (H₁ : (E₁ : SSet.{u}) ⊗ Δ[1] ⟶ E₁)

/-- **Functors of two variables are sections of the power.**  Let `r` be a coreflection of `J`
onto `J₁` with coCartesian counits and let `E` split towards `E₁`. -/
theorem exists_bitensorCurrying (hq : IsCoCartesianFibration q) (hp : InnerFibration p)
    {J J₁ : Type u} [Category.{0} J] [Category.{0} J₁] (G : J ⥤ FinPtd.{u}) (i : J₁ ⥤ J)
    [Mono (nerveMap i)] (r : J ⥤ J₁) (ε : r ⋙ i ⟶ 𝟭 J) (ε₁ : i ⋙ r ⟶ 𝟭 J₁)
    (hε₁ : ∀ X, i.map (ε₁.app X) = ε.app (i.obj X))
    (hεI : ∀ X, IsCoCartesianEdge (nerveMap G) (ComposableArrows.mk₁ (ε.app X)))
    (hrI : ∀ {a b : J} (f : a ⟶ b), IsCoCartesianEdge (nerveMap G) (ComposableArrows.mk₁ f) →
      IsCoCartesianEdge (nerveMap G) (ComposableArrows.mk₁ (i.map (r.map f))))
    (hH₁ : H₁ ≫ E₁.ι = E₁.ι ▷ Δ[1] ≫ H) (hσ : ι₀ ≫ H = σE ≫ E₁.ι) (hH : ι₁ ≫ H = 𝟙 E)
    (hHc : ∀ x : E _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hσc : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p (σE.app _ e).1)
    {v : nerve J₁ ⟶ NFin.{u}} (hv : nerveMap i ≫ nerveMap G = v)
    {P : Set (((ihom (nerve J₁)).obj (partPowers p q E₁ : SSet.{u})) _⦋0⦌)}
    (hP : ∀ s, s ∈ P ↔ ∀ (a b : J₁) (f : a ⟶ b),
      IsCoCartesianEdge (nerveMap G) (ComposableArrows.mk₁ (i.map f)) →
        IsCoCartesianEdge (partPowers.proj p q E₁)
          (((homVertexEquiv (nerve J₁) _).symm s).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    ∃ t : (FunBitensor (nerveMap G) p q : SSet.{u}) ⟶
        (fullSections (partPowers.proj p q E₁) v P : SSet.{u}),
      powerVariables (nerve J₁) (E₁ : SSet.{u}) _ ≫
          (E₁ : SSet.{u}) ◁ (uncurry (t ≫ Subfunctor.ι _) ≫ (partPowers p q E₁).ι) ≫
            powers.eval q _ =
        (nerveMap i ⊗ₘ E₁.ι) ▷ _ ≫ uncurry (FunBitensor (nerveMap G) p q).ι ∧
        IsEquivalence t := by
  subst hv
  let I : ∀ {a b : J}, (a ⟶ b) → Prop := fun f =>
    IsCoCartesianEdge (nerveMap G) (ComposableArrows.mk₁ f)
  let N : Set ((nerve J₁) _⦋1⦌) :=
    {e | IsCoCartesianEdge (nerveMap G) ((nerveMap i).app _ e)}
  let M : Set ((E₁ : SSet.{u}) _⦋1⦌) := {e | IsCoCartesianEdge p e.1}
  obtain ⟨φ, hφ, hφi⟩ := exists_fullCurrying_isIso (c := nerveMap i ≫ nerveMap G)
    (β := smashPairing (E₁.ι ≫ p)) (N := N) (M := M) hq
    (fun x => by
      show IsCoCartesianEdge (nerveMap G) _
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ (p := nerveMap G) (innerFibration_nerveMap _) _)
    (fun o => by
      show IsCoCartesianEdge p ((E₁.ι).app _ ((E₁ : SSet.{u}).σ 0 o))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hp _)
  obtain ⟨t, ht, hte⟩ := exists_pairTransport hq (nerveMap G) I i r ε ε₁ hε₁ hεI hrI σE H H₁
    hH₁ hσ hH hHc hσc
  have e₀ : FunBitensor (nerveMap G) p q = fullSections q (smashProj (nerveMap G) p)
      {x | ∀ (a b : J) (f : a ⟶ b) (e' : E _⦋1⦌), I f → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (((homVertexEquiv (nerve J ⊗ E) V).symm x).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f, e'))} := by
    show fullSections q _ _ = _
    congr 1
    ext x
    refine ⟨fun h a b f e' => h _ e', fun h e e' => ?_⟩
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact h a b f e'
  have e₁ : pairSections q (smashPairing (E₁.ι ≫ p)) M (nerveMap i ≫ nerveMap G) N =
      fullSections q ((nerveMap i ⊗ₘ E₁.ι) ≫ smashProj (nerveMap G) p)
        {x | ∀ (a b : J₁) (f : a ⟶ b) (e' : (E₁ : SSet.{u}) _⦋1⦌), I (i.map f) →
          IsCoCartesianEdge p e'.1 →
          IsCoCartesianEdge q (((homVertexEquiv (nerve J₁ ⊗ (E₁ : SSet.{u})) V).symm x).app
            (op ⦋1⦌) (ComposableArrows.mk₁ f, e'))} := by
    show fullSections q _ _ = _
    rw [curriedBase_smashPairing, show smashProj (nerveMap i ≫ nerveMap G) (E₁.ι ≫ p) =
      (nerveMap i ⊗ₘ E₁.ι) ≫ smashProj (nerveMap G) p by
        ext d t; rfl]
    congr 1
    ext x
    refine ⟨fun h a b f e' hf he' => h _ ((congrArg (IsCoCartesianEdge (nerveMap G))
      (nerveMap_app_mk₁ i f)).mpr hf) e' he', fun h e he e' he' => ?_⟩
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact h a b f e' ((congrArg (IsCoCartesianEdge (nerveMap G)) (nerveMap_app_mk₁ i f)).mp he) he'
  have e₂ : curriedSections q (smashPairing (E₁.ι ≫ p)) M (nerveMap i ≫ nerveMap G) N =
      fullSections (partPowers.proj p q E₁) (nerveMap i ≫ nerveMap G) P := by
    show fullSections _ _ _ = _
    congr 1
    ext s
    refine Iff.trans ⟨fun h a b f hf => h _ ((congrArg (IsCoCartesianEdge (nerveMap G))
      (nerveMap_app_mk₁ i f)).mpr hf), fun h e he => ?_⟩ (hP s).symm
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact h a b f ((congrArg (IsCoCartesianEdge (nerveMap G)) (nerveMap_app_mk₁ i f)).mp he)
  have key : ∀ (A : ((ihom (nerve J ⊗ E)).obj V).Subcomplex)
      (B : ((ihom (nerve J₁ ⊗ (E₁ : SSet.{u}))).obj V).Subcomplex)
      (C : ((ihom (nerve J₁)).obj (partPowers p q E₁ : SSet.{u})).Subcomplex)
      (t : (A : SSet.{u}) ⟶ B) (φ : (B : SSet.{u}) ⟶ C),
      t ≫ B.ι = A.ι ≫ (MonoidalClosed.pre (nerveMap i ⊗ₘ E₁.ι)).app V →
      powerVariables (nerve J₁) (E₁ : SSet.{u}) _ ≫
          (E₁ : SSet.{u}) ◁ (uncurry (φ ≫ C.ι) ≫ (partPowers p q E₁).ι) ≫
            powers.eval q _ = uncurry B.ι →
      powerVariables (nerve J₁) (E₁ : SSet.{u}) _ ≫
          (E₁ : SSet.{u}) ◁ (uncurry ((t ≫ φ) ≫ C.ι) ≫ (partPowers p q E₁).ι) ≫
            powers.eval q _ = (nerveMap i ⊗ₘ E₁.ι) ▷ _ ≫ uncurry A.ι := by
    intro A B C t φ ht hφ
    rw [← SectionKan.uncurry_pre, ← ht, uncurry_natural_left t B.ι, ← hφ, Category.assoc,
      uncurry_natural_left]
    ext d x
    rfl
  revert φ t
  rw [e₁, e₂, ← e₀]
  intro φ hφ _ t ht hte
  have := hq.1
  have := SectionKan.quasicategory_fullSections q ((nerveMap i ⊗ₘ E₁.ι) ≫ smashProj (nerveMap G) p)
    {x | ∀ (a b : J₁) (f : a ⟶ b) (e' : (E₁ : SSet.{u}) _⦋1⦌), I (i.map f) →
      IsCoCartesianEdge p e'.1 →
      IsCoCartesianEdge q (((homVertexEquiv (nerve J₁ ⊗ (E₁ : SSet.{u})) V).symm x).app
        (op ⦋1⦌) (ComposableArrows.mk₁ f, e'))}
  exact ⟨t ≫ φ, key _ _ _ t φ ht hφ, hte.comp (isEquivalence_of_isIso φ)⟩

/-- **Functors of one variable are the fibre of the power over one point.** -/
theorem exists_tensorCurrying (hq : IsCoCartesianFibration q)
    (hH₁ : H₁ ≫ E₁.ι = E₁.ι ▷ Δ[1] ≫ H) (hσ : ι₀ ≫ H = σE ≫ E₁.ι) (hH : ι₁ ≫ H = 𝟙 E)
    (hHc : ∀ x : E _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hσc : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p (σE.app _ e).1)
    {z : NFin.{u} _⦋0⦌} (hz : z = NFin.pt 1) :
    ∃ t : (FunTensor p q : SSet.{u}) ⟶ (fibre (partPowers.proj p q E₁) z : SSet.{u}),
      (E₁ : SSet.{u}) ◁ (t ≫ Subfunctor.ι _ ≫ (partPowers p q E₁).ι) ≫ powers.eval q _ =
          E₁.ι ▷ _ ≫ uncurry (FunTensor p q).ι ∧
        IsEquivalence t := by
  subst hz
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨φ, hφ, hφi⟩ := exists_fibreCurrying_isIso (q := q) (β := smashPairing (E₁.ι ≫ p))
    (M := {e | IsCoCartesianEdge p e.1}) (NFin.pt 1)
  obtain ⟨t, ht, hte⟩ := exists_fullSections_transport hq p
    (fun f => ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (f.app (op ⦋1⦌) e))
    (σ := σE) (H := H) (H₁ := H₁) hσ hH hH₁
    (fun g => ∀ e : (E₁ : SSet.{u}) _⦋1⦌, IsCoCartesianEdge p e.1 →
      IsCoCartesianEdge q (g.app (op ⦋1⦌) e))
    (fun f _ hf e he => hf _ he)
    (fun f _ hf w => by rw [← Category.assoc, SSet.yonedaEquiv_comp]; exact hf _ (hHc w))
    (fun g _ hg w => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      refine hg _ ((congrArg (IsCoCartesianEdge p) ?_).mpr (hHc w.1))
      refine (SSet.yonedaEquiv_comp (lift (SSet.const w) (𝟙 _) ≫ H₁) E₁.ι).symm.trans ?_
      rw [Category.assoc, hH₁, lift_whiskerRight_assoc, const_comp]
      rfl)
    (fun g L _ hg h₀ _ hL e he => isCoCartesianEdge_app_end hq.1 L e (by
      rw [h₀]
      exact hg _ (hσc _ he)) hL)
  have e₀ : FunTensor p q = fullSections q p {x | ∀ e, IsCoCartesianEdge p e →
      IsCoCartesianEdge q (((homVertexEquiv E V).symm x).app (op ⦋1⦌) e)} := by
    refine le_antisymm (inf_le_inf_left _ fun d x hx i => (hx i).2) fun d x hx => ⟨hx.1, ?_⟩
    intro i
    refine ⟨?_, hx.2 i⟩
    have h := Subfunctor.map (sections q p) i.op hx.1
    exact (congrArg (homVertexEquiv E NFin.{u}).symm ((vertex_mem_fibre_iff _ _ _).1 h)).trans
      (Equiv.symm_apply_apply _ _)
  revert φ
  rw [lift_const_smashPairing]
  intro φ hφ hφi
  revert t
  rw [← e₀]
  intro t ht hte
  have := hq.1
  have := SectionKan.quasicategory_fullSections q (E₁.ι ≫ p)
    {x | ∀ e ∈ {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1},
      IsCoCartesianEdge q (((homVertexEquiv (E₁ : SSet.{u}) V).symm x).app (op ⦋1⦌) e)}
  refine ⟨t ≫ φ, ?_, hte.comp (isEquivalence_of_isIso φ)⟩
  rw [← SectionKan.uncurry_pre, ← ht, uncurry_natural_left, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact congrArg (_ ◁ t ≫ ·) hφ

end Currying

/-- The split families of algebra colours are a coreflective part of those without module
colours, with coCartesian counits. -/
theorem exists_splitAlgebras :
    ∃ (i : NonAbsorbing.Algebras.{u} ⥤ hasNoModulePoint.{u}.FullSubcategory)
      (r : hasNoModulePoint.{u}.FullSubcategory ⥤ NonAbsorbing.Algebras.{u})
      (ε : r ⋙ i ⟶ 𝟭 _) (ε₁ : i ⋙ r ⟶ 𝟭 _),
      i ⋙ algebraInclusion = NonAbsorbing.algebraInclusion ⋙ NonAbsorbing.inclusion ∧
      Mono (nerveMap i) ∧ (∀ X, i.map (ε₁.app X) = ε.app (i.obj X)) ∧
      (∀ X, IsCoCartesianEdge algebraEnvelope (ComposableArrows.mk₁ (ε.app X))) ∧
      ∀ {a b : hasNoModulePoint.{u}.FullSubcategory} (f : a ⟶ b),
        IsCoCartesianEdge algebraEnvelope (ComposableArrows.mk₁ f) →
          IsCoCartesianEdge algebraEnvelope (ComposableArrows.mk₁ (i.map (r.map f))) := by
  let i : NonAbsorbing.Algebras.{u} ⥤ hasNoModulePoint.{u}.FullSubcategory :=
    hasNoModulePoint.lift (NonAbsorbing.algebraInclusion ⋙ NonAbsorbing.inclusion)
      fun X => Set.eq_empty_iff_forall_notMem.2 X.property
  have hb : ∀ b : hasNoModulePoint.{u}.FullSubcategory, IsAlgebraFamily (splitObj b.obj) :=
    fun b => Set.eq_empty_iff_forall_notMem.1 b.property
  let r : hasNoModulePoint.{u}.FullSubcategory ⥤ NonAbsorbing.Algebras.{u} :=
    { obj := fun X => ⟨⟨splitObj X.obj⟩, hb X⟩
      map := fun {X Y} f => ObjectProperty.homMk
        (NonAbsorbing.homToAlgebra (X := ⟨splitObj X.obj⟩) (Y := ⟨splitObj Y.obj⟩) (hb Y)
          (split.map f.hom))
      map_id := fun X => ObjectProperty.hom_ext _
        (WideSubcategory.hom_ext _ (split.map_id X.obj))
      map_comp := fun f g => ObjectProperty.hom_ext _
        (WideSubcategory.hom_ext _ (split.map_comp f.hom g.hom)) }
  let ε : r ⋙ i ⟶ 𝟭 _ :=
    { app := fun X => ObjectProperty.homMk (splitCounit.app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ (splitCounit.naturality f.hom) }
  let ε₁ : i ⋙ r ⟶ 𝟭 _ :=
    { app := fun X => ObjectProperty.homMk
        (NonAbsorbing.homToAlgebra (X := ⟨splitObj X.obj.obj.obj⟩) (Y := X.obj) X.property
          (splitCounitOn.app X.obj.obj))
      naturality := fun X Y f => ObjectProperty.hom_ext _
        (WideSubcategory.hom_ext _ (splitCounitOn.naturality f.hom.hom)) }
  refine ⟨i, r, ε, ε₁, rfl, ?_, fun X => rfl,
    fun X => (isCoCartesianEdge_algebraEnvelope_iff (ε.app X)).2
      (isCoCartesianEdge_splitCounit X.obj),
    fun {a b} f hf => (isCoCartesianEdge_algebraEnvelope_iff (i.map (r.map f))).2
      (isCoCartesianEdge_split_map f.hom ((isCoCartesianEdge_algebraEnvelope_iff f).1 hf))⟩
  have : i.Faithful :=
    ⟨fun {X Y f g} h => ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
      (ObjectProperty.hom_ext _ (congrArg (fun k => k.hom) h)))⟩
  refine mono_nerveMap_of_faithful i fun X Y h => ?_
  refine ObjectProperty.FullSubcategory.ext (WideSubcategory.ext
    (ObjectProperty.FullSubcategory.ext ?_))
  exact congrArg (fun k => k.obj) h

/-- Families of sections restricted along a map have the restricted values. -/
theorem uncurry_comp_restrict {X K K' S T : SSet.{u}} {f : X ⟶ S} {v : K' ⟶ S} {w : K ⟶ S}
    {P : Set (((ihom K').obj X) _⦋0⦌)} {Q : Set (((ihom K).obj X) _⦋0⦌)}
    (g : T ⟶ (fullSections f v P : SSet.{u}))
    (b : (fullSections f v P : SSet.{u}) ⟶ (fullSections f w Q : SSet.{u})) {a : K ⟶ K'}
    (hb : b ≫ (fullSections f w Q).ι = (fullSections f v P).ι ≫ (MonoidalClosed.pre a).app X) :
    uncurry ((g ≫ b) ≫ (fullSections f w Q).ι) =
      a ▷ T ≫ uncurry (g ≫ (fullSections f v P).ι) := by
  rw [Category.assoc, hb, ← Category.assoc, SectionKan.uncurry_pre]

/-- The value of a family of sections at a vertex. -/
theorem comp_fullSectionsValue_ι {X K S T : SSet.{u}} {f : X ⟶ S} {v : K ⟶ S}
    {P : Set (((ihom K).obj X) _⦋0⦌)} (g : T ⟶ (fullSections f v P : SSet.{u})) (k : K _⦋0⦌) :
    (g ≫ fullSectionsValue f v P k) ≫ (fibre f (v.app _ k)).ι =
      lift (SSet.const k) (𝟙 T) ≫ uncurry (g ≫ (fullSections f v P).ι) := by
  ext n t
  rfl

/-- **Transport to the power along single cubes.**  The modules in two variables, the algebras and
the objects are sections and the fibre of the power, compatibly with the restrictions. -/
theorem exists_splitTransport (d : ℕ) (hq : IsSymmetricMonoidal q) :
    ∃ (R : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
          (splitKeepingSections (partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)) :
            SSet.{u}))
      (kA : (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
        (NonAbsorbing.algebraSections
          (partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)) : SSet.{u}))
      (kd : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
        (fibre (partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d))
          ((nerveMap NonAbsorbing.index).app _ NonAbsorbing.moduleVertex) : SSet.{u})),
      powerVariables (nerve SplitFamily.{u}) (singleCubes.{u} d : SSet.{u}) _ ≫
          (singleCubes.{u} d : SSet.{u}) ◁ (uncurry (R ≫ Subfunctor.ι _) ≫
            (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι) ≫ powers.eval q _ =
        splitPartInclusion (singleCubes.{u} d) ▷ _ ≫
          uncurry (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q).ι ∧
      (∃ i : NonAbsorbing.Algebras.{u} ⥤ hasNoModulePoint.{u}.FullSubcategory,
        i ⋙ algebraInclusion = NonAbsorbing.algebraInclusion ⋙ NonAbsorbing.inclusion ∧
          powerVariables (nerve NonAbsorbing.Algebras.{u}) (singleCubes.{u} d : SSet.{u}) _ ≫
              (singleCubes.{u} d : SSet.{u}) ◁ (uncurry (kA ≫ Subfunctor.ι _) ≫
                (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι) ≫ powers.eval q _ =
            (nerveMap i ⊗ₘ (singleCubes.{u} d).ι) ▷ _ ≫
              uncurry (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q).ι) ∧
      (singleCubes.{u} d : SSet.{u}) ◁ (kd ≫ Subfunctor.ι _ ≫
            (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι) ≫ powers.eval q _ =
        (singleCubes.{u} d).ι ▷ _ ≫
          uncurry (FunTensor (cubeFamilies.proj.{u} d) q).ι ∧
      restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q ≫ kA =
        R ≫ restrictNonAbsorbing _ ≫ NonAbsorbing.restrictAlgebras _ ∧
      restrictToModuleColour (cubeFamilies.proj.{u} d) q ≫ kd =
        R ≫ restrictNonAbsorbing _ ≫ NonAbsorbing.moduleValue _ ∧
      IsEquivalence R ∧ IsEquivalence kA ∧ IsEquivalence kd := by
  obtain ⟨σ, H, H₁, hH₁, hσ, hH, hHc, hσc⟩ := exists_singles_homotopy_restrict.{u} d
  have hp := (isCoCartesianFibration_cubeFamilies.{u} d).1
  have hq' := hq.isCoCartesianFibration
  have : Mono (nerveMap splitInclusion.{u}) := mono_nerveMap_ι _
  obtain ⟨R, hR, hRe⟩ := exists_bitensorCurrying σ H H₁ hq' hp ModuleFamily.indexFunctor
    splitInclusion split splitCounit splitCounitOn (fun _ => rfl) isCoCartesianEdge_splitCounit
    (fun f hf => isCoCartesianEdge_split_map f hf) hH₁ hσ hH hHc hσc
    (v := nerveMap splitInclusion ≫ moduleEnvelope) rfl
    (P := {s | ∀ e : (nerve SplitFamily.{u}) _⦋1⦌,
      IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e) →
        IsCoCartesianEdge (partPowers.proj _ q _) (((homVertexEquiv (nerve SplitFamily.{u})
          _).symm s).app _ e)})
    fun s => ⟨fun h a b f hf => h _ ((congrArg (IsCoCartesianEdge moduleEnvelope)
      (nerveMap_app_mk₁ _ f)).mpr hf), fun h e he => by
        obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
        exact h a b f ((congrArg (IsCoCartesianEdge moduleEnvelope)
          (nerveMap_app_mk₁ _ f)).mp he)⟩
  obtain ⟨i, r, ε, ε₁, hi, hmono, hε₁, hε, hr⟩ := exists_splitAlgebras.{u}
  obtain ⟨kA, hkA, hkAe⟩ := exists_bitensorCurrying σ H H₁ hq' hp
    (algebraInclusion ⋙ ModuleFamily.indexFunctor) i r ε ε₁ hε₁
    hε hr
    hH₁ hσ hH hHc hσc (v := nerveMap NonAbsorbing.algebraInclusion ≫ nerveMap NonAbsorbing.index)
    (congrArg (fun F => nerveMap (F ⋙ ModuleFamily.indexFunctor)) hi)
    (P := NonAbsorbing.keepingSet _ NonAbsorbing.algebraInclusion) fun s => by
      refine forall₃_congr fun a b f => Iff.of_eq (congrArg (· → _) (propext ?_))
      refine Iff.trans ?_ (isCoCartesianEdge_algebraEnvelope_iff (i.map f)).symm
      exact Iff.of_eq (congrArg (IsCoCartesianEdge moduleEnvelope)
        ((nerveMap_app_mk₁ _ f).symm.trans
          ((congrArg (fun F => (nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hi.symm).trans
            (nerveMap_app_mk₁ _ f))))
  obtain ⟨kd, hkd, hkde⟩ := exists_tensorCurrying σ H H₁ hq' hH₁ hσ hH hHc hσc
    (z := (nerveMap NonAbsorbing.index.{u}).app _ NonAbsorbing.moduleVertex)
    (ComposableArrows.ext₀ rfl)
  refine ⟨R, kA, kd, hR, ⟨i, hi, hkA⟩, hkd, ?_, ?_, hRe, hkAe, hkde⟩
  · refine curried_hom_ext ?_
    let incl := (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι
    let W := FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q
    have eR : uncurry ((R ≫ restrictNonAbsorbing _ ≫ NonAbsorbing.restrictAlgebras _) ≫
          Subfunctor.ι _) =
        nerveMap NonAbsorbing.algebraInclusion.{u} ▷ _ ≫ nerveMap nonAbsorbingInclusion.{u} ▷ _ ≫
          uncurry (R ≫ Subfunctor.ι _) :=
      (uncurry_comp_restrict (R ≫ restrictNonAbsorbing _) (NonAbsorbing.restrictAlgebras _)
        (SectionKan.restrict_ι _ _ _)).trans
        (congrArg (_ ≫ ·) (uncurry_comp_restrict R (restrictNonAbsorbing _)
          (SectionKan.restrict_ι _ _ _)))
    refine Eq.trans ?_ (congrArg (fun z => powerVariables _ _ _ ≫ _ ◁ (z ≫ incl) ≫ _) eR).symm
    have hA : uncurry (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q ≫
          Subfunctor.ι _) =
        (nerveMap algebraInclusion.{u} ▷ _) ▷ _ ≫ uncurry W.ι :=
      (congrArg uncurry (SectionKan.restrict_ι _ _ _)).trans (SectionKan.uncurry_pre _ _)
    rw [uncurry_natural_left] at hA
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, o⟩, t⟩ => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hkA n)
      (((x, o), (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q).app n t) :
        ((nerve NonAbsorbing.Algebras.{u} ⊗ (singleCubes.{u} d : SSet.{u})) ⊗
          (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u})).obj n) :).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hA n)
      ((((nerveMap i).app n x, o.1), t) :
        ((nerve hasNoModulePoint.{u}.FullSubcategory ⊗ (cubeFamilies.{u} d : SSet.{u})) ⊗
          (W : SSet.{u})).obj n) :).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hR n)
      ((((nerveMap nonAbsorbingInclusion).app n
        ((nerveMap NonAbsorbing.algebraInclusion).app n x), o), t) :
          ((nerve SplitFamily.{u} ⊗ (singleCubes.{u} d : SSet.{u})) ⊗ (W : SSet.{u})).obj n) :).symm
    exact congrArg (fun z => (uncurry W.ι).app n ((z, o.1), t))
      (congrArg (fun F => (nerveMap F).app n x) hi)
  · refine fibrePowers_hom_ext ?_
    let W := FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q
    have hM : uncurry (restrictToModuleColour (cubeFamilies.proj.{u} d) q ≫ Subfunctor.ι _) =
        moduleInclusion _ ▷ _ ≫ uncurry W.ι :=
      (congrArg uncurry (SectionKan.restrict_ι _ _ _)).trans (SectionKan.uncurry_pre _ _)
    rw [uncurry_natural_left] at hM
    let incl := (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι
    have eR : (R ≫ restrictNonAbsorbing _ ≫ NonAbsorbing.moduleValue _) ≫ Subfunctor.ι _ =
        lift (SSet.const NonAbsorbing.moduleVertex) (𝟙 _) ≫
          nerveMap nonAbsorbingInclusion.{u} ▷ _ ≫ uncurry (R ≫ Subfunctor.ι _) :=
      (comp_fullSectionsValue_ι (R ≫ restrictNonAbsorbing _) NonAbsorbing.moduleVertex).trans
        (congrArg (_ ≫ ·) (uncurry_comp_restrict R (restrictNonAbsorbing _)
          (SectionKan.restrict_ι _ _ _)))
    refine Eq.trans ?_ (congrArg (fun z => _ ◁ z ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ incl) eR))).symm
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨o, t⟩ => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hkd n)
      ((o, (restrictToModuleColour (cubeFamilies.proj.{u} d) q).app n t) :
        ((singleCubes.{u} d : SSet.{u}) ⊗ (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u})).obj
          n) :).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hM n)
      ((o.1, t) : ((cubeFamilies.{u} d : SSet.{u}) ⊗ (W : SSet.{u})).obj n) :).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hR n)
      ((((nerveMap nonAbsorbingInclusion).app n
        ((SSet.const NonAbsorbing.moduleVertex : (W : SSet.{u}) ⟶ nerve NonAbsorbing.{u}).app n t),
          o), t) :
          ((nerve SplitFamily.{u} ⊗ (singleCubes.{u} d : SSet.{u})) ⊗ (W : SSet.{u})).obj n) :).symm
    refine congrArg (fun z => (uncurry W.ι).app n ((z, o.1), t)) ?_
    refine Eq.trans (b := (SSet.const ((nerveMap NonAbsorbing.inclusion.{u}).app _
      NonAbsorbing.moduleVertex) : (W : SSet.{u}) ⟶ nerve ModuleFamily.{u}).app n t) ?_ rfl
    refine Eq.trans ?_ (congrArg (fun a => (SSet.const a :
      (W : SSet.{u}) ⟶ nerve ModuleFamily.{u}).app n t) (ComposableArrows.ext₀ rfl :
        (nerveEquiv.symm ModuleFamily.module.{u} : (nerve ModuleFamily.{u}) _⦋0⦌) =
          (nerveMap NonAbsorbing.inclusion.{u}).app _ NonAbsorbing.moduleVertex))
    rfl

end FieldTheoryResults.DefectTriple

end
