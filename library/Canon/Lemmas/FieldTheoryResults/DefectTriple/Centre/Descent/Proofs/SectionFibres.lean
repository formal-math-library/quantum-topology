/-
Covers of the maps over a point as covers of the arrows over an edge.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SectionCover

/-!
# Covers of the maps over a point as covers of the arrows over an edge

If a growing family of arrows to `y` covers the maps `U ⟶ y` whose composites with `f : W ⟶ U` are
over a point, then the arrows of the slice landing in the family cover the arrows over the edge of
`f` which start over the point.

## Main results

* `SSet.coneSlice.isWeakEquivalence_sourceArrowsFamily_fibre`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd)

universe w v

noncomputable section

namespace SSet.coneSlice

open overVertex (fullSlice)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {T : SSet.{max w v}} {G : T _⦋0⦌ → Arrow (point y)}
  {Q : (SimplicialNerve C) _⦋0⦌ → Prop} (hG : IsGrowing G)
  {a a' : (Δ[0] : SSet.{max w v}) ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})}
  {F : SSet.{max w v}} (η : homSpace (underVertex a) y ⟶ F) (p : F _⦋0⦌)

include hG in
theorem IsGrowing.factorPart_le (e : T _⦋1⦌) (A : C) :
    factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A := fun L _ ⟨g', hg'⟩ ↦
  let ⟨h', hh'⟩ := hG e L
  ⟨sComp g' h', ((sComp_assoc _ _ _).trans (congrArg (sComp g') hh')).trans hg'⟩

/-- Composing with an arrow keeps the maps factoring through an arrow. -/
theorem sComp_mem_factorPart {A A' B : C} (f : A ⟶ A') (D : Arrow B) {L : SimplexCategoryᵒᵖ}
    {g : (SimplicialCategory.sHom A' B).obj L} (hg : g ∈ (factorPart D A').obj L) :
    sComp (constSimplex f L) g ∈ (factorPart D A).obj L := by
  obtain ⟨g', rfl⟩ := hg
  exact ⟨sComp (constSimplex f L) g', sComp_assoc _ _ _⟩

/-- The arrows over the point of an edge, as a part of those over the edge. -/
theorem mem_vertexFibre_sourceArrows_iff
    {H : (fullSlice y Q : SSet.{max w v}).Subcomplex}
    {B : ((ihom (Δ[1] : SSet.{max w v})).obj
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})).Subcomplex}
    (bb : (Δ[0] : SSet.{max w v}) ⟶ (B : SSet.{max w v})) {m : SimplexCategoryᵒᵖ}
    (σ : (sourceArrows H B : SSet.{max w v}).obj m) :
    σ ∈ (vertexFibre (arrowsPartToBase (toPart (fullSlice y Q) le_rfl) (intervalVertex 0) H B)
        bb).obj m ↔
      ((ihom _).map (toPart (fullSlice y Q) le_rfl)).app m σ.1 ∈
        (Subcomplex.ofSimplex (yonedaEquiv (bb ≫ B.ι))).obj m := by
  refine (mem_vertexFibre_iff_app_eq _ _ σ).trans (Iff.trans ?_
    (Subcomplex.mem_ofSimplex_obj_iff _ _).symm)
  refine ⟨fun h ↦ ⟨SimplexCategory.const m.unop ⦋0⦌ 0, (congrArg Subtype.val h).symm⟩,
    fun ⟨g, hg⟩ ↦ Subtype.ext ?_⟩
  · rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)] at hg
    exact hg.symm

include hG in
/-- Over the edge of an arrow, the arrows landing in a family cover those which start over a point
when the family covers the maps into the vertex over the point. -/
theorem isWeakEquivalence_sourceArrowsFamily_fibre
    [Quasicategory (SimplicialNerve C)] (x : T _⦋0⦌ → (SimplicialNerve C) _⦋0⦌)
    (hx : ∀ t, point (x t) = (G t).obj)
    (B : ((ihom (Δ[1] : SSet.{max w v})).obj
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})).Subcomplex)
    (bb : (Δ[0] : SSet.{max w v}) ⟶ (B : SSet.{max w v}))
    (f : point (underVertex a) ⟶ point (underVertex a'))
    (hf : sectionVertexMap (yonedaEquiv (bb ≫ B.ι)) ≫ ((SimplicialNerve C).fullSubcomplex_o Q).ι =
      edgeOf f)
    (h₀ : (Canon.evalVertex (intervalVertex 0) _).app _ (yonedaEquiv (bb ≫ B.ι)) = yonedaEquiv a)
    (h₁ : (Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _).app _
      (yonedaEquiv (bb ≫ B.ι)) = yonedaEquiv a')
    [KanComplex F] [KanComplex (homSpace (underVertex a) y)]
    [KanComplex (homSpace (underVertex a') y)] [Fibration η] [Fibration (precompHom f y ≫ η)]
    (hKW : ∀ t, KanComplex (upPart.{w} (factorPart (G t) (point (underVertex a))) :
      SSet.{max w v}))
    (hKU : ∀ t, KanComplex (upPart.{w} (factorPart (G t) (point (underVertex a'))) :
      SSet.{max w v}))
    {F' : T _⦋0⦌ → SSet.{max w v}} [∀ t, KanComplex (F' t)]
    (η' : ∀ t, (upPart.{w} (factorPart (G t) (point (underVertex a))) : SSet.{max w v}) ⟶ F' t)
    (p' : ∀ t, (F' t) _⦋0⦌) (hη' : ∀ t, (Subcomplex.ofSimplex (p' t)).preimage (η' t) =
      (Subcomplex.ofSimplex p).preimage
        ((upPart.{w} (factorPart (G t) (point (underVertex a)))).ι ≫ η))
    (φ : ∀ t, (upPart.{w} (factorPart (G t) (point (underVertex a'))) : SSet.{max w v}) ⟶
      (upPart.{w} (factorPart (G t) (point (underVertex a))) : SSet.{max w v}))
    (hφ : ∀ t, φ t ≫ (upPart.{w} (factorPart (G t) (point (underVertex a)))).ι =
      (upPart.{w} (factorPart (G t) (point (underVertex a')))).ι ≫ precompHom f y)
    (hFW : ∀ t, Fibration (η' t)) (hFU : ∀ t, Fibration (φ t ≫ η' t))
    (hcover : Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ (upPart.{w} (factorPart (G t) (point (underVertex a')))).preimage
        ((Subcomplex.ofSimplex p).preimage (precompHom f y ≫ η)).ι).ι ≫ snd T _)) :
    Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ (sourceArrowsFamily G (pointPart η p) B t).preimage
        (vertexFibre (arrowsPartToBase (toPart (fullSlice y Q) le_rfl) (intervalVertex 0)
          (pointPart η p) B) bb).ι).ι ≫ snd T _) := by
  let π := toPart (fullSlice y Q) le_rfl
  let b := yonedaEquiv (bb ≫ B.ι)
  let H := pointPart (Q := Q) η p
  let K := (Subcomplex.ofSimplex p).preimage (precompHom f y ≫ η)
  let fib := vertexFibre (arrowsPartToBase π (intervalVertex 0) H B) bb
  have hbB : b ∈ B.obj _ := ((yonedaEquiv bb)).2
  have hK : Subcomplex.range (K.ι ≫ sectionModel f b hf) ≤
      arrowsPart π (intervalVertex 0) H (Subcomplex.ofSimplex b) := by
    rintro m - ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · show (sectionModel f b hf ≫ Canon.evalVertex (intervalVertex 0) _).app m z.1 ∈ H.obj m
      rw [show sectionModel f b hf ≫ Canon.evalVertex (intervalVertex 0) _ = _ from
        sectionModel_zero f b hf]
      exact ⟨⟨_, (cubeUnit_app_mem_cubePart_iff _ ((precompHom f y).app m z.1)).2 z.2⟩, rfl⟩
    · show (sectionModel f b hf ≫ (ihom _).map π).app m z.1 ∈ (Subcomplex.ofSimplex b).obj m
      rw [sectionModel_map]
      exact (Subcomplex.ofSimplex b).map _ (Subcomplex.mem_ofSimplex_obj b)
  have hbb : Subcomplex.ofSimplex b ≤ B := (Subcomplex.ofSimplex_le_iff _ _).2 hbB
  let g₀ : (K : SSet.{max w v}) ⟶ (sourceArrows H B : SSet.{max w v}) :=
    Subcomplex.lift (K.ι ≫ sectionModel f b hf) (hK.trans fun m σ hσ ↦ ⟨hσ.1, hbb _ hσ.2⟩)
  have hg₀ : Subcomplex.range g₀ ≤ fib := by
    rintro m - ⟨z, rfl⟩
    exact (mem_vertexFibre_sourceArrows_iff bb _).2 (hK m ⟨z, rfl⟩).2
  let g : (K : SSet.{max w v}) ⟶ (fib : SSet.{max w v}) := Subcomplex.lift g₀ hg₀
  have hg : Canon.IsWeakEquivalence g := by
    have htop : landingIn (y := y) (Q := Q) (fun _ ↦ ⊤) = ⊤ :=
      top_le_iff.1 fun m σ _ a L p ↦ trivial
    have : IsIso (landingIn (y := y) (Q := Q) fun _ ↦ ⊤).ι := by
      rw [htop]; infer_instance
    have hr : ∀ m σ, σ ∈ (Subcomplex.range ((ihom (Δ[1] : SSet.{max w v})).map
        (landingIn (y := y) (Q := Q) fun _ ↦ ⊤).ι)).obj m := fun m σ ↦
      ((NatTrans.isIso_iff_isIso_app _).1 (inferInstance : IsIso ((ihom _).map _)) m |>
        fun h ↦ ((isIso_iff_bijective _).1 h).2 σ)
    have hπ : IsRightFibration_o ((landingIn (y := y) (Q := Q) fun _ ↦ ⊤).ι ≫ π) :=
      IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance) isRightFibration_toPart_fullSlice
    have e : ∀ z : (SimplicialNerve C) _⦋0⦌,
        IsIso (upPart.{w} (⊤ : (SimplicialCategory.sHom (point z) (point y)).Subcomplex)).ι :=
      fun z ↦ by
        rw [show upPart.{w} (⊤ : (SimplicialCategory.sHom (point z) (point y)).Subcomplex) = ⊤ from
          top_le_iff.1 fun _ _ _ ↦ trivial]
        infer_instance
    have := e (underVertex a)
    have := e (underVertex a')
    have : KanComplex (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a))
        (point y)).Subcomplex) : SSet.{max w v}) :=
      Canon.kanComplex_of_iso (asIso (Subfunctor.ι _)).symm
    have : KanComplex (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a'))
        (point y)).Subcomplex) : SSet.{max w v}) :=
      Canon.kanComplex_of_iso (asIso (Subfunctor.ι _)).symm
    let k : ((K ⊓ upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a'))
          (point y)).Subcomplex) : (homSpace (underVertex a') y).Subcomplex) : SSet.{max w v}) ⟶
        ((arrowsPart π (intervalVertex 0) H (Subcomplex.ofSimplex b) ⊓
          Subcomplex.range ((ihom (Δ[1] : SSet.{max w v})).map
            (landingIn (y := y) (Q := Q) fun _ ↦ ⊤).ι) :
          ((ihom (Δ[1] : SSet.{max w v})).obj (fullSlice y Q : SSet.{max w v})).Subcomplex) :
            SSet.{max w v}) :=
      Subcomplex.lift (Subfunctor.ι _ ≫ sectionModel f b hf) (by
        rintro m - ⟨z, rfl⟩
        exact ⟨hK m ⟨⟨z.1, z.2.1⟩, rfl⟩, hr _ _⟩)
    let φ₀ : (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a'))
          (point y)).Subcomplex) : SSet.{max w v}) ⟶
        (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a))
          (point y)).Subcomplex) : SSet.{max w v}) :=
      Subcomplex.lift (Subfunctor.ι _ ≫ precompHom f y) (fun _ _ _ ↦ trivial)
    have hφ₀ : φ₀ ≫ (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a))
        (point y)).Subcomplex)).ι = Subfunctor.ι _ ≫ precompHom f y := Subcomplex.lift_ι _ _
    have : Fibration (φ₀ ≫ (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a))
        (point y)).Subcomplex)).ι ≫ η) := by
      rw [reassoc_of% hφ₀]
      infer_instance
    have hk := isWeakEquivalence_sectionModel η p f b hf (fun _ ↦ ⊤) hπ (fun _ _ ↦ trivial)
      (η' := (upPart.{w} (⊤ : (SimplicialCategory.sHom (point (underVertex a))
        (point y)).Subcomplex)).ι ≫ η) (p' := p) rfl (φ := φ₀) hφ₀
      h₀ h₁ k (Subcomplex.lift_ι _ _)
    refine Canon.IsWeakEquivalence.of_range_eq (m := sectionModel f b hf) (j := Subfunctor.ι _)
      (j' := K.ι) (i := Subfunctor.ι _) (i' := fib.ι ≫ (sourceArrows H B).ι) ?_ ?_
      (Subcomplex.lift_ι _ _) ?_ hk
    · refine Subfunctor.ext (funext fun m ↦ Set.ext fun z ↦ ⟨?_, ?_⟩)
      · rintro ⟨⟨z, hz, -⟩, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩
        exact ⟨⟨z, hz, trivial⟩, rfl⟩
    · refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ⟨?_, ?_⟩)
      · rintro ⟨⟨σ, hσ, -⟩, rfl⟩
        exact ⟨⟨⟨σ, hσ.1, hbb _ hσ.2⟩, (mem_vertexFibre_sourceArrows_iff bb _).2 hσ.2⟩, rfl⟩
      · rintro ⟨⟨⟨σ, hσ⟩, hσb⟩, rfl⟩
        exact ⟨⟨σ, ⟨hσ.1, (mem_vertexFibre_sourceArrows_iff bb _).1 hσb⟩, hr _ _⟩, rfl⟩
    · rfl
  refine (mappingSimplex.isWeakEquivalence_snd_iff_of_map (g := g)
    (F' := fun t ↦ (upPart.{w} (factorPart (G t) (point (underVertex a')))).preimage K.ι)
    (F := fun t ↦ (sourceArrowsFamily G H B t).preimage fib.ι) ?_ (fun e m z hz ↦ ?_)
    (fun e m σ hσ ↦ sourceArrowsFamily_mono hG H B e m hσ) hg fun t ↦ ?_).1 hcover
  · intro t m z hz
    exact sectionModel_mem_range f b hf (fun g hg ↦ sComp_mem_factorPart f (G t) hg) z.1 hz
  · exact hG.factorPart_le e _ _ hz
  · have := hKW t
    have := hKU t
    have := hFW t
    have := hFU t
    have hπt : IsRightFibration_o ((landingFamily G Q t).ι ≫ π) := by
      show IsRightFibration_o ((landingIn (Q := Q) (factorPart (G t))).ι ≫ _)
      rw [← landingInIso_hom_toPart (G t)]
      exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
        (isRightFibration_toPart_arrowPart (hx t))
    let k : ((K ⊓ upPart.{w} (factorPart (G t) (point (underVertex a'))) :
          (homSpace (underVertex a') y).Subcomplex) : SSet.{max w v}) ⟶
        ((arrowsPart π (intervalVertex 0) H (Subcomplex.ofSimplex b) ⊓
          Subcomplex.range ((ihom (Δ[1] : SSet.{max w v})).map (landingFamily G Q t).ι) :
          ((ihom (Δ[1] : SSet.{max w v})).obj (fullSlice y Q : SSet.{max w v})).Subcomplex) :
            SSet.{max w v}) :=
      Subcomplex.lift (Subfunctor.ι _ ≫ sectionModel f b hf) (by
        rintro m - ⟨z, rfl⟩
        exact ⟨hK m ⟨⟨z.1, z.2.1⟩, rfl⟩,
          sectionModel_mem_range f b hf (fun g hg ↦ sComp_mem_factorPart f (G t) hg) z.1 z.2.2⟩)
    have hk := isWeakEquivalence_sectionModel η p f b hf (factorPart (G t)) hπt
      (fun g hg ↦ sComp_mem_factorPart f (G t) hg) (hη' t) (hφ t) h₀ h₁ k
      (Subcomplex.lift_ι _ _)
    refine Canon.IsWeakEquivalence.of_range_eq (m := sectionModel f b hf) (j := Subfunctor.ι _)
      (j' := Subfunctor.ι _ ≫ K.ι) (i := Subfunctor.ι _)
      (i' := Subfunctor.ι _ ≫ fib.ι ≫ (sourceArrows H B).ι) ?_ ?_
      (Subcomplex.lift_ι _ _) ?_ hk
    · refine Subfunctor.ext (funext fun m ↦ Set.ext fun z ↦ ⟨?_, ?_⟩)
      · rintro ⟨⟨z, hz, hzt⟩, rfl⟩
        exact ⟨⟨⟨z, hz⟩, hzt⟩, rfl⟩
      · rintro ⟨⟨⟨z, hz⟩, hzt⟩, rfl⟩
        exact ⟨⟨z, hz, hzt⟩, rfl⟩
    · refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ⟨?_, ?_⟩)
      · rintro ⟨⟨σ, hσ, hσt⟩, rfl⟩
        exact ⟨⟨⟨⟨σ, hσ.1, hbb _ hσ.2⟩, (mem_vertexFibre_sourceArrows_iff bb _).2 hσ.2⟩, hσt⟩, rfl⟩
      · rintro ⟨⟨⟨⟨σ, hσ⟩, hσb⟩, hσt⟩, rfl⟩
        exact ⟨⟨σ, ⟨hσ.1, (mem_vertexFibre_sourceArrows_iff bb _).1 hσb⟩, hσt⟩, rfl⟩
    · rfl

end SSet.coneSlice
