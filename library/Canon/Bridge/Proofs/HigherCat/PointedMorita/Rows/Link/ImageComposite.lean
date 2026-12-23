import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.BarPreservation
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageCellular
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CompositeExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans

/-!
# Composite algebras in the image of a replete inclusion

Let `ι` be a replete inclusion of monoidal quasicategories preserving colimits of simplicial
objects, where the source has bar colimits along lines.  Then the images of stably composite
algebras are exactly the left extensions of the cellular algebras in the image, so their spaces
restrict to those of the cellular algebras in the image by trivial Kan fibrations.  The target is
not asked for any colimits.

## Main results

* `Canon.isImageComposite_of_leftExtended`
* `Canon.rlp_imageCompositeToCellular`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open Canon.MultiSimplex (cellularOver cellularForget CellularOver)

universe u

namespace Canon

variable {n : ℕ} {R D : EnMonoidalQuasicategory.{u} n} (ι : R.diagram ⟶ D.diagram)

/-- An algebra over the maps into `k` which is the image of a stably composite one. -/
def IsImageComposite {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) D.diagram) : Prop :=
  ∃ s', NerveSection.IsStablyComposite s' ∧ s'.push ι = s

/-- The levels of images of stably composite algebras. -/
abbrev imageCompositeLevels (k : MultiSimplex n) : SimplicialSpace.{u} :=
  NerveSection.levelSpaces (nerveMap (Over.forget k).op) D.diagram (IsImageComposite ι)

variable {ι}

theorem IsImageComposite.pullback {k k' : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) D.diagram} (hs : IsImageComposite ι s)
    (h : k' ⟶ k) : IsImageComposite ι (s.pullback (nerveMap (Over.map h).op)) := by
  obtain ⟨s', hs', rfl⟩ := hs
  exact ⟨_, hs'.pullback h, rfl⟩

theorem IsImageComposite.cellular {k : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) D.diagram} (hs : IsImageComposite ι s) :
    IsImageCellular ι (k := k) (s.pullback (nerveMap (cellularOver k).ι.op)) := by
  obtain ⟨s', hs', rfl⟩ := hs
  exact ⟨_, hs'.cellular, rfl⟩

variable (ι) in
/-- Restriction of the levels of images of composite algebras to the cellular maps. -/
noncomputable def imageCompositeToCellular (k : MultiSimplex n) :
    imageCompositeLevels ι k ⟶ imageCellularLevels ι k where
  app b := NerveSection.familyMap (F := D.diagram) (p := levelProjection k b.unop)
    (nerveMap (cellularOver k).ι.op ▷ SSet.stdSimplex.obj b.unop)
    (P := NerveSection.AtVertices (IsImageComposite ι) b.unop (p := nerveMap (Over.forget k).op))
    (P' := NerveSection.AtVertices (IsImageCellular ι) b.unop (p := nerveMap (cellularForget k)))
    fun _ hs i ↦ (hs i).cellular
  naturality _ _ _ := rfl

variable (hι : IsRepleteInclusion ι)

include hι

/-- The ends of an invertible family over an interval are images of composite algebras
together. -/
theorem IsImageComposite.of_family {k : MultiSimplex n}
    (w : NerveSection (fst (nerve (Over k)ᵒᵖ) (Δ[1] : SSet.{0}) ≫ nerveMap (Over.forget k).op)
      D.diagram)
    (hw : ∀ e : (nerve (Over k)ᵒᵖ ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (nerve (Over k)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (w.app e)))
    {r : (Δ[1] : SSet.{0}) _⦋0⦌} (hr : IsImageComposite ι (w.atParam r))
    (r' : (Δ[1] : SSet.{0}) _⦋0⦌) : IsImageComposite ι (w.atParam r') := by
  obtain ⟨s₀, hs₀, he⟩ := hr
  obtain ⟨w', rfl⟩ := hι.inImage_family w hw (r := r) ⟨s₀, he⟩
  obtain rfl : s₀ = w'.atParam r := hι.push_injective he
  obtain ⟨s, h₀, h₁⟩ := NerveSection.exists_pathSection w' fun e he ↦
    hι.isEquivalenceEdge_of_app (hw e he)
  have key : ∀ r, (w'.atParam r).IsStablyComposite ↔
      (s.push (SSet.pathDiagramEnd (𝟙 R.diagram))).IsStablyComposite := fun r ↦ by
    obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
    fin_cases r
    · exact (iff_of_eq (congrArg NerveSection.IsStablyComposite h₀.symm)).trans
        (NerveSection.iff_of_pathDiagram R.isQuasicategory (fun s ↦ s.IsStablyComposite)
          (fun s hα ↦ NerveSection.isStablyComposite_push_iff hα s) s)
    · exact iff_of_eq (congrArg NerveSection.IsStablyComposite h₁.symm)
  exact ⟨_, (key r').2 ((key r).1 hs₀), rfl⟩

/-- Being the image of a composite algebra at every vertex is invariant along invertible
families. -/
theorem imageComposite_invariant {k : MultiSimplex n} {b : SimplexCategory}
    (t : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫ levelProjection k b) D.diagram)
    (ht : ∀ e : ((nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌)
    (hr : NerveSection.AtVertices (IsImageComposite ι) b (t.atParam r)
      (p := nerveMap (Over.forget k).op)) :
    NerveSection.AtVertices (IsImageComposite ι) b (t.atParam r')
      (p := nerveMap (Over.forget k).op) := fun i ↦ by
  let φ : nerve (Over k)ᵒᵖ ⟶ nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b :=
    lift (𝟙 _) (SSet.const i)
  exact IsImageComposite.of_family hι (t.pullback (φ ▷ _))
    (fun e ⟨a, ha⟩ ↦ ht ((φ ▷ _).app _ e) ⟨φ.app _ a, (congrArg (φ.app _) ha).trans
      (NatTrans.naturality_apply φ _ _)⟩) (hr i) r'

theorem kanComplex_imageCompositeLevels (k : MultiSimplex n) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((imageCompositeLevels ι k).obj b) :=
  NerveSection.kanComplex_familySpace D.isQuasicategory (imageComposite_invariant hι)

variable (hline : R.HasLineBarColimits)
  (hpres : ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ R.diagram.obj c),
    SSet.PreservesColimitOf (ι.app c) d)

include hline hpres

omit hι in
/-- A cellular algebra in the image has a left extension which is the image of a composite
algebra. -/
theorem exists_imageComposite_extension {k : MultiSimplex n}
    {s₀ : NerveSection (nerveMap (cellularForget k)) D.diagram} (h₀ : IsImageCellular ι s₀) :
    ∃ t, IsImageComposite ι t ∧ t.IsLeftExtended (cellularOver k).ι.op ∧
      t.pullback (nerveMap (cellularOver k).ι.op) = s₀ := by
  obtain ⟨s', hs', rfl⟩ := h₀
  obtain ⟨t', ht', hag⟩ := NerveSection.exists_leftExtension_cellular hline hs'
  have e : t'.pullback (nerveMap (cellularOver k).ι.op) = s' :=
    NerveSection.ext (funext fun _ ↦ funext fun x ↦ eq_of_heq (hag x))
  refine ⟨t'.push ι, ⟨t', ht'.isStablyComposite hline ?_, rfl⟩,
    ht'.push ι R.isQuasicategory D.isQuasicategory hpres,
    congrArg (fun z : NerveSection (nerveMap (cellularForget k)) R.diagram ↦ z.push ι) e⟩
  exact e.symm ▸ hs'

/-- A left extension of a cellular algebra in the image is the image of a composite algebra. -/
theorem isImageComposite_of_leftExtended {k : MultiSimplex n}
    {t : NerveSection (nerveMap (Over.forget k).op) D.diagram}
    (ht : t.IsLeftExtended (cellularOver k).ι.op)
    (h₀ : IsImageCellular ι (k := k) (t.pullback (nerveMap (cellularOver k).ι.op))) :
    IsImageComposite ι t := by
  obtain ⟨v, hv, hvl, hve⟩ := exists_imageComposite_extension hline hpres h₀
  let L : SSet.{0} := SSet.stdSimplex.obj ⦋0⦌
  let j := (cellularOver k).ι.op
  let r₀ : L _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let P₀ : NerveSection (nerveMap j ▷ L ≫ fst _ L ≫ nerveMap (Over.forget k).op) D.diagram →
      Prop :=
    NerveSection.AtVertices (IsImageCellular ι) ⦋0⦌ (p := nerveMap (cellularForget k))
  let P : NerveSection (levelProjection k ⦋0⦌) D.diagram → Prop := fun s ↦
    P₀ (s.pullback (nerveMap j ▷ L)) ∧ ∀ l, (NerveSection.atPoint s l).IsLeftExtended j
  have hD : NerveSection.LeftExtensionData j P P₀ :=
    { restrict := fun _ h ↦ h.1
      leftExtended := fun _ h ↦ h.2
      of_leftExtended := fun _ h h' ↦ ⟨h, h'⟩
      exists_extension := fun s hs l ↦ by
        obtain ⟨z, -, hz, he⟩ := exists_imageComposite_extension hline hpres (hs l)
        exact ⟨z, hz, fun {m} x ↦ heq_of_eq
          (congrArg (fun y : NerveSection (nerveMap (cellularForget k)) D.diagram ↦ y.app x) he)⟩ }
  have : SSet.KanComplex (NerveSection.familySpace
      (nerveMap j ▷ L ≫ fst _ L ≫ nerveMap (Over.forget k).op) D.diagram P₀) :=
    kanComplex_imageCellularLevels hι k (op ⦋0⦌)
  have := (cellularOver k).fullyFaithfulι.op.full
  have := (cellularOver k).fullyFaithfulι.op.faithful
  let C := NerveSection.familySpace (levelProjection k ⦋0⦌) D.diagram P
  let mk : ∀ z : NerveSection (nerveMap (Over.forget k).op) D.diagram, z.IsLeftExtended j →
      IsImageCellular ι (k := k) (z.pullback (nerveMap j)) → C _⦋0⦌ := fun z hz hz₀ ↦
    ⟨z.pullback (fst (nerve (Over k)ᵒᵖ ⊗ L) (SSet.stdSimplex.obj ⦋0⦌) ≫ fst _ L),
      fun _ ↦ ⟨fun _ ↦ hz₀, fun _ ↦ hz⟩, fun e ⟨a, ha⟩ ↦ by
        obtain ⟨⟨x, y⟩, b⟩ := e
        obtain rfl : x = (nerve (Over k)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a.1 :=
          congrArg Prod.fst ha
        exact NerveSection.isEquivalenceEdge_app_degenerate z a.1⟩
  let y₀ := mk v hvl (hve.symm ▸ h₀)
  let x₀ := mk t ht h₀
  let res : C ⟶ _ := NerveSection.familyMap (nerveMap j ▷ L) hD.restrict
  have hres : res.app _ y₀ = res.app _ x₀ := Subtype.ext (congrArg
    (fun z : NerveSection (nerveMap (cellularForget k)) D.diagram ↦
      z.pullback (fst (nerve (CellularOver k)ᵒᵖ ⊗ L) (SSet.stdSimplex.obj ⦋0⦌) ≫ fst _ L)) hve)
  obtain ⟨pair, hpair, hends⟩ := SSet.exists_boundaryPair y₀ x₀
  obtain ⟨g, hg, -⟩ := NerveSection.exists_lift_familyMap_leftExtended
    (G := (Over.forget k).op) hD (fun x y h ↦ by
      obtain ⟨⟨x, _⟩⟩ := x
      obtain ⟨⟨y, _⟩⟩ := y
      obtain rfl : x = y := congrArg (fun z ↦ z.unop) h
      rfl) D.isQuasicategory (q := ⦋1⦌) pair _ (hpair res hres)
  let W := SSet.yonedaEquiv g
  let φ : nerve (Over k)ᵒᵖ ⟶ nerve (Over k)ᵒᵖ ⊗ L := lift (𝟙 _) (SSet.const r₀)
  let w : NerveSection (fst (nerve (Over k)ᵒᵖ) (Δ[1] : SSet.{0}) ≫
      nerveMap (Over.forget k).op) D.diagram := W.1.pullback (φ ▷ (Δ[1] : SSet.{0}))
  have hw : ∀ a : Fin 2, w.atParam (SSet.stdSimplex.obj₀Equiv.symm a) =
      NerveSection.atParam (p := nerveMap (Over.forget k).op)
        ((C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ a).op W).1.atParam r₀) r₀ := fun a ↦
    NerveSection.ext (funext fun q ↦ funext fun z ↦ eq_of_heq (NerveSection.app_heq W.1
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective rfl))))
  have hv₀ : w.atParam (SSet.stdSimplex.obj₀Equiv.symm 0) = v := by
    rw [hw 0, (hends g hg).1]
    rfl
  have ht₁ : w.atParam (SSet.stdSimplex.obj₀Equiv.symm 1) = t := by
    rw [hw 1, (hends g hg).2]
    rfl
  exact ht₁ ▸ IsImageComposite.of_family hι w
    (fun e ⟨a, ha⟩ ↦ W.2.2 ((φ ▷ _).app _ e) ⟨φ.app _ a,
      (congrArg (φ.app _) ha).trans (NatTrans.naturality_apply φ _ a)⟩)
    (hv₀.symm ▸ hv) _

/-- The levels of images of composite algebras are the left extensions of the levels of cellular
algebras in the image. -/
theorem leftExtensionData_imageComposite (k : MultiSimplex n) (b : SimplexCategory) :
    NerveSection.LeftExtensionData (G := (Over.forget k).op) (cellularOver k).ι.op
      (NerveSection.AtVertices (IsImageComposite ι) b (p := nerveMap (Over.forget k).op))
      (NerveSection.AtVertices (IsImageCellular ι) b (p := nerveMap (cellularForget k))) where
  restrict _ hs i := (hs i).cellular
  leftExtended s hs l := by
    obtain ⟨s', hs', he⟩ := hs l
    have h := (hs'.isCompositeAlgebra.isLeftExtended hline.hasStableLineColimits hs'.1).push ι
      R.isQuasicategory D.isQuasicategory hpres
    rw [he] at h
    exact h
  of_leftExtended s hs₀ hs l := isImageComposite_of_leftExtended hι hline hpres (hs l) (hs₀ l)
  exists_extension s hs l := by
    obtain ⟨z, -, hz, he⟩ := exists_imageComposite_extension hline hpres (hs l)
    exact ⟨z, hz, fun {m} x ↦ heq_of_eq
      (congrArg (fun y : NerveSection (nerveMap (cellularForget k)) D.diagram ↦ y.app x) he)⟩

/-- Restriction of images of composite levels to the cellular maps is a trivial Kan fibration. -/
theorem rlp_imageCompositeToCellular (k : MultiSimplex n) (b : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((imageCompositeToCellular ι k).app b) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨q⟩
  refine ⟨fun {f v} sq ↦ ?_⟩
  have : SSet.KanComplex (NerveSection.familySpace
      (nerveMap (cellularOver k).ι.op ▷ SSet.stdSimplex.obj b.unop ≫
        fst _ _ ≫ nerveMap (Over.forget k).op) D.diagram
      (NerveSection.AtVertices (IsImageCellular ι) b.unop
        (p := nerveMap (cellularForget k)))) :=
    kanComplex_imageCellularLevels hι k b
  have := (cellularOver k).fullyFaithfulι.op.full
  have := (cellularOver k).fullyFaithfulι.op.faithful
  obtain ⟨g, hg₁, hg₂⟩ := NerveSection.exists_lift_familyMap_leftExtended
    (G := (Over.forget k).op) (j := (cellularOver k).ι.op) (L := SSet.stdSimplex.obj b.unop)
    (leftExtensionData_imageComposite hι hline hpres k b.unop) (fun x y h ↦ by
      obtain ⟨⟨x, _⟩⟩ := x
      obtain ⟨⟨y, _⟩⟩ := y
      obtain rfl : x = y := congrArg (fun z ↦ z.unop) h
      rfl) D.isQuasicategory (q := ⦋q⦌) f v sq.w
  exact ⟨⟨{ l := g, fac_left := hg₁, fac_right := hg₂ }⟩⟩

omit hι in
/-- Images of stably composite algebras are stably composite, whatever colimits the target
has. -/
theorem IsImageComposite.isStablyComposite {k : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) D.diagram} (hs : IsImageComposite ι s) :
    s.IsStablyComposite := by
  obtain ⟨s', hs', rfl⟩ := hs
  refine ⟨fun e he hW ↦ SSet.isEquivalenceEdge_mk'_app (hs'.1 e he hW) _, fun k' h ↦ ?_⟩
  have h' := hs'.pullback h
  exact ((h'.isCompositeAlgebra.isLeftExtended hline.hasStableLineColimits h'.1).push ι
    R.isQuasicategory D.isQuasicategory hpres).isCompositeAlgebra D.isQuasicategory

end Canon
