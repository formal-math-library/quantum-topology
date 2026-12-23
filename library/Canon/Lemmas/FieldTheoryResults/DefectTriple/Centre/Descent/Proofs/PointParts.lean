/-
The parts over a point landing in parts are contractible.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SectionCover

/-!
# The parts over a point landing in parts are contractible

Let the maps in a part map by a fibration which is a weak equivalence to a Kan complex, with the
maps over a point of the whole those over a point there.  Then the simplices of the fibre which
land in the part and have values over the point form a contractible Kan complex.

## Main results

* `SSet.coneSlice.contractible_pointPart_preimage`, `SSet.coneSlice.contractible_pointPart`
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon.coherentNerve (cubeSpace cubeUnit cubePart)

universe w v u

noncomputable section

namespace SSet

/-- The fibres of a fibration which is a weak equivalence to a Kan complex are contractible. -/
theorem contractible_preimage_ofSimplex {M F : SSet.{u}} [KanComplex F] (η : M ⟶ F) [Fibration η]
    (hη : Canon.IsWeakEquivalence η) (p : F _⦋0⦌) :
    KanComplex ((Subcomplex.ofSimplex p).preimage η : SSet.{u}) ∧
      Canon.IsWeakEquivalence (toPt_o ((Subcomplex.ofSimplex p).preimage η : SSet.{u})) := by
  refine ⟨Canon.kanComplex_preimage_ofSimplex η p, ?_⟩
  have h := Canon.IsWeakEquivalence.fromPreimage_ofSimplex (f := 𝟙 F) (g := η) (φ := η)
    (Category.comp_id η) hη p
  let P₁ := (Subcomplex.ofSimplex p).preimage (𝟙 F)
  have : IsIso (toPt_o (P₁ : SSet.{u})) := by
    refine ⟨Subcomplex.lift (SSet.const p) (by
      rintro m - ⟨x, rfl⟩
      exact (Subcomplex.ofSimplex p).map _ (Subcomplex.mem_ofSimplex_obj p)), ?_,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
    refine Eq.trans ?_ hg
    show F.map (SimplexCategory.const m.unop ⦋0⦌ 0).op p = _
    rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)]
  have := h.comp (Canon.IsWeakEquivalence.of_isIso (toPt_o (P₁ : SSet.{u})))
  rwa [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPt_o (P₁ : SSet.{u})) (toPt_o _)] at this

/-- A part inside the image of a monomorphism is contractible with its preimage. -/
theorem contractible_of_preimage {A S : SSet.{u}} (i : A ⟶ S) [Mono i] (H : S.Subcomplex)
    (hH : H ≤ Subcomplex.range i) [KanComplex (H.preimage i : SSet.{u})]
    (h : Canon.IsWeakEquivalence (toPt_o (H.preimage i : SSet.{u}))) :
    KanComplex (H : SSet.{u}) ∧ Canon.IsWeakEquivalence (toPt_o (H : SSet.{u})) := by
  let j : (H.preimage i : SSet.{u}) ⟶ (H : SSet.{u}) := H.fromPreimage i
  have : IsIso j := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun m ↦ (isIso_iff_bijective _).2 ⟨fun x x' e ↦ Subtype.ext ?_, fun z ↦ ?_⟩
    · exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 ‹Mono i› m)
        (congrArg Subtype.val e)
    · obtain ⟨x, hx⟩ := hH m z.2
      exact ⟨⟨x, show i.app m x ∈ H.obj m from hx ▸ z.2⟩, Subtype.ext hx⟩
  refine ⟨Canon.kanComplex_of_iso (asIso j), (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso j)).1 ?_⟩
  rwa [stdSimplex.isTerminalObj₀.hom_ext (j ≫ toPt_o (H : SSet.{u})) (toPt_o _)]

namespace coneSlice

open overVertex (fullSlice)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
  {a : (Δ[0] : SSet.{max w v}) ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})}
  {F : SSet.{max w v}} (η : homSpace (underVertex a) y ⟶ F) (p : F _⦋0⦌)

/-- The simplices over a point landing in parts form a contractible Kan complex when the parts
map by a trivial fibration to a Kan complex with the same fibre over a point. -/
theorem contractible_pointPart_preimage
    (P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex)
    {F' : SSet.{max w v}} [KanComplex F']
    {η' : (upPart.{w} (P (point (underVertex a))) : SSet.{max w v}) ⟶ F'} {p' : F' _⦋0⦌}
    (hη' : (Subcomplex.ofSimplex p').preimage η' =
      (Subcomplex.ofSimplex p).preimage ((upPart.{w} (P (point (underVertex a)))).ι ≫ η))
    [Fibration η'] (hw : Canon.IsWeakEquivalence η') :
    KanComplex ((pointPart η p).preimage (landingIn (Q := Q) P).ι : SSet.{max w v}) ∧
      Canon.IsWeakEquivalence
        (toPt_o ((pointPart η p).preimage (landingIn (Q := Q) P).ι : SSet.{max w v})) := by
  let L := landingIn (y := y) (Q := Q) P
  let π := toPart (fullSlice y Q) le_rfl
  let i := (vertexFibre (L.ι ≫ π) a).ι
  have hsub : (pointPart η p).preimage L.ι ≤ Subcomplex.range i := fun m z hz ↦ ⟨⟨z,
    (mem_vertexFibre_iff_app_eq (L.ι ≫ π) a z).2 (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointPart_ι_toPart η p) m) ⟨_, hz⟩)⟩, rfl⟩
  obtain ⟨hK, hc⟩ := contractible_preimage_ofSimplex η' hw p'
  have : KanComplex ((Subcomplex.ofSimplex p).preimage
      ((upPart.{w} (P (point (underVertex a)))).ι ≫ η) : SSet.{max w v}) := hη' ▸ hK
  obtain ⟨eW, heW⟩ := exists_landingFibre_lift (y := y) P a
  obtain ⟨hKan, hpre, hHw⟩ := isWeakEquivalence_fromPreimage_cubePart
    (j := (fullFibreCubeIso (y := y) a).inv ≫ (vertexFibre π a).ι)
    (i := i ≫ L.ι) (η := η) (p := p) (range_landingFibre P a)
    (H := ((pointPart η p).preimage L.ι).preimage i) rfl eW heW
  refine contractible_of_preimage i _ hsub ?_
  rw [← hη'] at hpre
  rw [← hpre] at hc
  refine (Canon.IsWeakEquivalence.comp_iff_right hHw).1 ?_
  rwa [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPt_o _) (toPt_o _)]

/-- The part over a point is contractible when the maps to the space of the point form a trivial
fibration. -/
theorem contractible_pointPart [KanComplex F] [Fibration η]
    (hw : Canon.IsWeakEquivalence η) :
    KanComplex (pointPart (Q := Q) η p : SSet.{max w v}) ∧
      Canon.IsWeakEquivalence (toPt_o (pointPart (Q := Q) η p : SSet.{max w v})) := by
  let P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex := fun _ ↦ ⊤
  let M := upPart.{w} (P (point (underVertex a)))
  have : IsIso M.ι := by
    rw [show M = ⊤ from top_le_iff.1 fun _ _ _ ↦ trivial]
    infer_instance
  have : Fibration (M.ι ≫ η) := inferInstance
  obtain ⟨hK, hc⟩ := contractible_pointPart_preimage (Q := Q) η p P (η' := M.ι ≫ η) (p' := p)
    rfl ((Canon.IsWeakEquivalence.of_isIso _).comp hw)
  exact contractible_of_preimage (landingIn (Q := Q) P).ι (pointPart η p)
    (fun m z _ ↦ ⟨⟨z, fun _ _ _ ↦ trivial⟩, rfl⟩) hc

end coneSlice

end SSet
