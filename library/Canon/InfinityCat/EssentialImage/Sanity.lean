import Canon.InfinityCat.EssentialImage
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Tests for essential images

Examples in ordinary categories and in the infinity-category of spaces, the agreement with the
essential image of an ordinary functor and with isomorphism in the homotopy category, and the
properties of the inclusion: it is fully faithful and an isofibration.
-/

namespace InfinityCat.EssentialImageSanity

open CategoryTheory SSet Simplicial Opposite

universe u

variable {C D : SSet.{u}}

/-- An object is in the essential image exactly when a value maps to it by an invertible edge. -/
theorem mem_essentialImage_iff (F : C ⟶ D) (d : D _⦋0⦌) :
    d ∈ (essentialImage F).obj (op ⦋0⦌) ↔
      ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e :=
  vertex_mem_fullSubcomplex_iff _

/-- Values are in the essential image. -/
theorem app_mem_essentialImage (F : C ⟶ D) (c : C _⦋0⦌) :
    F.app _ c ∈ (essentialImage F).obj (op ⦋0⦌) :=
  (mem_essentialImage_iff F _).2 ⟨c, Edge.id _, isInvertibleEdge_id _⟩

/-- The essential image of the identity is everything. -/
theorem essentialImage_id (C : SSet.{u}) : essentialImage (𝟙 C) = ⊤ := by
  refine top_le_iff.1 fun Δ x _ v => ?_
  exact ⟨C.map v.op x, Edge.id _, isInvertibleEdge_id _⟩

/-- The inclusion of the object `0` of the category `[1]`. -/
noncomputable def zeroInWalkingArrow :
    (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) :=
  SSet.const (nerveEquiv.symm 0)

/-- The object `1` of `[1]` receives an arrow from `0`, but not an invertible one. -/
theorem one_not_mem_essentialImage :
    nerveEquiv.symm (1 : Fin 2) ∉ (essentialImage zeroInWalkingArrow).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨c, e, g, l, ⟨s⟩, -⟩ := (mem_essentialImage_iff _ _).1 h
  have h₁ : (1 : Fin 2) ≤ 0 := (nerve.homEquiv g).le
  exact absurd h₁ (by decide)

/-- The arrow from `0` to `1` is in `[1]`, so reachability does not suffice. -/
theorem exists_edge_zero_one :
    Nonempty (Edge (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1)) :=
  ⟨nerve.edgeMk (homOfLE (by decide))⟩

/-- The inclusion of the object `false` of the category with two isomorphic objects. -/
noncomputable def falseInCodiscrete :
    (Δ[0] : SSet.{0}) ⟶ nerve (Codiscrete Bool) :=
  SSet.const (nerveEquiv.symm (Codiscrete.mk false))

/-- An object isomorphic to a value is in the essential image, although it is no value. -/
theorem true_mem_essentialImage :
    nerveEquiv.symm (Codiscrete.mk true) ∈
      (essentialImage falseInCodiscrete).obj (op ⦋0⦌) := by
  let f : Codiscrete.mk false ⟶ Codiscrete.mk true := (Codiscrete.iso _ _).hom
  let g : Codiscrete.mk true ⟶ Codiscrete.mk false := (Codiscrete.iso _ _).inv
  have hfg : Nonempty (Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g)
      (nerve.edgeMk (𝟙 (Codiscrete.mk false)))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 (Codiscrete.iso _ _).hom_inv_id
  have hgf : Nonempty (Edge.CompStruct (nerve.edgeMk g) (nerve.edgeMk f)
      (nerve.edgeMk (𝟙 (Codiscrete.mk true)))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 (Codiscrete.iso _ _).inv_hom_id
  rw [nerve.edgeMk_id] at hfg hgf
  exact (mem_essentialImage_iff _ _).2
    ⟨stdSimplex.obj₀Equiv.symm 0, nerve.edgeMk f, nerve.edgeMk g, nerve.edgeMk g, hfg, hgf⟩

/-! ### The essential image of an ordinary functor -/

/-- For a functor of ordinary categories the objects are those of the ordinary essential image. -/
theorem mem_essentialImage_nerveMap_iff {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) (b : (nerve B) _⦋0⦌) :
    b ∈ (essentialImage (nerveMap F)).obj (op ⦋0⦌) ↔ F.essImage (nerveEquiv b) := by
  refine (mem_essentialImage_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨c, e, he⟩
    exact ⟨nerveEquiv c, ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_homEquiv e).1 he)⟩⟩
  · rintro ⟨a, ⟨i⟩⟩
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    rw [Equiv.apply_symm_apply] at i
    have h : ∀ x : (nerve B) _⦋0⦌, x = nerveEquiv.symm (F.obj a) →
        ∃ e : Edge x (nerveEquiv.symm b), IsInvertibleEdge e := by
      rintro _ rfl
      exact ⟨nerve.edgeMk i.hom, isInvertibleEdge_edgeMk_of_isIso i.hom⟩
    exact ⟨nerveEquiv.symm a, h _ (nerveEquiv.injective rfl)⟩

/-- For a functor of ordinary categories the essential image is the nerve of the ordinary one. -/
theorem essentialImage_nerveMap {A B : Type u} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) :
    essentialImage (nerveMap F) = Subcomplex.range (nerveMap F.essImage.ι) := by
  refine le_antisymm (fun Δ x hx => ?_) (range_le_fullSubcomplex _ fun x => ?_)
  · have h (i : Fin (Δ.unop.len + 1)) : F.essImage (x.obj i) :=
      (mem_essentialImage_nerveMap_iff F _).1
        ((vertex_mem_fullSubcomplex_iff _).2 (hx (SimplexCategory.const _ _ i)))
    exact ⟨F.essImage.lift x h, rfl⟩
  · exact (vertex_mem_fullSubcomplex_iff _).1
      ((mem_essentialImage_nerveMap_iff F _).2 (nerveEquiv x).property)

/-! ### Quasicategories -/

/-- In a quasicategory the objects are those isomorphic to a value in the homotopy category. -/
theorem mem_essentialImage_iff_nonempty_iso [Quasicategory D] (F : C ⟶ D) (d : D _⦋0⦌) :
    d ∈ (essentialImage F).obj (op ⦋0⦌) ↔
      ∃ c : C _⦋0⦌, Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D)
        (F.app _ c) ≅ Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) d) := by
  refine (mem_essentialImage_iff F d).trans (exists_congr fun c => ⟨?_, ?_⟩)
  · rintro ⟨e, he⟩
    exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1 he)⟩
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
    exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ i.isIso_hom)⟩

/-- The essential image in a quasicategory is a quasicategory. -/
theorem quasicategory_essentialImage [Quasicategory D] (F : C ⟶ D) :
    Quasicategory (essentialImage F : SSet.{u}) :=
  quasicategory_fullSubcomplex _

/-- The inclusion of the essential image is fully faithful. -/
theorem isFullyFaithful_essentialImage_ι [Quasicategory D] (F : C ⟶ D) :
    IsFullyFaithful (essentialImage F).ι :=
  isFullyFaithful_fullSubcomplex_ι _

/-- The inclusion lifts against every map that reaches all vertices, such as the inclusion of the
boundary of a simplex of positive dimension. -/
theorem hasLiftingProperty_essentialImage_ι {U V : SSet.{u}} (i : U ⟶ V)
    (hi : Function.Surjective (i.app (op ⦋0⦌))) (F : C ⟶ D) :
    HasLiftingProperty i (essentialImage F).ι where
  sq_hasLift {f g} sq := by
    have hg : Subcomplex.range g ≤ essentialImage F := by
      refine range_le_fullSubcomplex g fun v => ?_
      obtain ⟨w, rfl⟩ := hi v
      have h : g.app _ (i.app _ w) = (f.app _ w).1 :=
        (congrArg (fun φ : U ⟶ D => φ.app _ w) sq.w).symm
      exact h ▸ (vertex_mem_fullSubcomplex_iff _).1 (f.app _ w).2
    exact ⟨⟨Subcomplex.lift g hg, (cancel_mono (essentialImage F).ι).1
      ((congrArg (i ≫ ·) (Subcomplex.lift_ι g hg)).trans sq.w.symm), Subcomplex.lift_ι g hg⟩⟩

/-- In a quasicategory the essential image is closed under equivalence. -/
theorem mem_essentialImage_of_isInvertibleEdge [Quasicategory D] (F : C ⟶ D) {d d' : D _⦋0⦌}
    {e : Edge d d'} (he : IsInvertibleEdge e) :
    d ∈ (essentialImage F).obj (op ⦋0⦌) ↔ d' ∈ (essentialImage F).obj (op ⦋0⦌) := by
  have key : ∀ {a b : D _⦋0⦌} {f : Edge a b}, IsInvertibleEdge f →
      a ∈ (essentialImage F).obj (op ⦋0⦌) → b ∈ (essentialImage F).obj (op ⦋0⦌) := by
    intro a b f hf ha
    obtain ⟨c, g, hg⟩ := (mem_essentialImage_iff F a).1 ha
    exact (mem_essentialImage_iff F b).2 ⟨c, exists_isInvertibleEdge_composite hg hf⟩
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ⟨key he, key (f := I.inv) ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩⟩

/-- The inclusion is an isofibration: an equivalence out of an object of the essential image is an
equivalence there. -/
theorem exists_isInvertibleEdge_lift [Quasicategory D] (F : C ⟶ D)
    (x : (essentialImage F : SSet.{u}) _⦋0⦌) {d : D _⦋0⦌} (e : Edge x.1 d)
    (he : IsInvertibleEdge e) :
    ∃ (y : (essentialImage F : SSet.{u}) _⦋0⦌) (f : Edge x y), IsInvertibleEdge f ∧
      f.edge.1 = e.edge := by
  have hd := (mem_essentialImage_of_isInvertibleEdge F he).1 x.2
  let e' : (essentialImage F : SSet.{u}) _⦋1⦌ :=
    ⟨e.edge, mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 x.2)
      ((vertex_mem_fullSubcomplex_iff _).1 hd)⟩
  exact ⟨⟨d, hd⟩, Edge.mk e' (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e') rfl
      (isInvertibleEdge_fullSubcomplex e' (isInvertibleEdge_of_edge_eq (f := e) rfl he)), rfl⟩

/-- Every functor factors uniquely through its essential image, and the factor is essentially
surjective. -/
theorem existsUnique_factorisation (F : C ⟶ D) :
    ∃! G : C ⟶ (essentialImage F : SSet.{u}), G ≫ (essentialImage F).ι = F ∧
      essentialImage G = ⊤ := by
  have hF : Subcomplex.range F ≤ essentialImage F :=
    range_le_fullSubcomplex F fun c => ⟨c, Edge.id _, isInvertibleEdge_id _⟩
  refine ⟨Subcomplex.lift F hF, ⟨Subcomplex.lift_ι _ _, top_le_iff.1 fun Δ x _ v => ?_⟩,
    fun G hG => (cancel_mono (essentialImage F).ι).1 (hG.1.trans (Subcomplex.lift_ι _ _).symm)⟩
  obtain ⟨c, e, he⟩ := x.2 v
  let e' : (essentialImage F : SSet.{u}) _⦋1⦌ :=
    ⟨e.edge, mem_fullSubcomplex_of_edge e ⟨c, Edge.id _, isInvertibleEdge_id _⟩ ⟨c, e, he⟩⟩
  exact ⟨c, Edge.mk e' (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e') rfl
      (isInvertibleEdge_fullSubcomplex e' (isInvertibleEdge_of_edge_eq (f := e) rfl he))⟩

/-- The essential image of the point in the infinity-category of spaces consists of the
contractible spaces. -/
theorem mem_essentialImage_point_iff (v : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    v ∈ (essentialImage (SSet.const kanComplexNerve.point :
        Δ[0] ⟶ infinityCategoryOfSpaces.{u})).obj (op ⦋0⦌) ↔
      ∃ x : (vertexKan v).obj _⦋0⦌, Nonempty (Homotopy (SSet.const x) (𝟙 (vertexKan v).obj)) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have hp : IsStronglyFinal kanComplexNerve.point.{u} :=
    (isStronglyFinal_iff_isHomTerminal _).2 isHomTerminal_pt.{u}
  rw [← FoundationalLemmas.SigmaInfinity.isHomTerminal_iff_exists_contraction,
    ← isStronglyFinal_iff_isHomTerminal, mem_essentialImage_iff]
  refine ⟨fun ⟨c, e, he⟩ => isStronglyFinal_of_isInvertibleEdge hp he, fun hv => ?_⟩
  obtain ⟨e⟩ := hv.nonempty_edge kanComplexNerve.point.{u}
  exact ⟨stdSimplex.obj₀Equiv.symm 0, e, hp.isInvertibleEdge hv e⟩

end InfinityCat.EssentialImageSanity
