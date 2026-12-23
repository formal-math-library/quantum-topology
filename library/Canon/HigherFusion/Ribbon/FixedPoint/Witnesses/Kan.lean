import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FacetFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ParameterSections
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FirstVertex

/-!
# Rigid braided categories form a Kan complex

A horn of families of calculi is a diagram on the framings over the horn.  Its sections over the horn
are a calculus, which has the same values as the diagram, so that the diagram is weakly equivalent to
a constant family and extends to the whole simplex.

## Main result

* `Supplements.kanComplex_brd`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord HigherFusion
open Published3 (IsInjectivelyFibrant)

universe u

noncomputable section

namespace Supplements

variable {n : ℕ} {i : Fin (n + 2)}

/-- The simplices of the horn at a vertex are the operators in the facets opposite to the others. -/
theorem mem_horn_iff_isInFacets {m : SimplexCategoryᵒᵖ} (s : (Δ[n + 1] : SSet.{u}).obj m) :
    s ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m ↔
      IsInFacets {i}ᶜ (SSet.stdSimplex.asOrderHom s) := by
  rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  exact exists_congr fun j => ⟨fun h => ⟨fun e => h (.inr e), fun e => h (.inl e)⟩,
    fun h e => e.elim h.2 h.1⟩

/-! ### Equivalence with a constant family -/

/-- The operator to the point. -/
abbrev toPoint (p : SimplexCategory) : p ⟶ ⦋0⦌ := SimplexCategory.const p ⦋0⦌ 0

/-- The simplex of the horn of a framing over it. -/
def hornSimplex (i : Fin (n + 2)) :
    (facetFramings {i}ᶜ).toFunctor ⟶ pictureParam.op ⋙ (Λ[n + 1, i] : SSet.{0}) where
  app J := ↾fun x => ⟨SSet.stdSimplex.objEquiv.symm
    (show ⦋J.unop.cell.dim⦌ ⟶ ⦋n + 1⦌ from SimplexCategory.Hom.mk x.1.2),
      (mem_horn_iff_isInFacets _).2 x.2⟩

/-- A framing over the horn is a framing over a point with a simplex of the horn. -/
theorem bijective_hornSimplex (i : Fin (n + 2)) (J : PictureCellᵒᵖ) :
    Function.Bijective fun x : (facetFramings {i}ᶜ).toFunctor.obj J =>
      (((facetFramings {i}ᶜ).ι ≫ solidFramings.map (toPoint _)).app J x,
        (hornSimplex i).app J x) :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun z => z.1.1) h)
      (congrArg (fun z : (solidFramings ⦋0⦌).obj J × (Λ[n + 1, i] : SSet.{0}).obj
        (pictureParam.op.obj J) => SSet.stdSimplex.asOrderHom z.2.1) h)),
    fun z => ⟨⟨(z.1.1, SSet.stdSimplex.asOrderHom z.2.1), (mem_horn_iff_isInFacets _).1 z.2.2⟩,
      Prod.ext (Prod.ext rfl (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _))) rfl⟩⟩

/-- Horns are contractible. -/
theorem isWeakEquivalence_toUnit_horn (i : Fin (n + 2)) :
    IsWeakEquivalence (toUnit (Λ[n + 1, i] : SSet.{0})) := by
  have : IsIso (toUnit (Δ[0] : SSet.{0})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h : IsWeakEquivalence (toUnit (Δ[n + 1] : SSet.{0})) := .of_comp_left (.of_anodyneExtensions
    (FurtherTheory.AnimatedEquivalence.anodyneExtensions_firstVertex.{0} (n + 1)))
      ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr
        (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{0}))))
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr
    ((IsWeakEquivalence.of_anodyneExtensions (SSet.anodyneExtensions.horn_ι i)).comp h)

/-- **A family of calculi over a horn is equivalent to a constant one.** -/
theorem exists_constantFamily {G : (facetFramings {i}ᶜ).toFunctor.Elements ⥤ SSet.{0}}
    (hG : ∀ (p : SimplexCategory) (b : p ⟶ ⦋n + 1⦌) (hb : IsInFacets {i}ᶜ b.toOrderHom),
      IsCalculusFamily (CategoryOfElements.map (facetFramings.over b hb) ⋙ G)) :
    ∃ (N : (solidFramings ⦋n + 1⦌).Elements ⥤ SSet.{0})
      (v : G ⟶ CategoryOfElements.map (facetFramings {i}ᶜ).ι ⋙ N),
        IsCalculusFamily N ∧ ∀ x, IsWeakEquivalence (v.app x) := by
  have hI := isInjectivelyFibrant_facetDiagram hG
  have hc : IsLocallyConstant G := isLocallyConstant_facetDiagram hG
  have hX := isWeakEquivalence_toUnit_horn i
  have hb : IsInFacets {i}ᶜ (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).toOrderHom :=
    (exists_ne i).imp fun j hj => ⟨hj, fun ⟨_, hk⟩ => hj hk.symm⟩
  have hN := isCalculusFamily_sectionsOver (bijective_hornSimplex i) hX hI hc
    (s := facetFramings.over _ hb) (congrArg solidFramings.map (Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i ≫ toPoint _) (𝟙 _))) (hG _ _ hb)
  let N : Brd _⦋n + 1⦌ := Brd.map (toPoint ⦋n + 1⦌).op (⟨_, hN⟩ : Brd _⦋0⦌)
  obtain ⟨v, hv⟩ := exists_inverse (isInjectivelyFibrant_elements N.2.1)
    (show CategoryOfElements.map (facetFramings {i}ᶜ).ι ⋙ N.1 ⟶ G from
      (sectionsOver.counit (bijective_hornSimplex i)).app G)
    (isWeakEquivalence_sectionsOver_counit _ hI hX hc)
  exact ⟨N.1, v, N.2, hv⟩

/-- **Rigid braided categories form a Kan complex.** -/
theorem kanComplex_brd : SSet.KanComplex Brd := by
  refine CobordismLurie.Equivariant.kanComplex_of_hornFilling fun n i σ₀ => ?_
  obtain ⟨G, hG⟩ := exists_facetDiagram (J := {i}ᶜ)
    (fun {p} b hb => (σ₀.app (op p)
      ⟨SSet.stdSimplex.objEquiv.symm b, (mem_horn_iff_isInFacets _).2 hb⟩).1)
    fun θ b hb => congrArg Subtype.val (NatTrans.naturality_apply σ₀ θ.op
      ⟨SSet.stdSimplex.objEquiv.symm b, (mem_horn_iff_isInFacets _).2 hb⟩)
  have hG' (p : SimplexCategory) (b : p ⟶ ⦋n + 1⦌) (hb : IsInFacets {i}ᶜ b.toOrderHom) :
      IsCalculusFamily (CategoryOfElements.map (facetFramings.over b hb) ⋙ G) := by
    rw [hG]
    exact Subtype.property _
  obtain ⟨N, v, hN, hv⟩ := exists_constantFamily hG'
  obtain ⟨F, u, hF, hu, rfl, -⟩ := exists_extension_of_isWeakEquivalence (facetFramings {i}ᶜ)
    (isInjectivelyFibrant_facetDiagram hG') hN.1 v hv
  refine ⟨SSet.yonedaEquiv.symm (⟨F, hN.of_isWeakEquivalence' hF u hu⟩ : Brd _⦋n + 1⦌),
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_⟩
  obtain ⟨s, hs⟩ := s
  obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  exact hG b ((mem_horn_iff_isInFacets _).1 hs)

end Supplements
