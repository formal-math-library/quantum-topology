import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Dual
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.Replacement
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.UnitSection
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.VerticalArrows
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The choice of the unit algebra

A monoidal infinity-category `V` has a unit algebra, unique up to equivalence.  The simplicial
spaces of equivalences of a V-∞-category for two unit algebras are joined by degreewise trivial
fibrations.  So the map from the objects to the classifying space of equivalences is a weak
equivalence for one unit algebra if it is for the other: completeness does not depend on the choice.

## Main definitions and results

* `ComplementaryLemmas.degeneracies`: the map from the `0`-simplices of a simplicial space to its diagonal.
* `ComplementaryLemmas.exists_vertical_unit`: two unit algebras are equivalent.
* `ComplementaryLemmas.isWeakEquivalence_degeneracies_unit_iff`: the independence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.Straightening

noncomputable section

namespace ComplementaryLemmas

variable {N N' V W : SSet.{u}}

/-- A trivial fibration reflects coCartesian edges. -/
theorem isCocartesianEdge_comp_of_trivialFibrations {B : SSet.{u}} {t : W ⟶ V} {q : V ⟶ B}
    (ht : SSet.trivialFibrations t) {e : W _⦋1⦌} (he : IsCocartesianEdge q (t.app _ e)) :
    IsCocartesianEdge (t ≫ q) e := by
  intro n σ τ hσ sq
  have sq₁ : CommSq (σ ≫ t) Λ[n + 2, 0].ι q τ := ⟨by rw [Category.assoc]; exact sq.w⟩
  have := he n (σ ≫ t) τ (congrArg (t.app _) hσ) sq₁
  have := ht Λ[n + 2, 0].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq₂ : CommSq σ Λ[n + 2, 0].ι t sq₁.lift := ⟨sq₁.fac_left.symm⟩
  exact ⟨⟨⟨sq₂.lift, sq₂.fac_left, by rw [← Category.assoc, sq₂.fac_right, sq₁.fac_right]⟩⟩⟩

section Degeneracies

variable {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

variable (X) in
/-- The map from the space of `0`-simplices of a simplicial space to its diagonal that is given by
the degeneracies. -/
def degeneracies : X.obj (op ⦋0⦌) ⟶ CobordismProgram.Bisimplicial.diag.obj X where
  app n := (X.map (SimplexCategory.isTerminalZero.from n.unop).op).app n
  naturality n m φ := ConcreteCategory.hom_ext _ _ fun x => by
    change (X.map (SimplexCategory.isTerminalZero.from m.unop).op).app m
        ((X.obj (op ⦋0⦌)).map φ x) = (X.obj m).map φ ((X.map φ).app n
          ((X.map (SimplexCategory.isTerminalZero.from n.unop).op).app n x))
    rw [NatTrans.naturality_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      show (SimplexCategory.isTerminalZero.from n.unop).op ≫ φ =
        (SimplexCategory.isTerminalZero.from m.unop).op from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)]

theorem degeneracies_diag_map (α : X ⟶ Y) :
    degeneracies X ≫ CobordismProgram.Bisimplicial.diag.map α = α.app _ ≫ degeneracies Y :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom
    (NatTrans.congr_app (α.naturality (SimplexCategory.isTerminalZero.from n.unop).op) n) x

/-- The degeneracies of two simplicial spaces that are weakly equivalent in each degree. -/
theorem isWeakEquivalence_degeneracies_iff (α : X ⟶ Y)
    (hα : ∀ n, SSet.IsWeakEquivalence (α.app n)) :
    SSet.IsWeakEquivalence (degeneracies X) ↔ SSet.IsWeakEquivalence (degeneracies Y) := by
  simp only [Ulift.isWeakEquivalence_iff_higherCat] at hα ⊢
  have hd := CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map α hα
  have e := degeneracies_diag_map α
  exact ⟨fun h => (hα _).of_comp_left (e ▸ h.comp hd), fun h =>
    HigherCat.IsWeakEquivalence.of_comp_right hd (e ▸ (hα _).comp h)⟩

end Degeneracies

variable {q : V ⟶ deltaOpNerve.{u}}

/-- Two unit algebras of a monoidal infinity-category are equivalent. -/
theorem exists_vertical_unit (hq : IsPlanarInfinityOperad q) (hc : SSet.IsCocartesianFibration q)
    (I I' : MonoidalUnitSection q) : ∃ H : deltaOpNerve.{u} ⊗ Δ[1] ⟶ V,
      IsVerticalHomotopy q (𝟙 _) H ∧ ι₀ ≫ H = I.sec ∧ ι₁ ≫ H = I'.sec := by
  have h (J : MonoidalUnitSection q) : IsStronglyInitial (vertexOfMap (r := q) J.sec J.sec_comp) :=
    isStronglyInitial_unit hq J.sec_comp J.isCocartesian (𝟙 _) J.sec_comp
  obtain ⟨e⟩ := (h I).nonempty_edge (vertexOfMap (r := q) I'.sec I'.sec_comp)
  have he : IsInvertibleEdge (Edge.mk' e.edge) :=
    isInvertibleEdge_of_edge_eq (f := e) rfl ((h I).isInvertibleEdge (h I') e)
  exact ⟨e.edge.1, ⟨e.edge.2, isCoCartesianEdge_component_of_invertible
    (isCoCartesianFibration_of_isCocartesianFibration hc) _ he⟩, FurtherTheory.ι_comp_edge e⟩

section Replacement

variable {ρ : N ⟶ deltaOpNerve.{u}} {ρ' : N' ⟶ deltaOpNerve.{u}} {S : SSet.{u}} [S.KanComplex]
  {c : (enrichedCategoriesOn S ρ) _⦋0⦌} {c' : (enrichedCategoriesOn S ρ') _⦋0⦌} (t : N' ⟶ N)
  (ht : t ≫ ρ = ρ') (I' : MonoidalUnitSection ρ') (I : MonoidalUnitSection ρ)
  (hI : I'.sec ≫ t = I.sec) (hc : (⟨S, ‹_›, c'⟩ : CategoricalAlgebraOnSpace ρ').toHom ≫ t =
    (⟨S, ‹_›, c⟩ : CategoricalAlgebraOnSpace ρ).toHom)

include hI in
/-- The trivial categories of two unit algebras that correspond. -/
theorem toHom_trivialCategory_comp (T : SSet.{u}) [T.KanComplex] :
    (trivialCategory I' T).toHom ≫ t = (trivialCategory I T).toHom := by
  rw [toHom_trivialCategory, toHom_trivialCategory]
  exact (Category.assoc _ _ _).trans (congrArg (operatorsOnSpace T ≫ ·) hI)

/-- The map of simplicial spaces of equivalences induced by a functor `t : V' ⟶ V`. -/
def pushEquivalences : EquivalenceSpaces I' ⟨S, ‹_›, c'⟩ ⟶ EquivalenceSpaces I ⟨S, ‹_›, c⟩ where
  app _ := functorSpace.push t ht (toHom_trivialCategory_comp t I' I hI _) hc
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    FunctorFamily.ext rfl (Category.assoc _ _ _)

include ht hI hc in
/-- The classifying space of equivalences when V is replaced along a trivial fibration. -/
theorem isWeakEquivalence_degeneracies_iff_of_push (h : SSet.trivialFibrations t) :
    SSet.IsWeakEquivalence (degeneracies (EquivalenceSpaces I' ⟨S, ‹_›, c'⟩)) ↔
      SSet.IsWeakEquivalence (degeneracies (EquivalenceSpaces I ⟨S, ‹_›, c⟩)) :=
  isWeakEquivalence_degeneracies_iff (pushEquivalences t ht I' I hI hc) fun _ =>
    isWeakEquivalence_of_trivialFibrations (functorSpace.trivialFibrations_push t ht _ hc h)

end Replacement

/-- The functor of an algebra given by a functor. -/
theorem toHom_ofHom {S : SSet.{u}} [S.KanComplex] {F : operatorsOn S ⟶ V}
    (hF : F ≫ q = operatorsOnSpace S)
    (hI : ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e → IsPlanarInertEdge q (F.app _ e)) :
    (⟨S, ‹_›, enrichedCategoriesOn.ofHom S F hF hI⟩ : CategoricalAlgebraOnSpace q).toHom = F := by
  change relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F
  rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, Limits.pullback.lift_fst, MonoidalClosed.uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- The functor of a V-∞-category preserves inert edges. -/
theorem isPlanarInertEdge_toHom_app (C : CategoricalAlgebraOnSpace q) {e : (operatorsOn C.obj) _⦋1⦌}
    (he : IsPlanarInertEdge (operatorsOnSpace C.obj) e) :
    IsPlanarInertEdge q (C.toHom.app _ e) := by
  have h := C.alg.2
  simp only [planarOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
    Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := h
  exact hB _ hxB e he

/-- **Completeness does not depend on the unit algebra** of a monoidal infinity-category. -/
theorem isWeakEquivalence_degeneracies_unit_iff (hq : IsPlanarInfinityOperad q)
    (hc : SSet.IsCocartesianFibration q) (I I' : MonoidalUnitSection q)
    (C : CategoricalAlgebraOnSpace q) :
    SSet.IsWeakEquivalence (degeneracies (EquivalenceSpaces I C)) ↔
      SSet.IsWeakEquivalence (degeneracies (EquivalenceSpaces I' C)) := by
  have hq' := isCoCartesianFibration_of_isCocartesianFibration hc
  have hs := verticalArrows.trivialFibrations_source hq'
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_vertical_unit hq hc I I'
  let J : MonoidalUnitSection (verticalArrows.source q ≫ q) :=
    { sec := verticalArrows.ofHomotopy H hH
      sec_comp := by rw [verticalArrows.ofHomotopy_source_assoc, ← Category.assoc, hH₀, I.sec_comp]
      isCocartesian := fun e => isCocartesianEdge_comp_of_trivialFibrations hs (by
        rw [← NatTrans.comp_app_apply, verticalArrows.ofHomotopy_source, hH₀]
        exact I.isCocartesian e) }
  let F := C.toHom ≫ verticalArrows.constant hq'
  have hF : F ≫ verticalArrows.source q ≫ q = operatorsOnSpace C.obj := by
    rw [Category.assoc, verticalArrows.constant_source_assoc, toHom_comp]
  have hF₀ : F ≫ verticalArrows.source q = C.toHom := by
    rw [Category.assoc, verticalArrows.constant_source, Category.comp_id]
  have hF₁ : F ≫ verticalArrows.target q = C.toHom := by
    rw [Category.assoc, verticalArrows.constant_target, Category.comp_id]
  have hFI (e) (he : IsPlanarInertEdge (operatorsOnSpace C.obj) e) :
      IsPlanarInertEdge (verticalArrows.source q ≫ q) (F.app _ e) := by
    have h := isPlanarInertEdge_toHom_app C he
    rw [← hF₀] at h
    exact ⟨h.1, isCocartesianEdge_comp_of_trivialFibrations hs h.2⟩
  have := C.kan
  have hc := toHom_ofHom hF hFI
  exact (isWeakEquivalence_degeneracies_iff_of_push (c := C.alg) (verticalArrows.source q) rfl J I
    ((verticalArrows.ofHomotopy_source H hH).trans hH₀) ((congrArg (· ≫ _) hc).trans hF₀)
    hs).symm.trans (isWeakEquivalence_degeneracies_iff_of_push (c := C.alg)
      (verticalArrows.target q) (verticalArrows.target_comp q) J I'
      ((verticalArrows.ofHomotopy_target H hH).trans hH₁) ((congrArg (· ≫ _) hc).trans hF₁)
      (verticalArrows.trivialFibrations_target hq'))

end ComplementaryLemmas

end
