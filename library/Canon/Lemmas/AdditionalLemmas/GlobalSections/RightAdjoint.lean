import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.AdditionalLemmas.GlobalSections.OperatorTuples
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver

/-!
# The right adjoint of a symmetric monoidal functor

By Segal's condition a symmetric monoidal functor is, over `{1, …, n}`, the `n`-th power of its
underlying functor.  So a right adjoint of the underlying functor gives one over pointed finite sets
(Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `AdditionalLemmas.exists_adjunction_pi`: powers of an adjunction.
* `AdditionalLemmas.exists_adjunction_isOver`: the right adjoint over pointed finite sets.
* `AdditionalLemmas.isOperadMap_rightAdjoint`: it is a map of infinity-operads.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Operators

namespace AdditionalLemmas

/-- Powers of an adjunction. -/
theorem exists_adjunction_pi {ι : Type} {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) [Quasicategory (∏ᶜ fun _ : ι => C.obj)]
    [Quasicategory (∏ᶜ fun _ : ι => D.obj)] :
    Nonempty (InfinityCat.Adjunction (C := ⟨∏ᶜ fun _ : ι => C.obj, inferInstance⟩)
      (D := ⟨∏ᶜ fun _ : ι => D.obj, inferInstance⟩)
      (ObjectProperty.homMk (Limits.Pi.map fun _ => F.hom))
      (ObjectProperty.homMk (Limits.Pi.map fun _ => G.hom))) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
  obtain ⟨τ, k₂, k₀, k₁⟩ := adj.right_triangle
  refine ⟨{
    unit := Pi.lift fun i => Pi.π _ i ▷ Δ[1] ≫ adj.unit
    counit := Pi.lift fun i => Pi.π _ i ▷ Δ[1] ≫ adj.counit
    ι₀_unit := Pi.hom_ext _ _ fun i => ?_
    ι₁_unit := Pi.hom_ext _ _ fun i => ?_
    ι₀_counit := Pi.hom_ext _ _ fun i => ?_
    ι₁_counit := Pi.hom_ext _ _ fun i => ?_
    left_triangle := ⟨Pi.lift fun i => Pi.π _ i ▷ Δ[2] ≫ σ, Pi.hom_ext _ _ fun i => ?_,
      Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_⟩
    right_triangle := ⟨Pi.lift fun i => Pi.π _ i ▷ Δ[2] ≫ τ, Pi.hom_ext _ _ fun i => ?_,
      Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_⟩ }⟩
  · rw [Category.assoc, Pi.lift_π, ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Pi.lift_π, ι₁_comp_assoc, adj.ι₁_unit]
    simp
  · rw [Category.assoc, Pi.lift_π, ι₀_comp_assoc, adj.ι₀_counit]
    simp
  · rw [Category.assoc, Pi.lift_π, ι₁_comp_assoc, adj.ι₁_counit, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Pi.lift_π, whisker_exchange_assoc, h₂]
    simp
  · rw [Category.assoc, Pi.lift_π, whisker_exchange_assoc, h₀, Category.assoc, Pi.lift_π]
    exact congrArg (· ▷ Δ[1] ≫ adj.counit) (Limits.Pi.map_π (fun _ => F.hom) i).symm
  · rw [Category.assoc, Pi.lift_π, whisker_exchange_assoc, h₁]
    simp
  · rw [Category.assoc, Pi.lift_π, whisker_exchange_assoc, k₂, Category.assoc, Pi.lift_π]
    exact congrArg (· ▷ Δ[1] ≫ adj.unit) (Limits.Pi.map_π (fun _ => G.hom) i).symm
  · rw [Category.assoc, Pi.lift_π, whisker_exchange_assoc, k₀]
    simp
  · rw [Category.assoc, Pi.lift_π, whisker_exchange_assoc, k₁]
    simp

/-- Squares that commute up to natural equivalence give one on the powers. -/
theorem areNaturallyEquivalent_pi {ι : Type} {A B C D : SSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    {T : ι → (A ⟶ C)} {T' : ι → (B ⟶ D)}
    (h : ∀ i, AreNaturallyEquivalent (f ≫ T' i) (T i ≫ g)) :
    AreNaturallyEquivalent (f ≫ Pi.lift T') (Pi.lift T ≫ Limits.Pi.map fun _ => g) := by
  convert AreNaturallyEquivalent.pi_lift h <;> exact Pi.hom_ext _ _ fun i => by simp

variable {M N : SSet.QCat.{u}} {p : M.obj ⟶ NFin.{u}} {q : N.obj ⟶ NFin.{u}}

/-- **A right adjoint over pointed finite sets.**  A symmetric monoidal functor whose underlying
functor has a right adjoint has one over pointed finite sets. -/
theorem exists_adjunction_isOver (hp : IsSymmetricMonoidal p) (hq : IsSymmetricMonoidal q)
    {F : M ⟶ N} (hF : IsSymMonFunctor p q F.hom) [Quasicategory (underlying p : SSet.{u})]
    [Quasicategory (underlying q : SSet.{u})]
    {G₀ : (⟨(underlying q : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(underlying p : SSet.{u}), inferInstance⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F.hom hF.1 (NFin.pt 1))) G₀) :
    ∃ (G : N ⟶ M) (adj : InfinityCat.Adjunction F G), adj.IsOver p q := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hq.isCoCartesianFibration.1
  refine (exists_adjunction_isOver_of_fibres (r := q) (ρ := 𝟙 _) F (Category.comp_id _) hF.1
    (hF.1.symm ▸ isIsofibration_of_isCoCartesianFibration hp.isCoCartesianFibration)
    hp.isCoCartesianFibration hq.isCoCartesianFibration hF.2 fun s => ?_).imp
    fun G ⟨A, hA⟩ => ⟨A, hF.1 ▸ hA⟩
  obtain ⟨n, rfl⟩ : ∃ n, NFin.pt n = s :=
    let ⟨⟨n⟩, h⟩ := nerveEquiv.symm.surjective s
    ⟨n, h⟩
  obtain ⟨T, hT, hE⟩ := hp.segal n
  obtain ⟨T', hT', hE'⟩ := hq.segal n
  have := hE.2.1
  have := hE'.2.1
  obtain ⟨a⟩ := exists_adjunction_pi (ι := Fin n) adj
  have hsq := areNaturallyEquivalent_pi fun i =>
    (hT i).areNaturallyEquivalent_fibreMap hq.isCoCartesianFibration F.hom hF.1 hF.2 (hT' i)
  obtain ⟨G, ⟨A⟩⟩ := exists_rightAdjoint_of_equivalence (C := ⟨_, hE.1⟩) (D := ⟨_, hE'.1⟩)
    (ObjectProperty.homMk (fibreMap F.hom hF.1 (NFin.pt n))) a
    (ΦC := ObjectProperty.homMk (Pi.lift T)) (ΦD := ObjectProperty.homMk (Pi.lift T')) hE hE' hsq
  refine ⟨hE.1, hE'.1, G, A, fun y => isInvertibleEdge_of_edge_eq (f := Edge.id _)
    (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ _) _) _).symm)
    (isInvertibleEdge_id (NFin.pt n))⟩
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map θ.op (NFin.pt n)) (Subsingleton.elim _ _)

section

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F)
  {G : (⟨D.total, inferInstance⟩ : QCat.{u}) ⟶ ⟨C.total, inferInstance⟩}
  {adj : InfinityCat.Adjunction (ObjectProperty.homMk F) G}

include hF in
/-- **The right adjoint is a map of infinity-operads.** -/
theorem isOperadMap_rightAdjoint (h : adj.IsOver C.proj D.proj) :
    IsOperadMap D.proj C.proj G.hom := by
  have hG (x) : C.proj.app _ (G.hom.app _ x) = D.proj.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1 (op ⦋1⦌)) x
  refine ⟨h.2.1, fun e he => ⟨(hG e).symm ▸ he.1, ?_⟩⟩
  let E : Edge (D.total.δ 1 e) (D.total.δ 0 e) := Edge.mk e rfl rfl
  refine isCoCartesianEdge_of_isUniversalArrow (E.map G.hom)
    (isUniversalArrow_map_of_isInert (isOperatorCategory_homotopyIndex C)
      (isOperatorCategory_homotopyIndex D) (F := (homotopyMap hF).functor) (homotopyMap hF).over_eq
      (G := HoCat.functor G) (homotopyIndex_comp G.hom h.2.1) adj.homotopyCategoryAdjunction
      (fun y => ?_) (e := Operators.edgeClass D E)
      (isUniversalArrow_edgeClass D he.2) rfl rfl
      (φ := (homotopyIndex D.proj).map (Operators.edgeClass D E))
      ?_ (.map _))
  · obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    let F' : (⟨C.total, inferInstance⟩ : QCat.{u}) ⟶ ⟨D.total, inferInstance⟩ :=
      ObjectProperty.homMk F
    obtain ⟨hb, hc⟩ := arrowBelow_eq_eqToHom (p := projNerve D)
      (e := TwoCells.componentEdge (f := G ≫ F') (g := 𝟙 _) adj.counit
        adj.ι₀_counit adj.ι₁_counit y) (s := D.proj.app _ y)
      ((congrArg (fun t => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ t)) h.2.2.2.1).trans
        (component_fst_comp D.proj y))
    refine IsHomLift.of_fac' _ _ _ (congrArg nerveEquiv hb.symm) rfl
      ((homotopyIndex_map_edgeClass D _).trans (hc.trans ?_))
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm
  · rw [homotopyIndex_map_edgeClass]
    have h' := he.1
    rw [← show _ = D.proj.app _ e from mk₁_arrowBelow (projNerve D) E] at h'
    exact h'

end

end AdditionalLemmas
