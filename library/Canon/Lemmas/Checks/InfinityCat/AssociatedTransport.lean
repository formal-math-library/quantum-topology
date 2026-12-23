import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.FamilyTransportUnique

/-!
# Transport of modules is the functor associated to an edge of algebras

Modules over commutative algebras form a family over algebras and pointed finite sets.  When the
family is coCartesian, transport along an edge of algebras is the same as a functor associated to
the edge, in the sense of any coCartesian fibration, that lies over pointed finite sets.

## Main results

* `Checks.AssociatedTransport.comp_eq_of_isCoCartesianTransformation`
* `Checks.AssociatedTransport.isModuleTransport_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace Checks.AssociatedTransport

variable {X S : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}}

/-- A coCartesian transformation over an edge whose end lies over pointed finite sets is constant
in them. -/
theorem comp_eq_of_isCoCartesianTransformation [Quasicategory S]
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {s t : S _⦋0⦌} {f : SSet.Edge s t}
    {h : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation q₁ f.edge h)
    (h₀ : ι₀ ≫ h = (fibre q₁ s).ι) (h₁ : ι₁ ≫ h ≫ q₂ = (fibre q₁ s).ι ≫ q₂) :
    h ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂ := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine eq_fst_comp_of_invertible (hq.of_isPullback (isPullback_fibre_lift q₁ q₂ s)) _
    (by rw [reassoc_of% h₀]) h₁ fun x => ?_
  have hin := hq.of_lift_fst.1
  let e := componentEdge h h₀ rfl x
  have he : IsCoCartesianEdge q₁ e.edge :=
    (congrArg (IsCoCartesianEdge q₁) (component_eq_app_σ h x)).mp (hh.2 x)
  have hbase : q₁.app _ e.edge = f.edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hh.1 (op ⦋1⦌)) _).trans
      ((SSet.yonedaEquiv_comp (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm f.edge)).symm.trans
        ((congrArg _ (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _)))
  obtain ⟨g, hg, hgq, hgc⟩ := hq.2 x.1 (f.edge, NFin.{u}.σ 0 (q₂.app _ x.1)) (Prod.ext
    (f.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2).symm)
    (δ_comp_σ_succ_apply (i := 0) (q₂.app _ x.1)))
  have hg₁ : q₁.app _ g = f.edge := congrArg Prod.fst hgq
  have hg₂ : q₂.app _ g = NFin.{u}.σ 0 (q₂.app _ x.1) := congrArg Prod.snd hgq
  have hd : NFin.{u}.IsInvertibleEdge (NFin.{u}.σ 0 (q₂.app _ x.1)) :=
    ⟨(Edge.InvStruct.invStructId (q₂.app _ x.1)).ofEq (Edge.id_edge _)⟩
  have hgc₁ : IsCoCartesianEdge q₁ g := by
    have := hgc.comp_of_app (isCoCartesianEdge_fst_of_invertible (e := (lift q₁ q₂).app _ g)
      (hgq ▸ hd))
    rwa [lift_fst] at this
  obtain ⟨σ, h₂, h₁', hσ⟩ := he.exists_two_simplex g (hg.trans e.src_eq.symm) (S.σ 1 f.edge)
    ((δ_comp_σ_succ_apply (i := 1) f.edge).trans hbase.symm)
    ((δ_comp_σ_self_apply (i := 1) f.edge).trans hg₁.symm)
  have hc : IsCoCartesianEdge q₁ (X.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hin σ (h₂.symm ▸ he) (h₁'.symm ▸ hgc₁)
  obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := t) (by
    rw [δ_naturality_apply, hσ]
    refine (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f.edge).trans ?_
    exact congrArg (S.σ 0) f.tgt_eq)
  obtain ⟨J⟩ : NFin.{u}.IsInvertibleEdge (q₂.app _ e.edge) := by
    rw [← h₂, δ_naturality_apply]
    refine (FoundationalLemmas.LocalizationFibre.isInvertibleEdge_of_triangle (q₂.app _ σ) ?_).2 ?_
    · rw [← δ_naturality_apply]
      exact ⟨(I.map q₂).ofEq rfl⟩
    · rw [← δ_naturality_apply, h₁', hg₂]
      exact hd
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (q₂.app _ e.edge))
    (component_eq_app_σ (h ≫ q₂) x).symm ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [InnerFibration q]
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **Transport of modules is the functor associated to an edge of algebras.**  If the modules are
coCartesian over algebras and pointed finite sets, a map of the fibres is transport along an edge
of algebras exactly when it lies over pointed finite sets and is associated to the edge. -/
theorem isModuleTransport_iff (hp : IsCoCartesianFibration (commutativeModules.proj q))
    (f : SSet.Edge A B)
    (T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B) :
    IsModuleTransport q f T ↔
      T ≫ commutativeModulesOver.proj q B = commutativeModulesOver.proj q A ∧
        IsAssociatedFunctor (commutativeModules.toAlgebras q) f T := by
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  constructor
  · rintro ⟨h, h₁, h₂, h₃, h₄, hc⟩
    obtain ⟨hA, hM⟩ := hp.isAssociatedFunctor_isSymMonFunctor_of_transport h₁ h₂ h₃ h₄ hc
    exact ⟨hM.1, hA⟩
  · rintro ⟨hT, h, hh, h₀, h₁⟩
    have h₂ := comp_eq_of_isCoCartesianTransformation hp hh h₀ (by
      rw [reassoc_of% h₁]
      exact hT)
    have hin : InnerFibration (commutativeModules.proj q) := hp.1
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
    have : Quasicategory ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) :=
      have := innerFibration_fst (S := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (K := NFin.{u})
      quasicategory_of_innerFibration (fst _ _)
    refine ⟨h, hh.1, h₂, h₀, h₁, fun x => ?_⟩
    refine IsCoCartesianEdge.of_comp (q := fst _ _) hin ?_ ?_
    · rw [show commutativeModules.proj q ≫ fst _ _ = commutativeModules.toAlgebras q from
        lift_fst _ _]
      exact hh.2 x
    · refine isCoCartesianEdge_fst_of_invertible ?_
      rw [component_eq_app_σ]
      refine (congrArg NFin.{u}.IsInvertibleEdge ?_).mpr
        ⟨(Edge.InvStruct.invStructId ((commutativeModulesOver.proj q A).app _ x)).ofEq
          (Edge.id_edge _)⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) _).trans ?_
      exact σ_naturality_apply (commutativeModulesOver.proj q A) 0 x

end Checks.AssociatedTransport
