import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.UnitalLifts.Modules

/-!
# Equivalences of underlying objects lift to modules

An equivalence between the underlying object of a module over a commutative algebra and another
object makes that object a module, equivalent to the given one.  The same holds for families.

## Main results

* `AdditionalLemmas.exists_lift_homotopy_moduleForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.MarkedPointed

namespace AdditionalLemmas

/-- The chains that stay at the identity of `⟨1⟩` are not marked at the base point. -/
theorem const_base_notMem_null (Δ : SimplexCategoryᵒᵖ) :
    (nerve MarkedPointed.{u}).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op base ∉ null.obj Δ :=
  fun h => Option.some_ne_none _ (h 0 (0 : Fin 1))

/-- The chains marked at the base point and those that stay at the identity of `⟨1⟩`. -/
def nullOrBase : (nerve MarkedPointed.{u}).Subcomplex where
  obj Δ := {x | x ∈ null.obj Δ ∨
    x = (nerve MarkedPointed.{u}).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op base}
  map φ x hx := hx.imp (fun h => null.map φ h) fun h => by
    rw [h]
    exact (Functor.map_comp_apply _ _ _ _).symm

/-- Such a chain stays unmarked under simplicial operators. -/
theorem map_notMem_null {Δ Δ' : SimplexCategoryᵒᵖ} {x : (nerve MarkedPointed.{u}).obj Δ}
    (hx : x ∈ nullOrBase.obj Δ) (h : x ∉ null.obj Δ) (θ : Δ ⟶ Δ') :
    (nerve MarkedPointed.{u}).map θ x ∉ null.obj Δ' := by
  rw [hx.resolve_left h, ← Functor.map_comp_apply]
  exact const_base_notMem_null Δ'

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {K : SSet.{u}}

/-- **Equivalences of underlying objects lift to modules.** -/
theorem exists_lift_homotopy_moduleForget (hq : IsCoCartesianFibration q)
    (φ : K ⟶ (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
    (γ : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})) (h₀ : ι₀ ≫ γ = φ ≫ moduleForget q A)
    (hγ : IsInvertibleTransformation γ) :
    ∃ l : K ⊗ Δ[1] ⟶ (underlying (commutativeModulesOver.proj q A) : SSet.{u}),
      ι₀ ≫ l = φ ∧ l ≫ moduleForget q A = γ := by
  classical
  have hp : InnerFibration (q : C ⟶ nerve FinPtd.{u}) := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  let U₀ := underlying (commutativeModulesOver.proj q A)
  let φ' : K ⟶ commutativeModules q := φ ≫ U₀.ι ≫ (commutativeModulesOver q A).ι
  have hφ : φ' ≫ commutativeModules.toFinPointed q = SSet.const (NFin.pt 1) := by
    change φ ≫ U₀.ι ≫ commutativeModulesOver.proj q A = _
    rw [fibre_ι_comp, SSet.comp_const]
  have hφA : φ' ≫ commutativeModules.toAlgebras q = SSet.const A := by
    change φ ≫ U₀.ι ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.toAlgebras q = _
    rw [fibre_ι_comp, SSet.comp_const, SSet.comp_const]
  obtain ⟨H, hH, hHnull, hHinert, hHfam⟩ := exists_toFamily φ' hφ
  let M := nerve MarkedPointed.{u}
  let V : (M ⊗ K).Subcomplex := nullOrBase.preimage (fst M K)
  let g : (V : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    { app := fun Δ => TypeCat.ofHom fun z =>
        if z.1.1.1 ∈ null.obj Δ then H.app Δ z.1.1 else (γ.app Δ (z.1.1.2, z.2)).1
      naturality := fun {Δ Δ'} θ => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        by_cases h : z.1.1.1 ∈ null.obj Δ
        · exact (if_pos (null.map θ h)).trans ((NatTrans.naturality_apply H θ z.1.1).trans
            (congrArg (C.map θ) (if_pos h).symm))
        · exact (if_neg (map_notMem_null z.1.2 h θ)).trans
            ((congrArg Subtype.val (NatTrans.naturality_apply γ θ
              ((z.1.1.2, z.2) : (K ⊗ Δ[1]).obj Δ))).trans (congrArg (C.map θ) (if_neg h).symm)) }
  have hg {Δ} (z : ((V : SSet.{u}) ⊗ Δ[1]).obj Δ) (h : z.1.1.1 ∈ null.obj Δ) :
      g.app Δ z = H.app Δ z.1.1 := if_pos h
  have hg' {Δ} (z : ((V : SSet.{u}) ⊗ Δ[1]).obj Δ) (h : z.1.1.1 ∉ null.obj Δ) :
      g.app Δ z = (γ.app Δ (z.1.1.2, z.2)).1 := if_neg h
  have hγ₀ {Δ} (k : K.obj Δ) : ((ι₀ ≫ γ).app Δ k).1 =
      H.app Δ ((SSet.const base : K ⟶ M).app Δ k, k) := by
    rw [h₀]
    exact ConcreteCategory.congr_hom (congr_app (hHfam.forget hφ) Δ) k
  have hg₀ : ι₀ ≫ g = V.ι ≫ H := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    by_cases h : z.1.1 ∈ null.obj Δ
    · exact hg _ h
    · refine (hg' _ h).trans ((hγ₀ z.1.2).trans (congrArg (H.app Δ) (Prod.ext ?_ rfl)))
      exact (z.2.resolve_left h).symm
  have hgq : g ≫ q = V.ι ▷ Δ[1] ≫ fst _ _ ≫ fst _ _ ≫ target := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    by_cases h : z.1.1.1 ∈ null.obj Δ
    · exact (congrArg (q.app Δ) (hg z h)).trans (ConcreteCategory.congr_hom (congr_app hH Δ) _)
    · refine (congrArg (q.app Δ) (hg' z h)).trans ((ConcreteCategory.congr_hom
        (congr_app (fibre_ι_comp q (NFin.pt 1)) Δ) (γ.app Δ (z.1.1.2, z.2))).trans ?_)
      exact congrArg (target.app Δ) (z.1.2.resolve_left h).symm
  have hedge (k : (V : SSet.{u}) _⦋0⦌) :
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := by
    rw [component_eq_app_σ]
    by_cases h : k.1.1 ∈ null.obj (op ⦋0⦌)
    · refine (congrArg (IsCoCartesianEdge q) ((hg ((V : SSet.{u}).σ 0 k, _) (null.map _ h)).trans
        (σ_naturality_apply H 0 k.1))).mpr (isCoCartesianEdge_σ_zero hp _)
    · refine (congrArg (IsCoCartesianEdge q) ((hg' ((V : SSet.{u}).σ 0 k, _)
        (map_notMem_null k.2 h _)).trans ?_)).mpr
          (isCoCartesianEdge_component_of_isInvertibleTransformation hq
            (h := γ ≫ (underlying q).ι) (fun k => (hγ k).map (underlying q).ι) k.1.2)
      exact (component_eq_app_σ (γ ≫ (underlying q).ι) k.1.2).symm
  obtain ⟨G, hG₁, hG₀, hGq, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) V g H
    (fst _ _ ≫ fst _ _ ≫ target) hg₀ hgq (hH.trans (ι₀_fst_assoc _ _).symm) hedge fun b _ => by
      refine ⟨C.σ 0 (H.app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _, ?_,
        isCoCartesianEdge_σ_zero hp _⟩
      refine (σ_naturality_apply q 0 _).trans (Eq.trans ?_
        (component_eq_app_σ (fst (M ⊗ K) Δ[1] ≫ fst M K ≫ target) b).symm)
      exact (congrArg ((nerve FinPtd.{u}).σ 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH _) b)).trans
          (σ_naturality_apply (fst M K ≫ target) 0 b).symm
  have hGV {Δ} (z : (M ⊗ K).obj Δ) (hz : z ∈ V.obj Δ) (t : (Δ[1] : SSet.{u}).obj Δ) :
      G.app Δ (z, t) = g.app Δ ((⟨z, hz⟩, t) : ((V : SSet.{u}) ⊗ Δ[1]).obj Δ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ Δ)
      ((⟨z, hz⟩, t) : ((V : SSet.{u}) ⊗ Δ[1]).obj Δ)
  obtain ⟨ψ, hψA, hψ, hψfam⟩ := exists_ofFamily (K := K ⊗ Δ[1]) (SSet.const A)
    ((α_ M K Δ[1]).inv ≫ G)
    (by
      rw [Category.assoc, hGq]
      rfl)
    (fun Δ y k hy => by
      refine (hGV (y, k.1) (Or.inl hy) k.2).trans ((hg _ hy).trans ((hHnull Δ y k.1 hy).trans ?_))
      rw [hφA]
      rfl)
    fun t => by
      have h (G' : M ⊗ K ⟶ C) (hG' : ∀ e, IsCoCartesianEdge q (H.app (op ⦋1⦌) e) →
          IsCoCartesianEdge q (G'.app (op ⦋1⦌) e)) :
          IsInertPreserving q (lift (𝟙 _) (SSet.const t.1) ≫ G') :=
        fun e he => hG' _ (hHinert t.1 e he)
      exact forall_lift_const_one (R := IsInertPreserving q)
        (lift (𝟙 M) (SSet.const t.1) ▷ Δ[1] ≫ G)
        (by
          rw [ι₀_comp_assoc]
          exact h _ fun e he => by rwa [hG₀])
        (by
          rw [ι₁_comp_assoc]
          exact h _ fun e he => isCoCartesianEdge_app_of_homotopy hp G hGc e (by rwa [hG₀])) t.2
  have hψU : Subcomplex.range (Subcomplex.lift ψ (range_le_fibre _ A ψ hψA)) ≤ U₀ :=
    range_le_fibre _ _ _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans hψ))
  refine ⟨Subcomplex.lift _ hψU, ?_, ?_⟩
  · refine (cancel_mono U₀.ι).1 ((cancel_mono (commutativeModulesOver q A).ι).1
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    refine (hψfam.comp ι₀).unique ?_ ?_ hφ ?_
    · exact hG₀.symm ▸ hHfam
    · rw [Category.assoc, hψ, SSet.comp_const]
    · rw [Category.assoc, hψA, hφA, SSet.comp_const]
  · refine (cancel_mono (underlying q).ι).1 ((hψfam.forget hψ).trans ?_)
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun k => ?_)
    exact (hGV ((SSet.const base : K ⊗ Δ[1] ⟶ M).app Δ k, k.1) (Or.inr rfl) k.2).trans
      (hg' _ (const_base_notMem_null Δ))

end AdditionalLemmas
