import Canon.Lemmas.ComplementaryLemmas.CommutativeModules.HornExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.HornSimplex

/-!
# CoCartesian edges of modules

The values of an edge of modules are the arrows between the values of its two modules at semi-inert
maps.  If all of them are coCartesian, the edge is coCartesian over the algebras and pointed sets.

## Main results

* `ComplementaryLemmas.ModuleEdges.isCoCartesianEdge_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.commutativeModules

namespace ComplementaryLemmas.ModuleEdges

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- An edge of modules is coCartesian if all its values are. -/
theorem isCoCartesianEdge_proj [InnerFibration q] (e : (commutativeModules q) _⦋1⦌)
    (he : ∀ (θ : ⦋1⦌ ⟶ ⦋1⦌) (s : semiInertArrows.{u} _⦋1⦌) h,
      IsCoCartesianEdge q (value ((commutativeModules q).map θ.op e) s h)) :
    IsCoCartesianEdge (proj q) e := by
  intro n f τ hf hfe
  obtain ⟨σ, hσ⟩ : ∃ σ : ComposableArrows FinPtd.{u} (n + 2),
      SSet.yonedaEquiv.symm σ = τ ≫ snd _ _ :=
    ⟨_, SSet.yonedaEquiv.symm_apply_apply _⟩
  let alg : (Δ[n + 2] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) := τ ≫ fst _ _
  have halg : f ≫ toAlgebras q = Λ[n + 2, 0].ι ≫ alg := by
    rw [← Category.assoc, ← hf, Category.assoc, proj, lift_fst]
  have hchain : f ≫ toFinPointed q = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm σ := by
    rw [hσ, ← Category.assoc, ← hf, Category.assoc, proj, lift_snd]
  let arr : nerve (SemiInertOver σ) ⟶ semiInertArrows.{u} := nerveMap (SemiInertOver.toArrows σ)
  let A : (nerve (SemiInertOver σ)).Subcomplex :=
    (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).preimage (SemiInertOver.toSimplex σ)
  let toH : (A : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ SemiInertOver.toSimplex σ) (by rintro m - ⟨z, rfl⟩; exact z.2)
  let Nl := semiInertArrows.null.preimage arr
  have hA : (toH ≫ f) ≫ toFinPointed q = (A.ι ≫ arr) ≫ semiInertArrows.source := by
    rw [Category.assoc, hchain]
    exact congrArg (A.ι ≫ ·) (toSimplex_comp_yonedaEquiv_symm σ)
  have hle : hornPart σ ≤ A ⊔ Nl := by
    rintro m z (⟨t, ht, h⟩ | h)
    · exact Or.inl ((Set.ne_univ_iff_exists_notMem _).2
        ⟨t, fun hh ↦ hh.elim (fun ⟨i, hi⟩ ↦ h i hi) ht⟩)
    · exact Or.inr h
  have hge : A ≤ hornPart σ := by
    intro m z hz
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hz
    exact Or.inl ⟨l, fun e ↦ hl (Or.inr e), fun t e ↦ hl (Or.inl ⟨t, e⟩)⟩
  let uN : (Nl : SSet.{u}) ⟶ C :=
    lift (Nl.ι ≫ SemiInertOver.toSimplex σ ≫ alg) (Nl.ι ≫ arr ≫ semiInertArrows.target) ≫
      algebraEval q
  obtain ⟨h, hhA, hhN⟩ := exists_glue A Nl (hornPart σ) hle
    (valueMap q (toH ≫ f) (A.ι ≫ arr) hA) uN fun m z hzA hzN ↦
      (value_of_mem_null ((toH ≫ f).app m ⟨z, hzA⟩) (arr.app m z) hzN _).trans
        (congrArg (fun a ↦ (algebraEval q).app m (a, semiInertArrows.target.app m (arr.app m z)))
          (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) (toH.app m ⟨z, hzA⟩)))
  have hhv : h ≫ q = (hornPart σ).ι ≫ SemiInertOver.target σ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    rcases hle m hz with hzA | hzN
    · refine (congrArg (q.app m) (hhA m z hz hzA)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueMap_comp _ _ hA) m) ⟨z, hzA⟩
    · refine (congrArg (q.app m) (hhN m z hz hzN)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (algebraEval_comp q) m) _
  have hc : ∀ z : (hornPart σ : SSet.{u}) _⦋1⦌,
      (∀ i, SemiInertOver.lev ((z.1 : ComposableArrows (SemiInertOver σ) 1).obj i) ≤ 1) →
        IsCoCartesianEdge q (h.app _ z) := by
    rintro ⟨z, hz⟩ hlev
    have hzA : z ∈ A.obj (op ⦋1⦌) := (Set.ne_univ_iff_exists_notMem _).2
      ⟨Fin.last _, fun hh ↦ hh.elim (fun ⟨i, hi⟩ ↦ by
        have := Fin.le_def.1 (hi.symm.trans_le (hlev i))
        simp at this) Fin.last_pos.ne'⟩
    let θ : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
      ⟨fun i => ⟨(SemiInertOver.lev ((z : ComposableArrows (SemiInertOver σ) 1).obj i) : ℕ),
        Nat.lt_succ_of_le (Fin.le_def.1 (hlev i))⟩, fun i j hij => Fin.le_def.2
          (Fin.le_def.1 (leOfHom ((z : ComposableArrows (SemiInertOver σ) 1).map
            (homOfLE hij)).hom.left))⟩
    have eθ : toH.app _ ⟨z, hzA⟩ = (Λ[n + 2, 0] : SSet.{u}).map θ.op (hornInitialEdge n) := by
      have key : ∀ (l : Fin (n + 3)) (hl : (l : ℕ) < 2), l = ![(0 : Fin (n + 3)), 1] ⟨l, hl⟩ := by
        rintro ⟨_ | _ | l, _⟩ hl
        · rfl
        · rfl
        · exact absurd hl (by simp)
      exact Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ key _ _)
    refine (congrArg (IsCoCartesianEdge q) (hhA _ _ hz hzA)).mpr ?_
    have eψ : (toH ≫ f).app _ ⟨z, hzA⟩ = (commutativeModules q).map θ.op e :=
      (congrArg (f.app _) eθ).trans ((NatTrans.naturality_apply f _ _).trans
        (congrArg ((commutativeModules q).map θ.op) hfe))
    exact (congrArg (IsCoCartesianEdge q) (value_congr eψ rfl _)).mpr (he θ _ _)
  obtain ⟨G, hG, hGv⟩ := exists_extension h hhv hc
  have hG' : ∀ m z (hz : z ∈ (hornPart σ).obj m), G.app m z = h.app m ⟨z, hz⟩ := fun m z hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hG m) ⟨z, hz⟩
  let D := matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n + 2] ⟶ NFin.{u}) semiInertArrows.source
  let g : (D : SSet.{u}) ⟶ nerve (SemiInertOver σ) := SemiInertOver.ofDomain σ
  have e₁ : ∀ m (p : (D : SSet.{u}).obj m),
      (SemiInertOver.toSimplex σ).app m (g.app m p) = p.1.1 := fun m p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toSimplex σ) m) p
  have e₂ : ∀ m (p : (D : SSet.{u}).obj m), arr.app m (g.app m p) = p.1.2 := fun m p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toArrows σ) m) p
  have hhorn : ∀ m (p : (D : SSet.{u}).obj m)
      (hp : p.1.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj m),
      ∃ h', (g ≫ G).app m p = value (f.app m ⟨_, hp⟩) p.1.2 h' := fun m p hp ↦ by
    have hgA : g.app m p ∈ A.obj m := (congrArg (· ∈ _) (e₁ m p)).mpr hp
    exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) ⟨_, hp⟩ :).trans p.2,
      (hG' m _ (hge m hgA)).trans ((hhA m _ _ hgA).trans
        (value_congr (congrArg (f.app m) (Subtype.ext (e₁ m p))) (e₂ m p) _))⟩
  let Y : CommutativeModuleSimplex q ⦋n + 2⦌ :=
    { chain := SSet.yonedaEquiv.symm σ
      algebra := alg
      map := g ≫ G
      map_proj := by
        rw [Category.assoc, hGv]
        exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦
          congrArg (semiInertArrows.target.app m) (e₂ m p)
      map_null := fun m p hp ↦ by
        have hN : g.app m p ∈ Nl.obj m :=
          (congrArg (· ∈ semiInertArrows.null.obj m) (e₂ m p)).mpr hp
        refine (hG' m _ (Or.inr hN)).trans ((hhN m _ _ hN).trans ?_)
        exact congrArg ((algebraEval q).app m) (Prod.ext (congrArg (alg.app m) (e₁ m p))
          (congrArg (semiInertArrows.target.app m) (e₂ m p)))
      map_inert := fun v p hv hp ↦ by
        let v' : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
        have hm : p.1.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
          (congrArg (· ∈ _) hv).mpr ((Λ[n + 2, 0] : SSet.{u}).σ 0 v').2
        obtain ⟨h', eh⟩ := hhorn _ p hm
        have ef : f.app _ ⟨_, hm⟩ = (commutativeModules q).σ 0 (f.app _ v') :=
          (congrArg (f.app _) (Subtype.ext hv)).trans (NatTrans.naturality_apply f _ v')
        rw [eh, value_congr ef rfl]
        exact isCoCartesianEdge_value _ _ hp _ }
  refine ⟨SSet.yonedaEquiv.symm (Y : (commutativeModules q).obj (op ⦋n + 2⦌)), ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    exact map_eq_of_value_eq (Y := (Y : (commutativeModules q).obj (op ⦋n + 2⦌))) halg hchain
      rfl rfl hhorn t
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((proj q).app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_))
    refine Prod.ext rfl ?_
    exact congrArg SSet.yonedaEquiv hσ

end ComplementaryLemmas.ModuleEdges
