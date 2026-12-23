import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.SelfTensoredFibrations
import Canon.InfinityCat.ExteriorProduct
import Canon.Lemmas.InfinityCat.BarContraction.Decalage
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SmallModel

/-!
# Squares of families with prescribed sides

Adding a first and adding a last vertex commute, and a square of families with coCartesian edges
extends from a simplicial subset when its side that forgets the first entry and its side that
forgets the last entry of the family without the first one are prescribed.

## Main results

* `InfinityCat.NDelta.markedFirstArrow_map_addMarked`
* `InfinityCat.exteriorSquares.exists_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

/-- The map of a homotopy followed by a map is that of the composite homotopy. -/
theorem toPath_comp_map {Y X X' : SSet.{u}} (H : Y ⊗ Δ[1] ⟶ X) (g : X ⟶ X') :
    toPath H ≫ (ihom (Δ[1] : SSet.{u})).map g = toPath (H ≫ g) := by
  rw [toPath, toPath, ← curry_natural_right, Category.assoc]

/-- The homotopy of a map followed by a map is that of the composite map. -/
theorem ofPath_comp_map {Y X X' : SSet.{u}} (a : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (g : X ⟶ X') : ofPath a ≫ g = ofPath (a ≫ (ihom (Δ[1] : SSet.{u})).map g) := by
  rw [ofPath, ofPath, uncurry_natural_right, Category.assoc]

namespace NDelta

/-- Adding a first and a last vertex commute. -/
theorem addMarkedFirst_comp_addMarked :
    addMarkedFirst.{u} ≫ addMarked.{u} = addMarked.{u} ≫ addMarkedFirst.{u} :=
  congrArg nerveMap DeltaN.addMarkedFirst_addMarked.{u}

/-- The edge that forgets the first vertex commutes with adding a last one. -/
theorem markedFirstArrow_map_addMarked :
    markedFirstArrow.{u} ≫ (ihom (Δ[1] : SSet.{u})).map addMarked.{u} =
      addMarked.{u} ≫ markedFirstArrow.{u} := by
  let α : DeltaN.addMarkedFirst.{u}.op ⟶ 𝟭 _ := NatTrans.op DeltaN.skipMarkedFirst.{u}
  refine (toPath_comp_map (nerveHomotopy α) addMarked.{u}).trans (Eq.trans ?_
    (comp_toPath addMarked.{u} (nerveHomotopy α)).symm)
  refine congrArg toPath ?_
  refine (nerveHomotopy_whiskerRight α DeltaN.addMarked.{u}.op).trans
    (Eq.trans ?_ (nerveMap_whiskerRight_nerveHomotopy DeltaN.addMarked.{u}.op α).symm)
  refine nerveHomotopy_congr DeltaN.addMarkedFirst_addMarked.{u}
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl) fun X => heq_of_eq
      (Quiver.Hom.unop_inj (funext fun k => ?_))
  ext i : 3
  change (SimplexCategory.addTop.map
      (SimplexCategory.δ (0 : Fin ((X.unop.shape k).len + 2)))).toOrderHom i =
    (0 : Fin ((X.unop.shape k).len + 3)).succAbove i
  rw [Fin.succAbove_zero]
  induction i using Fin.lastCases with
  | last =>
    exact (SimplexCategory.addTop_map_apply_last _).trans (Fin.succ_last _).symm
  | cast i =>
    refine (SimplexCategory.addTop_map_apply_castSucc _ i).trans ?_
    exact (congrArg Fin.castSucc (Fin.succAbove_zero ▸ rfl :
      (SimplexCategory.δ (0 : Fin ((X.unop.shape k).len + 2))).toOrderHom i = i.succ)).trans
        (Fin.castSucc_succ i).symm

end NDelta

namespace exteriorSquares

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} {K : SSet.{u}}

private theorem comp_glueEnds {A : K.Subcomplex} {Y W : SSet.{u}}
    {φ : (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Y}
    {G : (A : SSet.{u}) ⊗ Δ[1] ⟶ Y} {g₀ g₁ : K ⟶ Y}
    (h₀ : ∀ d y, y.1.2 = endSimplex d 0 → φ.app d y = g₀.app d y.1.1)
    (h₁ : ∀ d y, y.1.2 = endSimplex d 1 → φ.app d y = g₁.app d y.1.1)
    (hG : ∀ d y (hy : y.1.1 ∈ A.obj d), φ.app d y = G.app d (⟨y.1.1, hy⟩, y.1.2))
    (a : Y ⟶ W) (g : K ⊗ Δ[1] ⟶ W) (e₀ : g₀ ≫ a = ι₀ ≫ g) (e₁ : g₁ ≫ a = ι₁ ≫ g)
    (eG : G ≫ a = A.ι ▷ Δ[1] ≫ g) :
    φ ≫ a = (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι ≫ g := by
  ext d y
  change a.app d (φ.app d y) = g.app d y.1
  rcases (Subcomplex.mem_unionProd_iff A _ y.1).1 y.2 with h | h
  · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
    fin_cases j
    · rw [h₀ d y hj, show y.1 = (ι₀ : K ⟶ K ⊗ Δ[1]).app d y.1.1 from Prod.ext rfl hj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e₀ d) y.1.1
    · rw [h₁ d y hj, show y.1 = (ι₁ : K ⟶ K ⊗ Δ[1]).app d y.1.1 from Prod.ext rfl hj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) y.1.1
  · rw [hG d y h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eG d)
      ((⟨y.1.1, h⟩, y.1.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)

/-- **A square extends** from a simplicial subset, its side that forgets the first entry and its
side that forgets the last entry of the family without the first one. -/
theorem exists_extension (hE : IsCoCartesianFibration qE) (A : K.Subcomplex)
    (σ : (A : SSet.{u}) ⟶ (rightSelfTensored (selfTensored.toBase qE) : SSet.{u}))
    (σ₁ : K ⟶ (selfTensored qE : SSet.{u})) (τ : K ⟶ (rightSelfTensored qE : SSet.{u}))
    (hτ : τ ≫ rightSelfTensored.toOperad qE = σ₁ ≫ selfTensored.source qE)
    (hA₁ : σ ≫ rightSelfTensored.toOperad (selfTensored.toBase qE) = A.ι ≫ σ₁)
    (hAτ : σ ≫ (rightSelfTensored (selfTensored.toBase qE)).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE) =
      A.ι ≫ τ ≫ (rightSelfTensored qE).ι) :
    ∃ k : K ⟶ (rightSelfTensored (selfTensored.toBase qE) : SSet.{u}),
      A.ι ≫ k = σ ∧ k ≫ rightSelfTensored.toOperad (selfTensored.toBase qE) = σ₁ ∧
        k ≫ (rightSelfTensored (selfTensored.toBase qE)).ι ≫
          (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE) =
            τ ≫ (rightSelfTensored qE).ι := by
  let S := selfTensored.toBase qE
  let t : K ⟶ NDelta.{u} 1 := σ₁ ≫ S
  have hτb : τ ≫ rightSelfTensored.toBase qE = t ≫ NDelta.addMarked := by
    rw [rightSelfTensored.toBase, reassoc_of% hτ, selfTensored.source_comp, Category.assoc]
  have hσb : σ ≫ rightSelfTensored.toBase S = A.ι ≫ t := by
    rw [rightSelfTensored.toBase, reassoc_of% hA₁]
  -- the family with the first entry kept
  obtain ⟨σ₀, hσ₀, hσ₀b, hσ₀s⟩ := selfTensored.exists_extension hE A.ι
    (σ ≫ rightSelfTensored.source S) (t ≫ NDelta.addMarkedFirst)
    (τ ≫ rightSelfTensored.source qE)
    (by rw [Category.assoc, rightSelfTensored.source_comp, reassoc_of% hσb])
    (by
      rw [Category.assoc, rightSelfTensored.source_comp, reassoc_of% hτb]
      simp only [Category.assoc, t, NDelta.addMarkedFirst_comp_addMarked])
    (by
      have h := congrArg (· ≫ arrowEnd E 0) hAτ
      simp only [Category.assoc, map_arrowEnd] at h
      simp only [rightSelfTensored.source, Category.assoc]
      exact h.symm)
  let G : (A : SSet.{u}) ⊗ Δ[1] ⟶ (selfTensored qE : SSet.{u}) :=
    ofPath (σ ≫ (rightSelfTensored S).ι)
  obtain ⟨φ, hφ₀, hφ₁, hφG⟩ := exists_glueEnds A G σ₀ σ₁
    ((ι₀_ofPath _).trans ((Category.assoc _ _ _).trans hσ₀.symm))
    ((ι₁_ofPath _).trans ((Category.assoc _ _ _).trans hA₁))
  let H : K ⊗ Δ[1] ⟶ NDelta.{u} 1 := ofPath (t ≫ NDelta.markedFirstArrow)
  let s : K ⊗ Δ[1] ⟶ E := ofPath (τ ≫ (rightSelfTensored qE).ι)
  let U := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hext : ∀ {W : SSet.{u}} (a : (selfTensored qE : SSet.{u}) ⟶ W) (g : K ⊗ Δ[1] ⟶ W),
      σ₀ ≫ a = ι₀ ≫ g → σ₁ ≫ a = ι₁ ≫ g → G ≫ a = A.ι ▷ Δ[1] ≫ g → φ ≫ a = U.ι ≫ g :=
    fun a g => comp_glueEnds hφ₀ hφ₁ hφG a g
  obtain ⟨L, hL, hLb, hLs⟩ := selfTensored.exists_extension hE U.ι φ H s
    (hext S H
      (by
        rw [hσ₀b, ι₀_ofPath, Category.assoc]
        exact (congrArg (t ≫ ·) NDelta.markedFirstArrow_arrowEnd_zero).symm)
      (by
        rw [ι₁_ofPath, Category.assoc]
        exact ((congrArg (t ≫ ·) NDelta.markedFirstArrow_arrowEnd_one).trans
          (Category.comp_id t)).symm)
      (by
        rw [ofPath_comp_map, ← ofPath_comp, Category.assoc, rightSelfTensored.ι_map,
          reassoc_of% hσb]))
    (by
      rw [ofPath_comp_map, ofPath_comp_map, Category.assoc, rightSelfTensored.ι_map,
        reassoc_of% hτb]
      exact congrArg (fun m => ofPath (t ≫ m)) NDelta.markedFirstArrow_map_addMarked.symm |>.trans
        (congrArg ofPath (Category.assoc _ _ _).symm))
    (hext (selfTensored.source qE) s
      (by rw [hσ₀s, ι₀_ofPath, rightSelfTensored.source, Category.assoc])
      (by rw [← hτ, ι₁_ofPath, rightSelfTensored.toOperad, Category.assoc])
      (by rw [ofPath_comp_map, ← ofPath_comp, Category.assoc, hAτ])).symm
  let k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfTensored qE : SSet.{u}) := toPath L
  have hks : k ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE) =
      τ ≫ (rightSelfTensored qE).ι := by
    rw [toPath_comp_map, hLs, toPath_ofPath]
  have hkend : k ≫ arrowEnd (selfTensored qE : SSet.{u}) 1 = σ₁ := by
    rw [toPath_arrowEnd_one]
    ext d x
    have hy : (x, endSimplex d 1) ∈ U.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) ⟨_, hy⟩).trans (hφ₁ d _ rfl)
  have hle : Subcomplex.range k ≤ rightSelfTensored S := by
    refine rightSelfTensored.range_le k ?_ fun y => ?_
    · rw [toPath_comp_map, hLb, toPath_ofPath, ← Category.assoc k, hkend]
    · refine selfTensored.isCoCartesianEdge_toBase hE ?_
      rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, hks]
      exact rightSelfTensored.isCoCartesianEdge_vertex (τ.app _ y)
  refine ⟨Subcomplex.lift k hle, ?_, ?_, ?_⟩
  · rw [← cancel_mono (rightSelfTensored S).ι, Category.assoc, Subcomplex.lift_ι]
    have hAG : A.ι ▷ Δ[1] ≫ L = G := by
      ext d ⟨a, b⟩
      have hy : ((a.1, b) : (K ⊗ Δ[1]).obj d) ∈ U.obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) ⟨_, hy⟩).trans (hφG d _ a.2)
    rw [comp_toPath, hAG, toPath_ofPath]
  · rw [rightSelfTensored.toOperad, ← Category.assoc, Subcomplex.lift_ι, hkend]
  · rw [← Category.assoc, Subcomplex.lift_ι, hks]

end exteriorSquares

end InfinityCat
