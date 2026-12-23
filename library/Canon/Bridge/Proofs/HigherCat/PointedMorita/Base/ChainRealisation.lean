import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainDescent
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainLevelArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.DiagonalAdjoints

/-!
# Zigzag chains of a Segal diagram in the pinned space

A zigzag chain of families in the calculus of a Segal diagram over Segal's category gives, at the
point of the total of its chain, such data in the levels at `⟨1⟩`, and so in their pinned space,
with the given pinned third edge up to paths.

## Main results

* `HigherCat.GammaFibred.exists_isLevelZigzag`
* `HigherCat.GammaFibred.hasDescent`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita Bridge

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

/-- The data of a zigzag on the image of a ground chain gives such data of arrows of levels at the
point of the chain. -/
theorem exists_isLevelZigzag (X : (chains (isSegalDiagram_ground hA)).Ob 4)
    {q : (chains hA).Mor 2} {η ε : (chains hA).Mor 1}
    (h : (weakCalculus hA).IsZigzag ((groundChainsMap hA).ob X) q η ε) :
    ∃ e η' ε', IsLevelZigzag (totalPoint hA X) e η' ε' := by
  obtain ⟨e, es, et, he⟩ :=
    exists_isLevelArrow_path X (vtx ![2, 3, 4]) (vtx ![0, 1, 2]) h.isPath_copy h.src_copy
      h.tgt_copy
  obtain ⟨η', hη⟩ := exists_isLevelArrow X (vtx ![1, 1]) (vtx ![1, 3]) η h.src_unit h.tgt_unit
  obtain ⟨ε', hε⟩ := exists_isLevelArrow X (vtx ![0, 2]) (vtx ![2, 2]) ε h.src_counit h.tgt_counit
  have hη₀ := hη.resM (ψ := vtx ![0]) (ψ' := SimplexCategory.δ 1) (by decide)
    (θ' := vtx ![1]) (φ' := vtx ![1]) (by decide) (by decide)
  have hη₁ := hη.resM (ψ := vtx ![1]) (ψ' := SimplexCategory.δ 0) (by decide)
    (θ' := vtx ![1]) (φ' := vtx ![3]) (by decide) (by decide)
  have hε₀ := hε.resM (ψ := vtx ![0]) (ψ' := SimplexCategory.δ 1) (by decide)
    (θ' := vtx ![0]) (φ' := vtx ![2]) (by decide) (by decide)
  have hε₁ := hε.resM (ψ := vtx ![1]) (ψ' := SimplexCategory.δ 0) (by decide)
    (θ' := vtx ![2]) (φ' := vtx ![2]) (by decide) (by decide)
  have hq₀ := he.resM (ψ := vtx ![0]) (ψ' := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide)
    (θ' := vtx ![2]) (φ' := vtx ![0]) (by decide) (by decide)
  have hq₁ := he.resM (ψ := vtx ![1]) (ψ' := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide)
    (θ' := vtx ![3]) (φ' := vtx ![1]) (by decide) (by decide)
  have hq₁₁ := he.resM (ψ := vtx ![1, 1])
    (ψ' := SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide)
    (θ' := vtx ![3, 3]) (φ' := vtx ![1, 1]) (by decide) (by decide)
  have hq₀₂ := he.resM (ψ := vtx ![0, 2]) (ψ' := SimplexCategory.δ 1) (by decide)
    (θ' := vtx ![2, 4]) (φ' := vtx ![0, 2]) (by decide) (by decide)
  have v : ∀ (i : Fin 5) (hv : ∀ a b, a ≤ b → ![i] a ≤ ![i] b),
      levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) (vtx (m := 0) ![i] hv) (totalPoint hA X) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) (totalPoint hA X) := fun i hv =>
    congrArg (levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) · (totalPoint hA X))
      (by ext a; fin_cases a; rfl)
  have f₁ : ∀ (a : Fin 5) (b : Fin 5) (hv : ∀ p q, p ≤ q → ![a, b] p ≤ ![a, b] q),
      levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) (vtx (m := 1) ![a, b] hv) (totalPoint hA X) =
        edgeOf (A.obj ((1 : ℕ) : SegalGamma)) (totalPoint hA X) a b := fun a b hv => by
    refine congrArg (levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) · (totalPoint hA X)) ?_
    have hab : a ≤ b := hv 0 1 (by decide)
    ext p
    fin_cases p
    · rfl
    · exact congrArg Fin.val (sup_of_le_right hab).symm
  have f₂ : ∀ (a b c : Fin 5) (hv : ∀ p q, p ≤ q → ![a, b, c] p ≤ ![a, b, c] q),
      levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) (vtx (m := 2) ![a, b, c] hv)
          (totalPoint hA X) =
        triangleOf (A.obj ((1 : ℕ) : SegalGamma)) (totalPoint hA X) a b c := fun a b c hv => by
    refine congrArg (levelMap (W := A.obj ((1 : ℕ) : SegalGamma)) · (totalPoint hA X)) ?_
    have hab : a ≤ b := hv 0 1 (by decide)
    have hbc : b ≤ c := hv 1 2 (by decide)
    ext p
    fin_cases p
    · rfl
    · exact congrArg Fin.val (sup_of_le_right hab).symm
    · exact congrArg Fin.val
        (((congrArg (· ⊔ c) (sup_of_le_right hab))).trans (sup_of_le_right hbc)).symm
  obtain ⟨hu₀, ku, hu₁⟩ := h.unit_sides
  obtain ⟨⟨kc, hc₀⟩, hc₁⟩ := h.counit_sides
  refine ⟨e, η', ε', es.trans (f₂ ..), et.trans (f₂ ..), hη.src_eq.trans (f₁ ..),
    hη.tgt_eq.trans (f₁ ..), (hη₀.eq_id hu₀).trans (congrArg HoArrow.id (v ..)), ?_,
    hε.src_eq.trans (f₁ ..), hε.tgt_eq.trans (f₁ ..), ?_,
    (hε₁.eq_id hc₁).trans (congrArg HoArrow.id (v ..)), ?_, ?_⟩
  · exact v 1 (by decide) ▸ hη₁.comp_one hq₁ hu₁
  · exact v 0 (by decide) ▸ hε₀.comp_one hq₀ hc₀
  · obtain ⟨W, V, hWs, hWt, hW₂, hW₀, hVs, hVt, hV₂, hV₀, hz⟩ := h.right_zigzag
    obtain ⟨w, hw⟩ := exists_isLevelArrow X _ _ W hWs hWt
    obtain ⟨x, hx⟩ := exists_isLevelArrow X _ _ V hVs hVt
    have w₂ := hw.resM (ψ := vtx ![0, 1]) (ψ' := SimplexCategory.δ 2) (by decide)
      (θ' := vtx ![0, 1]) (φ' := vtx ![0, 1]) (by decide) (by decide)
    have w₀ := hw.resM (ψ := vtx ![1, 2]) (ψ' := SimplexCategory.δ 0) (by decide)
      (θ' := vtx ![1, 1]) (φ' := vtx ![1, 3]) (by decide) (by decide)
    have w₁ := hw.resM (ψ := vtx ![0, 2]) (ψ' := SimplexCategory.δ 1) (by decide)
      (θ' := vtx ![0, 1]) (φ' := vtx ![0, 3]) (by decide) (by decide)
    have x₂ := hx.resM (ψ := vtx ![0, 1]) (ψ' := SimplexCategory.δ 2) (by decide)
      (θ' := vtx ![0, 2]) (φ' := vtx ![2, 2]) (by decide) (by decide)
    have x₀ := hx.resM (ψ := vtx ![1, 2]) (ψ' := SimplexCategory.δ 0) (by decide)
      (θ' := vtx ![2, 3]) (φ' := vtx ![2, 3]) (by decide) (by decide)
    have x₁ := hx.resM (ψ := vtx ![0, 2]) (ψ' := SimplexCategory.δ 1) (by decide)
      (θ' := vtx ![0, 3]) (φ' := vtx ![2, 3]) (by decide) (by decide)
    have k : (chains hA).tgt ((chains hA).resM (vtx ![0, 2]) W) =
        (chains hA).src ((chains hA).resM (vtx ![0, 2]) V) := by
      exact (congrArg ((chains hA).res _) hWt).trans (((chains hA).res_res _ _ _).trans
        (Eq.trans (congrArg ((chains hA).res · _) (by decide))
          ((congrArg ((chains hA).res _) hVs).trans ((chains hA).res_res _ _ _)).symm))
    obtain ⟨r, hr⟩ := exists_isLevelArrow X (vtx ![0, 1]) (vtx ![2, 3])
      ((chains hA).comp _ _ k) (by
        exact (congrArg ((chains hA).res _) hWs).trans (((chains hA).res_res _ _ _).trans
          (congrArg ((chains hA).res · _) (by decide)))) (by
        exact (congrArg ((chains hA).res _) hVt).trans (((chains hA).res_res _ _ _).trans
          (congrArg ((chains hA).res · _) (by decide))))
    exact ⟨w, x, r, hw.src_eq.trans (f₂ ..), hw.tgt_eq.trans (f₂ ..),
      (w₂.eq_id hW₂).trans (congrArg HoArrow.id (f₁ ..)), (hW₀ ▸ w₀).unique hη,
      hx.src_eq.trans (f₂ ..), hx.tgt_eq.trans (f₂ ..), (hV₂ ▸ x₂).unique hε,
      (x₀.eq_id hV₀).trans (congrArg HoArrow.id (f₁ ..)), w₁.comp x₁ hr, hr.isIso (hz k)⟩
  · obtain ⟨W, V, hWs, hWt, ⟨kw, hW₂⟩, hW₀, hVs, hVt, hV₂, ⟨kv, hV₀⟩, hz⟩ := h.left_zigzag
    obtain ⟨w, hw⟩ := exists_isLevelArrow X _ _ W hWs hWt
    obtain ⟨x, hx⟩ := exists_isLevelArrow X _ _ V hVs hVt
    have w₂ := hw.resM (ψ := vtx ![0, 1]) (ψ' := SimplexCategory.δ 2) (by decide)
      (θ' := vtx ![3, 3]) (φ' := vtx ![1, 3]) (by decide) (by decide)
    have w₀ := hw.resM (ψ := vtx ![1, 2]) (ψ' := SimplexCategory.δ 0) (by decide)
      (θ' := vtx ![3, 4]) (φ' := vtx ![3, 4]) (by decide) (by decide)
    have w₁ := hw.resM (ψ := vtx ![0, 2]) (ψ' := SimplexCategory.δ 1) (by decide)
      (θ' := vtx ![3, 4]) (φ' := vtx ![1, 4]) (by decide) (by decide)
    have x₂ := hx.resM (ψ := vtx ![0, 1]) (ψ' := SimplexCategory.δ 2) (by decide)
      (θ' := vtx ![1, 2]) (φ' := vtx ![1, 2]) (by decide) (by decide)
    have x₀ := hx.resM (ψ := vtx ![1, 2]) (ψ' := SimplexCategory.δ 0) (by decide)
      (θ' := vtx ![2, 4]) (φ' := vtx ![2, 2]) (by decide) (by decide)
    have x₁ := hx.resM (ψ := vtx ![0, 2]) (ψ' := SimplexCategory.δ 1) (by decide)
      (θ' := vtx ![1, 4]) (φ' := vtx ![1, 2]) (by decide) (by decide)
    have k : (chains hA).tgt ((chains hA).resM (vtx ![0, 2]) W) =
        (chains hA).src ((chains hA).resM (vtx ![0, 2]) V) := by
      exact (congrArg ((chains hA).res _) hWt).trans (((chains hA).res_res _ _ _).trans
        (Eq.trans (congrArg ((chains hA).res · _) (by decide))
          ((congrArg ((chains hA).res _) hVs).trans ((chains hA).res_res _ _ _)).symm))
    have ks : (chains hA).src ((chains hA).comp _ _ k) =
        (chains hA).res (vtx ![3, 4]) ((groundChainsMap hA).ob X) := by
      exact (congrArg ((chains hA).res _) hWs).trans (((chains hA).res_res _ _ _).trans
        (congrArg ((chains hA).res · _) (by decide)))
    have kt : (chains hA).tgt ((chains hA).comp _ _ k) =
        (chains hA).res (vtx ![1, 2]) ((groundChainsMap hA).ob X) := by
      exact (congrArg ((chains hA).res _) hVt).trans (((chains hA).res_res _ _ _).trans
        (congrArg ((chains hA).res · _) (by decide)))
    obtain ⟨r, hr⟩ := exists_isLevelArrow X _ _ _ ks kt
    obtain ⟨s, hs⟩ := hr.exists_section ks kt (hz k)
    refine ⟨w, x, r, s, hw.src_eq.trans (f₂ ..), hw.tgt_eq.trans (f₂ ..), ?_,
      (w₀.eq_id hW₀).trans (congrArg HoArrow.id (f₁ ..)), hx.src_eq.trans (f₂ ..),
      hx.tgt_eq.trans (f₂ ..), (x₂.eq_id hV₂).trans (congrArg HoArrow.id (f₁ ..)),
      hq₀₂.comp hε (hV₀ ▸ x₀), w₁.comp x₁ hr, f₁ 1 2 (by decide) ▸ hs⟩
    have c := hq₁₁.comp hη (hW₂ ▸ w₂)
    rw [op_comp, Functor.map_comp, ← HoArrow.map_map] at c
    exact c

include hA in
/-- Chains with a unit and a counit lift to the pinned space as data of adjunctions, with the given
pinned third edge up to paths. -/
theorem hasDescent : HasDescent hA := by
  intro hW x η ε h hx Y₀ M₀ h₁₂ h₂₃ c hc
  obtain ⟨X, hX⟩ := groundChainsMap_ob_surjective hA _ (x.pt (𝟙 _))
  obtain ⟨q, η₀, ε₀, hq⟩ := WeakCalculus.isZigzag_of_isZigzagChain h hx
  rw [← hX] at hq
  obtain ⟨e, η', ε', hz⟩ := exists_isLevelZigzag hA X hq
  have edge : ∀ (θ : ⦋1⦌ ⟶ ⦋4⦌) (W : WeakCalculus.Family (groundCalculus hA) 1),
      x.restrict θ = (groundHom hA).family W →
        SSet.π₀.mk (levelMap θ (totalPoint hA X)) =
          SSet.π₀.mk (totalPoint hA (W.pt (𝟙 _))) :=
    fun θ W hW' => (π₀_totalPoint_res hA θ X).symm.trans (π₀_totalPoint_eq_of_isPath hA
      (x.isPath_cmp θ (𝟙 _))
      ((x.src_cmp θ (𝟙 _)).trans ((congrArg ((chains hA).res θ) hX.symm).trans
        ((groundChainsMap hA).ob_res θ X).symm))
      ((x.tgt_cmp θ (𝟙 _)).trans ((congrArg x.pt ((Category.comp_id θ).trans
        (Category.id_comp θ).symm)).trans
          (congrArg (fun F : WeakCalculus.Family (weakCalculus hA) 1 => F.pt (𝟙 _)) hW'))))
  obtain ⟨ω, a, b, ha, hb, η₁, ε₁, hω, hπ, hl, hr⟩ :=
    hz.exists_pinned (hA.row _) hA.column c (hc.trans ((edge _ M₀ h₂₃).symm.trans
      (congrArg (fun t => SSet.π₀.mk (levelMap t (totalPoint hA X))) (by decide))))
  obtain ⟨ε₂, hd⟩ := hW.exists_isTriangleData a b η₁ ε₁ hl hr
  refine ⟨ω, a, b, ha, hb, η₁, ε₂, hd, hπ, ?_⟩
  rw [IsPinned.mapPoint_edgeOf, hω]
  exact (congrArg (fun t => SSet.π₀.mk (levelMap t (totalPoint hA X))) (by decide)).trans
    (edge _ Y₀ h₁₂)

end HigherCat.GammaFibred
