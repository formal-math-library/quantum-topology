/-
The glued cocycle.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.CocycleGluing
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The glued cocycle

In a gluing of copies of `W` and `W'` along copies of `N`, cocycles of degree one of `W` and `W'`
whose restrictions to every copy of `N` agree on loops are, up to coboundaries, the restrictions
of one cocycle of the glued manifold.

## Main results

* `Knot.CassonGordon.SeamGluing.exists_cocycle`.
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Function Topology

noncomputable section

namespace Knot.CassonGordon.SeamGluing

variable {W W' N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [TopologicalSpace N]
  {r r' : ℕ} {g : Fin r → C(N, W)} {g' : Fin r' → C(N, W')} {X : Type} [TopologicalSpace X]
  (S : SeamGluing g g' X)

/-- The middle of the collar, seen in the second copies. -/
theorem collar_zero_right (v : Fin r' × Fin r × N) :
    S.collar (0, v) = S.right (v.2.1, g' v.1 v.2.2) :=
  (S.collar_zero v).trans ((S.left_eq_right_iff _ _ _ _).2 ⟨v.2.2, rfl, rfl⟩)

/-- The collar meets the second copies exactly on its nonnegative side. -/
theorem collar_mem_range_right_iff
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W) (t : ℝ)
    (v : Fin r' × Fin r × N) : S.collar (t, v) ∈ range S.right ↔ 0 ≤ t := by
  refine ⟨fun ⟨⟨j, y⟩, hy⟩ => le_of_not_gt fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨x, hx, he⟩ := S.collar_neg t ht v
    obtain ⟨w, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 (he.symm.trans hy.symm)
    exact hx (hgr ▸ mem_range_self (j, w))
  · rcases ht.eq_or_lt with rfl | ht
    · exact ⟨_, (S.collar_zero_right v).symm⟩
    · obtain ⟨y, -, he⟩ := S.collar_pos t ht v
      exact ⟨_, he.symm⟩

/-- The collar meets the first copies exactly on its nonpositive side. -/
theorem collar_mem_range_left_iff
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W') (t : ℝ)
    (v : Fin r' × Fin r × N) : S.collar (t, v) ∈ range S.left ↔ t ≤ 0 := by
  refine ⟨fun ⟨⟨i, x⟩, hx⟩ => le_of_not_gt fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨y, hy, he⟩ := S.collar_pos t ht v
    obtain ⟨w, -, rfl⟩ := (S.left_eq_right_iff _ _ _ _).1 (hx.trans he)
    exact hy (hgr' ▸ mem_range_self (i, w))
  · rcases ht.eq_or_lt with rfl | ht
    · exact ⟨_, (S.collar_zero v).symm⟩
    · obtain ⟨x, -, he⟩ := S.collar_neg t ht v
      exact ⟨_, he.symm⟩

/-- The first copies with the collar form an open set. -/
theorem isOpen_left_union_collar [CompactSpace W'] [T2Space X] :
    IsOpen (range S.left ∪ range S.collar) := by
  have h : range S.left ∪ range S.collar = (range S.right)ᶜ ∪ range S.collar := by
    ext x
    refine ⟨fun hx => or_iff_not_imp_right.2 fun hc ⟨⟨j, y⟩, hy⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨⟨i, x'⟩, rfl⟩ := hx.resolve_right hc
      obtain ⟨w, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 hy.symm
      exact hc ⟨(0, (i, j, w)), S.collar_zero (i, j, w)⟩
    · exact hx.imp_left fun hx => (S.range_union.ge (mem_univ x)).resolve_right hx
  rw [h]
  exact (isCompact_range S.right.continuous).isClosed.isOpen_compl.union
    S.isOpenEmbedding_collar.isOpen_range

/-- The second copies with the collar form an open set. -/
theorem isOpen_right_union_collar [CompactSpace W] [T2Space X] :
    IsOpen (range S.right ∪ range S.collar) := by
  have h : range S.right ∪ range S.collar = (range S.left)ᶜ ∪ range S.collar := by
    ext x
    refine ⟨fun hx => or_iff_not_imp_right.2 fun hc ⟨⟨i, x'⟩, hx'⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨⟨j, y⟩, rfl⟩ := hx.resolve_right hc
      obtain ⟨w, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 hx'
      exact hc ⟨(0, (i, j, w)), (S.collar_zero (i, j, w)).trans hx'⟩
    · exact hx.imp_left fun hx => (S.range_union.ge (mem_univ x)).resolve_left hx
  rw [h]
  exact (isCompact_range S.left.continuous).isClosed.isOpen_compl.union
    S.isOpenEmbedding_collar.isOpen_range

/-- **The glued cocycle.** -/
theorem exists_cocycle [CompactSpace W] [CompactSpace W'] [T2Space X]
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    {G : Type} [AddCommGroup G] {a : singularCochain W G 1} (ha : a ∈ singularCocyclesB ℤ W G 1)
    {a' : singularCochain W' G 1} (ha' : a' ∈ singularCocyclesB ℤ W' G 1)
    (hagree : ∀ j i (x : N) (γ : Path x x), a (singularSimplexMap 1 (g j) (ofPath γ)) =
      a' (singularSimplexMap 1 (g' i) (ofPath γ))) :
    ∃ aX ∈ singularCocyclesB ℤ X G 1, ∃ κ : Fin r → W' → G,
      (∀ i e, aX (singularSimplexMap 1 (S.leftCopy i) e) = a e) ∧
      ∀ j e, aX (singularSimplexMap 1 (S.rightCopy j) e) = a' e +
        (κ j (toMap e (stdSimplex.vertex 1)) - κ j (toMap e (stdSimplex.vertex 0))) := by
  classical
  set P := Fin r' × Fin r × N
  set A : Set X := range S.left ∪ range S.collar
  set B : Set X := range S.right ∪ range S.collar
  -- the middle maps and the retractions
  let gA : C(P, W) := ⟨fun v => g v.2.1 v.2.2, ((continuous_prod_of_discrete_left
    (f := fun q : Fin r × N => g q.1 q.2)).2 fun j => (g j).continuous).comp continuous_snd⟩
  let gB : C(P, W') := ⟨fun v => g' v.1 v.2.2, ((continuous_prod_of_discrete_left
    (f := fun q : Fin r' × N => g' q.1 q.2)).2 fun i => (g' i).continuous).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  obtain ⟨ρ, hρ, hρ0⟩ := exists_retraction_of_collar S.injective_left
    (β := S.collar) S.isOpenEmbedding_collar.isEmbedding
    (q := (⟨fun v => v.1, continuous_fst⟩ : C(P, Fin r')).prodMk gA)
    S.collar_zero (isCompact_range S.right.continuous).isClosed
    (fun p ⟨q', hq⟩ => by
      obtain ⟨w, hw, -⟩ := (S.left_eq_right_iff _ _ _ _).1 hq.symm
      exact ⟨(p.1, q'.1, w), (congrArg S.left (show p = (p.1, g q'.1 w) from Prod.ext rfl hw)).trans
        (S.collar_zero (p.1, q'.1, w)).symm⟩)
    (S.collar_mem_range_right_iff hgr)
    (fun t ht v => (S.collar_mem_range_left_iff hgr' t v).2 ht.le)
  let flip : C(ℝ × P, X) := S.collar.comp ⟨fun p => (-p.1, p.2), by fun_prop⟩
  have hflip : range flip = range S.collar := by
    ext x
    refine ⟨fun ⟨p, hp⟩ => ⟨_, hp⟩, fun ⟨p, hp⟩ => ⟨(-p.1, p.2), ?_⟩⟩
    show S.collar (- -p.1, p.2) = x
    rw [neg_neg]
    exact hp
  obtain ⟨ρ', hρ', hρ0'⟩ := exists_retraction_of_collar S.injective_right (β := flip)
    (S.isOpenEmbedding_collar.isEmbedding.comp
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl P)).isEmbedding)
    (q := (⟨fun v => v.2.1, by fun_prop⟩ : C(P, Fin r)).prodMk gB)
    (fun v => by
      show S.collar (-0, v) = _
      rw [neg_zero]
      exact S.collar_zero_right v)
    (isCompact_range S.left.continuous).isClosed
    (fun p ⟨q', hq⟩ => by
      obtain ⟨w, -, hw⟩ := (S.left_eq_right_iff _ _ _ _).1 hq
      refine ⟨(q'.1, p.1, w), ?_⟩
      show _ = S.collar (-0, _)
      rw [neg_zero, S.collar_zero_right]
      exact congrArg S.right (Prod.ext rfl hw))
    (fun t v => (S.collar_mem_range_left_iff hgr' (-t) v).trans neg_nonpos)
    (fun t ht v => (S.collar_mem_range_right_iff hgr (-t) v).2 (neg_nonneg.2 ht.le))
  let πA : C(A, W) := (⟨Prod.snd, continuous_snd⟩ : C(Fin r' × W, W)).comp ρ
  let πB : C(B, W') := ((⟨Prod.snd, continuous_snd⟩ : C(Fin r × W', W')).comp ρ').comp
    ⟨fun x => ⟨x.1, hflip.symm ▸ x.2⟩, by fun_prop⟩
  let cA : C(ℝ × P, A) := ⟨fun p => ⟨S.collar p, Or.inr ⟨p, rfl⟩⟩, by fun_prop⟩
  let cB : C(ℝ × P, B) := ⟨fun p => ⟨S.collar p, Or.inr ⟨p, rfl⟩⟩, by fun_prop⟩
  let π : C(ℝ × P, P) := ⟨Prod.snd, continuous_snd⟩
  have hA0 : ∀ v, πA (cA (0, v)) = gA v := fun v => congrArg Prod.snd (hρ0 v)
  have hB0 : ∀ v, πB (cB (0, v)) = gB v := fun v => by
    refine (congrArg (fun x => (ρ' x).2) (Subtype.ext ?_)).trans (congrArg Prod.snd (hρ0' v))
    show S.collar (0, v) = S.collar (-0, v)
    rw [neg_zero]
  let H₀ : C(ℝ × P, ℝ × P) := ⟨fun p => (0, p.2), by fun_prop⟩
  have hH : (ContinuousMap.id (ℝ × P)).Homotopic H₀ :=
    ⟨⟨⟨fun q => ((1 - (q.1 : ℝ)) * q.2.1, q.2.2), by fun_prop⟩, fun p => by simp,
      fun p => by simp [H₀]⟩⟩
  have hcollapse : ∀ {Y : Type} [TopologicalSpace Y] (f : C(ℝ × P, Y)) (f₀ : C(P, Y)),
      (∀ v, f (0, v) = f₀ v) → singularCohomologyB.map ℤ G 1 f =
        singularCohomologyB.map ℤ G 1 (f₀.comp π) := fun {Y} _ f f₀ h => by
    refine singularCohomologyB.map_eq_of_homotopic ℤ G 1 ?_
    have h1 := (ContinuousMap.Homotopic.refl f).comp hH
    rwa [ContinuousMap.comp_id, show f.comp H₀ = f₀.comp π from
      ContinuousMap.ext fun p => h p.2] at h1
  -- the two cocycles on the collar are cohomologous
  have hmid : singularCohomologyB.map ℤ G 1 gA (Submodule.Quotient.mk ⟨a, ha⟩) =
      singularCohomologyB.map ℤ G 1 gB (Submodule.Quotient.mk ⟨a', ha'⟩) := by
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk]
    refine class_eq_of_forall_ofPath_eq fun v γ => ?_
    have h1 : ∀ t, (γ t).1 = v.1 ∧ (γ t).2.1 = v.2.1 := fun t => by
      have hc := ((IsLocallyConstant.iff_continuous (fun w : P => (w.1, w.2.1))).2
        (by fun_prop)).comp_continuous γ.continuous
      have := hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)
      simp only [comp_apply, γ.source] at this
      exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩
    let δ : Path v.2.2 v.2.2 :=
      (γ.map (f := fun w : P => w.2.2) (by fun_prop))
    show a (singularSimplexMap 1 gA (ofPath γ)) = a' (singularSimplexMap 1 gB (ofPath γ))
    have eA : singularSimplexMap 1 gA (ofPath γ) = singularSimplexMap 1 (g v.2.1) (ofPath δ) :=
      ext_toMap fun s => by
        simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
        show g (γ _).2.1 (γ _).2.2 = _
        rw [(h1 _).2]
        rfl
    have eB : singularSimplexMap 1 gB (ofPath γ) = singularSimplexMap 1 (g' v.1) (ofPath δ) :=
      ext_toMap fun s => by
        simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
        show g' (γ _).1 (γ _).2.2 = _
        rw [(h1 _).1]
        rfl
    rw [eA, eB]
    exact hagree v.2.1 v.1 _ δ
  have hclass : singularCohomologyB.map ℤ G 1 (πA.comp cA) (Submodule.Quotient.mk ⟨a, ha⟩) =
      singularCohomologyB.map ℤ G 1 (πB.comp cB) (Submodule.Quotient.mk ⟨a', ha'⟩) := by
    rw [hcollapse _ gA hA0, hcollapse _ gB hB0, singularCohomologyB.map_comp,
      singularCohomologyB.map_comp]
    exact congrArg (singularCohomologyB.map ℤ G 1 π) hmid
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk] at hclass
  obtain ⟨κ₀, hκ₀⟩ := exists_eq_add_sub_of_class_eq hclass
  -- the extension of the function
  let κ₁ : X → G := Function.extend S.collar κ₀ 0
  let ε : singularCochain X G 1 :=
    singularCoboundary ℤ X G 0 fun v => κ₁ (toMap v default)
  have hε : ∀ e, ε e = κ₁ (toMap e (stdSimplex.vertex 1)) - κ₁ (toMap e (stdSimplex.vertex 0)) := by
    intro e
    show singularCoboundary ℤ X G 0 _ e = _
    conv_lhs => rw [← ofPath_edgePath e]
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    simp [vertexAt, sub_eq_add_neg]
  let aA : singularCochain A G 1 := singularCocycleMap ℤ G 1 πA ⟨a, ha⟩
  let aB : singularCochain B G 1 := singularCocycleMap ℤ G 1 πB ⟨a', ha'⟩
  have hdext : ∀ (V : Set X) (χ : singularCochain V G 1), χ ∈ singularCocyclesB ℤ V G 1 →
      IsVanishingOn (singularCoboundary ℤ X G 1 (extendByZero V χ)) V := fun V χ hχ => by
    rw [isVanishingOn_iff_comp_singularSimplexMap]
    intro τ
    have h1 : singularCochainMap ℤ G 1 (subsetInclusion V) (extendByZero V χ) = χ :=
      funext fun e => by
        rw [singularCochainMap_apply]
        exact extendByZero_singularSimplexMap χ e
    have h2 := congrFun (singularCochainMap_singularCoboundary ℤ G 1 (subsetInclusion V)
      (extendByZero V χ)) τ
    simp only [h1, LinearMap.mem_ker.1 hχ, singularCochainMap_apply] at h2
    exact h2
  obtain ⟨aX, haX, hXA, hXB⟩ := exists_cocycle_of_isOpen_union S.isOpen_left_union_collar
    S.isOpen_right_union_collar
    (show A ∪ B = univ from eq_univ_of_forall fun x =>
      (S.range_union.ge (mem_univ x)).imp Or.inl Or.inl)
    (α := extendByZero A aA) (β := extendByZero B aB + ε)
    (hdext A aA (singularCocycleMap ℤ G 1 πA ⟨a, ha⟩).2)
    (by
      rw [map_add, show singularCoboundary ℤ X G 1 ε = 0 from
        singularCoboundary_singularCoboundary _ _, add_zero]
      exact hdext B aB (singularCocycleMap ℤ G 1 πB ⟨a', ha'⟩).2)
    (fun σ hσ => by
      have hcol : ∀ t, toMap σ t ∈ range S.collar := fun t => by
        rcases hσ t with ⟨⟨⟨i, x⟩, hx⟩ | h, ⟨⟨j, y⟩, hy⟩ | h'⟩
        · obtain ⟨w, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 (hx.trans hy.symm)
          exact ⟨(0, (i, j, w)), (S.collar_zero (i, j, w)).trans hx⟩
        all_goals assumption
      let τ := singularSimplexMap 1
        (S.isOpenEmbedding_collar.isEmbedding.toHomeomorph.symm : C(range S.collar, ℝ × P))
        (restrictSimplex σ hcol)
      have hτ : ∀ s, S.collar (toMap τ s) = toMap σ s := fun s => by
        simp only [τ, toMap_singularSimplexMap, ContinuousMap.comp_apply]
        let eC := S.isOpenEmbedding_collar.isEmbedding.toHomeomorph
        show ((eC (eC.symm _)) : range S.collar).1 = _
        rw [eC.apply_symm_apply]
        exact toMap_restrictSimplex σ hcol s
      have eA : restrictSimplex σ (fun t => (hσ t).1) = singularSimplexMap 1 cA τ :=
        ext_toMap fun s => Subtype.ext ((toMap_restrictSimplex _ _ s).trans (by
          simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
          exact (hτ s).symm))
      have eB : restrictSimplex σ (fun t => (hσ t).2) = singularSimplexMap 1 cB τ :=
        ext_toMap fun s => Subtype.ext ((toMap_restrictSimplex _ _ s).trans (by
          simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
          exact (hτ s).symm))
      have h := hκ₀ τ
      simp only [coe_singularCocycleMap, singularCochainMap_apply] at h
      rw [Pi.sub_apply, Pi.add_apply, extendByZero_apply_of_mem _ _ fun t => (hσ t).1,
        extendByZero_apply_of_mem _ _ fun t => (hσ t).2, eA, eB, hε, ← hτ, ← hτ]
      simp only [κ₁, S.isOpenEmbedding_collar.injective.extend_apply, aA, aB,
        coe_singularCocycleMap, singularCochainMap_apply, ← singularSimplexMap_comp] at h ⊢
      erw [h]
      abel)
  refine ⟨aX, haX, fun j y => κ₁ (S.rightCopy j y), fun i e => ?_, fun j e => ?_⟩
  · have hm : ∀ t, toMap (singularSimplexMap 1 (S.leftCopy i) e) t ∈ A := fun t => by
      rw [toMap_singularSimplexMap]
      exact Or.inl ⟨(i, toMap e t), rfl⟩
    rw [sub_eq_zero.1 (hXA _ hm), extendByZero_apply_of_mem _ _ hm]
    show a (singularSimplexMap 1 πA _) = a e
    refine congrArg a (ext_toMap fun s => ?_)
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
    refine (congrArg (fun x => (ρ x).2) (Subtype.ext ?_)).trans
      (congrArg Prod.snd (hρ (i, toMap e s)))
    rw [toMap_restrictSimplex, toMap_singularSimplexMap]
    rfl
  · have hm : ∀ t, toMap (singularSimplexMap 1 (S.rightCopy j) e) t ∈ B := fun t => by
      rw [toMap_singularSimplexMap]
      exact Or.inl ⟨(j, toMap e t), rfl⟩
    rw [sub_eq_zero.1 (hXB _ hm), Pi.add_apply, extendByZero_apply_of_mem _ _ hm, hε]
    refine congrArg₂ (· + ·) ?_ ?_
    · show a' (singularSimplexMap 1 πB _) = a' e
      refine congrArg a' (ext_toMap fun s => ?_)
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      refine (congrArg (fun x => (ρ' x).2) (Subtype.ext ?_)).trans
        (congrArg Prod.snd (hρ' (j, toMap e s)))
      show ((toMap (restrictSimplex _ hm) s : B) : X) = _
      rw [toMap_restrictSimplex, toMap_singularSimplexMap]
      rfl
    · rw [toMap_singularSimplexMap]
      rfl

end Knot.CassonGordon.SeamGluing
