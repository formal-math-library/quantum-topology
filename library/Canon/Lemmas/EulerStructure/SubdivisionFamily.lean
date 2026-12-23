/-
Fundamental families of cells and cellular subdivisions.
-/
import Canon.EulerStructure.Torsion
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.EulerStructure.SubdivisionImage
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental families of cells of a subdivision

Let `p : E → X` be a covering of a space `X` carrying two CW structures `cw` and `cw'`, the
second one a cellular subdivision of the first.

## Main results

* `Topology.CWComplex.FundamentalFamily.exists_lift_subset`: a cell of `cw'` inside an open cell
  of `cw` has a lift to `E` inside the cell over it of a given fundamental family of `cw`.
* `Topology.CWComplex.IsEulerTorsion.exists_eulerChain_of_spider`: the projection of a spider
  of a fundamental family is an Euler chain, with the projections of its feet as points.
* `Topology.CWComplex.IsEulerTorsion.IsFamilyOf.of_refines`: if every cell of a fundamental
  family of `cw'` in a maximal abelian covering lies in a cell of a fundamental family of `cw`,
  then the Euler structure of the first family is the image, under the canonical map of Euler
  structures of a subdivision, of the Euler structure of the second.
-/

universe u

open CategoryTheory AlgebraicTopology Set Metric

namespace Topology.CWComplex

section Lift

variable {X : Type u} [TopologicalSpace X] {E : Type u} [TopologicalSpace E]

/-- **Lifting a cell of a subdivision into a cell of a fundamental family.** Let `f` be a
fundamental family of cells, for a CW structure `cw` of `X`, in the total space of a covering
`p : E → X`, and let a cell of a second CW structure `cw'` have its open cell inside the open
cell `(n, i)` of `cw`. Then the characteristic map of that cell has a lift to `E` that maps the
open ball into the open cell of the family over `(n, i)`. -/
theorem FundamentalFamily.exists_lift_subset {cw' cw : CWComplex (univ : Set X)} {p : E → X}
    (f : FundamentalFamily (cw := cw) p) {n' : ℕ} {i' : cw'.cell n'} {n : ℕ} {i : cw.cell n}
    (h : cw'.map n' i' '' ball 0 1 ⊆ cw.map n i '' ball 0 1) :
    ∃ g : C(closedBall (0 : Fin n' → ℝ) 1, E), (∀ v, p (g v) = cw'.map n' i' v) ∧
      g '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
        FundamentalFamily.lift (cw := cw) f n i '' {v | (v : Fin n → ℝ) ∈ ball 0 1} := by
  have hp := FundamentalFamily.isCoveringMap (cw := cw) f
  have h0 : (0 : Fin n' → ℝ) ∈ closedBall (0 : Fin n' → ℝ) 1 := mem_closedBall_self zero_le_one
  have hsrc : (cw.map n i).source = ball 0 1 := cw.source_eq n i
  have htgt : ∀ v : Fin n' → ℝ, v ∈ ball (0 : Fin n' → ℝ) 1 →
      cw'.map n' i' v ∈ (cw.map n i).target := by
    intro v hv
    rw [← (cw.map n i).image_source_eq_target, hsrc]
    exact h ⟨v, hv, rfl⟩
  have hsymm : ∀ v : Fin n' → ℝ, v ∈ ball (0 : Fin n' → ℝ) 1 →
      (cw.map n i).symm (cw'.map n' i' v) ∈ ball (0 : Fin n → ℝ) 1 := by
    intro v hv
    rw [← hsrc]
    exact (cw.map n i).map_target (htgt v hv)
  let e₀ : E := FundamentalFamily.lift (cw := cw) f n i
    ⟨(cw.map n i).symm (cw'.map n' i' 0), ball_subset_closedBall (hsymm 0 (mem_ball_self one_pos))⟩
  have he₀ : p e₀ = cw'.map n' i' 0 := by
    rw [FundamentalFamily.apply_lift (cw := cw) f]
    exact (cw.map n i).right_inv (htgt 0 (mem_ball_self one_pos))
  have : ContractibleSpace (closedBall (0 : Fin n' → ℝ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, h0⟩
  have : LocallyPathConnectedSpace (closedBall (0 : Fin n' → ℝ) 1) :=
    (convex_closedBall 0 1).locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨fun v => cw'.map n' i' v, (cw'.continuousOn n' i').domRestrict⟩ :
      C(closedBall (0 : Fin n' → ℝ) 1, X)) ⟨0, h0⟩ e₀ he₀
  have hgv : ∀ v, p (g v) = cw'.map n' i' v := fun v => congrFun hg v
  refine ⟨g, hgv, ?_⟩
  have hA : PreconnectedSpace
      (Subtype.val ⁻¹' ball (0 : Fin n' → ℝ) 1 : Set (closedBall (0 : Fin n' → ℝ) 1)) :=
    isPreconnected_iff_preconnectedSpace.1
      (((convex_ball (0 : Fin n' → ℝ) 1).isPathConnected
        ⟨0, mem_ball_self one_pos⟩).preimage_coe ball_subset_closedBall).isConnected.isPreconnected
  let s : (Subtype.val ⁻¹' ball (0 : Fin n' → ℝ) 1 : Set (closedBall (0 : Fin n' → ℝ) 1)) → E :=
    fun v => FundamentalFamily.lift (cw := cw) f n i
      ⟨(cw.map n i).symm (cw'.map n' i' v.1.1), ball_subset_closedBall (hsymm v.1.1 v.2)⟩
  have hs : Continuous s := by
    refine (FundamentalFamily.lift (cw := cw) f n i).continuous.comp
      (Continuous.subtype_mk ?_ _)
    refine ContinuousOn.comp_continuous (cw.continuousOn_symm n i) ?_ fun v => htgt v.1.1 v.2
    exact ((cw'.continuousOn n' i').domRestrict).comp continuous_subtype_val
  have hgs : (fun v : (Subtype.val ⁻¹' ball (0 : Fin n' → ℝ) 1 :
      Set (closedBall (0 : Fin n' → ℝ) 1)) => g v.1) = s := by
    refine hp.eq_of_comp_eq (g.continuous.comp continuous_subtype_val) hs ?_
      ⟨⟨0, h0⟩, mem_ball_self one_pos⟩ hg0
    funext v
    show p (g v.1) = p (s v)
    rw [hgv, FundamentalFamily.apply_lift (cw := cw) f]
    exact ((cw.map n i).right_inv (htgt v.1.1 v.2)).symm
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨⟨(cw.map n i).symm (cw'.map n' i' v.1), ball_subset_closedBall (hsymm v.1 hv)⟩,
    hsymm v.1 hv, (congrFun hgs ⟨v, hv⟩).symm⟩

end Lift

section Spider

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (univ : Set X)]
  [fin : Finite (univ : Set X)] {E : Type u} [TopologicalSpace E] {p : C(E, X)}

/-- **The projection of a spider is an Euler chain.** Let the alternating number of the cells of
the finite CW complex `X` vanish, and let `σ c`, for every cell `c` of `X`, be an arc in `E`
from one point `x` to a point of the open cell over `c` of a fundamental family of cells. Then
the projection of the spider `∑ c, (-1) ^ dim c • σ c` is the chain of an Euler chain of `X`,
whose points are the projections of the feet of the spider. -/
theorem IsEulerTorsion.exists_eulerChain_of_spider
    (hχ : signedCellSum (fun _ : Σ n, cell (univ : Set X) n => (1 : ℤ)) = 0)
    (f : FundamentalFamily p) (x : E)
    (σ : (Σ n, cell (univ : Set X) n) → C(stdSimplex ℝ (Fin 2), E))
    (hx : ∀ c, σ c (stdSimplex.vertex 0) = x)
    (hσ : ∀ c, σ c (stdSimplex.vertex 1) ∈
      f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ ball 0 1}) :
    ∃ ξ : EulerChain X, ξ.chain = signedCellSum (fun c => simplexChain (p.comp (σ c))) ∧
      ∀ c, ξ.point c = p (σ c (stdSimplex.vertex 1)) := by
  refine ⟨{ chain := signedCellSum fun c => simplexChain (p.comp (σ c))
            point := fun c => p (σ c (stdSimplex.vertex 1))
            point_mem := fun c => ?_
            d_chain := ?_ }, rfl, fun c => rfl⟩
  · obtain ⟨v, hv, hve⟩ := hσ c
    rw [← hve, f.apply_lift]
    exact ⟨v, hv, rfl⟩
  · rw [d_signedCellSum_simplexChain]
    have h0 : (fun c : Σ n, cell (univ : Set X) n => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) ((p.comp (σ c)) (stdSimplex.vertex 0)))) =
        fun _ => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p x)) := by
      funext c
      rw [ContinuousMap.comp_apply, hx]
    rw [h0, signedCellSum_const, hχ, zero_smul, sub_zero]
    rfl

end Spider

section Refines

variable {X : Type u} [TopologicalSpace X] {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]

/-- **The Euler structure of a fundamental family of a subdivision.** Let `cw'` be a cellular
subdivision of the finite CW structure `cw` of `X`, and let `f` and `f'` be fundamental families
of cells of `cw` and of `cw'` in a maximal abelian covering of `X` such that every open cell of
`f'` lies in an open cell of `f`. If the Euler structure `e` of `cw` arises from `f`, then its
image `e'` among the Euler structures of `cw'` arises from `f'`: a spider of `f'` differs from a
spider of `f`, completed by arcs inside the cells of `f`, by a closed chain of the covering, and
closed chains of the covering project to boundaries. -/
theorem IsEulerTorsion.IsFamilyOf.of_refines {cw' cw : CWComplex (univ : Set X)}
    {fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw')}
    {fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw)}
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p)
    {f : FundamentalFamily (cw := cw) p} {f' : FundamentalFamily (cw := cw') p}
    (href : ∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
      FundamentalFamily.lift (cw := cw') f' n' i' '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
        FundamentalFamily.lift (cw := cw) f n i '' {v | (v : Fin n → ℝ) ∈ ball 0 1})
    {e : EulerStructure X (cw := cw) (fin := fin)}
    {e' : EulerStructure X (cw := cw') (fin := fin')}
    (hf : IsEulerTorsion.IsFamilyOf (cw := cw) (fin := fin) f e)
    (he : EulerStructure.IsSubdivisionImage e e') :
    IsEulerTorsion.IsFamilyOf (cw := cw') (fin := fin') f' e' := by
  have hE : PathConnectedSpace E := hp.2.1
  obtain ⟨x, σ, ξ, hx, hσ, hξ, rfl⟩ := hf
  have he₀ := he
  obtain ⟨-, ξ₀, ξ₀', γ₀, -, -, hγ₀, hc₀⟩ := he₀
  have hχ : @signedCellSum X _ cw _ _ (fun _ => (1 : ℤ)) = 0 :=
    @EulerChain.signedCellSum_one X _ cw fin ξ
  have hχ' : @signedCellSum X _ cw' _ _ (fun _ => (1 : ℤ)) = 0 :=
    @EulerChain.signedCellSum_one X _ cw' fin' ξ₀'
  -- the points of the Euler chain are the projections of the feet of the spider
  obtain ⟨ξ₁, hξ₁, hpt⟩ :=
    @IsEulerTorsion.exists_eulerChain_of_spider X _ cw fin E _ p hχ f x σ hx hσ
  have hξξ₁ : ξ = ξ₁ := @EulerChain.eq_of_chain_eq X _ cw fin ξ ξ₁ (hξ.trans hξ₁.symm)
  subst hξξ₁
  -- a spider of the family of the subdivision, with the same centre
  have hU : PathConnectedSpace (univ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.1 (pathConnectedSpace_iff_univ.1 inferInstance)
  have h0 : ∀ n : ℕ, (0 : Fin n → ℝ) ∈ closedBall (0 : Fin n → ℝ) 1 := fun n =>
    mem_closedBall_self zero_le_one
  choose σ' _ hx' hσ'1 using fun c' : Σ n, cw'.cell n =>
    exists_simplex_joining (univ : Set E) (mem_univ x)
      (mem_univ (FundamentalFamily.lift (cw := cw') f' c'.1 c'.2 ⟨0, h0 c'.1⟩))
  have hσ' : ∀ c' : Σ n, cw'.cell n, σ' c' (stdSimplex.vertex 1) ∈
      FundamentalFamily.lift (cw := cw') f' c'.1 c'.2 '' {v | (v : Fin c'.1 → ℝ) ∈ ball 0 1} :=
    fun c' => ⟨⟨0, h0 c'.1⟩, mem_ball_self one_pos, (hσ'1 c').symm⟩
  obtain ⟨ξ', hξ', hpt'⟩ :=
    @IsEulerTorsion.exists_eulerChain_of_spider X _ cw' fin' E _ p hχ' f' x σ' hx' hσ'
  suffices h : e' = @EulerStructure.mk X _ cw' fin' ξ' by
    rw [h]
    exact ⟨x, σ', ξ', hx', hσ', hξ', rfl⟩
  have hmem : ∀ (c : Σ n, cw.cell n) (y : E),
      y ∈ FundamentalFamily.lift (cw := cw) f c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ ball 0 1} →
      p y ∈ cw.map c.1 c.2 '' ball 0 1 := by
    rintro c _ ⟨v, hv, rfl⟩
    rw [FundamentalFamily.apply_lift (cw := cw) f]
    exact ⟨v, hv, rfl⟩
  -- the cell of `cw` over which a cell of the subdivision lies
  choose pn pi hpar using href
  let par : (Σ n, cw'.cell n) → (Σ n, cw.cell n) := fun c' => ⟨pn c'.1 c'.2, pi c'.1 c'.2⟩
  have hparX : ∀ c' : Σ n, cw'.cell n,
      cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map (par c').1 (par c').2 '' ball 0 1 := by
    rintro c' _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hpar c'.1 c'.2 ⟨⟨v, ball_subset_closedBall hv⟩, hv, rfl⟩
    exact ⟨w, hw, (FundamentalFamily.apply_lift (cw := cw) f (par c').1 (par c').2 w).symm.trans
      ((congrArg p hwe).trans (FundamentalFamily.apply_lift (cw := cw') f' c'.1 c'.2 _))⟩
  -- regrouping the alternating sums along the subdivision
  choose par₀ hγ₀r hγ₀0 hγ₀1 using hγ₀
  have hpar₀ : ∀ c', par₀ c' = par c' := by
    intro c'
    by_contra hne
    have hd := @RelCWComplex.disjoint_openCell_of_ne X _ univ ∅
      (@instRelCWComplex X _ univ cw) _ _ _ _ hne
    refine Set.disjoint_left.1 hd ?_ (hparX c' (@EulerChain.point_mem X _ cw' fin' ξ₀' c'))
    rw [← hγ₀1]
    exact hγ₀r c' ⟨_, rfl⟩
  have hre : ∀ {M : Type u} [AddCommGroup M] (P : (Σ n, cw.cell n) → M),
      @signedCellSum X _ cw' _ _ (fun c' => P (par c')) = @signedCellSum X _ cw _ _ P := by
    intro M _ P
    have h := EulerChain.signedCellSum_eq_of_chain_eq ξ₀ ξ₀' γ₀ par₀ hγ₀0 hγ₀1 hc₀ P
    simp only [hpar₀] at h
    exact h.symm
  -- arcs inside the cells of `f` from the feet of the first spider to those of the second
  have hU : ∀ c : Σ n, cw.cell n, PathConnectedSpace
      (FundamentalFamily.lift (cw := cw) f c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ ball 0 1}) := by
    intro c
    refine isPathConnected_iff_pathConnectedSpace.1
      (IsPathConnected.image ?_ (FundamentalFamily.lift (cw := cw) f c.1 c.2).continuous)
    exact ((convex_ball (0 : Fin c.1 → ℝ) 1).isPathConnected
      ⟨0, mem_ball_self one_pos⟩).preimage_coe ball_subset_closedBall
  choose δ hδr hδ0 hδ1 using fun c' : Σ n, cw'.cell n =>
    @exists_simplex_joining E _ _ (hU (par c')) _ _ (hσ (par c')) (hpar c'.1 c'.2 (hσ' c'))
  -- the Euler chain of the subdivision made of the first spider and the arcs
  have hd : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
        (@EulerChain.chain X _ cw fin ξ +
          @signedCellSum X _ cw' _ _ (fun c' => simplexChain (p.comp (δ c')))) =
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          (@EulerChain.point X _ cw' fin' ξ' c'))) := by
    rw [map_add, @EulerChain.d_chain X _ cw fin ξ,
      @d_signedCellSum_simplexChain X _ cw' fin' X _]
    simp only [ContinuousMap.comp_apply, hδ0, hδ1, ← hpt, ← hpt']
    rw [hre (fun c => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
      (@EulerChain.point X _ cw fin ξ c)))]
    exact add_sub_cancel _ _
  let ξb : @EulerChain X _ cw' fin' := @EulerChain.mk X _ cw' fin' _
    (@EulerChain.point X _ cw' fin' ξ') (@EulerChain.point_mem X _ cw' fin' ξ') hd
  have himg : EulerStructure.IsSubdivisionImage (@EulerStructure.mk X _ cw fin ξ)
      (@EulerStructure.mk X _ cw' fin' ξb) := by
    refine ⟨he.1, ξ, ξb, fun c' => p.comp (δ c'), rfl, rfl, fun c' => ⟨par c', ?_, ?_, ?_⟩, rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact hmem (par c') _ (hδr c' ⟨s, rfl⟩)
    · rw [ContinuousMap.comp_apply, hδ0, hpt]
    · show _ = @EulerChain.point X _ cw' fin' ξ' c'
      rw [ContinuousMap.comp_apply, hδ1, hpt']
  rw [EulerStructure.IsSubdivisionImage.unique he himg]
  refine Quot.sound (@EulerChain.isQuotient_zero_of_sub_mem_range X _ cw' fin' ξb ξ' rfl ?_)
  -- the two spiders and the arcs form a closed chain of the covering
  have hS : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).d 1 0).hom
        (@signedCellSum X _ cw _ _ (fun c => simplexChain (σ c)) +
          @signedCellSum X _ cw' _ _ (fun c' => simplexChain (δ c')) -
          @signedCellSum X _ cw' _ _ (fun c' => simplexChain (σ' c'))) = 0 := by
    rw [map_sub, map_add, @d_signedCellSum_simplexChain X _ cw fin E _,
      @d_signedCellSum_simplexChain X _ cw' fin' E _,
      @d_signedCellSum_simplexChain X _ cw' fin' E _]
    simp only [hx, hx', hδ0, hδ1]
    rw [@signedCellSum_const X _ cw fin, @signedCellSum_const X _ cw' fin', hχ, hχ', zero_smul,
      sub_zero, sub_zero, hre (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ c (stdSimplex.vertex 1))))]
    exact sub_eq_zero.2 (add_sub_cancel _ _)
  obtain ⟨w, hw⟩ := hp.exists_d_eq_map _ hS
  refine ⟨w, hw.trans ?_⟩
  have e1 : ∀ τ : (Σ n, cw.cell n) → C(stdSimplex ℝ (Fin 2), E),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom
          (@signedCellSum X _ cw _ _ fun c => simplexChain (τ c)) =
        @signedCellSum X _ cw _ _ fun c => simplexChain (p.comp (τ c)) := by
    intro τ
    refine (@map_signedCellSum X _ cw fin _ _ _ _
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom.toAddMonoidHom
      (fun c => simplexChain (τ c))).trans ?_
    congr 1
    funext c
    exact map_simplexChain p (τ c)
  have e2 : ∀ τ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), E),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom
          (@signedCellSum X _ cw' _ _ fun c => simplexChain (τ c)) =
        @signedCellSum X _ cw' _ _ fun c => simplexChain (p.comp (τ c)) := by
    intro τ
    refine (@map_signedCellSum X _ cw' fin' _ _ _ _
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom.toAddMonoidHom
      (fun c => simplexChain (τ c))).trans ?_
    congr 1
    funext c
    exact map_simplexChain p (τ c)
  rw [map_sub, map_add, e1, e2, e2]
  show _ = @EulerChain.chain X _ cw fin ξ + _ - @EulerChain.chain X _ cw' fin' ξ'
  rw [hξ, hξ']
  rfl

end Refines

end Topology.CWComplex
