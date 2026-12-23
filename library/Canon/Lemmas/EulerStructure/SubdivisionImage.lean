/-
The correspondence of Euler structures under cellular subdivision.
-/
import Canon.Lemmas.CWComplex.SubdivisionCount
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Euler structures of a cellular subdivision

For finite CW structures `cw` and `cw'` on a space `X`, with `cw'` a cellular subdivision of
`cw`:

* for the trivial subdivision, the correspondence of Euler structures is the identity, and the
  correspondence of Euler structures of a subdivision commutes with the action of `H₁(X)`;
* an Euler structure has at most one image among the Euler structures of a subdivision, and an
  Euler structure of the subdivision is the image of at most one Euler structure;
* on a Hausdorff space, every Euler structure has an image and every Euler structure of the
  subdivision is an image, so the correspondence is a bijection: the cells of the subdivision
  inside a cell of dimension `n` have the alternating number `(-1) ^ n`;
* the correspondence is transitive: for a subdivision of a subdivision, the image of the image
  of an Euler structure is its image.

## Main results

* `Topology.CWComplex.EulerStructure.IsSubdivisionImage.unique`: the image is unique.
* `Topology.CWComplex.EulerStructure.IsSubdivisionImage.vadd`: the correspondence commutes with
  the action of `H₁(X)`.
* `Topology.CWComplex.EulerStructure.exists_isSubdivisionImage`: the image exists.
* `Topology.CWComplex.EulerStructure.existsUnique_isSubdivisionImage`: the correspondence is a
  bijection.
* `Topology.CWComplex.EulerStructure.IsSubdivisionImage.trans`: the correspondence is
  transitive.
-/

namespace Topology.CWComplex

universe u

open CategoryTheory AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

section Subdivision

omit cw fin in
/-- A CW structure is a cellular subdivision of itself. -/
theorem isSubdivision_refl (cw : CWComplex (Set.univ : Set X)) : IsSubdivision cw cw :=
  fun n i => ⟨n, i, subset_rfl⟩

omit cw fin in
/-- A subdivision of a subdivision is a subdivision. -/
theorem IsSubdivision.trans {cw'' cw' cw : CWComplex (Set.univ : Set X)}
    (h : IsSubdivision cw'' cw') (h' : IsSubdivision cw' cw) : IsSubdivision cw'' cw := by
  intro n'' i''
  obtain ⟨n', i', hs⟩ := h n'' i''
  obtain ⟨n, i, hs'⟩ := h' n' i'
  exact ⟨n, i, hs.trans hs'⟩

omit cw fin in
/-- In a cellular subdivision, every open cell of the first structure is the union of the open
cells of the subdivision that it contains. -/
theorem IsSubdivision.image_ball_eq_iUnion {cw' cw : CWComplex (Set.univ : Set X)}
    (h : IsSubdivision cw' cw) (n : ℕ) (i : cw.cell n) :
    cw.map n i '' Metric.ball 0 1 = ⋃ (c' : Σ n', cw'.cell n')
      (_ : cw'.map c'.1 c'.2 '' Metric.ball 0 1 ⊆ cw.map n i '' Metric.ball 0 1),
        cw'.map c'.1 c'.2 '' Metric.ball 0 1 := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ ⋃ (n' : ℕ) (j : cw'.cell n'), cw'.map n' j '' Metric.ball 0 1 := by
      have h1 := @CWComplex.iUnion_openCell_eq_complex X _ Set.univ cw'
      exact h1.symm ▸ Set.mem_univ x
    obtain ⟨n', hn'⟩ := Set.mem_iUnion.1 hx'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn'
    obtain ⟨m, k, hk⟩ := h n' j
    have hmk : (⟨m, k⟩ : Σ n, cw.cell n) = ⟨n, i⟩ := by
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
        (@instRelCWComplex X _ Set.univ cw) m n k i hne
      exact Set.disjoint_left.1 hd (hk hj) hx
    obtain ⟨rfl, hk'⟩ := Sigma.mk.inj_iff.1 hmk
    obtain rfl := eq_of_heq hk'
    exact Set.mem_iUnion₂.2 ⟨⟨n', j⟩, hk, hj⟩
  · exact Set.iUnion₂_subset fun c' hc' => hc'

/-- For the trivial subdivision of `X` by itself, the Euler structure that corresponds to `e`
is `e`. -/
theorem EulerStructure.isSubdivisionImage_self_iff (e e' : EulerStructure X) :
    e.IsSubdivisionImage e' ↔ e' = e := by
  constructor
  · rintro ⟨-, ξ, ξ', γ, rfl, rfl, hγ, hc⟩
    have hex : ∀ c : Σ n, cell (Set.univ : Set X) n, Set.range (γ c) ⊆ openCell c.1 c.2 ∧
        γ c (stdSimplex.vertex 0) = ξ.point c := by
      intro c'
      obtain ⟨c, hr, h0, h1⟩ := hγ c'
      have hcc : c = c' := by
        by_contra hne
        have hd := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hne
        exact Set.disjoint_left.1 hd (hr ⟨_, h1⟩) (ξ'.point_mem c')
      subst hcc
      exact ⟨hr, h0⟩
    have h1 : ∀ c, γ c (stdSimplex.vertex 1) = ξ'.point c := by
      intro c'
      obtain ⟨c, -, -, h1⟩ := hγ c'
      exact h1
    have hδ : ∀ c : Σ n, cell (Set.univ : Set X) n, ∃ δ : C(stdSimplex ℝ (Fin 2), X),
        Set.range δ ⊆ openCell c.1 c.2 ∧ δ (stdSimplex.vertex 0) = ξ'.point c ∧
          δ (stdSimplex.vertex 1) = ξ.point c := by
      intro c
      have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
      exact exists_simplex_joining _ (ξ'.point_mem c) (ξ.point_mem c)
    choose δ hδr hδ0 hδ1 using hδ
    obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
      (ξ'.d_sub_add_signedCellSum ξ δ hδ0 hδ1)
    rw [EulerStructure.mk_eq_mk_iff]
    refine ⟨δ, hδr, hδ0, hδ1, z, hz, ?_⟩
    refine (Torsion.homologyπ_eq_zero_iff _ 1 z).2 ?_
    rw [hz, hc, add_sub_cancel_left, ← signedCellSum_add]
    apply signedCellSum_mem_range_d
    intro c
    have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
    exact exists_d_eq_simplexChain_add _ (γ c) (δ c) (hex c).1 (hδr c)
      (by rw [h1, hδ0]) (by rw [hδ1, (hex c).2])
  · rintro rfl
    obtain ⟨ξ, rfl⟩ := e'.exists_mk_eq
    have hd : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
          (signedCellSum fun c : Σ n, cell (Set.univ : Set X) n =>
            simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))) = 0 := by
      rw [← AddMonoidHom.coe_coe, map_signedCellSum]
      have h : ∀ c : Σ n, cell (Set.univ : Set X) n,
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
              (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))) = 0 := by
        intro c
        rw [d_simplexChain_one]
        exact sub_self _
      exact (congrArg signedCellSum (funext h)).trans signedCellSum_zero
    obtain ⟨w, hw⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hd
    refine ⟨isSubdivision_refl cw, ξ, ξ.addCycle w,
      fun c => ContinuousMap.const _ (ξ.point c), rfl, ?_, ?_, ?_⟩
    · rw [EulerStructure.mk_eq_mk_iff]
      have hq := ξ.isQuotient_addCycle w rfl
      have h0 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom w = 0 := by
        refine (Torsion.homologyπ_eq_zero_iff _ 1 w).2 ?_
        rw [hw]
        apply signedCellSum_mem_range_d
        intro c
        exact ⟨_, (simplexChain_const_one _).symm⟩
      rw [h0] at hq
      have hq' := hq.symm
      convert hq' using 1
      exact neg_zero.symm
    · intro c
      refine ⟨c, ?_, rfl, rfl⟩
      rintro _ ⟨s, rfl⟩
      exact ξ.point_mem c
    · show ξ.chain + _ = _
      rw [hw]

/-- The correspondence of Euler structures under subdivision is equivariant: if `e'`
corresponds to `e`, then `h +ᵥ e'` corresponds to `h +ᵥ e`, for every class `h` of `H₁(X)`. -/
theorem EulerStructure.IsSubdivisionImage.vadd {cw' : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {e : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    (he : EulerStructure.IsSubdivisionImage e e')
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    EulerStructure.IsSubdivisionImage (h +ᵥ e) (h +ᵥ e') := by
  obtain ⟨hs, ξ, ξ', γ, rfl, rfl, hγ, hc⟩ := he
  obtain ⟨z, hz⟩ := Torsion.homologyπ_surjective _ 1 h
  refine ⟨hs, @EulerChain.addCycle X _ cw fin ξ z, @EulerChain.addCycle X _ cw' fin' ξ' z, γ,
    @EulerStructure.vadd_mk X _ cw fin ξ h z hz, @EulerStructure.vadd_mk X _ cw' fin' ξ' h z hz,
    hγ, ?_⟩
  show @EulerChain.chain X _ cw' fin' ξ' + _ = @EulerChain.chain X _ cw fin ξ + _ + _
  rw [hc]
  abel

omit cw fin in
/-- If an Euler chain `ξ'` of a second CW structure on `X` is an Euler chain `ξ` plus the signed
sum of paths `γ c'` from the point of `ξ` in a cell `par c'` to the point of `ξ'` in the cell
`c'`, then an alternating sum over the cells of the first structure equals the alternating sum,
over the cells `c'` of the second structure, of the term of `par c'`: every cell of the first
structure is `par c'` for cells `c'` whose signs add up to its own sign. -/
theorem EulerChain.signedCellSum_eq_of_chain_eq {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (ξ : @EulerChain X _ cw fin) (ξ' : @EulerChain X _ cw' fin')
    (γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X))
    (par : (Σ n, cw'.cell n) → Σ n, cw.cell n)
    (h0 : ∀ c', γ c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ (par c'))
    (h1 : ∀ c', γ c' (stdSimplex.vertex 1) = @EulerChain.point X _ cw' fin' ξ' c')
    (hc : @EulerChain.chain X _ cw' fin' ξ' = @EulerChain.chain X _ cw fin ξ +
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c')))
    {M : Type u} [AddCommGroup M] (m : (Σ n, cw.cell n) → M) :
    @signedCellSum X _ cw M _ m = @signedCellSum X _ cw' M _ (fun c' => m (par c')) := by
  classical
  have hstar : @signedCellSum X _ cw _ _ (fun c => simplexChain
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (@EulerChain.point X _ cw fin ξ c))) =
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          (@EulerChain.point X _ cw fin ξ (par c')))) := by
    have hd' := @EulerChain.d_chain X _ cw' fin' ξ'
    rw [hc, map_add, @EulerChain.d_chain X _ cw fin ξ,
      @d_signedCellSum_simplexChain X _ cw' fin' X _ γ] at hd'
    simp only [h0, h1] at hd'
    exact (sub_eq_zero.1 (by rw [← sub_eq_zero] at hd'; rw [← hd']; abel))
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := 0)
    (fun ρ => if h : ∃ c, @EulerChain.point X _ cw fin ξ c = ρ (stdSimplex.vertex 0) then
      m h.choose else 0)
  have hΦc : ∀ c, Φ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
      (@EulerChain.point X _ cw fin ξ c))) = m c := by
    intro c
    rw [hΦ]
    have hex : ∃ c₁, @EulerChain.point X _ cw fin ξ c₁ =
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (@EulerChain.point X _ cw fin ξ c))
          (stdSimplex.vertex 0) :=
      ⟨c, rfl⟩
    rw [dif_pos hex]
    exact congrArg m (@EulerChain.point_injective X _ cw fin ξ _ _ hex.choose_spec)
  have e1 := @map_signedCellSum X _ cw fin _ _ _ _ Φ.toAddMonoidHom
    (fun c => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
      (@EulerChain.point X _ cw fin ξ c)))
  have e2 := @map_signedCellSum X _ cw' fin' _ _ _ _ Φ.toAddMonoidHom
    (fun c' => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
      (@EulerChain.point X _ cw fin ξ (par c'))))
  have e3 := congrArg Φ hstar
  refine Eq.trans ?_ ((e1.symm.trans (e3.trans e2)).trans ?_)
  · congr 1
    funext c
    exact (hΦc c).symm
  · congr 1
    funext c'
    exact hΦc (par c')

omit cw fin in
/-- **An Euler structure has at most one image among the Euler structures of a subdivision**:
the image does not depend on the Euler chains and the paths used to form it. -/
theorem EulerStructure.IsSubdivisionImage.unique {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e : @EulerStructure X _ cw fin} {e' e'' : @EulerStructure X _ cw' fin'}
    (h : EulerStructure.IsSubdivisionImage e e') (h' : EulerStructure.IsSubdivisionImage e e'') :
    e' = e'' := by
  obtain ⟨hs, ξ, ξ', γ, rfl, rfl, hγ, hc⟩ := h
  obtain ⟨-, η, η', δ, he, rfl, hδ, hc'⟩ := h'
  choose par hγr hγ0 hγ1 using hγ
  choose par' hδr hδ0 hδ1 using hδ
  -- the cell of `cw` that contains a cell of `cw'`
  have hsub : ∀ c' : Σ n, cw'.cell n,
      cw'.map c'.1 c'.2 '' Metric.ball 0 1 ⊆ cw.map (par c').1 (par c').2 '' Metric.ball 0 1 ∧
        par' c' = par c' := by
    intro c'
    obtain ⟨n, i, hni⟩ := hs c'.1 c'.2
    have e1 : (⟨n, i⟩ : Σ n, cw.cell n) = par c' := by
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
        (@instRelCWComplex X _ Set.univ cw) _ _ _ _ hne
      refine Set.disjoint_left.1 hd (hni (@EulerChain.point_mem X _ cw' fin' ξ' c')) ?_
      rw [← hγ1]
      exact hγr c' ⟨_, rfl⟩
    have e2 : (⟨n, i⟩ : Σ n, cw.cell n) = par' c' := by
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
        (@instRelCWComplex X _ Set.univ cw) _ _ _ _ hne
      refine Set.disjoint_left.1 hd (hni (@EulerChain.point_mem X _ cw' fin' η' c')) ?_
      rw [← hδ1]
      exact hδr c' ⟨_, rfl⟩
    exact ⟨e1 ▸ hni, e2.symm.trans e1⟩
  -- the two Euler chains of `cw` have trivial quotient
  obtain ⟨ε, hεr, hε0, hε1, z, hz, hz0⟩ := (@EulerStructure.mk_eq_mk_iff X _ cw fin ξ η).1 he
  obtain ⟨w, hw⟩ := (Torsion.homologyπ_eq_zero_iff _ 1 z).1 hz0
  -- paths inside the cells of `cw'` joining the points of the two Euler chains of `cw'`
  have hζ : ∀ c' : Σ n, cw'.cell n, ∃ ζ : C(stdSimplex ℝ (Fin 2), X),
      Set.range ζ ⊆ cw'.map c'.1 c'.2 '' Metric.ball 0 1 ∧
      ζ (stdSimplex.vertex 0) = @EulerChain.point X _ cw' fin' ξ' c' ∧
      ζ (stdSimplex.vertex 1) = @EulerChain.point X _ cw' fin' η' c' := by
    intro c'
    have := @RelCWComplex.contractibleSpace_openCell X _ Set.univ ∅
      (@instRelCWComplex X _ Set.univ cw') c'.1 c'.2
    exact exists_simplex_joining (@RelCWComplex.openCell X _ Set.univ ∅
      (@instRelCWComplex X _ Set.univ cw') c'.1 c'.2) (@EulerChain.point_mem X _ cw' fin' ξ' c')
      (@EulerChain.point_mem X _ cw' fin' η' c')
  choose ζ hζr hζ0 hζ1 using hζ
  obtain ⟨z', hz'⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
    (@EulerChain.d_sub_add_signedCellSum X _ cw' fin' ξ' η' ζ hζ0 hζ1)
  rw [@EulerStructure.mk_eq_mk_iff X _ cw' fin']
  refine ⟨ζ, hζr, hζ0, hζ1, z', hz', (Torsion.homologyπ_eq_zero_iff _ 1 z').2 ?_⟩
  -- inside a cell of `cw`, the four paths between the four points bound
  have hquad : ∀ c' : Σ n, cw'.cell n,
      simplexChain (γ c') - simplexChain (δ c') + simplexChain (ζ c') -
        simplexChain (ε (par c')) ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
    intro c'
    have hU := @RelCWComplex.contractibleSpace_openCell X _ Set.univ ∅
      (@instRelCWComplex X _ Set.univ cw) (par c').1 (par c').2
    have hδr' : Set.range (δ c') ⊆ cw.map (par c').1 (par c').2 '' Metric.ball 0 1 := by
      have := hδr c'
      rwa [(hsub c').2] at this
    have hδ0' : δ c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin η (par c') := by
      rw [hδ0, (hsub c').2]
    obtain ⟨κ, hκr, hκ0, hκ1⟩ := exists_simplex_joining
      (@RelCWComplex.openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)
        (par c').1 (par c').2)
      (@EulerChain.point_mem X _ cw fin ξ (par c'))
      ((hsub c').1 (@EulerChain.point_mem X _ cw' fin' η' c'))
    obtain ⟨w1, hw1⟩ := exists_d_eq_simplexChain_triangle
      (@RelCWComplex.openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)
        (par c').1 (par c').2) (γ c') (ζ c') κ (hγr c')
      ((hζr c').trans (hsub c').1) hκr (by rw [hγ1, hζ0]) (by rw [hγ0, hκ0])
      (by rw [hζ1, hκ1])
    obtain ⟨w2, hw2⟩ := exists_d_eq_simplexChain_triangle
      (@RelCWComplex.openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)
        (par c').1 (par c').2) (ε (par c')) (δ c') κ (hεr (par c'))
      hδr' hκr (by rw [hε1, hδ0']) (by rw [hε0, hκ0]) (by rw [hδ1, hκ1])
    refine ⟨w1 - w2, ?_⟩
    rw [map_sub, hw1, hw2]
    abel
  have hsum := @signedCellSum_mem_range_d X _ cw' _ hquad
  have hA := EulerChain.signedCellSum_eq_of_chain_eq ξ ξ' γ par hγ0 hγ1 hc
    (fun c => simplexChain (ε c))
  change @signedCellSum X _ cw _ _ (fun c => simplexChain (ε c)) = _ at hA
  have hgoal : @EulerChain.chain X _ cw' fin' ξ' - @EulerChain.chain X _ cw' fin' η' +
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain (ζ c')) =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w +
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c') - simplexChain (δ c') +
        simplexChain (ζ c') - simplexChain (ε (par c'))) := by
    rw [hw, hz, hA, hc, hc', @signedCellSum_sub X _ cw' fin', @signedCellSum_add X _ cw' fin',
      @signedCellSum_sub X _ cw' fin']
    abel
  rw [hz', hgoal]
  exact add_mem ⟨w, rfl⟩ hsum

omit cw fin in
/-- An Euler structure of a subdivision is the image of at most one Euler structure. -/
theorem EulerStructure.IsSubdivisionImage.injective {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e₁ e₂ : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    (h₁ : EulerStructure.IsSubdivisionImage e₁ e') (h₂ : EulerStructure.IsSubdivisionImage e₂ e') :
    e₁ = e₂ := by
  obtain ⟨h, rfl⟩ := @EulerStructure.exists_vadd_eq X _ cw fin e₁ e₂
  have h0 := @EulerStructure.eq_zero_of_vadd_eq X _ cw' fin' h e'
    ((@EulerStructure.IsSubdivisionImage.vadd X _ cw fin cw' fin' e₁ e' h₁ h).unique h₂)
  rw [h0, zero_vadd]

omit cw fin in
/-- **The correspondence of Euler structures under subdivision is a bijection** as soon as one
Euler structure has an image: then every Euler structure of the first CW structure has exactly
one image, and every Euler structure of the subdivision is the image of exactly one Euler
structure. -/
theorem EulerStructure.IsSubdivisionImage.existsUnique {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e₀ : @EulerStructure X _ cw fin} {e₀' : @EulerStructure X _ cw' fin'}
    (h₀ : EulerStructure.IsSubdivisionImage e₀ e₀') :
    (∀ e : @EulerStructure X _ cw fin, ∃! e' : @EulerStructure X _ cw' fin',
      EulerStructure.IsSubdivisionImage e e') ∧
    (∀ e' : @EulerStructure X _ cw' fin', ∃! e : @EulerStructure X _ cw fin,
      EulerStructure.IsSubdivisionImage e e') := by
  constructor
  · intro e
    obtain ⟨h, rfl⟩ := @EulerStructure.exists_vadd_eq X _ cw fin e₀ e
    have hh := @EulerStructure.IsSubdivisionImage.vadd X _ cw fin cw' fin' e₀ e₀' h₀ h
    exact ⟨h +ᵥ e₀', hh, fun e'' he'' => he''.unique hh⟩
  · intro e'
    obtain ⟨h, rfl⟩ := @EulerStructure.exists_vadd_eq X _ cw' fin' e₀' e'
    have hh := @EulerStructure.IsSubdivisionImage.vadd X _ cw fin cw' fin' e₀ e₀' h₀ h
    exact ⟨h +ᵥ e₀, hh, fun e'' he'' => he''.injective hh⟩

omit cw fin in
/-- **A non-example**: if `e'` is the image of `e`, then `h +ᵥ e'` is the image of `e` only for
`h = 0`. -/
theorem EulerStructure.IsSubdivisionImage.vadd_right_iff
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    (he : EulerStructure.IsSubdivisionImage e e')
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    EulerStructure.IsSubdivisionImage e (h +ᵥ e') ↔ h = 0 := by
  constructor
  · intro hh
    exact @EulerStructure.eq_zero_of_vadd_eq X _ cw' fin' h e' (hh.unique he)
  · rintro rfl
    rwa [zero_vadd]

omit cw fin in
/-- **Arcs from the cells to the cells of a subdivision.** Choose a point in every open cell of
a finite CW structure and a point in every open cell of a cellular subdivision.  Then every
cell `c'` of the subdivision carries an arc inside the open cell `c` that contains it, from the
point of `c` to the point of `c'`, and the boundary of the alternating sum of these arcs is the
alternating sum of the points of the subdivision minus the alternating sum of the points of the
first structure: the cells of the subdivision inside a cell of dimension `n` have the
alternating number `(-1) ^ n`. -/
theorem IsSubdivision.exists_arcs [T2Space X] {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw)
    (pt : (Σ n, cw.cell n) → X) (hpt : ∀ c, pt c ∈ cw.map c.1 c.2 '' Metric.ball 0 1)
    (pt' : (Σ n, cw'.cell n) → X) (hpt' : ∀ c', pt' c' ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1) :
    ∃ γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X),
      (∀ c' : Σ n, cw'.cell n, ∃ c : Σ n, cw.cell n,
        Set.range (γ c') ⊆ cw.map c.1 c.2 '' Metric.ball 0 1 ∧
        γ c' (stdSimplex.vertex 0) = pt c ∧ γ c' (stdSimplex.vertex 1) = pt' c') ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
          (@signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c'))) =
        @signedCellSum X _ cw' _ _ (fun c' => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt' c'))) -
        @signedCellSum X _ cw _ _ (fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt c))) := by
  have hsub' := hsub
  choose pn pi hp using hsub'
  let par : (Σ n, cw'.cell n) → (Σ n, cw.cell n) := fun c' => ⟨pn c'.1 c'.2, pi c'.1 c'.2⟩
  have hU : ∀ c : Σ n, cw.cell n, PathConnectedSpace (cw.map c.1 c.2 '' Metric.ball 0 1) := by
    intro c
    refine isPathConnected_iff_pathConnectedSpace.1 (IsPathConnected.image' ?_ ?_)
    · exact (convex_ball (0 : Fin c.1 → ℝ) 1).isPathConnected ⟨0, Metric.mem_ball_self one_pos⟩
    · exact (cw.continuousOn c.1 c.2).mono Metric.ball_subset_closedBall
  choose γ hγ hγ0 hγ1 using fun c' : Σ n, cw'.cell n =>
    @exists_simplex_joining X _ _ (hU (par c')) _ _ (hpt (par c')) (hp c'.1 c'.2 (hpt' c'))
  have hfib : ∀ c : Σ n, cw.cell n, {c' : Σ m, cw'.cell m | par c' = c} =
      {c' : Σ m, cw'.cell m |
        cw'.map c'.1 c'.2 '' Metric.ball 0 1 ⊆ cw.map c.1 c.2 '' Metric.ball 0 1} := by
    intro c
    ext c'
    constructor
    · rintro rfl
      exact hp c'.1 c'.2
    · intro hc'
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
        (@instRelCWComplex X _ Set.univ cw) (par c').1 c.1 (par c').2 c.2 hne
      exact Set.disjoint_left.1 hd (hp c'.1 c'.2 (hpt' c')) (hc' (hpt' c'))
  have hcount : ∀ c : Σ n, cw.cell n,
      ∑ᶠ c' ∈ {c' : Σ m, cw'.cell m | par c' = c}, (-1 : ℤ) ^ c'.1 = (-1) ^ c.1 := by
    intro c
    rw [hfib c]
    exact @finsum_mem_subdivision_openCell X _ _ cw' cw fin' fin hsub c.1 c.2
  have hfin : _root_.Finite (Σ m, cw.cell m) :=
    @RelCWComplex.finite_cells_of_finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw) fin
  have hfin' : _root_.Finite (Σ m, cw'.cell m) :=
    @RelCWComplex.finite_cells_of_finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw') fin'
  have hre : @signedCellSum X _ cw' _ _ (fun c' => simplexChain
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt (par c')))) =
      @signedCellSum X _ cw _ _ (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt c))) :=
    finsum_zsmul_comp_eq par (fun c' => (-1) ^ c'.1) (fun c => (-1) ^ c.1)
      (fun c => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (pt c))) hcount
  refine ⟨γ, fun c' => ⟨par c', hγ c', hγ0 c', hγ1 c'⟩, ?_⟩
  rw [@d_signedCellSum_simplexChain X _ cw' fin' X _ γ]
  simp only [hγ0, hγ1]
  rw [hre]

omit cw fin in
/-- **Every Euler structure has an image among the Euler structures of a cellular
subdivision.** -/
theorem EulerStructure.exists_isSubdivisionImage [T2Space X]
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) (e : @EulerStructure X _ cw fin) :
    ∃ e' : @EulerStructure X _ cw' fin', EulerStructure.IsSubdivisionImage e e' := by
  obtain ⟨ξ, rfl⟩ := @EulerStructure.exists_mk_eq X _ cw fin e
  have hnew : ∀ c' : Σ n, cw'.cell n,
      cw'.map c'.1 c'.2 0 ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1 := fun c' =>
    ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨γ, hγ, hd⟩ := @IsSubdivision.exists_arcs X _ _ cw' cw fin' fin hsub
    (@EulerChain.point X _ cw fin ξ) (@EulerChain.point_mem X _ cw fin ξ)
    (fun c' => cw'.map c'.1 c'.2 0) hnew
  let ξ' : @EulerChain X _ cw' fin' :=
    @EulerChain.mk X _ cw' fin' (@EulerChain.chain X _ cw fin ξ +
        @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c')))
      (fun c' => cw'.map c'.1 c'.2 0) hnew (by
        rw [map_add, @EulerChain.d_chain X _ cw fin ξ, hd]
        abel)
  exact ⟨@EulerStructure.mk X _ cw' fin' ξ', hsub, ξ, ξ', γ, rfl, rfl, hγ, rfl⟩

omit cw fin in
/-- **Every Euler structure of a cellular subdivision is the image of an Euler structure.** -/
theorem EulerStructure.exists_isSubdivisionImage_right [T2Space X]
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) (e' : @EulerStructure X _ cw' fin') :
    ∃ e : @EulerStructure X _ cw fin, EulerStructure.IsSubdivisionImage e e' := by
  obtain ⟨ξ', rfl⟩ := @EulerStructure.exists_mk_eq X _ cw' fin' e'
  have hold : ∀ c : Σ n, cw.cell n,
      cw.map c.1 c.2 0 ∈ cw.map c.1 c.2 '' Metric.ball 0 1 := fun c =>
    ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨γ, hγ, hd⟩ := @IsSubdivision.exists_arcs X _ _ cw' cw fin' fin hsub
    (fun c => cw.map c.1 c.2 0) hold
    (@EulerChain.point X _ cw' fin' ξ') (@EulerChain.point_mem X _ cw' fin' ξ')
  let ξ : @EulerChain X _ cw fin :=
    @EulerChain.mk X _ cw fin (@EulerChain.chain X _ cw' fin' ξ' -
        @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c')))
      (fun c => cw.map c.1 c.2 0) hold (by
        rw [map_sub, @EulerChain.d_chain X _ cw' fin' ξ', hd]
        abel)
  exact ⟨@EulerStructure.mk X _ cw fin ξ, hsub, ξ, ξ', γ, rfl, rfl, hγ,
    (sub_add_cancel _ _).symm⟩

omit cw fin in
/-- **The canonical bijection of Euler structures under cellular subdivision**: for a cellular
subdivision of a finite CW complex, every Euler structure of the complex has exactly one image
among the Euler structures of the subdivision, and every Euler structure of the subdivision is
the image of exactly one Euler structure. -/
theorem EulerStructure.existsUnique_isSubdivisionImage [T2Space X]
    {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) :
    (∀ e : @EulerStructure X _ cw fin, ∃! e' : @EulerStructure X _ cw' fin',
      EulerStructure.IsSubdivisionImage e e') ∧
    (∀ e' : @EulerStructure X _ cw' fin', ∃! e : @EulerStructure X _ cw fin,
      EulerStructure.IsSubdivisionImage e e') := by
  refine ⟨fun e => ?_, fun e' => ?_⟩
  · obtain ⟨e', he'⟩ := @EulerStructure.exists_isSubdivisionImage X _ _ cw' cw fin' fin hsub e
    exact ⟨e', he', fun e'' he'' => he''.unique he'⟩
  · obtain ⟨e, he⟩ := @EulerStructure.exists_isSubdivisionImage_right X _ _ cw' cw fin' fin
      hsub e'
    exact ⟨e, he, fun e'' he'' => he''.injective he⟩

end Subdivision

section Trans

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- An Euler chain of a finite CW structure gives an Euler chain of a cellular subdivision with
prescribed points: add, for every cell `c'` of the subdivision, a path inside the open cell that
contains it, from the point of the Euler chain there to the prescribed point of `c'`. -/
theorem EulerChain.exists_subdivision {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (hsub : IsSubdivision cw' cw) (ξ : @EulerChain X _ cw fin)
    (pt' : (Σ n, cw'.cell n) → X)
    (hpt' : ∀ c', pt' c' ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1) :
    ∃ (ξ' : @EulerChain X _ cw' fin') (γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X)),
      (∀ c', @EulerChain.point X _ cw' fin' ξ' c' = pt' c') ∧
      (∀ c' : Σ n, cw'.cell n, ∃ c : Σ n, cw.cell n,
        Set.range (γ c') ⊆ cw.map c.1 c.2 '' Metric.ball 0 1 ∧
        γ c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ c ∧
        γ c' (stdSimplex.vertex 1) = @EulerChain.point X _ cw' fin' ξ' c') ∧
      @EulerChain.chain X _ cw' fin' ξ' = @EulerChain.chain X _ cw fin ξ +
        @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c')) := by
  obtain ⟨γ, hγ, hd⟩ := @IsSubdivision.exists_arcs X _ _ cw' cw fin' fin hsub
    (@EulerChain.point X _ cw fin ξ) (@EulerChain.point_mem X _ cw fin ξ) pt' hpt'
  exact ⟨@EulerChain.mk X _ cw' fin' (@EulerChain.chain X _ cw fin ξ +
        @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c'))) pt' hpt' (by
        rw [map_add, @EulerChain.d_chain X _ cw fin ξ, hd]
        abel), γ, fun _ => rfl, hγ, rfl⟩

/-- **The correspondence of Euler structures under subdivision is transitive**: the image, among
the Euler structures of a subdivision of a subdivision, of the image of an Euler structure is
its image. -/
theorem EulerStructure.IsSubdivisionImage.trans {cw'' cw' cw : CWComplex (Set.univ : Set X)}
    {fin'' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw'')}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    {e : @EulerStructure X _ cw fin} {e' : @EulerStructure X _ cw' fin'}
    {e'' : @EulerStructure X _ cw'' fin''}
    (h : EulerStructure.IsSubdivisionImage e e') (h' : EulerStructure.IsSubdivisionImage e' e'') :
    EulerStructure.IsSubdivisionImage e e'' := by
  have hs : IsSubdivision cw' cw := h.1
  have hs' : IsSubdivision cw'' cw' := h'.1
  have hs'' : IsSubdivision cw'' cw := hs'.trans hs
  obtain ⟨ξ, rfl⟩ := @EulerStructure.exists_mk_eq X _ cw fin e
  -- Euler chains of the two subdivisions through the centres of the cells
  have hpt' : ∀ c' : Σ n, cw'.cell n,
      cw'.map c'.1 c'.2 0 ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1 := fun c' =>
    ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  have hpt'' : ∀ c'' : Σ n, cw''.cell n,
      cw''.map c''.1 c''.2 0 ∈ cw''.map c''.1 c''.2 '' Metric.ball 0 1 := fun c'' =>
    ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨ξ', γ, hp', hγ, hc'⟩ := @EulerChain.exists_subdivision X _ _ cw' cw fin' fin hs ξ
    (fun c' => cw'.map c'.1 c'.2 0) hpt'
  obtain ⟨ξ'', δ, hp'', hδ, hc''⟩ := @EulerChain.exists_subdivision X _ _ cw'' cw' fin'' fin' hs'
    ξ' (fun c'' => cw''.map c''.1 c''.2 0) hpt''
  obtain ⟨ξ₀, ε, hp₀, hε, hc₀⟩ := @EulerChain.exists_subdivision X _ _ cw'' cw fin'' fin hs'' ξ
    (fun c'' => cw''.map c''.1 c''.2 0) hpt''
  -- they represent the given Euler structures
  have he' : e' = @EulerStructure.mk X _ cw' fin' ξ' :=
    h.unique ⟨hs, ξ, ξ', γ, rfl, rfl, hγ, hc'⟩
  subst he'
  have he'' : e'' = @EulerStructure.mk X _ cw'' fin'' ξ'' :=
    h'.unique ⟨hs', ξ', ξ'', δ, rfl, rfl, hδ, hc''⟩
  subst he''
  refine ⟨hs'', ξ, ξ₀, ε, rfl, ?_, hε, hc₀⟩
  choose par hγr hγ0 hγ1 using hγ
  choose par' hδr hδ0 hδ1 using hδ
  choose par'' hεr hε0 hε1 using hε
  -- the open cell of `cw'` lies in the open cell of `cw` that carries its path
  have hsub : ∀ c' : Σ n, cw'.cell n,
      cw'.map c'.1 c'.2 '' Metric.ball 0 1 ⊆ cw.map (par c').1 (par c').2 '' Metric.ball 0 1 := by
    intro c'
    obtain ⟨n, i, hni⟩ := hs c'.1 c'.2
    have e1 : (⟨n, i⟩ : Σ n, cw.cell n) = par c' := by
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
        (@instRelCWComplex X _ Set.univ cw) _ _ _ _ hne
      refine Set.disjoint_left.1 hd (hni (@EulerChain.point_mem X _ cw' fin' ξ' c')) ?_
      rw [← hγ1]
      exact hγr c' ⟨_, rfl⟩
    exact e1 ▸ hni
  -- the cell of `cw` that carries the direct path of a cell of `cw''`
  have hpar : ∀ c'' : Σ n, cw''.cell n, par'' c'' = par (par' c'') := by
    intro c''
    by_contra hne
    have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
      (@instRelCWComplex X _ Set.univ cw) _ _ _ _ hne
    have h1 : @EulerChain.point X _ cw'' fin'' ξ₀ c'' ∈
        cw.map (par'' c'').1 (par'' c'').2 '' Metric.ball 0 1 := by
      rw [← hε1]
      exact hεr c'' ⟨_, rfl⟩
    have h2 : @EulerChain.point X _ cw'' fin'' ξ₀ c'' ∈
        cw.map (par (par' c'')).1 (par (par' c'')).2 '' Metric.ball 0 1 := by
      rw [hp₀, ← hp'', ← hδ1]
      exact hsub (par' c'') (hδr c'' ⟨_, rfl⟩)
    exact Set.disjoint_left.1 hd h1 h2
  -- the two Euler chains of `cw''` have the same points, and their difference is a boundary
  refine Quot.sound (@EulerChain.isQuotient_zero_of_sub_mem_range X _ cw'' fin'' ξ'' ξ₀
    (funext fun c'' => (hp'' c'').trans (hp₀ c'').symm) ?_)
  have htri : ∀ c'' : Σ n, cw''.cell n,
      simplexChain (γ (par' c'')) + simplexChain (δ c'') - simplexChain (ε c'') ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
    intro c''
    have hU := @RelCWComplex.contractibleSpace_openCell X _ Set.univ ∅
      (@instRelCWComplex X _ Set.univ cw) (par (par' c'')).1 (par (par' c'')).2
    have hεr' : Set.range (ε c'') ⊆
        cw.map (par (par' c'')).1 (par (par' c'')).2 '' Metric.ball 0 1 := by
      have := hεr c''
      rwa [hpar c''] at this
    obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_triangle
      (@RelCWComplex.openCell X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)
        (par (par' c'')).1 (par (par' c'')).2) (γ (par' c'')) (δ c'') (ε c'')
      (hγr (par' c'')) ((hδr c'').trans (hsub (par' c''))) hεr'
      (by rw [hγ1, hδ0]) (by rw [hγ0, hε0, hpar c''])
      (by rw [hδ1, hε1, hp'', hp₀])
    exact ⟨w, hw⟩
  have hsum := @signedCellSum_mem_range_d X _ cw'' _ htri
  have hA := EulerChain.signedCellSum_eq_of_chain_eq ξ' ξ'' δ par' hδ0 hδ1 hc''
    (fun c' => simplexChain (γ c'))
  change @signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c')) = _ at hA
  have hgoal : @EulerChain.chain X _ cw'' fin'' ξ'' - @EulerChain.chain X _ cw'' fin'' ξ₀ =
      @signedCellSum X _ cw'' _ _ (fun c'' => simplexChain (γ (par' c'')) +
        simplexChain (δ c'') - simplexChain (ε c'')) := by
    rw [hc'', hc', hc₀, hA, @signedCellSum_sub X _ cw'' fin'', @signedCellSum_add X _ cw'' fin'']
    abel
  rw [hgoal]
  exact hsum

end Trans

end Topology.CWComplex
