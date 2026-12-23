/-
The maps of graphs in bordisms are additive in their coupons.
-/
import Canon.DefectTQFT.Proofs.RT.CouponMap
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Absorb

/-!
# Maps of graphs are additive in the coupons

In a Reshetikhin–Turaev theory the map of a graph is additive in the morphism at each coupon, also
in those of coupons on the ribbons.  Every endomorphism of an object is a sum of two automorphisms,
so a formula for the maps of graphs needs a proof for automorphisms only.

## Main results

* `DefectTQFT.Skeleton.exists_isUnit_add`: an element of an algebra as a sum of two units.
* `DefectTQFT.Skeleton.eq_of_forall_add`: functions that are additive in every variable.
* `DefectTQFT.Skeleton.map_showsIn_add`: additivity in the coupons on the ribbons.
* `DefectTQFT.Skeleton.map_withMorphisms_add`: additivity in the other coupons.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory RibbonGraphB RibbonGraphB.Diagram Set DGGPR DefectTQFT.RT
  FurtherNotions.DualGraph
open FurtherTheory.Orbifold (ShowsIn)

noncomputable section

universe v u

namespace DefectTQFT.Skeleton

/-- **Every element of a finite-dimensional algebra** over an infinite field is a sum of two
units. -/
theorem exists_isUnit_add (k : Type*) {A : Type*} [Field k] [Infinite k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (a : A) : ∃ u v : A, IsUnit u ∧ IsUnit v ∧ a = u + v := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, 0, isUnit_of_subsingleton _, isUnit_of_subsingleton _, Subsingleton.elim _ _⟩
  classical
  have hp := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := k) a)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (minpoly k a).roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hp, not_or] at hc
  have hu : IsUnit (algebraMap k A c - a) := by
    by_contra h
    have h1 := spectrum.subset_polynomial_aeval a (minpoly k a) ⟨c, h, rfl⟩
    rw [minpoly.aeval, spectrum.zero_eq] at h1
    exact hc.2 h1
  exact ⟨a - algebraMap k A c, algebraMap k A c, by simpa using hu.neg,
    (IsUnit.mk0 c hc.1).map (algebraMap k A), by simp⟩

/-- **Two functions that are additive in every variable** are equal if they are so for variables in
sets whose elements have all others as sums of two. -/
theorem eq_of_forall_add {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*} [∀ i, Add (E i)]
    {N : Type*} [Add N] {U : ∀ i, Set (E i)} (hU : ∀ i x, ∃ u ∈ U i, ∃ v ∈ U i, x = u + v)
    {f g : (∀ i, E i) → N}
    (hf : ∀ x i u v, f (Function.update x i (u + v)) =
      f (Function.update x i u) + f (Function.update x i v))
    (hg : ∀ x i u v, g (Function.update x i (u + v)) =
      g (Function.update x i u) + g (Function.update x i v))
    (h : ∀ x, (∀ i, x i ∈ U i) → f x = g x) (x : ∀ i, E i) : f x = g x := by
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∀ x : ∀ i, E i, (∀ i ∉ s, x i ∈ U i) → f x = g x from
    key Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x hx => h x fun i => hx i (Finset.notMem_empty i)
  | insert j s hj ih =>
    intro x hx
    obtain ⟨u, hu, v, hv, e⟩ := hU j (x j)
    have hmem : ∀ w ∈ U j, ∀ i ∉ s, Function.update x j w i ∈ U i := fun w hw i hi => by
      by_cases hij : i = j
      · subst hij
        simpa using hw
      · rw [Function.update_of_ne hij]
        exact hx i (by simp [hij, hi])
    rw [← Function.update_eq_self j x, e, hf, hg, ih _ (hmem u hu), ih _ (hmem v hv)]

/-- The difference of an element and a sum of two as a linear combination. -/
theorem sum_smul_three {k N : Type*} [Ring k] [AddCommGroup N] [Module k N] (x : Fin 3 → N) :
    ∑ i, (![1, -1, -1] : Fin 3 → k) i • x i = x 0 - (x 1 + x 2) := by
  simp [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm]

section Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G H : CobordismGraph (S := S) (S' := S') W}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}

/-- The square of the coupon in the cube on a ribbon lies in the cube. -/
theorem square_mem (r : Fin G.diagram.graph.ribbons) (q : unitSquare) :
    (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square) q ∈ β r '' Icc 0 1 := by
  refine mem_image_of_mem _ (FurtherTheory.Orbifold.slab_mem_Icc ?_)
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := q
  show ((1 / 2, 1 / 4 + q.1 / 2, 1 / 3 + q.2 / 3) : ℝ × ℝ × ℝ) ∈ _
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- The figure of a graph with coupons on the ribbons, when one of them has another morphism. -/
theorem figure_graphWithCoupon_eq (hβ : HasCubes G β)
    {f : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
    (hH : H.figure = withCoupons G β f) {r : Fin G.diagram.graph.ribbons}
    {c : Fin H.diagram.graph.coupons}
    (hc : couponImage H c = range (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square))
    {g : G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
    {g' : H.diagram.graph.baseColour H.diagram.colouring.ribbon c false ⟶
      H.diagram.graph.baseColour H.diagram.colouring.ribbon c true}
    (hg : Arrow.mk g' = Arrow.mk g) :
    (graphWithCoupon H c g').figure = withCoupons G β (Function.update f r g) := by
  have q₀ : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hold : ∀ w ∈ G.figure.2, range w.1 ≠
      range (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square) := fun w hw e => by
    obtain ⟨q, hq⟩ := e.subset (mem_range_self q₀)
    exact hβ.notMem hw q₀ r (hq ▸ square_mem r q)
  have hne : ∀ r' ≠ r, ∀ w : unitSquare → W.carrier,
      IsSameCoupon (β r' ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square) w → range w ≠
        range (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square) := fun r' h w hw e => by
    obtain ⟨q, hq⟩ := (hw.range_eq.symm.trans e).subset (mem_range_self q₀)
    exact Set.disjoint_left.1 (hβ.disjoint h) (square_mem r' q₀) (hq ▸ square_mem r q)
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · rw [figure_fst_graphWithCoupon, hH]
    rfl
  rw [figure_snd_graphWithCoupon, hH, hc, hg]
  constructor
  · rintro ⟨w, hw | ⟨r', h1, h2⟩, rfl⟩
    · rw [recolourSquare, if_neg (hold w hw)]
      exact Or.inl hw
    · by_cases hr : r' = r
      · subst hr
        rw [recolourSquare, if_pos h2.range_eq]
        exact Or.inr ⟨r', by rw [Function.update_self], h2⟩
      · rw [recolourSquare, if_neg (hne r' hr _ h2)]
        exact Or.inr ⟨r', by rw [Function.update_of_ne hr, h1], h2⟩
  · rintro (hw | ⟨r', h1, h2⟩)
    · exact ⟨w, Or.inl hw, if_neg (hold w hw)⟩
    · by_cases hr : r' = r
      · subst hr
        rw [Function.update_self] at h1
        exact ⟨(w.1, Arrow.mk (f r')), Or.inr ⟨r', rfl, h2⟩,
          (if_pos h2.range_eq).trans (Prod.ext rfl h1.symm)⟩
      · rw [Function.update_of_ne hr] at h1
        exact ⟨w, Or.inr ⟨r', h1, h2⟩, if_neg (hne r' hr _ h2)⟩

end Figure

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface} {G : CobordismGraph (S := S) (S' := S') W}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}

/-- **The map of a graph with coupons on the ribbons is additive** in each of them. -/
theorem map_showsIn_add (Z : RTTheory k θ d) (hβ : HasCubes G β)
    {X : Fin G.diagram.graph.ribbons → C} (hX : G.diagram.colouring.ribbon = X)
    {K : (∀ r, X r ⟶ X r) → CobordismGraph (S := S) (S' := S') W}
    (hK : ∀ f, ShowsIn G β (a := fun r => (X r, true))
      (fun r => RibbonDiagramB.coupon _ _ (f r)) (K f))
    (f : ∀ r, X r ⟶ X r) (r : Fin G.diagram.graph.ribbons) (u v : X r ⟶ X r) (n : ℤ) :
    Z.map (⟨W, K (Function.update f r (u + v)), n⟩ : DecoratedCobordism S S') =
      Z.map (⟨W, K (Function.update f r u), n⟩ : DecoratedCobordism S S') +
        Z.map (⟨W, K (Function.update f r v), n⟩ : DecoratedCobordism S S') := by
  subst hX
  have hfig := fun f => figure_eq_withCoupons hβ (hK f)
  obtain ⟨c, harr, himg⟩ := exists_coupon_of_mem (K f)
    (z := (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (f r)))
    (hfig f ▸ Or.inr ⟨r, rfl, IsSameCoupon.refl _⟩)
  obtain ⟨f', hf', hlin⟩ := exists_castFamily (k := k) harr ![u + v, u, v]
  have key : ∀ i, Z.map (⟨W, K (Function.update f r (![u + v, u, v] i)), n⟩ :
      DecoratedCobordism S S') = Z.map (cobordismWithCoupon ⟨W, K f, n⟩ c (f' i)) := fun i =>
    FieldTheoryResults.Orbifold.Local.map_eq_of_figure_map Z _ _ (Diffeomorph.refl _ _ _)
      (CGP.isBordismEquiv_refl W) ((BordismFigure.map_id_eq _).trans
        ((hfig _).trans (figure_graphWithCoupon_eq hβ (hfig f) himg (hf' i)).symm)) n
  have h := sum_smul_map_withCoupon_eq_zero Z (⟨W, K f, n⟩ : DecoratedCobordism S S') c
    (hlin ![1, -1, -1] ((sum_smul_three _).trans (sub_self _)))
  simp only [← key] at h
  exact sub_eq_zero.1 ((sum_smul_three _).symm.trans h)

/-- **The map of a graph is additive** in the morphism at each coupon. -/
theorem map_withMorphisms_add (Z : RTTheory k θ d)
    (g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true) (c)
    (u v : G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true) (n : ℤ) :
    Z.map (⟨W, withMorphisms G (Function.update g c (u + v)), n⟩ : DecoratedCobordism S S') =
      Z.map (⟨W, withMorphisms G (Function.update g c u), n⟩ : DecoratedCobordism S S') +
        Z.map (⟨W, withMorphisms G (Function.update g c v), n⟩ : DecoratedCobordism S S') := by
  have h := sum_smul_map_withCoupon_eq_zero Z
    (⟨W, withMorphisms G g, n⟩ : DecoratedCobordism S S') c (t := ![1, -1, -1])
    (f := ![u + v, u, v]) ((sum_smul_three _).trans (sub_self _))
  exact sub_eq_zero.1 ((sum_smul_three _).symm.trans h)

end DefectTQFT.Skeleton

end
