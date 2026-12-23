/-
The coupons and colours of a ribbonisation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FurtherNotions.DualGraph.CouponCount
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# The coupons and colours of a ribbonisation

The coupons of a ribbonisation of a foam are the points of the foam and those of the networks on its
discs.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.prod_coupon_of_isRibbonisation`: so a product over the coupons is
  one over the tetrahedra and one over the lines with their networks.
* `DefectTQFT.SpecialOrbifoldDatum.exists_colour_eq`: every ribbon has the label `A` of the discs or
  that of a line.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

/-- If every edge `e` belongs to a triangle `f e`, then a product over the edges is one over the
triangles. -/
theorem BordismB.TriangulationB.prod_ite_face {X : Type} [TopologicalSpace X] {T : TriangulationB X}
    {M : Type*} [CommMonoid M] {f : T.Simplex 1 → T.Simplex 2} (hf : ∀ e, e.1 ⊆ (f e).1)
    (v : T.Simplex 1 → M) :
    (∏ F, ∏ i, if f (F.face i) = F then v (F.face i) else 1) = ∏ e, v e := by
  classical
  have key : ∀ F, (∏ i, if f (F.face i) = F then v (F.face i) else 1) =
      ∏ i, ∏ e, if F.face i = e ∧ f e = F then v e else 1 := fun F =>
    Finset.prod_congr rfl fun i _ => by
      rw [Finset.prod_eq_single (F.face i)]
      · simp
      · intro e _ he
        exact if_neg fun h => he h.1.symm
      · simp
  rw [Finset.prod_congr rfl fun F _ => key F, Finset.prod_comm]
  refine (Finset.prod_congr rfl fun i _ => Finset.prod_comm).trans (Finset.prod_comm.trans
    (Finset.prod_congr rfl fun e _ => ?_))
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (hf e)
  rw [Finset.prod_eq_single i, Finset.prod_eq_single (f e)]
  · exact if_pos ⟨hi, rfl⟩
  · exact fun F _ hF => if_neg fun h => hF h.2.symm
  · simp
  · refine fun j _ hj => Finset.prod_eq_one fun F _ => if_neg ?_
    rintro ⟨h, rfl⟩
    exact hj ((f e).face_injective (h.trans hi.symm))
  · simp

namespace DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {R R' : DGGPR.DecoratedSurface C}
  {W : BordismB R.surface R'.surface} {τ : OrderedTriangulation R.surface}
  {τ' : OrderedTriangulation R'.surface} {t : BordismTriangulation W τ τ'}

/-- **The coupons of a ribbonisation** are those of the points of the foam and those on its lines with
networks. -/
theorem prod_coupon_of_isRibbonisation {M : Type*} [CommMonoid M] (n : Arrow C → M)
    {m : t.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : t.toTriangulation.Simplex 3 → Arrow C}
    {G : DGGPR.CobordismGraph (S := R) (S' := R') W} (h : D.IsRibbonisation t m γ a G) :
    ∃ f N, (∀ e, e.1 ⊆ (f e).1 ∧ IsNetwork (γ e) (N e) 1) ∧
      ∏ c, n (Arrow.mk (G.diagram.colouring.coupon c)) = (∏ s, n (a s)) *
        ∏ F, RibbonDiagramB.couponProduct n (D.lineWithNetworks t f N (m F) F) := by
  obtain ⟨G₀, line, point, f, N, β, -, -, ha, hf, hβ, hd, hout⟩ := h
  refine ⟨f, N, hf, ?_⟩
  let P F := D.lineWithNetworks t f N (m F) F
  let Q F := (Figure.image (𝓡∂ (2 + 1)) (β F) (P F).figure).2
  have hP : ∀ F, ∀ w ∈ (P F).figure.2, range w.1 ⊆ Icc 0 1 := by
    rintro F w hw _ ⟨q, rfl⟩
    obtain ⟨⟨hx, hy⟩, hz⟩ := RibbonDiagramB.mem_openCube_of_mem_figure_snd _ hw q
    exact ⟨⟨hx.1.le, hy.1.le, hz.1.le⟩, hx.2.le, hy.2.le, hz.2.le⟩
  have hQ : ∀ F, ∀ w ∈ Q F, range w.1 ⊆ β F '' Icc 0 1 := by
    rintro F w ⟨w₀, hw₀, -, ρ, hρ, -⟩ _ ⟨q, rfl⟩
    exact ⟨w₀.1 (ρ q), hP F w₀ hw₀ (mem_range_self _), (hρ q).symm⟩
  have hQG : ∀ F w, w ∈ Q F ↔ w ∈ G.figure.2 ∧ (range w.1 ∩ β F '' Icc 0 1).Nonempty := fun F w =>
    (Set.ext_iff.1 (congrArg Prod.snd (hβ F).2.2.2) w).symm
  have h0 : ∀ F, ∀ w ∈ G₀.figure.2, Disjoint (range w.1) (β F '' Icc 0 1) := fun F w hw => by
    by_contra h
    have := (Set.ext_iff.1 (congrArg Prod.snd (hβ F).2.2.1) w).1
      ⟨hw, Set.not_disjoint_iff_nonempty_inter.1 h⟩
    obtain ⟨w₀, hw₀, -⟩ := this
    exact hw₀
  have hU : ∀ w ∈ G₀.figure.2, range w.1 ⊆ (⋃ F, β F '' Icc 0 1)ᶜ := fun w hw =>
    Set.subset_compl_iff_disjoint_right.2 (Set.disjoint_iUnion_right.2 fun F => h0 F w hw)
  have hout' : ∀ w : (unitSquare → W.carrier) × Arrow C,
      (range w.1 ∩ (⋃ F, β F '' Icc 0 1)ᶜ).Nonempty → (w ∈ G.figure.2 ↔ w ∈ G₀.figure.2) :=
    fun w hw => by
      have := Set.ext_iff.1 (congrArg Prod.snd hout) w
      exact ⟨fun h => (this.1 ⟨h, hw⟩).1, fun h => (this.2 ⟨h, hw⟩).1⟩
  have hne : ∀ w : (unitSquare → W.carrier) × Arrow C, (range w.1).Nonempty := fun w =>
    ⟨_, mem_range_self ⟨0, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩⟩
  have hG : G.figure.2 = G₀.figure.2 ∪ ⋃ F, Q F := by
    ext w
    by_cases hw : (range w.1 ∩ (⋃ F, β F '' Icc 0 1)ᶜ).Nonempty
    · rw [hout' w hw]
      refine ⟨Or.inl, fun h => h.resolve_right fun h => ?_⟩
      obtain ⟨F, h⟩ := Set.mem_iUnion.1 h
      obtain ⟨x, hx, hx'⟩ := hw
      exact hx' (Set.mem_iUnion.2 ⟨F, hQ F w h hx⟩)
    · refine ⟨fun h => Or.inr ?_, fun h => ?_⟩
      · obtain ⟨x, hx⟩ := hne w
        obtain ⟨F, hF⟩ := Set.mem_iUnion.1 (by_contra fun h => hw ⟨x, hx, h⟩)
        exact Set.mem_iUnion.2 ⟨F, (hQG F w).2 ⟨h, x, hx, hF⟩⟩
      · obtain h | h := h
        · obtain ⟨x, hx⟩ := hne w
          exact (hw ⟨x, hx, hU w h hx⟩).elim
        · obtain ⟨F, h⟩ := Set.mem_iUnion.1 h
          exact ((hQG F w).1 h).1
  have hp : patches G.figure.2 = patches G₀.figure.2 ∪ ⋃ F, patches (Q F) := by
    rw [hG, patches, Set.image_union, Set.image_iUnion]
    rfl
  have hQp : ∀ F, (patches (Q F)).Finite ∧
      ∏ᶠ s ∈ patches (Q F), n s.2 = RibbonDiagramB.couponProduct n (P F) := fun F => by
    have h := RibbonDiagramB.finprod_patches_figure n (P F)
    have e : patches (Q F) = _ := patches_image (𝓡∂ (2 + 1)) (β F) (P F).figure
    exact ⟨e ▸ h.1.image _, by
      rw [e, finprod_mem_image (injOn_patches (hβ F).1.2.2 (hP F))]
      exact h.2⟩
  have h₀ := FurtherNotions.DualGraph.finprod_patches_graph n G₀
  have hd' : Pairwise (Function.onFun Disjoint fun F => patches (Q F)) := fun F F' h =>
    disjoint_patches (hd h) (hQ F) (hQ F')
  rw [← (FurtherNotions.DualGraph.finprod_patches_graph n G).2, hp, finprod_mem_union ?_ h₀.1
    (Set.finite_iUnion fun F => (hQp F).1), finprod_mem_iUnion hd' fun F => (hQp F).1, h₀.2,
    finprod_eq_prod_of_fintype]
  · refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun F _ => (hQp F).2)
    rw [← point.prod_comp]
    exact Finset.prod_congr rfl fun c _ => congrArg n (ha c)
  · exact Set.disjoint_iUnion_right.2 fun F => disjoint_patches
      (disjoint_compl_left.mono_right (Set.subset_iUnion_of_subset F le_rfl)) hU (hQ F)

open RibbonDiagramB in
omit [BraidedCategory C] [Preadditive C] in
/-- A network of `A`-lines has only ribbons with the label `A`. -/
theorem strandColours_subset_of_isNetwork {A : C} [FrobeniusObj A] {γ : A ⟶ A}
    {X Y : FreeMonoidalCategory (C × Bool)} {N : RibbonDiagramB C X Y} {n : ℕ}
    (h : IsNetwork γ N n) : endColours X ⊆ {A} → strandColours N ⊆ {A} := by
  refine h (fun {X Y} N _ => endColours X ⊆ {A} → strandColours N ⊆ {A}) (fun _ => id)
    (fun h => union_subset h ((endColours_tensor _ _).subset.trans (union_subset h h)))
    (fun h => union_subset h (subset_union_left.trans ((endColours_tensor _ _).superset.trans h)))
    (fun h => union_subset h h) (fun {X Y Z f g i j} hf hg hX => union_subset (hf hX)
      (hg ((endColours_subset_strandColours f).2.trans (hf hX)))) fun {X Y X' Y' f g i j} hf hg hX => ?_
  rw [endColours_tensor, union_subset_iff] at hX
  exact union_subset (hf hX.1) (hg hX.2)

variable {D} in
/-- A ribbonisation has only ribbons with the label `A` of the discs and with the labels of the lines.
-/
theorem exists_colour_eq {m : t.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : t.toTriangulation.Simplex 3 → Arrow C}
    {G : DGGPR.CobordismGraph (S := R) (S' := R') W} (h : D.IsRibbonisation t m γ a G)
    {z} (hz : z ∈ G.figure.1) : z.2.2.2 = D.A ∨ ∃ F, z.2.2.2 = (m F).1 := by
  obtain ⟨G₀, line, point, f, N, β, -, hm, -, hf, hβ, -, hout⟩ := h
  by_cases hz' : z.1 ∈ ⋃ F, β F '' Icc 0 1
  · obtain ⟨F, hF⟩ := mem_iUnion.1 hz'
    obtain ⟨z₀, hz₀, rfl⟩ := (congrArg Prod.fst (hβ F).2.2.2).le ⟨hz, hF⟩
    have h1 := RibbonDiagramB.colours_figure_subset_strandColours _ ⟨z₀, hz₀, rfl⟩
    have h2 : RibbonDiagramB.strandColours (D.lineWithNetworks t f N (m F) F) ⊆
        {D.A, (m F).1} := by
      have hN := fun e => (strandColours_subset_of_isNetwork (hf e).2
        (RibbonDiagramB.endColours_of _).subset).trans
          (singleton_subset_iff.2 (mem_insert D.A {(m F).1}))
      have hA : RibbonDiagramB.endColours (FreeMonoidalCategory.of (D.A, true)) ⊆
          {D.A, (m F).1} := by simp [RibbonDiagramB.endColours_of]
      have hl : RibbonDiagramB.endColours (FreeMonoidalCategory.of ((m F).1, true)) ⊆
          {D.A, (m F).1} := by simp [RibbonDiagramB.endColours_of]
      have hAl := (RibbonDiagramB.endColours_tensor _ _).subset.trans (union_subset hA hl)
      have hlA := (RibbonDiagramB.endColours_tensor _ _).subset.trans (union_subset hl hA)
      refine union_subset hl (union_subset (union_subset ?_ (union_subset ?_ ?_)) hl) <;>
        beta_reduce <;> split_ifs <;> try exact hl
      exacts [union_subset (union_subset hl hlA) (union_subset (union_subset hl (hN _))
          (union_subset hlA hl)),
        union_subset (union_subset hl hAl) (union_subset (union_subset (hN _) hl)
          (union_subset hAl hl)),
        union_subset (union_subset hl hlA) (union_subset (union_subset hl (hN _))
          (union_subset hlA hl))]
    exact (h2 h1).imp id fun h => ⟨F, h⟩
  · obtain ⟨_, _, ⟨ρ, -, -, -, -, -, -, -, rfl⟩, -, rfl⟩ :=
      (G₀.mem_figure_fst_iff z).1 ((congrArg Prod.fst hout).le ⟨hz, hz'⟩).1
    exact .inr ⟨line ρ, hm ρ⟩

end DefectTQFT.SpecialOrbifoldDatum

end
