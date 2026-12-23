/-
The algebra of a product surface does not depend on the product coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.AnnulusFlip
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.Components
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.PreimageInclusion
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.Topology.Separating

/-!
# Independence of the product coordinates

Let `h, h'` be homeomorphisms of a surface `M` onto `Y × ℝ` for a curve `Y` with or without end
points.  Both carry the interior of `M` onto `Y₀ × ℝ`, for the open set `Y₀` of the points of `Y`
that are not end points.  A component of the interior is a plane or an annulus, and an annulus is
a component of `M`.  For oriented surfaces an automorphism exchanges the ends of the annuli on
which `h` and `h'` tend to `+∞` at different ends.  So the equivalence of the two preimage
algebras, for a symmetric monoidal functor that inverts the inclusions of interiors, reduces to
the one for boundaryless surfaces and coordinates with the same ends.

## Main results

* `FactorizationHomology.Surface.exists_interior_coordinates`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_preimage_of_two_coordinates`
-/

universe u

open CategoryTheory Set Filter Topology InfinityCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace FactorizationHomology

variable {s : Bool}

/-- Every point of `ℝ × ℝ` is planar. -/
private theorem isPlanarAt_real_prod_real (v : ℝ × ℝ) : _root_.Surface.IsPlanarAt v := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  rw [← L.toHomeomorph.apply_symm_apply v, _root_.Surface.isPlanarAt_homeomorph_iff]
  exact _root_.Surface.isPlanarAt_euclideanSpace _

/-- The second coordinate of one coordinate system of `Circle × ℝ` is bounded above where that of
another is not positive, if the latter tends to `+∞` where the former does. -/
private theorem exists_bound_of_tendsto {C : Type*} {a b : C → ℝ}
    (h : Tendsto b (comap a atTop) atTop) : ∃ t, ∀ z, b z ≤ 0 → a z ≤ t := by
  obtain ⟨S, hS, hsub⟩ := mem_comap.1 (h (Ioi_mem_atTop (0 : ℝ)))
  obtain ⟨t, ht⟩ := mem_atTop_sets.1 hS
  exact ⟨t, fun z hz => le_of_not_gt fun hlt => not_lt.2 hz (hsub (ht _ hlt.le) : 0 < b z)⟩

namespace Surface

variable {Y : Type u} [TopologicalSpace Y]

/-- The coordinates of a surface in the product of a curve and the line restrict to coordinates
of its interior in the product of the line and the curve without its end points. -/
theorem exists_interior_coordinates (M : Surface.{u} s) (hY : IsManifoldWithCorners 1 Y)
    (h h' : M ≃ₜ Y × ℝ) :
    ∃ (O : TopologicalSpace.Opens M) (Y₀ : Set Y), (O : Set M) = M.corners.interior M ∧
      IsOpen Y₀ ∧ BoundarylessManifold (M.restrict O).corners (M.restrict O) ∧
      (∀ y : Y₀, ∃ g : ℝ → Y₀, Topology.IsOpenEmbedding g ∧ y ∈ range g) ∧
      (∀ x, x ∈ O ↔ (h x).1 ∈ Y₀) ∧
      ∃ (e e' : M.restrict O ≃ₜ Y₀ × ℝ),
        (∀ z : M.restrict O, ((e z).1 : Y) = (h z.1).1 ∧ (e z).2 = (h z.1).2) ∧
        ∀ z : M.restrict O, (e' z).2 = (h' z.1).2 := by
  let Y₀ : Set Y := {y | _root_.Surface.IsPlanarAt (y, (0 : ℝ))}
  let O : TopologicalSpace.Opens M :=
    ⟨M.corners.interior M, M.corners.isOpen_interior (n := ∞) (by simp)⟩
  have hmem : ∀ (k : M ≃ₜ Y × ℝ) x, x ∈ O ↔ (k x).1 ∈ Y₀ := fun k x => by
    show M.corners.IsInteriorPoint x ↔ _
    rw [← _root_.Surface.isPlanarAt_iff_isInteriorPoint M.corners finrank_euclideanSpace_fin,
      ← _root_.Surface.isPlanarAt_homeomorph_iff k]
    exact isPlanarAt_prod_iff (k x).1 (k x).2 0
  have hgY : ∀ {g : ℝ → Y}, Topology.IsOpenEmbedding g → ∀ r, g r ∈ Y₀ := fun {g} hg r =>
    (isPlanarAt_real_prod_real (r, 0)).map (hg.prodMap Topology.IsOpenEmbedding.id)
  have hYo : IsOpen Y₀ := isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨g, hg, hgy⟩ := exists_arc_of_isPlanarAt hY hy
    exact ⟨range g, range_subset_iff.2 (hgY hg), hg.isOpen_range, hgy⟩
  let res : (M ≃ₜ Y × ℝ) → (M.restrict O ≃ₜ Y₀ × ℝ) := fun k =>
    { toFun := fun z => (⟨(k z.1).1, (hmem k z.1).1 z.2⟩, (k z.1).2)
      invFun := fun w => ⟨k.symm (w.1.1, w.2),
        (hmem k _).2 (by rw [k.apply_symm_apply]; exact w.1.2)⟩
      left_inv := fun z => Subtype.ext (k.symm_apply_apply z.1)
      right_inv := fun w => by refine Prod.ext (Subtype.ext ?_) ?_ <;> simp
      continuous_toFun := ((continuous_fst.comp (k.continuous.comp
        continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (k.continuous.comp continuous_subtype_val))
      continuous_invFun := (k.symm.continuous.comp ((continuous_subtype_val.comp
        continuous_fst).prodMk continuous_snd)).subtype_mk _ }
  refine ⟨O, Y₀, rfl, hYo, ⟨fun z => ?_⟩, fun y => ?_, hmem h, res h, res h',
    fun z => ⟨rfl, rfl⟩, fun z => rfl⟩
  · exact (M.corners.isInteriorPoint_iff_isInteriorPoint_val).2 z.2
  · obtain ⟨g, hg, r, hr⟩ := exists_arc_of_isPlanarAt hY y.2
    exact ⟨fun r => ⟨g r, hgY hg r⟩, Topology.IsOpenEmbedding.of_comp
      (fun r => (⟨g r, hgY hg r⟩ : Y₀)) hYo.isOpenEmbedding_subtypeVal hg, r, Subtype.ext hr⟩

end Surface

/-- A component of the interior that is an annulus is a component of the whole space: it is the
preimage of a compact, hence closed, set of points of the curve that are not end points. -/
private theorem not_contractibleSpace_connectedComponent {M Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y] [T2Space Y] (h : M ≃ₜ Y × ℝ) {O : Set M} (hO : IsOpen O)
    [LocallyConnectedSpace O] {Y₀ : Set Y} (hmem : ∀ x, x ∈ O ↔ (h x).1 ∈ Y₀)
    (e : O ≃ₜ Y₀ × ℝ) (he : ∀ z : O, ((e z).1 : Y) = (h z.1).1) (x₀ : O)
    (c : connectedComponent x₀ ≃ₜ Circle × ℝ) (hc : ∀ z, (c z).2 = (e z).2) :
    ¬ ContractibleSpace (connectedComponent (x₀ : M)) := by
  intro hcontr
  let S : Set M := Subtype.val '' connectedComponent x₀
  let k : Circle → Y := fun a => (h (c.symm (a, 0)).1.1).1
  have hk : IsCompact (range k) := isCompact_range (continuous_fst.comp (h.continuous.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp (c.symm.continuous.comp
      (continuous_id.prodMk continuous_const))))))
  -- the points of the component over one point of the curve are connected by a line
  have hline : ∀ z : O, ∀ t : ℝ, e.symm ((e z).1, t) ∈ connectedComponent z := fun z t =>
    (isPreconnected_range (f := fun t : ℝ => e.symm ((e z).1, t)) (by fun_prop)
      ).subset_connectedComponent ⟨(e z).2, e.symm_apply_apply z⟩ ⟨t, rfl⟩
  have hS : S = (fun x => (h x).1) ⁻¹' range k := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hw : e.symm ((e z).1, 0) ∈ connectedComponent x₀ := by
        rw [connectedComponent_eq hz]
        exact hline z 0
      refine ⟨(c ⟨_, hw⟩).1, ?_⟩
      have hw2 : c ⟨_, hw⟩ = ((c ⟨_, hw⟩).1, 0) :=
        Prod.ext rfl ((hc _).trans (congrArg Prod.snd (e.apply_symm_apply _)))
      show (h (c.symm ((c ⟨_, hw⟩).1, 0)).1.1).1 = (h z.1).1
      rw [← hw2, c.symm_apply_apply, ← he _, ← he z, e.apply_symm_apply]
    · rintro ⟨a, ha⟩
      obtain ⟨w, hw, ha⟩ : ∃ w ∈ connectedComponent x₀, (h w.1).1 = (h x).1 :=
        ⟨(c.symm (a, 0)).1, (c.symm (a, 0)).2, ha⟩
      have hx : x ∈ O := (hmem x).2 (ha ▸ (hmem _).1 w.2)
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [connectedComponent_eq hw]
      have := hline w (e ⟨x, hx⟩).2
      rwa [show (e w).1 = (e ⟨x, hx⟩).1 from
        Subtype.ext ((he w).trans (ha.trans (he ⟨x, hx⟩).symm)), Prod.mk.eta,
        e.symm_apply_apply] at this
  have hclopen : IsClopen S :=
    ⟨hS ▸ hk.isClosed.preimage (continuous_fst.comp h.continuous),
      hO.isOpenMap_subtype_val _ isOpen_connectedComponent⟩
  have hconn : connectedComponent (x₀ : M) = S := Subset.antisymm
    (hclopen.connectedComponent_subset ⟨x₀, mem_connectedComponent, rfl⟩)
    (continuous_subtype_val.image_connectedComponent_subset x₀)
  let g : connectedComponent x₀ ≃ₜ connectedComponent (x₀ : M) :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hconn.symm)
  have := (c.symm.trans g).contractibleSpace
  exact Circle.not_contractibleSpace_circle_prod ℝ this

namespace Mfld2Op

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
  (hends : ∀ (N : Surface.{u} s) [BoundarylessManifold N.corners N] (Y : Type u)
    [TopologicalSpace Y], (∀ y : Y, ∃ g : ℝ → Y, Topology.IsOpenEmbedding g ∧ y ∈ range g) →
    ∀ h h' : N ≃ₜ Y × ℝ,
      (∀ x₀ : N, ContractibleSpace (connectedComponent x₀) ∨
        ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) →
      AreNaturallyEquivalentOver q
        ((preimage N Set.univ (ContinuousMap.snd.comp (h : C(N, Y × ℝ)))
          (fun _ => Set.mem_univ _)).1.1 ≫ G)
        ((preimage N Set.univ (ContinuousMap.snd.comp (h' : C(N, Y × ℝ)))
          (fun _ => Set.mem_univ _)).1.1 ≫ G))
include hG hends

/-- On a boundaryless surface the condition on the ends is needed only for framed surfaces: an
automorphism exchanges the ends of the oriented annuli on which the coordinates disagree. -/
private theorem areNaturallyEquivalentOver_preimage_of_boundaryless (N : Surface.{u} s)
    [BoundarylessManifold N.corners N] (Y : Type u) [TopologicalSpace Y]
    (harcs : ∀ y : Y, ∃ g : ℝ → Y, Topology.IsOpenEmbedding g ∧ y ∈ range g)
    (e e' : N ≃ₜ Y × ℝ)
    (hcond : s = false ∨ ∀ x₀ : N, ContractibleSpace (connectedComponent x₀) ∨
      ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (e' x).2 ≤ 0 → (e x).2 ≤ t) :
    AreNaturallyEquivalentOver q
      ((preimage N Set.univ (ContinuousMap.snd.comp (e : C(N, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G)
      ((preimage N Set.univ (ContinuousMap.snd.comp (e' : C(N, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G) := by
  cases s with
  | true => exact hends N Y harcs e e' (hcond.resolve_left (by simp))
  | false =>
    classical
    have : SSet.InnerFibration q :=
      (inferInstance : IsSymmetricMonoidal q).isCoCartesianFibration.1
    have : SSet.Quasicategory NFin.{u + 1} :=
      inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
    have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
    have : LocallyConnectedSpace N := by
      have := locallyConnectedSpace_of_arcs harcs
      exact e.isOpenEmbedding.locallyConnectedSpace
    let good : N → Prop := fun x₀ => ContractibleSpace (connectedComponent x₀) ∨
      ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (e' x).2 ≤ 0 → (e x).2 ≤ t
    have hgood : ∀ {x y : N}, y ∈ connectedComponent x → (good x ↔ good y) := fun {x y} hy => by
      show (_ ∨ _) ↔ (_ ∨ _)
      rw [connectedComponent_eq hy]
    -- an annulus of each of the two coordinate systems on a component with disagreeing ends
    have hkind : ∀ x₀ : N, ¬ good x₀ →
        (∃ c : connectedComponent x₀ ≃ₜ Circle × ℝ, ∀ z, (c z).2 = (e z).2) ∧
          ∃ c : connectedComponent x₀ ≃ₜ Circle × ℝ, ∀ z, (c z).2 = (e' z).2 := fun x₀ hx₀ => by
      rcases N.exists_product_coordinates e harcs x₀ with ⟨c, -⟩ | hc
      · exact absurd (.inl c.contractibleSpace) hx₀
      rcases N.exists_product_coordinates e' harcs x₀ with ⟨c, -⟩ | hc'
      · exact absurd (.inl c.contractibleSpace) hx₀
      · exact ⟨hc, hc'⟩
    let rep : _root_.ConnectedComponents N → N :=
      Function.surjInv ConnectedComponents.surjective_coe
    let ι := {κ : _root_.ConnectedComponents N // ¬ good (rep κ)}
    let C : ι → TopologicalSpace.Opens N := fun i =>
      ⟨connectedComponent (rep i.1), isOpen_connectedComponent⟩
    have hrep : ∀ x : N, x ∈ connectedComponent (rep (ConnectedComponents.mk x)) := fun x =>
      ConnectedComponents.coe_eq_coe'.1
        (Function.surjInv_eq ConnectedComponents.surjective_coe _).symm
    have hd : Pairwise fun i j : ι => Disjoint (C i : Set N) (C j) := fun i j hij =>
      Set.disjoint_left.2 fun x hi hj => hij (Subtype.ext (by
        rw [← Function.surjInv_eq ConnectedComponents.surjective_coe i.1,
          ← Function.surjInv_eq ConnectedComponents.surjective_coe j.1]
        exact ConnectedComponents.coe_eq_coe.2
          ((connectedComponent_eq hi).trans (connectedComponent_eq hj).symm)))
    have hmemC : ∀ x : N, (∃ i, x ∈ C i) ↔ ¬ good x := fun x => by
      constructor
      · rintro ⟨i, hi⟩
        exact fun hx => i.2 ((hgood hi).2 hx)
      · exact fun hx => ⟨⟨ConnectedComponents.mk x, fun hr => hx ((hgood (hrep x)).1 hr)⟩, hrep x⟩
    have hcl : IsClosed (⋃ i, (C i : Set N)) := ⟨by
      refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨connectedComponent x, fun y hy hy' => hx ?_,
        isOpen_connectedComponent, mem_connectedComponent⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
      refine mem_iUnion.2 ⟨i, ?_⟩
      show x ∈ connectedComponent (rep i.1)
      rw [connectedComponent_eq hi, ← connectedComponent_eq hy]
      exact mem_connectedComponent⟩
    have hc' : ∀ i : ι, ∃ c : N.restrict (C i) ≃ₜ Circle × ℝ, ∀ z, (c z).2 = (e' z.1).2 := fun i =>
      (hkind _ i.2).2
    choose c' hc' using hc'
    obtain ⟨φ, hφ, hφid, hφswap⟩ := Surface.exists_hom_exchange_ends_of_family C hd hcl c'
    let Φ : N ≃ₜ N :=
      (Surface.Hom.isOpenEmbedding φ).toIsEmbedding.toHomeomorphOfSurjective hφ
    have hΦ : ∀ x, Φ x = Surface.Hom.toContinuousMap φ x := fun x => rfl
    refine (hends N Y harcs e (Φ.trans e') fun x₀ => ?_).trans_of_nerve
      (areNaturallyEquivalentOver_preimage_comp hG.1 N φ hφ
        (ContinuousMap.snd.comp (e' : C(N, Y × ℝ))) _ (fun _ => mem_univ _)
        (fun _ => mem_univ _) fun x => rfl)
    by_cases hx₀ : good x₀
    · rcases hx₀ with hp | ⟨t, ht⟩
      · exact .inl hp
      refine .inr ⟨t, fun x hx hle => ht x hx ?_⟩
      have hxgood : good x := (hgood hx).1 (.inr ⟨t, ht⟩)
      rwa [Homeomorph.trans_apply, hΦ,
        hφid x fun i hi => (hmemC x).1 ⟨i, hi⟩ hxgood] at hle
    · obtain ⟨i, hi⟩ := (hmemC x₀).2 hx₀
      obtain ⟨f, hfφ, hf₁, hf₂⟩ := hφswap i
      obtain ⟨⟨c, hc⟩, -⟩ := hkind (rep i.1) i.2
      -- along the component, `e'` tends to `-∞` where `e` tends to `+∞`
      have hk := Homeomorph.tendsto_snd_atTop_or_atBot (c.symm.trans (c' i))
      have hin : Tendsto (fun z => c z) (comap (fun z => (c z).2) atTop) (comap Prod.snd atTop) :=
        tendsto_comap_iff.2 tendsto_comap
      have hcc : ∀ z, (c' i (c.symm (c z))).2 = (c' i z).2 := fun z => by
        rw [c.symm_apply_apply]
      have hswap : Tendsto (fun z => (c' i z).2) (comap (fun z => (c z).2) atTop) atBot := by
        rcases hk with ⟨h1, -⟩ | ⟨h1, -⟩
        · exfalso
          obtain ⟨t, ht⟩ := exists_bound_of_tendsto ((h1.comp hin).congr hcc)
          refine i.2 (.inr ⟨t, fun x hx hle => ?_⟩)
          have := ht ⟨x, hx⟩ ((hc' i ⟨x, hx⟩).trans_le hle)
          rwa [hc] at this
        · exact (h1.comp hin).congr hcc
      have hfin : Tendsto (fun z => (c' i (Surface.Hom.toContinuousMap (f) z)).2)
          (comap (fun z => (c z).2) atTop) atTop :=
        hf₂.comp (tendsto_comap_iff.2 hswap)
      obtain ⟨t, ht⟩ := exists_bound_of_tendsto hfin
      refine .inr ⟨t, fun x hx hle => ?_⟩
      have hx' : x ∈ C i := by
        show x ∈ connectedComponent (rep i.1)
        rw [connectedComponent_eq hi]
        exact hx
      rw [Homeomorph.trans_apply, hΦ, hfφ ⟨x, hx'⟩, ← hc' i] at hle
      have := ht ⟨x, hx'⟩ hle
      rwa [hc] at this

/-- For a symmetric monoidal functor `G` on surfaces that inverts the inclusions of interiors and
gives equivalent algebras for two coordinates with the same ends of a boundaryless surface, any
two coordinates of a surface in the product of a curve and the line give equivalent algebras,
provided that, for framed surfaces, they tend to `+∞` at the same ends. -/
theorem areNaturallyEquivalentOver_preimage_of_two_coordinates
    (hint : ∀ {A B : Surface.{u} s} (a : A ⟶ B),
      B.corners.interior B ⊆ range (Surface.Hom.toContinuousMap a) →
        IsInvertibleEdge (SSet.Edge.mk' (G.app _ (OperadicNerve.edge (singleHom a)))))
    (M : Surface.{u} s) (Y : Type u) [TopologicalSpace Y] (hY : IsManifoldWithCorners 1 Y)
    (h h' : M ≃ₜ Y × ℝ)
    (hcond : s = false ∨ ∀ x₀ : M, ContractibleSpace (connectedComponent x₀) ∨
      ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) :
    AreNaturallyEquivalentOver q
      ((preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G)
      ((preimage M Set.univ (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G) := by
  have : SSet.InnerFibration q :=
    (inferInstance : IsSymmetricMonoidal q).isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  obtain ⟨O, Y₀, hO, hYo, hbl, harcs, hmem, e, e', he, he'⟩ :=
    M.exists_interior_coordinates hY h h'
  have : T2Space Y := hY.1
  refine ((areNaturallyEquivalentOver_preimage_interior hG hint M O hO.ge
      (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
      (ContinuousMap.snd.comp (e : C(M.restrict O, Y₀ × ℝ)))
      (fun _ => mem_univ _) (fun _ => mem_univ _) fun z => (he z).2).symm_of_nerve).trans_of_nerve
    ((areNaturallyEquivalentOver_preimage_of_boundaryless hG hends (M.restrict O) Y₀ harcs e e'
      (hcond.imp_right fun hM x₀ => ?_)).trans_of_nerve
        (areNaturallyEquivalentOver_preimage_interior hG hint M O hO.ge
          (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
          (ContinuousMap.snd.comp (e' : C(M.restrict O, Y₀ × ℝ)))
          (fun _ => mem_univ _) (fun _ => mem_univ _) he'))
  rcases (M.restrict O).exists_product_coordinates e harcs x₀ with ⟨c, -⟩ | ⟨c, hc⟩
  · exact .inl c.contractibleSpace
  -- an annular component of the interior is a component of the surface
  have := locallyConnectedSpace_of_arcs harcs
  have hlc : LocallyConnectedSpace ↥(O : Set M) := e.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨t, ht⟩ := (hM x₀.1).resolve_left (not_contractibleSpace_connectedComponent h
    (O := (O : Set M)) O.2 hmem e (fun z => (he z).1) x₀ c hc)
  refine .inr ⟨t, fun z hz hle => ?_⟩
  rw [(he z).2]
  exact ht z.1 ((continuous_subtype_val (p := (· ∈ O))).image_connectedComponent_subset x₀
    (mem_image_of_mem _ hz)) ((he' z).symm.trans_le hle)

end Mfld2Op

end FactorizationHomology

end
