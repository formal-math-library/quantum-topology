/-
Drawings pulled back along local diffeomorphisms.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Glue
import Mathlib.Order.CompletePartialOrder

/-!
# Drawings pulled back along local diffeomorphisms

A drawing in the image of an open set on which a map is an injective orientation-preserving local
diffeomorphism comes from a drawing in this set, whose ribbons and coupons are the preimages.

## Main results

* `DGGPR.Spanning.exists_pulledDrawing`: the drawing.
* `DGGPR.Spanning.mem_strands_iff_of_image_eq`, `DGGPR.Spanning.mem_coupons_iff_of_image_eq`: its
  ribbons and coupons.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o : Manifold.Orientation (𝓡 3) X}
  {N : BordismB.ClosedOrientedManifold 3} {f : X → N.carrier} {O : Set X} (hO : IsOpen O)
  (hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f O)
  (hor : ∀ x ∈ O, o.PreservesAt N.orientation f x)

include hO hl hinj hor in
/-- **The pulled drawing.** -/
theorem exists_pulledDrawing [Nonempty X] (P : InManifold.Drawing C N.orientation)
    (hP : P.chart '' P.diagram.support ⊆ f '' O) :
    ∃ P' : InManifold.Drawing C o, P'.diagram = P.diagram ∧
      P'.chart '' P'.diagram.support ⊆ O ∧
      RibbonGraphB.Figure.image (𝓡 3) (f ∘ P'.chart) P'.diagram.figure = P.graph.figure := by
  have hopen : IsOpen (f '' O) := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, e⟩ => e ▸
    (Canon.contMDiffAt_invFunOn_of_injOn hO hinj hx (hl x hx)).2
  set U := P.nhd ∩ P.chart ⁻¹' (f '' O) with hUdef
  have hU : IsOpen U :=
    P.contMDiffOn_chart.continuousOn.isOpen_inter_preimage P.isOpen_nhd hopen
  set g := invFunOn f O ∘ P.chart with hg
  have hgO : ∀ p ∈ U, g p ∈ O ∧ f (g p) = P.chart p := fun p ⟨_, x, hx, e⟩ =>
    ⟨invFunOn_mem ⟨x, hx, e⟩, invFunOn_eq ⟨x, hx, e⟩⟩
  have hd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart p := fun p hp =>
    (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp.1)).mdifferentiableAt (by simp)
  have hinv : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn f O) (P.chart p) ∧
      N.orientation.PreservesAt o (invFunOn f O) (P.chart p) := fun p hp => by
    obtain ⟨hm, e⟩ := hgO p hp
    obtain ⟨h₁, h₂⟩ := Canon.isLocalDiffeomorphAt_invFunOn_of_injOn (o := o.toOther)
      (o' := N.orientation.toOther) hO hl hinj hm
    rw [e] at h₁ h₂
    exact ⟨h₁, (N.orientation.preservesAt_iff_other o _ _).2
      (h₂ ((o.preservesAt_iff_other N.orientation f _).1 (hor _ hm)))⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ g U := fun p hp =>
    (((hinv p hp).1.contMDiffAt).comp p
      (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp.1))).contMDiffWithinAt
  have hsupp : P.diagram.support ⊆ U := fun p hp =>
    ⟨P.support_subset_nhd hp, hP (mem_image_of_mem _ hp)⟩
  let P' : InManifold.Drawing C o := InManifold.Drawing.mk P.diagram U g hU hsupp hsm
    (fun p hp q hq e => P.injOn_chart hp.1 hq.1
      (by rw [← (hgO p hp).2, ← (hgO q hq).2]; exact congrArg f e))
    fun p hp => (hinv p hp).2.comp (P.preservesAt_chart p hp.1)
      ((hinv p hp).1.mdifferentiableAt (by simp)) (hd p hp)
  refine ⟨P', rfl, image_subset_iff.2 fun p hp => (hgO p (hsupp hp)).1, ?_⟩
  rw [P.figure_graph]
  refine image_congr_germ _ (fun z hz => ?_) fun w hw => funext fun q => ?_
  · exact Filter.eventuallyEq_of_mem (hU.mem_nhds
      (hsupp (P.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩)))) fun p hp =>
        (hgO p hp).2
  · exact (hgO _ (hsupp (P.diagram.support_eq_figure.superset
      (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩))))).2

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  {g : X → Y}
  (hg : ∀ x ∈ O, MDifferentiableAt (𝓡 3) I' g x ∧ Injective (mfderiv (𝓡 3) I' g x))
  (hginj : InjOn g O) (P : InManifold.Drawing C o) (hP : P.chart '' P.diagram.support ⊆ O)
  {T : Set (Σ y : Y, TangentSpace I' y × TangentSpace I' y × C) × Set ((unitSquare → Y) × Arrow C)}
  (hfig : RibbonGraphB.Figure.image I' (g ∘ P.chart) P.diagram.figure = T)

include hg hP hfig in
/-- The image of a drawing whose figure goes onto a figure is that figure. -/
theorem image_graph_eq_of_image_eq :
    (fun z => (⟨g z.1, mfderiv (𝓡 3) I' g z.1 z.2.1, mfderiv (𝓡 3) I' g z.1 z.2.2.1,
        z.2.2.2⟩ : Σ y : Y, TangentSpace I' y × TangentSpace I' y × C)) ''
      P.graph.strands = T.1 ∧
    (fun w => (g ∘ w.1, w.2)) '' P.graph.coupons = T.2 := by
  have hz : ∀ z ∈ P.diagram.figure.1, z.1 ∈ P.diagram.support := fun z hz =>
    P.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩)
  have h := RibbonGraphB.Figure.image_comp (I := 𝓡 3) (I' := I') P.chart g P.diagram.figure
    (fun z h => (P.contMDiffOn_chart.contMDiffAt
      (P.isOpen_nhd.mem_nhds (P.support_subset_nhd (hz z h)))).mdifferentiableAt (by simp))
    fun z h => (hg _ (hP (mem_image_of_mem _ (hz z h)))).1
  rw [hfig] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

include hP in
/-- The points of a drawing are in the set that holds its support. -/
theorem fst_mem_of_mem_strands {z : Σ x : X, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ P.graph.strands) : z.1 ∈ O := by
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  exact hP (mem_image_of_mem _ (P.diagram.support_eq_figure.superset (Or.inl ⟨z₀, hz₀, rfl⟩)))

include hP in
/-- The coupons of a drawing are in the set that holds its support. -/
theorem apply_mem_of_mem_coupons {w : (unitSquare → X) × Arrow C} (hw : w ∈ P.graph.coupons)
    (q : unitSquare) : w.1 q ∈ O := by
  obtain ⟨w₀, hw₀, -, hs⟩ := hw
  obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self (f := w.1) q)
  exact hq' ▸ hP (mem_image_of_mem _ (P.diagram.support_eq_figure.superset
    (Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀, mem_range_self q'⟩))))

include hg hginj hP hfig in
/-- **The ribbons of a pulled drawing.** -/
theorem mem_strands_iff_of_image_eq {x : X} (hx : x ∈ O) (a b : EuclideanSpace ℝ (Fin 3))
    (c : C) :
    (⟨x, a, b, c⟩ : Σ x : X, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈
        P.graph.strands ↔
      (⟨g x, mfderiv (𝓡 3) I' g x a, mfderiv (𝓡 3) I' g x b, c⟩ :
        Σ y : Y, TangentSpace I' y × TangentSpace I' y × C) ∈ T.1 := by
  rw [← (image_graph_eq_of_image_eq hg P hP hfig).1]
  refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨⟨x', a', b', c'⟩, hz, e⟩
  have hx' := fst_mem_of_mem_strands P hP hz
  obtain rfl : x' = x := hginj hx' hx (congrArg Sigma.fst e :)
  have hi := (hg x' hx).2
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
  obtain rfl : a' = a := hi e₁
  obtain rfl : b' = b := hi e₂
  obtain rfl : c' = c := e₃
  exact hz

include hg hginj hP hfig in
/-- **The coupons of a pulled drawing.** -/
theorem mem_coupons_iff_of_image_eq {w : (unitSquare → X) × Arrow C} (hw : ∀ q, w.1 q ∈ O) :
    w ∈ P.graph.coupons ↔ (g ∘ w.1, w.2) ∈ T.2 := by
  rw [← (image_graph_eq_of_image_eq hg P hP hfig).2]
  refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨w', hm, e⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have : w' = w := Prod.ext (funext fun q =>
    hginj (apply_mem_of_mem_coupons P hP hm q) (hw q) (congrFun e₁ q)) e₂
  exact this ▸ hm

end DGGPR.Spanning

end
