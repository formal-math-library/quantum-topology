import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.DGGPR.Bichrome.FamilyValue
import Canon.Lemmas.DGGPR.Bichrome.GraphValue
import Canon.Lemmas.DGGPR.Bichrome.PlatFigure
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.MapColours
import Canon.WRT.LinkTrace

/-!
# Bichrome graphs without bichrome coupons

A closed graph coloured by a category `C` becomes a bichrome graph when some of its closed ribbons
are made red and the others blue. Its red cycles are these closed ribbons, its labelled graphs are
the recoloured graphs, and its values are values of Lyubashenko's renormalised invariant.

## Main definitions

* `DGGPR.IsRedAlong`, `DGGPR.redAlong`: the graph with red closed ribbons.
* `DGGPR.allLabelled`: a bichrome graph with one label on all red edges.

## Main results

* `Supplements.Bichrome.exists_isCutValueAt`: the values of red links in blue graphs in space.
* `DGGPR.isGraphValueAt_iff_isCutValueAt`: the values of blue graphs in space.
* `DGGPR.isRenormalizedValueAt_iff`: the values of blue graphs in closed manifolds.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace DGGPR

open BichromeColour

section Components

/-- The components of a finite union of disjoint closed connected sets are these sets. -/
theorem connectedComponentIn_iUnion {ι X : Type*} [Finite ι] [TopologicalSpace X] {A : ι → Set X}
    (hA : ∀ j, _root_.IsConnected (A j)) (hc : ∀ j, IsClosed (A j))
    (hd : ∀ j l x, x ∈ A j → x ∈ A l → j = l) {j : ι} {x : X} (hx : x ∈ A j) :
    connectedComponentIn (⋃ j, A j) x = A j := by
  refine Subset.antisymm ?_
    ((hA j).isPreconnected.subset_connectedComponentIn hx (subset_iUnion A j))
  have h := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (F := ⋃ j, A j) (x := x)) (A j) (⋃ l : {l // l ≠ j}, A l)
    (hc j) (isClosed_iUnion_of_finite fun l => hc l) (fun y hy => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      by_cases h : l = j
      · exact .inl (h ▸ hl)
      · exact .inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)) (eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hy.2.2
      exact l.2 (hd _ _ _ hl hy.2.1))
  refine h.resolve_right fun h => ?_
  obtain ⟨l, hl⟩ := mem_iUnion.1 (h (mem_connectedComponentIn (mem_iUnion.2 ⟨j, hx⟩)))
  exact l.2 (hd _ _ _ hl hx)

end Components

section Annuli

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {n : ℕ}

/-- The bichrome graph `G` is the `C`-coloured graph `G₀` with the ribbons `κ j` in red and the
others in blue. -/
def IsRedAlong (G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : Fin n → Fin G₀.graph.ribbons)
    (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty) : Prop :=
  G.figure.1 = {z | ∃ V, (z.1, z.2.1, z.2.2.1, V) ∈ G₀.figure.1 ∧
      ((∃ j, z.1 ∈ G₀.strand (κ j) '' Icc 0 1) ∧ z.2.2.2 = red C ∨
        (∀ j, z.1 ∉ G₀.strand (κ j) '' Icc 0 1) ∧ z.2.2.2 = blue V)} ∧
    G.figure.2 =
      (fun w => (w.1, Arrow.mk ((Functor.const (Discrete C)).map w.2.hom))) '' G₀.figure.2

variable {G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {κ : Fin n → Fin G₀.graph.ribbons}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- A closed ribbon meets no coupon. -/
theorem notMem_of_annular {r : Fin G₀.graph.ribbons} (hr : G₀.graph.annular r = true)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ G₀.figure.2) (q : unitSquare) :
    w.1 q ∉ G₀.strand r '' Icc 0 1 := by
  obtain ⟨c, rfl⟩ := hw
  rintro ⟨s, hs, h⟩
  obtain ⟨e, top, hl, -⟩ := G₀.strand_plaque r c s q hs q.2 h
  exact G₀.graph.annular_not_leg r e c top hr hl

/-- Closed ribbons have no point in common. -/
theorem eq_of_mem_strand (hκ : Function.Injective κ) (j l : Fin n) (p : ℝ × ℝ × ℝ)
    (hj : p ∈ G₀.strand (κ j) '' Icc 0 1) (hl : p ∈ G₀.strand (κ l) '' Icc 0 1) : j = l := by
  obtain ⟨s, hs, rfl⟩ := hj
  obtain ⟨s', hs', h⟩ := hl
  exact hκ (G₀.strand_injective _ _ s' s hs' hs h).1.symm

/-- The red part consists of the red closed ribbons. -/
theorem redPart_of_isRedAlong [Nontrivial C] (hann : ∀ j, G₀.graph.annular (κ j) = true)
    (hG : IsRedAlong G₀ κ G) : redPart G.figure = ⋃ j, G₀.strand (κ j) '' Icc 0 1 := by
  have hred : ∀ z ∈ G.figure.1, z.2.2.2 = red C → ∃ j, z.1 ∈ G₀.strand (κ j) '' Icc 0 1 := by
    intro z hz h
    obtain ⟨V, -, ⟨hj, -⟩ | ⟨-, hb⟩⟩ := hG.1.subset hz
    · exact hj
    · exact (red_ne_blue V (h.symm.trans hb)).elim
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨z, hz, h, rfl | ⟨w, hw, ⟨q, hq⟩, -⟩⟩
    · exact hred z hz h
    · obtain ⟨j, hj⟩ := hred z hz h
      obtain ⟨w₀, hw₀, rfl⟩ := hG.2.subset hw
      exact (notMem_of_annular (hann j) hw₀ q (hq ▸ hj)).elim
  · rintro ⟨j, s, hs, rfl⟩
    exact ⟨(_, _, _, red C), hG.1.superset ⟨_, ⟨κ j, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩,
      .inl ⟨⟨j, s, hs, rfl⟩, rfl⟩⟩, rfl, .inl rfl⟩

/-- The red cycles of a bichrome graph without bichrome coupons are its closed red ribbons. -/
theorem areCycles_iff [Nontrivial C] (hκ : Function.Injective κ)
    (hann : ∀ j, G₀.graph.annular (κ j) = true) (hG : IsRedAlong G₀ κ G) {m : ℕ}
    (Z : Fin m → Set (ℝ × ℝ × ℝ)) :
    AreCycles G.figure Z ↔ ∃ e : Fin m ≃ Fin n, ∀ j, Z j = G₀.strand (κ (e j)) '' Icc 0 1 := by
  have hA : ∀ j, _root_.IsConnected (G₀.strand (κ j) '' Icc 0 1) := fun j =>
    (isConnected_Icc zero_le_one).image _ (G₀.strand_contDiff _).continuous.continuousOn
  have hc : ∀ j, IsClosed (G₀.strand (κ j) '' Icc 0 1) := fun j =>
    (isCompact_Icc.image (G₀.strand_contDiff _).continuous).isClosed
  have hinj : Function.Injective fun j => G₀.strand (κ j) '' Icc 0 1 := fun j l h => by
    obtain ⟨p, hp⟩ := (hA j).nonempty
    exact eq_of_mem_strand hκ j l p hp ((congrArg (p ∈ ·) h).mp hp)
  have hcomp : connectedComponentIn (redPart G.figure) '' redPart G.figure =
      range fun j => G₀.strand (κ j) '' Icc 0 1 := by
    rw [redPart_of_isRedAlong hann hG]
    ext Y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact ⟨j, (connectedComponentIn_iUnion hA hc (eq_of_mem_strand hκ) hj).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨p, hp⟩ := (hA j).nonempty
      exact ⟨p, mem_iUnion.2 ⟨j, hp⟩, connectedComponentIn_iUnion hA hc (eq_of_mem_strand hκ) hp⟩
  rw [AreCycles, hcomp]
  constructor
  · rintro ⟨hZ, hr⟩
    refine ⟨(Equiv.ofInjective Z hZ).trans ((Equiv.setCongr hr).trans
      (Equiv.ofInjective _ hinj).symm), fun j => ?_⟩
    exact (Equiv.apply_ofInjective_symm hinj ⟨Z j, hr.subset (mem_range_self j)⟩).symm
  · rintro ⟨e, he⟩
    obtain rfl : Z = fun j => G₀.strand (κ (e j)) '' Icc 0 1 := funext he
    exact ⟨hinj.comp e.injective, e.surjective.range_comp fun j => G₀.strand (κ j) '' Icc 0 1⟩

/-- The labelled graphs of a bichrome graph without bichrome coupons are its recolourings. -/
theorem isLabelled_iff_isRecolouring [Nonempty C] (hκ : Function.Injective κ)
    (hann : ∀ j, G₀.graph.annular (κ j) = true) (hG : IsRedAlong G₀ κ G) (X : Fin n → C)
    (G' : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsLabelled G.figure (fun j => G₀.strand (κ j) '' Icc 0 1) X G'.figure ↔
      G₀.IsRecolouring κ X G' := by
  have h2 : {w | ∃ (f : Arrow (BichromeColour C)) (Y : C), (w.1, f) ∈ G.figure.2 ∧
      (∀ j q, w.1 q ∈ G₀.strand (κ j) '' Icc 0 1 → Y = X j) ∧
        w.2 = Arrow.mk (f.hom.app ⟨Y⟩)} = G₀.figure.2 := by
    ext w
    constructor
    · rintro ⟨f, Y, hf, -, hw⟩
      obtain ⟨w₀, hw₀, e⟩ := hG.2.subset hf
      obtain ⟨h, rfl⟩ := Prod.mk.inj e
      exact (show w = w₀ from Prod.ext h.symm hw) ▸ hw₀
    · intro hw
      exact ⟨_, Classical.arbitrary C, hG.2.superset ⟨w, hw, rfl⟩,
        fun j q hq => (notMem_of_annular (hann j) hw q hq).elim, rfl⟩
  have h1 : {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C |
      ∃ (c : BichromeColour C) (Y : C), (z.1, z.2.1, z.2.2.1, c) ∈ G.figure.1 ∧
      (∀ j, z.1 ∈ G₀.strand (κ j) '' Icc 0 1 → Y = X j) ∧ z.2.2.2 = c.obj ⟨Y⟩} =
      {z | ∃ Y : C, (z.1, z.2.1, z.2.2.1, Y) ∈ G₀.figure.1 ∧
        ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ G₀.strand (κ i) s) ∧ z.2.2.2 = Y ∨
          ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = G₀.strand (κ i) s ∧ z.2.2.2 = X i)} := by
    ext z
    constructor
    · rintro ⟨c, Y, hc, hY, hz⟩
      obtain ⟨V, hV, ⟨⟨j, hj⟩, rfl⟩ | ⟨hj, rfl⟩⟩ := hG.1.subset hc
      · obtain ⟨s, hs, e⟩ := hj
        exact ⟨V, hV, .inr ⟨j, s, hs, e.symm, hz.trans (hY j ⟨s, hs, e⟩)⟩⟩
      · exact ⟨V, hV, .inl ⟨fun j s hs e => hj j ⟨s, hs, e.symm⟩, hz⟩⟩
    · rintro ⟨V, hV, ⟨hj, hz⟩ | ⟨j, s, hs, e, hz⟩⟩
      · have hj' : ∀ j, z.1 ∉ G₀.strand (κ j) '' Icc 0 1 := fun j ⟨s, hs, e⟩ => hj j s hs e.symm
        exact ⟨blue V, Classical.arbitrary C, hG.1.superset ⟨V, hV, .inr ⟨hj', rfl⟩⟩,
          fun j h => (hj' j h).elim, hz⟩
      · exact ⟨red C, X j, hG.1.superset ⟨V, hV, .inl ⟨⟨j, s, hs, e.symm⟩, rfl⟩⟩,
          fun l hl => congrArg X (eq_of_mem_strand hκ j l _ ⟨s, hs, e.symm⟩ hl), hz⟩
  rw [IsLabelled, Diagram.IsRecolouring, h1, h2, and_comm]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **Bichrome graphs without bichrome coupons**: a value is that of Lyubashenko's cuts along the
closed red ribbons, taken in some order. -/
theorem _root_.Supplements.Bichrome.exists_isCutValueAt [Nontrivial C]
    (hκ : Function.Injective κ) (hann : ∀ j, G₀.graph.annular (κ j) = true)
    (hG : IsRedAlong G₀ κ G) {V : C} {x : k} (h : IsGraphValueAt k θ hF Λ t G V x) :
    ∃ σ : Equiv.Perm (Fin n), Lyubashenko.IsCutValueAt k θ hF Λ t G₀ (κ ∘ σ) V x := by
  obtain ⟨m, Z, hV, T, f, hZ, hT, hf, hx⟩ :=
    Supplements.Bichrome.exists_isPresentedBy_of_isGraphValueAt h
  obtain ⟨e, he⟩ := (areCycles_iff hκ hann hG Z).1 hZ
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl : Z = fun j => G₀.strand (κ (e j)) '' Icc 0 1 := funext he
  have h1 : ∀ p, (∃ j, p ∈ G₀.strand ((κ ∘ e) j) '' Icc 0 1) ↔
      ∃ j, p ∈ G₀.strand (κ j) '' Icc 0 1 := fun p =>
    e.surjective.exists (p := fun j => p ∈ G₀.strand (κ j) '' Icc 0 1) |>.symm
  have h2 : ∀ p, (∀ j, p ∉ G₀.strand ((κ ∘ e) j) '' Icc 0 1) ↔
      ∀ j, p ∉ G₀.strand (κ j) '' Icc 0 1 := fun p =>
    e.surjective.forall (p := fun j => p ∉ G₀.strand (κ j) '' Icc 0 1) |>.symm
  have hG' : IsRedAlong G₀ (κ ∘ e) G := by simpa only [IsRedAlong, h1, h2] using hG
  refine ⟨e, h.1, h.2.1, hV, T, f, fun X => ?_, hf, hx⟩
  obtain ⟨G', hl, hp⟩ := hT X
  exact ⟨G', (isLabelled_iff_isRecolouring (hκ.comp e.injective) (fun j => hann _) hG' X G').1 hl,
    hp⟩

end Annuli

section Blue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin G₀.graph.ribbons}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- Blue colours are multiplied and dualised as their labels. -/
theorem isStrictOnObjects_const : IsStrictOnObjects (Functor.const (Discrete C) : C ⥤ _) where
  obj_unit := rfl
  obj_tensor X Y := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp
  obj_dual X := CategoryTheory.Functor.ext (fun _ => rfl) fun Y Z f => by
    obtain rfl : Y = Z := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl := Subsingleton.elim f (𝟙 Y)
    simp

/-- The figure of a blue graph. -/
theorem _root_.Supplements.Bichrome.figure_eq_of_isRedAlong (hG : IsRedAlong G₀ κ G) :
    G.figure = mapSpaceFigure (Functor.const (Discrete C)) G₀.figure := by
  refine Prod.ext (hG.1.trans (Set.ext fun z => ⟨?_, ?_⟩)) hG.2
  · rintro ⟨W, hW, ⟨⟨j, -⟩, -⟩ | ⟨-, h⟩⟩
    exacts [j.elim0, ⟨_, hW, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h.symm))⟩]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, .inr ⟨fun j => j.elim0, rfl⟩⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **Blue graphs** have the values of their cut diagrams. -/
theorem isGraphValueAt_iff_isCutValueAt [Nontrivial C] (hκ : Function.Injective κ)
    (hann : ∀ j, G₀.graph.annular (κ j) = true) (hG : IsRedAlong G₀ κ G) (hi : IsBichrome i G)
    (V : C) (x : k) : IsGraphValueAt k θ hF Λ t G V x ↔
      ∃ σ : Equiv.Perm (Fin 0), Lyubashenko.IsCutValueAt k θ hF Λ t G₀ (κ ∘ σ) V x := by
  refine ⟨Supplements.Bichrome.exists_isCutValueAt hκ hann hG, ?_⟩
  rintro ⟨σ, ht, hΛ, hV, T, f, hT, hf, rfl⟩
  have hid : ∀ S : Figure C, mapSpaceFigure (𝟭 C) S = S := fun S =>
    Prod.ext (image_id S.1) (image_id S.2)
  obtain ⟨G', hG', D, hD, hDG⟩ := hT Fin.elim0
  obtain ⟨T', hT'⟩ := Supplements.exists_cutGraph_figure_eq isStrictOnObjects_const
    (X := fun _ : Fin 0 => red C) (V := blue V) (fun j => j.elim0) rfl (T Fin.elim0)
  refine Supplements.Bichrome.isGraphValueAt_of_isPresentedBy ht hΛ isStrictOnObjects_const
    (R := fun _ => 𝟭 C) (fun _ => ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩) hi
    ((areCycles_iff hκ hann hG _).2 ⟨.refl _, fun _ => rfl⟩)
    (Supplements.Bichrome.figure_eq_of_isRedAlong hG) (fun X => ?_)
    (P := Supplements.platTrace (T Fin.elim0))
    ⟨D, hD, hDG.trans (Diagram.isDeformableTo_of_figure_eq
      ((Diagram.isRecolouring_zero_iff _ _ _ _).1 hG'))⟩ hV
    (Supplements.figure_platTrace (fun j => j.elim0) rfl hT') (T' := T) (fun X => ?_) hf
  · rw [hid]
    exact (isLabelled_iff_isRecolouring hκ hann hG X G₀).2
      ((Diagram.isRecolouring_zero_iff _ _ _ _).2 rfl)
  · rw [hid, Subsingleton.elim X Fin.elim0]

end Blue

section Existence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {n : ℕ}

/-- The colours of the ribbons when the ribbons `κ j` are red and the others blue. -/
def redColour {Γ : RibbonGraphB} (c : Fin Γ.ribbons → C) (κ : Fin n → Fin Γ.ribbons)
    (r : Fin Γ.ribbons) : BichromeColour C :=
  open Classical in if r ∈ range κ then red C else blue (c r)

/-- The bases of the coupons keep their colours. -/
theorem baseColour_redColour {Γ : RibbonGraphB} (c : Fin Γ.ribbons → C) {κ : Fin n → Fin Γ.ribbons}
    (hκ : ∀ j, Γ.annular (κ j) = true) (a : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour (redColour c κ) a top =
      (Functor.const (Discrete C)).obj (Γ.baseColour c a top) := by
  rw [isStrictOnObjects_const.obj_baseColour]
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  have h : b.1 ∉ range κ := fun ⟨j, hj⟩ => Γ.annular_not_leg b.1 b.2 a top (hj ▸ hκ j) hb
  rw [legColour, legColour, redColour, if_neg h]
  rfl

/-- A closed graph with some closed ribbons in red. -/
def redAlong (G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {κ : Fin n → Fin G₀.graph.ribbons} (hκ : ∀ j, G₀.graph.annular (κ j) = true) :
    Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty where
  graph := G₀.graph
  colouring := ⟨redColour G₀.colouring.ribbon κ, fun a =>
    eqToHom (baseColour_redColour _ hκ a false) ≫
      (Functor.const (Discrete C)).map (G₀.colouring.coupon a) ≫
        eqToHom (baseColour_redColour _ hκ a true).symm⟩
  strand := G₀.strand
  framing := G₀.framing
  plaque := G₀.plaque
  boundary_covered top a ha := by cases top <;> exact ha.elim
  plaque_upward := G₀.plaque_upward
  strand_contDiff := G₀.strand_contDiff
  framing_contDiff := G₀.framing_contDiff
  plaque_contDiff := G₀.plaque_contDiff
  framing_independent := G₀.framing_independent
  plaque_immersion := G₀.plaque_immersion
  annular_periodic := G₀.annular_periodic
  strand_injective := G₀.strand_injective
  plaque_injective := G₀.plaque_injective
  strand_plaque := G₀.strand_plaque
  legs_attached := G₀.legs_attached
  strand_mem_openCube := G₀.strand_mem_openCube
  plaque_mem_openCube := G₀.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, -⟩ := G₀.free_end b hb
    cases top <;> exact ha.elim

variable (G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
  {κ : Fin n → Fin G₀.graph.ribbons} (hκ : ∀ j, G₀.graph.annular (κ j) = true)

/-- So do the coupons. -/
theorem arrow_redAlong (a : Fin G₀.graph.coupons) : Arrow.mk ((redAlong G₀ hκ).colouring.coupon a) =
    Arrow.mk ((Functor.const (Discrete C)).map (G₀.colouring.coupon a)) :=
  Assembly.arrow_mk_eqToHom _ _ _

/-- A blue graph with some closed ribbons in red is a bichrome graph. -/
theorem isBichrome_redAlong : IsBichrome i (redAlong G₀ hκ) where
  ribbon r := by
    show redColour _ _ r = _ ∨ ∃ V, redColour _ _ r = _
    unfold redColour
    split
    exacts [.inl rfl, .inr ⟨_, rfl⟩]
  boundary b hb := by
    obtain ⟨top, a, ha, -⟩ := G₀.free_end b hb
    cases top <;> exact ha.elim
  coupon a := by
    refine .inl ⟨fun top b hb => ⟨_, if_neg fun ⟨j, hj⟩ =>
      G₀.graph.annular_not_leg b.1 b.2 a top (hj ▸ hκ j) hb⟩, Arrow.mk (G₀.colouring.coupon a),
      fun X => ?_⟩
    exact congrArg (fun f : Arrow (BichromeColour C) => Arrow.mk (f.hom.app X))
      (arrow_redAlong G₀ hκ a)

/-- Its figure is that of the graph with these ribbons in red. -/
theorem isRedAlong_redAlong : IsRedAlong G₀ κ (redAlong G₀ hκ) := by
  have hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ j, G₀.strand r s ∈ G₀.strand (κ j) '' Icc 0 1) ↔ r ∈ range κ := by
    intro r s hs
    constructor
    · rintro ⟨j, s', hs', h⟩
      exact ⟨j, (G₀.strand_injective _ _ _ _ hs' hs h).1⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, s, hs, rfl⟩
  constructor
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨G₀.colouring.ribbon r, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      by_cases h : r ∈ range κ
      · exact .inl ⟨(hmem r s hs).2 h, if_pos h⟩
      · exact .inr ⟨not_exists.1 (mt (hmem r s hs).1 h), if_neg h⟩
    · obtain ⟨p, τ, ν, W⟩ := z
      rintro ⟨V, ⟨r, s, hs, a, ha, b, hb, c, h⟩, hz⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      rcases hz with ⟨h, hW⟩ | ⟨h, hW⟩
      · exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          (hW.trans (if_pos ((hmem r s hs).1 h)).symm)))
      · exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          (hW.trans (if_neg (mt (hmem r s hs).2 (not_exists.2 h))).symm)))
  · ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, Prod.ext rfl (arrow_redAlong G₀ hκ a).symm⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, Prod.ext rfl (arrow_redAlong G₀ hκ a)⟩

end Existence

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Surgery does not depend on the order of the components. -/
theorem isSurgeryMap_sublink (σ : Equiv.Perm (Fin n)) {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (Tb.sublink σ.toEmbedding) 0 1 o φ := by
  have hU : (L.sublink σ.toEmbedding).complement = L.complement := TopologicalSpace.Opens.ext <|
    Set.ext fun x => by
      change x ∈ (L.sublink σ.toEmbedding).complement ↔ x ∈ L.complement
      rw [Knot.Link.mem_complement, Knot.Link.mem_complement]
      exact (σ.forall_congr_right (q := fun j => ∀ t, L j t ≠ x))
  obtain ⟨h1, h2, f, r, s, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have key : ∀ U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      U = L.complement → Topology.IsOpenEmbedding (fun y : U => φ y) ∧
        ContMDiff (𝓡 3) I ∞ (fun y : U => φ y) ∧
        (∃ oU : Manifold.Orientation (𝓡 3) U,
          oU.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧
            oU.Preserves o (fun y : U => φ y)) ∧
        range (fun y : U => φ y) = range (fun y : L.complement => φ y) := by
    rintro _ rfl
    exact ⟨h3, h4, h5, rfl⟩
  obtain ⟨k3, k4, k5, k6⟩ := key _ hU
  refine ⟨h1, fun j => h2 (σ j), f ∘ σ, r ∘ σ, s ∘ σ, k3, k4, k5, fun j => h6 _, fun j => h7 _, ?_,
    fun j => h9 _, fun j y => h10 (σ j) ⟨y, hU ▸ y.2⟩,
    fun j l t t' w w' h => ⟨σ.injective (h11 _ _ _ _ _ _ h).1, (h11 _ _ _ _ _ _ h).2⟩,
    fun j t => k6 ▸ h12 _ t⟩
  rw [← h8, k6]
  exact congrArg _ (σ.surjective.iUnion_comp fun j => range (f j))

/-- A surgery presentation with the components in another order. -/
theorem isSurgeryPresentation_sublink {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (σ : Equiv.Perm (Fin n)) {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
    {T : InManifold C o} (h : CGP.IsSurgeryPresentation Tb φ G κ T) :
    CGP.IsSurgeryPresentation (Tb.sublink σ.toEmbedding) φ G (κ ∘ σ) T := by
  refine ⟨isSurgeryMap_sublink σ h.1, h.2.1.comp σ.injective, fun j => h.2.2.1 (σ j), ?_⟩
  rw [h.2.2.2]
  congr 2
  ext z
  exact and_congr_right fun _ => σ.forall_congr_right (q := fun j => ∀ s, z.1 ≠ G.strand (κ j) s)
    |>.symm

/-- The signature of the linking matrix does not depend on the order of the components. -/
theorem signature_sublink (σ : Equiv.Perm (Fin n)) (Tb : Knot.Tube L) :
    (((L.sublink σ.toEmbedding).linkingMatrix fun j =>
      ((Tb.sublink σ.toEmbedding).corePair j).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature =
      ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature := by
  refine Eq.trans ?_ (Matrix.signature_submatrix_equiv σ _)
  congr 1
  ext a b
  simp only [Knot.Link.linkingMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    σ.injective.eq_iff]
  have := L.sphereLinkingNumber_reindex σ a b
  split
  · rfl
  · exact congrArg _ this

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Tb : Knot.Tube L} {T : InManifold (BichromeColour C) o} {T₀ : InManifold C o}

/-- A closed ribbon runs through its points in one period. -/
theorem exists_mem_Icc_of_annular {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {r : Fin G.graph.ribbons} (h : G.graph.annular r = true) (s : ℝ) :
    G.strand r s ∈ G.strand r '' Icc 0 1 := by
  obtain ⟨s', hs', e⟩ := (G.annular_periodic r h).1.exists_mem_Ico₀ one_pos s
  exact ⟨s', Ico_subset_Icc_self hs', e.symm⟩

/-- A surgery presentation of a blue graph, with its link in red. -/
theorem isSurgeryPresentation_redAlong
    (hT : T.figure = mapFigure (Functor.const (Discrete C)) T₀.figure)
    {G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin G₀.graph.ribbons}
    (hκ : ∀ j, G₀.graph.annular (κ j) = true) (h : CGP.IsSurgeryPresentation Tb φ G₀ κ T₀) :
    CGP.IsSurgeryPresentation Tb φ (redAlong G₀ hκ) κ T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have hR := isRedAlong_redAlong G₀ hκ
  rw [hT, h4, mapFigure_image]
  congr 1
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) hR.2.symm
  · rintro ⟨z, ⟨hz, hoff⟩, rfl⟩
    exact ⟨hR.1.superset ⟨_, hz, .inr ⟨fun j ⟨s, _, e⟩ => hoff j s e.symm, rfl⟩⟩, hoff⟩
  · rintro ⟨hz, hoff⟩
    obtain ⟨V, hV, ⟨⟨j, s, _, e⟩, -⟩ | ⟨-, e⟩⟩ := hR.1.subset hz
    · exact (hoff j s e.symm).elim
    · exact ⟨_, ⟨hV, hoff⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e.symm))⟩

/-- Labels are multiplied and dualised with the families. -/
theorem isStrictOnObjects_evaluation (Y : C) : IsStrictOnObjects
    ((evaluation (Discrete C) C).obj ⟨Y⟩ : BichromeColour C ⥤ C) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A closed bichrome graph with the label `Y` on all red edges. -/
def allLabelled (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty)
    (Y : C) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  mapColours (isStrictOnObjects_evaluation Y) (image_empty _).symm (image_empty _).symm G

/-- Its figure has the members of the families for this label. -/
theorem figure_allLabelled
    (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty) (Y : C) :
    (allLabelled G Y).figure = mapSpaceFigure ((evaluation (Discrete C) C).obj ⟨Y⟩) G.figure :=
  figure_mapColours _ _ _ G

/-- In a surgery presentation of a blue graph only the link is red. -/
theorem isRedAlong_allLabelled
    (hT : T.figure = mapFigure (Functor.const (Discrete C)) T₀.figure)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    {κ : Fin n → Fin G.graph.ribbons} (hκ : ∀ j, G.colouring.ribbon (κ j) = red C)
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (Y : C) :
    IsRedAlong (allLabelled G Y) κ G ∧ CGP.IsSurgeryPresentation Tb φ (allLabelled G Y) κ T₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := hT.symm.trans h4
  have hblue : ∀ z ∈ G.figure.1, (∀ j s, z.1 ≠ G.strand (κ j) s) → ∃ V, z.2.2.2 = blue V := by
    intro z hz hoff
    obtain ⟨w, -, e⟩ := (congrArg Prod.fst h5).superset (mem_image_of_mem _ ⟨hz, hoff⟩)
    exact ⟨w.2.2.2, (congrArg (fun y => y.2.2.2) e).symm⟩
  have hcoupon : ∀ w ∈ G.figure.2,
      ∃ f : Arrow C, w.2 = (Functor.const (Discrete C)).mapArrow.obj f := by
    intro w hw
    obtain ⟨f, -, e⟩ := (congrArg Prod.snd h5).superset
      (show (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ _ from ⟨w, hw, rfl, .refl _⟩)
    exact ⟨f.2, (congrArg Prod.snd e).symm⟩
  have hinj : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j s', G.strand r s = G.strand (κ j) s' → r = κ j := by
    intro r s hs j s' e
    obtain ⟨s'', hs'', e'⟩ := exists_mem_Icc_of_annular G (h3 j).1 s'
    exact (G.strand_injective _ _ _ _ hs hs'' (e.trans e'.symm)).1
  refine ⟨⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨fun hw => ?_, ?_⟩⟩, h1, h2, h3, ?_⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    by_cases hr : ∃ j, r = κ j
    · obtain ⟨j, rfl⟩ := hr
      exact .inl ⟨⟨j, s, hs, rfl⟩, hκ j⟩
    · obtain ⟨V, hV⟩ := hblue _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
        fun j s' e => hr ⟨j, hinj r s hs j s' e⟩
      refine .inr ⟨fun j ⟨s', _, e⟩ => hr ⟨j, hinj r s hs j s' e.symm⟩, ?_⟩
      exact hV.trans (congrArg (fun c : BichromeColour C => blue (c.obj ⟨Y⟩)) hV).symm
  · obtain ⟨p, τ, ν, W⟩ := z
    rintro ⟨V, ⟨r, s, hs, a, ha, b, hb, c, e⟩, hz⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨r, s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))⟩
    rcases hz with ⟨⟨j, s', _, e⟩, hW⟩ | ⟨hoff, hW⟩
    · obtain rfl := hinj r s hs j s' e.symm
      exact hW.trans (hκ j).symm
    · obtain ⟨V, hV⟩ := hblue _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ fun j s' e => hoff j
        (e ▸ exists_mem_Icc_of_annular G (h3 j).1 s')
      exact hW.trans ((congrArg (fun c : BichromeColour C => blue (c.obj ⟨Y⟩)) hV).trans hV.symm)
  · obtain ⟨q, g⟩ := w
    obtain ⟨f, rfl : g = _⟩ := hcoupon _ hw
    exact ⟨(q, f), figure_allLabelled G Y ▸ ⟨_, hw, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [figure_allLabelled] at hw
    obtain ⟨⟨q, g⟩, hw, rfl⟩ := hw
    obtain ⟨f, rfl : g = _⟩ := hcoupon _ hw
    exact hw
  · have h6 := congrArg (mapFigure ((evaluation (Discrete C) C).obj ⟨Y⟩)) h5
    rw [mapFigure_image] at h6
    refine Eq.trans ?_ (h6.trans (congrArg _ ?_))
    · exact Prod.ext
        (Set.ext fun z => ⟨fun hz => ⟨_, ⟨z, hz, rfl⟩, rfl⟩, fun ⟨_, ⟨_, hz, e⟩, e'⟩ => by
          subst e e'; exact hz⟩)
        (Set.ext fun z => ⟨fun hz => ⟨_, ⟨z, hz, rfl⟩, rfl⟩, fun ⟨_, ⟨_, hz, e⟩, e'⟩ => by
          subst e e'; exact hz⟩)
    · rw [figure_allLabelled]
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
      · rintro ⟨w, ⟨hw, hoff⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, hoff⟩
      · rintro ⟨⟨w, hw, rfl⟩, hoff⟩
        exact ⟨w, ⟨hw, hoff⟩, rfl⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]

/-- **Blue graphs in closed manifolds**: the values are values of Lyubashenko's renormalised
invariant. They are all its values when this is so for graphs in space with closed red ribbons. -/
theorem isRenormalizedValueAt_iff [Nontrivial C] {θ : 𝟭 C ≅ 𝟭 C}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
    (hT : T.figure = mapFigure (Functor.const (Discrete C)) T₀.figure) (V : C) (z : k) :
    (IsRenormalizedValueAt k θ hF Λ t D δ T V z →
      Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T₀ V z) ∧
    ((∀ {n : ℕ} (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin n → Fin G.graph.ribbons) (hκ : ∀ j, G.graph.annular (κ j) = true) (x : k),
        Function.Injective κ → Lyubashenko.IsCutValueAt k θ hF Λ t G κ V x →
          IsGraphValueAt k θ hF Λ t (redAlong G hκ) V x) →
      Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T₀ V z →
        IsRenormalizedValueAt k θ hF Λ t D δ T V z) := by
  refine ⟨?_, fun H => ?_⟩
  · rintro ⟨hN, n, L, Tb, φ, G, κ, x, h, hκ, hx, rfl⟩
    obtain ⟨hG, h'⟩ := isRedAlong_allLabelled hT hκ h (Classical.arbitrary C)
    obtain ⟨σ, hσ⟩ := Supplements.Bichrome.exists_isCutValueAt (G₀ := allLabelled G _) h'.2.1
      (fun j => (h'.2.2.1 j).1) hG hx
    exact ⟨hN, n, _, Tb.sublink σ.toEmbedding, φ, _, _, x, isSurgeryPresentation_sublink σ h', hσ,
      by rw [signature_sublink]⟩
  · rintro ⟨hN, n, L, Tb, φ, G, κ, x, h, hx, rfl⟩
    have hκ : ∀ j, G.graph.annular (κ j) = true := fun j => (h.2.2.1 j).1
    exact ⟨hN, n, L, Tb, φ, redAlong G hκ, κ, x, isSurgeryPresentation_redAlong hT hκ h,
      fun j => if_pos ⟨j, rfl⟩, H G κ hκ x h.2.1 hx, rfl⟩

end Manifolds

end DGGPR

end
