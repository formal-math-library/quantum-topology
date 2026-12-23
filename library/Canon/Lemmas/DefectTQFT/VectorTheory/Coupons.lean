import Canon.Lemmas.DefectTQFT.VectorTheory.Networks
import Canon.Lemmas.RibbonDiagram.CouponGraph
import Canon.Lemmas.RibbonDiagram.CouponRows
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.EndsOnCoupon
import Canon.Lemmas.RibbonGraph.EvalLaws.AnnularFigure

/-!
# The coupons of a ribbon diagram coloured by vector spaces

When the ribbons of a diagram coloured by vector spaces carry basis indices, every coupon has an
entry: that of its map, in the bases of the products of the colours of its legs.

## Main definitions

* `RibbonDiagramB.VectorSpaces.couponEntry`: the entries of a coupon.
* `RibbonGraphB.Diagram.network`: the ribbons and coupons of a diagram with these entries.
* `RibbonGraphB.Diagram.contraction`: the contraction of the coupons.

## Main results

* `RibbonDiagramB.VectorSpaces.couponEntry_eq`: the entries of a coupon of an expression.
* `RibbonGraphB.Diagram.value_network`: the value of the network is the contraction.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k]

open Classical in
/-- The entry, at the indices `i` and `j` of its legs, of the coupon with the signed colours and
the colour in `x`. -/
def couponEntry (x : List (FGModuleCat.{u} k × Bool) × List (FGModuleCat.{u} k × Bool) ×
    Arrow (FGModuleCat.{u} k)) (i j : List ℕ) : k :=
  if h : ∃ z : (obj (listRow x.1) ⟶ obj (listRow x.2.1)) × Index (listRow x.1) ×
      Index (listRow x.2.1), Arrow.mk z.1 = x.2.2 ∧ flat z.2.1 = i ∧ flat z.2.2 = j then
    matrix h.choose.1 h.choose.2.2 h.choose.2.1 else 0

theorem couponEntry_listRow {l l' : List (FGModuleCat.{u} k × Bool)}
    (f : obj (listRow l) ⟶ obj (listRow l')) (a : Index (listRow l)) (b : Index (listRow l')) :
    couponEntry (l, l', Arrow.mk f) (flat a) (flat b) = matrix f b a := by
  have h : ∃ z : (obj (listRow l) ⟶ obj (listRow l')) × Index (listRow l) × Index (listRow l'),
      Arrow.mk z.1 = Arrow.mk f ∧ flat z.2.1 = flat a ∧ flat z.2.2 = flat b :=
    ⟨(f, a, b), rfl, rfl, rfl⟩
  refine (dif_pos h).trans ?_
  obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
  rw [Arrow.mk_injective _ _ h₁, flat_injective h₂, flat_injective h₃]

/-- Inverses of morphisms that are equal as arrows. -/
theorem arrow_inv_congr {C : Type*} [Category C] {A B A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'}
    [IsIso f] [IsIso f'] (h : Arrow.mk f = Arrow.mk f') : Arrow.mk (inv f) = Arrow.mk (inv f') := by
  obtain rfl : A = A' := congrArg (fun φ : Arrow C => φ.left) h
  obtain rfl : B = B' := congrArg (fun φ : Arrow C => φ.right) h
  obtain rfl : f = f' := Arrow.mk_injective _ _ h
  rfl

/-- **The entries of a coupon of an expression** are the matrix entries of its map. -/
theorem couponEntry_eq {X Y : Row k} (f : obj X ⟶ obj Y) (a : Index X) (b : Index Y) :
    couponEntry (RibbonDiagramB.ends X, RibbonDiagramB.ends Y,
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) (flat a) (flat b) = matrix f b a := by
  obtain ⟨r, hr⟩ := exists_rowMap_eq_rowIso X
  obtain ⟨s, hs⟩ := exists_rowMap_eq_rowIso Y
  obtain ⟨φ, hφ, -⟩ := exists_struct (inv r)
  obtain ⟨χ, hχ, -⟩ := exists_struct (inv s)
  have hs' : Arrow.mk (rowMap (inv s)) = Arrow.mk (rowIso Y).inv := by
    have : Arrow.mk (inv (rowMap s)) = Arrow.mk (inv (rowIso Y).hom) := arrow_inv_congr hs
    rw [IsIso.Iso.inv_hom] at this
    rw [← this]
    exact congrArg Arrow.mk (Functor.map_inv (FreeMonoidalCategory.project signedObj) s)
  have h : Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) =
      Arrow.mk (rowMap r ≫ f ≫ rowMap (inv s)) :=
    (arrow_comp_congr hr (arrow_comp_congr rfl hs')).symm
  rw [h, ← hφ a, ← hχ b, couponEntry_listRow]
  exact (value_struct_comp r ((RibbonDiagramB.coupon X Y f).comp (.struct (inv s)))
    (χ b) (hφ a)).trans (value_comp_struct (.coupon X Y f) (inv s) a (hχ b).symm)

end RibbonDiagramB.VectorSpaces

namespace RibbonGraphB.Diagram

open RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k] {A B A' B' : Boundary (FGModuleCat.{u} k)}

/-- A coupon of a diagram: its points and, for every labelling of space, the entry at the labels of
the points at which ribbons end on it. -/
def couponAt (D : Diagram A B) (q : Fin D.graph.coupons) :
    Set (ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ → ℕ) → k) :=
  (D.plaque q '' unitSquare, fun c => couponEntry (D.couponRow q)
    ((D.graph.legs q false).map fun b => c (D.strand b.1 (level b.2)))
    ((D.graph.legs q true).map fun b => c (D.strand b.1 (level b.2))))

/-- The network of a diagram coloured by vector spaces: the labels of a ribbon are the basis indices
of its colour. -/
def network (D : Diagram A B) : DefectTQFT.Network k (ℝ × ℝ × ℝ) where
  points := (fun z => (z.1, Module.finrank k z.2.2.2)) '' D.figure.1
  coupons := range D.couponAt

theorem points_network (D : Diagram A B) : D.network.points =
    ⋃ r, (D.strand r '' Icc 0 1) ×ˢ {Module.finrank k (D.colouring.ribbon r)} := by
  ext x
  simp only [network, mem_image, mem_iUnion]
  constructor
  · rintro ⟨z, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨s, hs, h₁⟩, h₂⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, Prod.ext h₁ h₂.symm⟩

theorem image_fst_points_network (D : Diagram A B) :
    Prod.fst '' D.network.points = ⋃ r, D.strand r '' Icc 0 1 := by
  rw [points_network, DefectTQFT.image_fst_iUnion_prod]

theorem strand_mem_points_network (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.strand r s ∈ Prod.fst '' D.network.points := by
  rw [image_fst_points_network]
  exact mem_iUnion.2 ⟨r, s, hs, rfl⟩

theorem couponAt_injective (D : Diagram A B) : Function.Injective D.couponAt := fun q q' h => by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  obtain ⟨p, hp, e⟩ := (congrArg Prod.fst h).subset (mem_image_of_mem (D.plaque q) h0)
  exact (D.plaque_injective _ _ _ _ hp h0 e).1.symm

theorem weight_network (D : Diagram A B) (c : ℝ × ℝ × ℝ → ℕ) :
    D.network.weight c = ∏ q, (D.couponAt q).2 c := by
  rw [DefectTQFT.Network.weight, network, finprod_mem_range D.couponAt_injective,
    finprod_eq_prod_of_fintype]

theorem isPreconnected_image_strand (D : Diagram A B) (r : Fin D.graph.ribbons) :
    _root_.IsPreconnected (D.strand r '' Icc 0 1) :=
  isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn

theorem strand_half_mem (D : Diagram A B) (r : Fin D.graph.ribbons) :
    D.strand r (1 / 2) ∈ D.strand r '' Icc 0 1 :=
  mem_image_of_mem _ ⟨by norm_num, by norm_num⟩

theorem isRegular_network (D : Diagram A B) : D.network.IsRegular where
  finite_labels := by
    rw [points_network]
    exact DefectTQFT.finite_labels_iUnion D.isClosed_image_strand D.isPreconnected_image_strand
      (fun _ _ h => D.disjoint_image_strand h) D.strand_half_mem
  finite_coupons := finite_range _
  nonempty := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, mem_image_of_mem _ (by simp [unitSquare] : ((0, 0) : ℝ × ℝ) ∈ unitSquare)⟩
  injOn := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    obtain ⟨p, hp, e⟩ := h.subset (mem_image_of_mem (D.plaque q) h0)
    rw [(D.plaque_injective _ _ _ _ hp h0 e).1]
  congr := by
    rintro _ ⟨q, rfl⟩ c c' h
    exact congrArg₂ (couponEntry (D.couponRow q))
      (List.map_congr_left fun b _ => h (D.strand_mem_points_network b.1 (level_mem b.2)))
      (List.map_congr_left fun b _ => h (D.strand_mem_points_network b.1 (level_mem b.2)))

/-- The **contraction of the coupons** of a diagram coloured by vector spaces: the sum, over all
basis indices of the ribbons, of the product of the entries of the coupons at the indices of their
legs. -/
def contraction (D : Diagram A B) : k :=
  ∑ l : ∀ r, Fin (Module.finrank k (D.colouring.ribbon r)), ∏ q, couponEntry (D.couponRow q)
    ((D.graph.legs q false).map fun b => (l b.1 : ℕ))
    ((D.graph.legs q true).map fun b => (l b.1 : ℕ))

theorem value_network (D : Diagram A B) : D.network.value (fun _ => True) = D.contraction := by
  rw [DefectTQFT.Network.value, points_network,
    DefectTQFT.labelSum_iUnion (x := fun r => D.strand r (1 / 2)) D.isClosed_image_strand
      D.isPreconnected_image_strand (fun _ _ h => D.disjoint_image_strand h) D.strand_half_mem
      (P' := fun _ => True) (w' := fun l => ∏ q, couponEntry (D.couponRow q)
        ((D.graph.legs q false).map fun b => l b.1) ((D.graph.legs q true).map fun b => l b.1))
      (fun _ _ => Iff.rfl) fun c hc => ?_]
  · rw [contraction, ← finsum_eq_sum_of_fintype]
    have h : BijOn (fun (l : ∀ r, Fin (Module.finrank k (D.colouring.ribbon r))) r => (l r : ℕ))
        univ {l | (∀ r, l r < Module.finrank k (D.colouring.ribbon r)) ∧ True} :=
      ⟨fun l _ => ⟨fun r => (l r).2, trivial⟩, fun l _ l' _ e => funext fun r =>
        Fin.ext (congrFun e r), fun l hl => ⟨fun r => ⟨l r, hl.1 r⟩, trivial, rfl⟩⟩
    exact ((finsum_mem_univ _).symm.trans (finsum_mem_eq_of_bijOn _ h fun _ _ => rfl)).symm
  · rw [weight_network]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← points_network] at hc
    have h : ∀ b : Fin D.graph.ribbons × Bool,
        c (D.strand b.1 (level b.2)) = c (D.strand b.1 (1 / 2)) := fun b => by
      refine (D.isPreconnected_image_strand b.1).constant (hc.1.mono ?_)
        (mem_image_of_mem _ (level_mem b.2)) (D.strand_half_mem b.1)
      rw [image_fst_points_network]
      exact subset_iUnion (fun r => D.strand r '' Icc 0 1) b.1
    simp only [couponAt, h]

end RibbonGraphB.Diagram

end
