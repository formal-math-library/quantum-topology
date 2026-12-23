/-
The functor that forgets how a surface lies in the cylinder.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.Underlying.Composite
import Canon.Lemmas.BarNatan.Underlying.Genus
import Canon.Lemmas.BarNatan.Underlying.Isotopy

/-!
# Forgetting the embedding

Every smooth surface in the cylinder over the disc has an underlying abstract cobordism, and passing
to it is a functor from the category of smoothings and embedded cobordisms to the category of
smoothings and abstract cobordisms.

## Main definitions and results

* `BarNatan.Underlying.forget hb hB`: the functor, for the set `B` of the points `b i` numbered in
  counterclockwise order.
* `BarNatan.Underlying.forget_map_homMk_eq_iff`: the values of the functor.
-/

open CategoryTheory Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3

variable {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg)

section Exists

variable {S S' : Set ℂ} {C : Set (ℂ × ℝ)} (hS : IsSmoothing (range b) S)
  (hS' : IsSmoothing (range b) S') (hC : IsCobordism (range b) S' S C)
include hC

/-- **Every surface has an underlying cobordism.** -/
theorem exists_isUnderlying : ∃ X, IsUnderlying hb hS hS' C X := by
  have := locallyConnectedSpace_of_isCobordism hC
  have hg : ∀ P ∈ pieces C, ∃ g : ℕ,
      eulerCharacteristic P = 2 - 2 * g - (pieces (border P)).ncard := fun P hP => by
    have hPC := subset_of_mem_pieces hP
    obtain ⟨x, hx, h⟩ := id hP
    exact exists_genus (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1 hPC
        (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed hP))
      (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed hP) hPC)
      (h ▸ isConnected_connectedComponentIn_iff.2 hx) (hPC.trans hC.2.2.2.1)
  choose! g hg using hg
  have hfin : (closedPieces C).Finite := (finite_pieces hC.2.2.1).subset fun _ h => h.1
  have hinl : ∀ {S} (hS : IsSmoothing (range b) S) (i : Fin k), b i ∈ part hb hS (Sum.inl i) ∧
      b i ∈ part hb hS (Sum.inl ((smoothing hb hS).pair i)) := fun hS i =>
    have h := mem_connectedComponentIn (mem_of_isSmoothing hS i).1
    ⟨h, ((part_eq_part_iff hb hS).2 (Or.inr ⟨i, rfl, rfl⟩)).subset h⟩
  have hmem := fun x => component_edge_mem_pieces hb hS (hS' := hS') hC x
  let X : Cobordism (smoothing hb hS) (smoothing hb hS') :=
    { rel := Setoid.ker fun x => component C (edge hb hS hS' x)
      decRel := Classical.decRel _
      rel_pair := fun i => eq_of_mem_pieces (x := (b i, 1)) (hmem _) (hmem _)
        (part_prod_subset_upper hb hS hC (Sum.inl i) ⟨(hinl hS i).1, rfl⟩)
        (part_prod_subset_upper hb hS hC (Sum.inl _) ⟨(hinl hS i).2, rfl⟩)
      rel_pair' := fun i => eq_of_mem_pieces (x := (b i, 0)) (hmem _) (hmem _)
        (part_prod_subset_lower hb hS hC (Sum.inl i) ⟨(hinl hS' i).1, rfl⟩)
        (part_prod_subset_lower hb hS hC (Sum.inl _) ⟨(hinl hS' i).2, rfl⟩)
      genus := fun x => g (component C (edge hb hS hS' x))
      genus_congr := fun _ _ h => congrArg g h
      closed := hfin.toFinset.val.map g }
  refine ⟨X, fun x y => Iff.rfl, fun x => ?_, fun n => ?_⟩
  · rw [hg _ (hmem x), ncard_pieces_border hC x (T := X.cls x) fun y => X.mem_cls]
  · have h : {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
        ↑(hfin.toFinset.filter fun P => n = g P) := by
      ext P
      rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
      refine and_congr_right fun hP => ?_
      have h0 : pieces (border P) = ∅ := by rw [border, sdiff_eq_empty.2 hP.2, pieces, image_empty]
      rw [hg P hP.1, h0, ncard_empty]
      omega
    rw [h, ncard_coe_finset, Multiset.count_map]
    rfl

/-- The abstract cobordism that underlies a surface. -/
def underlying : Cobordism (smoothing hb hS) (smoothing hb hS') :=
  (exists_isUnderlying hb hS hS' hC).choose

/-- The underlying cobordism has the components and the genera of the surface. -/
theorem isUnderlying_underlying : IsUnderlying hb hS hS' C (underlying hb hS hS' hC) :=
  (exists_isUnderlying hb hS hS' hC).choose_spec

end Exists

variable {B : Set ℂ} (hB : range b = B)
include hB

/-- The curves with boundary `B` end in the points `b i`. -/
theorem isSmoothing_of_range_eq (S : EmbeddedCob3 B) : IsSmoothing (range b) (curve S) :=
  hB ▸ S.2

/-- A cobordism with boundary `B` as a cobordism with the boundary points `b i`. -/
theorem isCobordism_of_range_eq {S S' : Set ℂ} {C : Set (ℂ × ℝ)} (h : IsCobordism B S' S C) :
    IsCobordism (range b) S' S C :=
  hB ▸ h

/-- **Forgetting how a surface lies in the cylinder**: the functor from the category of smoothings
and embedded cobordisms to the category of smoothings and abstract cobordisms. -/
def forget : EmbeddedCob3 B ⥤ Cob3 k where
  obj S := Cob3.of (smoothing hb (isSmoothing_of_range_eq hB S))
  map {S S'} f := Cob3.homMk (Quotient.lift
    (fun C : {C : Set (ℂ × ℝ) // IsCobordism B S'.1 S.1 C ∧ IsVertical C} =>
      underlying hb (isSmoothing_of_range_eq hB S) (isSmoothing_of_range_eq hB S')
        (isCobordism_of_range_eq hB C.2.1)) (fun C D h =>
        ((isUnderlying_underlying hb _ _ (isCobordism_of_range_eq hB C.2.1)).of_boundaryIsotopic
          (isCobordism_of_range_eq hB C.2.1) (isCobordism_of_range_eq hB D.2.1) h).unique
          (isUnderlying_underlying hb _ _ (isCobordism_of_range_eq hB D.2.1))) f)
  map_id S := (isUnderlying_underlying hb _ _
    (isCobordism_curtain (isSmoothing_of_range_eq hB S))).unique isUnderlying_curtain
  map_comp := by
    rintro S S' S'' ⟨C⟩ ⟨D⟩
    have hC := isCobordism_of_range_eq hB C.2.1
    have hD := isCobordism_of_range_eq hB D.2.1
    exact (isUnderlying_underlying hb _ _ (isCobordism_stack hC C.2.2 hD D.2.2)).unique
      (.stack hC C.2.2 hD D.2.2 (isUnderlying_underlying hb _ (isSmoothing_of_range_eq hB S') hC)
        (isUnderlying_underlying hb _ _ hD))

/-- **The values of the functor**: it maps a surface to the cobordism with its components and its
genera. -/
theorem forget_map_homMk_eq_iff {S S' : EmbeddedCob3 B} {C : Set (ℂ × ℝ)}
    {hC : IsCobordism B (curve S') (curve S) C} {hv : IsVertical C}
    {X : Cobordism (smoothing hb (isSmoothing_of_range_eq hB S))
      (smoothing hb (isSmoothing_of_range_eq hB S'))} :
    (forget hb hB).map (homMk C hC hv) = Cob3.homMk X ↔ IsUnderlying hb _ _ C X := by
  have h := isUnderlying_underlying hb (isSmoothing_of_range_eq hB S)
    (isSmoothing_of_range_eq hB S') (isCobordism_of_range_eq hB hC)
  exact ⟨fun e => (show underlying hb _ _ _ = X from e) ▸ h, h.unique⟩

end BarNatan.Underlying

end
