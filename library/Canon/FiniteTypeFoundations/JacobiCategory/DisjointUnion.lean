import Canon.FiniteTypeFoundations.JacobiCategory.ColouredDiagram
import Canon.Jacobi.Union
import Canon.Lemmas.Jacobi.BasedSpace

/-!
# The disjoint union of coloured diagrams

Linear maps out of the space of diagrams with coloured legs are given on the spaces of graphs
with named legs. The disjoint union of two diagrams, every leg keeping its colour, is bilinear on
the classes.

## Main definitions

* `DiagramSpace.lift`: linear maps out of the space from maps on the spaces with named legs.
* `DiagramSpace.mulHom`: the disjoint union.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u w

namespace DiagramSpace

/-- The colour of a leg of a diagram without skeleton. -/
def colour {C : Type} (D : ListedDiagram (Empty ⊕ C)) (l : D.L) : C :=
  Sum.elim Empty.elim id (Classical.choose (D.legs_cover l))

theorem mem_legs_colour {C : Type} (D : ListedDiagram (Empty ⊕ C)) (l : D.L) :
    l ∈ D.legs (Sum.inr (colour D l)) := by
  unfold colour
  generalize hs : Classical.choose (D.legs_cover l) = s
  have h : l ∈ D.legs s := hs ▸ Classical.choose_spec (D.legs_cover l)
  rcases s with e | c
  · exact e.elim
  · exact h

theorem colour_eq_of_mem {C : Type} {D : ListedDiagram (Empty ⊕ C)} {l : D.L} {c : C}
    (h : l ∈ D.legs (Sum.inr c)) : colour D l = c := by
  by_contra hne
  exact D.legs_disjoint _ _ (fun e => hne (Sum.inr_injective e)) (mem_legs_colour D l) h

theorem colour_ofColoured {C V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) : colour (ofColoured G col) = col :=
  funext fun l => ((mem_ofColoured_legs G col l _).mp (mem_legs_colour (ofColoured G col) l)).symm

variable {k : Type u} [CommRing k] {C : Type}

/-- Renamed vertices and legs, with the colours carried along, give the same class. -/
theorem of_map {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (f : V ≃ W) (g : L ≃ M) (col : L → C) (col' : M → C)
    (h : ∀ l, col' (g l) = col l) :
    of k (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) col' =
      of k G col := by
  classical
  refine BasedSpace.of_iso ⟨f, g, rfl, fun x => x.elim, fun c => ?_⟩
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun a => ?_
  · exact (ofColoured _ col').legs_nodup _
  · exact ((ofColoured G col).legs_nodup _).map g.injective
  · obtain ⟨l, rfl⟩ := g.surjective a
    refine (mem_ofColoured_legs _ col' _ c).trans
      (Iff.trans ?_ (List.mem_map_of_injective g.injective).symm)
    exact (iff_of_eq (congrArg (· = c) (h l))).trans (mem_ofColoured_legs G col l c).symm

/-- AS: exchanging two half-edges at a vertex changes the sign of the class. -/
theorem of_swap_slots {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L) (col : L → C) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    of k (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col = - of k G col := by
  rw [of_eq, of_eq]
  exact BasedSpace.of_swapSlots (ofColoured G col) v hij

/-- IHX for an edge that joins slot `0` of `v` to slot `0` of another vertex `w`. -/
theorem of_ihx {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L) (col : L → C) {v w : V} (hvw : v ≠ w)
    (h : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k G col = of k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col
      + of k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col := by
  rw [of_eq, of_eq, of_eq]
  exact BasedSpace.of_ihx_add (ofColoured G col) hvw h

variable (k)

/-- The map from the space of graphs with legs named by `L` to `A(C)` that gives the leg `l` the
colour `col l`. -/
def ofSpace {L : Type} [Fintype L] [DecidableEq L] (col : L → C) :
    Space k L →ₗ[k] DiagramSpace k C :=
  Space.lift (fun _ G => of k G col)
    (fun _ G f => of_map G f (Equiv.refl L) col col fun _ => rfl)
    (fun _ G v _ _ hij => of_swap_slots G col v hij)
    (fun _ G _ _ hvw h => of_ihx G col hvw h)

variable {k}

@[simp]
theorem ofSpace_of {L : Type} [Fintype L] [DecidableEq L] (col : L → C) (n : ℕ)
    (G : Diagram (Fin n) L) : ofSpace k col (Space.of k n G) = of k G col :=
  Space.lift_of _ _ _ _ n G

theorem ofSpace_cls {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (col : L → C)
    (G : Diagram V L) : ofSpace k col (G.cls k) = of k G col := by
  rw [Diagram.cls, ofSpace_of]
  exact of_map G (Fintype.equivFin V) (Equiv.refl L) col col fun _ => rfl

theorem ofSpace_relabelLegs {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (e : L ≃ M) (col : M → C) (x : Space k L) :
    ofSpace k col (Space.relabelLegs k e x) = ofSpace k (col ∘ e) x := by
  refine LinearMap.congr_fun (?_ : (ofSpace k col).comp (Space.relabelLegs k e) =
    ofSpace k (col ∘ e)) x
  refine Space.hom_ext fun n G => ?_
  rw [LinearMap.comp_apply, Space.relabelLegs_of, ofSpace_of, ofSpace_of]
  exact of_map G (Equiv.refl (Fin n)) e (col ∘ e) col fun _ => rfl

/-- The class of a diagram is that of its graph with the colours of its legs. -/
theorem basedOf_eq (D : ListedDiagram (Empty ⊕ C)) :
    (BasedSpace.of k _ C D : DiagramSpace k C) = of k D.graph (colour D) := by
  rw [of_eq]
  refine (BasedSpace.of_iso (D := D) (E := ofColoured D.graph (colour D))
    ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => Empty.elim x, fun c => ?_⟩).symm
  · exact (Diagram.map_refl D.graph).symm.trans (congrArg (fun e => D.graph.map e) (by
      ext a; rcases a with ⟨v, i⟩ | l <;> rfl))
  · refine (List.perm_ext_iff_of_nodup ((ofColoured _ _).legs_nodup _)
      ((D.legs_nodup _).map (Equiv.injective _))).mpr fun l => ?_
    refine (mem_ofColoured_legs D.graph (colour D) l c).trans
      ⟨fun h => List.mem_map.mpr ⟨l, h ▸ mem_legs_colour D l, rfl⟩, fun h => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact colour_eq_of_mem ha

/-- Two linear maps out of `A(C)` that agree on the classes of the coloured graphs are equal. -/
theorem hom_ext {M : Type w} [AddCommGroup M] [Module k M] {f g : DiagramSpace k C →ₗ[k] M}
    (h : ∀ (n : ℕ) (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin n) L) (col : L → C),
      f (of k G col) = g (of k G col)) : f = g := by
  refine BasedSpace.hom_ext fun D => ?_
  rw [show BasedSpace.of k _ C D = (of k D.graph (colour D) : DiagramSpace k C) from basedOf_eq D,
    ← of_map D.graph (Fintype.equivFin D.V) (Equiv.refl D.L) (colour D) (colour D) fun _ => rfl]
  exact h _ _ _ _

section lift

variable {M : Type w} [AddCommGroup M] [Module k M]

/-- A linear map carries the IHX relation in the form of a sum to the form with a difference. -/
theorem map_eq_sub_of_ihx {N : Type*} [AddCommGroup N] [Module k N] (f : N →ₗ[k] M)
    {a b c h x : N} (he : a = b + c) (hh : h = c) (hx : x = -b) : f a = f h - f x := by
  rw [he, hh, hx, map_add, map_neg, sub_neg_eq_add, add_comm]

/-- A linear map out of `A(C)` is given by linear maps on the spaces of graphs with named legs,
one for each colouring of the names, compatible with renaming the legs. -/
def lift (F : ∀ (L : Type) [Fintype L] [DecidableEq L], (L → C) → Space k L →ₗ[k] M)
    (hF : ∀ (L L' : Type) [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
      (e : L ≃ L') (col : L' → C) (x : Space k L),
      F L' col (Space.relabelLegs k e x) = F L (col ∘ e) x) :
    DiagramSpace k C →ₗ[k] M :=
  BasedSpace.lift k (Empty.elim : Empty → Bool) C (fun D => F D.L (colour D) (D.graph.cls k))
    (fun D E h => by
      obtain ⟨f, g, hG, -, hl⟩ := h
      have hc : colour E ∘ g = colour D := funext fun l => colour_eq_of_mem
        ((hl _).mem_iff.mpr (List.mem_map.mpr ⟨l, mem_legs_colour D l, rfl⟩))
      have hcls : E.graph.cls k = Space.relabelLegs k g (D.graph.cls k) := by
        rw [Space.relabelLegs_cls, ← Diagram.cls_relabel (D.graph.relabelLegs g) f, hG]
        unfold Diagram.relabelLegs Diagram.relabel
        rw [Diagram.map_map]
        congr 2
        ext a; rcases a with ⟨v, i⟩ | l <;> rfl
      rw [hcls, hF, hc])
    (fun D v i j hij => by
      rw [← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
      rfl)
    (fun D v w hvw h => by
      refine map_eq_sub_of_ihx (F D.L (colour D)) (Diagram.cls_ihx D.graph hvw h) ?_
        (Diagram.cls_swap_slots (D.graph.conj _) w (by decide))
      refine (Diagram.cls_swap_slots (((D.graph.conj (Equiv.swap (Sum.inl (v, 2))
        (Sum.inl (w, 2)))).conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))))) w
        (i := 1) (j := 2) (by decide)).trans ?_
      rw [Diagram.cls_swap_slots _ v (by decide), neg_neg])
    (fun _ x => Empty.elim x)

@[simp]
theorem lift_of (F : ∀ (L : Type) [Fintype L] [DecidableEq L], (L → C) → Space k L →ₗ[k] M) (hF)
    {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (G : Diagram V L) (col : L → C) :
    lift F hF (of k G col) = F L col (G.cls k) := by
  classical
  rw [of_eq]
  exact (BasedSpace.lift_of _ _ _ _ _ (ofColoured G col)).trans
    (congrArg (fun c => F L c (G.cls k)) (colour_ofColoured G col))

end lift

/-! ### The product by disjoint union -/

theorem sum_relabelLegs_left {V W L L' M : Type} (G : Diagram V L) (H : Diagram W M) (e : L ≃ L') :
    (G.relabelLegs e).sum H = (G.sum H).map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl (V ⊕ W)) (Equiv.refl (Fin 3)))
      (Equiv.sumCongr e (Equiv.refl M))) := by
  have h := Diagram.sum_map G H (Diagram.legEquiv V e) (Equiv.refl (HalfEdge W M))
  rw [Diagram.map_refl] at h
  refine h.trans (congrArg (fun f => (G.sum H).map f) ?_)
  ext a; rcases a with ⟨v | v, i⟩ | l | l <;> rfl

theorem sum_relabelLegs_right {V W L M M' : Type} (G : Diagram V L) (H : Diagram W M) (e : M ≃ M') :
    G.sum (H.relabelLegs e) = (G.sum H).map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl (V ⊕ W)) (Equiv.refl (Fin 3)))
      (Equiv.sumCongr (Equiv.refl L) e)) := by
  have h := Diagram.sum_map G H (Equiv.refl (HalfEdge V L)) (Diagram.legEquiv W e)
  rw [Diagram.map_refl] at h
  refine h.trans (congrArg (fun f => (G.sum H).map f) ?_)
  ext a; rcases a with ⟨v | v, i⟩ | l | l <;> rfl

variable (k C)

/-- The disjoint union of Jacobi diagrams with coloured legs, as a bilinear map on `A(C)`: the
product of two diagrams consists of both, every leg keeping its colour.

See more: chm-functorial-lmo-invariant p.15
Convention: stated before completion, over any commutative ring. -/
def mulHom : DiagramSpace k C →ₗ[k] DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  lift
    (fun L _ _ col => (lift
      (fun M _ _ col' => ((Space.union k).compr₂ (ofSpace k (Sum.elim col col'))).flip)
      (fun M M' _ _ _ _ e col' y => LinearMap.ext fun x => by
        induction y using Space.induction_on with
        | h0 => simp
        | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
        | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
        | hof n H =>
          induction x using Space.induction_on with
          | h0 => simp
          | hadd x x' hx hx' => simp only [map_add, hx, hx']
          | hsmul r x hx => simp only [map_smul, hx]
          | hof m G =>
            simp only [Space.relabelLegs_of, LinearMap.flip_apply, LinearMap.compr₂_apply,
              Space.union_of_of, ofSpace_cls]
            refine Eq.trans (congrArg (fun D => of k D _) (sum_relabelLegs_right G H e))
              (of_map (G.sum H) (Equiv.refl _) (Equiv.sumCongr (Equiv.refl L) e) _ _ ?_)
            rintro (l | l) <;> rfl)).flip)
    (fun L L' _ _ _ _ e col x => hom_ext fun n M _ _ H col' => by
      induction x using Space.induction_on with
      | h0 => simp
      | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
      | hof m G =>
        simp only [Space.relabelLegs_of, LinearMap.flip_apply, lift_of, LinearMap.compr₂_apply,
          Diagram.cls_fin, Space.union_of_of, ofSpace_cls]
        refine Eq.trans (congrArg (fun D => of k D _) (sum_relabelLegs_left G H e))
          (of_map (G.sum H) (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl M)) _ _ ?_)
        rintro (l | l) <;> rfl)

end DiagramSpace

end FiniteTypeFoundations

end
