/-
Planar algebras on classes of morphisms of the cobordism categories.
-/
import Canon.Lemmas.BarNatan.PlanarOperationAssoc
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.WiringAlgebra
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Planar algebras on classes of morphisms of `Cob³/l`

A planar arc diagram acts on the morphisms of the categories `Cob3l k` by placing them into its
holes (`BarNatan.ArcDiagram.coblMap`).  A smoothing is recorded by its arcs and by a set of
loops, and the loops of the result of an operation are named by the diagram, so the laws of a
planar algebra hold for these operations only up to isomorphisms of `Cob3 k` at the two ends of
a morphism.  This file proves the laws in that form and derives from them a planar algebra on
the classes of morphisms under any equivalence relations that contain these isomorphisms and
are respected by the operations.

## Main results

* `BarNatan.Cob3l.exists_iso_coblMap`: isomorphisms of `Cob3` placed into the holes of a diagram
  give isomorphisms of `Cob3` between the results.
* `BarNatan.Cob3l.exists_iso_coblMap_radial`: the unit law.
* `BarNatan.Cob3l.exists_iso_coblMap_subst`, `BarNatan.Cob3l.exists_iso_coblMap_reindex`:
  associativity, and the renaming of holes.
* `BarNatan.Cob3l.quotientWiringAlgebra`, `BarNatan.Cob3l.quotientWiringAlgebra_op`: the
  operations of the planar wiring diagrams on the classes of morphisms.
* `BarNatan.Cob3l.endIso_equivalence`: being carried one to the other by isomorphisms of
  `Cob3 k` at the two ends is an equivalence relation on the morphisms of `Cob3l k`.
-/

open CategoryTheory

namespace BarNatan

namespace Cob3l

variable {k : ℕ}

section Operation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- Isomorphisms of `Cob3` between the ends of the morphisms `f i` and `g i`, which carry `f i`
to `g i` for every hole `i`, give, placed into the holes of a planar arc diagram, isomorphisms
of `Cob3` that carry the morphism obtained from the `f i` to the morphism obtained from the
`g i`. -/
theorem exists_iso_coblMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y X' Y' : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, X' i ⟶ Y' i)
    (a : ∀ i, Cob3.of (X i).smoothing ≅ Cob3.of (X' i).smoothing)
    (b : ∀ i, Cob3.of (Y i).smoothing ≅ Cob3.of (Y' i).smoothing)
    (h : ∀ i, f i ≫ Cob3l.homMk (Cob3.cob (b i).hom) =
      Cob3l.homMk (Cob3.cob (a i).hom) ≫ g i) :
    ∃ (a' : Cob3.of (D.smoothing fun i => (X i).smoothing) ≅
        Cob3.of (D.smoothing fun i => (X' i).smoothing))
      (b' : Cob3.of (D.smoothing fun i => (Y i).smoothing) ≅
        Cob3.of (D.smoothing fun i => (Y' i).smoothing)),
      D.coblMap hD f ≫ Cob3l.homMk (Cob3.cob b'.hom) =
        Cob3l.homMk (Cob3.cob a'.hom) ≫ D.coblMap hD g := by
  let A : (fun i => Cob3.of (X i).smoothing : ∀ i, Cob3 (ks i)) ≅
      fun i => Cob3.of (X' i).smoothing :=
    ⟨fun i => (a i).hom, fun i => (a i).inv, funext fun i => (a i).hom_inv_id,
      funext fun i => (a i).inv_hom_id⟩
  let B : (fun i => Cob3.of (Y i).smoothing : ∀ i, Cob3 (ks i)) ≅
      fun i => Cob3.of (Y' i).smoothing :=
    ⟨fun i => (b i).hom, fun i => (b i).inv, funext fun i => (b i).hom_inv_id,
      funext fun i => (b i).inv_hom_id⟩
  refine ⟨(D.cob hD).mapIso A, (D.cob hD).mapIso B, ?_⟩
  have hA : Cob3l.homMk (D.map fun i => Cob3.cob (a i).hom) =
      D.coblMap hD (X := fun i => Cob3l.of (X i).smoothing)
        (Y := fun i => Cob3l.of (X' i).smoothing) fun i => Cob3l.homMk (Cob3.cob (a i).hom) :=
    (D.coblOp_map hD fun i => Cob3.cob (a i).hom).symm
  have hB : Cob3l.homMk (D.map fun i => Cob3.cob (b i).hom) =
      D.coblMap hD (X := fun i => Cob3l.of (Y i).smoothing)
        (Y := fun i => Cob3l.of (Y' i).smoothing) fun i => Cob3l.homMk (Cob3.cob (b i).hom) :=
    (D.coblOp_map hD fun i => Cob3.cob (b i).hom).symm
  exact (congrArg (D.coblMap hD f ≫ ·) hB).trans
    ((D.coblMap_comp hD f fun i => Cob3l.homMk (Cob3.cob (b i).hom)).symm.trans
      ((congrArg (D.coblMap hD (X := X) (Y := fun i => Cob3l.of (Y' i).smoothing)) (funext h)).trans
        ((D.coblMap_comp hD (fun i => Cob3l.homMk (Cob3.cob (a i).hom)) g).trans
          (congrArg (· ≫ D.coblMap hD g) hA.symm))))

end Operation

/-- A family of morphisms indexed by a single hole is changed in that hole. -/
theorem update_const_fin_one {X Y : Cob3l k} (f g : X ⟶ Y) :
    Function.update (fun _ : Fin 1 => f) 0 g = fun _ => g :=
  funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Function.update_self ..

/-- **The radial diagram acts as the identity on the morphisms of `Cob³/l`**, up to isomorphisms
of the ends: a morphism placed into the hole of the radial diagram is the same morphism, with
the loops of its source and of its target named anew. -/
theorem exists_iso_coblMap_radial (h : (ArcDiagram.radial k).IsDrawable) {X Y : Cob3l k}
    (f : X ⟶ Y) :
    ∃ (a : Cob3.of ((ArcDiagram.radial k).smoothing fun _ => X.smoothing) ≅ Cob3.of X.smoothing)
      (b : Cob3.of ((ArcDiagram.radial k).smoothing fun _ => Y.smoothing) ≅ Cob3.of Y.smoothing),
      (ArcDiagram.radial k).coblMap h (fun _ => f) ≫ Cob3l.homMk (Cob3.cob b.hom) =
        Cob3l.homMk (Cob3.cob a.hom) ≫ f := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := ArcDiagram.exists_radial_map_iso k
  have hadd := (ArcDiagram.radial k).isSlotAdditive_coblOp h
  refine ⟨⟨Cob3.homMk (ρ X.smoothing), Cob3.homMk (ρ' X.smoothing), h1 _, h2 _⟩,
    ⟨Cob3.homMk (ρ Y.smoothing), Cob3.homMk (ρ' Y.smoothing), h1 _, h2 _⟩, ?_⟩
  change (ArcDiagram.radial k).coblMap h (fun _ => f) ≫ Cob3l.homMk (ρ Y.smoothing) =
    Cob3l.homMk (ρ X.smoothing) ≫ f
  refine Cob3l.hom_induction_obj
    (P := fun f : X ⟶ Y => (ArcDiagram.radial k).coblMap h (fun _ => f) ≫
      Cob3l.homMk (ρ Y.smoothing) = Cob3l.homMk (ρ X.smoothing) ≫ f) ?_ ?_ ?_ ?_ f
  · have h0 := hadd.map_update_zero (X := fun _ => X) (Y := fun _ => Y) (fun _ => 0) 0
    rw [update_const_fin_one] at h0
    exact (congrArg (· ≫ Cob3l.homMk (ρ Y.smoothing)) h0).trans
      (Limits.zero_comp.trans Limits.comp_zero.symm)
  · intro C
    have hC := (ArcDiagram.radial k).coblOp_map h (P := fun _ => X.smoothing)
      (P' := fun _ => Y.smoothing) fun _ => C
    exact (congrArg (· ≫ Cob3l.homMk (ρ Y.smoothing)) hC).trans
      ((Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (hn _ _ C).symm).trans
        (Cob3l.homMk_comp _ _).symm))
  · intro g₁ g₂ hg₁ hg₂
    have hs := hadd (fun _ => X) (fun _ => Y) (fun _ => g₁) 0 g₁ g₂
    rw [update_const_fin_one, update_const_fin_one, update_const_fin_one] at hs
    exact (congrArg (· ≫ Cob3l.homMk (ρ Y.smoothing)) hs).trans
      ((Preadditive.add_comp _ _ _ _ _ _).trans ((congrArg₂ (· + ·) hg₁ hg₂).trans
        (Preadditive.comp_add _ _ _ _ _ _).symm))
  · intro g hg
    have hs := hadd.map_update_neg (X := fun _ => X) (Y := fun _ => Y) (fun _ => g) 0 g
    rw [update_const_fin_one, update_const_fin_one] at hs
    exact (congrArg (· ≫ Cob3l.homMk (ρ Y.smoothing)) hs).trans
      ((Preadditive.neg_comp _ _).trans ((congrArg (-·) hg).trans (Preadditive.comp_neg _ _).symm))

section Subst

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- **The operations of planar arc diagrams on the morphisms of `Cob³/l` are associative**, up
to isomorphisms of the ends: placing morphisms into the holes of planar arc diagrams `E i` and
the results into the holes of a planar arc diagram `D` gives the same morphism as placing them
into the holes of the substituted diagram. -/
theorem exists_iso_coblMap_subst (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : (D.subst E).IsDrawable) {X Y : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)}
    (f : ∀ x, X x ⟶ Y x) :
    ∃ (a : Cob3.of (D.smoothing fun i => (E i).smoothing fun j => (X ⟨i, j⟩).smoothing) ≅
        Cob3.of ((D.subst E).smoothing fun x => (X x).smoothing))
      (b : Cob3.of (D.smoothing fun i => (E i).smoothing fun j => (Y ⟨i, j⟩).smoothing) ≅
        Cob3.of ((D.subst E).smoothing fun x => (Y x).smoothing)),
      (D.coblMap hD fun i => (E i).coblMap (hE i) fun j => f ⟨i, j⟩) ≫
          Cob3l.homMk (Cob3.cob b.hom) =
        Cob3l.homMk (Cob3.cob a.hom) ≫ (D.subst E).coblMap h f := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := D.exists_subst_map_iso E hD hE
  refine ⟨⟨Cob3.homMk (ρ fun x => (X x).smoothing), Cob3.homMk (ρ' fun x => (X x).smoothing),
      h1 _, h2 _⟩,
    ⟨Cob3.homMk (ρ fun x => (Y x).smoothing), Cob3.homMk (ρ' fun x => (Y x).smoothing),
      h1 _, h2 _⟩, ?_⟩
  refine Cob3l.naturality_of_homMk (G := D.coblNested hD E hE) (G' := (D.subst E).coblOp h)
    (D.isSlotAdditive_coblNested hD E hE) ((D.subst E).isSlotAdditive_coblOp h)
    (fun X => Cob3l.homMk (ρ fun x => (X x).smoothing)) (fun P P' C => ?_) f
  have hE' : (fun i => ((E i).coblOp (hE i)).map (X := fun j => Cob3l.of (P ⟨i, j⟩))
      (Y := fun j => Cob3l.of (P' ⟨i, j⟩)) fun j => Cob3l.homMk (C ⟨i, j⟩)) =
      fun i => Cob3l.homMk ((E i).map fun j => C ⟨i, j⟩) :=
    funext fun i => (E i).coblOp_map (hE i) fun j => C ⟨i, j⟩
  have e₁ : (D.coblNested hD E hE).map (X := fun x => Cob3l.of (P x))
      (Y := fun x => Cob3l.of (P' x)) (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩) :=
    (congrArg ((D.coblOp hD).map
      (X := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P ⟨i, j⟩))
      (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P' ⟨i, j⟩))) hE').trans
      (D.coblOp_map hD _)
  have e₂ : ((D.subst E).coblOp h).map (X := fun x => Cob3l.of (P x))
      (Y := fun x => Cob3l.of (P' x)) (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk ((D.subst E).map C) := (D.subst E).coblOp_map h C
  exact (congrArg (· ≫ Cob3l.homMk (ρ P')) e₁).trans ((Cob3l.homMk_comp _ _).trans
    ((congrArg Cob3l.homMk (hn P P' C).symm).trans ((Cob3l.homMk_comp _ _).symm.trans
      (congrArg (Cob3l.homMk (ρ P) ≫ ·) e₂.symm))))

end Subst

section Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {ι' : Type} [Fintype ι']
  [DecidableEq ι']

/-- **Renaming the holes of a planar arc diagram does not change its operation on the morphisms
of `Cob³/l`**, up to isomorphisms of the ends. -/
theorem exists_iso_coblMap_reindex (e : ι ≃ ι') (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (h : (D.reindex e).IsDrawable) {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    ∃ (a : Cob3.of (D.smoothing fun i => (X i).smoothing) ≅
        Cob3.of ((D.reindex e).smoothing fun j => (X (e.symm j)).smoothing))
      (b : Cob3.of (D.smoothing fun i => (Y i).smoothing) ≅
        Cob3.of ((D.reindex e).smoothing fun j => (Y (e.symm j)).smoothing)),
      D.coblMap hD f ≫ Cob3l.homMk (Cob3.cob b.hom) =
        Cob3l.homMk (Cob3.cob a.hom) ≫ (D.reindex e).coblMap h (X := fun j => X (e.symm j))
          (Y := fun j => Y (e.symm j)) fun j => f (e.symm j) := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := ArcDiagram.exists_reindex_map_iso e D hD.smoothing_pair
  refine ⟨⟨Cob3.homMk (ρ fun i => (X i).smoothing), Cob3.homMk (ρ' fun i => (X i).smoothing),
      h1 _, h2 _⟩,
    ⟨Cob3.homMk (ρ fun i => (Y i).smoothing), Cob3.homMk (ρ' fun i => (Y i).smoothing),
      h1 _, h2 _⟩, ?_⟩
  let x : ∀ i, Cobordism (X i).smoothing (Y i).smoothing →₀ ℤ := fun i =>
    (CategoryTheory.Quotient.functor (localRel (ks i))).preimage (X := (X i).as) (Y := (Y i).as)
      (f i)
  have e₁ : D.coblMap hD f = D.mapClass x :=
    (D.mapClass_eq_coblMap hD f x fun i =>
      (CategoryTheory.Quotient.functor (localRel (ks i))).map_preimage (f i)).symm
  have e₂ : (D.reindex e).coblMap h (X := fun j => X (e.symm j)) (Y := fun j => Y (e.symm j))
      (fun j => f (e.symm j)) = (D.reindex e).mapClass fun j => x (e.symm j) :=
    ((D.reindex e).mapClass_eq_coblMap h (X := fun j => X (e.symm j))
      (Y := fun j => Y (e.symm j)) (fun j => f (e.symm j)) (fun j => x (e.symm j)) fun j =>
      (CategoryTheory.Quotient.functor (localRel (ks (e.symm j)))).map_preimage
        (f (e.symm j))).symm
  rw [e₁, e₂]
  change D.mapClass x ≫ Cob3l.homMk (ρ fun i => (Y i).smoothing) =
    Cob3l.homMk (ρ fun i => (X i).smoothing) ≫ (D.reindex e).mapClass fun j => x (e.symm j)
  unfold ArcDiagram.mapClass
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_equiv
    (Equiv.piCongrLeft' (fun i => Cobordism (X i).smoothing (Y i).smoothing) e)
    (fun c => ?_) (fun c _ => ?_)
  · rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact Equiv.forall_congr_left e (p := fun i => c i ∈ (x i).support)
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Cob3l.homMk_comp, Cob3l.homMk_comp]
    have hp : ∏ j, x (e.symm j) (Equiv.piCongrLeft' (fun i => Cobordism (X i).smoothing
        (Y i).smoothing) e c j) = ∏ i, x i (c i) :=
      Equiv.prod_comp e.symm fun i => x i (c i)
    rw [hp]
    exact congrArg (fun m => (∏ i, x i (c i)) • Cob3l.homMk m) (hn _ _ c).symm

end Reindex

section Quotient

/-- The operations of the planar wiring diagrams on classes of morphisms of `Cob³/l`.  The
morphisms of every category `Cob3l k` are taken up to an equivalence relation `r k`; these
relations hold between morphisms that differ by isomorphisms of `Cob3 k` at their two ends
(`hiso`), and the operations of the diagrams respect them (`hmap`).  A wiring diagram sends
classes of morphisms, one for every hole, to the class of the morphism obtained by placing
morphisms chosen in these classes into its holes. -/
noncomputable def quotientWiringAlgebra (r : ∀ k, Setoid (Arrow (Cob3l k)))
    (hiso : ∀ {k : ℕ} {X Y X' Y' : Cob3l k} (f : X ⟶ Y) (g : X' ⟶ Y')
      (a : Cob3.of X.smoothing ≅ Cob3.of X'.smoothing)
      (b : Cob3.of Y.smoothing ≅ Cob3.of Y'.smoothing),
      f ≫ Cob3l.homMk (Cob3.cob b.hom) = Cob3l.homMk (Cob3.cob a.hom) ≫ g →
        (r k).r (Arrow.mk f) (Arrow.mk g))
    (hmap : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
      (hD : D.IsDrawable) {X Y X' Y' : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i)
      (g : ∀ i, X' i ⟶ Y' i), (∀ i, (r (ks i)).r (Arrow.mk (f i)) (Arrow.mk (g i))) →
        (r k).r (Arrow.mk (D.coblMap hD f)) (Arrow.mk (D.coblMap hD g))) :
    WiringAlgebra fun k => Quotient (r k) where
  op {_ _ k} D hD x :=
    Quotient.mk (r k) (Arrow.mk (D.coblMap hD fun i => (Quotient.out (x i)).hom))
  op_radial k h x := by
    obtain ⟨a, b, e⟩ := exists_iso_coblMap_radial h (Quotient.out x).hom
    exact (Quotient.sound (hiso _ _ a b e)).trans (Quotient.out_eq x)
  op_subst {_ _ k} D hD _ _ E hE h x := by
    obtain ⟨a₁, b₁, e₁⟩ := exists_iso_coblMap_reindex finSigmaFinEquiv (D.subst E)
      (hD.subst hE) h fun y => (Quotient.out (x y.1 y.2)).hom
    obtain ⟨a₂, b₂, e₂⟩ := exists_iso_coblMap_subst D hD E hE (hD.subst hE)
      fun y => (Quotient.out (x y.1 y.2)).hom
    have h₃ := hmap D hD
      (fun i => (Quotient.out (Quotient.mk (r _) (Arrow.mk ((E i).coblMap (hE i)
        fun j => (Quotient.out (x i j)).hom)))).hom)
      (fun i => (E i).coblMap (hE i) fun j => (Quotient.out (x i j)).hom)
      fun i => Quotient.mk_out (s := r _) _
    exact Quotient.sound ((r k).symm ((r k).trans h₃
      ((r k).trans (hiso _ _ a₂ b₂ e₂) (hiso _ _ a₁ b₁ e₁))))

/-- The operations of the planar wiring diagrams on classes of morphisms, on the classes of
given morphisms: the class of the morphism obtained by placing these morphisms into the holes
of the diagram. -/
theorem quotientWiringAlgebra_op (r : ∀ k, Setoid (Arrow (Cob3l k)))
    (hiso : ∀ {k : ℕ} {X Y X' Y' : Cob3l k} (f : X ⟶ Y) (g : X' ⟶ Y')
      (a : Cob3.of X.smoothing ≅ Cob3.of X'.smoothing)
      (b : Cob3.of Y.smoothing ≅ Cob3.of Y'.smoothing),
      f ≫ Cob3l.homMk (Cob3.cob b.hom) = Cob3l.homMk (Cob3.cob a.hom) ≫ g →
        (r k).r (Arrow.mk f) (Arrow.mk g))
    (hmap : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
      (hD : D.IsDrawable) {X Y X' Y' : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i)
      (g : ∀ i, X' i ⟶ Y' i), (∀ i, (r (ks i)).r (Arrow.mk (f i)) (Arrow.mk (g i))) →
        (r k).r (Arrow.mk (D.coblMap hD f)) (Arrow.mk (D.coblMap hD g)))
    {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    (quotientWiringAlgebra r hiso hmap).op D hD
        (fun i => Quotient.mk (r (ks i)) (Arrow.mk (f i))) =
      Quotient.mk (r k) (Arrow.mk (D.coblMap hD f)) :=
  Quotient.sound (hmap D hD _ f fun i => Quotient.mk_out (s := r _) (Arrow.mk (f i)))

end Quotient

section EndIso

/-- The class in `Cob3l k` of an isomorphism of `Cob3 k`, followed by the class of its inverse,
is the identity. -/
theorem homMk_hom_comp_homMk_inv {O O' : Smoothing k} (a : Cob3.of O ≅ Cob3.of O') :
    Cob3l.homMk (Cob3.cob a.hom) ≫ Cob3l.homMk (Cob3.cob a.inv) = 𝟙 (Cob3l.of O) :=
  (Cob3l.homMk_comp _ _).trans ((congrArg (fun c => Cob3l.homMk (Cob3.cob c))
    a.hom_inv_id).trans (Cob3l.homMk_id O))

/-- Being carried one to the other by isomorphisms of `Cob3 k` at the two ends is an equivalence
relation on the morphisms of `Cob3l k`: `f` and `g` are related when there are isomorphisms `a`
between their sources and `b` between their targets in the category `Cob3 k`, which are
cobordisms with an inverse on both sides, such that `f` followed by the class of `b` is the class
of `a` followed by `g`. -/
theorem endIso_equivalence (k : ℕ) :
    Equivalence fun f g : Arrow (Cob3l k) =>
      ∃ (a : Cob3.of f.left.smoothing ≅ Cob3.of g.left.smoothing)
        (b : Cob3.of f.right.smoothing ≅ Cob3.of g.right.smoothing),
        f.hom ≫ Cob3l.homMk (Cob3.cob b.hom) = Cob3l.homMk (Cob3.cob a.hom) ≫ g.hom := by
  refine ⟨fun f => ⟨Iso.refl _, Iso.refl _, ?_⟩, ?_, ?_⟩
  · exact (congrArg (f.hom ≫ ·) (Cob3l.homMk_id _)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ f.hom) (Cob3l.homMk_id _).symm)))
  · rintro f g ⟨a, b, h⟩
    let A : Cob3l.of f.left.smoothing ≅ Cob3l.of g.left.smoothing :=
      ⟨_, _, homMk_hom_comp_homMk_inv a, homMk_hom_comp_homMk_inv a.symm⟩
    let B : Cob3l.of f.right.smoothing ≅ Cob3l.of g.right.smoothing :=
      ⟨_, _, homMk_hom_comp_homMk_inv b, homMk_hom_comp_homMk_inv b.symm⟩
    exact ⟨a.symm, b.symm, (Iso.comp_inv_eq B).2
      (((Iso.eq_inv_comp A).2 h.symm).trans (Category.assoc _ _ _).symm)⟩
  · rintro f g h ⟨a, b, h₁⟩ ⟨a', b', h₂⟩
    exact ⟨a ≪≫ a', b ≪≫ b',
      (congrArg (f.hom ≫ ·) (Cob3l.homMk_comp (Cob3.cob b.hom) (Cob3.cob b'.hom)).symm).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ Cob3l.homMk (Cob3.cob b'.hom)) h₁)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (Cob3l.homMk (Cob3.cob a.hom) ≫ ·) h₂).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h.hom)
                (Cob3l.homMk_comp (Cob3.cob a.hom) (Cob3.cob a'.hom)))))))⟩

end EndIso

end Cob3l

end BarNatan
