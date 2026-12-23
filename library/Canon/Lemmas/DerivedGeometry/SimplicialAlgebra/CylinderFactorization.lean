import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Tensor
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Mapping cylinders of simplicial algebras

The mapping cylinder of a map `f : A ⟶ C` of cofibrant algebras is the pushout of the end at `0`
of the tensor of `A` with the interval along `f`.  The other end is a cofibration into it, and
the collapse back to `C` is inverse to the inclusion of `C` up to a homotopy that contracts the
interval by the smaller coordinate.

## Main results

* `DerivedGeometry.SimplicialAlgebra.exists_lift_of_ends`: lifts out of the tensor with the
  interval with given ends.
* `DerivedGeometry.SimplicialAlgebra.exists_cofibration_factorization`.

Original citation: Quillen, Homotopical algebra.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Lemma 1.3.1(1);
Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; Lurie, Higher Topos Theory,
arXiv:math/0608040.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory Limits

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] {A C E B : SimplicialObject (CommAlgCat.{u} k)}

/-- The constant simplex at an end of the interval. -/
abbrev intervalEnd (j : Fin 2) (n : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj n :=
  SSet.stdSimplex.objMk (OrderHom.const _ j)

/-- An end of the tensor with the interval. -/
def endIncl (A : SimplicialObject (CommAlgCat.{u} k)) (j : Fin 2) :
    A ⟶ tensor A (Δ[1] : SSet.{u}) where
  app n := tensorι (intervalEnd j n)
  naturality _ _ θ := (tensorι_map θ (intervalEnd j _)).symm

variable (A) in
/-- The collapse of the tensor with the interval. -/
def intervalCollapse : tensor A (Δ[1] : SSet.{u}) ⟶ A where
  app n := tensorDesc fun _ => 𝟙 (A.obj n)
  naturality n n' θ := tensor_hom_ext fun a => by
    rw [← Category.assoc, tensorι_map, Category.assoc, tensorι_desc, ← Category.assoc,
      tensorι_desc, Category.comp_id, Category.id_comp]

@[reassoc]
theorem endIncl_intervalCollapse (j : Fin 2) : endIncl A j ≫ intervalCollapse A = 𝟙 A :=
  NatTrans.ext (funext fun _ => tensorι_desc _ _)

/-- A simplex of the boundary of the interval is constant. -/
theorem asOrderHom_eq_of_mem_boundary {n : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj n}
    (hs : s ∈ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).obj n) (l : Fin (n.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom s l = SSet.stdSimplex.asOrderHom s 0 := by
  by_contra h
  refine hs fun y => ?_
  have key : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
  rcases key _ _ y h with h' | h'
  · exact ⟨l, h'.symm⟩
  · exact ⟨0, h'.symm⟩

/-- Lifts out of the tensor with the interval along a trivial fibration, with given ends. -/
theorem exists_lift_of_ends (hA : isCofibrant k A) {π : E ⟶ B}
    (hπ : SSet.trivialFibrations ((underlying k).map π)) (u : Fin 2 → (A ⟶ E))
    (v : tensor A (Δ[1] : SSet.{u}) ⟶ B) (huv : ∀ j, u j ≫ π = endIncl A j ≫ v) :
    ∃ l, (∀ j, endIncl A j ≫ l = u j) ∧ l ≫ π = v := by
  let g : ((∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})) : SSet.{u}) ⟶ sHom A E :=
    { app := fun m => ↾fun s =>
        { app := fun l _ => (u (SSet.stdSimplex.asOrderHom s.1 0)).app l
          naturality := fun φ _ => (u _).naturality φ }
      naturality := fun m m' ρ => by
        ext s
        refine Functor.functorHom_ext fun l θ => ?_
        change (u (SSet.stdSimplex.asOrderHom s.1 (ρ.unop.toOrderHom 0))).app l =
          (u (SSet.stdSimplex.asOrderHom s.1 0)).app l
        rw [asOrderHom_eq_of_mem_boundary s.2] }
  obtain ⟨w, hw, hw'⟩ := exists_sHom_lift (p := π) hA (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u}))
    (fun n => hπ _ (MorphismProperty.monomorphisms.infer_property _)) (u := g)
    (v := tensorHomEquiv v) (by
      ext m s
      refine Functor.functorHom_ext fun l θ => ?_
      change (u (SSet.stdSimplex.asOrderHom s.1 0)).app l ≫ π.app l =
        tensorι ((Δ[1] : SSet.{u}).map θ s.1) ≫ v.app l
      refine (congrArg (fun t : A ⟶ B => t.app l) (huv _)).trans ?_
      refine congrArg (fun t => tensorι t ≫ v.app l) (SSet.stdSimplex.ext _ _ fun i => ?_)
      exact (asOrderHom_eq_of_mem_boundary s.2 (θ.unop.toOrderHom i)).symm)
  refine ⟨tensorHomEquiv.symm w, fun j => NatTrans.ext (funext fun n => ?_),
    tensorHomEquiv.injective (by rw [tensorHomEquiv_comp, Equiv.apply_symm_apply, hw'])⟩
  refine (tensorι_desc _ _).trans ?_
  have hj : intervalEnd j n ∈ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).obj n := fun h => by
    obtain ⟨_, h₀⟩ := h 0
    obtain ⟨_, h₁⟩ := h 1
    exact absurd ((show j = 0 from h₀).symm.trans (show j = 1 from h₁)) (by decide)
  exact Functor.HomObj.congr_app
    (ConcreteCategory.congr_hom (NatTrans.congr_app hw n) ⟨_, hj⟩) n (𝟙 n)

/-- The end of the tensor with the interval is a cofibration. -/
theorem cofibrations_endIncl (hA : isCofibrant k A) (j : Fin 2) :
    cofibrations k (endIncl A j) := by
  intro E B π hπ
  refine ⟨fun {a v} sq => ?_⟩
  obtain ⟨b, hb⟩ := hA π hπ (endIncl A (1 - j) ≫ v)
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_ends hA hπ (fun i => if i = j then a else b) v fun i => by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      exact sq.w
    · rw [if_neg h, hb, show 1 - j = i by revert h; fin_cases i <;> fin_cases j <;> decide]
  exact CommSq.HasLift.mk' ⟨l, (hl j).trans (if_pos rfl), hl'⟩

/-- **A map of cofibrant algebras is a cofibration followed by the collapse of its mapping
cylinder**, which is a homotopy equivalence. -/
theorem exists_cofibration_factorization (f : A ⟶ C) (hA : isCofibrant k A)
    (hC : isCofibrant k C) :
    ∃ (Cyl : SimplicialObject (CommAlgCat.{u} k)) (i : A ⟶ Cyl) (r : Cyl ⟶ C) (s : C ⟶ Cyl)
      (e : (sHom Cyl Cyl) _⦋1⦌), isCofibrant k Cyl ∧ cofibrations k i ∧ i ≫ r = f ∧
        s ≫ r = 𝟙 C ∧ (sHom Cyl Cyl).δ 1 e = homEquiv' Cyl Cyl (r ≫ s) ∧
          (sHom Cyl Cyl).δ 0 e = homEquiv' Cyl Cyl (𝟙 Cyl) := by
  let inl := pushout.inl (endIncl A 0) f
  let inr := pushout.inr (endIncl A 0) f
  have hpo : IsPushout (endIncl A 0) f inl inr := IsPushout.of_hasPushout _ _
  have hn := fun n : SimplexCategoryᵒᵖ => hpo.map ((evaluation _ (CommAlgCat.{u} k)).obj n)
  let r : pushout (endIncl A 0) f ⟶ C := hpo.desc (intervalCollapse A ≫ f) (𝟙 C) (by
    rw [endIncl_intervalCollapse_assoc, Category.comp_id])
  have hend : ∀ (n : SimplexCategoryᵒᵖ), tensorι (intervalEnd 0 n) ≫ inl.app n =
      f.app n ≫ inr.app n := fun n =>
    congrArg (fun t => NatTrans.app t n) hpo.w
  -- the contraction of the interval by the smaller coordinate
  let c (n : SimplexCategoryᵒᵖ) (θ : op ⦋1⦌ ⟶ n) :
      (tensor A (Δ[1] : SSet.{u})).obj n ⟶ (pushout (endIncl A 0) f).obj n :=
    tensorDesc fun a => tensorι (InfinityCat.squareMin.app n
      (a, SSet.stdSimplex.objEquiv.symm θ.unop)) ≫ inl.app n
  have hc : ∀ n θ, (endIncl A 0).app n ≫ c n θ = f.app n ≫ inr.app n := fun n θ => by
    refine (tensorι_desc _ _).trans ((congrArg (fun a => tensorι a ≫ inl.app n) ?_).trans (hend n))
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact min_eq_left (Fin.zero_le _)
  let d (n : SimplexCategoryᵒᵖ) (θ : op ⦋1⦌ ⟶ n) :
      (pushout (endIncl A 0) f).obj n ⟶ (pushout (endIncl A 0) f).obj n :=
    (hn n).desc (c n θ) (inr.app n) (hc n θ)
  let e : (sHom (pushout (endIncl A 0) f) (pushout (endIncl A 0) f)) _⦋1⦌ :=
    { app := d
      naturality := fun {n n'} φ θ => by
        change (pushout (endIncl A 0) f).map φ ≫ d n' (θ ≫ φ) =
          d n θ ≫ (pushout (endIncl A 0) f).map φ
        refine (hn n).hom_ext ?_ ?_
        · change inl.app n ≫ _ ≫ _ = inl.app n ≫ _ ≫ _
          rw [← reassoc_of% inl.naturality φ, show inl.app n' ≫ d n' (θ ≫ φ) = c n' (θ ≫ φ) from
            (hn n').inl_desc _ _ _, ← Category.assoc (inl.app n) (d n θ),
            show inl.app n ≫ d n θ = c n θ from (hn n).inl_desc _ _ _]
          refine tensor_hom_ext fun a => ?_
          rw [← Category.assoc (tensorι a), tensorι_map, Category.assoc, tensorι_desc,
            ← Category.assoc (tensorι a), tensorι_desc, Category.assoc, ← inl.naturality φ,
            ← Category.assoc (tensorι _) ((tensor A _).map φ), tensorι_map, Category.assoc]
          rfl
        · change inr.app n ≫ _ ≫ _ = inr.app n ≫ _ ≫ _
          rw [← reassoc_of% inr.naturality φ, show inr.app n' ≫ d n' (θ ≫ φ) = inr.app n' from
            (hn n').inr_desc _ _ _, ← Category.assoc (inr.app n) (d n θ),
            show inr.app n ≫ d n θ = inr.app n from (hn n).inr_desc _ _ _]
          exact inr.naturality φ }
  refine ⟨_, endIncl A 1 ≫ inl, r, inr, e,
    isCofibrant_of_cofibrations (cofibrations_of_isPushout hpo.flip (cofibrations_endIncl hA 0))
      hC, fun E B π hπ => ⟨fun {a v} sq => ?_⟩, ?_, hpo.inr_desc _ _ _, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hC π hπ (inr ≫ v)
    obtain ⟨l, hl, hl'⟩ := exists_lift_of_ends hA hπ ![f ≫ w, a] (inl ≫ v) (by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · change (f ≫ w) ≫ π = _
        rw [Category.assoc, hw, hpo.w_assoc]
      · exact sq.w.trans (Category.assoc _ _ _))
    refine CommSq.HasLift.mk' ⟨hpo.desc l w (hl 0), ?_, hpo.hom_ext ?_ ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hpo.inl_desc l w _)).trans (hl 1))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ π) (hpo.inl_desc l w _)).trans hl')
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ π) (hpo.inr_desc l w _)).trans hw)
  · rw [Category.assoc, hpo.inl_desc, endIncl_intervalCollapse_assoc]
  · refine Functor.functorHom_ext fun n θ => (hn n).hom_ext ?_ ?_
    · refine ((hn n).inl_desc _ _ _).trans (tensor_hom_ext fun a => (tensorι_desc _ a).trans ?_)
      change _ = tensorι a ≫ inl.app n ≫ r.app n ≫ inr.app n
      rw [← Category.assoc (inl.app n),
        show inl.app n ≫ r.app n = (intervalCollapse A ≫ f).app n from
          congrArg (fun t => NatTrans.app t n) (hpo.inl_desc _ _ _),
        NatTrans.comp_app, Category.assoc, ← Category.assoc (tensorι a),
        show tensorι a ≫ (intervalCollapse A).app n = 𝟙 _ from tensorι_desc _ a,
        Category.id_comp, ← hend]
      refine congrArg (fun t => tensorι t ≫ inl.app n) (SSet.stdSimplex.ext _ _ fun l => ?_)
      exact (show ∀ (x : Fin 2) (y : Fin 1), min x ((1 : Fin 2).succAbove y) = 0 by decide)
        (SSet.stdSimplex.asOrderHom a l) (θ.unop.toOrderHom l)
    · refine ((hn n).inr_desc _ _ _).trans ?_
      change _ = inr.app n ≫ r.app n ≫ inr.app n
      rw [← Category.assoc, show inr.app n ≫ r.app n = 𝟙 _ from
        congrArg (fun t => NatTrans.app t n) (hpo.inr_desc _ _ _), Category.id_comp]
  · refine Functor.functorHom_ext fun n θ => (hn n).hom_ext ?_ ?_
    · refine ((hn n).inl_desc _ _ _).trans (tensor_hom_ext fun a => (tensorι_desc _ a).trans ?_)
      refine (congrArg (fun t => tensorι t ≫ inl.app n)
        (SSet.stdSimplex.ext _ _ fun l => ?_)).trans
          (congrArg (tensorι a ≫ ·) (Category.comp_id (inl.app n)).symm)
      exact (show ∀ (x : Fin 2) (y : Fin 1), min x ((0 : Fin 2).succAbove y) = x by decide)
        (SSet.stdSimplex.asOrderHom a l) (θ.unop.toOrderHom l)
    · exact ((hn n).inr_desc _ _ _).trans (Category.comp_id (inr.app n)).symm

end DerivedGeometry.SimplicialAlgebra
