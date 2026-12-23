import Canon.Lemmas.Checks.FunctorSpace.SourceGluing
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.Links3.HomotopyCoherent.VogtTheorem

/-!
# Coherent transformations are the morphisms of a localisation

Let `C` be a full category of diagrams of Kan complexes that is closed under levelwise weak homotopy
equivalences.  In the category obtained from `C` by inverting the levelwise weak homotopy
equivalences the morphisms from `a` to `b` are the path components of the simplicial set of homotopy
coherent natural transformations from `a` to `b`.

## Main definitions and results

* `Checks.DiagramLocalization.IsReplete U`: the closure.
* `Checks.DiagramLocalization.exists_equiv`: the bijection, natural in `a`.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Checks.FunctorSpace (transformations)
open Published3.VogtTheorem (action cylinderEnd cylinderEnd_action levelwise precomp_comp_unit
  precomp_transpose)

namespace Checks.DiagramLocalization

variable {D : Type} [SmallCategory D] {C : Type w} [Category.{v} C]

/-- A category of diagrams of Kan complexes is replete when it contains, up to isomorphism, every
diagram of Kan complexes with a levelwise weak homotopy equivalence from one of its diagrams. -/
structure IsReplete (U : C ⥤ D ⥤ SSet.{u}) : Prop where
  kanComplex (c : C) (d : D) : SSet.KanComplex ((U.obj c).obj d)
  exists_iso {c : C} {Z : D ⥤ SSet.{u}} (f : U.obj c ⟶ Z) (hZ : ∀ d, SSet.KanComplex (Z.obj d))
    (hf : ∀ d, IsWeakEquivalence (f.app d)) : ∃ c' : C, Nonempty (U.obj c' ≅ Z)

variable {U : C ⥤ D ⥤ SSet.{u}} [U.Full] [U.Faithful] (hU : IsReplete U) {C' : Type*} [Category* C']
  (L : C ⥤ C') [L.IsLocalization ((levelwise D).inverseImage U)]

include hU

/-- The ends of a homotopy have one class. -/
theorem map_eq_of_homotopy {a z : C} (f : Fin 2 → (a ⟶ z))
    (H : U.obj a ⋙ tensorRight Δ[1] ⟶ U.obj z)
    (hf : ∀ i, cylinderEnd (U.obj a) (SSet.stdSimplex.obj₀Equiv.symm i) ≫ H = U.map (f i)) :
    L.map (f 0) = L.map (f 1) := by
  let c : U.obj z ⟶ U.obj z ⋙ ihom Δ[1] :=
    { app := fun k => pathSpace.const ((U.obj z).obj k)
      naturality := fun _ _ φ => (pathSpace.const_map ((U.obj z).map φ)).symm }
  have hc : ∀ k, IsWeakEquivalence (c.app k) := fun k => isWeakEquivalence_pathSpace_const _
  obtain ⟨p, ⟨j⟩⟩ := hU.exists_iso c (fun k => by
    have := hU.kanComplex z k
    exact kanComplex_pathSpace _) hc
  let ev : Fin 2 → (U.obj z ⋙ ihom Δ[1] ⟶ U.obj z) := fun i =>
    { app := fun k => pathSpace.ev ((U.obj z).obj k) i
      naturality := fun _ _ φ => pathSpace.map_ev ((U.obj z).map φ) i }
  let path : U.obj a ⟶ U.obj z ⋙ ihom Δ[1] :=
    { app := fun k => MonoidalClosed.curry ((β_ _ _).hom ≫ H.app k)
      naturality := fun k k' φ => by
        refine Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
          (Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _))
        refine congrArg MonoidalClosed.curry ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (BraidedCategory.braiding_naturality_right _ _)).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (H.naturality φ)).trans (Category.assoc _ _ _).symm)))) }
  have hpath : ∀ i, path ≫ ev i = U.map (f i) := fun i => NatTrans.ext (funext fun k => by
    refine (pathSpace.comp_ev _ _).trans ((congrArg (_ ≫ ·)
      (MonoidalClosed.uncurry_curry _)).trans ?_)
    refine Eq.trans ?_ (congrArg (fun t => t.app k) (hf i))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H.app k) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl, cylinderEnd])
  have hs : ∀ i, U.preimage (c ≫ j.inv) ≫ U.preimage (j.hom ≫ ev i) = 𝟙 z := fun i =>
    U.map_injective (by
      rw [U.map_comp, U.map_preimage, U.map_preimage, U.map_id, Category.assoc,
        j.inv_hom_id_assoc]
      exact NatTrans.ext (funext fun k => pathSpace.const_ev _ i))
  have ht : ∀ i, U.preimage (path ≫ j.inv) ≫ U.preimage (j.hom ≫ ev i) = f i := fun i =>
    U.map_injective (by
      rw [U.map_comp, U.map_preimage, U.map_preimage, Category.assoc, j.inv_hom_id_assoc, hpath])
  have : IsIso (L.map (U.preimage (c ≫ j.inv))) :=
    Localization.inverts L ((levelwise D).inverseImage U) _ fun k => by
      rw [U.map_preimage]
      exact (hc k).comp (isWeakEquivalence_of_isIso (j.inv.app k))
  rw [← ht 0, ← ht 1, L.map_comp, L.map_comp]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_epi (L.map (U.preimage (c ≫ j.inv))), ← L.map_comp, ← L.map_comp, hs, hs]

/-- Coherent transformations joined by an edge have transposes of one class. -/
theorem map_transpose_eq {a b b' : C} (i : U.obj b' ≅ cobar (U.obj b))
    {Z Z' : coherentNat (U.obj a) (U.obj b) _⦋0⦌} (e : SSet.Edge Z Z') :
    L.map (U.preimage (cobar.transpose Z ≫ i.inv)) =
      L.map (U.preimage (cobar.transpose Z' ≫ i.inv)) := by
  let m : Δ[1] ⟶ coherentNat (U.obj a) (U.obj b) := SSet.yonedaEquiv.symm e.edge
  have hm (k : Fin 2) {j : Fin 2} (hkj : SSet.stdSimplex.{u}.δ j =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) :
      m.app _ (SSet.stdSimplex.obj₀Equiv.symm k) =
        (coherentNat (U.obj a) (U.obj b)).δ j e.edge :=
    SSet.yonedaEquiv.symm.injective (by
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hkj, SSet.const_comp]
      exact SSet.yonedaEquiv_symm_zero _)
  refine map_eq_of_homotopy hU L ![U.preimage (cobar.transpose Z ≫ i.inv),
    U.preimage (cobar.transpose Z' ≫ i.inv)] (Functor.whiskerLeft (U.obj a)
      ((tensoringRight SSet.{u}).map m) ≫ action (U.obj a) (U.obj b) ≫ i.inv)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  all_goals
    refine Eq.trans ?_ (U.map_preimage _).symm
    rw [← Category.assoc, ← Category.assoc, Category.assoc (cylinderEnd _ _)]
    refine congrArg (· ≫ i.inv) ((cylinderEnd_action m _).trans (congrArg cobar.transpose ?_))
  · exact (hm 0 SSet.stdSimplex.δ_one_eq_const).trans e.src_eq
  · exact (hm 1 SSet.stdSimplex.δ_zero_eq_const).trans e.tgt_eq

/-- **Coherent transformations are the morphisms of a localisation.** A natural transformation goes
to its own component, and composition with one in front is restriction. -/
theorem exists_equiv (b : C) :
    ∃ e : ∀ a, (L.obj a ⟶ L.obj b) ≃ SSet.π₀ (coherentNat (U.obj a) (U.obj b)),
      (∀ {a : C} (f : a ⟶ b),
        e a (L.map f) = SSet.π₀.mk (coherentNat.ofNatTrans (U.map f))) ∧
        ∀ {a a' : C} (g : a ⟶ a') (m : L.obj a' ⟶ L.obj b),
          e a (L.map g ≫ m) = SSet.mapπ₀ (coherentNat.precomp (U.map g) (U.obj b)) (e a' m) := by
  have hη := cobar.isWeakEquivalence_unit_app (U.obj b)
  obtain ⟨b', ⟨i⟩⟩ := hU.exists_iso (cobar.unit (U.obj b))
    (fun _ => coherentNat.kanComplex_of_kanComplex (hU.kanComplex b)) hη
  have hz {a : C} (f : a ⟶ b') (g : U.obj a ⟶ cobar (U.obj b)) (h : U.map f ≫ i.hom = g) :
      (coherentNat.precomp (U.map f) (U.obj b)).app _ ((coherentNat.precomp i.hom (U.obj b)).app _
        (cobar.evaluation (U.obj b))) =
          (coherentNat.precomp g (U.obj b)).app _ (cobar.evaluation (U.obj b)) := by
    rw [← h, coherentNat.precomp_comp]
    rfl
  have hT {a : C} (f : a ⟶ b') : U.preimage (cobar.transpose ((coherentNat.precomp (U.map f)
      (U.obj b)).app _ ((coherentNat.precomp i.hom (U.obj b)).app _
        (cobar.evaluation (U.obj b)))) ≫ i.inv) = f := U.map_injective (by
    rw [U.map_preimage, cobar.transpose_precomp, cobar.transpose_precomp,
      cobar.transpose_evaluation, Category.comp_id, Category.assoc, i.hom_inv_id,
      Category.comp_id])
  obtain ⟨e, he, he'⟩ := LocalizedHom.exists_equiv L ((levelwise D).inverseImage U)
    (P := U.op ⋙ transformations (U.obj b) ⋙ SSet.π₀Functor) (fun _ _ f hf =>
      (isIso_iff_bijective _).2 (HigherFusion.coherentNat.isWeakEquivalence_precomp (U.map f.unop)
        hf (hU.kanComplex b)).bijective_mapπ₀)
    (U.preimage (cobar.unit (U.obj b) ≫ i.inv))
    (fun d => by
      rw [U.map_preimage]
      exact (hη d).comp (isWeakEquivalence_of_isIso (i.inv.app d)))
    (SSet.π₀.mk ((coherentNat.precomp i.hom (U.obj b)).app _ (cobar.evaluation (U.obj b))))
    (fun {a} x => by
      obtain ⟨Z, rfl⟩ := x.mk_surjective
      refine ⟨U.preimage (cobar.transpose Z ≫ i.inv), congrArg SSet.π₀.mk
        ((hz (U.preimage (cobar.transpose Z ≫ i.inv)) _ ?_).trans (precomp_transpose Z))⟩
      rw [U.map_preimage, Category.assoc, i.inv_hom_id, Category.comp_id])
    (fun {a} f g hfg => by
      have h := congrArg (SSet.π₀.lift (fun Z => L.map (U.preimage (cobar.transpose Z ≫ i.inv)))
        fun _ _ e => map_transpose_eq hU L i e) hfg
      exact (congrArg L.map (hT f)).symm.trans (Eq.trans h (congrArg L.map (hT g))))
  refine ⟨e, fun {a} f => (he f).trans (congrArg SSet.π₀.mk
    ((hz (f ≫ U.preimage (cobar.unit (U.obj b) ≫ i.inv)) _ ?_).trans
      (precomp_comp_unit (U.map f)))), fun g m => he' g m⟩
  rw [U.map_comp, U.map_preimage, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]

end Checks.DiagramLocalization
