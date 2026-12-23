import Canon.Lemmas.Comodule.Comonadic
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Short exact sequences of cochain complexes of comodules as squares of sections

When the modules over each semifree algebra are presentable, a complex whose cochain complex is
zero goes to a zero object of the sections, also in the homotopy category, and a short exact
sequence of cochain complexes of comodules gives a square of sections that is both a pullback and
a pushout square, whose edges are the images of the maps.

## Main results

* `DerivedGeometry.ComoduleTuple.isZero_toSectionsHo`;
* `DerivedGeometry.ComoduleTuple.isPushoutSquare_and_isPullbackSquare_toSections`;
* `DerivedGeometry.ComoduleTuple.sectionsSquare_edges`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  DerivedGeometry.Koszul DerivedGeometry.ComoduleComplex

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace DerivedGeometry.ComoduleTuple

open TrivialTorsors

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Elements

variable {M N P : ComoduleComplex k H}

/-- The components of a map of complexes are the values of its map of complexes of vector
spaces. -/
theorem mapComponent_eq (φ : point M ⟶ point N) {f : M.toDGModule ⟶ N.toDGModule}
    (hf : ∀ x, (φ.1.1.maps (0 : Fin 1)).toFun x = f.toLinearMap (x (0 : Fin 1)).val)
    (n : ℤ) (u : M.deg n) : (mapComponent φ n u).1 = f.toLinearMap u.1 :=
  ((toFun_eq_component (φ.1.1.maps (0 : Fin 1)) (fibre_pos φ)
      fun _ => (⟨n, u.1, u.2⟩ : M.toDGModule.Homog)).symm.trans
    (hf fun _ => (⟨n, u.1, u.2⟩ : M.toDGModule.Homog)))

/-- A complex with zero cochain complex has zero carrier. -/
theorem eq_zero_of_isZero (hM : IsZero ((toCochainFunctor k H).obj (point M)))
    (x : M.toComod.carrier) : x = 0 := by
  induction x using DGModule.induction_on (M := M.toDGModule) with
  | h₀ => rfl
  | hadd u v hu hv => exact (congrArg₂ (· + ·) hu hv).trans (add_zero 0)
  | hmem n u hu =>
    obtain ⟨i, rfl⟩ : ∃ i, n = -i := ⟨-n, (neg_neg n).symm⟩
    have h := (IsZero.iff_id_eq_zero _).1
      ((HomologicalComplex.eval _ _ i).map_isZero hM)
    exact congrArg Subtype.val
      (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap h) ⟨u, hu⟩)

/-- A short exact sequence of cochain complexes of comodules is short exact in every degree. -/
theorem exact_of_shortExact (i : point M ⟶ point N) (p : point N ⟶ point P)
    {f : M.toDGModule ⟶ N.toDGModule} {g : N.toDGModule ⟶ P.toDGModule}
    (hf : ∀ x, (i.1.1.maps (0 : Fin 1)).toFun x = f.toLinearMap (x (0 : Fin 1)).val)
    (hg : ∀ x, (p.1.1.maps (0 : Fin 1)).toFun x = g.toLinearMap (x (0 : Fin 1)).val)
    (h₀ : (toCochainFunctor k H).map i ≫ (toCochainFunctor k H).map p = 0)
    (hS : (ShortComplex.mk _ _ h₀).ShortExact) :
    Function.Injective f.toLinearMap ∧ f ≫ g = 0 ∧
      (∀ n, ∀ z ∈ P.toDGModule.deg n, ∃ y ∈ N.toDGModule.deg n, g.toLinearMap y = z) ∧
      ∀ n, ∀ y ∈ N.toDGModule.deg n, g.toLinearMap y = 0 →
        ∃ x ∈ M.toDGModule.deg n, f.toLinearMap x = y := by
  classical
  have hd : ∀ j : ℤ,
      Function.Injective (mapComponent i (-j)) ∧ Function.Surjective (mapComponent p (-j)) ∧
        ∀ y, mapComponent p (-j) y = 0 → ∃ x, mapComponent i (-j) x = y := fun j => by
    have h := hS.map_of_exact (HomologicalComplex.eval _ _ j ⋙ Comod.forget k H)
    exact ⟨(ModuleCat.mono_iff_injective _).1 h.mono_f,
      (ModuleCat.epi_iff_surjective _).1 h.epi_g, (ShortComplex.moduleCat_exact_iff _).1 h.exact⟩
  have hd' : ∀ n : ℤ,
      Function.Injective (mapComponent i n) ∧ Function.Surjective (mapComponent p n) ∧
        ∀ y, mapComponent p n y = 0 → ∃ x, mapComponent i n x = y := fun n => by
    have := hd (-n)
    rwa [neg_neg] at this
  refine ⟨?_, DGModule.hom_ext fun x => ?_, fun n z hz => ?_, fun n y hy hy₀ => ?_⟩
  · let f' : M.toComod.carrier →ₗ[k] N.toComod.carrier := f.toLinearMap
    have e : ∀ z, f' (DirectSum.coeLinearMap M.deg z) =
        DirectSum.coeLinearMap N.deg (DirectSum.lmap (fun n => mapComponent i n) z) :=
      LinearMap.congr_fun (f := f' ∘ₗ DirectSum.coeLinearMap M.deg)
        (g := DirectSum.coeLinearMap N.deg ∘ₗ DirectSum.lmap fun n => mapComponent i n)
        (DirectSum.linearMap_ext k fun n => LinearMap.ext fun u => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
            LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
            DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
          exact (mapComponent_eq i hf n u).symm)
    intro x y h
    obtain ⟨x', rfl⟩ := M.isInternal.2 x
    obtain ⟨y', rfl⟩ := M.isInternal.2 y
    refine congrArg _ ((DirectSum.lmap_injective _).2 (fun n => (hd' n).1) (N.isInternal.1 ?_))
    exact (e x').symm.trans (h.trans (e y'))
  · induction x using DGModule.induction_on (M := M.toDGModule) with
    | h₀ => rw [map_zero, map_zero]
    | hadd u v hu hv => rw [map_add, map_add, hu, hv]
    | hmem n u hu =>
      obtain ⟨j, rfl⟩ : ∃ j, n = -j := ⟨-n, (neg_neg n).symm⟩
      have h := LinearMap.congr_fun (congrArg (fun φ : M.toCochain ⟶ P.toCochain =>
        Comod.Hom.toLinearMap (φ.f j)) h₀) ⟨u, hu⟩
      refine Eq.trans ?_ (congrArg Subtype.val h)
      refine ((mapComponent_eq p hg _ _).trans ?_).symm
      exact congrArg g.toLinearMap (mapComponent_eq i hf _ ⟨u, hu⟩)
  · obtain ⟨y, hy⟩ := (hd' n).2.1 ⟨z, hz⟩
    exact ⟨y.1, y.2, (mapComponent_eq p hg n y).symm.trans (congrArg Subtype.val hy)⟩
  · obtain ⟨x, hx⟩ := (hd' n).2.2 ⟨y, hy⟩
      (Subtype.ext ((mapComponent_eq p hg n ⟨y, hy⟩).trans hy₀))
    exact ⟨x.1, x.2, (mapComponent_eq i hf n x).symm.trans (congrArg Subtype.val hx)⟩

end Elements

variable [CharZero k] (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
  ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

include hpres in
/-- **The zero complex goes to a zero object of the homotopy category of the sections.** -/
theorem isZero_toSectionsHo {X : Point k H} (hX : IsZero ((toCochainFunctor k H).obj X)) :
    IsZero ((toSectionsHo k H).obj X) := by
  obtain ⟨M, rfl⟩ := exists_eq_point X
  have := (isStableCategory_sections k H hpres).quasicategory
  exact isZero_hoObj (isZeroVertex_toSectionsUnderlying hpres (eq_zero_of_isZero hX))

section Square

variable {X Y W Z : Point k H} {i : X ⟶ Y} {w : X ⟶ W} {p : Y ⟶ Z} {q : W ⟶ Z}
  (hsq : i ≫ p = w ≫ q)

include hpres in
/-- **A short exact sequence of cochain complexes of comodules gives a pushout and pullback square
of sections.** -/
theorem isPushoutSquare_and_isPullbackSquare_toSections
    (hW : IsZero ((toCochainFunctor k H).obj W))
    (h₀ : (toCochainFunctor k H).map i ≫ (toCochainFunctor k H).map p = 0)
    (hS : (ShortComplex.mk _ _ h₀).ShortExact) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (sectionsSquare hsq))
        ((unitSquareTriangle 1 0).map (sectionsSquare hsq)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map (sectionsSquare hsq))
        ((unitSquareTriangle 1 0).map (sectionsSquare hsq)) := by
  obtain ⟨M, rfl⟩ := exists_eq_point X
  obtain ⟨N, rfl⟩ := exists_eq_point Y
  obtain ⟨W, rfl⟩ := exists_eq_point W
  obtain ⟨P, rfl⟩ := exists_eq_point Z
  obtain ⟨f, hf⟩ := exists_pointMap i
  obtain ⟨g, hg⟩ := exists_pointMap p
  obtain ⟨hinj, hfg, hsurj, hex⟩ := exact_of_shortExact i p hf hg h₀ hS
  exact ⟨isPushoutSquare_toSectionsUnderlying hpres hsq (eq_zero_of_isZero hW) hf hg hinj hfg
      hsurj hex,
    isPullbackSquare_toSectionsUnderlying hpres hsq (eq_zero_of_isZero hW) hf hg hinj hfg hsurj
      hex⟩

/-- The edges of the square are the images of the maps. -/
theorem sectionsSquare_edges :
    (sectionsSquare hsq).app _ (unitSquareEdge 0 0 1 0).edge =
        ((nerve.edgeMk i).map (toSectionsUnderlying k H)).edge ∧
      (sectionsSquare hsq).app _ (unitSquareEdge 0 0 0 1).edge =
        ((nerve.edgeMk w).map (toSectionsUnderlying k H)).edge ∧
      (sectionsSquare hsq).app _ (unitSquareEdge 1 0 1 1).edge =
        ((nerve.edgeMk p).map (toSectionsUnderlying k H)).edge ∧
      (sectionsSquare hsq).app _ (unitSquareEdge 0 1 1 1).edge =
        ((nerve.edgeMk q).map (toSectionsUnderlying k H)).edge := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine congrArg ((toSectionsUnderlying k H).app (op ⦋1⦌))
    ((CoherentNerve.squareNerveMap_edge _ _ _ _ _ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  · exact CoherentNerve.squareOf_first hsq _
  · exact CoherentNerve.squareOf_second hsq _
  · exact CoherentNerve.squareOf_third hsq _
  · exact CoherentNerve.squareOf_fourth hsq _

end Square

end DerivedGeometry.ComoduleTuple
