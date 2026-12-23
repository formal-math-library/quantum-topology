/-
Functors of bimodule categories from diagrams over cylinders.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ConstantPart
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelWritten

/-!
# Functors of bimodule categories from diagrams over cylinders

A diagram over a cylinder between the diagrams of two finite bimodule categories that is constant at
the ends is homotopic, relative to the ends, to the diagram of a functor of bimodule categories.

## Main results

* `ComparisonTheorems.TCPresentation.exists_moritaHom_levelTrans_iso`: the case of transformations.
* `ComparisonTheorems.TCPresentation.exists_functor_homotopy`: the result.
-/

universe w u v w'

noncomputable section

open CategoryTheory Bicategory Simplicial Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst snd)
open SSet.stdSimplex (obj₀Equiv)
open Diagrams (restrictObj restrictMap restrictFunctor)
open Points (levelDiagram levelTrans chainPlaces levelReading Place)

section Parts

variable {B : Type v} [Bicategory.{w, w'} B] {K A : SSet.{u}}

/-- The 1-cell of the diagram of an identity. -/
theorem exists_eqToHom_of_arrowDiagram {x y z : B} {f : x ⟶ y}
    (h : (arrowDiagram f : Diagram (Δ[1] : SSet.{u}) B) = arrowDiagram (𝟙 z)) :
    ∃ h, f = eqToHom h := by
  have hx : x = z := congrArg (fun W => Diagram.obj W (obj₀Equiv.symm 0)) h
  have hy : y = z := congrArg (fun W => Diagram.obj W (obj₀Equiv.symm 1)) h
  have hf : f ≍ 𝟙 z := congr_arg_heq (fun W => Diagram.map W edge₁) h
  subst hx hy
  exact ⟨rfl, eq_of_heq hf⟩

/-- A transformation whose diagram is constant over a part of the shape is an identity there. -/
theorem exists_restrictMap_eq_eqToHom (g : A ⟶ K) {X Y : Diagrams K B} {σ : X ⟶ Y}
    {z : Diagram (tensorObj K Δ[1]) B} (hz : curry z = arrowDiagram σ) {L : Diagram A B}
    (hL : z.comap (whiskerRight g Δ[1]) = L.comap (fst _ _)) :
    ∃ h, restrictMap g σ = eqToHom h := by
  refine exists_eqToHom_of_arrowDiagram (z := Diagrams.mk L) ?_
  exact (restrictDiagram_arrowDiagram g σ).symm.trans ((congrArg (restrictDiagram g) hz).symm.trans
    ((curry_comap_whiskerRight g z).symm.trans ((congrArg curry hL).trans
      (curry_comap_fst (Diagrams.mk L)))))

end Parts

variable {k : Type w} [Field k]

section Restriction

variable {m a : ℕ} {K K' : SSet.{u}} (g : K' ⟶ K) (P : K ⟶ nerve (Place.{u} m a))
  (L L' : LevelData k m (Fin (a + 1)))

/-- The restrictions of the transformations of morphisms of level diagrams. -/
theorem levelTrans_comp_restrictFunctor_heq :
    levelTrans P L L' ⋙ restrictFunctor g _ _ ≍ levelTrans (g ≫ P) L L' :=
  Points.functor_heq_of_app (restrictObj_levelDiagram g P L) (restrictObj_levelDiagram g P L')
    (fun F => restrictMap_levelTrans g P F) fun _ _ => HEq.rfl

end Restriction

section Ends

variable (L L' : LevelData k 1 (Fin (1 + 1))) (i : Fin 2)

/-- The transformations of morphisms at an end of the edge. -/
theorem exists_levelTrans_end : ∃ Φ₀ :
    LevelHom (L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      (L'.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤
        (restrictObj (endMap i) (levelDiagram (chainPlaces.{w + 2} 1) L) ⟶
          restrictObj (endMap i) (levelDiagram (chainPlaces 1) L')),
      Φ₀ ≍ levelTrans (chainPlaces.{w + 2} 0)
        (L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
        (L'.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ∧
      levelTrans (chainPlaces.{w + 2} 1) L L' ⋙ restrictFunctor (endMap i) _ _ =
        endFunctor L L' i ⋙ Φ₀ := by
  have h₁ := restrictObj_endMap (k := k) L i
  have h₂ := restrictObj_endMap (k := k) L' i
  refine ⟨cast (congrArg₂ (fun X Y => _ ⥤ (X ⟶ Y)) h₁.symm h₂.symm)
    (levelTrans (chainPlaces.{w + 2} 0) _ _), cast_heq _ _, eq_of_heq ?_⟩
  refine (levelTrans_comp_restrictFunctor_heq (endMap i) (chainPlaces 1) L L').trans ?_
  refine (congr_arg_heq (fun P => levelTrans P L L') (endMap_comp_chainPlaces i)).trans ?_
  refine (Points.pullbackFunctor_comp_levelTrans_heq (chainPlaces 0) (ColourMap.id 1)
    (SimplexCategory.δ i).toOrderHom L L').symm.trans ?_
  exact comp_heq_comp h₁.symm h₂.symm _ (cast_heq _ _).symm

end Ends

section Functors

variable {C D : FiniteTensorCat.{w, w, w + 1} k}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

/-- Transformations that are equal to an identity. -/
theorem exists_eq_eqToHom_of_heq {B : Type*} [Bicategory B] {x y z : B} {f : x ⟶ y} (hx : x = z)
    (hy : y = z) (h : f ≍ 𝟙 z) : ∃ h, f = eqToHom h := by
  subst hx hy
  exact ⟨rfl, eq_of_heq h⟩

/-- A transformation between the diagrams of two bimodule categories that is an identity at the ends
comes from a functor of bimodule categories. -/
theorem exists_moritaHom_levelTrans_iso
    {σ : levelDiagram (chainPlaces.{w + 2} 1) M.moritaLevel.1 ⟶
      levelDiagram (chainPlaces 1) N.moritaLevel.1} (hσ : KeepsIndices σ)
    (hσ' : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    ∃ (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (β : (levelTrans (chainPlaces 1) M.moritaLevel.1 N.moritaLevel.1).obj
        ((moritaHom M N).obj F) ≅ σ),
        ∀ i, ∃ h, (restrictFunctor (endMap i) _ _).map β.hom = eqToHom h := by
  choose Φ₀ hΦ₀ hr using exists_levelTrans_end M.moritaLevel.1 N.moritaLevel.1
  let m (i : Fin 2) := M.moritaLevel.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom
  let n (i : Fin 2) := N.moritaLevel.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom
  have hmn : ∀ i : Fin 2, m i = n i := Fin.forall_fin_two.2
    ⟨M.moritaLevel_pullback_target.trans N.moritaLevel_pullback_target.symm,
      M.moritaLevel_pullback_source.trans N.moritaLevel_pullback_source.symm⟩
  have hM (i : Fin 2) := restrictObj_endMap (k := k) M.moritaLevel.1 i
  have hN (i : Fin 2) := restrictObj_endMap (k := k) N.moritaLevel.1 i
  have (i : Fin 2) : (Φ₀ i).Full := Points.full_of_heq (hM i).symm (hN i).symm (hΦ₀ i).symm
    (Points.full_levelTrans (m i).2.1 (m i).2.2 (n i).2.2)
  have (i : Fin 2) : (Φ₀ i).Faithful := Points.faithful_of_heq (hM i).symm (hN i).symm (hΦ₀ i).symm
    (Points.faithful_levelTrans (m i).2.1 (m i).2.2 (n i).2.2)
  let K (i : Fin 2) : LevelHom (m i).1 (n i).1 :=
    cast (congrArg (fun x => LevelHom (m i).1 x.1) (hmn i)) (LevelHom.id (m i).1)
  refine exists_moritaHom_trans_iso (levelReading _) (levelReading _)
    (Points.levelTransIso M.moritaLevel.1 N.moritaLevel.1) hr (fun _ _ _ => rfl) (K := K) ?_ ?_ ?_
    hσ hσ'
  · exact (cast_heq _ _).trans (congr_arg_heq (fun x => LevelHom.id (Subtype.val x))
      M.moritaLevel_pullback_source)
  · exact (cast_heq _ _).trans (congr_arg_heq (fun x => LevelHom.id (Subtype.val x))
      M.moritaLevel_pullback_target)
  · intro i
    refine exists_eq_eqToHom_of_heq (hM i) ((hN i).trans (congrArg (fun x =>
      levelDiagram (chainPlaces 0) (Subtype.val x)) (hmn i).symm)) ?_
    refine (functor_obj_heq (hM i) (hN i) (hΦ₀ i) (K i)).trans ?_
    refine (levelTrans_obj_heq (chainPlaces 0) rfl (congrArg Subtype.val (hmn i)).symm
      (cast_heq _ _)).trans (heq_of_eq (Points.levelTrans_id _))

end Functors

section Functors

open SSet (ι₀ ι₁)

variable {C D : FiniteTensorCat.{w, w, w + 1} k}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

/-- The map of indices of equal 1-cells. -/
theorem index_of_heq {x y x' y' : RexOp.{w} k} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : f ≍ f') (hf : ∀ i, (f.index i).map Fin.val = some (i : ℕ)) (i) :
    (f'.index i).map Fin.val = some (i : ℕ) := by
  subst hx hy h
  exact hf i

/-- The morphisms of a chain of length one of an isomorphism are isomorphisms. -/
theorem isIso_map_mk₁ {E : Type*} [Category E] {x y : E} (e : x ≅ y) {i j : Fin 2} (u : i ⟶ j) :
    IsIso ((ComposableArrows.mk₁ e.hom).map u) := by
  have h := u.le
  fin_cases i <;> fin_cases j
  · exact inferInstanceAs (IsIso (𝟙 x))
  · exact inferInstanceAs (IsIso e.hom)
  · exact absurd h (by decide)
  · exact inferInstanceAs (IsIso (𝟙 y))

/-- A diagram over a cylinder between the diagrams of two bimodule categories that is constant at
the ends is homotopic, relative to the ends, to that of a functor of bimodule categories. -/
theorem exists_functor_homotopy {z : Diagram (tensorObj (chainShape.{w + 2} 1) Δ[1]) (RexOp.{w} k)}
    (h₀ : z.comap ι₀ = (levelDiagram (chainPlaces 1) M.moritaLevel.1).as)
    (h₁ : z.comap ι₁ = (levelDiagram (chainPlaces 1) N.moritaLevel.1).as)
    (hz : ∀ s i, ((z.map (prodEdge (.id s) edge₁)).index i).map Fin.val = some (i : ℕ))
    {L : Fin 2 → Diagram (chainShape.{w + 2} 0) (RexOp.{w} k)}
    (hL : ∀ e, z.comap (whiskerRight (endMap e) Δ[1]) = (L e).comap (fst _ _)) :
    ∃ F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier, ∀ {z'},
      curry z' = arrowDiagram ((levelTrans (chainPlaces 1) M.moritaLevel.1 N.moritaLevel.1).obj
        ((moritaHom M N).obj F)) →
      (∀ e, z'.comap (whiskerRight (endMap e) Δ[1]) = (L e).comap (fst _ _)) →
      ∃ H : Diagram (tensorObj (tensorObj (chainShape.{w + 2} 1) Δ[1]) Δ[1]) (RexOp.{w} k),
        H.comap ι₀ = z' ∧ H.comap ι₁ = z ∧
        H.comap (whiskerRight ι₀ _) =
          (levelDiagram (chainPlaces 1) M.moritaLevel.1).as.comap (fst _ _) ∧
        H.comap (whiskerRight ι₁ _) =
          (levelDiagram (chainPlaces 1) N.moritaLevel.1).as.comap (fst _ _) ∧
        ∀ e, H.comap (whiskerRight (whiskerRight (endMap e) Δ[1]) _) =
          ((L e).comap (fst _ _)).comap (fst _ _) := by
  obtain ⟨σ, hσ⟩ := exists_arrowDiagram_eq (W := curry z)
    (congrArg Diagrams.mk ((comap_ι₀_eq z).symm.trans h₀))
    (congrArg Diagrams.mk ((comap_ι₁_eq z).symm.trans h₁))
  have hσ' : KeepsIndices σ := fun s => index_of_heq
    (congrArg (fun X => Diagram.obj X s) ((comap_ι₀_eq z).symm.trans h₀))
    (congrArg (fun X => Diagram.obj X s) ((comap_ι₁_eq z).symm.trans h₁))
    (congr_arg_heq (fun W => Diagrams.Trans.app (Diagram.map W edge₁) s) hσ) (hz s)
  obtain ⟨F, β, hβ⟩ := exists_moritaHom_levelTrans_iso hσ' fun e =>
    exists_restrictMap_eq_eqToHom (endMap e) hσ (hL e)
  refine ⟨F, fun {z'} hz' hL' => ?_⟩
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := Chains.exists_diagram_of_isIso (l := ⦋1⦌)
    (F := ComposableArrows.mk₁ β.hom) (z := ![z', z]) (isIso_map_mk₁ β)
    (Fin.forall_fin_two.2 ⟨hz', hσ⟩)
  refine ⟨H, h₁ 0, h₁ 1, h₂, h₃, fun e => h₄ (endMap e) ?_ fun a => mk₁_comp_appFunctor (hβ e) a⟩
  exact Fin.forall_fin_two.2 ⟨hL' e, hL e⟩

end Functors

end ComparisonTheorems.TCPresentation
