import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelEdge
import Canon.Lemmas.InfinityCat.ArrowMapLifting
import Canon.Lemmas.InfinityCat.ArrowTriangles
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.ArrowMaps

/-!
# Every map of animated algebras has a cell extension as model

If dg algebras and animated algebras agree, every map of animated algebras is joined by an
invertible edge of arrows to the animated map of a cell extension of semifree algebras.

## Main results

* `InfinityCat.exists_invertible_square_of_iso`: isomorphic arrows have conjugate classes.
* `DerivedGeometry.exists_iso_cellModel`, `DerivedGeometry.exists_edge_cellModel`: the model.
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- The edge of an arrow is the simplex of its map out of the interval. -/
theorem ihomEdge_eq_yonedaEquiv_homOfVertex (α : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) :
    ihomEdge α = SSet.yonedaEquiv (SSet.homOfVertex α) := by
  rw [ihomEdge, SSet.homOfVertex, SSet.yonedaEquiv_symm_zero, MonoidalClosed.uncurry_eq,
    CartesianMonoidalCategory.lift_whiskerLeft_assoc, SSet.comp_const]

variable [Quasicategory S]

/-- **The classes of the edges of isomorphic arrows are conjugate by invertible edges.** -/
theorem exists_invertible_square_of_iso {α β : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌}
    (i : hoObj α ≅ hoObj β) {x y x' y' : S _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (he : ihomEdge α = e.edge) (he' : ihomEdge β = e'.edge) :
    ∃ (p : Edge x' x) (q : Edge y y'), InfinityCat.IsInvertibleEdge p ∧
      InfinityCat.IsInvertibleEdge q ∧ homMk e'.toTruncated =
        homMk p.toTruncated ≫ homMk e.toTruncated ≫ homMk q.toTruncated := by
  have hends : ∀ {γ : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌} {a b : S _⦋0⦌} (d : Edge a b),
      ihomEdge γ = d.edge →
      (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ γ = a ∧
        (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ γ = b := fun {γ a b} d hd => by
    constructor
    · rw [← evalAt_app_eq, ← δ_one_yonedaEquiv, ← d.src_eq, ← hd, ihomEdge]
      rfl
    · rw [← evalAt_app_eq, ← δ_zero_yonedaEquiv, ← d.tgt_eq, ← hd, ihomEdge]
      rfl
  obtain ⟨hx, hy⟩ := hends e he
  obtain ⟨hx', hy'⟩ := hends e' he'
  obtain ⟨E, hE⟩ := TwoCells.exists_homMk_eq (E := (ihom (Δ[1] : SSet.{u})).obj S) i.hom
  have hEi : ((ihom (Δ[1] : SSet.{u})).obj S).IsInvertibleEdge E.edge := by
    rw [SSet.isInvertibleEdge_iff_isIso_homMk, hE]
    exact i.isIso_hom
  let p₀ : Edge x x' := Edge.mk ((SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ E.edge)
    ((E.map _).src_eq.trans hx) ((E.map _).tgt_eq.trans hx')
  let q : Edge y y' := Edge.mk ((SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ E.edge)
    ((E.map _).src_eq.trans hy) ((E.map _).tgt_eq.trans hy')
  have hp₀ : IsIso (homMk p₀.toTruncated) := (SSet.isInvertibleEdge_iff_isIso_homMk p₀).1
    (LocalizationExistence.isInvertibleEdge_app _ hEi)
  obtain ⟨p, hp⟩ := TwoCells.exists_homMk_eq (inv (homMk p₀.toTruncated))
  have hsq := homOfArrow_comp_homMk E hx hy hx' hy' p₀ q rfl rfl
  rw [homOfArrow_eq_homMk α hx hy e he, homOfArrow_eq_homMk β hx' hy' e' he'] at hsq
  refine ⟨p, q, (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk p).2
    (by rw [hp]; infer_instance)), (isInvertibleEdge_iff_edge _).2
      (LocalizationExistence.isInvertibleEdge_app _ hEi), ?_⟩
  rw [hp, hsq, IsIso.inv_hom_id_assoc]

end InfinityCat

namespace DerivedGeometry

open InfinityCat CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- The edge of the animated map of a map of semifree algebras is the animated edge of the map. -/
theorem ihomEdge_mapModel {X Y : SemifreeObj k} (φ : X.1 ⟶ Y.1) :
    ihomEdge (mapModel φ) = (toAnimated k).app _ (algebraEdge φ).edge := by
  rw [ihomEdge_eq_yonedaEquiv_homOfVertex, mapModel, SSet.homOfVertex_diagramVertex_eq,
    Equiv.apply_symm_apply]

variable [Algebra ℚ k]

/-- **Every map has a cell extension as model**, up to isomorphism of arrows. -/
theorem exists_iso_cellModel (hT : InfinityCat.IsEquivalence (toAnimated k))
    (f : (animatedAlgebraMaps k) _⦋0⦌) :
    ∃ (R : SemifreeObj k) (E : CellExtension R.1),
      Nonempty (hoObj (mapModel (Y := E.semifreeTotal) E.incl) ≅ hoObj f) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := isEquivalence_hoFunctor_map hT
  let F := (hoFunctor.map (toAnimated k)).toFunctor
  let x := (arrowEnd (animatedAlgebras k) 0).app _ f
  let y := (arrowEnd (animatedAlgebras k) 1).app _ f
  let e : Edge x y := MapEdge.component (evalHomotopy (animatedAlgebras k) (𝟙 _))
    (ι₀_evalHomotopy (C := animatedAlgebras k) (𝟙 _))
    (ι₁_evalHomotopy (C := animatedAlgebras k) (𝟙 _)) f
  let pt : SemifreeObj k → (animatedAlgebras k) _⦋0⦌ := fun X =>
    (toAnimated k).app _ (algebraVertex X)
  have hsurj : ∀ z : (animatedAlgebras k) _⦋0⦌, ∃ X : SemifreeObj k,
      Nonempty (hoObj (pt X) ≅ hoObj z) := fun z => by
    obtain ⟨X, hX⟩ := CoherentNerve.exists_eq_vertexOf (C := (semifreeAlgebras k).Obj)
      (F.objPreimage (hoObj z)).as.as
    exact ⟨X, ⟨eqToIso (congrArg (fun v => F.obj (hoObj v)) hX.symm) ≪≫
      F.objObjPreimageIso (hoObj z)⟩⟩
  obtain ⟨R, ⟨i⟩⟩ := hsurj x
  obtain ⟨S, ⟨j⟩⟩ := hsurj y
  obtain ⟨m, hm⟩ := F.map_surjective (X := hoObj (algebraVertex R)) (Y := hoObj (algebraVertex S))
    (i.hom ≫ homMk e.toTruncated ≫ j.inv)
  obtain ⟨φ, rfl⟩ := exists_classOfHom_eq (X := R) (Y := S) m
  obtain ⟨g, rfl⟩ := exists_homOfMap_eq φ
  obtain ⟨E, q, hq, -, -, hqi⟩ := CellExtension.exists_semifree_factorization g
  let e' : Edge (pt R) (pt E.semifreeTotal) :=
    (algebraEdge (R := R) (S := E.semifreeTotal) E.incl).map (toAnimated k)
  let d : Edge (pt E.semifreeTotal) (pt S) :=
    (algebraEdge (R := E.semifreeTotal) (S := S) q).map (toAnimated k)
  have hcd : classOfHom (homOfMap (X := R) (Y := E.semifreeTotal) E.incl) ≫
      classOfHom (homOfMap (X := E.semifreeTotal) (Y := S) q) = classOfHom (homOfMap g) := by
    rw [classOfHom_comp, ← homOfMap_comp, hq]
  have hc : homMk e'.toTruncated ≫ homMk d.toTruncated =
      i.hom ≫ homMk e.toTruncated ≫ j.inv :=
    (F.map_comp (classOfHom (homOfMap (X := R) (Y := E.semifreeTotal) E.incl))
      (classOfHom (homOfMap (X := E.semifreeTotal) (Y := S) q))).symm.trans
        ((congrArg F.map hcd).trans hm)
  obtain ⟨q₁, q₂, ⟨s₁⟩, ⟨s₂⟩⟩ := hqi
  have hd : IsIso (homMk d.toTruncated) := @Functor.map_isIso _ _ _ _ _ _ F
    (homMk (algebraEdge (R := E.semifreeTotal) (S := S) q).toTruncated)
    ((isInvertibleEdge_iff_isIso_homMk (E := DGAlgebra k) _).1
      (isInvertibleEdge_of_left_right _ s₁ s₂))
  let w : hoObj (pt E.semifreeTotal) ≅ hoObj y := @asIso _ _ _ _ _ hd ≪≫ j
  have hsq : homMk e'.toTruncated ≫ w.hom = i.hom ≫ homMk e.toTruncated := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j.hom) hc).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (homMk e.toTruncated ≫ ·) j.inv_hom_id).trans (Category.comp_id _)
  let A := mapModel (Y := E.semifreeTotal) E.incl
  have hA : ihomEdge A = e'.edge := ihomEdge_mapModel _
  have hA₀ : (SSet.evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm 0)).app _ A = pt R := by
    rw [← evalAt_app_eq, ← δ_one_yonedaEquiv, ← e'.src_eq, ← hA, ihomEdge]
    rfl
  have hA₁ : (SSet.evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm 1)).app _ A =
      pt E.semifreeTotal := by
    rw [← evalAt_app_eq, ← δ_zero_yonedaEquiv, ← e'.tgt_eq, ← hA, ihomEdge]
    rfl
  refine ⟨R, E, ?_⟩
  let u := eqToHom (congrArg hoObj hA₀) ≫ i.hom
  let v := eqToHom (congrArg hoObj hA₁) ≫ w.hom
  have key : ∀ {X₀ X₁ Y₀ Y₁ : hoFunctor.obj (animatedAlgebras k)} {A₀ A₁}
      {a₀ : A₀ = X₀} {a₁ : A₁ = X₁} {φ : A₀ ⟶ A₁} {γ : X₀ ⟶ X₁} {l : X₀ ⟶ Y₀} {r : X₁ ⟶ Y₁}
      {η : Y₀ ⟶ Y₁}, φ = eqToHom a₀ ≫ γ ≫ eqToHom a₁.symm → γ ≫ r = l ≫ η →
        φ ≫ eqToHom a₁ ≫ r = (eqToHom a₀ ≫ l) ≫ η := by
    rintro X₀ X₁ Y₀ Y₁ A₀ A₁ rfl rfl φ γ l r η hφ h
    simpa [hφ] using h
  obtain ⟨a, ha₀, ha₁⟩ := exists_map_arrows_of_comm (A := hoObj A) (A' := hoObj f) u v
    (key (homMk_eq_conj_of_edge_eq (MapEdge.component _ _ _ A) e'
      ((component_evalHomotopy A).trans hA) hA₀ hA₁) hsq)
  have := isIso_of_isIso_ends a
    (ha₀ ▸ IsIso.comp_isIso' (eqToIso (congrArg hoObj hA₀)).isIso_hom i.isIso_hom)
    (ha₁ ▸ IsIso.comp_isIso' (eqToIso (congrArg hoObj hA₁)).isIso_hom w.isIso_hom)
  exact ⟨asIso a⟩

/-- **Every map has a cell extension as model.** -/
theorem exists_edge_cellModel (hT : InfinityCat.IsEquivalence (toAnimated k))
    (f : (animatedAlgebraMaps k) _⦋0⦌) :
    ∃ (R : SemifreeObj k) (E : CellExtension R.1)
      (s : Edge f (mapModel (Y := E.semifreeTotal) E.incl)),
      (animatedAlgebraMaps k).IsInvertibleEdge s.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, E, ⟨i⟩⟩ := exists_iso_cellModel hT f
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (E := animatedAlgebraMaps k) i.inv
  exact ⟨R, E, s, (SSet.isInvertibleEdge_iff_isIso_homMk s).2 (by rw [hs]; exact i.isIso_inv)⟩

end DerivedGeometry

end
