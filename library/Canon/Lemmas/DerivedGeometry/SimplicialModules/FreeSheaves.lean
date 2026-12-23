import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeTuples
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.RelativeLocalization.UnitEdges
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitDetection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSection

/-!
# Free quasi-coherent sheaves

The free modules on a family of sets over the algebras of the simplicial points of a prestack
form a tuple of quasi-coherent sheaves,
and a natural map of free tuples over one map of positions gives an edge between them.  The
generator gives the edge that exhibits the structure sheaf, the free sheaf on a point, as the
unit.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.freeSheaves ι Y`: the tuple of free sheaves.
* `DerivedGeometry.SimplicialModuleTuple.exists_edge_freeSheaves`: edges from natural maps.
* `DerivedGeometry.SimplicialModuleTuple.isUnitVertex_freeSheaves`: the structure sheaf is a unit.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- A natural map followed by a functor, on nerves. -/
theorem transformationFunctor_comp_eq {J D : Type (u + 1)} [Category.{u} J] [Category.{u} D]
    {D' : Type*} [Category* D'] {F F' : J ⥤ D} (θ : F ⟶ F') (P : D ⥤ D')
    (G : Fin 2 × J ⥤ D') (hobj : ∀ i j, P.obj ((ComposableArrows.mk₁ θ).obj i |>.obj j) =
      G.obj (i, j))
    (h₀ : ∀ {i j : J} (φ : i ⟶ j), P.map (F.map φ) =
      eqToHom (hobj 0 i) ≫ G.map (X := (0, i)) (Y := (0, j)) (𝟙 0, φ) ≫ eqToHom (hobj 0 j).symm)
    (h₁ : ∀ {i j : J} (φ : i ⟶ j), P.map (F'.map φ) =
      eqToHom (hobj 1 i) ≫ G.map (X := (1, i)) (Y := (1, j)) (𝟙 1, φ) ≫ eqToHom (hobj 1 j).symm)
    (hθ : ∀ {i j : J} (φ : i ⟶ j), P.map (θ.app i ≫ F'.map φ) =
      eqToHom (hobj 0 i) ≫
        G.map (X := (0, i)) (Y := (1, j)) (homOfLE (Fin.zero_le _), φ) ≫
          eqToHom (hobj 1 j).symm) :
    transformationFunctor θ ⋙ P = G := by
  refine CategoryTheory.Functor.ext (fun x => hobj x.1 x.2) ?_
  rintro ⟨a, i⟩ ⟨b, j⟩ ⟨h, φ⟩
  fin_cases a <;> fin_cases b
  · refine Eq.trans (congrArg P.map ?_) (h₀ φ)
    exact Category.id_comp _
  · refine Eq.trans (congrArg P.map ?_) (hθ φ)
    rfl
  · exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  · refine Eq.trans (congrArg P.map ?_) (h₁ φ)
    exact Category.id_comp _

/-- A natural map of free tuples over one map of positions lies over the algebra and the edge
of that map. -/
theorem nerveHomotopy_comp_proj {n m : ℕ} {ι : Fin n → Type u} {κ : Fin m → Type u}
    (τ : freeTuples (k := k) ι ⟶ freeTuples κ) (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m)
    (hA : Functor.whiskerRight τ (toSimplicialAlgebra k) = 𝟙 _)
    (hf : ∀ B, ((τ.app B).hom.app (op ⦋0⦌)).indexHom = f) :
    nerveHomotopy τ ≫ proj k = lift (fst _ _)
      (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) := by
  have e₁ : transformationFunctor τ ⋙ toSimplicialAlgebra k =
      CategoryTheory.Prod.snd (Fin 2) _ := by
    refine transformationFunctor_comp_eq τ _ _ (fun i j => ?_) (fun φ => ?_) (fun φ => ?_)
      fun {i j} φ => ?_
    · fin_cases i <;> rfl
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      rw [Functor.map_comp, show (toSimplicialAlgebra k).map (τ.app i) = 𝟙 _ from
        congrArg (fun θ : freeTuples ι ⋙ toSimplicialAlgebra k ⟶
          freeTuples κ ⋙ toSimplicialAlgebra k => θ.app i) hA]
      exact Category.id_comp _
  have e₂ : transformationFunctor τ ⋙ toPositions k =
      CategoryTheory.Prod.fst (Fin 2) _ ⋙ ComposableArrows.mk₁ f := by
    refine transformationFunctor_comp_eq τ _ _ (fun i j => ?_) (fun φ => ?_) (fun φ => ?_)
      fun {i j} φ => ?_
    · fin_cases i <;> rfl
    · exact (((Category.id_comp _).trans (Category.comp_id _))).symm
    · exact (((Category.id_comp _).trans (Category.comp_id _))).symm
    · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      rw [Functor.map_comp]
      refine (congrArg (fun v => v ≫ _) (hf i)).trans ?_
      exact Category.comp_id _
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy τ ≫ ·)
      (lift_fst (nerveMap (toSimplicialAlgebra k)) (toNFin k))).trans
        (Eq.trans ?_ (lift_fst _ _).symm))
    ext d ⟨σ, t⟩
    exact congrArg (fun G => (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod'
      σ ⋙ G) e₁
  · refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy τ ≫ ·)
      (lift_snd (nerveMap (toSimplicialAlgebra k)) (toNFin k))).trans
        (Eq.trans ?_ (lift_snd _ _).symm))
    ext d ⟨σ, t⟩
    exact congrArg (fun G => (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod'
      σ ⋙ G) e₂

/-- The free modules at the points form a tuple of sheaves. -/
theorem exists_freeSheaves {n : ℕ} (ι : Fin n → Type u) (Y : Prestack k) :
    ∃ h : (Δ[0] : SSet.{u + 1}) ⟶ Prestack.QCTensor Y,
      MonoidalClosed.uncurry (h ≫ (Prestack.QCTensor Y).ι ≫ fst _ _) =
          fst _ _ ≫ Prestack.simplicialPointsOf.algebra Y ≫ freeSection ι ∧
        h ≫ Prestack.qcProj Y = SSet.const (NFin.pt.{u + 1} n) := by
  refine exists_hom_coCartesianSections (q := simplicialModuleFamilyProj k)
    (g := Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1})
    (fst _ _ ≫ Prestack.simplicialPointsOf.algebra Y ≫ freeSection ι)
    (SSet.const (NFin.pt.{u + 1} n)) ?_ fun e y => isCoCartesianEdge_freeSection ι _
  simp only [Category.assoc, freeSection_proj]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp [SSet.comp_const]

/-- The tuple of free sheaves on a family of sets. -/
def freeSheaves {n : ℕ} (ι : Fin n → Type u) (Y : Prestack k) :
    (Δ[0] : SSet.{u + 1}) ⟶ Prestack.QCTensor Y :=
  (exists_freeSheaves ι Y).choose

theorem freeSheaves_proj {n : ℕ} (ι : Fin n → Type u) (Y : Prestack k) :
    freeSheaves ι Y ≫ Prestack.qcProj Y = SSet.const (NFin.pt.{u + 1} n) :=
  (exists_freeSheaves ι Y).choose_spec.2

/-- **Natural maps of free tuples give maps of free sheaves.** -/
theorem exists_edge_freeSheaves {n m : ℕ} {ι : Fin n → Type u} {κ : Fin m → Type u}
    (τ : freeTuples (k := k) ι ⟶ freeTuples κ) (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m)
    (hA : Functor.whiskerRight τ (toSimplicialAlgebra k) = 𝟙 _)
    (hf : ∀ B, ((τ.app B).hom.app (op ⦋0⦌)).indexHom = f) (Y : Prestack k) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      (Prestack.qcProj Y).app _ e = (nerve.edgeMk f).edge ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 1 e = SSet.yonedaEquiv (freeSheaves ι Y) ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 0 e = SSet.yonedaEquiv (freeSheaves κ Y) ∧
      ∀ (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
        (B : SimplicialObject (CommAlgCat.{u} k)),
          (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B →
            (coCartesianSectionsEval (simplicialModuleFamilyProj k)
                (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y).app _ e =
              (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
                (ComposableArrows.mk₁ (τ.app B)) := by
  let l : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialModuleFamily k :=
    Prestack.simplicialPointsOf.algebra Y ▷ Δ[1] ≫ nerveHomotopy τ ≫
      relativeLocalization.unit _ _
  let c : (Δ[1] : SSet.{u + 1}) ⟶ NFin.{u + 1} := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  have hl₀ : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ stdSimplex.δ (n := 0) 1 ≫ l =
      fst _ _ ≫ Prestack.simplicialPointsOf.algebra Y ≫ freeSection ι := by
    have e : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ stdSimplex.δ (n := 0) 1 =
        fst _ _ ≫ ι₀ := by
      have hδ : stdSimplex.δ (n := 0) 1 =
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : Δ[0] ⟶ (Δ[1] : SSet.{u + 1})) :=
        SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [whiskerLeft_snd, hδ, comp_const, Category.assoc, ι₀_snd, comp_const]
    refine (congrArg (· ≫ l) e).trans ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((ι₀_comp_assoc _ _).trans (congrArg (Prestack.simplicialPointsOf.algebra Y ≫ ·) ?_))))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₀_nerveHomotopy τ))
  have hl₁ : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ stdSimplex.δ (n := 0) 0 ≫ l =
      fst _ _ ≫ Prestack.simplicialPointsOf.algebra Y ≫ freeSection κ := by
    have e : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ stdSimplex.δ (n := 0) 0 =
        fst _ _ ≫ ι₁ := by
      have hδ : stdSimplex.δ (n := 0) 0 =
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : Δ[0] ⟶ (Δ[1] : SSet.{u + 1})) :=
        SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [whiskerLeft_snd, hδ, comp_const, Category.assoc, ι₁_snd, comp_const]
    refine (congrArg (· ≫ l) e).trans ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((ι₁_comp_assoc _ _).trans (congrArg (Prestack.simplicialPointsOf.algebra Y ≫ ·) ?_))))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₁_nerveHomotopy τ))
  obtain ⟨h, hh, hhc⟩ : ∃ h : (Δ[1] : SSet.{u + 1}) ⟶ Prestack.QCTensor Y,
      MonoidalClosed.uncurry (h ≫ (Prestack.QCTensor Y).ι ≫ fst _ _) = l ∧
        h ≫ Prestack.qcProj Y = c := by
    refine exists_hom_coCartesianSections (q := simplicialModuleFamilyProj k)
      (g := Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) l c ?_ fun e y => ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (nerveHomotopy τ ≫ ·) unit_comp_proj))).trans ?_)
      rw [nerveHomotopy_comp_proj τ f hA hf]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
        simp
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
        simp only [c, Category.assoc, whiskerLeft_snd,
          whiskerRight_snd, nerve.edgeMk_edge]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whiskerRight_snd _ _))
    · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      fin_cases j
      · have := isCoCartesianEdge_freeSection ι
          ((Prestack.simplicialPointsOf.algebra Y).app _ e)
        refine (congrArg (IsCoCartesianEdge _) ?_).mp this
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ (op ⦋1⦌))
          ((e, (Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) :
            ((Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⊗ (Δ[0] : SSet.{u + 1})).obj
              (op ⦋1⦌))).symm.trans
            (congrArg (fun t => l.app _ (e, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl))
      · have := isCoCartesianEdge_freeSection κ
          ((Prestack.simplicialPointsOf.algebra Y).app _ e)
        refine (congrArg (IsCoCartesianEdge _) ?_).mp this
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ (op ⦋1⦌))
          ((e, (Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) :
            ((Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⊗ (Δ[0] : SSet.{u + 1})).obj
              (op ⦋1⦌))).symm.trans
            (congrArg (fun t => l.app _ (e, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hend : ∀ {p : ℕ} (ν : Fin p → Type u) (i : Fin 2),
      (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ stdSimplex.δ (n := 0) i ≫ l =
          fst _ _ ≫ Prestack.simplicialPointsOf.algebra Y ≫ freeSection ν →
      stdSimplex.δ (n := 0) i ≫ c = SSet.const (NFin.pt.{u + 1} p) →
      (Prestack.QCTensor Y : SSet.{u + 1}).δ i (SSet.yonedaEquiv h) =
        SSet.yonedaEquiv (freeSheaves ν Y) := fun ν i hli hci => by
    refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine coCartesianFamilies_hom_ext ?_ ?_
    · refine Eq.trans ?_ (exists_freeSheaves ν Y).choose_spec.1.symm
      refine (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
        ((MonoidalClosed.uncurry_natural_left _ _).trans ?_)
      exact (congrArg (_ ≫ ·) hh).trans hli
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hhc).trans hci)).trans
        (freeSheaves_proj ν Y).symm
  refine ⟨SSet.yonedaEquiv h, ?_, hend ι 1 hl₀ ?_, hend κ 0 hl₁ ?_, fun y B hy => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hhc]
    exact Equiv.apply_symm_apply _ _
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((congrArg SSet.yonedaEquiv.symm
      (nerve.edgeMk f).src_eq).trans (SSet.yonedaEquiv_symm_zero _))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((congrArg SSet.yonedaEquiv.symm
      (nerve.edgeMk f).tgt_eq).trans (SSet.yonedaEquiv_symm_zero _))
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((comp_lift_const_assoc y h _).trans (congrArg (_ ≫ ·)
        (MonoidalClosed.uncurry_natural_left _ _).symm))).trans ?_)
    refine (congrArg (fun m => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ m)) hh).trans ?_
    simp only [l, lift_whiskerRight_assoc, SSet.const_comp, hy]
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (component_nerveHomotopy τ B)))

/-- **The structure sheaf is the unit.** -/
theorem isUnitVertex_freeSheaves (Y : Prestack k) :
    IsUnitVertex (Prestack.qcProj Y)
      (SSet.yonedaEquiv (freeSheaves (fun _ : Fin 1 => PUnit.{u + 1}) Y)) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have hq := isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)
  obtain ⟨e, he, -, he₀, hev⟩ := exists_edge_freeSheaves (unitEdgeHom (k := k))
    (fun a => a.elim0) rfl (fun _ => rfl) Y
  refine ⟨e, he.trans ?_, (hq.isCoCartesianEdge_familiesProj_iff e).2 fun y => ?_, he₀⟩
  · exact congrArg (fun v => (nerve.edgeMk (C := FinPtd.{u + 1}) v).edge)
      (funext fun a => (a : Fin 0).elim0)
  · obtain ⟨B, hB⟩ := nerveEquiv.symm.surjective
      ((Prestack.simplicialPointsOf.algebra Y).app _ y)
    have hval := hev y B hB.symm
    refine (congrArg (IsCoCartesianEdge _)
      (Eq.trans ?_ ((coCartesianSectionsEval_app_one y e).symm.trans hval))).mpr
      (isCoCartesianEdge_unit_app _ (isStronglyCocartesian_unitEdgeHom B))
    rfl

end DerivedGeometry.SimplicialModuleTuple

end
