import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerMappingSpace
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.StrictArrowHomotopy

/-!
# Homotopies under the base from homotopic squares

Let two maps `h₀, h₁ : B ⟶ Y'` of semifree algebras have the restriction `ρ` to `R` and give
squares from `R ⟶ B` to `ρ` of the same class.  If the loops at `𝟙 R` become constant in a dg
algebra `Y` under `q : Y' ⟶ Y` and restriction to `R` is a fibration of the maps into `Y`, then the
two maps into `Y` are the ends of a path that is constant on `R`.

## Main results

* `InfinityCat.exists_simplex_of_homMk_eq`: an edge homotopic to a degenerate one.
* `DerivedGeometry.exists_path_of_squareClass`: the path.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SimplicialCategory SSet
  SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

/-- An edge that is homotopic to a degenerate edge bounds a triangle with two degenerate sides. -/
theorem exists_simplex_of_homMk_eq {X : SSet.{u}} [Quasicategory X] {P Q : X _⦋0⦌}
    {p p' : Edge P Q} (h : Truncated.HomotopyCategory.homMk p.toTruncated =
      Truncated.HomotopyCategory.homMk p'.toTruncated) {w : X _⦋0⦌} (hw : p'.edge = X.σ 0 w) :
    ∃ τ : X _⦋2⦌, X.δ 2 τ = p.edge ∧ X.δ 0 τ = X.σ 0 w ∧ X.δ 1 τ = X.σ 0 w := by
  obtain rfl : P = w := p'.src_eq.symm.trans ((congrArg (X.δ 1) hw).trans
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) w))
  obtain rfl : Q = P := p'.tgt_eq.symm.trans ((congrArg (X.δ 0) hw).trans
    (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _))
  obtain rfl : p' = Edge.id _ := Edge.ext hw
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff p (Edge.id _) (Edge.id _)).2
    ((congrArg (· ≫ Truncated.HomotopyCategory.homMk (Edge.id _).toTruncated) h).trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj X) _)).trans (Category.comp_id _)))
  exact ⟨s.simplex, s.d₂, s.d₀, s.d₁⟩

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R B Z : SemifreeObj k} {Y : CommDGAlgCat.{u} k}

/-- **Homotopic squares give a homotopy under the base.** -/
theorem exists_path_of_squareClass (φ : R.1 ⟶ B.1) (q : Z.1 ⟶ Y) {ρ : R.1 ⟶ Z.1}
    (hfib : Fibration (mapsPrecomp Y φ))
    (hloop : ∀ v : R.1 ⟶ (tensorForms R.1).obj (op ⦋1⦌), ∃ g : R.1 ⟶ Y,
      v ≫ (tensorFormsHom (ρ ≫ q)).app (op ⦋1⦌) = g ≫ constants Y (op ⦋1⦌))
    {h₀ h₁ : B.1 ⟶ Z.1}
    (a b : Arrow.mk (homOfMap φ) ⟶ Arrow.mk (homOfMap ρ)) (ha : a.right = homOfMap h₀)
    (hb : b.right = homOfMap h₁)
    (h : CoherentNerve.squareClass a = CoherentNerve.squareClass b) :
    ∃ H : B.1 ⟶ PathForms.obj Y, φ ≫ H = φ ≫ h₁ ≫ q ≫ PathForms.const Y ∧
      H ≫ PathForms.eval Y 0 = h₀ ≫ q ∧ H ≫ PathForms.eval Y 1 = h₁ ≫ q := by
  have : Quasicategory (SimplicialNerve (SemifreeObj k)) := quasicategory_dgAlgebra k
  have : KanComplex (mapsUnderForms R.1 Y : SSet.{u}) := kanComplex_mapsUnderForms Y R.2
  obtain ⟨v, K, P, Q, p, p', hp, hp', hpp⟩ :=
    CoherentNerve.exists_homotopies_of_strictArrows a b h
  let π := mapsPrecomp Y φ
  let e : (mapsUnderForms B.1 Y : SSet.{u}) _⦋1⦌ := (mapsPostcomp B.1 q).app _ K.edge
  have he : (mapsPostcomp R.1 q).app _ p.edge = π.app _ e := by
    apply (mapsUnderFormsEquiv R.1 Y (op ⦋1⦌)).injective
    refine (mapsUnderFormsEquiv_postcomp q _ _).trans
      (Eq.trans ?_ (mapsUnderFormsEquiv_mapsPrecomp Y φ _ e).symm)
    refine Eq.trans ?_ (congrArg (φ ≫ ·) (mapsUnderFormsEquiv_postcomp q _ K.edge).symm)
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    rw [hp]
    refine (mapsUnderFormsEquiv_sComp _ _).trans ((congrArg (· ≫ _)
      (constants_tensorFormsHom φ (op ⦋1⦌))).trans (Category.assoc _ _ _))
  obtain ⟨g, hg⟩ := hloop (mapsUnderFormsEquiv R.1 R.1 (op ⦋1⦌) v.edge)
  let w : (mapsUnderForms R.1 Y : SSet.{u}) _⦋0⦌ :=
    (mapsUnderFormsEquiv R.1 Y (op ⦋0⦌)).symm (g ≫ constants Y (op ⦋0⦌))
  have hw : mapsUnderFormsEquiv R.1 Y (op ⦋1⦌) ((mapsUnderForms R.1 Y : SSet.{u}).σ 0 w) =
      g ≫ constants Y (op ⦋1⦌) := by
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    rw [Equiv.apply_symm_apply, Category.assoc, constants_map]
  have hconst : (mapsPostcomp R.1 q).app _ p'.edge = (mapsUnderForms R.1 Y : SSet.{u}).σ 0 w := by
    apply (mapsUnderFormsEquiv R.1 Y (op ⦋1⦌)).injective
    refine ((mapsUnderFormsEquiv_postcomp q _ _).trans ?_).trans hw.symm
    rw [hp']
    refine Eq.trans (congrArg (· ≫ _) (mapsUnderFormsEquiv_sComp v.edge _)) ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) hg)
    exact (congrArg (fun f => f.app (op ⦋1⦌)) (tensorFormsHom_comp ρ q)).symm
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := InfinityCat.exists_simplex_of_homMk_eq
    (p := p.map (mapsPostcomp R.1 q)) (p' := p'.map (mapsPostcomp R.1 q))
    (congrArg (Truncated.mapHomotopyCategory ((truncation 2).map (mapsPostcomp R.1 q))).map hpp)
    hconst
  have hπ : InnerFibration π := ⟨fun _ _ _ ⟨i, _, _⟩ =>
    (modelCategoryQuillen.fibration_iff _).1 hfib _ (modelCategoryQuillen.horn_ι_mem_J _ i)⟩
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := InfinityCat.exists_two_simplex_of_innerFibration hπ e
    ((mapsUnderForms B.1 Y : SSet.{u}).σ 0 ((mapsUnderForms B.1 Y : SSet.{u}).δ 0 e))
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).symm τ (hτ₂.trans he) (by
      rw [SSet.σ_naturality_apply, SSet.δ_naturality_apply, ← he]
      refine hτ₀.trans (congrArg _ ?_)
      refine Eq.trans ?_ ((p.map (mapsPostcomp R.1 q)).tgt_eq).symm
      exact ((congrArg ((mapsUnderForms R.1 Y : SSet.{u}).δ 0) hconst).trans
        (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) w)).symm.trans
          (p'.map (mapsPostcomp R.1 q)).tgt_eq)
  let r := (mapsUnderForms B.1 Y : SSet.{u}).δ 1 σ
  have hr : π.app _ r = (mapsUnderForms R.1 Y : SSet.{u}).σ 0 w := by
    change π.app _ ((mapsUnderForms B.1 Y : SSet.{u}).δ 1 σ) = _
    rw [SSet.δ_naturality_apply, hσ, hτ₁]
  have hend : ∀ {h : B.1 ⟶ Z.1} (x : (mapsUnderForms B.1 Y : SSet.{u}) _⦋0⦌),
      x = (mapsPostcomp B.1 q).app _ (homEquiv' B Z (homOfMap h)) →
        mapsUnderFormsEquiv B.1 Y (op ⦋0⦌) x = (h ≫ q) ≫ constants Y (op ⦋0⦌) := by
    rintro h x rfl
    refine (mapsUnderFormsEquiv_postcomp q _ _).trans ((congrArg (· ≫ _)
      (mapsUnderFormsEquiv_homOfMap h)).trans ?_)
    rw [Category.assoc, constants_tensorFormsHom, Category.assoc]
  let H := mapsUnderFormsEquiv B.1 Y (op ⦋1⦌) r
  have h₁' : H ≫ PathForms.eval Y 1 = h₁ ≫ q := by
    refine PathForms.comp_eval_eq_of_comp_map 0 ((mapsUnderFormsEquiv_map _ r).symm.trans
      (hend _ ?_))
    refine (SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans ?_
    change (mapsUnderForms B.1 Y : SSet.{u}).δ 0 ((mapsUnderForms B.1 Y : SSet.{u}).δ 0 σ) = _
    rw [hσ₀]
    refine (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans ?_
    refine (SSet.δ_naturality_apply (mapsPostcomp B.1 q) (0 : Fin 2) K.edge).symm.trans ?_
    exact congrArg ((mapsPostcomp B.1 q).app _) (K.tgt_eq.trans (congrArg _ hb))
  refine ⟨H, ?_, ?_, h₁'⟩
  · have hH : φ ≫ H = g ≫ constants Y (op ⦋1⦌) :=
      (mapsUnderFormsEquiv_mapsPrecomp Y φ _ r).symm.trans ((congrArg _ hr).trans hw)
    have hg' : g = φ ≫ h₁ ≫ q := by
      have h' : φ ≫ H ≫ PathForms.eval Y 1 = g := by
        refine (Category.assoc φ H (PathForms.eval Y 1)).symm.trans
          ((congrArg (· ≫ PathForms.eval Y 1) hH).trans ((Category.assoc _ _ _).trans ?_))
        exact (congrArg (g ≫ ·) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
          (AlgHom.ext fun x => PathForms.eval_const 1 x)))).trans (Category.comp_id g)
      rw [← h', h₁']
    refine hH.trans ?_
    rw [hg']
    exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (Category.assoc _ _ _))
  · refine PathForms.comp_eval_eq_of_comp_map 1 ((mapsUnderFormsEquiv_map _ r).symm.trans
      (hend _ ?_))
    refine (SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans ?_
    change (mapsUnderForms B.1 Y : SSet.{u}).δ 1 ((mapsUnderForms B.1 Y : SSet.{u}).δ 2 σ) = _
    rw [hσ₂]
    refine (SSet.δ_naturality_apply (mapsPostcomp B.1 q) (1 : Fin 2) K.edge).symm.trans ?_
    exact congrArg ((mapsPostcomp B.1 q).app _) (K.src_eq.trans (congrArg _ ha))

end DerivedGeometry

end
