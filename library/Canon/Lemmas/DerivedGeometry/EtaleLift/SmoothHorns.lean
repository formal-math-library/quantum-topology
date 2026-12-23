import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.EtaleLift.LiftZeroHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCoCartesian
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.InfinityCat.CoherentLowHorns

/-!
# Smooth cell extensions lift horns of dimension two and three

Let `E` be a cell extension of a semifree algebra `R` whose derivation tests of positive degree
are null.  A map on `H₀` compatible with a map out of `R` lifts to `E`, and two lifts with the same
effect on `H₀` are joined by a homotopy over any given one on `R`.  So horns `Λ[2, 0]` and
`Λ[3, 0]` of the infinity-category of semifree algebras with first edge `R ⟶ E` lift over the
nerve of commutative algebras.

## Main results

* `DerivedGeometry.CellExtension.liftsInitialHorn`: the lifting.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet CommDGAlgCat

noncomputable section


namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The face of a path is its value at the vertex of the face. -/
theorem comp_map_δ_eq_iff {R S : CommDGAlgCat.{u} k} (i : Fin 2)
    (H : R ⟶ (tensorForms S).obj (op ⦋1⦌)) (f : R ⟶ S) :
    H ≫ (tensorForms S).map (SimplexCategory.δ i).op = f ≫ constants S (op ⦋0⦌) ↔
      H ≫ PathForms.eval S ((SimplexCategory.δ i).toOrderHom 0) = f := by
  refine ⟨PathForms.comp_eval_eq_of_comp_map i, fun h => ?_⟩
  have e : H ≫ (tensorForms S).map (SimplexCategory.δ i).op =
      (H ≫ (tensorForms S).map (SimplexCategory.δ i).op ≫ pointValue S) ≫
        constants S (op ⦋0⦌) := by
    rw [Category.assoc, Category.assoc, pointValue_comp_constants, Category.comp_id]
  rw [e, ← PathForms.comp_eval_eq_of_comp_map i e, h]

variable {R X Z : (semifreeAlgebras k).Obj} [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A map out of a semifree algebra over a map `β` on `H₀` has the effect of `β` on classes. -/
theorem zeroHomologyMap_pointValue_of_over
    {β : (semifreeZeroHomology k).obj X ⟶ (semifreeZeroHomology k).obj Z} {φ : (sHom X Z) _⦋0⦌}
    (hφ : CoherentNerve.Over (semifreeZeroHomology k) β φ) :
    zeroHomologyMap (underlyingMap φ.1 ≫ pointValue Z.1) =
      (zeroHomologyPointEquiv Z.1).toAlgHom.comp
        (AlgHom.comp (β.hom) (zeroHomologyMap (constants X.1 (op ⦋0⦌)))) := by
  refine zeroHomology_hom_ext fun c => ?_
  exact congrArg (zeroHomologyPointEquiv Z.1) (toZeroHomology_underlyingMap hφ c)

/-- If maps on `H₀` lift along `ι` and two lifts with the same effect on `H₀` are joined over
every homotopy on `R`, then horns `Λ[2, 0]` and `Λ[3, 0]` with first edge `ι` lift over the nerve
of commutative algebras. -/
theorem liftsInitialHorn_semifreeHom (ι : R.1 ⟶ X.1)
    (hvert : ∀ (Z : (semifreeAlgebras k).Obj)
      (β : (semifreeZeroHomology k).obj X ⟶ (semifreeZeroHomology k).obj Z) (φ : (sHom R Z) _⦋0⦌),
      CoherentNerve.Over (semifreeZeroHomology k)
        ((semifreeZeroHomology k).map (semifreeHom ι) ≫ β) φ →
      ∃ ψ : (sHom X Z) _⦋0⦌, ι ≫ underlyingMap ψ.1 = underlyingMap φ.1 ∧
        CoherentNerve.Over (semifreeZeroHomology k) β ψ)
    (hedge : ∀ (Z : (semifreeAlgebras k).Obj) (F₀ F₁ : X.1 ⟶ Z.1) (g : R.1 ⟶ PathForms.obj Z.1),
      g ≫ PathForms.eval Z.1 0 = ι ≫ F₀ → g ≫ PathForms.eval Z.1 1 = ι ≫ F₁ →
      mapZeroHomology F₀ = mapZeroHomology F₁ →
      ∃ H : X.1 ⟶ PathForms.obj Z.1, ι ≫ H = g ∧
        H ≫ PathForms.eval Z.1 0 = F₀ ∧ H ≫ PathForms.eval Z.1 1 = F₁)
    {n : ℕ} (hn : n ≤ 1) :
    InfinityCat.LiftsInitialHorn (dgAlgebraPiZero k) n
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (semifreeHom ι))) := by
  have : ∀ Z : (semifreeAlgebras k).Obj, KanComplex (sHom R Z) := fun Z =>
    kanComplex_mapsUnderForms Z.1 R.2
  refine CoherentNerve.liftsInitialHorn_of_boundary_lift.{u, u + 1, u}
    (C := (semifreeAlgebras k).Obj) (semifreeZeroHomology k) isConstantOnEdges_semifreeZeroHomology
    (dgAlgebraPiZero k) (fun _ _ => rfl) (semifreeHom ι) n fun Z β m hm g σ hg hσ hgσ => ?_
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · obtain ⟨ψ, hψ, hψo⟩ := hvert Z β (SSet.yonedaEquiv σ) (hσ _ _)
    refine ⟨SSet.yonedaEquiv.symm ψ, boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_, fun d s => ?_⟩
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv R.1 Z.1 (op ⦋0⦌)).injective
      exact (underlyingMap_sPrecomp ι Z _ ψ).trans hψ
    · obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
      rw [show (SSet.yonedaEquiv.symm ψ).app d (stdSimplex.objEquiv.symm θ) =
        (sHom X Z).map θ.op ψ from rfl]
      exact hψo.map _
  let h : Fin 2 → (X.1 ⟶ (tensorForms Z.1).obj (op ⦋0⦌)) := fun j =>
    underlyingMap (SSet.yonedaEquiv (boundary.ι j ≫ g)).1
  let H₀ : R.1 ⟶ (tensorForms Z.1).obj (op ⦋1⦌) := underlyingMap (SSet.yonedaEquiv σ).1
  have hι : ∀ j, H₀ ≫ (tensorForms Z.1).map (SimplexCategory.δ j).op = ι ≫ h j := fun j => by
    refine ((underlyingMap_sPrecomp (E := X) ι Z _ _).symm.trans
      ((congrArg (fun x : (sHom R Z) _⦋0⦌ => underlyingMap x.1) ?_).trans
        (underlyingMap_sHom_map _ _))).symm
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hgσ, boundary.ι_ι_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have hev : ∀ j, H₀ ≫ PathForms.eval Z.1 ((SimplexCategory.δ j).toOrderHom 0) =
      ι ≫ h j ≫ pointValue Z.1 := fun j => (comp_map_δ_eq_iff j H₀ _).1 (by
    rw [hι, Category.assoc, Category.assoc, pointValue_comp_constants, Category.comp_id])
  have hzero : mapZeroHomology (h 1 ≫ pointValue Z.1) = mapZeroHomology (h 0 ≫ pointValue Z.1) := by
    rw [mapZeroHomology_eq_zeroHomologyMap, mapZeroHomology_eq_zeroHomologyMap]
    exact (zeroHomologyMap_pointValue_of_over (φ := SSet.yonedaEquiv (boundary.ι 1 ≫ g))
      (hg _ _)).trans (zeroHomologyMap_pointValue_of_over
        (φ := SSet.yonedaEquiv (boundary.ι 0 ≫ g)) (hg _ _)).symm
  obtain ⟨H, hH, hH₀, hH₁⟩ := hedge Z (h 1 ≫ pointValue Z.1) (h 0 ≫ pointValue Z.1) H₀
    (hev 1) (hev 0) hzero
  have hv₀ : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = (1 : Fin 2) := by decide
  have hv₁ : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = (0 : Fin 2) := by decide
  have hp : ∀ j : Fin 2, h j = (h j ≫ pointValue Z.1) ≫ constants Z.1 (op ⦋0⦌) := fun j => by
    rw [Category.assoc, pointValue_comp_constants, Category.comp_id]
  let H' : X.1 ⟶ (tensorForms Z.1).obj (op ⦋1⦌) := H
  have hf : ∀ j : Fin 2, H' ≫ (tensorForms Z.1).map (SimplexCategory.δ j).op = h j := by
    rw [Fin.forall_fin_two]
    constructor
    · exact ((comp_map_δ_eq_iff 0 H' _).2 (by rw [hv₀]; exact hH₁)).trans (hp 0).symm
    · exact ((comp_map_δ_eq_iff 1 H' _).2 (by rw [hv₁]; exact hH₀)).trans (hp 1).symm
  let τ : (sHom X Z) _⦋1⦌ := (mapsUnderFormsEquiv X.1 Z.1 (op ⦋1⦌)).symm H'
  have hτ : underlyingMap τ.1 = H' :=
    (mapsUnderFormsEquiv X.1 Z.1 (op ⦋1⦌)).apply_symm_apply H'
  have hface : ∀ j, boundary.ι j ≫ ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm τ = boundary.ι j ≫ g := by
    intro j
    apply SSet.yonedaEquiv.injective
    rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv X.1 Z.1 (op ⦋0⦌)).injective
    show underlyingMap ((sHom X Z).map (SimplexCategory.δ j).op τ).1 = h j
    rw [underlyingMap_sHom_map, hτ]
    exact hf j
  refine ⟨SSet.yonedaEquiv.symm τ, boundary.hom_ext hface, SSet.yonedaEquiv.injective ?_,
    fun d s => ?_⟩
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv R.1 Z.1 (op ⦋1⦌)).injective
    exact (underlyingMap_sPrecomp ι Z _ τ).trans ((congrArg _ hτ).trans hH)
  · obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    refine CoherentNerve.Over.map ?_ θ.op
    refine (CoherentNerve.over_iff_vertices _ _ _).2 fun i => ?_
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj.symm
    have hl : SimplexCategory.const ⦋0⦌ ⦋1⦌ (j.succAbove l) =
        SimplexCategory.const ⦋0⦌ ⦋0⦌ l ≫ SimplexCategory.δ j :=
      (SimplexCategory.const_comp _ (SimplexCategory.δ j) l).symm
    rw [hl, op_comp, Functor.map_comp_apply]
    have hj' := congrArg SSet.yonedaEquiv (hface j)
    rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at hj'
    change CoherentNerve.Over _ _ ((sHom X Z).map _
      ((sHom X Z).δ j τ))
    rw [hj']
    exact (hg _ _).map _

namespace CellExtension

variable (E : CellExtension R.1)

variable {E} (GA : FreeGenerators E.total)

/-- A map on `H₀` lifts to a map out of the extension under a given one. -/
theorem exists_vertex_lift (hT : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j)
    (β : (semifreeZeroHomology k).obj E.semifreeTotal ⟶ (semifreeZeroHomology k).obj Z)
    (φ : (sHom R Z) _⦋0⦌)
    (hφ : CoherentNerve.Over (semifreeZeroHomology k)
      ((semifreeZeroHomology k).map (semifreeHom (E := E.semifreeTotal) E.incl) ≫ β) φ) :
    ∃ ψ : (sHom E.semifreeTotal Z) _⦋0⦌, E.incl ≫ underlyingMap ψ.1 = underlyingMap φ.1 ∧
      CoherentNerve.Over (semifreeZeroHomology k) β ψ := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨GZ⟩ := FreeGenerators.nonempty_of_isSemifree Z.2
  let T := (tensorForms Z.1).obj (op ⦋0⦌)
  let β' : ((tensorForms E.total).obj (op ⦋0⦌)).zeroHomology →ₐ[k] T.zeroHomology := β.hom
  obtain ⟨F, hF, hFβ⟩ := exists_lift_zeroHomology GA GZ (fun m hm a ha => GR.eq_zero_of_neg hm ha)
    (underlyingMap φ.1 ≫ pointValue Z.1)
    ((zeroHomologyPointEquiv Z.1).toAlgHom.comp
      (β'.comp (zeroHomologyMap (constants E.total (op ⦋0⦌))))) (by
        rw [mapZeroHomology_eq_zeroHomologyMap, mapZeroHomology_eq_zeroHomologyMap,
          zeroHomologyMap_pointValue_of_over hφ]
        refine zeroHomology_hom_ext fun c => ?_
        refine congrArg (zeroHomologyPointEquiv Z.1) (congrArg β' ?_)
        refine congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_)
        exact (congrArg (fun g : R.1 ⟶ (tensorForms E.total).obj (op ⦋0⦌) => g.hom.toAlgHom c.1)
          (CommDGAlgCat.tensorLeft_tensorMap E.incl (𝟙 _))).symm)
    fun j hj => hT j (le_trans (by norm_num) hj)
  let ψ : (sHom E.semifreeTotal Z) _⦋0⦌ :=
    (mapsUnderFormsEquiv E.total Z.1 (op ⦋0⦌)).symm (F ≫ constants Z.1 (op ⦋0⦌))
  have hψ : underlyingMap ψ.1 = F ≫ constants Z.1 (op ⦋0⦌) :=
    (mapsUnderFormsEquiv E.total Z.1 (op ⦋0⦌)).apply_symm_apply _
  refine ⟨ψ, ?_, (CoherentNerve.over_zero_iff _ _ _).2 ?_⟩
  · rw [hψ, ← Category.assoc, hF, Category.assoc, pointValue_comp_constants, Category.comp_id]
  · refine semifreeZeroHomology_map_vertex_eq ψ β fun c => ?_
    apply (zeroHomologyPointEquiv Z.1).injective
    rw [hψ]
    rw [mapZeroHomology_eq_zeroHomologyMap] at hFβ
    refine Eq.trans ?_ (DFunLike.congr_fun hFβ (CommDGAlgCat.toZeroHomology _ c))
    refine congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_)
    exact congrArg (fun g : E.total ⟶ Z.1 => g.hom.toAlgHom c.1)
      (show (F ≫ constants Z.1 (op ⦋0⦌)) ≫ pointValue Z.1 = F by
        rw [Category.assoc, constants_comp_pointValue, Category.comp_id])

/-- **Horns `Λ[2, 0]` and `Λ[3, 0]` with first edge the extension lift over the nerve of
commutative algebras.** -/
theorem liftsInitialHorn (hT : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j) {n : ℕ}
    (hn : n ≤ 1) :
    InfinityCat.LiftsInitialHorn (dgAlgebraPiZero k) n
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (semifreeHom (R := R) (E := E.semifreeTotal) E.incl))) := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  refine liftsInitialHorn_semifreeHom (X := E.semifreeTotal) E.incl
    (fun Z β φ hφ => exists_vertex_lift GA hT β φ hφ) (fun Z F₀ F₁ g h₀ h₁ h => ?_) hn
  obtain ⟨GZ⟩ := FreeGenerators.nonempty_of_isSemifree Z.2
  exact exists_homotopy_extending GA GZ (fun m hm a ha => GR.eq_zero_of_neg hm ha) F₀ F₁ g h₀ h₁ h
    hT

end CellExtension

end DerivedGeometry

end
