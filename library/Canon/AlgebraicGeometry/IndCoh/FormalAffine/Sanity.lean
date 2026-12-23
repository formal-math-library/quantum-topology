import Canon.AlgebraicGeometry.IndCoh.FormalAffine
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

universe u

open CategoryTheory Limits
open CochainComplex (mappingCone)
open CochainComplex.HomComplex (Cochain)

namespace AlgebraicGeometry.FormalAffine

variable {R : Type u} [CommRing R]

/-- The one differential of `cone(r · 𝟙_M)` from the shifted source to the target is `r`: fails
for a cone of the wrong map (a sign flip, `𝟙`, `rⁿ⁺¹`).
Catalogue: rt-con-explicit-colimit-formula. -/
theorem coneFunctor_inl_d_snd (r : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mappingCone.inl (r • 𝟙 M)).v 0 (-1) (by norm_num) ≫ ((coneFunctor r).obj M).d (-1) 0 ≫
      (mappingCone.snd (r • 𝟙 M)).v 0 0 (add_zero 0) = r • 𝟙 (M.X 0) := by
  dsimp only [coneFunctor]
  rw [mappingCone.d_snd_v _ (-1) 0 (by norm_num)]
  simp only [Int.reduceNeg, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    Linear.comp_smul, Category.comp_id, Preadditive.comp_add, mappingCone.inl_v_fst_v,
    mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]

/-- `cone(1 · 𝟙_M)` is contractible (the Koszul complex of a unit is zero): fails if the cone is
taken of a non-invertible map such as `0` or `r · 𝟙` with `r` replaced by something else.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem coneFunctor_one_contractible (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    Nonempty (Homotopy (𝟙 ((coneFunctor (1 : R)).obj M)) 0) := by
  have key : ∀ (φ : M ⟶ M) [HomologicalComplex.HasHomotopyCofiber φ], φ = 𝟙 M →
      Nonempty (Homotopy (𝟙 (mappingCone φ)) 0) := by
    rintro _ _ rfl
    exact ⟨mappingCone.homotopyToZeroOfId M⟩
  exact key _ (one_smul _ _)

/-- The transition `K(rⁿ⁺¹) → K(rⁿ)` is `r · 𝟙` on the target of the cone: fails for `𝟙`, `0`
or `r²` there.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem inr_coneSucc (r : R) (n : ℕ) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    mappingCone.inr (r ^ n • 𝟙 M) ≫ (coneSucc r n).app M =
      r • mappingCone.inr (r ^ (n + 1) • 𝟙 M) := by
  dsimp only [coneSucc, coneFunctor]
  rw [mappingCone.map, mappingCone.inr_desc]
  simp only [Linear.smul_comp, Category.id_comp]

/-- The transition `K(rⁿ⁺¹) → K(rⁿ)` is `𝟙` on the (shifted) source of the cone: fails for
`r · 𝟙` or `0` there.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem inl_coneSucc (r : R) (n : ℕ) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mappingCone.inl (r ^ n • 𝟙 M)).comp (Cochain.ofHom ((coneSucc r n).app M)) (add_zero _) =
      mappingCone.inl (r ^ (n + 1) • 𝟙 M) := by
  dsimp only [coneSucc, coneFunctor]
  rw [mappingCone.map, mappingCone.inl_desc]
  simp only [Int.reduceNeg, Cochain.id_comp]

/-- For `m = 1`: `M ⊗ K(rⁿ)` is the cone of `rⁿ`: fails if the power `n` is dropped or shifted.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem koszulCone_single (r : R) (n : ℕ) :
    koszulCone ![r] n = coneFunctor (r ^ n) :=
  rfl

/-- Degenerate `n = 0`, `m > 0`: `R₀ = 0`, so `M ⊗ K(f⁰)` is contractible: fails if `fᵢ` is
used in place of `fᵢⁿ` (or `fᵢⁿ⁺¹`).
Catalogue: rt-con-explicit-colimit-formula. -/
theorem koszulCone_zero_contractible {m : ℕ} (f : Fin (m + 1) → R)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    Nonempty (Homotopy (𝟙 ((koszulCone f 0).obj M)) 0) := by
  change Nonempty (Homotopy (𝟙 ((coneFunctor (f 0 ^ 0)).obj ((koszulCone (Fin.tail f) 0).obj M))) 0)
  rw [pow_zero]
  exact coneFunctor_one_contractible _

/-- Case `m = 1`: the Koszul transition is the cone transition: fails for a sign or a zero on
the last factor.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem koszulConeSucc_single_app (r : R) (n : ℕ) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (koszulConeSucc ![r] n).app M = (coneSucc r n).app M := by
  change (coneSucc r n).app M ≫ (coneFunctor (r ^ (n + 1))).map (𝟙 M) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- `RHom(K(fⁿ), M) = (M ⊗ K(fⁿ))[-m]`: degree `i` reads degree `i - m` of the Koszul cone;
fails for the shift `[m]`.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem shriekTower_obj_X {m : ℕ} (f : Fin m → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    (((shriekTower f).obj n).obj M).X i = ((koszulCone f n).obj M).X (i - m) :=
  rfl

/-- `RHom_R(K(rⁿ), N)` for a module `N` in degree `0` lives in degrees `[0, 1]`, so it
vanishes in degree `-1`: fails for the shift `[m]` (degrees `[-2, -1]`) or no shift.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem shriekTower_single_isZero_X_neg_one (r : R) (n : ℕ) (N : ModuleCat.{u} R) :
    IsZero ((((shriekTower ![r]).obj n).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).X (-1)) := by
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((mappingCone (r ^ n • 𝟙 ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    N))).X (-2)) = 0
  rw [← mappingCone.id_X _ (-2) (-1) (by norm_num),
    (HomologicalComplex.isZero_single_obj_X _ 0 N (-1) (by norm_num)).eq_of_tgt
      ((mappingCone.fst _).1.v _ _ _) 0,
    (HomologicalComplex.isZero_single_obj_X _ 0 N (-2) (by norm_num)).eq_of_tgt
      ((mappingCone.snd _).v _ _ _) 0]
  simp only [Int.reduceNeg, zero_comp, add_zero]

/-- The transitions of the tower are the shifted Koszul transitions: fails for a tower with other
transitions (zero, or unshifted).
Catalogue: rt-con-explicit-colimit-formula. -/
theorem shriekTower_map_succ {m : ℕ} (f : Fin m → R) (n : ℕ) :
    (shriekTower f).map (homOfLE (n.le_add_right 1)) =
      Functor.whiskerRight (koszulConeSucc f n) (shiftFunctor _ (-(m : ℤ))) :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- `Γ(Spec R, −)` is restriction of scalars: `e` acts through `algebraMap e R`, in place.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem globalSections_smul (e : Type u) [CommRing e] [Algebra e R]
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) (c : e) (x : ((globalSections e).obj M).X i) :
    c • x = (show ((globalSections e).obj M).X i from algebraMap e R c • (show M.X i from x)) :=
  rfl

/-- `Γ(Spec R, −)` keeps the differential of `M` in place: fails for a shifted or re-signed
complex.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem globalSections_d_apply (e : Type u) [CommRing e] [Algebra e R]
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) (x : M.X i) :
    (((globalSections e).obj M).d i j).hom x = (M.d i j).hom x :=
  rfl

/-- For `m = 0` the transitions of the tower are identities. -/
theorem shriekTower_zero_map (n : ℕ) :
    (shriekTower (![] : Fin 0 → R)).map (homOfLE (n.le_add_right 1)) = 𝟙 _ := by
  rw [shriekTower_map_succ]
  exact NatTrans.ext (funext fun M =>
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-((0 : ℕ) : ℤ))).map_id M)

/-- For `m = 0` the tower is constant, with colimit its first term. -/
noncomputable def towerZeroCocone : Cocone (shriekTower (![] : Fin 0 → R)) where
  pt := 𝟭 _ ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-((0 : ℕ) : ℤ))
  ι := NatTrans.ofSequence (fun _ => 𝟙 _) (fun n => by
    rw [shriekTower_zero_map]; rfl)

/-- `towerZeroCocone` is a colimit cocone. -/
noncomputable def towerZeroCoconeIsColimit : IsColimit (towerZeroCocone (R := R)) where
  desc s := s.ι.app 0
  fac s n := by
    have h : ∀ n, s.ι.app n = s.ι.app 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih, ← s.w (homOfLE (n.le_add_right 1)), shriekTower_zero_map]
        exact (Category.id_comp _).symm
    exact (Category.id_comp _).trans (h n).symm
  uniq s g h := (Category.id_comp g).symm.trans (h 0)

/-- Degenerate `m = 0` (`Y = Spec R`): sections with support on `Y` is the identity: fails for a
colimit of the wrong diagram or a stray shift.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem localCohomology_zero :
    Nonempty (localCohomology (![] : Fin 0 → R) ≅ 𝟭 _) :=
  ⟨colimit.isoColimitCocone ⟨_, towerZeroCoconeIsColimit (R := R)⟩ ≪≫ Functor.leftUnitor _ ≪≫
    shiftFunctorZero' _ (-((0 : ℕ) : ℤ)) (by norm_num)⟩

section SingleZero

variable (N : ModuleCat.{u} R)

/-- The degree `i` term at `M` of the colimit of a tower of endofunctors of complexes is
the colimit of the degree `i` terms. -/
noncomputable def towerColimitXIsColimit (F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ ⥤
    CochainComplex (ModuleCat.{u} R) ℤ) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    IsColimit (((evaluation _ _).obj M ⋙ HomologicalComplex.eval _ _ i).mapCocone
      (colimit.cocone F)) :=
  isColimitOfPreserves _ (colimit.isColimit F)

/-- In degree `0` the transition of `cone(0ⁿ · 𝟙)` on `N` is zero (the target part is
multiplied by `0`, the source part `N.X 1` vanishes). -/
theorem coneSucc_zero_single_f_zero (n : ℕ) (k : ℤ) (hk : k = 0) :
    ((coneSucc (0 : R) n).app ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).f k =
      0 := by
  subst hk
  refine mappingCone.ext_from _ 1 0 (by norm_num) ?_ ?_
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 N 1 (by norm_num)).eq_of_src _ _
  · have h := HomologicalComplex.congr_hom (inr_coneSucc (0 : R) n
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) 0
    refine h.trans (Eq.trans ?_ comp_zero.symm)
    simp only [zero_smul, HomologicalComplex.zero_f]
    rfl

/-- `(i∞)^!` of `N` vanishes in degree `1` for `f = (0)`: the degree `1` terms of the
tower are the target copies of `N`, with transitions `0 · 𝟙`. -/
theorem localCohomology_single_zero_isZero_X_one :
    IsZero (((localCohomology ![(0 : R)]).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).X 1) := by
  rw [IsZero.iff_id_eq_zero]
  refine (towerColimitXIsColimit (shriekTower ![(0 : R)]) _ 1).hom_ext fun n => ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ comp_zero.symm)
  change ((colimit.ι (shriekTower ![(0 : R)]) n).app _).f 1 = 0
  rw [← colimit.w (shriekTower ![(0 : R)]) (homOfLE (n.le_add_right 1)), NatTrans.comp_app,
    HomologicalComplex.comp_f, shriekTower_map_succ, Functor.whiskerRight_app,
    CochainComplex.shiftFunctor_map_f', koszulConeSucc_single_app,
    coneSucc_zero_single_f_zero N n _ (by norm_num)]
  exact zero_comp

/-- Example `f = (0)` (`m = 1`, `Y = Spec R`): `(i∞)^!` of a module `N` in degree `0` has no `H¹`:
fails for a single stage `RHom(K(0ⁿ), N)`, `n ≥ 1`, whose `H¹` is `N`, and for the shift `[m]`.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem localCohomology_single_zero_exactAt_one :
    ((localCohomology ![(0 : R)]).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).ExactAt 1 :=
  ShortComplex.exact_of_isZero_X₂ _ (localCohomology_single_zero_isZero_X_one N)

/-- `(i∞)^!` of `N` vanishes in degree `-1` for `f = (0)`. -/
theorem localCohomology_single_zero_isZero_X_neg_one :
    IsZero (((localCohomology ![(0 : R)]).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).X (-1)) := by
  rw [IsZero.iff_id_eq_zero]
  exact (towerColimitXIsColimit (shriekTower ![(0 : R)]) _ (-1)).hom_ext fun n =>
    (shriekTower_single_isZero_X_neg_one 0 n N).eq_of_src _ _

/-- `cone(φ)` of an endomorphism `φ` of `N` in degree `0` is `N` in degree `-1`. -/
noncomputable def coneXNegOneIso
    (φ : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N ⟶
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) :
    (mappingCone φ).X (-1) ≅ ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N).X 0 where
  hom := (mappingCone.fst φ).1.v (-1) 0 (by norm_num)
  inv := (mappingCone.inl φ).v 0 (-1) (by norm_num)
  hom_inv_id := by
    rw [← mappingCone.id_X φ (-1) 0 (by norm_num),
      (HomologicalComplex.isZero_single_obj_X _ 0 N (-1) (by norm_num)).eq_of_tgt
        ((mappingCone.snd φ).v _ _ _) 0, zero_comp, add_zero]
  inv_hom_id := mappingCone.inl_v_fst_v φ 0 (-1) (by norm_num)

/-- In degree `-1` the transition of `cone(0ⁿ · 𝟙)` on `N` is an isomorphism (it is `𝟙`
on the source part `N`). -/
theorem isIso_coneSucc_zero_single_f (n : ℕ) (k : ℤ) (hk : k = -1) :
    IsIso (((coneSucc (0 : R) n).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).f k) := by
  subst hk
  have : ((coneSucc (0 : R) n).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).f (-1) =
      (coneXNegOneIso N _).hom ≫ (coneXNegOneIso N _).inv := by
    refine mappingCone.ext_from _ 0 (-1) (by norm_num) ?_ ?_
    · have h := Cochain.congr_v (inl_coneSucc (0 : R) n
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) 0 (-1) (by norm_num)
      rw [Cochain.comp_zero_cochain_v] at h
      exact h.trans (mappingCone.inl_v_fst_v_assoc _ 0 (-1) (by norm_num) _).symm
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 N (-1) (by norm_num)).eq_of_src _ _
  rw [this]
  exact Iso.isIso_hom (coneXNegOneIso N _ ≪≫ (coneXNegOneIso N _).symm)

/-- For `f = (0)` (`m = 1`, `Y = Spec R`): `H⁰` of `(i∞)^!` of a module `N` in degree `0` is
`N`: fails for the stage `n = 0` (`K(f⁰)` contractible, `H⁰ = 0`) and for the shift `[m]`.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem localCohomology_single_zero_homology_zero :
    Nonempty ((((localCohomology ![(0 : R)]).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)).homology 0) ≅ N) := by
  let G := shriekTower ![(0 : R)] ⋙ ((evaluation _ _).obj
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) ⋙ HomologicalComplex.eval _ _ 0)
  have hsucc : ∀ j : ℕ, IsIso (G.map (homOfLE (j.le_add_right 1))) := fun j => by
    change IsIso ((((shriekTower ![(0 : R)]).map (homOfLE (j.le_add_right 1))).app _).f 0)
    rw [shriekTower_map_succ, Functor.whiskerRight_app, CochainComplex.shiftFunctor_map_f',
      koszulConeSucc_single_app]
    exact isIso_coneSucc_zero_single_f N j _ (by norm_num)
  have hle : ∀ i j : ℕ, ∀ h : i ≤ j, IsIso (G.map (homOfLE h)) := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => rw [Subsingleton.elim (homOfLE _) (𝟙 i), G.map_id]; infer_instance
    | succ j hij ih =>
      rw [Subsingleton.elim (homOfLE _) (homOfLE hij ≫ homOfLE (j.le_add_right 1)), G.map_comp]
      have := hsucc j
      infer_instance
  have : ∀ (i j : ℕ) (f : i ⟶ j), IsIso (G.map f) := fun i j f => by
    rw [Subsingleton.elim f (homOfLE (leOfHom f))]
    exact hle i j _
  let e : G.obj 0 ≅ ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N).X 0 :=
    CochainComplex.shiftFunctorObjXIso (mappingCone ((0 : R) ^ 0 •
      𝟙 ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N))) (-((1 : ℕ) : ℤ)) 0 (-1)
      (by norm_num) ≪≫ coneXNegOneIso N _
  exact ⟨(HomologicalComplex.isoHomologyπ _ (-1) 0
      (by simp only [CochainComplex.prev, zero_sub, Int.reduceNeg])
      ((localCohomology_single_zero_isZero_X_neg_one N).eq_of_src _ _)).symm ≪≫
    HomologicalComplex.iCyclesIso _ 0 1 (by simp only [CochainComplex.next, zero_add])
      ((localCohomology_single_zero_isZero_X_one N).eq_of_tgt _ _) ≪≫
    (towerColimitXIsColimit _ _ 0).coconePointUniqueUpToIso
      (colimitOfDiagramInitial isInitialBot G) ≪≫ e ≪≫
    HomologicalComplex.singleObjXSelf _ _ N⟩

end SingleZero

/-- (7.21): `Γ_!(Y, −) = Γ(Spec R, −) ∘ (i∞)^!`.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem gammaShriek_eq (e : Type u) [CommRing e] [Algebra e R] {m : ℕ} (f : Fin m → R) :
    gammaShriek e f = localCohomology f ⋙ globalSections e :=
  rfl

/-- Degenerate `m = 0`: `Γ_!(Spec R, −) = Γ(Spec R, −)`: fails for an extra dualising shift or a
different colimit.
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
theorem gammaShriek_zero (e : Type u) [CommRing e] [Algebra e R] :
    Nonempty (gammaShriek e (![] : Fin 0 → R) ≅ globalSections e) :=
  ⟨Functor.isoWhiskerRight localCohomology_zero.some _ ≪≫ Functor.leftUnitor _⟩

/-- Agreement (7.21) = (7.23): `Γ(Spec R, colimₙ −) ≅ colimₙ Γ(Yₙ, −)`: fails if either side
takes a different stage, colimit or shift.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem gammaShriek_iso_gammaShriekColimit (e : Type u) [CommRing e] [Algebra e R] {m : ℕ}
    (f : Fin m → R) : Nonempty (gammaShriek e f ≅ gammaShriekColimit e f) :=
  have : PreservesColimitsOfShape ℕ (globalSections (R := R) e) := by
    unfold globalSections; infer_instance
  ⟨(colimitCompWhiskeringRightIsoColimitComp (globalSections e) (shriekTower f)).symm⟩

/-- Degenerate `m = 0` of (7.23): `colimₙ Γ(Yₙ, −) = Γ(Spec R, −)`.
Catalogue: rt-con-explicit-colimit-formula. -/
theorem gammaShriekColimit_zero (e : Type u) [CommRing e] [Algebra e R] :
    Nonempty (gammaShriekColimit e (![] : Fin 0 → R) ≅ globalSections e) :=
  ⟨(gammaShriek_iso_gammaShriekColimit e _).some.symm ≪≫ (gammaShriek_zero e).some⟩

end AlgebraicGeometry.FormalAffine
