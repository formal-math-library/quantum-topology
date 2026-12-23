import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.DGModule.Heart

/-!
# Homotopy of the mapping spaces of semifree modules

A simplex of maps from `M` to `N` is a cycle of maps of degree zero from `M` into the forms with
coefficients in `N`.  A homotopy of such a cycle with values in the forms killed by every face is
lifted through the face `0` generator by generator, so a simplex without faces is the face `0` of
one with all other faces zero as soon as the cycle is a boundary.

If `R` has no elements of negative degree, `M` no homology in negative degrees and `N` none in
positive degrees, the spheres of positive dimension in the space of maps are filled, and two
maps are joined by an edge exactly when they agree on `H₀`.

## Main results

* `DerivedGeometry.DGModule.levelHom_bijective_zero`: the vertices are the maps of modules.
* `DerivedGeometry.DGModule.exists_faceZero_eq_of_homD`.
* `DerivedGeometry.DGModule.exists_boundary_filler`: the spheres of positive dimension fill.
* `DerivedGeometry.DGModule.exists_edge`, `DerivedGeometry.DGModule.homologyMap_eq_of_edge`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

namespace DerivedGeometry

namespace DGModule

variable {k : Type u} [CommRing k]

section General

variable {A : DGAlgCat.{u} k} {P Q : DGModule A}

/-- The differential of a map of degree one is a cycle of degree zero. -/
theorem homD_one_mem_homCycles {h : P.carrier →+ Q.carrier} (hh : h ∈ gradedHom P Q 1) :
    homD P Q 1 h ∈ homCycles P Q 0 :=
  ⟨by simpa using homD_mem P Q hh, by simpa using homD_homD P Q 1 h⟩

/-- A map of degree zero is linear. -/
theorem gradedHom_zero_smul {f : P.carrier →+ Q.carrier} (hf : f ∈ gradedHom P Q 0)
    (a : A.carrier) (x : P.carrier) : f (a • x) = a • f x := by
  rw [map_smul_twist hf, Twist.twistPow, if_pos Even.zero, AddMonoidHom.id_apply]

/-- A map of dg modules, as a cycle of degree zero in the complex of maps. -/
def homCycleOfHom (f : P ⟶ Q) : homCycles P Q 0 :=
  ⟨f.toLinearMap.toAddMonoidHom, ⟨fun hx => by rw [add_zero]; exact f.map_mem hx,
    fun _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact f.toLinearMap.map_smul _ x⟩, AddMonoidHom.ext fun x => by
      simp [f.map_d]⟩

variable {R : CommDGAlgCat.{u} k} {U V W : DGModule R.obj}

/-- The map on `H₀` of a map of dg modules. -/
noncomputable def homologyMap (f : U ⟶ V) :
    U.homology 0 →ₗ[CommDGAlgCat.zeroHomology R] V.homology 0 :=
  cycleHomologyMap (homCycleOfHom f)

theorem homologyMap_id : homologyMap (𝟙 U) = LinearMap.id := LinearMap.ext fun c => by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  rfl

theorem homologyMap_comp (f : U ⟶ V) (g : V ⟶ W) :
    homologyMap (f ≫ g) = (homologyMap g).comp (homologyMap f) := LinearMap.ext fun c => by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  rfl

end General

variable {R : CommDGAlgCat.{u} k} {M N : SemifreeModule R.obj} {d e : SimplexCategoryᵒᵖ}

/-- The inclusion of a module into the forms with coefficients in it. -/
noncomputable abbrev toLevel (N : SemifreeModule R.obj) (d : SimplexCategoryᵒᵖ) :
    N.toDGModule.carrier →+ (levelMod N d).toDGModule.carrier :=
  N.toBaseChange ((constIncl R).app d).hom

/-- The simplex of maps with the values of a cycle of degree zero on the generators. -/
noncomputable def homCycleLevelHom (F : homCycles M.toDGModule (levelModule N d) 0) :
    LevelHom M N d :=
  (levelMod M d).lift (fun i => F.1 (M.gen i).val)
    (fun i => apply_mem_of_mem_homCycles F.2 (M.gen_mem i))
    (fun i => by
      refine (d_apply_of_mem_homCycles F.2 (M.gen i).val).trans ?_
      refine (congrArg F.1 ((M.d_gen i).trans (M.apply_eq_extend (𝟙 M.toDGModule) _))).trans ?_
      exact M.map_extend ((constIncl R).app d).hom (P := M.toDGModule)
        (Q := (levelMod N d).toDGModule) F.1 (gradedHom_zero_smul F.2.1) _ _)

theorem homCycleLevelHom_gen (F : homCycles M.toDGModule (levelModule N d) 0) (i : M.basis) :
    (homCycleLevelHom F).toLinearMap ((levelMod M d).gen i).val = F.1 (M.gen i).val :=
  (levelMod M d).lift_gen _ _ _ i

theorem toLevel_d (x : M.toDGModule.carrier) :
    toLevel M d (M.toDGModule.d x) = (levelMod M d).toDGModule.d (toLevel M d x) :=
  M.toBaseChange_d _ x

theorem toLevel_smul (a : R.obj.carrier) (x : M.toDGModule.carrier) :
    toLevel M d (a • x) = ((constIncl R).app d).hom.toAlgHom a • toLevel M d x :=
  M.toBaseChange_smul _ a x

theorem toLevel_mem {n : ℤ} {x : M.toDGModule.carrier} (hx : x ∈ M.toDGModule.deg n) :
    toLevel M d x ∈ (levelMod M d).toDGModule.deg n :=
  M.toBaseChange_mem _ hx

theorem toLevel_gen (i : M.basis) :
    toLevel M d (M.gen i).val = ((levelMod M d).gen i).val :=
  SemifreeModule.toBaseChange_gen _ i

theorem restrictLevel_toLevel (f : d ⟶ e) (x : N.toDGModule.carrier) :
    restrictLevel f N (toLevel N d x) = toLevel N e x :=
  restrictLevel_toBaseChange f x

theorem levelHom_toLevel (g : M.toDGModule ⟶ N.toDGModule) (x : M.toDGModule.carrier) :
    (levelHom g d).toLinearMap (toLevel M d x) = toLevel N d (g.toLinearMap x) :=
  SemifreeModule.baseChangeHom_toBaseChange _ g x

/-- A simplex of maps, as an additive map into the forms. -/
noncomputable def levelValues (g : LevelHom M N d) :
    M.toDGModule.carrier →+ (levelModule N d).carrier :=
  g.toLinearMap.toAddMonoidHom.comp (toLevel M d)

theorem levelValues_mem (g : LevelHom M N d) :
    levelValues g ∈ gradedHom M.toDGModule (levelModule N d) 0 :=
  ⟨fun hx => by rw [add_zero]; exact g.map_mem (toLevel_mem hx), fun {_ a} _ x => by
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact (congrArg g.toLinearMap (toLevel_smul a x)).trans (g.toLinearMap.map_smul _ _)⟩

theorem homD_levelValues (g : LevelHom M N d) :
    homD M.toDGModule (levelModule N d) 0 (levelValues g) = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
  exact sub_eq_zero.2 ((g.map_d (toLevel M d x)).symm.trans
    (congrArg g.toLinearMap (toLevel_d x).symm))

/-- A simplex of maps, as a cycle of maps of degree zero into the forms. -/
noncomputable def levelHomCycle (g : LevelHom M N d) :
    homCycles M.toDGModule (levelModule N d) 0 :=
  ⟨levelValues g, levelValues_mem g, homD_levelValues g⟩

theorem levelHomCycle_gen (g : LevelHom M N d) (i : M.basis) :
    (levelHomCycle g).1 (M.gen i).val = g.toLinearMap ((levelMod M d).gen i).val :=
  congrArg g.toLinearMap (SemifreeModule.toBaseChange_gen _ i)

/-- The cycle of a pullback is the restricted cycle. -/
theorem levelHomCycle_pullbackMap (f : d ⟶ e) (g : LevelHom M N d)
    (x : M.toDGModule.carrier) :
    (levelHomCycle (pullbackMap f g)).1 x = restrictModule N f ((levelHomCycle g).1 x) :=
  (congrArg (pullbackMap f g).toLinearMap (restrictLevel_toBaseChange f x).symm).trans
    (pullbackMap_restrictLevel f g _)

variable (f : d ⟶ e)

/-- Restriction of a map of degree `p` into forms has degree `p`. -/
theorem restrictModule_comp_mem {p : ℤ} {F : M.toDGModule.carrier →+ (levelModule N d).carrier}
    (hF : F ∈ gradedHom M.toDGModule (levelModule N d) p) :
    (restrictModule N f).comp F ∈ gradedHom M.toDGModule (levelModule N e) p :=
  ⟨fun hx => N.baseChangeMap_mem _ (hF.1 hx), fun ha x => by
    show restrictModule N f (F (_ • x)) = _
    rw [hF.2 ha, map_zsmul, restrictModule_smul]
    rfl⟩

/-- Restriction commutes with the differential of maps. -/
theorem homD_restrictModule_comp (p : ℤ)
    (F : M.toDGModule.carrier →+ (levelModule N d).carrier) (x : M.toDGModule.carrier) :
    homD M.toDGModule (levelModule N e) p ((restrictModule N f).comp F) x =
      restrictModule N f (homD M.toDGModule (levelModule N d) p F x) := by
  rw [homD_apply, homD_apply, map_sub, map_zsmul]
  exact congrArg (· - _) (restrictLevel_d f _).symm

/-- **Lifting a homotopy through the face `0`.**  A simplex of maps that is the differential of a
map of degree one with values killed by every face is the face `0` of a simplex whose other
faces vanish. -/
theorem exists_faceZero_eq_of_homD {m : ℕ} (z : LevelHom M N (op ⦋m⦌))
    {h : M.toDGModule.carrier →+ (levelModule N (op ⦋m⦌)).carrier}
    (hh : h ∈ gradedHom M.toDGModule (levelModule N (op ⦋m⦌)) 1)
    (hmem : ∀ i, h (M.gen i).val ∈ facelessSubmodule N m)
    (hz : homD M.toDGModule (levelModule N (op ⦋m⦌)) 1 h = (levelHomCycle z).1) :
    ∃ y : LevelHom M N (op ⦋m + 1⦌), pullbackMap (SimplexCategory.δ 0).op y = z ∧
      ∀ j : Fin (m + 2), j ≠ 0 → pullbackMap (SimplexCategory.δ j).op y = 0 := by
  choose H hH hH₀ hHq using fun i => exists_faceZero_preimage (hh.1 (M.gen_mem i)) (hmem i)
  let E : M.toDGModule.carrier →+ (levelModule N (op ⦋m + 1⦌)).carrier :=
    M.gradedExtend (levelModule N (op ⦋m + 1⦌)) 1 H
  have hE : E ∈ gradedHom M.toDGModule (levelModule N (op ⦋m + 1⦌)) 1 :=
    SemifreeModule.gradedExtend_mem hH
  have hEi : ∀ i, E (M.gen i).val = H i := fun i => SemifreeModule.gradedExtend_gen H i
  refine ⟨homCycleLevelHom ⟨_, homD_one_mem_homCycles hE⟩, ?_, fun j hj => ?_⟩
  · refine (levelMod M (op ⦋m⦌)).hom_ext fun (i : M.basis) => (pullbackMap_gen _ _ i).trans ?_
    rw [homCycleLevelHom_gen]
    refine (homD_restrictModule_comp _ _ E _).symm.trans ?_
    rw [show (restrictModule N (SimplexCategory.δ (0 : Fin (m + 2))).op).comp E = h from
      AddMonoidHom.ext fun x => SemifreeModule.apply_eq_of_support
        (restrictModule_comp_mem _ hE) hh x fun l _ =>
          (congrArg (restrictModule N _) (hEi l)).trans (hH₀ l), hz]
    exact levelHomCycle_gen z i
  · refine (levelMod M (op ⦋m⦌)).hom_ext fun (i : M.basis) => (pullbackMap_gen _ _ i).trans ?_
    rw [homCycleLevelHom_gen]
    refine (homD_restrictModule_comp _ _ E _).symm.trans ?_
    rw [show (restrictModule N (SimplexCategory.δ j).op).comp E = 0 from
      AddMonoidHom.ext fun x => SemifreeModule.apply_eq_of_support
        (restrictModule_comp_mem _ hE) (zero_mem _) x fun l _ =>
          (congrArg (restrictModule N _) (hEi l)).trans (hHq l j hj), map_zero]
    rfl

variable (hA : ∀ m < 0, R.obj.deg m = ⊥) (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
  (hN : ∀ m, 0 < m → N.toDGModule.HomologyVanishes m)

variable [Algebra ℚ k]

include hA hM hN

/-- A simplex of positive dimension without faces is the face `0` of one with other faces zero. -/
theorem exists_faceZero_eq {m : ℕ} (z : LevelHom M N (op ⦋m + 1⦌))
    (hz : ∀ j : Fin (m + 2), pullbackMap (SimplexCategory.δ j).op z = 0) :
    ∃ y : LevelHom M N (op ⦋m + 2⦌), pullbackMap (SimplexCategory.δ 0).op y = z ∧
      ∀ j : Fin (m + 3), j ≠ 0 → pullbackMap (SimplexCategory.δ j).op y = 0 := by
  have hmem : ∀ x, (levelHomCycle z).1 x ∈ facelessSubmodule N (m + 1) := fun x j =>
    (levelHomCycle_pullbackMap _ z x).symm.trans (by rw [hz j]; rfl)
  let g : M.toDGModule.carrier →+ (faceless N (m + 1)).carrier :=
    AddMonoidHom.mk' (fun x => ⟨(levelHomCycle z).1 x, hmem x⟩)
      fun x y => Subtype.ext (map_add (levelHomCycle z).1 x y)
  have hg : g ∈ homCycles M.toDGModule (faceless N (m + 1)) 0 :=
    ⟨⟨fun hx => (levelHomCycle z).2.1.1 hx, fun ha x => Subtype.ext
      ((levelHomCycle z).2.1.2 ha x)⟩, AddMonoidHom.ext fun x => Subtype.ext
        (DFunLike.congr_fun
          (show homD M.toDGModule (levelModule N _) 0 (levelHomCycle z).1 = 0 from
            (levelHomCycle z).2.2) x)⟩
  obtain ⟨h, hh, e⟩ := SemifreeModule.homCycles_le_homBoundaries hA hM
    (fun j hj => homologyVanishes_faceless N (m + 1) (hN _ (by omega))) hg
  let incl : (faceless N (m + 1)).carrier →+ (levelModule N (op ⦋m + 1⦌)).carrier :=
    (facelessSubmodule N (m + 1)).subtype.toAddMonoidHom
  refine exists_faceZero_eq_of_homD z (h := incl.comp h)
    ⟨fun hx => hh.1 hx, fun ha x => congrArg Subtype.val (hh.2 ha x)⟩ (fun i => (h _).2)
    (AddMonoidHom.ext fun x => ?_)
  exact congrArg Subtype.val (DFunLike.congr_fun e x)

omit hA hM hN [Algebra ℚ k] in
/-- A homomorphism of simplicial groups fills a sphere as soon as the simplices without faces are
faces `0` of simplices with other faces zero. -/
theorem _root_.DerivedGeometry.exists_boundary_filler_of_faceZero (A : SimplicialObject AddCommGrpCat.{u})
    {n : ℕ}
    (h : ∀ z : A _⦋n + 1⦌, (∀ j, A.δ j z = 0) →
      ∃ y : A _⦋n + 2⦌, A.δ 0 y = z ∧ ∀ j, j ≠ 0 → A.δ j y = 0)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ A ⋙ forget AddCommGrpCat.{u}) :
    ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ A ⋙ forget AddCommGrpCat.{u}, ∂Δ[n + 2].ι ≫ σ = β := by
  let x : Fin (n + 3) → A _⦋n + 1⦌ := fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ β)
  have hx : IsSphere x := fun i j hij => by
    have e : SSet.stdSimplex.δ i ≫ SSet.boundary.ι.{u} j.succ =
        SSet.stdSimplex.δ j ≫ SSet.boundary.ι.{u} i.castSucc := by
      rw [← cancel_mono (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι]
      simp only [Category.assoc, SSet.boundary.ι_ι]
      exact CosimplicialObject.δ_comp_δ SSet.stdSimplex hij
    have e' := congrArg (fun t => SSet.yonedaEquiv (t ≫ β)) e
    simp only [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] at e'
    exact e'
  obtain ⟨y, hy⟩ := exists_horn_eq (hx.isHorn 0)
  have hz : ∀ j, A.δ j (x 0 - A.δ 0 y) = 0 := hasNoFaces_sub hx hy
  obtain ⟨w, hw₀, hw⟩ := h _ hz
  refine ⟨SSet.yonedaEquiv.symm (y + w), SSet.boundary.hom_ext fun j => ?_⟩
  rw [SSet.boundary.ι_ι_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  show A.δ j (y + w) = x j
  rw [map_add]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hw₀, add_sub_cancel]
  · rw [hw j hj, hy j hj, add_zero]

/-- **The spheres of positive dimension in the space of maps fill.** -/
theorem exists_boundary_filler {n : ℕ}
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ mapSpace M N ⋙ forget AddCommGrpCat.{u}) :
    ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ mapSpace M N ⋙ forget AddCommGrpCat.{u},
      ∂Δ[n + 2].ι ≫ σ = β :=
  exists_boundary_filler_of_faceZero (mapSpace M N) (fun z hz => exists_faceZero_eq hA hM hN z hz) β

omit hA hM hN [Algebra ℚ k] in
/-- The images of elements are the elements, on a point. -/
theorem toLevel_bijective_zero :
    Function.Bijective (toLevel N (op ⦋0⦌)) :=
  ⟨Finsupp.mapRange_injective _ (map_zero _) constIncl_zero_bijective.1,
    Finsupp.mapRange_surjective _ (map_zero _) constIncl_zero_bijective.2⟩

omit hA hM hN [Algebra ℚ k] in
/-- An element with image of degree `n` on a point has coefficients of the right degrees. -/
theorem mem_degSubgroup_of_toBaseChange_mem {n : ℤ} {z : N.basis →₀ R.obj.carrier}
    (hz : N.toBaseChange ((constIncl R).app (op ⦋0⦌)).hom z ∈
      (levelMod N (op ⦋0⦌)).toDGModule.deg n) : z ∈ N.degSubgroup n := by
  classical
  intro i
  let φ := ((constIncl R).app (op ⦋0⦌)).hom
  have h : φ.toAlgHom ((DirectSum.decompose R.obj.deg (z i) (n - N.degree i) :
      R.obj.deg (n - N.degree i)) : R.obj.carrier) =
      φ.toAlgHom (z i) :=
    (CommDGAlgCat.map_decompose ((constIncl R).app (op ⦋0⦌)) _ _).trans
      (DirectSum.decompose_of_mem_same _ (hz i))
  rw [← constIncl_zero_bijective.1 h]
  exact Subtype.property _

omit hA hM hN [Algebra ℚ k] in
/-- An element is of degree `n` if its image on a point is. -/
theorem mem_deg_of_toLevel_mem {n : ℤ} {z : N.toDGModule.carrier}
    (hz : toLevel N (op ⦋0⦌) z ∈
      (levelMod N (op ⦋0⦌)).toDGModule.deg n) : z ∈ N.toDGModule.deg n :=
  mem_degSubgroup_of_toBaseChange_mem (z := z) hz

omit hA hM hN [Algebra ℚ k] in
/-- **The vertices of the space of maps are the maps of modules.** -/
theorem levelHom_bijective_zero :
    Function.Bijective fun g : M.toDGModule ⟶ N.toDGModule => levelHom g (op ⦋0⦌) := by
  refine ⟨fun f g h => M.hom_ext fun i => toLevel_bijective_zero.1 ?_, fun F => ?_⟩
  · exact (levelHom_gen f i).symm.trans ((congrArg
      (fun G : LevelHom M N _ => G.toLinearMap ((levelMod M _).gen i).val) h).trans
        (levelHom_gen g i))
  · have hval : ∀ x, ∃ z, toLevel N (op ⦋0⦌) z = F.toLinearMap (toLevel M (op ⦋0⦌) x) :=
      fun x => toLevel_bijective_zero.2 _
    choose v hv using hval
    have hinj := (toLevel_bijective_zero (N := N)).1
    refine ⟨M.lift (fun i => v (M.gen i).val) (fun i => mem_deg_of_toLevel_mem
      ((hv _).symm ▸ F.map_mem (toLevel_mem (M.gen_mem i)))) (fun i => hinj ?_),
      (levelMod M (op ⦋0⦌)).hom_ext fun (i : M.basis) => ?_⟩
    · refine (toLevel_d _).trans ((congrArg _ (hv _)).trans ((F.map_d _).symm.trans ?_))
      refine (congrArg F.toLinearMap (toLevel_d _).symm).trans ?_
      rw [M.d_gen]
      refine (hv (M.differential i)).symm.trans ?_
      refine congrArg (toLevel N (op ⦋0⦌)) ?_
      have hadd : ∀ x y, v (x + y) = v x + v y := fun x y => hinj <| by
        rw [map_add, hv, hv, hv, map_add, map_add]
      have hsmul : ∀ (a : R.obj.carrier) x, v (a • x) = a • v x := fun a x => hinj <| by
        rw [toLevel_smul, hv, hv, toLevel_smul]
        exact F.toLinearMap.map_smul _ _
      let V : M.toDGModule.carrier →ₗ[R.obj.carrier] N.toDGModule.carrier :=
        { toFun := v, map_add' := hadd, map_smul' := hsmul }
      exact (congrArg V (M.apply_eq_extend (𝟙 M.toDGModule) (M.differential i))).trans
        (Finsupp.apply_linearCombination _ V _ _)
    · refine (levelHom_gen _ i).trans ?_
      rw [SemifreeModule.lift_gen]
      exact (hv _).trans (congrArg F.toLinearMap (toLevel_gen i))

omit hA hM hN [Algebra ℚ k] in
/-- The constant simplices at maps of modules add. -/
theorem levelHom_add (f g : M.toDGModule ⟶ N.toDGModule) :
    levelHom (f + g) d = levelHom f d + levelHom g d :=
  SemifreeModule.baseChangeHom_add _ f g

omit [Algebra ℚ k] in
/-- **Maps that agree on `H₀` are joined by an edge.** -/
theorem exists_edge {f g : M.toDGModule ⟶ N.toDGModule} (h : homologyMap f = homologyMap g) :
    ∃ e : LevelHom M N (op ⦋1⦌),
      pullbackMap (SimplexCategory.δ 1).op e = levelHom f (op ⦋0⦌) ∧
        pullbackMap (SimplexCategory.δ 0).op e = levelHom g (op ⦋0⦌) := by
  let c : homCycles M.toDGModule N.toDGModule 0 := homCycleOfHom (g - f)
  have hc : homClass c = 0 := (SemifreeModule.homologyZeroMap_bijective hA hM hN).1 <| by
    rw [map_zero, show c = homCycleOfHom g - homCycleOfHom f from Subtype.ext rfl]
    refine (map_sub (homologyZeroMap (M := M.toDGModule) (N := N.toDGModule))
      (homClass (homCycleOfHom g)) (homClass (homCycleOfHom f))).trans ?_
    rw [homologyZeroMap_homClass, homologyZeroMap_homClass]
    exact sub_eq_zero.2 h.symm
  obtain ⟨w, hw, hdw⟩ := (homClass_eq_zero_iff c).1 hc
  obtain ⟨y, hy₀, hy⟩ := exists_faceZero_eq_of_homD (levelHom (g - f) (op ⦋0⦌))
    (h := (toLevel N (op ⦋0⦌)).comp w)
    ⟨fun hx => toLevel_mem (hw.1 hx), fun {_ a} ha x => by
      show toLevel N (op ⦋0⦌) (w (a • x)) = _
      rw [hw.2 ha, map_zsmul, toLevel_smul]
      rfl⟩
    (fun _ => trivial)
    (AddMonoidHom.ext fun x => by
      show (levelMod N (op ⦋0⦌)).toDGModule.d (toLevel N _ (w x)) -
        ((1 : ℤ).negOnePow : ℤ) • toLevel N _ (w (M.toDGModule.d x)) =
          (levelHom (g - f) (op ⦋0⦌)).toLinearMap (toLevel M _ x)
      rw [levelHom_toLevel, ← toLevel_d, ← map_zsmul, ← map_sub]
      exact congrArg _ (DFunLike.congr_fun hdw x))
  refine ⟨y + levelHom f (op ⦋1⦌), ?_, ?_⟩
  · rw [pullbackMap_add, hy 1 one_ne_zero, pullbackMap_levelHom, zero_add]
  · rw [pullbackMap_add, hy₀, pullbackMap_levelHom, ← levelHom_add, sub_add_cancel]

omit hA hM hN in
/-- A cycle on the interval that vanishes at one end is a boundary at the other end. -/
theorem exists_faceZero_boundary {n : ℤ} {w : (levelMod N (op ⦋1⦌)).toDGModule.carrier}
    (hw : w ∈ (levelMod N (op ⦋1⦌)).toDGModule.deg n)
    (hd : (levelMod N (op ⦋1⦌)).toDGModule.d w = 0)
    (h₁ : restrictLevel (SimplexCategory.δ (1 : Fin 2)).op N w = 0) :
    ∃ u ∈ N.toDGModule.deg (n + 1), toLevel N (op ⦋0⦌) (N.toDGModule.d u) =
      restrictLevel (SimplexCategory.δ (0 : Fin 2)).op N w := by
  obtain ⟨V, hV, -, hdV⟩ := (levelMod N (op ⦋1⦌)).exists_kernel_primitive
    (fun q : {q : Fin 2 // q ≠ 0} => levelAlgMap R (SimplexCategory.δ q.1).op)
    (fun l a ha ha₀ hda => by
      obtain ⟨c, hc, hc₀, hdc⟩ := exists_horn_primitive R 0 ha (fun q hq => ha₀ ⟨q, hq⟩) hda
      exact ⟨c, hc, fun q => hc₀ q.1 q.2, hdc⟩)
    (n := n + 1) (x := w)
    (show w ∈ (levelMod N (op ⦋1⦌)).toDGModule.deg (n + 1 - 1) by simpa using hw)
    (fun i q => congrArg (fun z : N.basis →₀ (levelAlg R (op ⦋0⦌)).carrier => z i)
      (show restrictLevel (SimplexCategory.δ q.1).op N w = 0 by
        obtain ⟨q, hq⟩ := q
        obtain rfl : q = 1 := by omega
        exact h₁))
    hd
  obtain ⟨u, hu⟩ := (toLevel_bijective_zero (N := N)).2
    (restrictLevel (SimplexCategory.δ (0 : Fin 2)).op N V)
  have hV' : restrictLevel (SimplexCategory.δ (0 : Fin 2)).op N V ∈
      (levelMod N (op ⦋0⦌)).toDGModule.deg (n + 1) := N.baseChangeMap_mem _ hV
  exact ⟨u, mem_deg_of_toLevel_mem (hu.symm ▸ hV'), (toLevel_d u).trans ((congrArg _ hu).trans
    ((restrictLevel_d (SimplexCategory.δ 0).op V).symm.trans (congrArg _ hdV)))⟩

omit hA hM hN in
/-- Maps joined by an edge differ by boundaries on the cycles. -/
theorem sub_mem_boundaries_of_edge {f g : M.toDGModule ⟶ N.toDGModule} (e : LevelHom M N (op ⦋1⦌))
    (h₁ : pullbackMap (SimplexCategory.δ 1).op e = levelHom f (op ⦋0⦌))
    (h₀ : pullbackMap (SimplexCategory.δ 0).op e = levelHom g (op ⦋0⦌))
    {n : ℤ} {x : M.toDGModule.carrier} (hx₀ : x ∈ M.toDGModule.cycles n) :
    g.toLinearMap x - f.toLinearMap x ∈ N.toDGModule.boundaries n := by
  let w : (levelMod N (op ⦋1⦌)).toDGModule.carrier :=
    e.toLinearMap (toLevel M _ x) - toLevel N _ (f.toLinearMap x)
  have hres : ∀ (j : Fin 2) (t : M.toDGModule ⟶ N.toDGModule),
      pullbackMap (SimplexCategory.δ j).op e = levelHom t (op ⦋0⦌) →
      restrictLevel (SimplexCategory.δ j).op N w =
        toLevel N _ (t.toLinearMap x - f.toLinearMap x) := by
    intro j t ht
    rw [map_sub (toLevel N (op ⦋0⦌))]
    refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ (restrictLevel_toLevel _ _))
    refine (pullbackMap_restrictLevel _ e _).symm.trans ?_
    rw [restrictLevel_toLevel, ht, levelHom_toLevel]
  have hd : (levelMod N (op ⦋1⦌)).toDGModule.d w = 0 := by
    have hx : M.toDGModule.d x = 0 := hx₀.2
    rw [map_sub, ← e.map_d, ← toLevel_d, ← toLevel_d, ← f.map_d, hx]
    simp only [map_zero, sub_zero]
  have hwdeg : w ∈ (levelMod N (op ⦋1⦌)).toDGModule.deg n :=
    sub_mem (e.map_mem (toLevel_mem hx₀.1)) (toLevel_mem (f.map_mem hx₀.1))
  obtain ⟨u, hu, hdu⟩ := exists_faceZero_boundary hwdeg hd
    (by rw [hres 1 f h₁, sub_self, map_zero])
  exact ⟨u, hu, toLevel_bijective_zero.1 (hdu.trans (hres 0 g h₀))⟩

omit hA hM hN in
/-- **Maps joined by an edge agree on `H₀`.** -/
theorem homologyMap_eq_of_edge {f g : M.toDGModule ⟶ N.toDGModule} (e : LevelHom M N (op ⦋1⦌))
    (h₁ : pullbackMap (SimplexCategory.δ 1).op e = levelHom f (op ⦋0⦌))
    (h₀ : pullbackMap (SimplexCategory.δ 0).op e = levelHom g (op ⦋0⦌)) :
    homologyMap f = homologyMap g := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  show QuotientAddGroup.mk (cyclesZeroMap (homCycleOfHom f) x) =
    (QuotientAddGroup.mk (cyclesZeroMap (homCycleOfHom g) x) : N.toDGModule.homology 0)
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
  exact sub_mem_boundaries_of_edge e h₁ h₀ x.2

end DGModule

end DerivedGeometry
