/-
The degrees of the homology of a record with components run through backwards.
-/
import Canon.Lemmas.BarNatan.BracketMapDegree
import Canon.Lemmas.BarNatan.Flip.Shift
import Canon.Lemmas.BarNatan.HomologyPartDegree
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieLocal

/-!
# Flipped components and the quantum degree

The isomorphism between the homology of a record with components run backwards and the homology of
the record has identity matrices, up to signs, for its chain maps.  So it keeps the degrees of the
chains, and carries the part of quantum degree `j` onto that of degree `j + 3 k`, where `k` is the
change of the number of negative crossings.

## Main results

* `BarNatan.map_homologyπ_shift_eq`: classes of cycles in subgroups along a shifted isomorphism.
* `BarNatan.OrientedTangleDiagram.map_flipHomologyIso_khovanovHomologyPart`: the parts.
-/

noncomputable section

open CategoryTheory

namespace BarNatan

open HomologicalComplex in
/-- **Classes of cycles along a shifted isomorphism.**  If an isomorphism `K' ≅ K⟦k⟧` puts the
chains of a subgroup in degree `r` exactly on those of a subgroup in degree `r'`, it puts the
classes of the cycles in the one onto those of the cycles in the other. -/
theorem map_homologyπ_shift_eq {K' K : CochainComplex (ModuleCat.{0} ℤ) ℤ} {k : ℤ}
    (ψ : K' ≅ K⟦k⟧) (r r' : ℤ) (hr : k + r = r') (P' : Submodule ℤ (K'.X r))
    (P : Submodule ℤ (K.X r'))
    (hP : ∀ x, x ∈ P' ↔ (ψ.hom.f r ≫ (K.shiftFunctorObjXIso k r r' (by omega)).hom).hom x ∈ P) :
    ((P'.comap (K'.iCycles r).hom).map (K'.homologyπ r).hom).map
        ((homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) r).mapIso ψ ≪≫
          (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} ℤ) k r r' hr).app K).hom.hom =
      (P.comap (K.iCycles r').hom).map (K.homologyπ r').hom := by
  let τ := (CochainComplex.shiftShortComplexFunctorIso (ModuleCat.{0} ℤ) k r r' hr).app K
  let Cy : K'.cycles r ≅ K.cycles r' :=
    ShortComplex.cyclesMapIso ((shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) r).mapIso
      ψ) ≪≫ ShortComplex.cyclesMapIso τ
  have hi : Cy.hom ≫ K.iCycles r' = K'.iCycles r ≫ ψ.hom.f r ≫
      (K.shiftFunctorObjXIso k r r' (by omega)).hom := by
    refine (Category.assoc (cyclesMap ψ.hom r) (ShortComplex.cyclesMap τ.hom) _).trans ?_
    refine (congrArg (cyclesMap ψ.hom r ≫ ·) (ShortComplex.cyclesMap_i τ.hom)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ τ.hom.τ₂) (cyclesMap_i ψ.hom r)).trans ?_
    exact Category.assoc _ _ _
  have hπ : K'.homologyπ r ≫ ((homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) r).mapIso ψ ≪≫
      (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} ℤ) k r r' hr).app K).hom =
      Cy.hom ≫ K.homologyπ r' := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ ((CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} ℤ) k r r'
      hr).app K).hom) (homologyπ_naturality ψ.hom r)).trans ?_
    refine (Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc (cyclesMap ψ.hom r) (ShortComplex.cyclesMap τ.hom) _).symm)
    refine congrArg (cyclesMap ψ.hom r ≫ ·) ?_
    rw [Iso.app_hom, CochainComplex.ShiftSequence.shiftIso_hom_app]
    exact ShortComplex.homologyπ_naturality τ.hom
  ext y
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨Cy.hom c, ?_, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hπ) c).symm⟩
    show (K.iCycles r').hom (Cy.hom c) ∈ P
    rw [show (K.iCycles r').hom (Cy.hom c) = _ from
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi) c]
    exact (hP _).1 hc
  · rintro ⟨c, hc, rfl⟩
    have e : Cy.hom (Cy.inv c) = c := by simp
    refine ⟨_, ⟨Cy.inv c, ?_, rfl⟩, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hπ)
      (Cy.inv c)).trans (congrArg (K.homologyπ r').hom e)⟩
    show (K'.iCycles r).hom (Cy.inv c) ∈ P'
    refine (hP _).2 ?_
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi) (Cy.inv c)
    change (K.iCycles r').hom (Cy.hom (Cy.inv c)) = _ at h
    rw [e] at h
    exact h ▸ hc

/-- An isomorphism of formal direct sums with entries of degree `0` both ways puts the chains of
degree `q` exactly on those of degree `q`. -/
theorem π_lift_iso_mem_part_iff {M N : Mat_ (Cob3l 0)} (φ : M ≅ N) (q : ℤ)
    (hφ : ∀ a b, φ.hom a b ∈ Cob3l.homogeneous (M.X a).smoothing (N.X b).smoothing 0)
    (hφ' : ∀ a b, φ.inv b a ∈ Cob3l.homogeneous (N.X b).smoothing (M.X a).smoothing 0)
    (x : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M) :
    (∀ a, (Limits.biproduct.π
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) a).hom x ∈
      (khovanovTQFT.obj (M.X a)).part q) ↔
    ∀ b, (Limits.biproduct.π
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (N.X p)) b).hom
        (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map φ.hom).hom x) ∈
      (khovanovTQFT.obj (N.X b)).part q := by
  refine ⟨fun h b => by simpa only [add_zero] using π_lift_map_mem_part φ.hom 0 q hφ x h b,
    fun h a => ?_⟩
  have e : ((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map φ.inv).hom
      (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map φ.hom).hom x) = x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapIso φ).hom_inv_id) x
  have h' := π_lift_map_mem_part φ.inv 0 q (fun b a => hφ' a b) _ h a
  rw [e, add_zero] at h'
  exact h'

/-- The cube with another listing of the states and another height shift has, both ways, the
identity matrices up to signs. -/
theorem cubeComplexRegradeIso_inv_f {C : Type*} [Category C] [Preadditive C] {ι : Type}
    [Fintype ι] [DecidableEq ι] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (he : IsCommCube e)
    (lo : LinearOrder ι) (so' so : LinearOrder (ι → Bool)) {n' n k : ℤ} (h : n' = n + k) (j : ℤ) :
    (cubeComplexRegradeIso e he lo so' so h).inv.f j =
      cubeShiftSign k j • cubeMatrix (cubeDelta X) so n (j + k) so' n' j := by
  refine (cancel_epi ((cubeComplexRegradeIso e he lo so' so h).hom.f j)).1
    ((HomologicalComplex.comp_f _ _ j).symm.trans ?_)
  rw [Iso.hom_inv_id, HomologicalComplex.id_f, cubeComplexRegradeIso_hom_f]
  change _ = (cubeShiftSign k j • cubeMatrix (cubeDelta X) so' n' j so n (j + k)) ≫
    (cubeShiftSign k j • cubeMatrix (cubeDelta X) so n (j + k) so' n' j)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, cubeShiftSign_mul_self,
    one_smul, cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega)]
  exact (cubeMatrix_cubeDelta X so' n' j).symm

namespace OrientedTangleDiagram

variable {X : OrientedTangleDiagram []} (f : X.Flip) {k : ℤ}

/-- The isomorphism of brackets has entries of degree `0`, both ways. -/
theorem flipComplexIso_mem_homogeneous (so' : LinearOrder (X.flip f).State)
    (so : LinearOrder X.State) (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k) (j : ℤ) :
    (∀ a b, (X.flipComplexIso f so' so h).hom.f j a b ∈ Cob3l.homogeneous
        ((((toKob 0).obj (khovanovBracket (X.flip f) inferInstance so')).obj.X j).X a).smoothing
        ((((toKob 0).obj (khovanovBracket X inferInstance so)).obj.X (j + k)).X b).smoothing 0) ∧
    ∀ a b, (X.flipComplexIso f so' so h).inv.f j b a ∈ Cob3l.homogeneous
        ((((toKob 0).obj (khovanovBracket X inferInstance so)).obj.X (j + k)).X b).smoothing
        ((((toKob 0).obj (khovanovBracket (X.flip f) inferInstance so')).obj.X j).X a).smoothing
          0 := by
  have h₁ := toKob_obj_khovanovBracket_obj (X.flip f) inferInstance so'
  have h₀ := toKob_obj_khovanovBracket_obj X inferInstance so
  have key := fun (R : cubeComplex X.cubeEdgeMap
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1 inferInstance so'
        (X.flip f).numNegative ≅
      (cubeComplex X.cubeEdgeMap
        (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1 inferInstance so
          X.numNegative)⟦k⟧)
      (hR : ∀ i, R.hom.f i = cubeShiftSign k i •
          cubeMatrix (cubeDelta fun s => Cob3l.of (X.smoothing s)) so' (X.flip f).numNegative i so
            X.numNegative (i + k))
      (hR' : ∀ i, R.inv.f i = cubeShiftSign k i •
          cubeMatrix (cubeDelta fun s => Cob3l.of (X.smoothing s)) so X.numNegative (i + k) so'
            (X.flip f).numNegative i) =>
    And.intro
      (eqToHom_comp_f_mem_homogeneous h₁
        (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K⟦k⟧) h₀.symm) R.hom 0
        (fun i q q' => by
          rw [hR i]
          exact zsmul_mem (cubeDelta_mem_homogeneous X.toTangleDiagram _ _) _) j)
      (eqToHom_comp_f_mem_homogeneous
        (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K⟦k⟧) h₀) h₁.symm R.inv 0
        (fun i q q' => by
          rw [hR' i]
          exact zsmul_mem (cubeDelta_mem_homogeneous X.toTangleDiagram _ _) _) j)
  obtain ⟨k₁, k₂⟩ := key (cubeComplexRegradeIso X.cubeEdgeMap
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1 inferInstance so'
      so h)
    (cubeComplexRegradeIso_hom_f _ _ _ _ _ h) (cubeComplexRegradeIso_inv_f _ _ _ _ _ h)
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have e : (X.flipComplexIso f so' so h).hom = eqToHom h₁ ≫ (cubeComplexRegradeIso
        X.cubeEdgeMap (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
        inferInstance so' so h).hom ≫
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K⟦k⟧) h₀.symm) := by
      exact congrArg (fun z => eqToHom h₁ ≫ (cubeComplexRegradeIso X.cubeEdgeMap
        (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
        inferInstance so' so h).hom ≫ z)
        (eqToHom_map (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k) h₀.symm)
    rw [e]
    exact k₁ a b
  · have e : (X.flipComplexIso f so' so h).inv =
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K⟦k⟧) h₀) ≫
        (cubeComplexRegradeIso X.cubeEdgeMap
          (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
          inferInstance so' so h).inv ≫ eqToHom h₁.symm := by
      exact (Category.assoc _ _ _).trans (congrArg (fun z => z ≫ (cubeComplexRegradeIso
        X.cubeEdgeMap (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
        inferInstance so' so h).inv ≫ eqToHom h₁.symm)
        (eqToHom_map (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k) h₀))
    rw [e]
    exact k₂ b a

/-- **The parts of the quantum degrees.**  The isomorphism of homologies carries the part of
degree `j` of the record with flipped components onto that of degree `j + 3 k` of the record. -/
theorem map_flipHomologyIso_khovanovHomologyPart (so' : LinearOrder (X.flip f).State)
    (so : LinearOrder X.State) (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k)
    (r r' : ℤ) (hr : k + r = r') (j : ℤ) :
    (khovanovHomologyPart (X.flip f) Fin.instLinearOrder so' r j).map
        (flipHomologyIso f (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so' so h r r'
          hr).hom.hom =
      khovanovHomologyPart X Fin.instLinearOrder so r' (j + 3 * k) := by
  have hpos : ((X.flip f).numPositive : ℤ) = X.numPositive - k := by
    have h₁ := (X.flip f).numPositive_add_numNegative
    have h₂ := X.numPositive_add_numNegative
    have h₃ : (X.flip f).numCrossings = X.numCrossings := rfl
    omega
  have hq : j + 3 * k - (r' + X.numPositive - X.numNegative) =
      j - (r + (X.flip f).numPositive - (X.flip f).numNegative) := by
    omega
  unfold khovanovHomologyPart homologyPart
  rw [hq]
  set q := j - (r + (X.flip f).numPositive - (X.flip f).numNegative)
  let G := (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  refine map_homologyπ_shift_eq
    (G.mapIso (X.flipComplexIso f so' so h) ≪≫ (G.commShiftIso k).app _) r r' hr _ _ fun x => ?_
  obtain rfl : r' = r + k := by omega
  obtain ⟨h₁, h₂⟩ := X.flipComplexIso_mem_homogeneous f so' so h r
  refine (mem_iInf_comap_π_iff _ _ _).trans ((π_lift_iso_mem_part_iff
    ((HomologicalComplex.eval (Mat_ (Cob3l 0)) (ComplexShape.up ℤ) r).mapIso
      (X.flipComplexIso f so' so h)) q h₁ h₂ x).trans ?_)
  refine Iff.trans ?_ (mem_iInf_comap_π_iff _ _ _).symm
  exact Iff.rfl

end OrientedTangleDiagram

end BarNatan

end
