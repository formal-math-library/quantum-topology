import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Cohomology
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.FibreMap
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# Riemann–Roch for vector bundles on a curve

The Euler characteristic of a vector bundle is that of its lattice family; the degree of the
divisor of a rational section of the determinant is minus the sum of the orders of the
determinants of the changes of frames.

## Main definitions

* `CurveBridge.sectionsEquiv`.

## Main results

* `CurveBridge.finrank_cohomology_zero`, `CurveBridge.finrank_cohomology_one`,
  `CurveBridge.finrank_cohomology_unit_one`, `CurveBridge.exists_ne_zero_det`,
  `CurveBridge.chi_eq_sectionDegree_add`.
-/

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (wedge sectionRes resRing structureModule)

section Frames

variable {X : Scheme.{u}}

/-- A frame of one member is a frame in the sense of rational sections. -/
theorem IsFrame.isTrivializingSection_single {L : X.Modules} {V : X.Opens} {t : Γ(L, V)}
    (ht : IsFrame L fun _ : Fin 1 ↦ t) : L.IsTrivializingSection t := fun W h ↦ by
  convert! (ht W h).comp (Equiv.funUnique (Fin 1) Γ(X, W)).symm.bijective using 1
  funext a
  simp [frameMap]

/-- The unit section is a frame of the structure sheaf. -/
theorem isFrame_one : IsFrame (structureModule X)
    fun _ : Fin 1 ↦ (show Γ(structureModule X, ⊤) from (1 : Γ(X, ⊤))) := fun V h ↦ by
  convert! (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
  funext a
  refine (Fin.sum_univ_one _).trans ?_
  change a 0 * resRing h 1 = a default
  rw [map_one, mul_one]
  rfl

/-- A locally free sheaf of rank `r` has frames. -/
theorem hasFrames_of_isLocallyFreeOfRank {E : X.Modules} {r : ℕ}
    (h : Scheme.Modules.IsLocallyFreeOfRank r E) : HasFrames E :=
  hasFrames_of_isVectorBundle (isVectorBundle_of_isLocallyFreeOfRank h)

/-- The determinant of a locally free sheaf has frames. -/
theorem hasFrames_det {E : X.Modules} {r : ℕ} (h : Scheme.Modules.IsLocallyFreeOfRank r E) :
    HasFrames (Scheme.Modules.det E r) := fun x ↦ by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin h x
  exact ⟨U, hx, 1, _, he.det⟩

variable [AlgebraicGeometry.IsIntegral X]

/-- The determinant of a vector bundle has a non-zero rational section. -/
theorem exists_ne_zero_det {E : X.Modules} {r : ℕ}
    (hE : Scheme.Modules.IsLocallyFreeOfRank r E) :
    ∃ (U : X.Opens) (s : Γ(Scheme.Modules.det E r, U)), s ≠ 0 := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hE (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  refine ⟨U, wedge (exteriorPower.ιMulti Γ(X, U) r e), fun h0 ↦ ?_⟩
  have := he.det.linearIndependent_toFibre.ne_zero 0
  exact this (by rw [h0, map_zero])

variable [IsLocallyNoetherian X]

/-- The order of a rational section is that of its coefficient in a frame. -/
theorem orderAt_eq_ord {L : X.Modules} (hL : HasFrames L) {U V : X.Opens} [Nonempty U]
    [Nonempty V] {s : Γ(L, U)} {t : Γ(L, V)} (ht : L.IsTrivializingSection t) {x : X} (hx : x ∈ V)
    {c : X.functionField} (hc : c ≠ 0) (h : toFibre L U s = c • toFibre L V t) :
    L.orderAt s x = Scheme.ord c x := by
  obtain ⟨W₁, hW₁, a, rfl⟩ := exists_nonempty_germToFunctionField_eq c
  have : Nonempty W₁ := ⟨⟨_, hW₁⟩⟩
  let W := W₁ ⊓ U ⊓ V
  have : Nonempty W := ⟨⟨_, ⟨hW₁, genericPoint_mem U⟩, genericPoint_mem V⟩⟩
  have hW : W ≤ W₁ := inf_le_left.trans inf_le_left
  have ha : X.germToFunctionField W (resRing hW a) = X.germToFunctionField W₁ a :=
    Scheme.Modules.germToFunctionField_map hW a
  refine Scheme.Modules.orderAt_eq L ⟨V, t, hx, ht, W, inf_le_left.trans inf_le_right, inf_le_right,
    inferInstance, resRing hW a, fun h0 ↦ hc ?_, toFibre_injective hL W ?_, by rw [ha]⟩
  · rw [← ha, h0, map_zero]
  · rw [toFibre_smul, toFibre_res, toFibre_res, ha, h]

end Frames

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- The global sections, as a `k`-space, are the sections of the lattice family. -/
def sectionsEquiv {M : X.Modules} (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    (Scheme.Modules.sectionsFunctor f).obj M ≃ₗ[k] CurveField.H0 (lattice f M) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  { globalSectionsEquiv f hM with
    map_smul' := fun c s ↦ Subtype.ext <| by
      have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
      change toFibre M ⊤ (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c • (show Γ(M, ⊤) from s)) =
        algebraMap k X.functionField c • toFibre M ⊤ (show Γ(M, ⊤) from s)
      rw [toFibre_smul, ← germToFunctionField_constants f ⊤ c]
      congr 2
      simp [constants] }

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- Degree zero cohomology is the sections of the lattice family. -/
theorem finrank_cohomology_zero {M : X.Modules} (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    finrank k (Scheme.Modules.cohomologyModule f M 0) = finrank k (CurveField.H0 (lattice f M)) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  exact ((Scheme.Modules.cohomologyZeroEquiv f M).symm.trans (sectionsEquiv f hM)).finrank_eq

variable [NoetherianSpace X]

/-- Degree one cohomology is the first cohomology of the lattice family. -/
theorem finrank_cohomology_one {M : X.Modules} (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    finrank k (Scheme.Modules.cohomologyModule f M 1) = finrank k (CurveField.H1 (lattice f M)) := by
  exact (cohomologyOneEquiv f hM).finrank_eq.symm

/-- The genus is the dimension of the first cohomology of the structure sheaf. -/
theorem finrank_cohomology_unit_one :
    letI := functionFieldAlgebra f
    finrank k (Scheme.Modules.cohomologyModule f (structureModule X) 1) =
      CurveField.genus k X.functionField := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f (structureModule X)
  have := fibreModule_isScalarTower f (structureModule X)
  have := isCurveField f
  have hO : HasFrames (structureModule X) := fun x ↦ ⟨⊤, trivial, 1, _, isFrame_one⟩
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let b := (isFrame_one (X := X)).fibreBasis
  let e : GenericFibre (structureModule X) ≃ₗ[k] X.functionField :=
    (b.equivFun.trans (LinearEquiv.funUnique (Fin 1) X.functionField X.functionField)).restrictScalars k
  have hL : (fun P ↦ (lattice f (structureModule X) P).map e.toLinearMap) =
      (CurveField.regular : Place k X.functionField → Submodule k X.functionField) := by
    funext P
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    change (lattice f (structureModule X) (toPlace f x)).map _ = CurveField.regular (toPlace f x)
    rw [lattice_eq_basisLattice f isFrame_one x trivial]
    ext z
    rw [Submodule.mem_map_equiv, CurveField.mem_basisLattice, CurveField.mem_regular]
    have hz : b.repr (e.symm z) 0 = z := by
      conv_rhs => rw [← e.apply_symm_apply z]
      rfl
    exact ⟨fun h ↦ hz ▸ h 0, fun h i ↦ by rw [Subsingleton.elim i 0, hz]; exact h⟩
  obtain ⟨hfin, hchi⟩ := CurveField.chi_basisLattice (k := k) b
  have hlat : lattice f (structureModule X) =
      fun P ↦ CurveField.basisLattice b P := funext fun P ↦ by
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    exact lattice_eq_basisLattice f isFrame_one x trivial
  rw [finrank_cohomology_one f hO]
  rw [← hlat] at hfin hchi
  have h0 : (CurveField.H0 (lattice f (structureModule X))).map e.toLinearMap =
      CurveField.H0 (CurveField.regular : Place k X.functionField → Submodule k X.functionField) := by
    rw [← hL]
    obtain ⟨y, hy⟩ := exists_isClosed_singleton f
    have : Nonempty (Place k X.functionField) := ⟨toPlace f ⟨y, hy⟩⟩
    exact Submodule.map_iInf _ e.injective
  have h1 : finrank k (CurveField.H0 (lattice f (structureModule X))) = 1 := by
    rw [← LinearEquiv.finrank_map_eq e, h0, CurveField.finrank_H0_regular]
  rw [CurveField.chi, h1, Fintype.card_fin] at hchi
  omega

variable [IsLocallyNoetherian X]

/-- **Riemann–Roch for vector bundles.** -/
theorem chi_eq_sectionDegree_add {E : X.Modules} {r : ℕ}
    (hE : Scheme.Modules.IsLocallyFreeOfRank r E) {U : X.Opens}
    (s : Γ(Scheme.Modules.det E r, U)) (hs : s ≠ 0) :
    Module.Finite k (Scheme.Modules.cohomologyModule f E 0) ∧
      Module.Finite k (Scheme.Modules.cohomologyModule f E 1) ∧
      (finrank k (Scheme.Modules.cohomologyModule f E 0) : ℤ) -
          finrank k (Scheme.Modules.cohomologyModule f E 1) =
        (Scheme.Modules.det E r).sectionDegree f s +
          r * (1 - (finrank k (Scheme.Modules.cohomologyModule f (structureModule X) 1) : ℤ)) := by
  classical
  let _ := functionFieldAlgebra f
  let _ := fibreModule f E
  have := fibreModule_isScalarTower f E
  have := isCurveField f
  have hframes := hasFrames_of_isLocallyFreeOfRank hE
  have hdet := hasFrames_det hE
  obtain ⟨U₀, hη, e₀, he₀⟩ := exists_frame_fin hE (genericPoint X)
  have : Nonempty U₀ := ⟨⟨_, hη⟩⟩
  choose V hV e he using fun P : Place k X.functionField ↦
    exists_frame_fin hE ((placeEquiv f).symm P : X)
  have hne (P : Place k X.functionField) : Nonempty (V P) := ⟨⟨_, hV P⟩⟩
  let bx (P : Place k X.functionField) := (he P).fibreBasis
  have hbx (P : Place k X.functionField) :
      lattice f E P = CurveField.basisLattice (bx P) P := by
    have h := lattice_eq_basisLattice f (he P) ((placeEquiv f).symm P) (hV P)
    have hP : toPlace f ((placeEquiv f).symm P) = P := (placeEquiv f).apply_symm_apply P
    rw [hP] at h
    exact h
  have hfin : {P | lattice f E P ≠ CurveField.basisLattice he₀.fibreBasis P}.Finite := by
    refine (((finite_compl_of_nonempty f U₀ ⟨_, hη⟩).preimage
      (f := (Subtype.val : closedPoints X → X)) Subtype.val_injective.injOn).image
        (placeEquiv f)).subset fun P hP ↦ ?_
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    exact ⟨x, ⟨trivial, fun hxU ↦ hP (lattice_eq_basisLattice f he₀ x hxU)⟩, rfl⟩
  obtain ⟨⟨hH0, hH1⟩, hsupp, hchi⟩ := CurveField.chi_eq he₀.fibreBasis bx hbx hfin
  have hU : Nonempty U := by
    by_contra h
    exact hs (TopCat.Presheaf.section_ext
      ⟨(Scheme.Modules.det E r).presheaf, (Scheme.Modules.det E r).isSheaf⟩ U s 0
      fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim)
  let ω₀ := he₀.det.fibreBasis
  let c₀ := ω₀.repr (toFibre (Scheme.Modules.det E r) U s) 0
  have hsc : toFibre (Scheme.Modules.det E r) U s =
      c₀ • toFibre (Scheme.Modules.det E r) U₀ (wedge (exteriorPower.ιMulti Γ(X, U₀) r e₀)) := by
    conv_lhs => rw [← ω₀.sum_repr (toFibre (Scheme.Modules.det E r) U s)]
    rw [Fin.sum_univ_one, IsFrame.fibreBasis_apply]
  have hc₀ : c₀ ≠ 0 := fun h0 ↦ hs (toFibre_injective hdet U (by rw [hsc, h0, zero_smul, map_zero]))
  have hord (P : Place k X.functionField) :
      (Scheme.Modules.det E r).orderAt s ((placeEquiv f).symm P : X) =
        CurveField.ord P c₀ - CurveField.ord P (he₀.fibreBasis.det (bx P)) := by
    have hd : he₀.fibreBasis.det (bx P) ≠ 0 := (he₀.fibreBasis.isUnit_det (bx P)).ne_zero
    have hw := toFibre_wedge_frame he₀ (he P)
    have hsP : toFibre (Scheme.Modules.det E r) U s = (c₀ * (he₀.fibreBasis.det (bx P))⁻¹) •
        toFibre (Scheme.Modules.det E r) (V P) (wedge (exteriorPower.ιMulti Γ(X, V P) r (e P))) := by
      rw [hw, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one, hsc]
    rw [orderAt_eq_ord hdet (he P).det.isTrivializingSection_single (hV P) (mul_ne_zero hc₀ (inv_ne_zero hd)) hsP,
      ord_toPlace f, show toPlace f ((placeEquiv f).symm P) = P from
        (placeEquiv f).apply_symm_apply P,
      CurveField.ord_mul P hc₀ (inv_ne_zero hd), CurveField.ord_inv, sub_eq_add_neg]
  refine ⟨Module.Finite.equiv ((sectionsEquiv f hframes).symm.trans
      (Scheme.Modules.cohomologyZeroEquiv f E)),
    Module.Finite.equiv (cohomologyOneEquiv f hframes), ?_⟩
  rw [finrank_cohomology_zero f hframes, finrank_cohomology_one f hframes,
    finrank_cohomology_unit_one f, sectionDegree_eq_finsum_place f]
  change CurveField.chi (lattice f E) = _
  rw [hchi, Fintype.card_fin, finsum_congr hord,
    finsum_sub_distrib (CurveField.finite_setOf_ord_ne_zero c₀) hsupp,
    CurveField.finsum_ord_eq_zero k c₀]
  ring

end ClassicalLanglands.CurveBridge
