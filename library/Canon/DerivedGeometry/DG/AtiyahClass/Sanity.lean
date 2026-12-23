import Canon.DerivedGeometry.DG.AtiyahClass.Witnesses.Dolbeault
import Canon.DerivedGeometry.DG.LineDerivation
import Canon.Lemmas.DerivedGeometry.DGExamples.KaehlerDifferentials
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueField
import Canon.Lemmas.FurtherTheory.AtiyahConnection
import Canon.Lemmas.FurtherTheory.AtiyahContraction
import Canon.Lemmas.FurtherTheory.AtiyahTensor
import Canon.Lemmas.FurtherTheory.AtiyahVectorField
import Canon.Lemmas.FurtherTheory.Divisor

/-!
# Tests of the jets and the Atiyah class

* The jets of a semifree module `F` are an extension of `F` by `Ω ⊗ F`, and the jet of `r x` is
  `r` times that of `x` plus `dr ⊗ x`.
* The Atiyah class takes a generator `e_i` with `d e_i = ∑ δ_ij e_j` to `∑ dδ_ij ⊗ e_j`; it is
  represented by the boundary of any graded linear section of the jets and by the curvature of any
  connection, and vanishes exactly when some connection commutes with the differential. That of
  `E ⊗ F` is `a_E ⊗ 1 + 1 ⊗ a_F`, and a pairing of `E` with `F` makes the two classes adjoint up to
  the sign `-1`.
* For a free resolution `F → M` of a module over an ordinary commutative algebra it gives back the
  classical Atiyah class, that of the extension of `M` by `Ω ⊗ M` formed by the first jets of `M`.
* A class `ξ` contracts it to `∑ ξ(dδ_ij) e_j`, naturally in the module, so that contractions
  commute up to the Koszul sign. For a vector field `ξ` the contraction vanishes exactly when there
  is a connection along `ξ`; on the functions on a divisor `p = 0`, exactly when `p` divides `ξ p`,
  that is when `ξ` is tangent to the divisor. On a holomorphic bundle of rank two over the product
  of a complex torus and a line it is not zero.
* Over `ℚ[ε]` with `|ε| = 1` the residue field has the resolution `d e_{n+1} = ε e_n`, and the
  derivation `∂/∂ε` contracts its Atiyah class to the shift `e_{n+1} ↦ e_n`, which is not zero.
-/

section

universe u v

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG.AtiyahClassSanity

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- The jets are an extension: the inclusion is injective, the projection is surjective and its
kernel is the image of the inclusion. -/
theorem jets_extension : Function.Injective (jetInclusion F).1 ∧
    Function.Surjective (jetProjection F).1 ∧
    ∀ z, (jetProjection F).1 z = 0 ↔ ∃ w, (jetInclusion F).1 w = z := by
  refine ⟨inclusionMap_injective F, fun x => ⟨sectionMap F x,
    DFunLike.congr_fun (projectionMap_comp_sectionMap F) x⟩, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · refine ⟨Finsupp.mapRange.addMonoidHom (retraction (R := R))
      (z : F.basis →₀ (firstNeighbourhood R).obj.carrier), Finsupp.ext fun i => ?_⟩
    let z' : F.basis →₀ (firstNeighbourhood R).obj.carrier := z
    let P : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
      projectionMap F
    have hi : (augmentation R).hom.toAlgHom (z' i) = 0 :=
      DFunLike.congr_fun (show P z' = 0 from hz) i
    change z' i - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom (z' i)) = z' i
    rw [hi, map_zero, sub_zero]
  · rintro ⟨w, rfl⟩
    let w' : F.basis →₀ (differentials R).carrier := w
    exact Finsupp.ext fun i => (w' i).2

/-- The jet of an element `x` projects to `x`, commutes with the differential, and the jet of `r x`
is `r` times that of `x` plus `dr ⊗ x`. -/
theorem exists_jet : ∃ j : F.toDGModule.carrier →+ (jets F).carrier,
    (∀ x, (jetProjection F).1 (j x) = x) ∧ (∀ x, j (F.toDGModule.d x) = (jets F).d (j x)) ∧
    ∀ m r, r ∈ R.obj.deg m → ∀ x, j (r • x) = (jetInclusion F).1
      (FurtherTheory.AtiyahConnection.differentialTensor F m r x) + r • j x :=
  ⟨FurtherTheory.AtiyahConnection.jet F,
    DFunLike.congr_fun (FurtherTheory.AtiyahConnection.projectionMap_comp_jet F),
    FurtherTheory.AtiyahConnection.jet_d F,
    fun _ _ => FurtherTheory.AtiyahConnection.jet_smul F⟩

/-- On a generator the boundary has the differentials of the matrix of the differential as
components. -/
theorem boundaryMap_gen (i j : F.basis) :
    (show F.basis →₀ (differentials R).carrier from boundaryMap F (Finsupp.single i 1)) j =
      universalDerivation R (F.differential i j) :=
  FurtherTheory.AtiyahVectorField.boundaryMap_single F i j

/-- The boundary of a free module with zero differential vanishes. -/
theorem atiyahClass_free {ι : Type u} (degree : ι → ℤ) :
    atiyahClass (SemifreeModule.free R.obj degree) = 0 := by
  let F := SemifreeModule.free R.obj degree
  have h : boundaryMap F = 0 := by
    refine Finsupp.addHom_ext fun (i : F.basis) c => ?_
    let b : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ (differentials R).carrier) := boundaryMap F
    change b (Finsupp.single i c) = 0
    have e : (Finsupp.single i c : F.basis →₀ R.obj.carrier) = c • Finsupp.single i 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hb : b (Finsupp.single i 1) = 0 := Finsupp.ext fun j =>
      (boundaryMap_gen F i j).trans (map_zero _)
    refine (congrArg b e).trans ?_
    induction c using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => rw [zero_smul, map_zero]
    | add c c' hc hc' =>
      rw [add_smul, map_add, hc (by rw [Finsupp.smul_single, smul_eq_mul, mul_one]),
        hc' (by rw [Finsupp.smul_single, smul_eq_mul, mul_one]), add_zero]
    | @homogeneous m c =>
      refine ((boundaryMap_mem F).1.2 c.2 _).trans ?_
      change ((-1 * m).negOnePow : ℤ) •
        ((c : R.obj.carrier) • b (Finsupp.single i 1) : F.basis →₀ (differentials R).carrier) = 0
      rw [hb, smul_zero, smul_zero]
  exact congrArg homClass (Subtype.ext h)

/-- On a generator the contraction with a class `ξ` of maps `Ω → R[q]` has the values of `ξ` on the
differentials of the matrix as components. -/
theorem contractAtiyah_generator {q : ℕ}
    (ξ : homCycles (differentials R) (DGModule.self R.obj) (-q)) :
    ∃ f, contractAtiyah F (homClass ξ) = homClass f ∧
      ∀ i j, (show F.basis →₀ R.obj.carrier from f.1 (Finsupp.single i 1)) j =
        ξ.1 (universalDerivation R (F.differential i j)) :=
  ⟨_, rfl, fun i j => congrArg ξ.1 (boundaryMap_gen F i j)⟩

/-- On a generator the contraction of degree two with `ξ` has the values of `ξ` on the differentials
of the matrix as components. -/
theorem contractAtiyah_gen
    (ξ : homCycles (differentials R) (DGModule.self R.obj) (-1)) :
    ∃ f : homCycles F.toDGModule F.toDGModule (-2),
      contractAtiyah F (homClass (n := -1) ξ) = homClass f ∧
      ∀ i j, (show F.basis →₀ R.obj.carrier from f.1 (Finsupp.single i 1)) j =
        ξ.1 (universalDerivation R (F.differential i j)) :=
  ⟨_, rfl, fun i j => congrArg ξ.1 (boundaryMap_gen F i j)⟩

/-- Any graded linear section of the jets has a boundary that represents the Atiyah class. -/
theorem atiyahClass_of_section (s : F.toDGModule.carrier →+ (jets F).carrier)
    (hs : s ∈ gradedHom F.toDGModule (jets F) 0)
    (hps : (jetProjection F).1.comp s = AddMonoidHom.id _)
    (a : homCycles F.toDGModule ((differentials R).tensorSemifree F) (-1))
    (ha : (jetInclusion F).1.comp a.1 = homD F.toDGModule (jets F) 0 s) :
    homClass a = atiyahClass F := by
  let h : F.toDGModule.carrier →+ ((differentials R).tensorSemifree F).carrier :=
    (Finsupp.mapRange.addMonoidHom (retraction (R := R))).comp (s - sectionMap F)
  have hp : ∀ x, projectionMap F ((s - sectionMap F) x) = 0 := fun x => by
    rw [AddMonoidHom.sub_apply, map_sub]
    exact sub_eq_zero.2 ((DFunLike.congr_fun hps x).trans
      (DFunLike.congr_fun (projectionMap_comp_sectionMap F) x).symm)
  have hi : ∀ x, inclusionMap F (h x) = (s - sectionMap F) x := fun x => by
    let z : F.basis →₀ (firstNeighbourhood R).obj.carrier := (s - sectionMap F) x
    refine Finsupp.ext fun i => ?_
    let P : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
      projectionMap F
    have hz : (augmentation R).hom.toAlgHom (z i) = 0 :=
      DFunLike.congr_fun (show P z = 0 from hp x) i
    change z i - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom (z i)) = z i
    rw [hz, map_zero, sub_zero]
  have hd := sub_mem hs (sectionMap_mem F)
  have hh : h ∈ gradedHom F.toDGModule ((differentials R).tensorSemifree F) 0 := by
    refine ⟨fun {m x} hx => ?_, fun {e c} hc x => inclusionMap_injective F ?_⟩
    · have := hd.1 hx
      rw [← hi x] at this
      exact this
    · rw [hi, map_zsmul, (inclusionMap_mem F).1.2 hc, zero_mul, Int.negOnePow_zero, Units.val_one,
        one_smul, hi, hd.2 hc, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_map.2 ⟨h, by simpa using hh, ?_⟩)
  change homD _ _ (-1 + 1) h = a.1 - boundaryMap F
  refine AddMonoidHom.ext fun x => inclusionMap_injective F ?_
  rw [AddMonoidHom.sub_apply, map_sub,
    show inclusionMap F (a.1 x) = _ from DFunLike.congr_fun ha x,
    show inclusionMap F (boundaryMap F x) = _ from
      DFunLike.congr_fun (inclusionMap_comp_boundaryMap F) x]
  rw [← AddMonoidHom.sub_apply, ← map_sub]
  have h1 := homD_comp (M := F.toDGModule) (P := jets F) 0 0 (inclusionMap F) h
  rw [show homD ((differentials R).tensorSemifree F) (jets F) 0 (inclusionMap F) = 0 from
    (inclusionMap_mem F).2, show (inclusionMap F).comp h = s - sectionMap F from
      AddMonoidHom.ext hi, AddMonoidHom.zero_comp, Int.negOnePow_zero, Units.val_one,
    one_smul] at h1
  simp only [zero_add] at h1
  rw [show (-1 : ℤ) + 1 = 0 by norm_num]
  exact (DFunLike.congr_fun h1 x).symm

/-- The Atiyah class is the obstruction to a connection `F → Ω ⊗ F` that commutes with the
differential. -/
theorem atiyahClass_eq_zero_iff :
    atiyahClass F = 0 ↔ ∃ D, FurtherTheory.AtiyahConnection.IsConnection F D :=
  FurtherTheory.AtiyahConnection.atiyahClass_eq_zero_iff_connection F

section Curvature

open FurtherTheory.AtiyahConnection

/-- A connection on the graded module that underlies `F`: it need not commute with the
differential. -/
structure IsGradedConnection
    (D : F.toDGModule.carrier →+ ((differentials R).tensorSemifree F).carrier) : Prop where
  /-- The connection keeps degrees. -/
  map_mem : ∀ {n x}, x ∈ F.toDGModule.deg n → D x ∈ ((differentials R).tensorSemifree F).deg n
  /-- The Leibniz rule `D (r x) = dr ⊗ x + r D x`. -/
  leibniz : ∀ {m r}, r ∈ R.obj.deg m → ∀ x, D (r • x) = differentialTensor F m r x + r • D x

/-- Every semifree module has connections `D` of this kind, and the class of the curvature
`D d - d D` of each of them is the Atiyah class. -/
theorem atiyahClass_eq_curvature : (∃ D, IsGradedConnection F D) ∧ ∀ D, IsGradedConnection F D →
    ∃ f : homCycles F.toDGModule ((differentials R).tensorSemifree F) (-1),
      (∀ x, f.1 x = D (F.toDGModule.d x) - ((differentials R).tensorSemifree F).d (D x)) ∧
        atiyahClass F = homClass f := by
  refine ⟨?_, fun D hD => ?_⟩
  · have hp : (projectionMap F).comp (jet F - sectionMap F) = 0 := by
      rw [AddMonoidHom.comp_sub, projectionMap_comp_jet, projectionMap_comp_sectionMap, sub_self]
    have e : ∀ x, inclusionMap F (retract (jet F - sectionMap F) x) = jet F x - sectionMap F x :=
      fun x => DFunLike.congr_fun (inclusionMap_comp_retract hp) x
    refine ⟨retract (jet F - sectionMap F), fun {n x} hx => ?_,
      fun {m r} hr x => inclusionMap_injective F ?_⟩
    · have h := sub_mem (jet_mem F hx) (by simpa using (sectionMap_mem F).1 hx)
      rw [← e x] at h
      exact h
    · have h : sectionMap F (r • x) = r • sectionMap F x := by
        rw [(sectionMap_mem F).2 hr, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      rw [e, map_add, smul_of_mem (inclusionMap_mem F) hr, e, jet_smul F hr, h, smul_sub,
        add_sub_assoc]
  · let s := jet F - (inclusionMap F).comp D
    have hs : s ∈ gradedHom F.toDGModule (jets F) 0 := by
      refine ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩
      · rw [add_zero]
        exact sub_mem (jet_mem F hx) (by simpa using (inclusionMap_mem F).1.1 (hD.map_mem hx))
      · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
        change jet F (a • x) - inclusionMap F (D (a • x)) = a • (jet F x - inclusionMap F (D x))
        rw [jet_smul F ha, hD.leibniz ha, map_add, smul_of_mem (inclusionMap_mem F) ha, smul_sub]
        abel
    have hps : (projectionMap F).comp s = AddMonoidHom.id _ := by
      rw [AddMonoidHom.comp_sub, projectionMap_comp_jet, ← AddMonoidHom.comp_assoc,
        projectionMap_comp_inclusionMap, AddMonoidHom.zero_comp, sub_zero]
    let f := -homD F.toDGModule ((differentials R).tensorSemifree F) 0 D
    have hfx : ∀ x, f x = D (F.toDGModule.d x) - ((differentials R).tensorSemifree F).d (D x) :=
      fun x => by
        change -(homD F.toDGModule ((differentials R).tensorSemifree F) 0 D x) = _
        rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, neg_sub]
    have hf : (inclusionMap F).comp f = homD F.toDGModule (jets F) 0 s := by
      refine AddMonoidHom.ext fun x => ?_
      rw [AddMonoidHom.comp_apply, hfx, homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
      change _ = (jets F).d (jet F x - inclusionMap F (D x)) -
        (jet F (F.toDGModule.d x) - inclusionMap F (D (F.toDGModule.d x)))
      rw [map_sub, map_sub, jet_d, d_of_mem (inclusionMap_mem F)]
      abel
    have hp : (projectionMap F).comp (homD F.toDGModule (jets F) 0 s) = 0 := by
      rw [← hf, ← AddMonoidHom.comp_assoc, projectionMap_comp_inclusionMap, AddMonoidHom.zero_comp]
    have hr : retract (homD F.toDGModule (jets F) 0 s) = f :=
      AddMonoidHom.ext fun x => inclusionMap_injective F
        ((DFunLike.congr_fun (inclusionMap_comp_retract hp) x).trans
          (DFunLike.congr_fun hf x).symm)
    have hm : f ∈ homCycles F.toDGModule ((differentials R).tensorSemifree F) (-1) := by
      refine ⟨hr ▸ retract_mem (by simpa using homD_mem _ _ hs) hp, ?_⟩
      change homD _ _ (-1) (-homD _ _ 0 D) = 0
      rw [map_neg, ← zero_sub (1 : ℤ), homD_homD, neg_zero]
    exact ⟨⟨f, hm⟩, hfx, (atiyahClass_of_section F s hs hps ⟨f, hm⟩ hf).symm⟩

end Curvature

section Tensor

open FurtherTheory.SemifreeProduct FurtherTheory.AtiyahTensor

variable (E F : SemifreeModule R.obj)

/-- The Atiyah class of a tensor product is `a_E ⊗ 1 + 1 ⊗ a_F`. -/
theorem atiyahClass_tensor :
    atiyahClass (product E F) = onLeft _ E F (atiyahClass E) + onRight _ E F (atiyahClass F) :=
  atiyahClass_product E F

/-- A pairing `e : E ⊗ F → R` makes the Atiyah classes of `E` and `F` adjoint up to the sign `-1`.
In particular the dual of `F` has minus the transposed class. -/
theorem atiyahClass_dual (e : homCycles (product E F).toDGModule
    (SemifreeModule.free R.obj fun _ : PUnit => 0).toDGModule 0) :
    homComp (add_zero (-1)) (homClass (oneTensorCycle e)) (onLeft _ E F (atiyahClass E)) =
      -homComp (add_zero (-1)) (homClass (oneTensorCycle e)) (onRight _ E F (atiyahClass F)) :=
  atiyahClass_pairing (atiyahClass_free _) e

end Tensor

/-- The contraction commutes with the classes of all maps of semifree modules, of every degree. -/
theorem contractAtiyah_commutes {F G : SemifreeModule R.obj} {n l : ℤ} (h1 : n + -2 = l)
    (h2 : -2 + n = l) (x : homHomology (differentials R) (DGModule.self R.obj) (-1))
    (y : homHomology F.toDGModule G.toDGModule n) :
    homComp h1 (contractAtiyah G x) y = homComp h2 y (contractAtiyah F x) :=
  contractAtiyah_natural h1 h2 x y

/-- The contractions with a class of degree `q` are an endomorphism of degree `q + 1` of the
identity functor: they commute with a class of degree `n` up to the sign `(-1)^(n (q + 1))`. -/
theorem contractAtiyah_commutes_of_degree {F G : SemifreeModule R.obj} {q : ℕ} {n l : ℤ}
    (h1 : n + -(q + 1 : ℕ) = l) (h2 : -(q + 1 : ℕ) + n = l)
    (x : homHomology (differentials R) (DGModule.self R.obj) (-q))
    (y : homHomology F.toDGModule G.toDGModule n) :
    homComp h1 (contractAtiyah G x) y =
      ((n * (q + 1)).negOnePow : ℤ) • homComp h2 y (contractAtiyah F x) :=
  FurtherTheory.AtiyahContraction.contractAtiyah_natural_of_degree h1 h2 x y

/-- The contractions with classes of degrees `p` and `q` commute up to the sign
`(-1)^((p + 1) (q + 1))`. In particular those with vector fields anticommute. -/
theorem contractAtiyah_comp_contractAtiyah {p q : ℕ} {l : ℤ}
    (h1 : -(q + 1 : ℕ) + -(p + 1 : ℕ) = l) (h2 : -(p + 1 : ℕ) + -(q + 1 : ℕ) = l)
    (x : homHomology (differentials R) (DGModule.self R.obj) (-p))
    (y : homHomology (differentials R) (DGModule.self R.obj) (-q)) :
    homComp h1 (contractAtiyah F x) (contractAtiyah F y) =
      (-1 : ℤ) ^ ((p + 1) * (q + 1)) • homComp h2 (contractAtiyah F y) (contractAtiyah F x) := by
  refine (contractAtiyah_commutes_of_degree h1 h2 x _).trans (congrArg (· • _) ?_)
  rw [show (-(q + 1 : ℕ) * (p + 1) : ℤ) = -(((p + 1) * (q + 1) : ℕ) : ℤ) by push_cast; ring,
    Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]

section VectorField

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A vector field is a class of maps `Ω → R` of degree zero. -/
theorem exists_vectorField (δ : DGDerivation R) :
    ∃ ξ : homCycles (differentials R) (DGModule.self R.obj) 0,
      ∀ a, ξ.1 (universalDerivation R a) = δ.toLinearMap a :=
  FurtherTheory.AtiyahVectorField.exists_cycle δ

/-- The contraction with a vector field is the obstruction to a connection along it that commutes
with the differential. -/
theorem contractAtiyah_vectorField_eq_zero_iff (δ : DGDerivation R) (F : SemifreeModule R.obj)
    (ξ : homCycles (differentials R) (DGModule.self R.obj) 0)
    (hξ : ∀ a, ξ.1 (universalDerivation R a) = δ.toLinearMap a) :
    contractAtiyah F (q := 0) (homClass ξ) = 0 ↔ ∃ M : ConnectionModule δ, M.toSemifree = F :=
  FurtherTheory.AtiyahVectorField.contractAtiyah_eq_zero_iff F hξ

/-- The contraction with a vector field `D` vanishes on the functions on the divisor `p = 0` exactly
when `p` divides `D p`, that is when `D` is tangent to the divisor. -/
theorem contractAtiyah_divisor_eq_zero_iff {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (p : A)
    (ξ : homCycles (differentials (CommDGAlgCat.ofAlgebra k A)) (DGModule.self _) 0)
    (hξ : ∀ a, ξ.1 (universalDerivation (CommDGAlgCat.ofAlgebra k A) a) = D a) :
    contractAtiyah (FurtherTheory.Divisor.functions k p) (q := 0) (homClass ξ) = 0 ↔ p ∣ D p := by
  obtain ⟨f, hf, hfi⟩ := contractAtiyah_generator (q := 0) (FurtherTheory.Divisor.functions k p) ξ
  have h : FurtherTheory.Divisor.coefficient f.1 = D p :=
    (hfi (1 : Fin 2) (0 : Fin 2)).trans ((congrArg (fun a => ξ.1 (universalDerivation _ a))
      Finsupp.single_eq_same).trans (hξ p))
  rw [hf, ← h]
  exact FurtherTheory.Divisor.homClass_eq_zero_iff_dvd f

/-- On the affine line the vector field `d/dx` has a non-zero contraction on the functions on the
origin, and `x d/dx` has contraction zero. -/
theorem exists_contractAtiyah_origin :
    ∃ ξ η : homCycles (differentials (CommDGAlgCat.ofAlgebra ℚ (MvPolynomial (Fin 1) ℚ)))
        (DGModule.self _) 0,
      contractAtiyah (FurtherTheory.Divisor.functions ℚ (MvPolynomial.X (0 : Fin 1))) (q := 0)
          (homClass ξ) ≠ 0 ∧
        homClass η ≠ 0 ∧
        contractAtiyah (FurtherTheory.Divisor.functions ℚ (MvPolynomial.X (0 : Fin 1))) (q := 0)
          (homClass η) = 0 := by
  let x : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
  let D : Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ) := MvPolynomial.pderiv 0
  obtain ⟨ξ, hξ⟩ := exists_vectorField (DGDerivation.ofDerivation D)
  obtain ⟨η, hη⟩ := exists_vectorField (DGDerivation.ofDerivation (x • D))
  refine ⟨ξ, η, fun h => ?_, fun h => ?_, (contractAtiyah_divisor_eq_zero_iff (x • D) x η hη).2
    ⟨D x, rfl⟩⟩
  · obtain ⟨y, hy⟩ := (contractAtiyah_divisor_eq_zero_iff D x ξ hξ).1 h
    rw [show D x = 1 from MvPolynomial.pderiv_X_self 0] at hy
    simpa [x] using congrArg (MvPolynomial.eval 0) hy
  · obtain ⟨g, -, h1⟩ := (homClass_eq_zero_iff η).1 h
    have h2 := DFunLike.congr_fun h1 (universalDerivation (CommDGAlgCat.ofAlgebra ℚ _) x)
    rw [homD_apply, ← universalDerivation_d, hη,
      show (CommDGAlgCat.ofAlgebra ℚ _).obj.d x = 0 from rfl, map_zero, map_zero, smul_zero,
      sub_zero] at h2
    have h3 : (0 : MvPolynomial (Fin 1) ℚ) = x * D x := h2
    rw [show D x = 1 from MvPolynomial.pderiv_X_self 0, mul_one] at h3
    exact MvPolynomial.X_ne_zero _ h3.symm

open AtiyahWitness

/-- On the product of the complex torus `ℂ / (ℤ + i ℤ)` and a line with coordinate `w`, take the
holomorphic bundle of rank two with `∂̄ e₀ = 0` and `∂̄ e₁ = w dz̄ e₀`. The contraction of its
Atiyah class with the vector field `d/dw` is not zero. -/
theorem contractAtiyah_torusBundle_ne_zero :
    ∃ ξ : homCycles (differentials torusLine) (DGModule.self torusLine.obj) 0,
      (∀ a, ξ.1 (universalDerivation torusLine a) = (lineField dbarDerivation).toLinearMap a) ∧
        contractAtiyah torusBundle (q := 0) (homClass ξ) ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_vectorField (lineField dbarDerivation)
  refine ⟨ξ, hξ, fun h => ?_⟩
  obtain ⟨M, hM⟩ := (contractAtiyah_vectorField_eq_zero_iff _ _ ξ hξ).1 h
  exact torusBundle_ne M hM

/-- The Atiyah class of this bundle is not zero. -/
theorem atiyahClass_torusBundle_ne_zero : atiyahClass torusBundle ≠ 0 := fun h => by
  obtain ⟨ξ, -, hξ⟩ := contractAtiyah_torusBundle_ne_zero
  refine hξ ?_
  rw [contractAtiyah, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, h, map_zero]

end VectorField

section Classical

open CommDGAlgCat
open scoped KaehlerDifferential TensorProduct

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (M : Type u) [AddCommGroup M]
  [Module A M]

/-- The first jets of a module `M` over a commutative algebra `A`: the group `M ⊕ (Ω ⊗ M)` with the
scalars `a (m, w) = (a m, a w - da ⊗ m)`, in which `(m, 0)` is the jet of `m`. -/
def ClassicalJets : Type u := M × (Ω[A⁄k] ⊗[A] M)

noncomputable instance : AddCommGroup (ClassicalJets k A M) :=
  inferInstanceAs (AddCommGroup (M × (Ω[A⁄k] ⊗[A] M)))

noncomputable instance : Module A (ClassicalJets k A M) where
  smul a x := (a • x.1, a • x.2 - KaehlerDifferential.D k A a ⊗ₜ x.1)
  one_smul x := Prod.ext (one_smul A _) (by
    change (1 : A) • x.2 - KaehlerDifferential.D k A 1 ⊗ₜ x.1 = x.2
    rw [Derivation.map_one_eq_zero, TensorProduct.zero_tmul, sub_zero, one_smul])
  mul_smul a b x := Prod.ext (mul_smul a b _) (by
    change (a * b) • x.2 - KaehlerDifferential.D k A (a * b) ⊗ₜ x.1 =
      a • (b • x.2 - KaehlerDifferential.D k A b ⊗ₜ x.1) -
        KaehlerDifferential.D k A a ⊗ₜ (b • x.1)
    rw [Derivation.leibniz, TensorProduct.add_tmul, mul_smul, smul_sub, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel)
  smul_zero a := Prod.ext (smul_zero a) (by
    change a • (0 : Ω[A⁄k] ⊗[A] M) - KaehlerDifferential.D k A a ⊗ₜ (0 : M) = 0
    rw [smul_zero, TensorProduct.tmul_zero, sub_zero])
  smul_add a x y := Prod.ext (smul_add a _ _) (by
    change a • (x.2 + y.2) - KaehlerDifferential.D k A a ⊗ₜ (x.1 + y.1) =
      (a • x.2 - KaehlerDifferential.D k A a ⊗ₜ x.1) +
        (a • y.2 - KaehlerDifferential.D k A a ⊗ₜ y.1)
    rw [smul_add, TensorProduct.tmul_add]
    abel)
  add_smul a b x := Prod.ext (add_smul a b _) (by
    change (a + b) • x.2 - KaehlerDifferential.D k A (a + b) ⊗ₜ x.1 =
      (a • x.2 - KaehlerDifferential.D k A a ⊗ₜ x.1) +
        (b • x.2 - KaehlerDifferential.D k A b ⊗ₜ x.1)
    rw [add_smul, map_add, TensorProduct.add_tmul]
    abel)
  zero_smul x := Prod.ext (zero_smul A _) (by
    change (0 : A) • x.2 - KaehlerDifferential.D k A 0 ⊗ₜ x.1 = 0
    rw [zero_smul, map_zero, TensorProduct.zero_tmul, sub_zero])

noncomputable local instance : Module A (differentials (ofAlgebra k A)).carrier :=
  (differentials (ofAlgebra k A)).module

variable {k A M} (F : SemifreeModule (ofAlgebra k A).obj) (ε : F.basis → M)

/-- The map `1 ⊗ ε` from `Ω ⊗ F` to `Ω ⊗ M`, for the map `ε` from `F` to `M` with given values on the
generators. -/
noncomputable def tensorAugmentation :
    ((differentials (ofAlgebra k A)).tensorSemifree F).carrier →+ Ω[A⁄k] ⊗[A] M :=
  Finsupp.liftAddHom fun i => AddMonoidHom.mk' (fun w => (kaehlerEquiv k A).symm w ⊗ₜ ε i)
    fun v w => by rw [map_add, TensorProduct.add_tmul]

/-- The map `∑ a_i e_i ↦ ∑ da_i ⊗ ε_i`. -/
noncomputable def differentialAugmentation : (F.basis →₀ A) →+ Ω[A⁄k] ⊗[A] M :=
  Finsupp.liftAddHom fun i => AddMonoidHom.mk' (fun c => KaehlerDifferential.D k A c ⊗ₜ ε i)
    fun b c => by rw [map_add, TensorProduct.add_tmul]

theorem differentialAugmentation_smul (a : A) (x : F.basis →₀ A) :
    differentialAugmentation F ε (a • x) = a • differentialAugmentation F ε x +
      KaehlerDifferential.D k A a ⊗ₜ Finsupp.linearCombination A ε x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, map_add, smul_add, TensorProduct.tmul_add]
    abel
  | single i c =>
    rw [Finsupp.smul_single, Finsupp.linearCombination_single]
    refine (Finsupp.liftAddHom_apply_single _ i _).trans ((?_ : _ = _).trans (congrArg (a • · + _)
      (Finsupp.liftAddHom_apply_single _ i c).symm))
    change KaehlerDifferential.D k A (a * c) ⊗ₜ[A] ε i =
      a • (KaehlerDifferential.D k A c ⊗ₜ ε i) + KaehlerDifferential.D k A a ⊗ₜ (c • ε i)
    rw [Derivation.leibniz, TensorProduct.add_tmul, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Over an algebra in degree zero the differential of a semifree module is linear. -/
theorem extendD_ofAlgebra_single (i : F.basis) (a : A) :
    (SemifreeModule.extendD (ofAlgebra k A).obj F.differential (Finsupp.single i a) :
      F.basis →₀ A) = a • (F.differential i : F.basis →₀ A) := by
  refine (SemifreeModule.extendD_single F.differential i a).trans ?_
  rw [Twist.twist_apply (mem_degreeZeroDeg_zero a), Int.negOnePow_zero, Units.val_one, one_smul]
  exact (congrArg (· + _) (Finsupp.single_zero i)).trans (zero_add _)

theorem tensorAugmentation_smul (a : (ofAlgebra k A).obj.carrier)
    (y : F.basis →₀ (differentials (ofAlgebra k A)).carrier) :
    tensorAugmentation F ε (a • y) = (a : A) • tensorAugmentation F ε y := by
  let T : (F.basis →₀ (differentials (ofAlgebra k A)).carrier) →+ Ω[A⁄k] ⊗[A] M :=
    tensorAugmentation F ε
  have hT (i : F.basis) (w : (differentials (ofAlgebra k A)).carrier) :
      T (Finsupp.single i w) = (kaehlerEquiv k A).symm w ⊗ₜ ε i :=
    Finsupp.liftAddHom_apply_single _ i w
  change T (a • y) = (a : A) • T y
  induction y using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | single i w =>
    rw [Finsupp.smul_single, hT, hT, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[A] ε i) ((AddEquiv.symm_apply_eq _).2 (by
      rw [kaehlerEquiv_smul, AddEquiv.apply_symm_apply]))

/-- The boundary of the jets is the matrix of the differential, differentiated. -/
theorem tensorAugmentation_boundaryMap
    (hε : ∀ i, Finsupp.linearCombination A ε (F.differential i) = 0) (x : F.basis →₀ A) :
    tensorAugmentation F ε (boundaryMap F x) = differentialAugmentation F ε
      (SemifreeModule.extendD (ofAlgebra k A).obj F.differential x) := by
  let B : (F.basis →₀ A) →+ (F.basis →₀ (differentials (ofAlgebra k A)).carrier) := boundaryMap F
  let T : (F.basis →₀ (differentials (ofAlgebra k A)).carrier) →+ Ω[A⁄k] ⊗[A] M :=
    tensorAugmentation F ε
  have h1 (i : F.basis) : T (B (Finsupp.single i 1)) =
      differentialAugmentation F ε (F.differential i) := by
    have h : B (Finsupp.single i 1) = Finsupp.mapRange.addMonoidHom
        (universalDerivation (ofAlgebra k A)) (F.differential i) :=
      Finsupp.ext fun j => FurtherTheory.AtiyahVectorField.boundaryMap_single F i j
    rw [h]
    refine (Finsupp.sum_mapRange_index (hf := map_zero (universalDerivation (ofAlgebra k A)))
      fun j => map_zero _).trans (Finsupp.sum_congr fun j _ => ?_)
    exact congrArg (· ⊗ₜ[A] ε j) ((AddEquiv.symm_apply_eq _).2 (kaehlerEquiv_D k A _).symm)
  have h2 (i : F.basis) (a : A) : B (Finsupp.single i a) =
      (a : (ofAlgebra k A).obj.carrier) • B (Finsupp.single i 1) := by
    have h : B (a • Finsupp.single i 1) = ((-1 * 0 : ℤ).negOnePow : ℤ) •
        (a : (ofAlgebra k A).obj.carrier) • B (Finsupp.single i 1) :=
      (boundaryMap_mem F).1.2 (mem_degreeZeroDeg_zero a) _
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one, mul_zero, Int.negOnePow_zero, Units.val_one,
      one_smul] at h
  refine DFunLike.congr_fun (Finsupp.addHom_ext (f := T.comp B)
    (g := (differentialAugmentation F ε).comp
      (SemifreeModule.extendD (ofAlgebra k A).obj F.differential)) fun i a => ?_) x
  change T (B (Finsupp.single i a)) =
    differentialAugmentation F ε (SemifreeModule.extendD (ofAlgebra k A).obj F.differential
      (Finsupp.single i a))
  rw [extendD_ofAlgebra_single, differentialAugmentation_smul, hε, TensorProduct.tmul_zero, add_zero,
    ← h1, h2]
  exact tensorAugmentation_smul F ε a _

/-- **The classical Atiyah class.** Let `F → M` be a free resolution of a module over an ordinary
commutative algebra, or any augmentation `ε` that kills the boundaries. Then the extension of `M` by
`Ω ⊗ M` formed by the first jets of `M` has the image of the Atiyah class of `F` as its class: `ε`
lifts to a linear map `σ` from `F` to the jets whose boundary `-σ d` is `(1 ⊗ ε) a_F`. -/
theorem exists_lift_classicalJets
    (hε : ∀ i, Finsupp.linearCombination A ε (F.differential i) = 0) :
    ∃ σ : (F.basis →₀ A) →ₗ[A] ClassicalJets k A M,
      (∀ x, (σ x).1 = Finsupp.linearCombination A ε x) ∧
      ∀ x : F.basis →₀ A, -σ (F.toDGModule.d x) = (0, tensorAugmentation F ε (boundaryMap F x)) := by
  refine ⟨{ toFun x := (Finsupp.linearCombination A ε x, -differentialAugmentation F ε x)
            map_add' x y := Prod.ext (map_add _ x y) (by
              change -differentialAugmentation F ε (x + y) =
                -differentialAugmentation F ε x + -differentialAugmentation F ε y
              rw [map_add, neg_add])
            map_smul' a x := Prod.ext (map_smul _ a x) (by
              change -differentialAugmentation F ε (a • x) = a • -differentialAugmentation F ε x -
                KaehlerDifferential.D k A a ⊗ₜ Finsupp.linearCombination A ε x
              rw [differentialAugmentation_smul, neg_add, smul_neg, sub_eq_add_neg]) },
    fun _ => rfl, fun x => Prod.ext ?_ ?_⟩
  · change -Finsupp.linearCombination A ε
      (SemifreeModule.extendD (ofAlgebra k A).obj F.differential x) = 0
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, neg_add, hx, hy, add_zero]
    | single i a => rw [extendD_ofAlgebra_single, map_smul, hε, smul_zero, neg_zero]
  · change - -differentialAugmentation F ε
      (SemifreeModule.extendD (ofAlgebra k A).obj F.differential x) = _
    rw [neg_neg, tensorAugmentation_boundaryMap F ε hε]

end Classical

section Example

open CommDGAlgCat DualNumber TrivSqZeroExt

open DGExamples (closedOddDual)

open OddResidueField

/-- The Atiyah class of the residue field of `ℚ[ε]` is not zero. -/
theorem atiyahClass_residueField_ne_zero : atiyahClass residueField ≠ 0 := by
  intro hz
  obtain ⟨f, hf, hfi⟩ := contractAtiyah_gen residueField derivationCycle
  have h0 : homClass f = 0 := by
    rw [← hf, contractAtiyah, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, hz, map_zero]
  refine homClass_ne_zero f 1 (ne_of_eq_of_ne ?_ one_ne_zero) h0
  change (dual ((show ℕ →₀ closedOddDual.obj.carrier from f.1 (gen 1)) 0)).fst = 1
  refine (congrArg (fun c => (dual c).fst) (hfi (1 : ℕ) (0 : ℕ))).trans ?_
  refine (congrArg (fun c => (dual c).fst) (congrArg (fun e => derivationCycle.1
    (universalDerivation closedOddDual e)) Finsupp.single_eq_same)).trans ?_
  exact (congrArg TrivSqZeroExt.fst (derivationCycle_universalDerivation oddVariable rfl)).trans
      fst_one

/-- The contraction of some Atiyah class is not zero. -/
theorem exists_contractAtiyah_ne_zero : ∃ (R : CommDGAlgCat.{0} ℚ) (F : SemifreeModule R.obj)
    (ξ : homHomology (differentials R) (DGModule.self R.obj) (-1)), contractAtiyah F ξ ≠ 0 := by
  obtain ⟨f, hf, hfi⟩ := contractAtiyah_gen residueField derivationCycle
  refine ⟨closedOddDual, residueField, homClass derivationCycle, fun hz => ?_⟩
  refine homClass_ne_zero f 1 (ne_of_eq_of_ne (b := 1) ?_ one_ne_zero) (hf.symm.trans hz)
  refine (congrArg (fun c => (dual c).fst) (hfi (1 : ℕ) (0 : ℕ))).trans ?_
  refine (congrArg (fun c => (dual c).fst) (congrArg (fun e => derivationCycle.1
    (universalDerivation closedOddDual e)) Finsupp.single_eq_same)).trans ?_
  exact (congrArg TrivSqZeroExt.fst (derivationCycle_universalDerivation oddVariable rfl)).trans
      fst_one

/-- The Atiyah class of some module is not zero. -/
theorem exists_atiyahClass_ne_zero : ∃ (R : CommDGAlgCat.{0} ℚ) (F : SemifreeModule R.obj),
    atiyahClass F ≠ 0 :=
  ⟨closedOddDual, residueField, atiyahClass_residueField_ne_zero⟩

/-- The inclusion and the projection of some jets are not zero. -/
theorem exists_jetInclusion_jetProjection_ne_zero :
    ∃ (R : CommDGAlgCat.{0} ℚ) (F : SemifreeModule R.obj),
      (jetInclusion F).1 ≠ 0 ∧ (jetProjection F).1 ≠ 0 := by
  refine ⟨closedOddDual, residueField, fun hz => ?_, fun hz => ?_⟩
  · let w : ℕ →₀ (differentials closedOddDual).carrier :=
      Finsupp.single 0 (universalDerivation closedOddDual oddVariable)
    have hw : universalDerivation closedOddDual oddVariable = 0 :=
      Finsupp.single_eq_zero.1 ((jets_extension residueField).1
        (show (jetInclusion residueField).1 w = (jetInclusion residueField).1 0 by rw [hz]; rfl))
    have h := derivationCycle_universalDerivation oddVariable rfl
    rw [hw, map_zero] at h
    exact one_ne_zero (congrArg TrivSqZeroExt.fst (h : (0 : DualNumber ℚ) = 1)).symm
  · obtain ⟨x, hx⟩ := (jets_extension residueField).2.1 (gen 0)
    rw [hz] at hx
    have h : (Finsupp.single (0 : ℕ) (1 : closedOddDual.obj.carrier)) 0 = 0 :=
      DFunLike.congr_fun (show (Finsupp.single (0 : ℕ) (1 : closedOddDual.obj.carrier)) = 0 from
          hx.symm) 0
    rw [Finsupp.single_eq_same] at h
    exact one_ne_zero (congrArg TrivSqZeroExt.fst (h : (1 : DualNumber ℚ) = 0))

/-- The inclusion carries `dr ⊗ e_0` to the difference of the two sections at `r`, in the place
of `e_0`. -/
theorem jetInclusion_residueField (r : closedOddDual.obj.carrier) :
    (jetInclusion residueField).1
        (Finsupp.single 0 (universalDerivation closedOddDual r) : ℕ →₀ (differentials
            closedOddDual).carrier) =
      (Finsupp.single 0 ((derivationSection closedOddDual).hom.toAlgHom r -
        (zeroSection closedOddDual).hom.toAlgHom r) : ℕ →₀ (firstNeighbourhood
            closedOddDual).obj.carrier) :=
  Finsupp.mapRange_single (hf := rfl) ..

/-- The projection carries the jet of `r e_0` to `r e_0`. -/
theorem jetProjection_residueField (r : closedOddDual.obj.carrier) :
    (jetProjection residueField).1
        (Finsupp.single 0 ((derivationSection closedOddDual).hom.toAlgHom r) :
          ℕ →₀ (firstNeighbourhood closedOddDual).obj.carrier) =
      (Finsupp.single 0 r : ℕ →₀ closedOddDual.obj.carrier) :=
  (Finsupp.mapRange_single (hf := map_zero (augmentation closedOddDual).hom.toAlgHom) ..).trans
    (congrArg _ (augmentation_derivationSection_apply r))

/-- The derivation `∂/∂ε` contracts the Atiyah class of the residue field to the class of the
shift `e_{n+1} ↦ e_n`. -/
theorem contractAtiyah_residueField : ∃ f,
    contractAtiyah residueField (homClass derivationCycle) = homClass f ∧
      ∀ n : ℕ, f.1 (gen (n + 1)) = gen n := by
  obtain ⟨f, hf, hfi⟩ := contractAtiyah_gen residueField derivationCycle
  refine ⟨f, hf, fun n => Finsupp.ext fun (j : ℕ) => (hfi (n + 1 : ℕ) j).trans ?_⟩
  change derivationCycle.1 (universalDerivation closedOddDual ((Finsupp.single n oddVariable) j)) =
    (Finsupp.single n (1 : closedOddDual.obj.carrier)) j
  by_cases e : n = j
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact derivationCycle_universalDerivation oddVariable rfl
  · rw [Finsupp.single_eq_of_ne (Ne.symm e), Finsupp.single_eq_of_ne (Ne.symm e), map_zero,
        map_zero]
    rfl

end Example

end DerivedGeometry.DG.AtiyahClassSanity

end
