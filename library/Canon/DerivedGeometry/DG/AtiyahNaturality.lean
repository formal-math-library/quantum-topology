import Canon.DerivedGeometry.DG.AtiyahClass
import Canon.DerivedGeometry.DG.HomBaseChange

/-!
# Naturality of the Atiyah class

The endomorphism of degree `-2` given by the Atiyah class and a class `Ω → R` of degree `-1`
commutes with the classes of all maps of semifree modules, of every degree.

## Main results

* `DerivedGeometry.DG.contractAtiyah_natural`.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {F G : SemifreeModule R.obj}

/-- An element killed by the augmentation does not tell the derivation section from the zero
section. -/
lemma mul_derivationSection_eq {v : (firstNeighbourhood R).obj.carrier}
    (h0 : (augmentation R).hom.toAlgHom v = 0) (r : R.obj.carrier) :
    v * (derivationSection R).hom.toAlgHom r = v * (zeroSection R).hom.toAlgHom r := by
  rw [← sub_eq_zero, ← mul_sub]
  obtain ⟨x, hx⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) v
  rw [← hx] at h0 ⊢
  refine (map_mul (DGQuotient.mk (CommDGAlgCat.tensor R R).obj (diagonalSquare R)) x
    ((CommDGAlgCat.tensorRight R R).hom.toAlgHom r -
      (CommDGAlgCat.tensorLeft R R).hom.toAlgHom r)).symm.trans
    (DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare R h0 ?_))
  rw [map_sub, sub_eq_zero]
  exact (one_mul r).trans (mul_one r).symm

lemma inclusionMap_retraction (z : G.basis →₀ (firstNeighbourhood R).obj.carrier)
    (h : projectionMap G z = 0) :
    inclusionMap G (Finsupp.mapRange.addMonoidHom (retraction (R := R)) z) = z := by
  refine Finsupp.ext fun i => ?_
  let P : (G.basis →₀ (firstNeighbourhood R).obj.carrier) →+ (G.basis →₀ R.obj.carrier) :=
    projectionMap G
  have hP : P z = 0 := h
  have hi : (augmentation R).hom.toAlgHom (z i) = 0 := DFunLike.congr_fun hP i
  change z i - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom (z i)) = z i
  rw [hi, map_zero, sub_zero]

variable {M : DGModule R.obj}

/-- A map to the jets that projects to zero, as a map to `Ω ⊗ G`. -/
noncomputable def retract (h : M.carrier →+ (jets G).carrier) :
    M.carrier →+ ((differentials R).tensorSemifree G).carrier :=
  (Finsupp.mapRange.addMonoidHom (retraction (R := R))).comp h

variable {n : ℤ} {h : M.carrier →+ (jets G).carrier}

lemma inclusionMap_comp_retract (hp : (projectionMap G).comp h = 0) :
    (inclusionMap G).comp (retract h) = h :=
  AddMonoidHom.ext fun x => inclusionMap_retraction (G := G) (h x) (DFunLike.congr_fun hp x)

lemma retract_mem (hh : h ∈ gradedHom M (jets G) n) (hp : (projectionMap G).comp h = 0) :
    retract h ∈ gradedHom M ((differentials R).tensorSemifree G) n := by
  have e : ∀ x, inclusionMap G (retract h x) = h x :=
    fun x => DFunLike.congr_fun (inclusionMap_comp_retract hp) x
  refine ⟨fun {m x} hx => ?_, fun {l a} ha x => inclusionMap_injective G ?_⟩
  · have h' := hh.1 hx
    rw [← e x] at h'
    exact h'
  · rw [e, map_zsmul, (inclusionMap_mem G).1.2 ha, zero_mul, Int.negOnePow_zero, Units.val_one,
      one_smul, e, hh.2 ha]

lemma inclusionMap_comp_homD (hp : (projectionMap G).comp h = 0) :
    (inclusionMap G).comp (homD M ((differentials R).tensorSemifree G) n (retract h)) =
      homD M (jets G) n h := by
  have h1 := homD_comp (M := M) (P := jets G) 0 n (inclusionMap G) (retract h)
  have hi : homD ((differentials R).tensorSemifree G) (jets G) 0 (inclusionMap G) = 0 :=
    (inclusionMap_mem G).2
  rw [hi, inclusionMap_comp_retract hp, AddMonoidHom.zero_comp, zero_add, Int.negOnePow_zero,
    Units.val_one, one_smul, add_zero] at h1
  exact h1.symm

/-- The map of jets given by a map `f` of degree `n`: its base change along the universal
derivation. -/
noncomputable def jetMap (n : ℤ) (f : F.toDGModule.carrier →+ G.toDGModule.carrier) :
    (jets F).carrier →+ (jets G).carrier :=
  SemifreeModule.homBaseChange (F := F) (G := G) (derivationSection R).hom n f

variable {f : F.toDGModule.carrier →+ G.toDGModule.carrier}

lemma jetMap_mem (hf : f ∈ homCycles F.toDGModule G.toDGModule n) :
    jetMap n f ∈ homCycles (jets F) (jets G) n := by
  have h := SemifreeModule.homBaseChange_mem (F := F) (G := G) (f := f)
    (φ := (derivationSection R).hom) hf.1
  refine ⟨⟨fun hx => h.1 hx, fun {e a} ha x => h.2 ((zeroSection R).hom.map_mem ha) x⟩, ?_⟩
  have hD : homD (F.baseChange (derivationSection R).hom).toDGModule
      (G.baseChange (derivationSection R).hom).toDGModule n
      (SemifreeModule.homBaseChange (F := F) (G := G) (derivationSection R).hom n f) =
      SemifreeModule.homBaseChange (F := F) (G := G) (derivationSection R).hom (n - 1)
        (homD F.toDGModule G.toDGModule n f) :=
    SemifreeModule.homD_homBaseChange (F := F) (G := G) hf.1
  refine hD.trans ?_
  rw [show homD F.toDGModule G.toDGModule n f = 0 from hf.2]
  refine Finsupp.addHom_ext fun (i : F.basis) c => ?_
  refine (SemifreeModule.homBaseChange_single (F := F) (G := G) i c).trans ?_
  exact (congrArg (Twist.twistPow (firstNeighbourhood R).obj (n - 1) c • ·)
    (map_zero (G.toBaseChange (derivationSection R).hom))).trans (smul_zero _)

lemma projectionMap_comp_jetMap (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) :
    (projectionMap G).comp (jetMap n f) = f.comp (projectionMap F) := by
  let T : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+
      (G.basis →₀ (firstNeighbourhood R).obj.carrier) := jetMap n f
  let P : (G.basis →₀ (firstNeighbourhood R).obj.carrier) →+ (G.basis →₀ R.obj.carrier) :=
    projectionMap G
  let P' : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
    projectionMap F
  let f' : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier) := f
  suffices P.comp T = f'.comp P' from this
  refine Finsupp.addHom_ext fun i c => ?_
  change P (T (Finsupp.single i c)) = f' (P' (Finsupp.single i c))
  have hP' : P' (Finsupp.single i c) = Finsupp.single i ((augmentation R).hom.toAlgHom c) :=
    Finsupp.mapRange_single (hf := map_zero (augmentation R).hom.toAlgHom) ..
  have hT : T (Finsupp.single i c) = Twist.twistPow (firstNeighbourhood R).obj n c •
      G.toBaseChange (derivationSection R).hom (f' (Finsupp.single i 1)) :=
    SemifreeModule.homBaseChange_single (F := F) (G := G) i c
  have h2 : (Finsupp.single i ((augmentation R).hom.toAlgHom c) : F.basis →₀ R.obj.carrier) =
      (augmentation R).hom.toAlgHom c • Finsupp.single i 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hP', hT, h2]
  refine Eq.trans ?_ (map_smul_twist (M := F.toDGModule) (N := G.toDGModule) hf _ _).symm
  refine Finsupp.ext fun j => ?_
  change (augmentation R).hom.toAlgHom (Twist.twistPow (firstNeighbourhood R).obj n c *
    (derivationSection R).hom.toAlgHom (f' (Finsupp.single i 1) j)) =
      Twist.twistPow R.obj n ((augmentation R).hom.toAlgHom c) * f' (Finsupp.single i 1) j
  rw [map_mul, augmentation_derivationSection_apply, SemifreeModule.twistPow_map]

lemma projectionMap_comp_inclusionMap (F : SemifreeModule R.obj) :
    (projectionMap F).comp (inclusionMap F) = 0 :=
  AddMonoidHom.ext fun (x : F.basis →₀ (differentials R).carrier) =>
    Finsupp.ext fun i => (x i).2

/-- The map `1 ⊗ f` on `Ω ⊗ -`, read from the jets. -/
noncomputable def oneTensor (n : ℤ) (f : F.toDGModule.carrier →+ G.toDGModule.carrier) :
    ((differentials R).tensorSemifree F).carrier →+
      ((differentials R).tensorSemifree G).carrier :=
  retract ((jetMap n f).comp (inclusionMap F))

lemma projectionMap_jetMap_inclusionMap (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) :
    (projectionMap G).comp ((jetMap n f).comp (inclusionMap F)) = 0 := by
  rw [← AddMonoidHom.comp_assoc, projectionMap_comp_jetMap hf, AddMonoidHom.comp_assoc,
    projectionMap_comp_inclusionMap, AddMonoidHom.comp_zero]

lemma oneTensor_mem (hf : f ∈ homCycles F.toDGModule G.toDGModule n) :
    oneTensor n f ∈
      homCycles ((differentials R).tensorSemifree F) ((differentials R).tensorSemifree G) n := by
  have hp := projectionMap_jetMap_inclusionMap hf.1
  have hc : (jetMap n f).comp (inclusionMap F) ∈
      homCycles ((differentials R).tensorSemifree F) (jets G) n :=
    comp_mem_homCycles (zero_add n) (jetMap_mem hf) (inclusionMap_mem F)
  refine ⟨retract_mem hc.1 hp, ?_⟩
  change homD _ _ n (oneTensor n f) = 0
  refine AddMonoidHom.ext fun x => inclusionMap_injective G ?_
  have h0 : homD _ _ n ((jetMap n f).comp (inclusionMap F)) = 0 := hc.2
  rw [AddMonoidHom.zero_apply, map_zero]
  exact (DFunLike.congr_fun (inclusionMap_comp_homD hp) x).trans (DFunLike.congr_fun h0 x)

/-- The boundary of the jets commutes with `f` up to the sign `(-1)^n`. -/
lemma boundary_natural (hf : f ∈ homCycles F.toDGModule G.toDGModule n) :
    (boundaryMap G).comp f - (n.negOnePow : ℤ) • (oneTensor n f).comp (boundaryMap F) ∈
      homBoundaries F.toDGModule ((differentials R).tensorSemifree G) (n - 1) := by
  let h := (sectionMap G).comp f - (jetMap n f).comp (sectionMap F)
  have hh : h ∈ gradedHom F.toDGModule (jets G) n := by
    refine sub_mem ?_ ?_
    · have := comp_mem_gradedHom (sectionMap_mem G) hf.1
      rwa [add_zero] at this
    · have := comp_mem_gradedHom (jetMap_mem hf).1 (sectionMap_mem F)
      rwa [zero_add] at this
  have hp : (projectionMap G).comp h = 0 := by
    rw [AddMonoidHom.comp_sub, ← AddMonoidHom.comp_assoc, projectionMap_comp_sectionMap,
      ← AddMonoidHom.comp_assoc, projectionMap_comp_jetMap hf.1, AddMonoidHom.comp_assoc,
      projectionMap_comp_sectionMap]
    exact sub_self f
  refine ⟨retract h, (sub_add_cancel n 1).symm ▸ retract_mem hh hp, ?_⟩
  rw [sub_add_cancel]
  refine AddMonoidHom.ext fun x => inclusionMap_injective G ?_
  refine (DFunLike.congr_fun (inclusionMap_comp_homD (n := n) hp) x).trans ?_
  have h1 := homD_comp (M := F.toDGModule) (P := jets G) 0 n (sectionMap G) f
  rw [show homD F.toDGModule G.toDGModule n f = 0 from hf.2, add_zero, AddMonoidHom.comp_zero,
    smul_zero, add_zero, ← inclusionMap_comp_boundaryMap] at h1
  have h2 := homD_comp (M := F.toDGModule) (P := jets G) n 0 (jetMap n f) (sectionMap F)
  rw [show homD (jets F) (jets G) n (jetMap n f) = 0 from (jetMap_mem hf).2, zero_add,
    AddMonoidHom.zero_comp, zero_add, ← inclusionMap_comp_boundaryMap] at h2
  have h3 : (jetMap n f).comp ((inclusionMap F).comp (boundaryMap F)) =
      (inclusionMap G).comp ((oneTensor n f).comp (boundaryMap F)) := by
    rw [← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc]
    exact congrArg (·.comp (boundaryMap F))
      (inclusionMap_comp_retract (projectionMap_jetMap_inclusionMap hf.1)).symm
  rw [map_sub, h1, h2, h3]
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.smul_apply, map_sub, map_zsmul]

variable {ξ : (differentials R).carrier →+ (DGModule.self R.obj).carrier}

/-- The map `(ξ ⊗ 1)`, followed by `R ⊗ F = F`. -/
noncomputable def contraction (F : SemifreeModule R.obj)
    (ξ : (differentials R).carrier →+ (DGModule.self R.obj).carrier) :
    ((differentials R).tensorSemifree F).carrier →+ F.toDGModule.carrier :=
  (selfTensor F).1.comp (tensorMap F ξ)

lemma contraction_mem (F : SemifreeModule R.obj)
    (hξ : ξ ∈ homCycles (differentials R) (DGModule.self R.obj) (-1)) :
    contraction F ξ ∈ homCycles ((differentials R).tensorSemifree F) F.toDGModule (-1) := by
  refine comp_mem_homCycles (add_zero (-1 : ℤ)) (selfTensor F).2 ⟨tensorMap_mem_gradedHom F hξ.1, ?_⟩
  change homD _ _ (-1) (tensorMap F ξ) = 0
  rw [homD_tensorMap F hξ.1, show homD _ _ (-1) ξ = 0 from hξ.2]
  exact AddMonoidHom.ext fun _ => Finsupp.ext fun _ => rfl

/-- Contracting with `ξ` commutes with `f` up to the sign `(-1)^n`. -/
lemma contraction_oneTensor (hf : f ∈ gradedHom F.toDGModule G.toDGModule n)
    (hξ : ξ ∈ gradedHom (differentials R) (DGModule.self R.obj) (-1)) :
    (contraction G ξ).comp (oneTensor n f) = (n.negOnePow : ℤ) • f.comp (contraction F ξ) := by
  let ξ' : (differentials R).carrier →+ R.obj.carrier := ξ
  let f' : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier) := f
  let L : (F.basis →₀ (differentials R).carrier) →+ (G.basis →₀ R.obj.carrier) :=
    (contraction G ξ).comp (oneTensor n f)
  let L' : (F.basis →₀ (differentials R).carrier) →+ (G.basis →₀ R.obj.carrier) :=
    (n.negOnePow : ℤ) • f.comp (contraction F ξ)
  suffices H : ∀ x, L x = L' x from AddMonoidHom.ext H
  intro x
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m c hc =>
    refine Finsupp.ext fun j => ?_
    let v : (firstNeighbourhood R).obj.carrier := c.1
    have hv : v ∈ (firstNeighbourhood R).obj.deg m := hc
    let r : R.obj.carrier := f' (Finsupp.single i 1) j
    let a : R.obj.carrier := ((n * m).negOnePow : ℤ) • Twist.twistPow R.obj m r
    have hL : L (Finsupp.single i c) j = ξ' (a • c) := by
      have hi : (inclusionMap F (Finsupp.single i c) :
          F.basis →₀ (firstNeighbourhood R).obj.carrier) = Finsupp.single i v :=
        Finsupp.mapRange_single (hf := rfl) ..
      let T : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+
        (G.basis →₀ (firstNeighbourhood R).obj.carrier) := jetMap n f
      change ξ' (retraction (T (inclusionMap F (Finsupp.single i c)) j)) = ξ' (a • c)
      refine congrArg ξ' (Subtype.ext ?_)
      rw [hi, show T (Finsupp.single i v) = _ from
        SemifreeModule.homBaseChange_single (F := F) (G := G) (φ := (derivationSection R).hom) i v]
      change Twist.twistPow (firstNeighbourhood R).obj n v * (derivationSection R).hom.toAlgHom r -
        (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom
          (Twist.twistPow (firstNeighbourhood R).obj n v * (derivationSection R).hom.toAlgHom r)) =
        (zeroSection R).hom.toAlgHom a * v
      rw [map_mul (augmentation R).hom.toAlgHom, SemifreeModule.twistPow_map,
        show (augmentation R).hom.toAlgHom v = 0 from c.2, map_zero, zero_mul, map_zero, sub_zero,
        Twist.twistPow_apply n hv, smul_mul_assoc, mul_derivationSection_eq c.2,
        Twist.mul_eq_twistPow_mul (R := firstNeighbourhood R) hv, ← SemifreeModule.twistPow_map,
        map_zsmul, smul_mul_assoc]
    have hL' : L' (Finsupp.single i c) j =
        (n.negOnePow : ℤ) • (Twist.twistPow R.obj n (ξ' c) * r) := by
      let C : (F.basis →₀ (differentials R).carrier) →+ (F.basis →₀ R.obj.carrier) :=
        contraction F ξ
      have hc' : C (Finsupp.single i c) = ξ' c • Finsupp.single i 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        exact Finsupp.mapRange_single (hf := map_zero ξ) ..
      change (n.negOnePow : ℤ) • (f' (C (Finsupp.single i c)) j) = _
      rw [hc']
      exact congrArg (fun z : G.basis →₀ R.obj.carrier => (n.negOnePow : ℤ) • z j)
        (map_smul_twist (M := F.toDGModule) (N := G.toDGModule) hf (ξ' c) (Finsupp.single i 1))
    have hξc : ξ' c ∈ R.obj.deg (m - 1) := hξ.1 hc
    rw [hL, hL', show ξ' (a • c) = Twist.twistPow R.obj (-1) a * ξ' c from map_smul_twist hξ a c,
      show Twist.twistPow R.obj (-1) a =
        ((n * m).negOnePow : ℤ) • Twist.twistPow R.obj (m - 1) r by
        rw [map_zsmul, Twist.twistPow_twistPow, show -1 + m = m - 1 by ring],
      Twist.twistPow_apply n hξc, smul_mul_assoc, smul_mul_assoc, Twist.mul_eq_twistPow_mul hξc r,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add, show n + n * (m - 1) = n * m by ring]

/-- The endomorphism given by the Atiyah class and a class `Ω → R` commutes with every class of
maps. -/
theorem contractAtiyah_natural {l : ℤ} (h1 : n + -2 = l) (h2 : -2 + n = l)
    (x : homHomology (differentials R) (DGModule.self R.obj) (-1))
    (y : homHomology F.toDGModule G.toDGModule n) :
    homComp h1 (contractAtiyah G x) y = homComp h2 y (contractAtiyah F x) := by
  induction x using QuotientAddGroup.induction_on with
  | H ξ =>
    induction y using QuotientAddGroup.induction_on with
    | H f =>
      refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
      change ((contraction G ξ.1).comp (boundaryMap G)).comp f.1 -
        f.1.comp ((contraction F ξ.1).comp (boundaryMap F)) ∈
          homBoundaries F.toDGModule G.toDGModule l
      have h := comp_boundary_right (P := G.toDGModule) (show n - 1 + -1 = l by omega)
        (contraction_mem G ξ.2) (boundary_natural f.2)
      rw [AddMonoidHom.comp_sub, show (contraction G ξ.1).comp
          ((n.negOnePow : ℤ) • (oneTensor n f.1).comp (boundaryMap F)) =
          (n.negOnePow : ℤ) • ((contraction G ξ.1).comp (oneTensor n f.1)).comp (boundaryMap F) from
          AddMonoidHom.ext fun z => map_zsmul (contraction G ξ.1) _ _,
        contraction_oneTensor f.2.1 ξ.2.1] at h
      convert h using 1
      ext z
      simp [smul_smul, ← Units.val_mul, Int.units_mul_self]

end DerivedGeometry.DG
