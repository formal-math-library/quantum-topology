import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ExtVanishing
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.TransferKoszul
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Maps into a transfer module out of the resolution of a holonomic module

For a finite projective module `P` over `D'` and a `(D', E)`-bimodule `T` the maps `P → T` are
`T ⊗ (P → D')`. The dual of the cut resolution of a holonomic module resolves the dual module in
the last place, so when `T` is a transfer module the cohomology of the maps from the resolution
into `T` is the direct image of a holonomic module: it is holonomic.

## Main results

* `BalancedTensorProduct.bijective_homPairing`: maps out of finite projective modules.
* `DifferentialFrame.exists_hasCharDimLE_cut`: the cohomology is holonomic.
-/

noncomputable section

open CategoryTheory Limits MulOpposite

universe u

namespace BalancedTensorProduct

variable {D E T : Type u} [Ring D] [Ring E] [AddCommGroup T] [Module D T] [Module E T]
  [SMulCommClass E D T] [SMulCommClass D E T] [Module Dᵐᵒᵖᵐᵒᵖ T]
  [SMulCommClass E Dᵐᵒᵖᵐᵒᵖ T] (hop : ∀ (b : D) (t : T), op (op b) • t = b • t)
  (P : Type u) [AddCommGroup P] [Module D P]

omit [Ring E] [Module E T] [SMulCommClass E D T] [SMulCommClass D E T]
  [SMulCommClass E Dᵐᵒᵖᵐᵒᵖ T] in
/-- The maps `P → T` of a functional and an element of `T`, biadditively. -/
def pairingAddHom : BalancedTensorProduct Dᵐᵒᵖ T (P →ₗ[D] D) →+ (P →ₗ[D] T) :=
  lift
    (AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk' (fun φ : P →ₗ[D] D => φ.smulRight t)
        fun φ ψ => LinearMap.ext fun p => by simp [add_smul])
      fun t t' => AddMonoidHom.ext fun φ => LinearMap.ext fun p => by simp)
    fun t b φ => LinearMap.ext fun p => by
      obtain ⟨b, rfl⟩ := op_surjective b
      change φ p • op (op b) • t = (φ p * b) • t
      rw [hop, mul_smul]

/-- The maps `P → T` of a functional and an element of `T`. -/
def homPairing :
    (leftTensor E Dᵐᵒᵖ T).obj (ModuleCat.of Dᵐᵒᵖ (P →ₗ[D] D)) ⟶ ModuleCat.of E (P →ₗ[D] T) :=
  letI := Module.compHom (BalancedTensorProduct Dᵐᵒᵖ T (P →ₗ[D] D))
    (leftAction E Dᵐᵒᵖ T (P →ₗ[D] D))
  ModuleCat.ofHom (X := BalancedTensorProduct Dᵐᵒᵖ T (P →ₗ[D] D)) (Y := P →ₗ[D] T)
    { pairingAddHom hop P with
      map_smul' := fun s z => DFunLike.congr_fun (addHom_ext
        (φ := (pairingAddHom hop P).comp (leftAction E Dᵐᵒᵖ T (P →ₗ[D] D) s))
        (ψ := (DistribSMul.toAddMonoidHom (P →ₗ[D] T) s).comp (pairingAddHom hop P))
        fun t φ => LinearMap.ext fun p => smul_comm (φ p) s t) z }

omit [SMulCommClass E D T] in
/-- The value of the pairing on an elementary tensor. -/
theorem homPairing_leftTmul (t : T) (φ : P →ₗ[D] D) (p : P) :
    (homPairing (E := E) hop P).hom (leftTmul (N := ModuleCat.of Dᵐᵒᵖ (P →ₗ[D] D)) t φ) p =
      φ p • t :=
  rfl

omit [SMulCommClass E D T] in
/-- The pairing is natural in the module. -/
theorem homPairing_naturality {P' : Type u} [AddCommGroup P'] [Module D P'] (f : P' →ₗ[D] P) :
    (leftTensor E Dᵐᵒᵖ T).map (ModuleCat.ofHom (LinearMap.lcomp Dᵐᵒᵖ D f)) ≫ homPairing hop P' =
      homPairing hop P ≫ ModuleCat.ofHom (LinearMap.lcomp E T f) :=
  leftTensor_hom_ext fun _ _ => rfl

omit [SMulCommClass E D T] in
/-- Maps out of a finite projective module are the tensor product with its dual. -/
theorem bijective_homPairing [Module.Finite D P] [Module.Projective D P] :
    Function.Bijective (homPairing (E := E) hop P).hom := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' D P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  classical
  let x : Fin n → P := fun i => π (Pi.single i 1)
  let φ : Fin n → (P →ₗ[D] D) := fun i => LinearMap.proj i ∘ₗ s
  have hdual : ∀ p, ∑ i, φ i p • x i = p := fun p => by
    simp only [x, φ, ← map_smul, ← map_sum, LinearMap.comp_apply, LinearMap.proj_apply,
      ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    exact LinearMap.congr_fun hs p
  let g : (P →ₗ[D] T) →+ BalancedTensorProduct Dᵐᵒᵖ T (P →ₗ[D] D) :=
    AddMonoidHom.mk' (fun f => ∑ i, tmulHom Dᵐᵒᵖ T (P →ₗ[D] D) (f (x i)) (φ i)) fun f f' => by
      simp only [LinearMap.add_apply, map_add, AddMonoidHom.add_apply, Finset.sum_add_distrib]
  have hg : g.comp (pairingAddHom hop P) = AddMonoidHom.id _ := addHom_ext fun t ψ => by
    show ∑ i, tmulHom Dᵐᵒᵖ T (P →ₗ[D] D) (ψ (x i) • t) (φ i) = tmulHom Dᵐᵒᵖ T (P →ₗ[D] D) t ψ
    simp only [← hop, tmulHom_balanced, ← map_sum]
    refine congrArg _ (LinearMap.ext fun p => ?_)
    conv_rhs => rw [← hdual p]
    simp [LinearMap.sum_apply, map_sum]
  refine Function.bijective_iff_has_inverse.2
    ⟨g, DFunLike.congr_fun hg, fun f => LinearMap.ext fun p => ?_⟩
  show (pairingAddHom hop P (∑ i, tmulHom Dᵐᵒᵖ T (P →ₗ[D] D) (f (x i)) (φ i))) p = f p
  rw [map_sum, LinearMap.sum_apply]
  show ∑ i, φ i p • f (x i) = f p
  rw [Finset.sum_congr rfl fun i _ => (f.map_smul (φ i p) (x i)).symm, ← map_sum, hdual]

end BalancedTensorProduct

namespace DifferentialFrame

open BalancedTensorProduct

variable {R D : Type u} [CommRing R] [Ring D] {d : ℕ} (Φ : DifferentialFrame R D d)
  [IsNoetherianRing R] (t : FilteredAlgebra.SymbolRing.Stage D)

/-- The dual of the cut resolution. -/
abbrev cutDual : CochainComplex (ModuleCat.{u} Dᵐᵒᵖ) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of Dᵐᵒᵖ (Φ.symbolRing.CutModule t d i →ₗ[D] D))
    (fun i => ModuleCat.ofHom (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d i)))
    fun i => ModuleCat.hom_ext <| LinearMap.ext fun φ => LinearMap.ext fun x => by
      show φ (Φ.symbolRing.cutDifferential t d i (Φ.symbolRing.cutDifferential t d (i + 1) x)) = 0
      rw [(Φ.symbolRing.exact_cutDifferential t d i).apply_apply_eq_zero, map_zero]

theorem cutDual_d (i : ℕ) : (Φ.cutDual t).d i (i + 1) =
    ModuleCat.ofHom (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d i)) :=
  CochainComplex.of_d (fun i => ModuleCat.of Dᵐᵒᵖ (Φ.symbolRing.CutModule t d i →ₗ[D] D))
    (fun i => ModuleCat.ofHom (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d i))) i

variable {Φ} in
/-- The differential is composition with the one of the resolution. -/
theorem cutDual_d_apply {i : ℕ} (φ : Φ.symbolRing.CutModule t d i →ₗ[D] D) :
    ((Φ.cutDual t).d i (i + 1)).hom φ =
      LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d i) φ :=
  congrArg (fun f => f.hom φ) (Φ.cutDual_d t i)

/-- The last differential has the boundaries in its image. -/
theorem cutDual_d_mem_dualBoundaries {Φ : DifferentialFrame R D d} {j : ℕ} (hj : j + 1 = d)
    (φ : (Φ.cutDual t).X j) : ((Φ.cutDual t).d j d).hom φ ∈ Φ.dualBoundaries t d := by
  subst hj
  exact ⟨φ, (cutDual_d_apply t φ).symm⟩

/-- A boundary in the last place is zero or in the image of the last differential. -/
theorem exists_cutDual_d_eq {Φ : DifferentialFrame R D d}
    (φ : (Φ.cutDual t).X d) (hφ : φ ∈ Φ.dualBoundaries t d) :
    φ = 0 ∨ ∃ j, j + 1 = d ∧ ∃ ψ, ((Φ.cutDual t).d j d).hom ψ = φ := by
  cases d with
  | zero => exact Or.inl ((Submodule.mem_bot _).1 hφ)
  | succ j =>
    obtain ⟨ψ, hψ⟩ := hφ
    exact Or.inr ⟨j, rfl, ψ, (cutDual_d_apply t ψ).trans hψ⟩

/-- The dual of the cut resolution, ending in degree zero. -/
abbrev cutDualShifted : CochainComplex (ModuleCat.{u} Dᵐᵒᵖ) ℤ :=
  (Φ.cutDual t).extend (ComplexShape.embeddingUpIntGE (-(d : ℤ)))

variable {Φ} in
/-- Above its length the dual vanishes. -/
theorem isZero_cutDual {i : ℕ} (hi : d < i) : IsZero ((Φ.cutDual t).X i) := by
  have := Φ.symbolRing.subsingleton_cutModule t (n := d) (k := i) hi
  have : Subsingleton (Φ.symbolRing.CutModule t d i →ₗ[D] D) :=
    ⟨fun φ ψ => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

/-- Above its length the shifted dual vanishes. -/
theorem isStrictlyLE_cutDualShifted : (Φ.cutDualShifted t).IsStrictlyLE 0 := by
  refine (CochainComplex.isStrictlyLE_iff _ _).2 fun p hp => ?_
  let i := (p + d).toNat
  refine IsZero.of_iso ?_ ((Φ.cutDual t).extendXIso (ComplexShape.embeddingUpIntGE (-(d : ℤ)))
    (i := i) (show -(d : ℤ) + i = p by omega))
  exact isZero_cutDual t (by omega)

/-- The terms of the shifted dual are projective. -/
theorem projective_cutDualShifted
    (hproj : ∀ i, Module.Projective D (Φ.symbolRing.CutModule t d i)) (p : ℤ) :
    Projective ((Φ.cutDualShifted t).X p) := by
  classical
  by_cases hp : ∃ i : ℕ, -(d : ℤ) + i = p
  · obtain ⟨i, hi⟩ := hp
    have := hproj i
    refine Projective.of_iso ((Φ.cutDual t).extendXIso _ (i := i) hi).symm ?_
    obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' D (Φ.symbolRing.CutModule t d i)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
    have : Module.Projective Dᵐᵒᵖ (Φ.symbolRing.CutModule t d i →ₗ[D] D) :=
      Module.Projective.of_split
        ((ProjectiveDual.dualVectorEquiv D (Fin m)).toLinearMap ∘ₗ LinearMap.lcomp Dᵐᵒᵖ D π)
        (LinearMap.lcomp Dᵐᵒᵖ D s ∘ₗ (ProjectiveDual.dualVectorEquiv D (Fin m)).symm.toLinearMap)
        (LinearMap.ext fun φ => by
          refine LinearMap.ext fun x => ?_
          simpa using congrArg φ (LinearMap.congr_fun hs x))
    exact (IsProjective.iff_projective _).1 this
  · exact ((Φ.cutDual t).isZero_extend_X _ p fun i hi => hp ⟨i, hi⟩).projective

/-- The last homology of the dual of the cut resolution, as a module over the opposite ring. -/
abbrev cutDualTop : ModuleCat.{u} Dᵐᵒᵖ :=
  ModuleCat.of Dᵐᵒᵖ ((Φ.symbolRing.CutModule t d d →ₗ[D] D) ⧸ Φ.dualBoundaries t d)

/-- The shifted dual of the cut resolution resolves the last homology. -/
theorem exists_quasiIso_cutDualShifted
    (hinj : 0 < d → Function.Injective
      (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d 0)))
    (hex : ∀ i, i + 1 ≠ d → Function.Exact
      (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d i))
      (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d (i + 1)))) :
    ∃ ε : Φ.cutDualShifted t ⟶
      (HomologicalComplex.single (ModuleCat.{u} Dᵐᵒᵖ) (ComplexShape.up ℤ) 0).obj (Φ.cutDualTop t),
      QuasiIso ε := by
  let e := ComplexShape.embeddingUpIntGE (-(d : ℤ))
  have he : e.f d = 0 := show -(d : ℤ) + d = 0 by omega
  let j₀ := (Φ.cutDual t).extendXIso e (i := d) he
  let q : (Φ.cutDual t).X d ⟶ Φ.cutDualTop t := ModuleCat.ofHom (Φ.dualBoundaries t d).mkQ
  have hq : ∀ p, (ComplexShape.up ℤ).Rel p 0 →
      (Φ.cutDualShifted t).d p 0 ≫ j₀.hom ≫ q = 0 := fun p hp => by
    obtain rfl : p = -1 := by
      change p + 1 = 0 at hp
      omega
    by_cases hd : ∃ j, j + 1 = d
    · obtain ⟨j, hj⟩ := hd
      rw [(Φ.cutDual t).extend_d_eq e (i := j) (j := d)
        (show -(d : ℤ) + j = -1 by omega) he]
      simp only [Category.assoc, j₀, Iso.inv_hom_id_assoc]
      rw [show (Φ.cutDual t).d j d ≫ q = 0 from
        ModuleCat.hom_ext <| LinearMap.ext fun φ => (Submodule.Quotient.mk_eq_zero _).2
          (cutDual_d_mem_dualBoundaries t hj φ), comp_zero]
    · exact ((Φ.cutDual t).isZero_extend_X e _ fun i (hi : -(d : ℤ) + i = -1) =>
        hd ⟨i, by omega⟩).eq_of_src _ _
  refine ⟨HomologicalComplex.mkHomToSingle (j₀.hom ≫ q) hq, ⟨fun p => ?_⟩⟩
  by_cases hp : p = 0
  · subst hp
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros']
    · have hepi : Epi q := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
      refine ⟨?_, by simpa [HomologicalComplex.mkHomToSingle_f] using
        inferInstanceAs (Epi (j₀.hom ≫ q))⟩
      refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_
      have hx₁ : (j₀.hom ≫ q) ≫ (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (Φ.cutDualTop t) 0 rfl).inv = ((HomologicalComplex.mkHomToSingle (j₀.hom ≫ q) hq).f 0) :=
        (HomologicalComplex.mkHomToSingle_f _ _).symm
      have hx' : j₀.hom.hom x ∈ Φ.dualBoundaries t d := by
        refine (Submodule.Quotient.mk_eq_zero _).1
          ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.singleObjXIsoOfEq
            (ComplexShape.up ℤ) 0 (Φ.cutDualTop t) 0 rfl).inv).1 ?_)
        refine Eq.trans ?_ (map_zero _).symm
        exact (congrArg (fun f => f.hom x) hx₁).trans hx
      obtain h0 | ⟨j, hj, ψ, hψ⟩ := exists_cutDual_d_eq t (j₀.hom.hom x) hx'
      · refine ⟨0, (map_zero _).trans ?_⟩
        exact ((ConcreteCategory.bijective_of_isIso j₀.hom).1 (h0.trans (map_zero _).symm)).symm
      · refine ⟨((Φ.cutDual t).extendXIso e (i := j)
          (show -(d : ℤ) + j = -1 by omega)).inv.hom ψ, ?_⟩
        show ((Φ.cutDualShifted t).d (-1) 0).hom _ = x
        rw [(Φ.cutDual t).extend_d_eq e (i := j) (j := d) (show -(d : ℤ) + j = -1 by omega) he]
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
        rw [hψ]
        exact j₀.hom_inv_id_apply x
    · have := isStrictlyLE_cutDualShifted Φ t
      exact ((Φ.cutDualShifted t).isZero_of_isStrictlyLE 0 1 (by omega)).eq_of_tgt _ _
    · rfl
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (Φ.cutDualTop t) 1
        (by omega)).eq_of_tgt _ _
  · rw [quasiIsoAt_iff_exactAt' _ p (HomologicalComplex.exactAt_single_obj _ 0 _ p hp)]
    by_cases hr : ∃ i : ℕ, -(d : ℤ) + i = p
    · obtain ⟨i, hi⟩ := hr
      rw [(Φ.cutDual t).extend_exactAt_iff e hi]
      by_cases hid : d < i
      · exact HomologicalComplex.ExactAt.of_isZero (isZero_cutDual t hid)
      · rcases i with _ | i
        · rw [HomologicalComplex.exactAt_iff' _ 0 0 1 CochainComplex.prev_nat_zero (by simp),
            ShortComplex.exact_iff_mono _ ((Φ.cutDual t).shape 0 0 (by simp))]
          refine (ModuleCat.mono_iff_injective _).2 fun φ ψ h => hinj (by omega) ?_
          exact ((cutDual_d_apply t φ).symm.trans h).trans (cutDual_d_apply t ψ)
        · rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2) (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff]
          intro φ hφ
          obtain ⟨ψ, hψ⟩ := (hex i (by omega) φ).1 ((cutDual_d_apply t φ).symm.trans hφ)
          exact ⟨ψ, (cutDual_d_apply t ψ).trans hψ⟩
    · exact (Φ.cutDual t).extend_exactAt e p fun i hi => hr ⟨i, hi⟩

section Transfer

variable {R₀ E : Type u} [CommRing R₀] [Ring E] {n : ℕ} (Ψ : DifferentialFrame R₀ E n)
  {T : Type u} [AddCommGroup T] [Module D T] [Module E T] [SMulCommClass E D T]
  [SMulCommClass D E T]

section Complex

variable [Module Dᵐᵒᵖᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖᵐᵒᵖ T]
  (hop : ∀ (b : D) (t : T), MulOpposite.op (MulOpposite.op b) • t = b • t)

/-- The transfer module tensored with a term of the shifted dual gives the maps out of the term of
the resolution. -/
def cutTensorHom {i : ℕ} {p : ℤ}
    (hi : (ComplexShape.embeddingUpIntGE (-(d : ℤ))).f i = p) :
    (leftTensor E Dᵐᵒᵖ T).obj ((Φ.cutDualShifted t).X p) ⟶
      ModuleCat.of E (Φ.symbolRing.CutModule t d i →ₗ[D] T) :=
  (leftTensor E Dᵐᵒᵖ T).map
      ((Φ.cutDual t).extendXIso (ComplexShape.embeddingUpIntGE (-(d : ℤ))) (i := i) hi).hom ≫
    homPairing hop (Φ.symbolRing.CutModule t d i)

omit [SMulCommClass E D T] in
/-- The identification takes the differential to composition with that of the resolution. -/
theorem d_cutTensorHom {i : ℕ} {p q : ℤ}
    (hi : (ComplexShape.embeddingUpIntGE (-(d : ℤ))).f i = p)
    (hq : (ComplexShape.embeddingUpIntGE (-(d : ℤ))).f (i + 1) = q) :
    (leftTensor E Dᵐᵒᵖ T).map ((Φ.cutDualShifted t).d p q) ≫ Φ.cutTensorHom t hop hq =
      Φ.cutTensorHom (E := E) (T := T) t hop hi ≫
        ModuleCat.ofHom (LinearMap.lcomp E T (Φ.symbolRing.cutDifferential t d i)) := by
  rw [cutTensorHom, cutTensorHom, Category.assoc]
  refine Eq.trans ?_ (congrArg _ (homPairing_naturality hop _ _))
  simp only [← Category.assoc]
  refine congrArg (· ≫ homPairing hop _) ?_
  refine ((Functor.map_comp _ _ _).symm.trans (congrArg (leftTensor E Dᵐᵒᵖ T).map ?_)).trans
    (Functor.map_comp _ _ _)
  rw [(Φ.cutDual t).extend_d_eq _ (i := i) (j := i + 1) hi hq, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, cutDual_d]

end Complex

variable (T) in
/-- A bimodule over the operators of two frames that is a transfer module: functions of the
source act as on the left, it is spanned over them by the monomials of the target applied to `e`,
on which functions of the target act through `φ` and derivations of the source as combinations of
those of the target. -/
structure IsTransferModule [Module R T] (φ : R₀ →+* R) (e : T) : Prop where
  coeff_smul : ∀ (r : R) (x : T), r • x = Φ.coeff r • x
  map_smul : ∀ r, Ψ.coeff r • e = φ r • e
  span_eq_top : Submodule.span R (Set.range fun a => Ψ.opMonomial a • e) = ⊤
  op_smul : ∃ a : Fin d → Fin n → R, ∀ i, Φ.op i • e = ∑ l, a i l • Ψ.op l • e

variable {k : Type u} [Field k] [CharZero k] [Algebra k R₀] [Algebra k E] [Algebra k R]
  [Algebra k D] [Algebra.FiniteType k R₀] [Algebra.FiniteType k R]
  [Module R T] [SMulCommClass R E T]

/-- **The cohomology of the maps from the cut resolution into a transfer module is holonomic**: it
is the direct image of the dual module. -/
theorem exists_hasCharDimLE_cut [Module.Flat R T] {φ : R₀ →+* R} {e : T}
    (h : IsTransferModule Φ Ψ T φ e) (hφ : ∀ c, φ (algebraMap k R₀ c) = algebraMap k R c)
    (hk : ∀ c, Ψ.coeff (algebraMap k R₀ c) = algebraMap k E c) (y : Fin n → R₀)
    (hy : ∀ i j, Ψ.der i (y j) = if i = j then 1 else 0)
    (hk' : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c) (x : Fin d → R)
    (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
    (hproj : ∀ i, Module.Projective D (Φ.symbolRing.CutModule t d i))
    (hinj : 0 < d → Function.Injective
      (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d 0)))
    (hex : ∀ i, i + 1 ≠ d → Function.Exact
      (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d i))
      (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t d (i + 1))))
    (htop : Φ.transpose.HasCharDimLE (Φ.cutDualTop t) d) (i : ℕ) :
    ∃ (N : ModuleCat.{u} E) (_ : Ψ.HasCharDimLE N n)
      (q : LinearMap.ker (LinearMap.lcomp E T (Φ.symbolRing.cutDifferential t d i)) →ₗ[E] N),
      ∀ g, q g = 0 → g.1 = 0 ∨ ∃ (l : ℕ) (hl : l + 1 = i)
        (ψ : Φ.symbolRing.CutModule t d l →ₗ[D] T),
          g.1 = hl ▸ (ψ ∘ₗ Φ.symbolRing.cutDifferential t d l) := by
  obtain ⟨a, ha⟩ := h.op_smul
  let : Module Dᵐᵒᵖᵐᵒᵖ T :=
    Module.compHom T (RingEquiv.opOp D).symm.toRingHom
  have : SMulCommClass E Dᵐᵒᵖᵐᵒᵖ T := ⟨fun s b x => smul_comm s b.unop.unop x⟩
  have hop : ∀ (b : D) (x : T), MulOpposite.op (MulOpposite.op b) • x = b • x := fun _ _ => rfl
  obtain ⟨σ, hσ⟩ := ‹Algebra.FiniteType k R₀›.out
  obtain ⟨σ', hσ'⟩ := ‹Algebra.FiniteType k R›.out
  have hg : Algebra.adjoin k (Set.range (Subtype.val : σ → R₀)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hσ
  have hg' : Algebra.adjoin k (Set.range (Subtype.val : σ' → R)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hσ'
  have hkt : ∀ c, Φ.transpose.coeff (algebraMap k R c) = algebraMap k Dᵐᵒᵖ c := fun c =>
    MulOpposite.unop_injective (hk' c)
  obtain ⟨ε, hε⟩ := Φ.exists_quasiIso_cutDualShifted t hinj hex
  have := Φ.isStrictlyLE_cutDualShifted t
  have := Φ.projective_cutDualShifted t hproj
  obtain ⟨p, hi⟩ : ∃ p : ℤ, -(d : ℤ) + i = p := ⟨_, rfl⟩
  have hH := hasCharDimLE_homology_leftTensor (E := E) (k := k) Φ.transpose T
    (fun r x => (h.coeff_smul r x).trans (hop _ _).symm) Ψ hk y hy hg hkt x hx hg' φ hφ e
    h.map_smul h.span_eq_top (fun i l => -(a i l)) (fun i => by
      change MulOpposite.op (MulOpposite.op (-Φ.op i)) • e = _
      rw [hop, neg_smul, ha, ← Finset.sum_neg_distrib]
      simp only [neg_smul]) (Φ.cutDualShifted t) 0 ε (htop.hasGrowth hkt hg') p
  let K := ((leftTensor E Dᵐᵒᵖ T).mapHomologicalComplex _).obj (Φ.cutDualShifted t)
  let S := K.sc' (p - 1) p (p + 1)
  let u : K.homology p ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (p - 1) p (p + 1) (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  have hbij : ∀ {i : ℕ} {p : ℤ} (hi : (ComplexShape.embeddingUpIntGE (-(d : ℤ))).f i = p),
      Function.Bijective (Φ.cutTensorHom (E := E) (T := T) t hop hi).hom := fun {i p} hi => by
    have := hproj i
    rw [cutTensorHom, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact (bijective_homPairing hop _).comp (ConcreteCategory.bijective_of_isIso
      ((leftTensor E Dᵐᵒᵖ T).map ((Φ.cutDual t).extendXIso _ (i := i) hi).hom))
  have hi' : -(d : ℤ) + (i + 1 : ℕ) = p + 1 := by omega
  have hcomm := fun w => congrArg (fun f => f.hom w)
    (Φ.d_cutTensorHom (E := E) (T := T) t hop hi hi')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hcomm
  let κ : S.X₂ ≃ₗ[E] (Φ.symbolRing.CutModule t d i →ₗ[D] T) := .ofBijective _ (hbij hi)
  let q := (LinearMap.range S.moduleCatToCycles).mkQ ∘ₗ
    (κ.symm.toLinearMap.restrict (p := LinearMap.ker
      (LinearMap.lcomp E T (Φ.symbolRing.cutDifferential t d i))) (q := LinearMap.ker S.g.hom)
      fun g hg => (hbij hi').1 (((hcomm _).trans ((congrArg _ (κ.apply_symm_apply g)).trans
        hg)).trans (map_zero _).symm))
  refine ⟨S.moduleCatLeftHomologyData.H, hH.of_surjective u.hom.hom
    (ConcreteCategory.bijective_of_isIso u.hom).2, q, fun g hg => ?_⟩
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hg
  have hv' : g.1 = κ (S.f.hom v) :=
    (κ.apply_symm_apply g.1).symm.trans (congrArg κ (congrArg Subtype.val hv).symm)
  rcases i with _ | l
  · refine .inl (hv'.trans ?_)
    have h0 : (Φ.cutDualShifted t).d (p - 1) p = 0 :=
      ((Φ.cutDual t).isZero_extend_X _ _ fun i (hi₁ : -(d : ℤ) + i = p - 1) => by
        omega).eq_of_src _ _
    have h1 : S.f = 0 := (congrArg (leftTensor E Dᵐᵒᵖ T).map h0).trans (Functor.map_zero _ _ _)
    rw [h1]
    exact map_zero κ
  · exact .inr ⟨l, rfl, (Φ.cutTensorHom (E := E) (T := T) t hop
      (show -(d : ℤ) + l = p - 1 by omega)).hom v, hv'.trans (congrArg (fun f => f.hom v)
        (Φ.d_cutTensorHom (E := E) (T := T) t hop (show -(d : ℤ) + l = p - 1 by omega) hi))⟩

end Transfer

end DifferentialFrame

end