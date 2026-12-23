import Canon.AGS.ModuliAlgebra.Sanity
import Canon.DefectTQFT.AGS.FatGraph.Sanity
import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.FurtherTheory.AGS.Lift
import Canon.Lemmas.FurtherTheory.AGS.MarkedAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection
import Canon.Lemmas.FurtherTheory.AGS.MarkedValues
import Canon.Lemmas.FurtherTheory.AGS.SourceStar
import Canon.Lemmas.FurtherTheory.AGS.TorusLift
import Canon.Lemmas.FurtherTheory.FatGraph.AnnulusEnds
import Canon.Lemmas.FurtherTheory.FatGraph.Pants.Exchange
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.ArtinImage
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Supplements.AGS.ModuliStar
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.VecG.UnitaryModularModels
import Canon.Surface.Basic.Sanity

/-!
# Tests for moduli algebras and lifts of mapping classes

* **Moduli algebras.**  Over a modular category there is a moduli projection for every genus and all
  labels, onto the endomorphisms of the space of states, and it is unique.  The quantum characters
  of a marked point act by the numbers of its label, and those around the cilium by the dimensions.
  On the sphere one label must be the unit, and two must be dual, for the algebra not to be zero;
  the sphere without marked points has the scalars.  There is no projection without modularity.
* **Their `*`.**  Over a unitary modular category there is exactly one for all choices of a root,
  and over the representations of a symmetry it is that of Alekseev and Schomerus.  The quantum
  characters of a loop at dual classes are adjoint.  The `*` is positive: the moduli algebra is that
  of the matrices with conjugate transposition.  For the torus in the semion category they have size
  `2`.
* **The mapping class group without the disc.**  On the sphere it is the braid group.  The twists
  about the disc and about a loop of the torus and half a turn of two marked points are elements; on
  the sphere with one marked point the group is trivial.
* **Lifts.**  On the torus the lifts of a linear diffeomorphism are the automorphisms that fix the
  element around the cilium and have its matrix on the exponents of the loops; translations are
  lifted by the trivial automorphism, and the identity by the twist about the disc.  On the plane,
  the sphere with one puncture, only the trivial automorphism lifts, and nothing if the cilium ends
  at the puncture.  On the plane without the origin the pure elements lift the identity, and the
  others an exchange of the two punctures.  Lifts compose, depend on the isotopy class alone and act
  on the circles of the surface.
-/

namespace DefectTQFT.AGS.MappingClassActionSanity

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open scoped Manifold ContDiff
open _root_.AGS

noncomputable section

section Modular

open TensorCat Limits
open FurtherTheory.AGS (labelSpace labelOperator exists_markedAction exists_isBoundaryMonodromy)

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {θ κ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C}

omit [Linear ℂ C] [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The object `F^g ⊗ K_m ⊗ ⋯ ⊗ K₁` that carries the states. -/
theorem labelSpace_rev (F : CoendAlgebra C) (g : ℕ) :
    ∀ {m : ℕ} (K : Fin m → TensorCat.SimpleClass C), labelSpace F g (K ∘ Fin.rev) =
      (List.ofFn K).foldr (fun a X => X ⊗ a.out) (GluingPattern.tensorPow F.X g)
  | 0, _ => rfl
  | m + 1, K => by
    rw [List.ofFn_succ, List.foldr_cons, ← labelSpace_rev,
      show (fun i => K i.succ) ∘ Fin.rev = (K ∘ Fin.rev) ∘ Fin.castSucc from
        funext fun j => congrArg K (Fin.rev_castSucc j).symm,
      show K 0 = (K ∘ Fin.rev) (Fin.last m) from congrArg K (Fin.rev_last m).symm]
    rfl

variable [IsFusion ℂ C] [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]

/-- The element that cuts out the moduli algebra is the same for every root `κ` of the inverse
twist. -/
theorem markedProjection_root (h : IsModular ℂ θ) {κ κ' : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm)
    (hκ' : κ' ≪≫ κ' = θ.symm) {M M' : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (hM' : IsBoundaryMonodromy κ' F g m M') :
    markedProjection ℂ κ F g K M = markedProjection ℂ κ' F g K M' := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  exact ha.bijective_labelOperator.1 (funext fun L =>
    (ha.labelOperator_markedProjection h hκ hM K L).trans
      (ha.labelOperator_markedProjection h hκ' hM' K L).symm)

variable {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸] {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}

/-- **The moduli algebra is the part `χ⁰ ∏ χ^(K ν) A_{g,m}`** of the invariant elements, for every
root `κ` of the inverse twist: on this part a `*` exists that the projection respects. -/
theorem moduliProjection_iff (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M) :
    IsModuliProjection ℂ θ F g K π ↔
      IsCornerMap ℂ (markedProjection ℂ κ F g (K ∘ Fin.rev) M) π := by
  refine ⟨fun ⟨_, _, κ', M', hκ', hM', hπ, _⟩ => markedProjection_root h hκ' hκ hM' hM ▸ hπ,
    fun hπ => ?_⟩
  obtain ⟨I, hI, hs⟩ := Supplements.AGS.exists_starRing h hκ hM hπ
  exact ⟨h, fun _ _ _ _ => by simp, κ, M, hκ, hM, hπ, I, hI,
    fun {_ d hd} s hs' => hs d hd κ s hκ hs'⟩

omit [IsFusion ℂ C] [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)] in
/-- The scalars `k` of the moduli algebra, complex or real numbers, are those of the category. -/
theorem moduliProjection_smul {k : Type*} [RCLike k] [Linear k C] {𝔹 : Type*} [Semiring 𝔹]
    [Algebra k 𝔹] {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔹}
    (hπ : IsModuliProjection k θ F g K π) (a : k) (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) :
    π (RCLike.map k ℂ a • x) = a • π x :=
  (congrArg π (hπ.2.1 a x).symm).trans (map_smul π a x)

/-- **Real scalars.**  The moduli algebra over the real numbers is the one over the complex numbers,
as a real algebra. -/
theorem moduliProjection_real_iff [Linear ℝ C] [Algebra ℝ 𝔸] [IsScalarTower ℝ ℂ 𝔸]
    (hC : ∀ (a : ℝ) {X Y : C} (f : X ⟶ Y), a • f = (a : ℂ) • f)
    {π' : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℝ] 𝔸} (hπ : ∀ x, π' x = π x) :
    IsModuliProjection ℝ θ F g K π' ↔ IsModuliProjection ℂ θ F g K π := by
  have e : ⇑π' = π := funext hπ
  constructor
  · rintro ⟨h, -, κ, M, hκ, hM, hc, -⟩
    refine (moduliProjection_iff h hκ hM).2 ?_
    rwa [IsCornerMap, e] at hc
  · rintro ⟨h, -, κ, M, hκ, hM, hc, I, hI, hs⟩
    refine ⟨h, fun a _ _ f => (hC a f).trans (by simp), κ, M, hκ, hM, by rwa [IsCornerMap, e], I,
      ⟨fun a x => ?_⟩, fun {_ d hd} s hs' x => by rw [e, hs s hs']⟩
    rw [← algebraMap_smul ℂ a x, star_smul]
    exact (congrArg (· • star x) (Complex.conj_ofReal a)).trans (algebraMap_smul ℂ a _)

/-- Over a modular category the moduli projection exists for every genus and all labels, onto the
endomorphisms of the space of states, the maps from the unit object to `F^g ⊗ K_m ⊗ ⋯ ⊗ K₁`. -/
theorem exists_moduliProjection (h : IsModular ℂ θ) (F : CoendAlgebra C) (g : ℕ)
    (K : Fin m → TensorCat.SimpleClass C) {𝕍 : Type*} [AddCommGroup 𝕍] [Module ℂ 𝕍]
    (ψ : (𝟙_ C ⟶ (List.ofFn K).foldr (fun a X => X ⊗ a.out) (GluingPattern.tensorPow F.X g))
      ≃ₗ[ℂ] 𝕍) :
    ∃ π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] Module.End ℂ 𝕍,
      IsModuliProjection ℂ θ F g K π := by
  rw [← labelSpace_rev] at ψ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ θ.symm
  obtain ⟨M, hM⟩ := exists_isBoundaryMonodromy h.1.2 hκ F g m
  obtain ⟨-, -, π, hπ⟩ := ha.isCornerAlgebra_markedProjection h hκ hM (K ∘ Fin.rev) ψ
  exact ⟨π, (moduliProjection_iff h hκ hM).2 hπ⟩

/-- Without marked points it is onto the endomorphisms of the state space of Reshetikhin and
Turaev. -/
theorem exists_moduliProjection_stateSpace (h : IsModular ℂ θ) (F : CoendAlgebra C) (g : ℕ) :
    ∃ π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[ℂ] Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ C g),
      IsModuliProjection ℂ θ F g Fin.elim0 π := by
  obtain ⟨e, -⟩ := exists_biproduct_iso_coend ℂ F
  obtain ⟨ψ⟩ := nonempty_linearEquiv_unit_hom (k := ℂ) F.X e g
  exact exists_moduliProjection h F g Fin.elim0 ψ

/-- **The labels of the points.**  On the moduli algebra the quantum character `c^a` of the loop
`M_j`, the `j`-th from the end of the graph, is the number `s_(K j, a) / d_(K j)`. -/
theorem moduliProjection_character (hπ : IsModuliProjection ℂ θ F g K π) (hκ : κ ≪≫ κ = θ.symm)
    (j : Fin m) (a : TensorCat.SimpleClass C) :
    π (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j.rev))
        a.out) = algebraMap ℂ 𝔸 (sMatrix ℂ θ (K j) a / ribbonScalarDim ℂ θ (K j).out) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨h, -, κ', M, hκ', hM, ⟨-, hmul, h1, -⟩, -⟩ := hπ
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  have hc : quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j.rev))
      a.out = quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j.rev)) a.out := by
    rw [quantumCharacter, MonodromySanity.scale_loopMonodromy, hκ, Iso.symm_symm_eq]
    rw [hκ, Iso.symm_symm_eq]
    exact h.1.2
  have e : invariantMul (markedProjection ℂ κ' F g (K ∘ Fin.rev) M)
      (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j.rev)) a.out) =
        (sMatrix ℂ θ (K j) a / ribbonScalarDim ℂ θ (K j).out) •
          markedProjection ℂ κ' F g (K ∘ Fin.rev) M := by
    refine ha.bijective_labelOperator.1 (funext fun L => ?_)
    show labelOperator ℂ act L _ = labelOperator ℂ act L _
    rw [ha.labelOperator_mul, map_smul, ha.labelOperator_markedProjection h hκ' hM,
      show labelOperator ℂ act L _ = _ from ha.marked j.rev L a, Linear.smul_comp, Category.id_comp]
    split_ifs with hL
    · rw [show L j.rev = K j from hL ▸ congrArg K (Fin.rev_rev j)]
    · rw [smul_zero, smul_zero]
  rw [hc, ← _root_.one_mul (π _), ← h1, ← hmul, e, map_smul, h1, Algebra.algebraMap_eq_smul_one]

/-- **Flatness.**  On the moduli algebra the quantum character `c^a` of the loop around the cilium
is the dimension of `a`, as for a trivial holonomy. -/
theorem moduliProjection_boundary (hπ : IsModuliProjection ℂ θ F g K π) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (a : TensorCat.SimpleClass C) :
    π (quantumCharacter κ M a.out) = algebraMap ℂ 𝔸 (ribbonScalarDim ℂ θ a.out) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨h, -, κ', M', hκ', hM', ⟨-, hmul, h1, -⟩, -⟩ := hπ
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  have e : invariantMul (markedProjection ℂ κ' F g (K ∘ Fin.rev) M')
      (quantumCharacter κ M a.out) =
        ribbonScalarDim ℂ θ a.out • markedProjection ℂ κ' F g (K ∘ Fin.rev) M' := by
    refine ha.bijective_labelOperator.1 (funext fun L => ?_)
    show labelOperator ℂ act L _ = labelOperator ℂ act L _
    rw [ha.labelOperator_mul, map_smul, ha.labelOperator_markedProjection h hκ' hM',
      ha.labelOperator_boundary hκ hM]
    split_ifs with hL
    · rw [(exists_loopProjection h _).1, (exists_loopProjection h _).2.1]
    · rw [comp_zero, smul_zero]
  rw [← _root_.one_mul (π _), ← h1, ← hmul, e, map_smul, h1, Algebra.algebraMap_eq_smul_one]

/-- **The moduli algebra is non-zero exactly when there are states**, maps from the unit object to
`F^g ⊗ K_m ⊗ ⋯ ⊗ K₁`. -/
theorem nontrivial_moduliAlgebra_iff (hπ : IsModuliProjection ℂ θ F g K π) :
    Nontrivial 𝔸 ↔ Nontrivial (𝟙_ C ⟶
      (List.ofFn K).foldr (fun a X => X ⊗ a.out) (GluingPattern.tensorPow F.X g)) := by
  rw [← labelSpace_rev]
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨h, -, κ, M, hκ, hM, ⟨-, -, h1, hk⟩, -⟩ := hπ
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  obtain ⟨-, -, e, -, -, h1', hk'⟩ :=
    ha.isCornerAlgebra_markedProjection h hκ hM (K ∘ Fin.rev) (LinearEquiv.refl ℂ _)
  have h2 := (hk (markedProjection ℂ κ F g (K ∘ Fin.rev) M)).trans (hk' _).symm
  rw [h1, h1'] at h2
  have h3 : (1 : Module.End ℂ (𝟙_ C ⟶ labelSpace F g (K ∘ Fin.rev))) = 0 ↔
      Subsingleton (𝟙_ C ⟶ labelSpace F g (K ∘ Fin.rev)) :=
    ⟨fun e => ⟨fun x y => (LinearMap.congr_fun e x).trans (LinearMap.congr_fun e y).symm⟩,
      fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    ← subsingleton_iff_zero_eq_one, eq_comm, h2, h3]

/-- **The sphere with one point**: the moduli algebra is non-zero exactly when the label is the
unit. -/
theorem moduliProjection_one_point {a : TensorCat.SimpleClass C}
    {π : (𝟙_ C ⟶ (graphAlgebra F 0 1).X) →ₗ[ℂ] 𝔸} (hπ : IsModuliProjection ℂ θ F 0 ![a] π) :
    Nontrivial 𝔸 ↔ a = SimpleClass.unit ℂ C := by
  classical
  have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) (𝟙_ C ⊗ a.out)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have h := SimpleClass.finrank_hom_out ℂ (fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f)
      (SimpleClass.unit ℂ C) a
  rw [(Linear.homCongr ℂ e (λ_ a.out).symm).finrank_eq] at h
  rw [nontrivial_moduliAlgebra_iff hπ]
  show Nontrivial (𝟙_ C ⟶ 𝟙_ C ⊗ a.out) ↔ _
  rw [← Module.finrank_pos_iff (R := ℂ), h, eq_comm]
  split_ifs with hb <;> simp [hb]

/-- **The sphere with two points**: the moduli algebra is non-zero exactly when the labels are dual
to each other. -/
theorem moduliProjection_two_points {a b : TensorCat.SimpleClass C}
    {π : (𝟙_ C ⟶ (graphAlgebra F 0 2).X) →ₗ[ℂ] 𝔸} (hπ : IsModuliProjection ℂ θ F 0 ![a, b] π) :
    Nontrivial 𝔸 ↔ b = SimpleClass.dual ℂ a := by
  classical
  have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) ((𝟙_ C ⊗ b.out) ⊗ a.out)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have h := SimpleClass.fusionCoeff_unit_of_split ℂ (fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f)
      a b
  rw [TensorCat.fusionCoeff, (Linear.homCongr ℂ e (β_ a.out b.out ≪≫
    whiskerRightIso (λ_ b.out).symm a.out)).finrank_eq] at h
  rw [nontrivial_moduliAlgebra_iff hπ]
  show Nontrivial (𝟙_ C ⟶ (𝟙_ C ⊗ b.out) ⊗ a.out) ↔ _
  rw [← Module.finrank_pos_iff (R := ℂ), h]
  split_ifs with hb <;> simp [hb]

end Modular

section Models

open TensorCat groupCohomology

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

/-- **The sphere.**  Over a modular category the maps onto the moduli algebra of the sphere are the
bijective ones that carry the unit to `1`: it is the algebra of the scalars. -/
theorem moduliProjection_sphere_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C]
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {F : CoendAlgebra C}
    {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸] (π : (𝟙_ C ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] 𝔸) :
    IsModuliProjection ℂ θ F 0 Fin.elim0 π ↔
      Function.Bijective π ∧ π η[(graphAlgebra F 0).X] = 1 := by
  have := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ θ.symm
  have e : ∀ {c : 𝟭 C ≅ 𝟭 C}, c ≪≫ c = θ.symm → ∀ M, IsBoundaryMonodromy c F 0 0 M →
      markedProjection ℂ c F 0 (Fin.elim0 ∘ Fin.rev) M = η[(graphAlgebra F 0).X] := by
    intro c hc M hM
    obtain rfl := (MonodromySanity.isBoundaryMonodromy_zero_iff hM.1 M).1 hM
    show traceProjection ℂ (c ≪≫ c).symm (Monodromy.scale c 1 (Monodromy.scale c (-1) 1)) = _
    rw [Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero, hc, Iso.symm_symm_eq]
    exact ModuliAlgebraSanity.traceProjection_evaluation ℂ θ h.1
      (IsModular.premodularDim_ne_zero ℂ h) _
  have hone := fun x : 𝟙_ C ⟶ (graphAlgebra F 0).X => ModuliAlgebraSanity.invariantMul_one x
  have hspan : ∀ x : 𝟙_ C ⟶ (graphAlgebra F 0).X, ∃ c : ℂ, x = c • η[(graphAlgebra F 0).X] :=
    fun x => by
      obtain ⟨c, hc⟩ := (IsFusion.unit_end (k := ℂ) (C := C)).2 x
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  constructor
  · rintro ⟨-, -, c, M, hc, hM, ⟨hs, -, h1, hk⟩, -⟩
    rw [e hc M hM] at h1 hk
    refine ⟨⟨(injective_iff_map_eq_zero π).2 fun x hx => ?_, hs⟩, h1⟩
    rw [← (hone x).1]
    exact (hk x).1 hx
  · rintro ⟨hb, h1⟩
    have hM := (MonodromySanity.isBoundaryMonodromy_zero_iff (F := F)
      (by rw [hκ, Iso.symm_symm_eq]; exact h.1.2) _).2 rfl
    have hc : IsCornerMap ℂ (markedProjection ℂ κ F 0 (Fin.elim0 ∘ Fin.rev)
        (Monodromy.scale κ (-1) 1)) π := by
      refine ⟨hb.2, fun x y => ?_, by rw [e hκ _ hM, h1], fun x => ?_⟩
      · obtain ⟨a, rfl⟩ := hspan x
        have hl : invariantMul (a • η[(graphAlgebra F 0).X]) y = a • y := by
          conv_rhs => rw [← (hone y).1]
          simp only [invariantMul, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
            Linear.smul_comp, Linear.comp_smul]
        rw [hl, map_smul, map_smul, h1, smul_mul_assoc, _root_.one_mul]
      · rw [e hκ _ hM, (hone x).1, map_eq_zero_iff π hb.1]
    obtain ⟨I, hI, hs⟩ := Supplements.AGS.exists_starRing h hκ hM hc
    exact ⟨h, fun _ _ _ _ => by simp, κ, _, hκ, hM, hc, I, hI,
      fun {_ d hd} s hs' => hs d hd κ s hκ hs'⟩

end Models

section Star

open TensorCat Limits
open FurtherTheory.AGS (labelSpace exists_isBoundaryMonodromy exists_isGraphStar_iff
  exists_algEquiv_of_isCornerMap exists_algEquiv_star)

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ κ : 𝟭 C ≅ 𝟭 C}
  {F : CoendAlgebra C} {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C} {𝔸 𝔹 : Type*} [Ring 𝔸]
  [Algebra ℂ 𝔸] [Ring 𝔹] [Algebra ℂ 𝔹] {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}
  {π' : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔹}
  {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}

/-- **The moduli algebra is unique**, with the projection onto it. -/
theorem moduliProjection_unique (hπ : IsModuliProjection ℂ θ F g K π)
    (hπ' : IsModuliProjection ℂ θ F g K π') : ∃! φ : 𝔸 ≃ₐ[ℂ] 𝔹, ∀ x, φ (π x) = π' x := by
  obtain ⟨h, -, κ, M, hκ, hM, hc, -⟩ := hπ
  obtain ⟨φ, hφ⟩ := exists_algEquiv_of_isCornerMap hc ((moduliProjection_iff h hκ hM).1 hπ')
  refine ⟨φ, hφ, fun ψ hψ => AlgEquiv.ext fun a => ?_⟩
  obtain ⟨x, rfl⟩ := hc.1 a
  exact (hψ x).trans (hφ x).symm

/-- Isomorphisms carry moduli algebras to moduli algebras. -/
theorem moduliProjection_equiv (hπ : IsModuliProjection ℂ θ F g K π) (φ : 𝔸 ≃ₐ[ℂ] 𝔹) :
    IsModuliProjection ℂ θ F g K (φ.toLinearMap ∘ₗ π) := by
  obtain ⟨h, -, κ, M, hκ, hM, ⟨hs, hmul, h1, hk⟩, -⟩ := hπ
  exact (moduliProjection_iff h hκ hM).2 ⟨φ.surjective.comp hs,
    fun x y => (congrArg φ (hmul x y)).trans (map_mul φ _ _), (congrArg φ h1).trans (map_one φ),
      fun x => (map_eq_zero_iff φ φ.injective).trans (hk x)⟩

variable [DaggerCategory C] [IsUnitaryBraidedFusion C]

omit [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)] in
/-- **The moduli algebra is a `*`-algebra.**  Over a unitary category it has exactly one `*` to
which the projection carries that of the loop algebra, for every root `κ` of the inverse twist. -/
theorem existsUnique_star (hπ : IsModuliProjection ℂ θ F g K π) :
    ∃! _ : StarRing 𝔸, StarModule ℂ 𝔸 ∧ ∀ κ s, κ ≪≫ κ = θ.symm → IsGraphStar κ F g m s →
      ∀ x, π (invariantStar s x) = star (π x) := by
  obtain ⟨h, -, κ, M, hκ, hM, hc, -⟩ := hπ
  obtain ⟨I, hI, hs⟩ := Supplements.AGS.exists_starRing h hκ hM hc
  obtain ⟨s, h'⟩ := exists_isGraphStar_iff (κ := κ) (by rwa [hκ, Iso.symm_symm_eq]) F g m
  refine ⟨I, ⟨hI, hs _ inferInstance⟩, fun J ⟨_, hJ⟩ => ?_⟩
  have e : ∀ x : 𝔸, J.star x = I.star x := fun x => by
    obtain ⟨x, rfl⟩ := hc.1 x
    exact (hJ κ s hκ ((h' s).2 rfl) x).symm.trans (hs _ inferInstance κ s hκ ((h' s).2 rfl) x)
  obtain @⟨@⟨@⟨⟨σ⟩, _⟩, _⟩, _⟩ := J
  obtain @⟨@⟨@⟨⟨τ⟩, _⟩, _⟩, _⟩ := I
  obtain rfl : σ = τ := funext e
  rfl

omit [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)] in
/-- **The rule `(c^a)^* = c^ā`.**  For the `*` to which the projection carries that of the loop
algebra, the quantum characters of a loop of the graph at dual classes are adjoint in the moduli
algebra. -/
theorem exists_star_character (hπ : IsModuliProjection ℂ θ F g K π) (hκ : κ ≪≫ κ = θ.symm) :
    ∃ _ : StarRing 𝔸, (∀ s, IsGraphStar κ F g m s → ∀ x, π (invariantStar s x) = star (π x)) ∧
      ∀ i (a : TensorCat.SimpleClass C),
        star (π (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F i) a.out)) =
          π (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F i)
            (SimpleClass.dual ℂ a).out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have h : IsModular ℂ (κ ≪≫ κ).symm := by rw [hκ, Iso.symm_symm_eq]; exact hπ.1
  obtain ⟨I, ⟨-, hI⟩, -⟩ := existsUnique_star hπ
  obtain ⟨s, h'⟩ := exists_isGraphStar_iff h F g m
  have hs := (h' s).2 rfl
  exact ⟨I, fun s hs => hI κ s hκ hs, fun i a => (hI κ s hκ hs _).symm.trans
    (congrArg π (FurtherTheory.AGS.star_quantumCharacter h hs (.inr ⟨i, rfl⟩) a))⟩

/-- **The moduli algebra is the `*`-algebra of the matrices with conjugate transposition**, whose
size is the number of states. -/
theorem moduliAlgebra_matrices (hπ : IsModuliProjection ℂ θ F g K π) {n : ℕ}
    (hn : Module.finrank ℂ (𝟙_ C ⟶
      (List.ofFn K).foldr (fun a X => X ⊗ a.out) (GluingPattern.tensorPow F.X g)) = n) :
    ∃ φ : 𝔸 ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ κ s, κ ≪≫ κ = θ.symm → IsGraphStar κ F g m s →
      ∀ x, φ (π (invariantStar s x)) = (φ (π x)).conjTranspose := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [← labelSpace_rev] at hn
  obtain ⟨_, ⟨_, hs⟩, -⟩ := existsUnique_star hπ
  obtain ⟨h, -, κ, M, hκ, hM, hc, -⟩ := hπ
  obtain ⟨s, h'⟩ := exists_isGraphStar_iff (κ := κ) (by rwa [hκ, Iso.symm_symm_eq]) F g m
  obtain ⟨φ, hφ⟩ := exists_algEquiv_star h hκ hM hc ((h' s).2 rfl) (hs κ s hκ ((h' s).2 rfl)) hn
  exact ⟨φ, fun κ s hκ hs' x => (congrArg φ (hs κ s hκ hs' x)).trans (hφ _)⟩

open scoped ComplexOrder in
/-- **The `*` is positive**: an element `x` with `x^* x = 0` in the moduli algebra is zero there. -/
theorem eq_zero_of_star_mul_self (hπ : IsModuliProjection ℂ θ F g K π) (hκ : κ ≪≫ κ = θ.symm)
    (hs : IsGraphStar κ F g m s) {x : 𝟙_ C ⟶ (graphAlgebra F g m).X}
    (hx : π (invariantMul (invariantStar s x) x) = 0) : π x = 0 := by
  obtain ⟨φ, hφ⟩ := moduliAlgebra_matrices hπ rfl
  obtain ⟨-, -, -, -, -, -, ⟨-, hmul, -, -⟩, -⟩ := hπ
  have h := congrArg φ hx
  rw [hmul, map_mul, hφ κ s hκ hs, map_zero, Matrix.conjTranspose_mul_self_eq_zero] at h
  exact (map_eq_zero_iff φ φ.injective).1 h

/-- **The moduli algebra of a unitary modular category is that of the matrices**, with conjugate
transposition as `*`, whose size is the number of states. -/
theorem exists_moduliProjection_matrices (h : IsModular ℂ θ) (F : CoendAlgebra C) (g : ℕ)
    (K : Fin m → TensorCat.SimpleClass C) {n : ℕ}
    (hn : Module.finrank ℂ (𝟙_ C ⟶
      (List.ofFn K).foldr (fun a X => X ⊗ a.out) (GluingPattern.tensorPow F.X g)) = n) :
    ∃ π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      IsModuliProjection ℂ θ F g K π ∧ ∀ κ s, κ ≪≫ κ = θ.symm → IsGraphStar κ F g m s →
        ∀ x, π (invariantStar s x) = (π x).conjTranspose := by
  obtain ⟨π, hπ⟩ := exists_moduliProjection h F g K (LinearEquiv.refl ℂ _)
  obtain ⟨φ, hφ⟩ := moduliAlgebra_matrices hπ hn
  exact ⟨_, moduliProjection_equiv hπ φ, hφ⟩

end Star

section SourceStar

open TensorCat

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H] {S : Type*} [Ring S]
  [Algebra ℂ S] [StarRing S] [StarModule ℂ S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
  {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}

open FurtherTheory.AGS (IsStarFibre IsSourceStar value) in
/-- **The `*` is that of Alekseev and Schomerus.**  They define it in the semidirect product of the
loop algebra with the symmetry `H`, where the adjoint of the matrix `M` of a loop is
`κ⁻¹ R M⁻¹ R⁻¹ κ`.  Invariant elements that are adjoint there have adjoint images in the moduli
algebra of the category of representations of `H`. -/
theorem exists_star_semidirect (hπ : IsModuliProjection ℂ θ F g K π) [IsFusion ℂ C]
    [DaggerCategory C] [IsUnitaryBraidedFusion C] (Φ : C ⥤ Hopf.FDRep ℂ H) [Φ.Monoidal]
    [Φ.IsEquivalence] :
    ∃ θ' : 𝟭 C ≅ 𝟭 C, θ' ≪≫ θ' = θ.symm ∧ ∃ (_ : StarRing 𝔸) (_ : StarModule ℂ 𝔸),
      ∀ R κ B (i : H →ₐ[ℂ] S) j, IsStarFibre Φ R κ θ' B → IsSourceStar Φ R κ θ' B F g m i j →
        Function.Injective j → ∀ x x', j (value Φ x') = star (j (value Φ x)) →
          π x' = star (π x) :=
  FurtherTheory.AGS.exists_star_of_isModuliProjection hπ Φ

end SourceStar

section Semion

open TensorCat Limits groupCohomology
open FurtherTheory.AGS (labelSpace)

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
attribute [local instance] VecG.fintypeSemionClass

/-- **The sphere in the semion category.**  Its moduli algebra consists of the complex numbers. -/
theorem exists_moduliProjection_semion :
    ∃ (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] ℂ),
      IsModuliProjection ℂ (VecG.twist VecG.semion) F 0 Fin.elim0 π := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := _root_.AGS.nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  let e : ℂ ≃ₗ[ℂ] (𝟙_ D ⟶ (graphAlgebra F 0).X) :=
    LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ D))) IsFusion.unit_end
  exact ⟨F, hadj, e.symm, (moduliProjection_sphere_iff VecG.isModular_semion _).2
    ⟨e.symm.bijective, (LinearEquiv.symm_apply_eq e).2 (map_one (algebraMap ℂ (End (𝟙_ D)))).symm⟩⟩

/-- It does not consist of `0` alone. -/
theorem not_moduliProjection_zero
    (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
    (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
    (π : (𝟙_ _ ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] PUnit.{1}) :
    ¬ IsModuliProjection ℂ (VecG.twist VecG.semion) F 0 Fin.elim0 π := fun h => by
  have : IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) := VecG.isFusion
  have hb := ((moduliProjection_sphere_iff VecG.isModular_semion π).1 h).1.1
  exact not_subsingleton ℂ (hb.comp (IsFusion.unit_end (k := ℂ)).1).subsingleton

/-- **The torus in the semion category.**  Its moduli algebra consists of the complex matrices of
size `2`, with conjugate transposition as `*`. -/
theorem exists_moduliProjection_torus :
    ∃ (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 1).X) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      IsModuliProjection ℂ (VecG.twist VecG.semion) F 1 Fin.elim0 π ∧
        ∀ κ s, κ ≪≫ κ = (VecG.twist VecG.semion).symm → IsGraphStar κ F 1 0 s →
          ∀ x, π (invariantStar s x) = (π x).conjTranspose := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := _root_.AGS.nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  obtain ⟨e, -⟩ := exists_biproduct_iso_coend ℂ F
  obtain ⟨ψ⟩ := nonempty_linearEquiv_unit_hom (k := ℂ) F.X e 1
  have hc : Fintype.card (TensorCat.SimpleClass D) = 2 :=
    (Fintype.card_congr (VecG.simpleClassEquiv ℂ _)).symm.trans (ZMod.card 2)
  refine ⟨F, hadj, exists_moduliProjection_matrices VecG.isModular_semion F 1 Fin.elim0
    (ψ.finrank_eq.trans (Nat.cast_injective (R := ℂ)
      ((finrank_stateSpace_eq VecG.isModular_semion 1).trans ?_)))⟩
  simp [finsum_eq_sum_of_fintype, hc, D]

/-- **The sphere with one charged point.**  If it is labelled by the semion there are no states, and
the moduli algebra is the zero ring. -/
theorem exists_moduliProjection_charged :
    ∃ (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 0 1).X) →ₗ[ℂ] Matrix (Fin 0) (Fin 0) ℂ),
      IsModuliProjection ℂ (VecG.twist VecG.semion) F 0
        (fun _ : Fin 1 => VecG.semionClass VecG.genTwo) π := by
  classical
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := _root_.AGS.nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  have hne : SimpleClass.unit ℂ D ≠ VecG.semionClass VecG.genTwo := fun e => by
    have ht := VecG.twistScalar_semionClass VecG.genTwo
    rw [if_pos rfl] at ht
    refine absurd (ht.symm.trans (Eq.trans (congrArg (fun a => twistScalar ℂ
      (VecG.twist VecG.semion) a.out) e.symm)
        (VecG.isModular_semion.1.2.1.twistScalar_unit_out ℂ))) ?_
    simp [Complex.ext_iff]
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := D)
  obtain ⟨π, hπ, -⟩ := exists_moduliProjection_matrices VecG.isModular_semion F 0
    (fun _ : Fin 1 => VecG.semionClass VecG.genTwo)
    ((Linear.homCongr ℂ e (λ_ (VecG.semionClass VecG.genTwo).out).symm).finrank_eq.symm.trans
      ((SimpleClass.finrank_hom_out ℂ (fun X _ f => exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f) _ _).trans (if_neg hne)))
  exact ⟨F, hadj, π, hπ⟩

/-- **No projection without modularity.**  In the graded vector spaces of two degrees with trivial
associator and braiding every object is transparent, and the sphere has no moduli algebra. -/
theorem not_moduliProjection_symmetric
    (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))))
    [∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)), (tensorLeft X).IsLeftAdjoint]
    {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸] (π : (𝟙_ _ ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] 𝔸) :
    ¬ IsModuliProjection ℂ (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) F 0
      Fin.elim0 π := fun h =>
  absurd ((VecG.isModular_twist_iff _).1 h.1 (Multiplicative.ofAdd 1) fun _ => one_mul 1)
    (by decide)

end Semion

section MarkedWord

/-- The element around the cilium is the commutators of the handles followed by the loops of the
marked points in their order, the order of the factors of `AGS.IsBoundaryMonodromy`. -/
theorem markedBoundaryWord_eq (g m : ℕ) : markedBoundaryWord g m =
    FreeGroup.map (Fin.castAdd m) (boundaryWord g) *
      ((List.finRange m).map fun j => FreeGroup.of (Fin.natAdd (2 * g) j)).prod := by
  rw [FurtherTheory.AGS.eq_partialBoundary (R := markedBoundaryWord g) rfl (fun _ => rfl) m,
    FurtherTheory.AGS.partialBoundary_last, List.ofFn_eq_map]

/-- One marked point on the sphere is the loop of that point, and on the torus the loop follows
the commutator. -/
theorem markedBoundaryWord_one :
    markedBoundaryWord 0 1 = FreeGroup.of (0 : Fin (2 * 0 + 1)) ∧
      markedBoundaryWord 1 1 = FreeGroup.of (0 : Fin (2 * 1 + 1)) * (FreeGroup.of 1)⁻¹ *
        (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 := by
  constructor <;> simp [markedBoundaryWord_eq, boundaryWord, List.finRange_succ]

variable {g m : ℕ} {ρ ρ' : MulAut (FreeGroup (Fin (2 * g + m)))}

/-- The automorphisms that keep every marked point are closed under products. -/
theorem isPureLift_mul (h : IsPureLift g m ρ) (h' : IsPureLift g m ρ') :
    IsPureLift g m (ρ * ρ') :=
  fun j => (ρ.toMonoidHom.map_isConj (h' j)).trans (h j)

/-- The twist about the cilium, conjugation by the element around it, is an element of the mapping
class group without the disc, and keeps every marked point. -/
theorem conj_boundary (g m : ℕ) : MulAut.conj (markedBoundaryWord g m) ∈ boundaryMod g m ∧
    IsPureLift g m (MulAut.conj (markedBoundaryWord g m)) := by
  have h : IsPureLift g m (MulAut.conj (markedBoundaryWord g m)) := fun j =>
    isConj_iff.2 ⟨(markedBoundaryWord g m)⁻¹, by simp [_root_.mul_assoc]⟩
  exact ⟨⟨by simp, 1, h⟩, h⟩

/-- Without marked points the elements are the automorphisms that fix the element around the
cilium, and all are pure. -/
theorem mem_boundaryMod_zero {ρ : MulAut (FreeGroup (Fin (2 * g)))} :
    (ρ ∈ boundaryMod g 0 ↔ ρ (boundaryWord g) = boundaryWord g) ∧ IsPureLift g 0 ρ :=
  ⟨⟨fun h => h.1, fun h => ⟨h, 1, fun j => j.elim0⟩⟩, fun j => j.elim0⟩

/-- The twist about the loop `a` of the torus is an element, the exchange of the loops is not. -/
theorem boundaryMod_torus : twistA (0 : Fin 1) ∈ boundaryMod 1 0 ∧ ∀ ρ ∈ boundaryMod 1 0,
    ρ (FreeGroup.of 0) = FreeGroup.of 1 → ρ (FreeGroup.of 1) ≠ FreeGroup.of 0 := by
  refine ⟨mem_boundaryMod_zero.1.2 (twistA_boundaryWord _), fun ρ hρ h0 h1 => ?_⟩
  have h := mem_boundaryMod_zero.1.1 hρ
  have hw : boundaryWord 1 = FreeGroup.of (0 : Fin (2 * 1)) * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 := by
    simp [boundaryWord, List.finRange_succ]
  simp only [hw, _root_.map_mul, _root_.map_inv, h0, h1] at h
  revert h
  decide

/-- On the sphere with one marked point the mapping class group without the disc is trivial. -/
theorem boundaryMod_sphere_one : boundaryMod 0 1 = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun ρ h => MulEquiv.ext fun w => DFunLike.congr_fun
    (show ρ.toMonoidHom = MonoidHom.id _ from FreeGroup.ext_hom _ _ fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact markedBoundaryWord_one.1 ▸ h.1) w

/-- Half a turn of two marked points of the sphere round each other, `l₀ ↦ l₀ l₁ l₀⁻¹` and
`l₁ ↦ l₀`, is an element of the mapping class group without the disc; it exchanges the points, and
done twice it keeps both. -/
theorem exists_halfTurn : ∃ σ ∈ boundaryMod 0 2,
    σ (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ ∧
      σ (FreeGroup.of 1) = FreeGroup.of 0 ∧ ¬ IsPureLift 0 2 σ ∧ IsPureLift 0 2 (σ * σ) := by
  let a : FreeGroup (Fin (2 * 0 + 2)) := FreeGroup.of 0
  let b : FreeGroup (Fin (2 * 0 + 2)) := FreeGroup.of 1
  let f : FreeGroup (Fin (2 * 0 + 2)) →* FreeGroup (Fin (2 * 0 + 2)) :=
    FreeGroup.lift ![a * b * a⁻¹, a]
  let f' : FreeGroup (Fin (2 * 0 + 2)) →* FreeGroup (Fin (2 * 0 + 2)) :=
    FreeGroup.lift ![b, b⁻¹ * a * b]
  have ha : f a = a * b * a⁻¹ := FreeGroup.lift_apply_of
  have hb : f b = a := FreeGroup.lift_apply_of
  have ha' : f' a = b := FreeGroup.lift_apply_of
  have hb' : f' b = b⁻¹ * a * b := FreeGroup.lift_apply_of
  let σ : MulAut (FreeGroup (Fin (2 * 0 + 2))) := MonoidHom.toMulEquiv f f'
    (FreeGroup.ext_hom _ _ fun i => by
      match i with
      | 0 => show f' (f a) = a; rw [ha, _root_.map_mul, _root_.map_mul, _root_.map_inv, ha', hb']
             group
      | 1 => show f' (f b) = b; rw [hb, ha'])
    (FreeGroup.ext_hom _ _ fun i => by
      match i with
      | 0 => show f (f' a) = a; rw [ha', hb]
      | 1 => show f (f' b) = b
             rw [hb', _root_.map_mul, _root_.map_mul, _root_.map_inv, ha, hb]; group)
  have hw : markedBoundaryWord 0 2 = a * b := by
    simp [markedBoundaryWord_eq, boundaryWord, List.finRange_succ, a, b]
  refine ⟨σ, ⟨?_, Equiv.swap 0 1, fun j => ?_⟩, ha, hb, fun h => ?_, fun j => ?_⟩
  · show f (markedBoundaryWord 0 2) = _
    rw [hw, _root_.map_mul, ha, hb]
    group
  · match j with
    | 0 => exact isConj_iff.2 ⟨a⁻¹, by
        show _ * f a * _ = b
        rw [ha]; group⟩
    | 1 => exact isConj_iff.2 ⟨1, by
        show _ * f b * _ = a
        rw [hb]; group⟩
  · let ψ : FreeGroup (Fin (2 * 0 + 2)) →* Multiplicative ℤ :=
      FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), 1]
    obtain ⟨c, hc⟩ := isConj_iff.1 (h 0)
    have e : c * f a * c⁻¹ = a := hc
    have := congrArg ψ e
    simp only [ha, _root_.map_mul, _root_.map_inv] at this
    have hψa : ψ a = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
    have hψb : ψ b = 1 := FreeGroup.lift_apply_of
    rw [hψa, hψb] at this
    simp [mul_comm] at this
    exact absurd (congrArg Multiplicative.toAdd this) (by decide)
  · match j with
    | 0 =>
      show IsConj (f (f a)) a
      exact isConj_iff.2 ⟨(a * b)⁻¹, by
        rw [ha, _root_.map_mul, _root_.map_mul, _root_.map_inv, ha, hb]; group⟩
    | 1 =>
      show IsConj (f (f b)) b
      exact isConj_iff.2 ⟨a⁻¹, by rw [hb, ha]; group⟩

/-- Half a turn of the first two of three marked points of the sphere round each other is an element
of the mapping class group without the disc: it keeps the third loop, which no single conjugation
of all three loops does. -/
theorem exists_halfTurn_three : ∃ σ ∈ boundaryMod 0 3,
    σ (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ ∧
      σ (FreeGroup.of 1) = FreeGroup.of 0 ∧ σ (FreeGroup.of 2) = FreeGroup.of 2 := by
  let f : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift ![.of 0 * .of 1 * (.of 0)⁻¹, .of 0, .of 2]
  let f' : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift ![.of 1, (.of 1)⁻¹ * .of 0 * .of 1, .of 2]
  let σ : MulAut (FreeGroup (Fin 3)) := MonoidHom.toMulEquiv f f'
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [f, f', _root_.mul_assoc])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [f, f', _root_.mul_assoc])
  have h : ∀ i, σ (.of i) = ![.of 0 * .of 1 * (.of 0)⁻¹, .of 0, .of 2] i :=
    fun i => FreeGroup.lift_apply_of
  refine ⟨σ, ⟨?_, Equiv.swap 0 1, fun j => ?_⟩, h 0, h 1, h 2⟩
  · show f (markedBoundaryWord 0 3) = markedBoundaryWord 0 3
    decide
  · match j with
    | 0 => exact isConj_iff.2 ⟨(.of 0)⁻¹, by
        show (.of 0)⁻¹ * σ (.of 0) * _ = FreeGroup.of (1 : Fin 3)
        rw [h]; simp [_root_.mul_assoc]⟩
    | 1 => exact (h 1).symm ▸ IsConj.refl (FreeGroup.of (0 : Fin 3))
    | 2 => exact (h 2).symm ▸ IsConj.refl (FreeGroup.of (2 : Fin 3))

/-- On the torus with one marked point the twist `a₁ ↦ b₁ a₁` about the loop `b₁` is an element of
the mapping class group without the disc. -/
theorem exists_twist_marked : ∃ τ ∈ boundaryMod 1 1, τ (FreeGroup.of 0) = FreeGroup.of 0 ∧
    τ (FreeGroup.of 1) = FreeGroup.of 0 * FreeGroup.of 1 ∧ τ (FreeGroup.of 2) = FreeGroup.of 2 := by
  let f : FreeGroup (Fin 3) →* FreeGroup (Fin 3) := FreeGroup.lift ![.of 0, .of 0 * .of 1, .of 2]
  let f' : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift ![.of 0, (.of 0)⁻¹ * .of 1, .of 2]
  let τ : MulAut (FreeGroup (Fin 3)) := MonoidHom.toMulEquiv f f'
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [f, f'])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [f, f'])
  have h : ∀ i, τ (.of i) = ![.of 0, .of 0 * .of 1, .of 2] i := fun i => FreeGroup.lift_apply_of
  refine ⟨τ, ⟨?_, 1, fun j => ?_⟩, h 0, h 1, h 2⟩
  · show f (markedBoundaryWord 1 1) = markedBoundaryWord 1 1
    decide
  · obtain rfl := Subsingleton.elim j 0
    exact (h 2).symm ▸ IsConj.refl (FreeGroup.of (2 : Fin 3))

/-- An automorphism `l₀ ↦ l₀ l₀ l₁` of two marked points, even one fixing the element around the
cilium, is no element: that loop goes round three times. -/
theorem not_mem_boundaryMod : ∀ ρ : MulAut (FreeGroup (Fin (2 * 0 + 2))),
    ρ (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 →
      ρ ∉ boundaryMod 0 2 := by
  rintro ρ h0 ⟨-, σ, h⟩
  let N : FreeGroup (Fin (2 * 0 + 2)) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  obtain ⟨c, hc⟩ := isConj_iff.1 (h 0)
  have h0' : ρ (FreeGroup.of (Fin.natAdd (2 * 0) (0 : Fin 2))) =
      FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 := h0
  rw [h0'] at hc
  have e := congrArg (fun w => Multiplicative.toAdd (N w)) hc
  simp [N] at e

/-- **Artin's theorem.**  On the sphere with marked points the mapping class group without the disc
is the braid group, by its action on the free group. -/
theorem boundaryMod_sphere (m : ℕ) :
    boundaryMod 0 m = (Braid.artinRepresentation (2 * 0 + m)).range := by
  let e : Fin m ≃ Fin (2 * 0 + m) := finCongr (by omega)
  have he : ∀ j, Fin.natAdd (2 * 0) j = e j := fun j => Fin.ext (by simp [e])
  have hw : markedBoundaryWord 0 m =
      (List.ofFn fun j : Fin (2 * 0 + m) => FreeGroup.of j).prod := by
    rw [markedBoundaryWord_eq, List.ofFn_congr (show 2 * 0 + m = m by omega), List.ofFn_eq_map]
    simp [boundaryWord, he, e]
  ext ρ
  constructor
  · rintro ⟨hb, σ, hσ⟩
    obtain ⟨β, hβ⟩ := FloerTheory.AbsoluteGrading.exists_artinRepresentation_eq ρ.toMonoidHom
      (fun j => e (σ (e.symm j))) (fun j => by simpa [he] using (hσ (e.symm j)).symm) (hw ▸ hb)
    exact ⟨β, MulEquiv.ext fun x => (hβ x).symm⟩
  · rintro ⟨β, rfl⟩
    refine ⟨hw ▸ FloerTheory.AbsoluteGrading.artinRepresentation_prod β,
      (e.trans (Braid.BraidGroup.toPerm _ β)).trans e.symm, fun j => ?_⟩
    simpa [he] using (FloerTheory.AbsoluteGrading.isConj_artinRepresentation_of β (e j)).symm

/-- The twist about the disc of the torus with one marked point is an element. -/
theorem discTwist_torus : MulAut.conj (FreeGroup.of (0 : Fin (2 * 1 + 1)) * (FreeGroup.of 1)⁻¹ *
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2) ∈ boundaryMod 1 1 :=
  markedBoundaryWord_one.2 ▸ (conj_boundary 1 1).1

end MarkedWord

section Lift

open FundamentalGroup

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}
  {e : FatGraph (graphPattern g m) o} {f f' : Surface.diffeoGroup o (∅ : Set S)}
  {ρ ρ' : MulAut (FreeGroup (Fin (2 * g + m)))}

/-- Lifts compose in the order of the diffeomorphisms. -/
theorem isLift_mul (h : IsLift g m e f ρ) (h' : IsLift g m e f' ρ') :
    IsLift g m e (f * f') (ρ * ρ') :=
  h.mul h'

/-- Isotopic diffeomorphisms have the same lifts: the lifts are those of the mapping class. -/
theorem isLift_iff_of_isotopic (h : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup o (∅ : Set S)) (f : S ≃ₜ S) f') :
    IsLift g m e f ρ ↔ IsLift g m e f' ρ :=
  isLift_iff_of_mk_eq (Surface.Mod.mk_eq_mk_iff.2 h)

/-- A lift carries the elements that represent a circle to elements that represent its image: the
mapping class acts on the circles of the surface through the automorphism. -/
theorem isCurveWord_image (hρ : IsLift g m e f ρ) {c : Set S} {w : FreeGroup (Fin (2 * g + m))}
    (h : IsCurveWord e c w) : IsCurveWord e ((f : S ≃ₜ S) '' c) (ρ w) := by
  obtain ⟨-, -, -, q, hq⟩ := hρ
  obtain ⟨l, x, d, b, hl, hd, hr, hh⟩ := h
  have hmk : ∀ {T : Type _} [TopologicalSpace T] {x : T} (a : Concat T x),
      ∃ p : Path x x, Concat.mk p = a := fun a =>
    ⟨Quotient.out (FundamentalGroup.toPath a.unop), congrArg MulOpposite.op (Quotient.out_eq _)⟩
  obtain ⟨l', hl'⟩ := hmk (graphClassHom (graphPattern g m) (ρ w))
  refine ⟨l', (f : S ≃ₜ S) x, d.map (f : S ≃ₜ S).continuous,
    q.symm.trans (b.map (f : S ≃ₜ S).continuous), hl',
    fun a ha b hb hab => hd ha hb ((f : S ≃ₜ S).injective hab), ?_, ?_⟩
  · rw [← hr, ← Set.range_comp]
    rfl
  · have h1 := hq w
    rw [← hl', ← hl, map_concat_mk, map_concat_mk, map_concat_mk] at h1
    have h2 := Path.Homotopic.Quotient.eq.1
      (congrArg FundamentalGroup.toPath (MulOpposite.op_injective h1))
    refine Path.Homotopic.trans h2 ?_
    have h3 := Path.Homotopic.Quotient.eq.2 (hh.map ((f : S ≃ₜ S) : C(S, S)))
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.map_trans, Path.map_symm, Path.trans_symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc] at h3 ⊢
    rw [h3]
    simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The twist about the disc, conjugation by the element around the cilium, lifts the identity: it
is trivial once the disc is filled in. -/
theorem isLift_discTwist (hS : Surface.IsOfType S g 0 m) (he : IsCiliumFilled e) :
    IsLift g m e 1 (MulAut.conj (markedBoundaryWord g m)) := by
  refine ⟨hS, he, (conj_boundary g m).1, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : Path (e.toMap (basePoint _)) (e.toMap (basePoint _)), Concat.mk l =
      Concat.map e.toMap rfl (graphClassHom _ (markedBoundaryWord g m)) :=
    ⟨Quotient.out (FundamentalGroup.toPath (Concat.map e.toMap rfl (graphClassHom _
      (markedBoundaryWord g m))).unop), congrArg MulOpposite.op (Quotient.out_eq _)⟩
  refine ⟨l.symm, fun a => ?_⟩
  rw [MulAut.conj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_mul,
    _root_.map_mul, _root_.map_inv, ← hl]
  generalize Concat.map e.toMap rfl (graphClassHom _ a) = y
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Path.Homotopic.Quotient.ind with | mk p => ?_
  have hmap : Concat.map ((1 : S ≃ₜ S) : C(S, S)) rfl (Concat.mk p) = Concat.mk p :=
    MulOpposite.unop_injective (FundamentalGroup.mapOfEq_apply _ rfl _)
  refine Eq.trans ?_ (congrArg (Concat.basepointChange l.symm) hmap.symm)
  show Concat.mk ((l.trans p).trans l.symm) = Concat.mk (l.symm.symm.trans (p.trans l.symm))
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  rw [Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end Lift

section Torus

open Manifold (FlatTorus)

/-- On a fat graph of the torus the loops `a` and `b` are a basis `P` of the first homology.  The
lifts of the linear diffeomorphism of a matrix `A` are exactly the automorphisms that fix the
element around the cilium and have the matrix `P⁻¹ A P` on the exponents of `a` and `b`. -/
theorem isLift_torus_iff (e : FatGraph (standardPattern 1) (FlatTorus.orientation 2)) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, IsUnit P.det ∧
      ∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (ρ : MulAut (FreeGroup (Fin (2 * 1)))),
        IsLift 1 0 e (Surface.flatSL A) ρ ↔ ρ (boundaryWord 1) = boundaryWord 1 ∧
          P * Matrix.of (fun i j : Fin 2 => (FreeGroup.lift (fun l : Fin 2 =>
            Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) (ρ (FreeGroup.of j))).toAdd) =
              A.1 * P := by
  let E : Fin 2 → FreeGroup (Fin (2 * 1)) →* Multiplicative ℤ := fun i =>
    FreeGroup.lift fun l : Fin 2 => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (loopTurns e i (FreeGroup.of j)).toAdd
  -- the turns of an element are those of its loops by the exponents
  have hE : ∀ i w, (loopTurns e i w).toAdd = P i 0 * (E 0 w).toAdd + P i 1 * (E 1 w).toAdd := by
    intro i w
    have h : loopTurns e i = E 0 ^ P i 0 * E 1 ^ P i 1 := FreeGroup.ext_hom _ _ fun j =>
      Multiplicative.toAdd.injective (by
        match j with
        | 0 => simp [E, P]
        | 1 => simp [E, P])
    rw [h]
    simp
  refine ⟨P, ?_, fun A ρ => (isLift_flatSL_iff A ρ).trans (and_congr_right fun _ => ?_)⟩
  · rw [Matrix.det_fin_two, _root_.mul_comm (P 0 1)]
    exact isUnit_cross_turns e.isFatGraphEmbedding.1 (fun i j => P j i) fun i j => rfl
  · have hP : ∀ i j, (P * Matrix.of fun i j : Fin 2 => (E i (ρ (FreeGroup.of j))).toAdd) i j =
        (loopTurns e i (ρ (FreeGroup.of j))).toAdd := fun i j => by
      rw [hE, Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    constructor
    · refine fun h => Matrix.ext fun i j => (hP i j).trans ((h _ i).trans ?_)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    · intro h w i
      have h' : (loopTurns e i).comp ρ.toMonoidHom =
          loopTurns e 0 ^ A.1 i 0 * loopTurns e 1 ^ A.1 i 1 :=
        FreeGroup.ext_hom _ _ fun j => Multiplicative.toAdd.injective <| by
          refine ((hP i j).symm.trans (congrFun (congrFun h i) j)).trans ?_
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp [P]
      refine (congrArg Multiplicative.toAdd (DFunLike.congr_fun h' w)).trans ?_
      simp

/-- The trivial automorphism lifts the translations of the torus. -/
theorem isLift_translation (e : FatGraph (standardPattern 1) (FlatTorus.orientation 2))
    (c : FlatTorus 2) : ∃ f : Surface.diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)),
      (∀ x, (f : FlatTorus 2 ≃ₜ FlatTorus 2) x = c + x) ∧ IsLift 1 0 e f 1 := by
  have : PathConnectedSpace (FlatTorus 2) :=
    inferInstanceAs (PathConnectedSpace (UnitAddTorus (Fin 2)))
  let p := PathConnectedSpace.somePath c 0
  let T := FlatTorus.addDiffeo c
  have hT : T.toHomeomorph ∈ Surface.diffeoGroup (FlatTorus.orientation 2)
      (∅ : Set (FlatTorus 2)) :=
    ⟨⟨⟨T.contMDiff_toFun, T.contMDiff_invFun, FlatTorus.preserves_addDiffeo c⟩, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩, Set.image_empty _⟩
  refine ⟨⟨_, hT⟩, FlatTorus.addDiffeo_apply c,
    (isLift_zero_iff Surface.flatTorusClosedOriented.2 e _ _).2 ⟨rfl, ?_⟩⟩
  exact IsInducedAlong.of_homotopy (f' := 1)
    { toFun := fun q => p q.1 + q.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simpa using (FlatTorus.addDiffeo_apply c x).symm
      map_one_left := fun x => by simp } (isInducedAlong_one _)

/-- On a fat graph of the torus conjugation with the loop `a`, which acts on the closed torus as the
change of base point along `a`, lifts no diffeomorphism: it moves the element around the cilium. -/
theorem not_lift_conj {o : Manifold.Orientation (𝓡 2) (FlatTorus 2)}
    (e : FatGraph (standardPattern 1) o) (f : Surface.diffeoGroup o (∅ : Set (FlatTorus 2))) :
    ¬ IsLift 1 0 e f (MulAut.conj (FreeGroup.of (0 : Fin (2 * 1)))) := fun h => by
  have h' : MulAut.conj (FreeGroup.of (0 : Fin (2 * 1))) (boundaryWord 1) = boundaryWord 1 :=
    h.2.2.1.1
  revert h'
  decide

/-- Conjugation with the element around the cilium lifts the identity: the twist about the disc is
trivial on the closed torus.  The twist about the loop `a` does not lift it. -/
theorem isLift_one_torus (e : FatGraph (standardPattern 1) (FlatTorus.orientation 2)) :
    IsLift 1 0 e 1 (MulAut.conj (boundaryWord 1)) ∧ ¬ IsLift 1 0 e 1 (twistA (0 : Fin 1)) := by
  obtain ⟨P, hP0, hP⟩ := isLift_torus_iff e
  constructor
  · rw [← map_one Surface.flatSL, hP, Matrix.SpecialLinearGroup.coe_one, _root_.one_mul]
    refine ⟨by simp, Eq.trans (congrArg (P * ·) (Matrix.ext fun i j => ?_)) (_root_.mul_one P)⟩
    have key : ∀ (ψ : FreeGroup (Fin (2 * 1)) →* Multiplicative ℤ) w,
        ψ (MulAut.conj (boundaryWord 1) w) = ψ w := fun ψ w => by
      rw [MulAut.conj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv, mul_inv_cancel_comm]
    rw [Matrix.of_apply, key, FreeGroup.lift_apply_of, toAdd_ofAdd, Matrix.one_apply]
    simp only [eq_comm]
  · rw [← map_one Surface.flatSL, hP, Matrix.SpecialLinearGroup.coe_one, _root_.one_mul]
    rintro ⟨-, h⟩
    have h' := ((Matrix.isUnit_iff_isUnit_det P).2 hP0).mul_left_cancel
      (h.trans (_root_.mul_one P).symm)
    have h1 := congrFun (congrFun h' 0) 1
    rw [Matrix.of_apply, show FreeGroup.of (1 : Fin (2 * 1)) = handleB (0 : Fin 1) from rfl,
      (twistA_apply (0 : Fin 1) 0).2, if_pos rfl, _root_.map_mul] at h1
    simp [handleA, handleB] at h1

end Torus

section Punctures

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}
  {e : FatGraph (graphPattern g m) o} {f : Surface.diffeoGroup o (∅ : Set S)}
  {ρ : MulAut (FreeGroup (Fin (2 * g + m)))}

/-- A closed surface has no punctures: nothing lifts on the graph of a surface with some. -/
theorem isLift_closed [CompactSpace S] (h : IsLift g m e f ρ) : m = 0 :=
  (Surface.BasicSanity.compactSpace_iff_of_isOfType h.1).1 inferInstance

/-- The torus without a point carries the fat graph of the two loops, but is no closed torus:
nothing lifts to it. -/
theorem not_lift_puncturedTorus (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2)) :
    ∃ (U : TopologicalSpace.Opens (Manifold.FlatTorus 2))
      (e : FatGraph (graphPattern 1 0) (o.restrictOpens U)), ∀ f ρ, ¬ IsLift 1 0 e f ρ := by
  obtain ⟨U, e, x, hx, hc⟩ := FatGraphSanity.exists_fatGraph_puncture o
  refine ⟨U, e, fun f ρ h => hc ?_⟩
  have : CompactSpace U := h.1.compactSpace
  rw [connectedComponentIn_eq_image hx]
  have : CompactSpace ↥(Set.range e.toMap)ᶜ := isCompact_iff_compactSpace.1
    e.isFatGraphEmbedding.1.isOpen_range.isClosed_compl.isCompact
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- The plane is the sphere with one puncture.  On the fat graph of one annulus with the cilium in
the disc inside the lifts of every diffeomorphism are the trivial automorphism alone; with the
cilium in the disc round the puncture nothing lifts. -/
theorem isLift_plane :
    ∃ e e' : FatGraph (graphPattern 0 1) (Manifold.Orientation.euclidean 2),
      Set.range e.toMap = Metric.ball 0 3 \ Metric.closedBall 0 1 ∧
      Set.range e'.toMap = Metric.ball 0 3 \ Metric.closedBall 0 1 ∧
      closure (e.toMap '' cilium (graphPattern 0 1)) ⊆ Metric.ball 0 3 ∧
      ¬ closure (e'.toMap '' cilium (graphPattern 0 1)) ⊆ Metric.ball 0 3 ∧
      (∀ f ρ, IsLift 0 1 e f ρ ↔ ρ = 1) ∧ ∀ f ρ, ¬ IsLift 0 1 e' f ρ := by
  obtain ⟨e, e', hr, hr', hc, hc'⟩ := FurtherTheory.FatGraph.exists_annulus_cilium
  refine ⟨e, e', hr, hr', hc, hc', fun f ρ => ⟨fun hl => ?_, ?_⟩, fun f ρ hl => ?_⟩
  · exact Subgroup.mem_bot.1 (boundaryMod_sphere_one ▸ hl.2.2.1)
  · rintro rfl
    refine ⟨Surface.BasicSanity.isOfType_plane, fun x hx hx' => ?_, one_mem _,
      PathConnectedSpace.somePath _ _, fun a => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩
    rw [hr] at hx' ⊢
    refine FurtherTheory.FatGraph.Annulus.isCompact_component (not_lt.1 fun h => hx' ⟨hc hx, ?_⟩)
    exact fun h' => h.not_ge (mem_closedBall_zero_iff.1 h')
  · obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hc'
    have h3 : 3 ≤ ‖x‖ := not_lt.1 fun h => hx' (mem_ball_zero_iff.2 h)
    refine FurtherTheory.FatGraph.Annulus.not_isCompact_component h3
      (hr' ▸ hl.2.1 x hx fun h => hx' (hr' ▸ h).1)

/-- The plane without the origin is the sphere with two punctures.  On a fat graph the lifts of the
identity are the pure elements, and those of an inversion, which exchanges the punctures, are the
others. -/
theorem isLift_exchange : ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (e : FatGraph (graphPattern 0 2) ((Manifold.Orientation.euclidean 2).restrictOpens U))
    (f : Surface.diffeoGroup ((Manifold.Orientation.euclidean 2).restrictOpens U) (∅ : Set U)),
      (U : Set (EuclideanSpace ℝ (Fin 2))) = {0}ᶜ ∧
      (∀ v, ‖((f : U ≃ₜ U) v).1‖ = 3 / ‖v.1‖) ∧
      (∀ ρ, IsLift 0 2 e 1 ρ ↔ ρ ∈ boundaryMod 0 2 ∧ IsPureLift 0 2 ρ) ∧
      ∀ ρ, IsLift 0 2 e f ρ ↔ ρ ∈ boundaryMod 0 2 ∧ ¬ IsPureLift 0 2 ρ :=
  FurtherTheory.FatGraph.Pants.exists_isLift_exchange

end Punctures

section Sphere

/-- On the graph without loops of the sphere the trivial automorphism lifts every diffeomorphism. -/
theorem isLift_sphere
    {o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (e : FatGraph (graphPattern 0 0) o) (f : Surface.diffeoGroup o
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) : IsLift 0 0 e f 1 := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  have : IsEmpty (Fin (2 * 0 + 0)) := Fin.isEmpty
  refine ⟨Surface.BasicSanity.isOfType_sphere, isCiliumFilled_of_compact e, one_mem _,
    PathConnectedSpace.somePath _ _, fun a => ?_⟩
  rw [Subsingleton.elim a 1]
  simp only [_root_.map_one]

end Sphere

end

end DefectTQFT.AGS.MappingClassActionSanity
