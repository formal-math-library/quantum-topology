import Canon.AlgebraicGeometry.Group.Reductive.Coweight.Sanity
import Canon.NumberTheory.Automorphic.LGroup

/-!
# The L-groups of `U(2)` and of `U(1) × U(1)`

Let `ε : Γ → {±1}` be the character of a quadratic extension `E/F`, for `Γ` the Galois group of `F`.
The dual group of the unitary group `U(2)` of `E/F` is `GL₂(ℂ)`, an element `σ` with `ε σ = -1`
acting by `g ↦ g / det g`; that of `U(1) × U(1)` is `(ℂˣ)²`, such a `σ` acting by `t ↦ t⁻¹`. For the
trivial `ε` these are `GL₂` and its split torus.
-/

noncomputable section

open HopfAlgebra CategoryTheory
open ReductivePinningSanity ReductivePinningSanity.GL2 ReductiveCoweightSanity

namespace ComplementaryLemmas

/-- The homomorphism `{±1} → A` with `-1 ↦ τ`, for `τ² = 1`. -/
def signHom {A : Type*} [Group A] (τ : A) (hτ : τ * τ = 1) : ℤˣ →* A where
  toFun u := if u = 1 then 1 else τ
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hτ]

theorem signHom_neg_one {A : Type*} [Group A] (τ : A) (hτ : τ * τ = 1) :
    signHom τ hτ (-1) = τ := by
  simp [signHom]

/-- `(a, b) ↦ (-b, -a)`. -/
def oppositionEquiv : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) :=
  (LinearEquiv.prodComm ℤ ℤ ℤ).trans (LinearEquiv.neg ℤ)

/-- The automorphism `(a, b) ↦ (-b, -a)` of the root datum of `GL₂`, which fixes the roots. -/
def oppositionAut : gl2Datum.flip.Aut where
  weightMap := oppositionEquiv
  coweightMap := oppositionEquiv.dualMap
  indexEquiv := Equiv.refl Bool
  weight_coweight_transpose := rfl
  root_weightMap := by
    funext b
    cases b <;> simp [oppositionEquiv]
  coroot_coweightMap := by
    funext b
    refine LinearMap.ext fun v => ?_
    cases b <;> simp [oppositionEquiv, gl2Datum_root] <;> ring
  bijective_weightMap := oppositionEquiv.bijective
  bijective_coweightMap := oppositionEquiv.dualMap.bijective

theorem oppositionAut_mul_self : oppositionAut * oppositionAut = 1 := by
  refine RootPairing.Equiv.weightHom_injective _ (LinearEquiv.ext fun v => ?_)
  change oppositionEquiv (oppositionEquiv v) = v
  simp [oppositionEquiv]

/-- With the identity as identification of the root datum of `Ĝ` with the dual one, an automorphism
`e` of the root datum of `G` acts on `X^*(T̂)` by its map on cocharacters. -/
theorem idDual_trans {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
    (e : P.flip.Aut) :
    (RootPairing.Equiv.weightEquiv _ _ (RootPairing.Equiv.id P)).toAddEquiv.trans
      ((RootPairing.Equiv.coweightEquiv P.flip P.flip e).toAddEquiv.trans
        (RootPairing.Equiv.weightEquiv _ _ (RootPairing.Equiv.id P)).symm.toAddEquiv) =
      (RootPairing.Equiv.coweightEquiv P.flip P.flip e).toAddEquiv :=
  AddEquiv.ext fun _ => (LinearEquiv.symm_apply_eq
    (RootPairing.Equiv.weightEquiv _ _ (RootPairing.Equiv.id P))).2 rfl

/-- On the characters of the torus of `GL₂` the map is `χ ↦ -s(χ)`, `s` the simple reflection. -/
theorem coweightEquiv_oppositionAut :
    (RootPairing.Equiv.coweightEquiv gl2Datum.flip gl2Datum.flip oppositionAut).toAddEquiv =
      negReflGL2 :=
  AddEquiv.ext fun χ => LinearMap.ext fun v => by
    have h : ∀ a b : ℤ, χ (a, b) = a * χ (1, 0) + b * χ (0, 1) := fun a b => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      simp
    change χ (-v.2, -v.1) = -(χ v - χ (1, -1) * (v.1 - v.2))
    have hv : χ v = v.1 * χ (1, 0) + v.2 * χ (0, 1) := h v.1 v.2
    linear_combination h (-v.2) (-v.1) + hv - (v.1 - v.2) * h 1 (-1)

/-- `g ↦ g / det g` is an involution of `GL₂`. -/
theorem chevalleyAut_mul_self :
    (chevalleyAutGL2 (k := ℂ)) * chevalleyAutGL2 = 1 := by
  refine Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g => ?_)))
  exact AlgebraicGroup.Sanity.precompPoints_precompPoints _ pinnedChevalleyGL2_comp R g

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (ε : Γ →* ℤˣ)
  (hε : IsOpen (ε.ker : Set Γ))

/-- The action of the Galois group on the dual group `GL₂` of `U(2)`. -/
abbrev unitaryTwoAction : Γ →* Aut (convPointsFunctor ℂ (GL2 ℂ)) :=
  (signHom chevalleyAutGL2 chevalleyAut_mul_self).comp ε

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem unitaryTwoAction_of_eq_one {ε : Γ →* ℤˣ} {σ : Γ} (h : ε σ = 1) :
    unitaryTwoAction ε σ = 1 := by
  rw [MonoidHom.comp_apply, h, map_one]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem unitaryTwoAction_of_eq_neg_one {ε : Γ →* ℤˣ} {σ : Γ} (h : ε σ = -1) :
    unitaryTwoAction ε σ = chevalleyAutGL2 := by
  rw [MonoidHom.comp_apply, h, signHom_neg_one]

/-- The L-group datum of the unitary group `U(2)` of the quadratic extension with character `ε`. -/
abbrev unitaryTwo : RootPairing.LGroupDatum gl2Datum.flip
    ((signHom oppositionAut oppositionAut_mul_self).comp ε) where
  Hopf := GL2 ℂ
  dualGroup := gl2Split
  dualEquiv := RootPairing.Equiv.id gl2Datum
  pinning := gl2Pinning
  action := unitaryTwoAction ε
  isPinnedAut σ := by
    refine cast (congrArg (gl2Pinning.IsPinnedAut _) (idDual_trans gl2Datum _).symm) ?_
    rcases Int.units_eq_one_or (ε σ) with h | h
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, map_one, map_one]
      exact ⟨fun _ t => rfl, Equiv.refl _, fun _ _ _ => rfl⟩
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, signHom_neg_one, signHom_neg_one]
      convert isPinnedAut_chevalleyAutGL2 (k := ℂ)
      exact coweightEquiv_oppositionAut
  action_rootPoint σ i := by
    rcases Int.units_eq_one_or (ε σ) with h | h
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, map_one, map_one]
      exact ⟨i.2, fun _ _ => rfl⟩
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, signHom_neg_one, signHom_neg_one]
      refine ⟨i.2, fun R x => ?_⟩
      obtain ⟨π, hπ⟩ := (isPinnedAut_chevalleyAutGL2 (k := ℂ)).2
      rw [hπ i R x]
      exact congrArg (fun j => rootPoint (gl2Pinning.rootHom j) x) (Subtype.ext
        ((Finset.mem_singleton.1 (π i).2).trans (Finset.mem_singleton.1 i.2).symm))
  isOpen_ker := Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]) hε

/-- The root datum of a torus with the lattices of the torus of `GL₂`: there are no roots. -/
def torusDatum : RootDatum Empty XG (ℤ × ℤ) where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base. -/
def torusBase : torusDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- The torus `Spec ℂ[X]` of `GL₂` as a split reductive group. -/
def torusSplit : SplitReductiveGroup ℂ (AddMonoidAlgebra ℂ XG) Empty XG (ℤ × ℤ) where
  rootDatum := torusDatum
  torus := BialgHom.id ℂ _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, torusBase, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- The automorphism `-1` of the root datum of the torus. -/
def negAut : torusDatum.flip.Aut where
  weightMap := (LinearEquiv.neg ℤ : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ))
  coweightMap := (LinearEquiv.neg ℤ : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)).dualMap
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := rfl
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := (LinearEquiv.neg ℤ : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)).bijective
  bijective_coweightMap := (LinearEquiv.neg ℤ : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)).dualMap.bijective

theorem negAut_mul_self : negAut * negAut = 1 :=
  RootPairing.Equiv.weightHom_injective _ (LinearEquiv.ext fun v => neg_neg v)

/-- `-1` on the group algebra of the characters. -/
def negCharacters : AddMonoidAlgebra ℂ XG →ₐc[ℂ] AddMonoidAlgebra ℂ XG :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (-AddMonoidHom.id XG)

theorem negCharacters_comp : negCharacters.comp negCharacters = BialgHom.id ℂ _ := by
  rw [negCharacters, ← AddMonoidAlgebra.mapDomainBialgHom_comp,
    show (-AddMonoidHom.id XG).comp (-AddMonoidHom.id XG) = AddMonoidHom.id XG from
      AddMonoidHom.ext neg_neg, AddMonoidAlgebra.mapDomainBialgHom_id]

/-- The involution `t ↦ t⁻¹` of the torus. -/
def torusInv : Aut (convPointsFunctor ℂ (AddMonoidAlgebra ℂ XG)) :=
  AlgebraicGroup.Sanity.precompAut negCharacters negCharacters_comp

theorem torusInv_mul_self : torusInv * torusInv = 1 := by
  refine Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g => ?_)))
  exact AlgebraicGroup.Sanity.precompPoints_precompPoints _ negCharacters_comp R g

/-- The action of the Galois group on the dual group `(ℂˣ)²` of `U(1) × U(1)`. -/
abbrev unitaryOneSqAction : Γ →* Aut (convPointsFunctor ℂ (AddMonoidAlgebra ℂ XG)) :=
  (signHom torusInv torusInv_mul_self).comp ε

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem unitaryOneSqAction_of_eq_one {ε : Γ →* ℤˣ} {σ : Γ} (h : ε σ = 1) :
    unitaryOneSqAction ε σ = 1 := by
  rw [MonoidHom.comp_apply, h, map_one]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem unitaryOneSqAction_of_eq_neg_one {ε : Γ →* ℤˣ} {σ : Γ} (h : ε σ = -1) :
    unitaryOneSqAction ε σ = torusInv := by
  rw [MonoidHom.comp_apply, h, signHom_neg_one]

/-- The L-group datum of `U(1) × U(1)` for the quadratic extension with character `ε`. -/
abbrev unitaryOneSq : RootPairing.LGroupDatum torusDatum.flip
    ((signHom negAut negAut_mul_self).comp ε) where
  Hopf := AddMonoidAlgebra ℂ XG
  dualGroup := torusSplit
  dualEquiv := RootPairing.Equiv.id torusDatum
  pinning := ⟨torusBase, fun i => i.1.elim, fun i => i.1.elim⟩
  action := unitaryOneSqAction ε
  isPinnedAut σ := by
    refine cast (congrArg (SplitReductiveGroup.Pinning.IsPinnedAut _ _)
      (idDual_trans torusDatum _).symm) ?_
    rcases Int.units_eq_one_or (ε σ) with h | h
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, map_one, map_one]
      exact ⟨fun _ t => rfl, Equiv.refl _, fun _ _ _ => rfl⟩
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, signHom_neg_one, signHom_neg_one]
      refine ⟨fun R t => Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext
        (fun χ => ?_) (Subsingleton.elim _ _))), Equiv.refl _, fun i => i.1.elim⟩
      change AddMonoidAlgebra.lift ℂ R XG t (negCharacters (AddMonoidAlgebra.single χ 1)) =
        AddMonoidAlgebra.lift ℂ R XG _ (AddMonoidAlgebra.single χ 1)
      rw [negCharacters, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.lift_single,
        AddMonoidAlgebra.lift_single]
      refine congrArg (fun ψ : XG => (1 : ℂ) • t (Multiplicative.ofAdd ψ)) ?_
      exact LinearMap.ext fun v => (map_neg χ v).symm
  action_rootPoint σ i := i.1.elim
  isOpen_ker := Subgroup.isOpen_mono (fun σ hσ => by
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]) hε

end ComplementaryLemmas
