import Canon.Lemmas.ClassicalLanglands.SquareRoot.RegularCoinvariants
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Descent along an affine torsor

Let `Spec B → Spec A` be a torsor under the affine group of the Hopf algebra `H`: an algebra
coaction `ρ` of `H` on `B` over `A` whose shear map `B ⊗[A] B → B ⊗ H` is bijective, with `B`
flat over `A`. For a comodule `V` the equivariant elements of `B ⊗ V` are an `A`-module whose
base change to `B` is `B ⊗ V`. In particular, when `B` is faithfully flat over `A`, an exact
sequence of comodules gives an exact sequence of associated modules.
-/

noncomputable section

open TensorProduct Coalgebra

namespace RightComodule

/-- A tensor product with a tensor product of groups is a group. -/
local instance (priority := high) {k B V H : Type*} [CommRing k] [CommRing H] [Algebra k H]
    [CommRing B] [Algebra k B] [AddCommGroup V] [Module k V] :
    AddCommGroup (B ⊗[k] (V ⊗[k] H)) :=
  TensorProduct.addCommGroup

/-- The codomain of the diagonal coaction on `H ⊗ V` is a group. -/
local instance (priority := high) {k H V : Type*} [CommRing k] [CommRing H] [Algebra k H]
    [AddCommGroup V] [Module k V] : AddCommGroup ((H ⊗[k] V) ⊗[k] H) :=
  TensorProduct.addCommGroup

/-- The equivariant elements form a group. -/
local instance (priority := high) {k A B V : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra A B] [Algebra k B] [AddCommGroup V] [Module k V] [SMulCommClass k A B]
    (N : Submodule A (B ⊗[k] V)) : AddCommGroup N :=
  Submodule.addCommGroup N

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B] {V : Type*} [AddCommGroup V] [Module k V] (δ : RightComodule k H V)
  (ρ : B →ₐ[A] B ⊗[k] H)

/-- The two products that make `(b ⊗ h) ⊗ (v ⊗ h')` into `b ⊗ (v ⊗ h h')`. -/
def diagonalProduct (k H B V : Type*) [CommRing k] [CommRing H] [Algebra k H] [CommRing B]
    [Algebra k B] [AddCommGroup V] [Module k V] :
    H ⊗[k] (V ⊗[k] H) →ₗ[k] V ⊗[k] H :=
  (LinearMap.mul' k H).lTensor V ∘ₗ (TensorProduct.leftComm k H V H).toLinearMap

/-- The diagonal coaction on `B ⊗ V`, less the trivial one. -/
def torsorDefect : B ⊗[k] V →ₗ[A] B ⊗[k] (V ⊗[k] H) :=
  AlgebraTensorModule.lTensor A B (diagonalProduct k H B V) ∘ₗ
      (AlgebraTensorModule.assoc k k A B H (V ⊗[k] H)).toLinearMap ∘ₗ
        AlgebraTensorModule.map ρ.toLinearMap δ.coact -
    AlgebraTensorModule.lTensor A B ((TensorProduct.mk k V H).flip 1)

/-- The equivariant elements of `B ⊗ V`: the sections of the bundle associated to the torsor
`Spec B` and the comodule `V`. -/
def equivariantElements : Submodule A (B ⊗[k] V) :=
  LinearMap.ker (δ.torsorDefect ρ)

/-- The shear map `b ⊗ b' ↦ (b ⊗ 1) ρ b'`. -/
def shearMap : B ⊗[A] B →ₐ[B] B ⊗[k] H :=
  Algebra.TensorProduct.lift (Algebra.ofId B (B ⊗[k] H)) ρ fun _ _ ↦ Commute.all _ _

/-- The shear map with coefficients in `W`. -/
def shearWith (W : Type*) [AddCommMonoid W] [Module k W] :
    B ⊗[A] (B ⊗[k] W) →ₗ[B] B ⊗[k] (H ⊗[k] W) :=
  (AlgebraTensorModule.assoc k k B B H W).toLinearMap ∘ₗ
    AlgebraTensorModule.map (shearMap ρ).toLinearMap LinearMap.id ∘ₗ
      (AlgebraTensorModule.assoc k A B B B W).symm.toLinearMap

/-- The shear map with coefficients is bijective when the shear map is. -/
theorem bijective_shearWith (hsh : Function.Bijective (shearMap ρ)) (W : Type*) [AddCommMonoid W]
    [Module k W] : Function.Bijective (shearWith ρ W) := by
  let e := LinearEquiv.ofBijective (shearMap ρ).toLinearMap hsh
  have h : shearWith ρ W = ((AlgebraTensorModule.assoc k A B B B W).symm ≪≫ₗ
      AlgebraTensorModule.congr e (LinearEquiv.refl k W) ≪≫ₗ
        AlgebraTensorModule.assoc k k B B H W).toLinearMap := rfl
  rw [h]
  exact LinearEquiv.bijective _

/-- The shear map with coefficients on a pure tensor. -/
theorem shearWith_tmul (W : Type*) [AddCommMonoid W] [Module k W] (b b' : B) (w : W) :
    shearWith ρ W (b ⊗ₜ (b' ⊗ₜ w)) =
      (AlgebraTensorModule.assoc k k B B H W) ((b • ρ b') ⊗ₜ w) := by
  simp [shearWith, shearMap, Algebra.smul_def]

variable (hassoc : ∀ b, TensorProduct.assoc k B H H
    ((ρ.restrictScalars k).toLinearMap.rTensor H (ρ b)) =
      (comul (R := k) (A := H)).lTensor B (ρ b))
  (hcounit : ∀ b, TensorProduct.rid k B ((counit (R := k) (A := H)).lTensor B (ρ b)) = b)

include hassoc in
/-- The shear turns the base change of the defect into the defect of `H ⊗ V`. -/
theorem shearWith_torsorDefect (x : B ⊗[A] (B ⊗[k] V)) :
    shearWith ρ (V ⊗[k] H) ((δ.torsorDefect ρ).lTensor B x) =
      ((TensorProduct.assoc k H V H).toLinearMap ∘ₗ δ.diagonalDefect).lTensor B
        (shearWith ρ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul b' v =>
      -- `P c y` is `(h ⊗ h') ⊗ (u ⊗ l) ↦ h ⊗ (u ⊗ h' l)` at `y ⊗ c`
      let P : V ⊗[k] H → H ⊗[k] H →ₗ[k] H ⊗[k] (V ⊗[k] H) := fun c ↦
        (diagonalProduct k H B V).lTensor H ∘ₗ
          (TensorProduct.assoc k H H (V ⊗[k] H)).toLinearMap ∘ₗ
            (TensorProduct.mk k (H ⊗[k] H) (V ⊗[k] H)).flip c
      have hleft : ∀ (z : B ⊗[k] H) (c : V ⊗[k] H),
          shearWith ρ (V ⊗[k] H) (b ⊗ₜ (AlgebraTensorModule.lTensor A B (diagonalProduct k H B V)
              (AlgebraTensorModule.assoc k k A B H (V ⊗[k] H) (z ⊗ₜ c)))) =
            b • (P c).lTensor B (TensorProduct.assoc k B H H
              ((ρ.restrictScalars k).toLinearMap.rTensor H z)) := fun z c ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [add_tmul, map_add, tmul_add, smul_add, hp, hq]
        | tmul p h =>
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply, AlgebraTensorModule.assoc_tmul,
            AlgebraTensorModule.lTensor_tmul]
          rw [shearWith_tmul]
          generalize ρ p = r
          induction r using TensorProduct.induction_on with
          | zero => simp
          | add r r' hr hr' => simp only [smul_add, add_tmul, map_add, hr, hr']
          | tmul q g => simp [P, TensorProduct.smul_tmul']
      have hright : ∀ z : B ⊗[k] H,
          ((TensorProduct.assoc k H V H).toLinearMap ∘ₗ δ.diagonalDefect).lTensor B
              (AlgebraTensorModule.assoc k k B B H V ((b • z) ⊗ₜ v)) =
            b • (P (δ.coact v)).lTensor B ((comul (R := k) (A := H)).lTensor B z) -
              AlgebraTensorModule.assoc k k B B H (V ⊗[k] H) ((b • z) ⊗ₜ (v ⊗ₜ 1)) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [smul_add, add_tmul, map_add, hp, hq]; abel
        | tmul p h =>
          simp only [TensorProduct.smul_tmul', AlgebraTensorModule.assoc_tmul,
            LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, diagonalDefect,
            LinearMap.sub_apply, map_sub, tmul_sub, TensorProduct.map_tmul,
            LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.assoc_tmul, P]
          congr 1
          generalize δ.coact v = c
          generalize comul (R := k) h = d
          induction d using TensorProduct.induction_on with
          | zero => simp
          | add d d' hd hd' => simp only [add_tmul, map_add, tmul_add, hd, hd']
          | tmul g g' =>
            induction c using TensorProduct.induction_on with
            | zero => simp
            | add c c' hc hc' => simp only [tmul_add, map_add, hc, hc']
            | tmul u l => simp [diagonalProduct]
      rw [LinearMap.lTensor_tmul, shearWith_tmul, hright, ← hassoc, ← hleft, torsorDefect,
        LinearMap.sub_apply, tmul_sub, map_sub]
      congr 1
      simp [shearWith_tmul]

include hcounit in
/-- The counit undoes the shear: what is left is multiplication. -/
theorem counit_shearWith (x : B ⊗[A] (B ⊗[k] V)) :
    ((TensorProduct.lid k V).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor V).lTensor B
        (shearWith ρ V x) =
      (LinearMap.id : B ⊗[k] V →ₗ[A] B ⊗[k] V).liftBaseChange B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul b' v =>
      rw [shearWith_tmul, LinearMap.liftBaseChange_tmul, LinearMap.id_apply, TensorProduct.smul_tmul']
      conv_rhs => rw [← hcounit b']
      induction ρ b' using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, smul_add, add_tmul, hp, hq]
      | tmul p h => simp [TensorProduct.smul_tmul']

include hassoc hcounit in
/-- The base change to `B` of the equivariant elements of `B ⊗ V` is `B ⊗ V`. -/
theorem bijective_liftBaseChange_equivariantElements [Module.Flat A B] [Module.Flat k B]
    (hsh : Function.Bijective (shearMap ρ)) :
    Function.Bijective ((δ.equivariantElements ρ).subtype.liftBaseChange B) := by
  set L := (δ.equivariantElements ρ).subtype.lTensor B
  have hL : Function.Injective L :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
  have hker : Function.Exact L ((δ.torsorDefect ρ).lTensor B) :=
    Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map _)
  have hdiag : Function.Exact δ.invariantSection
      ((TensorProduct.assoc k H V H).toLinearMap ∘ₗ δ.diagonalDefect) := by
    intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact δ.exact_invariantSection_diagonalDefect y
  have hdiag' := Module.Flat.lTensor_exact (M := B) hdiag
  have hμ : ∀ z, (δ.equivariantElements ρ).subtype.liftBaseChange B z =
      ((TensorProduct.lid k V).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor V).lTensor B
        (shearWith ρ V (L z)) := fun z ↦ by
    rw [counit_shearWith ρ hcounit]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b m => simp [L]
  have hsec : ∀ w, ((TensorProduct.lid k V).toLinearMap ∘ₗ
      (counit (R := k) (A := H)).rTensor V).lTensor B (δ.invariantSection.lTensor B w) = w :=
    fun w ↦ by
      rw [← LinearMap.lTensor_comp_apply]
      convert LinearMap.lTensor_id_apply B V w
      exact LinearMap.ext δ.counit_invariantSection
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (hdiag' (shearWith ρ V (L z))).1 (by
      rw [← shearWith_torsorDefect δ ρ hassoc, hker.apply_apply_eq_zero, map_zero])
    have : w = 0 := by rw [← hsec w, hw, ← hμ, hz]
    refine hL ((bijective_shearWith ρ hsh V).1 ?_)
    rw [← hw, this, map_zero, map_zero, map_zero]
  · obtain ⟨x, hx⟩ := (bijective_shearWith ρ hsh V).2 (δ.invariantSection.lTensor B w)
    obtain ⟨z, hz⟩ := (hker x).1 ((bijective_shearWith ρ hsh _).1 (by
      rw [shearWith_torsorDefect δ ρ hassoc, hx, map_zero, hdiag'.apply_apply_eq_zero]))
    exact ⟨z, by rw [hμ, hz, hx, hsec]⟩

section Exact

variable {V' V'' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup V''] [Module k V'']
  {δ' : RightComodule k H V'} {δ'' : RightComodule k H V''}

/-- An equivariant map sends equivariant elements to equivariant elements. -/
theorem map_mem_equivariantElements {f : V →ₗ[k] V'}
    (hf : f.rTensor H ∘ₗ δ.coact = δ'.coact ∘ₗ f) {x : B ⊗[k] V}
    (hx : x ∈ δ.equivariantElements ρ) :
    AlgebraTensorModule.lTensor A B f x ∈ δ'.equivariantElements ρ := by
  have h : ∀ y, δ'.torsorDefect ρ (AlgebraTensorModule.lTensor A B f y) =
      (f.rTensor H).lTensor B (δ.torsorDefect ρ y) := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul b v =>
      have hv := LinearMap.congr_fun hf v
      simp only [LinearMap.comp_apply] at hv
      simp only [torsorDefect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearEquiv.coe_coe, AlgebraTensorModule.lTensor_tmul, AlgebraTensorModule.map_tmul,
        ← hv]
      congr 1
      generalize ρ.toLinearMap b = z
      generalize δ.coact v = c
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
      | tmul p h =>
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c c' hc hc' => simp only [tmul_add, map_add, hc, hc']
        | tmul u l => simp [diagonalProduct]
  rw [equivariantElements, LinearMap.mem_ker] at hx ⊢
  rw [h, hx, map_zero]

include hassoc hcounit in
/-- Over a faithfully flat torsor, an exact sequence of comodules gives an exact sequence of
modules of equivariant elements. -/
theorem exact_equivariantElements [Module.FaithfullyFlat A B] [Module.Flat k B]
    (hsh : Function.Bijective (shearMap ρ)) {f : V' →ₗ[k] V} {g : V →ₗ[k] V''}
    (hf : f.rTensor H ∘ₗ δ'.coact = δ.coact ∘ₗ f) (hg : g.rTensor H ∘ₗ δ.coact = δ''.coact ∘ₗ g)
    (hfg : Function.Exact f g) :
    Function.Exact
      ((AlgebraTensorModule.lTensor A B f).restrict fun _ ↦ δ'.map_mem_equivariantElements ρ hf)
      ((AlgebraTensorModule.lTensor A B g).restrict fun _ ↦ δ.map_mem_equivariantElements ρ hg) := by
  set l₁₂ := (AlgebraTensorModule.lTensor A B f).restrict
    fun _ ↦ δ'.map_mem_equivariantElements ρ (δ' := δ) hf
  set l₂₃ := (AlgebraTensorModule.lTensor A B g).restrict
    fun _ ↦ δ.map_mem_equivariantElements ρ (δ' := δ'') hg
  refine (Module.FaithfullyFlat.lTensor_exact_iff_exact A B l₁₂ l₂₃).1 ?_
  have he : Function.Exact (AlgebraTensorModule.lTensor A B f)
      (AlgebraTensorModule.lTensor A B g) := Module.Flat.lTensor_exact (M := B) hfg
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    (((δ'.equivariantElements ρ).subtype.liftBaseChange B).restrictScalars A)
    (((δ.equivariantElements ρ).subtype.liftBaseChange B).restrictScalars A)
    (((δ''.equivariantElements ρ).subtype.liftBaseChange B).restrictScalars A) ?_ ?_
    (δ'.bijective_liftBaseChange_equivariantElements ρ hassoc hcounit hsh).2
    (δ.bijective_liftBaseChange_equivariantElements ρ hassoc hcounit hsh)
    (δ''.bijective_liftBaseChange_equivariantElements ρ hassoc hcounit hsh).1).2 he
  · refine TensorProduct.ext' fun b m ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul, Submodule.coe_subtype]
    exact (AlgebraTensorModule.lTensor B B f).map_smul b (m : B ⊗[k] V')
  · refine TensorProduct.ext' fun b m ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul, Submodule.coe_subtype]
    exact (AlgebraTensorModule.lTensor B B g).map_smul b (m : B ⊗[k] V)

end Exact

end RightComodule
