import Canon.Lemmas.DefectTQFT.FockRosly.Crossing
import Canon.Lemmas.FurtherTheory.FockRosly.LineEntries
import Canon.Lemmas.FurtherNotions.FockRosly.Twist
import Canon.FurtherNotions.RMatrixBraided
import Canon.QuantumGroup.HadicWeightRepBraiding.Sanity

/-!
# Tests for the braided category of representations of the h-adic quantum group

* `eq_rMatrixBraided`: no other braided structure has the values of the R-matrix.
* Values, for every Cartan datum: `braiding_tmul` and `braiding_F_tmul` on the highest weight
  vectors and on their images under the lowering operators, where a second term of the R-matrix
  enters; `exists_braiding_eq_flip_add`: at `ħ = 0` the braiding is the flip.
* `exists_isTwist`: the braiding has a twist, as in a ribbon category.
* A torus, `braiding_of_isEmpty`: without roots the braiding multiplies the flip by the power of `q`
  given by the form on the weights. For the line, `braiding_charRep`: a power of `q` itself.
* Locally finite representations, `existsUnique_desc`: they are the ind-completion of those of
  finite rank. `existsUnique_hadicRep`: they are a braided category, in one way that extends this
  braiding. Of infinite rank are the functions on a torus, `isInducedBraiding_character`. Not
  locally finite are the polynomials on which the line acts by multiplication,
  `not_isHadicRep_polynomialOp`.
* Quantum `sl₂`: the four values on the fundamental representation, the quadratic relation
  `fundBraiding_comp_self`, and `fundBraiding_comp_self_ne`: it is no symmetry.
-/

namespace FurtherNotions.RMatrixBraidedSanity

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep FurtherTheory FurtherTheory.FockRosly DefectTQFT.FockRosly

attribute [local instance] rMatrixBraided

noncomputable section

section General

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- A braided structure with the braidings of the R-matrix is this one. -/
theorem eq_rMatrixBraided {b : BraidedCategory (HadicWeightRep Λ B α)}
    (hb : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (b.braiding M N).hom) :
    b = rMatrixBraided Λ B α :=
  (existsUnique_braidedCategory Λ B α).unique hb (isRMatrixBraiding_braiding Λ B α)

variable {M N : HadicWeightRep Λ B α} {l m : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M}

/-- On a vector `v` of weight `l` that the `E i` kill, only the Cartan part of the R-matrix acts. -/
theorem braiding_tmul (hv : v ∈ weightSpace M.H l) (hE : ∀ i, M.E i v = 0)
    (hw : w ∈ weightSpace N.H m) :
    (β_ M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) :=
  (isRMatrixBraiding_braiding Λ B α M N).1 l m v w hv hE hw

/-- On `F i v` the term `(q_i - q_i⁻¹) E i ⊗ F i` of the R-matrix enters. -/
theorem braiding_F_tmul (i : ι) (hv : v ∈ weightSpace M.H l) (hE : ∀ j, M.E j v = 0)
    (hw : w ∈ weightSpace N.H m) :
    (β_ M N).hom.hom (M.F i v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing B (l - α i) m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] M.F i v) +
        (((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) - (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧)) *
          (hadicPow (pairing B l (m - α i)) : ℂ⟦X⟧)) • (N.F i w ⊗ₜ[ℂ⟦X⟧] v) :=
  (isRMatrixBraiding_braiding Λ B α M N).apply_F_tmul i hv hE hw

/-- At `ħ = 0` the braiding is the flip. -/
theorem exists_braiding_eq_flip_add (v : M.M) (w : N.M) :
    ∃ z : N.M ⊗[ℂ⟦X⟧] M.M,
      (β_ M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) = w ⊗ₜ[ℂ⟦X⟧] v + (X : ℂ⟦X⟧) • z :=
  (mem_varSubmodule.1 (crossingOp_sub_mem (isRMatrixBraiding_braiding Λ B α M N) (w ⊗ₜ v))).imp
    fun _ hz => eq_add_of_sub_eq' hz.symm

variable (Λ B α) in
/-- The braiding has a twist. -/
theorem exists_isTwist :
    ∃ θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α), TensorCat.IsTwist θ :=
  FurtherNotions.exists_isTwist Λ B α

/-- **The quantum group of a torus**: without roots the braiding only sees the weights. -/
theorem braiding_of_isEmpty [IsEmpty ι] (hv : v ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) :
    (β_ M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) :=
  braiding_tmul hv isEmptyElim hw

/-- The braiding of the representation of the line of weight `1` with itself is the number `q ^ k`,
for the form with the value `k` at this weight. -/
theorem braiding_charRep (k : ℂ) (z : (charRep k ⊗ charRep k).M) :
    (β_ (charRep k) (charRep k)).hom.hom z = (hadicPow k : ℂ⟦X⟧) • z := by
  have hv (v : (charRep k).M) : v ∈ weightSpace (charRep k).H LinearMap.id :=
    mem_weightSpace.2 fun _ => rfl
  have hc (v w : ℂ⟦X⟧) : w ⊗ₜ[ℂ⟦X⟧] v = v ⊗ₜ[ℂ⟦X⟧] w :=
    (TensorProduct.lid ℂ⟦X⟧ ℂ⟦X⟧).injective (mul_comm w v)
  have h : (β_ (charRep k) (charRep k)).hom.hom = (hadicPow k : ℂ⟦X⟧) • LinearMap.id := by
    refine TensorProduct.ext' fun v w => (braiding_of_isEmpty (hv v) (hv w)).trans ?_
    rw [pairing_line]
    simp only [LinearMap.id_apply, mul_one]
    exact congrArg _ (hc v w)
  exact LinearMap.congr_fun h z

end General

section LocallyFinite

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **The ind-completion**: a locally finite representation is the colimit of the representations of
finite rank over it. -/
theorem existsUnique_desc (M N : HadicRep Λ B α)
    (φ : ∀ W : HadicWeightRep Λ B α, (HadicRep.ofRep W ⟶ M) → (HadicRep.ofRep W ⟶ N))
    (hφ : ∀ (W W' : HadicWeightRep Λ B α) (h : HadicRep.ofRep W ⟶ HadicRep.ofRep W')
      (f : HadicRep.ofRep W' ⟶ M), φ W (h ≫ f) = h ≫ φ W' f) :
    ∃! g : M ⟶ N, ∀ W f, f ≫ g = φ W f := by
  classical
  let Φ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M.M) : W.M →ₗ[ℂ⟦X⟧] N.M :=
    if h : IsEquivariant M.op W f then (φ W ⟨f, h⟩).hom else 0
  have hΦ {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M.M} (h : IsEquivariant M.op W f) :
      Φ W f = (φ W ⟨f, h⟩).hom := dif_pos h
  obtain ⟨T, hT⟩ := M.isHadicRep.exists_desc Φ fun W W' g f hf w => by
    have hg : IsEquivariant (generatorOp W') W g.hom :=
      IsEquivariant.comp (f := LinearMap.id) (fun _ => rfl) g
    exact (congrArg (· w) ((hΦ (hf.comp g)).trans
      (congrArg HadicRep.Hom.hom (hφ W W' ⟨g.hom, hg⟩ ⟨f, hf⟩)))).trans
        (congrArg (· (g.hom w)) (hΦ hf).symm)
  have h {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M.M} (hf : IsEquivariant M.op W f) (w : W.M) :
      T (f w) = (φ W ⟨f, hf⟩).hom w :=
    (hT W f hf w).trans (congrArg (· w) (hΦ hf))
  refine ⟨⟨T, fun g => M.isHadicRep.hom_ext fun W f hf w => ?_⟩,
    fun W f => HadicRep.Hom.ext (LinearMap.ext (h f.comm)),
    fun g hg => HadicRep.Hom.ext (M.isHadicRep.hom_ext fun W f hf w => ?_)⟩
  · exact (congrArg T (hf.apply g w)).symm.trans ((h hf _).trans
      ((LinearMap.congr_fun ((φ W ⟨f, hf⟩).comm g) w).trans (congrArg (N.op g) (h hf w)).symm))
  · exact (congrArg (fun f => f.hom w) (hg W ⟨f, hf⟩)).trans (h hf w).symm

variable (Λ B α) in
/-- **The braided category of locally finite representations**: exactly one braided structure on it
is this one on the representations of finite rank. -/
theorem existsUnique_hadicRep : ∃! c : BraidedCategory (HadicRep Λ B α),
    ∀ M N : HadicWeightRep Λ B α,
      (c.braiding (.ofRep M) (.ofRep N)).hom.hom = (β_ M N).hom.hom :=
  ⟨HadicRep.braidedCategory, HadicRep.braiding_ofRep, fun _ h => HadicRep.braidedCategory_ext
    fun M N => (h M N).trans (HadicRep.braiding_ofRep M N).symm⟩

/-- On representations of finite rank the induced braiding is the given one. -/
theorem isInducedBraiding_generatorOp {M N : HadicWeightRep Λ B α}
    {σ : M.M ⊗[ℂ⟦X⟧] N.M ≃ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M}
    (hσ : IsInducedBraiding (generatorOp M) (generatorOp N) (rMatrixBraided Λ B α) σ) :
    σ.toLinearMap = (β_ M N).hom.hom :=
  TensorProduct.ext' fun x y => (hσ M N .id .id (fun _ => rfl) (fun _ => rfl) (x ⊗ₜ y)).trans
    (LinearMap.congr_fun TensorProduct.map_id ((β_ M N).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y)))

/-- Its braidings are the induced ones. -/
theorem isInducedBraiding_hadicRep (M N : HadicRep Λ B α) : IsInducedBraiding M.op N.op
    (rMatrixBraided Λ B α) (LinearEquiv.ofLinearMap (β_ M N).hom.hom (β_ M N).inv.hom
      (congrArg HadicRep.Hom.hom (β_ M N).inv_hom_id)
        (congrArg HadicRep.Hom.hom (β_ M N).hom_inv_id)) :=
  fun _ _ _ _ hu hv z => HadicRep.swap_map hu hv z

end LocallyFinite

section Torus

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [IsEmpty ι]
  (Λ : AddSubgroup (Module.Dual ℂ 𝔥))

/-- The functions on a torus, with a basis of characters, as a representation of its quantum group:
the character `l` has weight `l`. -/
def torusOp : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ (Λ →₀ ℂ⟦X⟧) :=
  Sum.elim (fun x => Finsupp.lsum ℂ⟦X⟧ fun l : Λ =>
    (C (l.1 x) : ℂ⟦X⟧) • (Finsupp.lsingle l : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] Λ →₀ ℂ⟦X⟧)) isEmptyElim

theorem torusOp_single (x : 𝔥) (l : Λ) (r : ℂ⟦X⟧) :
    torusOp (ι := ι) Λ (.inl x) (Finsupp.single l r) = (C (l.1 x) : ℂ⟦X⟧) • Finsupp.single l r := by
  simp [torusOp]

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [DecidableEq ι]
  [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

theorem isEquivariant_lsingle (l : Λ) : IsEquivariant (torusOp Λ)
    (QuantumGroup.HadicWeightRep.charRep l.1 l.2 isEmptyElim : HadicWeightRep Λ B α)
    (Finsupp.lsingle l : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] Λ →₀ ℂ⟦X⟧) := by
  rintro (x | i | i)
  · exact LinearMap.ext fun r => (map_smul (Finsupp.lsingle l) (C (l.1 x)) r).trans
      (torusOp_single (ι := ι) Λ x l r).symm
  · exact isEmptyElim i
  · exact isEmptyElim i

/-- The functions on a torus are locally finite, and of infinite rank if there are infinitely many
characters. -/
theorem isHadicRep_torusOp : IsHadicRep Λ B α (torusOp Λ) ∧
    (Infinite Λ → ¬ Module.Finite ℂ⟦X⟧ (Λ →₀ ℂ⟦X⟧)) := by
  refine ⟨top_le_iff.1 (Finsupp.iSup_lsingle_range.ge.trans (iSup_le fun l =>
    le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le (isEquivariant_lsingle Λ B α l) le_rfl)))),
    fun _ => ?_⟩
  rw [Module.finite_finsupp_self_iff]
  exact fun h => h.elim (fun h => not_subsingleton _ h) fun h => not_finite Λ

/-- The braiding of the functions on a torus flips the characters `l` and `m` and multiplies them by
`q ^ (l, m)`. -/
theorem isInducedBraiding_character (σ : (Λ →₀ ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Λ →₀ ℂ⟦X⟧) ≃ₗ[ℂ⟦X⟧]
      (Λ →₀ ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Λ →₀ ℂ⟦X⟧))
    (hσ : IsInducedBraiding (torusOp Λ) (torusOp Λ) (rMatrixBraided Λ B α) σ) (l m : Λ) :
    σ (Finsupp.single l 1 ⊗ₜ Finsupp.single m 1) =
      (hadicPow (pairing B l.1 m.1) : ℂ⟦X⟧) • (Finsupp.single m 1 ⊗ₜ Finsupp.single l 1) := by
  let W (l : Λ) : HadicWeightRep Λ B α := QuantumGroup.HadicWeightRep.charRep l.1 l.2 isEmptyElim
  let v (l : Λ) : (W l).M := (1 : ℂ⟦X⟧)
  have hv (l : Λ) : v l ∈ weightSpace (W l).H l.1 := mem_weightSpace.2 fun _ => rfl
  refine (hσ (W l) (W m) _ _ (isEquivariant_lsingle Λ B α l) (isEquivariant_lsingle Λ B α m)
    (v l ⊗ₜ v m)).trans ?_
  exact (congrArg _ (braiding_of_isEmpty (hv l) (hv m))).trans (map_smul _ _ _)

end Torus

section Line

/-- The line acting on polynomials, by multiplication with multiples of the variable. -/
def polynomialOp : ℂ ⊕ Empty ⊕ Empty → Module.End ℂ⟦X⟧ (Polynomial ℂ⟦X⟧) :=
  Sum.elim (fun x => LinearMap.mulLeft ℂ⟦X⟧ (Polynomial.C (C x) * Polynomial.X)) isEmptyElim

/-- This representation is not locally finite. -/
theorem not_isHadicRep_polynomialOp (k : ℂ) :
    ¬ IsHadicRep ⊤ (lineForm k) (fun i : Empty => i.elim) polynomialOp := fun h => by
  obtain ⟨W, f, w, hf, hw⟩ := h.exists_apply_eq 1
  have h₀ : f = 0 := ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => by
    have h₁ : polynomialOp (.inl 1) (f v) = f (W.H 1 v) := (hf.apply (.inl 1) v).symm
    rw [mem_weightSpace.1 hv, map_smul, Polynomial.smul_eq_C_mul] at h₁
    refine (mul_eq_zero.1 ?_).resolve_left (Polynomial.X_sub_C_ne_zero (C (l 1) : ℂ⟦X⟧))
    rw [sub_mul, ← h₁, sub_eq_zero]
    simp [polynomialOp]
  rw [h₀, LinearMap.zero_apply] at hw
  exact zero_ne_one hw

end Line

section Sl2

/-- The braiding of the fundamental representation of quantum `sl₂` with itself. -/
def fundBraiding : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund :=
  (β_ sl2Fund sl2Fund).hom

theorem isRMatrixBraiding_fundBraiding : IsRMatrixBraiding fundBraiding :=
  isRMatrixBraiding_braiding _ _ _ sl2Fund sl2Fund

/-- The highest weight vector. -/
def plus : sl2Fund.M := (![1, 0] : Fin 2 → ℂ⟦X⟧)

/-- The lowest weight vector. -/
def minus : sl2Fund.M := (![0, 1] : Fin 2 → ℂ⟦X⟧)

theorem fundBraiding_plus_plus : fundBraiding.hom (plus ⊗ₜ[ℂ⟦X⟧] plus) =
    (hadicPow (1 / 2) : ℂ⟦X⟧) • (plus ⊗ₜ[ℂ⟦X⟧] plus) :=
  isRMatrixBraiding_fundBraiding.apply_plus_tmul_plus

theorem fundBraiding_plus_minus : fundBraiding.hom (plus ⊗ₜ[ℂ⟦X⟧] minus) =
    (hadicPow (-(1 / 2)) : ℂ⟦X⟧) • (minus ⊗ₜ[ℂ⟦X⟧] plus) :=
  isRMatrixBraiding_fundBraiding.apply_plus_tmul_minus

theorem fundBraiding_minus_plus : fundBraiding.hom (minus ⊗ₜ[ℂ⟦X⟧] plus) =
    (hadicPow (-(1 / 2)) : ℂ⟦X⟧) • (plus ⊗ₜ[ℂ⟦X⟧] minus +
      ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (minus ⊗ₜ[ℂ⟦X⟧] plus)) :=
  isRMatrixBraiding_fundBraiding.apply_minus_tmul_plus

theorem fundBraiding_minus_minus : fundBraiding.hom (minus ⊗ₜ[ℂ⟦X⟧] minus) =
    (hadicPow (1 / 2) : ℂ⟦X⟧) • (minus ⊗ₜ[ℂ⟦X⟧] minus) :=
  isRMatrixBraiding_fundBraiding.apply_minus_tmul_minus

/-- **The Hecke relation** of quantum `sl₂`. -/
theorem fundBraiding_comp_self : fundBraiding ≫ fundBraiding =
    ((hadicPow (1 / 2) : ℂ⟦X⟧) - (hadicPow (-(3 / 2)) : ℂ⟦X⟧)) • fundBraiding +
      (hadicPow (-1) : ℂ⟦X⟧) • 𝟙 (sl2Fund ⊗ sl2Fund) :=
  isRMatrixBraiding_fundBraiding.comp_self_sl2Fund

/-- The braiding is no symmetry. -/
theorem fundBraiding_comp_self_ne : fundBraiding ≫ fundBraiding ≠ 𝟙 (sl2Fund ⊗ sl2Fund) :=
  isRMatrixBraiding_fundBraiding.comp_self_ne_id_sl2Fund

end Sl2

end

end FurtherNotions.RMatrixBraidedSanity
