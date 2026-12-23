import Canon.AlgebraicGeometry.Group.Reductive.WeylGroup
import Canon.NT.Witnesses.NumberTheory.Automorphic.LGroup
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.WeylGroupExample

/-- `GL_2` over `ℚ` as a group functor (test object). -/
abbrev GL2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (GL (Fin 2) R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (f.hom : _ →+* _))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

/-- `t ↦ diag(t₀, t₁)` (test object). -/
def diagHom (R : Type) [CommRing R] : (Fin 2 → Rˣ) →* GL (Fin 2) R where
  toFun t := ⟨Matrix.diagonal fun i => (t i : R), Matrix.diagonal fun i => ((t i)⁻¹ : Rˣ),
    by simp, by simp⟩
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

/-- The diagonal torus `𝔾_m^2 → GL_2` (test object). -/
def diagTorus : splitTorus ℚ 2 ⟶ GL2 where
  app R := GrpCat.ofHom (diagHom R)
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun t => Matrix.GeneralLinearGroup.ext
    fun i j => by
      change Matrix.diagonal (fun k => ((Units.map (f.hom : R →* S) (t k) : Sˣ) : S)) i j =
        f.hom (Matrix.diagonal (fun k => (t k : R)) i j)
      by_cases h : i = j <;> simp [h])

/-- The coordinate character `t ↦ t_i` of `𝔾_m^2` (test object). -/
def coordChar (i : Fin 2) : characterGroup (splitTorus ℚ 2) :=
  ⟨fun R => Pi.evalMonoidHom (fun _ => Rˣ) i, fun _ _ _ _ => rfl⟩

/-- The root `e₀ - e₁ : t ↦ t₀ t₁⁻¹` (test object). -/
def alphaChar : characterGroup (splitTorus ℚ 2) := coordChar 0 * (coordChar 1)⁻¹

/-- `1 + ε E₀₁ ∈ GL_2(R[ε])` (test object). -/
def nilp (R : Type) [CommRing R] : GL (Fin 2) (DualNumber R) :=
  ⟨!![1, DualNumber.eps; 0, 1], !![1, -DualNumber.eps; 0, 1],
    by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The permutation matrix `w = !![0, 1; 1, 0]` (test object). -/
def wS (S : Type) [CommRing S] : GL (Fin 2) S :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The unipotent `!![1, 1; 0, 1] ∈ GL_2(ℚ)` (test object). -/
def unip : GL (Fin 2) (CommAlgCat.of ℚ ℚ) :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The trivial group functor (test object). -/
abbrev trivGrp : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The identity character of `𝔾_m` over `ℚ` (test object). -/
def idCharQ : characterGroup (multiplicativeGroup ℚ) :=
  ⟨fun R => MonoidHom.id Rˣ, fun _ _ _ _ => rfl⟩

/-- The trivial endomorphism of `𝔾_m` over `ℚ` (test object). -/
def trivEnd : multiplicativeGroup ℚ ⟶ multiplicativeGroup ℚ where
  app R := GrpCat.ofHom (1 : (multiplicativeGroup ℚ).obj R →* (multiplicativeGroup ℚ).obj R)
  naturality _ _ f :=
    GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one ((multiplicativeGroup ℚ).map f).hom).symm)

@[simp] theorem coe_diagHom (R : Type) [CommRing R] (t : Fin 2 → Rˣ) :
    (diagHom R t : Matrix (Fin 2) (Fin 2) R) = Matrix.diagonal fun i => (t i : R) := rfl

@[simp] theorem coe_nilp (R : Type) [CommRing R] :
    (nilp R : Matrix (Fin 2) (Fin 2) (DualNumber R)) = !![1, DualNumber.eps; 0, 1] := rfl

@[simp] theorem coe_wS (S : Type) [CommRing S] :
    (wS S : Matrix (Fin 2) (Fin 2) S) = !![0, 1; 1, 0] := rfl

@[simp] theorem coe_diagTorus_app (R : CommAlgCat.{0} ℚ) (t : (splitTorus ℚ 2).obj R) :
    ((diagTorus.app R).hom t : Matrix (Fin 2) (Fin 2) R) =
      Matrix.diagonal fun i => ((t i : Rˣ) : R) :=
  rfl

/-- `diag(2, 1)` (test object). -/
def d0 : Fin 2 → (CommAlgCat.of ℚ ℚ)ˣ := ![Units.mk0 (2 : ℚ) two_ne_zero, 1]

/-- `diag(1, 2)` (test object). -/
def d1 : Fin 2 → (CommAlgCat.of ℚ ℚ)ˣ := ![1, Units.mk0 (2 : ℚ) two_ne_zero]

theorem coordChar_apply (i : Fin 2) (R : CommAlgCat.{0} ℚ) (t : (splitTorus ℚ 2).obj R) :
    (coordChar i).1 R t = t i := rfl

@[simp] theorem alphaChar_apply (R : CommAlgCat.{0} ℚ) (t : (splitTorus ℚ 2).obj R) :
    alphaChar.1 R t = t 0 * (t 1)⁻¹ := rfl

theorem wS_mul_diagHom (S : Type) [CommRing S] (t : Fin 2 → Sˣ) :
    wS S * diagHom S t = diagHom S ![t 1, t 0] * wS S :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [coe_wS, coe_diagHom, Matrix.mul_apply, Fin.sum_univ_two]

theorem wS_mul_self (S : Type) [CommRing S] : wS S * wS S = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem map_wS {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (wS R) = wS S :=
  Matrix.GeneralLinearGroup.ext fun i j => by fin_cases i <;> fin_cases j <;> simp

/-- A `g ∈ GL_2(ℚ)` with `g diag(2, 1) = diag(t) g` is diagonal or anti-diagonal. -/
theorem diag_or_antidiag (g : GL (Fin 2) ℚ) (t : Fin 2 → ℚˣ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℚ) * Matrix.diagonal ![2, 1] =
      Matrix.diagonal (fun i => (t i : ℚ)) * (g : Matrix (Fin 2) (Fin 2) ℚ)) :
    (g 0 1 = 0 ∧ g 1 0 = 0) ∨ (g 0 0 = 0 ∧ g 1 1 = 0) := by
  have e := fun i j => congrFun (congrFun h i) j
  have h00 := e 0 0
  have h01 := e 0 1
  have h10 := e 1 0
  have h11 := e 1 1
  simp [Matrix.mul_apply, Matrix.diagonal_apply] at h00 h01 h10 h11
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  rw [Matrix.det_fin_two] at hdet
  have a : g 0 0 * g 0 1 = 0 := by linear_combination g 0 1 * h00 - g 0 0 * h01
  have c : g 1 0 * g 1 1 = 0 := by linear_combination g 1 1 * h10 - g 1 0 * h11
  by_cases h0 : g 0 0 = 0
  · refine Or.inr ⟨h0, ?_⟩
    have : g 1 0 ≠ 0 := fun h => hdet (by rw [h0, h]; ring)
    exact (mul_eq_zero.mp c).resolve_left this
  · have h01 : g 0 1 = 0 := (mul_eq_zero.mp a).resolve_left h0
    have : g 1 1 ≠ 0 := fun h => hdet (by rw [h01, h]; ring)
    exact Or.inl ⟨h01, (mul_eq_zero.mp c).resolve_right this⟩

/-- The Lie algebra element `1 + ε E₀₁` of `GL_2`. -/
def lieE01 : lieAlgebra GL2 :=
  ⟨nilp ℚ, MonoidHom.mem_ker.mpr <| Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp⟩

/-- `e₀ - e₁` is a root of the diagonal torus of `GL_2` (eigenvector `E₀₁`). -/
theorem alphaChar_mem_rootsOf : alphaChar ∈ rootsOf diagTorus := by
  refine ⟨fun h => ?_, lieE01, fun h => ?_, fun R t => ?_⟩
  · have := congrArg (fun χ : characterGroup (splitTorus ℚ 2) =>
      ((χ.1 (.of ℚ ℚ) ![Units.mk0 (2 : ℚ) two_ne_zero, 1] : ℚˣ) : ℚ)) h
    change ((Units.mk0 (2 : ℚ) two_ne_zero * (1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) at this
    norm_num at this
  · have h01 := congrArg (fun x : lieAlgebra GL2 =>
      TrivSqZeroExt.snd ((x.1 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) 0 1)) h
    simp [lieE01] at h01
  · dsimp only
    rw [mul_inv_eq_iff_eq_mul]
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [lieE01, alphaChar_apply, coe_nilp, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ext <;>
      simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_map, TrivSqZeroExt.fst_map] <;>
      erw [coe_diagTorus_app] <;> simp

/-- Degenerate: the trivial character is not a root. -/
theorem one_notMem_rootsOf : (1 : characterGroup (splitTorus ℚ 2)) ∉ rootsOf diagTorus :=
  fun h => h.1 rfl

/-- Non-instance: the nontrivial character `e₀ : t ↦ t₀` is not a root of the diagonal torus of
`GL_2` (an eigenvector `1 + εX` would need `t_i t_j⁻¹ X_ij = t₀ X_ij` for all `t`, so `X = 0`). -/
theorem coordChar_zero_notMem_rootsOf : coordChar 0 ∉ rootsOf diagTorus := by
  rintro ⟨-, x, hx, hall⟩
  have key : ∀ (t : Fin 2 → (CommAlgCat.of ℚ ℚ)ˣ) (i j : Fin 2),
      ((t i : ℚˣ) : ℚ) * ((x.1 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) i j).snd =
        ((t 0 : ℚˣ) : ℚ) * ((x.1 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) i j).snd *
          ((t j : ℚˣ) : ℚ) := by
    intro t i j
    have hA := hall (.of ℚ ℚ) t
    dsimp only at hA
    rw [mul_inv_eq_iff_eq_mul] at hA
    have e := congrArg (fun g : GL2.obj (.of ℚ (DualNumber (CommAlgCat.of ℚ ℚ))) =>
      TrivSqZeroExt.snd ((g : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) i j)) hA
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.snd_map, TrivSqZeroExt.fst_map] at e <;>
      erw [coe_diagTorus_app] at e <;>
      simp [DualNumber.lift_apply_apply, Algebra.ofId_apply,
        TrivSqZeroExt.algebraMap_eq_inl'] at e ⊢ <;>
      erw [coordChar_apply] at e <;>
      linear_combination e
  have s00 := key d0 0 0
  have s10 := key d0 1 0
  have s11 := key d0 1 1
  have s01 := key d1 0 1
  simp [d0, d1] at s00 s10 s11 s01
  apply hx
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => TrivSqZeroExt.ext ?_ ?_)
  · have hk := MonoidHom.mem_ker.mp x.2
    have := congrArg (fun g : GL2.obj (.of ℚ ℚ) => (g : Matrix (Fin 2) (Fin 2) ℚ) i j) hk
    simp only at this
    rw [show TrivSqZeroExt.fst ((x.1 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) i j) = _ from this]
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The element `1 + 2ε ∈ Lie(𝔾_m)`. -/
def gmLie : lieAlgebra (multiplicativeGroup ℚ) :=
  ⟨⟨1 + TrivSqZeroExt.inr 2, 1 + TrivSqZeroExt.inr (-2), by ext <;> simp, by ext <;> simp⟩,
    MonoidHom.mem_ker.mpr (Units.ext
      (show TrivSqZeroExt.fst ((1 : DualNumber ℚ) + TrivSqZeroExt.inr 2) = 1 by simp))⟩

/-- The differential of the identity character of `𝔾_m` at `1 + 2ε` is `2`. -/
theorem characterDifferential_idChar : characterDifferential idCharQ gmLie = 2 := by
  change ((1 : DualNumber ℚ) + TrivSqZeroExt.inr 2).snd = 2
  simp

/-- Degenerate: the trivial character has differential `0`. -/
theorem characterDifferential_one : characterDifferential 1 gmLie = 0 := by
  change ((1 : (DualNumber ℚ)ˣ) : DualNumber ℚ).snd = 0
  simp

/-- Agreement: at a closed subgroup `S ≤ G`, `rootsOf S.ι` is the set of characters `α ≠ 1` with a
nontrivial vector in the root space `S.rootSpace α` of `Group.Reductive.Parabolic`. -/
theorem rootsOf_closedSubgroup_eq {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (S : AffineGroupScheme.ClosedSubgroup G) :
    rootsOf S.ι = {α | α ≠ 1 ∧ ∃ x ∈ S.rootSpace α, x ≠ 1} := by
  ext α
  exact and_congr_right fun _ => exists_congr fun _ => and_comm

/-- Characterisation: `T(R) ⊆ N_G(T)(R)`. -/
theorem ι_mem_normalizerPoints {L : Type} [Field L] {T G : CommAlgCat.{0} L ⥤ GrpCat.{0}}
    (ι : T ⟶ G) (R : CommAlgCat.{0} L) (t : T.obj R) :
    (ι.app R).hom t ∈ normalizerPoints ι R := by
  simp only [normalizerPoints, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro S f
  have h : (G.map f).hom ((ι.app R).hom t) = (ι.app S).hom ((T.map f).hom t) :=
    (congrArg (fun φ => φ.hom t) (ι.naturality f)).symm
  rw [h]
  exact Subgroup.le_normalizer ⟨_, rfl⟩

/-- `w` normalises the diagonal torus of `GL_2` after every base change. -/
theorem wS_mem_normalizerPoints :
    wS (CommAlgCat.of ℚ ℚ) ∈ normalizerPoints diagTorus (.of ℚ ℚ) := by
  refine Subgroup.mem_iInf.mpr fun S => Subgroup.mem_iInf.mpr fun f => ?_
  rw [Subgroup.mem_comap]
  show Matrix.GeneralLinearGroup.map f.hom.toRingHom (wS _) ∈ _
  rw [map_wS, Subgroup.mem_normalizer_iff]
  intro h
  have hw : (wS S)⁻¹ = wS S := inv_eq_of_mul_eq_one_right (wS_mul_self S)
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨![t 1, t 0], ?_⟩
    show diagHom S ![t 1, t 0] = wS S * diagHom S t * (wS S)⁻¹
    rw [wS_mul_diagHom S t, mul_inv_cancel_right]
  · rintro ⟨s, hs⟩
    refine ⟨![s 1, s 0], ?_⟩
    change diagHom S s = _ at hs
    show diagHom S ![s 1, s 0] = h
    calc diagHom S ![s 1, s 0] = wS S * diagHom S s * wS S := by
          rw [wS_mul_diagHom S s, mul_assoc, wS_mul_self, mul_one]
      _ = h := by
          rw [hs, hw, ← mul_assoc, ← mul_assoc, wS_mul_self, one_mul, mul_assoc, wS_mul_self,
            mul_one]

/-- Non-instance: the unipotent `!![1, 1; 0, 1]` does not normalise the diagonal torus of `GL_2`
(it conjugates `diag(2, 1)` to `!![2, -1; 0, 1]`). -/
theorem unip_notMem_normalizerPoints : unip ∉ normalizerPoints diagTorus (.of ℚ ℚ) := by
  intro h
  have h1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp h (.of ℚ ℚ)) (𝟙 _)
  rw [Subgroup.mem_comap, CategoryTheory.Functor.map_id] at h1
  change unip ∈ Subgroup.normalizer _ at h1
  obtain ⟨t, ht⟩ := (Subgroup.mem_normalizer_iff.mp h1 _).mp ⟨d0, rfl⟩
  have := congrArg (fun g : GL (Fin 2) (CommAlgCat.of ℚ ℚ) =>
    (g : Matrix (Fin 2) (Fin 2) (CommAlgCat.of ℚ ℚ)) 0 1) ht
  change (Matrix.diagonal fun i => ((t i : ℚˣ) : ℚ)) 0 1 =
    ((!![(1 : ℚ), 1; 0, 1] * Matrix.diagonal (fun i => ((d0 i : ℚˣ) : ℚ)) * !![(1 : ℚ), -1; 0, 1] :
      Matrix (Fin 2) (Fin 2) ℚ)) 0 1 at this
  rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at this
  simp [d0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
    Matrix.diagonal_apply] at this
  norm_num at this

/-- Helper (characterisation): an element of `N(R)` lying in `T(R)` lies in the normal core of
`T(R)` in `N(R)`, so it is trivial in `weylGroupPoints`. -/
theorem mem_normalCore_of_mem_range {L : Type} [Field L] {T G : CommAlgCat.{0} L ⥤ GrpCat.{0}}
    (ι : T ⟶ G) (R : CommAlgCat.{0} L) (n : normalizerPoints ι R)
    (hn : (n : G.obj R) ∈ (ι.app R).hom.range) :
    n ∈ ((ι.app R).hom.range.subgroupOf (normalizerPoints ι R)).normalCore := by
  intro b
  rw [Subgroup.mem_subgroupOf]
  have hb := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp b.2 R) (𝟙 R)
  rw [Subgroup.mem_comap, CategoryTheory.Functor.map_id] at hb
  exact (Subgroup.mem_normalizer_iff.mp hb _).mp hn

/-- `w` gives a nontrivial element of `W_T = N(ℚ)/T(ℚ)` for the diagonal torus of
`GL_2`. -/
theorem weylGroupPoints_wS_ne_one :
    (QuotientGroup.mk ⟨_, wS_mem_normalizerPoints⟩ : weylGroupPoints diagTorus (.of ℚ ℚ)) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  intro h
  obtain ⟨t, ht⟩ := Subgroup.mem_subgroupOf.mp (Subgroup.normalCore_le _ h)
  have := congrArg (fun g : GL (Fin 2) (CommAlgCat.of ℚ ℚ) =>
    (g : Matrix (Fin 2) (Fin 2) (CommAlgCat.of ℚ ℚ)) 0 1) ht
  change (Matrix.diagonal fun i => ((t i : ℚˣ) : ℚ)) 0 1 = 1 at this
  rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at this
  exact zero_ne_one this

/-- `W_T = N(ℚ)/T(ℚ) ≅ S_2` for the diagonal torus of `GL_2`: it has exactly two
elements, `1` and the class of `w` (every element of `N(ℚ)` is diagonal or anti-diagonal). -/
theorem card_weylGroupPoints_diagTorus : Nat.card (weylGroupPoints diagTorus (.of ℚ ℚ)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, QuotientGroup.mk ⟨_, wS_mem_normalizerPoints⟩, weylGroupPoints_wS_ne_one.symm, ?_⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp n.2 (.of ℚ ℚ)) (𝟙 _)
  rw [Subgroup.mem_comap, CategoryTheory.Functor.map_id] at h1
  obtain ⟨t, ht⟩ := (Subgroup.mem_normalizer_iff.mp h1 _).mp ⟨d0, rfl⟩
  have h2 : (diagTorus.app (.of ℚ ℚ)).hom t * n.1 = n.1 * (diagTorus.app (.of ℚ ℚ)).hom d0 := by
    rw [ht]; simp only [GrpCat.hom_id, MonoidHom.id_apply]; group
  have h3 := congrArg (fun g : GL (Fin 2) (CommAlgCat.of ℚ ℚ) =>
    (g : Matrix (Fin 2) (Fin 2) (CommAlgCat.of ℚ ℚ))) h2
  simp only [Units.val_mul] at h3
  erw [coe_diagTorus_app, coe_diagTorus_app] at h3
  have hd0 : (fun i => ((d0 i : ℚˣ) : ℚ)) = ![2, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hd0] at h3
  have hdet : ((n.1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 :=
    (Matrix.isUnits_det_units (n.1 : GL (Fin 2) ℚ)).ne_zero
  rw [Matrix.det_fin_two] at hdet
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases diag_or_antidiag n.1 t h3.symm with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · left
    rw [h01, h10, mul_zero, sub_zero] at hdet
    refine (QuotientGroup.eq_one_iff _).mpr (mem_normalCore_of_mem_range diagTorus _ n
      ⟨![Units.mk0 _ (left_ne_zero_of_mul hdet), Units.mk0 _ (right_ne_zero_of_mul hdet)], ?_⟩)
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    erw [coe_diagTorus_app]
    fin_cases i <;> fin_cases j <;> simp [h01, h10]
  · right
    rw [h00, h11, zero_mul, zero_sub, neg_ne_zero] at hdet
    symm
    refine QuotientGroup.eq.mpr (mem_normalCore_of_mem_range diagTorus _ _
      ⟨![Units.mk0 _ (right_ne_zero_of_mul hdet), Units.mk0 _ (left_ne_zero_of_mul hdet)], ?_⟩)
    have hw : (wS (CommAlgCat.of ℚ ℚ))⁻¹ = wS _ := inv_eq_of_mul_eq_one_right (wS_mul_self _)
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    erw [coe_diagTorus_app]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hw]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11]

/-- Degenerate: for `T = G` the Weyl group is trivial. -/
theorem weylGroupPoints_id_eq_one (R : CommAlgCat.{0} ℚ) (x : weylGroupPoints (𝟙 GL2) R) :
    x = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff]
  exact fun b => Subgroup.mem_subgroupOf.mpr ⟨_, rfl⟩

section Quotient

variable {L : Type} [Field L] {T G W : CommAlgCat.{0} L ⥤ GrpCat.{0}} {ι : T ⟶ G}
  {q : ∀ R, normalizerPoints ι R →* W.obj R}

/-- Characterisation: a Weyl quotient kills `T(R)`. -/
theorem IsWeylGroupQuotient.map_ι (hq : IsWeylGroupQuotient ι q) (R : CommAlgCat.{0} L)
    (t : T.obj R) : q R ⟨(ι.app R).hom t, ι_mem_normalizerPoints ι R t⟩ = 1 := by
  rw [← MonoidHom.mem_ker, hq.ker_eq R, Subgroup.mem_subgroupOf]
  exact ⟨t, rfl⟩

/-- Characterisation: only `T(R)` is killed. -/
theorem IsWeylGroupQuotient.mem_range_of_eq_one (hq : IsWeylGroupQuotient ι q)
    (R : CommAlgCat.{0} L) (n : normalizerPoints ι R) (h : q R n = 1) :
    (n : G.obj R) ∈ (ι.app R).hom.range := by
  rw [← Subgroup.mem_subgroupOf, ← hq.ker_eq R]
  exact h

end Quotient

/-- Non-instance: the trivial quotient `N → 1` is not a Weyl quotient of the diagonal torus of
`GL_2` (its kernel contains `w ∉ T(ℚ)`). -/
theorem not_isWeylGroupQuotient_trivial :
    ¬ IsWeylGroupQuotient diagTorus (W := trivGrp) (fun _ => 1) := by
  intro hq
  have h1 : (⟨_, wS_mem_normalizerPoints⟩ : normalizerPoints diagTorus (.of ℚ ℚ)) ∈
      (1 : normalizerPoints diagTorus (.of ℚ ℚ) →* trivGrp.obj (.of ℚ ℚ)).ker :=
    MonoidHom.mem_ker.mpr rfl
  rw [hq.ker_eq, Subgroup.mem_subgroupOf] at h1
  obtain ⟨t, ht⟩ := h1
  have := congrArg (fun g : GL (Fin 2) (CommAlgCat.of ℚ ℚ) =>
    (g : Matrix (Fin 2) (Fin 2) (CommAlgCat.of ℚ ℚ)) 0 1) ht
  change (Matrix.diagonal fun i => ((t i : ℚˣ) : ℚ)) 0 1 = 1 at this
  rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at this
  exact zero_ne_one this

/-- `2 ∈ 𝔾_m(ℚ)` (test object). -/
def gmTwo : (multiplicativeGroup ℚ).obj (.of ℚ ℚ) := Units.mk0 (2 : ℚ) two_ne_zero

/-- Non-instance: `𝔾_m` with `q = 1` is not a Weyl quotient of `𝟙 : 𝔾_m ⟶ 𝔾_m`, though `𝔾_m` is
affine, `q` is natural and `ker q_R = T(R)`: `q` is not fppf-locally surjective, since `2 ∈ 𝔾_m(ℚ)`
would become `1` over a nonzero ring. -/
theorem not_isWeylGroupQuotient_gm :
    (∀ R : CommAlgCat.{0} ℚ,
      (1 : normalizerPoints (𝟙 (multiplicativeGroup ℚ)) R →* (multiplicativeGroup ℚ).obj R).ker =
        ((𝟙 (multiplicativeGroup ℚ) : multiplicativeGroup ℚ ⟶ _).app R).hom.range.subgroupOf
          (normalizerPoints (𝟙 (multiplicativeGroup ℚ)) R)) ∧
    ¬ IsWeylGroupQuotient (𝟙 (multiplicativeGroup ℚ)) (W := multiplicativeGroup ℚ)
      (fun _ => 1) := by
  refine ⟨fun R => ?_, fun hq => ?_⟩
  · rw [MonoidHom.ker_one, eq_comm, Subgroup.subgroupOf_eq_top]
    exact fun g _ => ⟨g, rfl⟩
  obtain ⟨S, f, hff, -, n, hn⟩ := hq.locally_surjective (.of ℚ ℚ) gmTwo
  obtain ⟨p, -⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2
    ⟨⊥, Ideal.isPrime_bot⟩
  have := p.nontrivial
  have h := congrArg (fun u : S.carrierˣ => (u : S.carrier)) hn
  change (1 : S.carrier) = f.hom (2 : ℚ) at h
  rw [map_ofNat] at h
  exact one_ne_zero (by linear_combination -h : (1 : S.carrier) = 0)

/-- For `G = GL_2`, `G' = ` the diagonal torus, `w` is nontrivial in `G/G'Z`. -/
theorem derivedCenterQuotient_wS_ne_one :
    (QuotientGroup.mk (wS (CommAlgCat.of ℚ ℚ)) : derivedCenterQuotient diagTorus) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  intro h
  let d : GL (Fin 2) (CommAlgCat.of ℚ ℚ) := diagHom _ d0
  have hle : (diagTorus.app (.of ℚ ℚ)).hom.range ⊔ AlgebraicGroup.center GL2 (.of ℚ ℚ) ≤
      Subgroup.centralizer {d} := by
    refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      show diagHom _ d0 * diagHom _ t = diagHom _ t * diagHom _ d0
      exact ((map_mul (diagHom (CommAlgCat.of ℚ ℚ)) d0 t).symm.trans
        (congrArg (diagHom (CommAlgCat.of ℚ ℚ)) (mul_comm d0 t))).trans
          (map_mul (diagHom (CommAlgCat.of ℚ ℚ)) t d0)
    · intro z hz
      obtain ⟨-, hz⟩ := hz
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      have := hz _ (𝟙 _) d trivial
      exact this.eq.symm
  have hc := Subgroup.mem_centralizer_iff.mp (hle (Subgroup.normalCore_le _ h)) d rfl
  have := congrArg (fun g : GL (Fin 2) (CommAlgCat.of ℚ ℚ) =>
    (g : Matrix (Fin 2) (Fin 2) (CommAlgCat.of ℚ ℚ)) 0 1) hc
  simp [d, d0, coe_diagHom, coe_wS, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Degenerate: for `G' = G` the quotient is trivial. -/
theorem derivedCenterQuotient_id_eq_one (x : derivedCenterQuotient (𝟙 GL2)) : x = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff]
  exact fun b => Subgroup.mem_sup_left ⟨_, rfl⟩

/-- Degenerate: for commutative `G = 𝔾_m` and `G' = 1`, `D = G/Z` is trivial. -/
theorem derivedCenterQuotient_trivEnd_eq_one (x : derivedCenterQuotient trivEnd) : x = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff]
  exact fun b => Subgroup.mem_sup_right
    ⟨Subgroup.mem_top _, fun S _ h _ => @Commute.all (↑S)ˣ _ _ h⟩

end AlgebraicGeometry.AffineGroupScheme.WeylGroupExample

namespace RootPairing.WeylGroupExample

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- Non-instance: a simple reflection `s_α` is not a diagram automorphism (it sends
`α ∈ Δ` to `-α ∉ Δ`). -/
theorem reflection_notMem_diagramAut [IsDomain R] [NeZero (2 : R)] (b : P.Base) {i : ι}
    (hi : i ∈ b.support) : Equiv.reflection P i ∉ b.diagramAut := by
  intro h
  have hj : P.reflectionPerm i i ∈ b.support := by simpa using (h i).2 hi
  have hroot : P.root (P.reflectionPerm i i) = -P.root i := by simp [root_reflectionPerm]
  have hne : P.reflectionPerm i i ≠ i := fun e => P.ne_neg (i := i) e.symm
  exact b.root_ne_neg_of_ne hj hi hne hroot

/-- Degenerate: with no roots every automorphism is a diagram automorphism. -/
theorem diagramAut_eq_top [IsEmpty ι] (b : P.Base) : b.diagramAut = ⊤ :=
  eq_top_iff.mpr fun _ _ i => isEmptyElim i

variable {O : Type*} [Group O] {b : P.Base}
  (θ : O →* ↥(b.diagramAut ⊓ Subgroup.normalizer (P.weylGroup : Set (Aut P))))

/-- Characterisation: in `W ⋊ Out`, `o w o⁻¹ = θ(o) w θ(o)⁻¹`. -/
theorem weylDiagramProd_conj (o : O) (w : P.weylGroup) :
    ((SemidirectProduct.inr o * SemidirectProduct.inl w * SemidirectProduct.inr o⁻¹ :
      weylDiagramProd b θ).left : Aut P) = (θ o : Aut P) * w * (θ o : Aut P)⁻¹ := by
  rw [← SemidirectProduct.inl_aut]
  rfl

/-- Characterisation: `o⁻¹ w o = θ(o)⁻¹ w θ(o)`. -/
theorem weylDiagramProd_conj_inv (o : O) (w : P.weylGroup) :
    ((SemidirectProduct.inr o⁻¹ * SemidirectProduct.inl w * SemidirectProduct.inr o :
      weylDiagramProd b θ).left : Aut P) = (θ o : Aut P)⁻¹ * w * (θ o : Aut P) := by
  rw [show (SemidirectProduct.inr o : weylDiagramProd b θ) = SemidirectProduct.inr o⁻¹⁻¹ by
    rw [inv_inv], ← SemidirectProduct.inl_aut]
  change ((θ o⁻¹ : Aut P)) * w * (θ o⁻¹ : Aut P)⁻¹ = _
  simp

/-- Degenerate: for `θ = 1` the action of `O` on `W` is trivial, so `W` and `O` commute in
`W ⋊ O`. -/
theorem weylDiagramProd_one_commute (w : P.weylGroup) (o : O) :
    Commute (SemidirectProduct.inl w : weylDiagramProd b
      (1 : O →* ↥(b.diagramAut ⊓ Subgroup.normalizer (P.weylGroup : Set (Aut P)))))
      (SemidirectProduct.inr o) := by
  ext <;> simp

/-- The action of `W ⋊ Out` on the root datum sends `(w, o)` to `w θ(o)`. -/
theorem weylDiagramProd_toAut_inl_mul_inr (w : P.weylGroup) (o : O) :
    weylDiagramProd.toAut b θ (SemidirectProduct.inl w * SemidirectProduct.inr o) =
      (w : Aut P) * (θ o : Aut P) := by
  simp [weylDiagramProd.toAut]

/-- Degenerate: for `θ = 1` the group `O` acts trivially on the root datum, `toAut (inr o) = 1`. -/
theorem weylDiagramProd_toAut_one_inr (o : O) :
    weylDiagramProd.toAut b
      (1 : O →* ↥(b.diagramAut ⊓ Subgroup.normalizer (P.weylGroup : Set (Aut P))))
      (SemidirectProduct.inr o) = 1 := by
  simp [weylDiagramProd.toAut]

/-- Characterisation: restricted to `W`, the action `W ⋊ Out → Aut P` is the inclusion. -/
theorem weylDiagramProd_toAut_inl (w : P.weylGroup) :
    weylDiagramProd.toAut b θ (SemidirectProduct.inl w) = w := by
  simp [weylDiagramProd.toAut]

/-- Agreement: the action `W ⋊ Out → Aut P` is Mathlib's `SemidirectProduct.lift` of the inclusion
of `W` and of `θ`. -/
theorem weylDiagramProd_toAut_eq_lift :
    weylDiagramProd.toAut b θ = SemidirectProduct.lift P.weylGroup.subtype
      ((Subgroup.subtype _).comp ((Subgroup.inclusion inf_le_left).comp θ))
      (fun _ => MonoidHom.ext fun _ => rfl) := rfl

end RootPairing.WeylGroupExample

namespace RootPairing.WeylGroupExample

open NT.Witnesses.NumberTheory.Automorphic.LGroup

/-- `(a, b) ↦ (-b, -a)` on the cocharacter lattice `Y = ℤ²` of `GL_2` (test object). -/
def swapNeg : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  -(LinearMap.prod (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ))

@[simp] theorem swapNeg_apply (v : ℤ × ℤ) : swapNeg v = (-v.2, -v.1) := by
  simp [swapNeg]

theorem swapNeg_swapNeg (v : ℤ × ℤ) : swapNeg (swapNeg v) = v := by simp

/-- The automorphism `(a, b) ↦ (-b, -a)` of the based root datum of `GL_2` (`X = Hom(ℤ², ℤ)`,
`Δ = {e₁ - e₂}`), induced by the pinned outer automorphism `g ↦ ᵗg⁻¹` (test object). -/
def gl2TransposeInv : Aut gl2Datum where
  weightMap := swapNeg.dualMap
  coweightMap := swapNeg
  indexEquiv := _root_.Equiv.refl Bool
  weight_coweight_transpose := LinearMap.ext fun v => LinearMap.ext fun χ => rfl
  root_weightMap := by
    funext i
    refine LinearMap.ext fun v => ?_
    cases i <;> simp [gl2Datum, LinearMap.dualMap_apply] <;> ring
  coroot_coweightMap := by
    funext i
    cases i <;> rfl
  bijective_weightMap := by
    refine Function.Involutive.bijective fun χ => LinearMap.ext fun v => ?_
    simp only [LinearMap.dualMap_apply, swapNeg_swapNeg]
  bijective_coweightMap := Function.Involutive.bijective swapNeg_swapNeg

/-- Test (`Out(GL_2) ≅ ℤ/2`): `(a, b) ↦ (-b, -a)`, the image of `g ↦ ᵗg⁻¹`, is a non-identity
diagram automorphism of the based root datum of `GL_2`. -/
theorem gl2TransposeInv_mem_diagramAut_ne_one :
    gl2TransposeInv ∈ gl2Base.diagramAut ∧ gl2TransposeInv ≠ 1 := by
  refine ⟨fun i => Iff.rfl, fun h => ?_⟩
  have := congrArg (fun g : Aut gl2Datum => g.coweightMap ((1, 0) : ℤ × ℤ)) h
  simp [gl2TransposeInv] at this

end RootPairing.WeylGroupExample

namespace AlgebraicGeometry.Scheme.WeylGroupExample

open scoped CategoryTheory.MonObj

variable {S : Scheme.{0}} {O ρ Gx : Over S} [GrpObj O] [RightActObj O ρ] [IsTorsor O ρ]
  [GrpObj Gx] [ModObj O Gx]

/-- Characterisation: the class `[t, 1]` is the identity of the twist. -/
theorem TorsorTwist.mk_one (c : TorsorTwist O ρ Gx) {U : Over S} (t : U ⟶ ρ) :
    (show U ⟶ c.obj from (c.π.app (op U)).hom (Quot.mk _ (t, 1))) = 1 := by
  have h := c.mk_mul t 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- Characterisation: `[t, g]⁻¹ = [t, g⁻¹]`. -/
theorem TorsorTwist.mk_inv (c : TorsorTwist O ρ Gx) {U : Over S} (t : U ⟶ ρ) (g : U ⟶ Gx) :
    (show U ⟶ c.obj from (c.π.app (op U)).hom (Quot.mk _ (t, g⁻¹))) =
      (show U ⟶ c.obj from (c.π.app (op U)).hom (Quot.mk _ (t, g)))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ((c.mk_mul t g g⁻¹).trans ?_)
  rw [mul_inv_cancel]
  exact TorsorTwist.mk_one c t

end AlgebraicGeometry.Scheme.WeylGroupExample

namespace AlgebraicGeometry.Scheme.WeylGroupExample

open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

variable {S : Scheme.{0}} (G : Over S) [GrpObj G]

/-- The action of a group scheme on itself by conjugation, `(g, x) ↦ g x g⁻¹`. -/
@[instance_reducible]
def conjModObj : ModObj G G where
  smul := (fst G G * snd G G) * (fst G G)⁻¹
  one_smul := by
    change η ▷ G ≫ ((fst G G * snd G G) * (fst G G)⁻¹) = (λ_ G).hom
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd,
      toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def, one_mul, inv_one, mul_one,
      leftUnitor_hom]
  mul_smul := by
    change μ ▷ G ≫ ((fst G G * snd G G) * (fst G G)⁻¹) =
      (α_ G G G).hom ≫ G ◁ ((fst G G * snd G G) * (fst G G)⁻¹) ≫
        ((fst G G * snd G G) * (fst G G)⁻¹)
    simp only [MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd,
      whiskerLeft_fst, whiskerLeft_snd, MonObj.mul_eq_mul, associator_hom_fst,
      associator_hom_snd_fst, associator_hom_snd_snd]
    group

attribute [local instance] RightActObj.regular conjModObj

theorem conj_smul {U : Over S} (g t : U ⟶ G) :
    lift g t ≫ γ[G, G] = g * t * g⁻¹ := by
  change lift g t ≫ ((fst G G * snd G G) * (fst G G)⁻¹) = _
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd]

theorem regular_act {U : Over S} (x g : U ⟶ G) :
    lift x g ≫ RightActObj.act (M := G) (X := G) = x * g :=
  (Hom.mul_def x g).symm

theorem isTorsor_regular : IsTorsor G G where
  isIso_shear := by
    refine ⟨⟨lift (fst G G) ((fst G G)⁻¹ * snd G G), ?_, ?_⟩⟩
    · change lift (fst G G) μ ≫ _ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
    · change _ ≫ lift (fst G G) μ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, MonObj.mul_eq_mul]
  generate_mem_fpqcTopology := by
    have : IsSplitEpi G.hom := IsSplitEpi.mk' ⟨η[G].left, Over.w η[G]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem S

attribute [local instance] isTorsor_regular

/-- `[x, t] ↦ x t x⁻¹`: the contracted product `G ×^G G` (conjugation) is `G` itself. -/
def conjPi : contractedProductPresheaf G G G ⟶ yoneda.obj G where
  app U := TypeCat.ofHom (Quot.lift (fun p => p.1 * p.2 * p.1⁻¹) (by
    rintro p q ⟨g, h₁, h₂⟩
    rw [regular_act] at h₁
    rw [Hom.smul_def, conj_smul] at h₂
    change p.1 * p.2 * p.1⁻¹ = q.1 * q.2 * q.1⁻¹
    rw [h₁, h₂]
    group))
  naturality U V f := by
    ext ⟨x⟩
    change (f.unop ≫ x.1) * (f.unop ≫ x.2) * (f.unop ≫ x.1)⁻¹ = f.unop ≫ (x.1 * x.2 * x.1⁻¹)
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

theorem conjPi_mk {U : Over S} (x t : U ⟶ G) :
    (conjPi G).app (op U) (Quot.mk _ (x, t)) = x * t * x⁻¹ := rfl

theorem conjPi_injective (U : (Over S)ᵒᵖ) : Function.Injective ((conjPi G).app U) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  change x * t * x⁻¹ = x' * t' * x'⁻¹ at h
  refine Quot.sound ⟨x⁻¹ * x', ?_, ?_⟩
  · dsimp only
    rw [regular_act]; group
  · dsimp only
    rw [Hom.smul_def, conj_smul]
    calc t = x⁻¹ * (x * t * x⁻¹) * x := by group
      _ = x⁻¹ * x' * t' * (x⁻¹ * x')⁻¹ := by rw [h]; group

theorem conjPi_surjective (U : (Over S)ᵒᵖ) : Function.Surjective ((conjPi G).app U) :=
  fun y => ⟨Quot.mk _ (1, y), by
    change (1 : U.unop ⟶ G) * y * (1 : U.unop ⟶ G)⁻¹ = y
    group⟩

/-- The contracted product `G ×^G G` for the conjugation action: `G`, via `[x, t] ↦ x t x⁻¹`. -/
abbrev conjContractedProduct : ContractedProduct G G G where
  obj := G
  π := conjPi G
  isLocallyInjective := Presheaf.isLocallyInjective_of_injective _ _ (conjPi_injective G)
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _ (conjPi_surjective G)

/-- The twist `ρ ∧^G G` of `G` by the trivial `G`-torsor `ρ = G`, `G` acting on itself by inner
automorphisms: the contracted product is `G` with its own group law (test object). -/
def trivialTwist : TorsorTwist G G G :=
  ⟨conjContractedProduct G, fun t g h => by
    change t * g * t⁻¹ * (t * h * t⁻¹) = t * (g * h) * t⁻¹
    group⟩

/-- `GL_2 = Spec ℚ[x_ij, det⁻¹]` as a group scheme over `Spec ℚ` (test object). -/
abbrev gl2Q : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (NT.Witnesses.NumberTheory.Automorphic.LGroup.GL2 ℚ))).asOver
    (Spec (CommRingCat.of ℚ))

/-- The twist of the group scheme `GL_2 / ℚ` by its trivial torsor, `O = GL_2` acting on itself by
conjugation, a non-identity action since `GL_2` is not commutative: the contracted product
`GL_2 ×^{GL_2} GL_2` is `GL_2`, `[t, g] ↦ t g t⁻¹`. Standard model: the twist of `G` by the
trivial torsor is `G` (ngo-lemme-fondamental 1.3.2, pdf p. 10). -/
def gl2TrivialTwist : TorsorTwist gl2Q gl2Q gl2Q := trivialTwist gl2Q

/-- The twist of `GL_2` by its trivial torsor is `GL_2` as a group scheme, through an
isomorphism of group objects under which `[1, g] ↦ g`. -/
theorem gl2TrivialTwist_test : ∃ e : gl2TrivialTwist.obj ≅ gl2Q, IsMonHom e.hom ∧
    ∀ {U : Over (Spec (CommRingCat.of ℚ))} (g : U ⟶ gl2Q),
      (show U ⟶ gl2TrivialTwist.obj from
        (gl2TrivialTwist.π.app (op U)).hom (Quot.mk _ (1, g))) ≫ e.hom = g := by
  refine ⟨Iso.refl _, inferInstanceAs (IsMonHom (𝟙 gl2Q)), fun g => ?_⟩
  change (1 * g * 1⁻¹) ≫ 𝟙 gl2Q = g
  simp

end AlgebraicGeometry.Scheme.WeylGroupExample

namespace AlgebraicGroup.WeylGroupExample

open AlgebraicGeometry

variable {X : Scheme.{u}} {x : X.GeometricPoint} {Out : Type*} [Group Out] [TopologicalSpace Out]
  [DiscreteTopology Out]

/-- Characterisation: a pointed quasi-split form has open kernel in `π_1(X, x)`. -/
theorem PointedQuasiSplitForm.isOpen_ker (ρ : PointedQuasiSplitForm X x Out) :
    IsOpen {σ : X.EtaleFundamentalGroup x | ρ σ = 1} :=
  (isOpen_discrete {1}).preimage ρ.continuous

/-- Degenerate: for trivial `Out` there is exactly one pointed form, the trivial one. -/
theorem PointedQuasiSplitForm.nonempty_unique [Subsingleton Out] :
    Nonempty (Unique (PointedQuasiSplitForm X x Out)) :=
  ⟨{ default := 1, uniq := fun _ => ContinuousMonoidHom.ext fun _ => Subsingleton.elim _ _ }⟩

/-- The geometric point `Spec ℚ̄ → Spec ℚ` (test object). -/
def qbarPoint : (Spec (.of ℚ)).GeometricPoint where
  field := AlgebraicClosure ℚ
  hom := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))

/-- The discrete topology on `S₂`. -/
instance : TopologicalSpace (Equiv.Perm (Fin 2)) := ⊥

instance : DiscreteTopology (Equiv.Perm (Fin 2)) := ⟨rfl⟩

/-- Test (the trivial form): the trivial pointed quasi-split form of `Spec ℚ` at `Spec ℚ̄`
with values in `Out = S₂`. -/
theorem trivialPointedForm_apply (σ : (Spec (.of ℚ)).EtaleFundamentalGroup qbarPoint) :
    (1 : PointedQuasiSplitForm (Spec (.of ℚ)) qbarPoint (Equiv.Perm (Fin 2))) σ = 1 := rfl

end AlgebraicGroup.WeylGroupExample

