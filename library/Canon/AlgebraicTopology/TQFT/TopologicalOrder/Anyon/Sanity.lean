import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon
import Canon.Lemmas.BraidRep.SmallRank.TLUniversal
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciRules
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

universe v u u₂ v₂ u₃

noncomputable section

namespace CategoryTheory

open MonoidalCategory Limits MonoidalCategory.MonoidalLeftAction

namespace MonoidalCategory

section Fusion

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

/-- No anyons in a disk with vacuum total charge: `V_{0,X;𝟙} = End(𝟙)` is one-dimensional. -/
theorem finrank_anyonSpace_zero_unit [IsFusionCategory ℂ C] (X : C) :
    Module.finrank ℂ (anyonSpace X (𝟙_ C) 0) = 1 :=
  IsFusionCategory.finrank_end_tensorUnit

end Fusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- One anyon of type `X` with total charge `t`: `V_{1,X;t} ≅ Hom(t, X)`. -/
theorem nonempty_anyonSpace_one_equiv (X t : C) :
    Nonempty (anyonSpace X t 1 ≃ₗ[ℂ] (t ⟶ X)) :=
  ⟨Linear.homCongr ℂ (Iso.refl t) (λ_ X)⟩

/-- On two anyons, `σ_1` postcomposes with the braiding `c_{X,X}` (not its inverse). -/
theorem braidStatistics_two_of [BraidedCategory C] (X t : C) (f : anyonSpace X t 2) :
    braidStatistics X t 2 (FreeGroup.of ⟨0, by decide⟩) f =
      f ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv := by
  show (𝟙 t ≫ f) ≫ ((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv) = _
  rw [Category.id_comp]

/-- Degenerate case: one anyon carries the trivial representation (`F_0` has no generators). -/
theorem braidStatistics_one [BraidedCategory C] (X t : C) : braidStatistics X t 1 = 1 :=
  FreeGroup.ext_hom _ _ fun i : Fin 0 => i.elim0

/-- On three anyons, `σ_1` braids the first two factors and is whiskered by `X` on the third. -/
theorem braidStatistics_three_of_zero [BraidedCategory C] (X t : C) (f : anyonSpace X t 3) :
    braidStatistics X t 3 (FreeGroup.of ⟨0, by decide⟩) f =
      f ≫ ((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv) ▷ X := by
  show (𝟙 t ≫ f) ≫ _ = _
  rw [Category.id_comp]; rfl

/-- The braid generators act on the anyon side:`ρ(σ_i)(h ≫ f) = h ≫ ρ(σ_i)(f)` for `h : t' ⟶ t`. -/
theorem braidStatistics_of_comp [BraidedCategory C] (X : C) {t t' : C} (n : ℕ) (i : Fin (n - 1))
    (h : t' ⟶ t) (f : anyonSpace X t n) :
    braidStatistics X t' n (FreeGroup.of i) (h ≫ f) =
      h ≫ braidStatistics X t n (FreeGroup.of i) f := by
  simp only [braidStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp, Category.assoc]

/-- The two-site embedding on two qudits is `R` itself (the qudit order is kept). -/
theorem _root_.Matrix.twoSiteAt_two {d : ℕ} (R : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    R.twoSiteAt 2 ⟨0, by decide⟩ = R := by
  ext c c'
  simp only [Matrix.twoSiteAt, Matrix.of_apply]
  rw [if_pos (by
    intro j h0 h1; exfalso
    fin_cases j
    · simp only [ne_eq, not_true_eq_false] at h0
    · simp only [zero_add, ne_eq, not_true_eq_false] at h1)]
  congr 1 <;> ext j <;> fin_cases j <;> rfl

/-- `ρ_X` on `⊕_a Hom(a, X^{⊗n})` sends the empty braid word to the identity. -/
theorem braidStatisticsTotal_one [BraidedCategory C] (X : C) (n : ℕ) :
    braidStatisticsTotal X n 1 = 1 := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp only [braidStatisticsTotal, map_one, LinearEquiv.coe_toLinearMap,
    LinearEquiv.piCongrRight_apply, LinearEquiv.coe_one, id_eq, Module.End.one_apply]

/-- `ρ_X` on `⊕_a Hom(a, X^{⊗n})` is multiplicative: `ρ_X(gh) = ρ_X(g) ρ_X(h)`. -/
theorem braidStatisticsTotal_mul [BraidedCategory C] (X : C) (n : ℕ)
    (g h : FreeGroup (Fin (n - 1))) :
    braidStatisticsTotal X n (g * h) = braidStatisticsTotal X n g * braidStatisticsTotal X n h := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp only [braidStatisticsTotal, map_mul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.piCongrRight_apply, LinearEquiv.mul_apply, Module.End.mul_apply]

end MonoidalCategory

section Boundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

variable {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  {hM : IsFiniteSemisimple ℂ C M ∧ IsIndecomposable C M}

/-- The trivial domain wall: the identity functor of `M` is a boundary defect `M → M`. -/
theorem BoundaryDefect.exists_functor_eq_id :
    ∃ F : BoundaryDefect C M M hM hM, F.functor = 𝟭 M :=
  ⟨⟨𝟭 M⟩, rfl⟩

/-- The trivial domain wall `F = 𝟭_M` has nonzero endomorphisms (`M` has a simple, so nonzero,
object): `End(F) ≠ 0` in the `ℂ`-linear category `Fun_C(M, M)`. -/
theorem BoundaryDefect.nontrivial_end_of_functor_eq_id (F : BoundaryDefect C M M hM hM)
    (hF : F.functor = 𝟭 M) : Nontrivial (F ⟶ F) := by
  obtain ⟨m, hm⟩ := hM.2.1
  refine ⟨⟨𝟙 F, 0, fun h => Simple.not_isZero m ?_⟩⟩
  have h' : 𝟙 (F.functor.obj m) = 0 := congrArg (fun η : F ⟶ F => η.natTrans.app m) h
  exact ((IsZero.iff_id_eq_zero _).2 h').of_iso (eqToIso (Functor.congr_obj hF m)).symm

end Boundary

namespace MonoidalCategory.GCrossedBraiding

variable {G : Type u₃} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [HasFiniteBiproducts C]

/-- For a fixed defect, `σ_1` on two copies is the crossing `c_{X,X}` followed by `u ⊗ 1`. -/
theorem fixedDefectStatistics_two_of (E : GCrossedBraiding ℂ G C) {g : G} {X : C}
    (hX : E.component g X) (hfix : ∀ h : G, Nonempty ((E.action.obj ⟨h⟩).obj X ≅ X))
    (u : (E.action.obj ⟨g⟩).obj X ≅ X) (t : C) (f : anyonSpace X t 2) :
    E.fixedDefectStatistics hX hfix u t 2 (FreeGroup.of ⟨0, by decide⟩) f =
      f ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ ((E.braiding hX X).hom ≫ u.hom ▷ X) ≫
        (α_ (𝟙_ C) X X).inv := by
  show (𝟙 t ≫ f) ≫ ((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ ((E.braiding hX X).hom ≫ u.hom ▷ X) ≫
      (α_ (𝟙_ C) X X).inv) = _
  rw [Category.id_comp]

/-- Degenerate case: one fixed defect carries the trivial representation (`F_0` is trivial). -/
theorem fixedDefectStatistics_one (E : GCrossedBraiding ℂ G C) {g : G} {X : C}
    (hX : E.component g X) (hfix : ∀ h : G, Nonempty ((E.action.obj ⟨h⟩).obj X ≅ X))
    (u : (E.action.obj ⟨g⟩).obj X ≅ X) (t : C) :
    E.fixedDefectStatistics hX hfix u t 1 = 1 :=
  FreeGroup.ext_hom _ _ fun i : Fin 0 => i.elim0

/-- The defect's generators act on the anyon side, commuting with maps into the total charge. -/
theorem fixedDefectStatistics_of_comp (E : GCrossedBraiding ℂ G C) {g : G} {X : C}
    (hX : E.component g X) (hfix : ∀ h : G, Nonempty ((E.action.obj ⟨h⟩).obj X ≅ X))
    (u : (E.action.obj ⟨g⟩).obj X ≅ X) {t t' : C} (n : ℕ) (i : Fin (n - 1)) (h : t' ⟶ t)
    (f : anyonSpace X t n) :
    E.fixedDefectStatistics hX hfix u t' n (FreeGroup.of i) (h ≫ f) =
      h ≫ E.fixedDefectStatistics hX hfix u t n (FreeGroup.of i) f := by
  simp only [fixedDefectStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp, Category.assoc]

end MonoidalCategory.GCrossedBraiding

end CategoryTheory

/-- A homeomorphism is trivial in `Homeo(Y)/Homeo(Y, L)` iff it preserves `L` setwise. -/
theorem Homeomorph.mk_eq_one_iff {Y : Type u} [TopologicalSpace Y] (L : Set Y) (f : Y ≃ₜ Y) :
    (QuotientGroup.mk f : (Y ≃ₜ Y) ⧸ Homeomorph.setStabilizer L) = QuotientGroup.mk 1 ↔
      f '' L = L := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]
  exact Iff.rfl

/-- The motion group of the empty link is trivial. -/
theorem MotionGroup.subsingleton_empty (Y : Type u) [TopologicalSpace Y] :
    Subsingleton (MotionGroup Y ∅) := by
  let := Homeomorph.arensTopology Y
  have : Subsingleton ((Y ≃ₜ Y) ⧸ Homeomorph.setStabilizer (∅ : Set Y)) :=
    ⟨fun a b => by
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      exact QuotientGroup.eq.2 (by show _ '' ∅ = ∅; exact Set.image_empty _)⟩
  have : Nonempty ((Y ≃ₜ Y) ⧸ Homeomorph.setStabilizer (∅ : Set Y)) := ⟨QuotientGroup.mk 1⟩
  infer_instance

namespace LoopBraidGroup

/-- `LB_1` is trivial (no generators). -/
theorem subsingleton_one : Subsingleton (LoopBraidGroup 1) := by
  have h : ∀ z : FreeGroup (Fin (1 - 1) ⊕ Fin (1 - 1)), z = 1 := fun z =>
    FreeGroup.induction_on z rfl (fun x => by rcases x with i | i <;> exact i.elim0)
      (fun x _ => by rcases x with i | i <;> exact i.elim0)
      (fun _ _ h₁ h₂ => by rw [h₁, h₂, one_mul])
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := PresentedGroup.mk_surjective _ a
  obtain ⟨b, rfl⟩ := PresentedGroup.mk_surjective _ b
  rw [h a, h b]

/-- The loop interchange `s_1 ∈ LB_2` is an involution. -/
theorem interchange_sq :
    (PresentedGroup.of (.inr ⟨0, by decide⟩) : LoopBraidGroup 2) ^ 2 = 1 := by
  rw [sq, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨_, rfl⟩))

/-- The loop interchange `s_1 ∈ LB_2` is nontrivial (detected by `LB_2 → ℤ/2`, `s ↦ 1`, `σ ↦ 0`). -/
theorem interchange_ne_one :
    (PresentedGroup.of (.inr ⟨0, by decide⟩) : LoopBraidGroup 2) ≠ 1 := by
  intro h
  let f : Fin (2 - 1) ⊕ Fin (2 - 1) → Multiplicative (ZMod 2) :=
    Sum.elim (fun _ => 1) (fun _ => Multiplicative.ofAdd 1)
  have hf : ∀ r ∈ loopBraidRels 2, FreeGroup.lift f r = 1 := by
    rintro r ((⟨i, rfl⟩ | ⟨i, j, hij, -⟩) | ⟨i, j, hij, -⟩)
    · simp only [map_mul, FreeGroup.lift_apply_of, f, Sum.elim_inr]; decide
    · have := j.2; omega
    · have := j.2; omega
  have := congrArg (PresentedGroup.toGroup hf) h
  rw [PresentedGroup.toGroup.of, map_one] at this
  exact absurd this (by decide)

/-- The first mixed relation `σ_1 σ_2 s_1 = s_2 σ_1 σ_2` holds in `LB_3`. -/
theorem mixed_relation :
    (PresentedGroup.of (.inl ⟨0, by decide⟩) * PresentedGroup.of (.inl ⟨1, by decide⟩) *
        PresentedGroup.of (.inr ⟨0, by decide⟩) : LoopBraidGroup 3) =
      PresentedGroup.of (.inr ⟨1, by decide⟩) * PresentedGroup.of (.inl ⟨0, by decide⟩) *
        PresentedGroup.of (.inl ⟨1, by decide⟩) := by
  simp only [PresentedGroup.of, ← map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)

end LoopBraidGroup

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

/-- In complex vector spaces, maps out of the unit object `ℂ` correspond to vectors, so
`Hom(𝟙, M)` has the dimension of `M`. -/
theorem finrank_unit_hom_moduleCat (M : ModuleCat.{0} ℂ) :
    Module.finrank ℂ (𝟙_ (ModuleCat.{0} ℂ) ⟶ M) = Module.finrank ℂ M :=
  ((ModuleCat.homLinearEquiv (S := ℂ)).trans (LinearMap.ringLmapEquivSelf ℂ ℂ M)).finrank_eq

/-- In complex vector spaces the `n`-fold tensor power of `X` has dimension `(dim X)^n`. -/
theorem finrank_tensorPow_moduleCat (X : ModuleCat.{0} ℂ) (n : ℕ) :
    Module.finrank ℂ (tensorPow X n : ModuleCat.{0} ℂ) = Module.finrank ℂ X ^ n := by
  induction n with
  | zero => exact (Module.finrank_self ℂ).trans (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ, ← ih]
    exact Module.finrank_tensorProduct

/-- In complex vector spaces, `n` anyons of type `X` in a disk with vacuum total charge have a
ground state space of dimension `(dim X)^n`: for `X = ℂ²` these are `n` qubits. -/
theorem finrank_anyonSpace_moduleCat (X : ModuleCat.{0} ℂ) (n : ℕ) :
    Module.finrank ℂ (anyonSpace X (𝟙_ (ModuleCat.{0} ℂ)) n) = Module.finrank ℂ X ^ n :=
  (finrank_unit_hom_moduleCat _).trans (finrank_tensorPow_moduleCat X n)

/-- Three qubits: `V_{3,ℂ²;𝟙}` has dimension `8`. -/
theorem finrank_anyonSpace_three_qubits :
    Module.finrank ℂ (anyonSpace (ModuleCat.of ℂ (Fin 2 → ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) 3) = 8 := by
  rw [finrank_anyonSpace_moduleCat]
  show Module.finrank ℂ (Fin 2 → ℂ) ^ 3 = 8
  rw [Module.finrank_fin_fun]
  norm_num

section Fibonacci

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The canonical isomorphism `X^{⊗n} ⊗ X ≅ X^{⊗(n+1)}` of the right-bracketed tensor powers
`BraidRep.tensorPow`, made of associators and unitors (support for the tests). -/
def rightPowSnoc (X : C) : (n : ℕ) → (BraidRep.tensorPow X n ⊗ X ≅ BraidRep.tensorPow X (n + 1))
  | 0 => λ_ X ≪≫ (ρ_ X).symm
  | n + 1 => α_ X (BraidRep.tensorPow X n) X ≪≫ whiskerLeftIso X (rightPowSnoc X n)

/-- The canonical isomorphism between the left-bracketed tensor power `tensorPow X n` and the
right-bracketed one `BraidRep.tensorPow X n` (support for the tests). -/
def tensorPowIsoRight (X : C) : (n : ℕ) → (tensorPow X n ≅ BraidRep.tensorPow X n)
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (tensorPowIsoRight X n) X ≪≫ rightPowSnoc X n

/-- The bracketing of the tensor power does not change the dimension of the space of `n` anyons
of type `X` with total charge `t`. -/
theorem finrank_anyonSpace_eq_rightPow [Preadditive C] [Linear ℂ C] (X t : C) (n : ℕ) :
    Module.finrank ℂ (anyonSpace X t n) = Module.finrank ℂ (t ⟶ BraidRep.tensorPow X n) :=
  (Linear.homCongr ℂ (Iso.refl t) (tensorPowIsoRight X n)).finrank_eq

open FSymbol.Fibonacci TensorCat BraidRep BraidRep.SmallRank

/-- The complex Fibonacci category is a fusion category. -/
instance fibonacciIsFusion : IsFusion ℂ (Fib complexDatum) :=
  Fib.isFusion complexDatum

/-- Fibonacci anyons. In the complex Fibonacci category, a unitary modular category with the two
simple objects `1` and `τ` and `τ ⊗ τ ≅ 1 ⊕ τ`, the non-abelian anyon `τ` has the ground state
spaces of the Fibonacci numbers: with total charge `1` the spaces of `n = 1, …, 5` anyons `τ`
have the dimensions `0, 1, 1, 2, 3`, and with total charge `τ` the dimensions `1, 1, 2, 3, 5`. -/
theorem finrank_anyonSpace_fibonacci :
    IsUnitaryModular (Fib complexDatum) ∧ Simple (Fib.obj complexDatum 1) ∧
      (∀ n : Fin 5, Module.finrank ℂ
        (anyonSpace (Fib.obj complexDatum 1) (𝟙_ (Fib complexDatum)) (n + 1)) = ![0, 1, 1, 2, 3] n) ∧
      ∀ n : Fin 5, Module.finrank ℂ
        (anyonSpace (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (n + 1)) =
          ![1, 1, 2, 3, 5] n := by
  have hM : IsUnitaryModular (Fib complexDatum) := Fib.isUnitaryModular
  have hF : HasFusionRules ℂ FusionRules.fibonacci (Fib.obj complexDatum) :=
    Fib.hasFusionRules complexDatum
  have hT := isTLType_fibonacci hF
  obtain ⟨_, ζ, a, -, -, -, -, hb⟩ := hT.exists_pathBasis (by norm_num)
  have key : ∀ n ℓ : ℕ, 0 < ℓ → ℓ < 5 → (n + ℓ) % 2 = 0 →
      Module.finrank ℂ (anyonSpace (Fib.obj complexDatum 1)
        (Fib.obj complexDatum (fibonacciRow ℓ)) (n + 1)) = Fintype.card (JonesRep.Path 5 (n + 1) ℓ) := by
    intro n ℓ h0 hℓ hp
    obtain ⟨e, -⟩ := hb n ℓ h0 hℓ hp
    rw [finrank_anyonSpace_eq_rightPow, ← e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  obtain ⟨eu⟩ := hT.unit
  have unitCharge : ∀ n : ℕ, Module.finrank ℂ
      (anyonSpace (Fib.obj complexDatum 1) (𝟙_ (Fib complexDatum)) n) =
        Module.finrank ℂ (anyonSpace (Fib.obj complexDatum 1) (Fib.obj complexDatum 0) n) :=
    fun n => (Linear.homCongr ℂ eu.symm (Iso.refl (tensorPow (Fib.obj complexDatum 1) n))).finrank_eq
  refine ⟨hM, hT.simple_gen (by norm_num), ?_, ?_⟩
  · intro n
    fin_cases n
    · exact (unitCharge 1).trans ((key 0 4 (by norm_num) (by norm_num) (by norm_num)).trans
        (by decide +kernel))
    · exact (unitCharge 2).trans ((key 1 1 (by norm_num) (by norm_num) (by norm_num)).trans
        (by decide +kernel))
    · exact (unitCharge 3).trans ((key 2 4 (by norm_num) (by norm_num) (by norm_num)).trans
        (by decide +kernel))
    · exact (unitCharge 4).trans ((key 3 1 (by norm_num) (by norm_num) (by norm_num)).trans
        (by decide +kernel))
    · exact (unitCharge 5).trans ((key 4 4 (by norm_num) (by norm_num) (by norm_num)).trans
        (by decide +kernel))
  · intro n
    fin_cases n
    · exact (key 0 2 (by norm_num) (by norm_num) (by norm_num)).trans (by decide +kernel)
    · exact (key 1 3 (by norm_num) (by norm_num) (by norm_num)).trans (by decide +kernel)
    · exact (key 2 2 (by norm_num) (by norm_num) (by norm_num)).trans (by decide +kernel)
    · exact (key 3 3 (by norm_num) (by norm_num) (by norm_num)).trans (by decide +kernel)
    · exact (key 4 2 (by norm_num) (by norm_num) (by norm_num)).trans (by decide +kernel)

end Fibonacci

end MonoidalCategory

end CategoryTheory
