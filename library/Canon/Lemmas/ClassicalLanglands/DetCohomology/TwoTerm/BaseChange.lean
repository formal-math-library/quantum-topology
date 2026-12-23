import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Algebra.Module.Projective

/-!
# Base change of resolutions and of the determinant line

When the module in degree `1` is projective, the cone of a resolution is split exact, so a
resolution stays a resolution after every change of ring, and the transition scalars are mapped
by the ring map. This gives the base change map of determinant lines.

## Main statements

* `DetCohomology.Approx.exists_splitting`: the splitting of the cone.
* `DetCohomology.Res.baseChange`, `DetCohomology.detLineBaseChange`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [Module R M₀] [Module R M₁] {d : M₀ →ₗ[R] M₁}

namespace Approx

/-- A contraction of the cone of an approximation. -/
structure Splitting (a : Approx d) where
  /-- The section into degree `0` of the target. -/
  s₀ : M₁ →ₗ[R] M₀
  /-- The section into degree `1` of the source. -/
  s₁ : M₁ →ₗ[R] Fin a.cx.rk₁ → R
  /-- The retraction from degree `0` of the target. -/
  r₀ : M₀ →ₗ[R] Fin a.cx.rk₀ → R
  /-- The retraction from degree `1` of the source. -/
  r₁ : (Fin a.cx.rk₁ → R) →ₗ[R] Fin a.cx.rk₀ → R
  sect : ∀ m, a.ψ₁ (s₁ m) - d (s₀ m) = m
  retr : ∀ x, r₀ (a.ψ₀ x) + r₁ (a.cx.d *ᵥ x) = x
  left₀ : ∀ m, a.ψ₀ (r₀ m) - s₀ (d m) = m
  right₀ : ∀ y, a.ψ₀ (r₁ y) + s₀ (a.ψ₁ y) = 0
  left₁ : ∀ m, a.cx.d *ᵥ r₀ m - s₁ (d m) = 0
  right₁ : ∀ y, a.cx.d *ᵥ r₁ y + s₁ (a.ψ₁ y) = y

/-- A split approximation is a resolution. -/
theorem Splitting.isQuis {a : Approx d} (s : a.Splitting) : a.IsQuis := by
  refine ⟨fun x hx h => ?_, fun m hm => ⟨s.r₀ m, ?_, ?_⟩, fun y m h => ⟨s.r₁ y + s.r₀ m, ?_⟩,
    fun m => ⟨s.s₁ m, -s.s₀ m, ?_⟩⟩
  · rw [← s.retr x, hx, h, map_zero, map_zero, add_zero]
  · simpa [hm] using s.left₁ m
  · simpa [hm] using s.left₀ m
  · rw [mulVec_add]
    conv_rhs => rw [← s.right₁ y]
    rw [h, sub_eq_zero.1 (s.left₁ m)]
  · rw [map_neg, ← sub_eq_add_neg, s.sect]

/-- The cone of a resolution of a complex with projective degree `1` splits. -/
theorem exists_splitting [Module.Projective R M₁] {a : Approx d} (ha : a.IsQuis) :
    Nonempty a.Splitting := by
  let π : (Fin a.cx.rk₁ → R) × M₀ →ₗ[R] M₁ := a.ψ₁.coprod (-d)
  have hπ : Function.Surjective π := fun m => by
    obtain ⟨y, n, rfl⟩ := ha.surj₁ m
    exact ⟨(y, -n), by simp [π]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hσ' : ∀ m, a.ψ₁ (σ m).1 - d (σ m).2 = m := fun m => by
    simpa [π, sub_eq_add_neg] using LinearMap.congr_fun hσ m
  have key : ∀ y m, ∃! x, a.cx.d *ᵥ x = y - (σ (a.ψ₁ y - d m)).1 ∧
      a.ψ₀ x = m - (σ (a.ψ₁ y - d m)).2 := by
    intro y m
    have h : a.ψ₁ (y - (σ (a.ψ₁ y - d m)).1) = d (m - (σ (a.ψ₁ y - d m)).2) := by
      have e := hσ' (a.ψ₁ y - d m)
      generalize σ (a.ψ₁ y - d m) = p at e ⊢
      rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact e.symm
    obtain ⟨x, hx⟩ := ha.inj₁ _ _ h
    obtain ⟨z, hz, hz'⟩ := ha.surj₀ (m - (σ (a.ψ₁ y - d m)).2 - a.ψ₀ x) (by
      rw [map_sub, a.comm, hx, ← h, sub_self])
    refine ⟨x + z, ⟨by rw [mulVec_add, hz, add_zero, hx], by
      rw [map_add, hz', add_sub_cancel]⟩, fun w hw => sub_eq_zero.1 (ha.inj₀ _ ?_ ?_)⟩
    · rw [mulVec_sub, mulVec_add, hz, add_zero, hw.1, hx, sub_self]
    · rw [map_sub, map_add, hz', hw.2, add_sub_cancel, sub_self]
  choose r hr hr' using fun y m => key y m
  have hlin : ∀ y y' m m' (c : R), r (c • y + y') (c • m + m') = c • r y m + r y' m' := by
    intro y y' m m' c
    refine (hr' _ _ _ ⟨?_, ?_⟩).symm
    · rw [mulVec_add, mulVec_smul, (hr y m).1, (hr y' m').1]
      simp [smul_sub]
      abel
    · rw [map_add, map_smul, (hr y m).2, (hr y' m').2]
      simp only [map_add, map_smul, map_sub, smul_sub, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub]
      abel
  have h0 : r 0 0 = 0 := (hr' 0 0 0 ⟨by simp, by simp⟩).symm
  let ρ : (Fin a.cx.rk₁ → R) × M₀ →ₗ[R] Fin a.cx.rk₀ → R :=
    { toFun := fun p => r p.1 p.2
      map_add' := fun p q => by simpa using hlin p.1 q.1 p.2 q.2 1
      map_smul' := fun c p => by simpa [h0] using hlin p.1 0 p.2 0 c }
  refine ⟨{
    s₀ := (LinearMap.snd R _ _).comp σ
    s₁ := (LinearMap.fst R _ _).comp σ
    r₀ := ρ.comp (LinearMap.inr R _ _)
    r₁ := ρ.comp (LinearMap.inl R _ _)
    sect := hσ'
    retr := fun x => ?_
    left₀ := fun m => ?_
    right₀ := fun y => ?_
    left₁ := fun m => ?_
    right₁ := fun y => ?_ }⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    refine (hr' _ _ x ⟨?_, ?_⟩).symm
    · simp [a.comm]
    · simp [a.comm]
  · simpa [ρ, sub_eq_iff_eq_add] using (hr 0 m).2
  · simpa [ρ, ← eq_neg_iff_add_eq_zero] using (hr y 0).2
  · simpa [ρ, sub_eq_iff_eq_add] using (hr 0 m).1
  · simpa [ρ, ← eq_sub_iff_add_eq] using (hr y 0).1

end Approx

variable {S : Type u} [CommRing S] [Algebra R S] {N₀ N₁ : Type v} [AddCommGroup N₀]
  [AddCommGroup N₁] [Module R N₀] [Module R N₁] [Module S N₀] [Module S N₁]
  [IsScalarTower R S N₀] [IsScalarTower R S N₁] {j₀ : M₀ →ₗ[R] N₀} {j₁ : M₁ →ₗ[R] N₁}
  {d' : N₀ →ₗ[S] N₁}

/-- The approximation over `S` obtained from one over `R`. -/
noncomputable abbrev Approx.baseChange (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (a : Approx d) :
    Approx d' where
  cx := a.cx.map (algebraMap R S)
  ψ₀ := ofColumns fun i => j₀ (a.ψ₀ (Pi.single i 1))
  ψ₁ := ofColumns fun i => j₁ (a.ψ₁ (Pi.single i 1))
  comm x := by
    refine LinearMap.congr_fun (ext_single (f := d'.comp (ofColumns _))
      (g := (ofColumns _).comp (toLin' (a.cx.map (algebraMap R S)).d)) fun i => ?_) x
    rw [LinearMap.comp_apply, ofColumns_single, hj, a.comm, LinearMap.comp_apply, toLin'_apply,
      mulVec_single_one, ← mulVec_single_one]
    nth_rw 1 [pi_eq_sum_univ' (a.cx.d *ᵥ Pi.single i 1)]
    nth_rw 1 [pi_eq_sum_univ' ((a.cx.map (algebraMap R S)).d *ᵥ Pi.single i 1)]
    simp [map_sum, ofColumns_single, algebraMap_smul]

/-- Extends a vector of `R` to one of `S`. -/
def extendVec (S : Type u) [CommRing S] [Algebra R S] {n : ℕ} :
    (Fin n → R) →ₗ[R] Fin n → S :=
  (Algebra.linearMap R S).compLeft (Fin n)

/-- Base change commutes with the maps to the target. -/
theorem ofColumns_extendVec {n : ℕ} {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] (j : M →ₗ[R] N) (ψ : (Fin n → R) →ₗ[R] M)
    (x : Fin n → R) :
    ofColumns (fun i => j (ψ (Pi.single i 1))) (extendVec S x) = j (ψ x) := by
  refine LinearMap.congr_fun (ext_single
    (f := ((ofColumns fun i => j (ψ (Pi.single i 1))).restrictScalars R).comp (extendVec S))
    (g := j.comp ψ) fun i => ?_) x
  have : extendVec S (Pi.single i (1 : R)) = Pi.single i (1 : S) := by
    ext k
    rcases eq_or_ne k i with rfl | h <;> simp [extendVec, *]
  rw [LinearMap.comp_apply, this, LinearMap.restrictScalars_apply, ofColumns_single,
    LinearMap.comp_apply]

/-- A matrix of `R` acts on extended vectors through its image in `S`. -/
theorem map_mulVec_extendVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    A.map (algebraMap R S) *ᵥ extendVec S x = extendVec S (A *ᵥ x) := by
  ext i
  simp [extendVec, mulVec, dotProduct, map_sum]

/-- The coordinate vectors over `R` base change to those over `S`. -/
theorem isBaseChange_extendVec (n : ℕ) : IsBaseChange S (extendVec (R := R) S (n := n)) :=
  IsBaseChange.finitePow _ (IsBaseChange.linearMap R S)

/-- A split approximation stays split after base change. -/
theorem Approx.Splitting.baseChange (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (h₀ : IsBaseChange S j₀)
    (h₁ : IsBaseChange S j₁) {a : Approx d} (s : a.Splitting) :
    Nonempty (a.baseChange (d' := d') hj).Splitting := by
  let s₀ := h₁.lift (j₀.comp s.s₀)
  let s₁ := h₁.lift ((extendVec S).comp s.s₁)
  let r₀ := h₀.lift ((extendVec S).comp s.r₀)
  let r₁ := (isBaseChange_extendVec (R := R) (S := S) a.cx.rk₁).lift ((extendVec S).comp s.r₁)
  have e₀ : ∀ m, s₀ (j₁ m) = j₀ (s.s₀ m) := h₁.lift_eq _
  have e₁ : ∀ m, s₁ (j₁ m) = extendVec S (s.s₁ m) := h₁.lift_eq _
  have e₂ : ∀ m, r₀ (j₀ m) = extendVec S (s.r₀ m) := h₀.lift_eq _
  have e₃ : ∀ y, r₁ (extendVec S y) = extendVec S (s.r₁ y) :=
    (isBaseChange_extendVec (R := R) (S := S) a.cx.rk₁).lift_eq _
  let b := a.baseChange (d' := d') hj
  have f₀ : ∀ x, b.ψ₀ (extendVec S x) = j₀ (a.ψ₀ x) := ofColumns_extendVec j₀ a.ψ₀
  have f₁ : ∀ x, b.ψ₁ (extendVec S x) = j₁ (a.ψ₁ x) := ofColumns_extendVec j₁ a.ψ₁
  have k₁ := h₁.algHom_ext (b.ψ₁.comp s₁ - d'.comp s₀) LinearMap.id fun m => by
    simp [e₀, e₁, f₁, hj, ← map_sub, s.sect]
  have k₂ := (isBaseChange_extendVec (R := R) (S := S) a.cx.rk₀).algHom_ext
    (r₀.comp b.ψ₀ + r₁.comp (toLin' b.cx.d)) LinearMap.id fun x => by
      simp [f₀, e₂, b, map_mulVec_extendVec, e₃, ← map_add, s.retr]
  have k₃ := h₀.algHom_ext (b.ψ₀.comp r₀ - s₀.comp d') LinearMap.id fun m => by
    simp [e₀, e₂, f₀, hj, ← map_sub, s.left₀]
  have k₄ := (isBaseChange_extendVec (R := R) (S := S) a.cx.rk₁).algHom_ext (b.ψ₀.comp r₁ + s₀.comp b.ψ₁) 0
    fun y => by simp [e₀, e₃, f₀, f₁, ← map_add, s.right₀]
  have k₅ := h₀.algHom_ext ((toLin' b.cx.d).comp r₀ - s₁.comp d') 0 fun m => by
    simp [e₁, e₂, b, hj, map_mulVec_extendVec, ← map_sub, s.left₁]
  have k₆ := (isBaseChange_extendVec (R := R) (S := S) a.cx.rk₁).algHom_ext
    ((toLin' b.cx.d).comp r₁ + s₁.comp b.ψ₁) LinearMap.id fun y => by
      simp [e₁, e₃, f₁, b, map_mulVec_extendVec, ← map_add, s.right₁]
  exact ⟨{
    s₀ := s₀
    s₁ := s₁
    r₀ := r₀
    r₁ := r₁
    sect := LinearMap.congr_fun k₁
    retr := LinearMap.congr_fun k₂
    left₀ := LinearMap.congr_fun k₃
    right₀ := LinearMap.congr_fun k₄
    left₁ := LinearMap.congr_fun k₅
    right₁ := LinearMap.congr_fun k₆ }⟩

variable [Module.Projective R M₁]

/-- The base change of a resolution. -/
noncomputable abbrev Res.baseChange (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (h₀ : IsBaseChange S j₀)
    (h₁ : IsBaseChange S j₁) (a : Res d) : Res d' :=
  ⟨a.1.baseChange hj, ((Approx.exists_splitting a.2).some.baseChange hj h₀ h₁).some.isQuis⟩

/-- Transition scalars are mapped by the ring map. -/
theorem transition_baseChange (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (h₀ : IsBaseChange S j₀)
    (h₁ : IsBaseChange S j₁) (a b : Res d) :
    transition (a.baseChange hj h₀ h₁) (b.baseChange hj h₀ h₁) =
      algebraMap R S (transition a b) := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 b.1 b.2
  have hl : Approx.IsLift (a.baseChange hj h₀ h₁).1 (b.baseChange hj h₀ h₁).1
      (f.map (algebraMap R S)) (ofColumns fun i => j₀ (h (Pi.single i 1))) := by
    constructor
    · refine LinearMap.congr_fun ((isBaseChange_extendVec (R := R) (S := S) a.1.cx.rk₀).algHom_ext
        ((b.baseChange hj h₀ h₁).1.ψ₀.comp (toLin' (f.map (algebraMap R S)).f₀))
        ((a.baseChange hj h₀ h₁).1.ψ₀ + (ofColumns fun i => j₀ (h (Pi.single i 1))).comp
          (toLin' (a.baseChange hj h₀ h₁).1.cx.d)) fun x => ?_)
      simp [TwoTerm.Hom.map, map_mulVec_extendVec, ofColumns_extendVec, hf.1]
    · refine LinearMap.congr_fun ((isBaseChange_extendVec (R := R) (S := S) a.1.cx.rk₁).algHom_ext
        ((b.baseChange hj h₀ h₁).1.ψ₁.comp (toLin' (f.map (algebraMap R S)).f₁))
        ((a.baseChange hj h₀ h₁).1.ψ₁ + d'.comp (ofColumns fun i => j₀ (h (Pi.single i 1))))
        fun y => ?_)
      simp [TwoTerm.Hom.map, map_mulVec_extendVec, ofColumns_extendVec, hf.2, hj]
  rw [← det_eq_transition hl, ← det_eq_transition hf,
    TwoTerm.Hom.det_map (Approx.isQuis_of_isLift a.2 b.2 hf)]

/-- The base change of determinant lines, semilinear over the ring map and computed at the base
change of any resolution. -/
noncomputable def detLineBaseChange (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (h₀ : IsBaseChange S j₀)
    (h₁ : IsBaseChange S j₁) (c : Res d) : detLine d →ₛₗ[algebraMap R S] detLine d' where
  toFun ω := (detLineEquiv (c.baseChange hj h₀ h₁)).symm (algebraMap R S (ω.1 c))
  map_add' ω η := by simp
  map_smul' r ω := by
    rw [← map_smul]
    simp

/-- The base change map sends the value at a resolution to the value at its base change. -/
theorem detLineBaseChange_apply (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (h₀ : IsBaseChange S j₀)
    (h₁ : IsBaseChange S j₁) (c : Res d) (ω : detLine d) (a : Res d) :
    (detLineBaseChange hj h₀ h₁ c ω).1 (a.baseChange hj h₀ h₁) = algebraMap R S (ω.1 a) := by
  rw [detLine_apply ω c a, map_mul, ← transition_baseChange hj h₀ h₁]
  rfl

end DetCohomology
