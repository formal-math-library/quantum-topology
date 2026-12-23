import Canon.Lemmas.AltlandZirnbauer.MajoranaModes
import Canon.Lemmas.AltlandZirnbauer.ModeEnds
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Kitaev's Majorana form of the eight real classes

A system of a real class is cut out of real modes `ℝ^n` with anticommuting matrices of squares
`1` and `-1`, and all such modes occur.

## Main results

* `AltlandZirnbauer.ModeSymm.givesClass_real`: the induction, two generators at a time.
* `AltlandZirnbauer.ClassSpace.biTotal_clifford`: the dictionary.
-/

noncomputable section

namespace AltlandZirnbauer

open FreeFermion
open scoped InnerProductSpace

namespace ModeSymm

variable {κ E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {a : ℤˣ} {m : ℕ}

/-- The index of the class of the families with these symmetries. -/
def index (a c : ℤˣ) (s : Fin m → ℤˣ) : ZMod 8 :=
  3 - 2 * ((a : ℤ) : ZMod 8) - ((c : ℤ) : ZMod 8) + ((c : ℤ) : ZMod 8) * ∑ i, ((s i : ℤ) : ZMod 8)

/-- Extensions compose. -/
theorem Extends.trans [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] {s : Fin (m + 2) → ℤˣ}
    {c : ℤˣ} {L : CartanLabel} {V : ClassSpace L} (D : ModeSymm κ E a s)
    {D' : ModeSymm κ E' a fun i => s i.succ.succ} (h : D'.Extends c V) (ι : E' →ₗᵢ[ℂ] E)
    (hι : (∀ x, x ∈ Set.range ι ↔ D.f 0 (D.f 1 x) = Complex.I • x) ∧
      (∀ t y, ι (D'.J t y) = D.J t (ι y)) ∧ ∀ i y, ι (D'.f i y) = D.f i.succ.succ (ι y)) :
    D.Extends c V := by
  obtain ⟨j, φ, hj, hφ⟩ := h
  obtain ⟨ψ, hι, hψ⟩ := exists_extension D D' ι hι.1 hι.2.1 hι.2.2
  refine ⟨ι.comp j, ψ ∘ₗ φ, fun B v => (hι _ _).trans (congrArg ι (hj B v)), fun A => ?_⟩
  rw [hψ]
  refine ⟨fun ⟨H', h', hA⟩ => ?_,
    fun ⟨H, h, hA⟩ => ⟨fun k => φ (H k), (hφ _).2 ⟨H, h, fun _ => rfl⟩, hA⟩⟩
  obtain ⟨H, h, hH⟩ := (hφ _).1 h'
  exact ⟨H, h, fun k => by rw [hA, hH]; rfl⟩

/-- Symmetries with the same gapped families extend the same systems. -/
theorem Extends.congr {s s' : Fin m → ℤˣ} {a' c c' : ℤˣ} {L : CartanLabel} {V : ClassSpace L}
    {D : ModeSymm κ E a s} (h : D.Extends c V) (D' : ModeSymm κ E a' s')
    (hD : ∀ {K : Type} [Neg K] (H : K → (E →L[ℂ] E)), D.IsGapped c H ↔ D'.IsGapped c' H) :
    D'.Extends c' V := by
  obtain ⟨j, φ, hj, hφ⟩ := h
  exact ⟨j, φ, hj, fun A => by rw [← hD, hφ]⟩

/-- The gapped families with such symmetries are those of the systems of the class `L`: every system
of the class and all such symmetries occur. -/
def GivesClass (κ : Type) (a c : ℤˣ) (s : Fin m → ℤˣ) (L : CartanLabel) : Prop :=
  (∀ V : ClassSpace L, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : FiniteDimensional ℂ E) (D : ModeSymm κ E a s), D.Extends c V) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (D : ModeSymm κ E a s), ∃ V : ClassSpace L, D.Extends c V

/-- Two involutions that an antiunitary passes with opposite signs do not change the class. -/
theorem GivesClass.add_two {c : ℤˣ} {s : Fin (m + 2) → ℤˣ} {L : CartanLabel}
    (h : GivesClass κ a c (fun i => s i.succ.succ) L) (hs : κ → s 1 = -s 0) :
    GivesClass κ a c s L := by
  refine ⟨fun V => ?_, fun E _ _ _ D => ?_⟩
  · obtain ⟨E', _, _, _, D', h⟩ := h.1 V
    obtain ⟨E, i₁, i₂, i₃, D, ι, hι⟩ := exists_double hs D'
    exact ⟨E, i₁, i₂, i₃, D, h.trans D ι hι⟩
  · obtain ⟨E', _, _, _, D', ι, hι⟩ := exists_cut hs D
    obtain ⟨V, h⟩ := h.2 E' D'
    exact ⟨V, h.trans D ι hι⟩

/-- An antiunitary and Clifford generators describe the real class of their index. -/
theorem givesClass_real {L : RealLabel} (m : ℕ) (a c : ℤˣ) (s : Fin m → ℤˣ)
    (hL : (CartanLabel.real L).degree = .inl (index a c s)) :
    GivesClass Unit a c s (.real L) := by
  induction m using Nat.twoStepInduction generalizing a c with
  | zero =>
    obtain ⟨h₁, h₂⟩ := ends_zero (a := a) c s (L := L) (by simpa [index] using hL)
    exact ⟨fun V => ⟨V.carrier, _, _, V.finiteDimensional, h₁ V⟩, h₂⟩
  | one =>
    obtain ⟨h₁, h₂⟩ := ends_one (a := a) c s (L := L) (by simpa [index] using hL)
    exact ⟨fun V => ⟨V.carrier, _, _, V.finiteDimensional, h₁ V⟩, h₂⟩
  | more m ih _ =>
    have key : ∀ (a c : ℤˣ) (s : Fin (m + 2) → ℤˣ), s 1 = -s 0 →
        (CartanLabel.real L).degree = .inl (index a c s) → GivesClass Unit a c s (.real L) :=
      fun a c s hs hL => (ih a c (fun i => s i.succ.succ) (by
        rw [hL, index, index, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hs]
        simp)).add_two fun _ => hs
    rcases Int.units_eq_one_or (s 0 * s 1) with h | h
    · have h1 : s 1 = s 0 := (by decide : ∀ x y : ℤˣ, x * y = 1 → y = x) _ _ h
      set s' : Fin (m + 2) → ℤˣ := fun l => if l = 0 then s 0 else -s l with hs'
      have h0' : s' 0 = s 0 := if_pos rfl
      have hne : ∀ l ≠ 0, s' l = -s l := fun l hl => if_neg hl
      have h1' : s' 1 = -s 0 := (hne 1 (by simp)).trans (by rw [h1])
      obtain ⟨h₁, h₂⟩ := key (s 0 * a) (-c) s' (by rw [h1', h0']) (by
        have e : ∀ a c t : ℤˣ, (3 : ZMod 8) - 2 * (((t * a : ℤˣ) : ℤ) : ZMod 8) -
            (((-c : ℤˣ) : ℤ) : ZMod 8) = 3 - 2 * ((a : ℤ) : ZMod 8) - ((c : ℤ) : ZMod 8) +
              2 * (((c : ℤ) : ZMod 8) * ((t : ℤ) : ZMod 8)) := by decide
        rw [hL, index, index, e, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m), Fin.succ_zero_eq_one, h0',
          h1', h1]
        simp only [hne _ (Fin.succ_ne_zero _)]
        simp
        ring)
      refine ⟨fun V => ?_, fun E _ _ _ D => ?_⟩
      · obtain ⟨E, i₁, i₂, i₃, D', h⟩ := h₁ V
        obtain ⟨D, hD⟩ := D'.exists_turn (a' := a) (s' := s) 0
          (by rw [h0', ← mul_assoc, Int.units_mul_self, one_mul]) h0'.symm
          fun l hl => by rw [hne l hl, neg_neg]
        exact ⟨E, i₁, i₂, i₃, D, h.congr D fun H => by rw [hD, neg_neg]⟩
      · obtain ⟨D', hD⟩ := D.exists_turn (s' := s') 0 rfl h0' hne
        obtain ⟨V, h⟩ := h₂ E D'
        exact ⟨V, h.congr D fun H => (hD c H).symm⟩
    · exact key a c s ((by decide : ∀ x y : ℤˣ, x * y = -1 → y = -x) _ _ h) hL

end ModeSymm

open Matrix

/-- Kitaev's families for real Clifford generators: skew-Hermitian invertible matrices `A(k)` with
`A(k)* = A(-k)` that anticommute with every generator. -/
def IsKitaev {n m : ℕ} (e : Fin m → Matrix (Fin n) (Fin n) ℝ) {K : Type} [Neg K]
    (A : K → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k, (A k)ᴴ = -A k ∧ IsUnit (A k) ∧ (A k).map (starRingEnd ℂ) = A (-k) ∧
    ∀ i, (e i).map (fun x : ℝ => (x : ℂ)) * A k = -(A k * (e i).map (fun x : ℝ => (x : ℂ)))

/-- In coordinates the gapped families are the families of Hermitian invertible matrices that
anticommute with the matrices of the involutions and that the antiunitaries exchange. -/
theorem ModeSymm.isGapped_iff_matrix {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n m : ℕ} {a : ℤˣ} {s : Fin m → ℤˣ} (D : ModeSymm κ E a s) (c : ℤˣ)
    (u : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) {F : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i x, (u (D.f i x)).ofLp = F i *ᵥ (u x).ofLp) {K : Type} [Neg K]
    (X : K → Matrix (Fin n) (Fin n) ℂ) (H : K → (E →L[ℂ] E))
    (hH : ∀ k x, u (H k x) = toEuclideanCLM (𝕜 := ℂ) (X k) (u x)) :
    D.IsGapped c H ↔ (∀ k, (X k)ᴴ = X k ∧ IsUnit (X k) ∧ ∀ i, F i * X k = -(X k * F i)) ∧
      ∀ t k x, D.J t (H k x) = sgn c • H (-k) (D.J t x) := by
  have hc : Function.Bijective fun x => (u x).ofLp :=
    (WithLp.equiv 2 _).bijective.comp u.bijective
  have hext : ∀ {M N : Matrix (Fin n) (Fin n) ℂ}, (∀ x, M *ᵥ (u x).ofLp = N *ᵥ (u x).ofLp) →
      M = N := fun h => Matrix.ext_of_mulVec_single fun j => by
    obtain ⟨x, hx⟩ := hc.2 (Pi.single j 1)
    exact hx ▸ h x
  have hH' : ∀ k x, (u (H k x)).ofLp = X k *ᵥ (u x).ofLp := fun k x => by
    rw [hH, Matrix.ofLp_toEuclideanCLM]
  have h1 : ∀ k, (H k : E →ₗ[ℂ] E).IsSymmetric ↔ (X k)ᴴ = X k := fun k => by
    rw [← IsHermitian, ← isSymmetric_toEuclideanLin_iff]
    refine ⟨fun h x y => ?_, fun h x y => ?_⟩
    · obtain ⟨x, rfl⟩ := u.surjective x
      obtain ⟨y, rfl⟩ := u.surjective y
      have h2 := h x y
      rw [← u.inner_map_map, ← u.inner_map_map x] at h2
      exact (congrArg (⟪·, _⟫_ℂ) (hH k x).symm).trans (h2.trans (congrArg (⟪_, ·⟫_ℂ) (hH k y)))
    · have h2 := h (u x) (u y)
      rw [← u.inner_map_map, ← u.inner_map_map x]
      exact (congrArg (⟪·, _⟫_ℂ) (hH k x)).trans (h2.trans (congrArg (⟪_, ·⟫_ℂ) (hH k y).symm))
  have h2 : ∀ k, Function.Bijective (H k) ↔ IsUnit (X k) := fun k => by
    have h : (fun x => (u x).ofLp) ∘ H k = (X k).mulVec ∘ fun x => (u x).ofLp :=
      funext fun x => hH' k x
    rw [← hc.of_comp_iff', h, hc.of_comp_iff]
    exact ⟨fun h => mulVec_injective_iff_isUnit.1 h.1,
      fun h => ⟨mulVec_injective_iff_isUnit.2 h, mulVec_surjective_iff_isUnit.2 h⟩⟩
  have h4 : ∀ i k, (∀ x, D.f i (H k x) = -H k (D.f i x)) ↔ F i * X k = -(X k * F i) :=
    fun i k => by
    have h : ∀ x, D.f i (H k x) = -H k (D.f i x) ↔
        (F i * X k) *ᵥ (u x).ofLp = (-(X k * F i)) *ᵥ (u x).ofLp := fun x => by
      rw [← hc.1.eq_iff]
      simp only [hf, hH', map_neg, WithLp.ofLp_neg, mulVec_mulVec, neg_mulVec]
    simp only [h]
    exact ⟨fun h => hext h, fun h x => by rw [h]⟩
  simp only [ModeSymm.IsGapped, h1, h2, h4]
  exact ⟨fun h => ⟨fun k => ⟨(h.1 k).1, (h.1 k).2, fun i => h.2.2 i k⟩, h.2.1⟩,
    fun h => ⟨fun k => ⟨(h.1 k).1, (h.1 k).2.1⟩, h.2, fun i k => (h.1 k).2.2 i⟩⟩

/-- In coordinates in which `J` is the conjugation and the involutions are multiples of real
matrices, the gapped families are Kitaev's. -/
theorem ModeSymm.isKitaev_iff {n m : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ε : Fin m → ℤˣ} (D : ModeSymm Unit E 1 ε)
    {e : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (u : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) {z : Fin m → ℂ} (hz : ∀ i, z i ≠ 0)
    (hJ : ∀ x, (u (D.J () x)).ofLp = star (u x).ofLp)
    (hf : ∀ i x, (u (D.f i x)).ofLp = z i • (e i).map (fun x : ℝ => (x : ℂ)) *ᵥ (u x).ofLp)
    {K : Type} [Neg K] (A : K → Matrix (Fin n) (Fin n) ℂ) (H : K → (E →L[ℂ] E))
    (hH : ∀ k x, u (H k x) = Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • A k) (u x)) :
    IsKitaev e A ↔ D.IsGapped (-1) H := by
  have hc : Function.Bijective fun x => (u x).ofLp :=
    (WithLp.equiv 2 _).bijective.comp u.bijective
  have hext : ∀ {M N : Matrix (Fin n) (Fin n) ℂ},
      (∀ x, M *ᵥ star (u x).ofLp = N *ᵥ star (u x).ofLp) → M = N :=
    fun h => Matrix.ext_of_mulVec_single fun j => by
      obtain ⟨x, hx⟩ := hc.2 (star (Pi.single j 1))
      have e := h x
      rwa [show (u x).ofLp = star (Pi.single j 1) from hx, star_star] at e
  have hH' : ∀ k x, (u (H k x)).ofLp = Complex.I • A k *ᵥ (u x).ofLp := fun k x => by
    rw [hH, Matrix.ofLp_toEuclideanCLM, smul_mulVec]
  have h1 : ∀ k, (Complex.I • A k)ᴴ = Complex.I • A k ↔ (A k)ᴴ = -A k := fun k => by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      smul_right_inj Complex.I_ne_zero, neg_eq_iff_eq_neg]
  have h2 : ∀ k, IsUnit (Complex.I • A k) ↔ IsUnit (A k) := fun k => by
    rw [← Units.val_mk0 Complex.I_ne_zero, ← Units.smul_def, isUnit_smul_iff]
  have h3 : ∀ k, (∀ x, D.J () (H k x) = sgn (-1) • H (-k) (D.J () x)) ↔
      (A k).map (starRingEnd ℂ) = A (-k) := fun k => by
    have h : ∀ x, D.J () (H k x) = sgn (-1) • H (-k) (D.J () x) ↔
        (A k).map (starRingEnd ℂ) *ᵥ star (u x).ofLp = A (-k) *ᵥ star (u x).ofLp := fun x => by
      have h' : star (A k *ᵥ (u x).ofLp) =
          (A k).map (starRingEnd ℂ) *ᵥ star (u x).ofLp := by rw [star_mulVec_eq, cj_true]
      rw [← hc.1.eq_iff]
      simp [hJ, hH', h', Complex.I_ne_zero]
    simp only [h]
    exact ⟨fun h => hext h, fun h x => by rw [h]⟩
  have h4 : ∀ i k, (z i • (e i).map (fun x : ℝ => (x : ℂ))) * (Complex.I • A k) =
      -((Complex.I • A k) * (z i • (e i).map (fun x : ℝ => (x : ℂ)))) ↔
      (e i).map (fun x : ℝ => (x : ℂ)) * A k = -(A k * (e i).map (fun x : ℝ => (x : ℂ))) :=
    fun i k => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm Complex.I, ← smul_neg,
      smul_right_inj (mul_ne_zero (hz i) Complex.I_ne_zero)]
  rw [D.isGapped_iff_matrix (-1) u (F := fun i => z i • (e i).map fun x : ℝ => (x : ℂ))
    (fun i x => by rw [hf, smul_mulVec]) (fun k => Complex.I • A k) H hH]
  simp only [IsKitaev, h1, h2, h4]
  exact ⟨fun h => ⟨fun k => ⟨(h k).1, (h k).2.1, (h k).2.2.2⟩, fun _ k => (h3 k).2 (h k).2.2.1⟩,
    fun h k => ⟨(h.1 k).1, (h.1 k).2.1, (h3 k).1 (h.2 () k), (h.1 k).2.2⟩⟩

/-- Real Clifford generators on `ℝ^n` are such symmetries on `ℂ^n`. -/
theorem exists_modeSymm_of_clifford {n m : ℕ} (ε : Fin m → ℤˣ)
    (e : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ i, (e i)ᵀ = ((ε i : ℤ) : ℝ) • e i ∧ e i * e i = ((ε i : ℤ) : ℝ) • 1 ∧
      ∀ l ≠ i, e i * e l = -(e l * e i)) :
    ∃ D : ModeSymm Unit (EuclideanSpace ℂ (Fin n)) 1 ε,
      ∀ {K : Type} [Neg K] (A : K → Matrix (Fin n) (Fin n) ℂ), IsKitaev e A ↔
        D.IsGapped (-1) fun k => Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • A k) := by
  choose z hz0 hz hzc using fun i => ModeSymm.exists_sqrt_sgn (ε i)
  let r : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hr : ∀ i M, r (((ε i : ℤ) : ℝ) • M) = sgn (ε i) • r M := fun i M => by ext; simp [r]
  have hT : ∀ M N : Matrix (Fin n) (Fin n) ℂ, ∀ x, toEuclideanCLM (𝕜 := ℂ) M
      (toEuclideanCLM (𝕜 := ℂ) N x) = toEuclideanCLM (𝕜 := ℂ) (M * N) x := fun M N x => by
    rw [map_mul]; rfl
  let D : ModeSymm Unit (EuclideanSpace ℂ (Fin n)) 1 ε :=
    { J := fun _ =>
          { toFun := fun x => WithLp.toLp 2 (star x.ofLp)
            map_add' := fun x y => by simp
            map_smul' := fun c x => by ext; simp }
      f := fun i => (toEuclideanCLM (𝕜 := ℂ) (z i • r (e i))).toLinearMap
      inner_J := fun _ x y => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      J_J := fun _ x => by simp
      inner_f := fun i => isSymmetric_toEuclideanLin_iff.2 <| by
        have h : (r (e i))ᴴ = r (e i)ᵀ := by ext; simp [r]
        rw [IsHermitian, conjTranspose_smul, h, (he i).1, hr, smul_smul, Complex.star_def, hzc,
          mul_right_comm, sgn_mul_self, one_mul]
      f_f := fun i x => (hT _ _ x).trans <| by
        rw [smul_mul_smul_comm, hz, ← map_mul, (he i).2.1, hr, smul_smul, sgn_mul_self, map_one,
          one_smul, map_one]
        rfl
      f_anti := fun i l h x => (hT _ _ x).trans <| by
        rw [smul_mul_smul_comm, ← map_mul, (he i).2.2 l h.symm, map_neg, smul_neg, map_neg,
          mul_comm, map_mul, ← smul_mul_smul_comm]
        exact congrArg Neg.neg (hT _ _ x).symm
      f_J := fun i _ x => WithLp.ofLp_injective 2 <| by
        have h : (z i • r (e i)).map (starRingEnd ℂ) = sgn (ε i) • z i • r (e i) := by
          rw [smul_smul, ← hzc]
          ext; simp [r]
        show (z i • r (e i)) *ᵥ star x.ofLp = sgn (ε i) • star ((z i • r (e i)) *ᵥ x.ofLp)
        rw [star_mulVec_eq, cj_true, h, smul_mulVec _ (z i • r (e i)), smul_smul, sgn_mul_self,
          one_smul] }
  exact ⟨D, fun A => D.isKitaev_iff (e := e) (.refl ℂ _) hz0 (fun x => rfl)
    (fun i x => (smul_mulVec (z i) (r (e i)) x.ofLp :)) A _ fun k x => rfl⟩

/-- In a basis fixed by `J` the symmetries are real Clifford generators. -/
theorem ModeSymm.exists_clifford {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} {ε : Fin m → ℤˣ} (D : ModeSymm Unit E 1 ε) :
    ∃ (n : ℕ) (e : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ i, (e i)ᵀ = ((ε i : ℤ) : ℝ) • e i ∧ e i * e i = ((ε i : ℤ) : ℝ) • 1 ∧
        ∀ l ≠ i, e i * e l = -(e l * e i)) ∧
      ∀ {K : Type} [Neg K] (A : K → Matrix (Fin n) (Fin n) ℂ) (H : K → (E →L[ℂ] E)),
        (∀ k x, u (H k x) = Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • A k) (u x)) →
          (IsKitaev e A ↔ D.IsGapped (-1) H) := by
  have hJJ : ∀ x, D.J () (D.J () x) = x := fun x => by simpa using D.J_J () x
  let C : E ≃ₗᵢ⋆[ℂ] E := toAntiunitary (D.J ()) (D.inner_J ()) 1 (D.J_J ())
  obtain ⟨b, hb⟩ := exists_fixed_orthonormalBasis C hJJ
  have hJ : ∀ x, coord b (D.J () x) = star (coord b x) := coord_fixed b C hb
  let F : Fin m → Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
    fun i => matOf b b (D.f i)
  have hF : ∀ i x, F i *ᵥ coord b x = coord b (D.f i x) := fun i => matOf_mulVec b b (D.f i)
  -- the square roots of the signs
  choose z hz0 hz using fun i => ModeSymm.exists_sqrt_sgn (ε i)
  have hsm : ∀ (w : ℂ) x, coord b (w • x) = w • coord b x := fun w x => funext fun i => by
    simp [coord, inner_smul_right]
  have hconj : ∀ i, (F i).map (starRingEnd ℂ) = sgn (ε i) • F i := fun i =>
    eq_of_coord b fun x => by
    have h := congrArg (fun y => sgn (ε i) • coord b y) (D.f_J i () (D.J () x))
    rw [hJJ, hsm, hJ, ← hF, ← hF, hJ, star_mulVec_eq, star_star, cj_true, smul_smul, sgn_mul_self,
      one_smul] at h
    rw [← h, smul_mulVec]
  have hherm : ∀ i, (F i)ᴴ = F i := fun i => by
    ext l j
    simp only [F, matOf, conjTranspose_apply, Matrix.of_apply, Complex.star_def, inner_conj_symm]
    exact D.inner_f i _ _
  have hsq : ∀ i, F i * F i = 1 := fun i => eq_of_coord b fun x => by
    rw [← mulVec_mulVec, hF, hF, D.f_f, one_mulVec]
  have hanti : ∀ i l, i ≠ l → F i * F l = -(F l * F i) := fun i l h => eq_of_coord b fun x => by
    have h1 := hsm (-1) (D.f l (D.f i x))
    rw [neg_one_smul, neg_one_smul, ← D.f_anti i l h] at h1
    rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hF, hF, hF, hF, h1]
  -- the real matrices
  let e : Fin m → Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℝ :=
    fun i => ((z i)⁻¹ • F i).map Complex.re
  have he : ∀ i, (e i).map (fun x : ℝ => (x : ℂ)) = (z i)⁻¹ • F i := fun i => by
    ext l j
    refine Complex.conj_eq_iff_re.1 ?_
    have h := congrFun (congrFun (hconj i) l) j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, (hz i).2, h, mul_inv,
      inv_eq_of_mul_eq_one_left (sgn_mul_self _)]
    linear_combination (z i)⁻¹ * F i l j * sgn_mul_self (ε i)
  have hinj : ∀ {M N : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℝ},
      M.map (fun x : ℝ => (x : ℂ)) = N.map (fun x : ℝ => (x : ℂ)) → M = N := fun h =>
    Matrix.map_injective Complex.ofReal_injective h
  have hsmul : ∀ (w : ℤˣ) (M : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℝ),
      (((w : ℤ) : ℝ) • M).map (fun x : ℝ => (x : ℂ)) = sgn w • M.map fun x : ℝ => (x : ℂ) :=
    fun w M => by ext; simp
  have hmul : ∀ M N : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℝ,
      (M * N).map (fun x : ℝ => (x : ℂ)) = M.map (fun x : ℝ => (x : ℂ)) * N.map fun x : ℝ =>
        (x : ℂ) := fun M N => Matrix.map_mul (f := Complex.ofRealHom)
  refine ⟨_, e, b.repr, fun i => ⟨hinj ?_, hinj ?_, fun l hl => hinj ?_⟩, fun A H hH =>
    D.isKitaev_iff b.repr hz0 (fun x => ?_) (fun i x => ?_) A H hH⟩
  · have h : (F i)ᵀ = sgn (ε i) • F i := by
      rw [← hconj]
      conv_rhs => rw [← hherm i]
      ext; simp
    rw [hsmul, transpose_map, he, transpose_smul, h, smul_comm]
  · rw [hsmul, hmul, he, smul_mul_smul_comm, hsq, ← mul_inv, (hz i).1,
      inv_eq_of_mul_eq_one_left (sgn_mul_self _), Matrix.map_one _ (by simp) (by simp)]
  · rw [Matrix.map_neg _ (by simp), hmul, hmul, he, he, smul_mul_smul_comm, smul_mul_smul_comm,
      hanti i l hl.symm, smul_neg, mul_comm]
  · exact funext fun i => (b.repr_apply_apply _ i).trans ((congrFun (hJ x) i).trans
      (congrArg star (b.repr_apply_apply _ i).symm))
  · have h : ∀ y, (b.repr y).ofLp = coord b y := fun y => funext fun i => b.repr_apply_apply _ i
    rw [h, h, he, smul_mulVec, smul_inv_smul₀ (hz0 i), hF]

/-- Extension in coordinates: the matrices of the gapped families depend linearly on the admissible
families. -/
theorem ModeSymm.Extends.exists_matrix {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n m : ℕ} {a c : ℤˣ} {s : Fin m → ℤˣ} {D : ModeSymm κ E a s} {L : CartanLabel}
    {V : ClassSpace L} (h : D.Extends c V) (u : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    ∃ (j : V.carrier →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (φ : (V.carrier →L[ℂ] V.carrier) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      (∀ B v, φ B *ᵥ j v = j (B v)) ∧
        ∀ {K : Type} [Neg K] (X : K → Matrix (Fin n) (Fin n) ℂ), ∃ A : K → (E →L[ℂ] E),
          (∀ k x, u (A k x) = toEuclideanCLM (𝕜 := ℂ) (X k) (u x)) ∧
            ((∃ H, V.IsAdmissible H ∧ ∀ k, X k = φ (H k)) ↔ D.IsGapped c A) := by
  obtain ⟨j, φ, hj, hφ⟩ := h
  let U : E →L[ℂ] EuclideanSpace ℂ (Fin n) := u.toContinuousLinearEquiv
  let U' : EuclideanSpace ℂ (Fin n) →L[ℂ] E := u.symm.toContinuousLinearEquiv
  let M := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let ψ : (V.carrier →L[ℂ] V.carrier) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun B => M.symm (U ∘L φ B ∘L U')
      map_add' := fun B C => by
        rw [← map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun r B => by
        rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul]
        rfl }
  have hψ : ∀ B, M (ψ B) = U ∘L φ B ∘L U' := fun B => StarAlgEquiv.apply_symm_apply _ _
  refine ⟨u.toLinearIsometry.comp j, ψ, fun B v => ?_, fun {K} _ X =>
    ⟨fun k => U' ∘L M (X k) ∘L U, fun k x => u.apply_symm_apply _, ?_⟩⟩
  · have h : M (ψ B) (u (j v)) = u (j (B v)) := by
      rw [hψ, ← hj]
      exact congrArg (fun x => u (φ B x)) (u.symm_apply_apply (j v))
    exact congrArg WithLp.ofLp h
  · rw [hφ]
    refine exists_congr fun H => and_congr_right fun _ => forall_congr' fun k => ?_
    rw [← (EquivLike.injective M).eq_iff, hψ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]
      ext x
      exact (u.symm_apply_apply _).trans (congrArg (φ (H k)) (u.symm_apply_apply x))
    · rw [← h]
      ext x : 1
      exact ((u.apply_symm_apply _).trans
        (congrArg (M (X k)) (u.apply_symm_apply x))).symm

/-- Where the gapped families are Kitaev's, a system of the class is cut out of the modes. -/
theorem ModeSymm.Extends.exists_majorana {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n m : ℕ} {ε : Fin m → ℤˣ} {D : ModeSymm Unit E 1 ε} {L : CartanLabel} {V : ClassSpace L}
    (h : D.Extends (-1) V) (e : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (u : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (hD : ∀ {K : Type} [Neg K] (A : K → Matrix (Fin n) (Fin n) ℂ) (H : K → (E →L[ℂ] E)),
      (∀ k x, u (H k x) = Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • A k) (u x)) →
        (IsKitaev e A ↔ D.IsGapped (-1) H)) :
    ∃ (j : V.carrier →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (φ : (V.carrier →L[ℂ] V.carrier) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      (∀ B v, Complex.I • (φ B *ᵥ j v) = j (B v)) ∧
        ∀ {K : Type} [Neg K] (A : K → Matrix (Fin n) (Fin n) ℂ),
          (∃ H, V.IsAdmissible H ∧ ∀ k, A k = φ (H k)) ↔ IsKitaev e A := by
  obtain ⟨j, φ, hj, hφ⟩ := h.exists_matrix u
  have hI : ∀ M : Matrix (Fin n) (Fin n) ℂ, Complex.I • -Complex.I • M = M := fun M => by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨j, -Complex.I • φ, fun B v => ?_, fun A => ?_⟩
  · rw [← smul_mulVec, LinearMap.smul_apply, hI, hj]
  · obtain ⟨H, hH, h⟩ := hφ fun k => Complex.I • A k
    rw [hD A H hH, ← h]
    refine exists_congr fun H => and_congr_right fun _ => forall_congr' fun k => ?_
    rw [← smul_right_inj Complex.I_ne_zero, LinearMap.smul_apply, hI]

/-- Kitaev's Majorana form of the eight real classes.  Let `2 - ∑ ε` be the index of `L`.  Systems
`V` of class `L`, and real modes `ℝ^n` with anticommuting matrices `e i` of squares `ε i`, skew for
`-1` and symmetric for `1`, match in both directions: every `V` belongs to some `e` and every `e` to
some `V`.  Then `V` lies in the complexified modes, and its admissible families `H` are the
restrictions of `i A` for exactly the families of skew-Hermitian invertible matrices `A(k)` with
`A(k)* = A(-k)` that anticommute with every `e i`. -/
theorem ClassSpace.biTotal_clifford {L : RealLabel} {m : ℕ} (ε : Fin m → ℤˣ)
    (hL : (CartanLabel.real L).degree = .inl (2 - ∑ i, ((ε i : ℤ) : ZMod 8))) :
    Relator.BiTotal fun (V : ClassSpace (.real L))
      (e : Σ n, {e : Fin m → Matrix (Fin n) (Fin n) ℝ // ∀ i, (e i)ᵀ = ((ε i : ℤ) : ℝ) • e i ∧
        e i * e i = ((ε i : ℤ) : ℝ) • 1 ∧ ∀ l ≠ i, e i * e l = -(e l * e i)}) =>
      ∃ (j : V.carrier →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin e.1))
        (φ : (V.carrier →L[ℂ] V.carrier) →ₗ[ℂ] Matrix (Fin e.1) (Fin e.1) ℂ),
        (∀ B v, Complex.I • (φ B *ᵥ j v) = j (B v)) ∧
          ∀ {K : Type} [Neg K] (A : K → Matrix (Fin e.1) (Fin e.1) ℂ),
            (∃ H, V.IsAdmissible H ∧ ∀ k, A k = φ (H k)) ↔
              ∀ k, (A k)ᴴ = -A k ∧ IsUnit (A k) ∧ (A k).map (starRingEnd ℂ) = A (-k) ∧
                ∀ i, (e.2.1 i).map (↑) * A k = -(A k * (e.2.1 i).map (↑)) := by
  obtain ⟨h₁, h₂⟩ := ModeSymm.givesClass_real (L := L) m 1 (-1) ε (by
    rw [hL, ModeSymm.index]
    simp
    ring)
  refine ⟨fun V => ?_, fun e => ?_⟩
  · obtain ⟨E, _, _, _, D, h⟩ := h₁ V
    obtain ⟨n, e, u, he, hu⟩ := D.exists_clifford
    exact ⟨⟨n, e, he⟩, h.exists_majorana e u hu⟩
  · obtain ⟨D, hD⟩ := exists_modeSymm_of_clifford ε e.2.1 e.2.2
    obtain ⟨V, h⟩ := h₂ _ D
    refine ⟨V, h.exists_majorana e.2.1 (LinearIsometryEquiv.refl ℂ _) fun A H hH => ?_⟩
    rw [hD, show H = fun k => Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • A k) from
      funext fun k => ContinuousLinearMap.ext (hH k)]

end AltlandZirnbauer

end
