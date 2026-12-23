import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule

open CategoryTheory OnePoint Topology

universe u

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Bimodule

open SymmetricRingSpectrum

section Bimorphism

variable (R : SymmetricRingSpectrum.{u})

/-- Associativity of `µ` with arbitrary names for the intermediate and total degrees. -/
theorem μ_assoc' {n m p k₁ k₂ k : ℕ} (h₁ : n + m = k₁) (h₂ : m + p = k₂) (h : k₁ + p = k)
    (h' : n + k₂ = k) (x : R.R n) (y : R.R m) (z : R.R p) :
    R.μ k₁ p k h (R.μ n m k₁ h₁ x y) z = R.μ n k₂ k h' x (R.μ m p k₂ h₂ y z) := by
  subst h₁ h₂ h
  exact R.μ_assoc n m p x y z

/-- `χ_{1,q}` (transported to `Σ_{q+1}`) inverts `χ_{q,1}`. -/
theorem blockShuffleTo_mul_blockShuffle (q : ℕ) :
    Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) * Equiv.Perm.blockShuffle q 1 = 1 := by
  ext i
  simp [Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle, finAddFlip]

/-- The second bilinearity law of `µ`, `σ(µ(x, y), t) = (1 + χ_{1,q}) µ(σ(x, t), y)`. -/
theorem μ_σ_left (p q : ℕ) (x : R.R p) (y : R.R q) (t : sphere 1) :
    R.μ (p + q) 1 (p + q + 1) rfl (R.μ p q (p + q) rfl x y) (R.ι₁ t) =
      R.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))
        (R.μ (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) (R.μ p 1 (p + 1) rfl x (R.ι₁ t))
          y) := by
  rw [μ_assoc' R rfl (Nat.add_comm 1 q) (Nat.add_right_comm p 1 q) rfl, ← R.μ_central q y t,
    ← congrArg (R.μ p (q + 1) (p + q + 1) rfl · _) (show R.act p 1 x = x from
      congrArg (fun f : R.R p ≃ₜ R.R p => f x) (map_one (R.act p))),
    R.μ_equivariant, ← R.μ_assoc p q 1 x y (R.ι₁ t)]
  show _ = (R.act (p + q + 1) _ * R.act (p + q + 1) _) _
  rw [← map_mul, show (finCongr (rfl : p + (q + 1) = p + q + 1)).permCongr
      (Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffle q 1)) =
      Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffle q 1) from rfl, ← map_mul,
    Prod.mk_mul_mk, one_mul, blockShuffleTo_mul_blockShuffle, Prod.mk_one_one, map_one, map_one]
  rfl

/-- The multiplication `µ : (R, R) → R` as a bimorphism of the underlying symmetric spectra:
`σ(µ(x, y), t) = µ(x, σ(y, t))` is associativity, and `σ(µ(x, y), t) = (1 + χ_{1,q}) µ(σ(x, t), y)`
is associativity, centrality `µ(ι₁ t, y) = χ_{q,1} µ(y, ι₁ t)` and equivariance. -/
def mulBimorphism : SymmetricSpectrum.Bimorphism
    (RightModule.toSymmetricSpectrum R R.toRightModule)
    (RightModule.toSymmetricSpectrum R R.toRightModule)
    (RightModule.toSymmetricSpectrum R R.toRightModule) where
  b := R.μ
  kcont := R.kcont_μ
  base_left := R.μ_base_left
  base_right := R.μ_base_right
  equivariant := R.μ_equivariant
  σ_right p q x y t := (R.μ_assoc p q 1 x y (R.ι₁ t)).symm
  σ_left := μ_σ_left R

end Bimorphism

/-- The multiplication bimorphism `(S, S) → S` of the topological sphere ring spectrum,
`Sᵖ ∧ S^q → Sᵖ⁺q` the concatenation of coordinates: Schwede's bilinear map `S ∧ S ≅ S`.
See more: Schwede, Symmetric spectra, §5.1 and Example 1.8. -/
def sphereMulBimorphism : SymmetricSpectrum.Bimorphism
    (RightModule.toSymmetricSpectrum sphereSpectrum sphereSpectrum.toRightModule)
    (RightModule.toSymmetricSpectrum sphereSpectrum sphereSpectrum.toRightModule)
    (RightModule.toSymmetricSpectrum sphereSpectrum sphereSpectrum.toRightModule) :=
  mulBimorphism sphereSpectrum

section MatrixRing

instance (n : ℕ) : CompactSpace (sphereSpectrum.R n) := inferInstanceAs (CompactSpace (sphere n))
instance (n : ℕ) : T2Space (sphereSpectrum.R n) := inferInstanceAs (T2Space (sphere n))
instance (n : ℕ) : LocallyCompactSpace (sphereSpectrum.R n) :=
  inferInstanceAs (LocallyCompactSpace (sphere n))

variable (k : ℕ)

/-- The wedge `k₊ ∧ Sⁿ = (k × Sⁿ)/(k × {∞})` of `k` copies of `Sⁿ`. -/
abbrev Wedge (n : ℕ) : Type :=
  Quotient (Setoid.collapse (Z := Fin k × sphereSpectrum.R n) {p | p.2 = sphereSpectrum.base n})

/-- The wedge point `(i, x)`. -/
abbrev wpt {n : ℕ} (i : Fin k) (x : sphereSpectrum.R n) : Wedge k n := Quotient.mk _ (i, x)

theorem wpt_base {n : ℕ} (i j : Fin k) :
    wpt k i (sphereSpectrum.base n) = wpt k j (sphereSpectrum.base n) :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

/-- `k₊ ∧ Sⁿ → (Sⁿ)^k`, `(i, x) ↦ x` in slot `i` and `∞` elsewhere; injective. -/
def wedgeEmb {n : ℕ} : Wedge k n → (Fin k → sphereSpectrum.R n) :=
  Quotient.lift (fun p j => if j = p.1 then p.2 else sphereSpectrum.base n) (by
    rintro ⟨i, x⟩ ⟨i', x'⟩ (h | ⟨h, h'⟩)
    · rw [h]
    · funext j
      simp only [Set.mem_ofPred_eq] at h h'
      subst h h'
      split_ifs <;> rfl)

theorem wedgeEmb_injective (n : ℕ) : Function.Injective (wedgeEmb k (n := n)) := by
  rintro ⟨i, x⟩ ⟨i', x'⟩ h
  have h' : ∀ j, (if j = i then x else sphereSpectrum.base n) =
      (if j = i' then x' else sphereSpectrum.base n) := congrFun h
  by_cases hx : x = sphereSpectrum.base n
  · by_cases hx' : x' = sphereSpectrum.base n
    · exact Quotient.sound (Or.inr ⟨hx, hx'⟩)
    · have := h' i'
      rw [if_pos rfl] at this
      split_ifs at this
      · exact absurd (this ▸ hx) hx'
      · exact absurd this.symm hx'
  · have := h' i
    rw [if_pos rfl] at this
    split_ifs at this with hi
    · subst hi this
      rfl
    · exact absurd this hx

theorem continuous_wedgeEmb (n : ℕ) : Continuous (wedgeEmb k (n := n)) :=
  Continuous.quotient_lift (continuous_prod_of_discrete_left.2 fun i => continuous_pi fun j => by
    show Continuous fun x : sphereSpectrum.R n => if j = i then x else sphereSpectrum.base n
    split_ifs
    exacts [continuous_id, continuous_const]) _

instance (n : ℕ) : T2Space (Wedge k n) :=
  T2Space.of_injective_continuous (wedgeEmb_injective k n) (continuous_wedgeEmb k n)

theorem wedge_cases {n : ℕ} (q : Wedge k n) : ∃ i x, q = wpt k i x := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨i, x, rfl⟩

/-- `Σₙ` on `k₊ ∧ Sⁿ`, `(i, x) ↦ (i, γ x)`. -/
def wperm {n : ℕ} (γ : Equiv.Perm (Fin n)) : Wedge k n → Wedge k n :=
  Quotient.lift (fun p : Fin k × sphereSpectrum.R n => wpt k p.1 (sphereSpectrum.act n γ p.2)) (by
    rintro ⟨i, x⟩ ⟨i', x'⟩ (h | ⟨h₁, h₂⟩)
    · rw [h]
    · change x = _ at h₁
      change x' = _ at h₂
      subst h₁ h₂
      simp only [sphereSpectrum.act_base]
      exact wpt_base k i i')

theorem continuous_wperm {n : ℕ} (γ : Equiv.Perm (Fin n)) : Continuous (wperm k γ) :=
  Continuous.quotient_lift (continuous_quot_mk.comp
    (continuous_fst.prodMk ((sphereSpectrum.act n γ).continuous.comp continuous_snd))) _

theorem act_act {n : ℕ} (γ δ : Equiv.Perm (Fin n)) (x : sphereSpectrum.R n) :
    sphereSpectrum.act n γ (sphereSpectrum.act n δ x) = sphereSpectrum.act n (γ * δ) x := by
  rw [map_mul]
  rfl

theorem act_one {n : ℕ} (x : sphereSpectrum.R n) : sphereSpectrum.act n 1 x = x := by
  rw [map_one]
  rfl

theorem wperm_wperm {n : ℕ} (γ δ : Equiv.Perm (Fin n)) (q : Wedge k n) :
    wperm k γ (wperm k δ q) = wperm k (γ * δ) q := by
  obtain ⟨i, x, rfl⟩ := wedge_cases k q
  exact congrArg (wpt k i) (act_act γ δ x)

theorem wperm_one {n : ℕ} (q : Wedge k n) : wperm k 1 q = q := by
  obtain ⟨i, x, rfl⟩ := wedge_cases k q
  exact congrArg (wpt k i) (act_one x)

/-- `wperm γ` as a homeomorphism. -/
def wpermHomeo {n : ℕ} (γ : Equiv.Perm (Fin n)) : Wedge k n ≃ₜ Wedge k n where
  toFun := wperm k γ
  invFun := wperm k γ⁻¹
  left_inv q := by rw [wperm_wperm, inv_mul_cancel, wperm_one]
  right_inv q := by rw [wperm_wperm, mul_inv_cancel, wperm_one]
  continuous_toFun := continuous_wperm k γ
  continuous_invFun := continuous_wperm k γ⁻¹

/-- `Σₙ` acting on the entries of a matrix `k → k₊ ∧ Sⁿ`. -/
def mact (n : ℕ) : Equiv.Perm (Fin n) →* ((Fin k → Wedge k n) ≃ₜ (Fin k → Wedge k n)) where
  toFun γ := Homeomorph.piCongrRight fun _ => wpermHomeo k γ
  map_one' := Homeomorph.ext fun f => funext fun i => wperm_one k (f i)
  map_mul' γ δ := Homeomorph.ext fun f => funext fun i => (wperm_wperm k γ δ (f i)).symm

/-- `(i, x) ↦ (i, µ(x, y))` on `k₊ ∧ Sⁿ`. -/
def wmul {n m k' : ℕ} (h : n + m = k') (y : sphereSpectrum.R m) : Wedge k n → Wedge k k' :=
  Quotient.lift (fun p : Fin k × sphereSpectrum.R n => wpt k p.1 (sphereSpectrum.μ n m k' h p.2 y))
    (by
      rintro ⟨i, x⟩ ⟨i', x'⟩ (h' | ⟨h₁, h₂⟩)
      · rw [h']
      · change x = _ at h₁
        change x' = _ at h₂
        subst h₁ h₂
        simp only [sphereSpectrum.μ_base_left]
        exact wpt_base k i i')

theorem wmul_base {n m k' : ℕ} (h : n + m = k') (q : Wedge k n) (j : Fin k) :
    wmul k h (sphereSpectrum.base m) q = wpt k j (sphereSpectrum.base k') := by
  obtain ⟨i, x, rfl⟩ := wedge_cases k q
  exact (congrArg (wpt k i) (sphereSpectrum.μ_base_right n m k' h x)).trans (wpt_base k i j)

/-- Row `c = (j, y)` times the matrix `f`: `(l, µ(x, y))` where `f j = (l, x)`. -/
def mmul {n m k' : ℕ} (h : n + m = k') (f : Fin k → Wedge k n) : Wedge k m → Wedge k k' :=
  Quotient.lift (fun p : Fin k × sphereSpectrum.R m => wmul k h p.2 (f p.1)) (by
    rintro ⟨j, y⟩ ⟨j', y'⟩ (h' | ⟨h₁, h₂⟩)
    · rw [h']
    · change y = _ at h₁
      change y' = _ at h₂
      subst h₁ h₂
      exact (wmul_base k h (f j) j).trans (wmul_base k h (f j') j).symm)

theorem mmul_of {n m k' : ℕ} (h : n + m = k') (f : Fin k → Wedge k n) (c : Wedge k m)
    (j l : Fin k) (x : sphereSpectrum.R n) (y : sphereSpectrum.R m) (hy : c = wpt k j y)
    (hx : f j = wpt k l x) : mmul k h f c = wpt k l (sphereSpectrum.μ n m k' h x y) := by
  subst hy
  exact congrArg (wmul k h y) hx

theorem continuous_μ {n m k' : ℕ} (h : n + m = k') :
    Continuous fun p : sphereSpectrum.R n × sphereSpectrum.R m =>
      sphereSpectrum.μ n m k' h p.1 p.2 :=
  continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg =>
    sphereSpectrum.kcont_μ n m k' h (i := CompHaus.of K) ⟨g, hg⟩

theorem continuous_wmul {n m k' : ℕ} (h : n + m = k') :
    Continuous fun p : Wedge k n × sphereSpectrum.R m => wmul k h p.2 p.1 :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_left (continuous_quot_mk.comp
    (continuous_fst.fst.prodMk ((continuous_μ h).comp
      (continuous_fst.snd.prodMk continuous_snd))))

theorem continuous_mmul {n m k' : ℕ} (h : n + m = k') :
    Continuous fun p : (Fin k → Wedge k n) × Wedge k m => mmul k h p.1 p.2 := by
  have hev : Continuous fun p : (Fin k → Wedge k n) × Fin k => p.1 p.2 :=
    continuous_prod_of_discrete_right.2 fun j => continuous_apply j
  exact isQuotientMap_quotient_mk'.continuous_lift_prod_right ((continuous_wmul k h).comp
    ((hev.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))

/-- The matrix ring spectrum `M_k(S)` of the sphere spectrum (Schwede, Example 3.44): level `n` is
`map(k₊, k₊ ∧ Sⁿ) = (k₊ ∧ Sⁿ)^k` (matrices with at most one non-zero entry per row, `f i = (j, x)`
the entry `x` in row `i`, column `j`), `Σₙ` acting on the entries, `µ(f, g)(i) = (l, µ(x, y))` for
`g i = (j, y)` and `f j = (l, x)`, and units the diagonal matrices `i ↦ (i, ι)`.
See more: Schwede, Symmetric spectra, Example 3.44. -/
def matrixSphere : SymmetricRingSpectrum.{0} where
  R n := Fin k → Wedge k n
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base n i := wpt k i (sphereSpectrum.base n)
  act := mact k
  act_base n γ := funext fun i => congrArg (wpt k i) (sphereSpectrum.act_base n γ)
  μ n m k' h f g i := mmul k h f (g i)
  kcont_μ n m k' h := Continuous.continuousGeneratedBy (continuous_pi fun i =>
    (continuous_mmul k h).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  μ_base_left n m k' h g := funext fun i => by
    obtain ⟨j, y, hy⟩ := wedge_cases k (g i)
    exact (mmul_of k h _ _ j j _ y hy rfl).trans
      ((congrArg (wpt k j) (sphereSpectrum.μ_base_left n m k' h y)).trans (wpt_base k j i))
  μ_base_right n m k' h f := funext fun i => wmul_base k h (f i) i
  μ_equivariant n m k' h γ τ f g := funext fun i => by
    obtain ⟨j, y, hy⟩ := wedge_cases k (g i)
    obtain ⟨l, x, hx⟩ := wedge_cases k (f j)
    refine (mmul_of k h _ _ j l (sphereSpectrum.act n γ x) (sphereSpectrum.act m τ y)
      (congrArg (wperm k τ) hy) (congrArg (wperm k γ) hx)).trans ?_
    refine (congrArg (wpt k l) (sphereSpectrum.μ_equivariant n m k' h γ τ x y)).trans ?_
    exact congrArg (wperm k _) (mmul_of k h f (g i) j l x y hy hx).symm
  ι₀ := ⟨fun t i => wpt k i (sphereSpectrum.ι₀ t), continuous_pi fun i =>
    continuous_quot_mk.comp (continuous_const.prodMk sphereSpectrum.ι₀.continuous)⟩
  ι₁ := ⟨fun t i => wpt k i (sphereSpectrum.ι₁ t), continuous_pi fun i =>
    continuous_quot_mk.comp (continuous_const.prodMk sphereSpectrum.ι₁.continuous)⟩
  ι₀_infty := funext fun i => congrArg (wpt k i) sphereSpectrum.ι₀_infty
  ι₁_infty := funext fun i => congrArg (wpt k i) sphereSpectrum.ι₁_infty
  μ_assoc n m p f g r := funext fun i => by
    obtain ⟨j, z, hz⟩ := wedge_cases k (r i)
    obtain ⟨l, y, hy⟩ := wedge_cases k (g j)
    obtain ⟨o, x, hx⟩ := wedge_cases k (f l)
    refine (mmul_of k rfl _ _ j o _ z hz (mmul_of k rfl f _ l o x y hy hx)).trans ?_
    refine (congrArg (wpt k o) (sphereSpectrum.μ_assoc n m p x y z)).trans ?_
    exact (mmul_of k _ f _ l o x _ (mmul_of k rfl g _ j l y z hz hy) hx).symm
  μ_unit_left n f := funext fun i => by
    obtain ⟨j, y, hy⟩ := wedge_cases k (f i)
    exact (mmul_of k _ _ _ j j _ y hy rfl).trans
      ((congrArg (wpt k j) (sphereSpectrum.μ_unit_left n y)).trans hy.symm)
  μ_unit_right n f := funext fun i => by
    obtain ⟨l, x, hx⟩ := wedge_cases k (f i)
    exact (mmul_of k _ _ _ i l x _ rfl hx).trans
      ((congrArg (wpt k l) (sphereSpectrum.μ_unit_right n x)).trans hx.symm)
  μ_central n f t := funext fun i => by
    obtain ⟨l, x, hx⟩ := wedge_cases k (f i)
    refine (congrArg (wperm k _) (mmul_of k rfl f _ i l x _ rfl hx)).trans ?_
    refine (congrArg (wpt k l) (sphereSpectrum.μ_central n x t)).trans ?_
    exact (mmul_of k _ _ _ l l _ x hx rfl).symm

/-- `(k₊ ∧ Sⁿ)^k` with the product topology is `map(k₊, k₊ ∧ Sⁿ)` with its k-ification
(a compact Hausdorff space is compactly generated). -/
def matrixHomeo (n : ℕ) :
    (Fin k → Wedge k n) ≃ₜ MatrixLevel k (sphereSpectrum.base n) := by
  have heq : (inferInstance : TopologicalSpace (Fin k → Wedge k n)) =
      TopologicalSpace.compactlyGenerated.{0} (Fin k → Wedge k n) := eq_compactlyGenerated
  exact ⟨Equiv.refl _, continuous_id_iff_le.2 heq.le, continuous_id_iff_le.2 heq.ge⟩

/-- The matrix ring spectrum `M_k(S) = map(k₊, k₊ ∧ S)` of the sphere spectrum, with its levels
identified with `map(k₊, k₊ ∧ Sⁿ)` by the identity.
See more: Schwede, Symmetric spectra, Example 3.44. -/
def matrixRing : sphereSpectrum.MatrixRing k where
  toRing := matrixSphere k
  e := matrixHomeo k
  e_base _ _ := rfl
  e_act _ γ _ _ _ _ hx := congrArg (wperm k γ) hx
  e_μ _ _ _ h f g i j l x y hy hx := mmul_of k h f (g i) j l x y hy hx
  e_ι₀ _ _ := rfl
  e_ι₁ _ _ := rfl

/-- The matrix ring spectrum `M₂(S)` of `2 × 2` matrices over the sphere spectrum.
See more: Schwede, Symmetric spectra, Example 3.44. -/
def matrixRingTwo : sphereSpectrum.MatrixRing 2 :=
  matrixRing 2

/-- `M₂(S)` is not commutative: in level `0` the transposition matrix `s(i) = (swap i, 1)` and the
idempotent `d = diag(1, 0)` have `µ(s, d)(0) = (1, 1)` but `µ(d, s)(0) = ∗`. -/
theorem matrixRingTwo_not_comm : ∃ s d : matrixRingTwo.toRing.R 0,
    matrixRingTwo.toRing.μ 0 0 0 rfl s d ≠ matrixRingTwo.toRing.μ 0 0 0 rfl d s := by
  let u : sphereSpectrum.R 0 := sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)
  refine ⟨fun i => wpt 2 (Equiv.swap 0 1 i) u, ![wpt 2 0 u, wpt 2 1 (sphereSpectrum.base 0)],
    fun h => ?_⟩
  have h0 := congrArg (fun f => wedgeEmb 2 (f 0) 1) h
  exact OnePoint.coe_ne_infty _ h0

/-- The multiplication bimorphism of `S` is not constant: `b₀,₀(1, 1) = 1 ≠ ∗` in `S⁰`. -/
theorem sphereMulBimorphism_ne_base :
    sphereMulBimorphism.b 0 0 0 rfl (sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))
      (sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) ≠ sphereSpectrum.base 0 :=
  fun h => OnePoint.coe_ne_infty (0 : Fin 0 → ℝ) ((sphereSpectrum.μ_unit_left 0
    (sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))).symm.trans h)

end MatrixRing

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Bimodule
