import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.Lemmas.FurtherNotions.JointlyContinuousRing
import Canon.Lemmas.FurtherNotions.LevelZeroRing
import Canon.Lemmas.FurtherNotions.SphericalMonoidMaps
import Canon.FurtherNotions.OrthogonalRing

/-!
# Tests for orthogonal ring spectra

The sphere, the ring spectra with one space, spherical monoid rings, the ring spectra whose products
are jointly continuous, and the symmetric ring spectrum under an orthogonal one.
-/

namespace FurtherNotions

open CategoryTheory FurtherTheory OnePoint Topology

namespace OrthogonalRing

/-- Example: the sphere spectrum is a ring spectrum in exactly one way. -/
theorem existsUnique_sphere :
    ∃! A : OrthogonalRing, A.toMatrixGroupSpectrum = MatrixGroupSpectrum.sphere ℝ := by
  refine ⟨sphereOrthogonalRing, rfl, fun A hA => ?_⟩
  obtain ⟨X, μ, ι, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := A
  obtain rfl : X = _ := hA
  have hι : ι = ((0 : Fin 0 → ℝ) : sphere 0) := by
    induction ι using OnePoint.rec with
    | infty =>
      have h := (h₅ 1 ((0 : Fin 1 → ℝ) : sphere 1)).1.symm.trans (h₂ 0 1 1 _ ∞ _).1
      exact (coe_ne_infty _ h).elim
    | coe v => exact congrArg OnePoint.some (Subsingleton.elim v 0)
  subst hι
  have hμ : μ = MatrixGroupSpectrum.sphereSmash := by
    funext n m k h x v
    exact (congrArg (μ n m k h x) (SphereRing.sphereSmash_zero v)).symm.trans (h₆ n m k h x v).symm
  subst hμ
  rfl

/-- The sphere is the initial ring spectrum. -/
theorem nonempty_unique_sphere_hom {S : OrthogonalRing}
    (hS : S.toMatrixGroupSpectrum = MatrixGroupSpectrum.sphere ℝ) (A : OrthogonalRing) :
    Nonempty (Unique (S ⟶ A)) := by
  obtain rfl : S = sphereOrthogonalRing := existsUnique_sphere.unique hS rfl
  exact ⟨⟨⟨ringSpectrumUnit A⟩, eq_ringSpectrumUnit⟩⟩

/-- The ring spectra whose spaces are points above level zero are the monoids with zero, with a
multiplication that is continuous on compact sets. -/
theorem exists_levelZero_iff {M : Type} [TopologicalSpace M] (mul : M → M → M) (zero one : M) :
    (∃ A : OrthogonalRing, (∀ n, 0 < n → Subsingleton (A.X n)) ∧ ∃ e : A.X 0 ≃ₜ M,
      e (A.base 0) = zero ∧ e A.ι = one ∧ ∀ x y, e (A.μ 0 0 0 rfl x y) = mul (e x) (e y)) ↔
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧ (∀ a, mul one a = a ∧ mul a one = a) ∧
      (∀ a, mul zero a = zero ∧ mul a zero = zero) ∧
      ∀ (K : CompHaus.{0}) (f g : C(K, M)), Continuous fun t => mul (f t) (g t) := by
  constructor
  · rintro ⟨A, -, e, rfl, rfl, h⟩
    have h' (a b : M) : mul a b = e (A.μ 0 0 0 rfl (e.symm a) (e.symm b)) := by simp [h]
    refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun K f g => ?_⟩
    · simp only [h', e.symm_apply_apply]
      exact congrArg e (A.μ_assoc 0 0 0 0 0 rfl rfl _ _ _)
    · simp only [h', e.symm_apply_apply]
      exact ⟨(congrArg e (A.μ_unit 0 _).1).trans (e.apply_symm_apply a),
        (congrArg e (A.μ_unit 0 _).2).trans (e.apply_symm_apply a)⟩
    · simp only [h', e.symm_apply_apply]
      exact ⟨congrArg e (A.μ_base 0 0 0 rfl A.ι _).1, congrArg e (A.μ_base 0 0 0 rfl _ A.ι).2⟩
    · simp only [h']
      exact e.continuous.comp (A.continuous_mul rfl (e.symm.continuous.comp f.continuous)
        (e.symm.continuous.comp g.continuous))
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    let : MonoidWithZero M :=
      { mul := mul, one := one, zero := zero, mul_assoc := h₁, one_mul := fun a => (h₂ a).1
        mul_one := fun a => (h₂ a).2, zero_mul := fun a => (h₃ a).1, mul_zero := fun a => (h₃ a).2 }
    let hM : KContinuous.{0} fun p : M × M => p.1 * p.2 := fun K f =>
      h₄ K (.comp ⟨Prod.fst, continuous_fst⟩ f) (.comp ⟨Prod.snd, continuous_snd⟩ f)
    exact ⟨levelZero M hM, fun n => subsingleton_levelZero M hM, levelZeroHomeomorph M hM, rfl, rfl,
      fun _ _ => rfl⟩

/-- A map to such a ring spectrum is a continuous map of monoids with zero in level zero. -/
theorem exists_hom_iff {A B : OrthogonalRing} (hB : ∀ n, 0 < n → Subsingleton (B.X n))
    (f : A.X 0 → B.X 0) : (∃ φ : A ⟶ B, φ.f 0 = f) ↔ Continuous f ∧ f (A.base 0) = B.base 0 ∧
      f A.ι = B.ι ∧ ∀ x y, f (A.μ 0 0 0 rfl x y) = B.μ 0 0 0 rfl (f x) (f y) := by
  refine ⟨?_, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨⟨fun n => match n with
    | 0 => f
    | n + 1 => fun _ => B.base (n + 1), fun n => ?_, fun n => ?_, fun n g x => ?_,
      fun n m k h x v => ?_⟩, fun n m k h x y => ?_, h₃⟩, rfl⟩⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.continuous_f 0, φ.f_base 0, φ.f_ι, φ.f_μ 0 0 0 rfl⟩
  · cases n
    exacts [h₁, continuous_const]
  · cases n
    exacts [h₂, rfl]
  · cases n with
    | zero =>
      rw [Subsingleton.elim g 1, A.act_one, B.act_one]
    | succ n => exact (hB _ n.succ_pos).elim _ _
  · cases k with
    | zero =>
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
      induction v using OnePoint.rec with
      | infty =>
        exact (congrArg f (A.σ_infty 0 0 0 rfl x)).trans (h₂.trans (B.σ_infty 0 0 0 rfl _).symm)
      | coe v =>
        rw [Subsingleton.elim v 0]
        exact (congrArg f (A.σ_zero 0 x)).trans (B.σ_zero 0 _).symm
    | succ k => exact (hB _ k.succ_pos).elim _ _
  · cases k with
    | zero =>
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
      exact h₄ x y
    | succ k => exact (hB _ k.succ_pos).elim _ _

/-- The ring spectra with jointly continuous products form a full subcategory. -/
theorem exists_functor : ∃ F : OrthogonalRingSpectrum.{0} ⥤ OrthogonalRing,
    F.Full ∧ F.Faithful ∧ ∀ A, (∃ R, F.obj R = A) ↔
      ∀ n m k h, Continuous fun p : A.X n × A.X m => A.μ n m k h p.1 p.2 :=
  ⟨ofJointlyContinuous, fullyFaithfulOfJointlyContinuous.full,
    fullyFaithfulOfJointlyContinuous.faithful, exists_ofJointlyContinuous_eq_iff⟩

/-- Products need not be jointly continuous, even if the spaces are compactly generated Hausdorff
spaces. -/
theorem exists_not_continuous : ∃ A : OrthogonalRing,
    (∀ n, CompactlyGeneratedSpace (A.X n) ∧ T2Space (A.X n)) ∧
      ¬ Continuous fun p : A.X 0 × A.X 0 => A.μ 0 0 0 rfl p.1 p.2 :=
  have ⟨A, h, _, _, h'⟩ := exists_orthogonalRing_not_continuous
  ⟨A, h, h'⟩

/-- Non-example: a spectrum whose zeroth space is a point is no ring spectrum, unless all its spaces
are points. -/
theorem subsingleton (A : OrthogonalRing) [Subsingleton (A.X 0)] (n : ℕ) :
    Subsingleton (A.X n) := by
  have h (x : A.X n) : x = A.base n := (A.μ_unit n x).1.symm.trans
    ((congrArg (A.μ 0 n n _ · x) (Subsingleton.elim A.ι (A.base 0))).trans
      (A.μ_base 0 n n _ A.ι x).1)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- The unit maps of all spheres are central, up to the exchange of two blocks of coordinates. -/
theorem mul_unit (A : OrthogonalRing) {n m k : ℕ} (h : n + m = k) (h' : m + n = k)
    (x : A.X n) (v : OnePoint (Fin m → ℝ)) :
    A.μ n m k h x (A.σ 0 m m (Nat.zero_add m) A.ι v) =
      A.act k (OrthogonalSpectrum.blockSwap n m k h)
        (A.μ m n k h' (A.σ 0 m m (Nat.zero_add m) A.ι v) x) :=
  mul_unit_comm A h h' x v

/-- Maps of ring spectra from the spherical monoid ring `S[M]`, with the spaces `M₊ ∧ Sⁿ`, to `A` are
continuous homomorphisms from `M` to the monoid `A_0`. -/
theorem exists_sphericalMonoidRing_equiv (M : Type) [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] (A : OrthogonalRing) :
    ∃ e : (sphericalMonoidRing M ⟶ A) ≃
      {f : C(M, A.X 0) // f 1 = A.ι ∧ ∀ a b, f (a * b) = A.μ 0 0 0 rfl (f a) (f b)},
      ∀ φ a, (e φ).1 a = φ.f 0 (SphericalMonoidRing.point a) :=
  ⟨sphericalMonoidRingEquiv M A, fun _ _ => rfl⟩

section Symmetric

open UnitCentral

variable (A : OrthogonalRing) (hA : ∀ n, CompactlyGeneratedSpace (A.X n))
  (hA' : ∀ n (K : CompHaus.{0}) (f : C(K, A.X n)), IsClosed (Set.range f))

theorem act_permutationMatrix_inv {n : ℕ} (γ : Equiv.Perm (Fin n)) (x : A.X n) :
    A.act n (permutationMatrix γ) (A.act n (permutationMatrix γ⁻¹) x) = x := by
  rw [← A.act_mul, permutationMatrix_mul, inv_mul_cancel, permutationMatrix_one, A.act_one]

/-- The symmetric ring spectrum under an orthogonal ring spectrum with compactly generated weak
Hausdorff spaces. -/
noncomputable def toSymmetric : SymmetricRingSpectrum.{0} where
  R := A.X
  cg := hA
  wh := hA'
  base := A.base
  act n :=
    { toFun γ :=
        { toFun := A.act n (permutationMatrix γ⁻¹)
          invFun := A.act n (permutationMatrix γ)
          left_inv := A.act_permutationMatrix_inv γ
          right_inv x := by simpa using A.act_permutationMatrix_inv γ⁻¹ x
          continuous_toFun := (A.continuous_act n).comp (continuous_const.prodMk continuous_id)
          continuous_invFun := (A.continuous_act n).comp (continuous_const.prodMk continuous_id) }
      map_one' := Homeomorph.ext fun x => by
        change A.act n (permutationMatrix 1⁻¹) x = x
        rw [inv_one, permutationMatrix_one, A.act_one]
      map_mul' γ τ := Homeomorph.ext fun x => by
        change A.act n (permutationMatrix (γ * τ)⁻¹) x = _
        rw [mul_inv_rev, ← permutationMatrix_mul, A.act_mul]
        rfl }
  act_base n γ := A.act_base n _
  μ := A.μ
  kcont_μ := A.kcont_μ
  μ_base_left n m k h y := (A.μ_base n m k h (A.base n) y).1
  μ_base_right n m k h x := (A.μ_base n m k h x (A.base m)).2
  μ_equivariant n m k h γ τ := mul_act h γ⁻¹ τ⁻¹ A
  ι₀ := ⟨A.σ 0 0 0 rfl A.ι, (A.continuous_σ 0 0 0 rfl).comp (continuous_const.prodMk continuous_id)⟩
  ι₁ := ⟨A.σ 0 1 1 rfl A.ι, (A.continuous_σ 0 1 1 rfl).comp (continuous_const.prodMk continuous_id)⟩
  ι₀_infty := A.σ_infty 0 0 0 rfl _
  ι₁_infty := A.σ_infty 0 1 1 rfl _
  μ_assoc n m p := A.μ_assoc n m p (n + m) (n + m + p) rfl rfl
  μ_unit_left n x := (congrArg (A.μ 0 n n _ · x) (A.σ_zero 0 A.ι)).trans (A.μ_unit n x).1
  μ_unit_right n x := (congrArg (A.μ n 0 n rfl x) (A.σ_zero 0 A.ι)).trans (A.μ_unit n x).2
  μ_central n x t := (congrArg (A.act (n + 1) (permutationMatrix (finRotate (n + 1))⁻¹))
    (A.central n (permutationMatrix (finRotate (n + 1))) rfl x t)).trans (by
      simpa using A.act_permutationMatrix_inv (finRotate (n + 1))⁻¹ _)

include hA hA' in
/-- An orthogonal ring spectrum with compactly generated weak Hausdorff spaces is a symmetric ring
spectrum of such spaces, with the same products and the same unit map of the circle. -/
theorem exists_symmetricRingSpectrum : ∃ (R : SymmetricRingSpectrum.{0}) (e : ∀ n, R.R n ≃ₜ A.X n),
    (∀ n m k h x y, e k (R.μ n m k h x y) = A.μ n m k h (e n x) (e m y)) ∧
    (∀ n γ (g : Matrix.orthogonalGroup (Fin n) ℝ), g.1 = γ⁻¹.permMatrix ℝ →
      ∀ x, e n (R.act n γ x) = A.act n g (e n x)) ∧
    ∀ t, e 1 (R.ι₁ t) = A.σ 0 1 1 rfl A.ι t :=
  ⟨A.toSymmetric hA hA', fun _ => .refl _, fun _ _ _ _ _ _ => rfl,
    fun n _ _ hg x => congrArg (A.act n · x) (Subtype.ext hg.symm), fun _ => rfl⟩

end Symmetric

end OrthogonalRing

end FurtherNotions
