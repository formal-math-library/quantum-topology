import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing.SmashAction

/-!
# Products of commuting elements of a ring spectrum

Commuting maps `f : E → R` and `g : Y → R` of ring spectra satisfy
`(f(x)g(y))(f(x')g(y')) = f(xx')g(yy')`, up to the order of the coordinates.  If the products
`f(x)g(y)` form a smash product of `E` and `Y`, then every element of `R` is one of them, up to an
orthogonal matrix.

## Main results

* `ComplementaryLemmas.mul_mul_mul_comm_of_commute`
* `ComplementaryLemmas.exists_eq_act_mul`
* `ComplementaryLemmas.extendMul`: commuting maps of ring spectra extend to such a ring spectrum `R`.
-/

open CategoryTheory OrthogonalSpectrum FurtherNotions UnitCentral
open ComplementaryLemmas.OrthogonalSmash (blockSum)

noncomputable section

namespace ComplementaryLemmas

variable {E Y R : OrthogonalRing}

/-- Elements `a`, `a'` and `b`, `b'` of a ring spectrum such that `b` commutes with `a'` satisfy
`(ab)(a'b') = (aa')(bb')`, up to the order of the coordinates. -/
theorem mul_mul_mul_comm_of_commute {n m n' m' k k' l : ℕ} (h : n + m = k) (h' : n' + m' = k')
    (hl : k + k' = l) (a : R.X n) (b : R.X m) (a' : R.X n') (b' : R.X m')
    (hc : R.μ m n' (m + n') rfl b a' =
      R.act (m + n') (blockSwap m n' (m + n') rfl) (R.μ n' m (m + n') (Nat.add_comm n' m) a' b)) :
    R.μ k k' l hl (R.μ n m k h a b) (R.μ n' m' k' h' a' b') =
      R.act l (permutationMatrix (blockPermutation (show (n + m + n') + m' = l by omega)
        (swapBehind n n' m (n + m + n') (by omega)) 1))
        (R.μ (n + n') (m + m') l (by omega) (R.μ n n' (n + n') rfl a a')
          (R.μ m m' (m + m') rfl b b')) := by
  subst h h'
  have h1 := mul_act (show (n + m + n') + m' = l by omega)
    (swapBehind n n' m (n + m + n') (by omega)) 1 R
    (R.μ (n + n') m (n + m + n') (by omega) (R.μ n n' (n + n') rfl a a') b) b'
  rw [permutationMatrix_one, R.act_one] at h1
  rw [← R.μ_assoc (n + m) n' m' (n + m + n') l rfl (by omega), mul_mul_right_comm (by omega) rfl
    (by omega) rfl rfl a b a' hc, h1, R.μ_assoc]

theorem val_finAddFlip {m n : ℕ} (i : Fin (m + n)) :
    (finAddFlip i : ℕ) = if i.1 < m then i.1 + n else i.1 - m := by
  induction i using Fin.addCases <;> simp [Nat.add_comm]

theorem blockSwap_mul_blockSwap {n m k : ℕ} (h : n + m = k) (h' : m + n = k) :
    blockSwap n m k h * blockSwap m n k h' = 1 := by
  refine (permutationMatrix_mul _ _).trans ?_
  rw [← permutationMatrix_one]
  refine congrArg permutationMatrix (Equiv.ext fun i => Fin.ext ?_)
  have := i.2
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast, val_finAddFlip, Equiv.Perm.one_apply]
  split_ifs <;> omega

/-- If the products `f(x)g(y)` are universal among the bimorphisms from `(E, Y)`, then `R` is a
smash product of the spectra `E` and `Y`. -/
abbrev smashProductOfUniversal (hR : HasConvenientLevels R.toMatrixGroupSpectrum) (f : E ⟶ R)
    (g : Y ⟶ R) (hu : ∀ Z : OrthogonalSpectrum.{0}, HasConvenientLevels Z →
      ∀ b : Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum Z,
        ∃! φ : R.toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x y,
          φ.f k (R.μ n m k h (f.f n x) (g.f m y)) = b.map n m k h x y) :
    OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum where
  spectrum := R.toMatrixGroupSpectrum
  convenient := hR
  ι := productPairing f g
  universal Z hZ := by
    refine ⟨fun φ ψ h => (hu Z hZ ((productPairing f g).postcomp ψ)).unique
      (fun n m k e x y => congrArg (fun b => b.map n m k e x y) h) fun _ _ _ _ _ _ => rfl,
      fun b => ?_⟩
    obtain ⟨φ, hφ, -⟩ := hu Z hZ b
    exact ⟨φ, OrthogonalSmash.bimorphism_ext (funext fun n => funext fun m => funext fun k =>
      funext fun h => funext fun x => funext fun y => hφ n m k h x y)⟩

/-- If the products `f(x)g(y)` are universal among the bimorphisms from `(E, Y)`, then every element
is `C · f(x)g(y)` for an orthogonal matrix `C`. -/
theorem exists_eq_act_mul (hR : HasConvenientLevels R.toMatrixGroupSpectrum) (f : E ⟶ R) (g : Y ⟶ R)
    (hu : ∀ Z : OrthogonalSpectrum.{0}, HasConvenientLevels Z →
      ∀ b : Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum Z,
        ∃! φ : R.toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x y,
          φ.f k (R.μ n m k h (f.f n x) (g.f m y)) = b.map n m k h x y)
    {k : ℕ} (z : R.X k) : ∃ (n m : ℕ) (h : n + m = k)
      (C : Matrix.orthogonalGroup (Fin k) ℝ) (x : E.X n) (y : Y.X m),
      R.act k C (R.μ n m k h (f.f n x) (g.f m y)) = z :=
  OrthogonalPairing.exists_eq_act_map (smashProductOfUniversal hR f g hu) z

theorem commute_symm {T : OrthogonalRing} {f : E ⟶ T} {g : Y ⟶ T}
    (hc : ∀ n m k (h : n + m = k) (h' : m + n = k) x y, T.μ n m k h (f.f n x) (g.f m y) =
      T.act k (blockSwap n m k h) (T.μ m n k h' (g.f m y) (f.f n x)))
    (m n k : ℕ) (h : m + n = k) (h' : n + m = k) (y : Y.X m) (x : E.X n) :
    T.μ m n k h (g.f m y) (f.f n x) =
      T.act k (blockSwap m n k h) (T.μ n m k h' (f.f n x) (g.f m y)) := by
  rw [hc n m k h' h, ← T.act_mul, blockSwap_mul_blockSwap, T.act_one]

/-- The map `R → T` that takes `f(x)g(y)` to `f'(x)g'(y)`, for commuting maps `f`, `g` to `R` and
`f'`, `g'` to `T`, if the products `f(x)g(y)` are universal among the bimorphisms from `(E, Y)`. -/
def extendMul {T : OrthogonalRing} (hR : HasConvenientLevels R.toMatrixGroupSpectrum) (f : E ⟶ R)
    (g : Y ⟶ R)
    (hc : ∀ n m k (h : n + m = k) (h' : m + n = k) x y, R.μ n m k h (f.f n x) (g.f m y) =
      R.act k (blockSwap n m k h) (R.μ m n k h' (g.f m y) (f.f n x)))
    (hu : ∀ Z : OrthogonalSpectrum.{0}, HasConvenientLevels Z →
      ∀ b : Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum Z,
        ∃! φ : R.toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x y,
          φ.f k (R.μ n m k h (f.f n x) (g.f m y)) = b.map n m k h x y)
    (hT : HasConvenientLevels T.toMatrixGroupSpectrum) (f' : E ⟶ T) (g' : Y ⟶ T)
    (hc' : ∀ n m k (h : n + m = k) (h' : m + n = k) x y, T.μ n m k h (f'.f n x) (g'.f m y) =
      T.act k (blockSwap n m k h) (T.μ m n k h' (g'.f m y) (f'.f n x))) : R ⟶ T :=
  let φ := Classical.choose (hu _ hT (productPairing f' g')).exists
  have hφ : ∀ n m k h x y, φ.f k (R.μ n m k h (f.f n x) (g.f m y)) =
      T.μ n m k h (f'.f n x) (g'.f m y) :=
    Classical.choose_spec (hu _ hT (productPairing f' g')).exists
  { φ with
    f_μ := fun n m k h z z' => by
      obtain ⟨a, b, h₁, C, x, y, rfl⟩ := exists_eq_act_mul hR f g hu z
      obtain ⟨a', b', h₂, C', x', y', rfl⟩ := exists_eq_act_mul hR f g hu z'
      rw [φ.f_act, φ.f_act, hφ, hφ, R.μ_equivariant n m k h C C' (blockSum h C C') rfl,
        T.μ_equivariant n m k h C C' (blockSum h C C') rfl, φ.f_act,
        mul_mul_mul_comm_of_commute h₁ h₂ h _ _ _ _ (commute_symm hc _ _ _ _ _ _ _),
        mul_mul_mul_comm_of_commute h₁ h₂ h _ _ _ _ (commute_symm hc' _ _ _ _ _ _ _), φ.f_act,
        ← f.f_μ, ← g.f_μ, hφ, f'.f_μ, g'.f_μ]
    f_ι := by
      have := hφ 0 0 0 rfl E.ι Y.ι
      rwa [f.f_ι, g.f_ι, f'.f_ι, g'.f_ι, (R.μ_unit 0 _).1, (T.μ_unit 0 _).1] at this }

theorem extendMul_mul {T : OrthogonalRing} (hR : HasConvenientLevels R.toMatrixGroupSpectrum)
    (f : E ⟶ R) (g : Y ⟶ R) (hc) (hu) (hT : HasConvenientLevels T.toMatrixGroupSpectrum)
    (f' : E ⟶ T) (g' : Y ⟶ T) (hc') (n m k : ℕ) (h : n + m = k) (x : E.X n) (y : Y.X m) :
    (extendMul hR f g hc hu hT f' g' hc').f k (R.μ n m k h (f.f n x) (g.f m y)) =
      T.μ n m k h (f'.f n x) (g'.f m y) :=
  Classical.choose_spec (hu _ hT (productPairing f' g')).exists n m k h x y

end ComplementaryLemmas
