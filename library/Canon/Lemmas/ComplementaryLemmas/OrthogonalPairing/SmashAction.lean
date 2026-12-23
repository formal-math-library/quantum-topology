import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Existence
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Pairing

/-!
# The action of a ring spectrum on a smash product

For a ring spectrum `E` and a spectrum `X` the smash product `E ∧ X` is a module over `E`, with
`e(x ∧ y) = ex ∧ y`. Multiplication by one element `e` of `E_n` is a map from `E ∧ X` to its shift
by `n`, so it comes from the universal property.

## Main definitions

* `ComplementaryLemmas.OrthogonalPairing.smashAction`: the action, as a bimorphism.

## Main results

* `ComplementaryLemmas.OrthogonalPairing.smashAction_map`: the formula.
* `ComplementaryLemmas.OrthogonalPairing.smashAction_mul`, `ComplementaryLemmas.OrthogonalPairing.smashAction_one`
-/

open CategoryTheory KTop OrthogonalSpectrum FurtherNotions Topology UnitCentral
open ComplementaryLemmas.OrthogonalSmash
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas.OrthogonalPairing

/-! ### Block sums -/

/-- The vector with the blocks `a` and `b`. -/
abbrev joinVec {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) : Fin k → ℝ :=
  Fin.append a b ∘ Fin.cast h.symm

/-- Joining blocks is associative. -/
theorem joinVec_assoc {n m p k q l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q)
    (h₄ : n + q = l) (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    joinVec h₂ (joinVec h₁ a b) c = joinVec h₄ a (joinVec h₃ b c) := by
  subst h₁ h₂ h₃
  exact Fin.append_assoc a b c

/-- Every vector consists of two blocks. -/
theorem exists_joinVec {n m k : ℕ} (h : n + m = k) (w : Fin k → ℝ) :
    ∃ a b, joinVec h a b = w := by
  subst h
  exact ⟨_, _, Fin.append_castAdd_natAdd⟩

/-- A block sum acts on the blocks of a vector. -/
theorem blockSum_mulVec {k p l : ℕ} (h : k + p = l) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (D : Matrix.orthogonalGroup (Fin p) ℝ) (a : Fin k → ℝ) (b : Fin p → ℝ) :
    (blockSum h C D).1 *ᵥ joinVec h a b = joinVec h (C.1 *ᵥ a) (D.1 *ᵥ b) := by
  subst h
  have hs {p q : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ) :
      Fin.append x y = Sum.elim x y ∘ finSumFinEquiv.symm :=
    funext fun i => by induction i using Fin.addCases <;> simp
  change (Matrix.fromBlocks C.1 0 0 D.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ
    Fin.append a b = Fin.append (C.1 *ᵥ a) (D.1 *ᵥ b)
  rw [Matrix.submatrix_mulVec_equiv, hs, hs, Matrix.fromBlocks_mulVec]
  funext i
  simp [Function.comp_def]

/-- Orthogonal matrices that agree on all vectors with two blocks are equal. -/
theorem orthogonal_ext {k p l : ℕ} (h : k + p = l) {C D : Matrix.orthogonalGroup (Fin l) ℝ}
    (hC : ∀ a b, C.1 *ᵥ joinVec h a b = D.1 *ᵥ joinVec h a b) : C = D :=
  Subtype.ext (Matrix.mulVec_injective (funext fun w => by
    obtain ⟨a, b, rfl⟩ := exists_joinVec h w
    exact hC a b))

/-- The product of two orthogonal matrices on a vector. -/
theorem mulVec_mul {k : ℕ} (C D : Matrix.orthogonalGroup (Fin k) ℝ) (v : Fin k → ℝ) :
    (C * D).1 *ᵥ v = C.1 *ᵥ (D.1 *ᵥ v) :=
  (Matrix.mulVec_mulVec v C.1 D.1).symm

/-- The block sum of two unit matrices is a unit matrix. -/
theorem blockSum_one {k p l : ℕ} (h : k + p = l) : blockSum h 1 1 = 1 :=
  orthogonal_ext h fun a b => by
    rw [blockSum_mulVec]
    simp

/-- Block sums are multiplicative. -/
theorem blockSum_mul {k p l : ℕ} (h : k + p = l) (C C' : Matrix.orthogonalGroup (Fin k) ℝ)
    (D D' : Matrix.orthogonalGroup (Fin p) ℝ) :
    blockSum h (C * C') (D * D') = blockSum h C D * blockSum h C' D' :=
  orthogonal_ext h fun a b => by simp only [mulVec_mul, blockSum_mulVec]

/-- Block sums are associative. -/
theorem blockSum_assoc {n m p k q l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q)
    (h₄ : n + q = l) (A : Matrix.orthogonalGroup (Fin n) ℝ) (B : Matrix.orthogonalGroup (Fin m) ℝ)
    (C : Matrix.orthogonalGroup (Fin p) ℝ) :
    blockSum h₂ (blockSum h₁ A B) C = blockSum h₄ A (blockSum h₃ B C) :=
  orthogonal_ext h₂ fun v c => by
    obtain ⟨a, b, rfl⟩ := exists_joinVec h₁ v
    rw [blockSum_mulVec, blockSum_mulVec, joinVec_assoc h₁ h₂ h₃ h₄, joinVec_assoc h₁ h₂ h₃ h₄,
      blockSum_mulVec, blockSum_mulVec]

/-- An orthogonal matrix that exchanges the last two of three blocks. -/
theorem exists_exchange {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) : ∃ C : Matrix.orthogonalGroup (Fin l) ℝ, ∀ a b c,
      C.1 *ᵥ joinVec h₄ (joinVec h₃ a b) c = joinVec h₂ (joinVec h₁ a c) b := by
  let s : Equiv.Perm (Fin (m + p)) := (finCongr (Nat.add_comm m p)).trans finAddFlip
  refine ⟨blockSum (show n + (m + p) = l by omega) 1 (permutationMatrix s), fun a b c => ?_⟩
  rw [joinVec_assoc h₃ h₄ rfl (by omega), joinVec_assoc h₁ h₂ (Nat.add_comm p m) (by omega),
    blockSum_mulVec, OneMemClass.coe_one, Matrix.one_mulVec]
  refine congrArg (joinVec _ a) ((Matrix.permMatrix_mulVec _).trans (funext fun i => ?_))
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm p m)).surjective i
  induction i using Fin.addCases <;> simp [s, joinVec]

/-- If `C` takes the blocks `(a, b, c)` to `(a, c, b)`, then `1 ⊕ C` does the same with a longer
block `a`. -/
theorem blockSum_exchange {n m p q k l r : ℕ} (h₁ : m + p = q) (h₂ : q + r = l) (h₃ : m + r = k)
    (h₄ : k + p = l) {C : Matrix.orthogonalGroup (Fin l) ℝ} (hC : ∀ a b c,
      C.1 *ᵥ joinVec h₄ (joinVec h₃ a b) c = joinVec h₂ (joinVec h₁ a c) b)
    (a : Fin (n + m) → ℝ) (b : Fin r → ℝ) (c : Fin p → ℝ) :
    (blockSum (rfl : n + l = n + l) 1 C).1 *ᵥ joinVec (show n + k + p = n + l by omega)
      (joinVec (show n + m + r = n + k by omega) a b) c =
        joinVec (show n + q + r = n + l by omega)
          (joinVec (show n + m + p = n + q by omega) a c) b := by
  obtain ⟨s, a, rfl⟩ := exists_joinVec rfl a
  rw [joinVec_assoc rfl _ h₃ rfl, joinVec_assoc rfl _ h₄ rfl, blockSum_mulVec, hC,
    joinVec_assoc rfl _ h₁ rfl, joinVec_assoc rfl _ h₂ rfl, OneMemClass.coe_one,
    Matrix.one_mulVec]

/-- Block sums are continuous in the second matrix. -/
theorem continuous_blockSum {k p l : ℕ} (h : k + p = l) (C : Matrix.orthogonalGroup (Fin k) ℝ) :
    Continuous (blockSum h C : Matrix.orthogonalGroup (Fin p) ℝ → _) :=
  Continuous.subtype_mk ((continuous_const.matrix_fromBlocks continuous_const
    continuous_const continuous_subtype_val).matrix_reindex _ _) _

/-! ### Shifted spectra -/

/-- The spectrum `k ↦ Z_{n+k}`, with new coordinates behind the first `n`. -/
def shift (n : ℕ) (Z : OrthogonalSpectrum.{0}) : OrthogonalSpectrum.{0} where
  X k := Z.X (n + k)
  base k := Z.base (n + k)
  act k C := Z.act (n + k) (blockSum rfl 1 C)
  σ k p q h := Z.σ (n + k) p (n + q) (by omega)
  act_one k x := by rw [blockSum_one, Z.act_one]
  act_mul k A B x := by rw [← Z.act_mul, ← blockSum_mul, one_mul]
  act_base k A := Z.act_base _ _
  continuous_act k := (Z.continuous_act (n + k)).comp
    ((continuous_blockSum rfl 1).prodMap continuous_id)
  continuous_σ k p q h := Z.continuous_σ _ _ _ _
  σ_base k p q h := Z.σ_base _ _ _ _
  σ_infty k p q h := Z.σ_infty _ _ _ _
  σ_zero k := Z.σ_zero (n + k)
  σ_assoc k m p q l h₁ h₂ := Z.σ_assoc _ _ _ _ _ _ _
  σ_equivariant k p q h A B C hC := Z.σ_equivariant _ _ _ _ _ _ _ (by
    obtain rfl : C = blockSum h A B := Subtype.ext hC
    exact congrArg Subtype.val (blockSum_assoc rfl (by omega) h rfl 1 A B).symm)

/-! ### Multiplication by an element -/

variable {E : OrthogonalRing} {X : OrthogonalSpectrum.{0}}

/-- The structure maps of a ring spectrum are linear: `e σ(x, u) = σ(ex, u)`. -/
theorem mul_σ {n m p k q l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q) (h₄ : n + q = l)
    (e : E.X n) (x : E.X m) (u : OnePoint (Fin p → ℝ)) :
    E.μ n q l h₄ e (E.σ m p q h₃ x u) = E.σ k p l h₂ (E.μ n m k h₁ e x) u := by
  subst h₃
  rw [E.σ_eq_μ, E.σ_eq_μ k, E.μ_assoc]

/-- The products of elements that depend continuously on a point of a compact Hausdorff space. -/
theorem continuous_mul {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {n m k : ℕ}
    (h : n + m = k) {f : K → E.X n} {g : K → E.X m} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => E.μ n m k h (f t) (g t) :=
  E.kcont_μ n m k h (i := CompHaus.of K) ⟨fun t => (f t, g t), hf.prodMk hg⟩

/-- The bimorphism `(x, y) ↦ ex ∧ y` for an element `e` of a ring spectrum. -/
def leftMul (P : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X) {n : ℕ} (e : E.X n) :
    Bimorphism E.toMatrixGroupSpectrum X (shift n P.spectrum) where
  map a b k h x y := P.ι.map (n + a) b (n + k) (by omega) (E.μ n a (n + a) rfl e x) y
  continuous_map a b k h K f := P.ι.continuous_map (n + a) b (n + k) (by omega) (i := K)
    ⟨fun t => (E.μ n a (n + a) rfl e (f t).1, (f t).2),
      (continuous_mul rfl continuous_const f.continuous.fst).prodMk f.continuous.snd⟩
  map_base a b k h x y := ⟨(congrArg (P.ι.map _ _ _ _ · y) (E.μ_base _ _ _ _ _ x).2).trans
    (P.ι.map_base _ _ _ _ (E.base _) y).1, (P.ι.map_base _ _ _ _ _ y).2⟩
  map_equivariant a b k h A B C hC x y := by
    obtain rfl : C = blockSum h A B := Subtype.ext hC
    have := E.μ_equivariant n a (n + a) rfl 1 A (blockSum rfl 1 A) rfl e x
    rw [E.act_one] at this
    rw [this]
    exact P.ι.map_equivariant _ _ _ _ _ _ _
      (congrArg Subtype.val (blockSum_assoc rfl (by omega) h rfl 1 A B).symm) _ _
  map_σ_right a b p q k l h₁ h₂ h₃ h₄ x y u := P.ι.map_σ_right _ _ _ _ _ _ _ _ _ _ _ _ _
  map_σ_left a b p q k l h₁ h₂ h₃ h₄ C hC x y u := by
    rw [mul_σ rfl (by omega) h₁ rfl]
    exact P.ι.map_σ_left _ _ _ _ _ _ _ _ _ _ _ (blockSum_exchange h₁ h₂ h₃ h₄ hC) _ _ _

variable (P : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X)

/-- The map `z ↦ ez` from a smash product to its shift, for an element `e` of a ring spectrum. -/
def mulHom {n : ℕ} (e : E.X n) : P.spectrum ⟶ shift n P.spectrum :=
  Classical.choose ((P.universal (shift n P.spectrum) fun k => P.convenient (n + k)).2
    (leftMul P e))

/-- Multiplication by an element on the elements `x ∧ y`. -/
theorem mulHom_map {n a b k : ℕ} (e : E.X n) (h : a + b = k) (x : E.X a) (y : X.X b) :
    (mulHom P e).f k (P.ι.map a b k h x y) =
      P.ι.map (n + a) b (n + k) (by omega) (E.μ n a (n + a) rfl e x) y :=
  congrArg (fun i => i.map a b k h x y) (Classical.choose_spec
    ((P.universal (shift n P.spectrum) fun k => P.convenient (n + k)).2 (leftMul P e)))

/-- A smash product is a retract of the spectrum of the expressions `C · (x ∧ y)`. -/
theorem exists_comp_desc : ∃ ψ : P.spectrum ⟶ smash E.toMatrixGroupSpectrum X,
    ∀ k z, (desc P.ι P.convenient).f k (ψ.f k z) = z := by
  obtain ⟨ψ, hψ⟩ := (P.universal _ (hasConvenientLevels_smash _ _)).2 (pairing _ _)
  refine ⟨ψ, fun k z => congrArg (fun φ => φ.f k z) ((P.universal _ P.convenient).1
    (a₁ := ψ ≫ desc P.ι P.convenient) (a₂ := 𝟙 _) ?_)⟩
  refine Eq.trans ?_ (pairing_postcomp_desc P.ι P.convenient)
  exact congrArg (fun b => b.postcomp (desc P.ι P.convenient)) hψ

/-- Every element of a smash product is `C · (x ∧ y)` for an orthogonal matrix `C`. -/
theorem exists_eq_act_map {k : ℕ} (z : P.spectrum.X k) :
    ∃ (a b : ℕ) (h : a + b = k) (C : Matrix.orthogonalGroup (Fin k) ℝ) (x : E.X a) (y : X.X b),
      P.spectrum.act k C (P.ι.map a b k h x y) = z := by
  obtain ⟨ψ, hψ⟩ := exists_comp_desc P
  obtain ⟨w, hw⟩ := Quotient.exists_rep (ψ.f k z)
  exact ⟨_, _, w.1.2, w.2.1, _, _, (congrArg ((desc P.ι P.convenient).f k) hw).trans (hψ k z)⟩

/-- The products `ez` are continuous along compact Hausdorff spaces. -/
theorem continuous_mulHom {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {n k : ℕ}
    {f : K → E.X n} {g : K → P.spectrum.X k} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => ((mulHom P (f t)).f k (g t) : P.spectrum.X (n + k)) := by
  obtain ⟨ψ, hψ⟩ := exists_comp_desc P
  have key : Continuous fun p : Level E.toMatrixGroupSpectrum X k × K =>
      ((mulHom P (f p.2)).f k ((desc P.ι P.convenient).f k p.1) : P.spectrum.X (n + k)) := by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_left (continuous_sigma_prod fun d => ?_)
    obtain ⟨⟨a, b⟩, hd⟩ := d
    have hd' : n + a + b = n + k := by have : a + b = k := hd; omega
    have h1 : Continuous fun p : WithGeneratedByTopology KTest.{0} (E.X a × X.X b) × K =>
        (toK (P.ι.map (n + a) b (n + k) hd' (E.μ n a (n + a) rfl (f p.2) (fromK p.1).1)
          (fromK p.1).2) : WithGeneratedByTopology KTest.{0} (P.spectrum.X (n + k))) :=
      continuous_kify_prod (T := E.X a × X.X b) (T' := P.spectrum.X (n + k))
        (g := fun q => P.ι.map (n + a) b (n + k) hd' (E.μ n a (n + a) rfl (f q.2) q.1.1) q.1.2)
        fun L g' => P.ι.continuous_map (n + a) b (n + k) hd' (i := CompHaus.of (L × K))
          ⟨fun s => (E.μ n a (n + a) rfl (f s.2) (g' s.1).1, (g' s.1).2),
            (continuous_mul rfl (hf.comp continuous_snd)
              (g'.continuous.comp continuous_fst).fst).prodMk
                (g'.continuous.comp continuous_fst).snd⟩
    have h2 := (P.spectrum.continuous_act (n + k)).comp
      (((continuous_blockSum rfl 1).comp continuous_fst.fst).prodMk
        ((WithGeneratedByTopology.continuous_equiv.comp h1).comp
          (continuous_fst.snd.prodMk continuous_snd)))
    exact h2.congr fun p => (((mulHom P (f p.2)).f_act k p.1.1 _).trans
      (congrArg (P.spectrum.act (n + k) (blockSum rfl 1 p.1.1)) (mulHom_map P _ hd _ _))).symm
  exact (key.comp (((ψ.continuous_f k).comp hg).prodMk continuous_id)).congr fun t =>
    congrArg ((mulHom P (f t)).f k) (hψ k (g t))

/-- Multiplication by an element on the elements `C · (x ∧ y)`. -/
theorem mulHom_act_map {n a b k : ℕ} (e : E.X n) (h : a + b = k)
    (C : Matrix.orthogonalGroup (Fin k) ℝ) (x : E.X a) (y : X.X b) :
    (mulHom P e).f k (P.spectrum.act k C (P.ι.map a b k h x y)) =
      P.spectrum.act (n + k) (blockSum rfl 1 C)
        (P.ι.map (n + a) b (n + k) (by omega) (E.μ n a (n + a) rfl e x) y) :=
  ((mulHom P e).f_act k C _).trans
    (congrArg (P.spectrum.act (n + k) (blockSum rfl 1 C)) (mulHom_map P e h x y))

/-- Multiplication by the base point is constant. -/
theorem mulHom_base {n k : ℕ} (z : P.spectrum.X k) :
    (mulHom P (E.base n)).f k z = P.spectrum.base (n + k) := by
  obtain ⟨a, b, h, C, x, y, rfl⟩ := exists_eq_act_map P z
  rw [mulHom_act_map, (E.μ_base n a (n + a) rfl (E.base n) x).1,
    (P.ι.map_base (n + a) b (n + k) _ (E.base _) y).1, P.spectrum.act_base]

/-- `(Ae)z = (A ⊕ 1)(ez)` for an orthogonal matrix `A`. -/
theorem mulHom_act {n k : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (e : E.X n)
    (z : P.spectrum.X k) : (mulHom P (E.act n A e)).f k z =
      P.spectrum.act (n + k) (blockSum rfl A 1) ((mulHom P e).f k z) := by
  obtain ⟨a, b, h, C, x, y, rfl⟩ := exists_eq_act_map P z
  have h1 := E.μ_equivariant n a (n + a) rfl A 1 (blockSum rfl A 1) rfl e x
  rw [E.act_one] at h1
  have h2 := P.ι.map_equivariant (n + a) b (n + k) (by omega) (blockSum rfl A 1) 1
    (blockSum (by omega) (blockSum rfl A 1) 1) rfl (E.μ n a (n + a) rfl e x) y
  rw [X.act_one] at h2
  rw [mulHom_act_map, mulHom_act_map, h1, h2, ← P.spectrum.act_mul, ← P.spectrum.act_mul,
    blockSum_assoc rfl _ h rfl, blockSum_one, ← blockSum_mul, ← blockSum_mul, one_mul, one_mul,
    mul_one, mul_one]

/-- `σ(e, u)z` is `σ(ez, u)`, up to the exchange of the two last blocks of coordinates. -/
theorem mulHom_σ {n k p q : ℕ} (h₁ : n + p = q) (h₈ : n + k + p = q + k)
    (C : Matrix.orthogonalGroup (Fin (q + k)) ℝ) (hC : ∀ a b c,
      C.1 *ᵥ joinVec h₈ (joinVec rfl a b) c = joinVec rfl (joinVec h₁ a c) b)
    (e : E.X n) (z : P.spectrum.X k) (u : OnePoint (Fin p → ℝ)) :
    (mulHom P (E.σ n p q h₁ e u)).f k z =
      P.spectrum.act (q + k) C (P.spectrum.σ (n + k) p (q + k) h₈ ((mulHom P e).f k z) u) := by
  obtain ⟨a, b, h, D, x, y, rfl⟩ := exists_eq_act_map P z
  have h₅ : n + a + p = q + a := by omega
  have h₆ : q + a + b = q + k := by omega
  have h₇ : n + a + b = n + k := by omega
  obtain ⟨C₁, hC₁⟩ := exists_exchange h₁ rfl rfl h₅
  obtain ⟨C₂, hC₂⟩ := exists_exchange h₅ h₆ h₇ h₈
  have h2 : E.μ q a (q + a) rfl (E.σ n p q h₁ e u) x =
      E.act (q + a) C₁ (E.σ (n + a) p (q + a) h₅ (E.μ n a (n + a) rfl e x) u) :=
    (productPairing (𝟙 E) (𝟙 E)).map_σ_left n a p q (n + a) (q + a) h₁ rfl rfl h₅ C₁ hC₁ e x u
  have h3 (w : E.X (q + a)) := P.ι.map_equivariant (q + a) b (q + k) h₆ C₁ 1
    (blockSum h₆ C₁ 1) rfl w y
  simp only [X.act_one] at h3
  have h4 := P.ι.map_σ_left (n + a) b p (q + a) (n + k) (q + k) h₅ h₆ h₇ h₈ C₂ hC₂
    (E.μ n a (n + a) rfl e x) y u
  rw [mulHom_act_map, mulHom_act_map, h2, h3, h4, σ_act, ← P.spectrum.act_mul,
    ← P.spectrum.act_mul, ← P.spectrum.act_mul]
  refine congrArg (P.spectrum.act (q + k) · _) (orthogonal_ext h₈ fun v c => ?_)
  obtain ⟨s, w, rfl⟩ := exists_joinVec rfl v
  have h9 : (C * extend h₈ (blockSum rfl 1 D)).1 *ᵥ joinVec h₈ (joinVec rfl s w) c =
      joinVec rfl (joinVec h₁ s c) (D.1 *ᵥ w) := by
    rw [mulVec_mul, extend, blockSum_mulVec, blockSum_mulVec, OneMemClass.coe_one,
      OneMemClass.coe_one, Matrix.one_mulVec, Matrix.one_mulVec, hC]
  refine Eq.trans ?_ h9.symm
  obtain ⟨a', b', rfl⟩ := exists_joinVec h w
  rw [mulVec_mul, mulVec_mul, ← joinVec_assoc rfl h₇ h rfl, hC₂, blockSum_mulVec, hC₁,
    OneMemClass.coe_one, Matrix.one_mulVec, joinVec_assoc rfl h₆ h rfl, blockSum_mulVec,
    OneMemClass.coe_one, Matrix.one_mulVec]

/-- **The action of a ring spectrum `E` on a smash product `E ∧ X`**, with `e(x ∧ y) = ex ∧ y`. -/
def smashAction : Bimorphism E.toMatrixGroupSpectrum P.spectrum P.spectrum where
  map n k l h e z := h ▸ ((mulHom P e).f k z : P.spectrum.X (n + k))
  continuous_map n k l h K f := by
    subst h
    exact continuous_mulHom P f.continuous.fst f.continuous.snd
  map_base n k l h e z := by
    subst h
    exact ⟨mulHom_base P z, (mulHom P e).f_base k⟩
  map_equivariant n k l h A B C hC e z := by
    subst h
    obtain rfl : C = blockSum rfl A B := Subtype.ext hC
    refine (mulHom_act P A e _).trans ?_
    rw [(mulHom P e).f_act]
    refine (P.spectrum.act_mul _ _ _ _).symm.trans ?_
    rw [← blockSum_mul, one_mul, mul_one]
  map_σ_right n k p q m l h₁ h₂ h₃ h₄ e z u := by
    subst h₂ h₃
    exact (mulHom P e).f_σ k p q h₁ z u
  map_σ_left n k p q m l h₁ h₂ h₃ h₄ C hC e z u := by
    subst h₂ h₃
    exact mulHom_σ P h₁ h₄ C hC e z u

/-- The action on the elements `C · (x ∧ y)`. -/
theorem smashAction_act_map {n a b k l r : ℕ} (h : n + k = l) (h₁ : a + b = k) (h₂ : n + a = r)
    (h₃ : r + b = l) (e : E.X n) (C : Matrix.orthogonalGroup (Fin k) ℝ) (x : E.X a) (y : X.X b) :
    (smashAction P).map n k l h e (P.spectrum.act k C (P.ι.map a b k h₁ x y)) =
      P.spectrum.act l (blockSum h 1 C) (P.ι.map r b l h₃ (E.μ n a r h₂ e x) y) := by
  subst h h₂
  exact mulHom_act_map P e h₁ C x y

/-- The action on the elements `x ∧ y`. -/
theorem smashAction_map {n a b k l r : ℕ} (h : n + k = l) (h₁ : a + b = k) (h₂ : n + a = r)
    (h₃ : r + b = l) (e : E.X n) (x : E.X a) (y : X.X b) :
    (smashAction P).map n k l h e (P.ι.map a b k h₁ x y) =
      P.ι.map r b l h₃ (E.μ n a r h₂ e x) y := by
  subst h h₂
  exact mulHom_map P e h₁ x y

/-- The action is associative. -/
theorem smashAction_mul (n m p k l : ℕ) (h₁ : n + m = k) (h₂ : k + p = l) (x : E.X n) (y : E.X m)
    (z : P.spectrum.X p) : (smashAction P).map k p l h₂ (E.μ n m k h₁ x y) z =
      (smashAction P).map n (m + p) l (by omega) x ((smashAction P).map m p (m + p) rfl y z) := by
  obtain ⟨a, b, h, C, x', y', rfl⟩ := exists_eq_act_map P z
  have h₃ : m + a + b = m + p := by omega
  have h₄ : k + a + b = l := by omega
  have h₅ : n + (m + a) = k + a := by omega
  rw [smashAction_act_map P h₂ h rfl h₄, smashAction_act_map P rfl h rfl h₃,
    smashAction_act_map P _ h₃ h₅ h₄, E.μ_assoc, ← blockSum_assoc h₁ h₂ rfl, blockSum_one]

/-- The unit acts as the identity. -/
theorem smashAction_one (n : ℕ) (z : P.spectrum.X n) :
    (smashAction P).map 0 n n (Nat.zero_add n) E.ι z = z := by
  obtain ⟨a, b, h, C, x, y, rfl⟩ := exists_eq_act_map P z
  have h0 (u : Fin 0 → ℝ) (v : Fin n → ℝ) : joinVec (Nat.zero_add n) u v = v := by
    rw [joinVec, Fin.append_left_nil _ _ rfl]
    rfl
  have h1 : blockSum (Nat.zero_add n) 1 C = C := orthogonal_ext (Nat.zero_add n) fun u v => by
    rw [blockSum_mulVec, h0, h0]
  rw [smashAction_act_map P _ h (Nat.zero_add a) h, (E.μ_unit a x).1, h1]

end ComplementaryLemmas.OrthogonalPairing
