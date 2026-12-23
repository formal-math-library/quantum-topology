/-
The symplectic orientation of the locus of a surface and that of the presentation by the relator.
-/
import Canon.Lemmas.Casson.PresentationFrame
import Canon.Lemmas.Casson.Sign.LocalSign
import Canon.Lemmas.Casson.SymplecticOrientation
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.SU2Rep.LocusTangent
import Mathlib.GroupTheory.Perm.Fin

/-!
# The symplectic orientation and the relator of the surface

The surface group is presented by the product of commutators.  A representation space is then the
level set of a map `SU(2) ^ (2 g) → SU(2)` modulo conjugation and has the orientation induced
from those of the source and the target.  The symplectic orientation of Casson's conventions is
`(-1) ^ (g + 1)` times this one.

## Main results

* `Casson.HeegaardSign.isPositiveSymplecticFrame_iff_isPositiveTraceFrame`
* `Casson.HeegaardSign.isSymplecticOrientation_iff_isPresentationOrientation`
-/

noncomputable section

open Matrix SU2Rep Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace Casson.HeegaardSign

variable {Γ F : Type*} [Group Γ] [Group F] {g n : ℕ}

/-- A rotation, iterated. -/
theorem val_finRotate_pow (m k : ℕ) (i : Fin (m + 1)) :
    ((finRotate (m + 1) ^ k) i : ℕ) = ((i : ℕ) + k) % (m + 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, Nat.add_assoc]

/-- Moving the first three places behind the next `n`, an even number, is an even permutation
of `n + 3 + 3` places that fixes the last three. -/
def frontShift (n : ℕ) : Equiv.Perm (Fin (n + 3 + 3)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (finRotate (n + 3) ^ n) (Equiv.refl _))

/-- The sign of the shift. -/
theorem sign_frontShift (hn : Even n) : Equiv.Perm.sign (frontShift n) = 1 := by
  rw [frontShift, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_pow, sign_finRotate,
    ← pow_mul, Equiv.Perm.sign_refl, mul_one]
  exact (hn.mul_left _).neg_one_pow

/-- The place of a shifted place. -/
theorem val_frontShift (q : Fin (n + 3 + 3)) :
    (frontShift n q : ℕ) =
      if (q : ℕ) < 3 then n + q else if (q : ℕ) < n + 3 then q - 3 else q := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · have h : frontShift n (Fin.castAdd 3 i) = Fin.castAdd 3 ((finRotate (n + 3) ^ n) i) := by
      simp [frontShift, Equiv.permCongr_apply]
    rw [h, Fin.val_castAdd, val_finRotate_pow (n + 2) n i, Fin.val_castAdd]
    have := i.isLt
    split_ifs with h1
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show (i : ℕ) + n = ((i : ℕ) - 3) + (n + 2 + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  · have h : frontShift n (Fin.natAdd (n + 3) i) = Fin.natAdd (n + 3) i := by
      simp [frontShift, Equiv.permCongr_apply]
    rw [h, Fin.val_natAdd]
    split_ifs <;> omega

variable {a b : Fin g → Γ} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The letter of a place in a family of consecutive pairs. -/
theorem letters_eq {c : Fin (2 * g) → F} {p : F →* Γ} (ha : ∀ i, p (evenTerms c i) = a i)
    (hb : ∀ i, p (oddTerms c i) = b i) (i : Fin g) (e : Fin 2) :
    p (c ⟨2 * i + e, by omega⟩) = letters a b (i, e) := by
  fin_cases e
  exacts [ha i, hb i]

/-- The frame of tangents, orbit directions and normals in the coordinates of the generators. -/
theorem det_presentationFrame_eq (hn : n + 6 = 6 * g) (hne : Even n) {c : Fin (2 * g) → F}
    {p : F →* Γ} (ha : ∀ i, p (evenTerms c i) = a i) (hb : ∀ i, p (oddTerms c i) = b i)
    (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) (ν : Fin 1 → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ)
    (h : 3 + (n + 1 * 3) = 2 * g * 3) :
    (Matrix.of fun q s : Fin (2 * g * 3) =>
        cocycleCoord c (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν
          (Fin.cast h.symm q)) s).det =
      (frame hn (Matrix.of fun x j => slotCoords a b (f j) x)
        (-orbitDirections (letterTuple a b ρ))
        (Matrix.of fun x l =>
          su2CoordLin x.2 (ν 0 l (c ⟨2 * x.1.1 + x.1.2, by omega⟩)))).det := by
  set σ : Equiv.Perm (Fin (2 * g * 3)) := (finCongr (by omega)).permCongr (frontShift n) with hσ
  set eS : Fin (2 * g * 3) ≃ Slot g := (finCongr (by ring)).trans (slotOrder g) with heS
  set Fr := frame hn (Matrix.of fun x j => slotCoords a b (f j) x)
    (-orbitDirections (letterTuple a b ρ))
    (Matrix.of fun x l => su2CoordLin x.2 (ν 0 l (c ⟨2 * x.1.1 + x.1.2, by omega⟩))) with hFr
  have horb : ∀ x : Slot g, ∀ l, su2CoordLin x.2 (orbitCocycle (ρ.comp p) l
      (c ⟨2 * x.1.1 + x.1.2, by omega⟩)) = (-orbitDirections (letterTuple a b ρ)) x l := by
    intro x l
    have h1 := congrFun (coord_tangent_of (letterTuple a b ρ)
      (orbit (letterTuple a b ρ) (Pi.single l 1)) x.1) x.2
    rw [tangent_orbit] at h1
    have h2 : su2Mat ((Pi.single l (1 : ℝ) : Fin 3 → ℝ) 0) ((Pi.single l (1 : ℝ) : Fin 3 → ℝ) 1)
        ((Pi.single l (1 : ℝ) : Fin 3 → ℝ) 2) = su2Basis l := by
      fin_cases l <;> simp [su2Basis]
    rw [h2] at h1
    simp only [FreeGroup.lift_apply_of, letterTuple] at h1
    rw [Matrix.neg_apply, orbitDirections, LinearMap.toMatrix'_apply, ← h1, ← map_neg, neg_sub]
    simp only [orbitCocycle, MonoidHom.comp_apply, letters_eq ha hb]
  have key : ∀ q s, cocycleCoord c
      (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s =
        Fr (eS s) (eS (σ q)) := by
    intro q s
    rw [cocycleCoord_eq_su2CoordLin]
    have hs : (finProdFinEquiv.symm s).1 =
        (⟨2 * (eS s).1.1 + (eS s).1.2, by omega⟩ : Fin (2 * g)) ∧
        (finProdFinEquiv.symm s).2 = (eS s).2 := by
      constructor <;> refine Fin.ext ?_ <;> simp [eS, slotOrder, finProdFinEquiv]
      all_goals omega
    rw [hs.1, hs.2]
    obtain ⟨u, hu⟩ : ∃ u, eS (σ q) = frameColumns hn u :=
      ⟨_, ((frameColumns hn).apply_symm_apply _).symm⟩
    have hval : position (eS (σ q)) =
        if (q : ℕ) < 3 then n + q else if (q : ℕ) < n + 3 then q - 3 else q := by
      have e : ∀ t, position (eS t) = t := fun t => by
        rw [← val_slotOrder_symm]
        simp [eS]
      rw [e]
      simp only [hσ, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, val_frontShift]
      rfl
    rw [hu] at hval
    rw [hFr, frame, submatrix_apply, hu, Equiv.symm_apply_apply, id]
    rcases u with j | l | l
    · rw [position_frameColumns_inl] at hval
      have hq : Fin.cast h.symm q = Fin.natAdd 3 (Fin.castAdd (1 * 3) j) := by
        refine Fin.ext ?_
        simp
        split_ifs at hval <;> omega
      rw [hq, presentationFrame, Fin.append_right, Fin.append_left, fromCols_apply_inl, of_apply,
        slotCoords_apply, ← letters_eq ha hb]
      rfl
    · rw [position_frameColumns_inr_inl] at hval
      have hq : Fin.cast h.symm q = Fin.castAdd (n + 1 * 3) l := by
        refine Fin.ext ?_
        simp
        split_ifs at hval <;> omega
      rw [hq, presentationFrame, Fin.append_left, fromCols_apply_inr, fromCols_apply_inl]
      exact horb _ _
    · rw [position_frameColumns_inr_inr] at hval
      have hq : Fin.cast h.symm q =
          Fin.natAdd 3 (Fin.natAdd n (finProdFinEquiv ((0 : Fin 1), l))) := by
        refine Fin.ext ?_
        simp [finProdFinEquiv]
        split_ifs at hval <;> omega
      rw [hq, presentationFrame, Fin.append_right, Fin.append_right, fromCols_apply_inr,
        fromCols_apply_inr, Equiv.symm_apply_apply]
      rfl
  rw [show (Matrix.of fun q s : Fin (2 * g * 3) => cocycleCoord c
      (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s) =
        ((Fr.submatrix eS eS)ᵀ).submatrix σ id from Matrix.ext key,
    det_permute, det_transpose, det_submatrix_equiv_self, hσ, Equiv.Perm.sign_permCongr,
    sign_frontShift hne]
  simp

/-- The product of the commutators of consecutive elements goes to the relator. -/
theorem map_commutatorWord_eq_relator {c : Fin (2 * g) → F}
    (φ : F →* FreeGroup (Fin g × Fin 2))
    (hφ : ∀ (i : Fin g) (e : Fin 2), φ (c ⟨2 * i + e, by omega⟩) = FreeGroup.of (i, e)) :
    φ (commutatorWord c) = relator g := by
  have h0 : ∀ i : Fin g, φ (c ⟨2 * (i : ℕ), by omega⟩) = FreeGroup.of (i, 0) := fun i => hφ i 0
  have h1 : ∀ i : Fin g, φ (c ⟨2 * (i : ℕ) + 1, by omega⟩) = FreeGroup.of (i, 1) :=
    fun i => hφ i 1
  simp [relator_eq_prod, commutatorWord, map_list_prod, List.map_ofFn, Function.comp_def, h0, h1,
    letterA, letterB]

/-- Normal crossed homomorphisms of the free group of the punctured surface. -/
theorem exists_normals (hab : IsStandardGenerators a b) (hρ : IsIrreducible ρ)
    (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ} (ha : ∀ i, p (evenTerms c i) = a i)
    (hb : ∀ i, p (oddTerms c i) = b i) :
    ∃ ν : Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ e, ν e ∈ cocycles (ρ.comp p)) ∧ ∀ e, ν e (commutatorWord c) = su2Basis e := by
  set x := letterTuple a b ρ
  set R := relatorMatrix x with hR
  have hx := lift_letterTuple_relator (ρ := ρ) hab
  have hinj : ∀ v : Fin 3 → ℝ, Rᵀ *ᵥ v = 0 → v = 0 := fun v hv => by
    have h := congrArg (· *ᵥ v) (skewMatrix_mul_neg_orbitDirections hx)
    simp only [smul_mulVec, ← hR, x, hv, smul_zero, ← mulVec_mulVec, neg_mulVec] at h
    have hdet : IsUnit (skewMatrix x).det := by
      rw [det_skewMatrix, hx]
      simp
    have h1 : orbit x v = 0 := by
      have h2 := congrArg ((skewMatrix x)⁻¹ *ᵥ ·) h
      rw [← LinearMap.toMatrix'_mulVec, ← orbitDirections]
      simpa [x, ← mulVec_mulVec, mulVec_mulVec _ (skewMatrix x)⁻¹, nonsing_inv_mul _ hdet,
        mulVec_neg] using h2
    refine eq_zero_of_sum_smul_orbitCocycle hρ (funext fun δ => ?_)
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.lift (letters a b) w = δ := by
      obtain ⟨w, rfl⟩ := hab.1 δ
      refine ⟨FreeGroup.lift (Sum.elim letterA letterB) w, DFunLike.congr_fun
        (FreeGroup.ext_hom ((FreeGroup.lift (letters a b)).comp
          (FreeGroup.lift (Sum.elim letterA letterB))) _ ?_) w⟩
      rintro (i | i) <;> simp [letterA, letterB, letters]
    have h2 := congrFun (tangent_orbit x v) w
    rw [h1, tangent, map_zero, show freeCocycle (FreeGroup.lift x) 0 w = 0 from
      (freeCocycleLin (FreeGroup.lift x) w).map_zero] at h2
    have h3 : FreeGroup.lift x w = ρ (FreeGroup.lift (letters a b) w) := by
      simp [x, lift_letterTuple]
    rw [h3] at h2
    rw [sum_smul_orbitCocycle, sum_smul_su2Basis]
    simpa [coboundaryMap] using congrArg Neg.neg h2.symm
  have hdet : IsUnit (R * Rᵀ).det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (hinj v (dotProduct_self_eq_zero.1 ?_))
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hv0, zero_dotProduct]
  set N := Rᵀ * (R * Rᵀ)⁻¹
  have hRN : R * N = 1 := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet]
  set φ : F →* FreeGroup (Fin g × Fin 2) :=
    c.lift fun s => FreeGroup.of (((finCongr (mul_comm 2 g)).trans finProdFinEquiv.symm) s)
  have hφ : ∀ (i : Fin g) (e : Fin 2), φ (c ⟨2 * i + e, by omega⟩) = FreeGroup.of (i, e) := by
    intro i e
    have h : (finProdFinEquiv.symm (Fin.cast (mul_comm 2 g)
        (⟨2 * (i : ℕ) + e, by omega⟩ : Fin (2 * g)))) = (i, e) := by
      refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
      simp [finProdFinEquiv]; omega
    rw [← h]
    simp [φ]
  have hcomp : (FreeGroup.lift x).comp φ = ρ.comp p := by
    refine c.ext_hom _ _ fun s => ?_
    obtain ⟨⟨i, e⟩, rfl⟩ :=
      ((finCongr (mul_comm 2 g)).trans finProdFinEquiv.symm).symm.surjective s
    have hs : (((finCongr (mul_comm 2 g)).trans finProdFinEquiv.symm).symm (i, e) : Fin (2 * g)) =
        ⟨2 * i + e, by omega⟩ := by
      refine Fin.ext ?_
      simp [finProdFinEquiv]; omega
    rw [hs, MonoidHom.comp_apply, hφ, MonoidHom.comp_apply, letters_eq ha hb,
      FreeGroup.lift_apply_of]
    rfl
  refine ⟨fun e γ => tangent x (Nᵀ e) (φ γ), fun e => ⟨fun γ => tangent_mem _ _ _, fun γ δ => ?_⟩,
    fun e => ?_⟩
  · show tangent x (fun k => N k e) (φ (γ * δ)) = tangent x (fun k => N k e) (φ γ) +
      ((ρ.comp p) γ).1 * tangent x (fun k => N k e) (φ δ) * ((ρ.comp p) γ)⁻¹.1
    rw [map_mul, tangent_mul, ← hcomp]
    rfl
  · show tangent x (fun k => N k e) (φ (commutatorWord c)) = su2Basis e
    rw [map_commutatorWord_eq_relator φ hφ, tangent_relator]
    have h : relatorLin x (fun k => N k e) = Pi.single e 1 := by
      rw [← LinearMap.toMatrix'_mulVec, ← relatorMatrix, ← hR]
      funext t
      refine Eq.trans ?_ ((congrFun (congrFun hRN t) e).trans (by simp [Matrix.one_apply,
        Pi.single_apply]))
      rfl
    rw [h]
    fin_cases e <;> simp [su2Basis]

/-- A change of the tangents multiplies the determinant of the frame by that of the change. -/
theorem det_presentationFrame_change {m : ℕ} {ν : Fin 1 → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ}
    (c : Fin m → F) {p : F →* Γ} {f f' : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ j, f' j - ∑ i, Q i j • f i ∈ coboundaries ρ)
    (h : 3 + (n + 1 * 3) = m * 3) :
    (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c
      (presentationFrame (ρ.comp p) (fun j => f' j ∘ p) ν (Fin.cast h.symm q)) s).det =
    Q.det * (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c
      (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s).det := by
  choose C hC using fun j => exists_sum_orbitCocycle_eq (hQ j)
  set e : Fin 3 ⊕ Fin n ⊕ Fin (1 * 3) ≃ Fin (m * 3) :=
    (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv).trans (finCongr h) with he
  set A : (Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) →
      Matrix (Fin 3 ⊕ Fin n ⊕ Fin (1 * 3)) (Fin 3 ⊕ Fin n ⊕ Fin (1 * 3)) ℝ := fun f =>
    (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c
      (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s).submatrix e e
    with hA
  rw [← det_submatrix_equiv_self e, ← det_submatrix_equiv_self e (Matrix.of fun q s =>
    cocycleCoord c (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s)]
  change (A f').det = Q.det * (A f).det
  have key : A f' = fromBlocks 1 0 (fromRows (Matrix.of C) 0)
      (fromBlocks Qᵀ 0 0 1) * A f := by
    have hq : ∀ r, Fin.cast h.symm (e r) =
        Sum.elim (Fin.castAdd _) (Fin.natAdd 3 ∘ finSumFinEquiv) r := by
      rintro (r | r) <;> exact Fin.ext rfl
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases r with i | j | l
    · simp [hA, hq, presentationFrame, Matrix.one_apply]
    · have hf' : f' j ∘ p = ∑ e', C j e' • orbitCocycle (ρ.comp p) e' + ∑ i, Q i j • (f i ∘ p) := by
        funext x
        have := congrFun (hC j) (p x)
        simp [orbitCocycle, Finset.sum_apply] at this ⊢
        rw [this]
        abel
      have hadd : ∀ (u v : F → Matrix (Fin 2) (Fin 2) ℂ) s,
          cocycleCoord c (u + v) s = cocycleCoord c u s + cocycleCoord c v s := fun u v s => by
        simp [cocycleCoord_eq_su2CoordLin]
      simp [hA, hq, presentationFrame, hf', hadd, cocycleCoord_sum_smul]
    · simp [hA, hq, presentationFrame, Matrix.one_apply]
  rw [key, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_one, det_transpose,
    one_mul, mul_one]

/-- A symplectic family, followed by the orbit directions and by normals of the relator, is a
frame of sign `(-1) ^ (g + 1)`. -/
theorem det_presentationFrame_pos (hn : n + 6 = 6 * g) (hab : IsStandardGenerators a b)
    (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ} (ha : ∀ i, p (evenTerms c i) = a i)
    (hb : ∀ i, p (oddTerms c i) = b i) (h : 3 + (n + 1 * 3) = 2 * g * 3)
    {f : Fin n → cocycles ρ}
    (hω : (Matrix.of fun i j => goldmanPairing hab ρ (f i) (f j)) = symplecticMatrix n)
    {ν : Fin 1 → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ}
    (hν : ∀ i e, ν i e ∈ cocycles (ρ.comp p))
    (hνr : ∀ e, ν 0 e (commutatorWord c) = su2Basis e) :
    0 < (-1) ^ (g + 1) * (Matrix.of fun q s : Fin (2 * g * 3) => cocycleCoord c
      (presentationFrame (ρ.comp p) (fun j => (f j).1 ∘ p) ν (Fin.cast h.symm q)) s).det := by
  rw [det_presentationFrame_eq hn ⟨3 * g - 3, by omega⟩ ha hb (fun j => (f j).1) ν h]
  refine det_frame_pos_of_symplectic (lift_letterTuple_relator hab) hn _ ?_ ?_ _ ?_
  · ext t j
    exact congrFun ((LinearMap.toMatrix'_mulVec (relatorLin (letterTuple a b ρ)) _).trans
      (relatorLin_slotCoords hab (f j).2)) t
  · rw [← hω]
    ext i j
    exact foxForm_slotCoords (f i).2 (f j).2
  · have e : relatorMatrix (letterTuple a b ρ) * (Matrix.of fun (x : Slot g) l =>
        su2CoordLin x.2 (ν 0 l (c ⟨2 * x.1.1 + x.1.2, by omega⟩))) = 1 := by
      ext t l
      set ψ : FreeGroup (Fin g × Fin 2) →* F :=
        FreeGroup.lift fun k => c ⟨2 * k.1 + k.2, by omega⟩ with hψ
      have hψr : ψ (relator g) = commutatorWord c := by
        simp [hψ, relator_eq_prod, commutatorWord, map_list_prod, List.map_ofFn,
          Function.comp_def, letterA, letterB]
      have hψρ : (ρ.comp p).comp ψ = FreeGroup.lift (letterTuple a b ρ) := by
        refine FreeGroup.ext_hom _ _ fun k => ?_
        obtain ⟨i, e⟩ := k
        simp [hψ, letterTuple, letters_eq ha hb]
      have hval : ν 0 l ∘ ψ = tangent (letterTuple a b ρ)
          (fun x : Slot g => su2CoordLin x.2 (ν 0 l (c ⟨2 * x.1.1 + x.1.2, by omega⟩))) := by
        rw [comp_eq_freeCocycle (ρ.comp p) ψ (hν 0 l).2, hψρ, tangent]
        congr 1
        funext k
        rw [su2Family_apply, hψ, FreeGroup.lift_apply_of, su2Mat_su2CoordLin ((hν 0 l).1 _)]
      calc _ = relatorLin (letterTuple a b ρ) _ t :=
            congrFun (LinearMap.toMatrix'_mulVec (relatorLin (letterTuple a b ρ))
              fun x : Slot g => su2CoordLin x.2 (ν 0 l (c ⟨2 * x.1.1 + x.1.2, by omega⟩))) t
        _ = su2CoordLin t (ν 0 l (commutatorWord c)) := by
            rw [relatorLin_apply, ← hval, Function.comp_apply, hψr]
        _ = _ := by
            rw [hνr, ← su2Coord_eq_su2CoordLin]
            fin_cases l <;> fin_cases t <;> simp [su2Basis, su2Coord_su2Mat]
    rw [e, det_one]
    exact one_pos

/-- **The symplectic orientation and the orientation of the presentation.**  At an irreducible
representation of a surface group of genus `g`, let `π` be a permutation of sign `(-1) ^ (g + 1)`.
Trace functions are positively oriented for the symplectic form exactly when, permuted by `π`, they
are positively oriented for the presentation of the group by the product of commutators. -/
theorem isPositiveSymplecticFrame_iff_isPositiveTraceFrame (hn : n + 6 = 6 * g)
    (hab : IsStandardGenerators a b) (hρ : IsIrreducible ρ) (c : FreeGroupBasis (Fin (2 * g)) F)
    {p : F →* Γ} (ha : ∀ i, p (evenTerms c i) = a i) (hb : ∀ i, p (oddTerms c i) = b i)
    {π : Equiv.Perm (Fin n)} (hπ : Equiv.Perm.sign π = (-1) ^ (g + 1)) (γ : Fin n → Γ) :
    IsPositiveSymplecticFrame hab ρ γ ↔
      IsPositiveTraceFrame c (fun _ : Fin 1 => commutatorWord c) p ρ (γ ∘ π) := by
  have : HasTraceCharts Γ n := by
    obtain rfl : n = 6 * g - 6 := by omega
    exact hab.hasTraceCharts
  have hΓ : HasTangentCharts Γ n := by
    obtain rfl : n = 6 * g - 6 := by omega
    exact hab.hasTangentCharts
  have hρ' : RepSpace.mk ρ ∈ irreducibleLocus Γ := mk_mem_irreducibleLocus_iff.2 hρ
  have hne : Even n := ⟨3 * g - 3, by omega⟩
  have h : 3 + (n + 1 * 3) = 2 * g * 3 := by omega
  have hπ' : ((Equiv.Perm.sign π : ℤ) : ℝ) = (-1) ^ (g + 1) := by simp [hπ]
  constructor
  · rintro ⟨f, hω, hdet⟩
    obtain ⟨ν, hν, hνr⟩ := exists_normals hab hρ c ha hb
    have hQ : ∀ j, (f (π j)).1 -
        ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id π i j • (f i).1 ∈ coboundaries ρ :=
      fun j => by simp [Matrix.one_apply]
    refine ⟨h, fun j => (f (π j)).1, fun _ => ν, fun j => (f (π j)).2, fun _ => hν,
      fun i e i' => ?_, ?_, ?_⟩
    · rw [if_pos (Subsingleton.elim i i')]
      exact hνr e
    · rw [det_presentationFrame_change c hQ h, det_permute', det_one, mul_one, hπ']
      exact det_presentationFrame_pos hn hab c ha hb h hω (fun _ => hν) hνr
    · rwa [← det_submatrix_equiv_self π] at hdet
  · rintro ⟨h', f', ν, hf', hν, hνr, hD, hdet'⟩
    obtain ⟨o, hab', ho⟩ : ∃ o, IsSymplecticOrientation (n := n) a b o := by
      obtain rfl : n = 6 * g - 6 := by omega
      exact Casson.exists_isSymplecticOrientation hab
    obtain ⟨⟨γ₀, f, hω, hγ₀⟩, -⟩ := ho ρ hρ'
    have hD₀ := det_presentationFrame_pos hn hab c ha hb h' hω hν fun e => by
      simpa using hνr 0 e 0
    have hT : ∀ j, (f j).1 ∈ cocycles ρ := fun j => (f j).2
    have hw : traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ'⟩)
        (fun j => (f j).1) ≠ 0 := fun h0 => by
      have h1 := hΓ.traceTangentDet_eq_det_mfderiv_mul hρ' γ₀ hT
      rw [h0, mul_zero] at h1
      exact hγ₀.ne' h1
    obtain ⟨Q, hQ, hQdet⟩ := exists_change hΓ hρ' hT hf' hw
    refine ⟨f, hω, ?_⟩
    have hchange := det_presentationFrame_change (ν := ν) (p := p) c hQ h'
    rw [hchange] at hD
    have h2 := hΓ.traceTangentDet_eq_det_mfderiv_mul hρ' γ hf'
    rw [hQdet, mul_left_comm, ← hΓ.traceTangentDet_eq_det_mfderiv_mul hρ' γ hT] at h2
    have h3 : 0 < (-1) ^ (g + 1) * traceTangentDet ρ γ f' := by
      rw [← hπ']
      exact hdet'.trans_eq (det_permute π (Matrix.of fun i j => traceDeriv ρ (γ i) (f' j)))
    rw [h2] at h3
    refine pos_of_mul_pos_left ((mul_pos (mul_pos h3 hD) hD₀).trans_eq ?_)
      (sq_nonneg ((-1) ^ (g + 1) * Q.det * (Matrix.of fun q s => cocycleCoord c
        (presentationFrame (ρ.comp p) (fun j => (f j).1 ∘ p) ν (Fin.cast h'.symm q)) s).det))
    change _ = traceTangentDet ρ γ (fun j => (f j).1) * _
    ring

/-- Exchanging two trace functions reverses the orientation of the coordinates. -/
theorem preservesAt_traceCoord_comp_swap [HasTraceCharts Γ n]
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)} {i j : Fin n} (hij : i ≠ j)
    {γ : Fin n → Γ} {x : irreducibleLocus Γ}
    (h : o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) x) :
    (-o).PreservesAt (Manifold.Orientation.euclidean n) (traceCoord (γ ∘ Equiv.swap i j)) x := by
  have hcomp : traceCoord (γ ∘ Equiv.swap i j) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ∘ traceCoord γ := by
    funext x
    ext k
    simp [traceCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have h2 := (euclidean_preservesAt_neg_swap hij _).comp h
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap i j)).differentiable.differentiableAt.mdifferentiableAt
    ((contMDiff_traceCoord_locus _).mdifferentiableAt (by simp))
  rwa [← hcomp, ← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg] at h2

/-- The symplectic orientation is, in odd genus, the orientation induced by the presentation of the
surface group by the product of commutators, and in even genus the reverse of it. -/
theorem isSymplecticOrientation_iff_isPresentationOrientation (hn : n + 6 = 6 * g)
    [HasTraceCharts Γ n] {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (hab : IsStandardGenerators a b) (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ}
    (hp : Function.Surjective p) (hker : p.ker = Subgroup.normalClosure {commutatorWord c})
    (ha : ∀ i, p (evenTerms c i) = a i) (hb : ∀ i, p (oddTerms c i) = b i) :
    (Odd g → (IsSymplecticOrientation a b o ↔
        IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p o)) ∧
      (Even g → (IsSymplecticOrientation a b o ↔
        IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p (-o))) := by
  have key : ∀ (π : Equiv.Perm (Fin n)) (o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)),
      Equiv.Perm.sign π = (-1) ^ (g + 1) → (∀ γ x,
        o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) x ↔
          o'.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord (γ ∘ π)) x) →
      (IsSymplecticOrientation a b o ↔
        IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p o') := by
    intro π o' hπ hoo'
    have e := fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hρ : RepSpace.mk ρ ∈ _) =>
      isPositiveSymplecticFrame_iff_isPositiveTraceFrame hn hab
        (mk_mem_irreducibleLocus_iff.1 hρ) c ha hb hπ
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hp, by rw [hker, Set.range_const], fun ρ hρ => ?_⟩
      obtain ⟨⟨γ, hγ⟩, hall⟩ := h ρ hρ
      refine ⟨⟨γ ∘ π, (e ρ hρ γ).1 hγ⟩, fun γ hγ => ?_⟩
      have hγπ : γ = (γ ∘ π.symm) ∘ π := by ext; simp
      rw [hγπ] at hγ ⊢
      exact (hoo' _ _).1 (hall _ ((e ρ hρ _).2 hγ))
    · rintro ⟨_, _, h⟩
      refine ⟨hab, fun ρ hρ => ?_⟩
      obtain ⟨⟨γ, hγ⟩, hall⟩ := h ρ hρ
      have hγπ : γ = (γ ∘ π.symm) ∘ π := by ext; simp
      rw [hγπ] at hγ
      exact ⟨⟨_, (e ρ hρ _).2 hγ⟩, fun γ hγ => (hoo' _ _).2 (hall _ ((e ρ hρ γ).1 hγ))⟩
  refine ⟨fun hg => key 1 o (by simp [hg.add_one.neg_one_pow]) fun _ _ => Iff.rfl, fun hg => ?_⟩
  have hne : (⟨0, by grind⟩ : Fin n) ≠ ⟨1, by grind⟩ := by simp
  refine key (Equiv.swap _ _) (-o) (by rw [Equiv.Perm.sign_swap hne, hg.add_one.neg_one_pow])
    fun γ x => ⟨preservesAt_traceCoord_comp_swap hne, fun h => ?_⟩
  simpa [Function.comp_def, Manifold.Orientation.neg_neg] using
    preservesAt_traceCoord_comp_swap hne h

end Casson.HeegaardSign

end
