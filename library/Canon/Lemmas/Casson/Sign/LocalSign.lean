import Canon.Lemmas.Casson.PresentationOrientation
import Canon.Lemmas.Casson.Sign.Orientation
import Canon.Lemmas.SU2Rep.LocusSign

/-!
# Signs of frames for Casson's orientations

The sign of a frame of the locus of a surface of genus `g` for the symplectic orientation is
`(-1) ^ (g + 1)` times that of the determinant of its coordinates followed by the reversed orbit
directions and by normals; that of a frame of the locus of a free group for a free basis is that of
the orbit directions followed by its coordinates. Hence the sign of an intersection of two such loci
is, up to `(-1) ^ (g + 1)`, a product of three determinants.

## Main results

* `Casson.HeegaardSign.det_frame_pos_of_symplectic`
* `Casson.HeegaardSign.locusSign_symplectic`
* `Casson.HeegaardSign.locusSign_presentation`
-/

noncomputable section

open Matrix SU2Rep Casson.IsCassonOrientation
open scoped Manifold

namespace Casson.HeegaardSign

variable {Γ : Type*} [Group Γ] {g n : ℕ}

/-- The letters of two families. -/
def letters (a b : Fin g → Γ) (k : Fin g × Fin 2) : Γ :=
  ![a k.1, b k.1] k.2

/-- The values of a representation on the letters. -/
def letterTuple (a b : Fin g → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ) :=
  fun k => ρ (letters a b k)

/-- The coordinates of the values on the letters. -/
def slotCoords (a b : Fin g → Γ) : (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] (Slot g → ℝ) :=
  LinearMap.pi fun p => su2CoordLin p.2 ∘ₗ LinearMap.proj (letters a b p.1)

omit [Group Γ] in
/-- The value of the coordinates. -/
theorem slotCoords_apply (a b : Fin g → Γ) (f : Γ → Matrix (Fin 2) (Fin 2) ℂ) (p : Slot g) :
    slotCoords a b f p = su2CoordLin p.2 (f (letters a b p.1)) :=
  rfl

variable {a b : Fin g → Γ} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The representation of the free group on the letters. -/
theorem lift_letterTuple :
    FreeGroup.lift (letterTuple a b ρ) = ρ.comp (FreeGroup.lift (letters a b)) :=
  FreeGroup.ext_hom _ _ fun k => by simp [letterTuple]

/-- The letters sent to the families. -/
theorem lift_commutatorProd (k : ℕ) : FreeGroup.lift (letters a b)
    (commutatorProd (letterA (g := g)) letterB k) = commutatorProd a b k := by
  simp [commutatorProd, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def, letterA,
    letterB, letters]

/-- The relator is sent to the identity. -/
theorem lift_relator (hab : IsStandardGenerators a b) :
    FreeGroup.lift (letters a b) (relator g) = 1 := by
  rw [relator, lift_commutatorProd]
  exact hab.commutatorProd_eq_one

/-- The tuple of a representation satisfies the relation. -/
theorem lift_letterTuple_relator (hab : IsStandardGenerators a b) :
    FreeGroup.lift (letterTuple a b ρ) (relator g) = 1 := by
  rw [lift_letterTuple, MonoidHom.comp_apply, lift_relator hab, map_one]

/-- The tangent of the coordinates of a crossed homomorphism. -/
theorem tangent_slotCoords {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) :
    tangent (letterTuple a b ρ) (slotCoords a b f) = f ∘ FreeGroup.lift (letters a b) := by
  rw [tangent, lift_letterTuple, comp_eq_freeCocycle ρ (FreeGroup.lift (letters a b)) hf.2]
  congr 1
  funext k
  rw [su2Family_apply]
  simp only [slotCoords_apply, FreeGroup.lift_apply_of]
  exact su2Mat_su2CoordLin (hf.1 _)

/-- The differential of the relator kills crossed homomorphisms. -/
theorem relatorLin_slotCoords (hab : IsStandardGenerators a b)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) :
    relatorLin (letterTuple a b ρ) (slotCoords a b f) = 0 := by
  funext t
  rw [relatorLin_apply, tangent_slotCoords hf, Function.comp_apply, lift_relator hab,
    cocycle_one ρ hf, map_zero]
  rfl

/-- The pairing of the coordinates is the Goldman form. -/
theorem foxForm_slotCoords {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ)
    (hv : v ∈ cocycles ρ) :
    foxForm (letterTuple a b ρ) (slotCoords a b u) (slotCoords a b v) = goldmanForm a b ρ u v := by
  rw [foxForm_apply, tangent_slotCoords hu, tangent_slotCoords hv, lift_letterTuple, goldmanForm,
    goldmanForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cupForm, lift_commutatorProd, letterA, letterB, letters]

/-- The coordinates of a principal crossed homomorphism are an orbit direction. -/
theorem exists_slotCoords_eq_orbit {c : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hc : c ∈ coboundaries ρ) :
    ∃ k, slotCoords a b c = orbit (letterTuple a b ρ) k := by
  obtain ⟨X, hX, rfl⟩ := hc
  refine ⟨fun t => su2CoordLin t X, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun (coord_tangent_of (letterTuple a b ρ)
    (orbit (letterTuple a b ρ) fun t => su2CoordLin t X) p.1) p.2)
  rw [tangent_orbit, lift_letterTuple, slotCoords_apply]
  simp only [su2Mat_su2CoordLin hX, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  rfl

/-- A frame in terms of an independent one modulo principal crossed homomorphisms. -/
theorem exists_change [HasTraceCharts Γ n] (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) {f₀ f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf₀ : ∀ j, f₀ j ∈ cocycles ρ) (hf : ∀ j, f j ∈ cocycles ρ)
    (h₀ : traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f₀ ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, (∀ j, f j - ∑ i, P i j • f₀ i ∈ coboundaries ρ) ∧
      traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f =
        P.det * traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f₀ := by
  set w := chartWords (n := n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)
  set V₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => traceTangent ρ w (f₀ j) i with hV₀
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => traceTangent ρ w (f j) i with hV
  have hV₀u : IsUnit V₀.det := h₀.isUnit
  have hP : V₀ * (V₀⁻¹ * V) = V := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hV₀u, Matrix.one_mul]
  refine ⟨V₀⁻¹ * V, fun j => ?_, ?_⟩
  · refine (hΓ.tangentOfCocycle_eq_zero_iff hρ (Submodule.sub_mem _ (hf j)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf₀ i)))).1 ?_
    change traceTangent ρ w (f j - _) = 0
    rw [map_sub, map_sum, sub_eq_zero]
    refine PiLp.ext fun i => ?_
    refine Eq.trans (congrFun (congrFun hP.symm i) j) ?_
    simp [Matrix.mul_apply, hV₀, mul_comm]
  · change V.det = _
    conv_lhs => rw [← hP, det_mul]
    exact mul_comm _ _

/-- The alternating signs of the members of a frame of the locus of a surface of genus `g`. -/
theorem prod_neg_one_pow (hn : n + 6 = 6 * g) :
    ∏ j : Fin n, (-1 : ℝ) ^ (j : ℕ) = (-1) ^ (g + 1) := by
  have key : ∀ m : ℕ, ∏ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j = (-1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Even.neg_one_pow (even_two_mul m), Odd.neg_one_pow (odd_two_mul_add_one m), pow_succ]
      ring
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [Fin.prod_univ_eq_prod_range (fun j => (-1 : ℝ) ^ j) n, show n = 2 * (3 * k) by omega, key,
    pow_mul, add_assoc, pow_add]
  norm_num

/-- A symplectic frame of the kernel of the differential of the relator, then the reversed orbit
directions, then vectors with positive image: a frame of sign `(-1) ^ (g + 1)`. -/
theorem det_frame_pos_of_symplectic {x : (Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ}
    (hx : FreeGroup.lift x (relator g) = 1) (hn : n + 6 = 6 * g) (T : Matrix (Slot g) (Fin n) ℝ)
    (hT : relatorMatrix x * T = 0)
    (hω : (Matrix.of fun i j => foxForm x (Tᵀ i) (Tᵀ j)) = symplecticMatrix n)
    (N : Matrix (Slot g) (Fin 3) ℝ) (hN : 0 < (relatorMatrix x * N).det) :
    0 < (-1) ^ (g + 1) * (frame hn T (-orbitDirections x) N).det := by
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun j => (-1 : ℝ) ^ (j : ℕ)
  have hcol : ∀ j, (T * D)ᵀ j = (-1 : ℝ) ^ (j : ℕ) • Tᵀ j := fun j => by
    ext p
    simp [D, mul_comm]
  have hsmul : ∀ (c d : ℝ) (u v : Slot g → ℝ), foxForm x (c • u) (d • v) = c * d * foxForm x u v :=
    fun c d u v => by simp [mul_left_comm, mul_assoc]
  have h := det_frame_pos hx hn (T * D) (by rw [← Matrix.mul_assoc, hT, Matrix.zero_mul]) (by
    ext i j
    have hij : foxForm x (Tᵀ j) (Tᵀ i) = symplecticMatrix n j i := congrFun (congrFun hω j) i
    rw [of_apply, hcol, hcol]
    refine (hsmul _ _ _ _).trans ?_
    rw [hij]
    simp only [symplecticMatrix, of_apply]
    split_ifs with h₁ h₂ h₂
    · omega
    · rw [h₁.2, pow_succ, Even.neg_one_pow (Nat.even_iff.2 h₁.1)]
      ring
    · rw [h₂.2, pow_succ, Even.neg_one_pow (Nat.even_iff.2 h₂.1)]
      ring
    · ring) N hN
  have hframe : frame hn (T * D) (-orbitDirections x) N = frame hn T (-orbitDirections x) N *
      (fromBlocks D 0 0 1).submatrix (frameColumns hn).symm (frameColumns hn).symm := by
    rw [frame, frame, submatrix_mul_equiv]
    congr 1
    simp [fromCols_mul_fromBlocks]
  rwa [hframe, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_diagonal, prod_neg_one_pow hn, mul_comm] at h

/-- The sign of a frame for the symplectic orientation. -/
theorem locusSign_symplectic [HasTraceCharts Γ n] (hΓ : HasTangentCharts Γ n)
    (hn : n + 6 = 6 * g) {oS : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (ho : IsSymplecticOrientation a b oS) (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    {G : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ j, G j ∈ cocycles ρ)
    {N : Matrix (Slot g) (Fin 3) ℝ}
    (hN : 0 < (relatorMatrix (letterTuple a b ρ) * N).det) :
    locusSign oS ⟨RepSpace.mk ρ, hρ⟩ *
        SignType.sign (traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) G) =
      (-1) ^ (g + 1) * SignType.sign (frame hn (Matrix.of fun p j => slotCoords a b (G j) p)
        (-orbitDirections (letterTuple a b ρ)) N).det := by
  obtain ⟨hab, ho⟩ := ho
  obtain ⟨⟨γ, hγ⟩, hpres⟩ := ho ρ hρ
  obtain ⟨f, hω, hdet⟩ := id hγ
  set T : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ := fun j => (f j).1
  have hT : ∀ j, T j ∈ cocycles ρ := fun j => (f j).2
  set w := chartWords (n := n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)
  have hpos : 0 < traceTangentDet ρ γ T := hdet
  have hsign := hΓ.locusSign_eq_sign hρ (hpres γ hγ) hT hpos
  have hne : traceTangentDet ρ w T ≠ 0 := by
    intro h0
    rw [hΓ.traceTangentDet_eq_det_mfderiv_mul hρ γ hT, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨P, hP, hdetP⟩ := exists_change hΓ hρ hT hG hne
  choose k hk using fun j => exists_slotCoords_eq_orbit (a := a) (b := b) (hP j)
  set x := letterTuple a b ρ with hx
  set D := orbitDirections x with hD
  set MT : Matrix (Slot g) (Fin n) ℝ := Matrix.of fun p j => slotCoords a b (T j) p with hMT
  set C : Matrix (Fin 3) (Fin n) ℝ := Matrix.of fun t j => k j t with hC
  set U : Matrix (Fin n ⊕ (Fin 3 ⊕ Fin 3)) (Fin n ⊕ (Fin 3 ⊕ Fin 3)) ℝ :=
    fromBlocks P 0 (fromRows (-C) 0) 1 with hU
  have hMG : (Matrix.of fun p j => slotCoords a b (G j) p) = MT * P + D * C := by
    ext p j
    have h := congrFun (hk j) p
    rw [map_sub, map_sum, Pi.sub_apply, sub_eq_iff_eq_add] at h
    have e : (D * C) p j = orbit x (k j) p := by
      rw [hD, orbitDirections, ← LinearMap.toMatrix'_mulVec]
      rfl
    rw [of_apply, h, Matrix.add_apply, e, add_comm]
    simp [Matrix.mul_apply, hMT, mul_comm]
  have hframe : frame hn (MT * P + D * C) (-D) N =
      frame hn MT (-D) N * U.submatrix (frameColumns hn).symm (frameColumns hn).symm := by
    rw [frame, frame, submatrix_mul_equiv]
    congr 1
    simp [hU, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  have hMTω : (Matrix.of fun i j => foxForm x (MTᵀ i) (MTᵀ j)) = symplecticMatrix n := by
    rw [← hω]
    ext i j
    exact foxForm_slotCoords (hT i) (hT j)
  have hRT : relatorMatrix x * MT = 0 := by
    ext t j
    have h := congrFun (relatorLin_slotCoords hab (hT j)) t
    rw [relatorMatrix, ← LinearMap.toMatrix'_mulVec (relatorLin x) (slotCoords a b (T j))] at *
    exact h
  have hFT : (-1) ^ (g + 1) * SignType.sign (frame hn MT (-D) N).det = 1 := by
    have h := sign_pos
      (det_frame_pos_of_symplectic (lift_letterTuple_relator hab) hn MT hRT hMTω N hN)
    rwa [sign_mul, sign_pow, Left.sign_neg, sign_one] at h
  rw [hMG, hframe, det_mul, det_submatrix_equiv_self, hU, det_fromBlocks_zero₁₂, det_one, mul_one,
    sign_mul, ← mul_assoc, hFT, one_mul, hsign, hdetP, sign_mul]
  have key : ∀ s p : SignType, s ≠ 0 → s * (p * s) = p := by decide
  exact key _ _ (sign_ne_zero.2 hne)

/-- The sign of a frame for the orientation of a free basis. -/
theorem locusSign_presentation [HasTraceCharts Γ n] (hΓ : HasTangentCharts Γ n)
    (x : FreeGroupBasis (Fin g) Γ) (h : 3 + (n + 0 * 3) = g * 3)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (ho : IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ j, f j ∈ cocycles ρ) :
    locusSign o ⟨RepSpace.mk ρ, hρ⟩ *
        SignType.sign (traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f) =
      SignType.sign (freeFrameDet h x ρ f) := by
  obtain ⟨⟨γ, hγ⟩, hpres⟩ := ho.2.2 ρ hρ
  obtain ⟨h', f₀, ν, hf₀, -, -, hD, hdet⟩ := id hγ
  have hpos : 0 < traceTangentDet ρ γ f₀ := hdet
  have hν : ν = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  subst hν
  have hD' : 0 < freeFrameDet h x ρ f₀ := hD
  set w := chartWords (n := n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)
  have hsign := hΓ.locusSign_eq_sign hρ (hpres γ hγ) hf₀ hpos
  have hne : traceTangentDet ρ w f₀ ≠ 0 := by
    intro h0
    rw [hΓ.traceTangentDet_eq_det_mfderiv_mul hρ γ hf₀, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨P, hP, hdetP⟩ := exists_change hΓ hρ hf₀ hf hne
  rw [(isFrameDet_freeFrameDet x h).change ρ (mk_mem_irreducibleLocus_iff.1 hρ) f₀ f P hf₀ hf hP,
    sign_mul, sign_pos hD', mul_one, hsign, hdetP, sign_mul]
  have key : ∀ s p : SignType, s ≠ 0 → s * (p * s) = p := by decide
  exact key _ _ (sign_ne_zero.2 hne)

end Casson.HeegaardSign

end
