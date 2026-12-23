/-
Pulling subspaces back along linear maps, on Plücker points.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Elimination
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Plucker

/-!
# Transport of Plücker points

For a linear map `L : k^ι → k^ι'` and a subspace `W'` of codimension `d + m` whose preimage has
codimension `d`, the Plücker point of the preimage is, up to a factor, a linear expression in that
of `W'`, polynomial in the entries of `L`: one candidate for each choice of `m` further columns,
not all zero.  So for a closed set of Plücker points the condition that the preimage lies in it is
closed, also for a family over the projective line.

## Main results

* `Grassmannian.pluckerPoint_comap_mem_iff`: the candidates decide membership in a closed set.
* `Grassmannian.isAlgebraicSet_comap_mem`: the condition is closed in the parameters.
* `Grassmannian.isClosed_comap_mem`: it is closed in a closed family of subspaces.
* `Grassmannian.isClosed_sweep`: so is the sweep along the projective line.
-/

open Matrix

namespace Grassmannian

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {ι ι' : Type*} [DecidableEq ι'] {d m : ℕ}

/-- The columns of the images of the chosen basis vectors, and further unit columns. -/
def transportColumns {B : Type*} [CommRing B] (L : Matrix ι' ι B) (R : Fin m → ι')
    (J : Fin d → ι) : Fin (d + m) → ι' → B :=
  Fin.append (fun a l => L l (J a)) fun b => Pi.single (R b) 1

variable [Fintype ι']

/-- The candidate for a Plücker coordinate of a preimage. -/
def candidate {B : Type*} [CommRing B] (L : Matrix ι' ι B) (R : Fin m → ι')
    (y : (Fin (d + m) → ι') → B) : (Fin d → ι) → B :=
  fun J => ∑ K : Fin (d + m) → ι', (∏ j, transportColumns L R J j (K j)) * y K

/-- The candidates are natural. -/
theorem map_candidate {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C) (L : Matrix ι' ι B)
    (R : Fin m → ι') (y : (Fin (d + m) → ι') → B) (J : Fin d → ι) :
    φ (candidate L R y J) = candidate (L.map φ) R (fun K => φ (y K)) J := by
  simp only [candidate, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  induction j using Fin.addCases with
  | left a => simp [transportColumns]
  | right b =>
    simp only [transportColumns, Fin.append_right, Pi.single_apply]
    split_ifs <;> simp

variable {k : Type*} [Field k]

/-- The candidates are linear in the point. -/
theorem candidate_smul (L : Matrix ι' ι k) (R : Fin m → ι') (c : k)
    (y : (Fin (d + m) → ι') → k) : candidate (d := d) L R (c • y) = c • candidate L R y := by
  funext J
  simp only [candidate, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => by ring

/-- On minors a candidate is a determinant. -/
theorem candidate_minors (L : Matrix ι' ι k) (R : Fin m → ι') (M' : Matrix (Fin (d + m)) ι' k)
    (J : Fin d → ι) :
    candidate L R (minors M') J =
      (Matrix.of fun c j => (M' *ᵥ transportColumns L R J j) c).det := by
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun c j => (M' *ᵥ transportColumns L R J j) c)ᵀ =
      fun j => ∑ l, transportColumns L R J j l • fun c => M' c l := by
    ext j c
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [h]
  change _ = (Matrix.detRowAlternating (R := k) (n := Fin (d + m))).toMultilinearMap _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, minors,
    ← Matrix.det_transpose (M'.submatrix id K)]
  rfl

variable [Fintype ι]

/-- The candidates are proportional to the minors of the preimage, and not all zero. -/
theorem exists_candidate_eq {L : Matrix ι' ι k} {W' : Submodule k (ι' → k)}
    {M' : Matrix (Fin (d + m)) ι' k} (h' : Presents M' W') {M : Matrix (Fin d) ι k}
    (h : Presents M (W'.comap L.mulVecLin)) :
    ∃ c : (Fin m → ι') → k, (∀ R, candidate L R (minors M') = c R • minors M) ∧
      ∃ R, c R ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_rightInverse h.exists_isUnit_minor.choose_spec
  set B : Matrix (Fin (d + m)) (Fin d) k := M' * L * S with hB
  have hBM : M' * L = B * M := by
    refine Matrix.ext_iff_mulVec.2 fun v => ?_
    have hker : v - (S * M) *ᵥ v ∈ W'.comap L.mulVecLin := by
      rw [h.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS, Matrix.one_mul, sub_self]
    rw [Submodule.mem_comap, h'.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hker
    exact hker
  have hBinj : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have hv : S *ᵥ x ∈ W'.comap L.mulVecLin := by
      rw [Submodule.mem_comap, h'.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hB, hx]
    rw [h.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS,
      Matrix.one_mulVec] at hv
    exact hv
  let blk : (Fin m → ι') → Matrix (Fin (d + m)) (Fin (d + m)) k :=
    fun R => Matrix.of fun c => Fin.append (fun a => B c a) fun b => M' c (R b)
  refine ⟨fun R => (blk R).det, fun R => funext fun J => ?_, ?_⟩
  · rw [candidate_minors]
    have hprod : (Matrix.of fun c j => (M' *ᵥ transportColumns L R J j) c) =
        blk R * (Matrix.fromBlocks (M.submatrix id J) 0 0 (1 : Matrix (Fin m) (Fin m) k)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext c j
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      induction j using Fin.addCases with
      | left a =>
        have hc : (M' *ᵥ fun l => L l (J a)) c = (M' * L) c (J a) := rfl
        simp only [Matrix.of_apply, transportColumns, Fin.append_left, hc, hBM]
        simp [blk, Matrix.mul_apply]
      | right b =>
        simp [blk, transportColumns, Matrix.one_apply]
    rw [hprod, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
    rfl
  · -- columns of `M'` completing `B`
    set Q := LinearMap.range B.mulVecLin with hQ
    set W'' := LinearMap.ker (Q.mkQ.comp M'.mulVecLin) with hW''
    have hsurj : Function.Surjective (Q.mkQ.comp M'.mulVecLin) := by
      obtain ⟨S', hS'⟩ := exists_rightInverse h'.exists_isUnit_minor.choose_spec
      refine Q.mkQ_surjective.comp fun v => ⟨S' *ᵥ v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS', Matrix.one_mulVec]
    have hrank : Module.finrank k ((ι' → k) ⧸ W'') = m := by
      rw [(LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq]
      have h1 := Q.finrank_quotient_add_finrank
      have hQd : Module.finrank k Q = d := by
        rw [hQ, LinearMap.finrank_range_of_inj (f := B.mulVecLin)
          ((injective_iff_map_eq_zero _).2 hBinj), Module.finrank_pi, Fintype.card_fin]
      rw [Module.finrank_pi, Fintype.card_fin, hQd] at h1
      omega
    obtain ⟨M'', hM''⟩ := exists_presents hrank
    obtain ⟨R, hR⟩ := hM''.exists_isUnit_minor
    refine ⟨R, fun hdet => ?_⟩
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine hv (funext fun j => ?_)
    set x : Fin d → k := fun a => v (Fin.castAdd m a)
    set y : Fin m → k := fun b => v (Fin.natAdd d b)
    have hsum : B *ᵥ x + M' *ᵥ (∑ b, Pi.single (R b) (y b)) = 0 := by
      funext c
      rw [← congr_fun hv0 c, Matrix.mulVec_sum, Pi.add_apply, Finset.sum_apply]
      simp [blk, Matrix.mulVec, dotProduct, Fin.sum_univ_add, x, y, Pi.single_apply]
    have hmem : (∑ b, Pi.single (R b) (y b)) ∈ W'' := by
      rw [hW'', LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, hQ]
      exact ⟨-x, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_neg,
          eq_neg_of_add_eq_zero_right hsum]⟩
    have hy : y = 0 := by
      rw [hM''.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sum] at hmem
      by_contra hy
      refine hR.ne_zero (Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, hy, ?_⟩)
      refine Eq.trans ?_ hmem
      funext c
      simp [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hx : x = 0 := hBinj x (by simpa [hy] using hsum)
    induction j using Fin.addCases with
    | left a => exact congr_fun hx a
    | right b => exact congr_fun hy b

variable [Nonempty (Fin d → ι)] [Nonempty (Fin (d + m) → ι')]

/-- Whether the preimage lies in a closed set is decided by the candidates. -/
theorem pluckerPoint_comap_mem_iff {L : Matrix ι' ι k} {W' : Submodule k (ι' → k)}
    (hW' : Module.finrank k ((ι' → k) ⧸ W') = d + m)
    (hW : Module.finrank k ((ι → k) ⧸ W'.comap L.mulVecLin) = d)
    (Z : Set (Projectivization k ((Fin d → ι) → k))) :
    pluckerPoint d (W'.comap L.mulVecLin) ∈ Z ↔
      ∀ R, candidate L R (pluckerPoint (d + m) W').rep ∈ AffineVariety.coneOver Z := by
  obtain ⟨M', hM'⟩ := exists_presents hW'
  obtain ⟨M, hM⟩ := exists_presents hW
  obtain ⟨c, hc, R₀, hR₀⟩ := exists_candidate_eq hM' hM
  obtain ⟨a, ha⟩ := exists_rep_pluckerPoint hM'
  have hcand : ∀ R, candidate L R (pluckerPoint (d + m) W').rep = ((a : k) * c R) • minors M :=
    fun R => by rw [ha, Units.smul_def, candidate_smul, hc, smul_smul]
  simp only [hcand]
  rw [pluckerPoint_eq hM]
  refine ⟨fun h R => AffineVariety.isCone_coneOver Z _ _
    ((AffineVariety.mem_coneOver_iff hM.minors_ne_zero).2 h), fun h => ?_⟩
  have h1 := AffineVariety.isCone_coneOver Z (((a : k) * c R₀)⁻¹) _ (h R₀)
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero a.ne_zero hR₀), one_smul] at h1
  exact (AffineVariety.mem_coneOver_iff hM.minors_ne_zero).1 h1

omit [Nonempty (Fin d → ι)] [Nonempty (Fin (d + m) → ι')] [Fintype ι] in
/-- The equations of the preimage condition, over any algebra containing the parameters and the
coordinates of the point. -/
theorem exists_comap_equations (Z : Set (Projectivization k ((Fin d → ι) → k))) (hZ : IsClosed Z)
    {A : Type*} [CommRing A] [Algebra k A] (L : Matrix ι' ι A)
    (Y : (Fin (d + m) → ι') → A) :
    ∃ S : Set A, ∀ φ : A →ₐ[k] k,
      (∀ R, candidate (L.map φ) R (fun K => φ (Y K)) ∈ AffineVariety.coneOver Z) ↔
        ∀ p ∈ S, φ p = 0 := by
  obtain ⟨T, hT⟩ := (AffineVariety.isClosed_iff_isAlgebraicSet _).1
    (AffineVariety.isClosed_iff_coneOver.1 hZ)
  refine ⟨⋃ R, (fun f => MvPolynomial.aeval (candidate L R Y) f) '' T, fun φ => ?_⟩
  have key : ∀ R f, φ (MvPolynomial.aeval (candidate L R Y) f) =
      MvPolynomial.eval (candidate (L.map φ) R fun K => φ (Y K)) f := by
    intro R f
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, AffineVariety.aeval_apply_eq_eval]
    congr 2
    funext J
    exact map_candidate (φ : A →+* k) L R Y J
  rw [hT]
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, forall_exists_index, and_imp]
  exact ⟨fun h p R f hf hp => hp ▸ (key R f).trans (h R f hf),
    fun h R f hf => (key R f).symm.trans (h _ R f hf rfl)⟩

/-- For a fixed subspace, the parameters of the maps under which its preimage lies in a closed
set form an algebraic set. -/
theorem isAlgebraicSet_comap_mem {τ : Type*} {W' : Submodule k (ι' → k)}
    (hW' : Module.finrank k ((ι' → k) ⧸ W') = d + m) (L : Matrix ι' ι (MvPolynomial τ k))
    (hW : ∀ u : τ → k, Module.finrank k
      ((ι → k) ⧸ W'.comap (L.map (MvPolynomial.eval u)).mulVecLin) = d)
    {Z : Set (Projectivization k ((Fin d → ι) → k))} (hZ : IsClosed Z) :
    AffineVariety.IsAlgebraicSet
      {u : τ → k | pluckerPoint d (W'.comap (L.map (MvPolynomial.eval u)).mulVecLin) ∈ Z} := by
  obtain ⟨S, hS⟩ := exists_comap_equations Z hZ L
    fun K => MvPolynomial.C ((pluckerPoint (d + m) W').rep K)
  refine ⟨S, Set.ext fun u => ?_⟩
  have h := hS (MvPolynomial.aeval u)
  have hfun : ∀ p, MvPolynomial.aeval u p = MvPolynomial.eval u p :=
    AffineVariety.aeval_apply_eq_eval u
  simp only [hfun, MvPolynomial.eval_C] at h
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, pluckerPoint_comap_mem_iff hW' (hW u), ← h,
    show (L.map (MvPolynomial.aeval u)) = L.map (MvPolynomial.eval u) from
      Matrix.ext fun l j => hfun (L l j)]

variable {𝒲 : Set (Submodule k (ι' → k))}

/-- In a closed family of subspaces, those with preimage in a closed set form a closed set. -/
theorem isClosed_comap_mem (h𝒲 : IsClosed (pluckerPoint (d + m) '' 𝒲)) (L : Matrix ι' ι k)
    (hW : ∀ W' : Submodule k (ι' → k), Module.finrank k ((ι' → k) ⧸ W') = d + m →
      W' ∈ 𝒲 → Module.finrank k ((ι → k) ⧸ W'.comap L.mulVecLin) = d)
    (hcodim : ∀ W' ∈ 𝒲, Module.finrank k ((ι' → k) ⧸ W') = d + m)
    {Z : Set (Projectivization k ((Fin d → ι) → k))} (hZ : IsClosed Z) :
    IsClosed (pluckerPoint (d + m) '' {W' : Submodule k (ι' → k) |
      W' ∈ 𝒲 ∧ pluckerPoint d (W'.comap L.mulVecLin) ∈ Z}) := by
  obtain ⟨S, hS⟩ := exists_comap_equations Z hZ
    (A := MvPolynomial (Fin (d + m) → ι') k) (L.map MvPolynomial.C) MvPolynomial.X
  have hcl : IsClosed {y : (Fin (d + m) → ι') → k |
      ∀ R, candidate L R y ∈ AffineVariety.coneOver Z} :=
    (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ⟨S, Set.ext fun y => by
      have h := hS (MvPolynomial.aeval y)
      simp only [Matrix.map_map, AffineVariety.aeval_apply_eq_eval, MvPolynomial.eval_X] at h
      rw [show L.map ((⇑(MvPolynomial.aeval y : MvPolynomial _ k →ₐ[k] k)) ∘ MvPolynomial.C) = L
        from Matrix.ext fun l j => by simp] at h
      exact h⟩
  have hcone : AffineVariety.IsCone {y : (Fin (d + m) → ι') → k |
      ∀ R, candidate L R y ∈ AffineVariety.coneOver Z} := fun c y hy R => by
    rw [candidate_smul]; exact AffineVariety.isCone_coneOver Z c _ (hy R)
  convert h𝒲.inter (AffineVariety.isClosed_pointsOf hcl hcone) using 1
  ext p
  constructor
  · rintro ⟨W', ⟨hW', hmem⟩, rfl⟩
    exact ⟨⟨W', hW', rfl⟩,
      (pluckerPoint_comap_mem_iff (hcodim W' hW') (hW W' (hcodim W' hW') hW') Z).1 hmem⟩
  · rintro ⟨⟨W', hW', rfl⟩, hp⟩
    exact ⟨W',
        ⟨hW', (pluckerPoint_comap_mem_iff (hcodim W' hW') (hW W' (hcodim W' hW') hW') Z).2 hp⟩, rfl⟩

/-- Sweeping along the projective line keeps closedness: the members of a closed family with
preimage in a closed set under a map of one chart, or under the map at infinity of the other
chart, form a closed set when the charts agree. -/
theorem isClosed_sweep [IsAlgClosed k] (h𝒲 : IsClosed (pluckerPoint (d + m) '' 𝒲))
    (hcodim : ∀ W' ∈ 𝒲, Module.finrank k ((ι' → k) ⧸ W') = d + m)
        (LA LB : Matrix ι' ι (Polynomial k))
    (hA : ∀ (s : k), ∀ W' ∈ 𝒲,
      Module.finrank k ((ι → k) ⧸ W'.comap (LA.map (Polynomial.eval s)).mulVecLin) = d)
    (hB : ∀ (s : k), ∀ W' ∈ 𝒲,
      Module.finrank k ((ι → k) ⧸ W'.comap (LB.map (Polynomial.eval s)).mulVecLin) = d)
    {Z : Set (Projectivization k ((Fin d → ι) → k))} (hZ : IsClosed Z)
    (hAB : ∀ (s : k), s ≠ 0 → ∀ W' ∈ 𝒲,
      (pluckerPoint d (W'.comap (LA.map (Polynomial.eval s)).mulVecLin) ∈ Z ↔
        pluckerPoint d (W'.comap (LB.map (Polynomial.eval s⁻¹)).mulVecLin) ∈ Z)) :
    IsClosed (pluckerPoint (d + m) '' {W' : Submodule k (ι' → k) |
      W' ∈ 𝒲 ∧
        ((∃ s, pluckerPoint d (W'.comap (LA.map (Polynomial.eval s)).mulVecLin) ∈ Z) ∨
          pluckerPoint d (W'.comap (LB.map (Polynomial.eval 0)).mulVecLin) ∈ Z)}) := by
  obtain ⟨Q, hQ⟩ := (AffineVariety.isClosed_iff_isAlgebraicSet _).1
    (AffineVariety.isClosed_iff_coneOver.1 h𝒲)
  let AR := Polynomial (MvPolynomial (Fin (d + m) → ι') k)
  let ev : ((Fin (d + m) → ι') → k) → k → AR →ₐ[k] k := fun y s =>
    ((Polynomial.aeval s).restrictScalars k).comp
      (Polynomial.mapAlgHom (MvPolynomial.aeval y))
  have hev : ∀ y s (p : AR), ev y s p =
      (Polynomial.map (MvPolynomial.eval y) p).eval s := by
    intro y s p
    simp only [ev, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Polynomial.coe_aeval_eq_eval]
    exact congrArg (fun g : MvPolynomial _ k →+* k => (Polynomial.map g p).eval s)
      (RingHom.ext fun p => AffineVariety.aeval_apply_eq_eval y p)
  have heqs : ∀ L : Matrix ι' ι (Polynomial k), ∃ S : Set AR, ∀ y s,
      ((∀ R, candidate (L.map (Polynomial.eval s)) R y ∈ AffineVariety.coneOver Z) ↔
        ∀ p ∈ S, (Polynomial.map (MvPolynomial.eval y) p).eval s = 0) := by
    intro L
    obtain ⟨S, hS⟩ := exists_comap_equations Z hZ (A := AR)
      (L.map (Polynomial.map MvPolynomial.C)) fun K => Polynomial.C (MvPolynomial.X K)
    refine ⟨S, fun y s => ?_⟩
    have h := hS (ev y s)
    simp only [hev, Polynomial.map_C, MvPolynomial.eval_X, Polynomial.eval_C] at h
    rwa [show (L.map (Polynomial.map MvPolynomial.C)).map (ev y s) = L.map (Polynomial.eval s) by
      ext l j
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hev, Polynomial.map_map,
        show (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id k from
          RingHom.ext fun a => MvPolynomial.eval_C a, Polynomial.map_id]] at h
  obtain ⟨SA, hSA⟩ := heqs LA
  obtain ⟨SB, hSB⟩ := heqs LB
  let C0 : Set ((Fin (d + m) → ι') → k) := {y |
    y ∈ AffineVariety.coneOver (pluckerPoint (d + m) '' 𝒲) ∧
      ((∃ s, ∀ R, candidate (LA.map (Polynomial.eval s)) R y ∈ AffineVariety.coneOver Z) ∨
        ∀ R, candidate (LB.map (Polynomial.eval 0)) R y ∈ AffineVariety.coneOver Z)}
  have hcone : AffineVariety.IsCone C0 := fun c y hy =>
    ⟨AffineVariety.isCone_coneOver _ c y hy.1, hy.2.imp
      (fun ⟨s, hs⟩ => ⟨s, fun R => by
        rw [candidate_smul]; exact AffineVariety.isCone_coneOver Z c _ (hs R)⟩)
      fun hs R => by rw [candidate_smul]; exact AffineVariety.isCone_coneOver Z c _ (hs R)⟩
  have hcl : IsClosed C0 := by
    let F : SA ⊕ Q → AR := Sum.elim Subtype.val fun q => Polynomial.C q.1
    let G : SB ⊕ Q → AR := Sum.elim Subtype.val fun q => Polynomial.C q.1
    have hq : ∀ y, (∀ q : Q, MvPolynomial.eval y q.1 = 0) ↔
        y ∈ AffineVariety.coneOver (pluckerPoint (d + m) '' 𝒲) := fun y => by
      rw [hQ]; simp
    have hcompat : ∀ y : (Fin (d + m) → ι') → k, ∀ s ≠ (0 : k),
        (∀ i, (Polynomial.map (MvPolynomial.eval y) (F i)).eval s = 0) ↔
          ∀ j, (Polynomial.map (MvPolynomial.eval y) (G j)).eval s⁻¹ = 0 := by
      intro y s hs
      simp only [Sum.forall, F, G, Sum.elim_inl, Sum.elim_inr, Subtype.forall, Polynomial.map_C,
        Polynomial.eval_C]
      rw [← hSA, ← hSB]
      refine and_congr_left fun hy => ?_
      rcases eq_or_ne y 0 with rfl | hy0
      · have h0 : ∀ L : Matrix ι' ι k, ∀ R : Fin m → ι',
            candidate L R (0 : (Fin (d + m) → ι') → k) ∈ AffineVariety.coneOver Z := fun L R => by
          have := candidate_smul (d := d) L R 0 (0 : (Fin (d + m) → ι') → k)
          rw [zero_smul, zero_smul] at this
          rw [this]
          exact AffineVariety.zero_mem_coneOver Z
        exact iff_of_true (h0 _) (h0 _)
      obtain ⟨W', hW', hp⟩ := (AffineVariety.mem_coneOver_iff hy0).1
        ((hq y).1 fun q => hy q.1 q.2)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k y hy0
      have hscale : ∀ L : Matrix ι' ι k,
          (∀ R, candidate L R y ∈ AffineVariety.coneOver Z) ↔
            ∀ R, candidate L R (pluckerPoint (d + m) W').rep ∈ AffineVariety.coneOver Z := by
        intro L
        rw [hp, ← ha]
        refine forall_congr' fun R => ?_
        rw [Units.smul_def, candidate_smul]
        refine ⟨AffineVariety.isCone_coneOver Z _ _, fun h => ?_⟩
        have h1 := AffineVariety.isCone_coneOver Z ((a⁻¹ : kˣ) : k) _ h
        rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h1
      rw [hscale, hscale, ← pluckerPoint_comap_mem_iff (hcodim W' hW') (hA s W' hW'),
        ← pluckerPoint_comap_mem_iff (hcodim W' hW') (hB s⁻¹ W' hW')]
      exact hAB s hs W' hW'
    refine (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ?_
    convert AffineVariety.isAlgebraicSet_exists_root_of_charts F G hcompat using 1
    ext y
    simp only [C0, Set.mem_ofPred_eq, hSA, hSB, Sum.forall, F, G, Sum.elim_inl, Sum.elim_inr,
      Subtype.forall, Polynomial.map_C, Polynomial.eval_C, Polynomial.coeff_C_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [← hq y, Subtype.forall]
    constructor
    · rintro ⟨h1, ⟨s, hs⟩ | hs⟩
      · exact Or.inl ⟨s, hs, h1⟩
      · exact Or.inr ⟨hs, h1⟩
    · rintro (⟨s, hs, h1⟩ | ⟨hs, h1⟩)
      · exact ⟨h1, Or.inl ⟨s, hs⟩⟩
      · exact ⟨h1, Or.inr hs⟩
  convert AffineVariety.isClosed_pointsOf hcl hcone using 1
  ext p
  constructor
  · rintro ⟨W', ⟨hW', hmem⟩, rfl⟩
    refine ⟨AffineVariety.rep_mem_coneOver_iff.2 ⟨W', hW', rfl⟩, ?_⟩
    rcases hmem with ⟨s, hs⟩ | hs
    · refine Or.inl ⟨s, ?_⟩
      exact (pluckerPoint_comap_mem_iff (hcodim W' hW') (hA s W' hW') Z).1 hs
    · exact Or.inr ((pluckerPoint_comap_mem_iff (hcodim W' hW') (hB 0 W' hW') Z).1 hs)
  · rintro ⟨hp, hmem⟩
    obtain ⟨W', hW', rfl⟩ := AffineVariety.rep_mem_coneOver_iff.1 hp
    refine ⟨W', ⟨hW', ?_⟩, rfl⟩
    rcases hmem with ⟨s, hs⟩ | hs
    · refine Or.inl ⟨s, ?_⟩
      exact (pluckerPoint_comap_mem_iff (hcodim W' hW') (hA s W' hW') Z).2 hs
    · exact Or.inr ((pluckerPoint_comap_mem_iff (hcodim W' hW') (hB 0 W' hW') Z).2 hs)

end Grassmannian
