import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Functoriality
import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Codifferential.Sanity
import Canon.Lemmas.ComplementaryLemmas.IndCoh.Models.CompactVectorComplexes
import Canon.RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities
import Mathlib.Algebra.Polynomial.Roots

open CategoryTheory MvPolynomial RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities

namespace AlgebraicGeometry.QuasiSmooth

/-- Evaluation at `v` on a quotient of `ℚ[x_ι]` by an ideal vanishing at `v`. -/
noncomputable def evalQ {ι : Type} {I : Ideal (MvPolynomial ι ℚ)} (v : ι → ℚ)
    (h : I ≤ RingHom.ker (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℚ)) : MvPolynomial ι ℚ ⧸ I →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ I (aeval v) fun _ ha => RingHom.mem_ker.1 (h ha)

/-- The `ℚ`-point `v` of `Spec(ℚ[x_ι]/I)`. -/
noncomputable def ptQ {ι : Type} {I : Ideal (MvPolynomial ι ℚ)} (v : ι → ℚ)
    (h : I ≤ RingHom.ker (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℚ)) :
    PrimeSpectrum (MvPolynomial ι ℚ ⧸ I) :=
  ⟨RingHom.ker (evalQ v h), RingHom.ker_isPrime _⟩

theorem evalQ_mk {ι : Type} {I : Ideal (MvPolynomial ι ℚ)} (v : ι → ℚ)
    (h : I ≤ RingHom.ker (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℚ)) (p : MvPolynomial ι ℚ) :
    evalQ v h (Ideal.Quotient.mk I p) = aeval v p :=
  rfl

theorem mk_mem_ptQ {ι : Type} {I : Ideal (MvPolynomial ι ℚ)} (v : ι → ℚ)
    (h : I ≤ RingHom.ker (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℚ)) (p : MvPolynomial ι ℚ) :
    Ideal.Quotient.mk I p ∈ (ptQ v h).asIdeal ↔ aeval v p = 0 :=
  RingHom.mem_ker

theorem span_le_ker {ι : Type} {S : Set (MvPolynomial ι ℚ)} (v : ι → ℚ)
    (hS : ∀ s ∈ S, aeval v s = 0) :
    Ideal.span S ≤ RingHom.ker (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℚ) :=
  Ideal.span_le.2 fun s hs => RingHom.mem_ker.2 (hS s hs)

/-- A map of quotient rings pulls the point `w` back to `v` when it does on coordinates. -/
theorem comap_ptQ {ι κ : Type} {I : Ideal (MvPolynomial ι ℚ)} {J : Ideal (MvPolynomial κ ℚ)}
    (φ : MvPolynomial ι ℚ ⧸ I →ₐ[ℚ] MvPolynomial κ ℚ ⧸ J) (w : κ → ℚ)
    (hw : J ≤ RingHom.ker (aeval w : MvPolynomial κ ℚ →ₐ[ℚ] ℚ)) (v : ι → ℚ)
    (hv : I ≤ RingHom.ker (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℚ))
    (h : ∀ i, evalQ w hw (φ (Ideal.Quotient.mk I (X i))) = v i) :
    PrimeSpectrum.comap φ.toRingHom (ptQ w hw) = ptQ v hv := by
  have e : (evalQ w hw).comp φ = evalQ v hv :=
    Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => (h i).trans (aeval_X v i).symm)
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  change φ x ∈ RingHom.ker (evalQ w hw) ↔ x ∈ RingHom.ker (evalQ v hv)
  rw [RingHom.mem_ker, RingHom.mem_ker, ← e, AlgHom.comp_apply]

theorem singCodiff_mk_X_inl {σ₁ τ₁ σ₂ τ₂ : Type} [Fintype τ₁] [Fintype σ₂] [Fintype τ₂]
    {f₁ : τ₁ → MvPolynomial σ₁ ℚ} {f₂ : τ₂ → MvPolynomial σ₂ ℚ} (g : ZeroLocusHom f₁ f₂) (i : σ₁) :
    singCodiff g (Ideal.Quotient.mk _ (X (Sum.inl i))) = Ideal.Quotient.mk _ (X (Sum.inl i)) := by
  change Ideal.Quotient.mk _ (singCodiffAmbient g (X (Sum.inl i))) = _
  rw [singCodiffAmbient, aeval_X, Sum.elim_inl]
  rfl

/-- `𝔸¹ × (pt ×_{𝔸¹} pt)`, the zero function on `𝔸¹`. -/
noncomputable def fAffZero : Unit → MvPolynomial Unit ℚ := fun _ => 0

/-- The origin `pt ×_{𝔸¹} pt → 𝔸¹`. -/
noncomputable def g₀ : ZeroLocusHom fDerPt fLine :=
  ⟨fun _ => 0, fun j => isEmptyElim j, fun j => isEmptyElim j⟩

/-- `𝔸¹ × (pt ×_{𝔸¹} pt) → pt ×_{𝔸¹} pt`, `e ↦ x e` on the Koszul generator. -/
noncomputable def gScale : ZeroLocusHom fAffZero fDerPt :=
  ⟨fun i => isEmptyElim i, fun _ _ => X (), fun _ => by
    simp only [fDerPt, map_zero, Finset.univ_unique, PUnit.default_eq_unit, fAffZero, mul_zero,
      Finset.sum_const_zero]⟩

/-- `{x = 0} → 𝔸¹`. -/
noncomputable def gIncl : ZeroLocusHom (smoothPoint (k := ℚ)) fLine :=
  ⟨fun _ => X (), fun j => isEmptyElim j, fun j => isEmptyElim j⟩

/-- The identity of `{x = 0}` with unit Koszul matrix. -/
noncomputable def gPt : ZeroLocusHom (smoothPoint (k := ℚ)) smoothPoint :=
  ⟨X, fun _ _ => 1, fun _ => by simp⟩

/-- The point `y = c` of `Sing(pt ×_{𝔸¹} pt) = 𝔸¹_y`. -/
noncomputable def yPt (c : ℚ) : PrimeSpectrum (SingRing fDerPt) :=
  ptQ (Sum.elim isEmptyElim fun _ => c) (span_le_ker _ (by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · simp only [fDerPt, map_zero]
    · exact isEmptyElim i))

/-- The point `x = c` of `Sing(𝔸¹) = 𝔸¹_x`. -/
noncomputable def xPt (c : ℚ) : PrimeSpectrum (SingRing fLine) :=
  ptQ (Sum.elim (fun _ => c) isEmptyElim) (span_le_ker _ (by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact isEmptyElim j
    · simp))

/-- The point `(x, y) = (a, b)` of `Sing(𝔸¹ × (pt ×_{𝔸¹} pt)) = 𝔸²`. -/
noncomputable def xyPt (a b : ℚ) : PrimeSpectrum (SingRing fAffZero) :=
  ptQ (Sum.elim (fun _ => a) fun _ => b) (span_le_ker _ (by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩) <;>
      simp only [fAffZero, map_zero, Finset.univ_unique,
        PUnit.default_eq_unit, zero_mul, Finset.sum_const_zero]))

/-- The unique point of `Sing(𝔸¹)_{pt ×_{𝔸¹} pt} = pt`. -/
noncomputable def g₀Pt : PrimeSpectrum (SingPullbackRing g₀) :=
  ptQ isEmptyElim (span_le_ker _ (by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · simp only [fDerPt, map_zero]
    · simp))

theorem singCodiff_g₀_y : singCodiff g₀ (Ideal.Quotient.mk _ (X (Sum.inr ()))) = 0 := by
  change Ideal.Quotient.mk _ (singCodiffAmbient g₀ (X (Sum.inr ()))) = 0
  rw [singCodiffAmbient, aeval_X, Sum.elim_inr]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  exact map_zero _

theorem singBaseChange_g₀_x : singBaseChange g₀ (Ideal.Quotient.mk _ (X (Sum.inl ()))) = 0 := by
  rw [singBaseChange_mk_X_inl]
  simp only [g₀, map_zero]
  rfl

theorem comap_singCodiff_g₀ : PrimeSpectrum.comap (singCodiff g₀).toRingHom g₀Pt = yPt 0 :=
  comap_ptQ _ _ _ _ _ fun i => by
    rcases i with i | i
    · exact isEmptyElim i
    · change evalQ _ _ (singCodiff g₀ _) = _
      rw [singCodiff_g₀_y, map_zero]
      rfl

theorem comap_singBaseChange_g₀ : PrimeSpectrum.comap (singBaseChange g₀).toRingHom g₀Pt = xPt 0 :=
  comap_ptQ _ _ _ _ _ fun i => by
    rcases i with i | i
    · change evalQ _ _ (singBaseChange g₀ _) = _
      rw [singBaseChange_g₀_x, map_zero]
      rfl
    · exact isEmptyElim i

theorem y_mem_comap_singCodiff_g₀ (a : PrimeSpectrum (SingPullbackRing g₀)) :
    Ideal.Quotient.mk _ (X (Sum.inr ())) ∈
      (PrimeSpectrum.comap (singCodiff g₀).toRingHom a).asIdeal := by
  change singCodiff g₀ _ ∈ a.asIdeal
  rw [singCodiff_g₀_y]
  exact zero_mem _

theorem x_mem_comap_singBaseChange_g₀ (a : PrimeSpectrum (SingPullbackRing g₀)) :
    Ideal.Quotient.mk _ (X (Sum.inl ())) ∈
      (PrimeSpectrum.comap (singBaseChange g₀).toRingHom a).asIdeal := by
  change singBaseChange g₀ _ ∈ a.asIdeal
  rw [singBaseChange_g₀_x]
  exact zero_mem _

theorem singPullbackIdeal_gScale : singPullbackIdeal gScale = ⊥ :=
  Ideal.span_eq_bot.2 fun x hx => by
    rcases hx with ⟨l, rfl⟩ | ⟨i, rfl⟩
    · simp only [fAffZero, rename_zero]
    · exact isEmptyElim i

theorem singCodiff_gScale_y : singCodiff gScale (Ideal.Quotient.mk _ (X (Sum.inr ()))) =
    Ideal.Quotient.mk _ (X (Sum.inl ())) * Ideal.Quotient.mk _ (X (Sum.inr ())) := by
  change Ideal.Quotient.mk _ (singCodiffAmbient gScale (X (Sum.inr ()))) = _
  rw [singCodiffAmbient, aeval_X, Sum.elim_inr]
  simp only [gScale, Finset.univ_unique, Finset.sum_singleton, rename_X]
  rfl

/-- `p(x, x y₂) = 0` forces `p(0, 1) = 0` (the polynomial `p(t, 1)` vanishes off `0`). -/
theorem aeval_zero_one_of_singCodiffAmbient {p : MvPolynomial (Unit ⊕ Unit) ℚ}
    (hp : singCodiffAmbient gScale p = 0) :
    aeval (Sum.elim (fun _ => (0 : ℚ)) fun _ => 1) p = 0 := by
  have key (t : ℚ) (ht : t ≠ 0) : aeval (Sum.elim (fun _ => t) fun _ => 1) p = 0 := by
    have h := congrArg (aeval (Sum.elim (fun _ => t) fun _ => t⁻¹)) hp
    rw [singCodiffAmbient, comp_aeval_apply, map_zero] at h
    have hfun : (fun i => aeval (Sum.elim (fun _ => t) fun _ => t⁻¹) (Sum.elim (X ∘ Sum.inl)
        (fun l => ∑ j, rename Sum.inl (gScale.coeff j l) * X (Sum.inr j)) i)) =
        Sum.elim (fun _ => t) fun _ => 1 := by
      funext i
      rcases i with i | i
      · simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl,
          Function.comp_apply, aeval_X]
      · simp only [Finset.univ_unique, PUnit.default_eq_unit, gScale, rename_X,
          Finset.sum_singleton, Sum.elim_inr, aeval_eq_eval, map_mul, eval_X, Sum.elim_inl, ne_eq,
          ht, not_false_eq_true, mul_inv_cancel₀]
    exact (congrArg (fun F => aeval F p) hfun).symm.trans h
  let q : Polynomial ℚ := aeval (Sum.elim (fun _ => Polynomial.X) fun _ => 1) p
  have hq (t : ℚ) : q.eval t = aeval (Sum.elim (fun _ => t) fun _ => 1) p := by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (fun F => aeval F p) (funext fun i => by rcases i with i | i <;> simp)
  have h0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q <|
    ((Set.infinite_univ (α := ℚ)).sdiff (Set.finite_singleton 0)).mono fun t ht =>
      (hq t).trans (key t ht.2)
  rw [← hq, h0, Polynomial.eval_zero]

theorem mk_eq_algebraMap_smoothPoint (p : MvPolynomial (Unit ⊕ Unit) ℚ) :
    (Ideal.Quotient.mk _ p : SingRing (smoothPoint (k := ℚ))) =
      algebraMap ℚ _ (constantCoeff p) := by
  have hX (n : Unit ⊕ Unit) :
      (Ideal.Quotient.mk _ (X n) : SingRing (smoothPoint (k := ℚ))) = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ?_)
    rcases n with ⟨⟩ | ⟨⟩
    · exact Or.inl ⟨(), by simp⟩
    · exact Or.inr ⟨(), by simp⟩
  induction p using MvPolynomial.induction_on with
  | C a => rw [constantCoeff_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, hX, mul_zero, map_mul, constantCoeff_X, mul_zero, map_zero]

theorem subsingleton_smoothPoint :
    Subsingleton (PrimeSpectrum (SingRing (smoothPoint (k := ℚ)))) := by
  have key (P : PrimeSpectrum (SingRing (smoothPoint (k := ℚ))))
      (p : MvPolynomial (Unit ⊕ Unit) ℚ) :
      Ideal.Quotient.mk _ p ∈ P.asIdeal ↔ constantCoeff p = 0 := by
    rw [mk_eq_algebraMap_smoothPoint]
    refine ⟨fun h => by_contra fun hc => P.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_iff_ne_zero.2 hc).map _)), fun h => ?_⟩
    rw [h, map_zero]
    exact zero_mem _
  refine ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [key, key]

/-- The point `0` of `Sing(𝔸¹)_{x = 0} = pt`. -/
noncomputable def gInclPt : PrimeSpectrum (SingPullbackRing gIncl) :=
  ptQ (Sum.elim (fun _ => 0) isEmptyElim) (span_le_ker _ (by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩) <;> simp))

theorem singBaseChange_gIncl_x :
    singBaseChange gIncl (Ideal.Quotient.mk _ (X (Sum.inl ()))) = 0 := by
  rw [singBaseChange_mk_X_inl]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨(), rfl⟩))

theorem x_mem_comap_singBaseChange_gIncl (a : PrimeSpectrum (SingPullbackRing gIncl)) :
    Ideal.Quotient.mk _ (X (Sum.inl ())) ∈
      (PrimeSpectrum.comap (singBaseChange gIncl).toRingHom a).asIdeal := by
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    singBaseChange_gIncl_x]
  exact zero_mem _

/-- The point `0` of `Sing({x = 0})_{x = 0} = pt`. -/
noncomputable def gPtPt : PrimeSpectrum (SingPullbackRing gPt) :=
  ptQ (fun _ => 0) (span_le_ker _ (by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩) <;> simp))

/-- For the origin `pt ×_{𝔸¹} pt → 𝔸¹`, the pushforward bound of all of `Sing(Z₁)` is the
origin of `Sing(𝔸¹) = 𝔸¹`: it contains `x = 0` and not `x = 1`.
Catalogue: rt-con-pushforward-image-singular-support-proper-morphism. -/
theorem singSuppPushforward_g₀_univ :
    xPt 0 ∈ g₀.singSuppPushforward Set.univ ∧ xPt 1 ∉ g₀.singSuppPushforward Set.univ := by
  refine ⟨⟨g₀Pt, trivial, comap_singBaseChange_g₀⟩, ?_⟩
  rintro ⟨a, -, ha⟩
  have h := x_mem_comap_singBaseChange_g₀ a
  rw [ha, xPt, mk_mem_ptQ] at h
  simp only [aeval_X, Sum.elim_inl, one_ne_zero] at h

/-- `Sing(f)⁻¹(y = 1)` is empty for the origin `pt ×_{𝔸¹} pt → 𝔸¹` (`Sing(f)` lands in
`y = 0`), so its pushforward bound misses the origin.
Catalogue: rt-con-pushforward-image-singular-support-proper-morphism. -/
theorem not_mem_singSuppPushforward_g₀ : xPt 0 ∉ g₀.singSuppPushforward {yPt 1} := by
  rintro ⟨a, ha, -⟩
  have h := y_mem_comap_singCodiff_g₀ a
  rw [Set.mem_singleton_iff.1 ha, yPt, mk_mem_ptQ] at h
  simp only [aeval_X, Sum.elim_inr, one_ne_zero] at h

/-- For the quasi-smooth closed embedding `pt ×_{𝔸¹} pt → 𝔸¹`, `Y_{1,can}` is the closed
image of `Sing(f) : pt → 𝔸¹_y`, the point `y = 0`: it contains `y = 0`, not `y = 1`.
Catalogue: rt-def-canonical-singular-support-bound-finite-morphism. -/
theorem canonicalSingSuppBound_g₀ :
    yPt 0 ∈ g₀.canonicalSingSuppBound ∧ yPt 1 ∉ g₀.canonicalSingSuppBound := by
  refine ⟨⟨g₀Pt, comap_singCodiff_g₀⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h := y_mem_comap_singCodiff_g₀ a
  rw [ha, yPt, mk_mem_ptQ] at h
  simp only [aeval_X, Sum.elim_inr, one_ne_zero] at h

/-- Agreement: `Y_{1,can}` is Mathlib's `Set.range` of `Sing(f)` on spectra, not its closure.
Catalogue: rt-def-canonical-singular-support-bound-finite-morphism. -/
theorem canonicalSingSuppBound_eq_range_gScale :
    gScale.canonicalSingSuppBound = Set.range (PrimeSpectrum.comap (singCodiff gScale).toRingHom) :=
  rfl

/-- Example for the characterisation of `canonicalSingSuppBound`: for the map
`(x, y₂) ↦ (x, x y₂)`, the point `(0, 1)` does not lie in `Sing(f)`.
Catalogue: rt-def-canonical-singular-support-bound-finite-morphism. -/
theorem not_mem_canonicalSingSuppBound_gScale : xyPt 0 1 ∉ gScale.canonicalSingSuppBound := by
  rintro ⟨a, ha⟩
  have hx : Ideal.Quotient.mk _ (X (Sum.inl ())) ∈
      (PrimeSpectrum.comap (singCodiff gScale).toRingHom a).asIdeal := by
    rw [ha, xyPt, mk_mem_ptQ]; simp only [aeval_X, Sum.elim_inl]
  have hy : Ideal.Quotient.mk _ (X (Sum.inr ())) ∈
      (PrimeSpectrum.comap (singCodiff gScale).toRingHom a).asIdeal := by
    change singCodiff gScale _ ∈ a.asIdeal
    change singCodiff gScale _ ∈ a.asIdeal at hx
    rw [singCodiff_gScale_y]
    rw [singCodiff_mk_X_inl] at hx
    exact Ideal.mul_mem_right _ _ hx
  rw [ha, xyPt, mk_mem_ptQ] at hy
  simp only [aeval_X, Sum.elim_inr, one_ne_zero] at hy

/-- For the origin `pt ×_{𝔸¹} pt → 𝔸¹`, `Sing(f)(Sing(𝔸¹)_{Z₁})` contains `y = 0`.
Catalogue: rt-con-relative-base-change-functor-attached-quasi-smooth-morphism. -/
theorem mem_singSuppBaseChange_g₀ : yPt 0 ∈ g₀.singSuppBaseChange Set.univ :=
  ⟨g₀Pt, trivial, comap_singCodiff_g₀⟩

/-- Degenerate: for the origin `pt ×_{𝔸¹} pt → 𝔸¹`, `Y₂ = {x = 1}` misses the image of `Z₁`, so
`p⁻¹(Y₂) = ∅` and `Sing(f)(p⁻¹ Y₂) = ∅` (while `Y₂ = Sing(𝔸¹)` gives `y = 0`).
Catalogue: rt-con-relative-base-change-functor-attached-quasi-smooth-morphism. -/
theorem singSuppBaseChange_g₀_eq_empty : g₀.singSuppBaseChange {xPt 1} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨a, ha, _⟩ =>
    singSuppPushforward_g₀_univ.2 ⟨a, trivial, ha⟩

/-- Degenerate: `x = 1` is off the image of `Z₁ = pt ×_{𝔸¹} pt`, so `p⁻¹(x = 1) = ∅` and the
expected singular support of `f^!` of a sheaf supported there is empty.
Catalogue: rt-con-expected-singular-support-inverse-image-pullback. -/
theorem not_mem_singSuppPullback_g₀ : yPt 0 ∉ g₀.singSuppPullback {xPt 1} := by
  rw [ZeroLocusHom.singSuppPullback, singSuppBaseChange_g₀_eq_empty, closure_empty]
  exact Set.notMem_empty _

/-- Test (the Zariski closure is needed): for `(x, y₂) ↦ (x, x y₂)`, the closure of the image
`{x ≠ 0} ∪ {(0, 0)}` contains `(0, 1)`.
Catalogue: rt-con-expected-singular-support-inverse-image-pullback. -/
theorem mem_singSuppPullback_gScale : xyPt 0 1 ∈ gScale.singSuppPullback Set.univ := by
  have h : gScale.singSuppBaseChange Set.univ =
      Set.range (PrimeSpectrum.comap (singCodiff gScale).toRingHom) := by
    ext x
    exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, trivial, ha⟩⟩
  rw [ZeroLocusHom.singSuppPullback, h, PrimeSpectrum.closure_range_comap,
    PrimeSpectrum.mem_zeroLocus]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hp : singCodiffAmbient gScale p = 0 := by
    have hz' : Ideal.Quotient.mk _ (singCodiffAmbient gScale p) = 0 := hz
    rwa [Ideal.Quotient.eq_zero_iff_mem, singPullbackIdeal_gScale, Ideal.mem_bot] at hz'
  rw [SetLike.mem_coe, xyPt, mk_mem_ptQ]
  exact aeval_zero_one_of_singCodiffAmbient hp

/-- Non-instance: without the closure, `(0, 1)` is not in `Sing(f)(p⁻¹ Sing(Z₂))` for
`(x, y₂) ↦ (x, x y₂)`.
Catalogue: rt-con-relative-base-change-functor-attached-quasi-smooth-morphism. -/
theorem not_mem_singSuppBaseChange_gScale : xyPt 0 1 ∉ gScale.singSuppBaseChange Set.univ :=
  fun ⟨a, _, ha⟩ => not_mem_canonicalSingSuppBound_gScale ⟨a, ha⟩

/-- The cohomological operators of the point `{x = 0} ⊆ 𝔸¹_ℚ`, whose coherent objects, the
finite complexes of vector spaces, are the compact ones. -/
noncomputable def _root_.ComplementaryLemmas.CohomologicalOperators.point :
    CohomologicalOperators (smoothPoint (k := ℚ)) (KVect ℚ) :=
  { pointOperatorsRat with isCoh_iff_isCompact := ComplementaryLemmas.isCohKVect_iff_isCompact ℚ }

open ComplementaryLemmas.CohomologicalOperators in
/-- For `{x = 0} → 𝔸¹` and `F ∈ Coh(pt)`, the bound on `SingSupp(f_* F)` contains the
origin of `Sing(𝔸¹)` exactly when `F ≠ 0`.
Catalogue: rt-con-pushforward-bound-singular-support-finite-morphism. -/
theorem mem_pushforwardSingSuppBound_gIncl (M : point.isCoh.FullSubcategory) :
    xPt 0 ∈ point.pushforwardSingSuppBound gIncl M ↔ ¬ Limits.IsZero M.obj := by
  constructor
  · rintro ⟨a, ha, -⟩ hz
    rw [(point.singSupp_eq_empty_iff M).2 hz] at ha
    exact ha
  · intro hnz
    obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.2 fun h =>
      hnz ((point.singSupp_eq_empty_iff M).1 h)
    refine ⟨gInclPt, (subsingleton_smoothPoint.elim P
      (PrimeSpectrum.comap (singCodiff gIncl).toRingHom gInclPt)) ▸ hP,
      comap_ptQ _ _ _ _ _ fun i => ?_⟩
    rcases i with i | i
    · change evalQ _ _ (singBaseChange gIncl _) = _
      rw [singBaseChange_mk_X_inl]
      refine (evalQ_mk _ _ _).trans ?_
      simp only [gIncl, rename_X, aeval_X, Sum.elim_inl]
    · exact isEmptyElim i

open ComplementaryLemmas.CohomologicalOperators in
/-- Non-instance: for `{x = 0} → 𝔸¹` the bound on `SingSupp(f_* F)` misses `x = 1` for every
`F ∈ Coh(pt)`: the projection `p` sends all of `Sing(𝔸¹)_{x = 0}` to the origin.
Catalogue: rt-con-pushforward-bound-singular-support-finite-morphism. -/
theorem not_mem_pushforwardSingSuppBound_gIncl (M : point.isCoh.FullSubcategory) :
    xPt 1 ∉ point.pushforwardSingSuppBound gIncl M := by
  rintro ⟨a, -, ha⟩
  have h := x_mem_comap_singBaseChange_gIncl a
  rw [ha, xPt, mk_mem_ptQ] at h
  simp only [aeval_X, Sum.elim_inl, one_ne_zero] at h

/-- For the identity of the point `{x = 0}`, `Sing(f)(Sing(Z)_{Z})` is all of
`Sing(Z) = pt`.
Catalogue: rt-con-relative-base-change-functor-attached-quasi-smooth-morphism. -/
theorem singSuppBaseChange_gPt_univ : gPt.singSuppBaseChange Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨gPtPt, trivial, subsingleton_smoothPoint.elim _ _⟩

end AlgebraicGeometry.QuasiSmooth

