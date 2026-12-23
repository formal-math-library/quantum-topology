/-
The lines of a cap over a family of shorter chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapFibre
import Canon.Lemmas.LaurentPolynomial.TwoChart

/-!
# The lines of a cap over a family of shorter chains

Let a family of shorter chains over `A` be restricted to the zeros of an ideal `J`, framed there by
the word `u`.  With a universal longer chain over the chart of a word with a pair inserted, the
pairs over the zeros of `J` related by the cap form the affine line over `A ⧸ J`; over both charts
they form the punctured line.  So a function `b T ^ k` on both, with `b` a unit from the base, has
the Čech cohomology of `O(k)` on a projective line over `A ⧸ J`.

## Main definitions and results

* `CautisKamnitzer.IsCapLineIdeal`: the ideal of such pairs.
* `CautisKamnitzer.IsCapLineIdeal.exists_chartHom`, `exists_lineHoms`: the lines.
* `CautisKamnitzer.LineCharts.surjective`, `injective`: the transition `b T ^ k`.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

variable {N n i : ℕ} {A R₀ : Type} [CommRing A] [Algebra ℂ A] [CommRing R₀] [Algebra ℂ R₀]

/-- The ideal `I` cuts out the pairs of a point of the zeros of `J` and a longer chain related to
its shorter one by the cap at `i`. -/
def IsCapLineIdeal (i : ℕ) (M : Chain A N n) (J : Ideal A) (K : Chain R₀ N (n + 2))
    (I : Ideal (R₀ ⊗[ℂ] A)) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : R₀ ⊗[ℂ] A →ₐ[ℂ] B),
    (∀ x ∈ I, φ x = 0) ↔ (∀ x ∈ J, φ (includeRight x) = 0) ∧
      CapRel i (M.map (φ.comp includeRight).toRingHom) (K.map (φ.comp includeLeft).toRingHom)

namespace IsCapLineIdeal

variable {M : Chain A N n} {J : Ideal A} {K : Chain R₀ N (n + 2)} {I : Ideal (R₀ ⊗[ℂ] A)}
  {u v v' : ℕ → Fin 2} (h : IsCapLineIdeal i M J K I) (hN : n + 2 ≤ N) (hi : i ≤ n)
  (hu : (M.map (Ideal.Quotient.mk J)).IsFramedBy (stackFrame u (show n ≤ N by omega)))
  (hv : IsPairInsertion i u v)

include h in
/-- A point of the locus restricts to the zeros of the ideal of the base. -/
theorem exists_comp_eq {B : Type} [CommRing B] [Algebra ℂ B] (φ : R₀ ⊗[ℂ] A →ₐ[ℂ] B)
    (hφ : ∀ x ∈ I, φ x = 0) :
    ∃ θ : A ⧸ J →ₐ[ℂ] B, θ.comp (Ideal.Quotient.mkₐ ℂ J) = φ.comp includeRight :=
  ⟨Ideal.Quotient.liftₐ J (φ.comp includeRight) ((h B φ).1 hφ).1, AlgHom.ext fun _ => rfl⟩

include h in
/-- A map with a given coordinate factors every point of the locus. -/
theorem eq_zero_of_factor {B : Type} [CommRing B] [Algebra ℂ B] {ψ : R₀ ⊗[ℂ] A →ₐ[ℂ] B}
    (hfac : ∀ (C : Type) [CommRing C] [Algebra ℂ C] (φ : R₀ ⊗[ℂ] A →ₐ[ℂ] C),
      (∀ x ∈ I, φ x = 0) → ∃ θ : B →ₐ[ℂ] C, θ.comp ψ = φ)
    (hrel : CapRel i (M.map (ψ.comp includeRight).toRingHom)
      (K.map (ψ.comp includeLeft).toRingHom))
    (hJ : ∀ x ∈ J, ψ (includeRight x) = 0) (x : R₀ ⊗[ℂ] A) : ψ x = 0 ↔ x ∈ I := by
  refine ⟨fun hx => ?_, fun hx => (h B ψ).2 ⟨hJ, hrel⟩ x hx⟩
  obtain ⟨θ, hθ⟩ := hfac _ (Ideal.Quotient.mkₐ ℂ I)
    fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 hy
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (DFunLike.congr_fun hθ x).symm.trans ((congrArg θ hx).trans (map_zero θ))

include h hN hi hu hv in
/-- **The line over one chart.** -/
theorem exists_chartHom (hK : K.IsUniversalFor {stackFrame v hN}) :
    ∃ ψ : R₀ ⊗[ℂ] A →ₐ[ℂ] Polynomial (A ⧸ J), Function.Surjective ψ ∧
      (∀ x, ψ x = 0 ↔ x ∈ I) ∧
      ψ.comp includeRight = Polynomial.CAlgHom.comp (Ideal.Quotient.mkₐ ℂ J) ∧
      CapRel i ((M.map (Ideal.Quotient.mk J)).map Polynomial.C)
        (K.map (ψ.comp includeLeft).toRingHom) ∧
      IsStepCoord v (show i < N by omega) (K.map (ψ.comp includeLeft).toRingHom) Polynomial.X := by
  obtain ⟨L, hL, hLv, hX⟩ :=
    CapRel.exists_of_isStepCoord hv hi hN (hu.map Polynomial.C) Polynomial.X
  obtain ⟨γ, hγ, -⟩ := hK.2 _ L fun s hs => Finset.mem_singleton.1 hs ▸ hLv
  let C₀ : A →ₐ[ℂ] Polynomial (A ⧸ J) := Polynomial.CAlgHom.comp (Ideal.Quotient.mkₐ ℂ J)
  let ψ := productMap γ C₀
  have hl : ψ.comp includeLeft = γ := productMap_left _ _
  have hr : ψ.comp includeRight = C₀ := productMap_right _ _
  have hM : M.map C₀.toRingHom = (M.map (Ideal.Quotient.mk J)).map Polynomial.C :=
    (M.map_map _ _).symm
  have hψK : K.map (ψ.comp includeLeft).toRingHom = L := by rw [hl, hγ]
  refine ⟨ψ, ?_, h.eq_zero_of_factor (fun B _ _ φ hφ => ?_) ?_ fun x hx => ?_, hr, ?_, ?_⟩
  · obtain ⟨t₀, ht₀⟩ := exists_isStepCoord (hK.1 _ (Finset.mem_singleton_self _)) (k := i)
      (show i < n + 2 by omega)
    have hX' : ψ ((includeLeft : R₀ →ₐ[ℂ] R₀ ⊗[ℂ] A) t₀) = Polynomial.X :=
      IsStepCoord.unique (hψK ▸ ht₀.map (ψ.comp includeLeft).toRingHom) hX
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add ψ x y⟩
    | monomial m b =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨includeRight a * (includeLeft : R₀ →ₐ[ℂ] R₀ ⊗[ℂ] A) t₀ ^ m, ?_⟩
      rw [map_mul, map_pow, hX', show ψ (includeRight a) = C₀ a from DFunLike.congr_fun hr a]
      exact Polynomial.C_mul_X_pow_eq_monomial
  · obtain ⟨θ₀, hθ₀⟩ := h.exists_comp_eq φ hφ
    have hrel := ((h B φ).1 hφ).2
    obtain ⟨t, ht⟩ := exists_isStepCoord
      ((hK.1 _ (Finset.mem_singleton_self _)).map (φ.comp includeLeft).toRingHom) (k := i)
      (show i < n + 2 by omega)
    let θ : Polynomial (A ⧸ J) →ₐ[ℂ] B := Polynomial.aevalTower θ₀ t
    have hθC : θ.comp C₀ = φ.comp includeRight := AlgHom.ext fun a =>
      (Polynomial.aevalTower_C θ₀ t _).trans (DFunLike.congr_fun hθ₀ a)
    refine ⟨θ, Algebra.TensorProduct.ext (hK.algHom_ext ?_) ?_⟩
    · rw [AlgHom.comp_assoc, hl]
      refine ((K.map_map γ.toRingHom θ.toRingHom).symm.trans (congrArg _ hγ)).trans
        (CapRel.eq_of_isStepCoord ?_ hrel
          ((Polynomial.aevalTower_X θ₀ t : θ Polynomial.X = t) ▸ hX.map θ.toRingHom) ht)
      have := hL.map hN θ.toRingHom
      rwa [← hM, Chain.map_map, show θ.toRingHom.comp C₀.toRingHom =
        (φ.comp includeRight).toRingHom from congrArg AlgHom.toRingHom hθC] at this
    · show (θ.comp ψ).comp includeRight = φ.comp includeRight
      rw [AlgHom.comp_assoc, hr, hθC]
  · rw [hr, hψK, hM]
    exact hL
  · rw [show ψ (includeRight x) = C₀ x from DFunLike.congr_fun hr x,
      show C₀ x = Polynomial.C (Ideal.Quotient.mk J x) from rfl,
      Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  · rw [hψK]
    exact hL
  · rw [hψK]
    exact hX

end IsCapLineIdeal

variable {R₀' R₀'' : Type} [CommRing R₀'] [Algebra ℂ R₀'] [CommRing R₀''] [Algebra ℂ R₀'']

/-- The lines over the two charts and their overlap over the zeros of `J`, the restrictions being
the inclusions, and the coordinate of the second chart being `T⁻¹` on the overlap. -/
structure LineCharts (J : Ideal A) (I₀ : Ideal (R₀ ⊗[ℂ] A)) (I₁ : Ideal (R₀' ⊗[ℂ] A))
    (I : Ideal (R₀'' ⊗[ℂ] A)) (g₀ : R₀ →ₐ[ℂ] R₀'') (g₁ : R₀' →ₐ[ℂ] R₀'')
    (ψ₀ : R₀ ⊗[ℂ] A →ₐ[ℂ] Polynomial (A ⧸ J)) (ψ₁ : R₀' ⊗[ℂ] A →ₐ[ℂ] Polynomial (A ⧸ J))
    (ψ : R₀'' ⊗[ℂ] A →ₐ[ℂ] LaurentPolynomial (A ⧸ J)) : Prop where
  surjective₀ : Function.Surjective ψ₀
  surjective₁ : Function.Surjective ψ₁
  eq_zero_iff₀ : ∀ x, ψ₀ x = 0 ↔ x ∈ I₀
  eq_zero_iff₁ : ∀ x, ψ₁ x = 0 ↔ x ∈ I₁
  eq_zero_iff : ∀ x, ψ x = 0 ↔ x ∈ I
  map_right : ∀ a, ψ (includeRight a) = LaurentPolynomial.C (Ideal.Quotient.mk J a)
  res₀ : ∀ x, ψ (Algebra.TensorProduct.map g₀ (AlgHom.id ℂ A) x) = Polynomial.toLaurent (ψ₀ x)
  res₁ : ∀ x, ψ (Algebra.TensorProduct.map g₁ (AlgHom.id ℂ A) x) =
    LaurentPolynomial.invert (Polynomial.toLaurent (ψ₁ x))

variable {K₀ : Chain R₀ N (n + 2)} {K₁ : Chain R₀' N (n + 2)} {K : Chain R₀'' N (n + 2)}
  {M : Chain A N n} {J : Ideal A} {I₀ : Ideal (R₀ ⊗[ℂ] A)} {I₁ : Ideal (R₀' ⊗[ℂ] A)}
  {I : Ideal (R₀'' ⊗[ℂ] A)} {g₀ : R₀ →ₐ[ℂ] R₀''} {g₁ : R₀' →ₐ[ℂ] R₀''} {u v v' : ℕ → Fin 2}

/-- **The lines over the two charts of the fibre.** -/
theorem exists_lineCharts (hN : n + 2 ≤ N) (hi : i ≤ n)
    (h₀ : IsCapLineIdeal i M J K₀ I₀) (h₁ : IsCapLineIdeal i M J K₁ I₁)
    (h : IsCapLineIdeal i M J K I)
    (hu : (M.map (Ideal.Quotient.mk J)).IsFramedBy (stackFrame u (show n ≤ N by omega)))
    (hv : IsPairInsertion i u v) (hv' : IsPairInsertion i u v') (hne : v' i ≠ v i)
    (hK₀ : K₀.IsUniversalFor {stackFrame v hN}) (hK₁ : K₁.IsUniversalFor {stackFrame v' hN})
    (hK : K.IsUniversalFor {stackFrame v hN, stackFrame v' hN}) (hg₀ : K₀.map g₀.toRingHom = K)
    (hg₁ : K₁.map g₁.toRingHom = K) :
    ∃ ψ₀ ψ₁ ψ, LineCharts J I₀ I₁ I g₀ g₁ ψ₀ ψ₁ ψ ∧
      IsStepCoord v' (show i < N by omega) (K.map (ψ.comp includeLeft).toRingHom)
        (LaurentPolynomial.T (-1)) := by
  obtain ⟨ψ₀, s₀, k₀, c₀, r₀, x₀⟩ := h₀.exists_chartHom hN hi hu hv hK₀
  obtain ⟨ψ₁, s₁, k₁, c₁, r₁, x₁⟩ := h₁.exists_chartHom hN hi hu hv' hK₁
  let ι₀ : Polynomial (A ⧸ J) →ₐ[ℂ] LaurentPolynomial (A ⧸ J) :=
    Polynomial.toLaurentAlg.restrictScalars ℂ
  let ι₁ : Polynomial (A ⧸ J) →ₐ[ℂ] LaurentPolynomial (A ⧸ J) :=
    ((LaurentPolynomial.invert (R := A ⧸ J)).toAlgHom.restrictScalars ℂ).comp ι₀
  let C₀ : A →ₐ[ℂ] Polynomial (A ⧸ J) := Polynomial.CAlgHom.comp (Ideal.Quotient.mkₐ ℂ J)
  let D := ι₀.comp C₀
  have hD (a : A) : D a = LaurentPolynomial.C (Ideal.Quotient.mk J a) := Polynomial.toLaurent_C _
  have hι₁ : ι₁.comp C₀ = D := AlgHom.ext fun a => by
    show LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C _)) = _
    rw [hD, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    rfl
  let L := K₀.map ((ι₀.comp ψ₀).comp includeLeft).toRingHom
  have hX : IsStepCoord v (show i < N by omega) L (LaurentPolynomial.T 1) := by
    have := x₀.map ι₀.toRingHom
    rwa [Chain.map_map, show ι₀.toRingHom Polynomial.X = LaurentPolynomial.T 1 from
      Polynomial.toLaurent_X] at this
  have hrelD : CapRel i (M.map D.toRingHom) L := by
    have := r₀.map hN ι₀.toRingHom
    rw [Chain.map_map, Chain.map_map, Chain.map_map] at this
    exact this
  have hLv : L.IsFramedBy (stackFrame v hN) := (hK₀.1 _ (Finset.mem_singleton_self _)).map _
  have hMu : (M.map D.toRingHom).IsFramedBy (stackFrame u (show n ≤ N by omega)) := by
    have := hu.map (ι₀.toRingHom.comp Polynomial.C)
    rwa [Chain.map_map] at this
  have hLv' : L.IsFramedBy (stackFrame v' hN) :=
    (CapRel.isFramedBy_iff_isUnit hv hv' hne hrelD hi hN hMu hX).2
      (LaurentPolynomial.isUnit_T 1)
  obtain ⟨γ, hγ, -⟩ := hK.2 _ L fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hLv
    · exact Finset.mem_singleton.1 hs ▸ hLv'
  let ψ := productMap γ D
  have hl : ψ.comp includeLeft = γ := productMap_left _ _
  have hr : ψ.comp includeRight = D := productMap_right _ _
  obtain ⟨t', ht'⟩ := exists_isStepCoord hLv' (k := i) (show i < n + 2 by omega)
  have hX' : IsStepCoord v' (show i < N by omega) L (LaurentPolynomial.T (-1)) := by
    rwa [show LaurentPolynomial.T (-1) = t' from (LaurentPolynomial.isUnit_T 1).mul_left_cancel
      ((LaurentPolynomial.T_add _ _).symm.trans
        (by rw [CapRel.mul_eq_one hv hv' hne hX ht']; norm_num))]
  -- restriction to the overlap keeps the coordinate
  have hres {R : Type} [CommRing R] [Algebra ℂ R] {K' : Chain R N (n + 2)} {g : R →ₐ[ℂ] R₀''}
      (hg : K'.map g.toRingHom = K) {T : Finset (Frame N (n + 2))} (hK' : K'.IsUniversalFor T)
      (ι : Polynomial (A ⧸ J) →ₐ[ℂ] LaurentPolynomial (A ⧸ J)) (hι : ι.comp C₀ = D)
      {w : ℕ → Fin 2} {φ : R ⊗[ℂ] A →ₐ[ℂ] Polynomial (A ⧸ J)}
      (hc : φ.comp includeRight = C₀)
      (hφr : CapRel i ((M.map (Ideal.Quotient.mk J)).map Polynomial.C)
        (K'.map (φ.comp includeLeft).toRingHom))
      (hφx : IsStepCoord w (show i < N by omega) (K'.map (φ.comp includeLeft).toRingHom)
        Polynomial.X)
      (hw : IsStepCoord w (show i < N by omega) L (ι Polynomial.X)) (x : R ⊗[ℂ] A) :
      ψ (Algebra.TensorProduct.map g (AlgHom.id ℂ A) x) = ι (φ x) := by
    refine DFunLike.congr_fun (Algebra.TensorProduct.ext ?_ ?_ :
      ψ.comp (Algebra.TensorProduct.map g (AlgHom.id ℂ A)) = ι.comp φ) x
    · refine hK'.algHom_ext ?_
      rw [AlgHom.comp_assoc, map_comp_includeLeft, ← AlgHom.comp_assoc, hl]
      refine ((K'.map_map g.toRingHom γ.toRingHom).symm.trans
        ((congrArg (Chain.map γ.toRingHom) hg).trans hγ)).trans ?_
      refine CapRel.eq_of_isStepCoord hrelD ?_ hw ?_
      · have := hφr.map hN ι.toRingHom
        rw [Chain.map_map, Chain.map_map, Chain.map_map] at this
        rw [← hι]
        exact this
      · have := hφx.map ι.toRingHom
        rw [Chain.map_map] at this
        exact this
    · show (ψ.comp (Algebra.TensorProduct.map g (AlgHom.id ℂ A))).comp includeRight =
        (ι.comp φ).comp includeRight
      rw [AlgHom.comp_assoc, map_comp_includeRight, AlgHom.comp_id, hr, AlgHom.comp_assoc, hc, hι]
  have hJ : ∀ x ∈ J, ψ (includeRight x) = 0 := fun x hx => by
    rw [show ψ (includeRight x) = D x from DFunLike.congr_fun hr x, hD,
      Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  have hker := h.eq_zero_of_factor (ψ := ψ) (fun B _ _ φ hφ => by
    obtain ⟨θ₀, hθ₀⟩ := h.exists_comp_eq φ hφ
    have hrel := ((h B φ).1 hφ).2
    have hfr (s) (hs : s ∈ ({stackFrame v hN, stackFrame v' hN} : Finset (Frame N (n + 2)))) :=
      (hK.1 s hs).map (φ.comp includeLeft).toRingHom
    obtain ⟨t, ht⟩ := exists_isStepCoord (hfr _ (Finset.mem_insert_self _ _)) (k := i)
      (show i < n + 2 by omega)
    have hMB : (M.map (φ.comp includeRight).toRingHom).IsFramedBy
        (stackFrame u (show n ≤ N by omega)) := by
      have := hu.map θ₀.toRingHom
      rw [Chain.map_map] at this
      rwa [← hθ₀]
    have htu : IsUnit t := (CapRel.isFramedBy_iff_isUnit hv hv' hne hrel hi hN hMB ht).1
      (hfr _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let θ₁ : Polynomial (A ⧸ J) →ₐ[ℂ] B := Polynomial.aevalTower θ₀ t
    let θ₂ : LaurentPolynomial (A ⧸ J) →+* B :=
      IsLocalization.Away.lift (Polynomial.X : Polynomial (A ⧸ J)) (g := θ₁.toRingHom)
        (show IsUnit (θ₁ Polynomial.X) by
          rw [show θ₁ Polynomial.X = t from Polynomial.aevalTower_X θ₀ t]; exact htu)
    have hθ₂ (p : Polynomial (A ⧸ J)) : θ₂ (ι₀ p) = θ₁ p := by
      show θ₂ (Polynomial.toLaurent p) = _
      rw [← LaurentPolynomial.algebraMap_eq_toLaurent]
      exact IsLocalization.Away.lift_eq _ _ p
    let θ : LaurentPolynomial (A ⧸ J) →ₐ[ℂ] B :=
      { θ₂ with
        commutes' := fun a =>
          (congrArg θ₂ (ι₀.commutes a).symm).trans ((hθ₂ _).trans (θ₁.commutes a)) }
    have hθC : θ.comp D = φ.comp includeRight := AlgHom.ext fun a =>
      (hθ₂ _).trans ((Polynomial.aevalTower_C θ₀ t _).trans (DFunLike.congr_fun hθ₀ a))
    refine ⟨θ, Algebra.TensorProduct.ext (hK.algHom_ext ?_) ?_⟩
    · rw [AlgHom.comp_assoc, hl]
      refine ((K.map_map γ.toRingHom θ.toRingHom).symm.trans (congrArg _ hγ)).trans
        (CapRel.eq_of_isStepCoord ?_ hrel (?_ : IsStepCoord v _ _ t) ht)
      · have := hrelD.map hN θ.toRingHom
        rwa [Chain.map_map, show θ.toRingHom.comp D.toRingHom = (φ.comp includeRight).toRingHom
          from congrArg AlgHom.toRingHom hθC] at this
      · have := hX.map θ.toRingHom
        rwa [show θ.toRingHom (LaurentPolynomial.T 1) = t from
          ((congrArg θ₂ Polynomial.toLaurent_X.symm).trans (hθ₂ Polynomial.X)).trans
            (Polynomial.aevalTower_X θ₀ t)] at this
    · show (θ.comp ψ).comp includeRight = φ.comp includeRight
      rw [AlgHom.comp_assoc, hr, hθC]) (by rw [hr, hl, hγ]; exact hrelD) hJ
  refine ⟨ψ₀, ψ₁, ψ, ⟨s₀, s₁, k₀, k₁, hker,
    fun a => (DFunLike.congr_fun hr a).trans (hD a),
    hres hg₀ hK₀ ι₀ rfl c₀ r₀ x₀ ?_, hres hg₁ hK₁ ι₁ hι₁ c₁ r₁ x₁ ?_⟩, ?_⟩
  · rwa [show ι₀ Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X]
  · rwa [show ι₁ Polynomial.X = LaurentPolynomial.T (-1) by
      show LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X) = _
      rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]]
  · rwa [hl, hγ]

namespace LineCharts

variable {ψ₀ : R₀ ⊗[ℂ] A →ₐ[ℂ] Polynomial (A ⧸ J)} {ψ₁ : R₀' ⊗[ℂ] A →ₐ[ℂ] Polynomial (A ⧸ J)}
  {ψ : R₀'' ⊗[ℂ] A →ₐ[ℂ] LaurentPolynomial (A ⧸ J)} (h : LineCharts J I₀ I₁ I g₀ g₁ ψ₀ ψ₁ ψ)
  {l : R₀'' ⊗[ℂ] A} {b : A ⧸ J} {k : ℤ} (hb : IsUnit b)
  (hl : ψ l = LaurentPolynomial.C b * LaurentPolynomial.T k)
include h hb hl

/-- **For `k ≥ -1` the differences of sections on the charts are all sections on both.** -/
theorem surjective (hk : -1 ≤ k) (y : R₀'' ⊗[ℂ] A) :
    ∃ p q, y - (Algebra.TensorProduct.map g₁ (AlgHom.id ℂ A) q * l -
      Algebra.TensorProduct.map g₀ (AlgHom.id ℂ A) p) ∈ I := by
  obtain ⟨c, hc⟩ := hb.exists_left_inv
  obtain ⟨P, Q, hPQ⟩ := LaurentPolynomial.exists_twoChart_eq hk (ψ y)
  obtain ⟨p, hp⟩ := h.surjective₀ (-P)
  obtain ⟨q, hq⟩ := h.surjective₁ (-(Polynomial.C c * Q))
  refine ⟨p, q, (h.eq_zero_iff _).1 ?_⟩
  rw [map_sub, map_sub, map_mul, h.res₀, h.res₁, hl, hp, hq, ← hPQ]
  simp only [map_neg, map_mul, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
  have hC : LaurentPolynomial.C c * LaurentPolynomial.C b =
      (1 : LaurentPolynomial (A ⧸ J)) := by rw [← map_mul, hc, map_one]
  linear_combination
    (LaurentPolynomial.T k * LaurentPolynomial.invert (Polynomial.toLaurent Q)) * hC

/-- **For `k < 0` a difference of sections on the charts vanishes only if both do.** -/
theorem injective (hk : k < 0) {p : R₀ ⊗[ℂ] A} {q : R₀' ⊗[ℂ] A}
    (hpq : Algebra.TensorProduct.map g₁ (AlgHom.id ℂ A) q * l -
      Algebra.TensorProduct.map g₀ (AlgHom.id ℂ A) p ∈ I) : p ∈ I₀ ∧ q ∈ I₁ := by
  have h0 := (h.eq_zero_iff _).2 hpq
  rw [map_sub, map_mul, h.res₀, h.res₁, hl] at h0
  obtain ⟨hp, hq⟩ := (LaurentPolynomial.twoChart_eq_zero_iff_of_neg (m := k) hk
    (p := ψ₀ p) (q := Polynomial.C b * ψ₁ q)).1 (by
      rw [map_mul, map_mul, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
      linear_combination -h0)
  refine ⟨(h.eq_zero_iff₀ _).1 hp, (h.eq_zero_iff₁ _).1 ?_⟩
  obtain ⟨c, hc⟩ := hb.exists_left_inv
  have := congrArg (Polynomial.C c * ·) hq
  rwa [← mul_assoc, ← map_mul, hc, map_one, one_mul, mul_zero] at this

end LineCharts

end CautisKamnitzer

end
