/-
The two charts of the fibre of the chains in two correspondences of one cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapFibre
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairIdeal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusIdeal
import Canon.Lemmas.LaurentPolynomial.TwoChart

/-!
# The two charts of the fibre of the chains in two correspondences of one cap

Given universal chains for two sets of frames and one for their union, over a ring `R`, the
functions of the product map onto `R`, with kernel the functions vanishing at all pairs of equal
chains.  The longer chains related to both lie, in the charts of two words with a pair of letters
inserted, on the two affine lines of a projective line over `R`.  So the functions on both charts
are differences of functions on either chart, and those agreeing there come from `R`.

## Main definitions and results

* `CautisKamnitzer.EqualPairs`: the three universal chains, with `diag_surjective`,
  `diag_eq_zero_iff`.
* `CautisKamnitzer.EqualPairs.exists_chartHom`, `exists_pairHom`: the lines.
* `CautisKamnitzer.EqualPairs.exists_lineHoms`: the maps to the two lines and their overlap.
* `CautisKamnitzer.EqualPairs.twoCharts`: the consequence for the functions.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

variable {N n i : ℕ} {R₁ R₂ R : Type} [CommRing R₁] [Algebra ℂ R₁] [CommRing R₂] [Algebra ℂ R₂]
  [CommRing R] [Algebra ℂ R]

/-- Universal chains for two sets of frames and for their union, with the maps between them. -/
structure EqualPairs (M₁ : Chain R₁ N n) (M₂ : Chain R₂ N n) (U : Chain R N n)
    (T₁ T₂ : Finset (Frame N n)) (f₁ : R₁ →ₐ[ℂ] R) (f₂ : R₂ →ₐ[ℂ] R) : Prop where
  /-- The first set is not empty. -/
  nonempty₁ : T₁.Nonempty
  /-- The second set is not empty. -/
  nonempty₂ : T₂.Nonempty
  /-- The first chain is universal. -/
  universal₁ : M₁.IsUniversalFor T₁
  /-- The second chain is universal. -/
  universal₂ : M₂.IsUniversalFor T₂
  /-- The third chain is universal for both sets. -/
  universal : U.IsUniversalFor (T₁ ∪ T₂)
  /-- The first map carries chain to chain. -/
  map₁ : M₁.map f₁.toRingHom = U
  /-- The second map carries chain to chain. -/
  map₂ : M₂.map f₂.toRingHom = U

/-- A surjection of algebras with a given kernel. -/
theorem exists_surjective_eq_zero_iff {A : Type} [CommRing A] [Algebra ℂ A] (I : Ideal A) :
    ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra ℂ Q) (π : A →ₐ[ℂ] Q),
      Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ I :=
  ⟨A ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℂ I,
    Ideal.Quotient.mkₐ_surjective ℂ I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

namespace EqualPairs

variable {M₁ : Chain R₁ N n} {M₂ : Chain R₂ N n} {U : Chain R N n} {T₁ T₂ : Finset (Frame N n)}
  {f₁ : R₁ →ₐ[ℂ] R} {f₂ : R₂ →ₐ[ℂ] R} (h : EqualPairs M₁ M₂ U T₁ T₂ f₁ f₂)
include h

/-- A point of the product whose chains are the image of the third is that point. -/
theorem comp_productMap_eq {B : Type} [CommRing B] [Algebra ℂ B] (C : R →ₐ[ℂ] B)
    (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] B)
    (h₁ : M₁.map (φ.comp includeLeft).toRingHom = U.map C.toRingHom)
    (h₂ : M₂.map (φ.comp includeRight).toRingHom = U.map C.toRingHom) :
    φ = C.comp (productMap f₁ f₂) := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · rw [AlgHom.comp_assoc, productMap_left]
    refine h.universal₁.algHom_ext (h₁.trans ?_)
    rw [← h.map₁, Chain.map_map]
    rfl
  · show φ.comp includeRight = (C.comp (productMap f₁ f₂)).comp includeRight
    rw [AlgHom.comp_assoc, productMap_right]
    refine h.universal₂.algHom_ext (h₂.trans ?_)
    rw [← h.map₂, Chain.map_map]
    rfl

/-- A point with equal chains factors through the third ring. -/
theorem exists_comp_eq {A : Type} [CommRing A] [Algebra ℂ A] (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A)
    (e : M₁.map (φ.comp includeLeft).toRingHom = M₂.map (φ.comp includeRight).toRingHom) :
    ∃ θ : R →ₐ[ℂ] A, θ.comp (productMap f₁ f₂) = φ := by
  obtain ⟨θ, hθ, -⟩ := h.universal.2 A (M₁.map (φ.comp includeLeft).toRingHom) fun s hs => by
    rcases Finset.mem_union.1 hs with hs | hs
    · exact (h.universal₁.1 s hs).map _
    · exact e ▸ (h.universal₂.1 s hs).map _
  exact ⟨θ, (h.comp_productMap_eq θ φ hθ.symm (e.symm.trans hθ.symm)).symm⟩

/-- The kernel consists of the functions vanishing at all pairs of equal chains. -/
theorem diag_eq_zero_iff (x : R₁ ⊗[ℂ] R₂) :
    productMap f₁ f₂ x = 0 ↔ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A),
      M₁.map (φ.comp includeLeft).toRingHom = M₂.map (φ.comp includeRight).toRingHom →
        φ x = 0 := by
  refine ⟨fun hx A _ _ φ hφ => ?_, fun hx => hx R (productMap f₁ f₂) ?_⟩
  · obtain ⟨θ, rfl⟩ := h.exists_comp_eq φ hφ
    rw [AlgHom.comp_apply, hx, map_zero]
  · rw [productMap_left, productMap_right, h.map₁, h.map₂]

/-- Every function of equal chains comes from the product. -/
theorem diag_surjective : Function.Surjective (productMap f₁ f₂) := by
  obtain ⟨t₁, ht₁⟩ := h.nonempty₁
  obtain ⟨t₂, ht₂⟩ := h.nonempty₂
  obtain ⟨I, hI⟩ := exists_ideal_eq (R₁ ⊗[ℂ] R₂)
    (M₁.map (includeLeft : R₁ →ₐ[ℂ] R₁ ⊗[ℂ] R₂).toRingHom)
    (M₂.map (includeRight : R₂ →ₐ[ℂ] R₁ ⊗[ℂ] R₂).toRingHom) t₁ t₂
    ((h.universal₁.1 t₁ ht₁).map _) ((h.universal₂.1 t₂ ht₂).map _)
  let π := Ideal.Quotient.mkₐ ℂ I
  have e := (hI _ π.toRingHom).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  rw [Chain.map_map, Chain.map_map] at e
  obtain ⟨θ, hθ⟩ := h.exists_comp_eq π e
  have hI' : ∀ x ∈ I, productMap f₁ f₂ x = 0 := (hI R (productMap f₁ f₂).toRingHom).2 <| by
    rw [Chain.map_map, Chain.map_map]
    show M₁.map ((productMap f₁ f₂).comp includeLeft).toRingHom =
      M₂.map ((productMap f₁ f₂).comp includeRight).toRingHom
    rw [productMap_left, productMap_right, h.map₁, h.map₂]
  let ψ := Ideal.Quotient.liftₐ I (productMap f₁ f₂) hI'
  have hψ : ψ.comp θ = AlgHom.id ℂ R := by
    refine h.universal.algHom_ext (Eq.trans ?_ (Chain.map_id _).symm)
    have hl : (ψ.comp θ).comp f₁ = f₁ := by
      have hcomp : (ψ.comp θ).comp (productMap f₁ f₂) = productMap f₁ f₂ := by
        rw [AlgHom.comp_assoc, hθ]
        exact AlgHom.ext fun _ => rfl
      have := congrArg (fun g => g.comp (includeLeft : R₁ →ₐ[ℂ] R₁ ⊗[ℂ] R₂)) hcomp
      simpa only [AlgHom.comp_assoc, productMap_left] using this
    conv_lhs => rw [← h.map₁, Chain.map_map]
    exact (congrArg (fun g => M₁.map (AlgHom.toRingHom g)) hl).trans h.map₁
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (θ y)
  exact ⟨x, (congrArg ψ hx).trans (DFunLike.congr_fun hψ y)⟩

variable {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {K : Chain R₀ N (n + 2)} (hN : n + 2 ≤ N)
  {S : Finset (Frame N (n + 2))} (hK : K.IsUniversalFor S)
include hN hK

/-- A surjection cutting out the locus composed with an isomorphism to a locus ring. -/
theorem exists_hom_of_surjective (hS : S.Nonempty) {Q B : Type} [CommRing Q] [Algebra ℂ Q]
    [CommRing B] [Algebra ℂ B] (π : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) {C : R →ₐ[ℂ] B} {L : Chain B N (n + 2)}
    (hB : IsLocusRing (fun D _ M L => CapRel i (A := D) M L) (T₁ ∪ T₂) S (U.map C.toRingHom) L) :
    ∃ ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] B, Function.Surjective ψ ∧
      (∀ x, ψ x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) ∧
      ψ.comp includeRight = C.comp (productMap f₁ f₂) ∧
      K.map (ψ.comp includeLeft).toRingHom = L := by
  obtain ⟨heq, hQ⟩ := isLocusRing_capPairIdeal hN hS h.nonempty₁ h.nonempty₂ hK h.universal₁
    h.universal₂ π hπ hker
  obtain ⟨e, hM, hL⟩ := hQ.exists_algEquiv hB
  have hM' := (congrArg (Chain.map e.toAlgHom.toRingHom) heq.symm).trans hM
  rw [Chain.map_map] at hM hM' hL
  refine ⟨e.toAlgHom.comp π, e.surjective.comp hπ, fun x => ?_,
    h.comp_productMap_eq C ((e.toAlgHom.comp π).comp includeRight) ?_ ?_, ?_⟩
  · rw [← hker]
    exact map_eq_zero_iff e e.injective
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact hM
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact hM'
  · rw [AlgHom.comp_assoc]
    exact hL

/-- A locus ring over both sets of frames gives the functions on the triple product. -/
theorem exists_hom (hS : S.Nonempty) {B : Type} [CommRing B] [Algebra ℂ B] {C : R →ₐ[ℂ] B}
    {L : Chain B N (n + 2)}
    (hB : IsLocusRing (fun D _ M L => CapRel i (A := D) M L) (T₁ ∪ T₂) S (U.map C.toRingHom) L) :
    ∃ ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] B, Function.Surjective ψ ∧
      (∀ x, ψ x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) ∧
      ψ.comp includeRight = C.comp (productMap f₁ f₂) ∧
      K.map (ψ.comp includeLeft).toRingHom = L := by
  obtain ⟨Q, _, _, π, hπ, hker⟩ := exists_surjective_eq_zero_iff (capPairIdeal K M₁ M₂ i)
  exact h.exists_hom_of_surjective hN hK hS π hπ hker hB

variable {u v v' : ℕ → Fin 2} (hi : i ≤ n) (hu : stackFrame u (show n ≤ N by omega) ∈ T₁ ∪ T₂)
  (hv : IsPairInsertion i u v)
include hi hu hv

/-- **The line over one chart.** -/
theorem exists_chartHom (hS : S = {stackFrame v hN}) :
    ∃ ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] Polynomial R, Function.Surjective ψ ∧
      (∀ x, ψ x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) ∧
      ψ.comp includeRight = Polynomial.CAlgHom.comp (productMap f₁ f₂) ∧
      CapRel i (U.map Polynomial.C) (K.map (ψ.comp includeLeft).toRingHom) ∧
      IsStepCoord v (show i < N by omega) (K.map (ψ.comp includeLeft).toRingHom) Polynomial.X := by
  subst hS
  obtain ⟨L, hB, hX⟩ := exists_isLocusRing_capFibre hv hi hN h.universal hu
  obtain ⟨ψ, h1, h2, h3, h4⟩ := h.exists_hom hN hK (Finset.singleton_nonempty _)
    (C := Polynomial.CAlgHom) hB
  exact ⟨ψ, h1, h2, h3, h4 ▸ hB.2.2.1, h4 ▸ hX⟩

/-- **The punctured line over both charts.** -/
theorem exists_pairHom (hv' : IsPairInsertion i u v') (hne : v' i ≠ v i)
    (hS : S = {stackFrame v hN, stackFrame v' hN}) {D : R →ₐ[ℂ] LaurentPolynomial R}
    (hD : D.toRingHom = LaurentPolynomial.C) :
    ∃ ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] LaurentPolynomial R, Function.Surjective ψ ∧
      (∀ x, ψ x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) ∧
      ψ.comp includeRight = D.comp (productMap f₁ f₂) ∧
      CapRel i (U.map D.toRingHom) (K.map (ψ.comp includeLeft).toRingHom) ∧
      IsStepCoord v (show i < N by omega) (K.map (ψ.comp includeLeft).toRingHom)
        (LaurentPolynomial.T 1) ∧
      IsStepCoord v' (show i < N by omega) (K.map (ψ.comp includeLeft).toRingHom)
        (LaurentPolynomial.T (-1)) := by
  subst hS
  obtain ⟨L, hB, hX, hX'⟩ := exists_isLocusRing_capFibre_pair hv hv' hne hi hN h.universal hu
  rw [← hD] at hB
  obtain ⟨ψ, h1, h2, h3, h4⟩ := h.exists_hom hN hK (Finset.insert_nonempty _ _) (C := D) hB
  exact ⟨ψ, h1, h2, h3, h4 ▸ hB.2.2.1, h4 ▸ hX, h4 ▸ hX'⟩

omit h hi hu hv in
/-- Restriction to a smaller set of frames agrees with a map of lines keeping the coordinate. -/
theorem comp_map_eq {R₀' : Type} [CommRing R₀'] [Algebra ℂ R₀'] {K' : Chain R₀' N (n + 2)}
    {g : R₀ →ₐ[ℂ] R₀'} (hg : K.map g.toRingHom = K') {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] {C : R →ₐ[ℂ] A} {D : R →ₐ[ℂ] B} (ι : A →ₐ[ℂ] B)
    (hι : ι.comp C = D) {ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A}
    (hψ : ψ.comp includeRight = C.comp (productMap f₁ f₂))
    (hψr : CapRel i (U.map C.toRingHom) (K.map (ψ.comp includeLeft).toRingHom))
    {hiN : i < N} {x : A} (hψc : IsStepCoord v hiN (K.map (ψ.comp includeLeft).toRingHom) x)
    {χ : R₀' ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] B}
    (hχ : χ.comp includeRight = D.comp (productMap f₁ f₂))
    (hχr : CapRel i (U.map D.toRingHom) (K'.map (χ.comp includeLeft).toRingHom))
    (hχc : IsStepCoord v hiN (K'.map (χ.comp includeLeft).toRingHom) (ι x)) :
    χ.comp (map g (AlgHom.id ℂ _)) = ι.comp ψ := by
  subst hι
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine hK.algHom_ext ?_
    have e : K.map ((χ.comp (map g (AlgHom.id ℂ _))).comp includeLeft).toRingHom =
        K'.map (χ.comp includeLeft).toRingHom := by
      rw [AlgHom.comp_assoc, map_comp_includeLeft, ← hg, Chain.map_map]
      rfl
    refine e.trans (CapRel.eq_of_isStepCoord hχr ?_ hχc ?_)
    · have := hψr.map hN ι.toRingHom
      rw [Chain.map_map, Chain.map_map] at this
      exact this
    · have := hψc.map ι.toRingHom
      rw [Chain.map_map] at this
      exact this
  · show (χ.comp (map g (AlgHom.id ℂ _))).comp includeRight = (ι.comp ψ).comp includeRight
    rw [AlgHom.comp_assoc, map_comp_includeRight, AlgHom.comp_id, AlgHom.comp_assoc ι, hψ, hχ]
    rfl

end EqualPairs

variable {R₀ R₀' R₀'' : Type} [CommRing R₀] [Algebra ℂ R₀] [CommRing R₀'] [Algebra ℂ R₀']
  [CommRing R₀''] [Algebra ℂ R₀''] {K₀ : Chain R₀ N (n + 2)} {K₁ : Chain R₀' N (n + 2)}
  {K : Chain R₀'' N (n + 2)} {M₁ : Chain R₁ N n} {M₂ : Chain R₂ N n} {U : Chain R N n}
  {T₁ T₂ : Finset (Frame N n)} {f₁ : R₁ →ₐ[ℂ] R} {f₂ : R₂ →ₐ[ℂ] R} {u v v' : ℕ → Fin 2}
  {g₀ : R₀ →ₐ[ℂ] R₀''} {g₁ : R₀' →ₐ[ℂ] R₀''}

/-- **The maps to the lines over the two charts**: the functions of the shorter factors go to
constants, restrictions to the inclusions of the two lines, and on both charts the coordinate of the
second is `T⁻¹`. -/
theorem EqualPairs.exists_lineHoms (h : EqualPairs M₁ M₂ U T₁ T₂ f₁ f₂) (hN : n + 2 ≤ N)
    (hi : i ≤ n) (hu : stackFrame u (show n ≤ N by omega) ∈ T₁ ∪ T₂) (hv : IsPairInsertion i u v)
    (hv' : IsPairInsertion i u v') (hne : v' i ≠ v i)
    (hK₀ : K₀.IsUniversalFor {stackFrame v hN}) (hK₁ : K₁.IsUniversalFor {stackFrame v' hN})
    (hK : K.IsUniversalFor {stackFrame v hN, stackFrame v' hN}) (hg₀ : K₀.map g₀.toRingHom = K)
    (hg₁ : K₁.map g₁.toRingHom = K) :
    ∃ (ψ₀ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] Polynomial R)
      (ψ₁ : R₀' ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] Polynomial R)
      (ψ : R₀'' ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] LaurentPolynomial R),
      (Function.Surjective ψ₀ ∧ ∀ x, ψ₀ x = 0 ↔ x ∈ capPairIdeal K₀ M₁ M₂ i) ∧
      (Function.Surjective ψ₁ ∧ ∀ x, ψ₁ x = 0 ↔ x ∈ capPairIdeal K₁ M₁ M₂ i) ∧
      (∀ x, ψ x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) ∧
      (∀ x, ψ (map g₀ (AlgHom.id ℂ _) x) = Polynomial.toLaurent (ψ₀ x)) ∧
      (∀ x, ψ (map g₁ (AlgHom.id ℂ _) x) =
        LaurentPolynomial.invert (Polynomial.toLaurent (ψ₁ x))) ∧
      (∀ b, ψ₀ (includeRight b) = Polynomial.C (productMap f₁ f₂ b)) ∧
      (∀ b, ψ₁ (includeRight b) = Polynomial.C (productMap f₁ f₂ b)) ∧
      IsStepCoord v' (show i < N by omega) (K.map (ψ.comp includeLeft).toRingHom)
        (LaurentPolynomial.T (-1)) := by
  let ι₀ : Polynomial R →ₐ[ℂ] LaurentPolynomial R := Polynomial.toLaurentAlg.restrictScalars ℂ
  let ι₁ : Polynomial R →ₐ[ℂ] LaurentPolynomial R :=
    ((LaurentPolynomial.invert (R := R)).toAlgHom.restrictScalars ℂ).comp ι₀
  let D : R →ₐ[ℂ] LaurentPolynomial R := ι₀.comp Polynomial.CAlgHom
  have hD : D.toRingHom = LaurentPolynomial.C :=
    RingHom.ext fun a => Polynomial.toLaurent_C a
  obtain ⟨ψ₀, s₀, k₀, c₀, r₀, x₀⟩ := h.exists_chartHom hN hK₀ hi hu hv rfl
  obtain ⟨ψ₁, s₁, k₁, c₁, r₁, x₁⟩ := h.exists_chartHom hN hK₁ hi hu hv' rfl
  obtain ⟨ψ, -, k, c, r, x, x'⟩ := h.exists_pairHom hN hK hi hu hv hv' hne rfl hD
  have hι₁ : ι₁.comp Polynomial.CAlgHom = D := AlgHom.ext fun a => by
    show LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C a)) =
      Polynomial.toLaurent (Polynomial.C a)
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
  have hX₀ : ι₀ Polynomial.X = LaurentPolynomial.T 1 := Polynomial.toLaurent_X
  have hX₁ : ι₁ Polynomial.X = LaurentPolynomial.T (-1) := by
    show LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X) = _
    rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  have e₀ := EqualPairs.comp_map_eq hN hK₀ hg₀ ι₀ rfl c₀ r₀ x₀ c r (hX₀.symm ▸ x)
  have e₁ := EqualPairs.comp_map_eq hN hK₁ hg₁ ι₁ hι₁ c₁ r₁ x₁ c r (hX₁.symm ▸ x')
  exact ⟨ψ₀, ψ₁, ψ, ⟨s₀, k₀⟩, ⟨s₁, k₁⟩, k, DFunLike.congr_fun e₀, DFunLike.congr_fun e₁,
    DFunLike.congr_fun c₀, DFunLike.congr_fun c₁, x'⟩

/-- **The two charts of the fibre**: differences of functions on the two charts give all functions
on both, functions agreeing there come from the product of the shorter factors, and of those only
the functions vanishing on equal chains vanish. -/
theorem EqualPairs.twoCharts (h : EqualPairs M₁ M₂ U T₁ T₂ f₁ f₂) (hN : n + 2 ≤ N) (hi : i ≤ n)
    (hu : stackFrame u (show n ≤ N by omega) ∈ T₁ ∪ T₂) (hv : IsPairInsertion i u v)
    (hv' : IsPairInsertion i u v') (hne : v' i ≠ v i)
    (hK₀ : K₀.IsUniversalFor {stackFrame v hN}) (hK₁ : K₁.IsUniversalFor {stackFrame v' hN})
    (hK : K.IsUniversalFor {stackFrame v hN, stackFrame v' hN}) (hg₀ : K₀.map g₀.toRingHom = K)
    (hg₁ : K₁.map g₁.toRingHom = K) :
    (∀ y : R₀'' ⊗[ℂ] (R₁ ⊗[ℂ] R₂), ∃ (p : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂))
        (q : R₀' ⊗[ℂ] (R₁ ⊗[ℂ] R₂)), y - (map g₁ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) q -
          map g₀ (AlgHom.id ℂ (R₁ ⊗[ℂ] R₂)) p) ∈ capPairIdeal K M₁ M₂ i) ∧
      (∀ (p : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)) (q : R₀' ⊗[ℂ] (R₁ ⊗[ℂ] R₂)),
          map g₀ (AlgHom.id ℂ _) p - map g₁ (AlgHom.id ℂ _) q ∈ capPairIdeal K M₁ M₂ i →
        ∃ b, p - includeRight b ∈ capPairIdeal K₀ M₁ M₂ i ∧
          q - includeRight b ∈ capPairIdeal K₁ M₁ M₂ i) ∧
      ∀ b : R₁ ⊗[ℂ] R₂, includeRight b ∈ capPairIdeal K₀ M₁ M₂ i → productMap f₁ f₂ b = 0 := by
  obtain ⟨ψ₀, ψ₁, ψ, ⟨s₀, k₀⟩, ⟨s₁, k₁⟩, k, f₀, f₁, c₀, c₁, -⟩ :=
    h.exists_lineHoms hN hi hu hv hv' hne hK₀ hK₁ hK hg₀ hg₁
  refine ⟨fun y => ?_, fun p q hpq => ?_, fun b hb => ?_⟩
  · obtain ⟨P, Q, hPQ⟩ := LaurentPolynomial.exists_twoChart_eq (m := 0) (by norm_num) (-ψ y)
    obtain ⟨p, rfl⟩ := s₀ P
    obtain ⟨q, rfl⟩ := s₁ Q
    refine ⟨p, q, (k _).1 ?_⟩
    rw [map_sub, map_sub, f₀, f₁]
    rw [LaurentPolynomial.T_zero, one_mul] at hPQ
    linear_combination hPQ
  · have h' := (k _).2 hpq
    rw [map_sub, f₀, f₁] at h'
    obtain ⟨a, hp, hq⟩ := LaurentPolynomial.twoChart_eq_zero_iff.1
      (show Polynomial.toLaurent (ψ₀ p) -
          LaurentPolynomial.T (0 : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent (ψ₁ q)) = 0
        by rwa [LaurentPolynomial.T_zero, one_mul])
    obtain ⟨b, rfl⟩ := h.diag_surjective a
    refine ⟨b, (k₀ _).1 ?_, (k₁ _).1 ?_⟩
    · rw [map_sub, hp, c₀]
      exact sub_self _
    · rw [map_sub, hq, c₁]
      exact sub_self _
  · refine Polynomial.C_injective ?_
    rw [map_zero]
    exact (c₀ b).symm.trans ((k₀ _).2 hb)

end CautisKamnitzer
