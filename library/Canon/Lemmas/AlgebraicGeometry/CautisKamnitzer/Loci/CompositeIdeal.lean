/-
The ideal of composed incidence loci on a triple product.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite

/-!
# The ideal of composed incidence loci on a triple product

On the product of three intersections of charts the pullbacks of the ideals of two loci sum to
that of the composable triples.  If the middle chain is determined by the outer two, the quotient
is a principal localisation of the ring of the outer locus.

## Main definitions and results

* `CautisKamnitzer.tripleIdeal`, `CautisKamnitzer.forall_mem_tripleIdeal_iff`
* `CautisKamnitzer.isCompositeRing_tripleIdeal`: the ring of the composite.
* `CautisKamnitzer.IsAwayPiece`, `CautisKamnitzer.IsAwayPiece.of_ringEquiv`,
  `CautisKamnitzer.exists_triplePieces`: the pieces of the outer locus.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q]

variable (R P Q) in
/-- The functions of the first two factors. -/
def firstPairHom : R ⊗[ℂ] P →ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    Algebra.TensorProduct.includeLeft fun _ _ => Commute.all _ _

variable (R P Q) in
/-- The functions of the last two factors. -/
def secondPairHom : P ⊗[ℂ] Q →ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q) :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
    fun _ _ => Commute.all _ _

/-- The quotient map of a triple product. -/
def quotientHom (J : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q))) :
    P ⊗[ℂ] (R ⊗[ℂ] Q) →ₐ[ℂ] (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J :=
  IsScalarTower.toAlgHom ℂ (P ⊗[ℂ] (R ⊗[ℂ] Q)) ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J)

/-- The ideal of the composable triples. -/
def tripleIdeal (I₁ : Ideal (R ⊗[ℂ] P)) (I₂ : Ideal (P ⊗[ℂ] Q)) : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q)) :=
  I₁.map (firstPairHom R P Q).toRingHom ⊔ I₂.map (secondPairHom R P Q).toRingHom

variable {N n N' n' N'' n'' : ℕ} {Rel₁ : ChainRelation N n N' n'}
  {Rel₂ : ChainRelation N' n' N'' n''} {M₀ : Chain R N n} {K₀ : Chain P N' n'}
  {L₀ : Chain Q N'' n''} {S : Finset (Frame N n)} {T : Finset (Frame N' n')}
  {U : Finset (Frame N'' n'')} {I₁ : Ideal (R ⊗[ℂ] P)} {I₂ : Ideal (P ⊗[ℂ] Q)}
  (hI₁ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
    (∀ x ∈ I₁, φ x = 0) ↔ Rel₁ A (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
      (K₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
  (hI₂ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
    (∀ x ∈ I₂, φ x = 0) ↔ Rel₂ A (K₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
      (L₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))

include hI₁ hI₂ in
/-- A point kills the ideal exactly when it is a composable triple. -/
theorem forall_mem_tripleIdeal_iff {A : Type} [CommRing A] [Algebra ℂ A]
    (ψ : P ⊗[ℂ] (R ⊗[ℂ] Q) →ₐ[ℂ] A) :
    (∀ x ∈ tripleIdeal I₁ I₂, ψ x = 0) ↔
      Rel₁ A (M₀.map ((ψ.comp Algebra.TensorProduct.includeRight).comp
          Algebra.TensorProduct.includeLeft).toRingHom)
          (K₀.map (ψ.comp Algebra.TensorProduct.includeLeft).toRingHom) ∧
        Rel₂ A (K₀.map (ψ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          (L₀.map ((ψ.comp Algebra.TensorProduct.includeRight).comp
            Algebra.TensorProduct.includeRight).toRingHom) := by
  have key₁ := hI₁ A (ψ.comp (firstPairHom R P Q))
  have key₂ := hI₂ A (ψ.comp (secondPairHom R P Q))
  simp only [firstPairHom, secondPairHom, AlgHom.comp_assoc,
    Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight']
    at key₁ key₂
  simp only [AlgHom.comp_assoc]
  rw [← key₁, ← key₂]
  refine ⟨fun h => ⟨fun x hx => h _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)),
    fun x hx => h _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))⟩, fun h x hx => ?_⟩
  exact (sup_le (c := RingHom.ker ψ.toRingHom) (Ideal.map_le_iff_le_comap.2 fun y hy => h.1 y hy)
    (Ideal.map_le_iff_le_comap.2 fun y hy => h.2 y hy)) hx

omit [Algebra ℂ R] in
/-- The image of a chain under a composite. -/
theorem map_map_algHom {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] {m k : ℕ} (X : Chain A m k) (j : A →ₐ[ℂ] B) (θ : B →ₐ[ℂ] C) :
    (X.map j.toRingHom).map θ.toRingHom = X.map (θ.comp j).toRingHom :=
  X.map_map _ _

/-- The functions of the first factor on a quotient of the triple product. -/
def quotientFst (J : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q))) : R →ₐ[ℂ] (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J :=
  ((quotientHom J).comp Algebra.TensorProduct.includeRight).comp
    Algebra.TensorProduct.includeLeft

/-- The functions of the middle factor. -/
def quotientMid (J : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q))) : P →ₐ[ℂ] (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J :=
  (quotientHom J).comp Algebra.TensorProduct.includeLeft

/-- The functions of the last factor. -/
def quotientLast (J : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q))) : Q →ₐ[ℂ] (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J :=
  ((quotientHom J).comp Algebra.TensorProduct.includeRight).comp
    Algebra.TensorProduct.includeRight

/-- Maps on the quotient of a triple product are determined by their parts on the factors. -/
theorem algHom_ext_triple {J : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q))} {A : Type} [CommRing A] [Algebra ℂ A]
    {θ θ' : ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J) →ₐ[ℂ] A}
    (hm : θ.comp (quotientMid J) = θ'.comp (quotientMid J))
    (hf : θ.comp (quotientFst J) = θ'.comp (quotientFst J))
    (hl : θ.comp (quotientLast J) = θ'.comp (quotientLast J)) : θ = θ' :=
  have h : θ.comp (quotientHom J) = θ'.comp (quotientHom J) :=
    Algebra.TensorProduct.ext hm (Algebra.TensorProduct.ext hf hl)
  AlgHom.ext fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun h x

/-- Three maps on the factors give one on the quotient if their product kills the ideal. -/
theorem exists_algHom_triple {J : Ideal (P ⊗[ℂ] (R ⊗[ℂ] Q))} {A : Type} [CommRing A]
    [Algebra ℂ A] (α : R →ₐ[ℂ] A) (β : P →ₐ[ℂ] A) (γ : Q →ₐ[ℂ] A)
    (h : ∀ ψ : P ⊗[ℂ] (R ⊗[ℂ] Q) →ₐ[ℂ] A, ψ.comp Algebra.TensorProduct.includeLeft = β →
      (ψ.comp Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeLeft = α →
      (ψ.comp Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeRight = γ →
      ∀ x ∈ J, ψ x = 0) :
    ∃ θ : ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J) →ₐ[ℂ] A, θ.comp (quotientMid J) = β ∧
      θ.comp (quotientFst J) = α ∧ θ.comp (quotientLast J) = γ := by
  let ψ : P ⊗[ℂ] (R ⊗[ℂ] Q) →ₐ[ℂ] A :=
    Algebra.TensorProduct.productMap β (Algebra.TensorProduct.productMap α γ)
  have hm : ψ.comp Algebra.TensorProduct.includeLeft = β :=
    Algebra.TensorProduct.productMap_left _ _
  have hr : ψ.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.productMap α γ :=
    Algebra.TensorProduct.productMap_right _ _
  have hf : (ψ.comp Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeLeft
      = α := (congrArg (fun f : R ⊗[ℂ] Q →ₐ[ℂ] A => f.comp Algebra.TensorProduct.includeLeft)
    hr).trans (Algebra.TensorProduct.productMap_left α γ)
  have hl : (ψ.comp Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeRight
      = γ := (congrArg (fun f : R ⊗[ℂ] Q →ₐ[ℂ] A => f.comp Algebra.TensorProduct.includeRight)
    hr).trans (Algebra.TensorProduct.productMap_right α γ)
  exact ⟨Ideal.Quotient.liftₐ J ψ (h ψ hm hf hl),
    AlgHom.ext fun x => DFunLike.congr_fun hm x, AlgHom.ext fun x => DFunLike.congr_fun hf x,
    AlgHom.ext fun x => DFunLike.congr_fun hl x⟩

/-- A map `q` makes the quotient by `J` the localisation at `g` of the quotient by `I`. -/
def IsAwayPiece {A B : Type} [CommRing A] [CommRing B] (q : A →+* B) (I : Ideal A) (g : A)
    (J : Ideal B) : Prop :=
  (∀ r ∈ I, q r ∈ J) ∧ IsUnit (Ideal.Quotient.mk J (q g)) ∧
    (∀ x, ∃ (m : ℕ) (r : A), q (g ^ m) * x - q r ∈ J) ∧
    ∀ r, q r ∈ J → ∃ m : ℕ, g ^ m * r ∈ I

/-- An isomorphism of `B ⧸ J` with a localisation at `g` of `A ⧸ I` under `A` gives a piece. -/
theorem IsAwayPiece.of_ringEquiv {A B : Type} [CommRing A] [CommRing B] {q : A →+* B}
    {I : Ideal A} {g : A} {J : Ideal B} {L : Type} [CommRing L] [Algebra (A ⧸ I) L]
    [IsLocalization.Away (Ideal.Quotient.mk I g) L] (e : B ⧸ J ≃+* L)
    (he : ∀ r, e (Ideal.Quotient.mk J (q r)) = algebraMap (A ⧸ I) L (Ideal.Quotient.mk I r)) :
    IsAwayPiece q I g J := by
  refine ⟨fun r hr => Ideal.Quotient.eq_zero_iff_mem.1 (e.injective ?_), ?_, fun x => ?_,
    fun r hr => ?_⟩
  · show e (Ideal.Quotient.mk J (q r)) = e 0
    rw [map_zero, he, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  · refine (isUnit_map_iff e _).1 ?_
    show IsUnit (e (Ideal.Quotient.mk J (q g)))
    rw [he]
    exact IsLocalization.Away.algebraMap_isUnit _
  · obtain ⟨m, z, hz⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk I g)
      (e (Ideal.Quotient.mk J x))
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨m, r, Ideal.Quotient.eq.1 (e.injective ?_)⟩
    show e (Ideal.Quotient.mk J (q (g ^ m) * x)) = e (Ideal.Quotient.mk J (q r))
    rw [map_mul, map_mul, he, he, map_pow, map_pow, ← hz, mul_comm]
  · have h0 : algebraMap (A ⧸ I) L (Ideal.Quotient.mk I r) = algebraMap (A ⧸ I) L 0 := by
      rw [← he, show Ideal.Quotient.mk J (q r) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hr,
        map_zero, map_zero]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (Ideal.Quotient.mk I g) h0
    rw [mul_zero, ← map_pow, ← map_mul] at hm
    exact ⟨m, Ideal.Quotient.eq_zero_iff_mem.1 hm⟩

variable (hR : M₀.IsUniversalFor S) (hP : K₀.IsUniversalFor T) (hQ : L₀.IsUniversalFor U)

include hI₁ hI₂ in
/-- The quotient carries a composable triple. -/
theorem rel_quotient_tripleIdeal :
    Rel₁ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ tripleIdeal I₁ I₂)
        (M₀.map (quotientFst (tripleIdeal I₁ I₂)).toRingHom)
        (K₀.map (quotientMid (tripleIdeal I₁ I₂)).toRingHom) ∧
      Rel₂ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ tripleIdeal I₁ I₂)
        (K₀.map (quotientMid (tripleIdeal I₁ I₂)).toRingHom)
        (L₀.map (quotientLast (tripleIdeal I₁ I₂)).toRingHom) := by
  unfold quotientFst quotientMid quotientLast
  have key := forall_mem_tripleIdeal_iff hI₁ hI₂ (A := (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ tripleIdeal I₁ I₂)
    (quotientHom (tripleIdeal I₁ I₂))
  have hk : ∀ x ∈ tripleIdeal I₁ I₂, quotientHom (tripleIdeal I₁ I₂) x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 hx
  exact key.1 hk

include hI₁ hI₂ hR hP hQ in
/-- **The quotient is the ring of the composite.** -/
theorem isCompositeRing_tripleIdeal :
    IsCompositeRing (C := (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ tripleIdeal I₁ I₂) Rel₁ Rel₂ S T U
      (M₀.map (quotientFst (tripleIdeal I₁ I₂)).toRingHom)
      (K₀.map (quotientMid (tripleIdeal I₁ I₂)).toRingHom)
      (L₀.map (quotientLast (tripleIdeal I₁ I₂)).toRingHom) := by
  refine ⟨⟨fun s hs => (hR.1 s hs).map _, fun t ht => (hP.1 t ht).map _,
    fun u hu => (hQ.1 u hu).map _⟩, (rel_quotient_tripleIdeal hI₁ hI₂).1,
    (rel_quotient_tripleIdeal hI₁ hI₂).2, fun A _ _ M K L hM hK hL r₁ r₂ => ?_⟩
  obtain ⟨α, hα, hαu⟩ := hR.2 A M hM
  obtain ⟨β, hβ, hβu⟩ := hP.2 A K hK
  obtain ⟨γ, hγ, hγu⟩ := hQ.2 A L hL
  obtain ⟨θ₀, hm, hf, hl⟩ := exists_algHom_triple α β γ (J := tripleIdeal I₁ I₂)
    fun ψ em ef el => (forall_mem_tripleIdeal_iff hI₁ hI₂ ψ).2
      (by rw [ef, em, el, hα, hβ, hγ]; exact ⟨r₁, r₂⟩)
  refine ⟨θ₀, ⟨?_, ?_, ?_⟩, fun θ ⟨hθM, hθK, hθL⟩ => algHom_ext_triple ?_ ?_ ?_⟩
  · rw [map_map_algHom, hf, hα]
  · rw [map_map_algHom, hm, hβ]
  · rw [map_map_algHom, hl, hγ]
  · rw [map_map_algHom] at hθK
    exact (hβu _ hθK).trans hm.symm
  · rw [map_map_algHom] at hθM
    exact (hαu _ hθM).trans hf.symm
  · rw [map_map_algHom] at hθL
    exact (hγu _ hθL).trans hl.symm

include hI₁ hI₂ hR hP hQ in
/-- **With a determined middle chain**, a localisation of the ring of the outer locus at `g` that
is the ring of the composite is the quotient, compatibly with the outer functions. -/
theorem exists_triplePieces {I₃ : Ideal (R ⊗[ℂ] Q)}
    (g : R ⊗[ℂ] Q) {L' : Type} [CommRing L'] [Algebra ℂ L'] [Algebra ((R ⊗[ℂ] Q) ⧸ I₃) L']
    [IsScalarTower ℂ ((R ⊗[ℂ] Q) ⧸ I₃) L']
    [IsLocalization.Away (Ideal.Quotient.mk I₃ g) L'] {M : Chain L' N n} {K : Chain L' N' n'}
    {L : Chain L' N'' n''} (hC : IsCompositeRing Rel₁ Rel₂ S T U M K L)
    (hM : M = M₀.map (((IsScalarTower.toAlgHom ℂ _ L').comp
      (IsScalarTower.toAlgHom ℂ (R ⊗[ℂ] Q) ((R ⊗[ℂ] Q) ⧸ I₃))).comp
      Algebra.TensorProduct.includeLeft).toRingHom)
    (hL : L = L₀.map (((IsScalarTower.toAlgHom ℂ _ L').comp
      (IsScalarTower.toAlgHom ℂ (R ⊗[ℂ] Q) ((R ⊗[ℂ] Q) ⧸ I₃))).comp
      Algebra.TensorProduct.includeRight).toRingHom) :
    IsAwayPiece (Algebra.TensorProduct.includeRight : R ⊗[ℂ] Q →ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q)).toRingHom
      I₃ g (tripleIdeal I₁ I₂) := by
  let J := tripleIdeal I₁ I₂
  let q : R ⊗[ℂ] Q →ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q) := Algebra.TensorProduct.includeRight
  let ι : ((R ⊗[ℂ] Q) ⧸ I₃) →ₐ[ℂ] L' := IsScalarTower.toAlgHom ℂ _ L'
  let π := quotientHom J
  let π₃ := IsScalarTower.toAlgHom ℂ (R ⊗[ℂ] Q) ((R ⊗[ℂ] Q) ⧸ I₃)
  obtain ⟨e, heM, -, heL⟩ := (isCompositeRing_tripleIdeal hI₁ hI₂ hR hP hQ).exists_algEquiv hC
  have key : (e.toAlgHom.comp π).comp q = ι.comp π₃ := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine hR.algHom_ext ?_
      refine ((map_map _ e.toAlgHom.toRingHom M₀).symm.trans heM).trans ?_
      exact hM
    · refine hQ.algHom_ext ?_
      refine ((map_map _ e.toAlgHom.toRingHom L₀).symm.trans heL).trans ?_
      exact hL
  have hq (r) : e (Ideal.Quotient.mk J (q r)) =
      algebraMap ((R ⊗[ℂ] Q) ⧸ I₃) L' (Ideal.Quotient.mk I₃ r) :=
    DFunLike.congr_fun key r
  exact IsAwayPiece.of_ringEquiv e.toRingEquiv hq

/-- An isomorphism of the target carries a piece to a piece. -/
theorem IsAwayPiece.of_comap {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {q : A →+* B}
    {q' : A →+* C} {I : Ideal A} {g : A} {J : Ideal C} (σ : B ≃+* C) (hq : ∀ r, σ (q r) = q' r)
    (h : IsAwayPiece q I g (J.comap σ.toRingHom)) : IsAwayPiece q' I g J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmem : ∀ r, q r ∈ J.comap σ.toRingHom ↔ q' r ∈ J := fun r => by
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hq]
  refine ⟨fun r hr => (hmem r).1 (h1 r hr), ?_, fun x => ?_, fun r hr => h4 r ((hmem r).2 hr)⟩
  · rw [← hq]
    exact h2.map (Ideal.quotientMap J σ.toRingHom le_rfl)
  · obtain ⟨m, r, hr⟩ := h3 (σ.symm x)
    refine ⟨m, r, ?_⟩
    rw [Ideal.mem_comap, map_sub, map_mul, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      hq, hq, RingEquiv.apply_symm_apply] at hr
    exact hr

end CautisKamnitzer

end
