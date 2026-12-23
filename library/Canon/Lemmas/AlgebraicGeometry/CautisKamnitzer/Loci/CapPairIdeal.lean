/-
The ideal of the chains in two correspondences of one cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Existence

/-!
# The ideal of the chains in two correspondences of one cap

Given families of chains `K` of length `n + 2` and `M₁`, `M₂` of length `n` over three algebras,
the ideal of their tensor product consists of the functions that vanish wherever the longer chain
is related by the cap at `i` to both shorter ones.  These shorter chains are then equal, so for
universal families the quotient is the ring of the correspondence with both sets of frames.

## Main definitions and results

* `CautisKamnitzer.capPairIdeal`, with `forall_mem_capPairIdeal_iff`, `map_mem_capPairIdeal`.
* `CautisKamnitzer.isLocusRing_capPairIdeal`: the ring.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

variable {N n i : ℕ} {R₀ R₁ R₂ R₀' R₁' R₂' : Type} [CommRing R₀] [Algebra ℂ R₀] [CommRing R₁]
  [Algebra ℂ R₁] [CommRing R₂] [Algebra ℂ R₂] [CommRing R₀'] [Algebra ℂ R₀'] [CommRing R₁']
  [Algebra ℂ R₁'] [CommRing R₂'] [Algebra ℂ R₂'] (K : Chain R₀ N (n + 2)) (M₁ : Chain R₁ N n)
  (M₂ : Chain R₂ N n)

variable (R₀ R₁ R₂) in
/-- The functions of the first of the two last factors. -/
def fstOfPair : R₁ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) :=
  (includeRight : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)).comp includeLeft

variable (R₀ R₁ R₂) in
/-- The functions of the second of the two last factors. -/
def sndOfPair : R₂ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) :=
  (includeRight : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)).comp includeRight

/-- At the point `φ` the longer chain is related to both shorter ones. -/
def IsCapPairPoint (i : ℕ) {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A) : Prop :=
  CapRel i (M₁.map (φ.comp (fstOfPair R₀ R₁ R₂)).toRingHom)
      (K.map (φ.comp includeLeft).toRingHom) ∧
    CapRel i (M₂.map (φ.comp (sndOfPair R₀ R₁ R₂)).toRingHom)
      (K.map (φ.comp includeLeft).toRingHom)

/-- The functions that vanish wherever the longer chain is related to both shorter ones. -/
def capPairIdeal (i : ℕ) : Ideal (R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)) where
  carrier := {x | ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (φ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A), IsCapPairPoint K M₁ M₂ i φ → φ x = 0}
  add_mem' hx hy A _ _ φ h := by rw [map_add, hx A φ h, hy A φ h, add_zero]
  zero_mem' A _ _ φ _ := map_zero φ
  smul_mem' c x hx A _ _ φ h := by rw [smul_eq_mul, map_mul, hx A φ h, mul_zero]

variable {K M₁ M₂}

/-- **The ideal cuts out the locus** for framed chains. -/
theorem forall_mem_capPairIdeal_iff (hN : n + 2 ≤ N) {s : Frame N (n + 2)} (hs : K.IsFramedBy s)
    {t₁ t₂ : Frame N n} (h₁ : M₁.IsFramedBy t₁) (h₂ : M₂.IsFramedBy t₂) {A : Type} [CommRing A]
    [Algebra ℂ A] (φ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A) :
    (∀ x ∈ capPairIdeal K M₁ M₂ i, φ x = 0) ↔ IsCapPairPoint K M₁ M₂ i φ := by
  refine ⟨fun h => ?_, fun h x hx => hx A φ h⟩
  obtain ⟨I₁, hI₁⟩ := exists_ideal_capRel i hN (h₁.map (fstOfPair R₀ R₁ R₂).toRingHom)
    (hs.map (includeLeft : R₀ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)).toRingHom)
  obtain ⟨I₂, hI₂⟩ := exists_ideal_capRel i hN (h₂.map (sndOfPair R₀ R₁ R₂).toRingHom)
    (hs.map (includeLeft : R₀ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)).toRingHom)
  have hmap : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] B),
      (∀ x ∈ I₁ ⊔ I₂, ψ x = 0) ↔ IsCapPairPoint K M₁ M₂ i ψ := by
    intro B _ _ ψ
    have hsup : (∀ x ∈ I₁ ⊔ I₂, ψ x = 0) ↔ (∀ x ∈ I₁, ψ x = 0) ∧ ∀ x ∈ I₂, ψ x = 0 :=
      sup_le_iff (c := RingHom.ker ψ.toRingHom)
    have e₁ := hI₁ B ψ.toRingHom
    have e₂ := hI₂ B ψ.toRingHom
    rw [Chain.map_map, Chain.map_map] at e₁ e₂
    exact hsup.trans (and_congr e₁ e₂)
  exact (hmap A φ).1 fun x hx => h x fun B _ _ ψ hψ => (hmap B ψ).2 hψ x hx

/-- Maps of the three algebras move points to points with the base changed chains. -/
theorem isCapPairPoint_comp_map (f₀ : R₀ →ₐ[ℂ] R₀') (f₁ : R₁ →ₐ[ℂ] R₁') (f₂ : R₂ →ₐ[ℂ] R₂')
    {A : Type} [CommRing A] [Algebra ℂ A] (φ : R₀' ⊗[ℂ] (R₁' ⊗[ℂ] R₂') →ₐ[ℂ] A) :
    IsCapPairPoint K M₁ M₂ i (φ.comp (map f₀ (map f₁ f₂))) ↔
      IsCapPairPoint (K.map f₀.toRingHom) (M₁.map f₁.toRingHom) (M₂.map f₂.toRingHom) i φ := by
  have e₀ : (φ.comp (map f₀ (map f₁ f₂))).comp includeLeft = (φ.comp includeLeft).comp f₀ :=
    AlgHom.ext fun x => by simp
  have e₁ : (φ.comp (map f₀ (map f₁ f₂))).comp (fstOfPair R₀ R₁ R₂) =
      (φ.comp (fstOfPair R₀' R₁' R₂')).comp f₁ :=
    AlgHom.ext fun x => by simp [fstOfPair]
  have e₂ : (φ.comp (map f₀ (map f₁ f₂))).comp (sndOfPair R₀ R₁ R₂) =
      (φ.comp (sndOfPair R₀' R₁' R₂')).comp f₂ :=
    AlgHom.ext fun x => by simp [sndOfPair]
  rw [IsCapPairPoint, IsCapPairPoint, e₀, e₁, e₂, Chain.map_map, Chain.map_map, Chain.map_map]
  rfl

/-- Maps of the three algebras keep the ideals. -/
theorem map_mem_capPairIdeal {K' : Chain R₀' N (n + 2)} {M₁' : Chain R₁' N n}
    {M₂' : Chain R₂' N n} {f₀ : R₀ →ₐ[ℂ] R₀'} {f₁ : R₁ →ₐ[ℂ] R₁'} {f₂ : R₂ →ₐ[ℂ] R₂'}
    (h₀ : K.map f₀.toRingHom = K') (h₁ : M₁.map f₁.toRingHom = M₁')
    (h₂ : M₂.map f₂.toRingHom = M₂') {x : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)}
    (hx : x ∈ capPairIdeal K M₁ M₂ i) :
    map f₀ (map f₁ f₂) x ∈ capPairIdeal K' M₁' M₂' i := by
  subst h₀ h₁ h₂
  exact fun A _ _ φ hφ => hx A _ ((isCapPairPoint_comp_map f₀ f₁ f₂ φ).2 hφ)

/-- Maps of the three algebras to one give a point of the product. -/
theorem exists_algHom_of_pair {A : Type} [CommRing A] [Algebra ℂ A] (γ : R₀ →ₐ[ℂ] A)
    (α : R₁ →ₐ[ℂ] A) (β : R₂ →ₐ[ℂ] A) :
    ∃ Φ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A, Φ.comp includeLeft = γ ∧
      Φ.comp (fstOfPair R₀ R₁ R₂) = α ∧ Φ.comp (sndOfPair R₀ R₁ R₂) = β :=
  ⟨productMap γ (productMap α β), productMap_left _ _, AlgHom.ext fun x => by simp [fstOfPair],
    AlgHom.ext fun x => by simp [sndOfPair]⟩

/-- A point of the product is determined by its three parts. -/
theorem algHom_ext_of_pair {A : Type} [CommRing A] [Algebra ℂ A]
    {Φ Ψ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A} (h₀ : Φ.comp includeLeft = Ψ.comp includeLeft)
    (h₁ : Φ.comp (fstOfPair R₀ R₁ R₂) = Ψ.comp (fstOfPair R₀ R₁ R₂))
    (h₂ : Φ.comp (sndOfPair R₀ R₁ R₂) = Ψ.comp (sndOfPair R₀ R₁ R₂)) : Φ = Ψ :=
  Algebra.TensorProduct.ext h₀ (Algebra.TensorProduct.ext h₁ h₂)

/-- **The ring of the locus of universal families** is that of the correspondence with both sets
of frames: any quotient by the ideal is one. -/
theorem isLocusRing_capPairIdeal (hN : n + 2 ≤ N) {S : Finset (Frame N (n + 2))}
    {T₁ T₂ : Finset (Frame N n)} (hS : S.Nonempty) (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty)
    (hK : K.IsUniversalFor S) (hM₁ : M₁.IsUniversalFor T₁) (hM₂ : M₂.IsUniversalFor T₂)
    {B : Type} [CommRing B] [Algebra ℂ B] (π : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] B)
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ x ∈ capPairIdeal K M₁ M₂ i) :
    M₁.map (π.comp (fstOfPair R₀ R₁ R₂)).toRingHom =
        M₂.map (π.comp (sndOfPair R₀ R₁ R₂)).toRingHom ∧
      IsLocusRing (fun C _ M L => CapRel i (A := C) M L) (T₁ ∪ T₂) S
        (M₁.map (π.comp (fstOfPair R₀ R₁ R₂)).toRingHom)
        (K.map (π.comp includeLeft).toRingHom) := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t₁, ht₁⟩ := hT₁
  obtain ⟨t₂, ht₂⟩ := hT₂
  have hiff {A : Type} [CommRing A] [Algebra ℂ A] (φ : R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂) →ₐ[ℂ] A) :=
    forall_mem_capPairIdeal_iff (i := i) hN (hK.1 s hs) (hM₁.1 t₁ ht₁) (hM₂.1 t₂ ht₂) φ
  obtain ⟨hl, hr⟩ := (hiff π).1 fun x hx => (hker x).2 hx
  have heq := hl.left_unique hr hN
  refine ⟨heq, fun t ht => ?_, fun t ht => (hK.1 t ht).map _, hl,
    fun A _ _ M L hM hL h => ?_⟩
  · rcases Finset.mem_union.1 ht with ht | ht
    · exact (hM₁.1 t ht).map _
    · exact heq ▸ (hM₂.1 t ht).map _
  obtain ⟨α, hα, hαu⟩ := hM₁.2 A M fun t ht => hM t (Finset.mem_union_left _ ht)
  obtain ⟨β, hβ, hβu⟩ := hM₂.2 A M fun t ht => hM t (Finset.mem_union_right _ ht)
  obtain ⟨γ, hγ, hγu⟩ := hK.2 A L hL
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ₂⟩ := exists_algHom_of_pair γ α β
  have hΦ : ∀ x ∈ capPairIdeal K M₁ M₂ i, Φ x = 0 := (hiff Φ).2
    (by rw [IsCapPairPoint, hΦ₀, hΦ₁, hΦ₂, hα, hβ, hγ]; exact ⟨h, h⟩)
  obtain ⟨θ, hθ⟩ : ∃ θ : B →ₐ[ℂ] A, θ.comp π = Φ :=
    ⟨AlgHom.liftOfSurjective π hπ Φ fun x hx => hΦ x ((hker x).1 hx),
      AlgHom.liftOfSurjective_comp _ _ _ _⟩
  refine ⟨θ, ⟨?_, ?_⟩, fun θ' ⟨h1, h2⟩ => ?_⟩
  · rw [map_map, ← hα, ← hΦ₁, ← hθ]
    rfl
  · rw [map_map, ← hγ, ← hΦ₀, ← hθ]
    rfl
  have h3 : (M₂.map (π.comp (sndOfPair R₀ R₁ R₂)).toRingHom).map θ'.toRingHom = M :=
    (congrArg (Chain.map θ'.toRingHom) heq.symm).trans h1
  rw [map_map] at h1 h2 h3
  have h4 : θ'.comp π = θ.comp π := by
    rw [hθ]
    refine algHom_ext_of_pair ?_ ?_ ?_
    · rw [hΦ₀, AlgHom.comp_assoc]
      exact hγu (θ'.comp (π.comp includeLeft)) h2
    · rw [hΦ₁, AlgHom.comp_assoc]
      exact hαu (θ'.comp (π.comp (fstOfPair R₀ R₁ R₂))) h1
    · rw [hΦ₂, AlgHom.comp_assoc]
      exact hβu (θ'.comp (π.comp (sndOfPair R₀ R₁ R₂))) h3
  exact AlgHom.ext fun b => by
    obtain ⟨x, rfl⟩ := hπ b
    exact DFunLike.congr_fun h4 x

end CautisKamnitzer
