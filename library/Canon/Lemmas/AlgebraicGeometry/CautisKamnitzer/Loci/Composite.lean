/-
Rings of composed incidence loci.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Basic
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cover

/-!
# Rings of composed incidence loci

The triples of chains related by two relations, each framed by given sets of frames, are the points
of the tensor product of the rings of the two loci over that of the middle chains.  If the middle
chain is determined by the outer two and is framed by some tuple where they are, the triples whose
middle lies in given charts form a principal open piece of the locus of the outer pairs, and these
pieces cover.  So the Čech complex over the middle charts of such a composite is that of a cover of
an affine scheme by principal opens.

## Main definitions and results

* `CautisKamnitzer.IsCompositeRing`: the universal triple.
* `CautisKamnitzer.isCompositeRing_tensorProduct`: the tensor product over the middle.
* `CautisKamnitzer.exists_isCompositeRing_away`: the pieces of the outer locus.
* `CautisKamnitzer.span_eq_top_of_isFramedBy_iff`: they cover.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {A C C' : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [CommRing C']
  [Algebra ℂ C'] {N n N' n' N'' n'' : ℕ} {Rel₁ : ChainRelation N n N' n'}
  {Rel₂ : ChainRelation N' n' N'' n''} {S : Finset (Frame N n)} {T : Finset (Frame N' n')}
  {U : Finset (Frame N'' n'')}

/-- A relation is natural when base change keeps it. -/
def ChainRelation.IsNatural (Rel : ChainRelation N n N' n') : Prop :=
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (M : Chain A N n)
    (M' : Chain A N' n'), Rel A M M' → Rel A' (M.map f) (M'.map f)

/-- `(M, K, L)` over `C` is universal among triples related by the two relations and framed by all
frames of `S`, `T` and `U`. -/
def IsCompositeRing (Rel₁ : ChainRelation N n N' n') (Rel₂ : ChainRelation N' n' N'' n'')
    (S : Finset (Frame N n)) (T : Finset (Frame N' n')) (U : Finset (Frame N'' n''))
    (M : Chain C N n) (K : Chain C N' n') (L : Chain C N'' n'') : Prop :=
  ((∀ s ∈ S, M.IsFramedBy s) ∧ (∀ t ∈ T, K.IsFramedBy t) ∧ (∀ u ∈ U, L.IsFramedBy u)) ∧
    Rel₁ C M K ∧ Rel₂ C K L ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (M' : Chain A N n) (K' : Chain A N' n')
        (L' : Chain A N'' n''), (∀ s ∈ S, M'.IsFramedBy s) → (∀ t ∈ T, K'.IsFramedBy t) →
          (∀ u ∈ U, L'.IsFramedBy u) → Rel₁ A M' K' → Rel₂ A K' L' →
            ∃! φ : C →ₐ[ℂ] A, M.map φ.toRingHom = M' ∧ K.map φ.toRingHom = K' ∧
              L.map φ.toRingHom = L'

namespace IsCompositeRing

variable {M : Chain C N n} {K : Chain C N' n'} {L : Chain C N'' n''} {M' : Chain C' N n}
  {K' : Chain C' N' n'} {L' : Chain C' N'' n''}

/-- Two rings of triples are isomorphic. -/
theorem exists_algEquiv (hC : IsCompositeRing Rel₁ Rel₂ S T U M K L)
    (hC' : IsCompositeRing Rel₁ Rel₂ S T U M' K' L') :
    ∃ e : C ≃ₐ[ℂ] C', M.map e.toAlgHom.toRingHom = M' ∧ K.map e.toAlgHom.toRingHom = K' ∧
      L.map e.toAlgHom.toRingHom = L' := by
  obtain ⟨⟨hS, hT, hU⟩, h₁, h₂, huniv⟩ := hC
  obtain ⟨⟨hS', hT', hU'⟩, h₁', h₂', huniv'⟩ := hC'
  obtain ⟨φ, ⟨hφM, hφK, hφL⟩, -⟩ := huniv C' M' K' L' hS' hT' hU' h₁' h₂'
  obtain ⟨ψ, ⟨hψM, hψK, hψL⟩, -⟩ := huniv' C M K L hS hT hU h₁ h₂
  have hself := huniv C M K L hS hT hU h₁ h₂
  have hself' := huniv' C' M' K' L' hS' hT' hU' h₁' h₂'
  have hcomp {X Y Z : Type} [CommRing X] [Algebra ℂ X] [CommRing Y] [Algebra ℂ Y] [CommRing Z]
      [Algebra ℂ Z] {m l : ℕ} {Q : Chain X m l} {R : Chain Y m l} {Q' : Chain Z m l}
      (α : X →ₐ[ℂ] Y) (β : Y →ₐ[ℂ] Z) (hα : Q.map α.toRingHom = R)
      (hβ : R.map β.toRingHom = Q') : Q.map (β.comp α).toRingHom = Q' := by
    rw [← hβ, ← hα, map_map]
    rfl
  have hid {X : Type} [CommRing X] [Algebra ℂ X] {m l : ℕ} (Q : Chain X m l) :
      Q.map (AlgHom.id ℂ X).toRingHom = Q :=
    Q.map_id
  exact ⟨AlgEquiv.ofAlgHom φ ψ
    (hself'.unique ⟨hcomp ψ φ hψM hφM, hcomp ψ φ hψK hφK, hcomp ψ φ hψL hφL⟩
      ⟨hid M', hid K', hid L'⟩)
    (hself.unique ⟨hcomp φ ψ hφM hψM, hcomp φ ψ hφK hψK, hcomp φ ψ hφL hψL⟩
      ⟨hid M, hid K, hid L⟩), hφM, hφK, hφL⟩

end IsCompositeRing

/-- **The ring of composed loci is the tensor product over that of the middle chains.** -/
theorem isCompositeRing_tensorProduct {P B₁ B₂ : Type} [CommRing P] [Algebra ℂ P] [CommRing B₁]
    [Algebra ℂ B₁] [CommRing B₂] [Algebra ℂ B₂] [Algebra P B₁] [Algebra P B₂]
    [IsScalarTower ℂ P B₁] [IsScalarTower ℂ P B₂] (hnat₁ : Rel₁.IsNatural)
    (hnat₂ : Rel₂.IsNatural) {V : Chain P N' n'} (hV : V.IsUniversalFor T) {M : Chain B₁ N n}
    (h₁ : IsLocusRing Rel₁ S T M (V.map (algebraMap P B₁))) {L : Chain B₂ N'' n''}
    (h₂ : IsLocusRing Rel₂ T U (V.map (algebraMap P B₂)) L) :
    IsCompositeRing Rel₁ Rel₂ S T U
      (M.map (Algebra.TensorProduct.includeLeftRingHom : B₁ →+* B₁ ⊗[P] B₂))
      (V.map (algebraMap P (B₁ ⊗[P] B₂)))
      (L.map (Algebra.TensorProduct.includeRight : B₂ →ₐ[P] B₁ ⊗[P] B₂).toRingHom) := by
  let inl : B₁ →+* B₁ ⊗[P] B₂ := Algebra.TensorProduct.includeLeftRingHom
  let inr : B₂ →ₐ[P] B₁ ⊗[P] B₂ := Algebra.TensorProduct.includeRight
  have hl : inl.comp (algebraMap P B₁) = algebraMap P (B₁ ⊗[P] B₂) := rfl
  have hr : inr.toRingHom.comp (algebraMap P B₂) = algebraMap P (B₁ ⊗[P] B₂) :=
    inr.comp_algebraMap
  refine ⟨⟨fun s hs => (h₁.1 s hs).map _, fun t ht => (hV.1 t ht).map _,
    fun u hu => (h₂.2.1 u hu).map _⟩, ?_, ?_, fun A _ _ M' K' L' hS hT hU hr₁ hr₂ => ?_⟩
  · rw [← hl, ← map_map]
    exact hnat₁ _ _ inl _ _ h₁.2.2.1
  · rw [← hr, ← map_map]
    exact hnat₂ _ _ inr.toRingHom _ _ h₂.2.2.1
  obtain ⟨φ₁, ⟨hφ₁M, hφ₁K⟩, hu₁⟩ := h₁.2.2.2 A M' K' hS hT hr₁
  obtain ⟨φ₂, ⟨hφ₂K, hφ₂L⟩, hu₂⟩ := h₂.2.2.2 A K' L' hT hU hr₂
  let π : P →ₐ[ℂ] A := φ₁.comp (IsScalarTower.toAlgHom ℂ P B₁)
  have hπ : φ₂.comp (IsScalarTower.toAlgHom ℂ P B₂) = π :=
    hV.algHom_ext ((V.map_map (algebraMap P B₂) φ₂.toRingHom).symm.trans
      (hφ₂K.trans (hφ₁K.symm.trans (V.map_map (algebraMap P B₁) φ₁.toRingHom))))
  let := π.toRingHom.toAlgebra
  let ψ₁ : B₁ →ₐ[P] A := { φ₁.toRingHom with commutes' := fun _ => rfl }
  let ψ₂ : B₂ →ₐ[P] A := { φ₂.toRingHom with commutes' := fun x => DFunLike.congr_fun hπ x }
  let Φ : B₁ ⊗[P] B₂ →ₐ[P] A := Algebra.TensorProduct.productMap ψ₁ ψ₂
  have hΦl : Φ.toRingHom.comp inl = φ₁.toRingHom :=
    RingHom.ext fun x => by simp [Φ, inl, ψ₁]
  have hΦr : Φ.toRingHom.comp inr.toRingHom = φ₂.toRingHom :=
    RingHom.ext fun x => by simp [Φ, inr, ψ₂]
  let φ : B₁ ⊗[P] B₂ →ₐ[ℂ] A :=
    { Φ.toRingHom with
      commutes' := fun c => (DFunLike.congr_fun hΦl (algebraMap ℂ B₁ c)).trans (φ₁.commutes c) }
  refine ⟨φ, ⟨?_, ?_, ?_⟩, fun θ ⟨hθM, hθK, hθL⟩ => ?_⟩
  · rw [map_map]
    exact (congrArg (M.map ·) hΦl).trans hφ₁M
  · rw [← hl, ← map_map, map_map (inl)]
    exact (congrArg ((V.map (algebraMap P B₁)).map ·) hΦl).trans hφ₁K
  · rw [map_map]
    exact (congrArg (L.map ·) hΦr).trans hφ₂L
  · let inlC : B₁ →ₐ[ℂ] B₁ ⊗[P] B₂ := { inl with commutes' := fun _ => rfl }
    let inrC : B₂ →ₐ[ℂ] B₁ ⊗[P] B₂ := inr.restrictScalars ℂ
    have e₁ : θ.comp inlC = φ₁ := hu₁ _ ⟨(map_map inl θ.toRingHom M).symm.trans hθM,
      (map_map inl θ.toRingHom _).symm.trans (by rw [map_map _ inl, hl]; exact hθK)⟩
    have e₂ : θ.comp inrC = φ₂ := hu₂ _
      ⟨(map_map inr.toRingHom θ.toRingHom _).symm.trans
        (by rw [map_map _ inr.toRingHom, hr]; exact hθK),
        (map_map inr.toRingHom θ.toRingHom L).symm.trans hθL⟩
    refine AlgHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      rw [show x ⊗ₜ[P] y = (x ⊗ₜ[P] (1 : B₂)) * ((1 : B₁) ⊗ₜ[P] y) by simp, map_mul, map_mul]
      exact congrArg₂ (· * ·) ((DFunLike.congr_fun e₁ x).trans (DFunLike.congr_fun hΦl x).symm)
        ((DFunLike.congr_fun e₂ y).trans (DFunLike.congr_fun hΦr y).symm)

/-- **A determined middle chain cuts the outer locus into principal open pieces.** -/
theorem exists_isCompositeRing_away {Rel₃ : ChainRelation N n N'' n''} {W : Type} [CommRing W]
    [Algebra ℂ W] (hnat₁ : Rel₁.IsNatural) (hnat₂ : Rel₂.IsNatural)
    (hcomp : ∀ (A : Type) [CommRing A] (M : Chain A N n) (K : Chain A N' n')
      (L : Chain A N'' n''), Rel₁ A M K → Rel₂ A K L → Rel₃ A M L)
    (huniq : ∀ (A : Type) [CommRing A] (M : Chain A N n) (K K' : Chain A N' n')
      (L : Chain A N'' n''), Rel₁ A M K → Rel₂ A K L → Rel₁ A M K' → Rel₂ A K' L → K = K')
    {M : Chain W N n} {K : Chain W N' n'} {L : Chain W N'' n''}
    (hW : IsLocusRing Rel₃ S U M L) (h₁ : Rel₁ W M K) (h₂ : Rel₂ W K L) {s₀ : Frame N' n'}
    (hK : K.IsFramedBy s₀) :
    ∃ g : Frame N' n' → W,
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (θ : W →ₐ[ℂ] A) (t : Frame N' n'),
        (K.map θ.toRingHom).IsFramedBy t ↔ IsUnit (θ (g t))) ∧
      ∀ T : Finset (Frame N' n'), IsCompositeRing Rel₁ Rel₂ S T U
        (M.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
        (K.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
        (L.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨χ, hχ⟩ := exists_map_universalChain_eq hK
  have hiff (A : Type) [CommRing A] [Algebra ℂ A] (θ : W →ₐ[ℂ] A) (t : Frame N' n') :
      (K.map θ.toRingHom).IsFramedBy t ↔ IsUnit (θ (χ (frameMinor s₀ t))) := by
    rw [← hχ, map_map]
    exact isFramedBy_map_universalChain_iff s₀ t (θ.comp χ)
  refine ⟨fun t => χ (frameMinor s₀ t), hiff, fun T => ?_⟩
  let g : W := ∏ t ∈ T, χ (frameMinor s₀ t)
  let ι : W →ₐ[ℂ] Localization.Away g := IsScalarTower.toAlgHom ℂ W _
  refine ⟨⟨fun s hs => (hW.1 s hs).map _, fun t ht => ?_, fun u hu => (hW.2.1 u hu).map _⟩,
    hnat₁ _ _ _ _ _ h₁, hnat₂ _ _ _ _ _ h₂, fun A _ _ M' K' L' hS hT hU hr₁ hr₂ => ?_⟩
  · have hdvd : χ (frameMinor s₀ t) ∣ g :=
      Finset.dvd_prod_of_mem (fun t => χ (frameMinor s₀ t)) ht
    exact (hiff _ ι t).2
      (isUnit_of_dvd_unit (map_dvd ι hdvd) (IsLocalization.Away.algebraMap_isUnit g))
  obtain ⟨θ, ⟨hθM, hθL⟩, huθ⟩ := hW.2.2.2 A M' L' hS hU (hcomp A M' K' L' hr₁ hr₂)
  have hθK : K.map θ.toRingHom = K' :=
    huniq A M' _ _ L' (hθM ▸ hnat₁ _ _ _ _ _ h₁) (hθL ▸ hnat₂ _ _ _ _ _ h₂) hr₁ hr₂
  have hu : IsUnit (θ g) := by
    rw [map_prod, IsUnit.prod_iff]
    exact fun t ht => (hiff A θ t).1 (hθK.symm ▸ hT t ht)
  let ψ : Localization.Away g →ₐ[ℂ] A := IsLocalization.Away.liftAlgHom g (f := θ) hu
  have hψ : ψ.comp ι = θ := AlgHom.ext fun x => IsLocalization.Away.lift_eq _ hu x
  have hlift (ω : Localization.Away g →ₐ[ℂ] A) {m k : ℕ} (Q : Chain W m k) :
      (Q.map (algebraMap W (Localization.Away g))).map ω.toRingHom =
        Q.map (ω.comp ι).toRingHom :=
    Q.map_map _ _
  refine ⟨ψ, ⟨by rw [hlift, hψ, hθM], by rw [hlift, hψ, hθK], by rw [hlift, hψ, hθL]⟩,
    fun ω ⟨hωM, _, hωL⟩ => IsLocalization.algHom_ext (Submonoid.powers g) ?_⟩
  exact (huθ _ ⟨(hlift ω M).symm.trans hωM, (hlift ω L).symm.trans hωL⟩).trans hψ.symm

/-- The pieces cut out by stack charts cover. -/
theorem span_eq_top_of_isFramedBy_iff {W : Type} [CommRing W] [Algebra ℂ W] {m : ℕ} (hm : m ≤ N)
    (K : Chain W N m) {g : Frame N m → W}
    (hg : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (θ : W →ₐ[ℂ] A) (t : Frame N m),
      (K.map θ.toRingHom).IsFramedBy t ↔ IsUnit (θ (g t)))
    {Ts : Set (Frame N m)} (hTs : ∀ w : ℕ → Fin 2, stackFrame w hm ∈ Ts) :
    Ideal.span (g '' Ts) = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨w, hw⟩ := exists_word_of_isLocalRing hm (K.map (algebraMap W (Localization.AtPrime p)))
  have hu := (hg _ (IsScalarTower.toAlgHom ℂ W (Localization.AtPrime p)) (stackFrame w hm)).1 hw
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p _).1 hu
    (hle (Ideal.subset_span ⟨_, hTs w, rfl⟩))

end CautisKamnitzer
