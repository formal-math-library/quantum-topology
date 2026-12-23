/-
Cones of chain maps without endomorphisms other than the multiples of the identity.
-/
import Canon.Lemmas.BarNatan.Cone

/-!
# Rigid cones

A cochain complex is called rigid here when its chain endomorphisms are the integer multiples
of the identity.  The cone of a chain map `φ : P ⟶ Q` between rigid complexes is rigid as soon
as no nonzero morphism connects `Q.X p` and `P.X (p + 1)`, in either direction, and no nonzero
multiple of `φ` vanishes (`CochainComplex.mappingCone.exists_eq_zsmul_id_of_rigid`): a chain
endomorphism of the cone is then diagonal, its two diagonal blocks are chain endomorphisms of
`P` and of `Q`, hence multiples `a` and `b` of the identities, and they are intertwined by `φ`,
so that `(a - b) • φ = 0`.  Rigidity passes to the shifts of a complex
(`CochainComplex.exists_eq_zsmul_id_shift`), and the property that every chain endomorphism is
homotopic to a multiple of the identity passes to homotopy equivalent complexes
(`CochainComplex.exists_homotopy_zsmul_id_of_homotopyEquiv`).
-/

open CategoryTheory

namespace CochainComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace mappingCone

variable [Limits.HasBinaryBiproducts C]

/-- **The cone of a chain map between rigid complexes is rigid.**  Let `φ : P ⟶ Q` be a chain
map such that every morphism between `Q.X p` and `P.X (p + 1)`, in either direction, is zero,
every chain endomorphism of `P` and of `Q` is an integer multiple of the identity, and no
nonzero integer multiple of `φ` is zero.  Then every chain endomorphism of the cone of `φ` is
an integer multiple of the identity. -/
theorem exists_eq_zsmul_id_of_rigid {P Q : CochainComplex C ℤ} (φ : P ⟶ Q)
    (h₁ : ∀ p q : ℤ, p + 1 = q → ∀ f : Q.X p ⟶ P.X q, f = 0)
    (h₂ : ∀ p q : ℤ, p + 1 = q → ∀ f : P.X q ⟶ Q.X p, f = 0)
    (hP : ∀ a : P ⟶ P, ∃ n : ℤ, a = n • 𝟙 P) (hQ : ∀ b : Q ⟶ Q, ∃ n : ℤ, b = n • 𝟙 Q)
    (hφ : ∀ n : ℤ, n • φ = 0 → n = 0) (E : mappingCone φ ⟶ mappingCone φ) :
    ∃ n : ℤ, E = n • 𝟙 (mappingCone φ) := by
  -- the off-diagonal blocks of `E` vanish
  have hc₁ : ∀ (p q : ℤ) (hpq : p + 1 = q),
      (inr φ).f p ≫ E.f p ≫ (fst φ).1.v p q hpq = 0 := fun p q hpq => h₁ p q hpq _
  have hc₂ : ∀ (p q : ℤ) (hpq : p + 1 = q),
      (inl φ).v q p (by omega) ≫ E.f p ≫ (snd φ).v p p (add_zero p) = 0 :=
    fun p q hpq => h₂ p q hpq _
  -- the diagonal blocks are chain maps
  have ha : ∀ (p q r : ℤ) (hpq : p + 1 = q) (hqr : q + 1 = r),
      ((inl φ).v q p (by omega) ≫ E.f p ≫ (fst φ).1.v p q hpq) ≫ P.d q r =
        P.d q r ≫ (inl φ).v r q (by omega) ≫ E.f q ≫ (fst φ).1.v q r hqr := by
    intro p q r hpq hqr
    have e₁ : (fst φ).1.v p q hpq ≫ P.d q r =
        -((mappingCone φ).d p q ≫ (fst φ).1.v q r hqr) := by
      rw [d_fst_v φ p q r hpq hqr, neg_neg]
    have e₂ := inl_v_d φ q p r (by omega) (by omega)
    have e₃ := E.comm p q
    simp only [Category.assoc, e₁, Preadditive.comp_neg]
    rw [reassoc_of% e₃, reassoc_of% e₂]
    simp only [Preadditive.sub_comp, Category.assoc, hc₁ q r hqr, Limits.comp_zero, zero_sub,
      neg_neg]
  have hb : ∀ (p q : ℤ) (hpq : p + 1 = q),
      ((inr φ).f p ≫ E.f p ≫ (snd φ).v p p (add_zero p)) ≫ Q.d p q =
        Q.d p q ≫ (inr φ).f q ≫ E.f q ≫ (snd φ).v q q (add_zero q) := by
    intro p q hpq
    have e₁ : (snd φ).v p p (add_zero p) ≫ Q.d p q =
        (mappingCone φ).d p q ≫ (snd φ).v q q (add_zero q) - (fst φ).1.v p q hpq ≫ φ.f q := by
      rw [d_snd_v φ p q hpq, add_sub_cancel_left]
    have e₃ := E.comm p q
    simp only [Category.assoc, e₁, Preadditive.comp_sub]
    rw [reassoc_of% e₃, inr_f_d_assoc, reassoc_of% (hc₁ p q hpq), Limits.zero_comp, sub_zero]
  have hab : ∀ (p q : ℤ) (hpq : p + 1 = q),
      ((inl φ).v q p (by omega) ≫ E.f p ≫ (fst φ).1.v p q hpq) ≫ φ.f q =
        φ.f q ≫ (inr φ).f q ≫ E.f q ≫ (snd φ).v q q (add_zero q) := by
    intro p q hpq
    have e₁ : (fst φ).1.v p q hpq ≫ φ.f q =
        (mappingCone φ).d p q ≫ (snd φ).v q q (add_zero q) -
          (snd φ).v p p (add_zero p) ≫ Q.d p q := by
      rw [d_snd_v φ p q hpq, add_sub_cancel_right]
    have e₂ := inl_v_d φ q p (q + 1) (by omega) (by omega)
    have e₃ := E.comm p q
    simp only [Category.assoc, e₁, Preadditive.comp_sub]
    rw [reassoc_of% e₃, reassoc_of% e₂, reassoc_of% (hc₂ p q hpq), Limits.zero_comp, sub_zero]
    simp only [Preadditive.sub_comp, Category.assoc, hc₂ q (q + 1) rfl, Limits.comp_zero,
      sub_zero]
  -- the index of the source of the upper diagonal block is determined by that of its target
  have hα : ∀ (p p' q : ℤ) (hpq : p + 1 = q) (hpq' : p' + 1 = q),
      (inl φ).v q p (by omega) ≫ E.f p ≫ (fst φ).1.v p q hpq =
        (inl φ).v q p' (by omega) ≫ E.f p' ≫ (fst φ).1.v p' q hpq' := by
    intro p p' q hpq hpq'
    obtain rfl : p = p' := by omega
    rfl
  -- the diagonal blocks as chain endomorphisms of `P` and `Q`
  let a : P ⟶ P :=
    { f := fun q =>
        (inl φ).v q (q - 1) (by omega) ≫ E.f (q - 1) ≫ (fst φ).1.v (q - 1) q (by omega)
      comm' := fun q r hqr => by
        rw [ha (q - 1) q r (by omega) hqr, hα q (r - 1) r hqr (by omega)] }
  let b : Q ⟶ Q :=
    { f := fun p => (inr φ).f p ≫ E.f p ≫ (snd φ).v p p (add_zero p)
      comm' := fun p q hpq => hb p q hpq }
  obtain ⟨n, hn⟩ := hP a
  obtain ⟨m, hm⟩ := hQ b
  have hn' : ∀ (p q : ℤ) (hpq : p + 1 = q),
      (inl φ).v q p (by omega) ≫ E.f p ≫ (fst φ).1.v p q hpq = n • 𝟙 (P.X q) := by
    intro p q hpq
    have h := congrArg (fun g : P ⟶ P => g.f q) hn
    simp only [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f] at h
    rw [← h]
    exact hα p (q - 1) q hpq (by omega)
  have hm' : ∀ p : ℤ,
      (inr φ).f p ≫ E.f p ≫ (snd φ).v p p (add_zero p) = m • 𝟙 (Q.X p) := by
    intro p
    have h := congrArg (fun g : Q ⟶ Q => g.f p) hm
    simpa only [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f] using h
  -- the two multiples agree, because `φ` intertwines them
  have hnm : n = m := by
    have h : (n - m) • φ = 0 := by
      ext q
      have h' := hab (q - 1) q (by omega)
      rw [hn' (q - 1) q (by omega), hm' q, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.id_comp, Category.comp_id] at h'
      rw [HomologicalComplex.zsmul_f_apply, sub_smul, h', sub_self, HomologicalComplex.zero_f]
    exact sub_eq_zero.1 (hφ _ h)
  subst hnm
  refine ⟨n, ?_⟩
  ext p
  rw [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  apply ext_from φ (p + 1) p rfl
  · apply ext_to φ p (p + 1) rfl
    · rw [Category.assoc, hn' p (p + 1) rfl, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, inl_v_fst_v]
    · rw [Category.assoc, hc₂ p (p + 1) rfl, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, inl_v_snd_v, smul_zero]
  · apply ext_to φ p (p + 1) rfl
    · rw [Category.assoc, hc₁ p (p + 1) rfl, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, inr_f_fst_v, smul_zero]
    · rw [Category.assoc, hm' p, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, inr_f_snd_v]

end mappingCone

/-- If every chain endomorphism of a cochain complex is an integer multiple of the identity,
the same holds for its shifts. -/
theorem exists_eq_zsmul_id_shift {M : CochainComplex C ℤ}
    (hM : ∀ E : M ⟶ M, ∃ n : ℤ, E = n • 𝟙 M) (k : ℤ) (E : M⟦k⟧ ⟶ M⟦k⟧) :
    ∃ n : ℤ, E = n • 𝟙 (M⟦k⟧) := by
  obtain ⟨E', rfl⟩ := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) k).map_surjective E
  obtain ⟨n, rfl⟩ := hM E'
  exact ⟨n, by rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]⟩

/-- If every chain endomorphism of a cochain complex `M` is homotopic to an integer multiple
of the identity, the same holds for every complex homotopy equivalent to `M`. -/
theorem exists_homotopy_zsmul_id_of_homotopyEquiv {K M : CochainComplex C ℤ}
    (e : HomotopyEquiv K M) (hM : ∀ E : M ⟶ M, ∃ n : ℤ, Nonempty (Homotopy E (n • 𝟙 M)))
    (φ : K ⟶ K) : ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 K)) := by
  obtain ⟨n, ⟨h⟩⟩ := hM (e.inv ≫ φ ≫ e.hom)
  refine ⟨n, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  have h₁ := HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId
  have h₂ := HomotopyCategory.eq_of_homotopy _ _ h
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h₁
  rw [Functor.map_comp, Functor.map_comp, Functor.map_zsmul, CategoryTheory.Functor.map_id] at h₂
  calc (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ
      = ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.hom ≫
          (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.inv) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ ≫
          (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.hom ≫
            (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.inv := by
        rw [h₁, Category.id_comp, Category.comp_id]
    _ = (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.hom ≫
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.inv ≫
            (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ ≫
              (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.hom) ≫
            (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.inv := by
        simp only [Category.assoc]
    _ = (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (n • 𝟙 K) := by
        rw [h₂, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, h₁,
          Functor.map_zsmul, CategoryTheory.Functor.map_id]

end CochainComplex
