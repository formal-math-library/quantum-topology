import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.ImageMapConstant
import Canon.Lemmas.GeometricCanonicalBasis.InducedConstant
import Canon.Lemmas.GeometricCanonicalBasis.InductionUnit
import Canon.Lemmas.GeometricCanonicalBasis.NormalCurve
import Canon.Lemmas.GeometricCanonicalBasis.SimpleLocal

/-!
# Tests for Lusztig's induction

Lusztig's induction is compatible with isomorphisms, shifts and direct sums. The constant sheaf on
the representations on zero is a unit on both sides, also for the constant sheaf of the origin. The
lowest degree of the complex that the constant sheaves induce determines the shift. We compute this
complex if `T` and `W` are lines at one vertex without loops, which gives the cohomology of a
projective line, and if `T` and `W` live at different vertices: the constant sheaf of the space of
representations, with a shift, if the arrows go from `T` to `W`, and the constant sheaf of the
origin if they go from `W` to `T`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.InductionSanity

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  {t w : I → ℕ} {ℓ : ℕ} [Fact ℓ.Prime]

section Laws

variable {A A' : AdicComplex ℓ (repSpace out inn k t)} {B B' : AdicComplex ℓ (repSpace out inn k w)}
  {C C' : AdicComplex ℓ (repSpace out inn k (t + w))}

/-- Lusztig's induction depends only on the isomorphism classes of the complexes and commutes with
shifts of both factors. -/
theorem isInduced_shift (h : A.IsInduced B C) {m n : ℤ} (e : A' ≅ A⟦m⟧) (f : B' ≅ B⟦n⟧)
    (g : C' ≅ C⟦m + n⟧) : A'.IsInduced B' C' :=
  ((h.shift_left m).shift_right n).of_iso e.symm f.symm
    (((shiftFunctorAdd _ m n).app C).symm ≪≫ g.symm)

/-- Lusztig's induction commutes with direct sums in the first factor. -/
theorem isInduced_biprod (h : A.IsInduced B C) (h' : A'.IsInduced B C') :
    AdicComplex.IsInduced (A ⊞ A') B (C ⊞ C') :=
  h.biprod_left h'

/-- If `T` and `W` live at different vertices, the induced complex is unique up to isomorphism. -/
theorem nonempty_iso_of_isInduced (h₀ : ∀ i, t i = 0 ∨ w i = 0) (h : A.IsInduced B C)
    (h' : A.IsInduced B C') : Nonempty (C ≅ C') := by
  obtain ⟨s, hs⟩ := exists_comp_imageMap_eq_id out inn k h₀
  obtain ⟨M, -, hM, ⟨e⟩⟩ := h
  obtain ⟨M', -, hM', ⟨e'⟩⟩ := h'
  obtain ⟨i⟩ := hM.nonempty_iso hM' (.refl _) (.refl _)
  obtain ⟨j⟩ := nonempty_iso_of_section hs i
  obtain ⟨j'⟩ := nonempty_iso_of_section hs (.refl ((AdicComplex.pullback ℓ _).obj M'))
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso
    ((AdicComplex.pushforward ℓ _).mapIso (j ≪≫ j'.symm)) ≪≫ e'.symm⟩

/-- If `T` and `W` live at different vertices and no arrow goes from `W` to `T`, the induced complex
is semisimple. -/
theorem shiftSums_of_isInduced (h₀ : ∀ i, t i = 0 ∨ w i = 0)
    (h₁ : ∀ h, w (out h) = 0 ∨ t (inn h) = 0) (h : A.IsInduced B C) :
    shiftSums AdicComplex.IsSimplePerverse C := by
  obtain ⟨M, ⟨m, L, n, hL, ⟨i⟩⟩, -, ⟨e⟩⟩ := h
  have := isIso_flagMap_of_forall out inn k h₀ h₁
  let F := AdicComplex.pushforward ℓ (flagMap out inn k (t + w) ![t, w])
  have h₂ : shiftSums AdicComplex.IsSimplePerverse (F.obj M) :=
    ⟨m, fun r => F.obj (L r), n, fun r => isSimplePerverse_pushforward _ (hL r),
      ⟨F.mapIso i ≪≫ F.mapBiproduct _ ≪≫
        biproduct.mapIso fun r => (F.commShiftIso (n r)).app (L r)⟩⟩
  exact (shiftSums _).prop_of_iso e.symm ((shiftSums _).le_shift _ _ h₂)

end Laws

section Unit

/-- If `W` is zero, a constructible complex `A` and the constant sheaf induce nothing but `A`. -/
theorem nonempty_iso_of_isInduced_right {A C : AdicComplex ℓ (repSpace out inn k t)}
    (hA : A.IsConstructible) (h : AdicComplex.IsInduced (w := 0) A (.constant ℓ _) C) :
    Nonempty (C ≅ A) :=
  h.nonempty_iso_of_right hA

/-- If `T` is zero, the constant sheaf and a constructible complex `B` induce nothing but `B`. -/
theorem nonempty_iso_of_isInduced_left {B : AdicComplex ℓ (repSpace out inn k w)}
    (hB : B.IsConstructible) {C : AdicComplex ℓ (repSpace out inn k (0 + w))}
    (h : AdicComplex.IsInduced (t := 0) (.constant ℓ _) B C) : Nonempty (C ≅
      (AdicComplex.pullback ℓ (eqToHom (congrArg (repSpace out inn k) (zero_add w)))).obj B) :=
  h.nonempty_iso_of_left hB

/-- If `W` is zero, the constant sheaf `A` of the origin and the constant sheaf induce `A` and
nothing else. -/
theorem isInduced_origin_iff [IsAlgClosed k] {A C : AdicComplex ℓ (repSpace out inn k t)}
    (e : A ≅ (AdicComplex.pushforward ℓ (AffineSpace.homOfVector (𝟙 (Spec (.of k))) 0)).obj
      (.constant ℓ _)) :
    AdicComplex.IsInduced (w := 0) A (.constant ℓ _) C ↔ Nonempty (C ≅ A) := by
  have := isNoetherian_repSpace out inn k (d := t)
  have h := isSimplePerverse_pushforward_of_comp_eq_id (ℓ := ℓ)
    (zeroSection_comp (out := out) (inn := inn) (k := k) (d := t))
  exact ⟨fun h' => h'.nonempty_iso_of_right
    (isSimplePerverse_of_iso e.symm h).isPerverse.isConstructible,
      fun ⟨f⟩ => isInduced_zeroSection.of_iso e.symm (.refl _) (e.symm ≪≫ f.symm)⟩

end Unit

/-- If `T` and `W` live at different vertices, the constant sheaves induce nothing but the direct
image of the constant sheaf, shifted by the number of matrix entries of the arrows from `T` to
`W`. -/
theorem nonempty_iso_of_isInduced_constant (h₀ : ∀ i, t i = 0 ∨ w i = 0)
    {C : AdicComplex ℓ (repSpace out inn k (t + w))}
    (h : AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C) :
    Nonempty (C ≅ ((AdicComplex.pushforward ℓ (flagMap out inn k (t + w) ![t, w])).obj
      (.constant ℓ _))⟦((∑ᶠ h, t (out h) * w (inn h) : ℕ) : ℤ)⟧) := by
  obtain ⟨M, -, hM, ⟨e⟩⟩ := h
  obtain ⟨s, hs⟩ := exists_comp_imageMap_eq_id out inn k h₀
  obtain ⟨e₁⟩ := hM.nonempty_iso AdicComplex.isTensorProduct_constant
    (AdicComplex.pullbackConstantIso ℓ _) (AdicComplex.pullbackConstantIso ℓ _)
  obtain ⟨e₂⟩ := nonempty_iso_of_section hs e₁
  have h₁ : inductionShift out inn t w = ∑ᶠ h, t (out h) * w (inn h) := by
    rw [inductionShift_eq, finsum_eq_zero_of_forall_eq_zero, zero_add]
    exact fun i => mul_eq_zero.2 (h₀ i)
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso ((AdicComplex.pushforward ℓ _).mapIso
    (e₂ ≪≫ AdicComplex.pullbackConstantIso ℓ s)) ≪≫ eqToIso (by rw [h₁])⟩

/-- If moreover no arrow goes from `W` to `T`, the constant sheaves induce nothing but the constant
sheaf on the space of representations on `V`, shifted by the number of matrix entries of the arrows
from `T` to `W`. -/
theorem nonempty_iso_constant_of_isInduced (h₀ : ∀ i, t i = 0 ∨ w i = 0)
    (h₁ : ∀ h, w (out h) = 0 ∨ t (inn h) = 0) {C : AdicComplex ℓ (repSpace out inn k (t + w))}
    (h : AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C) :
    Nonempty (C ≅ (AdicComplex.constant ℓ _)⟦((∑ᶠ h, t (out h) * w (inn h) : ℕ) : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_iso_of_isInduced_constant h₀ h
  have := isIso_flagMap_of_forall out inn k h₀ h₁
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso (AdicComplex.pushforwardConstantIso _)⟩

/-- If all arrows go from `W` to `T`, the constant sheaves induce the constant sheaf of the origin,
without a shift, and nothing else. -/
theorem isInduced_constant_iff [IsAlgClosed k] (h₀ : ∀ i, t i = 0 ∨ w i = 0)
    (h₁ : ∀ h, t (out h) = 0 ∧ w (inn h) = 0) {C : AdicComplex ℓ (repSpace out inn k (t + w))} :
    AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C ↔
      Nonempty (C ≅ (AdicComplex.pushforward ℓ (AffineSpace.homOfVector (𝟙 (Spec (.of k))) 0)).obj
        (.constant ℓ _)) := by
  have h₂ : ∑ᶠ h, t (out h) * w (inn h) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun h => by rw [(h₁ h).1, zero_mul]
  obtain ⟨e, he⟩ := exists_iso_flagScheme_of_forall out inn k h₀ h₁
  obtain ⟨i⟩ := nonempty_pushforward_constant_iso (ℓ := ℓ) e he
  refine ⟨fun h => ?_, fun ⟨e'⟩ => ⟨.constant ℓ _, le_shiftSums _ _
    (isSimplePerverse_constant_of_iso e), isTensorProduct_pullback_constant _ _ _, ?_⟩⟩
  · obtain ⟨e'⟩ := nonempty_iso_of_isInduced_constant h₀ h
    exact ⟨e' ≪≫ eqToIso (by rw [h₂]; rfl) ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫ i⟩
  · have h₃ : inductionShift out inn t w = 0 := by
      rw [inductionShift_eq, h₂, finsum_eq_zero_of_forall_eq_zero fun i => mul_eq_zero.2 (h₀ i)]
    exact ⟨e' ≪≫ i.symm ≪≫ ((shiftFunctorZero _ ℤ).app _).symm ≪≫ eqToIso (by rw [h₃]; rfl)⟩

section Shift

variable [Infinite k] {C : AdicComplex ℓ (repSpace out inn k (t + w))}

/-- The constant sheaves induce nothing but the direct image of the constant sheaf of the variety of
the representations on `V` with a stable subspace, shifted by
`∑ t_i w_i + ∑ t_(out h) w_(inn h)`. -/
theorem nonempty_iso_pushforward_of_isInduced_constant
    (h : AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C) :
    Nonempty (C ≅ ((AdicComplex.pushforward ℓ (flagMap out inn k (t + w) ![t, w])).obj
      (.constant ℓ _))⟦((∑ᶠ i, t i * w i + ∑ᶠ h, t (out h) * w (inn h) : ℕ) : ℤ)⟧) := by
  obtain ⟨M, -, hM, ⟨e⟩⟩ := h
  obtain ⟨e₁⟩ := hM.nonempty_iso AdicComplex.isTensorProduct_constant
    (AdicComplex.pullbackConstantIso ℓ _) (AdicComplex.pullbackConstantIso ℓ _)
  obtain ⟨e₂⟩ := nonempty_iso_constant_of_pullback_imageMap e₁
  exact ⟨e ≪≫ (shiftFunctor _ _).mapIso ((AdicComplex.pushforward ℓ _).mapIso e₂) ≪≫
    eqToIso (by rw [inductionShift_eq])⟩

/-- The complex that the constant sheaves induce has cohomology in the degree
`-(∑ t_i w_i + ∑ t_(out h) w_(inn h))` and none below it. -/
theorem isGE_iff_of_isInduced_constant
    (h : AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C) (n : ℤ) :
    C.IsGE n ↔ n ≤ -(∑ᶠ i, t i * w i + ∑ᶠ h, t (out h) * w (inn h) : ℕ) := by
  have := irreducibleSpace_flagScheme out inn k (d := t + w) (ν := ![t, w])
    fun i => Fin.sum_univ_two _
  obtain ⟨e⟩ := nonempty_iso_pushforward_of_isInduced_constant h
  rw [← isGE_pushforward_constant_iff (ℓ := ℓ) (flagMap out inn k (t + w) ![t, w])]
  exact ⟨fun _ => DerivedCategory.Plus.TStructure.t.isGE_of_iso e n,
    fun _ => DerivedCategory.Plus.TStructure.t.isGE_of_iso e.symm n⟩

/-- For the graph with one vertex and no arrow, let `T` and `W` be lines. Then the constant sheaves
induce the cohomology of the projective line of the lines in `V`, shifted by one, and nothing
else. -/
theorem isInduced_constant_vertex_iff {k : Type} [Field k] [Infinite k] {C : AdicComplex ℓ
    (repSpace (fun h : Empty => (h.elim : Unit)) (fun h => h.elim) k (1 + 1))} :
    AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C ↔
      Nonempty (C ≅ ((AdicComplex.pushforward ℓ (flagMap _ _ k (1 + 1) ![1, 1])).obj
        (.constant ℓ _))⟦(1 : ℤ)⟧) := by
  let o (h : Empty) : Unit := h.elim
  have h₁ : ∑ᶠ i, (1 : Unit → ℕ) i * (1 : Unit → ℕ) i +
      ∑ᶠ h, (1 : Unit → ℕ) (o h) * (1 : Unit → ℕ) (o h) = 1 := by
    rw [finsum_unique, finsum_of_isEmpty]
    rfl
  have h₂ : inductionShift o o 1 1 = 1 := by rw [inductionShift_eq, h₁]
  refine ⟨fun h => ?_, fun ⟨e⟩ => ⟨.constant ℓ _, ?_, isTensorProduct_pullback_constant _ _ _,
    ⟨e ≪≫ eqToIso (by rw [h₂]; rfl)⟩⟩⟩
  · obtain ⟨e⟩ := nonempty_iso_pushforward_of_isInduced_constant h
    rw [h₁] at e
    exact ⟨e⟩
  · have h₃ : Nat.card (ChartIndex o o ![1, 1]) = 1 := by
      rw [card_chartIndex]
      simp
    exact (shiftSums _).prop_of_iso
      ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).app _)
      ((shiftSums _).le_shift (-1) _ (le_shiftSums _ _
        (isSimplePerverse_constant_flagScheme (fun i => Fin.sum_univ_two _) h₃)))

end Shift

section Arrow

variable {k : Type} [Field k] {C : AdicComplex ℓ
  (repSpace (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) k (![1, 0] + ![0, 1]))}

/-- For the graph with the vertices `0` and `1` and one arrow from `0` to `1`, let `T` be the line
at the vertex `0` and `W` the line at the vertex `1`. Then the constant sheaves induce the constant
sheaf of the affine line, placed in degree `-1`, and nothing else. -/
theorem isInduced_constant_arrow_iff : AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C ↔
    Nonempty (C ≅ (AdicComplex.constant ℓ _)⟦(1 : ℤ)⟧) := by
  have h₀ (i : Fin 2) : (![1, 0] : Fin 2 → ℕ) i = 0 ∨ (![0, 1] : Fin 2 → ℕ) i = 0 := by
    fin_cases i
    exacts [.inr rfl, .inl rfl]
  have h₁ : ∑ᶠ _ : Unit, (![1, 0] : Fin 2 → ℕ) 0 * (![0, 1] : Fin 2 → ℕ) 1 = 1 := by
    rw [finsum_unique]
    rfl
  refine ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨e⟩ := nonempty_iso_constant_of_isInduced h₀ (fun _ => .inl rfl) h
    rw [h₁] at e
    exact ⟨e⟩
  · let f := flagMap (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) k (![1, 0] + ![0, 1])
      ![![1, 0], ![0, 1]]
    have : IsIso f := isIso_flagMap_of_forall _ _ k h₀ fun _ => .inl rfl
    let J : Unique (Σ _ : Unit, Fin 1 × Fin 1) :=
      { default := ⟨(), 0, 0⟩
        uniq := fun ⟨_, a, b⟩ => by rw [Subsingleton.elim a 0, Subsingleton.elim b 0] }
    have h₂ := isSimplePerverse_pushforward (inv f)
      (isSimplePerverse_constant_line (ℓ := ℓ) (Σ _ : Unit, Fin 1 × Fin 1) k)
    have i := (shiftFunctor _ (-1)).mapIso (((AdicComplex.pushforward ℓ (inv f)).commShiftIso
      (1 : ℤ)).app (.constant ℓ _) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
        (AdicComplex.pushforwardConstantIso (inv f))) ≪≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).app _
    have h₃ : inductionShift (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) ![1, 0] ![0, 1] = 1 := by
      rw [inductionShift_eq, h₁, finsum_eq_zero_of_forall_eq_zero fun i => mul_eq_zero.2 (h₀ i)]
    exact ⟨.constant ℓ _, (shiftSums _).prop_of_iso i ((shiftSums _).le_shift (-1) _
      (le_shiftSums _ _ h₂)), isTensorProduct_pullback_constant _ _ _,
        ⟨e ≪≫ (shiftFunctor _ _).mapIso (AdicComplex.pushforwardConstantIso f).symm ≪≫
          eqToIso (by rw [h₃]; rfl)⟩⟩

/-- For the same graph, the constant sheaves do not induce the constant sheaf in degree `0`. -/
theorem not_isInduced_constant_arrow (e : C ≅ .constant ℓ _) :
    ¬ AdicComplex.IsInduced (.constant ℓ _) (.constant ℓ _) C := by
  intro h
  obtain ⟨e'⟩ := isInduced_constant_arrow_iff.1 h
  have : Nonempty (repSpace (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) k (![1, 0] + ![0, 1])) :=
    ⟨AffineSpace.homOfVector (𝟙 (Spec (.of k))) 0 (default : PrimeSpectrum k)⟩
  exact one_ne_zero (eq_zero_of_constant_iso_shift (e.symm ≪≫ e'))

end Arrow

end ComparisonTheorems.GeometricCanonicalBasis.InductionSanity
