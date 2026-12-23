import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Gluing of coherent maps of spectra

A levelwise pushout of spectra is sent to a pullback by the spaces of coherent maps. If two
subspectra cover a spectrum up to weak equivalences at every level, the restrictions to them
therefore identify, up to weak equivalence, the space of maps into a spectrum with Kan levels with
the fibre product over their intersection.

## Main statements

* `CobordismProgram.CoherentSpectrumMap.exists_glue`
* `CobordismProgram.coherentMapsSpace.isPullback_restriction`
* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_pair`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat Limits
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram

variable {E E₀ E₁ E₂ F : SSet.Spectrum.{u}} {i₁ : E₀ ⟶ E₁} {i₂ : E₀ ⟶ E₂} {j₁ : E₁ ⟶ E}
  {j₂ : E₂ ⟶ E} {K : SSet.{u}}

namespace CoherentSpectrumMap

variable (hsq : ∀ n, IsPushout (i₁.app n) (i₂.app n) (j₁.app n) (j₂.app n))

include hsq in
/-- A simplex of a levelwise pushout comes from one of the two spectra. -/
theorem eq_or_eq_of_isPushout (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k) :
    (∃ y, (j₁.app n).app k y = x) ∨ ∃ y, (j₂.app n).app k y = x :=
  Types.eq_or_eq_of_isPushout ((hsq n).app k) x

include hsq in
/-- Families on a levelwise pushout are equal when their restrictions are. -/
theorem ext_source {c c' : CoherentSpectrumMap E F K} (h₁ : source j₁ c = source j₁ c')
    (h₂ : source j₂ c = source j₂ c') : c = c' := by
  refine ext_apply (fun n k x κ => ?_) fun n k x κ e h => ?_
  · rcases eq_or_eq_of_isPushout hsq n k x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun f : CoherentSpectrumMap E₁ F K => (f.app n).app k (y, κ)) h₁
    · exact congrArg (fun f : CoherentSpectrumMap E₂ F K => (f.app n).app k (y, κ)) h₂
  · rcases eq_or_eq_of_isPushout hsq n k x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun f : CoherentSpectrumMap E₁ F K =>
        (f.homotopy n).app k (((y, κ), e), h)) h₁
    · exact congrArg (fun f : CoherentSpectrumMap E₂ F K =>
        (f.homotopy n).app k (((y, κ), e), h)) h₂

include hsq in
/-- **Families that agree on the intersection glue** over a levelwise pushout. -/
theorem exists_glue (a : CoherentSpectrumMap E₁ F K) (b : CoherentSpectrumMap E₂ F K)
    (hab : source i₁ a = source i₂ b) :
    ∃ c : CoherentSpectrumMap E F K, source j₁ c = a ∧ source j₂ c = b := by
  have sqK := fun n => (hsq n).map (tensorRight K)
  have sqH := fun n => ((sqK n).map (tensorRight Δ[1])).map (tensorRight Δ[1])
  let f : ∀ n, E.X n ⊗ K ⟶ F.X n := fun n => (sqK n).desc (a.app n) (b.app n)
    (congrArg (fun c : CoherentSpectrumMap E₀ F K => c.app n) hab)
  let g : ∀ n, ((E.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1) := fun n =>
    (sqH n).desc (a.homotopy n) (b.homotopy n)
      (congrArg (fun c : CoherentSpectrumMap E₀ F K => c.homotopy n) hab)
  have f₁ : ∀ n k y κ, (f n).app k ((j₁.app n).app k y, κ) = (a.app n).app k (y, κ) :=
    fun n k y κ => congrArg (fun t : E₁.X n ⊗ K ⟶ F.X n => t.app k (y, κ))
      (show j₁.app n ▷ K ≫ f n = a.app n from (sqK n).inl_desc _ _ _)
  have f₂ : ∀ n k y κ, (f n).app k ((j₂.app n).app k y, κ) = (b.app n).app k (y, κ) :=
    fun n k y κ => congrArg (fun t : E₂.X n ⊗ K ⟶ F.X n => t.app k (y, κ))
      (show j₂.app n ▷ K ≫ f n = b.app n from (sqK n).inr_desc _ _ _)
  have g₁ : ∀ n k y κ e h, (g n).app k ((((j₁.app n).app k y, κ), e), h) =
      (a.homotopy n).app k (((y, κ), e), h) :=
    fun n k y κ e h => congrArg
      (fun t : ((E₁.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1) => t.app k (((y, κ), e), h))
      (show j₁.app n ▷ K ▷ Δ[1] ▷ Δ[1] ≫ g n = a.homotopy n from (sqH n).inl_desc _ _ _)
  have g₂ : ∀ n k y κ e h, (g n).app k ((((j₂.app n).app k y, κ), e), h) =
      (b.homotopy n).app k (((y, κ), e), h) :=
    fun n k y κ e h => congrArg
      (fun t : ((E₂.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1) => t.app k (((y, κ), e), h))
      (show j₂.app n ▷ K ▷ Δ[1] ▷ Δ[1] ≫ g n = b.homotopy n from (sqH n).inr_desc _ _ _)
  refine ⟨ofApply f g (fun n k κ => ?_) (fun n k x κ e => ?_) (fun n k x κ e => ?_)
      (fun n k κ e h => ?_) (fun n k x κ e h he => ?_),
    ext_apply (fun n k y κ => f₁ n k y κ) fun n k y κ e h => g₁ n k y κ e h,
    ext_apply (fun n k y κ => f₂ n k y κ) fun n k y κ e h => g₂ n k y κ e h⟩
  · rw [← hom_base_apply j₁, f₁, app_base_apply]
  · rcases eq_or_eq_of_isPushout hsq n k x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [g₁, homotopy_zero_apply, ← hom_σ_apply, f₁]
    · rw [g₂, homotopy_zero_apply, ← hom_σ_apply, f₂]
  · rcases eq_or_eq_of_isPushout hsq n k x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [g₁, homotopy_one_apply, f₁]
    · rw [g₂, homotopy_one_apply, f₂]
  · rw [← hom_base_apply j₁, g₁, homotopy_base_apply]
  · rcases eq_or_eq_of_isPushout hsq n k x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [g₁, homotopy_boundary_apply a n k y κ he]
    · rw [g₂, homotopy_boundary_apply b n k y κ he]

end CoherentSpectrumMap

namespace coherentMapsSpace

open CoherentSpectrumMap

/-- The restrictions along a commutative square commute. -/
theorem restriction_w (w : i₁ ≫ j₁ = i₂ ≫ j₂) (F : SSet.Spectrum.{u}) :
    restriction j₁ F ≫ restriction i₁ F = restriction j₂ F ≫ restriction i₂ F := by
  rw [← restriction_comp, ← restriction_comp, w]

/-- **Spaces of maps send levelwise pushouts to pullbacks.** -/
theorem isPullback_restriction (hsq : ∀ n, IsPushout (i₁.app n) (i₂.app n) (j₁.app n) (j₂.app n))
    (F : SSet.Spectrum.{u}) :
    IsPullback (restriction j₁ F) (restriction j₂ F) (restriction i₁ F) (restriction i₂ F) := by
  have h : ∀ s : PullbackCone (restriction i₁ F) (restriction i₂ F),
      ∃ c : CoherentSpectrumMap E F s.pt,
        source j₁ c = homEquiv s.fst ∧ source j₂ c = homEquiv s.snd := fun s =>
    exists_glue hsq _ _ (by rw [← homEquiv_restriction, ← homEquiv_restriction, s.condition])
  have hw : i₁ ≫ j₁ = i₂ ≫ j₂ := SSet.Spectrum.Hom.ext (funext fun n => (hsq n).w)
  refine ⟨⟨restriction_w hw F⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => homEquiv.symm (h s).choose) (fun s => ?_) (fun s => ?_) fun s m hm₁ hm₂ => ?_⟩⟩
  · apply homEquiv.injective
    rw [homEquiv_restriction, Equiv.apply_symm_apply, (h s).choose_spec.1]
  · apply homEquiv.injective
    rw [homEquiv_restriction, Equiv.apply_symm_apply, (h s).choose_spec.2]
  · apply homEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine ext_source hsq ?_ ?_
    · rw [← homEquiv_restriction, hm₁, (h s).choose_spec.1]
    · rw [← homEquiv_restriction, hm₂, (h s).choose_spec.2]

/-- The union of the images of two maps into a spectrum. -/
def imageUnion (E : SSet.Spectrum.{u}) (j₁ : E₁ ⟶ E) (j₂ : E₂ ⟶ E) : SSet.Spectrum.{u} :=
  let S := fun n => SSet.Subcomplex.range (j₁.app n) ⊔ SSet.Subcomplex.range (j₂.app n)
  SSet.Spectrum.mk (fun n => (S n).toSSet)
    (fun n => SSet.Subcomplex.lift (E.base n) (fun k _ ⟨p, hp⟩ => by
      subst hp
      exact Or.inl ⟨(E₁.base n).app k p, congrArg (fun t => t.app k p) (j₁.base n)⟩))
    (fun n => SSet.Subcomplex.lift ((S n).ι ▷ Δ[1] ≫ E.σ n) (fun k _ ⟨⟨⟨x, hx⟩, e⟩, hp⟩ => by
      subst hp
      rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨(E₁.σ n).app k (y, e), hom_σ_apply j₁ n k y e⟩
      · exact Or.inr ⟨(E₂.σ n).app k (y, e), hom_σ_apply j₂ n k y e⟩))
    (fun n => by
      ext k ⟨_, e⟩
      exact Subtype.ext (σ_base_apply E n k e))
    (fun n => by
      ext k ⟨⟨x, hx⟩, e⟩
      exact Subtype.ext (σ_boundary_apply E n k x e.2))

/-- The inclusion of the union of two images. -/
def imageUnionι (j₁ : E₁ ⟶ E) (j₂ : E₂ ⟶ E) : imageUnion E j₁ j₂ ⟶ E :=
  SSet.Spectrum.Hom.mk
    (fun n => (SSet.Subcomplex.range (j₁.app n) ⊔ SSet.Subcomplex.range (j₂.app n)).ι)
    (fun _ => rfl) (fun _ => rfl)

/-- A map into the union of two images. -/
def toImageUnion {E' : SSet.Spectrum.{u}} (g : E' ⟶ E) (j₁ : E₁ ⟶ E) (j₂ : E₂ ⟶ E)
    (h : ∀ n, SSet.Subcomplex.range (g.app n) ≤
      SSet.Subcomplex.range (j₁.app n) ⊔ SSet.Subcomplex.range (j₂.app n)) :
    E' ⟶ imageUnion E j₁ j₂ :=
  SSet.Spectrum.Hom.mk (fun n => SSet.Subcomplex.lift (g.app n) (h n))
    (fun n => by ext k p; exact Subtype.ext (hom_base_apply g n k))
    (fun n => by ext k ⟨x, e⟩; exact Subtype.ext (hom_σ_apply g n k x e))

variable (hpull : ∀ n, IsPullback (i₁.app n) (i₂.app n) (j₁.app n) (j₂.app n))
  (h₁ : ∀ n, Mono (j₁.app n)) (h₂ : ∀ n, Mono (j₂.app n))

include hpull h₁ h₂ in
/-- The union of two images is the pushout over the intersection. -/
theorem isPushout_imageUnion (n : ℕ) : IsPushout (i₁.app n) (i₂.app n)
    ((toImageUnion j₁ j₁ j₂ fun _ => le_sup_left).app n)
    ((toImageUnion j₂ j₁ j₂ fun _ => le_sup_right).app n) := by
  refine IsPushout.of_forall_isPushout_app fun k => ?_
  have := h₁ n
  have := h₂ n
  have : Mono (((imageUnionι j₁ j₂).app n).app k) :=
    (mono_iff_injective _).2 Subtype.val_injective
  refine Types.isPushout_of_isPullback_of_mono
    (k := (imageUnionι j₁ j₂ |>.app n).app k) ((hpull n).app k) rfl rfl ?_ fun x y _ _ h =>
      (mono_iff_injective ((j₂.app n).app k)).1 inferInstance h
  refine Set.eq_univ_of_forall fun ⟨x, hx⟩ => ?_
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

variable (hF : ∀ n, SSet.KanComplex (F.X n))

include hpull h₁ h₂ hF in
/-- **Gluing.** If two subspectra cover a spectrum up to weak equivalences at every level, the
space of maps out of it is weakly equivalent to the fibre product of the spaces of maps out of
them over that of their intersection. -/
theorem isWeakEquivalence_restriction_pair
    (hwe : ∀ n, IsWeakEquivalence
      (SSet.Subcomplex.range (j₁.app n) ⊔ SSet.Subcomplex.range (j₂.app n)).ι)
    (w : restriction j₁ F ≫ restriction i₁ F = restriction j₂ F ≫ restriction i₂ F) :
    IsWeakEquivalence (pullback.lift (restriction j₁ F) (restriction j₂ F) w) := by
  have sq := isPullback_restriction (isPushout_imageUnion hpull h₁ h₂) F
  have c₁ : toImageUnion j₁ j₁ j₂ (fun _ => le_sup_left) ≫ imageUnionι j₁ j₂ = j₁ := rfl
  have c₂ : toImageUnion j₂ j₁ j₂ (fun _ => le_sup_right) ≫ imageUnionι j₁ j₂ = j₂ := rfl
  have e : pullback.lift (restriction j₁ F) (restriction j₂ F) w =
      restriction (imageUnionι j₁ j₂) F ≫ sq.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst, ← restriction_comp,
        c₁]
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, ← restriction_comp,
        c₂]
  rw [e]
  exact (isWeakEquivalence_restriction_of_mono _
    (fun n => inferInstanceAs (Mono (SSet.Subcomplex.range (j₁.app n) ⊔
      SSet.Subcomplex.range (j₂.app n)).ι)) hF hwe).comp (isWeakEquivalence_of_isIso _)

end coherentMapsSpace

end CobordismProgram
