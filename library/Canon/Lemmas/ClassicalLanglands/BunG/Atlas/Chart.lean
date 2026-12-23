/-
The charts of the product of a family with a universal framed family.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Interface
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# The product of a family with a universal framed family

Over a basic open where a family has a frame the pairs of maps to it and to a universal framed
family are represented by a basic open of its bundle of frames, which is standard smooth of
relative dimension the square of the length of the frames.

## Main results

* `ClassicalLanglands.BunG.UniversalFrames.exists_chart`.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG.TwoChartTorsor
open Module.GeneralLinearBasis (CoordRing points)

universe u

namespace ClassicalLanglands.BunG.UniversalFrames

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
  {T : TwoChartTorsor H C R}

variable {L A : Type u} [CommRing L] [Algebra k L] [CommRing A] [Algebra k A]
  {TL : TwoChartTorsor H C L} {T₁ : TwoChartTorsor H C (CoordRing L a)}
  {w : Fin a → TL.P₀.rows c × TL.P₁.rows c}

/-- The universal frame specialises to the frame of a point. -/
theorem mapPair_combine {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra L R']
    [IsScalarTower k L R'] {T' : TwoChartTorsor H C R'}
    (j₁ : Hom (IsScalarTower.toAlgHom k L (CoordRing L a)) TL T₁) (χ : CoordRing L a →ₐ[L] R')
    {e : CoordRing L a →ₐ[k] R'} (he : χ.restrictScalars k = e) (k₂ : Hom e T₁ T')
    {kL : Hom (IsScalarTower.toAlgHom k L R') TL T'} (hk : (k₂.comp j₁).Agrees kL) (l : Fin a) :
    k₂.mapPair (combine j₁ (points L a (CoordRing L a) (AlgHom.id L _)) w l) =
      combine kL (points L a R' χ) w l := by
  simp only [combine, map_sum, Hom.mapPair_baseSMul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Hom.mapPair_comp, hk.mapPair_eq, ← he]
  rfl

/-- Maps out of a localised bundle of frames are determined by their composites to the family and
their values on the universal frame. -/
theorem agrees_of_frame {g : R} [Algebra R L] [IsScalarTower k R L] [IsLocalization.Away g L]
    [Algebra (CoordRing L a) A] [IsScalarTower k (CoordRing L a) A]
    {R' B : Type u} [CommRing R'] [Algebra k R'] [CommRing B] [Algebra k B]
    {U : TwoChartTorsor H C B} {T₀ : TwoChartTorsor H C A} {T' : TwoChartTorsor H C R'}
    {ψ₀ : B →ₐ[k] A} {h₁ : Hom ψ₀ U T₀}
    (hL : Hom (IsScalarTower.toAlgHom k R L) T TL)
    (j₁ : Hom (IsScalarTower.toAlgHom k L (CoordRing L a)) TL T₁)
    (j₂ : Hom (IsScalarTower.toAlgHom k (CoordRing L a) A) T₁ T₀)
    (hc : FDComod.IsComatrix (k := k) c) (hsurjm : Function.Surjective (TL.cech c m))
    (hw : TL.IsFrame c m w) (v : Fin a → U.P₀.rows c × U.P₁.rows c)
    (hh₁ : ∀ l, h₁.mapPair (v l) =
      j₂.mapPair (combine j₁ (points L a (CoordRing L a) (AlgHom.id L _)) w l))
    {e e' : A →ₐ[k] R'} {he : Hom e T₀ T'} {he' : Hom e' T₀ T'}
    (hR : (he.comp ((j₂.comp j₁).comp hL)).Agrees (he'.comp ((j₂.comp j₁).comp hL)))
    (hB : (he.comp h₁).Agrees (he'.comp h₁)) : (he.comp j₂).Agrees (he'.comp j₂) := by
  have hL' : ((he.comp j₂).comp j₁).Agrees ((he'.comp j₂).comp j₁) :=
    Hom.agrees_of_comp hL
      (IsLocalization.algHom_ext (Submonoid.powers g)
        (AlgHom.ext fun x ↦ DFunLike.congr_fun hR.1 x)) hR
  let q := IsScalarTower.toAlgHom k (CoordRing L a) A
  let r := IsScalarTower.toAlgHom k L (CoordRing L a)
  refine Hom.agrees_of_comp j₁ ?_ hL'
  let : Algebra L R' := ((e.comp q).comp r).toRingHom.toAlgebra
  have : IsScalarTower k L R' := IsScalarTower.of_algHom ((e.comp q).comp r)
  let kL : Hom (IsScalarTower.toAlgHom k L R') TL T' := (he.comp j₂).comp j₁
  let χ : CoordRing L a →ₐ[L] R' := ⟨(e.comp q).toRingHom, fun _ ↦ rfl⟩
  let χ' : CoordRing L a →ₐ[L] R' :=
    ⟨(e'.comp q).toRingHom, fun l ↦ (DFunLike.congr_fun hL'.1 l).symm⟩
  have hχ : combine kL (points L a R' χ') w = combine kL (points L a R' χ) w := funext fun l ↦ by
    rw [← mapPair_combine (T₁ := T₁) j₁ χ (e := e.comp q) rfl (he.comp j₂) (Hom.agrees_rfl _) l,
      ← mapPair_combine (T₁ := T₁) j₁ χ' (e := e'.comp q) rfl (he'.comp j₂) hL'.symm l,
      Hom.mapPair_comp, Hom.mapPair_comp, ← hh₁, ← Hom.mapPair_comp,
      ← Hom.mapPair_comp, hB.mapPair_eq]
  have := (existsUnique_framePoint kL hc hsurjm hw
    (isFrame_framePoint kL hc hsurjm hw (points L a R' χ))).unique hχ rfl
  exact AlgHom.ext fun x ↦ (DFunLike.congr_fun this x).symm

/-- **The chart of the product**: over a basic open on which there are frames, a standard smooth
algebra of relative dimension `a²` carrying maps from both families is universal. -/
theorem exists_chart (F : UniversalFrames C c m a) (hc : FDComod.IsComatrix (k := k) c) (g : R)
    (hg : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R'), Hom f T T' → IsUnit (f g) →
        Function.Surjective (T'.cech c (m - 1)) ∧ ∃ w : Fin a → _, T'.IsFrame c m w)
    (i : F.ι) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (f₁ : Localization.Away g →ₐ[k] A)
      (ψ₀ : F.B i →ₐ[k] A) (T₀ : TwoChartTorsor H C A)
      (h₀ : Hom (f₁.comp (IsScalarTower.toAlgHom k R (Localization.Away g))) T T₀)
      (h₁ : Hom ψ₀ (F.U i) T₀),
      RingHom.IsStandardSmoothOfRelativeDimension (a ^ 2) f₁.toRingHom ∧
      (∀ (R' : Type u) [CommRing R'] [Algebra k R'] (T' : TwoChartTorsor H C R')
        (f : R →ₐ[k] R') (h : Hom f T T') (ψ : F.B i →ₐ[k] R') (h' : Hom ψ (F.U i) T'),
        IsUnit (f g) → ∃ (e : A →ₐ[k] R') (he : Hom e T₀ T'),
          (he.comp h₀).Agrees h ∧ (he.comp h₁).Agrees h') ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (T' : TwoChartTorsor H C R')
        (e e' : A →ₐ[k] R') (he : Hom e T₀ T') (he' : Hom e' T₀ T'),
        (he.comp h₀).Agrees (he'.comp h₀) → (he.comp h₁).Agrees (he'.comp h₁) →
          he.Agrees he' := by
  let L := Localization.Away g
  obtain ⟨TL, ⟨hL⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R L)
  obtain ⟨hsurj, w, hw⟩ := hg L _ TL hL (IsLocalization.Away.algebraMap_isUnit g)
  have hsurjm : Function.Surjective (TL.cech c m) :=
    surjective_cech_mono hsurj (sub_le_self m zero_le_one)
  let A₀ := CoordRing L a
  obtain ⟨T₁, ⟨j₁⟩⟩ := TL.exists_hom (IsScalarTower.toAlgHom k L A₀)
  let v₁ := combine j₁ (points L a A₀ (AlgHom.id L A₀)) w
  have hv₁ : T₁.IsFrame c m v₁ := isFrame_framePoint j₁ hc hsurjm hw _
  obtain ⟨g', -, hcover⟩ := F.cover A₀ T₁ v₁ (j₁.surjective_cech hc hsurj) hv₁
  let A := Localization.Away (g' i)
  obtain ⟨T₀, ⟨j₂⟩⟩ := T₁.exists_hom (IsScalarTower.toAlgHom k A₀ A)
  obtain ⟨ψ₀, h₁, hh₁⟩ :=
    (hcover i A _ T₀ j₂).1 (IsLocalization.Away.algebraMap_isUnit (g' i))
  refine ⟨A, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k A₀ A).comp (IsScalarTower.toAlgHom k L A₀), ψ₀, T₀,
    (j₂.comp j₁).comp hL, h₁, ?_, ?_, ?_⟩
  · have hA₀ : RingHom.IsStandardSmoothOfRelativeDimension (a ^ 2) (algebraMap L A₀) :=
      (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
        (Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension L a)
    have := (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
      (Rᵣ := A) (g' i)).comp hA₀
    have h' : RingHom.IsStandardSmoothOfRelativeDimension (a ^ 2)
        ((algebraMap A₀ A).comp (algebraMap L A₀)) := by
      simpa using this
    exact h'
  · intro R' _ _ T' f h ψ h' hu
    let eL : L →ₐ[k] R' := IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := f) fun y ↦ by
      obtain ⟨l, hl⟩ := y.2
      rw [← hl, map_pow]
      exact hu.pow l
    have heL : eL.comp (IsScalarTower.toAlgHom k R L) = f :=
      AlgHom.ext fun r ↦ by simp [eL]
    obtain ⟨k₁, hk₁⟩ := hL.exists_agrees_factor heL h
    have hv' : T'.IsFrame c m (h'.mapPair ∘ F.v i) :=
      h'.isFrame hc (surjective_cech_mono (F.surjective_cech i) (sub_le_self m zero_le_one))
        (F.isFrame i)
    let : Algebra L R' := eL.toRingHom.toAlgebra
    have : IsScalarTower k L R' := IsScalarTower.of_algHom eL
    obtain ⟨χ, hχ, -⟩ := existsUnique_framePoint (h := (k₁ : Hom (IsScalarTower.toAlgHom k L R') TL T'))
      hc hsurjm hw hv'
    let e₁ : A₀ →ₐ[k] R' := χ.restrictScalars k
    have he₁ : e₁.comp (IsScalarTower.toAlgHom k L A₀) = eL :=
      AlgHom.ext fun l ↦ χ.commutes l
    obtain ⟨k₂, hk₂⟩ := j₁.exists_agrees_factor he₁ k₁
    have hkv : ∀ l, k₂.mapPair (v₁ l) = h'.mapPair (F.v i l) := fun l ↦ by
      exact (mapPair_combine j₁ χ rfl k₂ hk₂ l).trans (congrFun hχ l)
    have hunit : IsUnit (e₁ (g' i)) :=
      (hcover i R' e₁ T' k₂).2 ⟨ψ, h', fun l ↦ (hkv l).symm⟩
    let e : A →ₐ[k] R' :=
      IsLocalization.liftAlgHom (M := Submonoid.powers (g' i)) (f := e₁) fun y ↦ by
        obtain ⟨l, hl⟩ := y.2
        rw [← hl, map_pow]
        exact hunit.pow l
    have he : e.comp (IsScalarTower.toAlgHom k A₀ A) = e₁ :=
      AlgHom.ext fun r ↦ by simp [e]
    obtain ⟨k₃, hk₃⟩ := j₂.exists_agrees_factor he k₂
    refine ⟨e, k₃, ?_, F.ext i R' T' _ ψ _ h' fun l ↦ ?_⟩
    · have h₁' : ((k₃.comp j₂).comp j₁).Agrees k₁ := (hk₃.comp_right j₁).trans hk₂
      exact (h₁'.comp_right hL).trans hk₁
    · rw [Hom.mapPair_comp, hh₁, ← Hom.mapPair_comp, hk₃.mapPair_eq, hkv]
  · intro R' _ _ T' e e' he he' hR hB
    exact Hom.agrees_of_comp j₂
      (IsLocalization.algHom_ext (Submonoid.powers (g' i))
        (AlgHom.ext fun x ↦ DFunLike.congr_fun (agrees_of_frame (g := g) hL j₁ j₂ hc hsurjm hw
          (F.v i) hh₁ hR hB).1 x))
      (agrees_of_frame (g := g) hL j₁ j₂ hc hsurjm hw (F.v i) hh₁ hR hB)

end ClassicalLanglands.BunG.UniversalFrames
