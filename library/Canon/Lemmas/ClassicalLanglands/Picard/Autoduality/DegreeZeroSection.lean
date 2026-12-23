import Canon.Lemmas.ClassicalLanglands.Connection.FlatGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Sections vanishing somewhere but not everywhere

The points near which a global section of a line bundle generates are where its coefficient in a
local generator is invertible; so they are compatible with pullback and tensor products. On a
proper integral scheme over an algebraically closed field, a section generating at some point but
not at another shows that the bundle stays non-trivial over every larger field.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isGenerator_res_pullbackSection_iff`,
  `AlgebraicGeometry.Scheme.Modules.exists_isGenerator_res_tmul_iff`,
  `AlgebraicGeometry.Scheme.Modules.exists_section_tensorPower`.
* `AlgebraicGeometry.Scheme.Modules.not_isGenerator_pullback_of_exists_zero`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {L M : X.Modules}

/-- A global section generates near a point exactly when its coefficient in a generator near that
point is invertible there. -/
theorem IsGenerator.exists_isGenerator_res_iff {U : X.Opens} {e : Γ(L, U)} (he : IsGenerator L e)
    {σ : Γ(L, ⊤)} {a : Γ(X, U)} (ha : a • e = L.res (le_top : U ≤ ⊤) σ) {x : X} (hx : x ∈ U) :
    (∃ W : X.Opens, x ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ)) ↔ x ∈ X.basicOpen a := by
  have hres : ∀ {V : X.Opens} (h : V ≤ U),
      X.presheaf.map (homOfLE h).op a • L.res h e = L.res (le_top : V ≤ ⊤) σ := fun h ↦ by
    rw [← res_smul, ha, res_res]
  constructor
  · rintro ⟨W, hxW, hW⟩
    have hσ := hW.res (inf_le_left : W ⊓ U ≤ W)
    rw [res_res] at hσ
    obtain ⟨b, hb, hbe⟩ := (he.res (inf_le_right : W ⊓ U ≤ U)).exists_isUnit_smul hσ
    obtain rfl : b = X.presheaf.map (homOfLE inf_le_right).op a :=
      (he _ (inf_le_right : W ⊓ U ≤ U)).1 (hbe.trans (hres _).symm)
    have h := X.basicOpen_of_isUnit hb
    rw [Scheme.basicOpen_res] at h
    exact (h.ge (show x ∈ W ⊓ U from ⟨hxW, hx⟩)).2
  · refine fun h ↦ ⟨X.basicOpen a, h, hres (X.basicOpen_le a) ▸ ?_⟩
    exact (he.res _).unit_smul (RingedSpace.isUnit_res_basicOpen X.toRingedSpace a)

/-- The pullback of a global section generates near a point exactly when the section generates
near the image. -/
theorem exists_isGenerator_res_pullbackSection_iff (hL : L.IsInvertible) (g : Y ⟶ X)
    (σ : Γ(L, ⊤)) (y : Y) :
    (∃ W : Y.Opens, y ∈ W ∧ IsGenerator ((pullback g).obj L) (((pullback g).obj L).res
      (le_top : W ≤ ⊤) (pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) σ))) ↔
      ∃ W : X.Opens, g y ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ) := by
  obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator (g y)
  obtain ⟨a, ha⟩ := (he U le_rfl).2 (L.res le_top σ)
  dsimp only at ha
  rw [res_self] at ha
  have ha' : g.app U a • Modules.pullbackSectionHom g L (le_rfl : g ⁻¹ᵁ U ≤ g ⁻¹ᵁ U) e =
      ((pullback g).obj L).res (le_top : g ⁻¹ᵁ U ≤ ⊤)
        (pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) σ) := by
    rw [Scheme.Hom.app_eq_appLE, ← pullbackSection_smul, ha, pullbackSection_res,
      res_pullbackSection]
  rw [(IsGenerator.pullbackSection g hL.isQuasicoherent he).exists_isGenerator_res_iff ha' hxU,
    he.exists_isGenerator_res_iff ha hxU, ← Scheme.preimage_basicOpen]
  rfl

/-- A product of two global sections generates near a point exactly when both do. -/
theorem exists_isGenerator_res_tmul_iff (hL : L.IsInvertible) (hM : M.IsInvertible) (σ : Γ(L, ⊤))
    (τ : Γ(M, ⊤)) (x : X) :
    (∃ W : X.Opens, x ∈ W ∧ IsGenerator (Scheme.Modules.tensorObj L M)
      ((Scheme.Modules.tensorObj L M).res (le_top : W ≤ ⊤) (tmul σ τ))) ↔
      (∃ W : X.Opens, x ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ)) ∧
        ∃ W : X.Opens, x ∈ W ∧ IsGenerator M (M.res (le_top : W ≤ ⊤) τ) := by
  obtain ⟨U₁, hx₁, e₁, he₁⟩ := hL.exists_isGenerator x
  obtain ⟨U₂, hx₂, e₂, he₂⟩ := hM.exists_isGenerator x
  have he := he₁.res (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
  have he' := he₂.res (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
  obtain ⟨a, ha⟩ := (he₁ (U₁ ⊓ U₂) inf_le_left).2 (L.res le_top σ)
  obtain ⟨b, hb⟩ := (he₂ (U₁ ⊓ U₂) inf_le_right).2 (M.res le_top τ)
  dsimp only at ha hb
  have hab : (a * b) • tmul (L.res (inf_le_left : U₁ ⊓ U₂ ≤ U₁) e₁)
      (M.res (inf_le_right : U₁ ⊓ U₂ ≤ U₂) e₂) =
      (Scheme.Modules.tensorObj L M).res (le_top : U₁ ⊓ U₂ ≤ ⊤) (tmul σ τ) := by
    rw [mul_smul, ← tmul_smul_right, ← smul_tmul_left, ha, hb]
    exact (res_tmul _ σ τ).symm
  have hgen := isGenerator_iff_isFrame.2 (((isGenerator_iff_isFrame.1 he).tmul
    (isGenerator_iff_isFrame.1 he')).reindex (Equiv.prodUnique (Fin 1) (Fin 1)).symm).congr_unique
  rw [hgen.exists_isGenerator_res_iff hab ⟨hx₁, hx₂⟩, he.exists_isGenerator_res_iff ha ⟨hx₁, hx₂⟩,
    he'.exists_isGenerator_res_iff hb ⟨hx₁, hx₂⟩, X.basicOpen_mul]
  rfl

/-- A power of a line bundle with a section has a section generating exactly where that one
does, or everywhere for the power zero. -/
theorem exists_section_tensorPower (hL : L.IsInvertible) (σ : Γ(L, ⊤)) (n : ℕ) :
    (tensorPower L n).IsInvertible ∧ ∃ s : Γ(tensorPower L n, ⊤), ∀ x : X,
      (∃ W : X.Opens, x ∈ W ∧ IsGenerator (tensorPower L n)
        ((tensorPower L n).res (le_top : W ≤ ⊤) s)) ↔
        (n = 0 ∨ ∃ W : X.Opens, x ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ)) := by
  induction n with
  | zero =>
    have h := isGenerator_iff_isFrame.2 (isFrame_structureModule (⊤ : X.Opens))
    exact ⟨isInvertible_of_isGenerator fun x ↦ ⟨⊤, trivial, _, h⟩, _,
      fun x ↦ ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨⊤, trivial, h.res le_top⟩⟩⟩
  | succ n ih =>
    obtain ⟨hinv, s, hs⟩ := ih
    refine ⟨IsInvertible.tensorObj hinv hL, tmul s σ, fun x ↦ ?_⟩
    refine (exists_isGenerator_res_tmul_iff hinv hL s σ x).trans ?_
    rw [hs]
    tauto

/-- On an integral scheme proper over an algebraically closed field, a line bundle with a section
that generates near one point but not near another has no generator over any field extension. -/
theorem not_isGenerator_pullback_of_exists_zero {k K : Type u} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] {Z Z' : Scheme.{u}} {f : Z ⟶ Spec (.of k)} [IsProper f] [IsIntegral Z]
    {f' : Z' ⟶ Spec (.of K)} {g : Z' ⟶ Z}
    (H : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {L : Z.Modules} (hL : L.IsInvertible) {σ : Γ(L, ⊤)} {z₁ z₀ : Z}
    (h₁ : ∃ W : Z.Opens, z₁ ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ))
    (h₀ : ¬ ∃ W : Z.Opens, z₀ ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ))
    (e : Γ((pullback g).obj L, ⊤)) : ¬ IsGenerator ((pullback g).obj L) e := by
  intro he
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated f
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).2
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have hconst := bijective_appTop_snd H (bijective_appTop_of_universallyClosed f)
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    ⟨fun y ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨y₁, rfl⟩ := g.surjective z₁
  obtain ⟨y₀, rfl⟩ := g.surjective z₀
  obtain ⟨c, hc⟩ := (he ⊤ le_rfl).2
    (pullbackSectionHom g L (show (⊤ : Z'.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) σ)
  obtain ⟨b, rfl⟩ := hconst.2 c
  dsimp only at hc
  rw [res_self] at hc
  obtain ⟨a, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2 b
  rcases eq_or_ne (a : K) 0 with rfl | ha
  · obtain ⟨W, hyW, hW⟩ := (exists_isGenerator_res_pullbackSection_iff hL g σ y₁).2 h₁
    rw [map_zero, map_zero, zero_smul] at hc
    rw [← hc] at hW
    have : Nonempty (W : Z'.Opens) := ⟨⟨y₁, hyW⟩⟩
    have h01 : (0 : Γ(Z', W)) = 1 := (hW W le_rfl).1 (by simp [Modules.res])
    exact zero_ne_one h01
  · refine h₀ ((exists_isGenerator_res_pullbackSection_iff hL g σ y₀).1 ⟨⊤, trivial, ?_⟩)
    rw [res_self, ← hc]
    exact he.unit_smul (((IsUnit.mk0 (a : K) ha).map _).map _)

end AlgebraicGeometry.Scheme.Modules

end
