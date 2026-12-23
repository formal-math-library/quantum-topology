/-
The cap of a selected endomorphism and the selection from separately fixed transformations.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedWitness

/-!
# The cap of a selected endomorphism

Let every cap whose composite with a circle has non-zero value close it to the identity, and let
an invertible endomorphism `j` of `c` have a non-zero transformation into the composite `u ≫ u'`
of the halves of the circle. Then some cap closes the circle and has non-zero value at `j`. For
any `l` whose non-zero transformations split and any cell with non-zero value at `l` and value at
most one at the circle, the transformations from `l` into `u ≫ u'` are detected in that value, and
an endomorphism of `u ≫ u'` which fixes one that is not zero fixes all of them: transformations
fixed by each of a family of endomorphisms separately are fixed by all.

* `FusionFieldTheory.Boundary.exists_selected_adjunction`: **the cap of a selection.**
* `FusionFieldTheory.Boundary.comp_eq_self_of_fixed`: **one fixed transformation fixes all.**
* `FusionFieldTheory.Boundary.nonempty_iso_of_fixed_separately`: **uniqueness of the selection.**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] [PerfectField k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B) {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} (hE : IsSeparable k E.carrier)
  (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
  {N : FinBimodCat k (vect k) E} {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))} {i : X ≅ R.one N}
  {u : c ⟶ N} {u' : N ⟶ c} (hu : R.two u = φ ≫ i.hom)
  (hu' : R.two u' ▷ R.one P.evaluation ≫ adj'.counit = i.inv ▷ R.one P.evaluation ≫ ε)
  (hone : ∀ adj₁ : R.one c ⊣ R.one P.evaluation,
    (∀ f : regular (vect k) ⟶ regular (vect k),
      adj₁.unit ≫ φ ▷ R.one P.evaluation ≫ ε =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from
          f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0) →
    adj₁.unit ≫ φ ▷ R.one P.evaluation ≫ ε = 𝟙 _)

omit [PerfectField k] [IsSemisimple (VecG.finTensorCat k ω).carrier] in
include hu hu' in
/-- The circle of the halves is the circle. -/
theorem whiskerRight_halves_comp_counit :
    R.two (u ≫ u') ▷ R.one P.evaluation ≫ adj'.counit = φ ▷ R.one P.evaluation ≫ ε := by
  rw [R.two_comp, Bicategory.comp_whiskerRight, Category.assoc, hu', hu]
  simp

include hE hs hC adj hu hu' hone in
/-- **The cap of a selection.** An invertible endomorphism with a non-zero transformation into
the composite of the halves has non-zero value at a cap which closes the circle to the
identity. -/
theorem exists_selected_adjunction {j j' : c ⟶ c} (h : Nonempty (j ≫ j' ≅ 𝟙 c))
    (h' : Nonempty (j' ≫ j ≅ 𝟙 c)) {σ : j ⟶ u ≫ u'} (hσ : σ ≠ 0) :
    ∃ (adj₁ : R.one c ⊣ R.one P.evaluation) (f₀ : regular (vect k) ⟶ regular (vect k)),
      adj₁.unit ≫ φ ▷ R.one P.evaluation ≫ ε = 𝟙 _ ∧
        adj₁.unit ≫ R.two j ▷ R.one P.evaluation ≫ adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f₀ ≫ (R.unit (vect k)).hom ∧
        finrank k ((show FGModuleCat.{0} k from
          f₀.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0 := by
  have := isSplitMono_of_ne_zero R P hE hs hC adj h h' hσ
  obtain ⟨adj₁, f₀, h₀, hne₀⟩ := exists_adjunction_value_self R P hE hs hC adj adj' h h'
  refine ⟨adj₁, f₀, hone adj₁ fun f hf => ?_, h₀, hne₀⟩
  rw [← whiskerRight_halves_comp_counit R P adj' hu hu'] at hf
  have := finrank_value_le R adj₁.unit adj'.counit σ h₀ hf
  omega

omit [IsSemisimple (VecG.finTensorCat k ω).carrier] in
include hu hu' in
/-- **One fixed transformation fixes all.** Let the non-zero transformations out of `l` split and
some cell into `c ≫ ev` have non-zero value at `l` and value at most one at the circle. An
endomorphism of the composite of the halves which fixes a non-zero transformation out of `l` fixes
all of them: their values lie in a line. -/
theorem comp_eq_self_of_fixed {l : c ⟶ c}
    (hsplit : ∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ)
    {η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation}
    (hne : ∀ f : regular (vect k) ⟶ regular (vect k),
      η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0)
    (hle : ∀ f : regular (vect k) ⟶ regular (vect k),
      η ≫ φ ▷ R.one P.evaluation ≫ ε =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≤ 1)
    {τ : l ⟶ u ≫ u'} (hτ : τ ≠ 0) {A : u ≫ u' ⟶ u ≫ u'}
    (hA : τ ≫ A = τ) (σ : l ⟶ u ≫ u') : σ ≫ A = σ := by
  obtain ⟨S, hadd, hS⟩ := exists_valueFunctor R η adj'.counit
  have : S.Additive := ⟨fun {X Y α β} => hadd α β⟩
  have hval : ∀ Y : c ⟶ c, ∃ f : regular (vect k) ⟶ regular (vect k),
      η ≫ R.two Y ▷ R.one P.evaluation ≫ adj'.counit =
        (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom := fun Y => by
    obtain ⟨f, hf⟩ := R.exists_two ((R.unit (vect k)).hom ≫
      (η ≫ R.two Y ▷ R.one P.evaluation ≫ adj'.counit) ≫ (R.unit (vect k)).inv)
    exact ⟨f, by simp [hf]⟩
  obtain ⟨f₀, h₀⟩ := hval l
  obtain ⟨f, hf⟩ := hval (u ≫ u')
  have hl : finrank k (S.obj l) ≠ 0 := hS l f₀ h₀ ▸ hne f₀ h₀
  have hY : finrank k (S.obj (u ≫ u')) ≤ 1 := by
    rw [← hS (u ≫ u') f hf]
    exact hle f (by rwa [whiskerRight_halves_comp_counit R P adj' hu hu'] at hf)
  have hzero : ∀ {δ : l ⟶ u ≫ u'}, S.map δ = 0 → δ = 0 := fun {δ} hδ => by
    by_contra hne
    have := hsplit δ hne
    have h1 : 𝟙 (S.obj l) = 0 := by
      rw [← S.map_id, ← IsSplitMono.id δ, S.map_comp, hδ, Limits.zero_comp]
    exact hl ((fgModuleCat_isZero_iff_finrank _).1 ((IsZero.iff_id_eq_zero _).2 h1))
  obtain ⟨x, hx⟩ : ∃ x, (S.map τ).hom.hom x ≠ 0 := by
    by_contra! h0
    exact hτ (hzero (FGModuleCat.hom_ext (LinearMap.ext h0)))
  have hY' : finrank k (S.obj (u ≫ u')) = 1 :=
    le_antisymm hY (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hx⟩)
  have hSA : S.map A = 𝟙 _ := FGModuleCat.hom_ext (LinearMap.ext fun y => by
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hx).1 hY' y
    rw [← map_smul]
    exact LinearMap.congr_fun (congrArg (fun t => t.hom.hom)
      (show S.map τ ≫ S.map A = S.map τ by rw [← S.map_comp, hA])) (a • x))
  refine sub_eq_zero.1 (hzero ?_)
  rw [S.map_sub, S.map_comp, hSA, Category.comp_id, sub_self]

include hE hs hC adj hu hu' in
/-- **Uniqueness of the selection.** If all transformations into the composite of the halves
fixed by all of `A` factor through an invertible `j`, then every `l` as above, in particular
every one whose endomorphisms are zero or invertible, with non-zero transformations fixed by each
of `A` separately is isomorphic to it. -/
theorem nonempty_iso_of_fixed_separately {I : Type*} [Nonempty I] {A : I → (u ≫ u' ⟶ u ≫ u')}
    {j j' : c ⟶ c} (hj : Nonempty (j ≫ j' ≅ 𝟙 c)) (hj' : Nonempty (j' ≫ j ≅ 𝟙 c))
    {σ : j ⟶ u ≫ u'}
    (hfac : ∀ (i : c ⟶ c) (τ : i ⟶ u ≫ u'), (∀ g, τ ≫ A g = τ) → ∃ ρ : i ⟶ j, ρ ≫ σ = τ)
    {l : c ⟶ c} (hsplit : ∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ)
    {η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation}
    (hne : ∀ f : regular (vect k) ⟶ regular (vect k),
      η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0)
    (hle : ∀ f : regular (vect k) ⟶ regular (vect k),
      η ≫ φ ▷ R.one P.evaluation ≫ ε =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≤ 1)
    (hfix : ∀ g, ∃ τ : l ⟶ u ≫ u', τ ≠ 0 ∧ τ ≫ A g = τ) : Nonempty (l ≅ j) := by
  obtain ⟨τ, hτ, -⟩ := hfix (Classical.arbitrary I)
  obtain ⟨ρ, hρ⟩ := hfac l τ fun g => by
    obtain ⟨τ', hτ', hg⟩ := hfix g
    exact comp_eq_self_of_fixed R P adj' hu hu' hsplit hne hle hτ' hg τ
  have hρ₀ : ρ ≠ 0 := fun h0 => hτ (by rw [← hρ, h0, Limits.zero_comp])
  have := hsplit ρ hρ₀
  have he₀ : retraction ρ ≫ ρ ≠ 0 := fun h0 => hρ₀ (by
    rw [← Category.id_comp ρ, ← IsSplitMono.id ρ, Category.assoc, h0, Limits.comp_zero])
  have := isSplitMono_of_ne_zero R P hE hs hC adj hj hj' he₀
  have he : retraction ρ ≫ ρ = 𝟙 j := by
    rw [← cancel_mono (retraction ρ ≫ ρ)]
    simp
  exact ⟨⟨ρ, retraction ρ, IsSplitMono.id ρ, he⟩⟩

end FusionFieldTheory.Boundary
