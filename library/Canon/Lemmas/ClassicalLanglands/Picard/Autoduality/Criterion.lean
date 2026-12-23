import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Translate
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.InvariantCover
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.InvariantSections
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiFunctions

/-!
# Translation invariant bundles trivial at the origin are trivial

Let `f : X ⟶ J` be a morphism to a commutative group variety such that the sum map `X^I ⟶ J` is
surjective and, over a non-empty open of `J`, two points with one sum differ by a permutation. A
line bundle on `J × T` trivial at the origin and invariant under translation by the values of `f`
is trivial: it is trivial on `X^I × T`, and the trivialisation descends as it is symmetric.

## Main results

* `AlgebraicGeometry.nonempty_iso_unit_of_translate`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

open BeilinsonDrinfeld ClassicalLanglands.Picard Scheme.Modules

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X J : Over (Spec (CommRingCat.of k))}

/-- Whiskering by `T` is a change of base. -/
theorem isPullback_fst_whiskerRight {W : Over (Spec (CommRingCat.of k))} (g : W ⟶ J)
    (T : Over (Spec (CommRingCat.of k))) :
    IsPullback (fst W T).left (g ▷ T).left g.left (fst J T).left := by
  have h₁ : IsPullback (snd J T).left (fst J T).left T.hom J.hom :=
    (IsPullback.of_hasPullback J.hom T.hom).flip
  have h₂ : IsPullback ((g ▷ T).left ≫ (snd J T).left) (fst W T).left T.hom
      (g.left ≫ J.hom) := by
    rw [Over.w, show (g ▷ T).left ≫ (snd J T).left = (snd W T).left from
      congrArg CommaMorphism.left (whiskerRight_snd g T)]
    exact (IsPullback.of_hasPullback W.hom T.hom).flip
  exact (IsPullback.of_right h₂ (congrArg CommaMorphism.left (whiskerRight_fst g T)) h₁).flip

variable [GrpObj J] [IsCommMonObj J] (f : X ⟶ J)

/-- The sum of the values of `f` at the coordinates. -/
abbrev powerSum (I : Type u) [Fintype I] : power X I ⟶ J :=
  ∏ i, coord (𝟙 (power X I)) i ≫ f

/-- The sum is invariant under permutations of the coordinates. -/
theorem powerMap_comp_powerSum {I : Type u} [Fintype I] (e : Equiv.Perm I) :
    powerMap X e ≫ powerSum f I = powerSum f I := by
  let φ : (power X I ⟶ J) →* (power X I ⟶ J) :=
    { toFun := fun g ↦ powerMap X e ≫ g
      map_one' := comp_one _
      map_mul' := comp_mul _ }
  change φ _ = _
  rw [powerSum, map_prod]
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  change powerMap X e ≫ coord (𝟙 _) i ≫ f = _
  rw [← Category.assoc, ← coord_comp, Category.comp_id, powerMap, coord_tuple]

variable [IsAlgClosed k] [CharZero k] [IsProper J.hom] [Smooth J.hom] [IsIntegral J.left]

/-- A line bundle trivial at the origin and invariant under translation by the values of `f` is
trivial, when the sums of the values cover and generically determine their summands. -/
theorem nonempty_iso_unit_of_translate {I : Type u} [Fintype I] [IsProper (power X I).hom]
    [IsIntegral (power X I).left] (hsurj : Surjective (powerSum f I).left) (U : J.left.Opens)
    (hU : Nonempty U)
    (htrans : ∀ z₁ z₂ : 𝟙_ _ ⟶ power X I, z₁ ≫ powerSum f I = z₂ ≫ powerSum f I →
      (∀ p, (z₁ ≫ powerSum f I).left p ∈ U) → ∃ e : Equiv.Perm I, z₁ ≫ powerMap X e = z₂)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {T : Over (Spec (CommRingCat.of k))}
    {L : (J ⊗ T).left.Modules} (hL : L.IsInvertible)
    (h0 : Nonempty ((Scheme.Modules.pullback (lift (toUnit T ≫ η[J]) (𝟙 T)).left).obj L ≅
      SheafOfModules.unit T.left.ringCatSheaf))
    (hm : Nonempty ((Scheme.Modules.pullback (translateBy T f).left).obj L ≅
      (Scheme.Modules.pullback (snd X (J ⊗ T)).left).obj L)) :
    Nonempty (L ≅ SheafOfModules.unit (J ⊗ T).left.ringCatSheaf) := by
  let W := power X I
  let π : W ⟶ J := powerSum f I
  obtain ⟨t⟩ := nonempty_pullback_prod_iso_unit f h0 hm Finset.univ fun i ↦ coord (𝟙 W) i
  have : IsProper (π.left ≫ J.hom) := by rw [Over.w]; infer_instance
  have : IsProper π.left := .of_comp _ J.hom
  have : Surjective π.left := hsurj
  let q : (W ⊗ T).left ⟶ (J ⊗ T).left := (π ▷ T).left
  let σ : Equiv.Perm I → ((W ⊗ T).left ⟶ (W ⊗ T).left) := fun e ↦ (powerMap X e ▷ T).left
  have hσ : ∀ e, σ e ≫ q = q := fun e ↦ by
    simp only [σ, q, ← Over.comp_left, ← comp_whiskerRight, π, powerMap_comp_powerSum]
  have hσπ : ∀ e : Equiv.Perm I, (powerMap X e).left ≫ π.left = π.left := fun e ↦ by
    rw [← Over.comp_left, powerMap_comp_powerSum]
  have : Flat T.hom := inferInstance
  have : Flat (fst J T).left := inferInstanceAs (Flat (pullback.fst J.hom T.hom))
  have htrans' : ∀ z₁ z₂ : Spec (.of k) ⟶ W.left, z₁ ≫ π.left ≫ J.hom = 𝟙 _ →
      z₁ ≫ π.left = z₂ ≫ π.left → (∀ p, π.left (z₁ p) ∈ U) →
      ∃ e : Equiv.Perm I, z₁ ≫ (powerMap X e).left = z₂ := fun z₁ z₂ hz₁ heq hmem ↦ by
    have h₁ : z₁ ≫ W.hom = 𝟙 _ := by rw [← Over.w π, hz₁]
    have h₂ : z₂ ≫ W.hom = 𝟙 _ := by
      rw [← Over.w π, ← Category.assoc, ← heq, Category.assoc, hz₁]
    obtain ⟨e, he⟩ := htrans (Over.homMk z₁ h₁) (Over.homMk z₂ h₂) (Over.OverMorphism.ext heq) hmem
    exact ⟨e, congrArg CommaMorphism.left he⟩
  have hfun := invariantSections (isPullback_fst_whiskerRight π T)
    (fun e : Equiv.Perm I ↦ (powerMap X e).left) hσπ σ hσ
    (fun e ↦ congrArg CommaMorphism.left (whiskerRight_fst (powerMap X e) T))
    (fun V hV ↦ invariantFunctions_of_transitive J.hom π.left _ hσπ U hU htrans' hV)
  let d : 𝟙_ _ ⟶ W := tuple fun _ ↦ x
  let s : T ⟶ W ⊗ T := lift (toUnit T ≫ d) (𝟙 T)
  have hs : s.left ≫ (snd W T).left = 𝟙 _ :=
    congrArg CommaMorphism.left (lift_snd (toUnit T ≫ d) (𝟙 T))
  have hd : ∀ e : Equiv.Perm I, s ≫ powerMap X e ▷ T = s := fun e ↦ by
    have : d ≫ powerMap X e = d := power_hom_ext fun i ↦ by
      rw [coord_comp_powerMap, coord_tuple, coord_tuple]
    apply CartesianMonoidalCategory.hom_ext <;> simp [s, W, this]
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace W.hom
  have : QuasiSeparatedSpace W.left := quasiSeparatedSpace_of_quasiSeparated W.hom
  obtain ⟨z, hz⟩ := exists_isGenerator_of_invariantSections hL q σ hσ hfun (snd W T).left
    (surjective_app_snd (IsPullback.of_hasPullback W.hom T.hom)
      (bijective_appTop_of_universallyClosed W.hom) s.left hs ⊤)
    s.left hs (fun e ↦ congrArg CommaMorphism.left (hd e)) (isGenerator_of_iso_unit t)
  exact ⟨hz.exists_iso_unit.choose⟩

end AlgebraicGeometry
