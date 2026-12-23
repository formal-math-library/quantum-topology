import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.LocalObjects.HomotopyLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange

/-!
# Base change of left anodyne maps

Base change along a map that lifts homotopies from the end `1` carries left anodyne maps to left
anodyne maps: over a left horn the deformation of the simplex into the horn lifts, and the
dependent product of a left fibration along such a map is a left fibration.

## Main results

* `SSet.llp_baseChange_map`: it suffices to check generators.
* `SSet.leftAnodyne_baseChange_map`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite MorphismProperty
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

variable {W T : SSet.{u}} {ω : W ⟶ T}

/-- If base change along `ω` carries the maps of a class `P` into the saturated class of `P`, it
carries the saturated class into itself. -/
theorem llp_baseChange_map {P : MorphismProperty SSet.{u}}
    (hω : ∀ {A B : SSet.{u}} (j : A ⟶ B), P j → ∀ σ : B ⟶ T,
      P.rlp.llp (baseChange.map ω (π := j ≫ σ) j rfl))
    {B B' : SSet.{u}} {i : B ⟶ B'} (hi : P.rlp.llp i) {π : B ⟶ T} {π' : B' ⟶ T}
    (h : i ≫ π' = π) : P.rlp.llp (baseChange.map ω i h) := by
  intro U V f hf
  have hD : P.rlp (dependentProduct.map (ω := ω) f) := by
    intro A A' j hj
    refine ⟨fun {a b} sq => ?_⟩
    let σ : A' ⟶ T := b ≫ dependentProduct.proj
    have ha : a ≫ dependentProduct.proj = j ≫ σ :=
      (congrArg (· ≫ dependentProduct.proj) sq.w).trans (Category.assoc _ _ _)
    have sq' : CommSq (dependentProduct.uncurry _ a ha)
        (baseChange.map ω (π := j ≫ σ) j rfl) f (dependentProduct.uncurry σ b rfl) := by
      refine ⟨dependentProduct.curry_injective _ ?_⟩
      rw [← dependentProduct.curry_map, dependentProduct.curry_uncurry, sq.w,
        ← dependentProduct.comp_curry, dependentProduct.curry_uncurry]
    have := hω j hj σ f hf
    refine CommSq.HasLift.mk' ⟨dependentProduct.curry σ sq'.lift, ?_, ?_⟩
    · rw [dependentProduct.comp_curry _ rfl, sq'.fac_left, dependentProduct.curry_uncurry]
    · rw [dependentProduct.curry_map, sq'.fac_right, dependentProduct.curry_uncurry]
  have hl := hi _ hD
  refine ⟨fun {a b} sq => ?_⟩
  have sq' : CommSq (dependentProduct.curry π a) i (dependentProduct.map f)
      (dependentProduct.curry π' b) :=
    ⟨by rw [dependentProduct.curry_map, sq.w, dependentProduct.comp_curry i h]⟩
  have hproj : sq'.lift ≫ dependentProduct.proj = π' :=
    congrArg (· ≫ dependentProduct.proj) sq'.fac_right
  refine CommSq.HasLift.mk'
    ⟨dependentProduct.uncurry π' sq'.lift hproj, dependentProduct.curry_injective π ?_,
      dependentProduct.curry_injective π' ?_⟩
  · rw [← dependentProduct.comp_curry i h, dependentProduct.curry_uncurry, sq'.fac_left]
  · rw [← dependentProduct.curry_map, dependentProduct.curry_uncurry, sq'.fac_right]

/-- Deforming a simplex towards a left horn: at time `0` the vertex after `i` goes to `i`. -/
def leftHornPull {n : ℕ} (i : Fin (n + 2)) :
    (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app _ := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => if (stdSimplex.asOrderHom x.2 k : ℕ) = 0 ∧
        (stdSimplex.asOrderHom x.1 k : ℕ) = i + 1 then i else stdSimplex.asOrderHom x.1 k,
      fun a b hab => by
        have h₁ : (stdSimplex.asOrderHom x.1 a : ℕ) ≤ stdSimplex.asOrderHom x.1 b :=
          Fin.val_le_of_le ((stdSimplex.asOrderHom x.1).monotone hab)
        have h₂ : (stdSimplex.asOrderHom x.2 a : ℕ) ≤ stdSimplex.asOrderHom x.2 b :=
          Fin.val_le_of_le ((stdSimplex.asOrderHom x.2).monotone hab)
        simp only [Fin.le_def]
        split_ifs <;> omega⟩)
  naturality _ _ _ := rfl

/-- Deforming ends at the identity. -/
theorem ι₁_leftHornPull {n : ℕ} (i : Fin (n + 2)) :
    ι₁ ≫ leftHornPull.{u} i = 𝟙 (Δ[n + 1] : SSet.{u}) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_
  apply stdSimplex.objEquiv.injective
  ext k
  change ((if ((1 : Fin 2) : ℕ) = 0 ∧ (stdSimplex.asOrderHom y k : ℕ) = i + 1 then i
    else stdSimplex.asOrderHom y k : Fin (n + 2)) : ℕ) = (stdSimplex.asOrderHom y k : ℕ)
  rw [if_neg fun h => Nat.one_ne_zero h.1]

/-- Deforming starts in the horn. -/
theorem range_ι₀_leftHornPull {n : ℕ} (i : Fin (n + 2)) (hi : i < Fin.last (n + 1)) :
    Subcomplex.range (ι₀ ≫ leftHornPull.{u} i) ≤ Λ[n + 1, i] := by
  rintro m _ ⟨x, rfl⟩
  refine mem_horn_of_missing _ ⟨i.1 + 1, by simp [Fin.lt_def] at hi; omega⟩
    (fun e => by simpa using congrArg Fin.val e) fun k => ?_
  change (if ((0 : Fin 2) : ℕ) = 0 ∧ (stdSimplex.asOrderHom x k : ℕ) = i + 1 then i
    else stdSimplex.asOrderHom x k : Fin (n + 2)) ≠ _
  split_ifs with h
  · exact fun e => by simpa using congrArg Fin.val e
  · exact fun e => h ⟨rfl, congrArg Fin.val e⟩

/-- Deforming keeps the horn. -/
theorem range_horn_leftHornPull {n : ℕ} (i : Fin (n + 2)) :
    Subcomplex.range ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ leftHornPull i) ≤
      Λ[n + 1, i] := by
  rintro m _ ⟨⟨x, e⟩, rfl⟩
  obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn x.2
  refine mem_horn_of_missing _ c hc fun k => ?_
  change (if _ then i else stdSimplex.asOrderHom x.1 k) ≠ c
  split_ifs
  exacts [hc.symm, h k]

/-- **Base change along a map that lifts homotopies from the end `1` carries left anodyne maps to
left anodyne maps.** -/
theorem leftAnodyne_baseChange_map (hω : InfinityCat.LiftsHomotopiesFromOne ω)
    {B B' : SSet.{u}} {i : B ⟶ B'} (hi : leftAnodyne i) {π : B ⟶ T} {π' : B' ⟶ T}
    (h : i ≫ π' = π) : leftAnodyne (baseChange.map ω i h) := by
  refine llp_baseChange_map (P := leftHornInclusions) ?_ hi h
  rintro _ _ _ ⟨a, ha⟩ σ
  rename_i n
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, a]
  let E := baseChange.complex ω σ
  let pr : (E : SSet.{u}) ⟶ Δ[n + 1] := E.ι ≫ fst _ _
  let g : ((⊥ : (E : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ W :=
    fst _ _ ≫ (⊥ : (E : SSet.{u}).Subcomplex).ι ≫ E.ι ≫ snd _ _
  obtain ⟨Φ, -, hΦ₁, hΦ⟩ := hω ⊥ (pr ▷ Δ[1] ≫ leftHornPull a ≫ σ) g (E.ι ≫ snd _ _)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim)
    (by
      rw [ι₁_comp_assoc, reassoc_of% (ι₁_leftHornPull.{u} a)]
      exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => z.2.symm)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim)
  let H : (E : SSet.{u}) ⊗ Δ[1] ⟶ E := Subcomplex.lift (lift (pr ▷ Δ[1] ≫ leftHornPull a) Φ) (by
    rintro m _ ⟨z, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) z).symm)
  let r : (E : SSet.{u}) ⟶ baseChange.complex ω (Λ.ι ≫ σ) :=
    Subcomplex.lift (lift (pr ≫ Subcomplex.lift (ι₀ ≫ leftHornPull a)
      (range_ι₀_leftHornPull a ha)) (ι₀ ≫ Φ)) (by
      rintro m _ ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) (ι₀.app m z)).symm)
  let j := baseChange.map ω (π := Λ.ι ≫ σ) Λ.ι rfl
  let L : SSet.{u} := baseChange.complex ω (Λ.ι ≫ σ)
  let HL : L ⊗ Δ[1] ⟶ L := Subcomplex.lift
    (lift (((baseChange.complex ω (Λ.ι ≫ σ)).ι ≫ fst _ _) ▷ Δ[1] ≫
      Subcomplex.lift _ (range_horn_leftHornPull a)) (j ▷ Δ[1] ≫ Φ)) (by
      rintro m _ ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) ((j ▷ Δ[1]).app m z)).symm)
  have : Mono (baseChange.complex ω (Λ.ι ≫ σ)).ι := inferInstanceAs (Mono (Subfunctor.ι _))
  have : Mono j := by
    refine (NatTrans.mono_iff_mono_app j).2 fun m => (mono_iff_injective _).2 fun x y e => ?_
    have e₁ : x.1.1.1 = y.1.1.1 := congrArg (fun w => w.1.1) e
    have e₂ : x.1.2 = y.1.2 := congrArg (fun w => w.1.2) e
    exact Subtype.ext (Prod.ext (Subtype.ext e₁) e₂)
  refine leftAnodyne_of_deformation j r H HL ?_ ?_ ?_
  · ext m z ; rfl
  · rw [← cancel_mono E.ι, Category.assoc, Category.id_comp]
    change ι₁ ≫ lift (pr ▷ Δ[1] ≫ leftHornPull a) Φ = E.ι
    rw [CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, ι₁_leftHornPull, hΦ₁]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [pr]) (by simp)
  · ext m z ; rfl

end SSet
