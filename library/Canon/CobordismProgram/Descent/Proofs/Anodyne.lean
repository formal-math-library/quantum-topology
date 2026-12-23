import Canon.CobordismProgram.Descent.Proofs.Fibrewise

/-!
# Base changes of anodyne extensions along sharp maps

Over a simplex the base change of a sharp map along a map is, fibre by fibre, the product with the
base change along the identity. So it carries weak homotopy equivalences over the simplex to weak
homotopy equivalences, in particular horn inclusions, and by a lifting argument every anodyne
extension over any base.

## Main results

* `CobordismProgram.Descent.IsSharp.isWeakEquivalence_reindex_of_anodyne`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {X A A' B : SSet.{u}}

/-- The projection of a product to its second factor is sharp. -/
theorem isSharp_snd (X A : SSet.{u}) : IsSharp (snd X A) := by
  let p := SSet.stdSimplex.isTerminalObj₀.from A
  let q := SSet.stdSimplex.isTerminalObj₀.from X
  refine ((isSharp_toPoint q).toBase p).of_bijective (baseChange.complex p q).ι rfl fun l ↦
    ⟨fun _ _ e ↦ Subtype.ext e, fun z ↦ ⟨⟨z, ?_⟩, rfl⟩⟩
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- Over a simplex, the base change of a sharp map is weakly equivalent to the product with the new
base. -/
theorem IsSharp.isWeakEquivalence_ι_stdSimplex {n : ℕ} {q : X ⟶ Δ[n]} (hq : IsSharp q)
    (a : A ⟶ Δ[n]) : IsWeakEquivalence (baseChange.complex a q).ι := by
  refine (isUniversal_of_fibrewise (f := (baseChange.complex a q).ι) (π := snd X A)
    (show IsSharp (Descent.toBase a q) from hq.toBase a) (isSharp_snd X A) fun t ↦ ?_)
      |>.isWeakEquivalence
  let c : (baseChange.complex t (snd X A) : SSet.{u}) ⟶ X := toSource t _ ≫ fst X A
  have hc : IsWeakEquivalence c := isWeakEquivalence_of_bijective _ fun l ↦ ⟨by
    rintro ⟨⟨⟨x, s⟩, u⟩, hs⟩ ⟨⟨⟨x', s'⟩, u'⟩, hs'⟩ e
    obtain rfl : x = x' := e
    obtain rfl : u = u' :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    obtain rfl : s = s' := Eq.trans hs hs'.symm
    rfl, fun x ↦ ⟨⟨((x, t.app l (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.isTerminalZero.from _))), _), rfl⟩, rfl⟩⟩
  refine hc.of_comp_right ?_
  have hid : IsWeakEquivalence (toSource (𝟙 (Δ[n] : SSet.{u})) q) :=
    have := (isPullback (𝟙 (Δ[n] : SSet.{u})) q).isIso_fst_of_isIso
    isWeakEquivalence_of_isIso _
  exact show IsWeakEquivalence
      (compMap a t q ≫ reindex (t ≫ a) (Category.comp_id _) q ≫ toSource (𝟙 _) q) from
    (isWeakEquivalence_of_bijective _ (compMap_bijective a t q)).comp
      ((hq (𝟙 _) (t ≫ a)).comp hid)

/-- Over a simplex, base change along a sharp map preserves weak homotopy equivalences. -/
theorem IsSharp.isWeakEquivalence_reindex_stdSimplex {n : ℕ} {q : X ⟶ Δ[n]} (hq : IsSharp q)
    {a : A ⟶ Δ[n]} {a' : A' ⟶ Δ[n]} (c : A' ⟶ A) (h : c ≫ a = a') (hc : IsWeakEquivalence c) :
    IsWeakEquivalence (reindex c h q) :=
  (hq.isWeakEquivalence_ι_stdSimplex a).of_comp_right (show IsWeakEquivalence
    ((baseChange.complex a' q).ι ≫ X ◁ c) from
      (hq.isWeakEquivalence_ι_stdSimplex a').comp (hc.tensor_left X))

/-- The exchange of the two coordinates of a base change. -/
def swap (q : X ⟶ B) (π : A ⟶ B) :
    (baseChange.complex q π : SSet.{u}) ⟶ baseChange.complex π q :=
  SSet.Subcomplex.lift ((baseChange.complex q π).ι ≫ lift (snd A X) (fst A X)) (by
    rintro l - ⟨z, rfl⟩
    exact z.2.symm)

/-- The exchange of the two coordinates is bijective. -/
theorem swap_bijective (q : X ⟶ B) (π : A ⟶ B) (l : SimplexCategoryᵒᵖ) :
    Function.Bijective ((swap q π).app l) :=
  Function.bijective_iff_has_inverse.2
    ⟨(swap π q).app l, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Base changes along a sharp map of anodyne extensions are weak homotopy equivalences. -/
theorem IsSharp.isWeakEquivalence_reindex_of_anodyne {q : X ⟶ B} (hq : IsSharp q) {π : A ⟶ B}
    {π' : A' ⟶ B} (i : A' ⟶ A) [Mono i] (h : i ≫ π = π') (hi : SSet.anodyneExtensions i) :
    IsWeakEquivalence (reindex i h q) := by
  suffices IsWeakEquivalence (baseChange.map q i h) by
    refine (isWeakEquivalence_of_bijective _ (swap_bijective q π')).of_comp_left ?_
    exact show IsWeakEquivalence (baseChange.map q i h ≫ swap q π) from
      this.comp (isWeakEquivalence_of_bijective _ (swap_bijective q π))
  refine isWeakEquivalence_of_hasLiftingProperty_pre fun {_ _} j _ W _ ↦ ?_
  let p := (MonoidalClosed.pre j).app W
  have hD : Fibration (SSet.dependentProduct.map (ω := q) p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro C D k hk
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hk
    obtain ⟨n, ⟨m⟩⟩ := hk
    refine ⟨fun {a b} sq ↦ ?_⟩
    let ι := (Λ[n + 1, m] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
    let σ : (Δ[n + 1] : SSet.{u}) ⟶ B := b ≫ SSet.dependentProduct.proj
    have ha : a ≫ SSet.dependentProduct.proj = ι ≫ σ :=
      (congrArg (· ≫ SSet.dependentProduct.proj) sq.w).trans (Category.assoc _ _ _)
    have hw : IsWeakEquivalence (baseChange.map q (π := ι ≫ σ) (π' := σ) ι rfl) := by
      refine (isWeakEquivalence_of_bijective _ (swap_bijective q σ)).of_comp_right ?_
      rw [show baseChange.map q ι rfl ≫ swap q σ = swap q (ι ≫ σ) ≫ reindex ι rfl q from rfl]
      refine (isWeakEquivalence_of_bijective _ (swap_bijective q (ι ≫ σ))).comp ?_
      refine (isWeakEquivalence_of_bijective _ (compMap_bijective σ ι q)).of_comp_left ?_
      have hι : IsWeakEquivalence ι :=
        fun W _ ↦ HomotopyClass.precomp_bijective_of_anodyneExtensions
          (SSet.anodyneExtensions.horn_ι m) W
      exact show IsWeakEquivalence
          (reindex ι (Category.comp_id ι) (Descent.toBase σ q) ≫ compMap σ (𝟙 _) q ≫
            reindex (𝟙 _) (Category.id_comp σ) q) from
        ((hq.toBase σ).isWeakEquivalence_reindex_stdSimplex ι (Category.comp_id ι) hι).comp
          ((isWeakEquivalence_of_bijective _ (compMap_bijective σ (𝟙 _) q)).comp
            (isWeakEquivalence_of_bijective _ fun l ↦
              ⟨fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e :), fun z ↦ ⟨⟨z.1, z.2⟩, rfl⟩⟩))
    have : Mono (baseChange.map q (π := ι ≫ σ) (π' := σ) ι rfl) := by
      have : ∀ l, Mono ((baseChange.map q (π := ι ≫ σ) (π' := σ) ι rfl).app l) := fun l ↦
        (mono_iff_injective _).2
          (map_injective q ι rfl l ((mono_iff_injective _).1 inferInstance))
      exact NatTrans.mono_of_mono_app _
    have := hw.hasLiftingProperty_pre j W
    have sq' : CommSq (SSet.dependentProduct.uncurry _ a ha)
        (baseChange.map q (π := ι ≫ σ) (π' := σ) ι rfl) p
        (SSet.dependentProduct.uncurry σ b rfl) := by
      refine ⟨SSet.dependentProduct.curry_injective _ ?_⟩
      rw [← SSet.dependentProduct.curry_map, SSet.dependentProduct.curry_uncurry, sq.w,
        ← SSet.dependentProduct.comp_curry, SSet.dependentProduct.curry_uncurry]
    refine CommSq.HasLift.mk' ⟨SSet.dependentProduct.curry σ sq'.lift, ?_, ?_⟩
    · rw [SSet.dependentProduct.comp_curry _ rfl, sq'.fac_left,
        SSet.dependentProduct.curry_uncurry]
    · rw [SSet.dependentProduct.curry_map, sq'.fac_right, SSet.dependentProduct.curry_uncurry]
  have hl := hi _ ((HomotopicalAlgebra.fibration_iff _).1 hD)
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (SSet.dependentProduct.curry π' a) i (SSet.dependentProduct.map p)
      (SSet.dependentProduct.curry π b) :=
    ⟨by rw [SSet.dependentProduct.curry_map, sq.w, SSet.dependentProduct.comp_curry i h]⟩
  have hproj : sq'.lift ≫ SSet.dependentProduct.proj = π :=
    congrArg (· ≫ SSet.dependentProduct.proj) sq'.fac_right
  refine CommSq.HasLift.mk'
    ⟨SSet.dependentProduct.uncurry π sq'.lift hproj, SSet.dependentProduct.curry_injective π' ?_,
      SSet.dependentProduct.curry_injective π ?_⟩
  · rw [← SSet.dependentProduct.comp_curry i h, SSet.dependentProduct.curry_uncurry, sq'.fac_left]
  · rw [← SSet.dependentProduct.curry_map, SSet.dependentProduct.curry_uncurry, sq'.fac_right]

end CobordismProgram.Descent
