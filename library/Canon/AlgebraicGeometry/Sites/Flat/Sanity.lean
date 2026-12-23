import Canon.AlgebraicGeometry.Sites.Flat

universe u

open CategoryTheory MorphismProperty

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

section Helpers

variable {P : MorphismProperty Scheme.{u}} [P.IsMultiplicative] [P.RespectsIso]
  [P.IsStableUnderBaseChange] {S : Scheme.{u}}

/-- In the small site of `P`-schemes over `S` with `P`-coverings, the empty sieve covers `U`
exactly when `U` is empty. -/
private theorem bot_mem_smallGrothendieckTopology_iff (U : P.Over ⊤ S) :
    (⊥ : Sieve U) ∈ S.smallGrothendieckTopology P U ↔ IsEmpty U.left := by
  have := locallyCoverDense_of_le S (le_refl P)
  rw [Functor.mem_restrictedTopology_iff, Sieve.functorPushforward_bot,
    mem_overGrothendieckTopology]
  constructor
  · rintro ⟨𝒰, _, hle⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨i, y, -⟩ := 𝒰.exists_eq x
    exact hle _ _ ⟨i⟩
  · intro h
    let 𝒰 : Cover.{u} (precoverage P) U.left :=
      Cover.mkOfCovers PEmpty.{u + 1} (fun i => i.elim) (fun i => i.elim)
        (fun x => (h.false x).elim) (fun i => i.elim)
    let : 𝒰.Over S := { over := fun i => i.elim, isOver_map := fun i => i.elim }
    exact ⟨𝒰, this, fun _ _ ⟨i⟩ => i.elim⟩

/-- In the small site of `Q`-schemes over `S` with `P`-coverings, a surjective `P`-morphism
`f : V ⟶ U` generates a covering sieve of `U`. -/
private theorem generate_singleton_mem_smallGrothendieckTopology {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderComposition] {U V : Q.Over ⊤ S} (f : V ⟶ U) (hf : P f.left) [Surjective f.left] :
    Sieve.generate (Presieve.singleton f) ∈ S.smallGrothendieckTopology P U := by
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [mem_overGrothendieckTopology]
  let 𝒰 : Cover.{u} (precoverage P) U.left :=
    Cover.mkOfCovers PUnit.{u + 1} (fun _ => V.left) (fun _ => f.left)
      (fun x => ⟨⟨⟩, Surjective.surj (f := f.left) x⟩) (fun _ => hf)
  let (i : 𝒰.I₀) : (𝒰.X i).Over S := ⟨V.hom⟩
  let : 𝒰.Over S :=
    { over := inferInstance
      isOver_map := fun _ => { comp_over := by exact MorphismProperty.Over.w f } }
  refine ⟨𝒰, this, ?_⟩
  rintro _ _ ⟨i⟩
  exact ⟨V, f, 𝟙 _, ⟨V, 𝟙 V, f, Presieve.singleton_self f, Category.id_comp f⟩, by cat_disch⟩

end Helpers

private instance : MorphismProperty.IsMultiplicative @AlgebraicGeometry.Smooth :=
  { id_mem _ := inferInstance
    comp_mem f g hf hg := MorphismProperty.comp_mem _ f g hf hg }

variable (X : Scheme.{u})

/-- Every object `U → X` of `X_qf` is flat with finite fibres: for each point `x` of `X`, the
fibre of `U → X` over `x` is a finite set. -/
theorem FlatQuasiFinite.flat_and_finite_preimage_singleton (U : X.FlatQuasiFinite) (x : X) :
    Flat U.hom ∧ (U.hom ⁻¹' {x}).Finite := by
  obtain ⟨⟨⟨hfl, hlqf⟩, hqc⟩, -⟩ := U.prop
  exact ⟨hfl, U.hom.finite_preimage_singleton x⟩

/-- In `X_qf`, the empty family covers an object `U` exactly when `U` is the empty scheme. -/
theorem bot_mem_smallFpqfTopology_iff (U : X.FlatQuasiFinite) :
    (⊥ : Sieve U) ∈ X.smallFpqfTopology U ↔ IsEmpty U.left :=
  bot_mem_smallGrothendieckTopology_iff U

/-- In `X_qf`, a single surjective flat quasi-compact `X`-morphism `f : V ⟶ U` generates a covering
sieve of `U`. (It is automatically locally of finite type and locally quasi-finite.) -/
theorem generate_singleton_mem_smallFpqfTopology {U V : X.FlatQuasiFinite} (f : V ⟶ U)
    [Flat f.left] [QuasiCompact f.left] [Surjective f.left] :
    Sieve.generate (Presieve.singleton f) ∈ X.smallFpqfTopology U := by
  obtain ⟨⟨⟨-, hV⟩, -⟩, hV'⟩ := V.prop
  have : LocallyQuasiFinite (f.left ≫ U.hom) := by rw [MorphismProperty.Over.w f]; exact hV
  have : LocallyOfFiniteType (f.left ≫ U.hom) := by rw [MorphismProperty.Over.w f]; exact hV'
  have : LocallyQuasiFinite f.left := .of_comp f.left U.hom
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left U.hom
  exact generate_singleton_mem_smallGrothendieckTopology f
    ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

/-- Every object `U → X` of `X_sm` is flat and locally of finite presentation over `X`. -/
theorem Smooth.flat_and_locallyOfFinitePresentation (U : X.Smooth) :
    Flat U.hom ∧ LocallyOfFinitePresentation U.hom := by
  have : AlgebraicGeometry.Smooth U.hom := U.prop
  exact ⟨inferInstance, inferInstance⟩

/-- In `X_sm`, the empty family covers an object `U` exactly when `U` is the empty scheme. -/
theorem bot_mem_smallSmoothTopology_iff (U : X.Smooth) :
    (⊥ : Sieve U) ∈ X.smallSmoothTopology U ↔ IsEmpty U.left :=
  bot_mem_smallGrothendieckTopology_iff U

/-- In `X_sm`, a single surjective smooth `X`-morphism `f : V ⟶ U` generates a covering sieve
of `U`. -/
theorem generate_singleton_mem_smallSmoothTopology {U V : X.Smooth} (f : V ⟶ U)
    [AlgebraicGeometry.Smooth f.left] [Surjective f.left] :
    Sieve.generate (Presieve.singleton f) ∈ X.smallSmoothTopology U :=
  generate_singleton_mem_smallGrothendieckTopology (P := @AlgebraicGeometry.Smooth) f ‹_›

end AlgebraicGeometry.Scheme
