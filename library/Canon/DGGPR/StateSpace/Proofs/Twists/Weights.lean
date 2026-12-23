/-
The weights of fillings with glued mapping cylinders.
-/
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.DGGPR.StateSpace.Proofs.Handle.TurnActs
import Canon.DGGPR.StateSpace.Proofs.Presentation.Finite
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedFilling
import Canon.Lemmas.Bordism.IntersectionFormEnds

/-!
# The weight of a turned filling

Adding `n` to the weight multiplies the values and the classes by `(D / dm) ^ n`, and the weight
that gluing a cylinder gives a filling does not depend on the colours.  So a diffeomorphism that
moves the fillings to ones with the classes of turned coupons turns classes.

## Main results

* `FieldTheoryResults.DGGPR.classOf_weight`.
* `FieldTheoryResults.DGGPR.turnsClasses_of_movedFilling`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory TensorCat Canon.SpinTQFT DGGPR
  DGGPR.Universal DGGPR.Spanning DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hδ : D / dm ≠ 0) {L : CobordismLaws C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hZ hδ in
/-- Adding to the weight multiplies the value. -/
theorem value_weight (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (n : ℤ) :
    Z { X with weight := X.weight + n } = (D / dm) ^ n * Z X := by
  rw [hZ.parts, hZ.parts X, ← mul_assoc, ← zpow_add₀ hδ, add_comm n X.weight]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hδ in
/-- **Adding to the weight multiplies the class.** -/
theorem classOf_weight {T : Cob L} (hT : HasProjectivePoints T.surface)
    (W : DecoratedCobordism DecoratedSurface.empty T.surface) (hW : W.IsAdmissible) (n : ℤ) :
    (pointedKernel (value (L := L) hZ.congr)).classOf
        (Cob.homMk (S := 𝟙_ (Cob L)) { W with weight := W.weight + n } hW) =
      (D / dm) ^ n • (pointedKernel (value (L := L) hZ.congr)).classOf
        (Cob.homMk (S := 𝟙_ (Cob L)) W hW) := by
  refine (bijective_toUniversal (τ := value (L := L) hZ.congr)
    (P := fun T : Cob L => HasProjectivePoints T.surface) hT).1 ?_
  rw [map_smul, toUniversal_classOf, toUniversal_classOf]
  refine Space.ext_evaluate fun y => ?_
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk y
  rw [map_smul, Space.evaluate_vector, Space.evaluate_vector, smul_eq_mul]
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing W N
  have hX' : DecoratedCobordism.IsGluing
      ({ W with weight := W.weight + n } : DecoratedCobordism _ _) N
      { X with weight := X.weight + n } := by
    obtain ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, hw⟩ := hX
    refine ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, ?_⟩
    show X.weight + n = W.weight + n + N.weight - _
    rw [hw]
    ring
  refine (congrArg (value hZ.congr) (Cob.homMk_comp (L := L) (S := 𝟙_ (Cob L)) (U := 𝟙_ (Cob L))
    (M := ({ W with weight := W.weight + n } : DecoratedCobordism _ _)) hW hN
      (hX'.isAdmissible hW hN) hX')).trans ((value_weight hZ hδ X n).trans ?_)
  exact congrArg ((D / dm) ^ n * ·) (congrArg (value hZ.congr)
    (Cob.homMk_comp (L := L) (S := 𝟙_ (Cob L)) (U := 𝟙_ (Cob L)) hW hN
      (hX.isAdmissible hW hN) hX)).symm

variable {g : ℕ} {s : Shrink} {row : List (C × Bool)}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The weight of the gluings of a cylinder to fillings does not depend on the colours. -/
theorem exists_weight_gluing
    (N : DecoratedCobordism (rowSurface g s row) (rowSurface g s row)) :
    ∃ n : ℤ, ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X))
      (W : DecoratedCobordism DecoratedSurface.empty (rowSurface g s row)),
      (rowFilling g s row X φ).IsGluing N W → W.weight = n := by
  by_cases h : ∃ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X))
      (W : DecoratedCobordism DecoratedSurface.empty (rowSurface g s row)),
      (rowFilling g s row X φ).IsGluing N W
  · obtain ⟨X₀, φ₀, W₀, hW₀⟩ := h
    refine ⟨W₀.weight, fun X φ W hW => ?_⟩
    obtain ⟨_, _, _, _, _, _, β, hβ, hw⟩ := hW
    obtain ⟨_, _, _, _, _, _, β₀, hβ₀, hw₀⟩ := hW₀
    obtain rfl := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ₀
    exact hw.trans hw₀.symm
  · exact ⟨0, fun X φ W hW => absurd ⟨X, φ, W, hW⟩ h⟩

variable (i) in
include hδ in
/-- **Turned classes from moved fillings.** A diffeomorphism whose moved fillings have the classes
of fillings that read as the readings followed by `A` turns classes. -/
theorem turnsClasses_of_movedFilling (G : (isProjective C).FullSubcategory)
    {A : BraidRep.tensorPow F (g + 1) ⟶ BraidRep.tensorPow F (g + 1)} (ψ : HandlebodyDiffeo g)
    (hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ)
    (hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w)
    {f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier}
    (hf : (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f)
    (hbd : ∀ y, ψ ((Handlebody.bordism g).outEnd y) = (Handlebody.bordism g).outEnd (f y))
    {N : DecoratedCobordism (rowSurface g (Shrink.half true) (fingerRow G.obj))
      (rowSurface g (Shrink.half true) (fingerRow G.obj))} (hN : N.IsAdmissible)
    (hNf : N.IsMappingCylinder f)
    (h : ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow G.obj) X)),
      ∃ φ', couponReading k i g (fingerRow G.obj) X φ' =
          couponReading k i g (fingerRow G.obj) X φ ≫ A ∧
        (pointedKernel (value (L := L) hZ.congr)).classOf
            (Cob.homMk (S := 𝟙_ (Cob L)) (T := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩)
              (movedFilling g (Shrink.half true) (fingerRow G.obj) X φ ψ hψ hfix)
              (isAdmissible_movedFilling
                (isAdmissible_rowFilling (.inl (exists_projective_fingerRow G.property))))) =
          rowClass L (value hZ.congr) g (Shrink.half true)
            (exists_projective_fingerRow G.property) X φ') :
    TurnsClasses (τ := value (L := L) hZ.congr) i G (Cob.homMk (L := L)
      (S := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩)
      (T := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩) N hN) A := by
  have hrow := exists_projective_fingerRow G.property
  obtain ⟨n, hn⟩ := exists_weight_gluing (g := g) N
  refine ⟨(D / dm) ^ n, zpow_ne_zero _ hδ, fun X φ => ?_⟩
  obtain ⟨φ', hr, hcl⟩ := h X φ
  refine ⟨X, φ', hr, ?_⟩
  have hW : (rowFilling g (Shrink.half true) (fingerRow G.obj) X φ).IsAdmissible :=
    isAdmissible_rowFilling (.inl hrow)
  obtain ⟨W, hg⟩ := DecoratedCobordism.exists_isGluing
    (rowFilling g (Shrink.half true) (fingerRow G.obj) X φ) N
  have hWa := hg.isAdmissible hW hN
  set T : Cob L := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩
  set W₀ : DecoratedCobordism DecoratedSurface.empty
    (rowSurface g (Shrink.half true) (fingerRow G.obj)) := { W with weight := 0 }
  have hW₀ : W₀.IsAdmissible := hWa
  have e : W = { W₀ with weight := W₀.weight + n } := by
    show W = { W with weight := 0 + n }
    rw [zero_add, ← hn X φ W hg]
  rw [← hcl, rowClass, Canon.FillingKernel.map_classOf]
  refine ((congrArg _ (Cob.homMk_comp (S := 𝟙_ (Cob L)) (T := T) (U := T) hW hN hWa hg)).trans
    ?_).trans ((classOf_weight hZ hδ (T := T) (hasProjectivePoints_rowSurface hrow) W₀ hW₀
      n).trans (congrArg (fun x => (D / dm) ^ n • (pointedKernel _).classOf x)
        (Cob.homMk_congr (S := 𝟙_ (Cob L)) (T := T) hW₀
          (isAdmissible_movedFilling (hψ := hψ) (hfix := hfix) hW)
          (isDiffeomorphic_gluing_movedFilling hf hbd hNf hg))))
  exact congrArg _ (Cob.homMk_congr (S := 𝟙_ (Cob L)) (T := T) _ _
    (e ▸ DecoratedCobordism.isDiffeomorphic_refl W))

end FieldTheoryResults.DGGPR

end
