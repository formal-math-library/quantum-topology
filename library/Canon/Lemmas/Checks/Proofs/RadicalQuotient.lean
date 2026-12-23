/-
The spaces of a Reshetikhin–Turaev theory as quotients by right radicals.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereLine
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction

/-!
# The spaces of a Reshetikhin–Turaev theory

The invariant `τ` of closed cobordisms with coloured ribbon graphs pairs the cobordisms out of the
empty surface into a surface `S` with those from `S` into the empty surface, by gluing.  The space
of `S` in a Reshetikhin–Turaev theory is the free space on the former modulo the right radical of
this pairing, and cobordisms act on it by gluing.  Conversely these quotients are the spaces of a
theory.

## Main definitions

* `DefectTQFT.IsClosedInvariant θ D τ`: `τ` is the invariant of closed cobordisms.
* `DefectTQFT.IsRadicalQuotient τ obj map`: the spaces are the quotients by the right radicals.

## Main results

* `DefectTQFT.IsClosedInvariant.unique`: there is at most one such invariant.
* `DefectTQFT.RTTheory.exists_isRadicalQuotient`: the spaces of a theory are these quotients.
* `DefectTQFT.exists_isGraphTQFT_iff_isRadicalQuotient`: the theories are exactly these quotients.
-/

open CategoryTheory MonoidalCategory DGGPR ReshetikhinTuraev RibbonGraphB
open FurtherTheory.FRSCorrelator

noncomputable section

universe v w w' u

namespace DefectTQFT

section Invariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The **invariant `τ(M, n)` of closed cobordisms** with coloured ribbon graphs.  On a connected
one it is the number that every surgery presentation gives, and there is such a presentation.  The
number of a disjoint union, which is the composite along the empty surface, is the product of those
of its parts, and the empty manifold with the weight `n` has the number `δ^n`.

See more: cmrss-reshetikhin-turaev-tqfts p.13 -/
structure IsClosedInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k)
    (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k) : Prop where
  /-- Connected manifolds have the number of their surgery presentations. -/
  connected : ∀ X, ConnectedSpace X.toBordismB.carrier →
    ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
      ∀ z, IsGraphInvariant k θ D T X.weight z ↔ z = τ X
  /-- Numbers of disjoint unions are products. -/
  union : ∀ M N X, DecoratedCobordism.IsGluing M N X → τ X = τ M * τ N
  /-- The empty manifold has a power of the anomaly. -/
  empty : ∀ X, IsEmpty X.toBordismB.carrier → τ X = anomalyFactor k θ D X.weight

/-- There is at most one invariant of closed cobordisms. -/
theorem IsClosedInvariant.unique
    {τ τ' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k} (h : IsClosedInvariant θ D τ) (h' : IsClosedInvariant θ D τ') :
    τ = τ' := by
  refine funext fun X => closed_induction (motive := fun Y => τ Y = τ' Y) (fun Y hY => ?_)
    (fun Y hY => ?_) (fun P Q Y hg hP hQ => ?_) X
  · rw [h.empty Y hY, h'.empty Y hY]
  · obtain ⟨T, hT, hz⟩ := h.connected Y hY
    obtain ⟨T', hT', hz'⟩ := h'.connected Y hY
    obtain rfl : T' = T := InManifold.ext_figure (Eq.trans hT' hT.symm)
    exact (hz' _).1 ((hz _).2 rfl)
  · rw [h.union P Q Y hg, h'.union P Q Y hg, hP, hQ]

end Invariant

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A theory gives the empty manifold with the weight `n` the number `δ^n`. -/
theorem RTTheory.closed_of_isEmpty (Z : RTTheory k θ D)
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hM : IsEmpty M.toBordismB.carrier) :
    Z.unit.hom ≫ Z.map M ≫ Z.unit.inv =
      anomalyFactor k θ D M.weight • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨c, hc⟩ := MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  suffices h : (c : k) = D / TensorCat.gaussSum k θ (-1) by
    rw [DefectTQFT.map_of_isEmpty Z.isGraphTQFT.1 (fun X n => hc X n) M hM,
      Units.val_zpow_eq_zpow_val, h, anomalyFactor]
  have hX (n : ℤ) : Z.unit.hom ≫ Z.map (MappingCylinder.reweight plainProduct n) ≫ Z.unit.inv =
      anomalyFactor k θ D n • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
    obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      (MappingCylinder.reweight plainProduct n)
      (inferInstanceAs (ConnectedSpace CGP.Keychain.Space))
    obtain rfl : T = InManifold.void CGP.Keychain.orientation :=
      InManifold.ext_figure ((Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans
        (InManifold.void_figure _).symm)
    have hD : D ≠ 0 := fun h0 =>
      ((TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hz.1.1.1
        hz.1.2).1 hz.1.1).1 (by rw [← hz.2.1, h0]; simp)
    exact (hval 1 (isGraphInvariant_void hz.1.1 hz.1.2 hz.2.1 hD)).trans (by rw [mul_one]; rfl)
  have h0 : Z.unit.hom ≫ Z.map plainProduct ≫ Z.unit.inv = 𝟙 (𝟙_ (ModuleCat.{v} k)) :=
    (hX 0).trans (by rw [anomalyFactor, zpow_zero, one_smul])
  have h1 := hX 1
  rw [hc, Linear.smul_comp, Linear.comp_smul, h0, anomalyFactor, zpow_one] at h1
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h1
  change ((c ^ (1 - 0 : ℤ) : kˣ) : k) * 1 = _ * 1 at h2
  rwa [sub_zero, zpow_one, mul_one, mul_one] at h2

/-- **The spaces and maps of the source** for the invariant `τ` of closed cobordisms.  Let `β` pair
the free space on the cobordisms `M' : S → ∅` with the free space on the cobordisms `M : ∅ → S` by
`β(M', M) = τ(M' ∘ M)`.  The space of `S` is the quotient of the second space by the right radical
of `β`, the combinations that pair to zero with everything, and the map of a cobordism takes the
class of `H` to the class of its composite with `H`.

See more: cmrss-reshetikhin-turaev-tqfts p.13 -/
def IsRadicalQuotient (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k) (obj : DecoratedSurface C → ModuleCat.{v} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)) : Prop :=
  ∃ β : ∀ S : DecoratedSurface C, (DecoratedCobordism S DecoratedSurface.empty →₀ k) →ₗ[k]
      (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] k,
    (∀ (S : DecoratedSurface C) (M' : DecoratedCobordism S DecoratedSurface.empty)
      (M : DecoratedCobordism DecoratedSurface.empty S) (X), M.IsGluing M' X →
        β S (.single M' 1) (.single M 1) = τ X) ∧
    ∃ e : ∀ S : DecoratedSurface C,
        ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸ LinearMap.ker (β S).flip) ≃ₗ[k] obj S,
      ∀ (S T : DecoratedSurface C) (M : DecoratedCobordism S T)
        (H : DecoratedCobordism DecoratedSurface.empty S) (X), H.IsGluing M X →
          (map M).hom (e S (Submodule.Quotient.mk (.single H 1))) =
            e T (Submodule.Quotient.mk (.single X 1))

/-- **The spaces of a Reshetikhin–Turaev theory** are those of the source: the quotients of the free
spaces on the cobordisms out of the empty surface by the right radicals of the pairing by the
invariant of closed cobordisms. -/
theorem RTTheory.exists_isRadicalQuotient (Z : RTTheory k θ D) :
    ∃ τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k, IsClosedInvariant θ D τ ∧ IsRadicalQuotient τ Z.obj Z.map := by
  have hU := Z.isGraphTQFT.2.1
  let τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k := fun X => Z.unit.inv.hom ((Z.unit.hom ≫ Z.map X).hom (1 : k))
  have hτ (X) (z : k) (h : Z.unit.hom ≫ Z.map X ≫ Z.unit.inv = z • 𝟙 (𝟙_ (ModuleCat.{v} k))) :
      τ X = z := by
    have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h
    exact h1.trans (mul_one z)
  let v (S : DecoratedSurface C) := cobordismVector k Z.map Z.unit S
  let β (S : DecoratedSurface C) : (DecoratedCobordism S DecoratedSurface.empty →₀ k) →ₗ[k]
      (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] k :=
    Finsupp.linearCombination k fun N => Z.unit.inv.hom ∘ₗ (Z.map N).hom ∘ₗ v S
  have hv (S : DecoratedSurface C) (H) : v S (.single H 1) = (Z.unit.hom ≫ Z.map H).hom (1 : k) :=
    (Finsupp.linearCombination_single ..).trans (one_smul ..)
  have hβ (S : DecoratedSurface C) (N) (c) :
      β S (.single N 1) c = Z.unit.inv.hom ((Z.map N).hom (v S c)) := by
    simp [β]
  have hker (S : DecoratedSurface C) : LinearMap.ker (β S).flip = LinearMap.ker (v S) := by
    refine Submodule.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · refine SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU _ fun N => ?_
      have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hc) (.single N 1)
      rw [LinearMap.flip_apply, hβ] at h
      exact (map_eq_zero_iff _ Z.unit.symm.toLinearEquiv.injective).1 h
    · refine LinearMap.mem_ker.2 (Finsupp.lhom_ext' fun N => LinearMap.ext_ring ?_)
      change β S (.single N 1) c = 0
      rw [hβ, LinearMap.mem_ker.1 hc, map_zero, map_zero]
  refine ⟨τ, ⟨fun X hX => ?_, fun M N X hX => ?_, fun X hX => hτ X _ (Z.closed_of_isEmpty X hX)⟩, β,
    fun S M' M X hX => ?_, fun S => (Submodule.quotEquivOfEq _ _ (hker S)).trans
      ((v S).quotKerEquivOfSurjective (hU.surjective_vector S)), fun S T M H X hX => ?_⟩
  · obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := Z.isGraphTQFT.2.2 X hX
    refine ⟨T, hT, fun z' => ⟨fun h => (hτ X z' (hval z' h)).symm, ?_⟩⟩
    rintro rfl
    rwa [hτ X z (hval z hz)]
  · have h : Z.unit.hom ≫ Z.map X ≫ Z.unit.inv = (Z.unit.hom ≫ Z.map M ≫ Z.unit.inv) ≫
        Z.unit.hom ≫ Z.map N ≫ Z.unit.inv := by
      simp [Z.isGraphTQFT.1.map_comp M N X hX]
    rw [hU.map_closed M, hU.map_closed N] at h
    exact hτ X _ (h.trans (by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id]))
  · rw [hβ, hv]
    exact congrArg Z.unit.inv.hom (hU.map_vector M M' X hX)
  · change (Z.map M).hom (v S (.single H 1)) = v T (.single X 1)
    rw [hv, hv]
    exact hU.map_vector H M X hX

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A functor on decorated cobordisms stays one when its spaces are replaced by isomorphic ones. -/
theorem isGraphFunctor_of_iso {V : Type w} [Category.{w'} V] [MonoidalCategory V]
    [BraidedCategory V] {obj obj' : DecoratedSurface C → V}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ V ≅ obj DecoratedSurface.empty} (h : IsGraphFunctor obj map μ ε)
    (Φ : ∀ S, obj S ≅ obj' S)
    (hΦ : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      map M ≫ (Φ T).hom = (Φ S).hom ≫ map' M) :
    IsGraphFunctor obj' map'
      (fun S T => ((Φ S).symm ⊗ᵢ (Φ T).symm) ≪≫ μ S T ≪≫ Φ (S.sum T)) (ε ≪≫ Φ _) := by
  have hμ (S T : DecoratedSurface C) : ((Φ S).hom ⊗ₘ (Φ T).hom) ≫
      (((Φ S).symm ⊗ᵢ (Φ T).symm) ≪≫ μ S T ≪≫ Φ (S.sum T)).hom =
        (μ S T).hom ≫ (Φ (S.sum T)).hom := by
    simp [tensorHom_comp_tensorHom_assoc]
  generalize hν : (fun S T => ((Φ S).symm ⊗ᵢ (Φ T).symm) ≪≫ μ S T ≪≫ Φ (S.sum T)) = ν
  replace hμ (S T : DecoratedSurface C) : ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (ν S T).hom =
      (μ S T).hom ≫ (Φ (S.sum T)).hom := hν ▸ hμ S T
  exact {
    map_comp {S T U} M₁ M₂ X hX := by
      rw [← cancel_epi (Φ S).hom, ← hΦ, h.map_comp M₁ M₂ X hX, Category.assoc, hΦ,
        reassoc_of% hΦ M₁]
    μ_natural {S T S' T'} M M' X hX := by
      rw [← cancel_epi ((Φ S).hom ⊗ₘ (Φ S').hom), reassoc_of% hμ S S', ← hΦ,
        ← reassoc_of% h.μ_natural M M' X hX, tensorHom_comp_tensorHom_assoc, ← hΦ, ← hΦ,
        ← tensorHom_comp_tensorHom_assoc, hμ]
    map_congr {S T} M M' hM := by
      rw [← cancel_epi (Φ S).hom, ← hΦ, ← hΦ, h.map_congr M M' hM]
    map_id S I hI := by
      rw [← cancel_epi (Φ S).hom, ← hΦ, h.map_id S I hI, Category.id_comp, Category.comp_id]
    associativity S T U A hA := by
      have e₁ : (μ S T).hom ≫ (Φ _).hom ⊗ₘ (Φ U).hom =
          (μ S T).hom ▷ obj U ≫ ((Φ _).hom ⊗ₘ (Φ U).hom) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      have e₂ : (Φ S).hom ⊗ₘ (μ T U).hom ≫ (Φ _).hom =
          obj S ◁ (μ T U).hom ≫ ((Φ S).hom ⊗ₘ (Φ _).hom) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      rw [← cancel_epi (((Φ S).hom ⊗ₘ (Φ T).hom) ⊗ₘ (Φ U).hom), associator_naturality_assoc,
        ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, hμ, hμ, Category.comp_id, Category.comp_id, e₁, e₂,
        Category.assoc, Category.assoc, reassoc_of% hμ (S.sum T) U, hμ, ← hΦ,
        reassoc_of% h.associativity S T U A hA]
    left_unitality S L hL := by
      have e : 𝟙_ V ◁ (Φ S).hom ≫ (ε ≪≫ Φ _).hom ▷ obj' S =
          ε.hom ▷ obj S ≫ ((Φ _).hom ⊗ₘ (Φ S).hom) := by
        rw [← tensorHom_id, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom]
        simp
      rw [← cancel_epi (𝟙_ V ◁ (Φ S).hom), leftUnitor_naturality, reassoc_of% e,
        reassoc_of% hμ, ← hΦ, h.left_unitality S L hL]
      simp
    right_unitality S R hR := by
      have e : (Φ S).hom ▷ 𝟙_ V ≫ obj' S ◁ (ε ≪≫ Φ _).hom =
          obj S ◁ ε.hom ≫ ((Φ S).hom ⊗ₘ (Φ _).hom) := by
        rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom]
        simp
      rw [← cancel_epi ((Φ S).hom ▷ 𝟙_ V), rightUnitor_naturality, reassoc_of% e,
        reassoc_of% hμ, ← hΦ, h.right_unitality S R hR]
      simp
    braided S T B hB := by
      rw [← cancel_epi ((Φ S).hom ⊗ₘ (Φ T).hom), reassoc_of% hμ S T, ← hΦ,
        reassoc_of% h.braided S T B hB, BraidedCategory.braiding_naturality_assoc, hμ] }

end Transport

/-- **The Reshetikhin–Turaev theory is the one of the source.**  Over an algebraically closed field,
let `D` be a square root of the dimension of the modular category `C`.  Spaces and maps are those of
a Reshetikhin–Turaev theory exactly if they are the quotients by right radicals of the source.

Any two composable cobordisms have a composite, by `DecoratedCobordism.exists_isGluing`. -/
theorem exists_isGraphTQFT_iff_isRadicalQuotient [IsAlgClosed k] (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (obj : DecoratedSurface C → ModuleCat.{v} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)) :
    (∃ μ u, IsGraphTQFT k θ D obj map μ u) ↔
      ∃ τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k, IsClosedInvariant θ D τ ∧ IsRadicalQuotient τ obj map := by
  refine ⟨fun ⟨μ, u, h⟩ => (RTTheory.mk obj map μ u h).exists_isRadicalQuotient, ?_⟩
  rintro ⟨τ, hτ, β, hβ, e, he⟩
  obtain ⟨Z, -⟩ := RT.exists_rtTheory_of_isModular hθ hD
  obtain ⟨τ', hτ', β', hβ', e', he'⟩ := Z.exists_isRadicalQuotient
  obtain rfl := hτ.unique hτ'
  obtain rfl : β = β' := funext fun S => Finsupp.lhom_ext' fun N => LinearMap.ext_ring
    (Finsupp.lhom_ext' fun H => LinearMap.ext_ring (by
      obtain ⟨X, hX⟩ := H.exists_isGluing N
      exact (hβ S N H X hX).trans (hβ' S N H X hX).symm))
  let Φ (S : DecoratedSurface C) : Z.obj S ≅ obj S := ((e' S).symm.trans (e S)).toModuleIso
  have hΦ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
      Z.map M ≫ (Φ T).hom = (Φ S).hom ≫ map M := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨q, rfl⟩ := (e' S).surjective x
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
    refine LinearMap.congr_fun (f := (Φ T).hom.hom ∘ₗ (Z.map M).hom ∘ₗ (e' S).toLinearMap ∘ₗ
      Submodule.mkQ _) (g := (map M).hom ∘ₗ (Φ S).hom.hom ∘ₗ (e' S).toLinearMap ∘ₗ
        Submodule.mkQ _) (Finsupp.lhom_ext' fun H => LinearMap.ext_ring ?_) c
    obtain ⟨X, hX⟩ := H.exists_isGluing M
    have h₁ (U : DecoratedSurface C) (q) : (Φ U).hom.hom (e' U q) = e U q :=
      congrArg (e U) ((e' U).symm_apply_apply q)
    change (Φ T).hom.hom ((Z.map M).hom (e' S (Submodule.Quotient.mk (.single H 1)))) =
      (map M).hom ((Φ S).hom.hom (e' S (Submodule.Quotient.mk (.single H 1))))
    rw [he' S T M H X hX, h₁, h₁, he S T M H X hX]
  have hnum (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) : (Z.unit ≪≫ Φ _).hom ≫ map X ≫ (Z.unit ≪≫ Φ _).inv =
        Z.unit.hom ≫ Z.map X ≫ Z.unit.inv := by
    simp [← reassoc_of% hΦ X]
  have hfun := isGraphFunctor_of_iso Z.isGraphTQFT.1 Φ hΦ
  have hvec {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S) :
      (Z.unit ≪≫ Φ _).hom ≫ map M = (Z.unit.hom ≫ Z.map M) ≫ (Φ S).hom := by
    simp [hΦ]
  refine ⟨_, _, hfun, SkeinStructure.GraphBasis.IsUniversalConstruction.intro hfun (fun X => ?_)
    (fun S => ?_) fun S x hx => ?_, fun X hX => ?_⟩
  · exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
  · have h := SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings Z.isGraphTQFT.2.1 S
    have h' := congrArg (Submodule.map (Φ S).toLinearEquiv.toLinearMap) h
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h'
    simp only [hvec]
    exact h'
  · have h := SkeinStructure.GraphBasis.IsUniversalConstruction.separates Z.isGraphTQFT.2.1
      ((Φ S).inv.hom x) fun N => ?_
    · exact (map_eq_zero_iff _ (Φ S).symm.toLinearEquiv.injective).1 h
    · have h₂ : (Φ S).inv ≫ Z.map N = map N ≫ (Φ _).inv := by
        rw [Iso.inv_comp_eq, ← reassoc_of% hΦ N, Iso.hom_inv_id, Category.comp_id]
      have h₃ := congrArg (fun f => f.hom x) h₂
      exact h₃.trans ((congrArg (Φ _).inv.hom (hx N)).trans (map_zero _))
  · obtain ⟨T, hT, hex, hval⟩ := Z.isGraphTQFT.2.2 X hX
    exact ⟨T, hT, hex, fun z hz => (hnum X).trans (hval z hz)⟩

end DefectTQFT
