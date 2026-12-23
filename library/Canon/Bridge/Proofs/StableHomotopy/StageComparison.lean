import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.Bridge.Proofs.StableHomotopy.JoinComparison
import Canon.Bridge.Proofs.StableHomotopy.SphereLift
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.StabilisationEquivalence

/-!
# The fibre of the equivariant stabilisation maps

The family of spheres bounds the family of discs, so its collapse `Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β`
lifts equivariantly to the homotopy fibre of the stabilisation map `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β`.
The lift is a weak equivalence: the stabilisation map is adding a fixed vector to the frames,
enlarging the group and enlarging the universal bundle, the first and the last are weak
equivalences, and the family of spheres is the fibre of the middle one.

## Main definitions

* `SymmetryType.Stabilization.sphereFiberLift`: the equivariant lift.

## Main statements

* `SymmetryType.Stabilization.weakEquivalences_sphereFiberLift`: it is a weak equivalence.
-/

open Matrix CategoryTheory StiefelThom
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum.Homotopy

variable {A A' Y Y' : SequentialSpectrum.{0}} {f g k : A ⟶ Y} {f' g' k' : A' ⟶ Y'}

/-- Concatenated homotopies commute with maps of the sources and the targets that commute with
both homotopies. -/
theorem trans_hom_natural {h₁ : Homotopy f g} {h₂ : Homotopy g k} {h₁' : Homotopy f' g'}
    {h₂' : Homotopy g' k'} {q : ℕ} {a : A.space q → A'.space q} {j : Y.space q → Y'.space q}
    (e₁ : ∀ r x, h₁'.level q (r, a x) = j (h₁.level q (r, x)))
    (e₂ : ∀ r x, h₂'.level q (r, a x) = j (h₂.level q (r, x))) (x : A.space q) (r : I) :
    (Hom.app (h₁'.trans h₂').hom q (a x) : C(I, Y'.space q)) r =
      j ((Hom.app (h₁.trans h₂).hom q x : C(I, Y.space q)) r) := by
  show ((h₁'.level q).trans (h₂'.level q)) (r, a x) = j (((h₁.level q).trans (h₂.level q)) (r, x))
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [e₁ _ _, e₂ _ _]

end SequentialSpectrum.Homotopy

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ} {P' P'' : Type} [MulAction Γ' P']
  [MulAction Γ' P''] [TopologicalSpace P'] [TopologicalSpace P''] {ι : Γ →* Γ'}
  {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}
  {f : P' → P''} (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p) (hfc : Continuous f)

/-- The second stage of the null-homotopy over a map is that over the identity followed by the map
of Thom spaces. -/
theorem sinkHomotopy_eq_map {q : ℕ} (z : Space ρ' P' false n q) (s : I) :
    sinkHomotopy ρ' hf hfc q (z, s) =
      Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hf
        (sinkHomotopy ρ' (f := (id : P' → P')) (fun _ _ => rfl) continuous_id q (z, s)) := by
  induction z using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

variable [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P']

/-- The first stage of the null-homotopy over a map is that over the identity followed by the map
of Thom spaces. -/
theorem turnHomotopy_eq_map (H : IsSphereQuotient ι ρ ρ')
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) {q : ℕ}
    (z : Space ρ' P' false n q) (r : I) :
    turnHomotopy H hf hρ' hfc q (z, r) = Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hf
      (turnHomotopy H (f := (id : P' → P')) (fun _ _ => rfl) hρ' continuous_id q (z, r)) := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · rfl
  · rw [turnHomotopy_mk H hf hρ' hfc q hx, turnHomotopy_mk H _ hρ' continuous_id q hx]
    rfl

variable {P P₁ : Type} [MulAction Γ P] [TopologicalSpace P] [MulAction Γ P₁] [TopologicalSpace P₁]
  (H : IsSphereQuotient ι ρ ρ')
  (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
  {f₀ : P' → P} (hf₀ : ∀ γ p, f₀ (ι γ • p) = γ • f₀ p) (hf₀c : Continuous f₀)
  {f₁ : P → P''} (hf₁ : ∀ γ p, f₁ (γ • p) = ι γ • f₁ p) (hf₁c : Continuous f₁)
  (hff : ∀ p, f p = f₁ (f₀ p))

/-- The null-homotopy of the stabilised collapse: the turn, then the sinking. -/
def turnSink :
    SequentialSpectrum.Homotopy
      (sphereSpectrumMap H hf₀ hρ' hf₀c ≫
        spectrumStab (ρ := ρ) (ρ' := ρ') (φ := ι) H.map_eq hf₁ hf₁c true) 0 :=
  (turnMapHomotopy H hf hρ' hfc hf₀ hf₀c hf₁ hf₁c hff).trans (sinkMapHomotopy ρ' hf hfc)

/-- The null-homotopy is natural. -/
theorem turnSink_map {q : ℕ} {τ' : P' → P'} (hτ' : ∀ (g : Γ') (p : P'), τ' (g • p) = g • τ' p)
    {τ'' : P'' → P''} (hτ'' : ∀ (g : Γ') (p : P''), τ'' (g • p) = g • τ'' p)
    (h : ∀ p, f (τ' p) = τ'' (f p)) (z : Space ρ' P' false n q) (r : I) :
    (SequentialSpectrum.Hom.app (turnSink hf hfc H hρ' hf₀ hf₀c hf₁ hf₁c hff).hom q
        (Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hτ' z) :
          C(I, (spectrum ρ' P'' true (n + 1)).space q)) r =
      Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hτ''
        ((SequentialSpectrum.Hom.app (turnSink hf hfc H hρ' hf₀ hf₀c hf₁ hf₁c hff).hom q z :
          C(I, (spectrum ρ' P'' true (n + 1)).space q)) r) :=
  SequentialSpectrum.Homotopy.trans_hom_natural (h₁ := turnMapHomotopy H hf hρ' hfc hf₀ hf₀c hf₁
      hf₁c hff) (h₂ := sinkMapHomotopy ρ' hf hfc)
    (h₁' := turnMapHomotopy H hf hρ' hfc hf₀ hf₀c hf₁ hf₁c hff) (h₂' := sinkMapHomotopy ρ' hf hfc)
    (fun r x => turnHomotopy_map H hf hρ' hfc q hτ' hτ'' h x r)
    (fun r x => sinkHomotopy_map ρ' hf hfc q hτ' hτ'' h x r) z r

/-- The null-homotopy over a map is that over the identity followed by the map of Thom spaces. -/
theorem turnSink_eq_map {g₀ : P' → P₁} (hg₀ : ∀ γ p, g₀ (ι γ • p) = γ • g₀ p)
    (hg₀c : Continuous g₀) {g₁ : P₁ → P'} (hg₁ : ∀ γ p, g₁ (γ • p) = ι γ • g₁ p)
    (hg₁c : Continuous g₁) (hgg : ∀ p, p = g₁ (g₀ p)) {q : ℕ} (z : Space ρ' P' false n q)
    (r : I) :
    (SequentialSpectrum.Hom.app (turnSink hf hfc H hρ' hf₀ hf₀c hf₁ hf₁c hff).hom q z :
        C(I, (spectrum ρ' P'' true (n + 1)).space q)) r =
      Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hf
        ((SequentialSpectrum.Hom.app (turnSink (f := (id : P' → P')) (fun _ _ => rfl) continuous_id
          H hρ' hg₀ hg₀c hg₁ hg₁c hgg).hom q z :
            C(I, (spectrum ρ' P' true (n + 1)).space q)) r) :=
  SequentialSpectrum.Homotopy.trans_hom_natural (a := id)
    (h₁ := turnMapHomotopy H (f := (id : P' → P')) (fun _ _ => rfl) hρ' continuous_id hg₀ hg₀c hg₁
      hg₁c hgg) (h₂ := sinkMapHomotopy ρ' (f := (id : P' → P')) (fun _ _ => rfl) continuous_id)
    (h₁' := turnMapHomotopy H hf hρ' hfc hf₀ hf₀c hf₁ hf₁c hff) (h₂' := sinkMapHomotopy ρ' hf hfc)
    (fun r x => turnHomotopy_eq_map hf hfc H hρ' x r)
    (fun r x => sinkHomotopy_eq_map hf hfc x r) z r

end StiefelThom

namespace SymmetryType.Stabilization

section Points

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- The points over which the collapse is formed and those of the next stage. -/
abbrev stageJoinMap :
    ReflectionJoin (sign (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) →
      ReflectionJoin (sign (T.extendedRep (k + 1))) (T.extendedEmbedding (k + 1)).toMonoidHom :=
  ReflectionJoin.map _ _ _ _ (T.extendedEmbedding (k + 1)).toMonoidHom

/-- The map of the next stage's points is equivariant. -/
theorem stageJoinMap_smul (g : T.extendedGroup (k + 1))
    (p : ReflectionJoin (sign (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1)))) :
    T.stageJoinMap k (g • p) = g • T.stageJoinMap k p :=
  ReflectionJoin.map_smul (ι := MonoidHom.id (T.extendedGroup (k + 1))) (fun _ => rfl)
    (fun _ => rfl) g p

/-- The map of the next stage's points is continuous. -/
theorem continuous_stageJoinMap : Continuous (T.stageJoinMap k) :=
  ReflectionJoin.continuous_map (T.extendedEmbedding (k + 1)).continuous_toFun

/-- The extended group acts continuously on the points over which the collapse is formed. -/
instance continuousSMul_reflectionJoin :
    ContinuousSMul (T.extendedGroup (k + 1))
      (ReflectionJoin (sign (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1)))) :=
  ReflectionJoin.continuousSMul (continuous_fst.comp (T.extendedRep (k + 1)).continuous_toFun)
    continuous_id

/-- The rotation part of the extended representation is continuous. -/
theorem continuous_rotation_extendedRep :
    Continuous fun g => (rotation (T.extendedRep k) g : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) :=
  continuous_subtype_val.comp (continuous_snd.comp (T.extendedRep k).continuous_toFun)

/-- The points of a stage are the points over which the collapse is formed. -/
def restrictHomeomorph :
    ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom ≃ₜ
      ReflectionJoin (sign (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) :=
  Homeomorph.refl _

/-- That identification is equivariant along the inclusion of the groups. -/
theorem restrictHomeomorph_smul (γ : T.extendedGroup k)
    (p : ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom) :
    T.restrictHomeomorph k (γ • p) = T.extendedIncl k γ • T.restrictHomeomorph k p :=
  rfl

end Points

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- The null-homotopy of the collapse followed by the stabilisation map. -/
def sphereStabilisationNull :
    SequentialSpectrum.Homotopy ((T.sphereFamily k).hom ≫ (T.equivariantSuspensionMap k).hom) 0 :=
  turnSink (T.stageJoinMap_smul k) (T.continuous_stageJoinMap k)
      (T.isSphereQuotient_extendedIncl k)
      (T.continuous_rotation_extendedRep (k + 1))
      (f₀ := ReflectionJoin.restrict (sign (T.extendedRep (k + 1))) (sign (T.extendedRep k))
        (T.extendedEmbedding k).toMonoidHom)
      (ReflectionJoin.restrict_smul fun _ => rfl) continuous_id
      (f₁ := ReflectionJoin.map (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom
        (sign (T.extendedRep (k + 1))) (T.extendedEmbedding (k + 1)).toMonoidHom
        (T.extendedEmbedding (k + 1)).toMonoidHom)
      (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
      (ReflectionJoin.continuous_map (T.extendedEmbedding (k + 1)).continuous_toFun)
      fun _ => rfl

/-- The equivariant lift of the collapse of the family of spheres to the homotopy fibre of the
stabilisation map. -/
def sphereFiberLift :
    reflectionSpectrum (sign (T.extendedRep (k + 1))) (rotation (T.extendedRep (k + 1)))
      (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k) ⟶
        GSpectrum.fiber (T.equivariantSuspensionMap k) where
  hom := SequentialSpectrum.fiberLift _ (T.sphereFamily k).hom (T.sphereStabilisationNull k)
  hom_act q g z := by
    refine ContinuousMap.MappingFiber.ext ((T.sphereFamily k).hom_act q g z) fun r => ?_
    exact turnSink_map (T.stageJoinMap_smul k) (T.continuous_stageJoinMap k) _ _ _ _ _ _ _
      (fun γ p => ReflectionJoin.translate_smul _ _ g γ p)
      (fun γ p => ReflectionJoin.translate_smul _ _ g γ p) (fun _ => rfl) z r

/-- The lift lies over the collapse of the family of spheres. -/
theorem sphereFiberLift_comp_fiberProjection :
    T.sphereFiberLift k ≫ GSpectrum.fiberProjection (T.equivariantSuspensionMap k) =
      T.sphereFamily k :=
  GSpectrum.Hom.ext rfl

/-- The lift is a weak equivalence of the underlying spectra. -/
theorem weakEquivalences_sphereFiberLift :
    SequentialSpectrum.weakEquivalences (T.sphereFiberLift k).hom := by
  have H₀ := T.isSphereQuotient_extendedIncl k
  have hρ' := T.continuous_rotation_extendedRep (k + 1)
  let Q := quotientMap (ι := T.extendedIncl k) (ρ' := rotation (T.extendedRep (k + 1)))
    (ρ₁ := (rotation (T.extendedRep (k + 1))).comp (T.extendedIncl k))
    (fun _ => rfl) (T.restrictHomeomorph_smul k)
  let J := spectrumMap (φ := MonoidHom.id (T.extendedGroup (k + 1)))
    (ρ := rotation (T.extendedRep (k + 1))) (ρ' := rotation (T.extendedRep (k + 1))) (fun _ => rfl)
    (n := n + k + 1) (T.stageJoinMap_smul k) (T.continuous_stageJoinMap k) true
  let A := spectrumStab (φ := MonoidHom.id (T.extendedGroup k))
    (ρ := rotation (T.extendedRep k))
    (ρ' := (rotation (T.extendedRep (k + 1))).comp (T.extendedIncl k)) H₀.map_eq
    (f := (id : ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom → _))
    (fun _ _ => rfl) continuous_id true
  have hA : SequentialSpectrum.weakEquivalences A := weakEquivalences_spectrumStab_id H₀.map_eq
  have hJ : SequentialSpectrum.weakEquivalences J :=
    T.weakEquivalences_spectrumMap_joinMap (k + 1) (MonoidHom.id _) _ _ true (n + k + 1)
  have sq : (T.equivariantSuspensionMap k).hom ≫ 𝟙 _ = A ≫ Q ≫ J :=
    SequentialSpectrum.hom_ext fun q x => by
      induction x using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl
  have sq' : Q ≫ J = 𝟙 _ ≫ Q ≫ J := (Category.id_comp _).symm
  have h1 : SequentialSpectrum.weakEquivalences (SequentialSpectrum.fiberMap A (𝟙 _) sq) :=
    SequentialSpectrum.weakEquivalences_fiberMap A (𝟙 _) sq hA
      (SequentialSpectrum.weakEquivalences.id_mem _)
  have h2 : SequentialSpectrum.weakEquivalences (SequentialSpectrum.fiberMap (𝟙 _) J sq') :=
    SequentialSpectrum.weakEquivalences_fiberMap (𝟙 _) J sq'
      (SequentialSpectrum.weakEquivalences.id_mem _) hJ
  have h3 := weakEquivalences_sphereLift H₀ (T.restrictHomeomorph_smul k) hρ'
  have e : (T.sphereFiberLift k).hom ≫ SequentialSpectrum.fiberMap A (𝟙 _) sq =
      sphereLift H₀ (T.restrictHomeomorph_smul k) hρ' ≫
        SequentialSpectrum.fiberMap (𝟙 _) J sq' := by
    refine SequentialSpectrum.hom_ext fun q z => ContinuousMap.MappingFiber.ext rfl fun r => ?_
    exact turnSink_eq_map (T.stageJoinMap_smul k) (T.continuous_stageJoinMap k) _ _ _ _ _ _ _
      _ _ _ _ _ z r
  refine MorphismProperty.of_postcomp _ _ _ h1 ?_
  exact (congrArg (fun f => SequentialSpectrum.weakEquivalences f) e).mpr
    (MorphismProperty.comp_mem _ _ _ h3 h2)

end SymmetryType.Stabilization
