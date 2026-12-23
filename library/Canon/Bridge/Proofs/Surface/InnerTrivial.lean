/-
Diffeomorphisms of closed surfaces that act on the fundamental group as inner automorphisms.
-/
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.OuterAction
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Inner mapping classes of closed surfaces are trivial

Diffeomorphisms of one mapping class are homotopic. A diffeomorphism of a closed surface of
positive genus that acts by the identity at some base point, along some path, has trivial mapping
class: it is carried to the standard surface, where this is Baer's theorem.

Route: `Canon.Baer.isSmoothlyIsotopicToId_of_inner` and the classification of closed surfaces;
the statements avoid the vocabulary of asymptotic faithfulness, so that they can be imported
without the skein algebra of a surface.

## Main results

* `Canon.MappingClassGroup.homotopic_of_mk_eq_mk`
* `Canon.MappingClassGroup.mk_eq_one_of_inner`
* `Canon.MappingClassGroup.mk_eq_mk_of_homotopic`
-/

open scoped Manifold ContDiff
open FundamentalGroup Canon.HandlebodyProfile

noncomputable section

namespace Canon.MappingClassGroup

variable {S : ClosedOrientedManifold 2}

/-- A diffeomorphism as a continuous map. -/
abbrev toMap (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) :
    C(S.carrier, S.carrier) :=
  (φ : S.carrier ≃ₜ S.carrier)

/-- Diffeomorphisms of one mapping class are homotopic. -/
theorem homotopic_of_mk_eq_mk
    {φ ψ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (h : MappingClassGroup.mk S.orientation ∅ φ = MappingClassGroup.mk S.orientation ∅ ψ) :
    (toMap φ).Homotopic (toMap ψ) := by
  obtain ⟨F, G, hF, -, -, -, -, h0, h1⟩ := MappingClassGroup.mk_eq_mk_iff.1 h
  exact ⟨{
    toFun := fun q => (φ : S.carrier ≃ₜ S.carrier) (F ((q.1 : ℝ), q.2))
    continuous_toFun := (φ : S.carrier ≃ₜ S.carrier).continuous.comp
      (hF.continuous.comp (by fun_prop))
    map_zero_left := fun x => by simp [h0]
    map_one_left := fun x => by simp [h1] }⟩

/-- Conjugation by a diffeomorphism keeps smooth isotopy to the identity. -/
private theorem isotopic_conj {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] (e : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N) {f : N → N}
    (hf : IsSmoothlyIsotopicToId (𝓡 2) ∅ f) {f' : M → M} (h : ∀ y, f' y = e.symm (f (e y))) :
    IsSmoothlyIsotopicToId (𝓡 2) ∅ f' := by
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := hf
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun q : ℝ × M => (q.1, e q.2) := contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)
  exact ⟨fun q => e.symm (F (q.1, e q.2)), fun q => e.symm (G (q.1, e q.2)),
    e.symm.contMDiff.comp (hF.comp hp), e.symm.contMDiff.comp (hG.comp hp),
    fun t y => by simp [hGF], fun t y => by simp [hFG], fun _ p hp => absurd hp
      (Set.notMem_empty p),
    fun y => by simp [h0], fun y => by simp [h1, h]⟩

/-- The endomorphisms along a path of a map and of a map carrying it correspond. -/
private theorem carried {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (E : C(M, N)) (φ : C(M, M)) (f : C(N, N)) (hc : ∀ y, f (E y) = E (φ y)) {x : M}
    (p : Path (φ x) x) (b : FundamentalGroup M x) :
    fundamentalGroupMulEquivOfPath ((p.map E.continuous).cast (hc x) rfl)
      (FundamentalGroup.map f (E x) (FundamentalGroup.map E x b)) =
        FundamentalGroup.map E x
          (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ x b)) := by
  have key : ∀ F₁ F₂ : C(M, N), F₁ = F₂ → ∀ (z : N) (q : Path (F₂ x) z) (hx : F₁ x = F₂ x),
      fundamentalGroupMulEquivOfPath (q.cast hx rfl) (FundamentalGroup.map F₁ x b) =
        fundamentalGroupMulEquivOfPath q (FundamentalGroup.map F₂ x b) := by
    rintro F₁ _ rfl z q hx
    rfl
  rw [map_equivOfPath, ← fundamentalGroup_map_comp, ← fundamentalGroup_map_comp]
  exact key (f.comp E) (E.comp φ) (ContinuousMap.ext hc) _ _ _

/-- A diffeomorphism of a closed surface of positive genus that acts by the identity at a point
along a path has trivial mapping class. -/
theorem mk_eq_one_of_inner {g : ℕ} (h1 : 1 ≤ g) (hg : IsSurfaceOfType g 0 S.carrier)
    (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) (x : S.carrier)
    (p : Path ((φ : S.carrier ≃ₜ S.carrier) x) x)
    (hp : ∀ a, fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map (toMap φ) x a) = a) :
    MappingClassGroup.mk S.orientation ∅ φ = 1 := by
  obtain ⟨e, -⟩ : ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e :=
    StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hg
  let f : Surface g ≃ₜ Surface g :=
    (e.symm.toHomeomorph.trans (φ : S.carrier ≃ₜ S.carrier)).trans e.toHomeomorph
  have hf : f ∈ diffeomorphismGroup (𝓡 2) (Surface g) :=
    ⟨e.contMDiff.comp (φ.2.1.1.comp e.symm.contMDiff),
      e.contMDiff.comp (φ.2.1.2.comp e.symm.contMDiff)⟩
  let m : C(S.carrier, S.carrier) := (φ : S.carrier ≃ₜ S.carrier)
  let fc : C(Surface g, Surface g) := ⟨f, f.continuous⟩
  let E : C(S.carrier, Surface g) := ⟨e, e.continuous⟩
  let E' : C(Surface g, S.carrier) := ⟨e.symm, e.symm.continuous⟩
  have hc : ∀ y, fc (E y) = E (m y) := fun y =>
    congrArg (fun z => e ((φ : S.carrier ≃ₜ S.carrier) z)) (e.symm_apply_apply y)
  have key := Baer.isSmoothlyIsotopicToId_of_inner h1 f hf
    ((p.map E.continuous).cast (hc x) rfl) fun a => by
    obtain ⟨b, rfl⟩ : ∃ b, FundamentalGroup.map E x b = a := by
      refine ⟨FundamentalGroup.mapOfEq E' (e.symm_apply_apply x) a, ?_⟩
      have := (mapOfEq_comp E E' (e.symm_apply_apply x) (rfl : E x = E x)
        (e.apply_symm_apply (e x)) a).trans (mapOfEq_congr (g := ContinuousMap.id (Surface g))
          (ContinuousMap.ext e.apply_symm_apply) _ rfl a)
      exact ((mapOfEq_apply E (rfl : E x = E x) _).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm.trans (this.trans
          ((mapOfEq_apply _ _ _).trans ((Path.Homotopic.Quotient.cast_rfl_rfl _).trans
            (fundamentalGroup_map_id a))))
    exact (carried E m fc hc p b).trans (congrArg _ (hp b))
  rw [MappingClassGroup.mk_eq_one_iff]
  exact isotopic_conj e key fun y => by simp [f]

variable {T : ClosedOrientedManifold 2}

/-- On a connected closed surface of positive genus diffeomorphisms which are homotopic have one
mapping class. -/
theorem mk_eq_mk_of_homotopic {g : ℕ} (hg : 1 ≤ g) (hT : IsSurfaceOfType g 0 T.carrier)
    {φ ψ : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier)}
    (h : (toMap φ).Homotopic (toMap ψ)) :
    MappingClassGroup.mk T.orientation ∅ φ = MappingClassGroup.mk T.orientation ∅ ψ := by
  have := hT.connectedSpace
  obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
  have h1 : (toMap (φ⁻¹ * ψ)).Homotopic (ContinuousMap.id T.carrier) := by
    have h2 := (ContinuousMap.Homotopic.refl
      ((φ : T.carrier ≃ₜ T.carrier).symm : C(T.carrier, T.carrier))).comp h.symm
    have e : ((φ : T.carrier ≃ₜ T.carrier).symm : C(T.carrier, T.carrier)).comp
        (toMap φ) = ContinuousMap.id T.carrier :=
      ContinuousMap.ext fun y => (φ : T.carrier ≃ₜ T.carrier).symm_apply_apply y
    rw [e] at h2
    exact h2
  obtain ⟨p, hp⟩ := (Canon.isLoopInducedBy_id (x := x)).of_homotopic h1
  have h3 := MappingClassGroup.mk_eq_one_of_inner (S := T) (g := g) hg hT (φ⁻¹ * ψ) x p
    fun a => (hp a).symm
  rw [map_mul, map_inv, inv_mul_eq_one] at h3
  exact h3

end Canon.MappingClassGroup

end
