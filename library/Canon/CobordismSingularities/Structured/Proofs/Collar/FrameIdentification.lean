import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDoubles
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPairing
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameWalls
import Canon.CobordismSingularities.Structured.Proofs.Collar.Identification
import Canon.CobordismSingularities.Structured.Proofs.Collar.RotationStable
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# Configurations with a family of frames and walls along it, as identifications

A configuration of the point datum and a family of frames of the deepest bundle over its simplex
pair into classes.  Walls along the frames, extended to the orbits, are the same over all points
with one parameter, so they are an identification over these classes: over the double of the
stratum next to the wall their offsets are the product with the fibres over the parameter.

## Main definitions

* `CobordismSingularities.Collar.frameIdentification u w`: the walls at a point and a frame.

## Main results

* `CobordismSingularities.Collar.IsFamilyOver.of_fibres`: families that follow the parameter.
* `CobordismSingularities.Collar.isIdentification_frameIdentification`: they are identifications.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint placeCoord fold coordPart)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls rotWalls boxComb
  boxFrame)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

section Fibres

variable {l d e r : ℕ} {I : IntervalGrid K l} {M : Set (Point n l)}
  {R : Set (Point n l × (Fin r → ℝ))} {F : Set ((Fin r → ℝ) × Canon.TopologicalSimplex l)}

/-- **Families that follow the parameter**: over a family of bordisms a family of manifolds over
the parameters gives a family of manifolds. -/
theorem IsFamilyOver.of_fibres {N : ℕ} (hzero : ∀ w ∈ M, ∀ j, N ≤ j → w.1.1 j = 0)
    (hM : IsFibrewiseSubmanifold d (inclPoint N ⁻¹' M))
    (hF : IsFibrewiseSubmanifold e F) (hclosed : IsClosed F)
    (hbdd : Bornology.IsBounded (Prod.fst '' F))
    (hR : ∀ x, x ∈ R ↔ x.1 ∈ M ∧ (x.2, x.1.2) ∈ F) : IsFamilyOver d e M R := by
  refine ⟨fun x hx ↦ ((hR x).1 hx).1, ⟨N, hzero, ?_⟩, fun x hx v hv ↦ ⟨(v, 0), ?_, rfl⟩,
    fun x hx hxM ↦ (hR x).2 ⟨hxM, ?_⟩, hbdd.subset ?_⟩
  · convert hM.prod hF using 1
    ext q
    exact hR _
  · have hle : verticalTangent M x.1 ≤
        (overTangent R x).comap (LinearMap.inl ℝ (Ambient n) (Fin r → ℝ)) :=
      Submodule.span_le.2 fun w hw ↦ Submodule.subset_span <| by
        simpa using mapsTo_tangentConeAt_add
          (ContinuousLinearMap.inl ℝ (Ambient n) (Fin r → ℝ)) ((0 : Ambient n), x.2)
          (T := fibreOver R x.1.2)
          (fun b hb ↦ by
            have : ((b, x.1.2), x.2) ∈ R := (hR _).2 ⟨hb, ((hR x).1 hx).2⟩
            simpa [fibreOver] using this) x.1.1 hw
    exact hle hv
  · have h := map_mem_closure ((continuous_snd).prodMk (continuous_snd.comp continuous_fst)) hx
      fun y hy ↦ ((hR y).1 hy).2
    rwa [hclosed.closure_eq] at h
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ((hR x).1 hx).2, rfl⟩

/-- The vectors of the manifolds of a family that follows the parameter, with the vectors of the
family, are tangent pairs. -/
theorem mem_overTangent_of_fibres (hR : ∀ x, x ∈ R ↔ x.1 ∈ M ∧ (x.2, x.1.2) ∈ F)
    {x : Point n l × (Fin r → ℝ)} (hx : x ∈ R) {v : Ambient n} (hv : v ∈ verticalTangent M x.1)
    {y : Fin r → ℝ} (hy : y ∈ Submodule.span ℝ (tangentConeAt ℝ {z | (z, x.1.2) ∈ F} x.2)) :
    (v, y) ∈ overTangent R x := by
  have h₁ : verticalTangent M x.1 ≤
      (overTangent R x).comap (LinearMap.inl ℝ (Ambient n) (Fin r → ℝ)) :=
    Submodule.span_le.2 fun w hw ↦ Submodule.subset_span <| by
      simpa using mapsTo_tangentConeAt_add
        (ContinuousLinearMap.inl ℝ (Ambient n) (Fin r → ℝ)) ((0 : Ambient n), x.2)
        (T := fibreOver R x.1.2)
        (fun b hb ↦ by
          have : ((b, x.1.2), x.2) ∈ R := (hR _).2 ⟨hb, ((hR x).1 hx).2⟩
          simpa [fibreOver] using this) x.1.1 hw
  have h₂ : Submodule.span ℝ (tangentConeAt ℝ {z | (z, x.1.2) ∈ F} x.2) ≤
      (overTangent R x).comap (LinearMap.inr ℝ (Ambient n) (Fin r → ℝ)) :=
    Submodule.span_le.2 fun w hw ↦ Submodule.subset_span <| by
      simpa using mapsTo_tangentConeAt_add
        (ContinuousLinearMap.inr ℝ (Ambient n) (Fin r → ℝ)) (x.1.1, (0 : Fin r → ℝ))
        (T := fibreOver R x.1.2)
        (fun z hz ↦ by
          have : ((x.1.1, x.1.2), z) ∈ R := (hR _).2 ⟨((hR x).1 hx).1, hz⟩
          simpa [fibreOver] using this) x.2 hw
  have h := (overTangent R x).add_mem (h₁ hv) (h₂ hy)
  simpa using h

end Fibres

variable {X : ConfigShape n (k + 1)}
  (u : C(Canon.TopologicalSimplex a.len, X.Frame (Fin.last k).succ))
  (w : Canon.TopologicalSimplex a.len → Walls n)

/-- The walls along the frames, at a point and a frame: those of the orbit over its parameter. -/
def frameIdentification (p : Point n a.len) (f : X.Frame (Fin.last k).succ) : Walls n :=
  orbitWalls u w p.2 f

variable {u w} (σ : StructuredFamily (fieldStructure (Excision.configType (pointShape n k))) m K a)

/-- A frame at a moved point of the classes of a pair is in the orbit of the family. -/
theorem exists_smul_eq_of_mem_movedLift {β : Fin m} {c : ℕ}
    {z : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ movedLift (X := X)
      (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
        isAdmissible_classPairMap u σ) β c) :
    ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ, g • u z.1.2 = z.2.2 := by
  obtain ⟨zS, hS, -, h1, h2⟩ := hz
  obtain ⟨v, -, he⟩ := (mem_liftStrata_pairField_iff u σ β zS).1 hS
  obtain ⟨g, -, hg⟩ := classMk_eq_classMk_iff.1 he
  rw [h1, h2]
  exact ⟨g, hg⟩

variable (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (f : X.Frame (Fin.last k).succ), g • f = f → g = 1)
  [T2Space (X.Frame (Fin.last k).succ)]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (X.Frame (Fin.last k).succ)]

include hfree in
/-- **Walls along a family of frames identify every configuration paired with the frames.** -/
theorem isIdentification_frameIdentification (hk : k < n) (hσ : Excision.IsConfig σ)
    (hw : IsFrameWalls u w) :
    IsIdentification (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
      isAdmissible_classPairMap u σ) (frameIdentification u w) := by
  set τ := pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
    isAdmissible_classPairMap u σ with hτ
  have hτc : IsClassConfig τ := isClassConfig_pairField (isRotationStable_pointShape hk) u hσ
  have hrep : ∀ β c, ∀ z ∈ identifiedReps τ (frameIdentification u w) β c,
      (∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
        g • u z.1.2 = z.2.frame) ∧ z.2.walls = orbitWalls u w z.1.2 z.2.frame := by
    rintro β c _ ⟨z, hz, rfl⟩
    exact ⟨exists_smul_eq_of_mem_movedLift σ hz, rfl⟩
  have hwall : ∀ β c, ∀ z ∈ identifiedReps τ (frameIdentification u w) β c, ∀ (j : ℕ),
      ∀ x ∈ z.2.walls j, ∃ U : Ambient n, ((x.1.1, U), x.2) ∈ w z.1.2 j := by
    intro β c z hz j x hx
    obtain ⟨-, hw'⟩ := hrep β c z hz
    rw [hw'] at hx
    obtain ⟨g, -, hg⟩ := hx
    exact ⟨_, hg⟩
  refine
    { smul := fun β c z hz g ↦ ?_
      walls := fun β c z hz ↦ ?_
      support := fun β c z hz j x hx ↦ ?_
      nonneg := fun β c z hz j x hx ↦ ?_
      corner := fun β c z hz i j hj x hx ↦ ?_
      radial := fun β z hz j e pt V b hb hx ↦ ?_
      const := fun q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun _ _ _ _ _ _ _ ↦ rfl⟩
      regular := fun j ↦ ?_
      translated := fun i q₀ _ ↦ ?_
      nested := fun β c z hz i e r hr j x hx ↦ ?_
      family := fun β j ↦ ?_ }
  · obtain ⟨h, hh⟩ := exists_smul_eq_of_mem_movedLift σ hz
    exact orbitWalls_smul hfree hh g
  · obtain ⟨⟨g, hg⟩, hw'⟩ := hrep β c z hz
    exact hw.isWalls_orbitWalls hfree hg hw'
  · obtain ⟨U, hU⟩ := hwall β c z hz j x hx
    exact hw.support _ j ((x.1.1, U), x.2) hU
  · obtain ⟨U, hU⟩ := hwall β c z hz j x hx
    exact hw.nonneg _ j ((x.1.1, U), x.2) hU
  · obtain ⟨U, hU⟩ := hwall β c z hz j x hx
    exact hw.corner _ i j hj ((x.1.1, U), x.2) hU
  · obtain ⟨-, hw'⟩ := hrep β _ z hz
    rw [hw'] at hx
    exact hw.radial_orbitWalls hb hx
  · let D : Set (Point n a.len × X.Frame (Fin.last k).succ) :=
      {y | ∃ β c, ∃ z ∈ identifiedReps τ (frameIdentification u w) β c,
        z.1 = y.1 ∧ z.2.frame = y.2}
    convert hw.regular_orbitWalls hfree (A := Point n a.len) ⟨Prod.snd, continuous_snd⟩ j D
      (fun y ⟨β, c, z, hz, h1, h2⟩ ↦ by
        obtain ⟨⟨g, hg⟩, -⟩ := hrep β c z hz
        exact ⟨g, h1 ▸ h2 ▸ hg⟩) using 1
    ext x
    constructor
    · rintro ⟨β, c, z, hz, h1, h2, hx⟩
      obtain ⟨-, hw'⟩ := hrep β c z hz
      refine ⟨⟨β, c, z, hz, h1, h2⟩, ?_⟩
      rw [hw', h1, h2] at hx
      exact hx
    · rintro ⟨⟨β, c, z, hz, h1, h2⟩, hx⟩
      obtain ⟨-, hw'⟩ := hrep β c z hz
      refine ⟨β, c, z, hz, h1, h2, ?_⟩
      rw [hw', h1, h2]
      exact hx
  · obtain ⟨O, hO, hs, b, hb, ht⟩ := hw.translated_orbitWalls hfree i q₀.2
    refine ⟨Prod.snd ⁻¹' O, hO.preimage continuous_snd, hs, b, hb, fun β c z hz hzO ↦ ?_⟩
    obtain ⟨hg, hw'⟩ := hrep β c z hz
    exact ht _ hzO z.2 hw' hg
  · obtain ⟨⟨g, hg⟩, hw'⟩ := hrep β c z hz
    have hrot : (r.rotDirections g⁻¹).rotDirections g = r := Structured.Excision.Rep.ext rfl
      (funext fun d ↦ Prod.ext rfl (by
        show Structured.Excision.rotBox g (Structured.Excision.rotBox g⁻¹ _) = _
        rw [← Structured.Excision.rotBox_mul, mul_inv_cancel, Structured.Excision.rotBox_one])) rfl
    rw [hw', orbitWalls_eq hfree hg, ← hrot] at hx
    refine hw.nested z.1.2 i e (r.rotDirections g⁻¹) ?_ j x ?_
    · have h := Structured.Excision.rotDirections_mem_link hr g⁻¹
      rwa [← hg, inv_smul_smul] at h
    · rwa [show rotWalls g (w z.1.2) = (g • wallsRep (u z.1.2) (w z.1.2)).walls from rfl,
        Structured.Excision.compWalls_smul_base] at hx
  · obtain ⟨r, hr, hF, hFc, hFb, htan⟩ := hw.fibres j
    obtain ⟨N, hN'⟩ := ((hτc β).isBordismFamilyOfDim_classDouble (j := k) hk.le).exists_chart_le
    obtain ⟨hN, hfam⟩ := hN' N le_rfl
    have hR : ∀ x : Point n a.len × (Fin r → ℝ),
        x ∈ offsetPairs τ (frameIdentification u w) β j r ↔
          x.1 ∈ classDouble τ β k ∧ (x.2, x.1.2) ∈ offsetFibres k w j r := by
      intro x
      constructor
      · rintro ⟨hM, z, hz, h1, e, he⟩
        obtain ⟨U, hU⟩ := hwall β k z hz j _ he
        obtain ⟨-, hw'⟩ := hrep β k z hz
        rw [hw'] at he
        obtain ⟨g, -, hg⟩ := he
        refine ⟨hM, e, ?_⟩
        rw [show z.1.2 = x.1.2 from (congrArg Prod.snd h1 :)] at hg
        have hg' := mem_rotWalls.1 hg
        rwa [show Structured.Excision.rotAmbient g⁻¹ ((0 : Ambient n)) = 0 from map_zero _] at hg'
      · rintro ⟨hM, e, he⟩
        refine ⟨hM, ?_⟩
        have hp : placePoint k x.1 ∈ σ.family.part β := hM
        let v : Excision.ConfigValue (pointShape n k) :=
          value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩
        have hc : Excision.codim v = k := ((hσ β).toHasStrata).codim_place hp
        have hfold : Excision.foldedCoord (placePoint k x.1).1.1 v = fold 1 x.1.1.1 := by
          show fold (k + 1 - Excision.codim v) (coordPart n (placeCoord n k x.1.1.1)) = _
          rw [hc, Excision.coordPart_placeCoord, Nat.add_sub_cancel_left]
        let zS : Point n a.len ×
            (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ) :=
          (((fold 1 x.1.1.1, x.1.1.2), x.1.2), (v, u x.1.2))
        have hS : zS ∈ liftStrata τ β := (mem_liftStrata_pairField_iff u σ β zS).2
          ⟨v, ⟨_, hp, Prod.ext (Prod.ext (Prod.ext hfold.symm rfl) rfl) rfl⟩, rfl⟩
        refine ⟨_, ⟨(((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2),
          (moveFrame k v.2, u x.1.2)), ⟨zS, hS, hc, rfl, rfl⟩, rfl⟩, rfl, e, ?_⟩
        show _ ∈ orbitWalls u w x.1.2 (u x.1.2) j
        rw [orbitWalls_self hfree]
        exact he
    refine ⟨r, fun z hz x hx p hp ↦ ?_, IsFamilyOver.of_fibres hN hfam hF hFc hFb hR,
      fun x hx v f hS hc e U V hUV ↦ ?_⟩
    · obtain ⟨U, hU⟩ := hwall β k z hz j x hx
      exact hr _ _ hU p hp
    refine mem_overTangent_of_fibres hR hx ?_ ?_
    · obtain ⟨-, hd⟩ := (hτc β).frame_mem_liftStrata (j := k) hk.le hS hc
      refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
      unfold boxFrame
      split_ifs
      · exact (hd _).1
      · exact (hd _).1
      · exact Submodule.zero_mem _
    · obtain ⟨g, -, hg⟩ := hUV
      exact htan _ e _ x.2 V hg

end CobordismSingularities.Collar
