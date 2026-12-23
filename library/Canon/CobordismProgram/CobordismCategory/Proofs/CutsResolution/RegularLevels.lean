import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.ContinuousCuts
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.RegularValue
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.LongSmoothing

/-!
# Regular levels of long manifolds

In a continuous family of long manifolds the height and the parameter are proper on the graph, so
the regular levels form an open set, and by Sard's theorem some lie above every bound.  So the
long manifolds with chains of continuous regular cuts model all long manifolds.

## Main definitions

* `CobordismProgram.CutsResolution.HasRegularLevel`: regularity at one level.

## Main results

* `CobordismProgram.CutsResolution.isOpen_setOf_isRegularAt`
* `CobordismProgram.CutsResolution.exists_regular_level`
* `CobordismProgram.CutsResolution.isWeakEquivalence_forgetCuts_confined`
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.CutsResolution

variable {r d : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))}

/-- The height is regular on a member at one level. -/
abbrev HasRegularLevel (b : ℝ) (μ : Member D) : Prop := Smoothing.IsRegularAt {b} μ

/-- Regularity at one level is regularity of the height at the graph of a family. -/
theorem hasRegularLevel_iff {P : Type} (v : P → Member D) (s : P) (b : ℝ) :
    HasRegularLevel b (v s) ↔
      IsRegularHeight (familyGraph v) (EuclideanSpace.proj (0 : Fin (r + 1))) s b :=
  forall_congr' fun _ ↦ Iff.rfl

/-- The pairs of a parameter and a regular level form an open set. -/
theorem isOpen_setOf_isRegularAt {P : Type} [TopologicalSpace P] [T2Space P]
    [LocallyCompactSpace P] {v : P → Member D} (hv : (confinedClass D d 1).IsMember v) :
    IsOpen {x : P × ℝ | HasRegularLevel x.2 (v x.1)} := by
  have hproper : IsProperMap fun q : familyGraph v ↦
      (q.1.2, EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (r + 1)) q.1.1) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨(continuous_snd.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (0 : Fin (r + 1))).continuous.comp
        (continuous_fst.comp continuous_subtype_val)), fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
    refine Subtype.isCompact_iff.2 ((hv.2.isCompact_inter hv.1 (hK.image continuous_fst)
      (hK.image continuous_fst).isClosed R).of_isClosed_subset ?_ ?_)
    · have e : Subtype.val '' ((fun q : familyGraph v ↦
          (q.1.2, EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (r + 1)) q.1.1)) ⁻¹' K) =
            familyGraph v ∩ (fun p ↦ (p.2, EuclideanSpace.proj (0 : Fin (r + 1)) p.1)) ⁻¹' K := by
        ext p
        exact ⟨fun ⟨q, hq, e⟩ ↦ e ▸ ⟨q.2, hq⟩, fun ⟨hp, hK⟩ ↦ ⟨⟨p, hp⟩, hK, rfl⟩⟩
      rw [e]
      exact (isClosed_of_closure_subset fun p hp ↦ hv.1.isClosed p hp trivial).inter
        (hK.isClosed.preimage (continuous_snd.prodMk
          ((EuclideanSpace.proj (0 : Fin (r + 1))).continuous.comp continuous_fst)))
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨q.2, ⟨_, hq, rfl⟩, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
      have := hR ⟨_, hq, rfl⟩
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  simp only [hasRegularLevel_iff]
  exact isOpen_setOf_isRegularHeight hv.1.isSubmanifold hproper

/-- Near each parameter some level above any bound is regular. -/
theorem exists_regular_level {P : Type} [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P]
    {v : P → Member D} (hv : (confinedClass D d 1).IsMember v) (z : P) (lo : ℝ) :
    ∃ b, lo < b ∧ ∀ᶠ s in 𝓝 z, HasRegularLevel b (v s) := by
  obtain ⟨b, hb, hreg⟩ := exists_isRegularHeight_mem (τ := EuclideanSpace.proj (0 : Fin (r + 1)))
    hv.1.isSubmanifold z (lt_add_one lo)
  exact ⟨b, hb.1, ((isOpen_setOf_isRegularAt hv).preimage
    (continuous_id.prodMk continuous_const)).mem_nhds ((hasRegularLevel_iff v z b).2 hreg)⟩

/-- **Long manifolds with chains of continuous regular cuts model all long manifolds.** -/
theorem isWeakEquivalence_forgetCuts_confined (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1))))
    (d : ℕ) : Canon.IsWeakEquivalence (forgetCuts (confinedClass D d 1) HasRegularLevel) :=
  isWeakEquivalence_forgetCuts _ _ fun v z lo ↦ exists_regular_level v.2 z lo

end CobordismProgram.CutsResolution
