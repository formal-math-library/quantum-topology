/-
Mostow's main theorem for quasiconformal maps: proof.
-/
import Canon.Hyperbolic.QuasiconformalRigidity.Statements
import Canon.Lemmas.Hyperbolic.Rigidity.Quasiconformal.Conjugacy
import Canon.Lemmas.Topology.MetricSpace.IsometryGroupTopology

/-!
# Proof of Mostow's main theorem

The bound on the linear dilatation gives bounded eccentricity of the images of small spheres, to
which the rigidity lemma for equivariant quasiconformal homeomorphisms applies.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace Quasiconformal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Where the linear dilatation is less than `M`, images of small spheres have eccentricity at
most `M`. -/
theorem eventually_dist_le_of_linearDilatation_lt {f : X → Y} {p : X} {M : ℝ}
    (h : linearDilatation f p < ENNReal.ofReal M) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y z, dist y p = s → dist z p = s →
      dist (f y) (f p) ≤ M * dist (f z) (f p) := by
  have hM : 0 < M := ENNReal.ofReal_pos.1 (zero_le.trans_lt h)
  filter_upwards [eventually_lt_of_limsup_lt h] with s hs y z hy hz
  have he : ∀ q : X, dist q p = s → edist p q = ENNReal.ofReal s := fun q hq => by
    rw [edist_dist, dist_comm, hq]
  set S := ⨆ (q : X) (_ : edist p q = ENNReal.ofReal s), edist (f p) (f q)
  set I := ⨅ (q : X) (_ : edist p q = ENNReal.ofReal s), edist (f p) (f q)
  have hIz : I ≤ edist (f p) (f z) := iInf₂_le z (he z hz)
  have hIt : I ≠ ∞ := (hIz.trans_lt (edist_lt_top _ _)).ne
  have hyS : edist (f p) (f y) ≤ S := le_iSup₂_of_le y (he y hy) le_rfl
  have hSI : S ≤ ENNReal.ofReal M * I := by
    rcases eq_or_ne I 0 with h0 | h0
    · rcases eq_or_ne S 0 with hS | hS
      · simp [hS]
      · rw [h0, ENNReal.div_zero hS] at hs
        exact absurd hs not_top_lt
    · exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl hIt)).1 hs.le
  have hmain := (hyS.trans hSI).trans (mul_le_mul_right hIz _)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hM.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  rwa [dist_comm (f y), dist_comm (f z)]

end Quasiconformal

namespace Hyperbolic

/-- Mostow's main theorem: a group of finite covolume and an equivariant quasiconformal
homeomorphism give a conjugation.

Route: quasi-isometry of quasiconformal homeomorphisms by
`HalfSpaceModel.exists_isCoarseBilipschitz_of_dilatation`; the boundary map and its
quasisymmetry by `HalfSpaceModel.exists_boundaryData`; differentiability by
`Quasisymmetric.exists_hasFDerivAt_injective_ae`; the ergodic argument is replaced by Poincaré
recurrence, `HalfSpaceModel.ae_conical_of_finiteInvariant` and
`HalfSpaceModel.exists_boundaryMap_ne_of_finiteInvariant`; the boundary map is that of an isometry
by zooming at a conical point, `HalfSpaceModel.BoundaryData.exists_isometry`, instead of an
argument with absolute continuity on lines. Discreteness and the second group are not needed. -/
theorem exists_conj_of_quasiconformal_equivariant_proved (n : ℕ) (hn : 2 < n + 1) :
    letI : TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
      IsometryEquiv.compactOpenTopology (HalfSpaceModel n) (HalfSpaceModel n)
    ∀ (Γ Γ' : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)),
      DiscreteTopology Γ → DiscreteTopology Γ' → Γ.HasFiniteCovolume → Γ'.HasFiniteCovolume →
        ∀ (θ : Γ ≃* Γ') (φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n),
          Quasiconformal.IsQuasiconformal φ →
          (∀ (γ : Γ) (x : HalfSpaceModel n),
            φ ((γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) x) =
              (θ γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (φ x)) →
          ∃ ψ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ γ : Γ,
            (θ γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) =
              ψ * (γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) * ψ⁻¹ := by
  let _ : TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
    IsometryEquiv.compactOpenTopology (HalfSpaceModel n) (HalfSpaceModel n)
  intro Γ Γ' _ _ hΓ _ θ φ hφ he
  let _ : MeasurableSpace ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) := borel _
  have : BorelSpace ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) := ⟨rfl⟩
  obtain ⟨-, m, hm, hfin, hinv⟩ := hΓ
  have := IsometryEquiv.isTopologicalGroup_compactOpen (HalfSpaceModel n)
  have := IsometryEquiv.secondCountableTopology_compactOpen (HalfSpaceModel n)
  obtain ⟨-, C, hC⟩ := hφ
  exact HalfSpaceModel.exists_conj_isometry_of_quasiconformal (M := max C 0 + 1) (by omega)
    (IsometryEquiv.continuous_eval_compactOpen _) m hm (Γ'.subtype.comp θ.toMonoidHom) φ
    (fun x => Quasiconformal.eventually_dist_le_of_linearDilatation_lt
      ((hC x).trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2
        (by linarith [le_max_left C 0]))))
    he

end Hyperbolic

end
