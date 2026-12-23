import Canon.Geometry.Manifold.Jet.Basic
import Canon.Geometry.Manifold.Jet.Transversality
import Mathlib.LinearAlgebra.TensorPower.Symmetric

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

namespace smoothGermAt

variable {x : M} {y : N} {f : M → N} (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y)

def pullbackIdeal : Ideal (smoothGermAt I x) := (maximalIdeal I' y).map (pullback hf hxy)

abbrev MapLocalRing : Type _ := smoothGermAt I x ⧸ pullbackIdeal hf hxy

abbrev KTilde : Type _ := ↥(maximalIdeal I x) ⧸
  Submodule.comap (Submodule.subtype _) (pullbackIdeal hf hxy ⊔ maximalIdeal I x ^ 2)

abbrev LTilde : Type _ := ↥((maximalIdeal I x ^ 2).comap (pullback hf hxy)) ⧸
  Submodule.comap (Submodule.subtype _) (maximalIdeal I' y ^ 2)

abbrev KTildeCube : Type _ := SymmetricPower ℝ (Fin 3) (KTilde hf hxy)

abbrev LTildeCubeTarget : Type _ :=
  ↥(maximalIdeal I x * pullbackIdeal hf hxy ⊔ maximalIdeal I x ^ 3) ⧸ Submodule.comap
    (Submodule.subtype _) (maximalIdeal I x * pullbackIdeal hf hxy ⊔ maximalIdeal I x ^ 4)

def lTildeToCube : ↥((maximalIdeal I x * pullbackIdeal hf hxy ⊔ maximalIdeal I x ^ 3).comap
    (pullback hf hxy)) ⧸ Submodule.comap (Submodule.subtype _) (maximalIdeal I' y ^ 2)
    →ₛₗ[pullback hf hxy] LTildeCubeTarget hf hxy :=
  Submodule.mapQ _ _ ⟨⟨fun g => ⟨pullback hf hxy g, g.2⟩,
    fun g h => Subtype.ext (map_add _ g.1 h.1)⟩, fun c g => Subtype.ext (map_mul _ c g.1)⟩ (by
    intro g (hg : g.1 ∈ maximalIdeal I' y ^ 2)
    have hA : pullbackIdeal hf hxy ≤ maximalIdeal I x := Ideal.map_le_iff_le_comap.2 (by
      rintro ⟨_, φ, -, rfl⟩ (h : φ y = 0); exact (show φ (f x) = 0 from hxy ▸ h))
    have h2 := Ideal.mem_map_of_mem (pullback hf hxy) hg
    rw [Ideal.map_pow, sq] at h2
    exact Ideal.mem_sup_left (Ideal.mul_mono hA le_rfl h2))

end smoothGermAt

namespace Manifold

variable (I I') in
def HasSingularityTypeAt {k : ℕ} (S : Set (JetSpace I I' M N k)) (f : C^∞⟮I, M; I', N⟯) (x : M) :
    Prop :=
  jet I I' k f x ∈ S

namespace JetSpace

def truncate {k l : ℕ} (h : l ≤ k) : JetSpace I I' M N k → JetSpace I I' M N l :=
  Quotient.map' id fun _ _ hpq => ⟨hpq.1, hpq.2.1, fun m hm => hpq.2.2 m (hm.trans h)⟩

def iteratedDerivative {k : ℕ} (n : ℕ) (hn : n ≤ k) (σ : JetSpace I I' M N k) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E' :=
  Quotient.lift (fun p : M × C^∞⟮I, M; I', N⟯ => iteratedFDerivWithin ℝ n
    (writtenInExtChartAt I I' p.1 p.2) (range I) (extChartAt I p.1 p.1))
    (by rintro ⟨x, f⟩ ⟨y, g⟩ ⟨rfl, -, h⟩; exact h n hn) σ

def kernel {k : ℕ} (hk : 1 ≤ k) (σ : JetSpace I I' M N k) : Submodule ℝ E :=
  LinearMap.ker (differential hk σ : E →ₗ[ℝ] E')

abbrev Cokernel {k : ℕ} (hk : 1 ≤ k) (σ : JetSpace I I' M N k) : Type _ :=
  E' ⧸ LinearMap.range (differential hk σ : E →ₗ[ℝ] E')

def intrinsicSecondDerivative {k : ℕ} (hk : 2 ≤ k) (σ : JetSpace I I' M N k) :
    kernel (one_le_two.trans hk) σ →ₗ[ℝ] kernel (one_le_two.trans hk) σ →ₗ[ℝ]
      Cokernel (one_le_two.trans hk) σ :=
  let D := iteratedDerivative 2 hk σ
  LinearMap.mk₂ ℝ (fun u v => Submodule.mkQ _ (D ![(u : E), v]))
    (fun u₁ u₂ v => by rw [← map_add]; exact congrArg _ (D.cons_add ![(v : E)] u₁ u₂))
    (fun c u v => by rw [← map_smul]; exact congrArg _ (D.cons_smul ![(v : E)] c u))
    (fun u v₁ v₂ => by rw [← map_add]; exact congrArg _ ((D.curryLeft u).cons_add ![] v₁ v₂))
    (fun c u v => by rw [← map_smul]; exact congrArg _ ((D.curryLeft u).cons_smul ![] c v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

def thomBoardmanStratum (r : ℕ) : Set (JetSpace I I' M N 1) :=
  {σ | (differential le_rfl σ : E →ₗ[ℝ] E') ∈ LinearMap.corankLocus ℝ E E' r}

def preliminaryStratum (r : ℕ) : Set (JetSpace I I' M N 2) :=
  truncate one_le_two ⁻¹' thomBoardmanStratum r

def boardmanStratum (r s : ℕ) : Set (JetSpace I I' M N 2) :=
  {σ | σ ∈ preliminaryStratum r ∧ intrinsicSecondDerivative le_rfl σ ∈ LinearMap.corankLocus ℝ
    (kernel one_le_two σ) (kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ) s}

def intrinsicThirdDerivative (σ : JetSpace I I' M N 3) (v : E) : Cokernel (by decide) σ :=
  Submodule.mkQ _ (iteratedDerivative 3 le_rfl σ ![v, v, v] - (3 : ℝ) • iteratedDerivative 2
    (by decide) σ ![v, Classical.epsilon fun w => differential (by decide) σ w =
      iteratedDerivative 2 (by decide) σ ![v, v]])

def planeStratum (s t : ℕ) : Set (JetSpace I 𝓘(ℝ, Fin 2 → ℝ) M (Fin 2 → ℝ) 1) :=
  {σ | ((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp (differential le_rfl σ) :
    E →ₗ[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ E ℝ s} ∩ thomBoardmanStratum t

def planeStratumTwo (s t r : ℕ) : Set (JetSpace I 𝓘(ℝ, Fin 2 → ℝ) M (Fin 2 → ℝ) 2) :=
  truncate one_le_two ⁻¹' planeStratum s t ∩ boardmanStratum t r

def planeStratumThree (s : ℕ) : Set (JetSpace I 𝓘(ℝ, Fin 2 → ℝ) M (Fin 2 → ℝ) 3) :=
  {σ | truncate (by decide) σ ∈ planeStratumTwo 0 1 1 ∧ Module.finrank ℝ (Submodule.span ℝ
    (intrinsicThirdDerivative σ '' ((LinearMap.ker (intrinsicSecondDerivative (by decide) σ)).map
      (kernel (by decide) σ).subtype : Set E))) + s = 1}

end JetSpace

variable [FiniteDimensional ℝ E]

/-- The map `f` of a surface to the plane has a **Whitney fold** at `x`: its `2`-jet at `x` lies in
the Thom–Boardman stratum `S₁,₀`. That is, the differential of `f` at `x` has rank one, and the
second derivative along its kernel is not tangent to its image. The condition does not depend on
the coordinates of the plane. The cited page speaks of the stratum `S[01],0` of the stratification
refined by the projection `ℝ² → ℝ`: those are the folds at which the second coordinate of `f` is
not critical. A fold at which it is critical, such as that of `(x, y²)`, is a fold here too.

See more: standard textbooks
Convention: the stratum is `S₁,₀`, which contains the `S[01],0` of the page; for `M` a surface. -/
@[nolint unusedArguments]
def IsWhitneyFoldAt (_hdim : Module.finrank ℝ E = 2) (f : C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (x : M) : Prop := HasSingularityTypeAt I 𝓘(ℝ, Fin 2 → ℝ) (JetSpace.boardmanStratum 1 0) f x

/-- The map `f` of a surface to the plane has a **Whitney cusp** at `x`: the differential of `f` at
`x` has rank one, the second derivative along its kernel vanishes modulo its image, and for a
vector `v` of the kernel the intrinsic third derivative along `v` is not zero (the jet is of type
`S₁,₁,₀`) and some mixed second derivative `D²f(w, v)` is not in the image. The last condition says
that the `1`-jet of `f` is transverse to the stratum `S₁` at `x`; it holds for `(y³ + x y, x)` and
not for `(y³, x)`. The cited page speaks of the stratum `S[01],1,0` for the projection `ℝ² → ℝ` and
of generic maps, whose jets are transverse to the strata; here transversality is part of the
definition, and the second coordinate of `f` may be critical at `x`.

See more: standard textbooks
Convention: transversality to `S₁` is asked for; coordinates of the plane play no role; for `M` a surface. -/
@[nolint unusedArguments]
def IsWhitneyCuspAt (_hdim : Module.finrank ℝ E = 2) (f : C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (x : M) : Prop :=
  HasSingularityTypeAt I 𝓘(ℝ, Fin 2 → ℝ) {σ : JetSpace I 𝓘(ℝ, Fin 2 → ℝ) M (Fin 2 → ℝ) 3 |
    σ.truncate (by decide) ∈ JetSpace.boardmanStratum 1 1 ∧ ∃ v ∈ σ.kernel (by decide),
      σ.intrinsicThirdDerivative v ≠ 0 ∧ ∃ w, σ.iteratedDerivative 2 (by decide) ![w, v] ∉
        LinearMap.range (σ.differential (by decide) : E →ₗ[ℝ] Fin 2 → ℝ)} f x

/-- The map `f` of a surface to the plane has a **Morse point** at `x`, for the projection
`ℝ² → ℝ` to the second coordinate: the `2`-jet of `f` at `x` lies in the stratum `S[11],0`, and `x`
is a nondegenerate critical point of the second coordinate of `f`. For a generic map, the case of
the cited page, the second condition follows from the first: it says that the `1`-jet of `f` is
transverse to `S[11]` at `x`. It fails for the fold `(x, y²)`, whose second coordinate is critical
along a line.

See more: standard textbooks
Convention: transversality to `S[11]` is asked for, as nondegeneracy of the second coordinate; for `M` a surface. -/
@[nolint unusedArguments]
def IsPlaneMorseAt (_hdim : Module.finrank ℝ E = 2) (f : C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (x : M) : Prop :=
  HasSingularityTypeAt I 𝓘(ℝ, Fin 2 → ℝ) (JetSpace.planeStratumTwo 1 1 0) f x ∧
    IsNondegenerateCriticalPoint I (ContMDiffMap.comp
      (⟨fun y => y 1, (contDiff_apply ℝ ℝ 1).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; 𝓘(ℝ), ℝ⟯) f) x

end Manifold
