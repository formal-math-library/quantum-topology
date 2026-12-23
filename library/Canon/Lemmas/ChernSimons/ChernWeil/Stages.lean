/-
Singular cycles of the universal base carried to the base of finitely many coordinates.
-/
import Canon.Lemmas.ChernSimons.Universal.ChainsToFinite
import Canon.Lemmas.SingularHomology.HomotopyBoundary

/-!
# Singular cycles of the universal base

A singular cycle of the orbit space of the frames of `ℓ²` is homologous to the image of a singular
cycle of the orbit space of the frames of `ℂ^N` for some `N`.

## Main results

* `PrincipalBundle.IsSmooth.exists_homologous_of_deformation`: cycles carried by an equivariant
  deformation.
* `ChernSimons.Universal.exists_homologous_finiteBase`: the cycle of the finite base.
-/

open Bundle ContinuousLinearMap MulOpposite Set Manifold SingularSubdivision
open scoped Manifold ContDiff Topology

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]
  {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G N} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]

/-- **A deformation carries singular cycles.** Let `K` deform the open set `W` of the total space
equivariantly to `ι ∘ r`, with `j` the map of bases of the bundle map `ι`.  A singular cycle over
the image of `W` is homologous to the image by `j` of a singular cycle. -/
theorem IsSmooth.exists_homologous_of_deformation (hP : P.IsSmooth IM I IP)
    (hQ : Q.IsSmooth IN I IQ) {W : Set P.E} (hW : IsOpen W)
    {r : P.E → Q.E} (hr : ContMDiffOn IP IQ ∞ r W)
    (hrG : ∀ (g : G) p, p ∈ W → r (op g • p) = op g • r p)
    {ι : Q.E → P.E} (j : C(N, M)) (hjι : ∀ q, j (Q.proj q) = P.proj (ι q))
    {K : ℝ × P.E → P.E} (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) IP ∞ K (univ ×ˢ W))
    (hKG : ∀ (g : G) t p, p ∈ W → K (t, op g • p) = op g • K (t, p))
    (hK₀ : ∀ p ∈ W, K (0, p) = p) (hK₁ : ∀ p ∈ W, K (1, p) = ι (r p))
    {k : ℕ} {z : SChain M (k + 1)} (hz : ∀ σ ∈ z.support, range σ ⊆ P.proj '' W)
    (hzc : sbdry M k z = 0) :
    ∃ z' : SChain N (k + 1), sbdry N k z' = 0 ∧
      ∃ w, sbdry M (k + 1) w = push j (k + 1) z' - z := by
  let V : TopologicalSpace.Opens M := ⟨P.proj '' W, P.isOpenMap_proj W hW⟩
  obtain ⟨h, hh, hhK⟩ := hP.exists_descent (IY := IM) (V := V) hW
    (hP.contMDiff_proj.comp_contMDiffOn hK)
    (fun g t p hp => by rw [Function.comp_apply, hKG g t p hp, P.proj_smul, Function.comp_apply])
    Subset.rfl
  obtain ⟨ρ, hρ, hρr⟩ := hP.exists_descent (IT := 𝓘(ℝ, ℝ)) (IY := IN) (V := V) (T := ℝ) hW
    (f := fun x => Q.proj (r x.2))
    (hQ.contMDiff_proj.comp_contMDiffOn (hr.comp contMDiffOn_snd fun x hx => hx.2))
    (fun g t p hp => by simp only [hrG g p hp, Q.proj_smul]) Subset.rfl
  obtain ⟨d, hd⟩ : ∃ d : SChain V (k + 1), push ⟨(↑), continuous_subtype_val⟩ (k + 1) d = z :=
    exists_push_val_eq (S := (V : Set M)) hz
  have hd₀ : sbdry V k d = 0 := push_injective (φ := ⟨_, continuous_subtype_val⟩)
    Subtype.val_injective (by rw [push_sbdry, hd, hzc, map_zero])
  let ρ₀ : C(V, N) := ⟨fun x => ρ (0, x), hρ.continuous.comp (by fun_prop)⟩
  obtain ⟨w, hw⟩ := exists_sbdry_eq_push_sub_push ⟨h, hh.continuous⟩ hd₀
  refine ⟨push ρ₀ (k + 1) d, by rw [← push_sbdry, hd₀, map_zero], w, ?_⟩
  have e₀ : (⟨h, hh.continuous⟩ : C(ℝ × V, M)).comp ((ContinuousMap.const V 0).prodMk (.id V)) =
      ⟨(↑), continuous_subtype_val⟩ := ContinuousMap.ext fun x => by
    obtain ⟨-, p, hp, rfl⟩ := x
    exact (hhK 0 p (mem_image_of_mem _ hp) hp).trans (congrArg P.proj (hK₀ p hp))
  have e₁ : (⟨h, hh.continuous⟩ : C(ℝ × V, M)).comp ((ContinuousMap.const V 1).prodMk (.id V)) =
      j.comp ρ₀ := ContinuousMap.ext fun x => by
    obtain ⟨-, p, hp, rfl⟩ := x
    exact (hhK 1 p (mem_image_of_mem _ hp) hp).trans ((congrArg P.proj (hK₁ p hp)).trans
      ((hjι _).symm.trans (congrArg j (hρr 0 p (mem_image_of_mem _ hp) hp).symm)))
  rw [hw, e₀, e₁, hd, push_push]

end PrincipalBundle

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] (R : FrameRep I G)

-- the real structures of `ℓ²` agree only up to unfolding
set_option backward.isDefEq.respectTransparency false in
/-- **Singular cycles come from finitely many coordinates.** A singular cycle of the universal base
is homologous to the image of a singular cycle of the base of the frames of `ℂ^N`. -/
theorem exists_homologous_finiteBase {k : ℕ} {z : SChain (frameBase R EllTwo) (k + 1)}
    (hz : sbdry (frameBase R EllTwo) k z = 0) :
    ∃ N, R.n ≤ N ∧ ∃ z' : SChain (frameBase R (EuclideanSpace ℂ (Fin N))) (k + 1),
      sbdry (frameBase R (EuclideanSpace ℂ (Fin N))) k z' = 0 ∧
        ∃ w, sbdry (frameBase R EllTwo) (k + 1) w =
          push ⟨frameBaseMap R (coordIncl N) (adjoint_coordIncl_comp N),
            (contMDiff_frameBaseMap R (coordIncl N) (adjoint_coordIncl_comp N)).continuous⟩
              (k + 1) z' - z := by
  obtain ⟨N₁, hN₁⟩ := exists_subset_image_truncatable R
    (z.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous)
  obtain ⟨r, D, hr, hrG, -, hD, hDG, hD₀, hD₁⟩ :=
    exists_truncation R (nonempty_truncatable R (le_max_left R.n N₁))
  refine ⟨max R.n N₁, le_max_left _ _, ?_⟩
  exact (frameBundle_isSmooth R EllTwo).exists_homologous_of_deformation
    (frameBundle_isSmooth R (EuclideanSpace ℂ (Fin (max R.n N₁)))) (isOpen_truncatable R _) hr hrG
    (ι := FrameSpace.map (coordIncl _) (adjoint_coordIncl_comp _)) _
    (fun F => (frameProj_map R _ _ F).symm) hD hDG hD₀
    (fun F hF => FrameSpace.ext (hD₁ F hF)) (fun σ hσ =>
      (subset_biUnion_of_mem (u := fun σ : C(Splx (k + 1), frameBase R EllTwo) => range σ)
        hσ).trans (hN₁.trans (image_mono (truncatable_mono R (le_max_right _ _))))) hz

end ChernSimons.Universal
