/-
Local parametrisations of representations, read on generators of the group.
-/
import Canon.Lemmas.Checks.CharacterVariety.RepresentationTopology
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Representations as a submanifold of a power of the group

The values of a representation on generators `s₁, …, s_m` of `π` put `Hom(π, G)` into `Gᵐ`.  The
local parametrisations `Goldman.IsLocalParametrization` ask for smooth values on every element of
`π`; it is proved here that they are exactly the smooth embeddings into `Gᵐ` onto an open piece of
this subset.

The smooth curves `Goldman.IsSmoothCurve` are likewise those whose values on finitely many
generators are smooth.

## Main results

* `Checks.isLocalParametrization_iff_generators`
* `Checks.isSmoothCurve_iff_generators`
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Checks

open Goldman

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- A vector that is killed by the differentials of two maps to a Lie group is killed by the
differential of their product. -/
theorem mfderiv_mul_apply_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K} {M : Type*} [TopologicalSpace M]
    [ChartedSpace K M] {f g : M → G} {x : M} (hf : MDifferentiableAt J I f x)
    (hg : MDifferentiableAt J I g x) {v : TangentSpace J x} (hfv : mfderiv J I f x v = 0)
    (hgv : mfderiv J I g x v = 0) : mfderiv J I (fun y => f y * g y) x v = 0 := by
  have hm : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (f x, g x) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  refine (DFunLike.congr_fun
    (hm.hasMFDerivAt.comp x (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt)).mfderiv v).trans ?_
  have h : (mfderiv J I f x).prod (mfderiv J I g x) v = 0 := Prod.ext hfv hgv
  exact (congrArg (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (f x, g x)) h).trans
    (map_zero _)

/-- **Parametrisations on generators**: let the elements `s i` generate `π`.  A map of an open
subset of `𝕜ⁿ` to the representations of `π` in `G` is a smooth local parametrisation exactly when
its values on the generators are a smooth embedding with injective differential, onto an open piece
of the set of the tuples that come from representations. -/
theorem isLocalParametrization_iff_generators {π ι : Type*} [Group π] {s : ι → π}
    (hs : Subgroup.closure (range s) = ⊤) {n : ℕ} {V : Opens (EuclideanSpace 𝕜 (Fin n))}
    {ψ : V → (π →* G)} :
    IsLocalParametrization I ψ ↔
      IsEmbedding (fun (x : V) i => ψ x (s i)) ∧
      (∃ O : Set (ι → G), IsOpen O ∧
        range (fun (x : V) i => ψ x (s i)) = O ∩ range fun (φ : π →* G) i => φ (s i)) ∧
      (∀ i, ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I ∞ fun x => ψ x (s i)) ∧
      ∀ (x : V) (v : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) x),
        (∀ i, mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I (fun y => ψ y (s i)) x v = 0) → v = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := homTopology π G
  let ev : (π →* G) → ι → G := fun φ i => φ (s i)
  have hinj : Function.Injective ev := fun φ φ' h =>
    MonoidHom.eq_of_eqOn_dense hs (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
  have hev : IsEmbedding ev := ⟨⟨homTopology_eq_induced_generators hs⟩, hinj⟩
  have hopen : IsOpen (range ψ) ↔ ∃ O : Set (ι → G), IsOpen O ∧
      range (fun (x : V) i => ψ x (s i)) = O ∩ range ev := by
    rw [hev.isInducing.isOpen_iff]
    refine exists_congr fun O => and_congr_right fun _ => ?_
    rw [show range (fun (x : V) i => ψ x (s i)) = ev '' range ψ from range_comp ev ψ,
      ← image_preimage_eq_inter_range, hinj.image_injective.eq_iff, eq_comm]
  refine ⟨fun h => ⟨hev.comp h.isEmbedding, hopen.1 h.isOpen_range, fun i => h.contMDiff (s i),
    fun x v hv => h.immersion x v fun γ => ?_⟩, fun ⟨h₁, h₂, h₃, h₄⟩ =>
      ⟨hev.of_comp_iff.1 h₁, hopen.2 h₂, fun γ => ?_, fun x v hv => h₄ x v fun i => hv (s i)⟩⟩
  · have hd : ∀ γ, MDifferentiableAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I (fun y => ψ y γ) x :=
      fun γ => (h.contMDiff γ).mdifferentiableAt (by simp)
    refine Subgroup.closure_induction
      (p := fun γ _ => mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I (fun y => ψ y γ) x v = 0)
      ?_ ?_ ?_ ?_ (hs ▸ Subgroup.mem_top γ)
    · rintro _ ⟨i, rfl⟩
      exact hv i
    · rw [show (fun y => ψ y 1) = fun _ => 1 from funext fun y => map_one (ψ y), mfderiv_const]
      rfl
    · intro a b _ _ ha hb
      rw [show (fun y => ψ y (a * b)) = fun y => ψ y a * ψ y b from
        funext fun y => map_mul (ψ y) a b]
      exact mfderiv_mul_apply_eq_zero (hd a) (hd b) ha hb
    · intro a _ ha
      have hi : MDifferentiableAt I I (fun g : G => g⁻¹) (ψ x a) :=
        (contMDiff_inv I ∞).mdifferentiableAt (by simp)
      rw [show (fun y => ψ y a⁻¹) = (fun g => g⁻¹) ∘ fun y => ψ y a from
        funext fun y => map_inv (ψ y) a]
      refine (mfderiv_comp_apply x hi (hd a) v).trans ?_
      rw [ha]
      exact map_zero _
  · refine Subgroup.closure_induction
      (p := fun γ _ => ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I ∞ fun x => ψ x γ)
      ?_ ?_ ?_ ?_ (hs ▸ Subgroup.mem_top γ)
    · rintro _ ⟨i, rfl⟩
      exact h₃ i
    · simpa only [map_one] using contMDiff_const
    · intro a b _ _ ha hb
      simp only [map_mul]
      exact ha.mul hb
    · intro a _ ha
      simp only [map_inv]
      exact ha.inv

/-- **Curves on generators**: let finitely many elements `s i` generate `π`.  A curve of
representations of `π` in `G` is smooth near the parameter `0` exactly when it is a smooth curve in
`Gᵐ`: its value at every generator is smooth near `0`. -/
theorem isSmoothCurve_iff_generators {π ι : Type*} [Group π] [Finite ι] {s : ι → π}
    (hs : Subgroup.closure (range s) = ⊤) {c : 𝕜 → (π →* G)} :
    IsSmoothCurve I c ↔
      ∀ i, ∃ u ∈ 𝓝 (0 : 𝕜), ContMDiffOn 𝓘(𝕜, 𝕜) I ∞ (fun t => c t (s i)) u := by
  refine ⟨fun ⟨u, hu, h⟩ i => ⟨u, hu, h (s i)⟩, fun h => ?_⟩
  choose u hu h using h
  refine ⟨⋂ i, u i, Filter.iInter_mem.2 hu, fun γ => ?_⟩
  refine Subgroup.closure_induction
    (p := fun γ _ => ContMDiffOn 𝓘(𝕜, 𝕜) I ∞ (fun t => c t γ) (⋂ i, u i))
    ?_ ?_ ?_ ?_ (hs ▸ Subgroup.mem_top γ)
  · rintro _ ⟨i, rfl⟩
    exact (h i).mono (iInter_subset u i)
  · simpa only [map_one] using contMDiffOn_const
  · intro a b _ _ ha hb
    simp only [map_mul]
    exact ha.mul hb
  · intro a _ ha
    simp only [map_inv]
    exact ha.inv

end Checks

end
