/-
Smooth fields along an embedded arc with values in given convex sets.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Fields along an arc

Along an embedded arc a smooth vector field of the manifold can be found whose values satisfy an
open condition that is convex in the vector, as soon as some vector satisfies it at every time;
and vectors along a curve can be combined linearly with smooth coefficients.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_field_along`: the field.
* `FieldTheoryResults.Orbifold.Dual.contMDiffWithinAt_combination`: combinations along a curve.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A field along an arc.** Along an injective curve on a compact set of times there is a smooth
vector field whose values satisfy an open condition, convex in the vector, that some vector
satisfies at every time. -/
theorem exists_field_along [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {h : ℝ → M}
    {K : Set ℝ} (hK : IsCompact K) (hh : ContinuousOn h K) (hinj : InjOn h K)
    {Ω : Set (ℝ × TangentBundle I M)} (hΩ : IsOpen Ω)
    (hconv : ∀ u x, Convex ℝ {v : TangentSpace I x | (u, (⟨x, v⟩ : TangentBundle I M)) ∈ Ω})
    (hne : ∀ u ∈ K, ∃ v : TangentSpace I (h u), (u, (⟨h u, v⟩ : TangentBundle I M)) ∈ Ω) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∀ u ∈ K, (u, (⟨h u, X (h u)⟩ : TangentBundle I M)) ∈ Ω := by
  classical
  let t : ∀ x : M, Set (TangentSpace I x) := fun x =>
    {v | ∀ u ∈ K, h u = x → (u, (⟨x, v⟩ : TangentBundle I M)) ∈ Ω}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv v' hv' a b ha hb hab u hu hx =>
    hconv u x (hv u hu hx) (hv' u hu hx) ha hb hab
  suffices Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ g : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, g x⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U, g y ∈ t y by
    obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
      (F_fiber := E) I (TangentSpace I : M → Type _) t ht Hloc
    exact ⟨X, fun u hu => hX (h u) u hu rfl⟩
  intro x₀
  have hclosed : ∀ J : Set ℝ, IsOpen J → IsClosed (h '' (K \ J)) := fun J hJ =>
    ((hK.diff hJ).image_of_continuousOn (hh.mono sdiff_subset)).isClosed
  by_cases hx : x₀ ∈ h '' K
  · obtain ⟨u₀, hu₀, rfl⟩ := hx
    obtain ⟨v₀, hv₀⟩ := hne u₀ hu₀
    set e := trivializationAt E (TangentSpace I : M → Type _) (h u₀)
    set c : E := (e ⟨h u₀, v₀⟩).2
    have hb : h u₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (h u₀)
    have hcont : ContinuousOn (fun z : ℝ × M => (z.1, e.toOpenPartialHomeomorph.symm (z.2, c)))
        (univ ×ˢ e.baseSet) := by
      refine continuous_fst.continuousOn.prodMk ?_
      refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_snd.prodMk continuous_const).continuousOn fun z hz => ?_
      rw [e.target_eq]
      exact ⟨hz.2, trivial⟩
    have hval : e.toOpenPartialHomeomorph.symm (h u₀, c) = ⟨h u₀, v₀⟩ := by
      have hs : (⟨h u₀, v₀⟩ : TangentBundle I M) ∈ e.source := e.mem_source.2 hb
      have h1 : e ⟨h u₀, v₀⟩ = (h u₀, c) := Prod.ext (e.coe_fst hs) rfl
      rw [← h1]
      exact e.toOpenPartialHomeomorph.left_inv hs
    have hO := hcont.isOpen_inter_preimage (isOpen_univ.prod e.open_baseSet) hΩ
    obtain ⟨J, V, hJ, hV, hu₀J, hV₀, hJV⟩ := isOpen_prod_iff.1 hO u₀ (h u₀)
      ⟨⟨trivial, hb⟩, by rw [mem_preimage, hval]; exact hv₀⟩
    refine ⟨(V ∩ e.baseSet) \ h '' (K \ J), ((hV.inter e.open_baseSet).sdiff
      (hclosed J hJ)).mem_nhds ⟨⟨hV₀, hb⟩, ?_⟩, fun y => e.symm y c, ?_, fun y hy u hu hy' => ?_⟩
    · rintro ⟨u, ⟨hu, huJ⟩, e'⟩
      exact huJ (hinj hu hu₀ e' ▸ hu₀J)
    · have hsec : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y : M => (y, c)) e.baseSet :=
        contMDiffOn_id.prodMk contMDiffOn_const
      refine (((e.contMDiffOn_symm (IB := I)).comp hsec fun y hy => ?_).congr fun y hy => ?_).mono
        fun y hy => hy.1.2
      · rw [e.target_eq]
        exact ⟨hy, trivial⟩
      · exact e.mk_symm hy c
    · have huJ : u ∈ J := by
        by_contra hn
        exact hy.2 ⟨u, ⟨hu, hn⟩, hy'⟩
      have h1 := (hJV (show (u, y) ∈ J ×ˢ V from ⟨huJ, hy.1.1⟩)).2
      rw [mem_preimage] at h1
      rwa [← e.mk_symm hy.1.2 c] at h1
  · exact ⟨(h '' K)ᶜ, (hK.image_of_continuousOn hh).isClosed.isOpen_compl.mem_nhds hx, fun _ => 0,
      (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffOn,
      fun y hy u hu hy' => absurd ⟨u, hu, hy'⟩ hy⟩

/-- **Combinations along a curve.** Smooth linear combinations of two smooth vectors along a
curve are smooth. -/
theorem contMDiffWithinAt_combination {h : ℝ → M} {a b : ℝ → ℝ} {v v' : ℝ → E} {S : Set ℝ} {u : ℝ}
    (ha : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a S u)
    (hb : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ b S u)
    (hv : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun w => (⟨h w, v w⟩ : TangentBundle I M)) S u)
    (hv' : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun w => (⟨h w, v' w⟩ : TangentBundle I M)) S u) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun w => (⟨h w, a w • v w + b w • v' w⟩ : TangentBundle I M)) S u := by
  obtain ⟨hproj, hv⟩ := contMDiffWithinAt_totalSpace.1 hv
  obtain ⟨-, hv'⟩ := contMDiffWithinAt_totalSpace.1 hv'
  refine contMDiffWithinAt_totalSpace.2 ⟨hproj, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (h u)
  have hev : ∀ᶠ w in 𝓝[S] u, h w ∈ e.baseSet :=
    hproj.continuousWithinAt.eventually_mem
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (h u)))
  have key : ∀ w, h w ∈ e.baseSet → (e ⟨h w, a w • v w + b w • v' w⟩).2 =
      a w • (e ⟨h w, v w⟩).2 + b w • (e ⟨h w, v' w⟩).2 := fun w hw => by
    have hl := e.linear ℝ hw
    exact (hl.map_add _ _).trans (congrArg₂ (· + ·) (hl.map_smul _ _) (hl.map_smul _ _))
  exact ((ha.smul hv).add (hb.smul hv')).congr_of_eventuallyEq (hev.mono key)
    (key u (FiberBundle.mem_baseSet_trivializationAt' (h u)))

end FieldTheoryResults.Orbifold.Dual

end
