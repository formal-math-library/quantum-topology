import Canon.Lemmas.Bordism.Higher.ClosedManifoldLoop
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.EulerCharTheory

/-!
# The Euler field theory at closed manifolds

A compact `n`-dimensional submanifold of a vector space, held at height `0` between the first and
the last interval of each direction, is a bordism from the empty manifold to itself.  The Euler
field theory takes it to its Euler characteristic.

## Main results

* `HigherBord.StablePBordTuple.exists_closed`: the submanifold as a bordism.
* `HigherBord.PBordGamma.exists_closed_eulerBox_eq`: the value of the Euler field theory there.
-/

open Set Topology AlgebraicTopology HigherCat
open IntegralTransform.Surface (continuous_toInf restrictInf_toInf)

namespace HigherBord

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n d : ℕ} {S : Set V}

/-- A compact submanifold of a vector space, held at height `0` between the first and the last
interval of each direction, is a bordism from the empty manifold to itself. -/
theorem StablePBordTuple.exists_closed {k : Fin d → ℕ} (hk : ∀ i, k i ≠ 0)
    (hS : IsSubmanifold n S) (hc : IsCompact S) :
    ∃ p : StablePBordTuple n d 1 k 0, Nonempty (S ≃ₜ ↥(p.1.2 0)) ∧
      ∀ x ∈ p.1.2 0, ∀ i, (p.1.1 i).b 0 x.2.2 < x.2.1 i ∧
        x.2.1 i < (p.1.1 i).a (Fin.last (k i)) x.2.2 := by
  let I : ∀ i : Fin d, IntSimplex (k i) 0 := fun i => IntSimplex.gap (k i) 0
  have hlast : ∀ i, Fin.last (k i) ≠ 0 := fun i h => hk i (congrArg Fin.val h)
  have ha : ∀ i s, (I i).a (Fin.last (k i)) s = 1 := fun i s => if_neg (hlast i)
  have hb : ∀ i s, (I i).b (Fin.last (k i)) s = 2 := fun i s => if_neg (hlast i)
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let A : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) × (Fin d → ℝ) :=
    (ContinuousLinearMap.inl ℝ _ _).comp (e : V →L[ℝ] _)
  have hA : Function.Injective A := fun v w h => e.injective (congrArg Prod.fst h)
  have hAe : IsEmbedding A := (A.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hA)).isEmbedding
  have h0 : ∀ y ∈ A '' S, y.2 = 0 := by
    rintro _ ⟨v, -, rfl⟩
    rfl
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_of_isSubmanifold (n := n) I (A '' S)
    (fun y hy i => by
      rw [h0 y hy, hb]
      exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩)
    (((hc.image A.continuous).image continuous_fst).isBounded)
    (fun y hy _ => (hc.image A.continuous).isClosed.closure_subset hy)
    (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, F, hcn, hF⟩ := hS v hv
      obtain ⟨c', F', hc', hF', -⟩ := hF.exists_image (M' := A '' S) A.contDiff
        (by rwa [A.fderiv]) (Filter.Eventually.of_forall fun z hz => mem_image_of_mem A hz)
        fun W hW => by
          obtain ⟨U, hU, hUW⟩ := (hAe.nhds_eq_comap v ▸ hW : W ∈ Filter.comap A (𝓝 (A v)))
          filter_upwards [hU]
          rintro _ hz ⟨w, hw, rfl⟩
          exact ⟨w, ⟨hw, hUW hz⟩, rfl⟩
      exact ⟨c', F', by omega, hF'⟩)
    (fun i j y hy h1 h2 => by
      rw [h0 y hy] at h1 h2
      change (if j = 0 then (-2 : ℝ) else 1) ≤ 0 at h1
      change (0 : ℝ) ≤ if j = 0 then (-1 : ℝ) else 2 at h2
      split_ifs at h1 h2 <;> linarith)
  let g : S → TotalInf d 0 := fun v => Total.toInf (e v.1, 0, ExtSimplex.vertex 0)
  have hg : Continuous g := continuous_toInf.comp
    ((e.continuous.comp continuous_subtype_val).prodMk continuous_const)
  have hi : Function.Injective g := fun v w h => Subtype.ext (e.injective
    (congrArg Prod.fst (Function.LeftInverse.injective restrictInf_toInf h)))
  have hr : range g = Total.toInf '' σ.M := by
    rw [hM]
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨v.1, v.2, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨v, hv, hx⟩, rfl⟩
      exact ⟨⟨v, hv⟩, congrArg Total.toInf (Prod.ext (congrArg Prod.fst hx :) (Prod.ext
        (congrArg Prod.snd hx :) (ExtSimplex.eq_vertex_zero _).symm))⟩
  have := isCompact_iff_compactSpace.1 hc
  refine ⟨⟨(I, fun _ => Total.toInf '' σ.M), ⟨_, fun _ => ⟨σ, hI, rfl⟩⟩, Subsingleton.pairwise⟩,
    ⟨(hg.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i
  rw [hM] at hx
  have hx0 : x.2.1 = 0 := h0 _ hx
  change (-1 : ℝ) < x.2.1 i ∧ x.2.1 i < (I i).a (Fin.last (k i)) x.2.2
  rw [ha, hx0]
  exact ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩

/-- The Euler field theory takes a compact submanifold of a vector space, as a bordism from the
empty manifold to itself, to its Euler characteristic. -/
theorem PBordGamma.exists_closed_eulerBox_eq {K : Fin d → SimplexCategory}
    (hK : ∀ i, (K i).len ≠ 0) (hS : IsSubmanifold n S) (hc : IsCompact S) :
    ∃ p : StablePBordTuple n d 1 (fun i => (K i).len) 0, Nonempty (S ≃ₜ ↥(p.1.2 0)) ∧
      (∀ x ∈ p.1.2 0, ∀ i, (p.1.1 i).b 0 x.2.2 < x.2.1 i ∧
        x.2.1 i < (p.1.1 i).a (Fin.last (K i).len) x.2.2) ∧
      (eulerBox p 0).1 0 (fun _ => Fin.last _) = eulerCharacteristic S := by
  obtain ⟨p, ⟨e⟩, hp⟩ := StablePBordTuple.exists_closed hK hS hc
  exact ⟨p, ⟨e⟩, hp, (eulerBox_eq_eulerCharacteristic p 0 fun x hx i => (hp x hx i).1.le).trans
    (eulerCharacteristic_eq_of_homeomorph e).symm⟩

end HigherBord
