/-
The union of an increasing sequence of compact manifolds that bound.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollaredBoundary
import Canon.Lemmas.Manifold.FundamentalChainLimit
import Canon.Lemmas.Manifold.ProperUnion

/-!
# Fillings of open manifolds as unions of compact ones

An oriented manifold `N` that is not compact, with a proper map to `X`, is filled step by step: the
boundaries of compact manifolds `A n` contain larger and larger parts of `N`, and what remains of
the boundary is sent farther and farther away.  The union of the `A n` is a manifold with boundary
`N`, to which the map to `X` extends as a proper map.  If the images of fundamental cycles of the
`A n` are homologous to a chain `b` over larger and larger compact sets, the image of a fundamental
chain of the union is homologous to `b`.

## Main results

* `BordismB.exists_union_of_bounding`
-/

open AlgebraicTopology BordismB Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BordismB

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {P : ℕ → Type} [∀ n, TopologicalSpace (P n)] [∀ n, ChartedSpace H (P n)]
  [∀ n, IsManifold J ∞ (P n)] {oP : ∀ n, Manifold.Orientation J (P n)}

/-- **The union of compact fillings.**  The manifolds `A n` bound the manifolds `P n`; `κ n` is the
inclusion of `A n` in `A (n + 1)`, which is glued from `A n` and something else along the wall
`V n`.  The maps `F n` of the `A n` to `X` send `V n`, and what is added to `A n`, off the member
`K n` of an exhaustion of `X`.  The part of the manifold `N` which `f` sends to `K n` is, by `ψ n`,
the part of the boundary `P n` which `F n` sends to `K n`.  The fundamental cycle `z n` of `A n`
agrees with the next one over `K n`, and there its image is homologous to `b`, by the chains `e n`,
which agree with the next ones there as well.

Then `N` is the oriented boundary of a manifold `W`, the map `f` extends to a proper map `G` of `W`,
and the image of a fundamental chain of `W` is homologous to `b`. -/
theorem exists_union_of_bounding [NeZero m]
    (A : ∀ n, Bounding J (P n) (oP n)) {V : ∀ n, Set (A n).carrier} (hV : ∀ n, IsClosed (V n))
    {κ : ∀ n, C((A n).carrier, (A (n + 1)).carrier)} (hκ : ∀ n, Injective (κ n))
    (hκd : ∀ n, ∀ a ∉ V n, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (κ n) a ∧
      (A n).orientation.PreservesAt (A (n + 1)).orientation (κ n) a)
    (hκV : ∀ n a, κ n a ∉ V (n + 1))
    (K : CompactExhaustion X) {F : ∀ n, C((A n).carrier, X)}
    (hF : ∀ n a, F (n + 1) (κ n a) = F n a) (hFV : ∀ n, ∀ a ∈ V n, F n a ∉ K n)
    (hFK : ∀ n a, F (n + 1) a ∈ K n → a ∈ range (κ n))
    (oN : Manifold.Orientation (𝓡 m) N) {f : C(N, X)} (hf : IsProperMap f) {ψ : ∀ n, N → P n}
    (hψ : ∀ n x, f x ∈ K n → IsLocalDiffeomorphAt (𝓡 m) J ∞ (ψ n) x ∧ oN.PreservesAt (oP n) (ψ n) x)
    (hψi : ∀ n, InjOn (ψ n) (f ⁻¹' K n))
    (hψF : ∀ n x, f x ∈ K n → F n ((A n).collar (halfLineMk 0, ψ n x)) = f x)
    (hψκ : ∀ n x, f x ∈ K n → κ n ((A n).collar (halfLineMk 0, ψ n x)) =
      (A (n + 1)).collar (halfLineMk 0, ψ (n + 1) x))
    (hψs : ∀ n p, F n ((A n).collar (halfLineMk 0, p)) ∈ K n → ∃ x, f x ∈ K n ∧ ψ n x = p)
    {z : ∀ n, singularChain (A n).carrier (m + 1)}
    (hz : ∀ n, IsFundamentalCycle (A n).orientation (z n))
    (hzκ : ∀ n, z (n + 1) - singularChainPush (m + 1) (κ n) (z n) ∈
      singularChainsIn (A (n + 1)).carrier (F (n + 1) ⁻¹' (K n)ᶜ) (m + 1))
    {b : locallyFiniteChains X (m + 1)} {e : ℕ → singularChain X (m + 2)}
    (he : ∀ n, e (n + 1) - e n ∈ singularChainsIn X (K n)ᶜ (m + 2))
    (heb : ∀ n s, SimplexMeets s (K n) → singularChainBoundary X (m + 2) (e n) s =
      singularChainPush (m + 1) (F n) (z n) s - b.1 s) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SigmaCompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) W) (_ : IsManifold (𝓡∂ (m + 1)) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ (m + 1)) W) (j : N → W) (G : C(W, X)) (hG : IsProperMap G)
      (w : locallyFiniteChains W (m + 1)) (e : locallyFiniteChains X (m + 2)),
      ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧ oN.IsBoundary j oW ∧ (∀ x, G (j x) = f x) ∧
        IsFundamentalChain oW 1 w ∧
        locallyFiniteBoundary (m + 1) e = locallyFinitePush (m + 1) hG w - b := by
  obtain ⟨W₀, _, _, _, _, _, oW₀, ι, G, hG, hικ, hιi, hιd, hGι, hGK⟩ :=
    exists_properUnion (fun n => (A n).orientation) hV hκ hκd hκV K hF hFK
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = m + 1 := (hz 0).1
  -- the boundary of the union
  let q : ∀ n, N → (A n).carrier := fun n x => (A n).collar (halfLineMk 0, ψ n x)
  have hqV : ∀ n x, f x ∈ K n → q n x ∉ V n := fun n x hx h => hFV n _ h (hψF n x hx ▸ hx)
  let j : N → W₀ := fun x => ι (K.find (f x)) (q (K.find (f x)) x)
  have hj : ∀ n x, f x ∈ K n → j x = ι n (q n x) := fun n x hx => by
    have h := K.mem_iff_find_le.1 hx
    clear hx
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      rw [ih, ← hικ]
      exact congrArg _ (hψκ n x (K.mem_iff_find_le.2 h))
  have hGj : ∀ x, G (j x) = f x := fun x => by
    have h := K.mem_find (f x)
    rw [hj _ x h, hGι]
    exact hψF _ x h
  have hnear : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, f y ∈ K n := fun x =>
    ⟨K.find (f x) + 1, f.continuous.continuousAt.eventually (mem_interior_iff_mem_nhds.1
      (K.subset_interior_succ _ (K.mem_find (f x))))⟩
  have hcol : ∀ x, ∃ c : EuclideanHalfSpace 1 × N → W₀,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod J) ∞ c (halfLineMk 0, x) ∧
      (halfLine.prod oN).PreservesAt (-oW₀) c (halfLineMk 0, x) ∧
      (fun y => c (halfLineMk 0, y)) =ᶠ[𝓝 x] j := fun x => by
    obtain ⟨n, hn⟩ := hnear x
    have hx := hn.self_of_nhds
    obtain ⟨h1, h2⟩ := hψ n x hx
    obtain ⟨h3, h4⟩ := hιd n _ (hqV n x hx)
    have h5 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod J) ∞ (Prod.map id (ψ n))
        (halfLineMk 0, x) :=
      .prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph _) h1
    have h6 := (A n).isLocalDiffeomorph_collar (halfLineMk 0, ψ n x)
    refine ⟨ι n ∘ (A n).collar ∘ Prod.map id (ψ n), (h5.comp _ _ h6).comp _ _ h3, ?_, ?_⟩
    · have h7 : (halfLine.prod oN).PreservesAt (-(A n).orientation)
          ((A n).collar ∘ Prod.map id (ψ n)) (halfLineMk 0, x) :=
        Orientation.PreservesAt.comp ((A n).reverses_collar _)
          (Orientation.PreservesAt.prodMap (halfLine.preservesAt_id _) h2 mdifferentiableAt_id
            (h1.mdifferentiableAt (by simp)))
          (h6.mdifferentiableAt (by simp)) (h5.mdifferentiableAt (by simp))
      exact Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2 h4) h7
        (h3.mdifferentiableAt (by simp)) ((h5.comp _ _ h6).mdifferentiableAt (by simp))
    · filter_upwards [hn] with y hy
      exact (hj n y hy).symm
  have hjc : Continuous j := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨c, hc, -, hcj⟩ := hcol x
    exact ((hc.contMDiffAt.continuousAt.comp (Continuous.prodMk_right _).continuousAt).congr hcj)
  have hji : Injective j := fun x y h => by
    have h' : f x = f y := by rw [← hGj, ← hGj, h]
    have hx := K.mem_find (f x)
    have hy : f y ∈ K (K.find (f x)) := h' ▸ hx
    rw [hj _ x hx, hj _ y hy] at h
    exact hψi _ hx hy (congrArg Prod.snd ((A _).injective_collar (hιi _ h)))
  have hje : IsEmbedding j := by
    have h1 : IsProperMap (G ∘ j) := (funext hGj : G ∘ j = f) ▸ hf
    exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hjc hji
      (isProperMap_of_comp_of_t2 hjc G.continuous h1).isClosedMap).isEmbedding
  have hjr : range j = ((𝓡∂ 1).prod J).boundary W₀ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, rfl⟩
      have hx := K.mem_find (f x)
      rw [hj _ x hx]
      refine ((hιd _ _ (hqV _ x hx)).1.isBoundaryPoint_iff (by simp)).1 ?_
      exact (A _).boundary_eq.ge ⟨_, by simp [halfLineMk], rfl⟩
    · obtain ⟨n, hn⟩ := K.exists_mem (G w)
      obtain ⟨a, rfl⟩ := hGK n w hn
      rw [hGι] at hn
      obtain ⟨⟨t, p⟩, ht, rfl⟩ := (A n).boundary_eq.le
        (((hιd n a fun h => hFV n a h hn).1.isBoundaryPoint_iff (by simp)).2 hw)
      obtain rfl : t = halfLineMk 0 := (val_zero_eq_zero_iff t).1 ht
      obtain ⟨x, hx, rfl⟩ := hψs n p hn
      exact ⟨x, hj n x hx⟩
  obtain ⟨W, _, _, _, oW, Ψ, hΨ, hjs, hjb⟩ := exists_halfSpace_of_collars hE hje hjr hcol
  -- the chains
  have hG' : IsProperMap (G ∘ Ψ.symm) := hG.comp Ψ.symm.toHomeomorph.isProperMap
  let G' : C(W, X) := ⟨G ∘ Ψ.symm, hG'.continuous⟩
  let ι' : ∀ n, C((A n).carrier, W) := fun n => ⟨Ψ ∘ ι n, Ψ.continuous.comp (ι n).continuous⟩
  have hGι' : ∀ n a, G' (ι' n a) = F n a := fun n a =>
    (congrArg G (Ψ.symm_apply_apply _)).trans (hGι n a)
  let K' : CompactExhaustion W :=
    { toFun := fun n => G' ⁻¹' K n
      isCompact' := fun n => hG'.isCompact_preimage (K.isCompact n)
      subset_interior_succ' := fun n => (preimage_mono (K.subset_interior_succ n)).trans
        (preimage_interior_subset_interior_preimage G'.continuous)
      iUnion_eq' := by rw [← preimage_iUnion, K.iUnion_eq, preimage_univ] }
  obtain ⟨w, hw, hwz⟩ := exists_isFundamentalChain_limit (oW := oW) K' (ι := ι')
    (fun n => Ψ.injective.comp (hιi n)) (fun n y hy => by
      obtain ⟨a, ha⟩ := hGK n _ hy
      exact ⟨a, (congrArg Ψ ha).trans (Ψ.apply_symm_apply y)⟩) (fun n a ha => by
      obtain ⟨h1, h2⟩ := hιd n a fun h => hFV n a h (hGι' n a ▸ ha)
      exact ⟨h1.comp _ _ (Ψ.isLocalDiffeomorph _), Orientation.PreservesAt.comp (f := ι n) (hΨ _) h2
        (Ψ.mdifferentiable (by simp) _) (h1.mdifferentiableAt (by simp))⟩) hz fun n => by
      have h1 : ι' n = (ι' (n + 1)).comp (κ n) :=
        ContinuousMap.ext fun a => congrArg Ψ (hικ n a).symm
      rw [h1, singularChainPush_comp, ← map_sub]
      have h2 : MapsTo (ι' (n + 1)) (F (n + 1) ⁻¹' (K n)ᶜ) (K' n)ᶜ := fun a ha h =>
        ha (hGι' (n + 1) a ▸ h)
      exact singularChainPush_mem_singularChainsIn _ _ h2 (hzκ n)
  obtain ⟨e', he'⟩ := exists_locallyFinite_limit K ⊥ e fun n => Submodule.mem_sup_right (he n)
  have : T2Space W := Ψ.toHomeomorph.t2Space
  refine ⟨W, _, inferInstance, isSigmaCompact_univ_iff.1 ⟨K', K'.isCompact,
    K'.iUnion_eq⟩, _, inferInstance, oW, Ψ ∘ j, G', hG', w, e', hjs, hjb, fun x => ?_, hw,
    Subtype.ext (funext fun s => ?_)⟩
  · exact (congrArg G (Ψ.symm_apply_apply _)).trans (hGj x)
  obtain ⟨n, hn⟩ := K.exists_mem (SingularSimplex.toMap s (stdSimplex.vertex 0))
  obtain ⟨r, hr, hre⟩ := he' n
  rw [(Submodule.mem_bot ℤ).1 hr, add_zero] at hre
  refine (locallyFiniteBoundary_apply_eq hre ⟨_, hn⟩).trans ((heb n s ⟨_, hn⟩).trans ?_)
  refine congrArg (· - b.1 s) ?_
  have h1 : F n = G'.comp (ι' n) := ContinuousMap.ext fun a => (hGι' n a).symm
  rw [h1, singularChainPush_comp]
  refine (extendChainMap_apply_eq _ (fun t t' ht ⟨p, hp⟩ => ?_) (hwz n) ⟨_, hn⟩).symm
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (mem_singularChainsIn_iff _).1 (singularChainPush_mem_singularChainsIn
    _ G' (fun _ h => mem_image_of_mem G' h) (single_mem_singularChainsIn_of_forall_mem t
      (fun q => mem_range_self q) 1)) t' (Finsupp.mem_support_iff.2 ht) p
  exact ⟨r, (congrArg (· ∈ K n) hr).mpr hp⟩

end BordismB
