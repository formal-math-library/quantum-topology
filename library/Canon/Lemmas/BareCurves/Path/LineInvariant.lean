/-
Intersection numbers of closed surfaces in the resolved conifold with a four-chain.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Canon.Homfly.FramedAnnulus.SkeinCount.Deformation
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.HitChains

/-!
# Closed surfaces and the zero section

Closed surfaces in the resolved conifold can be shrunk to its zero section, which does not meet the
Lagrangian threefolds of knots.  So they have intersection numbers with the four-chains of these
threefolds, which only depend on their homotopy class and do not change along a path.

## Main results

* `BareCurves.exists_isHomotopyInvariant`: the intersection number is an invariant of homotopy.
-/

open ConifoldTransition Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]

/-- Multiplication by numbers in the fibres of the resolved conifold. -/
private theorem exists_shrink {e : ℝ → X → Coord} (he : Continuous fun q : ℝ × X => e q.1 q.2)
    (he' : ∀ t, IsEmbedding (e t) ∧ range (e t) = resolvedConifold)
    (he'' : IsProperMap fun q : ℝ × X => (q.1, e q.1 q.2)) :
    ∃ G : ℝ × ℝ × X → X, Continuous G ∧
      ∀ q, e q.1 (G q) = ((e q.1 q.2.2).1, q.2.1 • (e q.1 q.2.2).2) := by
  have h (q : ℝ × ℝ × X) : ∃ y, e q.1 y = ((e q.1 q.2.2).1, q.2.1 • (e q.1 q.2.2).2) := by
    have h1 : e q.1 q.2.2 ∈ resolvedConifold := (he' q.1).2 ▸ mem_range_self _
    have h2 : ((e q.1 q.2.2).1, q.2.1 • (e q.1 q.2.2).2) ∈ resolvedConifold := by
      refine ⟨h1.1, ?_⟩
      have h3 := congrArg (q.2.1 • ·) h1.2
      simpa [← Matrix.mul_smul] using h3
    rwa [← (he' q.1).2] at h2
  choose G hG using h
  refine ⟨G, ?_, hG⟩
  have hinj : Function.Injective fun q : ℝ × X => (q.1, e q.1 q.2) := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact Prod.ext rfl ((he' t).1.injective h)
  have hind := (IsClosedEmbedding.of_continuous_injective_isClosedMap he''.continuous hinj
    he''.isClosedMap).isInducing
  have h1 : Continuous fun q : ℝ × ℝ × X => (q.1, G q) := by
    rw [hind.continuous_iff]
    simp only [Function.comp_def, hG]
    have h2 : Continuous fun q : ℝ × ℝ × X => e q.1 q.2.2 :=
      he.comp (continuous_fst.prodMk continuous_snd.snd)
    fun_prop
  exact continuous_snd.comp h1

variable [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Intersection numbers with a four-chain.** Closed surfaces that shrink to the zero section and
do not meet the threefold on the way have the same intersection number with the four-chains at all
times of a path, and this number is an invariant of homotopy. -/
theorem exists_isHomotopyInvariant [ConnectedSpace M] {o : Orientation (𝓡 3) M}
    {p₀ : OrientedFrameBundle o} {𝔰 : SpinStructureB o p₀} {J : ℝ → EndoField E X} {i : M → X}
    (B : ∀ s, Brane (J s) i 𝔰) (hB : IsDeformation B) {e : ℝ → X → Coord}
    (he : Continuous fun q : ℝ × X => e q.1 q.2)
    (he' : ∀ t, IsEmbedding (e t) ∧ range (e t) = resolvedConifold)
    (he'' : IsProperMap fun q : ℝ × X => (q.1, e q.1 q.2)) (h0 : ∀ t m, (e t (i m)).2 ≠ 0)
    {room : X → Room} (hr : IsOpenEmbedding room) : ∃ b : BareMap (∅ : Set X) → Scalars,
      IsHomotopyInvariant b ∧ (∀ v, ∃ n : ℤ, b v = ((framingVar ^ n : Scalarsˣ) : Scalars)) ∧
      ∀ (t : ℝ) (u : BareMap (range i)) (p : u.carrier)
        (hp : p ∉ openPart u.carrier), (∀ q ∈ connectedComponent p, ∀ r ∈ Icc (0 : ℝ) 1, ∀ m,
          e t (i m) ≠ ((e t (u.toFun q)).1, r • (e t (u.toFun q)).2)) →
        ((framingVar ^ hitNumber (B t).chain.orientation (connectedComponent p)
          (room ∘ u.toFun) (room ∘ (B t).chain.toFun) : Scalarsˣ) : Scalars) =
            b (closedComponent u p hp) := by
  obtain ⟨-, -, φ, hφo, -, hφ⟩ := hB
  obtain ⟨G, hG, hGe⟩ := exists_shrink he he' he''
  have hGi (t : ℝ) (x : X) : G (t, 0, x) ∉ range i := by
    rintro ⟨m, hm⟩
    exact h0 t m (hm ▸ (congrArg Prod.snd (hGe (t, 0, x))).trans (zero_smul _ _))
  have hedge (s : ℝ) (w) (hw : w ∈ (𝓡∂ 4).boundary (B s).chain.carrier) :
      (B s).chain.toFun w ∈ range i := by
    rw [← (B s).chain.isFourChain.isBoundary.2.2.1] at hw
    obtain ⟨m, rfl⟩ := hw
    exact (B s).chain.isFourChain.apply_edge m ▸ mem_range_self _
  have hC (s : ℝ) : IsMovingChain (range i)
      fun q : ℝ × (B s).chain.carrier => (B s).chain.toFun q.2 :=
    .of_isProperMap (D := fun q => (B s).chain.toFun q.2) (τ := id)
      (isProperMap_id.prodMap (B s).chain.isFourChain.isProperMap) (fun _ => hedge s) continuous_id
  refine ⟨fun v => ((framingVar ^ hitNumber (B 0).chain.orientation univ
    (fun p => room (G (0, 0, v.toFun p))) (room ∘ (B 0).chain.toFun) : Scalarsˣ) : Scalars),
    fun v v' Φ hΦ H hH hv hv' => ?_, fun v => ⟨_, rfl⟩, fun t u p hp hsh => ?_⟩
  · have hb (v : BareMap (∅ : Set X)) : (𝓡∂ 2).boundary v.carrier = ∅ :=
      subset_empty_iff.1 v.mapsTo_boundary
    have hF : Continuous fun q : ℝ × v.carrier => G (0, 0, H q) := by fun_prop
    have hvb : Disjoint univ ((𝓡∂ 2).boundary v.carrier) := by simp [hb v]
    obtain ⟨n, hn⟩ := (hC 0).exists_hasHits (o := (B 0).chain.orientation) isCompact_univ hvb hF
      (fun s _ p _ => hGi 0 _) hr.continuous hr.injective isOpen_univ
    have h1 := (hC 0).hasHits isCompact_univ hvb hF (fun s _ p _ => hGi 0 _) hr.continuous
      hr.injective isOpen_univ hn
    have hcc : Continuous (room ∘ (B 0).chain.toFun) :=
      hr.continuous.comp (B 0).chain.isFourChain.contMDiff.continuous
    have hvc (v : BareMap (∅ : Set X)) : Continuous fun p => room (G (0, 0, v.toFun p)) := by
      have := v.continuous_toFun
      have := hr.continuous
      fun_prop
    obtain ⟨⟨Ψ, rfl⟩, hΨ⟩ := hΦ
    have h2 : HasHits (B 0).chain.orientation univ (fun p => room (G (0, 0, v'.toFun p)))
        (room ∘ (B 0).chain.toFun) n := by
      rw [← image_univ_of_surjective Ψ.surjective]
      refine (hasHits_image_iff isOpen_univ Ψ.contMDiff.contMDiffOn Ψ.injective.injOn
        (fun p _ => hΨ p) (by simp [hb])).2 ?_
      simp only [hv'] at h1
      exact h1
    simp only [hv] at hn
    dsimp only
    rw [h2.hitNumber_eq isOpen_univ (hvc v').continuousOn hcc,
      HasHits.hitNumber_eq isOpen_univ (hvc v).continuousOn hcc hn]
  · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
    have hK : IsOpen (connectedComponent p) := isOpen_connectedComponent
    have hKc : IsCompact (connectedComponent p) := isClosed_connectedComponent.isCompact
    have hKb : Disjoint (connectedComponent p) ((𝓡∂ 2).boundary u.carrier) :=
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hp)
    have hu := u.continuous_toFun
    have hrc := hr.continuous
    -- the chains as maps of one manifold
    obtain ⟨D, hD⟩ : ∃ D : ℝ × (B 0).chain.carrier → X,
      ∀ s, (fun w => D (s, w)) = (B s).chain.toFun ∘ φ s :=
        ⟨fun q => (B q.1).chain.toFun (φ q.1 q.2), fun s => rfl⟩
    have hDC {τ : ℝ → ℝ} (hτ : Continuous τ) :
        IsMovingChain (range i) fun q : ℝ × (B 0).chain.carrier => D (τ q.1, q.2) := by
      refine .of_isProperMap ?_ (fun s w hw => ?_) hτ
      · convert hφ using 3 with q
        exact congrFun (hD q.1) q.2
      · rw [congrFun (hD s) w]
        refine hedge s _ ?_
        rw [← (𝓡∂ 4).compl_interior] at hw ⊢
        exact fun h => hw ((((φ s).isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).2 h)
    have hhits (s : ℝ) (f : u.carrier → Room) (n : ℤ) :
        HasHits (B 0).chain.orientation (connectedComponent p) f (fun w => room (D (s, w))) n ↔
          HasHits (B s).chain.orientation (connectedComponent p) f (room ∘ (B s).chain.toFun)
            n := by
      rw [← hasHits_comp_iff (φ s) (hφo s), Function.comp_assoc, ← hD]
      rfl
    -- shrink the surface
    have hF : Continuous fun q : ℝ × u.carrier => G (t, 1 - q.1, u.toFun q.2) := by fun_prop
    have hFi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ connectedComponent p,
        G (t, 1 - s, u.toFun q) ∉ range i := by
      rintro s hs q hq ⟨m, hm⟩
      exact hsh q hq (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ m
        (hm ▸ hGe (t, 1 - s, u.toFun q))
    have hCt := hDC (τ := fun _ => t) continuous_const
    obtain ⟨n, hn⟩ := hCt.exists_hasHits (o := (B 0).chain.orientation) hKc hKb hF hFi hr.continuous
      hr.injective hK
    have h1 := hCt.hasHits hKc hKb hF hFi hr.continuous hr.injective hK hn
    -- go to the time zero
    have h2 := (hDC (τ := fun s => (1 - s) * t) (by fun_prop)).hasHits
      (F := fun q : ℝ × u.carrier => G ((1 - q.1) * t, 0, u.toFun q.2)) hKc hKb (by fun_prop)
      (fun s _ q _ => hGi _ _) hr.continuous hr.injective hK (by simpa using h1)
    simp only [sub_self, zero_mul] at h2
    have hG1 (x : X) : G (t, 1 - 0, x) = x := (he' t).1.injective
      ((hGe (t, 1 - 0, x)).trans (by simp))
    simp only [hG1] at hn
    -- the component as a surface
    let U : Opens u.carrier := ⟨connectedComponent p, hK⟩
    have h3 : HasHits (B 0).chain.orientation (univ : Set U)
        (fun q : U => room (G (0, 0, u.toFun q))) (room ∘ (B 0).chain.toFun) n := by
      refine (hasHits_image_iff (e := (Subtype.val : U → u.carrier))
        (f := fun q => room (G (0, 0, u.toFun q))) isOpen_univ contMDiff_subtype_val.contMDiffOn
          Subtype.val_injective.injOn (fun q _ => preserves_val U q) (fun q _ => ?_)).1 ?_
      · rw [ModelWithCorners.boundary_open]
        rfl
      · rw [image_univ, Subtype.range_coe]
        exact (hhits 0 _ n).1 h2
    have h4 := ((hhits t _ n).1 hn).hitNumber_eq hK (by fun_prop)
      (hr.continuous.comp (B t).chain.isFourChain.contMDiff.continuous)
    have h5 := h3.hitNumber_eq isOpen_univ (by fun_prop)
      (hr.continuous.comp (B 0).chain.isFourChain.contMDiff.continuous)
    exact congrArg (fun n : ℤ => ((framingVar ^ n : Scalarsˣ) : Scalars)) (h4.trans h5.symm)

end BareCurves
