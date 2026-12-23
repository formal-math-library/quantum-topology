/-
Collars lift to covering spaces.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a collar to a covering space

Let `c : [0, ∞) × L → X` be a collar of a closed manifold `L` in a manifold with boundary `X`,
let `p : E → X` be a covering map that is a local diffeomorphism, and let `ι : L' → E` lift the
bottom `c (0, ·)` of the collar along a local diffeomorphism `π : L' → L`.  Lifting the lines
`s ↦ c (s t, π y)` of the collar from the points `ι y` gives a collar `c' : [0, ∞) × L' → E`
with `p (c' (t, y)) = c (t, π y)` and `c' (0, y) = ι y`.  It is injective when `c` and `ι` are,
a local diffeomorphism, and it preserves the orientations that `c`, `p` and `π` preserve.

## Main result

* `BordismB.exists_collar_of_isCoveringMap`: the lifted collar.
-/

open Set Function Manifold

open scoped Manifold ContDiff unitInterval

namespace BordismB

open ClosedOrientedManifold

/-- **Collars lift to covering spaces.**  Let `c` be an injective local diffeomorphism of
`[0, ∞) × L` into `X` that carries the product orientation to `oX`, let `p : E → X` be a covering
map and a local diffeomorphism carrying `oE` to `oX`, and let `π : L' → L` be a local
diffeomorphism preserving orientation with a continuous injective lift `ι : L' → E` of the bottom
of the collar, `p (ι y) = c (0, π y)`.  Then there is an injective local diffeomorphism `c'` of
`[0, ∞) × L'` into `E` carrying the product orientation to `oE`, with `p (c' (t, y)) = c (t, π y)`
and `c' (0, y) = ι y`. -/
theorem exists_collar_of_isCoveringMap {m : ℕ} {L L' : ClosedOrientedManifold m} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [IsManifold (𝓡∂ (m + 1)) ∞ X] {oX : Manifold.Orientation (𝓡∂ (m + 1)) X}
    {c : EuclideanHalfSpace 1 × L.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hco : (halfLine.prod L.orientation).Preserves oX c)
    {E : Type*} [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace (m + 1)) E]
    [IsManifold (𝓡∂ (m + 1)) ∞ E] {oE : Manifold.Orientation (𝓡∂ (m + 1)) E} {p : E → X}
    (hp : IsCoveringMap p) (hpd : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ p)
    (hpo : oE.Preserves oX p) {π : L'.carrier → L.carrier}
    (hπ : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ π) (hπo : L'.orientation.Preserves L.orientation π)
    {ι : L'.carrier → E} (hι : Continuous ι) (hιi : Injective ι)
    (hιp : ∀ y, p (ι y) = c (halfLineMk 0, π y)) :
    ∃ c' : EuclideanHalfSpace 1 × L'.carrier → E,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c' ∧ Injective c' ∧
      (halfLine.prod L'.orientation).Preserves oE c' ∧
      (∀ a, p (c' a) = c (a.1, π a.2)) ∧ ∀ y, c' (halfLineMk 0, y) = ι y := by
  have hcc : Continuous c := hc.contMDiff.continuous
  have hπc : Continuous π := hπ.contMDiff.continuous
  -- the homotopy that runs along the lines of the collar, and its lift
  let H : C(I × (EuclideanHalfSpace 1 × L'.carrier), X) :=
    ⟨fun a => c (halfLineMk ((a.1 : ℝ) * halfLineCoord a.2.1), π a.2.2), by
      refine hcc.comp (Continuous.prodMk (continuous_halfLineMk.comp ?_) ?_)
      · exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))
      · exact hπc.comp (continuous_snd.comp continuous_snd)⟩
  let f₀ : C(EuclideanHalfSpace 1 × L'.carrier, E) := ⟨fun a => ι a.2, hι.comp continuous_snd⟩
  have H0 : ∀ a, H (0, a) = p (f₀ a) := fun a => by
    show c (halfLineMk (((0 : I) : ℝ) * halfLineCoord a.1), π a.2) = p (ι a.2)
    rw [Set.Icc.coe_zero, zero_mul, hιp]
  let G : C(I × (EuclideanHalfSpace 1 × L'.carrier), E) := hp.liftHomotopy H f₀ H0
  have hG : ∀ s a, p (G (s, a)) = c (halfLineMk ((s : ℝ) * halfLineCoord a.1), π a.2) :=
    fun s a => congrFun (hp.liftHomotopy_lifts H f₀ H0) (s, a)
  have hG0 : ∀ a, G (0, a) = ι a.2 := fun a => hp.liftHomotopy_zero H f₀ H0 a
  have hGc : ∀ a, Continuous fun s : I => G (s, a) := fun a =>
    G.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have hlift : ∀ a : EuclideanHalfSpace 1 × L'.carrier, p (G (1, a)) = c (a.1, π a.2) :=
    fun a => by
      rw [hG, Set.Icc.coe_one, one_mul, halfLineMk_coord]
  have hzero : ∀ y : L'.carrier, G (1, (halfLineMk 0, y)) = ι y := fun y => by
    have h1 : (fun s : I => G (s, (halfLineMk 0, y))) = fun _ => ι y := by
      refine hp.eq_of_comp_eq (hGc _) continuous_const ?_ 0 (hG0 _)
      funext s
      show p (G (s, (halfLineMk 0, y))) = p (ι y)
      rw [hG, hιp, halfLineCoord_mk, max_self, mul_zero]
    exact congrFun h1 1
  have hinj : Injective fun a : EuclideanHalfSpace 1 × L'.carrier => G (1, a) := by
    intro a a' haa
    have h1 : c (a.1, π a.2) = c (a'.1, π a'.2) := by
      rw [← hlift a, ← hlift a']
      exact congrArg p haa
    have h2 : a.1 = a'.1 := (Prod.mk.inj (hci h1)).1
    have h3 : π a.2 = π a'.2 := (Prod.mk.inj (hci h1)).2
    have h4 : (fun s : I => G (s, a)) = fun s : I => G (s, a') := by
      refine hp.eq_of_comp_eq (hGc a) (hGc a') ?_ 1 haa
      funext s
      show p (G (s, a)) = p (G (s, a'))
      rw [hG, hG, h2, h3]
    have h5 : ι a.2 = ι a'.2 := by
      rw [← hG0 a, ← hG0 a']
      exact congrFun h4 0
    exact Prod.ext h2 (hιi h5)
  -- the composite with `p` is the collar precomposed with `id × π`
  have hcomp : (p ∘ fun a : EuclideanHalfSpace 1 × L'.carrier => G (1, a)) =
      c ∘ Prod.map id π := funext hlift
  have hidπ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) π) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      hπ
  have hcπ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (c ∘ Prod.map id π) :=
    fun a => IsLocalDiffeomorphAt.comp _ _ (hidπ a) (hc _)
  have hGcont : Continuous fun a : EuclideanHalfSpace 1 × L'.carrier => G (1, a) :=
    G.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hdiff : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      fun a : EuclideanHalfSpace 1 × L'.carrier => G (1, a) := fun a =>
    isLocalDiffeomorphAt_of_comp_of_continuousAt (hpd _) (hcomp ▸ hcπ a) hGcont.continuousAt
  refine ⟨fun a => G (1, a), hdiff, hinj, fun a => ?_, hlift, hzero⟩
  -- orientations
  have hidπo : (halfLine.prod L'.orientation).Preserves (halfLine.prod L.orientation)
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) π) :=
    Manifold.Orientation.Preserves.prodMap (fun x => halfLine.preservesAt_id x) hπo
      mdifferentiable_id (hπ.mdifferentiable (by simp))
  have h1 : (halfLine.prod L'.orientation).PreservesAt oX (c ∘ Prod.map id π) a :=
    Manifold.Orientation.PreservesAt.comp (hco _) (hidπo a) ((hc _).mdifferentiableAt (by simp))
      ((hidπ a).mdifferentiableAt (by simp))
  rw [← hcomp] at h1
  exact Manifold.Orientation.PreservesAt.of_comp_left (hpo _) h1
    ((hpd _).mdifferentiableAt (by simp)) ((hdiff a).mdifferentiableAt (by simp))

end BordismB
