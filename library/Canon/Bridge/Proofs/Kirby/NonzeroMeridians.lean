/-
A surgery with a non-zero class on all meridians.
-/
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.SingularCohomology.CurveValue
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking

/-!
# Surgery with a non-zero class on all meridians

A closed connected oriented three-manifold `M` is surgery on a link in the 3-sphere, and a non-zero
class of its first homology is non-zero on the meridian of some component, so on the core of one of
the new tubes.  Surgery along that core gives a manifold `N`, which is surgery on another link.  Its
new cores are moved in `N`: a finger of a core across the core from which `M` comes back changes the
value of the class, read in `M`, by that on the first core.  When the class is non-zero on all of
them, they and the first core are the new cores of a surgery on the sphere with result `M`.

## Main results

* `Manifold3.IsSurgeryMap.exists_meridian_map_ne_zero`: one meridian.
* `Kirby.exists_isSurgeryMap_of_isSurgeryExchange`: the meridians run around the new cores.
* `Kirby.exists_isIsotopicToIdIn_seg_ne_zero`: one core is moved.
* `Kirby.exists_isSurgeryMap_meridians_ne_zero`: all meridians.
-/

noncomputable section

open Set Function Canon AlgebraicTopology SingularHomology SingularCochain SingularSimplex
open FundamentalGroup Metric
open scoped Manifold ContDiff Real

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The meridian of a component as a closed curve in the surgered manifold. -/
theorem IsSurgeryMap.exists_meridian (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    (i : Fin n) : ∃ μ : C(Circle, M), ∀ z : Circle, μ z = φ (T i (0, (z : ℂ))) := by
  obtain ⟨-, -, -, -, -, he, -⟩ := hφ
  obtain ⟨ℓ, hℓ, -⟩ := T.exists_meridianCurve i
  exact ⟨(⟨fun y : L.complement => φ y, he.continuous⟩ : C(L.complement, M)).comp ℓ,
    fun z => congrArg φ (hℓ z)⟩

/-- A non-zero class of a surgery on a link of the sphere is non-zero on a meridian: the meridians
generate the group of the link, which is mapped onto that of the manifold. -/
theorem IsSurgeryMap.exists_meridian_map_ne_zero
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) {A : Type*} [AddCommGroup A]
    {α : integralH1 M →+ A} (hα : α ≠ 0) :
    ∃ (i : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (T i (0, (z : ℂ)))) ∧
      α (integralH1.map μ integralH1.circleGenerator) ≠ 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.complement)
  have := hφ.1
  have := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨-, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hφ
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  choose ℓ hℓ hℓ' using fun i => T.exists_meridianCurve i
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  by_contra! hcon
  refine hα (AddMonoidHom.ext fun c => ?_)
  obtain ⟨u, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (f y₀) c
  obtain ⟨y, hy⟩ := SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue y₀ u.toMul
  let Ψ : FundamentalGroup M (f y₀) →* Multiplicative A := AddMonoidHom.toMultiplicativeRight
    (α.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f y₀)))
  refine (congrArg Ψ hy).symm.trans
    (T.eq_one_of_forall_torusLoop (Ψ.comp (FundamentalGroup.map f y₀)) P (fun i => ?_) y)
  exact (congrArg α (integralH1.map_circleGenerator_eq_loopClass
    (((representsLoop_mulEquivOfPath_iff (P i)).2
      (representsLoop_fromPath _ (ℓ i) (hℓ' i))).map f))).symm.trans
    (hcon i (f.comp (ℓ i)) fun z => congrArg φ (hℓ i z))

end Manifold3

namespace Kirby

section Values

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {A : Type*}
  [AddCommGroup A]
  {φ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk 1)) → A}
  (hφ : φ ∈ oneCocycles M A) {n : ℕ} {σ : Fin n → ℝ × ℂ → M} (hσ : IsTubeSystem σ) {i : Fin n}
  {κ : C(ℝ, M)} (hκ : ∀ s, κ s = σ i (s, 0))
include hφ hσ hκ

/-- Over one period of a tube a class has its value on the core, with the sign of the direction. -/
theorem map_seg_tube {F : C(ℝ × ℂ, M)} (hF : ∀ p, F p = σ i p) (ε : ℤˣ) (P : ℝ × ℂ) :
    φ (seg F P (P + (ε : ℤ) • ((1 : ℝ), (0 : ℂ)))) = (ε : ℤ) • φ (seg κ 0 1) := by
  let ι : C(ℝ, ℝ × ℂ) := ⟨fun s => (s, 0), by fun_prop⟩
  rw [map_seg_units_period hφ F (fun x => ?_) ε P 0, zero_add,
    show κ = F.comp ι from ContinuousMap.ext fun s => (hκ s).trans (hF _).symm, map_seg_comp hφ]
  · rfl
  · rw [hF, hF, ← hσ.periodic i x.1 x.2]
    exact congrArg (fun w => σ i (x.1 + 1, w)) (add_zero x.2)

/-- A closed curve which runs once along a tube, at one distance from the core, has the value of the
core, with the sign of the direction. -/
theorem map_circleGenerator_eq_zsmul_seg {α : integralH1 M →+ A}
    (hα : ∀ (μ : C(Circle, M)) (γ : C(ℝ, M)), (∀ t, γ t = μ (Circle.exp (2 * π * t))) →
      φ (seg γ 0 1) = α (integralH1.map μ integralH1.circleGenerator))
    {μ : C(Circle, M)} {ε : ℤˣ} {w : ℂ}
    (hμ : ∀ t : ℝ, μ (Circle.exp (2 * π * t)) = σ i (((ε : ℤ) : ℝ) * t, w)) :
    α (integralH1.map μ integralH1.circleGenerator) = (ε : ℤ) • φ (seg κ 0 1) := by
  let F : C(ℝ × ℂ, M) := ⟨σ i, (hσ.isLocalDiffeomorph i).contMDiff.continuous⟩
  let ι : C(ℝ, ℝ × ℂ) := ⟨fun t => (((ε : ℤ) : ℝ) * t, w), by fun_prop⟩
  rw [← hα μ (F.comp ι) fun t => (hμ t).symm, map_seg_comp hφ,
    ← map_seg_tube hφ hσ hκ (F := F) (fun _ => rfl) ε (0, w)]
  congr 2 <;> simp [ι]

end Values

section Sphere

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {τ : Fin n → ℝ × ℂ → SphereThree} {σ : Fin n → ℝ × ℂ → M} {ψ : SphereThree → M}

/-- **An exchange from the sphere is a surgery map.**  Its meridians run along the new tubes, at one
distance from the cores. -/
theorem exists_isSurgeryMap_of_isSurgeryExchange
    (g : IsSurgeryExchange (ManifoldOrientation.sphere 3) o.toOther τ σ ψ) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ ∧
        ∀ i, ∃ (ε : ℤˣ) (w : ℂ), ∀ t : ℝ,
          φ (T i (0, (Circle.exp (2 * π * t) : ℂ))) = σ i (((ε : ℤ) : ℝ) * t, w) := by
  -- the tubes are moved off the pole
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have : Nonempty M := ⟨ψ SphereThree.northPole⟩
  obtain ⟨f, hfb, hfl, hfo, hfd⟩ := g.source_tubes.exists_displacement_of_avoiding
    (ManifoldOrientation.sphere 3)
    (g.source_tubes.exists_disc_avoiding_finite (finite_singleton SphereThree.northPole))
  have g₁ := (g.symm.comp_diffeomorphism hfb hfl hfo).symm
  obtain ⟨δ, hδ, hav⟩ := g₁.source_tubes.exists_shrink_subset
    (finite_singleton SphereThree.northPole).isClosed.isOpen_compl
    (tubeCores_comp f τ ▸ disjoint_left.1 hfd)
  have g₂ := g₁.shrink hδ
  set τ₂ : Fin n → ℝ × ℂ → SphereThree := fun i p => (f ∘ τ i) (p.1, squeeze δ p.2)
  -- the tubes in space
  let T₀ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p => ofSphereThree (τ₂ i p)
  have hT₀ : (fun i p => toSphereThree (T₀ i p)) = τ₂ := funext fun i => funext fun p =>
    toSphereThree_ofSphereThree (hav i p)
  have hs : IsTubeSystem T₀ := g₂.source_tubes.ofSphereThree hav
  have gl := hs.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange
    (show IsSurgeryExchange _ _ (fun i p => toSphereThree (T₀ i p)) _ _ from hT₀ ▸ g₂)
  let F : SpatialFramedLink := ⟨hs.coreLink, Link.tubeVector T₀, gl.tubes.isFraming_tubeVector⟩
  choose ε hε using gl.tubes.exists_unit_eq_tubeSign
  obtain ⟨-, gl', hpos⟩ := gl.signed (Link.hasTubeFramings_of_hasPushOffLinking gl.tubes
    fun i => F.hasPushOffLinking_framingNumber i) hε
  refine ⟨_, _, _, SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing (F := F) gl' hpos,
    fun i => ⟨ε i, squeeze δ 1, fun t => ?_⟩⟩
  have h := g₂.exchange i (((ε i : ℤ) : ℝ) * t) 0 1 one_pos
  have h0 : unitPoint 0 = 1 := by simp [unitPoint]
  simp only [Complex.ofReal_one, one_mul, h0] at h
  rw [h, ← hT₀, Knot.toSphereThree_eq_stereoInv]
  have hd := signedDisc_polar (ε i) 0 t 1
  rw [Complex.ofReal_one, one_mul, one_mul] at hd
  rw [← hd]
  have h0' : (2 * π)⁻¹ * (0 : ℝ) = 0 := mul_zero _
  conv_rhs => rw [← h0']
  rfl

end Sphere

section Move

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {m : ℕ}
  {c : Fin m → ℝ × ℂ → N}

/-- The end of an isotopy carries tubes to tubes. -/
theorem isTubeSystem_comp_of_isIsotopicToIdIn (hc : IsTubeSystem c) {U : Set N} {f : N → N}
    (hf : IsIsotopicToIdIn (𝓡 3) U f) : IsTubeSystem fun i => f ∘ c i := by
  obtain ⟨Φ, rfl⟩ := hf.exists_diffeomorph
  exact hc.comp (U := univ) (fun _ _ => mem_univ _) (fun x _ => Φ.isLocalDiffeomorph x)
    Φ.injective.injOn

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space N] {oN : ManifoldOrientation (𝓡 3) N}
  {oM : ManifoldOrientation (𝓡 3) M} {ρ : Fin 1 → ℝ × ℂ → N} {σ : Fin 1 → ℝ × ℂ → M} {ψ : N → M}
  {A : Type*} [AddCommGroup A]
  {φ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk 1)) → A}

/-- **A finger changes the value.**  Let surgery along one tube turn `N` into `M`, with a class of
`M` that is non-zero on the new core.  A core in `N` which meets the old tube can be moved inside it
so that the class is non-zero on the core, read in `M`: a finger across the old core changes the
value by that on the new core. -/
theorem exists_finger_seg_ne_zero (e : IsSurgeryExchange oN oM ρ σ ψ) (hφ : φ ∈ oneCocycles M A)
    {κ : C(ℝ, M)} (hκ : ∀ s, κ s = σ 0 (s, 0)) (hκ₀ : φ (seg κ 0 1) ≠ 0) (hc : IsTubeSystem c)
    (j : Fin m) (hcρ : ∀ s, c j (s, 0) ∉ tubeCores ρ) (hmeet : ∃ s, c j (s, 0) ∈ range (ρ 0)) :
    ∃ f : N → N, IsIsotopicToIdIn (𝓡 3) (range (ρ 0)) f ∧ (∀ s, f (c j (s, 0)) ∉ tubeCores ρ) ∧
      ∃ γ : C(ℝ, M), (∀ s, γ s = ψ (f (c j (s, 0)))) ∧ φ (seg γ 0 1) ≠ 0 := by
  have hcurve : ∀ {f : N → N}, Continuous f → (∀ s, f (c j (s, 0)) ∉ tubeCores ρ) →
      ∃ γ : C(ℝ, M), ∀ s, γ s = ψ (f (c j (s, 0))) := fun {f} hf h =>
    ⟨⟨fun s => ψ (f (c j (s, 0))), continuous_iff_continuousAt.2 fun s =>
      (e.isLocalDiffeomorphAt _ (h s)).contMDiffAt.continuousAt.comp
        (f := fun s : ℝ => f (c j (s, 0)))
        ((hf.comp (hc.isLocalDiffeomorph j).contMDiff.continuous).comp
          (continuous_id.prodMk continuous_const)).continuousAt⟩, fun _ => rfl⟩
  obtain ⟨γ₀, hγ₀⟩ := hcurve continuous_id hcρ
  by_cases h₀ : φ (seg γ₀ 0 1) = 0
  swap
  · exact ⟨id, .id, hcρ, γ₀, hγ₀, h₀⟩
  obtain ⟨f, a, b, ε, K, K', hf, hfρ, hab, hba, hfix, hK, hK', hε, ha, hb⟩ :=
    e.source_tubes.exists_finger hc 0 j hcρ hmeet
  obtain ⟨γ, hγ⟩ := hcurve hf.contMDiff.continuous hfρ
  refine ⟨f, hf, hfρ, γ, hγ, ?_⟩
  -- the values on the two arcs
  let F : C(ℝ × ℂ, M) := ⟨σ 0, (e.target_tubes.isLocalDiffeomorph 0).contMDiff.continuous⟩
  have harc : ∀ {γ : C(ℝ, M)} {k : ℝ → N} {K : C(ℝ, ℝ × ℂ)}, (∀ s, γ s = ψ (k s)) →
      (∀ s ∈ Icc a b, ∃ r t : ℝ, 0 < r ∧ (K s).2 = r * unitPoint t ∧
        ρ 0 (t, r * unitPoint (K s).1) = k s) →
      φ (seg γ a b) = φ (seg F (K a) (K b)) := fun {γ k K} h hK => by
    rw [seg_congr (g' := F.comp K) hab.le fun s hs => ?_, map_seg_comp hφ]
    obtain ⟨r, t, hr, h2, h3⟩ := hK s hs
    rw [h, ← h3]
    exact (e.exchange 0 (K s).1 t r hr).symm.trans (congrArg (fun w => F ((K s).1, w)) h2.symm)
  have hper : ∀ {γ : C(ℝ, M)}, (∀ s, γ (s + 1) = γ s) →
      φ (seg γ 0 1) = φ (seg γ a b) + φ (seg γ b (a + 1)) := fun {γ} h => by
    rw [← map_seg_add hφ, map_seg_period hφ γ h a 0, zero_add]
  have hp : ∀ s, c j (s + 1, 0) = c j (s, 0) := fun s => hc.periodic j s 0
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (ε, (0 : ℂ)) = (u : ℤ) • ((1 : ℝ), (0 : ℂ)) := by
    rcases hε with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  rw [hper fun s => by rw [hγ₀, hγ₀, hp], harc hγ₀ hK] at h₀
  rw [hper fun s => by rw [hγ, hγ, hp], harc hγ hK', ha, hb, hu, map_seg_add hφ F (K a) (K b),
    map_seg_tube hφ e.target_tubes hκ (F := F) (fun _ => rfl),
    seg_congr (g' := γ₀) hba.le fun s hs => by rw [hγ, hγ₀, hfix s hs, id], add_right_comm, h₀,
    zero_add]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using hκ₀

/-- **One core is moved.**  In the same situation, if `N` is connected, any core of tubes with cores
off the old one can be moved so: it is first brought to the old tube, off the other cores. -/
theorem exists_isIsotopicToIdIn_seg_ne_zero [PreconnectedSpace N]
    (e : IsSurgeryExchange oN oM ρ σ ψ) (hφ : φ ∈ oneCocycles M A) {κ : C(ℝ, M)}
    (hκ : ∀ s, κ s = σ 0 (s, 0)) (hκ₀ : φ (seg κ 0 1) ≠ 0) (hc : IsTubeSystem c)
    (hcρ : Disjoint (tubeCores c) (tubeCores ρ)) (j : Fin m) :
    ∃ f : N → N, IsIsotopicToIdIn (𝓡 3) univ f ∧ (∀ i ≠ j, ∀ s, f (c i (s, 0)) = c i (s, 0)) ∧
      (∀ s, f (c j (s, 0)) ∉ tubeCores ρ) ∧
      ∃ γ : C(ℝ, M), (∀ s, γ s = ψ (f (c j (s, 0)))) ∧ φ (seg γ 0 1) ≠ 0 := by
  have hsub : ∀ i s, c i (s, 0) ∈ tubeCores c := fun i s => mem_iUnion.2 ⟨i, s, rfl⟩
  -- the other cores
  let Z : Set N := ⋃ i : {i // i ≠ j}, range fun s => c i (s, 0)
  have hZ : ∀ i ≠ j, ∀ s, c i (s, 0) ∈ Z := fun i hi s => mem_iUnion.2 ⟨⟨i, hi⟩, s, rfl⟩
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun i => by
    convert (hc.isCompact_image i (isCompact_singleton (x := (0 : ℂ)))).isClosed using 1
    ext x
    simp
  have hZρ : ∀ x ∈ Z, x ∉ tubeCores ρ := fun x hx => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 hcρ (hsub i s)
  have hU : ∀ s, c j (s, 0) ∈ (tubeCores ρ ∪ Z)ᶜ := fun s => by
    rintro (h | h)
    · exact disjoint_left.1 hcρ (hsub j s) h
    · obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact i.2 (hc.eq_imp _ _ _ _ h).1
  -- a thin tube off them
  obtain ⟨δ, hδ, hav⟩ := e.source_tubes.exists_shrink_subset hZc.isOpen_compl
    fun x hx h => hZρ x h hx
  have hcores := tubeCores_squeeze (τ := ρ) δ
  -- the core is brought to it
  have hclosed := e.source_tubes.isCompact_tubeCores.isClosed.union hZc
  have hsm : ∀ {k : ℕ} {τ : Fin k → ℝ × ℂ → N}, IsTubeSystem τ → ∀ i t,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun s => τ i (s, 0)) t := fun h i t =>
    (((h.isLocalDiffeomorph i).contMDiff.comp
      (contDiff_id.prodMk contDiff_const).contMDiff).of_le (by simp)).contMDiffAt
  obtain ⟨f₁, hf₁, hf₁x⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) (y := ρ 0 (0, squeeze δ 1))
    hclosed.isOpen_compl (isPreconnected_compl_of_subset_curves (I := 𝓡 3) (s := fun _ => univ)
      (γ := Sum.elim (fun (i : Fin 1) t => ρ i (t, 0)) fun (i : {i // i ≠ j}) t => c i (t, 0))
      (by simp) (by
        rintro (i | i) t -
        exacts [hsm e.source_tubes i t, hsm hc i t]) hclosed
      (by simp [tubeCores, Z, iUnion_sum])) (hU 0) (by
      rintro (h | h)
      · rw [← hcores] at h
        exact one_ne_zero ((e.shrink hδ).source_tubes.mem_tubeCores_iff (i := 0)
          (p := ((0 : ℝ), (1 : ℂ))).1 h)
      · exact hav 0 ((0 : ℝ), (1 : ℂ)) h)
  -- and moved in it
  obtain ⟨f₂, hf₂, hρ₂, γ, hγ, h₀⟩ := exists_finger_seg_ne_zero (e.shrink hδ) hφ (κ := κ)
    (fun s => by rw [hκ, Canon.squeeze_zero]) hκ₀ (isTubeSystem_comp_of_isIsotopicToIdIn hc hf₁) j
    (fun s h => hf₁.mapsTo (hU s) (.inl (hcores.le h))) ⟨0, ((0 : ℝ), (1 : ℂ)), hf₁x.symm⟩
  refine ⟨f₂ ∘ f₁, (hf₂.mono (subset_univ _)).comp (hf₁.mono (subset_univ _)), fun i hi s => ?_,
    fun s h => hρ₂ s (hcores.ge h), γ, hγ, h₀⟩
  rw [comp_apply, hf₁.apply_of_notMem (not_not.2 (.inr (hZ i hi s)))]
  refine hf₂.apply_of_notMem ?_
  rintro ⟨p, hp⟩
  exact hav 0 p ((congrArg (· ∈ Z) hp).mpr (hZ i hi s))

/-- All cores of given tubes are moved so, one after the other. -/
theorem exists_isIsotopicToIdIn_forall_seg_ne_zero [PreconnectedSpace N]
    (e : IsSurgeryExchange oN oM ρ σ ψ) (hφ : φ ∈ oneCocycles M A) {κ : C(ℝ, M)}
    (hκ : ∀ s, κ s = σ 0 (s, 0)) (hκ₀ : φ (seg κ 0 1) ≠ 0) (hc : IsTubeSystem c)
    (hcρ : Disjoint (tubeCores c) (tubeCores ρ)) (s : Finset (Fin m)) :
    ∃ f : N → N, IsIsotopicToIdIn (𝓡 3) univ f ∧
      Disjoint (tubeCores fun i => f ∘ c i) (tubeCores ρ) ∧
      ∀ i ∈ s, ∃ γ : C(ℝ, M), (∀ t, γ t = ψ (f (c i (t, 0)))) ∧ φ (seg γ 0 1) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, hcρ, by simp⟩
  | insert j s hj ih =>
    obtain ⟨f, hf, hd, hs⟩ := ih
    obtain ⟨f', hf', hfix, hd', hγ⟩ := exists_isIsotopicToIdIn_seg_ne_zero e hφ hκ hκ₀
      (isTubeSystem_comp_of_isIsotopicToIdIn hc hf) hd j
    have hfix' : ∀ i ≠ j, ∀ t, f' (f (c i (t, 0))) = f (c i (t, 0)) := hfix
    refine ⟨f' ∘ f, hf'.comp hf, disjoint_left.2 fun x hx => ?_, fun i hi => ?_⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      by_cases hij : i = j
      · exact hij ▸ hd' t
      · exact (congrArg (· ∉ tubeCores ρ) (hfix' i hij t)).mpr
          (disjoint_left.1 hd (mem_iUnion.2 ⟨i, t, rfl⟩))
    · by_cases hij : i = j
      · exact hij ▸ hγ
      · obtain ⟨γ, hγ, h0⟩ := hs i ((Finset.mem_insert.1 hi).resolve_left hij)
        exact ⟨γ, fun t => (hγ t).trans (congrArg ψ (hfix' i hij t).symm), h0⟩

end Move

section Presentation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Surgery with a non-zero class on all meridians.**  A closed connected oriented three-manifold
with a non-zero class of its first homology is surgery on a non-empty link of the 3-sphere, the
class being non-zero on the meridian of every component. -/
theorem exists_isSurgeryMap_meridians_ne_zero (o : Manifold.Orientation (𝓡 3) M) {A : Type*}
    [AddCommGroup A] {α : integralH1 M →+ A} (hα : α ≠ 0) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (T : Knot.Tube L) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g ∧
      ∀ i, ∃ μ : C(Circle, M), (∀ z : Circle, μ z = g (T i (0, (z : ℂ)))) ∧
        α (integralH1.map μ integralH1.circleGenerator) ≠ 0 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨φ, hφ, hval⟩ := exists_forall_seg_eq_map_circleGenerator α
  -- a core with a non-zero value
  let M₀ : ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  obtain ⟨S, ⟨n, τ, σ, ψ, g⟩, hMS⟩ := exists_isSurgeryEquivalent_orientedSphereThree M₀
  obtain ⟨Φ, hΦ⟩ := hMS.exists_diffeomorph
  have g₁ : IsSurgeryExchange (ManifoldOrientation.sphere 3) o.toOther τ (fun i => Φ.symm ∘ σ i)
      (Φ.symm ∘ ψ) :=
    g.comp_diffeomorphism Φ.symm.bijective Φ.symm.isLocalDiffeomorph hΦ.symm_diffeomorph
  obtain ⟨L, T, f, hf, hmer⟩ := exists_isSurgeryMap_of_isSurgeryExchange g₁
  obtain ⟨i, μ, hμ, hne⟩ := hf.exists_meridian_map_ne_zero hα
  obtain ⟨ε, w, hw⟩ := hmer i
  let σ₀ : Fin 1 → ℝ × ℂ → M := fun _ => Φ.symm ∘ σ i
  have hσ₀ : IsTubeSystem σ₀ := ⟨fun _ => g₁.target_tubes.isLocalDiffeomorph i,
    fun _ => g₁.target_tubes.periodic i,
    fun a b p q h => ⟨Subsingleton.elim _ _, (g₁.target_tubes.eq_imp i i p q h).2⟩⟩
  let κ : C(ℝ, M) := ⟨fun s => σ₀ 0 (s, 0),
    (hσ₀.isLocalDiffeomorph 0).contMDiff.continuous.comp (by fun_prop)⟩
  have hκ₀ : φ (seg κ 0 1) ≠ 0 := fun h => hne <| by
    rw [map_circleGenerator_eq_zsmul_seg hφ hσ₀ (i := 0) (κ := κ) (fun _ => rfl) hval
      fun t => (hμ _).trans (hw t), h, smul_zero]
  -- surgery along it gives a manifold that is surgery on the sphere as well
  obtain ⟨N, ρ, θ, e⟩ := hσ₀.exists_isSurgeryExchange o.toOther
  have e' := e.symm
  obtain ⟨m, τ', c, χ, g₂⟩ := IsSurgeryEquivalent.trans (M := orientedSphereThree) (N := M₀)
    ⟨_, _, _, _, g₁⟩ ⟨1, _, _, _, e⟩
  have : PathConnectedSpace N.carrier := by
    obtain ⟨L, T, f, hf, -⟩ := exists_isSurgeryMap_of_isSurgeryExchange
      (o := .ofOther N.orientation) g₂
    have := hf.1
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    exact hf.isOrientedDehnSurgery.pathConnectedSpace
  -- the cores of that surgery are moved
  obtain ⟨f₁, hb, hl, ho, hd⟩ :=
    g₂.target_tubes.exists_displacement N.orientation e'.source_tubes
  have g₃ := g₂.comp_diffeomorphism hb hl ho
  obtain ⟨f₂, hf₂, hd₂, hcore⟩ := exists_isIsotopicToIdIn_forall_seg_ne_zero e' hφ (κ := κ)
    (fun _ => rfl) hκ₀ g₃.target_tubes (tubeCores_comp f₁ c ▸ hd) Finset.univ
  have g₄ := g₃.comp_diffeomorphism hf₂.bijective (fun x => by
    obtain ⟨Φ, rfl⟩ := hf₂.exists_diffeomorph
    exact Φ.isLocalDiffeomorph x) hf₂.isCompactlyIsotopicToId.isOrientationPreserving
  -- both surgeries together
  obtain ⟨δ, δ', hδ, hδ', hdis⟩ := g₄.target_tubes.exists_shrink_disjoint e'.source_tubes hd₂
  have : Nonempty orientedSphereThree.carrier := ⟨SphereThree.northPole⟩
  have g₅ := (g₄.shrink hδ).trans_of_disjoint (e'.shrink hδ') hdis
  obtain ⟨L, T, h, hh, hmer⟩ := exists_isSurgeryMap_of_isSurgeryExchange g₅
  refine ⟨m, L, T, h, hh, fun i => ?_⟩
  obtain ⟨μ, hμ⟩ := hh.exists_meridian i
  obtain ⟨ε, w, hw⟩ := hmer i
  refine ⟨μ, hμ, ?_⟩
  have key : ∀ κ' : C(ℝ, M), (∀ s, κ' s = _) → φ (seg κ' 0 1) ≠ 0 →
      α (integralH1.map μ integralH1.circleGenerator) ≠ 0 := fun κ' hκ' h₀ => by
    rw [map_circleGenerator_eq_zsmul_seg hφ g₅.target_tubes hκ' hval fun t => (hμ _).trans (hw t)]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using h₀
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨γ, hγ, h₀⟩ := hcore i (Finset.mem_univ i)
    refine key γ (fun s => ?_) h₀
    rw [Fin.append_left, hγ]
    simp [Canon.squeeze_zero]
  | right i =>
    refine key κ (fun s => ?_) hκ₀
    rw [Fin.append_right]
    simp [Canon.squeeze_zero, κ, σ₀]

end Presentation

end Kirby
