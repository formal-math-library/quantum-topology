/-
A knot is the oriented boundary of its fibre surfaces.
-/
import Canon.Knot.Fibred
import Canon.Topology.FibersOverCircle
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass

/-!
# Fibre surfaces and the orientation of the knot

Ni's definition of a fibred knot takes account of orientations: a fibration of the complement over
the circle orients its fibres, and the knot has to be their boundary as an oriented curve.
`Knot.IsFibreSurface` asks that the closures of the fibres are surfaces bounded by the knot and says
nothing about orientations.  For a knot of the 3-sphere this is the same: a fibration with the given
fibre can be chosen so that every positive meridian of the knot crosses the fibre once, in the
positive direction.
-/

open Set Metric FundamentalGroup
open scoped Manifold

namespace Checks.FibreSurface

open Knot

/-- A fibration of a knot complement, followed by complex conjugation, is a fibration with the same
fibres, run through in the other direction. -/
theorem isFibration_inv {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Link (𝓡 3) M 1} {p : ↥(K.carrierᶜ) → Circle}
    (h : IsFibration K p) : IsFibration K fun x => (p x)⁻¹ := by
  have hpre : ∀ z : Circle, (fun x => (p x)⁻¹) ⁻¹' {z} = p ⁻¹' {z⁻¹} := fun z => by
    ext x
    simp [inv_eq_iff_eq_inv]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨e, he⟩ := h.1 z⁻¹
    have hb : z ∈ (e.homeomorphComp (Homeomorph.inv Circle)).baseSet := he
    obtain ⟨e', he'⟩ := (e.homeomorphComp (Homeomorph.inv Circle)).exists_preimage_singleton hb
    exact ⟨e', he' ▸ hb⟩
  · rw [hpre]
    exact h.2 z⁻¹

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **A knot is the oriented boundary of its fibre surfaces.**  The set `F` is a fibre surface of
the knot `K` of the 3-sphere exactly when it contains `K`, the complement of `K` fibres over the
circle with fibre `F \ K`, all fibres being bounded by `K`, and every positive meridian of `K` runs
once around the circle in the positive direction. -/
theorem isFibreSurface_iff_windingNumber_meridian :
    IsFibreSurface K F ↔ K.carrier ⊆ F ∧ ∃ p : C(↥K.complement, Circle),
      (∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      (∀ z : Circle, IsSeifertSurface K (closure (Subtype.val '' (p ⁻¹' {z})))) ∧
      (∃ z : Circle, Subtype.val '' (p ⁻¹' {z}) = F \ K.carrier) ∧
      ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
        Circle.windingNumber (p x) (FundamentalGroup.map p x g) = Multiplicative.ofAdd 1 := by
  constructor
  swap
  · rintro ⟨hKF, p, hp, hs, ⟨z, hz⟩, -⟩
    exact ⟨hKF, p, ⟨hp, hs⟩, z, hz⟩
  rintro ⟨hKF, p, hp, z, hz⟩
  refine ⟨hKF, ?_⟩
  have hpc := K.pathConnectedSpace_complement_sphere
  let P : C(↥K.complement, Circle) := ⟨p, Bundle.continuous_of_trivialization hp.1⟩
  obtain ⟨x₁⟩ := hpc.nonempty
  obtain ⟨ψ, -, hψk, hψm⟩ := K.exists_monoidHom_meridian x₁
  obtain ⟨g₁, hg₁⟩ := K.exists_isMeridian_at 0 x₁
  -- the winding number as a homomorphism onto the integers
  let w : FundamentalGroup K.complement x₁ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (P x₁)).toMonoidHom.comp (FundamentalGroup.map P x₁)
  have hw : ∀ g, w g = Circle.fundamentalGroupEquiv (P x₁) (FundamentalGroup.map P x₁ g) :=
    fun g => rfl
  have hsurj : Function.Surjective w := (Circle.fundamentalGroupEquiv _).surjective.comp
    (Bundle.surjective_fundamentalGroup_map hp.1 (p x₁) (hp.isPathConnected_fibre _) ⟨x₁, rfl⟩)
  have hker : ψ.ker ≤ w.ker := hψk ▸ Abelianization.commutator_subset_ker w
  have hfac : ∀ a b, ψ a = ψ b → w a = w b := fun a b hab => by
    have h1 : a⁻¹ * b ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, inv_mul_cancel]
    have h2 := MonoidHom.mem_ker.1 (hker h1)
    rwa [map_mul, map_inv, inv_mul_eq_one] at h2
  obtain ⟨ℓ, hℓ⟩ := hsurj (Multiplicative.ofAdd 1)
  set n : ℤ := Multiplicative.toAdd (ψ ℓ) 0 with hn
  have hψℓ : ψ ℓ = ψ (g₁ ^ n) := by
    rw [map_zpow, hψm 0 g₁ hg₁]
    apply Multiplicative.toAdd.injective
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [toAdd_zpow]
    simp [hn]
  have hunit : Multiplicative.toAdd (w g₁) = 1 ∨ Multiplicative.toAdd (w g₁) = -1 := by
    have h1 : Multiplicative.toAdd (w g₁) * n = 1 := by
      have h2 := congrArg Multiplicative.toAdd ((hfac _ _ hψℓ).symm.trans hℓ)
      rwa [map_zpow, toAdd_zpow, smul_eq_mul, mul_comm, toAdd_ofAdd] at h2
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1)
  -- all positive meridians at all base points have the same winding number
  have hall : ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
      Circle.fundamentalGroupEquiv (P x) (FundamentalGroup.map P x g) = w g₁ := fun x g hg => by
    have hg' := hg.map_path (hpc.somePath x x₁)
    have h1 : w (fundamentalGroupMulEquivOfPath (hpc.somePath x x₁) g) = w g₁ :=
      hfac _ _ (by rw [hψm 0 _ hg', hψm 0 g₁ hg₁])
    rw [← h1, hw, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      Circle.fundamentalGroupEquiv_mulEquivOfPath]
  have hwind : ∀ (z : Circle) (γ : FundamentalGroup Circle z),
      Circle.windingNumber z γ = Circle.fundamentalGroupEquiv z γ := fun z γ =>
    Circle.ofAdd_round_monodromy_exp z γ
  rcases hunit with h | h
  · refine ⟨P, hp.1, hp.2, ⟨z, hz⟩, fun x g hg => ?_⟩
    rw [hwind, hall x g hg, ← h, ofAdd_toAdd]
  · have hp' := isFibration_inv hp
    refine ⟨P⁻¹, hp'.1, hp'.2, ⟨z⁻¹, ?_⟩, fun x g hg => ?_⟩
    · rw [← hz]
      congr 1
      ext x
      show (p x)⁻¹ = z⁻¹ ↔ p x = z
      exact inv_inj
    · rw [hwind, Circle.fundamentalGroupEquiv_map_inv', hall x g hg, ← ofAdd_toAdd (w g₁), h]
      rfl

end Checks.FibreSurface
