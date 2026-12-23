/-
Gauge transformations as equivariant maps to the group.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.Gauge.PrincipalDivision

/-!
# Gauge transformations as equivariant maps

A gauge transformation `φ` of a smooth bundle `P` over a surface is `p ↦ p · g p` for exactly one
map `g : P → G`; this map is smooth and satisfies `g (p · h) = h⁻¹ (g p) h`. Conversely every
smooth map with this law gives a gauge transformation.

## Main definitions

* `ChernSimons.SurfaceBundle.equivariantMaps`: the group of these maps.

## Main results

* `ChernSimons.SurfaceBundle.existsUnique_equivariantMap`
* `ChernSimons.SurfaceBundle.exists_gauge_of_equivariantMap`
* `ChernSimons.SurfaceBundle.exists_mulEquiv_equivariantMaps`: the gauge group is that of the
  equivariant maps.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}

/-- A gauge transformation is `p ↦ p · g p` for exactly one map `g` to the group, which is smooth
and equivariant for conjugation. -/
theorem existsUnique_equivariantMap (φ : P.Gauge) :
    ∃! g : P.bundle.E → G, ContMDiff P.IQ I ∞ g ∧
      (∀ (h : G) p, g (op h • p) = h⁻¹ * g p * h) ∧ ∀ p, φ.toDiffeomorph p = op (g p) • p := by
  choose g hg using fun p => P.bundle.exists_smul_eq (φ.proj_apply p).symm
  refine ⟨g, ⟨fun p₀ => ?_, fun h p => ?_, fun p => (hg p).symm⟩, fun g' hg' => funext fun p => ?_⟩
  · obtain ⟨e, hb, he, hes, -⟩ := P.isSmooth.exists_trivialization (P.bundle.proj p₀)
    have hs : p₀ ∈ e.source := e.mem_source.2 hb
    have hs' : φ.toDiffeomorph p₀ ∈ e.source :=
      e.mem_source.2 ((φ.proj_apply p₀).symm ▸ hb)
    have h2 : ∀ q ∈ e.source, ContMDiffAt P.IQ I ∞ (fun q => (e q).2) q := fun q hq =>
      contMDiffAt_snd.comp q (hes.contMDiffAt (e.open_source.mem_nhds hq))
    refine ((h2 p₀ hs).inv.mul ((h2 _ hs').comp p₀
      φ.toDiffeomorph.contMDiff.contMDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hs] with p hp
    show g p = (e p).2⁻¹ * (e (φ.toDiffeomorph p)).2
    rw [← hg p, he p hp, inv_mul_cancel_left]
  · apply P.bundle.smul_left_injective (op h • p)
    show op (g (op h • p)) • op h • p = op (h⁻¹ * g p * h) • op h • p
    rw [hg, φ.map_smul, ← hg p, smul_smul, smul_smul, ← op_mul, ← op_mul, mul_assoc h⁻¹,
      mul_inv_cancel_left]
  · exact P.bundle.smul_left_injective p ((hg'.2.2 p).symm.trans (hg p).symm)

/-- A smooth map to the group that is equivariant for conjugation gives a gauge
transformation. -/
theorem exists_gauge_of_equivariantMap {g : P.bundle.E → G} (hg : ContMDiff P.IQ I ∞ g)
    (hgh : ∀ (h : G) p, g (op h • p) = h⁻¹ * g p * h) :
    ∃ φ : P.Gauge, ∀ p, φ.toDiffeomorph p = op (g p) • p := by
  refine ⟨{ toDiffeomorph :=
              { toFun := fun p => op (g p) • p
                invFun := fun p => op (g p)⁻¹ • p
                left_inv := fun p => ?_
                right_inv := fun p => ?_
                contMDiff_toFun := P.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk hg)
                contMDiff_invFun := P.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk hg.inv) }
            proj_apply := fun p => P.bundle.proj_smul _ _
            map_smul := fun h p => ?_ }, fun _ => rfl⟩
  · show op (g (op (g p) • p))⁻¹ • op (g p) • p = p
    rw [hgh, smul_smul, ← op_mul]
    simp
  · show op (g (op (g p)⁻¹ • p)) • op (g p)⁻¹ • p = p
    rw [hgh, inv_inv, mul_inv_cancel_right]
    rw [smul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]
  · show op (g (op h • p)) • op h • p = op h • op (g p) • p
    rw [hgh, smul_smul, smul_smul, ← op_mul, ← op_mul, mul_assoc h⁻¹, mul_inv_cancel_left]

variable (P) in
/-- The group of the smooth maps from the total space to `G` that are equivariant for conjugation,
with pointwise multiplication. -/
def equivariantMaps : Subgroup (P.bundle.E → G) where
  carrier := {g | ContMDiff P.IQ I ∞ g ∧ ∀ (h : G) p, g (op h • p) = h⁻¹ * g p * h}
  mul_mem' {f g} hf hg := ⟨hf.1.mul hg.1, fun h p => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2, hg.2]
    group⟩
  one_mem' := ⟨contMDiff_const, fun h p => by simp⟩
  inv_mem' {g} hg := ⟨hg.1.inv, fun h p => by
    rw [Pi.inv_apply, Pi.inv_apply, hg.2]
    group⟩

variable (P) in
/-- **The gauge group**: under composition the gauge transformations are a group, and it is that of
the equivariant maps `g` with pointwise multiplication, where `g` stands for `p ↦ p · g p`. -/
theorem exists_mulEquiv_equivariantMaps :
    ∃ (_ : Group P.Gauge) (e : P.Gauge ≃* P.equivariantMaps),
      (∀ (φ ψ : P.Gauge) p, (φ * ψ).toDiffeomorph p = φ.toDiffeomorph (ψ.toDiffeomorph p)) ∧
        ∀ (φ : P.Gauge) p, φ.toDiffeomorph p = op ((e φ : P.bundle.E → G) p) • p := by
  choose g hg hgu using fun φ : P.Gauge => existsUnique_equivariantMap φ
  let f (φ : P.Gauge) : P.equivariantMaps := ⟨g φ, (hg φ).1, (hg φ).2.1⟩
  have hf : Function.Bijective f := by
    refine ⟨fun φ ψ h => ?_, fun u => ?_⟩
    · have h' : φ.toDiffeomorph = ψ.toDiffeomorph := Diffeomorph.ext fun p => by
        rw [(hg φ).2.2, (hg ψ).2.2, show g φ = g ψ from congrArg Subtype.val h]
      cases φ
      cases ψ
      cases h'
      rfl
    · obtain ⟨φ, hφ⟩ := exists_gauge_of_equivariantMap u.2.1 u.2.2
      exact ⟨φ, Subtype.ext (hgu φ u ⟨u.2.1, u.2.2, hφ⟩).symm⟩
  let e : P.Gauge ≃ P.equivariantMaps := Equiv.ofBijective f hf
  have he (φ : P.Gauge) (p) : φ.toDiffeomorph p = op ((e φ : P.bundle.E → G) p) • p :=
    (hg φ).2.2 p
  refine ⟨e.group, @Equiv.mulEquiv _ _ e _, fun φ ψ p => ?_, he⟩
  have hm : e (e.symm (e φ * e ψ)) = e φ * e ψ := e.apply_symm_apply _
  refine (he (e.symm (e φ * e ψ)) p).trans ?_
  rw [hm, he ψ p, he φ, (e φ).2.2, smul_smul, ← op_mul]
  refine congrArg (fun x : G => op x • p) ?_
  rw [Subgroup.coe_mul, Pi.mul_apply]
  group

end ChernSimons.SurfaceBundle
