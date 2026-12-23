/-
The Birman exact sequence.
-/
import Canon.Lemmas.Manifold.InteriorPath
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Surface.PointPush.Map

/-!
# The Birman exact sequence

For a surface of negative Euler characteristic, Koberda and Santharoubane (p. 5) place the point
pushes in a short exact sequence of groups: the fundamental group, the mapping class group of the
surface with a marked point, the mapping class group of the surface.  `Surface.Mod.pointPush` is
the first map of this sequence.

## Main definitions

* `Checks.BirmanSequence.push`: the point-pushing map as a homomorphism.
* `Checks.BirmanSequence.forget`: the map that forgets the marked point.

## Main result

* `Checks.BirmanSequence.exact`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.BirmanSequence

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The map of mapping class groups that forgets the marked point. -/
def forget (x₀ : S) : Mod o {x₀} →* Mod o (∅ : Set S) :=
  QuotientGroup.map (smoothIsotopicToOne o {x₀}) (smoothIsotopicToOne o ∅)
    (Subgroup.inclusion fun _ => mem_diffeoGroup_empty_of_mem_singleton)
    fun _ ⟨F, hF, h⟩ => ⟨F, fun t => mem_diffeoGroup_empty_of_mem_singleton (hF t), h⟩

variable [FiniteDimensional ℝ E] [T2Space S] {x₀ : S} (hx₀ : I.IsInteriorPoint x₀)

/-- The value of the point-pushing map at `γ` is a point push along `γ`. -/
theorem isPointPush (γ : FundamentalGroup S x₀) :
    Mod.IsPointPush o x₀ γ (Mod.pointPush o x₀ hx₀ γ) := by
  obtain ⟨F, hF, hFs, hF0, hF1, q, hq, hγ⟩ := (exists_isPushAlong o hx₀ γ).choose_spec
  exact ⟨F, hF, hFs, hF0, hF1 ▸ (exists_isPushAlong o hx₀ γ).choose.2, q, hq,
    congrArg QuotientGroup.mk (Subtype.ext hF1), hγ⟩

/-- The point-pushing map as a homomorphism from the fundamental group to the mapping class group
of the surface with a marked point. -/
def push : FundamentalGroup S x₀ →* Mod o {x₀} where
  toFun := Mod.pointPush o x₀ hx₀
  map_one' := (isPointPush o hx₀ 1).unique_of_isInteriorPoint hx₀ (Mod.isPointPush_one_one o x₀)
  map_mul' γ' γ := (isPointPush o hx₀ (γ' * γ)).unique_of_isInteriorPoint hx₀
    ((isPointPush o hx₀ γ).mul (isPointPush o hx₀ γ'))

/-- **The Birman exact sequence**: on a surface of negative Euler characteristic the point-pushing
map is injective, its image is the kernel of the map that forgets the marked point, and this map is
surjective. -/
theorem exact {g b n : ℕ} (hS : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) :
    Function.Injective (push o hx₀) ∧ (push o hx₀).range = (forget o x₀).ker ∧
      Function.Surjective (forget o x₀) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun γ hγ => ?_, ?_, fun φ => ?_⟩
  · obtain ⟨F, hF, hFs, hF0, h1, q, hq, hφ, rfl⟩ := isPointPush o hx₀ γ
    have := PointPush.fromPath_mem_center_of_isotopy o hFs hF0 hq
      ((QuotientGroup.eq_one_iff _).1 (hφ.trans hγ))
    rwa [hS.center_fundamentalGroup_eq_bot hχ, Subgroup.mem_bot] at this
  · ext φ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨F, hF, hFs, hF0, h1, q, hq, hφ, rfl⟩ := isPointPush o hx₀ γ
      rw [MonoidHom.mem_ker, ← hγ]
      show forget o x₀ (Mod.pointPush o x₀ hx₀ _) = 1
      rw [← hφ]
      exact (QuotientGroup.eq_one_iff _).2
        (SmoothIsotopicThrough.symm ⟨F, hF, hFs, hF0, rfl⟩)
    · intro h
      obtain ⟨F, hF, hFs, hF0, hF1⟩ : SmoothIsotopicThrough I (diffeoGroup o ∅) 1 (f : S ≃ₜ S) :=
        SmoothIsotopicThrough.symm ((QuotientGroup.eq_one_iff _).1 h)
      have hx : F 1 x₀ = x₀ := by
        rw [hF1]
        exact apply_eq_of_mem_diffeoGroup_singleton f.2
      obtain ⟨p, hp⟩ := exists_path_track hFs (by rw [hF0, Homeomorph.one_apply]) hx
      exact ⟨_, (isPointPush o hx₀ _).unique_of_isInteriorPoint hx₀
        ⟨F, hF, hFs, hF0, hF1 ▸ f.2, p, hp, congrArg QuotientGroup.mk (Subtype.ext hF1), rfl⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨q, hq⟩ := Manifold.exists_path_isInteriorPoint
      (isInteriorPoint_apply_of_mem_diffeoGroup f.2 hx₀) hx₀
      (hS.pathConnectedSpace.somePath (f.1 x₀) x₀)
    obtain ⟨F, p, hF, hFs, hF0, hp, -⟩ := exists_isotopy_tracking o q hq
    have hx : F 1 (f.1 x₀) = x₀ := by
      have h := hp 1
      rw [p.target] at h
      exact h.symm
    refine ⟨QuotientGroup.mk ⟨F 1 * f, mem_diffeoGroup_singleton_iff.2 ⟨mul_mem (hF 1) f.2, hx⟩⟩,
      Mod.mk_eq_mk_iff.2 (SmoothIsotopicThrough.symm ⟨fun t => F t * f,
        fun t => mul_mem (hF t) f.2, ?_, ?_, rfl⟩)⟩
    · exact hFs.comp (contMDiff_fst.prodMk ((contMDiff_of_mem_diffeoGroup f.2).comp contMDiff_snd))
    · show F 0 * f = f
      rw [hF0, one_mul]

end Checks.BirmanSequence
