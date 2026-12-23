/-
A collar of the end `{0} × X` of the cylinder that is `C¹` and not smooth.
-/
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Bordism.RoughCollar

/-!
# A rough collar of the cylinder

The product of the rough collar of the interval with the identity of `X` is a collar of the end
`{0} × X` of `[0, 1] × X` of class `C¹` which is not smooth.

## Main definitions

* `BordismB.roughCylinderCollar`: this collar.
-/

open scoped ContDiff Manifold
open Set Manifold

noncomputable section

namespace BordismB

/-- The collar of the end `{0} × X` of the cylinder followed by the rough diffeomorphism of the
interval. -/
def roughCylinderCollar (X : Type) (p : EuclideanHalfSpace 1 × X) : Icc (0 : ℝ) 1 × X :=
  Prod.map roughInterval id (cylinderInCollar X p)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

omit [TopologicalSpace X] in
theorem coe_roughCylinderCollar_fst (p : EuclideanHalfSpace 1 × X) :
    ((roughCylinderCollar X p).1 : ℝ) = roughLineFun (collarProfile (halfLineCoord p.1)) :=
  congrArg roughLineFun (cylinderInCollar_fst p)

theorem isLocalDiffeomorph_one_roughCylinderCollar [IsManifold I ∞ X] :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) 1 (roughCylinderCollar X) := fun p =>
  IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod I) (Icc (0 : ℝ) 1 × X)
    (isLocalDiffeomorph_cylinderInCollar.of_le (by simp) p)
    ((roughInterval.prodCongr (Diffeomorph.refl I X 1)).isLocalDiffeomorph _)

omit [TopologicalSpace X] in
theorem injective_roughCylinderCollar : Function.Injective (roughCylinderCollar X) :=
  (roughInterval.injective.prodMap Function.injective_id).comp injective_cylinderInCollar

omit [TopologicalSpace X] in
theorem disjoint_range_roughCylinderCollar :
    Disjoint (range (roughCylinderCollar X)) (range (cylinderOutCollar X)) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : ((roughCylinderCollar X p).1 : ℝ) < roughLineFun (1 / 2) := by
    rw [coe_roughCylinderCollar_fst]
    exact strictMono_roughLineFun (collarProfile_lt_half (halfLineCoord_nonneg p.1))
  have h2 := cylinderOutCollar_fst_gt q
  rw [hq] at h2
  norm_num [roughLineFun] at h1
  linarith

omit [TopologicalSpace X] in
theorem image_roughCylinderCollar_zero :
    roughCylinderCollar X '' {p | p.1.1 0 = 0} = cylinderInCollar X '' {p | p.1.1 0 = 0} := by
  refine Set.image_congr fun p hp => Prod.ext (Subtype.ext ?_) rfl
  have hp' : halfLineCoord p.1 = 0 := hp
  rw [coe_roughCylinderCollar_fst, cylinderInCollar_fst, hp', collarProfile_zero,
    roughLineFun_zero]

theorem preserves_roughCylinderCollar [FiniteDimensional ℝ E] [IsManifold I 1 X] (o : Manifold.Orientation I X) :
    (halfLine.prod o).Preserves ((Manifold.Orientation.icc 0 1).prod o)
      (roughCylinderCollar X) := by
  have hf : ∀ t : EuclideanHalfSpace 1,
      ((roughInterval (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) :
        Icc (0 : ℝ) 1) : ℝ) = (roughLineFun ∘ collarProfile) (halfLineCoord t) := by
    intro t
    show roughLineFun _ = _
    rw [coe_projIcc_collarProfile]
    rfl
  have hg : halfLine.Preserves (Manifold.Orientation.icc 0 1) fun t : EuclideanHalfSpace 1 =>
      roughInterval (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) := fun t => by
    obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
    exact Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos hf
      ((hasDerivAt_roughLineFun _).comp (halfLineCoord t) hφ) (mul_pos (by positivity) hd)
  have hgd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) fun t : EuclideanHalfSpace 1 =>
      roughInterval (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) := fun t => by
    obtain ⟨d, -, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
    exact mdifferentiableAt_halfLine_icc hf
      ((hasDerivAt_roughLineFun _).comp (halfLineCoord t) hφ)
  exact Manifold.Orientation.Preserves.prodMap hg (fun x => o.preservesAt_id x) hgd
    mdifferentiable_id

theorem not_contMDiff_roughCylinderCollar [Nonempty X] :
    ¬ ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (roughCylinderCollar X) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact not_contMDiff_roughCollar
    (contMDiff_fst.comp (h.comp (contMDiff_fst.prodMk (contMDiff_const (c := x)))))

end BordismB
