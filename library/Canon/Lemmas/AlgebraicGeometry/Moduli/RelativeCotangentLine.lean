/-
The cotangent line classes as pull-backs of the Chern class of the relative cotangent line.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Uniqueness
import Canon.Lemmas.GromovWitten.ChernClass.DualLine
import Canon.Lemmas.GromovWitten.RelativeTangent.SectionMap
import Canon.Lemmas.GromovWitten.Tangent.Euler

/-!
# The relative cotangent line of the forgetful map

Let `φ : M̄_{g,n+1} → M̄_{g,n}` be the map that forgets the last marked point, and `σ_i` its section
at the `i`-th marked point.  The class `ψ_i` of the intersection data is `σ_i^*c₁(T^*_φ)`, where
`T^*_φ` is the relative cotangent complex of `φ`.  The first Chern class of this complex is that of
its determinant, a line bundle: the bundle of the cotangent lines of the fibres of `φ`, continued
over the nodes of the fibres.

## Main definitions

* `StableNodalCurve.RelativeCotangentLine`: the total space of this line bundle.

## Main results

* `ModuliIntersectionData.exists_psiClass_eq_pullback_chern`: the classes `ψ_i` of the data of the
  Deligne–Mumford spaces.
-/

open GromovWitten Polynomial Set

noncomputable section

namespace GromovWitten.CurveBundle

/-- The vectors of the zero section are those that the scalar zero fixes. -/
theorem mem_range_zeroSection_iff {g n : ℕ} {ι : Type} {w : ι → ℕ} {V : CurveBundle g n w}
    (hw : ∀ i, 0 < w i) {x : V.Total} : x ∈ range V.zeroSection ↔ (0 : ℂ) • x = x := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  obtain ⟨φ, hφ⟩ := V.exists_frame C
  have h0 : V.dilate C 0 v = 0 := φ.injective (funext fun i => by
    rw [hφ, zero_pow (hw i).ne', zero_mul, map_zero]
    rfl)
  rw [Total.smul_mk, h0]
  exact ⟨fun h => by rw [Total.mk_mem_range_zeroSection.1 h],
    fun h => ⟨_, (V.zeroSection_mk C).trans h⟩⟩

end GromovWitten.CurveBundle

namespace StableNodalCurve

variable {g n : ℕ}

/-- The total space of the **relative cotangent line** of the map `φ` that forgets the last marked
point.  A stable curve with `n + 1` marked points is a point of a fibre of `φ`, and the vectors over
it are the covectors of the fibre at this point; at a node of the fibre they are those at the last
marked point, which lies on a sphere between the two branches.  This line bundle is the determinant
of the relative cotangent complex `T^*_φ`. -/
abbrev RelativeCotangentLine (hg : 2 < 2 * g + n) : Type 1 :=
  (relativeTangent hg).dual.Total

/-- The projection of the relative cotangent line to the Deligne–Mumford space. -/
def RelativeCotangentLine.proj (hg : 2 < 2 * g + n) :
    C(RelativeCotangentLine hg, Moduli g (n + 1)) :=
  ⟨_, (relativeTangent hg).dual.continuous_proj⟩

end StableNodalCurve

namespace ModuliIntersectionData

open StableNodalCurve

/-- **The class `ψ_i` is `σ_i^*c₁(T^*_φ)`** for the data of the Deligne–Mumford spaces: the
pull-back, along the section `σ_i` at the `i`-th marked point, of the first Chern class of the
relative cotangent line of the map `φ` that forgets the last marked point.  The spaces are
identified with those of stable curves by one of the possible ways: complex conjugation of the
curves gives another, in which the sign of the class changes. -/
theorem exists_psiClass_eq_pullback_chern (M : ModuliIntersectionData.{1})
    (hM : M.IsDeligneMumford) : ∃ e, M.GluesStableCurves e ∧
      ∀ {g m : ℕ} (hg : 2 < 2 * g + (m + 1)), ∃ c,
        IsChernClasses (RelativeCotangentLine.proj hg) 1 c ∧
          ∀ (i : Fin (m + 1)) (sphere : M.space 0 3), M.psiClass i =
            ComplexCohomology.pullback (M.pointSection i sphere)
              (ComplexCohomology.pullback (e g (m + 2) : C(M.space g (m + 2), Moduli g (m + 2)))
                (c 1)) := by
  obtain ⟨e, h₁, h₂, h₃, -⟩ := hM
  obtain ⟨e, he, -, -, -, -, hψ⟩ :=
    FurtherTheory.DeligneMumford.exists_equiv_data M ⟨e, h₁, h₂, h₃⟩
  refine ⟨e, he, fun {g m} hg => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, IsChernClasses (RelativeCotangentLine.proj hg) 1 c :=
    ⟨fun j => if j = 0 then 1 else if j = 1 then _ else 0,
      ((relativeTangent hg).isChernClasses_dual_iff (by omega)).2 ⟨rfl, rfl, fun j hj => by
        rw [if_neg (by omega), if_neg (by omega)]⟩⟩
  refine ⟨c, hc, fun i sphere => ?_⟩
  obtain ⟨Φ, hp, hs, h0⟩ := exists_map_relativeTangent hg i
  have h := congrArg (coeff · 0) <| (CurveBundle.map_eulerPolynomial (fun _ => one_pos)
    (fun _ => one_pos) hg (by omega) Φ hp hs (fun x hx =>
      (CurveBundle.mem_range_zeroSection_iff fun _ => one_pos).2 <|
        h0 x ((CurveBundle.mem_range_zeroSection_iff fun _ => one_pos).1 hx)) rfl rfl).trans
          (eulerPolynomial_tangentBundle hg i)
  simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h
  have hm : (e g (m + 2) : C(M.space g (m + 2), Moduli g (m + 2))).comp (M.pointSection i sphere) =
      (FurtherTheory.DeligneMumford.pointSection i).comp
        (e g (m + 1) : C(M.space g (m + 1), Moduli g (m + 1))) :=
    ContinuousMap.ext fun x => FurtherTheory.DeligneMumford.map_pointSection he i sphere x
  have h1 : ComplexCohomology.pullback (FurtherTheory.DeligneMumford.pointSection i) (c 1) =
      FurtherTheory.DeligneMumford.psi i := by
    rw [(((relativeTangent hg).isChernClasses_dual_iff (by omega)).1 hc).2.1, map_neg]
    exact neg_eq_iff_eq_neg.2 h
  rw [hψ, FurtherTheory.DeligneMumford.psiClass_data, ← h1,
    AlgebraicTopology.singularCohomologyRingMap_map,
    AlgebraicTopology.singularCohomologyRingMap_map, hm]

end ModuliIntersectionData
