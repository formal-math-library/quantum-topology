import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Steps
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Loops of steps between charts

Two points of the singularities joined by steps come, near every point of the base, along steps
from one point of a common chart.  So two points of one chart over the same point of the classical
scheme that are joined by steps agree near every point.

* `DerivedGeometry.Prestack.exists_common_step_of_eqvGen`: the common chart;
* `DerivedGeometry.Prestack.span_eq_top_of_eqvGen`: loops act trivially.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry.DG SSet

namespace DerivedGeometry

/-- A map of algebras that inverts a class factors through a localisation at it. -/
theorem IsClassLocalisation.exists_factor {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}
    [Fact (IsSemifree A)] [Fact (IsSemifree B)] {i : A ⟶ B} {a : A.zeroHomology}
    (hi : IsClassLocalisation i a) {S : Type u} [CommRing S] [Algebra k S]
    (φ : A.zeroHomology →ₐ[k] S) (ha : IsUnit (φ a)) :
    ∃ ψ : B.zeroHomology →ₐ[k] S, ψ.comp (zeroHomologyMap i) = φ := by
  let _ : Algebra A.zeroHomology B.zeroHomology := (zeroHomologyMap i).toRingHom.toAlgebra
  have : IsScalarTower k A.zeroHomology B.zeroHomology :=
    IsScalarTower.of_algebraMap_eq fun r => ((zeroHomologyMap i).commutes r).symm
  have : IsLocalization (Submonoid.powers a) B.zeroHomology := by
    refine (isLocalization_iff _ _).2 ⟨?_, fun w => ?_, fun {u v} huv => ?_⟩
    · rintro ⟨-, n, rfl⟩
      show IsUnit (zeroHomologyMap i (a ^ n))
      rw [map_pow]
      exact hi.isUnit.pow n
    · obtain ⟨n, u, hu⟩ := hi.exists_pow_mul_eq w
      refine ⟨(u, ⟨a ^ n, n, rfl⟩), ?_⟩
      show w * zeroHomologyMap i (a ^ n) = zeroHomologyMap i u
      rw [map_pow, mul_comm, hu]
    · obtain ⟨n, hn⟩ := hi.exists_pow_mul_eq_zero (u - v) (by
        rw [map_sub, sub_eq_zero]; exact huv)
      exact ⟨⟨a ^ n, n, rfl⟩, sub_eq_zero.1 ((mul_sub _ _ _).symm.trans hn)⟩
  have hu : ∀ m : Submonoid.powers a, IsUnit (φ m) := by
    rintro ⟨-, n, rfl⟩
    show IsUnit (φ (a ^ n))
    rw [map_pow]
    exact ha.pow n
  exact ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := φ) hu,
    AlgHom.ext fun x => IsLocalization.lift_eq hu x⟩

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Z : Prestack k}
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hqs : ∀ y : AffineChart Z, IsQuasiSmoothAlgebra y.algebra)
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
    ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
      IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
      ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
        IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))))

include hfin hqs in
/-- Every point of the singularities steps to itself. -/
theorem singularityStep_refl {y : AffineChart Z} {S : CommAlgCat.{u} k}
    (s : y.singularityAlgebra ⟶ S) : SingularityStep s s := by
  refine ⟨𝟙 _, IsChartMap.refl y, ?_, fun c c' hc => ?_⟩
  · rw [zeroHomologyMap_id]
    exact Category.id_comp (y.baseHom ≫ s)
  · rw [(isRelatedClass_id_chart hfin hqs c c').1 hc]

include hfin hqs hT hbasic in
/-- Steps compose. -/
theorem singularityStep_trans {x y z : AffineChart Z} {S : CommAlgCat.{u} k}
    {r : x.singularityAlgebra ⟶ S} {s : y.singularityAlgebra ⟶ S} {t : z.singularityAlgebra ⟶ S}
    (h : SingularityStep r s) (h' : SingularityStep s t) : SingularityStep r t := by
  obtain ⟨f, hf, hb, hc⟩ := h
  obtain ⟨g, hg, hb', hc'⟩ := h'
  refine ⟨f ≫ g, hf.comp hg, ?_, fun c c'' h'' => ?_⟩
  · rw [zeroHomologyMap_comp]
    exact (congrArg (fun m : y.classicalAlgebra ⟶ S =>
      (CommAlgCat.ofHom (zeroHomologyMap f) : x.classicalAlgebra ⟶ y.classicalAlgebra) ≫ m)
        hb').trans hb
  · obtain ⟨c', h₁, -⟩ := IsChartMap.existsUnique_relatedClass hfin hqs hT hbasic hf c
    obtain ⟨e, h₂, -⟩ := IsChartMap.existsUnique_relatedClass hfin hqs hT hbasic hg c'
    obtain rfl : c'' = e := IsChartMap.relatedClass_unique hfin hqs hT hbasic (hf.comp hg) h''
      (isRelatedClass_comp_chart hfin hqs h₁ h₂)
    rw [hc' c' c'' h₂, hc c c' h₁]

include hfin hqs hT hbasic in
/-- Two steps out of a point to points of two charts meet, near a prime, in one chart. -/
theorem exists_common_step {y z₁ z₂ : AffineChart Z} {S : CommAlgCat.{u} k}
    (s : y.singularityAlgebra ⟶ S) (q : Ideal S) [q.IsPrime] {x₁ x₂ : S} (hx₁ : x₁ ∉ q)
    (hx₂ : x₂ ∉ q)
    (h₁ : ∀ ⦃T : CommAlgCat.{u} k⦄ (g : S ⟶ T), IsUnit (g.hom x₁) →
      ∃ w : z₁.singularityAlgebra ⟶ T, SingularityStep (s ≫ g) w)
    (h₂ : ∀ ⦃T : CommAlgCat.{u} k⦄ (g : S ⟶ T), IsUnit (g.hom x₂) →
      ∃ w : z₂.singularityAlgebra ⟶ T, SingularityStep (s ≫ g) w) :
    ∃ x ∉ q, ∃ u : AffineChart Z, ∀ ⦃T : CommAlgCat.{u} k⦄ (g : S ⟶ T), IsUnit (g.hom x) →
      ∃ W : u.singularityAlgebra ⟶ T, ∀ (w₁ : z₁.singularityAlgebra ⟶ T)
        (w₂ : z₂.singularityAlgebra ⟶ T), SingularityStep (s ≫ g) w₁ →
          SingularityStep (s ≫ g) w₂ → SingularityStep w₁ W ∧ SingularityStep w₂ W := by
  -- charts near the point of the residue field
  let g₀ : S ⟶ CommAlgCat.of k q.ResidueField :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S q.ResidueField)
  let b : y.algebra.1.zeroHomology →ₐ[k] S := (y.baseHom ≫ s).hom
  have near : ∀ (z : AffineChart Z) (x : S), x ∉ q →
      (∀ ⦃T : CommAlgCat.{u} k⦄ (g : S ⟶ T), IsUnit (g.hom x) →
        ∃ w : z.singularityAlgebra ⟶ T, SingularityStep (s ≫ g) w) →
      ∃ (f : y.algebra.1 ⟶ z.algebra.1) (a : y.algebra.1.zeroHomology), IsChartMap y z f ∧
        b a ∉ q ∧ ∀ (u : AffineChart Z) (j : y.algebra.1 ⟶ u.algebra.1), IsChartMap y u j →
          IsUnit (zeroHomologyMap j a) → ∃ h : z.algebra.1 ⟶ u.algebra.1, IsChartMap z u h ∧
            ∀ {R : Type u} [CommRing R] [Algebra k R] (φ ψ : z.algebra.1.zeroHomology →ₐ[k] R),
              (∀ v, φ (zeroHomologyMap f v) = ψ (zeroHomologyMap f v)) →
                IsUnit (φ (zeroHomologyMap f a)) → φ = ψ := by
    intro z x hx hz
    have hu : IsUnit (g₀.hom x) := isUnit_iff_ne_zero.2 fun h =>
      hx (Ideal.algebraMap_residueField_eq_zero.1 h)
    obtain ⟨w, f, hf, hb, -⟩ := hz g₀ hu
    let β : z.algebra.1.zeroHomology →ₐ[k] q.ResidueField := (z.baseHom ≫ w).hom
    have hβ : ∀ v, β (zeroHomologyMap f v) = algebraMap S q.ResidueField (b v) := fun v =>
      congrArg (fun m : y.classicalAlgebra ⟶ CommAlgCat.of k q.ResidueField => m.hom v) hb
    have := RingHom.ker_isPrime β.toRingHom
    obtain ⟨a, v, i, r, ha, hi, hr, hiloc, hrloc, huniv⟩ :=
      hf.exists_refinement hfin hqs hT hbasic (RingHom.ker β.toRingHom)
    refine ⟨f, a, hf, fun h => ha ((hβ a).trans (Ideal.algebraMap_residueField_eq_zero.2 h)),
      fun u j hj hju => ?_⟩
    obtain ⟨l, hl⟩ := huniv u j hj hju
    refine ⟨r ≫ l, hr.comp hl, fun {R} _ _ φ ψ hφψ hunit => AlgHom.ext fun e => ?_⟩
    obtain ⟨N, e', he'⟩ := hiloc.exists_pow_mul_eq (zeroHomologyMap r e)
    have hri : ∀ v, zeroHomologyMap r (zeroHomologyMap f v) = zeroHomologyMap i v := fun v => by
      rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp,
        (IsChartMap.congr_classes hfin hqs hT (hf.comp hr) hi).1]
    obtain ⟨M, hM⟩ := hrloc.exists_pow_mul_eq_zero
      (zeroHomologyMap f a ^ N * e - zeroHomologyMap f e') (by
        rw [map_sub, map_mul, map_pow, hri, hri, he', sub_self])
    have hφ := congrArg φ hM
    have hψ := congrArg ψ hM
    simp only [map_mul, map_sub, map_pow, map_zero, ← hφψ] at hφ hψ
    exact ((hunit.pow M).mul (hunit.pow N)).mul_left_cancel (by
      linear_combination hφ - hψ)
  obtain ⟨f₁, a₁, hf₁, ha₁, huniv₁⟩ := near z₁ x₁ hx₁ h₁
  obtain ⟨f₂, a₂, hf₂, ha₂, huniv₂⟩ := near z₂ x₂ hx₂ h₂
  obtain ⟨u, j, hj, hjloc, -⟩ := exists_basicChart hfin hqs hT hbasic y (a₁ * a₂)
  have hju : IsUnit (zeroHomologyMap j a₁) ∧ IsUnit (zeroHomologyMap j a₂) := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact hjloc.isUnit
  obtain ⟨k₁, hk₁, hext₁⟩ := huniv₁ u j hj hju.1
  obtain ⟨k₂, hk₂, hext₂⟩ := huniv₂ u j hj hju.2
  refine ⟨x₁ * x₂ * (b a₁ * b a₂), fun h => ?_, u, fun T g hg => ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx₁ hx₂
    · exact (Ideal.IsPrime.mem_or_mem ‹_› h).elim ha₁ ha₂
  simp only [map_mul, IsUnit.mul_iff] at hg
  let bg : y.algebra.1.zeroHomology →ₐ[k] T := (y.baseHom ≫ s ≫ g).hom
  have hbg : IsUnit (bg a₁) ∧ IsUnit (bg a₂) := hg.2
  obtain ⟨ψ, hψ⟩ := hjloc.exists_factor bg (by rw [map_mul]; exact hbg.1.mul hbg.2)
  have step : ∀ {z : AffineChart Z} {f : y.algebra.1 ⟶ z.algebra.1}
      {a : y.algebra.1.zeroHomology} {h : z.algebra.1 ⟶ u.algebra.1}, IsChartMap y z f →
      IsUnit (bg a) → IsChartMap z u h →
      (∀ {R : Type u} [CommRing R] [Algebra k R] (φ ψ : z.algebra.1.zeroHomology →ₐ[k] R),
        (∀ v, φ (zeroHomologyMap f v) = ψ (zeroHomologyMap f v)) →
          IsUnit (φ (zeroHomologyMap f a)) → φ = ψ) →
      ∀ w : z.singularityAlgebra ⟶ T, SingularityStep (s ≫ g) w →
        ∃ W : u.singularityAlgebra ⟶ T, u.baseHom ≫ W = CommAlgCat.ofHom ψ ∧
          SingularityStep w W := by
    intro z f a h hf ha hh hext w hw
    obtain ⟨hb, -⟩ := singularityStep_classValue hfin hqs hT hw hf
    have hbv : ∀ v, (z.baseHom ≫ w).hom (zeroHomologyMap f v) = bg v := fun v =>
      congrArg (fun m : y.classicalAlgebra ⟶ T => m.hom v) hb
    refine exists_singularityStep_forward hfin hqs hT hbasic (z.baseHom ≫ w) _ w
      ⟨h, hh, CommAlgCat.hom_ext (hext _ _ (fun v => ?_) ?_)⟩ rfl
    · refine Eq.trans ?_ (hbv v).symm
      show ψ (zeroHomologyMap h (zeroHomologyMap f v)) = bg v
      rw [← AlgHom.comp_apply (zeroHomologyMap h), ← zeroHomologyMap_comp,
        (IsChartMap.congr_classes hfin hqs hT (hf.comp hh) hj).1, ← hψ]
      rfl
    · show IsUnit (ψ (zeroHomologyMap h (zeroHomologyMap f a)))
      rw [← AlgHom.comp_apply (zeroHomologyMap h), ← zeroHomologyMap_comp,
        (IsChartMap.congr_classes hfin hqs hT (hf.comp hh) hj).1, ← AlgHom.comp_apply, hψ]
      exact ha
  obtain ⟨v₁, hv₁⟩ := h₁ g hg.1.1
  obtain ⟨W, hW, hvW⟩ := step hf₁ hbg.1 hk₁ hext₁ v₁ hv₁
  refine ⟨W, fun w₁ w₂ hw₁ hw₂ => ?_⟩
  obtain ⟨W₁, hW₁, hwW₁⟩ := step hf₁ hbg.1 hk₁ hext₁ w₁ hw₁
  obtain ⟨W₂, hW₂, hwW₂⟩ := step hf₂ hbg.2 hk₂ hext₂ w₂ hw₂
  obtain rfl : W₁ = W := singularityStep_right_unique hfin hqs hT hbasic
    (singularityStep_trans hfin hqs hT hbasic hw₁ hwW₁)
    (singularityStep_trans hfin hqs hT hbasic hv₁ hvW) (hW₁.trans hW.symm)
  obtain rfl : W₂ = W₁ := singularityStep_right_unique hfin hqs hT hbasic
    (singularityStep_trans hfin hqs hT hbasic hw₂ hwW₂)
    (singularityStep_trans hfin hqs hT hbasic hw₁ hwW₁) (hW₂.trans hW₁.symm)
  exact ⟨hwW₁, hwW₂⟩

include hfin hqs hT hbasic in
/-- **Points joined by steps have a common step near every prime.** -/
theorem exists_common_step_of_eqvGen {S : CommAlgCat.{u} k} (q : Ideal S) [q.IsPrime]
    {s t : Σ y : AffineChart Z, (y.singularityAlgebra ⟶ S)}
    (h : Relation.EqvGen (fun s t : Σ y : AffineChart Z, (y.singularityAlgebra ⟶ S) =>
      SingularityStep s.2 t.2) s t) :
    ∃ x ∉ q, ∃ z : AffineChart Z, ∀ ⦃T : CommAlgCat.{u} k⦄ (g : S ⟶ T), IsUnit (g.hom x) →
      ∃ w : z.singularityAlgebra ⟶ T,
        SingularityStep (s.2 ≫ g) w ∧ SingularityStep (t.2 ≫ g) w := by
  have h1 : (1 : S) ∉ q := fun h1 => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one q).2 h1)
  induction h with
  | rel s t h =>
    exact ⟨1, h1, t.1, fun T g _ =>
      ⟨t.2 ≫ g, SingularityStep.comp g _ _ h, singularityStep_refl hfin hqs _⟩⟩
  | refl s =>
    exact ⟨1, h1, s.1, fun T g _ =>
      ⟨s.2 ≫ g, singularityStep_refl hfin hqs _, singularityStep_refl hfin hqs _⟩⟩
  | symm s t _ ih =>
    obtain ⟨x, hx, z, hz⟩ := ih
    exact ⟨x, hx, z, fun T g hg => let ⟨w, hw, hw'⟩ := hz g hg; ⟨w, hw', hw⟩⟩
  | trans r s t _ _ ih ih' =>
    obtain ⟨x₁, hx₁, z₁, hz₁⟩ := ih
    obtain ⟨x₂, hx₂, z₂, hz₂⟩ := ih'
    obtain ⟨x, hx, u, hu⟩ := exists_common_step hfin hqs hT hbasic s.2 q hx₁ hx₂
      (fun T g hg => let ⟨w, _, hw⟩ := hz₁ g hg; ⟨w, hw⟩)
      (fun T g hg => let ⟨w, hw, _⟩ := hz₂ g hg; ⟨w, hw⟩)
    refine ⟨x₁ * x₂ * x, fun h => ?_, u, fun T g hg => ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · exact (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx₁ hx₂
      · exact hx h
    simp only [map_mul, IsUnit.mul_iff] at hg
    obtain ⟨w₁, hr, hs₁⟩ := hz₁ g hg.1.1
    obtain ⟨w₂, hs₂, ht⟩ := hz₂ g hg.1.2
    obtain ⟨W, hW⟩ := hu g hg.2
    obtain ⟨hW₁, hW₂⟩ := hW w₁ w₂ hs₁ hs₂
    exact ⟨W, singularityStep_trans hfin hqs hT hbasic hr hW₁,
      singularityStep_trans hfin hqs hT hbasic ht hW₂⟩

include hfin hqs hT hbasic in
/-- **Loops of steps act trivially near every point.** -/
theorem span_eq_top_of_eqvGen ⦃y : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
    (t t' : y.singularityAlgebra ⟶ S) (_ : y.baseHom ≫ t = y.baseHom ≫ t')
    (h : Relation.EqvGen (fun p q : Σ y : AffineChart Z, (y.singularityAlgebra ⟶ S) =>
      SingularityStep p.2 q.2) ⟨y, t⟩ ⟨y, t'⟩) :
    Ideal.span (α := ↥S) {x | ∀ (T : CommAlgCat.{u} k) (g : S ⟶ T),
      IsUnit (g.hom x) → t ≫ g = t' ≫ g} = ⊤ := by
  by_contra hne
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
  have := hq.isPrime
  obtain ⟨x, hx, z, hz⟩ := exists_common_step_of_eqvGen hfin hqs hT hbasic q h
  exact hx (hle (Ideal.subset_span fun T g hg =>
    let ⟨_, hw, hw'⟩ := hz g hg
    singularityStep_left_unique hfin hqs hT hbasic hw hw'))

end Prestack

end DerivedGeometry
