import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Transport

/-!
# Points of the singularities along steps between charts

On a derived scheme almost of finite type with quasi-smooth charts, a step between two charts of a
point of the classical scheme lifts uniquely to the points of the singularities over it, in both
directions.

* `DerivedGeometry.Prestack.AffineChart.point_ext`, `exists_point`: points of the singularities of
  a chart are semilinear functions on its classes;
* `DerivedGeometry.Prestack.exists_singularityStep_forward`, `exists_singularityStep_backward`:
  lifting;
* `DerivedGeometry.Prestack.singularityStep_right_unique`, `singularityStep_left_unique`:
  uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry.DG SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}

namespace AffineChart

variable {y : AffineChart Z} {S : CommAlgCat.{u} k}

/-- The value on a sum of classes. -/
theorem classValue_add (t : y.singularityAlgebra ⟶ S) (c d : DegreeTwoClass y.algebra.1) :
    y.classValue t (c + d) = y.classValue t c + y.classValue t d :=
  (congrArg t.hom (map_add (SymmetricAlgebra.ι _ _) c d)).trans (map_add t.hom _ _)

/-- The value on the zero class. -/
theorem classValue_zero (t : y.singularityAlgebra ⟶ S) : y.classValue t 0 = 0 :=
  (congrArg t.hom (map_zero (SymmetricAlgebra.ι _ _))).trans (map_zero t.hom)

/-- The value on a multiple of a class. -/
theorem classValue_smul (t : y.singularityAlgebra ⟶ S) (h : y.algebra.1.zeroHomology)
    (c : DegreeTwoClass y.algebra.1) :
    y.classValue t (h • c) = (y.baseHom ≫ t).hom h * y.classValue t c :=
  (congrArg t.hom ((map_smul (SymmetricAlgebra.ι _ _) h c).trans (Algebra.smul_def h _))).trans
    (map_mul t.hom _ _)

/-- Points of the singularities with the same base and the same values are equal. -/
theorem point_ext {t t' : y.singularityAlgebra ⟶ S} (hb : y.baseHom ≫ t = y.baseHom ≫ t')
    (hc : ∀ c, y.classValue t c = y.classValue t' c) : t = t' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  induction x using SymmetricAlgebra.induction with
  | algebraMap h =>
    exact congrArg (fun m : y.classicalAlgebra ⟶ S => m.hom h) hb
  | ι c => exact hc c
  | mul p q hp hq =>
    exact (map_mul t.hom p q).trans ((congrArg₂ (· * ·) hp hq).trans (map_mul t'.hom p q).symm)
  | add p q hp hq =>
    exact (map_add t.hom p q).trans ((congrArg₂ (· + ·) hp hq).trans (map_add t'.hom p q).symm)

/-- A semilinear function on the classes is the family of values of a point. -/
theorem exists_point (a : y.classicalAlgebra ⟶ S) (μ : DegreeTwoClass y.algebra.1 → S)
    (hadd : ∀ c d, μ (c + d) = μ c + μ d)
    (hsmul : ∀ (h : y.algebra.1.zeroHomology) c, μ (h • c) = a.hom h * μ c) :
    ∃ t : y.singularityAlgebra ⟶ S, y.baseHom ≫ t = a ∧ ∀ c, y.classValue t c = μ c := by
  let _ : Algebra y.algebra.1.zeroHomology S := a.hom.toRingHom.toAlgebra
  have : IsScalarTower k y.algebra.1.zeroHomology S :=
    IsScalarTower.of_algebraMap_eq fun r => (a.hom.commutes r).symm
  let l : DegreeTwoClass y.algebra.1 →ₗ[y.algebra.1.zeroHomology] S :=
    { toFun := μ, map_add' := hadd, map_smul' := hsmul }
  exact ⟨CommAlgCat.ofHom ((SymmetricAlgebra.lift l).restrictScalars k),
    CommAlgCat.hom_ext (AlgHom.ext fun h => (SymmetricAlgebra.lift l).commutes h),
    fun c => SymmetricAlgebra.lift_ι_apply (f := l) c⟩

end AffineChart

variable [Algebra ℚ k] [IsNoetherianRing k]
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hqs : ∀ y : AffineChart Z, IsQuasiSmoothAlgebra y.algebra)
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
    ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
      IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
      ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
        IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))))

include hfin hqs hT hbasic in
/-- **Points of the singularities pull back along steps.** -/
theorem exists_singularityStep_backward ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
    (a : y.classicalAlgebra ⟶ S) (b : y'.classicalAlgebra ⟶ S) (t' : y'.singularityAlgebra ⟶ S)
    (h : ChartStep a b) (ht' : y'.baseHom ≫ t' = b) :
    ∃ t, y.baseHom ≫ t = a ∧ SingularityStep t t' := by
  obtain ⟨f, hf, rfl⟩ := h
  choose L hL hLu using IsChartMap.existsUnique_relatedClass hfin hqs hT hbasic hf
  obtain ⟨t, ht, hval⟩ := AffineChart.exists_point
    ((CommAlgCat.ofHom (zeroHomologyMap f) : y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫ b)
    (fun c => y'.classValue t' (L c))
    (fun c d => by
      rw [← hLu _ _ (isRelatedClass_add (hL c) (hL d)), AffineChart.classValue_add])
    (fun h c => by
      rw [← hLu _ _ (isRelatedClass_smul' h (hL c)), AffineChart.classValue_smul, ht']
      rfl)
  exact ⟨t, ht, f, hf,
    (congrArg (fun m : y'.classicalAlgebra ⟶ S =>
      (CommAlgCat.ofHom (zeroHomologyMap f) : y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫ m)
        ht').trans ht.symm,
    fun c c' hc => by rw [hval c, hLu c c' hc]⟩

include hfin hqs hT hbasic in
/-- The linear relations between related classes hold between the values of a point. -/
theorem IsChartMap.sum_classValue_eq_zero {y y' : AffineChart Z}
    {f : y.algebra.1 ⟶ y'.algebra.1} (hf : IsChartMap y y' f) {S : CommAlgCat.{u} k}
    (t : y.singularityAlgebra ⟶ S) {b : y'.classicalAlgebra ⟶ S}
    (hb : (CommAlgCat.ofHom (zeroHomologyMap f) : y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫ b =
      y.baseHom ≫ t)
    (s : Finset (DegreeTwoClass y.algebra.1))
    (x : DegreeTwoClass y.algebra.1 → y'.algebra.1.zeroHomology)
    (L : DegreeTwoClass y.algebra.1 → DegreeTwoClass y'.algebra.1)
    (hL : ∀ c, IsRelatedClass f c (L c)) (hx : ∑ c ∈ s, x c • L c = 0) :
    ∑ c ∈ s, b.hom (x c) * y.classValue t c = 0 := by
  classical
  refine eq_zero_of_forall_prime_exists_pow_smul (R := S) fun q hq => ?_
  let bb : y'.algebra.1.zeroHomology →ₐ[k] S := b.hom
  have hbb : ∀ v, (y.baseHom ≫ t).hom v = bb (zeroHomologyMap f v) := fun v =>
    (congrArg (fun m : y.classicalAlgebra ⟶ S => m.hom v) hb).symm
  obtain ⟨a, z, i, r, ha, hi, hr, hiloc, hrloc, -⟩ :=
    hf.exists_refinement hfin hqs hT hbasic (q.comap bb.toRingHom)
  refine ⟨bb (zeroHomologyMap f a), ha, ?_⟩
  obtain ⟨hfr, hrel⟩ := IsChartMap.congr_classes hfin hqs hT (hf.comp hr) hi
  have hfr' : ∀ v, zeroHomologyMap r (zeroHomologyMap f v) = zeroHomologyMap i v := fun v => by
    rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp, hfr]
  choose n α hα using fun c => hiloc.exists_pow_mul_eq (zeroHomologyMap r (x c))
  obtain ⟨N, β, hβ⟩ : ∃ (N : ℕ) (β : DegreeTwoClass y.algebra.1 → y.algebra.1.zeroHomology),
      ∀ c ∈ s, zeroHomologyMap i (β c) = zeroHomologyMap i a ^ N * zeroHomologyMap r (x c) :=
    ⟨s.sup n, fun c => a ^ (s.sup n - n c) * α c, fun c hc => by
      rw [map_mul, map_pow, ← hα, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup hc)]⟩
  choose e he heu using fun c => hrloc.existsUnique_class (L c)
  have he' : ∀ c, IsRelatedClass i c (e c) := fun c =>
    (hrel _ _).1 (isRelatedClass_comp_chart hfin hqs (hL c) (he c))
  have h0 : ∑ c ∈ s, zeroHomologyMap r (x c) • e c = 0 := by
    have h := isRelatedClass_sum s fun c (_ : c ∈ s) => isRelatedClass_smul' (x c) (he c)
    rw [hx] at h
    exact (hrloc.existsUnique_class 0).unique h (isRelatedClass_zero r)
  obtain ⟨M, hM⟩ := hiloc.exists_pow_smul_eq_zero (∑ c ∈ s, β c • c) (by
    have h := isRelatedClass_sum s fun c (_ : c ∈ s) => isRelatedClass_smul' (β c) (he' c)
    have h1 : ∑ c ∈ s, zeroHomologyMap i (β c) • e c =
        zeroHomologyMap i a ^ N • ∑ c ∈ s, zeroHomologyMap r (x c) • e c := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun c hc => by rw [hβ c hc, mul_smul]
    rwa [h1, h0, smul_zero] at h)
  have hM' : bb (zeroHomologyMap f a) ^ M *
      ∑ c ∈ s, bb (zeroHomologyMap f (β c)) * y.classValue t c = 0 := by
    let v : DegreeTwoClass y.algebra.1 →+ S :=
      AddMonoidHom.mk' (y.classValue t) (AffineChart.classValue_add t)
    have hv : ∀ h c, v (h • c) = bb (zeroHomologyMap f h) * y.classValue t c := fun h c =>
      (AffineChart.classValue_smul t h c).trans (congrArg (· * y.classValue t c) (hbb h))
    have h := congrArg v hM
    simp only [Finset.smul_sum, smul_smul, map_sum, map_zero, hv, map_mul, map_pow] at h
    rw [Finset.mul_sum]
    simpa only [mul_assoc] using h
  choose! l hl using fun c (hc : c ∈ s) =>
    hrloc.exists_pow_mul_eq_zero (zeroHomologyMap f (β c) - zeroHomologyMap f a ^ N * x c) (by
      rw [map_sub, map_mul, map_pow, hfr', hfr', hβ c hc, sub_self])
  obtain ⟨K, hlK⟩ : ∃ K, ∀ c ∈ s, l c ≤ K := ⟨s.sup l, fun c hc => Finset.le_sup hc⟩
  have hK : ∀ c ∈ s, bb (zeroHomologyMap f a) ^ (K + N) * bb (x c) =
      bb (zeroHomologyMap f a) ^ K * bb (zeroHomologyMap f (β c)) := fun c hc => by
    have h := congrArg bb (hl c hc)
    rw [map_mul, map_sub, map_mul, map_pow, map_pow, map_zero, mul_sub, sub_eq_zero] at h
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hlK c hc)
    simp only [pow_add]
    linear_combination -(bb (zeroHomologyMap f a) ^ D) * h
  refine ⟨M + (K + N), ?_⟩
  calc bb (zeroHomologyMap f a) ^ (M + (K + N)) * ∑ c ∈ s, bb (x c) * y.classValue t c
      = bb (zeroHomologyMap f a) ^ M *
          ∑ c ∈ s, bb (zeroHomologyMap f a) ^ (K + N) * bb (x c) * y.classValue t c := by
        rw [pow_add, mul_assoc, Finset.mul_sum]
        simp only [mul_assoc]
    _ = bb (zeroHomologyMap f a) ^ K * (bb (zeroHomologyMap f a) ^ M *
          ∑ c ∈ s, bb (zeroHomologyMap f (β c)) * y.classValue t c) := by
        rw [Finset.sum_congr rfl fun c hc => by rw [hK c hc, mul_assoc], ← Finset.mul_sum]
        ring
    _ = 0 := by rw [hM', mul_zero]

include hfin hqs hT hbasic in
/-- **Points of the singularities push forward along steps.** -/
theorem exists_singularityStep_forward ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
    (a : y.classicalAlgebra ⟶ S) (b : y'.classicalAlgebra ⟶ S) (t : y.singularityAlgebra ⟶ S)
    (h : ChartStep a b) (ht : y.baseHom ≫ t = a) :
    ∃ t', y'.baseHom ≫ t' = b ∧ SingularityStep t t' := by
  classical
  obtain ⟨f, hf, hfb⟩ := h
  subst ht
  choose L hL hLu using IsChartMap.existsUnique_relatedClass hfin hqs hT hbasic hf
  let Φ := Finsupp.linearCombination y'.algebra.1.zeroHomology L
  let bb : y'.algebra.1.zeroHomology →ₐ[k] S := b.hom
  let Ψ (x : DegreeTwoClass y.algebra.1 →₀ y'.algebra.1.zeroHomology) : S :=
    x.sum fun c h => bb h * y.classValue t c
  have hΨ : ∀ x x', Φ x = Φ x' → Ψ x = Ψ x' := fun x x' hxx => by
    have h := IsChartMap.sum_classValue_eq_zero hfin hqs hT hbasic hf t hfb
      (x.support ∪ x'.support) (fun c => x c - x' c) L hL (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero, ← Finsupp.sum_of_support_subset x Finset.subset_union_left
          (fun c h => h • L c) (fun c _ => zero_smul y'.algebra.1.zeroHomology (L c)),
          ← Finsupp.sum_of_support_subset x'
          Finset.subset_union_right (fun c h => h • L c)
          (fun c _ => zero_smul y'.algebra.1.zeroHomology (L c))]
        exact hxx)
    have hz : ∀ c ∈ x.support ∪ x'.support, bb 0 * y.classValue t c = 0 := fun c _ => by
      rw [map_zero, zero_mul]
    have h' : ∑ c ∈ x.support ∪ x'.support, (bb (x c) - bb (x' c)) * y.classValue t c = 0 :=
      (Finset.sum_congr rfl fun c _ => by rw [← map_sub]; rfl).trans h
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h'
    exact (Finsupp.sum_of_support_subset x Finset.subset_union_left
      (fun c h => bb h * y.classValue t c) hz).trans (h'.trans
      (Finsupp.sum_of_support_subset x' Finset.subset_union_right
        (fun c h => bb h * y.classValue t c) hz).symm)
  have hsurj : Function.Surjective Φ := LinearMap.range_eq_top.1 <| by
    rw [Finsupp.range_linearCombination, eq_top_iff,
      ← IsChartMap.span_relatedClass_eq_top hfin hqs hT hbasic hf, Submodule.span_le]
    rintro c' ⟨c, hc⟩
    exact Submodule.subset_span ⟨c, (hLu c c' hc).symm⟩
  obtain ⟨t', ht', hval⟩ := AffineChart.exists_point b
    (fun m => Ψ (Function.surjInv hsurj m))
    (fun m n => by
      refine (hΨ _ (Function.surjInv hsurj m + Function.surjInv hsurj n) ?_).trans
        (Finsupp.sum_add_index' (fun c => by rw [map_zero, zero_mul])
          fun c p q => by rw [map_add, add_mul])
      simp only [map_add, Function.surjInv_eq hsurj])
    (fun h m => by
      refine (hΨ _ (h • Function.surjInv hsurj m) ?_).trans ?_
      · simp only [map_smul, Function.surjInv_eq hsurj]
      · show (h • Function.surjInv hsurj m).sum (fun c h => bb h * y.classValue t c) =
          bb h * Ψ (Function.surjInv hsurj m)
        rw [Finsupp.sum_smul_index fun c => by rw [map_zero, zero_mul], Finsupp.mul_sum]
        exact Finsupp.sum_congr fun c _ => by rw [map_mul, mul_assoc])
  refine ⟨t', ht', f, hf, (congrArg (fun m : y'.classicalAlgebra ⟶ S =>
    (CommAlgCat.ofHom (zeroHomologyMap f) : y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫ m)
      ht').trans hfb, fun c c' hc => ?_⟩
  rw [hval, hLu c c' hc, hΨ _ (Finsupp.single c 1) (by
    simp [Φ, Function.surjInv_eq hsurj])]
  show (Finsupp.single c (1 : y'.algebra.1.zeroHomology)).sum
    (fun c h => bb h * y.classValue t c) = _
  rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul]), map_one, one_mul]

include hfin hqs hT in
/-- Two maps of charts under steps with the same ends relate the same classes. -/
theorem singularityStep_classValue ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
    {t : y.singularityAlgebra ⟶ S} {t' : y'.singularityAlgebra ⟶ S} (h : SingularityStep t t')
    {g : y.algebra.1 ⟶ y'.algebra.1} (hg : IsChartMap y y' g) :
    (CommAlgCat.ofHom (zeroHomologyMap g) : y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫
        y'.baseHom ≫ t' = y.baseHom ≫ t ∧
      ∀ c c', IsRelatedClass g c c' → y'.classValue t' c' = y.classValue t c := by
  obtain ⟨f, hf, hb, hc⟩ := h
  obtain ⟨hfg, hrel⟩ := IsChartMap.congr_classes hfin hqs hT hf hg
  exact ⟨hfg ▸ hb, fun c c' hcc => hc c c' ((hrel c c').2 hcc)⟩

include hfin hqs hT hbasic in
/-- A point of the singularities moves along a step to at most one point over a given point of
the classical scheme. -/
theorem singularityStep_right_unique ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
    {t : y.singularityAlgebra ⟶ S} {t₁ t₂ : y'.singularityAlgebra ⟶ S}
    (h₁ : SingularityStep t t₁) (h₂ : SingularityStep t t₂)
    (hb : y'.baseHom ≫ t₁ = y'.baseHom ≫ t₂) : t₁ = t₂ := by
  obtain ⟨f, hf, -, hc⟩ := h₁
  obtain ⟨-, hc₂⟩ := singularityStep_classValue hfin hqs hT h₂ hf
  refine AffineChart.point_ext hb fun c' => ?_
  induction (IsChartMap.span_relatedClass_eq_top hfin hqs hT hbasic hf).ge
      (Submodule.mem_top (x := c')) using Submodule.span_induction with
  | mem c' h =>
    obtain ⟨c, h⟩ := h
    rw [hc c c' h, hc₂ c c' h]
  | zero => rw [AffineChart.classValue_zero, AffineChart.classValue_zero]
  | add p q _ _ hp hq => rw [AffineChart.classValue_add, AffineChart.classValue_add, hp, hq]
  | smul h p _ hp => rw [AffineChart.classValue_smul, AffineChart.classValue_smul, hb, hp]

include hfin hqs hT hbasic in
/-- A point of the singularities comes along a step from at most one point. -/
theorem singularityStep_left_unique ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
    {t₁ t₂ : y.singularityAlgebra ⟶ S} {t' : y'.singularityAlgebra ⟶ S}
    (h₁ : SingularityStep t₁ t') (h₂ : SingularityStep t₂ t') : t₁ = t₂ := by
  obtain ⟨f, hf, hb, hc⟩ := h₁
  obtain ⟨hb₂, hc₂⟩ := singularityStep_classValue hfin hqs hT h₂ hf
  refine AffineChart.point_ext (hb.symm.trans hb₂) fun c => ?_
  obtain ⟨c', hc', -⟩ := IsChartMap.existsUnique_relatedClass hfin hqs hT hbasic hf c
  rw [← hc c c' hc', hc₂ c c' hc']

end DerivedGeometry.Prestack
