import Canon.ClassicalLanglands.JetScheme
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Rat.Defs
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Tests of the scheme of jets

Its points with values in `R` are the points of `Spec H` in `R⟦t⟧/(tᵐ)`; jets of order zero are
trivial; the jets of order `m` of the line form a space with `m` coordinates, and of order one
give back the scheme.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.JetSchemeSanity

variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H] {m : ℕ}
  {R : Type u} [CommRing R] [Algebra k R]

variable (R m) in
/-- The ring `R⟦t⟧/(tᵐ)`. -/
abbrev Truncated : Type u := PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}

theorem truncated_ext {f g : PowerSeries R}
    (h : ∀ n < m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    (Ideal.Quotient.mk _ f : Truncated m R) = Ideal.Quotient.mk _ g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, h n hn, sub_self]

theorem coeff_eq_of_truncated_eq {f g : PowerSeries R}
    (h : (Ideal.Quotient.mk _ f : Truncated m R) = Ideal.Quotient.mk _ g) {n : ℕ} (hn : n < m) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h n hn

/-- The point of `Spec H` in truncated series of a point of the scheme of jets. -/
def toTruncated (φ : JetAlgebra k H m →ₐ[k] R) : H →ₐ[k] Truncated m R :=
  AlgHom.ofLinearMap
    { toFun := fun h ↦ Ideal.Quotient.mk _ (PowerSeries.mk fun n ↦ φ (JetAlgebra.coordinate h n))
      map_add' := fun a b ↦ by
        rw [← map_add]
        exact truncated_ext fun n _ ↦ by simp [JetAlgebra.coordinate_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
        exact truncated_ext fun n _ ↦ by simp [JetAlgebra.coordinate_smul] }
    ((truncated_ext fun n hn ↦ by
        simp [JetAlgebra.coordinate_one hn, PowerSeries.coeff_one, apply_ite φ]).trans (map_one _))
    (fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← map_mul]
      exact truncated_ext fun n hn ↦ by
        simp [JetAlgebra.coordinate_mul a b hn, PowerSeries.coeff_mul])

theorem toTruncated_apply (φ : JetAlgebra k H m →ₐ[k] R) (h : H) :
    toTruncated φ h =
      Ideal.Quotient.mk _ (PowerSeries.mk fun n ↦ φ (JetAlgebra.coordinate h n)) :=
  rfl

/-- The value of the `n`-th coefficient of a truncated series, for `n < m`. -/
def truncatedCoeff (n : Fin m) : Truncated m R →+ R :=
  QuotientAddGroup.lift _ (PowerSeries.coeff (R := R) n.1).toAddMonoidHom fun f hf ↦ by
    change f ∈ Ideal.span _ at hf
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hf
    exact hf n n.2

theorem truncatedCoeff_mk (n : Fin m) (f : PowerSeries R) :
    truncatedCoeff n (Ideal.Quotient.mk _ f : Truncated m R) = PowerSeries.coeff n.1 f :=
  rfl

/-- The point of the scheme of jets of a point of `Spec H` in truncated series. -/
def ofTruncated (ψ : H →ₐ[k] Truncated m R) : JetAlgebra k H m →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun p : H × Fin m ↦ truncatedCoeff p.2 (ψ p.1))
    (by
      intro p hp
      refine Submodule.span_induction (p := fun p _ ↦
        MvPolynomial.aeval (fun p : H × Fin m ↦ truncatedCoeff p.2 (ψ p.1)) p = 0) ?_ (map_zero _)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
      rintro _ ⟨n, hn, h⟩
      have hs : ∀ (h : H) (i : ℕ) (_ : i < m),
          MvPolynomial.aeval (fun p : H × Fin m ↦ truncatedCoeff p.2 (ψ p.1))
            (jetSymbol k H m h i) = PowerSeries.coeff i (Quotient.out (ψ h)) := by
        intro h i hi
        rw [jetSymbol, dif_pos hi, MvPolynomial.aeval_X]
        conv_lhs => rw [← Quotient.out_eq (ψ h)]
        rfl
      have hout : ∀ x : Truncated m R, (Ideal.Quotient.mk _ (Quotient.out x) : Truncated m R) = x :=
        fun x ↦ Quotient.out_eq _
      rcases h with ⟨a, b, rfl⟩ | ⟨c, a, rfl⟩ | rfl | ⟨a, b, rfl⟩
      · rw [map_sub, map_add, hs _ _ hn, hs _ _ hn, hs _ _ hn, ← map_add, sub_eq_zero]
        refine coeff_eq_of_truncated_eq ?_ hn
        rw [map_add, map_add, hout, hout, hout]
      · rw [map_sub, map_mul, hs _ _ hn, hs _ _ hn, MvPolynomial.aeval_C, sub_eq_zero,
          ← Algebra.smul_def, ← LinearMap.map_smul_of_tower]
        refine coeff_eq_of_truncated_eq ?_ hn
        rw [hout, map_smul]
        exact ((map_smul (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}))
          c _).trans (congrArg (c • ·) (hout _))).symm
      · rw [map_sub, hs _ _ hn, sub_eq_zero]
        have : PowerSeries.coeff n (Quotient.out (ψ 1)) = PowerSeries.coeff n (1 : PowerSeries R) :=
          coeff_eq_of_truncated_eq (by rw [hout, map_one, map_one]) hn
        rw [this, PowerSeries.coeff_one]
        split <;> simp
      · rw [map_sub, map_sum, hs _ _ hn, sub_eq_zero]
        have : PowerSeries.coeff n (Quotient.out (ψ (a * b))) =
            PowerSeries.coeff n (Quotient.out (ψ a) * Quotient.out (ψ b)) :=
          coeff_eq_of_truncated_eq (by rw [map_mul, map_mul, hout, hout, hout]) hn
        rw [this, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        rw [map_mul, hs _ _ (by omega), hs _ _ (by omega)])

theorem ofTruncated_coordinate (ψ : H →ₐ[k] Truncated m R) (h : H) {n : ℕ} (hn : n < m) :
    ofTruncated ψ (JetAlgebra.coordinate h n) = truncatedCoeff ⟨n, hn⟩ (ψ h) := by
  change MvPolynomial.aeval (fun p : H × Fin m ↦ truncatedCoeff p.2 (ψ p.1))
    (jetSymbol k H m h n) = _
  rw [jetSymbol, dif_pos hn, MvPolynomial.aeval_X]

variable (k H m R) in
/-- The points of the scheme of jets in `R` are the points of `Spec H` in `R⟦t⟧/(tᵐ)`. -/
def pointsEquiv : (JetAlgebra k H m →ₐ[k] R) ≃ (H →ₐ[k] Truncated m R) where
  toFun := toTruncated
  invFun := ofTruncated
  left_inv φ := by
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun p ↦ ?_)
    rcases p with ⟨h, n⟩
    have e : (Ideal.Quotient.mkₐ k (Ideal.span (jetRelations k H m))) (MvPolynomial.X (h, n)) =
        JetAlgebra.coordinate h n.1 := by
      rw [JetAlgebra.coordinate, jetSymbol, dif_pos n.2]
      rfl
    simp only [AlgHom.comp_apply, e]
    rw [ofTruncated_coordinate _ h n.2, toTruncated_apply, truncatedCoeff_mk, PowerSeries.coeff_mk]
  right_inv ψ := by
    refine AlgHom.ext fun h ↦ ?_
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (ψ h)
    rw [toTruncated_apply, ← hf]
    refine truncated_ext fun n hn ↦ ?_
    rw [PowerSeries.coeff_mk, ofTruncated_coordinate _ h hn, ← hf, truncatedCoeff_mk]

/-- The universal jet identifies morphisms to the scheme of jets over `k` with such points. -/
theorem exists_jetScheme_point (φ : JetAlgebra k H m →ₐ[k] R) :
    ∃ g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶ affineJetScheme k H m,
      g.left = Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact φ.commutes c), rfl⟩

/-- Jets of order zero are trivial. -/
theorem subsingleton_jets_zero : Subsingleton (JetAlgebra k H 0 →ₐ[k] R) := by
  refine ⟨fun φ ψ ↦ Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun p ↦ p.2.elim0)⟩

/-- The jets of order `m` of the affine line are `m` coefficients. -/
theorem nonempty_line_jets_equiv :
    Nonempty ((JetAlgebra k (Polynomial k) m →ₐ[k] R) ≃ (Fin m → R)) := by
  refine ⟨(pointsEquiv k (Polynomial k) m R).trans ?_⟩
  refine
    { toFun := fun ψ n ↦ truncatedCoeff n (ψ Polynomial.X)
      invFun := fun v ↦ Polynomial.aeval (R := k)
        (Ideal.Quotient.mk _ (PowerSeries.mk fun n ↦ if hn : n < m then v ⟨n, hn⟩ else 0))
      left_inv := fun ψ ↦ ?_
      right_inv := fun v ↦ funext fun n ↦ ?_ }
  · refine Polynomial.algHom_ext ?_
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (ψ Polynomial.X)
    rw [Polynomial.aeval_X, ← hf]
    refine truncated_ext fun n hn ↦ ?_
    dsimp only
    rw [PowerSeries.coeff_mk, dif_pos hn, ← hf, truncatedCoeff_mk]
  · dsimp only
    rw [Polynomial.aeval_X, truncatedCoeff_mk, PowerSeries.coeff_mk, dif_pos n.2]

/-- The scheme of jets of a point is a point. -/
theorem subsingleton_jetScheme_trivial :
    Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ affineJetScheme ℚ ℚ 1) := by
  refine ⟨fun g g' ↦ ?_⟩
  apply Over.OverMorphism.ext
  obtain ⟨θ, hθ⟩ := Spec.map_surjective g.left
  obtain ⟨θ', hθ'⟩ := Spec.map_surjective g'.left
  have hg := Over.w g
  have hg' := Over.w g'
  rw [← hθ, ← hθ']
  congr 1
  rw [← hθ] at hg
  rw [← hθ'] at hg'
  change Spec.map θ ≫ Spec.map _ = 𝟙 _ at hg
  change Spec.map θ' ≫ Spec.map _ = 𝟙 _ at hg'
  rw [← Spec.map_comp, ← Spec.map_id] at hg hg'
  have hc : ∀ c : ℚ, θ.hom (algebraMap ℚ (JetAlgebra ℚ ℚ 1) c) = c :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hg))
  have hc' : ∀ c : ℚ, θ'.hom (algebraMap ℚ (JetAlgebra ℚ ℚ 1) c) = c :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hg'))
  let φ : JetAlgebra ℚ ℚ 1 →ₐ[ℚ] ℚ := { θ.hom with commutes' := hc }
  let φ' : JetAlgebra ℚ ℚ 1 →ₐ[ℚ] ℚ := { θ'.hom with commutes' := hc' }
  have h : φ = φ' := (pointsEquiv ℚ ℚ 1 ℚ).injective (Subsingleton.elim _ _)
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦ AlgHom.congr_fun h x)

/-- The jets of order one of the line have more than one rational point. -/
theorem not_subsingleton_line_jetScheme_one :
    ¬ Subsingleton
      (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ affineJetScheme ℚ (Polynomial ℚ) 1) := by
  intro hs
  obtain ⟨e⟩ := nonempty_line_jets_equiv (k := ℚ) (m := 1) (R := ℚ)
  have key : ∀ φ : JetAlgebra ℚ (Polynomial ℚ) 1 →ₐ[ℚ] ℚ,
      ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ affineJetScheme ℚ (Polynomial ℚ) 1,
        g.left = Spec.map (CommRingCat.ofHom φ.toRingHom) := fun φ ↦
    ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext c
      exact φ.commutes c), rfl⟩
  obtain ⟨g, hg⟩ := key (e.symm fun _ ↦ 0)
  obtain ⟨g', hg'⟩ := key (e.symm fun _ ↦ 1)
  have h : Spec.map _ = Spec.map _ := hg.symm.trans ((congrArg _ (hs.elim g g')).trans hg')
  have h' : e.symm (fun _ ↦ 0) = e.symm fun _ ↦ 1 := AlgHom.ext fun x ↦
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x
  exact zero_ne_one (congrFun (e.symm.injective h') 0)

end AlgebraicGeometry.JetSchemeSanity

end
