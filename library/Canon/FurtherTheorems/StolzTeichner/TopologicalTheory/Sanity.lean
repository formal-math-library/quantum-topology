/-
Tests for topological field theories of dimension 0|1.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Homogeneous
import Canon.Lemmas.FurtherTheorems.StolzTeichner.TangentValues
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Topological
import Canon.Lemmas.Supergeometry.Calculus
import Canon.Lemmas.Supergeometry.PlaneForms
import Canon.FurtherTheorems.StolzTeichner.Sanity
import Canon.FurtherTheorems.StolzTeichner.TopologicalTheory
import Canon.Supergeometry.Concordance.Sanity

/-!
# Tests for `FurtherTheorems.StolzTeichner.TopologicalTheory`

The diffeomorphisms of the odd line are the dilations and translations, so that a Euclidean theory
which respects dilations respects all diffeomorphisms.  A theory of degree `n` is topological
exactly when its form has degree `n`: constants in degree `0`, the theory of `dt` in degree `1`,
nothing in negative degrees.  The theory of `dx ∧ dy` is Euclidean of degree `0` and not
topological, and in degree `3` the theory of `dt` is not.  Sums, tensor products and pull-backs of
topological theories are topological.

Concordance of topological theories is an equivalence relation, the same as concordance of Euclidean
theories and as concordance through the two half cylinders beyond `±1`.  It means that the forms are
cohomologous: so `dt` and `0` are concordant on the line, and two different constants are not.
-/

noncomputable section

open CategoryTheory Supermanifold Supermanifold.EuclideanFieldTheory
open SuperCommAlgebra (OddIsometry ThetaPair)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

namespace FurtherTheorems.StolzTeichner.TopologicalSanity

open Supermanifold.TheorySanity

/-! ### Diffeomorphisms of the odd line -/

/-- An endomorphism of `A[θ]` that fixes `A` is determined by the image `η + θ a` of `θ`. -/
theorem apply_eq_of_fixes {A : SuperCommAlgebra.{u}}
    (φ : SuperCommAlgebra.Hom A.adjoinOdd A.adjoinOdd)
    (hφ : ∀ b, φ (ThetaPair.mk b 0) = ThetaPair.mk b 0) (b c : A) :
    φ (ThetaPair.mk b c) = ThetaPair.mk
      (b + ThetaPair.const (φ (ThetaPair.mk 0 1)) * c)
      (ThetaPair.coeff (φ (ThetaPair.mk 0 1)) * c) := by
  have e : (ThetaPair.mk b c : A.adjoinOdd) =
      ThetaPair.mk b 0 + ThetaPair.mk 0 1 * ThetaPair.mk c 0 := by
    refine ThetaPair.ext ?_ ?_
    · change b = b + 0 * c
      simp
    · change c = 0 + (1 * c + A.parity 0 * 0)
      simp
  refine (congrArg φ e).trans ((map_add φ.toAlgHom _ _).trans ?_)
  refine (congrArg₂ (· + ·) (hφ b) ((map_mul φ.toAlgHom (ThetaPair.mk 0 1 : A.adjoinOdd) _).trans
    (congrArg (φ (ThetaPair.mk 0 1) * ·) (hφ c)))).trans (ThetaPair.ext rfl ?_)
  change 0 + (ThetaPair.coeff (φ (ThetaPair.mk 0 1)) * c + A.parity _ * 0) = _
  simp

/-- **Every diffeomorphism of the odd line over `A` is a translation and a dilation.** -/
theorem exists_eq_dilation_substitute {A : SuperCommAlgebra.{u}}
    (φ ψ : SuperCommAlgebra.Hom A.adjoinOdd A.adjoinOdd)
    (hφ : ∀ b, φ (ThetaPair.mk b 0) = ThetaPair.mk b 0) (hψφ : ∀ x, ψ (φ x) = x)
    (hφψ : ∀ x, φ (ψ x) = x) :
    ∃ (a : Aˣ) (ha : A.parity a = a) (g : OddIsometry A), g.sign = 1 ∧
      ∀ x, φ x = dilation (a : A) ha (g.substitute x) := by
  have hψ : ∀ b, ψ (ThetaPair.mk b 0) = ThetaPair.mk b 0 := fun b =>
    (congrArg ψ (hφ b)).symm.trans (hψφ _)
  have hp := φ.map_parity (ThetaPair.mk 0 1)
  have hθ : A.adjoinOdd.parity (ThetaPair.mk 0 1) = -(ThetaPair.mk 0 1 : A.adjoinOdd) :=
    ThetaPair.ext (by change A.parity 0 = -0; simp) (by change -A.parity 1 = -1; simp)
  rw [hθ] at hp
  have hp' := (map_neg φ.toAlgHom (ThetaPair.mk 0 1 : A.adjoinOdd)).symm.trans hp
  have h0 : A.parity (ThetaPair.const (φ (ThetaPair.mk 0 1))) =
      -ThetaPair.const (φ (ThetaPair.mk 0 1)) := (congrArg ThetaPair.const hp').symm
  have h1 : A.parity (ThetaPair.coeff (φ (ThetaPair.mk 0 1))) =
      ThetaPair.coeff (φ (ThetaPair.mk 0 1)) :=
    (neg_injective (congrArg ThetaPair.coeff hp')).symm
  have e : ThetaPair.coeff (φ (ThetaPair.mk 0 1)) *
      ThetaPair.coeff (ψ (ThetaPair.mk 0 1)) = 1 :=
    (congrArg ThetaPair.coeff (apply_eq_of_fixes φ hφ _ _)).symm.trans
      (congrArg ThetaPair.coeff (hφψ (ThetaPair.mk 0 1)))
  have e' : ThetaPair.coeff (ψ (ThetaPair.mk 0 1)) *
      ThetaPair.coeff (φ (ThetaPair.mk 0 1)) = 1 :=
    (congrArg ThetaPair.coeff (apply_eq_of_fixes ψ hψ _ _)).symm.trans
      (congrArg ThetaPair.coeff (hψφ (ThetaPair.mk 0 1)))
  refine ⟨⟨_, _, e, e'⟩, h1, OddIsometry.ofParts 1 _ (map_one _) (one_mul 1) h0, rfl, fun x => ?_⟩
  refine (apply_eq_of_fixes φ hφ x.1 x.2).trans (ThetaPair.ext rfl ?_)
  exact congrArg (_ * ·) (one_mul _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S T : Supermanifold.{u}} {m n : ℤ}

/-- The dilation by the sign of a reflection is the composite with the reflection. -/
theorem dilate_sign (P : OddPath I X S) (g : OddIsometry (S.functions ⊤)) (hg : g.translation = 0) :
    dilate P g.sign g.parity_sign = P.reparam g := by
  refine OddPath.ext_pullback rfl (heq_of_eq (funext fun V => AlgHom.ext fun f => ?_))
  refine ThetaPair.ext ?_ rfl
  change _ = _ + S.restrict le_top g.translation * _
  rw [hg]
  exact ((congrArg (_ + ·) ((congrArg (· * _) (map_zero (S.restrict _).toAlgHom)).trans
    (zero_mul _))).trans (add_zero _)).symm

/-- Dilations compose by multiplying the factors. -/
theorem dilate_dilate (P : OddPath I X S) {a b : S.functions ⊤} (ha : (S.functions ⊤).parity a = a)
    (hb : (S.functions ⊤).parity b = b) :
    dilate (dilate P a ha) b hb = dilate P (b * a) (by rw [map_mul, ha, hb]) := by
  refine OddPath.ext_pullback rfl (heq_of_eq (funext fun V => AlgHom.ext fun f => ?_))
  refine ThetaPair.ext rfl ?_
  change S.restrict le_top b * (S.restrict le_top a * _) = (S.restrict _).toAlgHom (b * a) * _
  rw [map_mul]
  exact (mul_assoc _ _ _).symm

/-! ### Topological theories -/

/-- **The values do not depend on the Euclidean structure**, up to the twist: if the members of two
frames of two bordisms with one map to `X` differ by dilations, the values in them differ by the
`n`-th power of the product of the factors. -/
theorem coeff_dilate (Φ : TopologicalTheory n I X) {B B' : EuclideanBordism I X S} {k : ℕ}
    (φ : B.Frame T k) (φ' : B'.Frame T k) (a : Fin k → (T.functions ⊤)ˣ)
    (ha : ∀ i, (T.functions ⊤).parity (a i : T.functions ⊤) = a i)
    (h : ∀ i, B'.path φ' i = dilate (B.path φ i) (a i) (ha i)) :
    (Φ.valueSection B').coeff φ' =
      (List.ofFn fun i => ((a i ^ n : (T.functions ⊤)ˣ) : T.functions ⊤)).prod *
        (Φ.valueSection B).coeff φ := by
  rw [coeff_eq_prod (P := B'.path φ') _ φ' fun _ => rfl,
    coeff_eq_prod (P := B.path φ) _ φ fun _ => rfl,
    ← SuperCommAlgebra.prod_ofFn_mul_of_commute _ _ fun i z =>
      Commute.units_zpow_left ((T.functions ⊤).even_comm _ z (ha i)) n]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    (congrArg Φ.onPath (h i)).trans (Φ.value_dilate T (B.path φ i) (a i) (ha i))))

/-- Sums, tensor products and pull-backs of topological theories are topological. -/
theorem exists_sum_tensorProduct_pullback (Φ Φ' : TopologicalTheory m I X)
    (Ψ : TopologicalTheory n I X) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯) :
    (∃ Θ : TopologicalTheory m I X, Θ.toEuclideanFieldTheory =
        sum Φ.toEuclideanFieldTheory Φ'.toEuclideanFieldTheory) ∧
      (∃ Θ : TopologicalTheory (m + n) I X, Θ.toEuclideanFieldTheory =
        tensorProduct Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory) ∧
      ∃ Θ : TopologicalTheory m J Y, Θ.toEuclideanFieldTheory = Φ.pullback g := by
  refine ⟨⟨⟨sum Φ.toEuclideanFieldTheory Φ'.toEuclideanFieldTheory, fun S P a ha => ?_⟩, rfl⟩,
    ⟨⟨tensorProduct Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory, fun S P a ha => ?_⟩, rfl⟩,
    ⟨⟨Φ.pullback g, fun S P a ha => ?_⟩, rfl⟩⟩
  · rw [Sanity.sum_onPath, Sanity.sum_onPath, Φ.value_dilate, Φ'.value_dilate, mul_add]
  · have h : Commute ((a ^ n : (S.functions ⊤)ˣ) : S.functions ⊤) (Φ.onPath P) :=
      Commute.units_zpow_left ((S.functions ⊤).even_comm _ _ ha) n
    rw [Sanity.tensorProduct_onPath, Sanity.tensorProduct_onPath, Φ.value_dilate, Ψ.value_dilate,
      zpow_add, Units.val_mul, mul_assoc, mul_assoc, h.left_comm]
  · exact Φ.value_dilate S (P.push g) a ha

section Forms

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]

/-- **A theory of degree `n` is topological if and only if its form has degree `n`.** -/
theorem exists_topologicalTheory_iff (Φ : EuclideanFieldTheory n I X) :
    (∃ Θ : TopologicalTheory n I X, Θ.toEuclideanFieldTheory = Φ) ↔
      ∀ q : ℕ, (q : ℤ) ≠ n → Φ.closedForm.1 q = 0 := by
  refine ⟨?_, fun h => exists_topologicalTheory Φ fun q hq => Subtype.ext (Subtype.ext (h q hq))⟩
  rintro ⟨Θ, rfl⟩ q hq
  exact congrArg (fun α => α.1.1) (closedPart_eq_zero_of_topological Θ q hq)

/-- **Closed forms of degree `k` are topological theories of degree `k`.** -/
theorem exists_closedForm_eq {k : ℕ} (α : LinearMap.ker (Manifold.extDerivLinear I X k)) :
    ∃ Θ : TopologicalTheory k I X, Θ.closedForm.1 = Pi.single k α.1.1 := by
  obtain ⟨Φ, hΦ⟩ := exists_closedForm_eq_single (n := k) (by simp) α
  obtain ⟨Θ, rfl⟩ := (exists_topologicalTheory_iff Φ).2 fun q hq => by
    rw [hΦ, Pi.single_eq_of_ne (by exact_mod_cast hq)]
  exact ⟨Θ, hΦ⟩

/-- In negative degree the only topological theory vanishes on connected families. -/
theorem onPath_eq_zero_of_neg (hn : n < 0) (Θ : TopologicalTheory n I X) (P : OddPath I X S) :
    Θ.onPath P = 0 := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  have h0 : Θ.onPath U.eval = 0 := U.forms.injective (Subtype.ext (by
    rw [← closedForm_eq_forms U, map_zero]
    exact funext fun q => (exists_topologicalTheory_iff _).1 ⟨Θ, rfl⟩ q (by omega)))
  exact (value_single_of_universal U _ P).trans
    ((congrArg _ h0).trans (map_zero (U.classify P).onGlobal.toAlgHom))

end Forms

/-- The theory of `dt` on the line is topological of degree `1`: it multiplies by `a` under the
dilation by `a`. -/
theorem exists_topologicalTheory_line : ∃ Θ : TopologicalTheory 1 𝓘(ℝ) ℝ,
    Θ.toEuclideanFieldTheory = differentialTheory lineCoord :=
  ⟨⟨differentialTheory lineCoord, fun _ P a ha => (differentialTheory_onPath _ _).trans
    ((dilate_onGlobal P a ha _).2.trans (congrArg₂ (· * ·) (congrArg Units.val (zpow_one a)).symm
      (differentialTheory_onPath _ P).symm))⟩, rfl⟩

/-- **A Euclidean theory need not be topological**: the theory of `dx ∧ dy` on the plane has degree
`0`, and a dilation by `a` multiplies its values by `a ^ 2`. -/
theorem not_topological_areaTheory : ¬∃ Θ : TopologicalTheory 0 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
    Θ.toEuclideanFieldTheory = areaTheory (planeCoord (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun h => by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
  have h1 := forms_dx_mul_dy U
  rw [← areaTheory_onPath, ← closedForm_eq_forms U,
    (exists_topologicalTheory_iff _).1 h 2 (by norm_num)] at h1
  exact zero_ne_one h1

/-- Euclidean theories of degree `1` and of degree `3` are the same, topological ones are not: in
degree `3` the theory of `dt` is not topological. -/
theorem not_topological_degree_three : ¬∃ Θ : TopologicalTheory (1 + 2) 𝓘(ℝ) ℝ,
    Θ.toEuclideanFieldTheory = shiftDegree (differentialTheory lineCoord) := by
  rintro ⟨Θ, h⟩
  let a : (oddPoint.functions ⊤)ˣ :=
    Units.map (algebraMap ℝ (oddPoint.functions ⊤)).toMonoidHom (Units.mk0 2 two_ne_zero)
  have ha : (oddPoint.functions ⊤).parity a = a := AlgEquiv.commutes _ _
  have hΘ (P : OddPath 𝓘(ℝ) ℝ oddPoint) : Θ.onPath P = (P.onGlobal lineCoord).coeff :=
    (congrArg (fun Φ => Φ.onPath P) h).trans
      ((shiftDegree_onPath _ P).trans (differentialTheory_onPath _ P))
  have e : ((a ^ (1 + 2 : ℤ) : (oddPoint.functions ⊤)ˣ) : oddPoint.functions ⊤) =
      algebraMap ℝ _ ((2 : ℝ) ^ (1 + 2 : ℤ)) := by
    rw [← map_zpow]
    exact congrArg (algebraMap ℝ (oddPoint.functions ⊤)) (Units.val_zpow_eq_zpow_val _ _)
  have h0 : ((OddPath.tangent 0).onGlobal lineCoord).coeff = oddCoord ⊤ := coeff_onGlobal_tangent 0
  have h1 : (a : oddPoint.functions ⊤) * oddCoord ⊤ =
      ((a ^ (1 + 2 : ℤ) : (oddPoint.functions ⊤)ˣ) : oddPoint.functions ⊤) * oddCoord ⊤ :=
    (congrArg (_ * ·) h0).symm.trans ((dilate_onGlobal _ _ ha lineCoord).2.symm.trans
      ((hΘ _).symm.trans ((Θ.value_dilate _ (OddPath.tangent 0) a ha).trans
        (congrArg (_ * ·) ((hΘ _).trans h0)))))
  rw [e, ← Algebra.smul_def] at h1
  exact absurd (smul_oddCoord_injective ((Algebra.smul_def _ _).trans h1)) (by norm_num)

/-! ### Concordance -/

section Concordance

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]

/-- **Topological theories are concordant if and only if they are so as Euclidean theories**: a
concordance can be made topological. -/
theorem isConcordant_iff (Φ Ψ : TopologicalTheory n I X) :
    TopologicalTheory.IsConcordant Φ Ψ ↔
      EuclideanFieldTheory.IsConcordant Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory := by
  refine ⟨fun ⟨Θ, h⟩ => ⟨Θ.toEuclideanFieldTheory, h⟩, fun h => ?_⟩
  have hform (Ξ : TopologicalTheory n I X) := (exists_topologicalTheory_iff _).1 ⟨Ξ, rfl⟩
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨Θ, hΘ, h0, h1⟩ := exists_homogeneous_concordance (k := k) (by simp)
      (fun q hq => hform Φ q (by exact_mod_cast hq))
      (fun q hq => hform Ψ q (by exact_mod_cast hq)) h
    obtain ⟨Θ', rfl⟩ := (exists_topologicalTheory_iff Θ).2 fun q hq => hΘ q (by exact_mod_cast hq)
    exact ⟨Θ', h0, h1⟩
  · obtain ⟨Z, hZ⟩ := closedForm_surjective (0 : closedFormsOfParity (I.prod 𝓘(ℝ)) (X × ℝ) n)
    obtain ⟨Θ, rfl⟩ := (exists_topologicalTheory_iff Z).2 fun q _ => by
      rw [hZ]
      rfl
    have e (t : ℝ) (Ξ : TopologicalTheory n I X) :
        Nonempty (Θ.pullback (slice I X t) ≅ Ξ.toEuclideanFieldTheory) := by
      refine nonempty_iso_iff.2 (Subtype.ext (funext fun q => ?_))
      rw [closedForm_pullback, hZ, hform Ξ q (by omega)]
      exact Manifold.pullback_zero _
    exact ⟨Θ, e 0 Φ, e 1 Ψ⟩

open ConcordanceSanity (bandIncl bandProj earlyTimes lateTimes) in
/-- **The survey's definition**: a topological theory over the cylinder restricts on the two half
cylinders beyond `±1` to the pull-backs of the two theories.  It is the same relation. -/
theorem isConcordant_iff_halfCylinders (Φ Ψ : TopologicalTheory n I X) :
    TopologicalTheory.IsConcordant Φ Ψ ↔ ∃ Θ : TopologicalTheory n (I.prod 𝓘(ℝ)) (X × ℝ),
      Nonempty (Θ.pullback (bandIncl earlyTimes) ≅ Φ.pullback (bandProj earlyTimes)) ∧
        Nonempty (Θ.pullback (bandIncl lateTimes) ≅ Ψ.pullback (bandProj lateTimes)) := by
  refine ⟨fun ⟨Θ, ⟨e₀⟩, ⟨e₁⟩⟩ => ?_, fun ⟨Θ, h⟩ => (isConcordant_iff Φ Ψ).2
    (ConcordanceSanity.isConcordant_iff_halfCylinders.2 ⟨_, h⟩)⟩
  have hτ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t + 1) / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  let r : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
    ⟨fun p => (p.1, Real.smoothTransition ((p.2 + 1) / 2)),
      contMDiff_fst.prodMk (hτ.contMDiff.comp contMDiff_snd)⟩
  have h₀ : r.comp (bandIncl earlyTimes) = (slice I X 0).comp (bandProj earlyTimes) :=
    ContMDiffMap.ext fun p => Prod.ext rfl (Real.smoothTransition.zero_of_nonpos (by
      show (p.2.1 + 1) / 2 ≤ 0
      linarith [show p.2.1 < -1 from p.2.2]))
  have h₁ : r.comp (bandIncl lateTimes) = (slice I X 1).comp (bandProj lateTimes) :=
    ContMDiffMap.ext fun p => Prod.ext rfl (Real.smoothTransition.one_of_one_le (by
      show 1 ≤ (p.2.1 + 1) / 2
      linarith [show 1 < p.2.1 from p.2.2]))
  obtain ⟨-, -, Θ', hΘ⟩ := exists_sum_tensorProduct_pullback Θ Θ Θ r
  refine ⟨Θ', ?_⟩
  rw [hΘ]
  exact ⟨⟨eqToIso (congrArg Θ.pullback h₀) ≪≫ (pullbackFunctor (bandProj earlyTimes)).mapIso e₀⟩,
    ⟨eqToIso (congrArg Θ.pullback h₁) ≪≫ (pullbackFunctor (bandProj lateTimes)).mapIso e₁⟩⟩

/-- Concordance of topological theories is an equivalence relation. -/
theorem equivalence_isConcordant :
    Equivalence (TopologicalTheory.IsConcordant (n := n) (I := I) (X := X)) where
  refl Φ := (isConcordant_iff Φ Φ).2 (concordance_equivalence.refl _)
  symm h := (isConcordant_iff _ _).2 (concordance_equivalence.symm ((isConcordant_iff _ _).1 h))
  trans h h' := (isConcordant_iff _ _).2
    (concordance_equivalence.trans ((isConcordant_iff _ _).1 h) ((isConcordant_iff _ _).1 h'))

/-- **Topological theories of degree `k` are concordant if and only if their forms are
cohomologous.** -/
theorem isConcordant_iff_exact {k : ℕ} (Φ Ψ : TopologicalTheory k I X) :
    TopologicalTheory.IsConcordant Φ Ψ ↔
      Ψ.closedForm.1 k - Φ.closedForm.1 k ∈ Manifold.exactForms I X k := by
  have hform (Ξ : TopologicalTheory k I X) := (exists_topologicalTheory_iff _).1 ⟨Ξ, rfl⟩
  rw [isConcordant_iff, EuclideanFieldTheory.isConcordant_iff]
  refine ⟨fun h => h k (by simp), fun h q _ => ?_⟩
  by_cases hq : q = k
  · subst hq
    exact h
  · have hq' : (q : ℤ) ≠ k := by exact_mod_cast hq
    rw [hform Φ q hq', hform Ψ q hq', sub_zero]
    exact zero_mem _

/-- Constant theories with different constants are topological of degree `0` and not concordant. -/
theorem exists_not_isConcordant [Nonempty X] {c d : ℝ} (h : c ≠ d) :
    ∃ Φ Ψ : TopologicalTheory 0 I X, Φ.toEuclideanFieldTheory = constTheory (by decide) c ∧
      Ψ.toEuclideanFieldTheory = constTheory (by decide) d ∧
        ¬TopologicalTheory.IsConcordant Φ Ψ := by
  have hc (r : ℝ) : ∃ Φ : TopologicalTheory 0 I X,
      Φ.toEuclideanFieldTheory = constTheory (by decide) r :=
    ⟨⟨constTheory (by decide) r, fun _ P a _ => by
      rw [zpow_zero, Units.val_one, one_mul]
      exact (constTheory_onPath _ r _).trans (constTheory_onPath _ r P).symm⟩, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hc c
  obtain ⟨Ψ, hΨ⟩ := hc d
  refine ⟨Φ, Ψ, hΦ, hΨ, fun h' => h ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  have hv (r : ℝ) : (constTheory (by decide) r : EuclideanFieldTheory 0 I X).closedForm.1 0 x ![] =
      r := by
    rw [closedForm_eq_forms U, constTheory_onPath, Algebra.algebraMap_eq_smul_one, map_smul]
    change r * (U.forms 1).1 0 x ![] = r
    rw [U.forms_one.1]
    exact mul_one r
  have h0 := congrArg (fun ξ : (x : X) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ => ξ x ![])
    ((Submodule.mem_bot ℝ).1 ((isConcordant_iff_exact (k := 0) Φ Ψ).1 h'))
  change Ψ.closedForm.1 0 x ![] - Φ.closedForm.1 0 x ![] = 0 at h0
  rw [hΦ, hΨ, hv, hv] at h0
  exact (sub_eq_zero.1 h0).symm

end Concordance

/-- On the line the theories of the forms `0` and `dt` are concordant as topological theories, and
not isomorphic. -/
theorem exists_isConcordant_not_iso : ∃ Φ Ψ : TopologicalTheory 1 𝓘(ℝ) ℝ,
    TopologicalTheory.IsConcordant Φ Ψ ∧
      ¬Nonempty (Φ.toEuclideanFieldTheory ≅ Ψ.toEuclideanFieldTheory) := by
  let t : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ := lineCoord
  have ht : Manifold.IsSmoothForm 𝓘(ℝ) (zeroForm t) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 t.contMDiff
  obtain ⟨Φ, hΦ⟩ := exists_closedForm_eq (k := 1)
    (0 : LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ) ℝ 1))
  obtain ⟨Ψ, hΨ⟩ := exists_closedForm_eq (k := 1)
    (⟨⟨Manifold.extDeriv 𝓘(ℝ) (zeroForm t), ht.extDeriv⟩,
      LinearMap.mem_ker.2 (Manifold.extDeriv_extDeriv ht)⟩ :
        LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ) ℝ 1))
  refine ⟨Φ, Ψ, (isConcordant_iff_exact (k := 1) Φ Ψ).2 ?_, fun h => ?_⟩
  · rw [hΦ, hΨ, Pi.single_eq_same, Pi.single_eq_same]
    exact ⟨⟨zeroForm t, ht⟩, (sub_zero _).symm⟩
  · have h1 := congrArg (fun ξ : closedFormsOfParity 𝓘(ℝ) ℝ 1 => ξ.1 1 0 ![(1 : ℝ)])
      (nonempty_iso_iff.1 h)
    simp only [hΦ, hΨ, Pi.single_eq_same] at h1
    have h2 := Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ)) (fun s : ℝ => s) 0
      mdifferentiableAt_id (1 : ℝ)
    have h3 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s) 0 (1 : ℝ) = (1 : ℝ) := by
      rw [show (fun s : ℝ => s) = id from rfl, mfderiv_id]
      rfl
    exact zero_ne_one (α := ℝ) (h1.trans (h2.trans h3))

end FurtherTheorems.StolzTeichner.TopologicalSanity

end
