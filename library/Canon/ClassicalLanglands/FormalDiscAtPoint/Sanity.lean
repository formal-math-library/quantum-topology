import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.ClassicalLanglands.FormalDiscAtPoint.Witnesses.Completion
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.FurtherNotions.LoopTests.PuncturedCurve
import Canon.Lemmas.FurtherNotions.StableMap.LineCharts
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Tests for the formal disc at a rational point

The affine line with its points `a` and the coordinate `X - a`: this is a uniformiser, its square,
`1` and `0` are none, and the disc map is substitution of `a + t` for the coordinate. The disc sends
its closed point to `x`, it is the only map through the local ring at `x` under which `t` is its
parameter, and the relative disc lies over the parameters. Its ring `R⟦t⟧` is the completion along
`t` of `𝒪 ⊗ R`, for `𝒪` the local ring at `x`, and `k((t))` is the fraction field of the completed
local ring. What is removed from `X × S` is the graph of the constant map to `x`, and the complement
is affine for a smooth projective curve and affine parameters. For the projective line and `x = ∞`
it is the affine line times `S`, and for the affine line and `S = Spec R` the locus in `Spec R[X]`
where `X - a` is invertible.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped PowerSeries TensorProduct

namespace AlgebraicGeometry.FormalDiscAtPointTests

section AffineLine

variable (k : Type u) [Field k] (a : k)

/-- The affine line over `k`. -/
def line : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Y := Spec (CommRingCat.of (Polynomial k)))
    (Spec.map (CommRingCat.ofHom Polynomial.C))

/-- The point `a` of the affine line. -/
def point : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (Polynomial.evalRingHom a).comp Polynomial.C
      = RingHom.id k from RingHom.ext fun c => Polynomial.eval_C]
    exact Spec.map_id _)

/-- The germ at `a` of a polynomial. -/
def germAt : Polynomial k →+* (line k).left.presheaf.stalk (ratPointImage (point k a)) :=
  (StructureSheaf.toStalk (Polynomial k) (ratPointImage (point k a))).hom

theorem asIdeal_point :
    PrimeSpectrum.asIdeal (ratPointImage (point k a)) =
      Ideal.span {Polynomial.X - Polynomial.C a} := by
  change Ideal.comap (Polynomial.evalRingHom a) (maximalIdeal k) = _
  rw [← Polynomial.ker_evalRingHom, RingHom.ker, IsLocalRing.maximalIdeal_eq_bot]

/-- The coordinate `X - a` is a uniformiser at the point `a` of the affine line. -/
theorem isUniformizerAt_line :
    IsUniformizerAt (point k a) (germAt k a (Polynomial.X - Polynomial.C a)) := by
  let p : PrimeSpectrum (Polynomial k) := ratPointImage (point k a)
  let St := (Spec.structureSheaf (Polynomial k)).presheaf.stalk p
  have : IsLocalRing St := IsLocalization.AtPrime.isLocalRing St p.asIdeal
  have hmax : p.asIdeal.map (algebraMap (Polynomial k) St) = maximalIdeal St :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal St
  rw [show p.asIdeal = _ from asIdeal_point k a, Ideal.map_span, Set.image_singleton] at hmax
  refine ⟨hmax, ?_⟩
  refine IsLocalization.map_nonZeroDivisors_le p.asIdeal.primeCompl St
    (Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_sub_C_ne_zero a)))

/-- The square of a uniformiser is none. -/
theorem not_isUniformizerAt_sq {X : Over (Spec (CommRingCat.of k))}
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) :
    ¬ IsUniformizerAt x (t ^ 2) := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
    (show t ∈ Ideal.span {t ^ 2} from h.span_eq ▸ ht.span_eq ▸ Ideal.mem_span_singleton_self t)
  have he : (c * t) * t = 1 * t := by
    rw [one_mul]
    exact (mul_assoc c t t).trans (by rwa [pow_two] at hc)
  exact (IsLocalRing.mem_maximalIdeal t).1 (ht.span_eq ▸ Ideal.mem_span_singleton_self t)
    (IsUnit.of_mul_eq_one c ((mul_comm t c).trans
      ((mul_cancel_right_mem_nonZeroDivisors ht.regular).1 he)))

/-- The unit `1` and the element `0` are no uniformisers. -/
theorem not_isUniformizerAt_one_zero {X : Over (Spec (CommRingCat.of k))}
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ¬ IsUniformizerAt x 1 ∧ ¬ IsUniformizerAt x 0 :=
  ⟨fun h => (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (h.span_eq.symm.trans (Ideal.span_singleton_one)),
    fun h => zero_notMem_nonZeroDivisors h.regular⟩

theorem constantsToStalk_line :
    constantsToStalk (line k) (ratPointImage (point k a)) =
      CommRingCat.ofHom ((germAt k a).comp Polynomial.C) := by
  apply Spec.map_injective
  rw [← fromSpecStalk_hom, CommRingCat.ofHom_comp, Spec.map_comp]
  exact congrArg (· ≫ (line k).hom)
    (Spec.fromSpecStalk_eq' (CommRingCat.of (Polynomial k)) (ratPointImage (point k a)))

/-- The expansion at `a` of a constant is the constant and that of the coordinate is `a + t`. -/
theorem expansion_line :
    (isUniformizerAt_line k a).expansion.comp (germAt k a) =
      Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X) := by
  have hC : ∀ c, (isUniformizerAt_line k a).expansion (germAt k a (Polynomial.C c)) =
      PowerSeries.C c := fun c => by
    have h := (isUniformizerAt_line k a).constantsToStalk_comp_expansion
    rw [constantsToStalk_line] at h
    exact congrArg (fun φ => φ.hom c) h
  refine Polynomial.ringHom_ext (fun c => by simpa using hC c) ?_
  have h := map_sub ((isUniformizerAt_line k a).expansion.comp (germAt k a)) Polynomial.X
    (Polynomial.C a)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    (isUniformizerAt_line k a).expansion_self, hC] at h
  simpa [add_comm] using (sub_eq_iff_eq_add.1 h.symm)

/-- The disc at `a` in the affine line is the substitution `X ↦ a + t`: at `a = 0` it is the
inclusion of polynomials in power series. -/
theorem discMap_line :
    (discMap (isUniformizerAt_line k a)).left =
      Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X))) := by
  rw [← expansion_line, CommRingCat.ofHom_comp, Spec.map_comp]
  exact congrArg (_ ≫ ·)
    (Spec.fromSpecStalk_eq' (CommRingCat.of (Polynomial k)) (ratPointImage (point k a)))

/-- The affine line is separated. -/
theorem isSeparated_line : IsSeparated (line k).hom :=
  inferInstanceAs (IsSeparated (Spec.map _))

attribute [local instance] isSeparated_line

/-- In the affine line the rational point `b` lies off the point `a` exactly when `b ≠ a`. -/
theorem mem_punctureAt_line_iff (b : k) :
    (lift (point k b) (𝟙 _)).left (closedPoint k) ∈
        punctureAt (point k a) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ↔ b ≠ a := by
  change (lift (point k b) (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of k))))) ≫ fst _ _).left
      (closedPoint k) ≠ ratPointImage (point k a) ↔ _
  rw [lift_fst]
  refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := congrArg PrimeSpectrum.asIdeal h
  change PrimeSpectrum.asIdeal (ratPointImage (point k b)) = _ at h1
  rw [asIdeal_point, asIdeal_point] at h1
  have h2 : Polynomial.X - Polynomial.C b ∈ Ideal.span {Polynomial.X - Polynomial.C a} :=
    h1 ▸ Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  have h3 := congrArg (Polynomial.eval a) hc
  simp at h3
  exact (sub_eq_zero.1 h3.symm).symm

section Parameters

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The affine line over a `k`-algebra `R`, mapped to the affine line over `k` and to `Spec R`. -/
def lineOver : Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C.comp (algebraMap k R)))) ⟶
    line k ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  lift
    (Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k R)))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Polynomial.mapRingHom_comp_C]))
    (Over.homMk (Spec.map (CommRingCat.ofHom Polynomial.C)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]))

theorem lineOver_fst : (lineOver k R ≫ fst _ _).left =
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k R))) := by
  rw [lineOver, lift_fst]
  rfl

theorem lineOver_snd :
    (lineOver k R ≫ snd _ _).left = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  rw [lineOver, lift_snd]
  rfl

/-- The affine line over `R` is the product of the affine line over `k` and `Spec R`. -/
theorem isIso_lineOver : IsIso (lineOver k R).left := by
  let := (Polynomial.mapRingHom (algebraMap k R)).toAlgebra
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R (Polynomial k) (Polynomial R))).flip
  have he : (lineOver k R).left = h.isoPullback.hom := Limits.pullback.hom_ext
    ((lineOver_fst k R).trans h.isoPullback_hom_fst.symm)
    ((lineOver_snd k R).trans h.isoPullback_hom_snd.symm)
  exact he ▸ inferInstanceAs (IsIso h.isoPullback.hom)

/-- In the affine line `Spec R[X]` over any `k`-algebra `R`, reduced or not, the complement of
`a × Spec R` is the locus where `X - a` is invertible. -/
theorem preimage_punctureAt_lineOver :
    (lineOver k R).left ⁻¹ᵁ punctureAt (point k a) _ =
      PrimeSpectrum.basicOpen (Polynomial.X - Polynomial.C (algebraMap k R a)) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun q => not_congr ?_)
  have hq : (fst (line k) _).left ((lineOver k R).left q) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k R))) q :=
    congrArg (fun f : Spec (CommRingCat.of (Polynomial R)) ⟶ Spec (CommRingCat.of (Polynomial k)) =>
      f q) (lineOver_fst k R)
  have hmem : (Polynomial.X - Polynomial.C (algebraMap k R a) : Polynomial R) ∈ q.asIdeal ↔
      Polynomial.X - Polynomial.C a ∈ PrimeSpectrum.asIdeal
        (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k R))) q) := by
    change _ ↔ Polynomial.mapRingHom (algebraMap k R) _ ∈ q.asIdeal
    simp
  change (fst (line k) _).left ((lineOver k R).left q) = ratPointImage (point k a) ↔ _
  rw [hq]
  refine ⟨fun h => hmem.2 (h ▸ asIdeal_point k a ▸ Ideal.mem_span_singleton_self _), fun h => ?_⟩
  have hmax : (PrimeSpectrum.asIdeal (ratPointImage (point k a))).IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1
      (isClosed_singleton_ratPointImage (point k a))
  refine PrimeSpectrum.ext (hmax.eq_of_le (PrimeSpectrum.isPrime _).ne_top ?_).symm
  rw [asIdeal_point, Ideal.span_singleton_le_iff_mem]
  exact hmem.1 h

end Parameters

/-- Every field has a pointed curve with a uniformiser at the point: the affine line at `0`. -/
theorem exists_isUniformizerAt (k : Type u) [Field k] :
    ∃ (X : Over (Spec (CommRingCat.of k))) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)), IsUniformizerAt x t :=
  ⟨line k, point k 0, _, isUniformizerAt_line k 0⟩

end AffineLine

section ProjectiveLine

variable (k : Type u) [Field k]

/-- The projective line is separated. -/
theorem isSeparated_projectiveLine : IsSeparated (projectiveLine k).hom :=
  have := (projectiveLine.isSmoothProjectiveCurve_hom k).toIsProper
  inferInstance

attribute [local instance] isSeparated_projectiveLine

/-- **The projective line without infinity is the affine line**, over any field and any parameters:
the complement of `∞ × S` is the product of `S` with the chart around zero. -/
theorem punctureAt_infinity (S : Over (Spec (CommRingCat.of k))) :
    punctureAt (projectiveLine.sectionsEquivOption k none) S =
      (fst (projectiveLine k) S).left ⁻¹ᵁ (projectiveLine.chart k 0).opensRange := by
  refine congrArg ((fst (projectiveLine k) S).left ⁻¹ᵁ ·)
    (TopologicalSpace.Opens.ext (Set.ext fun z => ?_))
  have hd : ratPointImage (projectiveLine.sectionsEquivOption k none) =
      projectiveLine.chartPoint k 1 0 default :=
    congrArg (projectiveLine.chartPoint k 1 0)
      (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)
  change z ≠ ratPointImage (projectiveLine.sectionsEquivOption k none) ↔
    z ∈ (projectiveLine.chart k 0).opensRange
  rw [hd]
  refine ⟨fun hz => by_contra fun h0 => hz ?_, fun h0 hz => ?_⟩
  · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((projectiveLine.iSup_opensRange_chart k).ge (Set.mem_univ z))
    fin_cases i
    · exact absurd hi h0
    obtain ⟨v, rfl⟩ := hi
    refine congrArg (projectiveLine.chart k 1) (PrimeSpectrum.ext
      (((projectiveLine.X_sub_C_mem_iff k 0 v).1 ?_).trans
        (projectiveLine.asIdeal_map_default k _).symm))
    simpa using (not_congr (FurtherNotions.StableMap.chart_mem_opensRange_iff k 1 v)).1 h0
  · subst hz
    exact (projectiveLine.chartPoint_mem_opensRange_succ k 1 0).1 h0 rfl

end ProjectiveLine

section General

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  (R : Type u) [CommRing R] [Algebra k R]

/-- The relative disc lies over the parameters: its second component is `R → R⟦t⟧`. -/
theorem discMapOver_snd :
    (discMapOver ht R ≫ snd _ _).left =
      Spec.map (CommRingCat.ofHom (algebraMap R R⟦X⟧)) := by
  rw [discMapOver, lift_snd]
  rfl

/-- Its first component is the disc at `x`, with the coefficients mapped to `R`. -/
theorem discMapOver_fst :
    (discMapOver ht R ≫ fst _ _).left =
      Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k R))) ≫ (discMap ht).left := by
  rw [discMapOver, lift_fst]
  rfl

/-- The closed point of the disc goes to `x`. -/
theorem discMap_closedPoint : (discMap ht).left (closedPoint k⟦X⟧) = ratPointImage x := by
  change X.left.fromSpecStalk _ (Spec.map (CommRingCat.ofHom ht.expansion) _) = _
  have h : Spec.map (CommRingCat.ofHom ht.expansion) (closedPoint k⟦X⟧) = closedPoint _ := by
    refine PrimeSpectrum.ext (((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le
      (Ideal.IsPrime.ne_top (PrimeSpectrum.isPrime _)) ?_).symm)
    rw [← ht.span_eq, Ideal.span_le, Set.singleton_subset_iff]
    change ht.expansion t ∈ maximalIdeal k⟦X⟧
    rw [ht.expansion_self, PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  exact (congrArg _ h).trans Scheme.fromSpecStalk_closedPoint

include ht in
/-- A germ at `x` is a constant plus a multiple of the uniformiser. -/
theorem exists_eq_constant_add (a : X.left.presheaf.stalk (ratPointImage x)) :
    ∃ c b, a = (constantsToStalk X (ratPointImage x)).hom c + b * t := by
  let ε := (Scheme.stalkClosedPointTo x.left).hom
  let c : k := ε a
  have hε : ε ((constantsToStalk X (ratPointImage x)).hom c) = c :=
    congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of k => φ.hom c)
      (constantsToStalk_stalkClosedPointTo x)
  have h : a - (constantsToStalk X (ratPointImage x)).hom c ∈ Ideal.span {t} := by
    rw [ht.span_eq, mem_maximalIdeal, mem_nonunits_iff]
    refine fun hu => (hu.map ε).ne_zero ?_
    rw [map_sub, hε, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨c, b, by rw [hb]; ring⟩

/-- **The disc at `x`** is the only map over `k` through the local ring at `x` which takes the
uniformiser to the parameter of the disc, whether it extends to a global function or not. -/
theorem eq_discMap_iff {f : discOver k k ⟶ X} :
    f = discMap ht ↔ ∃ φ : X.left.presheaf.stalk (ratPointImage x) ⟶ CommRingCat.of k⟦X⟧,
      f.left = Spec.map φ ≫ X.left.fromSpecStalk (ratPointImage x) ∧ φ.hom t = PowerSeries.X := by
  refine ⟨?_, fun ⟨φ, hφ, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨_, rfl, ht.expansion_self⟩
  have hk : constantsToStalk X (ratPointImage x) ≫ φ = CommRingCat.ofHom (algebraMap k k⟦X⟧) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpecStalk_hom, ← reassoc_of% hφ]
    exact Over.w f
  have key (ψ : X.left.presheaf.stalk (ratPointImage x) ⟶ CommRingCat.of k⟦X⟧)
      (hψ : constantsToStalk X (ratPointImage x) ≫ ψ = CommRingCat.ofHom (algebraMap k k⟦X⟧))
      (h : ψ.hom t = PowerSeries.X) (c b) :
      ψ.hom ((constantsToStalk X (ratPointImage x)).hom c + b * t) =
        PowerSeries.C c + ψ.hom b * PowerSeries.X := by
    rw [map_add, map_mul, h]
    exact congrArg (· + _) (congrArg (fun φ => φ.hom c) hψ)
  have hn (n : ℕ) (a) :
      PowerSeries.coeff n (φ.hom a) = PowerSeries.coeff n (ht.expansion a) := by
    induction n generalizing a with
    | zero =>
      obtain ⟨c, b, rfl⟩ := exists_eq_constant_add ht a
      refine (congrArg _ (key φ hk h c b)).trans (Eq.trans ?_ (congrArg _
        (key _ ht.constantsToStalk_comp_expansion ht.expansion_self c b)).symm)
      simp
    | succ n ih =>
      obtain ⟨c, b, rfl⟩ := exists_eq_constant_add ht a
      refine (congrArg _ (key φ hk h c b)).trans (Eq.trans ?_ (congrArg _
        (key _ ht.constantsToStalk_comp_expansion ht.expansion_self c b)).symm)
      rw [map_add, map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X]
      exact congrArg _ (ih b)
  refine Over.OverMorphism.ext (hφ.trans (congrArg (Spec.map · ≫ _) ?_))
  exact CommRingCat.hom_ext (RingHom.ext fun a => PowerSeries.ext fun n => hn n a)

/-- The punctured disc maps to the complement of `x × Spec R` compatibly with the disc. -/
theorem puncturedDiscMapOver_ι [IsSeparated X.hom] :
    (puncturedDiscMapOver R ht).left ≫ (punctureAt x _).ι =
      (puncturedDiscInclusion k R ≫ discMapOver ht R).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- A point of `X × S` lies in the punctured product exactly when its image in `X` is not `x`. -/
theorem mem_punctureAt_iff [IsSeparated X.hom] (S : Over (Spec (CommRingCat.of k)))
    (q : (X ⊗ S).left) : q ∈ punctureAt x S ↔ (fst X S).left q ≠ ratPointImage x :=
  Iff.rfl

/-- The punctured disc misses the closed fibre `t = 0`: no prime of `R((t))` contains `t`. -/
theorem puncturedDiscInclusion_avoids (q : (puncturedDiscOver k R).left) :
    (PowerSeries.X : R⟦X⟧) ∉
      PrimeSpectrum.asIdeal ((puncturedDiscInclusion k R).left q) := by
  intro h
  refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ?_)
  refine IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) (1 : R)) ?_
  change HahnSeries.ofPowerSeries ℤ R PowerSeries.X * _ = 1
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp

include ht in
/-- A global function whose germ at `x` is the uniformiser pulls back to the parameter `t` of the
disc, not to another parameter such as `-t`. -/
theorem discMap_appTop_coordinate (f : Γ(X.left, ⊤))
    (hf : X.left.presheaf.germ ⊤ (ratPointImage x) (TopologicalSpace.Opens.mem_top _) f = t) :
    (Scheme.ΓSpecIso (CommRingCat.of k⟦X⟧)).hom ((discMap ht).left.appTop f) =
      PowerSeries.X := by
  change ((Spec.map (CommRingCat.ofHom ht.expansion) ≫
    X.left.fromSpecStalk (ratPointImage x)).appTop ≫ (Scheme.ΓSpecIso _).hom).hom f = _
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, Category.assoc, Category.assoc,
    Scheme.ΓSpecIso_naturality]
  have hid : ∀ {A : CommRingCat.{u}}, (Spec A).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op = 𝟙 _ := fun {A} =>
    (congrArg _ (Subsingleton.elim _ _)).trans ((Spec A).presheaf.map_id _)
  refine (congrArg (fun φ : Γ(X.left, ⊤) ⟶ _ => φ.hom f) (show _ = X.left.presheaf.germ ⊤
    (ratPointImage x) (TopologicalSpace.Opens.mem_top _) ≫ CommRingCat.ofHom ht.expansion from by
      rw [hid, Category.comp_id]
      exact congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans ?_
  refine (congrArg ht.expansion hf).trans ?_
  exact ht.expansion_self

include ht in
/-- With parameters in `R` the coordinate still pulls back to `t`. -/
theorem discMapOver_appTop_coordinate (f : Γ(X.left, ⊤))
    (hf : X.left.presheaf.germ ⊤ (ratPointImage x) (TopologicalSpace.Opens.mem_top _) f = t) :
    (Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).hom ((discMapOver ht R ≫ fst _ _).left.appTop f) =
      PowerSeries.X := by
  rw [discMapOver_fst]
  change ((Spec.map _ ≫ (discMap ht).left).appTop ≫ (Scheme.ΓSpecIso _).hom).hom f = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [discMap_appTop_coordinate ht f hf, PowerSeries.map_X]

include ht in
/-- The expansion identifies the completed local ring with `k⟦t⟧`: it detects divisibility by every
power of `t` and is surjective modulo each. -/
theorem expansion_completion (n : ℕ) :
    (∀ f, PowerSeries.X ^ n ∣ ht.expansion f ↔ t ^ n ∣ f) ∧
      ∀ s : k⟦X⟧, ∃ f, PowerSeries.X ^ n ∣ s - ht.expansion f := by
  refine ⟨fun f => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · induction n generalizing f with
    | zero => simp
    | succ n ih =>
      obtain ⟨g, rfl⟩ : t ∣ f := by
        rw [← Ideal.mem_span_singleton, ht.span_eq, IsLocalRing.mem_maximalIdeal]
        intro hu
        exact PowerSeries.X_prime.not_isUnit
          (isUnit_of_dvd_unit ((dvd_pow_self _ n.succ_ne_zero).trans h) (hu.map ht.expansion))
      rw [map_mul, ht.expansion_self, pow_succ'] at h
      rw [pow_succ']
      exact mul_dvd_mul_left t (ih g ((mul_dvd_mul_iff_left PowerSeries.X_ne_zero).1 h))
  · obtain ⟨g, rfl⟩ := h
    exact ⟨ht.expansion g, by rw [map_mul, map_pow, ht.expansion_self]⟩
  · induction n with
    | zero => exact fun s => ⟨0, by simp⟩
    | succ n ih =>
      intro s
      obtain ⟨f, g, hg⟩ := ih s
      refine ⟨f + t ^ n * (constantsToStalk X (ratPointImage x)).hom (PowerSeries.constantCoeff g),
        ?_⟩
      have hc := congrArg (fun φ => φ.hom (PowerSeries.constantCoeff g))
        ht.constantsToStalk_comp_expansion
      rw [map_add, map_mul, map_pow, ht.expansion_self,
        show ht.expansion ((constantsToStalk X (ratPointImage x)).hom
          (PowerSeries.constantCoeff g)) = algebraMap k k⟦X⟧ (PowerSeries.constantCoeff g) from hc,
        ← sub_sub, hg, ← mul_sub, pow_succ]
      exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 (by simp))

/-- At a point with a discrete valuation ring as local ring, such as a point of a smooth curve,
the uniformisers are the irreducible elements. -/
theorem isUniformizerAt_iff_irreducible [IsDomain (X.left.presheaf.stalk (ratPointImage x))]
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
    (s : X.left.presheaf.stalk (ratPointImage x)) :
    IsUniformizerAt x s ↔ Irreducible s := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  refine ⟨fun h => h.span_eq.symm, fun h => ⟨h.symm, mem_nonZeroDivisors_of_ne_zero fun h0 => ?_⟩⟩
  refine IsDiscreteValuationRing.not_a_field (X.left.presheaf.stalk (ratPointImage x)) ?_
  rw [h, h0, Ideal.span_singleton_eq_bot]

end General

section Completion

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}

variable (x) in
/-- The local ring at a rational point. -/
abbrev LocalRingAt : Type u :=
  X.left.presheaf.stalk (ratPointImage x)

/-- The local ring at a rational point is an algebra over `k`. -/
abbrev localRingAlgebra : Algebra k (LocalRingAt x) :=
  (constantsToStalk X (ratPointImage x)).hom.toAlgebra

attribute [local instance] localRingAlgebra

/-- **The disc with parameters is a completion:** `R⟦t⟧` is the completion along `t` of `𝒪 ⊗ R`, for
`𝒪` the local ring at `x`, so the limit of the algebras `𝒪/tⁿ ⊗ R`. The map from the disc to
`X × Spec R` is given by the maps from `𝒪` and from `R` to it. -/
theorem exists_completion (ht : IsUniformizerAt x t) (R : Type u) [CommRing R] [Algebra k R] :
    ∃ e : AdicCompletion (Ideal.span {(t ⊗ₜ 1 : LocalRingAt x ⊗[k] R)}) (LocalRingAt x ⊗[k] R) ≃+*
        R⟦X⟧,
      (discMapOver ht R ≫ fst _ _).left =
          Spec.map (CommRingCat.ofHom (e.toRingHom.comp ((algebraMap (LocalRingAt x ⊗[k] R) _).comp
            Algebra.TensorProduct.includeLeftRingHom))) ≫
              X.left.fromSpecStalk (ratPointImage x) ∧
        (discMapOver ht R ≫ snd _ _).left =
          Spec.map (CommRingCat.ofHom (e.toRingHom.comp ((algebraMap (LocalRingAt x ⊗[k] R) _).comp
            Algebra.TensorProduct.includeRight.toRingHom))) := by
  let φ : LocalRingAt x →ₐ[k] R⟦X⟧ :=
    { (PowerSeries.map (algebraMap k R)).comp ht.expansion with
      commutes' := fun c => by
        refine (congrArg (PowerSeries.map (algebraMap k R)) (congrArg (fun φ => φ.hom c)
          ht.constantsToStalk_comp_expansion)).trans ?_
        simp [PowerSeries.algebraMap_apply] }
  obtain ⟨e, h₁, h₂⟩ := exists_equiv_adicCompletion_tensor (R := R) (exists_eq_constant_add ht) φ
    ((congrArg _ ht.expansion_self).trans (PowerSeries.map_X _))
  refine ⟨e, ?_, ?_⟩
  · rw [discMapOver_fst]
    refine Eq.trans ?_ (congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _)
      (RingHom.ext fun f => (h₁ f).symm))
    change Spec.map _ ≫ Spec.map _ ≫ _ = _
    rw [← Spec.map_comp_assoc]
    rfl
  · rw [discMapOver_snd]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun r => (h₂ r).symm)

/-- **The completed field:** the fraction field of the completed local ring at `x` is `k((t))`. -/
theorem exists_completedField (ht : IsUniformizerAt x t) :
    ∃ e : FractionRing (AdicCompletion (maximalIdeal (LocalRingAt x)) (LocalRingAt x)) ≃+*
        LaurentSeries k, ∀ f : LocalRingAt x,
      e (algebraMap _ _ (AdicCompletion.of (maximalIdeal (LocalRingAt x)) (LocalRingAt x) f)) =
        HahnSeries.ofPowerSeries ℤ k (ht.expansion f) := by
  obtain ⟨e, he⟩ := exists_equiv_adicCompletion ht.expansion ht.span_eq
    (fun n => (expansion_completion ht n).1) fun n => (expansion_completion ht n).2
  refine ⟨IsFractionRing.ringEquivOfRingEquiv e, fun f => ?_⟩
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap e _).trans ?_
  exact congrArg (HahnSeries.ofPowerSeries ℤ k) (he f)

end Completion

section Puncture

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (S : Over (Spec (CommRingCat.of k)))

/-- What is removed from `X × S` is the graph of the constant map from `S` to the point `x`. -/
theorem coe_punctureAt [IsSeparated X.hom] :
    (punctureAt x S : Set (X ⊗ S).left) = (Set.range (lift (toUnit S ≫ x) (𝟙 S)).left)ᶜ := by
  rw [toUnit_unique (toUnit S) (Over.homMk S.hom)]
  exact FurtherNotions.LoopTests.coe_punctureAt x S

/-- The complements of `x` are compatible with changes of the parameters. -/
theorem preimage_punctureAt [IsSeparated X.hom] {S' : Over (Spec (CommRingCat.of k))} (f : S' ⟶ S) :
    (X ◁ f).left ⁻¹ᵁ punctureAt x S = punctureAt x S' := by
  rw [punctureAt, punctureAt, ← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

/-- On a smooth projective curve over an algebraically closed field the complement of `x × S` is
affine for affine parameters `S`. -/
theorem isAffineOpen_punctureAt [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [IsAffine S.left] :
    IsAffineOpen (punctureAt x S) :=
  FurtherNotions.LoopTests.isAffineOpen_punctureAt x S

end Puncture

section Discs

variable (k : Type u) [Field k]

/-- Over a field the punctured disc is a single point. -/
theorem subsingleton_puncturedDiscOver : Subsingleton (puncturedDiscOver k k).left :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (LaurentSeries k)))

/-- Over a field the disc has one closed point. -/
theorem discOver_closedPoint_unique (p q : (discOver k k).left) (hp : IsClosed {p})
    (hq : IsClosed {q}) : p = q :=
  PrimeSpectrum.ext
    ((eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hp)).trans
      (eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hq)).symm)

end Discs

section Parameter

/-- For `s ≠ 0` no unit of a domain `R`, the function `t + s` vanishes somewhere on the punctured
disc: `R((t))` is smaller than the fraction field of `R⟦t⟧`. -/
theorem puncturedDiscInclusion_add_C_not_isUnit (k R : Type u) [CommRing k] [CommRing R]
    [IsDomain R] [Algebra k R] (s : R) (hs : s ≠ 0) (hu : ¬ IsUnit s) :
    ¬ IsUnit ((puncturedDiscInclusion k R).left.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).inv (PowerSeries.X + PowerSeries.C s))) := by
  intro h
  have h' := h.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries R))).hom.hom
  change IsUnit (((Scheme.ΓSpecIso _).inv ≫ (Spec.map _).appTop ≫
    (Scheme.ΓSpecIso _).hom).hom _) at h'
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc] at h'
  have h2 : IsUnit (HahnSeries.ofPowerSeries ℤ R (PowerSeries.X + PowerSeries.C s)) := h'
  rw [map_add, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply] at h2
  refine hu ?_
  have horder : (HahnSeries.single (1 : ℤ) (1 : R) + HahnSeries.single 0 s).order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by simpa using hs)) ?_
    by_contra hlt
    refine HahnSeries.coeff_order_eq_zero.not.2 h2.ne_zero ?_
    have : (HahnSeries.single (1 : ℤ) (1 : R) + HahnSeries.single 0 s).order < 0 := not_le.1 hlt
    simp [HahnSeries.coeff_single_of_ne, this.ne, (this.trans zero_lt_one).ne]
  have := HahnSeries.isUnit_iff.1 h2
  rwa [HahnSeries.leadingCoeff_eq, horder, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne zero_ne_one, zero_add] at this

/-- The parameter of the disc restricts to the parameter of the punctured disc. -/
theorem puncturedDiscInclusion_parameter (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] :
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries R))).hom
        ((puncturedDiscInclusion k R).left.appTop
          ((Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).inv PowerSeries.X)) =
      HahnSeries.single (1 : ℤ) (1 : R) := by
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map _).appTop ≫ (Scheme.ΓSpecIso _).hom).hom _ = _
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact HahnSeries.ofPowerSeries_X

/-- A global function whose germ at `x` is the uniformiser pulls back to the parameter `t` of the
punctured disc `Spec R((t))`, not to another parameter such as `-t`. -/
theorem puncturedDiscMapOver_appTop_coordinate {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (R : Type u) [CommRing R] [Algebra k R] (f : Γ(X.left, ⊤))
    (hf : X.left.presheaf.germ ⊤ (ratPointImage x) (TopologicalSpace.Opens.mem_top _) f = t) :
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries R))).hom
        (((puncturedDiscMapOver R ht).left ≫ (punctureAt x _).ι ≫ (fst X _).left).appTop f) =
      HahnSeries.single (1 : ℤ) (1 : R) := by
  have h : (puncturedDiscMapOver R ht).left ≫ (punctureAt x _).ι ≫ (fst X _).left =
      (puncturedDiscInclusion k R).left ≫ (discMapOver ht R ≫ fst _ _).left := by
    rw [← Category.assoc, puncturedDiscMapOver_ι]
    simp
  rw [h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← puncturedDiscInclusion_parameter k R,
    ← discMapOver_appTop_coordinate ht R f hf]
  simp

/-- The punctured disc is the open part of the disc where the parameter `t` is invertible:
`R((t))` is the localisation `R⟦t⟧[1/t]`. -/
theorem isOpenImmersion_puncturedDiscInclusion (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] : IsOpenImmersion (puncturedDiscInclusion k R).left ∧
      ∀ q : (discOver k R).left, q ∈ Set.range (puncturedDiscInclusion k R).left ↔
        (PowerSeries.X : R⟦X⟧) ∉ PrimeSpectrum.asIdeal q := by
  have : IsLocalization.Away (PowerSeries.X : R⟦X⟧) (LaurentSeries R) :=
    LaurentSeries.of_powerSeries_localization
  exact ⟨IsOpenImmersion.of_isLocalization (PowerSeries.X : R⟦X⟧), fun q => Set.ext_iff.1
    (PrimeSpectrum.localization_away_comap_range (LaurentSeries R) (PowerSeries.X : R⟦X⟧)) q⟩

/-- A scalar `r` of the parameters as a function on `X × Spec R`. -/
def scalar {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {R : Type u} [CommRing R]
    [Algebra k R] (r : R) :
    Γ((X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).left, ⊤) :=
  (snd X _).left.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

/-- The disc with parameters in `R` is complete: for a function `f` on `X` whose germ at `x` is the
uniformiser and any `r` in `R` the function `1 - r f` is invertible on it. In the product `k⟦t⟧ ⊗ R`
the element `1 - r t` need not be invertible. -/
theorem isUnit_discMapOver_one_sub {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (R : Type u) [CommRing R] [Algebra k R] (f : Γ(X.left, ⊤))
    (hf : X.left.presheaf.germ ⊤ (ratPointImage x) (TopologicalSpace.Opens.mem_top _) f = t)
    (r : R) :
    IsUnit ((discMapOver ht R).left.appTop (1 - scalar X r * (fst X _).left.appTop f)) := by
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).hom
      ((discMapOver ht R).left.appTop ((fst X _).left.appTop f)) = PowerSeries.X := by
    rw [← discMapOver_appTop_coordinate ht R f hf, Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).hom
      ((discMapOver ht R).left.appTop (scalar X r)) = PowerSeries.C r := by
    have h := congrArg (fun φ : _ ⟶ Spec (CommRingCat.of R) =>
      (Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).hom
        (φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))) (discMapOver_snd ht R)
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    · change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map _).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).hom).hom r = _
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      rfl
  have hu : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).hom
      ((discMapOver ht R).left.appTop (1 - scalar X r * (fst X _).left.appTop f))) := by
    rw [map_sub, map_mul, map_sub, map_mul, h1, h2, map_one, map_one,
      PowerSeries.isUnit_iff_constantCoeff]
    simp
  simpa using hu.map (Scheme.ΓSpecIso (CommRingCat.of R⟦X⟧)).inv.hom

end Parameter

end AlgebraicGeometry.FormalDiscAtPointTests

end
