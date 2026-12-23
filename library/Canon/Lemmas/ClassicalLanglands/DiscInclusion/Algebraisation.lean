import Canon.Lemmas.ClassicalLanglands.DiscInclusion.ChartRows
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.RatioMap
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Maps from a complete ring to a scheme with projective chart data

A compatible family of maps from the members of a tower of nilpotent thickenings of affine schemes
to a scheme with projective chart data comes from one map out of the spectrum of the limit of the
functions, and from only one when the target is separated.

## Main results

* `AlgebraicGeometry.exists_hom_of_tower`
* `AlgebraicGeometry.hom_ext_of_tower`
-/

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {Y Z : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t)

/-- Restriction of functions commutes with the map from the base ring. -/
theorem map_baseHom {U V : Y.Opens} (h : V ≤ U) (a : A) :
    Y.presheaf.map (homOfLE h).op (baseHom t U a) = baseHom t V a := by
  simp only [baseHom, ← ConcreteCategory.comp_apply, Category.assoc, Scheme.Hom.appLE_map]

/-- Functions agreeing on the preimages of the charts are equal. -/
theorem eq_of_chartRestrict_eq (ι : Z ⟶ Y) {x y : Γ(Z, ⊤)}
    (h : ∀ j, chartRestrict D ι j x = chartRestrict D ι j y) : x = y := by
  refine TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun j => ι ⁻¹ᵁ D.chart j) ⊤
    (fun j => homOfLE le_top) ?_ x y h
  rw [← Scheme.Hom.preimage_iSup, D.iSup_chart, Scheme.Hom.preimage_top]

/-- A relation between the ratios of the chart `j` holds on every other chart up to a power of
the ratio inverted on the overlap. -/
theorem exists_pow_mul_homogenisedEval_eq_zero (i j : D.index) (p : MvPolynomial D.index A)
    (hp : eval₂Hom (baseHom t (D.chart j)) (D.ratio j) p = 0) :
    ∃ e : ℕ, D.ratio i j ^ e *
      homogenisedEval (baseHom t (D.chart i)) (D.ratio i) j p = 0 := by
  refine exists_pow_mul_eq_zero_of_isAffineOpen (D.isAffineOpen_chart i) _ _
    (D.chart i ⊓ D.chart j) inf_le_left (D.basicOpen_ratio i j).le ?_
  let ri : Γ(Y, D.chart i) →+* Γ(Y, D.chart i ⊓ D.chart j) :=
    (Y.presheaf.map (homOfLE inf_le_left).op).hom
  let rj : Γ(Y, D.chart j) →+* Γ(Y, D.chart i ⊓ D.chart j) :=
    (Y.presheaf.map (homOfLE inf_le_right).op).hom
  show ri _ = 0
  have hv : (fun l => ri (D.ratio i l)) = fun l => rj (D.ratio j l) * ri (D.ratio i j) :=
    funext fun l => (D.ratio_mul i j l).symm.trans (mul_comm _ _)
  have hb : ri.comp (baseHom t (D.chart i)) = rj.comp (baseHom t (D.chart j)) :=
    RingHom.ext fun a => (map_baseHom _ a).trans (map_baseHom (inf_le_right) a).symm
  rw [map_homogenisedEval, hv, homogenisedEval_mul, homogenisedEval_eq_eval₂ _ _ j
    (by rw [D.ratio_self, map_one]), hb,
    show eval₂ (rj.comp (baseHom t (D.chart j))) (fun l => rj (D.ratio j l)) p = 0 from
      (eval₂_comp_left rj _ _ p).symm.trans ((congrArg rj hp).trans (map_zero rj)), mul_zero]

variable (ι : Z ⟶ Y)

/-- The diagonal entry of a row is supported in its chart. -/
theorem basicOpen_le_chart {v : D.index → Γ(Z, ⊤)} (hv : v ∈ chartRows D ι) (j : D.index) :
    Z.basicOpen (v j) ≤ ι ⁻¹ᵁ D.chart j := by
  intro z hz
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show ι z ∈ ⨆ i, D.chart i by rw [D.iSup_chart]; trivial)
  have hz' : z ∈ Z.basicOpen (chartRestrict D ι i (v j)) := by
    show z ∈ Z.basicOpen (Z.presheaf.map _ (v j))
    rw [Scheme.basicOpen_res]
    exact ⟨hi, hz⟩
  rw [hv i j, Scheme.basicOpen_mul] at hz'
  have hz'' : z ∈ ι ⁻¹ᵁ Y.basicOpen (D.ratio i j) := by
    rw [Scheme.preimage_basicOpen]
    exact hz'.1
  rw [D.basicOpen_ratio] at hz''
  exact hz''.2

section Tower

variable {Z : ℕ → Scheme.{u}} [∀ n, IsAffine (Z n)] (f : ∀ n, Z n ⟶ Z (n + 1))
  [∀ n, IsClosedImmersion (f n)] (ι : ∀ n, Z n ⟶ Y)
  {R : CommRingCat.{u}} (π : ∀ n, R ⟶ Γ(Z n, ⊤))

omit [∀ n, IsAffine (Z n)] in
/-- A map out of the spectrum of a ring is determined by its values on a jointly faithful family
of schemes, when the target is separated. -/
theorem hom_ext_of_tower [Y.IsSeparated] (hinj : ∀ r : R, (∀ n, π n r = 0) → r = 0)
    {u v : Spec R ⟶ Y}
    (h : ∀ n, (Z n).toSpecΓ ≫ Spec.map (π n) ≫ u = (Z n).toSpecΓ ≫ Spec.map (π n) ≫ v) :
    u = v := by
  have hc : IsClosedImmersion (equalizer.ι u v) := inferInstance
  have : IsAffine (equalizer u v) := isAffine_of_isAffineHom (equalizer.ι u v)
  have hinj' : Function.Injective (equalizer.ι u v).appTop := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hr' : ∀ n, π n ((Scheme.ΓSpecIso R).hom r) = 0 := fun n => by
      let w := equalizer.lift ((Z n).toSpecΓ ≫ Spec.map (π n)) (by simpa using h n)
      have hw : w ≫ equalizer.ι u v = (Z n).toSpecΓ ≫ Spec.map (π n) := equalizer.lift_ι _ _
      have e := congrArg (fun g => Scheme.Hom.appTop g r) hw
      simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hr, map_zero,
        Scheme.toSpecΓ_appTop] at e
      exact (congrArg (fun g => g r) (Scheme.ΓSpecIso_naturality (π n))).symm.trans e.symm
    exact (injective_iff_map_eq_zero (Scheme.ΓSpecIso R).hom.hom).1
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective r (hinj _ hr')
  have : IsIso (equalizer.ι u v) := IsClosedImmersion.isIso_of_injective_of_isAffine hinj'
  exact (cancel_epi (equalizer.ι u v)).1 (equalizer.condition u v)

variable [∀ n, IsAffineHom (ι n)]
  (hnil : ∀ n (r : Γ(Z (n + 1), ⊤)), (f n).appTop r = 0 → IsNilpotent r)
  (hι : ∀ n, f n ≫ ι (n + 1) = ι n)
  (hinj : ∀ r : R, (∀ n, π n r = 0) → r = 0)
  (hlim : ∀ σ : ∀ n, Γ(Z n, ⊤), (∀ n, (f n).appTop (σ (n + 1)) = σ n) → ∃ r, ∀ n, π n r = σ n)

include hnil hι in
/-- Frames along a tower can be chosen compatibly. -/
theorem exists_isFrame_tower : ∃ M : ∀ n, D.index → D.index → Γ(Z n, ⊤),
    (∀ n, IsFrame D (ι n) (M n)) ∧ ∀ n k m, (f n).appTop (M (n + 1) k m) = M n k m := by
  classical
  have step : ∀ n (M : {M // IsFrame D (ι n) M}), ∃ M' : {M // IsFrame D (ι (n + 1)) M},
      ∀ k m, (f n).appTop (M'.1 k m) = M.1 k m := by
    rintro n ⟨M, hM⟩
    rw [← hι n] at hM
    obtain ⟨M', hM', he⟩ := exists_isFrame_lift D (ι (n + 1)) (f n) (hnil n) hM
    exact ⟨⟨M', hM'⟩, he⟩
  choose next hnext using step
  obtain ⟨M₀, hM₀⟩ := exists_isFrame D (ι 0)
  let Ms : ∀ n, {M // IsFrame D (ι n) M} := fun n => n.rec ⟨M₀, hM₀⟩ next
  exact ⟨fun n => (Ms n).1, fun n => (Ms n).2, fun n => hnext n (Ms n)⟩

omit [∀ n, IsAffine (Z n)] [∀ n, IsClosedImmersion (f n)] [∀ n, IsAffineHom (ι n)] in
include hι hinj hlim in
/-- The base ring maps to the limit ring. -/
theorem exists_baseHom_tower :
    ∃ φ : A →+* R, ∀ n a, π n (φ a) = baseHom (ι n ≫ t) ⊤ a := by
  have hc : ∀ a n, (f n).appTop (baseHom (ι (n + 1) ≫ t) ⊤ a) = baseHom (ι n ≫ t) ⊤ a :=
    fun a n => by
    have h : f n ≫ ι (n + 1) ≫ t = ι n ≫ t := by rw [← Category.assoc, hι]
    refine Eq.trans ?_ (DFunLike.congr_fun (congrArg (fun q => baseHom q ⊤) h) a)
    show (f n).app ⊤ _ = _
    rw [Scheme.Hom.app_eq_appLE]
    exact baseHom_comp (f n) (ι (n + 1) ≫ t) _ a
  choose φ hφ using fun a => hlim (fun n => baseHom (ι n ≫ t) ⊤ a) (hc a)
  have eq_of : ∀ x y : R, (∀ n, π n x = π n y) → x = y := fun x y h =>
    sub_eq_zero.1 (hinj _ fun n => by rw [map_sub, h n, sub_self])
  exact ⟨{ toFun := φ
           map_zero' := eq_of _ _ fun n => by simp [hφ]
           map_one' := eq_of _ _ fun n => by simp [hφ]
           map_mul' := fun a b => eq_of _ _ fun n => by simp [hφ]
           map_add' := fun a b => eq_of _ _ fun n => by simp [hφ] }, fun n a => hφ a n⟩

omit [∀ n, IsAffine (Z n)] [∀ n, IsAffineHom (ι n)] in
include hinj in
/-- Limits of compatible frames satisfy the relations of the charts. -/
theorem isRatioData_of_frames {φ : A →+* R} (hφ : ∀ n a, π n (φ a) = baseHom (ι n ≫ t) ⊤ a)
    {M : D.index → D.index → R} (hM : ∀ n, IsFrame D (ι n) fun k m => π n (M k m)) :
    IsRatioData D φ M := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  have eq_of : ∀ x y : R, (∀ n i, chartRestrict D (ι n) i (π n x) =
      chartRestrict D (ι n) i (π n y)) → x = y := fun x y h =>
    sub_eq_zero.1 (hinj _ fun n => by
      rw [map_sub, eq_of_chartRestrict_eq D (ι n) (h n), sub_self])
  refine ⟨?_, fun k l p q => ?_, fun j p hp => ?_⟩
  · refine sub_eq_zero.1 (hinj _ fun n => ?_)
    rw [map_sub, map_sum, map_one, sub_eq_zero]
    exact (hM n).2
  · refine eq_of _ _ fun n i => ?_
    simp only [map_mul]
    rw [(hM n).1 k i l, (hM n).1 p i q, (hM n).1 k i q, (hM n).1 p i l]
    ring
  · choose e he using fun i => exists_pow_mul_homogenisedEval_eq_zero D i j p hp
    let E := Finset.univ.sup e
    refine ⟨E, eq_of _ _ fun n i => ?_⟩
    have hE : D.ratio i j ^ E * homogenisedEval (baseHom t (D.chart i)) (D.ratio i) j p = 0 := by
      rw [show E = E - e i + e i from
        (Nat.sub_add_cancel (Finset.le_sup (f := e) (Finset.mem_univ i))).symm,
        pow_add, mul_assoc, he i, mul_zero]
    let ρ : R →+* Γ(Z n, ι n ⁻¹ᵁ D.chart i) := (chartRestrict D (ι n) i).comp (π n).hom
    let a' : Γ(Y, D.chart i) →+* Γ(Z n, ι n ⁻¹ᵁ D.chart i) := ((ι n).app (D.chart i)).hom
    have hbase : ρ.comp φ = a'.comp (baseHom t (D.chart i)) := RingHom.ext fun a => by
      show chartRestrict D (ι n) i (π n (φ a)) = (ι n).app _ (baseHom t _ a)
      rw [hφ, Scheme.Hom.app_eq_appLE, baseHom_comp]
      exact map_baseHom (t := ι n ≫ t) le_top a
    have hrow : (fun l => ρ (M j l)) = fun l => a' (D.ratio i l) * ρ (M j i) :=
      funext fun l => (hM n).1 j i l
    show ρ (M j j ^ E * homogenisedEval φ (M j) j p) = ρ 0
    rw [map_mul, map_pow, map_homogenisedEval, hrow, hbase, homogenisedEval_mul,
      ← map_homogenisedEval (baseHom t (D.chart i)) a' (D.ratio i) j p, congr_fun hrow j, mul_pow, ← map_pow a', map_zero,
      show ∀ x y z w : Γ(Z n, ι n ⁻¹ᵁ D.chart i), x * y * (z * w) = x * w * (y * z) from
        fun _ _ _ _ => by ring, ← map_mul a', hE, map_zero, zero_mul]

include hnil hι hinj hlim in
/-- A compatible family of maps from a tower of nilpotent thickenings of affine schemes to a
scheme with chart data comes from a map out of the spectrum of the limit ring. -/
theorem exists_hom_of_tower (D : ProjectiveChartData t) :
    ∃ i : Spec R ⟶ Y, ∀ n, (Z n).toSpecΓ ≫ Spec.map (π n) ≫ i = ι n := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  obtain ⟨Ms, hMs, hc⟩ := exists_isFrame_tower D f ι hnil hι
  obtain ⟨φ, hφ⟩ := exists_baseHom_tower f ι π hι hinj hlim (t := t)
  choose M hM using fun k m => hlim (fun n => Ms n k m) fun n => hc n k m
  have hfr : ∀ n, IsFrame D (ι n) fun k m => π n (M k m) := fun n => by
    simpa only [hM] using hMs n
  have hdata := isRatioData_of_frames D ι π hinj hφ hfr
  obtain ⟨i, hi⟩ := exists_hom_of_ratioData D hdata
  refine ⟨i, fun n => ?_⟩
  let V : D.index → (Z n).Opens := fun j => (Z n).basicOpen (π n (M j j))
  have hV : iSup V = ⊤ := by
    refine eq_top_iff.2 (le_trans ((IsAffineOpen.self_le_iSup_basicOpen_iff
      (isAffineOpen_top (Z n)) (s := Set.range fun j => π n (M j j))).2 ?_) ?_)
    · rw [Ideal.eq_top_iff_one, ← (hfr n).2]
      exact sum_mem fun j _ => Ideal.subset_span ⟨j, rfl⟩
    · exact iSup_le fun ⟨_, j, rfl⟩ => le_iSup V j
  refine (Scheme.openCoverOfIsOpenCover (Z n) V hV).hom_ext _ _ fun j => ?_
  have hVj : IsAffineOpen (V j) := (isAffineOpen_top (Z n)).basicOpen _
  show (V j).ι ≫ _ = (V j).ι ≫ _
  refine (cancel_epi hVj.isoSpec.inv).1 ?_
  have hle : V j ≤ ι n ⁻¹ᵁ D.chart j := basicOpen_le_chart D (ι n) ((hfr n).1 j) j
  rw [hVj.isoSpec_inv_ι_assoc, hVj.isoSpec_inv_ι_assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec (ι n) (D.isAffineOpen_chart j) hVj hle,
    ← Category.assoc, IsAffineOpen.fromSpec_toSpecΓ, ← Spec.map_comp_assoc]
  refine hi _ _ j ?_ _ ⟨fun a => ?_, fun l => ?_⟩
  · exact RingedSpace.isUnit_res_basicOpen _ _
  · show (ι n).appLE (D.chart j) (V j) hle (baseHom t _ a) =
      (Z n).presheaf.map _ (π n (φ a))
    rw [baseHom_comp, hφ]
    exact (map_baseHom (t := ι n ≫ t) le_top a).symm
  · have e := congrArg ((Z n).presheaf.map (homOfLE hle).op) ((hfr n).1 j j l)
    have res : ∀ x, (Z n).presheaf.map (homOfLE hle).op (chartRestrict D (ι n) j x) =
        (Z n).presheaf.map (homOfLE (le_top : V j ≤ ⊤)).op x := fun x => by
      show ((Z n).presheaf.map _ ≫ (Z n).presheaf.map _) x = _
      rw [← Functor.map_comp]
      rfl
    rw [map_mul, res, res] at e
    exact e.symm

end Tower

end AlgebraicGeometry
