import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Rows of coordinates on an affine scheme over projective chart data

For an affine map `ι : Z ⟶ Y` from an affine scheme to a scheme with projective chart data, a row
is a family of functions on `Z` proportional to the homogeneous coordinates on every chart. Rows
are the sections of the line bundle of the chart data, without the line bundle. A square of rows
of trace one expresses that the coordinates generate; one exists, and one on a nilpotent closed
subscheme extends.

## Main results

* `AlgebraicGeometry.exists_isFrame`
* `AlgebraicGeometry.exists_isFrame_lift`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {Y Z Z' : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) (ι : Z ⟶ Y)

/-- Restriction of a global function to the preimage of a chart. -/
noncomputable abbrev chartRestrict (j : D.index) : Γ(Z, ⊤) →+* Γ(Z, ι ⁻¹ᵁ D.chart j) :=
  (Z.presheaf.map (homOfLE le_top).op).hom

/-- The rows: families of functions proportional to the coordinates on every chart. -/
noncomputable def chartRows : Submodule Γ(Z, ⊤) (D.index → Γ(Z, ⊤)) where
  carrier := {v | ∀ j m, chartRestrict D ι j (v m) =
    ι.app (D.chart j) (D.ratio j m) * chartRestrict D ι j (v j)}
  zero_mem' j m := by simp
  add_mem' {v w} hv hw j m := by
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hv j m, hw j m, mul_add]
  smul_mem' c v hv j m := by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hv j m,
      mul_left_comm]

/-- A square whose rows are proportional to the coordinates and whose trace is one. -/
def IsFrame (M : D.index → D.index → Γ(Z, ⊤)) : Prop :=
  (∀ k, M k ∈ chartRows D ι) ∧ (letI := Fintype.ofFinite D.index; ∑ k, M k k = 1)

/-- On an affine open, a function that vanishes where `s` is invertible is killed by a power
of `s`. -/
theorem exists_pow_mul_eq_zero_of_isAffineOpen {V : Z.Opens} (hV : IsAffineOpen V) (s x : Γ(Z, V))
    (W : Z.Opens) (hW : W ≤ V) (hWs : Z.basicOpen s ≤ W)
    (h : Z.presheaf.map (homOfLE hW).op x = 0) : ∃ n : ℕ, s ^ n * x = 0 := by
  have := hV.isLocalization_basicOpen s
  have h0 : algebraMap Γ(Z, V) Γ(Z, Z.basicOpen s) x = 0 := by
    show Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op x = 0
    rw [show (homOfLE (Z.basicOpen_le s)).op = (homOfLE hW).op ≫ (homOfLE hWs).op from
      Subsingleton.elim _ _, Functor.map_comp, ConcreteCategory.comp_apply, h, map_zero]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) _ x).1 h0
  exact ⟨n, hn⟩

variable [IsAffineHom ι] [IsAffine Z]

/-- Inside a chart there is a row whose entry at that chart is a power of a given function. -/
theorem exists_chartRows_eq_pow (j : D.index) (g : Γ(Z, ⊤))
    (hg : Z.basicOpen g ≤ ι ⁻¹ᵁ D.chart j) :
    ∃ (E : ℕ) (v : D.index → Γ(Z, ⊤)), v ∈ chartRows D ι ∧ v j = g ^ E := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  have hloc := (isAffineOpen_top Z).isLocalization_basicOpen g
  -- the coordinates on `D(g)`, cleared of denominators
  let c : D.index → Γ(Z, Z.basicOpen g) := fun m =>
    Z.presheaf.map (homOfLE hg).op (ι.app (D.chart j) (D.ratio j m))
  obtain ⟨⟨_, e, rfl⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers g) c
  choose b hb using hb
  simp only [Algebra.smul_def] at hb
  let b' := Function.update b j (g ^ e)
  have hb' : ∀ m, algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen g) (b' m) =
      algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen g) (g ^ e) * c m := fun m => by
    by_cases hm : m = j
    · subst hm
      have : c m = 1 := by simp [c, D.ratio_self]
      simp [b', this]
    · simp [b', hm, hb m]
  have hkill : ∀ i m, ∃ n : ℕ, chartRestrict D ι i g ^ n *
      (chartRestrict D ι i (b' m) -
        ι.app (D.chart i) (D.ratio i m) * chartRestrict D ι i (b' i)) = 0 := by
    intro i m
    refine exists_pow_mul_eq_zero_of_isAffineOpen ((D.isAffineOpen_chart i).preimage ι) _ _
      (Z.basicOpen g ⊓ ι ⁻¹ᵁ D.chart i) inf_le_right
      (by rw [Scheme.basicOpen_res, inf_comm]) ?_
    rw [map_sub, map_mul, sub_eq_zero]
    have hle : Z.basicOpen g ⊓ ι ⁻¹ᵁ D.chart i ≤ ι ⁻¹ᵁ (D.chart j ⊓ D.chart i) := fun z hz =>
      ⟨hg hz.1, hz.2⟩
    have res : ∀ (r : Γ(Z, ⊤)),
        Z.presheaf.map (homOfLE (inf_le_right : Z.basicOpen g ⊓ ι ⁻¹ᵁ D.chart i ≤ _)).op
          (chartRestrict D ι i r) =
        Z.presheaf.map (homOfLE (inf_le_left : Z.basicOpen g ⊓ ι ⁻¹ᵁ D.chart i ≤ _)).op
          (algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen g) r) := fun r => by
      show (Z.presheaf.map _ ≫ Z.presheaf.map _) r = (Z.presheaf.map _ ≫ Z.presheaf.map _) r
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    rw [res, res, hb', hb', map_mul, map_mul, ← mul_assoc, mul_comm _ (Z.presheaf.map _ (algebraMap _ _ (g ^ e))),
      mul_assoc]
    refine congrArg _ ?_
    have h2 := congrArg (ι.appLE (D.chart j ⊓ D.chart i) (Z.basicOpen g ⊓ ι ⁻¹ᵁ D.chart i) hle)
      (D.ratio_mul j i m)
    simp only [c, Scheme.Hom.app_eq_appLE, map_mul, ← ConcreteCategory.comp_apply,
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] at h2 ⊢
    rw [← h2, mul_comm]
  choose n hn using hkill
  let N := Finset.univ.sup fun p : D.index × D.index => n p.1 p.2
  refine ⟨N + e, fun m => g ^ N * b' m, fun i m => ?_, by simp [b', pow_add]⟩
  have hle : n i m ≤ N := Finset.le_sup (f := fun p : D.index × D.index => n p.1 p.2)
    (Finset.mem_univ (i, m))
  have h0 : chartRestrict D ι i g ^ N * (chartRestrict D ι i (b' m) -
      ι.app (D.chart i) (D.ratio i m) * chartRestrict D ι i (b' i)) = 0 := by
    rw [show N = N - n i m + n i m from (Nat.sub_add_cancel hle).symm, pow_add, mul_assoc,
      hn i m, mul_zero]
  rw [mul_sub, sub_eq_zero] at h0
  rw [map_mul, map_mul, map_pow, h0]
  ring

omit [IsAffineHom ι] in
/-- Around every point there is a basic open inside a chart. -/
theorem exists_basicOpen_le_chart (z : Z) :
    ∃ (g : Γ(Z, ⊤)) (j : D.index), z ∈ Z.basicOpen g ∧ Z.basicOpen g ≤ ι ⁻¹ᵁ D.chart j := by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show ι z ∈ ⨆ j, D.chart j by rw [D.iSup_chart]; trivial)
  obtain ⟨g, hg, hz⟩ := (isAffineOpen_top Z).exists_basicOpen_le (V := ι ⁻¹ᵁ D.chart j) ⟨z, hj⟩
    trivial
  exact ⟨g, j, hz, hg⟩

omit [IsAffineHom ι] in
/-- An ideal containing a power of every function whose non-vanishing locus lies in a chart is
everything. -/
theorem one_mem_of_forall_pow_mem (I : Ideal Γ(Z, ⊤))
    (h : ∀ (g : Γ(Z, ⊤)) (j : D.index), Z.basicOpen g ≤ ι ⁻¹ᵁ D.chart j → ∃ n : ℕ, g ^ n ∈ I) :
    (1 : Γ(Z, ⊤)) ∈ I := by
  have htop : Ideal.span {g | ∃ j, Z.basicOpen g ≤ ι ⁻¹ᵁ D.chart j} = (⊤ : Ideal Γ(Z, ⊤)) := by
    rw [← IsAffineOpen.self_le_iSup_basicOpen_iff (isAffineOpen_top Z)]
    intro z _
    obtain ⟨g, j, hz, hg⟩ := exists_basicOpen_le_chart D ι z
    exact Opens.mem_iSup.2 ⟨⟨g, j, hg⟩, hz⟩
  have : I.radical = ⊤ := by
    rw [eq_top_iff, ← htop, Ideal.span_le]
    rintro g ⟨j, hg⟩
    exact h g j hg
  rw [Ideal.radical_eq_top.1 this]
  trivial

/-- A frame exists. -/
theorem exists_isFrame : ∃ M, IsFrame D ι M := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  let tr : ((D.index → chartRows D ι)) →ₗ[Γ(Z, ⊤)] Γ(Z, ⊤) :=
    ∑ k, (LinearMap.proj k).comp ((chartRows D ι).subtype.comp (LinearMap.proj k))
  have htr : ∀ M, tr M = ∑ k, (M k).1 k := fun M => by simp [tr]
  obtain ⟨M, hM⟩ := one_mem_of_forall_pow_mem D ι (LinearMap.range tr) fun g j hg => by
    obtain ⟨E, v, hv, hvj⟩ := exists_chartRows_eq_pow D ι j g hg
    refine ⟨E, Pi.single j ⟨v, hv⟩, ?_⟩
    rw [htr, Finset.sum_eq_single j]
    · simp [hvj]
    · intro k _ hk
      simp [hk]
    · simp
  exact ⟨fun k => (M k).1, fun k => (M k).2, (htr M).symm.trans hM⟩

variable (f : Z' ⟶ Z) [IsClosedImmersion f]

/-- A row on a closed subscheme extends. -/
theorem exists_chartRows_map_eq {w : D.index → Γ(Z', ⊤)} (hw : w ∈ chartRows D (f ≫ ι)) :
    ∃ v ∈ chartRows D ι, ∀ m, f.appTop (v m) = w m := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  have : IsAffine Z' := isAffine_of_isAffineHom f
  have hsurj : Function.Surjective f.appTop := f.app_surjective ⊤ (isAffineOpen_top Z)
  let I : Ideal Γ(Z, ⊤) :=
    { carrier := {r | ∃ v ∈ chartRows D ι, ∀ m, f.appTop (v m) = f.appTop r * w m}
      zero_mem' := ⟨0, zero_mem _, fun m => by simp⟩
      add_mem' := fun {r s} ⟨v, hv, hv'⟩ ⟨v', hv₁, hv₂⟩ =>
        ⟨v + v', add_mem hv hv₁, fun m => by simp [hv' m, hv₂ m, add_mul]⟩
      smul_mem' := fun c r ⟨v, hv, hv'⟩ =>
        ⟨c • v, Submodule.smul_mem _ c hv, fun m => by simp [hv' m, mul_assoc]⟩ }
  have h1 : (1 : Γ(Z, ⊤)) ∈ I := one_mem_of_forall_pow_mem D ι I fun g j hg => by
    obtain ⟨E, v, hv, hvj⟩ := exists_chartRows_eq_pow D ι j g hg
    obtain ⟨u, hu⟩ := hsurj (w j)
    let d : D.index → Γ(Z', ⊤) := fun m => f.appTop (u * v m) - f.appTop (g ^ E) * w m
    have hd : d ∈ chartRows D (f ≫ ι) := by
      have h' : (fun m => f.appTop (u * v m)) ∈ chartRows D (f ≫ ι) := by
        intro i m
        have e := congrArg (f.app (ι ⁻¹ᵁ D.chart i))
          ((Submodule.smul_mem _ u hv : u • v ∈ chartRows D ι) i m)
        have nat : ∀ r : Γ(Z, ⊤), f.app (ι ⁻¹ᵁ D.chart i) (chartRestrict D ι i r) =
            chartRestrict D (f ≫ ι) i (f.appTop r) := fun r => by
          show (Z.presheaf.map _ ≫ f.app _) r = (f.appTop ≫ Z'.presheaf.map _) r
          rw [Scheme.Hom.naturality]
          rfl
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, nat] at e
        simp only [map_mul]
        exact e.trans rfl
      have := sub_mem h' (Submodule.smul_mem _ (f.appTop (g ^ E)) hw)
      exact this
    have hdj : d j = 0 := by
      simp only [d, map_mul, hvj, hu]
      ring
    have hg' : Z'.basicOpen (f.appTop g) ≤ (f ≫ ι) ⁻¹ᵁ D.chart j := by
      rw [← Scheme.preimage_basicOpen_top]
      exact fun z hz => hg hz
    have hkill : ∀ m, ∃ n : ℕ, f.appTop g ^ n * d m = 0 := fun m => by
      refine exists_pow_mul_eq_zero_of_isAffineOpen (isAffineOpen_top Z') _ _
        (Z'.basicOpen (f.appTop g)) le_top le_rfl ?_
      have e := congrArg (Z'.presheaf.map (homOfLE hg').op) (hd j m)
      rw [hdj, map_zero, mul_zero, map_zero] at e
      refine Eq.trans ?_ e
      show _ = (Z'.presheaf.map _ ≫ Z'.presheaf.map _) (d m)
      rw [← Functor.map_comp]
      rfl
    choose n hn using hkill
    let N := Finset.univ.sup n
    refine ⟨N + E, g ^ N • u • v, Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv), fun m => ?_⟩
    have h0 : f.appTop g ^ N * d m = 0 := by
      rw [show N = N - n m + n m from
          (Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ m))).symm,
        pow_add, mul_assoc, hn m, mul_zero]
    simp only [d, mul_sub, sub_eq_zero] at h0
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, pow_add] at h0 ⊢
    rw [h0]
    ring
  obtain ⟨v, hv, hv'⟩ := h1
  exact ⟨v, hv, fun m => by simpa using hv' m⟩

/-- A frame on a closed subscheme cut out by nilpotent functions extends. -/
theorem exists_isFrame_lift (hf : ∀ r : Γ(Z, ⊤), f.appTop r = 0 → IsNilpotent r)
    {M' : D.index → D.index → Γ(Z', ⊤)} (hM' : IsFrame D (f ≫ ι) M') :
    ∃ M, IsFrame D ι M ∧ ∀ k m, f.appTop (M k m) = M' k m := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  choose V hV hV' using fun k => exists_chartRows_map_eq D ι f (hM'.1 k)
  have htr : f.appTop (∑ k, V k k) = 1 := by
    rw [map_sum]
    simp only [hV']
    exact hM'.2
  have hunit : IsUnit (∑ k, V k k) := by
    have := (hf (∑ k, V k k - 1) (by rw [map_sub, htr, map_one, sub_self])).isUnit_add_one
    simpa using this
  obtain ⟨c, hc⟩ := hunit.exists_left_inv
  have hc1 : f.appTop c = 1 := by
    simpa [htr] using congrArg f.appTop hc
  refine ⟨fun k => c • V k, ⟨fun k => Submodule.smul_mem _ c (hV k), ?_⟩, fun k m => ?_⟩
  · simpa [← Finset.mul_sum] using hc
  · simp [hc1, hV']

end AlgebraicGeometry
