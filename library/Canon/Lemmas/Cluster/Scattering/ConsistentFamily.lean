import Canon.Lemmas.Cluster.Scattering.Crossings

/-!
# Consistent families of wall functions

A family gives a series to every primitive normal `n` and every point of its hyperplane. It is
consistent when, to each degree, the product of the crossings along a generic path depends only
on the end points of the path. A consistent family is determined by its series far along any
direction of each hyperplane, and it has coefficients in a subring as soon as these have. The
products of the wall functions of a consistent diagram form such a family.

## Main definitions

* `Cluster.IsConsistentFamily`: consistency of a family of series.
* `Cluster.ScatteringDiagram.wallFunctionAt`: the family of a diagram.

## Main statements

* `Cluster.IsConsistentFamily.map_coeff_eq`;
* `Cluster.IsConsistentFamily.coeff_mem_range`;
* `Cluster.ScatteringDiagram.isConsistentFamily_wallFunctionAt`.
-/

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k]

/-- The crossing of a family of series at the time `t` of a path. -/
noncomputable def crossingEvent (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) (γ : ℝ → ι → ℝ)
    (n : ℝ → ex →₀ ℕ) (t : ℝ) : (ex →₀ ℕ) × PowerSeries k × SignType :=
  (n t, F (n t) (γ t), SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)))

/-- The series without its coefficients of degree `N` and more in the monomial of `n`. -/
noncomputable def truncBelow (N : ℕ) (n : ex →₀ ℕ) (f : PowerSeries k) : PowerSeries k :=
  PowerSeries.mk fun j => if j * n.degree < N then PowerSeries.coeff j f else 0

/-- A family of series is consistent: to each degree the product of its crossings along a generic
path depends only on the end points. -/
def IsConsistentFamily [DecidableEq ι] (B : Matrix ι ex ℤ) (q : kˣ)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) : Prop :=
  (∀ n y, PowerSeries.constantCoeff (F n y) = 1) ∧
    ∀ (γ γ' : ℝ → ι → ℝ), IsGenericPath γ → IsGenericPath γ' → γ 0 = γ' 0 → γ 1 = γ' 1 →
      ∀ (ν : ex →₀ ℕ) (ts ts' : List ℝ) (n n' : ℝ → ex →₀ ℕ),
        IsCrossingTimes γ ν.degree ts n → IsCrossingTimes γ' ν.degree ts' n' → ∀ m : ι → ℤ,
          MvPowerSeries.coeff ν (eventProduct B q (ts.map (crossingEvent F γ n)) m) =
            MvPowerSeries.coeff ν (eventProduct B q (ts'.map (crossingEvent F γ' n')) m)

/-- A primitive degree has height one on some exponent. -/
theorem exists_wallHeight_eq_one {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) :
    ∃ m : ι → ℤ, wallHeight n m = 1 := by
  classical
  let L : (ι → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun m => wallHeight n m
      map_add' := fun a b => add_dotProduct a b _
      map_smul' := fun c a => smul_dotProduct c a _ }
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (LinearMap.range L)
  have hdvd : ∀ j : ex, a.natAbs ∣ n j := fun j => by
    have hmem : (n j : ℤ) ∈ LinearMap.range L := ⟨Pi.single (j : ι) 1, by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, wallHeight, single_dotProduct, one_mul,
        wallNormal_coe]⟩
    rw [ha, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩)
  have h1 : a.natAbs = 1 := Nat.dvd_one.1 (hn ▸ Finset.dvd_gcd fun j _ => hdvd j)
  have hone : (1 : ℤ) ∈ LinearMap.range L := by
    rw [ha, Submodule.mem_span_singleton]
    refine ⟨a, ?_⟩
    rw [smul_eq_mul, ← Int.natAbs_mul_self, h1]
    rfl
  exact hone

omit [Fintype ι] in
/-- The coefficients of a truncation. -/
theorem coeff_truncBelow (N : ℕ) (n : ex →₀ ℕ) (f : PowerSeries k) (j : ℕ) :
    PowerSeries.coeff j (truncBelow N n f) =
      if j * n.degree < N then PowerSeries.coeff j f else 0 :=
  PowerSeries.coeff_mk _ _

omit [Fintype ι] in
/-- A truncation in positive degree keeps the constant term. -/
theorem constantCoeff_truncBelow {N : ℕ} (hN : 0 < N) (n : ex →₀ ℕ) (f : PowerSeries k) :
    PowerSeries.constantCoeff (truncBelow N n f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_truncBelow, zero_mul, if_pos hN,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {q : kˣ}
  {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

/-- Along a path that meets the hyperplane of `n` only once, downwards, the top coefficient of
the product is that of the product of the truncations plus that of the series at this point. -/
theorem coeff_eventProduct_crossingEvent_top (hF : ∀ n y, PowerSeries.constantCoeff (F n y) = 1)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {c : ℕ} (hc : c ≠ 0) {γ : ℝ → ι → ℝ}
    {ts : List ℝ} {N : ℝ → ex →₀ ℕ} (hts : IsCrossingTimes γ (c • n).degree ts N)
    (hz : ∀ t, intPairing (wallNormal n) (γ t) = 0 ↔ t = 1 / 2)
    (hd : ∀ t, intPairing (wallNormal n) (deriv γ t) < 0)
    {m : ι → ℤ} (hm : wallHeight n m = 1) :
    MvPowerSeries.coeff (c • n) (eventProduct B q (ts.map (crossingEvent F γ N)) m) =
      MvPowerSeries.coeff (c • n) (eventProduct B q (ts.map
        (crossingEvent (fun n' y => truncBelow (c • n).degree n' (F n' y)) γ N)) m) +
        PowerSeries.coeff c (F n (γ (1 / 2))) := by
  classical
  have hn0 := ne_zero_of_gcd_eq_one hn
  have hpos : 0 < (c • n).degree :=
    Nat.pos_of_ne_zero fun e => smul_ne_zero hc hn0 ((Finsupp.degree_eq_zero_iff _).1 e)
  obtain ⟨hhalf, b, hb⟩ := hts.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ n hn0
    (degree_le_degree_nsmul n (Nat.pos_of_ne_zero hc)) ((hz _).2 rfl)
  have hNhalf : N (1 / 2) = n :=
    (eq_of_zsmul_wallNormal (n := N (1 / 2)) (n' := n) (hts.2.1 _ hhalf).2.1 hn (a := 1)
      (b := (b : ℤ)) one_ne_zero (by rw [one_smul, hb, wallNormal_nsmul])).symm
  have hfilter : ts.filter (fun t => N t = n) = [1 / 2] := by
    have hnd : (ts.filter (fun t => N t = n)).Nodup := (hts.1.imp fun h => h.ne).filter _
    refine List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 fun t => ?_)
    rw [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
    refine ⟨fun ⟨ht, he⟩ => (hz t).1 (he ▸ (hts.2.1 t ht).2.2.2), ?_⟩
    rintro rfl
    exact ⟨hhalf, hNhalf⟩
  have hev : IsEventSeq (ts.map (crossingEvent F γ N)) := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact ⟨ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1, hF _ _⟩
  rw [coeff_eventProduct_top q hn hc hev (fun e he => ?_) (fun e he hen => ?_)
    (truncBelow (c • n).degree) (fun e he => ?_) (fun e _ j hj => ?_) (fun e _ hen => ?_) m hm,
    List.map_map, List.filter_map, List.map_map,
    show ts.filter ((fun e : (ex →₀ ℕ) × PowerSeries k × SignType => decide (e.1 = n)) ∘
      crossingEvent F γ N) = [1 / 2] from hfilter]
  · simp only [List.map_cons, List.map_nil, List.sum_singleton, Function.comp_def,
      crossingEvent, hNhalf]
    rfl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact (hts.2.1 t ht).2.1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    simp only [crossingEvent] at hen ⊢
    rw [hen, sign_neg (hd t)]
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
    exact (constantCoeff_truncBelow hpos _ _).trans (hF _ _)
  · rw [coeff_truncBelow, if_pos]
    rwa [map_nsmul, smul_eq_mul]
  · rw [coeff_truncBelow, if_neg]
    rw [hen, map_nsmul, smul_eq_mul]
    exact lt_irrefl _

/-- Two points of a hyperplane and a degree give two lists of truncated crossings whose products
differ in the top degree by the difference of the coefficients at the points. -/
theorem IsConsistentFamily.coeff_add_eq (hF : IsConsistentFamily B q F) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {c : ℕ} (hc : c ≠ 0) {γ₁ γ₂ : ℝ → ι → ℝ}
    (hγ₁ : IsGenericPath γ₁) (hγ₂ : IsGenericPath γ₂) (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1)
    (hz₁ : ∀ t, intPairing (wallNormal n) (γ₁ t) = 0 ↔ t = 1 / 2)
    (hz₂ : ∀ t, intPairing (wallNormal n) (γ₂ t) = 0 ↔ t = 1 / 2)
    (hd₁ : ∀ t, intPairing (wallNormal n) (deriv γ₁ t) < 0)
    (hd₂ : ∀ t, intPairing (wallNormal n) (deriv γ₂ t) < 0)
    {ts₁ ts₂ : List ℝ} {N₁ N₂ : ℝ → ex →₀ ℕ} (h₁ : IsCrossingTimes γ₁ (c • n).degree ts₁ N₁)
    (h₂ : IsCrossingTimes γ₂ (c • n).degree ts₂ N₂) {m : ι → ℤ} (hm : wallHeight n m = 1) :
    MvPowerSeries.coeff (c • n) (eventProduct B q (ts₁.map
        (crossingEvent (fun n' y => truncBelow (c • n).degree n' (F n' y)) γ₁ N₁)) m) +
        PowerSeries.coeff c (F n (γ₁ (1 / 2))) =
      MvPowerSeries.coeff (c • n) (eventProduct B q (ts₂.map
        (crossingEvent (fun n' y => truncBelow (c • n).degree n' (F n' y)) γ₂ N₂)) m) +
        PowerSeries.coeff c (F n (γ₂ (1 / 2))) := by
  rw [← coeff_eventProduct_crossingEvent_top hF.1 hn hc h₁ hz₁ hd₁ hm,
    ← coeff_eventProduct_crossingEvent_top hF.1 hn hc h₂ hz₂ hd₂ hm,
    hF.2 γ₁ γ₂ hγ₁ hγ₂ h0 h1 _ ts₁ ts₂ N₁ N₂ h₁ h₂ m]

variable {K : Type*} [CommRing K] (φ : k →+* K) {F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

omit [DecidableEq ι] in
/-- The truncated crossings of two families with the same coefficients below the degree. -/
theorem map_crossingEvent_truncBelow {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {N D : ℕ}
    {ts : List ℝ} {n : ℝ → ex →₀ ℕ} (hts : IsCrossingTimes γ D ts n)
    (h : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 → IsGenericOn (wallNormal n) y →
      ∀ j, j * n.degree < N → φ (PowerSeries.coeff j (F n y)) = PowerSeries.coeff j (F' n y)) :
    (ts.map (crossingEvent (fun n y => truncBelow N n (F n y)) γ n)).map
        (fun e => (e.1, PowerSeries.map φ e.2.1, e.2.2)) =
      ts.map (crossingEvent (fun n y => truncBelow N n (F' n y)) γ n) := by
  rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨⟨ht0, ht1⟩, hprim, -, hzero⟩ := hts.2.1 t ht
  have hgen := (hγ.2.2.2.2 t ⟨ht0.le, ht1.le⟩ _
    (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hprim)) hzero).1
  simp only [Function.comp_apply, crossingEvent, Prod.mk.injEq, true_and, and_true]
  ext j
  rw [PowerSeries.coeff_map, coeff_truncBelow, coeff_truncBelow]
  split_ifs with hj
  · exact h _ _ hprim hgen j hj
  · exact map_zero φ

/-- Consistent families that agree far along a direction of each hyperplane agree. -/
theorem IsConsistentFamily.map_coeff_eq (hF : IsConsistentFamily B q F)
    (hF' : IsConsistentFamily B (Units.map φ.toMonoidHom q) F')
    (dir : (ex →₀ ℕ) → ι → ℝ) (hdir : ∀ n, intPairing (wallNormal n) (dir n) = 0)
    (hfar : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 →
      IsGenericOn (wallNormal n) y → ∀ j ≠ 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsGenericOn (wallNormal n) (y + T • dir n) →
          φ (PowerSeries.coeff j (F n (y + T • dir n))) =
            PowerSeries.coeff j (F' n (y + T • dir n)))
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) (j : ℕ) :
    φ (PowerSeries.coeff j (F n y)) = PowerSeries.coeff j (F' n y) := by
  induction hN : j * n.degree using Nat.strong_induction_on generalizing n y j with
  | _ N ih =>
    subst hN
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hF.1, hF'.1]
    obtain ⟨T₀, hT₀⟩ := hfar n y hn hy j hj
    obtain ⟨T, hT, hy₂⟩ := hy.exists_add_smul_ge (hdir n) T₀
    obtain ⟨γ₁, γ₂, hγ₁, hγ₂, h0, h1, he₁, he₂, hz₁, hz₂, hd₁, hd₂⟩ :=
      exists_isGenericPath_pair (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hy hy₂
    obtain ⟨ts₁, N₁, h₁⟩ := hγ₁.exists_isCrossingTimes (ex := ex) (j • n).degree
    obtain ⟨ts₂, N₂, h₂⟩ := hγ₂.exists_isCrossingTimes (ex := ex) (j • n).degree
    obtain ⟨m, hm⟩ := exists_wallHeight_eq_one hn
    have hdeg : (j • n).degree = j * n.degree := by rw [map_nsmul, smul_eq_mul]
    have hlow : ∀ (n' : ex →₀ ℕ) (y' : ι → ℝ), Finset.univ.gcd n' = 1 →
        IsGenericOn (wallNormal n') y' → ∀ i, i * n'.degree < (j • n).degree →
          φ (PowerSeries.coeff i (F n' y')) = PowerSeries.coeff i (F' n' y') :=
      fun n' y' hn' hy' i hi => ih _ (hdeg ▸ hi) hn' hy' i rfl
    have hev : ∀ (γ : ℝ → ι → ℝ) (ts : List ℝ) (N : ℝ → ex →₀ ℕ),
        IsCrossingTimes γ (j • n).degree ts N → IsEventSeq
          (ts.map (crossingEvent (fun n' y => truncBelow (j • n).degree n' (F n' y)) γ N)) := by
      intro γ ts N h e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      refine ⟨ne_zero_of_gcd_eq_one (h.2.1 t ht).2.1,
        (constantCoeff_truncBelow (hdeg ▸ Nat.mul_pos (Nat.pos_of_ne_zero hj) ?_) _ _).trans
          (hF.1 _ _)⟩
      exact Nat.pos_of_ne_zero fun e =>
        ne_zero_of_gcd_eq_one hn ((Finsupp.degree_eq_zero_iff n).1 e)
    have e := congrArg φ (hF.coeff_add_eq hn hj hγ₁ hγ₂ h0 h1 hz₁ hz₂ hd₁ hd₂ h₁ h₂ hm)
    rw [map_add, map_add, map_coeff_eventProduct φ q (hev γ₁ ts₁ N₁ h₁),
      map_coeff_eventProduct φ q (hev γ₂ ts₂ N₂ h₂),
      map_crossingEvent_truncBelow φ hγ₁ h₁ hlow, map_crossingEvent_truncBelow φ hγ₂ h₂ hlow,
      he₁, he₂, hT₀ T hT hy₂] at e
    have e' := hF'.coeff_add_eq hn hj hγ₁ hγ₂ h0 h1 hz₁ hz₂ hd₁ hd₂ h₁ h₂ hm
    rw [he₁, he₂] at e'
    linear_combination e - e'

/-- A consistent family whose coefficients far along a direction of each hyperplane lie in the
image of an injective map has all its coefficients there. -/
theorem IsConsistentFamily.coeff_mem_range (hφ : Function.Injective φ) (q : kˣ)
    (hF' : IsConsistentFamily B (Units.map φ.toMonoidHom q) F')
    (dir : (ex →₀ ℕ) → ι → ℝ) (hdir : ∀ n, intPairing (wallNormal n) (dir n) = 0)
    (hfar : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 →
      IsGenericOn (wallNormal n) y → ∀ j ≠ 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsGenericOn (wallNormal n) (y + T • dir n) →
          PowerSeries.coeff j (F' n (y + T • dir n)) ∈ φ.range)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) (j : ℕ) :
    PowerSeries.coeff j (F' n y) ∈ φ.range := by
  induction hN : j * n.degree using Nat.strong_induction_on generalizing n y j with
  | _ N ih =>
    subst hN
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hF'.1]
    obtain ⟨T₀, hT₀⟩ := hfar n y hn hy j hj
    obtain ⟨T, hT, hy₂⟩ := hy.exists_add_smul_ge (hdir n) T₀
    obtain ⟨γ₁, γ₂, hγ₁, hγ₂, h0, h1, he₁, he₂, hz₁, hz₂, hd₁, hd₂⟩ :=
      exists_isGenericPath_pair (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hy hy₂
    obtain ⟨ts₁, N₁, h₁⟩ := hγ₁.exists_isCrossingTimes (ex := ex) (j • n).degree
    obtain ⟨ts₂, N₂, h₂⟩ := hγ₂.exists_isCrossingTimes (ex := ex) (j • n).degree
    obtain ⟨m, hm⟩ := exists_wallHeight_eq_one hn
    have hdeg : (j • n).degree = j * n.degree := by rw [map_nsmul, smul_eq_mul]
    have hpos : 0 < (j • n).degree := Nat.pos_of_ne_zero fun e =>
      smul_ne_zero hj (ne_zero_of_gcd_eq_one hn) ((Finsupp.degree_eq_zero_iff _).1 e)
    set G : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k := fun n' y' =>
      truncBelow (j • n).degree n'
        (PowerSeries.mk fun i => Function.invFun φ (PowerSeries.coeff i (F' n' y')))
    have hG : ∀ (γ : ℝ → ι → ℝ) (ts : List ℝ) (N : ℝ → ex →₀ ℕ), IsGenericPath γ →
        IsCrossingTimes γ (j • n).degree ts N → MvPowerSeries.coeff (j • n)
          (eventProduct B (Units.map φ.toMonoidHom q) (ts.map (crossingEvent
            (fun n' y => truncBelow (j • n).degree n' (F' n' y)) γ N)) m) ∈ φ.range := by
      intro γ ts N hγ h
      refine ⟨MvPowerSeries.coeff (j • n) (eventProduct B q (ts.map (crossingEvent G γ N)) m),
        ?_⟩
      rw [map_coeff_eventProduct φ q, map_crossingEvent_truncBelow φ hγ h fun n' y' hn' hy' i hi =>
        ?_]
      · rw [PowerSeries.coeff_mk]
        exact Function.invFun_eq (ih _ (hdeg ▸ hi) hn' hy' i rfl)
      · intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        refine ⟨ne_zero_of_gcd_eq_one (h.2.1 t ht).2.1,
          (constantCoeff_truncBelow hpos _ _).trans ?_⟩
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hF'.1]
        refine hφ ?_
        rw [map_one]
        exact Function.invFun_eq ⟨1, map_one φ⟩
    have e := hF'.coeff_add_eq hn hj hγ₁ hγ₂ h0 h1 hz₁ hz₂ hd₁ hd₂ h₁ h₂ hm
    rw [he₁, he₂, ← eq_sub_iff_add_eq'] at e
    rw [e]
    exact sub_mem (add_mem (hG γ₂ ts₂ N₂ hγ₂ h₂) (hT₀ T hT hy₂)) (hG γ₁ ts₁ N₁ hγ₁ h₁)

/-! ### The family of a diagram -/

namespace ScatteringDiagram

variable (𝔇 : ScatteringDiagram B k)

/-- The product of the functions of the walls through a point, read in the monomial of `n`. -/
noncomputable def wallFunctionAt (n : ex →₀ ℕ) (y : ι → ℝ) : PowerSeries k :=
  PowerSeries.mk fun j => PowerSeries.coeff j (𝔇.wallProductAt (j * n.degree) y)

omit [DecidableEq ι] in
/-- At a generic point any high enough order gives the coefficient of the wall function. -/
theorem coeff_wallFunctionAt {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) {j N : ℕ} (hj : j * n.degree ≤ N) :
    PowerSeries.coeff j (𝔇.wallFunctionAt n y) = PowerSeries.coeff j (𝔇.wallProductAt N y) := by
  rw [wallFunctionAt, PowerSeries.coeff_mk]
  exact 𝔇.coeff_wallProductAt_eq
    (fun W _ hW => hy.normal_eq hn W.normal_primitive (W.intPairing_eq_zero hW)) le_rfl hj

omit [DecidableEq ι] in
/-- The wall function at a point has constant term one. -/
theorem constantCoeff_wallFunctionAt (n : ex →₀ ℕ) (y : ι → ℝ) :
    PowerSeries.constantCoeff (𝔇.wallFunctionAt n y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wallFunctionAt, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wallProductAt]

/-- The wall functions of a consistent diagram form a consistent family. -/
theorem isConsistentFamily_wallFunctionAt (hB : ∀ i j : ex, B i j = -B j i) {q : kˣ}
    (h : 𝔇.IsQuantumConsistent q) : IsConsistentFamily B q 𝔇.wallFunctionAt := by
  refine ⟨𝔇.constantCoeff_wallFunctionAt, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
  have key : ∀ (γ : ℝ → ι → ℝ) (ts : List ℝ) (n : ℝ → ex →₀ ℕ), IsGenericPath γ →
      IsCrossingTimes γ ν.degree ts n → ∃ l, 𝔇.IsCrossingList γ ν.degree l ∧
        MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) =
          MvPowerSeries.coeff ν
            (eventProduct B q (ts.map (crossingEvent 𝔇.wallFunctionAt γ n)) m) := by
    intro γ ts n hγ hts
    obtain ⟨l, hl, he⟩ := hts.exists_isCrossingList hB 𝔇 q
    refine ⟨l, hl, ?_⟩
    rw [he]
    have hE : IsEventSeq (ts.map fun t => (n t, 𝔇.wallProductAt ν.degree (γ t),
        SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)))) := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact ⟨ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1, 𝔇.constantCoeff_wallProductAt _ _⟩
    have hE' : IsEventSeq (ts.map (crossingEvent 𝔇.wallFunctionAt γ n)) := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact ⟨ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1, 𝔇.constantCoeff_wallFunctionAt _ _⟩
    have hcut : ∀ L, IsEventSeq L → MvPowerSeries.coeff ν (eventProduct B q L m) =
        MvPowerSeries.coeff ν (eventProduct B q
          (L.map fun e => (e.1, truncBelow (ν.degree + 1) e.1 e.2.1, e.2.2)) m) := fun L hL =>
      coeff_eventProduct_congr q hL (truncBelow (ν.degree + 1))
        (fun e he => (constantCoeff_truncBelow (Nat.succ_pos _) _ _).trans (hL e he).2)
        (fun e _ j hj => by rw [coeff_truncBelow, if_pos (Nat.lt_succ_iff.2 hj)]) m le_rfl
    rw [hcut _ hE, hcut _ hE', List.map_map, List.map_map]
    refine congrArg (fun L => MvPowerSeries.coeff ν (eventProduct B q L m))
      (List.map_congr_left fun t ht => ?_)
    obtain ⟨⟨ht0, ht1⟩, hprim, -, hzero⟩ := hts.2.1 t ht
    have hgen := (hγ.2.2.2.2 t ⟨ht0.le, ht1.le⟩ _
      (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hprim)) hzero).1
    simp only [Function.comp_apply, crossingEvent, Prod.mk.injEq, true_and, and_true]
    ext j
    rw [coeff_truncBelow, coeff_truncBelow]
    split_ifs with hj
    · rw [𝔇.coeff_wallFunctionAt hprim hgen (Nat.lt_succ_iff.1 hj)]
    · rfl
  obtain ⟨l, hl, he⟩ := key γ ts n hγ hts
  obtain ⟨l', hl', he'⟩ := key γ' ts' n' hγ' hts'
  rw [← he, ← he']
  exact h γ γ' (hγ.isAdmissiblePath 𝔇) (hγ'.isAdmissiblePath 𝔇) h0 h1 ν l l' hl hl' m

end ScatteringDiagram

end Cluster
