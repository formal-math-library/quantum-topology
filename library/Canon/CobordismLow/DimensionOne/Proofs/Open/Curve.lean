import Canon.CobordismLow.DimensionOne.Proofs.Open.Path

/-!
# The maximal flow paths on a curve

At one parameter the maximal flow path through a point fills the component of the point.  It is
either injective, and then its inverse is continuous, or periodic, and then the component is
compact.

## Main results

* `CobordismLow.DimensionOne.IsTangentField.exists_maximalPath`: maximal paths.
* `CobordismLow.DimensionOne.IsTangentField.exists_componentPath`: the component of a point as
  the image of its maximal path, with the dichotomy between line and compact curve.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

/-- A connected part of a set which is open and closed in it is the component of each of its
points. -/
theorem eq_connectedComponentIn {X : Type*} [TopologicalSpace X] {A M U : Set X} {e : X}
    (hA : IsPreconnected A) (he : e ∈ A) (hAM : A ⊆ M) (hU : IsOpen U) (hUA : U ∩ M = A)
    (hcl : closure A ∩ M ⊆ A) : A = connectedComponentIn M e := by
  refine (hA.subset_connectedComponentIn he hAM).antisymm fun y hy ↦ ?_
  have hsub := connectedComponentIn_subset M e
  by_contra hyA
  obtain ⟨z, hz, hzU, hzc⟩ := isPreconnected_connectedComponentIn U (closure A)ᶜ hU
    isClosed_closure.isOpen_compl
    (fun z hz ↦ (em (z ∈ closure A)).imp (fun h ↦ (hUA.symm.subset (hcl ⟨h, hsub hz⟩)).1) id)
    ⟨e, mem_connectedComponentIn (hAM he), (hUA.symm.subset he).1⟩
    ⟨y, hy, fun h ↦ hyA (hcl ⟨h, hsub hy⟩)⟩
  exact hzc (subset_closure (hUA.subset ⟨hzU, hsub hz⟩))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E} {s : P} {γ η : ℝ → E}
  {X Y : Set ℝ}

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A flow path restricts to smaller sets. -/
theorem IsFlowPath.mono (h : IsFlowPath S v s γ X) (hY : Y ⊆ X) : IsFlowPath S v s γ Y :=
  fun x hx ↦ ⟨(h x (hY hx)).1, ((h x (hY hx)).2).mono hY⟩

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A map agreeing with a flow path is one. -/
theorem IsFlowPath.congr (h : IsFlowPath S v s γ X) (he : EqOn η γ X) :
    IsFlowPath S v s η X := fun x hx ↦ by
  rw [he hx]
  exact ⟨(h x hx).1, (h x hx).2.congr (fun y hy ↦ he hy) (he hx)⟩

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A flow path stays one after a translation of the flow time. -/
theorem IsFlowPath.comp_add (h : IsFlowPath S v s γ X) (c : ℝ) :
    IsFlowPath S v s (fun x ↦ γ (x + c)) ((fun x ↦ x + c) ⁻¹' X) := fun x hx ↦
  ⟨(h (x + c) hx).1, by
    simpa [Function.comp_def] using (h (x + c) hx).2.scomp x
      ((hasDerivWithinAt_id x ((fun x ↦ x + c) ⁻¹' X)).add_const c) (mapsTo_preimage _ X)⟩

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A flow path on two open sets is one on their union. -/
theorem IsFlowPath.union_of_isOpen (hX : IsOpen X) (hY : IsOpen Y)
    (h : IsFlowPath S v s γ X) (h' : IsFlowPath S v s γ Y) : IsFlowPath S v s γ (X ∪ Y) := by
  rintro x (hx | hx)
  · exact ⟨(h x hx).1, ((h x hx).2.hasDerivAt (hX.mem_nhds hx)).hasDerivWithinAt⟩
  · exact ⟨(h' x hx).1, ((h' x hx).2.hasDerivAt (hY.mem_nhds hx)).hasDerivWithinAt⟩

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A flow path is continuous. -/
theorem IsFlowPath.continuousOn (h : IsFlowPath S v s γ X) : ContinuousOn γ X :=
  fun x hx ↦ (h x hx).2.continuousWithinAt

/-- Through each point there is a maximal flow path, which swallows each path meeting it at the
same time. -/
theorem IsTangentField.exists_maximalPath (hv : IsTangentField S v) {e : E} (he : (e, s) ∈ S) :
    ∃ (I : Set ℝ) (γ : ℝ → E), IsOpen I ∧ IsPreconnected I ∧ (0 : ℝ) ∈ I ∧ γ 0 = e ∧
      IsFlowPath S v s γ I ∧ ∀ (J : Set ℝ) (η : ℝ → E), IsOpen J → IsPreconnected J →
        IsFlowPath S v s η J → ∀ t ∈ I, t ∈ J → η t = γ t → J ⊆ I ∧ EqOn η γ J := by
  classical
  let A : Set (Set ℝ × (ℝ → E)) :=
    {z | IsOpen z.1 ∧ IsPreconnected z.1 ∧ (0 : ℝ) ∈ z.1 ∧ z.2 0 = e ∧ IsFlowPath S v s z.2 z.1}
  have hA : A.Nonempty := by
    obtain ⟨W, δ, τ, F, -, hpW, hδ, -, -, hF, -, -⟩ := hv.exists_flowBox he
    obtain ⟨h0, hpath⟩ := hF _ ⟨hpW, he⟩
    exact ⟨(Ioo (-δ) δ, fun y ↦ F (y, (e, s))), isOpen_Ioo, isPreconnected_Ioo,
      by simp [hδ], h0, hpath⟩
  have hagree : ∀ z ∈ A, ∀ z' ∈ A, EqOn z.2 z'.2 (z.1 ∩ z'.1) := fun z hz z' hz' ↦
    (hz.2.2.2.2.mono inter_subset_left).eqOn hv
      ((hz.2.1.ordConnected.inter hz'.2.1.ordConnected).isPreconnected)
      (hz'.2.2.2.2.mono inter_subset_right) ⟨hz.2.2.1, hz'.2.2.1⟩
      (hz.2.2.2.1.trans hz'.2.2.2.1.symm)
  let I : Set ℝ := ⋃ z : A, z.1.1
  let γ : ℝ → E := fun x ↦ if h : ∃ z : A, x ∈ z.1.1 then h.choose.1.2 x else 0
  have hγ : ∀ z : A, EqOn γ z.1.2 z.1.1 := fun z x hx ↦ by
    have h : ∃ z : A, x ∈ z.1.1 := ⟨z, hx⟩
    simp only [γ, dif_pos h]
    exact hagree _ h.choose.2 _ z.2 ⟨h.choose_spec, hx⟩
  have hI : IsOpen I := isOpen_iUnion fun z ↦ z.2.1
  have hIc : IsPreconnected I :=
    isPreconnected_iUnion ⟨0, mem_iInter.2 fun z ↦ z.2.2.2.1⟩ fun z ↦ z.2.2.1
  obtain ⟨z₀, hz₀⟩ := hA
  have h0 : (0 : ℝ) ∈ I := mem_iUnion.2 ⟨⟨z₀, hz₀⟩, hz₀.2.2.1⟩
  have hγ0 : γ 0 = e := (hγ ⟨z₀, hz₀⟩ hz₀.2.2.1).trans hz₀.2.2.2.1
  have hpath : IsFlowPath S v s γ I := fun x hx ↦ by
    obtain ⟨z, hz⟩ := mem_iUnion.1 hx
    obtain ⟨hS, hd⟩ := (z.2.2.2.2.2.congr (hγ z)) x hz
    exact ⟨hS, (hd.hasDerivAt (z.2.1.mem_nhds hz)).hasDerivWithinAt⟩
  refine ⟨I, γ, hI, hIc, h0, hγ0, hpath, fun J η hJ hJc hη t htI htJ het ↦ ?_⟩
  have heq : EqOn η γ (I ∩ J) := (hη.mono inter_subset_right).eqOn hv
    (hIc.ordConnected.inter hJc.ordConnected).isPreconnected (hpath.mono inter_subset_left)
    ⟨htI, htJ⟩ het
  let ζ : ℝ → E := fun x ↦ if x ∈ I then γ x else η x
  have hζI : EqOn ζ γ I := fun x hx ↦ if_pos hx
  have hζJ : EqOn ζ η J := fun x hx ↦ by
    by_cases h : x ∈ I
    · exact (if_pos h).trans (heq ⟨h, hx⟩).symm
    · exact if_neg h
  have hmem : (I ∪ J, ζ) ∈ A := ⟨hI.union hJ, IsPreconnected.union t htI htJ hIc hJc,
    Or.inl h0, (hζI h0).trans hγ0,
    IsFlowPath.union_of_isOpen hI hJ (hpath.congr hζI) (hη.congr hζJ)⟩
  have hsub : J ⊆ I := fun x hx ↦ mem_iUnion.2 ⟨⟨_, hmem⟩, Or.inr hx⟩
  exact ⟨hsub, fun x hx ↦ heq ⟨hsub hx, hx⟩⟩

/-- The component of a point is the image of its maximal path, open and closed in the member; it
is compact, or the path is injective and brings compact parts of the member back to compact
sets of times. -/
theorem IsTangentField.exists_componentPath (hv : IsTangentField S v) {e : E}
    (he : (e, s) ∈ S) :
    ∃ (I : Set ℝ) (γ : ℝ → E), IsOpen I ∧ IsPreconnected I ∧ (0 : ℝ) ∈ I ∧ γ 0 = e ∧
      IsFlowPath S v s γ I ∧ γ '' I = connectedComponentIn {y | (y, s) ∈ S} e ∧
      (∃ U : Set E, IsOpen U ∧ U ∩ {y | (y, s) ∈ S} = γ '' I) ∧
      closure (γ '' I) ∩ {y | (y, s) ∈ S} ⊆ γ '' I ∧
      (IsCompact (γ '' I) ∨
        InjOn γ I ∧ ∀ C ⊆ {y | (y, s) ∈ S}, IsCompact C → IsCompact (I ∩ γ ⁻¹' C)) := by
  obtain ⟨I, γ, hI, hIc, h0, hγ0, hpath, hmax⟩ := hv.exists_maximalPath he
  set M : Set E := {y | (y, s) ∈ S}
  have hsubM : γ '' I ⊆ M := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hpath t ht).1
  -- near a point of the member the path reaches every point of a flow box which it meets
  have hkey : ∀ y ∈ M, ∃ (W : Set E) (τ : E → ℝ), IsOpen W ∧ y ∈ W ∧ ContinuousOn τ W ∧
      ∀ t ∈ I, γ t ∈ W → ∀ y' ∈ W ∩ M, t + (τ y' - τ (γ t)) ∈ I ∧
        γ (t + (τ y' - τ (γ t))) = y' := by
    intro y hy
    obtain ⟨W, δ, τ, F, hW, hpW, -, hτW, -, hF, hpairs, -⟩ := hv.exists_flowBox hy
    refine ⟨(fun z ↦ (z, s)) ⁻¹' W, fun z ↦ τ (z, s), hW.preimage (Continuous.prodMk_left s), hpW,
      hτW.comp (Continuous.prodMk_left s).continuousOn fun z hz ↦ hz, fun t ht htW y' hy' ↦ ?_⟩
    obtain ⟨hF0, hFpath⟩ := hF _ ⟨htW, (hpath t ht).1⟩
    obtain ⟨hd, hval⟩ := hpairs _ ⟨htW, (hpath t ht).1⟩ (y', s) ⟨hy'.1, hy'.2⟩ rfl
    have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hd
    set J := (fun x ↦ x + -t) ⁻¹' Ioo (-δ) δ
    have hJ : J = Ioo (t - δ) (t + δ) := by
      ext x
      simp only [J, mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have htJ : t ∈ J := by rw [hJ]; exact ⟨by linarith, by linarith⟩
    obtain ⟨hJI, heq⟩ := hmax J (fun x ↦ F (x + -t, (γ t, s)))
      (hJ ▸ isOpen_Ioo) (hJ ▸ isPreconnected_Ioo) (hFpath.comp_add (-t)) t ht htJ
      (by simpa using hF0)
    have hmem : t + (τ (y', s) - τ (γ t, s)) ∈ J := by
      change t + (τ (y', s) - τ (γ t, s)) + -t ∈ Ioo (-δ) δ
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hd
      exact ⟨by linarith, by linarith⟩
    refine ⟨hJI hmem, (heq hmem).symm.trans ?_⟩
    change F (t + (τ (y', s) - τ (γ t, s)) + -t, (γ t, s)) = y'
    rw [show t + (τ (y', s) - τ (γ t, s)) + -t = τ (y', s) - τ (γ t, s) by ring]
    exact hval
  have hopen : ∀ y ∈ γ '' I, ∃ W, IsOpen W ∧ y ∈ W ∧ W ∩ M ⊆ γ '' I := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨W, τ, hW, hyW, -, hreach⟩ := hkey _ (hpath t ht).1
    exact ⟨W, hW, hyW, fun y' hy' ↦ ⟨_, hreach t ht hyW y' hy'⟩⟩
  choose W hW hyW hWI using hopen
  set U : Set E := ⋃ y, ⋃ h : y ∈ γ '' I, W y h
  have hU : IsOpen U := isOpen_iUnion fun y ↦ isOpen_iUnion fun h ↦ hW y h
  have hUM : U ∩ M = γ '' I := Subset.antisymm
    (fun y ⟨hy, hyM⟩ ↦ by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
      exact hWI z hz ⟨hyz, hyM⟩)
    fun y hy ↦ ⟨mem_iUnion₂.2 ⟨y, hy, hyW y hy⟩, hsubM hy⟩
  have hclosed : closure (γ '' I) ∩ M ⊆ γ '' I := by
    rintro y ⟨hy, hyM⟩
    obtain ⟨W', τ, hW', hyW', -, hreach⟩ := hkey y hyM
    obtain ⟨_, hzW, t, ht, rfl⟩ := mem_closure_iff.1 hy W' hW' hyW'
    exact ⟨_, hreach t ht hzW y ⟨hyW', hyM⟩⟩
  have himg : γ '' I = connectedComponentIn M e :=
    eq_connectedComponentIn (hIc.image γ hpath.continuousOn) ⟨0, h0, hγ0⟩ hsubM hU hUM hclosed
  refine ⟨I, γ, hI, hIc, h0, hγ0, hpath, himg, ⟨U, hU, hUM⟩, hclosed, ?_⟩
  by_cases hinj : InjOn γ I
  · refine Or.inr ⟨hinj, fun C hCM hC ↦ ?_⟩
    classical
    let inv := Function.invFunOn γ I
    have hinv : ∀ y ∈ γ '' I, inv y ∈ I ∧ γ (inv y) = y := fun y hy ↦
      ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
    have hcont : ContinuousOn inv (γ '' I) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨W', τ, hW', hyW', hτ, hreach⟩ := hkey _ (hpath t ht).1
      have heq : ∀ᶠ y in 𝓝[γ '' I] γ t, inv y = t + (τ y - τ (γ t)) := by
        filter_upwards [inter_mem_nhdsWithin (γ '' I) (hW'.mem_nhds hyW')] with y hy
        obtain ⟨h₁, h₂⟩ := hreach t ht hyW' y ⟨hy.2, hsubM hy.1⟩
        exact hinj (hinv y hy.1).1 h₁ ((hinv y hy.1).2.trans h₂.symm)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq
        (hinj (hinv _ ⟨t, ht, rfl⟩).1 (by simpa using ht)
          ((hinv _ ⟨t, ht, rfl⟩).2.trans (by simp)))
      exact continuousWithinAt_const.add (((hτ.continuousAt (hW'.mem_nhds hyW')).continuousWithinAt
        ).sub continuousWithinAt_const)
    have hC' : IsCompact (C ∩ γ '' I) := by
      have : C ∩ γ '' I = C ∩ closure (γ '' I) := Subset.antisymm
        (inter_subset_inter_right _ subset_closure) fun y hy ↦ ⟨hy.1, hclosed ⟨hy.2, hCM hy.1⟩⟩
      rw [this]
      exact hC.inter_right isClosed_closure
    have hback : I ∩ γ ⁻¹' C = inv '' (C ∩ γ '' I) := by
      ext t
      constructor
      · rintro ⟨ht, htC⟩
        exact ⟨γ t, ⟨htC, t, ht, rfl⟩,
          hinj (hinv _ ⟨t, ht, rfl⟩).1 ht (hinv _ ⟨t, ht, rfl⟩).2⟩
      · rintro ⟨y, ⟨hyC, hy⟩, rfl⟩
        exact ⟨(hinv y hy).1, by rw [mem_preimage, (hinv y hy).2]; exact hyC⟩
    rw [hback]
    exact hC'.image_of_continuousOn (hcont.mono inter_subset_right)
  · left
    simp only [InjOn, not_forall] at hinj
    obtain ⟨t₁, ht₁, t₂, ht₂, heq, hne⟩ := hinj
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ heq.symm (Ne.symm hne) ((Ne.lt_or_gt hne).resolve_left hlt)
    set c := t₂ - t₁ with hc
    have hshift : ∀ d t t', t ∈ I → t' ∈ I → t + d = t' → γ t = γ t' →
        ∀ x, x + d ∈ I → x ∈ I ∧ γ (x + d) = γ x := by
      intro d t t' ht ht' hd hval x hx
      obtain ⟨hsub, hEq⟩ := hmax ((fun x ↦ x + d) ⁻¹' I) (fun x ↦ γ (x + d))
        (hI.preimage (continuous_add_const d))
        (hIc.ordConnected.preimage_mono (monotone_id.add_const d)).isPreconnected
        (hpath.comp_add d) t ht (show t + d ∈ I from hd ▸ ht') (by simp [hd, hval])
      exact ⟨hsub hx, hEq hx⟩
    have h₁ := hshift c t₁ t₂ ht₁ ht₂ (by simp [c]) heq
    have h₂ := hshift (-c) t₂ t₁ ht₂ ht₁ (by simp [c]) heq.symm
    have hfwd : ∀ n : ℕ, t₁ + n * c ∈ I := by
      intro n
      induction n with
      | zero => simpa using ht₁
      | succ n ih =>
        refine (h₂ (t₁ + (n + 1 : ℕ) * c) ?_).1
        convert ih using 1
        push_cast
        ring
    have hbwd : ∀ n : ℕ, t₁ - n * c ∈ I := by
      intro n
      induction n with
      | zero => simpa using ht₁
      | succ n ih =>
        refine (h₁ (t₁ - (n + 1 : ℕ) * c) ?_).1
        convert ih using 1
        push_cast
        ring
    have hcpos : 0 < c := sub_pos.2 hlt
    have huniv : ∀ x, x ∈ I := fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (|x - t₁| / c)
      rw [div_le_iff₀ hcpos] at hn
      exact hIc.ordConnected.out (hbwd n) (hfwd n)
        ⟨by linarith [neg_abs_le (x - t₁)], by linarith [le_abs_self (x - t₁)]⟩
    have hper : Function.Periodic γ c := fun x ↦ (h₁ x (huniv _)).2
    rw [eq_univ_of_forall huniv, image_univ, ← hper.image_Icc hcpos t₁]
    exact isCompact_Icc.image_of_continuousOn
      (hpath.continuousOn.mono fun x _ ↦ huniv x)

end CobordismLow.DimensionOne
