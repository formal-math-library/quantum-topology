import Canon.Algebra.Lie.LanglandsDual.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Canon.Aliases.AlgebraD

open LieAlgebra LieAlgebra.IsKilling

/-- The Killing form of an abelian Lie algebra is identically zero (`ad x = 0`). -/
theorem killingForm_eq_zero_of_isLieAbelian (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [IsLieAbelian L] : killingForm K L = 0 :=
  LieModule.traceForm_eq_zero_of_isTrivial K L L

section Killing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- Characterisation: `α_j(h_i) = a_ij`, the Cartan matrix in Frenkel's convention. -/
theorem simpleRoot_apply_simpleCoroot (b : (rootSystem H).Base) (i j : b.support) :
    j.1.1 (simpleCoroot H b i) = (cartanMatrix H b i j : K) := by
  have h := b.algebraMap_cartanMatrixIn_apply ℤ j i
  simp only [algebraMap_int_eq, eq_intCast, rootSystem_pairing_apply] at h
  exact h.symm

/-- Characterisation: `α_i(h_i) = 2`. -/
theorem simpleRoot_apply_simpleCoroot_self (b : (rootSystem H).Base) (i : b.support) :
    i.1.1 (simpleCoroot H b i) = 2 := by
  rw [simpleRoot_apply_simpleCoroot]
  simp [cartanMatrix]

/-- Characterisation: `𝔭^(i)` contains the simple root space `𝔤_{α_i}` (the line of `e_i`). -/
theorem rootSpace_subset_parabolic (b : (rootSystem H).Base) (i : b.support) :
    (rootSpace H i.1.1 : Set L) ⊆ parabolic H b i :=
  fun _ hx => (le_sup_right : _ ≤ parabolic H b i) (LieSubalgebra.subset_lieSpan hx)

/-- Characterisation: the lower Borel `𝔟₋` contains the negative simple root space `𝔤_{-α_i}`
(the line of `f_i`). -/
theorem rootSpace_neg_subset_borel (b : (rootSystem H).Base) (i : b.support) :
    (rootSpace H (-i.1.1) : Set L) ⊆ borel H b := fun _ hx =>
  (le_sup_right : _ ≤ borel H b) <| (le_iSup₂_of_le
    (f := fun (α : H.root) (_ : b.IsPos α) =>
      LieSubalgebra.lieSpan K L (rootSpace H (-α.1) : Set L))
      i.1 (RootPairing.Base.isPos_of_mem_support i.2) le_rfl) (LieSubalgebra.subset_lieSpan hx)

/-- Characterisation: `𝔪^(i)` contains `h_i^⊥ ⊆ 𝔥`. -/
theorem orthogonal_coroot_subset_levi (b : (rootSystem H).Base) (i : b.support) :
    Subtype.val '' ((LieModule.traceForm K H L).orthogonal
      (Submodule.span K {coroot i.1.1}) : Set H) ⊆ levi H b i :=
  fun _ hx => (le_sup_right : _ ≤ levi H b i) (LieSubalgebra.subset_lieSpan hx)

/-- Characterisation: the Levi subalgebra `𝔪^(i)` lies in the parabolic `𝔭^(i)`. -/
theorem levi_le_parabolic (b : (rootSystem H).Base) (i : b.support) :
    levi H b i ≤ parabolic H b i := by
  have hα : i.1.1.IsNonZero := (Finset.mem_filter.mp i.1.2).2
  have hb : borel H b ≤ parabolic H b i := le_sup_left
  have hH : H ≤ parabolic H b i := (le_sup_left : H ≤ borel H b).trans hb
  refine sup_le ?_ (LieSubalgebra.lieSpan_le.mpr ?_)
  · intro x hx
    obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    obtain ⟨c₁, c₂, c₃, rfl⟩ := (mem_sl2SubalgebraOfRoot_iff hα t he hf).mp hx
    have he' := rootSpace_subset_parabolic H b i he
    have hf' := hb (rootSpace_neg_subset_borel H b i hf)
    exact LieSubalgebra.add_mem _ (LieSubalgebra.add_mem _ (LieSubalgebra.smul_mem _ _ he')
      (LieSubalgebra.smul_mem _ _ hf'))
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _ he' hf'))
  · rintro _ ⟨y, -, rfl⟩
    exact hH y.2

/-- Characterisation: `𝔥 ⊆ 𝔪^(i)`, since `h_i ∈ 𝔰𝔩₂^(i)` and `𝔥 = K h_i ⊕ h_i^⊥`. -/
theorem LieAlgebra.IsKilling.le_levi (b : (rootSystem H).Base) (i : b.support) :
    H ≤ levi H b i := by
  have hα : i.1.1.IsNonZero := (Finset.mem_filter.mp i.1.2).2
  intro x hx
  set h : H := coroot i.1.1
  have hh : (h : L) ∈ levi H b i := by
    obtain ⟨h', e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    have hc : (h : L) = ⁅e, f⁆ := by rw [t.lie_e_f, t.h_eq_coroot hα he hf]
    refine (le_sup_left : _ ≤ levi H b i) ?_
    rw [mem_sl2SubalgebraOfRoot_iff hα t he hf]
    exact ⟨0, 0, 1, by simp [hc]⟩
  set c : K := i.1.1 ⟨x, hx⟩ / 2
  have hker : (⟨x, hx⟩ - c • h : H) ∈ (LieModule.traceForm K H L).orthogonal
      (K ∙ coroot i.1.1) := by
    rw [orthogonal_span_coroot_eq_ker]
    simp [c, h, LieModule.Weight.ker, root_apply_coroot hα]
  have hperp : ((⟨x, hx⟩ - c • h : H) : L) ∈ levi H b i :=
    (le_sup_right : _ ≤ levi H b i) (LieSubalgebra.subset_lieSpan ⟨_, hker, rfl⟩)
  have : x = ((⟨x, hx⟩ - c • h : H) : L) + c • (h : L) := by simp
  rw [this]
  exact add_mem hperp (LieSubalgebra.smul_mem _ _ hh)

/-- `𝔤_α` and `𝔤_{-α}` lie in `𝔰𝔩₂^(α)`. -/
theorem LieAlgebra.IsKilling.rootSpace_subset_sl2SubalgebraOfRoot {α : LieModule.Weight K H L}
    (hα : α.IsNonZero) :
    (rootSpace H α : Set L) ⊆ sl2SubalgebraOfRoot hα ∧
      (rootSpace H (-α) : Set L) ⊆ sl2SubalgebraOfRoot hα := by
  have h := sl2SubmoduleOfRoot_eq_sup α hα
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : y ∈ sl2SubmoduleOfRoot hα := by
      rw [h]; exact LieSubmodule.mem_sup_left (LieSubmodule.mem_sup_left hy)
    exact this
  · have : y ∈ sl2SubmoduleOfRoot hα := by
      rw [h]; exact LieSubmodule.mem_sup_left (LieSubmodule.mem_sup_right hy)
    exact this

/-- If `dim 𝔥 = 1`, a Lie subalgebra containing `𝔥`, `𝔤_α` and `𝔤_{-α}` is `𝔤`
(every nonzero root is `±α`). -/
theorem LieAlgebra.IsKilling.eq_top_of_finrank_eq_one {α : LieModule.Weight K H L}
    (hα : α.IsNonZero)
    (h1 : Module.finrank K H = 1) (S : LieSubalgebra K L) (hH : H ≤ S)
    (hpos : (rootSpace H α : Set L) ⊆ S) (hneg : (rootSpace H (-α) : Set L) ⊆ S) : S = ⊤ := by
  have hle : (⨆ β : LieModule.Weight K H L, LieModule.genWeightSpace L β).toSubmodule ≤
      S.toSubmodule := by
    rw [LieSubmodule.iSup_toSubmodule, iSup_le_iff]
    intro β y hy
    by_cases hβ : β.IsZero
    · have hy' : y ∈ rootSpace H (0 : H → K) := by rwa [← hβ.eq]
      rw [rootSpace_zero_eq K L H] at hy'
      exact hH hy'
    · have hαl : α.toLinear ≠ 0 := by
        intro h0
        apply hα
        ext x
        simpa using LinearMap.congr_fun h0 x
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' α.toLinear hαl).mp
        (by rw [Subspace.dual_finrank_eq, h1]) β.toLinear
      have hβc : (β : H → K) = c • (α : H → K) := by
        ext x
        simpa using (LinearMap.congr_fun hc x).symm
      rcases eq_neg_or_eq_of_eq_smul α β hβ c hβc with rfl | rfl
      · exact hneg hy
      · exact hpos hy
  rw [LieModule.iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule] at hle
  exact eq_top_iff.mpr fun x _ => hle (Submodule.mem_top (x := x))

/-- Test (corrected; `𝔤 = 𝔰𝔩₂`, rank one): if `dim 𝔥 = 1` then `𝔭^(i) = 𝔪^(i) = 𝔤`. -/
theorem LieAlgebra.IsKilling.parabolic_eq_top_and_levi_eq_top (b : (rootSystem H).Base)
    (i : b.support) (h1 : Module.finrank K H = 1) : parabolic H b i = ⊤ ∧ levi H b i = ⊤ := by
  have hα : i.1.1.IsNonZero := (Finset.mem_filter.mp i.1.2).2
  have hb : borel H b ≤ parabolic H b i := le_sup_left
  have hHb : H ≤ borel H b := le_sup_left
  have hsl : sl2SubalgebraOfRoot hα ≤ levi H b i := le_sup_left
  exact ⟨eq_top_of_finrank_eq_one H hα h1 _ (hHb.trans hb) (rootSpace_subset_parabolic H b i)
      (fun y hy => hb (rootSpace_neg_subset_borel H b i hy)),
    eq_top_of_finrank_eq_one H hα h1 _ (le_levi H b i)
      (fun y hy => hsl ((rootSpace_subset_sl2SubalgebraOfRoot H hα).1 hy))
      (fun y hy => hsl ((rootSpace_subset_sl2SubalgebraOfRoot H hα).2 hy))⟩

/-- `0` and the `b`-positive roots (the weights of the upper Borel `𝔥 ⊕ ⨁_{α > 0} 𝔤_α`). -/
def LieAlgebra.IsKilling.positiveWeights (b : (rootSystem H).Base) : Set (H → K) :=
  {0} ∪ {χ | ∃ α : H.root, b.IsPos α ∧ (α.1 : H → K) = χ}

/-- A sum of two `b`-positive roots that is a weight of `𝔤` is a `b`-positive root. -/
theorem LieAlgebra.IsKilling.add_mem_positiveWeights (b : (rootSystem H).Base) {χ ψ : H → K}
    (hχ : χ ∈ positiveWeights H b) (hψ : ψ ∈ positiveWeights H b)
    (hne : LieModule.genWeightSpace L (χ + ψ) ≠ ⊥) : χ + ψ ∈ positiveWeights H b := by
  rcases hχ with hχ | ⟨α, hα, rfl⟩
  · rw [Set.mem_singleton_iff.mp hχ, zero_add]; exact hψ
  rcases hψ with hψ | ⟨β, hβ, rfl⟩
  · rw [Set.mem_singleton_iff.mp hψ, add_zero]; exact Or.inr ⟨α, hα, rfl⟩
  let γ : LieModule.Weight K H L := ⟨_, hne⟩
  by_cases hγ : γ.IsZero
  · exfalso
    have hroot : (rootSystem H).root β = -(rootSystem H).root α := by
      ext h
      have := congr_fun hγ.eq h
      simp only [rootSystem_root_apply, LinearMap.neg_apply]
      simp [γ] at this
      simp [LieModule.Weight.toLinear_apply]
      linear_combination this
    rw [RootPairing.root_eq_neg_iff] at hroot
    subst hroot
    exact (RootPairing.Base.IsPos.neg_iff_not b α).mp hβ hα
  · let γ' : H.root := ⟨γ, by simpa using hγ⟩
    refine Or.inr ⟨γ', hα.add hβ ?_, rfl⟩
    ext h
    simp [γ', γ]

omit [CharZero K] in
/-- If `χ + ψ` is a weight of `𝔤` then so is `-χ + -ψ` (the negative of a weight of `𝔤`
is a weight of `𝔤`). -/
theorem LieAlgebra.IsKilling.genWeightSpace_neg_add_neg_ne_bot {χ ψ : H → K}
    (hne : LieModule.genWeightSpace L (χ + ψ) ≠ ⊥) :
    LieModule.genWeightSpace L (-χ + -ψ) ≠ ⊥ := by
  have h := (-(⟨χ + ψ, hne⟩ : LieModule.Weight K H L)).genWeightSpace_ne_bot
  have e : ((-(⟨χ + ψ, hne⟩ : LieModule.Weight K H L) : LieModule.Weight K H L) : H → K) =
      -χ + -ψ := neg_add χ ψ
  rw [e] at h
  exact h

/-- The weights of the lower Borel `𝔟₋ = 𝔥 ⊕ ⨁_{α > 0} 𝔤_{-α}`, namely `0` and the
negatives of the `b`-positive roots. -/
def LieAlgebra.IsKilling.borelWeights (b : (rootSystem H).Base) : Set (H → K) :=
  {χ | -χ ∈ positiveWeights H b}

/-- `0` is a weight of `𝔟₋`. -/
theorem LieAlgebra.IsKilling.zero_mem_borelWeights (b : (rootSystem H).Base) :
    (0 : H → K) ∈ borelWeights H b := by
  show -(0 : H → K) ∈ positiveWeights H b
  rw [neg_zero]
  exact Or.inl rfl

/-- The negative of a `b`-positive root is a weight of `𝔟₋`. -/
theorem LieAlgebra.IsKilling.neg_mem_borelWeights (b : (rootSystem H).Base) {α : H.root}
    (hα : b.IsPos α) : -(α.1 : H → K) ∈ borelWeights H b := by
  show -(-(α.1 : H → K)) ∈ positiveWeights H b
  rw [neg_neg]
  exact Or.inr ⟨α, hα, rfl⟩

/-- A sum of two weights of `𝔟₋` that is a weight of `𝔤` is a weight of `𝔟₋`. -/
theorem LieAlgebra.IsKilling.add_mem_borelWeights (b : (rootSystem H).Base) {χ ψ : H → K}
    (hχ : χ ∈ borelWeights H b) (hψ : ψ ∈ borelWeights H b)
    (hne : LieModule.genWeightSpace L (χ + ψ) ≠ ⊥) : χ + ψ ∈ borelWeights H b := by
  show -(χ + ψ) ∈ positiveWeights H b
  rw [neg_add]
  exact add_mem_positiveWeights H b hχ hψ (genWeightSpace_neg_add_neg_ne_bot H hne)

/-- `𝔥 ⊕ ⨁_{α > 0} 𝔤_{-α}`, as a Lie subalgebra. -/
def LieAlgebra.IsKilling.borelUpper (b : (rootSystem H).Base) : LieSubalgebra K L :=
  { (⨆ χ ∈ borelWeights H b, LieModule.genWeightSpace L χ : LieSubmodule K H L).toSubmodule with
    lie_mem' := by
      intro x y hx hy
      simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, LieSubmodule.mem_toSubmodule] at hx hy ⊢
      rw [← iSup_subtype''] at hx hy ⊢
      refine LieSubmodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) hx ?_ ?_ ?_
      · rintro ⟨χ, hχ⟩ x hx
        refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) hy ?_ ?_ ?_
        · rintro ⟨ψ, hψ⟩ y hy
          have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
          by_cases hne : LieModule.genWeightSpace L (χ + ψ) = ⊥
          · rw [hne, LieSubmodule.mem_bot] at hxy
            rw [hxy]; exact zero_mem _
          · exact LieSubmodule.mem_iSup_of_mem
              (⟨χ + ψ, add_mem_borelWeights H b hχ hψ hne⟩ : borelWeights H b) hxy
        · simp
        · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
      · simp
      · intro x₁ x₂ h₁ h₂; rw [add_lie]; exact add_mem h₁ h₂ }

/-- Characterisation (upper bound): `𝔟₋ ⊆ 𝔥 ⊕ ⨁_{α > 0} 𝔤_{-α}`. -/
theorem LieAlgebra.IsKilling.borel_le (b : (rootSystem H).Base) :
    (borel H b).toSubmodule ≤
      (⨆ χ ∈ borelWeights H b, LieModule.genWeightSpace L χ : LieSubmodule K H L).toSubmodule := by
  show borel H b ≤ borelUpper H b
  refine sup_le (fun x hx => ?_) (iSup₂_le fun α hα => LieSubalgebra.lieSpan_le.mpr ?_)
  · have hx' : x ∈ rootSpace H (0 : H → K) := by
      rw [rootSpace_zero_eq K L H]; exact hx
    exact LieSubmodule.mem_iSup_of_mem (i := (0 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := zero_mem_borelWeights H b) hx')
  · intro x hx
    exact LieSubmodule.mem_iSup_of_mem (i := -(α.1 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := neg_mem_borelWeights H b hα) hx)

/-- Characterisation (upper bound): for a `b`-positive root `β`, `𝔤_β ∩ 𝔟₋ = 0`; in particular
`𝔟₋ ≠ 𝔤`, and `𝔟₋` is not the upper Borel (which contains `𝔤_β`). -/
theorem LieAlgebra.IsKilling.rootSpace_inf_borel_eq_bot (b : (rootSystem H).Base)
    {β : H.root} (hβ : b.IsPos β) :
    (rootSpace H (β.1 : H → K)).toSubmodule ⊓ (borel H b).toSubmodule = ⊥ := by
  have hnot : (β.1 : H → K) ∉ borelWeights H b := by
    intro hmem
    rcases (show -(β.1 : H → K) ∈ positiveWeights H b from hmem) with h | ⟨α, hα, h⟩
    · have hβ0 : β.1.IsNonZero := (Finset.mem_filter.mp β.2).2
      exact hβ0 (by ext x; simpa using congr_fun (Set.mem_singleton_iff.mp h) x)
    · have hroot : (rootSystem H).root α = -(rootSystem H).root β := by
        ext h'
        simpa [LieModule.Weight.toLinear_apply] using congr_fun h h'
      rw [RootPairing.root_eq_neg_iff] at hroot
      subst hroot
      exact (RootPairing.Base.IsPos.neg_iff_not b β).mp hα hβ
  have hd := (LieModule.iSupIndep_genWeightSpace K H L).disjoint_biSup hnot
  rw [← LieSubmodule.disjoint_toSubmodule] at hd
  exact disjoint_iff.mp (hd.mono_right (borel_le H b))

/-- Characterisation (upper bound): every element of `𝔪^(i)` commutes with `ker α_i ⊆ 𝔥`, so
`𝔪^(i)` lies in the centraliser of `ker α_i`, which is `𝔥 ⊕ 𝔤_{α_i} ⊕ 𝔤_{-α_i}`. -/
theorem LieAlgebra.IsKilling.lie_eq_zero_of_mem_levi (b : (rootSystem H).Base) (i : b.support)
    {x : L} (hx : x ∈ levi H b i) (h : H) (hh : i.1.1 h = 0) : ⁅(h : L), x⁆ = 0 := by
  have hα : i.1.1.IsNonZero := (Finset.mem_filter.mp i.1.2).2
  let C : LieSubalgebra K L :=
    { carrier := {y | ⁅(h : L), y⁆ = 0}
      add_mem' := fun {a c} ha hc => by simp_all [lie_add]
      zero_mem' := by simp
      smul_mem' := fun t a ha => by simp_all [lie_smul]
      lie_mem' := fun {a c} ha hc => by
        change ⁅(h : L), a⁆ = 0 at ha
        change ⁅(h : L), c⁆ = 0 at hc
        change ⁅(h : L), ⁅a, c⁆⁆ = 0
        rw [leibniz_lie, ha, hc, zero_lie, lie_zero, add_zero] }
  suffices levi H b i ≤ C from this hx
  refine sup_le ?_ (LieSubalgebra.lieSpan_le.mpr ?_)
  · intro y hy
    obtain ⟨h', e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    obtain ⟨c₁, c₂, c₃, rfl⟩ := (mem_sl2SubalgebraOfRoot_iff hα t he hf).mp hy
    have he' : e ∈ C := by
      show ⁅(h : L), e⁆ = 0
      rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace he, hh, zero_smul]
    have hf' : f ∈ C := by
      show ⁅(h : L), f⁆ = 0
      rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hf]; simp [hh]
    exact C.add_mem (C.add_mem (C.smul_mem _ he') (C.smul_mem _ hf'))
      (C.smul_mem _ (C.lie_mem he' hf'))
  · rintro _ ⟨y, -, rfl⟩
    show ⁅(h : L), (y : L)⁆ = 0
    rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]

/-- Characterisation (upper bound): a root space `𝔤_β` with `β` not vanishing on `ker α_i` (for
instance `β = α_j`, `j ≠ i`, in rank at least two) meets `𝔪^(i)` only in `0`. -/
theorem LieAlgebra.IsKilling.eq_zero_of_mem_rootSpace_of_mem_levi (b : (rootSystem H).Base)
    (i : b.support) {β : H → K} {h : H} (hh : i.1.1 h = 0) (hβ : β h ≠ 0) {x : L}
    (hxβ : x ∈ rootSpace H β) (hx : x ∈ levi H b i) : x = 0 := by
  have := lie_eq_zero_of_mem_levi H b i hx h hh
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hxβ] at this
  exact (smul_eq_zero.mp this).resolve_left hβ

/-- `0`, the `b`-positive roots and `-α_i` (the weights of the upper Borel and `-α_i`:
the negatives of the weights of `𝔭^(i)`). -/
def LieAlgebra.IsKilling.positiveParabolicWeights (b : (rootSystem H).Base) (i : b.support) :
    Set (H → K) :=
  positiveWeights H b ∪ {-(i.1.1 : H → K)}

/-- `-α_i` plus `0` or a `b`-positive root, if a weight of `𝔤`, is `0`, a `b`-positive
root or `-α_i`. -/
theorem LieAlgebra.IsKilling.neg_simpleRoot_add_mem_positiveParabolicWeights
    (b : (rootSystem H).Base)
    (i : b.support) {ψ : H → K} (hψ : ψ ∈ positiveWeights H b)
    (hne : LieModule.genWeightSpace L (-(i.1.1 : H → K) + ψ) ≠ ⊥) :
    -(i.1.1 : H → K) + ψ ∈ positiveParabolicWeights H b i := by
  rcases hψ with hψ | ⟨α, hα, rfl⟩
  · rw [Set.mem_singleton_iff.mp hψ, add_zero]; exact Or.inr rfl
  let γ : LieModule.Weight K H L := ⟨_, hne⟩
  by_cases hγ : γ.IsZero
  · refine Or.inl (Or.inl ?_)
    simpa [γ] using hγ.eq
  · let γ' : H.root := ⟨γ, by simpa using hγ⟩
    refine Or.inl (Or.inr ⟨γ', hα.sub i.2 ?_, rfl⟩)
    ext h
    simp [γ', γ, LieModule.Weight.toLinear_apply]
    ring

/-- A sum of two elements of `positiveParabolicWeights` that is a weight of `𝔤` is in
`positiveParabolicWeights` (`-2α_i` is not a weight). -/
theorem LieAlgebra.IsKilling.add_mem_positiveParabolicWeights (b : (rootSystem H).Base)
    (i : b.support) {χ ψ : H → K} (hχ : χ ∈ positiveParabolicWeights H b i)
    (hψ : ψ ∈ positiveParabolicWeights H b i)
    (hne : LieModule.genWeightSpace L (χ + ψ) ≠ ⊥) :
    χ + ψ ∈ positiveParabolicWeights H b i := by
  have hα : i.1.1.IsNonZero := (Finset.mem_filter.mp i.1.2).2
  rcases hχ with hχ | hχ <;> rcases hψ with hψ | hψ
  · exact Or.inl (add_mem_positiveWeights H b hχ hψ hne)
  · rw [Set.mem_singleton_iff.mp hψ, add_comm] at hne ⊢
    exact neg_simpleRoot_add_mem_positiveParabolicWeights H b i hχ hne
  · rw [Set.mem_singleton_iff.mp hχ] at hne ⊢
    exact neg_simpleRoot_add_mem_positiveParabolicWeights H b i hψ hne
  · exfalso
    rw [Set.mem_singleton_iff.mp hχ, Set.mem_singleton_iff.mp hψ] at hne
    apply hne
    have h2 := rootSpace_two_smul (-i.1.1) hα.neg
    rwa [LieModule.Weight.coe_neg, two_nsmul] at h2

/-- The weights of `𝔭^(i) = 𝔟₋ ⊕ 𝔤_{α_i}`, namely those of `𝔟₋` and `α_i`. -/
def LieAlgebra.IsKilling.parabolicWeights (b : (rootSystem H).Base) (i : b.support) :
    Set (H → K) :=
  {χ | -χ ∈ positiveParabolicWeights H b i}

/-- A weight of `𝔟₋` is a weight of `𝔭^(i)`. -/
theorem LieAlgebra.IsKilling.borelWeights_subset_parabolicWeights (b : (rootSystem H).Base)
    (i : b.support) : borelWeights H b ⊆ parabolicWeights H b i :=
  fun _ hχ => Or.inl hχ

/-- `α_i` is a weight of `𝔭^(i)`. -/
theorem LieAlgebra.IsKilling.simpleRoot_mem_parabolicWeights (b : (rootSystem H).Base)
    (i : b.support) : (i.1.1 : H → K) ∈ parabolicWeights H b i := by
  show -(i.1.1 : H → K) ∈ positiveParabolicWeights H b i
  exact Or.inr rfl

/-- A sum of two weights of `𝔭^(i)` that is a weight of `𝔤` is a weight of `𝔭^(i)`
(`2α_i` is not a weight). -/
theorem LieAlgebra.IsKilling.add_mem_parabolicWeights (b : (rootSystem H).Base) (i : b.support)
    {χ ψ : H → K} (hχ : χ ∈ parabolicWeights H b i) (hψ : ψ ∈ parabolicWeights H b i)
    (hne : LieModule.genWeightSpace L (χ + ψ) ≠ ⊥) : χ + ψ ∈ parabolicWeights H b i := by
  show -(χ + ψ) ∈ positiveParabolicWeights H b i
  rw [neg_add]
  exact add_mem_positiveParabolicWeights H b i hχ hψ (genWeightSpace_neg_add_neg_ne_bot H hne)

/-- `𝔟₋ ⊕ 𝔤_{α_i}`, as a Lie subalgebra. -/
def LieAlgebra.IsKilling.parabolicUpper (b : (rootSystem H).Base) (i : b.support) :
    LieSubalgebra K L :=
  { (⨆ χ ∈ parabolicWeights H b i, LieModule.genWeightSpace L χ :
      LieSubmodule K H L).toSubmodule with
    lie_mem' := by
      intro x y hx hy
      simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, LieSubmodule.mem_toSubmodule] at hx hy ⊢
      rw [← iSup_subtype''] at hx hy ⊢
      refine LieSubmodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) hx ?_ ?_ ?_
      · rintro ⟨χ, hχ⟩ x hx
        refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) hy ?_ ?_ ?_
        · rintro ⟨ψ, hψ⟩ y hy
          have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
          by_cases hne : LieModule.genWeightSpace L (χ + ψ) = ⊥
          · rw [hne, LieSubmodule.mem_bot] at hxy
            rw [hxy]; exact zero_mem _
          · exact LieSubmodule.mem_iSup_of_mem
              (⟨χ + ψ, add_mem_parabolicWeights H b i hχ hψ hne⟩ : parabolicWeights H b i) hxy
        · simp
        · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
      · simp
      · intro x₁ x₂ h₁ h₂; rw [add_lie]; exact add_mem h₁ h₂ }

/-- Characterisation (upper bound): `𝔭^(i) ⊆ 𝔥 ⊕ ⨁_{α > 0} 𝔤_{-α} ⊕ 𝔤_{α_i}`. -/
theorem LieAlgebra.IsKilling.parabolic_le (b : (rootSystem H).Base) (i : b.support) :
    (parabolic H b i).toSubmodule ≤
      (⨆ χ ∈ parabolicWeights H b i, LieModule.genWeightSpace L χ :
        LieSubmodule K H L).toSubmodule := by
  show parabolic H b i ≤ parabolicUpper H b i
  refine sup_le (fun x hx => ?_) (LieSubalgebra.lieSpan_le.mpr fun x hx => ?_)
  · have hx' := borel_le H b hx
    change x ∈ (⨆ χ ∈ parabolicWeights H b i, LieModule.genWeightSpace L χ :
      LieSubmodule K H L)
    simp only [LieSubmodule.mem_toSubmodule] at hx'
    rw [← iSup_subtype''] at hx' ⊢
    refine LieSubmodule.iSup_induction _ (motive := fun x => x ∈ _) hx' ?_ (zero_mem _)
      (fun _ _ => add_mem)
    rintro ⟨χ, hχ⟩ y hy
    exact LieSubmodule.mem_iSup_of_mem
      (⟨χ, borelWeights_subset_parabolicWeights H b i hχ⟩ : parabolicWeights H b i) hy
  · exact LieSubmodule.mem_iSup_of_mem (i := (i.1.1 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := simpleRoot_mem_parabolicWeights H b i) hx)

/-- Characterisation (upper bound): for a `b`-positive root `β ≠ α_i`, `𝔤_β ∩ 𝔭^(i) = 0`; in
rank at least two (`β = α_j`, `j ≠ i`), `𝔭^(i) ≠ 𝔤`, and `𝔭^(i)` is not the parabolic generated
by the upper Borel and `𝔤_{-α_i}` (which contains `𝔤_β`). -/
theorem LieAlgebra.IsKilling.rootSpace_inf_parabolic_eq_bot (b : (rootSystem H).Base)
    (i : b.support) {β : H.root} (hβ : b.IsPos β) (hβi : β ≠ i.1) :
    (rootSpace H (β.1 : H → K)).toSubmodule ⊓ (parabolic H b i).toSubmodule = ⊥ := by
  have hnot : (β.1 : H → K) ∉ parabolicWeights H b i := by
    intro hmem
    rcases (show -(β.1 : H → K) ∈ positiveParabolicWeights H b i from hmem) with
      (h | ⟨α, hα, h⟩) | h
    · have hβ0 : β.1.IsNonZero := (Finset.mem_filter.mp β.2).2
      exact hβ0 (by ext x; simpa using congr_fun (Set.mem_singleton_iff.mp h) x)
    · have hroot : (rootSystem H).root α = -(rootSystem H).root β := by
        ext h'
        simpa [LieModule.Weight.toLinear_apply] using congr_fun h h'
      rw [RootPairing.root_eq_neg_iff] at hroot
      subst hroot
      exact (RootPairing.Base.IsPos.neg_iff_not b β).mp hα hβ
    · apply hβi
      have hw : β.1 = i.1.1 := LieModule.Weight.ext fun x => by
        simpa using congr_fun (Set.mem_singleton_iff.mp h) x
      exact Subtype.ext hw
  have hd := (LieModule.iSupIndep_genWeightSpace K H L).disjoint_biSup hnot
  rw [← LieSubmodule.disjoint_toSubmodule] at hd
  exact disjoint_iff.mp (hd.mono_right (parabolic_le H b i))

end Killing

section Weyl

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- Characterisation: each reflection `s_i(λ) = λ - ⟨λ, α_i^∨⟩ α_i` (in particular each simple
reflection) acts on `M = 𝔥*` through Mathlib's Weyl group `P.weylGroup`. -/
theorem RootPairing.reflection_mem_range_weylGroup_weightHom (P : RootPairing ι R M N) (i : ι) :
    P.reflection i ∈ MonoidHom.range ((RootPairing.Equiv.weightHom P).domRestrict P.weylGroup) ∧
      ∀ x, P.reflection i x = x - P.toLinearMap x (P.coroot i) • P.root i := by
  rw [RootPairing.range_weylGroup_weightHom]
  exact ⟨Subgroup.subset_closure ⟨i, rfl⟩, fun x => P.reflection_apply i x⟩

/-- Characterisation: every element of `W ⊆ GL(𝔥*)` permutes the roots, so `W` is not all of
`GL(𝔥*)`. -/
theorem RootPairing.exists_root_eq_of_mem_range_weylGroup_weightHom (P : RootPairing ι R M N)
    {w : M ≃ₗ[R] M}
    (hw : w ∈ MonoidHom.range ((RootPairing.Equiv.weightHom P).domRestrict P.weylGroup))
    (i : ι) : ∃ j, w (P.root i) = P.root j := by
  obtain ⟨⟨g, -⟩, rfl⟩ := hw
  exact ⟨g.indexEquiv i, by simpa using congrFun g.root_weightMap i⟩

/-- Degenerate case: with no roots (a torus) the Weyl group is trivial. -/
theorem RootPairing.weylGroup_eq_bot_of_isEmpty [IsEmpty ι] (P : RootPairing ι R M N) :
    P.weylGroup = ⊥ := by
  rw [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]

/-- Characterisation: `P` is Langlands dual to its flip (the dual root datum). -/
theorem RootPairing.isLanglandsDual_flip (P : RootPairing ι R M N) : P.IsLanglandsDual P.flip :=
  ⟨RootPairing.Equiv.id _⟩

/-- Characterisation: the flip is Langlands dual to `P` (duality is involutive). -/
theorem RootPairing.flip_isLanglandsDual (P : RootPairing ι R M N) : P.flip.IsLanglandsDual P :=
  ⟨RootPairing.Equiv.id P⟩

variable {ι' M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- An isomorphism `Q ≅ P.flip` gives an isomorphism `P ≅ Q.flip` (transpose the weight
and coweight maps). -/
def RootPairing.Equiv.flipSymm {P : RootPairing ι R M N} {Q : RootPairing ι' R M' N'}
    (g : RootPairing.Equiv Q P.flip) : RootPairing.Equiv P Q.flip where
  weightMap := g.coweightMap
  coweightMap := g.weightMap
  indexEquiv := g.indexEquiv.symm
  weight_coweight_transpose := by
    ext y x
    simpa using (LinearMap.congr_fun₂ g.weight_coweight_transpose x y).symm
  root_weightMap := g.coroot_coweightMap
  coroot_coweightMap := g.root_weightMap
  bijective_weightMap := g.bijective_coweightMap
  bijective_coweightMap := g.bijective_weightMap

/-- Characterisation: Langlands duality is symmetric. -/
theorem RootPairing.isLanglandsDual_comm (P : RootPairing ι R M N) (Q : RootPairing ι' R M' N') :
    P.IsLanglandsDual Q ↔ Q.IsLanglandsDual P :=
  ⟨fun ⟨g⟩ => ⟨g.flipSymm⟩, fun ⟨g⟩ => ⟨g.flipSymm⟩⟩

end Weyl

section RankOne

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def rootDatumSL2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

/-- The root datum of `PGL₂`: `X = Y = ℤ`, roots `±1`, coroots `±2`, indexed by `ℤˣ`. -/
def rootDatumPGL2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 1 one_ne_zero
  coroot := unitsScale 2 two_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

/-- The root data of `SL₂` and `PGL₂` are Langlands dual. -/
theorem rootDatumSL2_isLanglandsDual_rootDatumPGL2 :
    rootDatumSL2.IsLanglandsDual rootDatumPGL2 :=
  ⟨{ weightMap := LinearMap.id
     coweightMap := LinearMap.id
     indexEquiv := _root_.Equiv.refl ℤˣ
     weight_coweight_transpose := by
       ext
       simp [rootDatumSL2, rootDatumPGL2]
     root_weightMap := by ext u; simp [rootDatumSL2, rootDatumPGL2]
     coroot_coweightMap := by ext u; simp [rootDatumSL2, rootDatumPGL2]
     bijective_weightMap := Function.bijective_id
     bijective_coweightMap := Function.bijective_id }⟩

/-- Non-instance: `SL₂` is not self-dual; a `ℤ`-linear map cannot send the root `2` to a root
`±1` of the dual. -/
theorem not_rootDatumSL2_isLanglandsDual_self : ¬ rootDatumSL2.IsLanglandsDual rootDatumSL2 := by
  rintro ⟨e⟩
  have h := congrFun e.root_weightMap 1
  simp only [Function.comp_apply] at h
  have h2 : e.weightMap (rootDatumSL2.root 1) = 2 * e.weightMap 1 := by
    rw [← smul_eq_mul, ← map_smul]; simp [rootDatumSL2]
  rw [h2] at h
  rcases units_int_cases (e.indexEquiv 1) with h' | h' <;>
    simp [h', rootDatumSL2, RootPairing.flip] at h <;> omega

end RankOne

/-- The Langlands dual of type `Bₙ` is type `Cₙ`. -/
theorem toLanglandsDualLieAlgebra_B (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.ToLanglandsDualLieAlgebra R (CartanMatrix.B n) = CartanMatrix.cₙ R n := by
  show Matrix.ToLieAlgebra R (CartanMatrix.B n).transpose = Matrix.ToLieAlgebra R (CartanMatrix.C n)
  rw [CartanMatrix.B_transpose]

/-- Type `Aₙ` (`𝔰𝔩_{n+1}`) is self-dual. -/
theorem toLanglandsDualLieAlgebra_A (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.ToLanglandsDualLieAlgebra R (CartanMatrix.A n) = CartanMatrix.aₙ R n := by
  show Matrix.ToLieAlgebra R (CartanMatrix.A n).transpose = Matrix.ToLieAlgebra R (CartanMatrix.A n)
  rw [CartanMatrix.A_transpose]

/-- Characterisation: the Langlands dual of the Langlands dual is the original Lie algebra. -/
theorem toLanglandsDualLieAlgebra_transpose (R : Type*) [CommRing R] {B : Type*} [DecidableEq B]
    (A : Matrix B B ℤ) :
    Matrix.ToLanglandsDualLieAlgebra R A.transpose = Matrix.ToLieAlgebra R A := by
  show Matrix.ToLieAlgebra R A.transpose.transpose = Matrix.ToLieAlgebra R A
  rw [Matrix.transpose_transpose]

section Orbit

variable {W B : Type*} [Group W] [MulAction W B]

/-- A finitely supported multiplicity function is bounded on every orbit. -/
theorem Finsupp.bddAbove_range_apply_smul (A : B →₀ ℕ) (x : B) :
    BddAbove (Set.range fun w : W => A (w • x)) := by
  refine ⟨A.support.sup A, ?_⟩
  rintro _ ⟨w, rfl⟩
  by_cases h : w • x ∈ A.support
  · exact Finset.le_sup h
  · rw [Finsupp.mem_support_iff, not_not] at h
    simp [h]

/-- Characterisation: the multiset of `W`-translates contains `A`. -/
theorem Finsupp.le_orbitSaturation (A : B →₀ ℕ) (x : B) : A x ≤ A.orbitSaturation W x :=
  le_ciSup_of_le (Finsupp.bddAbove_range_apply_smul A x) 1 (by simp)

/-- Characterisation: the multiset of `W`-translates is `W`-stable. -/
theorem Finsupp.orbitSaturation_smul (A : B →₀ ℕ) (w : W) (x : B) :
    A.orbitSaturation W (w • x) = A.orbitSaturation W x := by
  simp only [Finsupp.orbitSaturation, smul_smul]
  show sSup (Set.range fun v : W => A ((v * w) • x)) = sSup (Set.range fun v : W => A (v • x))
  congr 1
  exact (Equiv.mulRight w).surjective.range_comp (fun v => A (v • x))

/-- Characterisation (minimality): the multiset of `W`-translates is the least `W`-invariant
function above `A`. -/
theorem Finsupp.orbitSaturation_le (A : B →₀ ℕ) (m : B → ℕ) (hm : ∀ (w : W) y, m (w • y) = m y)
    (hA : ∀ y, A y ≤ m y) (x : B) : A.orbitSaturation W x ≤ m x :=
  ciSup_le fun w => (hA _).trans (hm w x).le

/-- Degenerate case: the multiset of `W`-translates of the empty multiset is empty. -/
theorem Finsupp.orbitSaturation_zero : (0 : B →₀ ℕ).orbitSaturation W = 0 := by
  funext x
  simp [Finsupp.orbitSaturation]

end Orbit

/-- Value: for `W = ℤˣ` acting on `ℤ` and `A = 3·[1] + 1·[-1]`, the multiplicity of `-1` among the
`W`-translates is `max(1, 3) = 3`, neither `1` (no saturation) nor `4` (sum over the orbit). -/
theorem Finsupp.orbitSaturation_units_int :
    (Finsupp.single (1 : ℤ) 3 + Finsupp.single (-1) 1).orbitSaturation ℤˣ (-1) = 3 := by
  unfold Finsupp.orbitSaturation
  apply le_antisymm
  · refine ciSup_le fun u => ?_
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]
  · refine le_ciSup_of_le (Finsupp.bddAbove_range_apply_smul _ _) (-1) ?_
    simp [Units.smul_def]

/-- Degenerate case: on a torus (a commutative group, no roots) inversion is a Chevalley
involution. -/
theorem MulEquiv.isChevalleyInvolution_inv (G : Type*) [CommGroup G] :
    MulEquiv.IsChevalleyInvolution (⊤ : Subgroup G) (fun e : Empty => e.elim) (fun e => e.elim)
      (MulEquiv.inv G) where
  involutive g := inv_inv g
  apply_eq_inv _ _ := rfl
  mem_iff e := e.elim

/-- Non-instance: the identity of the torus `ℤ` (written multiplicatively) is not a Chevalley
involution. -/
theorem MulEquiv.not_isChevalleyInvolution_refl :
    ¬ MulEquiv.IsChevalleyInvolution (⊤ : Subgroup (Multiplicative ℤ)) (fun e : Empty => e.elim)
      (fun e => e.elim) (MulEquiv.refl _) := by
  intro h
  have h1 := h.apply_eq_inv (Multiplicative.ofAdd 1) (Subgroup.mem_top _)
  rw [MulEquiv.refl_apply] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by simp)

/-- The test group `SL₂(ℚ)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℚ

/-- The diagonal torus of `SL₂(ℚ)`. -/
def diagSL2 : Subgroup SL2 where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, h2]

/-- The upper unipotent subgroup (root subgroup of the simple root) of `SL₂(ℚ)`. -/
def upperSL2 : Subgroup SL2 where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, ha3,
      hb1, hb2, hb3]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨h1, h2, h3⟩
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, h2, h3]

/-- The lower unipotent subgroup (opposite root subgroup) of `SL₂(ℚ)`. -/
def lowerSL2 : Subgroup SL2 where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 0 1 = 0}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, ha3,
      hb1, hb2, hb3]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨h1, h2, h3⟩
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, h2, h3]

/-- The Weyl element `w = [[0, 1], [-1, 0]]` of `SL₂(ℚ)`. -/
def wSL2 : SL2 := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- `w g w⁻¹ = [[g₁₁, -g₁₀], [-g₀₁, g₀₀]]`, entrywise. -/
theorem conj_wSL2_apply (g : SL2) :
    MulAut.conj wSL2 g 0 0 = g 1 1 ∧ MulAut.conj wSL2 g 0 1 = -g 1 0 ∧
      MulAut.conj wSL2 g 1 0 = -g 0 1 ∧ MulAut.conj wSL2 g 1 1 = g 0 0 := by
  have hw : ((wSL2 : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; -1, 0] := rfl
  simp [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    hw, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- On `SL₂(ℚ)`, `g ↦ w g w⁻¹ = (gᵀ)⁻¹` is a Chevalley involution for the diagonal torus
(acting there by `t ↦ t⁻¹`) and the upper and lower unipotent subgroups. -/
theorem isChevalleyInvolution_conj_wSL2 :
    MulEquiv.IsChevalleyInvolution diagSL2 (fun _ : Unit => upperSL2) (fun _ => lowerSL2)
      (MulAut.conj wSL2) where
  involutive g := Matrix.SpecialLinearGroup.ext _ _ (by
    simp only [Fin.forall_fin_two, conj_wSL2_apply, neg_neg, and_self])
  apply_eq_inv t ht := by
    obtain ⟨h1, h2⟩ := ht
    refine Matrix.SpecialLinearGroup.ext _ _ ?_
    simp only [Fin.forall_fin_two, conj_wSL2_apply]
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, h2]
  mem_iff _ g := by
    show (g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0) ↔ (MulAut.conj wSL2 g 0 0 = 1 ∧
      MulAut.conj wSL2 g 1 1 = 1 ∧ MulAut.conj wSL2 g 0 1 = 0)
    rw [(conj_wSL2_apply g).1, (conj_wSL2_apply g).2.1, (conj_wSL2_apply g).2.2.2, neg_eq_zero]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩

namespace AliasAgreement.AlgebraD
open Bundle TensorProduct Coalgebra

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: rt-def-killing-form. -/
theorem killingForm_agreement (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    killingForm K L = LieModule.traceForm K L L ∧
      (∀ x y : L, killingForm K L x y =
        LinearMap.trace K L (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y)) ∧
      (∀ x y : L, killingForm K L x y = killingForm K L y x) ∧
      (∀ x y z : L, killingForm K L ⁅x, y⁆ z = killingForm K L x ⁅y, z⁆) ∧
      ([CharZero K] → [LieAlgebra.IsSimple K L] → (killingForm K L).Nondegenerate) := by
  first
  | exact Aliases.AlgebraD.killingForm_agreement
      (K := K)
      (L := L)
  | exact Aliases.AlgebraD.killingForm_agreement
      (K := K)
      (L := L) ..
  | (apply Aliases.AlgebraD.killingForm_agreement <;> assumption)

end AliasAgreement.AlgebraD
