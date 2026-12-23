import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DGHom.Obstruction
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.RingTheory.LeftInverseResidues
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Vanishing at the closed points lifts cocycles

Let `F` be a semifree module over a connective algebra `R` with finitely many generators of
degree `q`.  If the homology of degree `q` of its base change to every residue field of `H₀(R)`
at a maximal ideal vanishes, the cocycles on the generators of degree `q` with values in the
homology of any module are coboundaries.

* `DerivedGeometry.SemifreeModule.residueMap`: the map to a residue field.
* `DerivedGeometry.SemifreeModule.liftsCocycles_of_factor`: lifting from factorisations over `H₀`.
* `DerivedGeometry.SemifreeModule.liftsCocycles_of_residue_vanishing`: the criterion.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)

/-- The map of a connective algebra to a residue field of its `H₀`. -/
noncomputable def residueMap (m : Ideal R.zeroHomology) :
    R ⟶ ofAlgebra k (R.zeroHomology ⧸ m) :=
  toHomologyAlgebra hR ≫ ofAlgebraMap (Ideal.Quotient.mkₐ k m)

variable (F : SemifreeModule R.obj)

/-- The class of the part of degree zero of a coefficient. -/
noncomputable def coeffClass : R.obj.carrier →ₐ[k] R.zeroHomology :=
  (toZeroHomology R).comp (zeroPartHom hR)

/-- The differential of a generator, with the coefficients in `H₀`. -/
noncomputable def classDifferential (i : F.basis) : F.basis →₀ R.zeroHomology :=
  (F.differential i).mapRange (coeffClass hR) (map_zero (coeffClass hR))

/-- The differential of the base change to `H₀`. -/
noncomputable def classD :
    (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] F.basis →₀ R.zeroHomology :=
  Finsupp.linearCombination R.zeroHomology (F.classDifferential hR)

theorem classD_single (i : F.basis) :
    F.classD hR (Finsupp.single i 1) = F.classDifferential hR i :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem classD_classD (x : F.basis →₀ R.zeroHomology) : F.classD hR (F.classD hR x) = 0 := by
  let E : (F.basis →₀ R.zeroHomology) →+ (F.basis →₀ R.zeroHomology) :=
    extendD (ofAlgebra k R.zeroHomology).obj (F.classDifferential hR)
  have h : (F.classD hR).toAddMonoidHom = E := Finsupp.addHom_ext fun i c => by
    refine (Finsupp.linearCombination_single _ _ _).trans (Eq.trans ?_
      (extendD_single (A := (ofAlgebra k R.zeroHomology).obj) (F.classDifferential hR) i c).symm)
    rw [show Twist.twist (ofAlgebra k R.zeroHomology).obj c = c from
      (Twist.twist_apply (mem_degreeZeroDeg_zero c)).trans (by simp)]
    exact (add_eq_right.2 (Finsupp.single_zero i)).symm
  exact ((DFunLike.congr_fun h _).trans (congrArg E (DFunLike.congr_fun h x))).trans
    ((F.baseChange (toHomologyAlgebra hR).hom).toDGModule.d_d x)

/-- The combinations of the generators of one degree. -/
noncomputable abbrev classPiece (q : ℤ) : Submodule R.zeroHomology (F.basis →₀ R.zeroHomology) :=
  Finsupp.supported R.zeroHomology R.zeroHomology {i | F.degree i = q}

theorem classD_mem {q : ℤ} {x : F.basis →₀ R.zeroHomology} (hx : x ∈ F.classPiece q) :
    F.classD hR x ∈ F.classPiece (q - 1) := by
  change Finsupp.linearCombination R.zeroHomology (F.classDifferential hR) x ∈ _
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  rw [Finsupp.mem_supported]
  intro j hj
  by_contra hne
  refine Finsupp.mem_support_iff.1 hj (eq_zero_of_mem_degreeZeroDeg (k := k) (n := q - 1 - F.degree j)
    (fun e => hne (show F.degree j = q - 1 by omega)) ?_)
  have hiq : F.degree i = q := (Finsupp.mem_supported _ _).1 hx hi
  exact hiq ▸ (F.baseChange (toHomologyAlgebra hR).hom).differential_mem i j

variable {F}

/-- The map induced on the cokernel is injective modulo a maximal ideal at which the homology
vanishes. -/
theorem mem_sup_of_residue_vanishing {q : ℤ} {m : Ideal R.zeroHomology}
    (hvan : (F.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q)
    {x : F.basis →₀ R.zeroHomology} (hxq : x ∈ F.classPiece q)
    (hx : ∀ i, F.classD hR x i ∈ m) :
    ∃ w ∈ Submodule.map (F.classD hR) (F.classPiece (q + 1)), ∀ i, (x - w) i ∈ m := by
  classical
  let π : (F.basis →₀ R.zeroHomology) →+ F.basis →₀ R.zeroHomology ⧸ m :=
    Finsupp.mapRange.addMonoidHom (Ideal.Quotient.mk m).toAddMonoidHom
  let M := (F.baseChange (residueMap hR m).hom).toDGModule
  have hd : ∀ z : F.basis →₀ R.zeroHomology, M.d (π z) = π (F.classD hR z) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]; exact map_zero M.d
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ← ha, ← hb]
      exact map_add M.d _ _
    | single i c =>
      refine ((congrArg M.d (show π (Finsupp.single i c) = Finsupp.single i (Ideal.Quotient.mk m c)
        from Finsupp.mapRange_single (hf := map_zero _) ..)).trans ?_).trans
          (congrArg π (Finsupp.linearCombination_single _ c i).symm)
      refine (extendD_single (A := (ofAlgebra k (R.zeroHomology ⧸ m)).obj)
        (F.baseChange (residueMap hR m).hom).differential i _).trans ?_
      rw [show Twist.twist (ofAlgebra k (R.zeroHomology ⧸ m)).obj (Ideal.Quotient.mk m c) =
        Ideal.Quotient.mk m c from
          (Twist.twist_apply (mem_degreeZeroDeg_zero _)).trans (by simp)]
      refine (add_eq_right.2 (Finsupp.single_zero i)).trans
        (Finsupp.ext fun j => ?_)
      exact (map_mul (Ideal.Quotient.mk m) _ _).symm
  have hdeg : ∀ {p : ℤ} {z : F.basis →₀ R.zeroHomology}, z ∈ F.classPiece p → π z ∈ M.deg p := by
    intro p z hz i
    by_cases hi : F.degree i = p
    · change (π z) i ∈ degreeZeroDeg k (R.zeroHomology ⧸ m) (p - F.degree i)
      rw [show p - F.degree i = 0 by omega]
      exact mem_degreeZeroDeg_zero _
    · have : z i = 0 := Finsupp.notMem_support_iff.1 fun h => hi ((Finsupp.mem_supported _ _).1 hz h)
      change Ideal.Quotient.mk m (z i) ∈ _
      rw [this, map_zero]
      exact zero_mem _
  have hcyc : π x ∈ M.cycles q := AddSubgroup.mem_inf.2 ⟨hdeg hxq, by
    change M.d (π x) = 0
    rw [hd]
    exact Finsupp.ext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hx i)⟩
  obtain ⟨v, hv, hdv⟩ := hvan hcyc
  choose σ hσ using Ideal.Quotient.mk_surjective (I := m)
  let v₀ : F.basis →₀ R.zeroHomology ⧸ m := v
  let u : F.basis →₀ R.zeroHomology :=
    Finsupp.onFinset v₀.support (fun i => if v₀ i = 0 then 0 else σ (v₀ i))
      fun i hi => Finsupp.mem_support_iff.2 fun h => hi (if_pos h)
  have hu : u ∈ F.classPiece (q + 1) := by
    refine (Finsupp.mem_supported _ _).2 fun i hi => ?_
    have h0 : v₀ i ≠ 0 := fun h => Finsupp.mem_support_iff.1 hi (if_pos h)
    by_contra hne
    exact h0 (eq_zero_of_mem_degreeZeroDeg (n := q + 1 - F.degree i)
      (fun e => hne (show F.degree i = q + 1 by omega)) (hv i))
  have hπu : π u = v₀ := Finsupp.ext fun i => by
    change Ideal.Quotient.mk m (if v₀ i = 0 then 0 else σ (v₀ i)) = v₀ i
    split_ifs with h
    · rw [map_zero, h]
    · exact hσ _
  refine ⟨F.classD hR u, ⟨u, hu, rfl⟩, fun i => ?_⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  have h : π (F.classD hR u) = π x := by rw [← hd, hπu]; exact hdv
  change Ideal.Quotient.mk m (x i - F.classD hR u i) = 0
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun h i).symm

/-- The class of an extension of cycles over coefficients of degree zero. -/
theorem mk_extendDeg_zero {W : DGModule R.obj} {N : ℤ} {v : F.basis → W.carrier}
    {x : F.basis →₀ R.obj.carrier} (hxv : ∀ j, v j ≠ 0 → x j ∈ R.obj.deg 0)
    (hv : ∀ j, v j ∈ W.cycles N) (hx : F.extendDeg 0 v x ∈ W.cycles N) :
    (QuotientAddGroup.mk ⟨F.extendDeg 0 v x, hx⟩ : W.homology N) =
      Finsupp.linearCombination R.zeroHomology
        (fun j => (QuotientAddGroup.mk ⟨v j, hv j⟩ : W.homology N))
        (x.mapRange (coeffClass hR) (map_zero (coeffClass hR))) := by
  have hterm : ∀ j, x j • v j ∈ W.cycles N := fun j => by
    by_cases h0 : v j = 0
    · rw [h0, smul_zero]; exact zero_mem _
    obtain ⟨hv₁, hv₂⟩ := AddSubgroup.mem_inf.1 (hv j)
    refine AddSubgroup.mem_inf.2 ⟨by simpa using W.smul_mem (hxv j h0) hv₁, ?_⟩
    change W.d (x j • v j) = 0
    have hdx : R.obj.d (x j) = 0 := hR _ (by norm_num : (0 : ℤ) - 1 < 0) _
      (R.obj.d_mem (hxv j h0))
    simp [W.d_smul (v j) (hxv j h0), hdx, show W.d (v j) = 0 from hv₂]
  have e₁ : (⟨F.extendDeg 0 v x, hx⟩ : W.cycles N) =
      ∑ j ∈ x.support, ⟨x j • v j, hterm j⟩ := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    change F.extendDeg 0 v x = _
    conv_lhs => rw [← x.sum_single, Finsupp.sum]
    refine (map_sum (F.extendDeg 0 v) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [extendDeg_single, show Twist.twistPow R.obj 0 = AddMonoidHom.id _ from if_pos ⟨0, rfl⟩]
    rfl
  rw [e₁, ← QuotientAddGroup.mk'_apply, map_sum, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by exact fun j => zero_smul _ _), Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QuotientAddGroup.mk'_apply]
  change _ = toZeroHomology R (zeroPartHom hR (x j)) • _
  by_cases h0 : v j = 0
  · rw [show (⟨v j, hv j⟩ : W.cycles N) = 0 from Subtype.ext h0,
      show (⟨x j • v j, hterm j⟩ : W.cycles N) = 0 from
        Subtype.ext (show x j • v j = 0 by rw [h0, smul_zero])]
    exact (smul_zero _).symm
  · refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    change x j • v j = (zeroPartHom hR (x j)).1 • v j
    exact congrArg (· • v j) (decompose_of_mem_same R.obj.deg (hxv j h0)).symm

/-- A linear form on the generators of degree `q` vanishing on the image of those of degree
`q + 1` factors through the differential. -/
theorem exists_factor_classD {N : Type u} [AddCommGroup N] [Module R.zeroHomology N] {q : ℤ}
    (hfin : {i | F.degree i = q}.Finite)
    (hvan : ∀ m : Ideal R.zeroHomology, m.IsMaximal →
      (F.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q)
    (Φ : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] N)
    (hΦ : ∀ i, F.degree i = q + 1 → Φ (F.classDifferential hR i) = 0) :
    ∃ Ψ : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] N, ∀ i, F.degree i = q →
      Φ (Finsupp.single i 1) = Ψ (F.classDifferential hR i) := by
  obtain ⟨Ψ, hΨ⟩ := Finsupp.exists_eq_comp_of_forall_isMaximal (F.classD hR)
    (T := {i | F.degree i = q - 1}) hfin (fun x hx => F.classD_mem hR hx)
    (Submodule.map (F.classD hR) (F.classPiece (q + 1))) (by
      rintro _ ⟨u, -, rfl⟩
      exact F.classD_classD hR u) (by
      rintro _ ⟨u, hu, rfl⟩
      simpa using F.classD_mem hR hu)
    (fun m hm x hx hxm => mem_sup_of_residue_vanishing hR (hvan m hm) hx hxm) Φ (by
      rw [Submodule.map_le_iff_le_comap]
      refine (Finsupp.supported_eq_span_single _ _).trans_le (Submodule.span_le.2 ?_)
      rintro _ ⟨i, hi, rfl⟩
      change Φ (F.classD hR (Finsupp.single i 1)) = 0
      rw [classD_single]
      exact hΦ i hi)
  exact ⟨Ψ, fun i hi => by
    rw [← classD_single]
    exact hΨ _ (Finsupp.single_mem_supported _ _ hi)⟩

/-- Cocycles lift when every linear form on the generators of degree `q` that vanishes on the
image of those of degree `q + 1` factors through the differential. -/
theorem liftsCocycles_of_factor {W : DGModule R.obj} {n q : ℤ}
    (hfactor : ∀ (N : Type u) [AddCommGroup N] [Module R.zeroHomology N]
      (Φ : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] N),
      (∀ i, F.degree i = q + 1 → Φ (F.classDifferential hR i) = 0) →
      ∃ Ψ : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] N, ∀ i, F.degree i = q →
        Φ (Finsupp.single i 1) = Ψ (F.classDifferential hR i)) :
    F.LiftsCocycles W n q := by
  classical
  intro φ hφ hφ0 hφd
  have hv : ∀ j, φ j ∈ W.cycles (q + n) := fun j => by
    by_cases e : F.degree j = q
    · exact hφ j e
    · rw [hφ0 j e]; exact zero_mem _
  obtain ⟨Ψ, hΨ⟩ := hfactor (W.homology (q + n)) (Finsupp.linearCombination R.zeroHomology
    fun j => (QuotientAddGroup.mk ⟨φ j, hv j⟩ : W.homology (q + n))) fun i hi => by
    refine (mk_extendDeg_zero hR (v := φ) (x := F.differential i) (fun j hj => ?_) hv
      (W.boundaries_le_cycles _ (hφd i hi))).symm.trans ?_
    swap
    · exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (hφd i hi))
    · have hj' : F.degree j = q := by_contra fun e => hj (hφ0 j e)
      have := F.differential_mem i j
      rwa [hi, hj', add_sub_cancel_right, sub_self] at this
  choose rep hrep using QuotientAddGroup.mk_surjective
    (s := (W.boundaries (q + n)).addSubgroupOf (W.cycles (q + n)))
  let ψ : F.basis → W.cycles (q + n) := fun j =>
    if F.degree j = q - 1 then rep (Ψ (Finsupp.single j 1)) else 0
  refine ⟨fun j => (ψ j).1, fun j _ => (ψ j).2, fun j hj => by simp [ψ, hj], fun i hi => ?_⟩
  have hδ : ∀ j, (ψ j).1 ≠ 0 → F.differential i j ∈ R.obj.deg 0 := fun j hj => by
    have hj' : F.degree j = q - 1 := by_contra fun e => hj (by simp [ψ, e])
    have := F.differential_mem i j
    rwa [hi, hj', sub_self] at this
  have hcy : F.extendDeg 0 (fun j => (ψ j).1) (F.differential i) ∈ W.cycles (q + n) := by
    rw [← (F.differential i).sum_single, Finsupp.sum]
    refine (congrArg (· ∈ W.cycles (q + n))
      (map_sum (F.extendDeg 0 fun j => (ψ j).1) _ _)).mpr (sum_mem fun j _ => ?_)
    rw [extendDeg_single, show Twist.twistPow R.obj 0 = AddMonoidHom.id _ from if_pos ⟨0, rfl⟩]
    change F.differential i j • (ψ j).1 ∈ _
    by_cases h0 : (ψ j).1 = 0
    · rw [h0, smul_zero]; exact zero_mem _
    obtain ⟨hv₁, hv₂⟩ := AddSubgroup.mem_inf.1 (ψ j).2
    refine AddSubgroup.mem_inf.2 ⟨by simpa using W.smul_mem (hδ j h0) hv₁, ?_⟩
    change W.d _ = 0
    have hdx : R.obj.d (F.differential i j) = 0 := hR _ (by norm_num : (0 : ℤ) - 1 < 0) _
      (R.obj.d_mem (hδ j h0))
    simp [W.d_smul _ (hδ j h0), hdx, show W.d (ψ j).1 = 0 from hv₂]
  suffices (QuotientAddGroup.mk (⟨φ i, hφ i hi⟩ : W.cycles (q + n)) : W.homology (q + n)) =
      QuotientAddGroup.mk ⟨_, hcy⟩ from
    AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 this)
  refine Eq.trans ?_ (mk_extendDeg_zero hR hδ (fun j => (ψ j).2) hcy).symm
  refine (((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).symm.trans (hΨ i hi)).trans
    ?_
  change Ψ _ = Finsupp.linearCombination R.zeroHomology _ (F.classDifferential hR i)
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  conv_lhs => rw [← (F.classDifferential hR i).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjq : F.degree j = q - 1 := (Finsupp.mem_supported _ _).1
    (show F.classDifferential hR i ∈ F.classPiece (q - 1) from
      F.classD_single hR i ▸ F.classD_mem hR (Finsupp.single_mem_supported _ _ hi)) hj
  rw [← Finsupp.smul_single_one, map_smul]
  congr 1
  simp [ψ, hjq, hrep]

/-- **Vanishing at the closed points lifts cocycles.** -/
theorem liftsCocycles_of_residue_vanishing {W : DGModule R.obj} {n q : ℤ}
    (hfin : {i | F.degree i = q}.Finite)
    (hvan : ∀ m : Ideal R.zeroHomology, m.IsMaximal →
      (F.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q) :
    F.LiftsCocycles W n q :=
  liftsCocycles_of_factor hR fun _ _ _ Φ hΦ => exists_factor_classD hR hfin hvan Φ hΦ

end DerivedGeometry.SemifreeModule
