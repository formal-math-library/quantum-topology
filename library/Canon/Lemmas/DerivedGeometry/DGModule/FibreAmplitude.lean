import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.DGModule.RetractAmplitude
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectCriterion

/-!
# Tor amplitude is seen at the fibres

Let `F` be a semifree module over a connective commutative dg algebra `R` with finitely many
generators of degree `q`.  If its base changes to the residue fields of `H₀(R)` at the maximal
ideals have no homology of degree `q`, then the generators of degree `q` contract: modulo the image
of the next degree they factor through the differential.  So no base change of `F` to a discrete
algebra has homology of degree `q`.  Over a Noetherian algebra this turns a condition on all fibres
into perfection and a bound on the Tor amplitude.

## Main results

* `DerivedGeometry.SemifreeModule.homologyVanishes_baseChange_of_residue`: one degree;
* `DerivedGeometry.SemifreeModule.hasTorAmplitude_iff_residue`: the amplitude at the closed points;
* `DerivedGeometry.DGModule.isPerfectOfTorAmplitude_iff_field`: perfection and the amplitude;
* `DerivedGeometry.DGModule.isPerfectOfTorAmplitude_iff_field_above`: the upper bound is enough;
* `DerivedGeometry.DGModule.isPerfect_iff_exists_above`: finite Tor amplitude is perfection.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0) {F : SemifreeModule R.obj}

/-- Let `F` have finitely many generators of degree `q`.  If its base changes to the residue fields
of `H₀` have no homology of degree `q`, then neither has its base change to any discrete algebra. -/
theorem homologyVanishes_baseChange_of_residue {q : ℤ} (hfin : {i | F.degree i = q}.Finite)
    (hvan : ∀ m : Ideal R.zeroHomology, m.IsMaximal →
      (F.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q)
    {B : CommDGAlgCat.{u} k} (φ : R ⟶ B) (hB : ∀ n ≠ 0, B.obj.deg n = ⊥) :
    (F.baseChange φ.hom).toDGModule.HomologyVanishes q := by
  classical
  have h0 {m : ℤ} (hm : m ≠ 0) {b : B.obj.carrier} (hb : b ∈ B.obj.deg m) : b = 0 :=
    (Submodule.mem_bot k).1 (hB _ hm ▸ hb)
  have hdeg (b : B.obj.carrier) : b ∈ B.obj.deg 0 := by
    induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => exact zero_mem _
    | add b c hb hc => exact add_mem hb hc
    | @homogeneous m b =>
      rcases eq_or_ne m 0 with rfl | hm
      · exact b.2
      · rw [h0 hm b.2]; exact zero_mem _
  -- the map to `B` factors through `H₀`
  let ρ : R.zeroHomology →+* B.obj.carrier :=
    Ideal.Quotient.lift R.zeroBoundaries (φ.hom.toAlgHom.comp R.zeroCycles.val).toRingHom
      fun c ⟨w, hw, hwc⟩ => by
        show φ.hom.toAlgHom c.1 = 0
        rw [← hwc, φ.hom.map_d, h0 one_ne_zero (φ.hom.map_mem hw), map_zero]
  have hρ (a : R.obj.carrier) : φ.hom.toAlgHom a = ρ (coeffClass hR a) := by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | @homogeneous m a =>
      rcases eq_or_ne m 0 with rfl | hm
      · exact (congrArg φ.hom.toAlgHom (DirectSum.decompose_of_mem_same R.obj.deg a.2)).symm
      · have : zeroPartHom hR a.1 = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne _ a.2 hm)
        rw [h0 hm (φ.hom.map_mem a.2), coeffClass, AlgHom.comp_apply, this, map_zero, map_zero]
  let ρ' : (F.basis →₀ R.zeroHomology) →+ (F.basis →₀ B.obj.carrier) :=
    Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom
  have hρ' (i c) : ρ' (Finsupp.single i c) = Finsupp.single i (ρ c) :=
    Finsupp.mapRange_single (hf := map_zero _)
  -- the differential of the base change
  let D : (F.basis →₀ B.obj.carrier) →ₗ[B.obj.carrier] (F.basis →₀ B.obj.carrier) :=
    Finsupp.linearCombination _ fun i => ρ' (F.classDifferential hR i)
  have hD (x : F.basis →₀ B.obj.carrier) : (F.baseChange φ.hom).toDGModule.d x = D x := by
    let E : (F.basis →₀ B.obj.carrier) →+ (F.basis →₀ B.obj.carrier) :=
      extendD B.obj (F.baseChange φ.hom).differential
    suffices E = D.toAddMonoidHom from DFunLike.congr_fun this x
    refine Finsupp.addHom_ext fun i b => ?_
    refine (extendD_single _ i b).trans (Eq.trans ?_
      (Finsupp.linearCombination_single _ _ _).symm)
    rw [h0 (by omega : (0 : ℤ) - 1 ≠ 0) (B.obj.d_mem (hdeg b)), Finsupp.single_zero, zero_add,
      Twist.twist_apply (hdeg b), Int.negOnePow_zero, Units.val_one, one_smul]
    refine congrArg (b • ·) (Finsupp.ext fun j => ?_)
    exact hρ _
  have hDρ (x : F.basis →₀ R.zeroHomology) : D (ρ' x) = ρ' (F.classD hR x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      rw [hρ']
      refine (Finsupp.linearCombination_single _ _ _).trans (Eq.trans ?_
        (congrArg ρ' (Finsupp.linearCombination_single _ _ _)).symm)
      exact Finsupp.ext fun j => (map_mul ρ _ _).symm
  -- the generators of degree `q` modulo the image of those of degree `q + 1`
  let I := Submodule.map (F.classD hR) (F.classPiece (q + 1))
  obtain ⟨Ψ, hΨ⟩ := exists_factor_classD hR hfin hvan I.mkQ fun i hi =>
    (Submodule.Quotient.mk_eq_zero I).2
      ⟨_, Finsupp.single_mem_supported _ _ hi, F.classD_single hR i⟩
  choose σ hσ using I.mkQ_surjective
  let P := Finsupp.linearCombination R.zeroHomology fun j => σ (Ψ (Finsupp.single j 1))
  have hP (x) : I.mkQ (P x) = Ψ x := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      rw [Finsupp.linearCombination_single, map_smul, hσ, ← map_smul, Finsupp.smul_single_one]
  have hu (i : F.basis) : ∃ u ∈ F.classPiece (q + 1), F.degree i = q →
      F.classD hR u = Finsupp.single i 1 - P (F.classDifferential hR i) := by
    by_cases hi : F.degree i = q
    · have : Finsupp.single i 1 - P (F.classDifferential hR i) ∈ I := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hP, hΨ i hi, sub_self]
      obtain ⟨u, hu, e⟩ := this
      exact ⟨u, hu, fun _ => e⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hi⟩
  choose u hu hdu using hu
  let U := Finsupp.linearCombination B.obj.carrier fun i => ρ' (u i)
  let P' := Finsupp.linearCombination B.obj.carrier fun j => ρ' (σ (Ψ (Finsupp.single j 1)))
  have hP' (x) : ρ' (P x) = P' (ρ' x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      rw [hρ', Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      exact Finsupp.ext fun j => map_mul ρ _ _
  intro z hz
  change F.basis →₀ B.obj.carrier at z
  have hzD : D z = 0 := (hD z).symm.trans hz.2
  have hzq : z ∈ Finsupp.supported B.obj.carrier B.obj.carrier {i | F.degree i = q} :=
    (Finsupp.mem_supported _ _).2 fun i hi => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hi (h0 (sub_ne_zero.2 (Ne.symm h)) (hz.1 i))
  have hT : D (U z) + P' (D z) = z := by
    rw [Finsupp.supported_eq_span_single] at hzq
    refine LinearMap.eqOn_span (f := D ∘ₗ U + P' ∘ₗ D) (g := LinearMap.id) ?_ hzq
    rintro _ ⟨i, hi, rfl⟩
    have e : D (Finsupp.single i 1) = ρ' (F.classDifferential hR i) :=
      (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
    have e' : U (Finsupp.single i 1) = ρ' (u i) :=
      (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, e, e', hDρ, hdu i hi,
      map_sub, hP', sub_add_cancel, hρ', map_one, LinearMap.id_apply]
  rw [hzD, map_zero, add_zero] at hT
  refine ⟨U z, fun (j : F.basis) => ?_, (hD _).trans hT⟩
  show (U z) j ∈ B.obj.deg (q + 1 - F.degree j)
  by_cases hj : F.degree j = q + 1
  · rw [hj, sub_self]
    exact hdeg _
  · suffices (U z) j = 0 from this ▸ zero_mem _
    have huj (i) : ρ' (u i) j = 0 := by
      have : u i j = 0 := Finsupp.notMem_support_iff.1 fun h =>
        hj ((Finsupp.mem_supported _ _).1 (hu i) h)
      exact (congrArg ρ this).trans (map_zero ρ)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.smul_apply, huj, smul_zero]

/-- A semifree module with finitely many generators in each degree has Tor amplitude `[a, b]` if and
only if its base changes to the residue fields of `H₀` have homology in these degrees only. -/
theorem hasTorAmplitude_iff_residue (hfin : ∀ q, {i | F.degree i = q}.Finite) {a b : ℤ} :
    F.HasTorAmplitude a b ↔ ∀ m : Ideal R.zeroHomology, m.IsMaximal → ∀ q ∉ Set.Icc a b,
      (F.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q :=
  ⟨fun h _ _ => h _ _ fun _ hn => eq_bot_iff.2 fun _ hx =>
    (Submodule.mem_bot k).2 (eq_zero_of_mem_degreeZeroDeg hn hx),
    fun h _ φ hB q hq => homologyVanishes_baseChange_of_residue hR (hfin q)
      (fun m hm => h m hm q hq) φ hB⟩

end SemifreeModule

namespace DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M : DGModule R.obj}

open SemifreeModule

/-- **Perfection and Tor amplitude at the fibres.** Let `R` be connective with Noetherian `H₀` and
finitely generated homology, and let the homology of `M` be finitely generated and bounded below.
Then `M` is perfect of Tor amplitude `[a, b]` if and only if its derived tensor products with the
fields under `R` have homology in degrees from `a` to `b` only. -/
theorem isPerfectOfTorAmplitude_iff_field [IsNoetherianRing R.zeroHomology]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ n, (self R.obj).HasFiniteHomology n)
    {c : ℤ} (hlow : ∀ n < c, M.HomologyVanishes n) (hM : ∀ n, M.HasFiniteHomology n)
    {Q : SemifreeModule R.obj} {p : Q.toDGModule ⟶ M} (hp : quasiIsomorphisms R.obj p) {a b : ℤ} :
    M.IsPerfectOfTorAmplitude a b ↔ ∀ (K : Type u) [Field K] [Algebra k K] (φ : R ⟶ ofAlgebra k K),
      ∀ n ∉ Set.Icc a b, (Q.baseChange φ.hom).toDGModule.HomologyVanishes n := by
  refine ⟨fun h K _ _ φ => ((isPerfectOfTorAmplitude_iff_of_resolution hp).1 h).2 _ φ fun _ hn =>
    eq_bot_iff.2 fun _ hx => (Submodule.mem_bot k).2 (eq_zero_of_mem_degreeZeroDeg hn hx),
    fun h => ?_⟩
  have hR' : ∀ e : ℤ, e < 0 → ∀ x ∈ R.obj.deg e, x = 0 := fun e he x hx =>
    (Submodule.mem_bot k).1 (hR e he ▸ hx)
  obtain ⟨F, hF, hFc, f, hf, hfi⟩ := exists_finiteCells_resolution hR hfin M hlow hM
  obtain ⟨q, hq⟩ := isSemifreeResolution_iff.1 ⟨f, hf, hfi⟩
  obtain ⟨g, hg⟩ := exists_comp_isHomotopicTo hp q
  have hg' := (quasiIsomorphisms R.obj).of_postcomp g p hp (hg.quasiIsomorphisms hq)
  have hvan (m : Ideal R.zeroHomology) (hm : m.IsMaximal) (n : ℤ) (hn : n ∉ Set.Icc a b) :
      (F.baseChange (residueMap hR' m).hom).toDGModule.HomologyVanishes n :=
    let _ := Ideal.Quotient.field m
    .of_injOn _ (quasiIsomorphisms_baseChangeHom g _ hg' n).2 (h _ (residueMap hR' m) n hn)
  exact ⟨F, ⟨f, hf, hfi⟩, isRetractOfFinite_of_residue_vanishing hR' (N := b) hF hFc
    fun m hm n hn => hvan m hm n fun h => absurd h.2 (not_le.2 hn),
    (hasTorAmplitude_iff_residue hR' hF).2 hvan⟩

/-- For a module without homology below degree `a` only the upper bound has to be tested: it is
perfect of Tor amplitude `[a, b]` if and only if its fibres have no homology above degree `b`. -/
theorem isPerfectOfTorAmplitude_iff_field_above [IsNoetherianRing R.zeroHomology]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ n, (self R.obj).HasFiniteHomology n)
    {a b : ℤ} (hlow : ∀ n < a, M.HomologyVanishes n) (hM : ∀ n, M.HasFiniteHomology n)
    {Q : SemifreeModule R.obj} {p : Q.toDGModule ⟶ M} (hp : quasiIsomorphisms R.obj p) :
    M.IsPerfectOfTorAmplitude a b ↔ ∀ (K : Type u) [Field K] [Algebra k K] (φ : R ⟶ ofAlgebra k K),
      ∀ n > b, (Q.baseChange φ.hom).toDGModule.HomologyVanishes n := by
  rw [isPerfectOfTorAmplitude_iff_field hR hfin hlow hM hp]
  refine ⟨fun h K _ _ φ n hn => h K φ n fun hn' => absurd hn'.2 (not_le.2 hn),
    fun h K _ _ φ n hn => ?_⟩
  by_cases hna : n < a
  · -- some resolution of `M` has no generators below degree `a`
    obtain ⟨F, -, hFa, f, hf, hfi⟩ := exists_finiteCells_resolution hR hfin M hlow hM
    obtain ⟨q, hq⟩ := isSemifreeResolution_iff.1 ⟨f, hf, hfi⟩
    obtain ⟨g, hg⟩ := exists_comp_isHomotopicTo hq p
    have hg' := (quasiIsomorphisms R.obj).of_postcomp g q hq (hg.quasiIsomorphisms hp)
    refine .of_injOn _ (quasiIsomorphisms_baseChangeHom g φ.hom hg' n).2 fun x hx => ?_
    change F.basis →₀ K at x
    have h0 : x = 0 := Finsupp.ext fun i =>
      eq_zero_of_mem_degreeZeroDeg (show n - F.degree i ≠ 0 by have := hFa i; omega) (hx.1 i)
    exact h0 ▸ zero_mem _
  · exact h K φ n (not_le.1 fun hb => hn ⟨not_lt.1 hna, hb⟩)

/-- **Finite Tor amplitude is perfection.** Over a connective algebra with Noetherian `H₀` and
finitely generated homology, a module with finitely generated homology, bounded below, is perfect if
and only if its tensor products with the discrete modules have no homology above some degree. -/
theorem isPerfect_iff_exists_above [IsNoetherianRing R.zeroHomology]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ n, (self R.obj).HasFiniteHomology n)
    {a : ℤ} (hlow : ∀ n < a, M.HomologyVanishes n) (hM : ∀ n, M.HasFiniteHomology n)
    {Q : SemifreeModule R.obj} {p : Q.toDGModule ⟶ M} (hp : quasiIsomorphisms R.obj p) :
    M.IsPerfect ↔ ∃ b : ℤ, ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) → ∀ n > b,
      (N.tensorSemifree Q).HomologyVanishes n := by
  have hR' : ∀ e : ℤ, e < 0 → ∀ x ∈ R.obj.deg e, x = 0 := fun e he x hx =>
    (Submodule.mem_bot k).1 (hR e he ▸ hx)
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := h.exists_isPerfectOfTorAmplitude
    exact ⟨b, ((exists_isPerfectOfTorAmplitude_iff hR' (isSemifreeResolution_iff.2 ⟨p, hp⟩)).1
      ⟨a, hab⟩).2⟩
  · rintro ⟨b, hb⟩
    refine ((isPerfectOfTorAmplitude_iff_of_resolution hp).1
      ((isPerfectOfTorAmplitude_iff_field_above hR hfin hlow hM hp (b := b)).2
        fun K _ _ φ n hn => ?_)).1
    exact (homologyVanishes_baseChange_iff φ Q n).2 (hb _ (fun m hm =>
      (AddSubgroup.eq_bot_iff_forall _).2 fun _ =>
        eq_zero_of_mem_degreeZeroDeg (k := k) (A := K) hm) n hn)

end DGModule

end DerivedGeometry
