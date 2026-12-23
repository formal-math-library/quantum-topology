/-
The fibres of the nested punctual Hilbert schemes of a plane curve germ over the punctual ones.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.PlaneCurve.Truncation

/-!
# The points and fibres of the nested punctual Hilbert schemes

Let `R = ℂ{x, y}/(f)` be the local ring of a plane curve germ with maximal ideal `𝔪`.  Forgetting
the smaller ideal maps `C^{[l ≤ l+m]}` to the punctual Hilbert scheme of `l` points.  By
Nakayama's lemma an ideal `I` needs `r = dim I/𝔪I` generators, and the fibre over `I` is the
Grassmannian of the subspaces of codimension `m` of the `r`-dimensional space `I/𝔪I`, as
Oblomkov, Rasmussen and Shende say on p. 3 of their paper.

## Main results

* `Checks.PlaneCurve.exists_equiv_nestedHilbertSpace`: the points of `C^{[l ≤ l+m]}` are the pairs
  of ideals.
* `Checks.PlaneCurve.exists_equiv_fibre`: the ideals `J` with `(I, J)` in `C^{[l ≤ l+m]}`
  correspond to the subspaces of codimension `m` of `I/𝔪I`.
* `Checks.PlaneCurve.exists_homeomorph_fibre`: the fibre is homeomorphic to this Grassmannian.
-/

open Module PlaneCurve

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace Checks.PlaneCurve

variable {f : convergentSeries} {l m : ℕ} {I : Ideal (LocalRing f)}

/-- **The points of the nested scheme are the pairs of ideals** `J ⊆ I` of colengths `l + m` and
`l` with `𝔪I ⊆ J`: the point of a pair consists of the images of the two ideals in
`R/𝔪^(l+m)`. -/
theorem exists_equiv_nestedHilbertSpace (f : convergentSeries) (l m : ℕ) :
    ∃ e : {p : Ideal (LocalRing f) × Ideal (LocalRing f) //
        p.2 ≤ p.1 ∧ maximalIdeal f * p.1 ≤ p.2 ∧ Module.rank ℂ (LocalRing f ⧸ p.1) = l ∧
          Module.rank ℂ (LocalRing f ⧸ p.2) = (l + m : ℕ)} ≃ nestedHilbertSpace f l m,
      ∀ p, (e p).1.1.toSubmodule = truncate f (l + m) p.1.1 ∧
        (e p).1.2.toSubmodule = truncate f (l + m) p.1.2 :=
  exists_nestedPairsEquiv le_rfl

/-- The space `I/𝔪I` of an ideal `I` of the local ring, of dimension the number of generators. -/
abbrev Generators (I : Ideal (LocalRing f)) : Type :=
  I ⧸ (maximalIdeal f • ⊤ : Submodule (LocalRing f) I)

/-- The class in `I/𝔪I` of an element of `I`. -/
noncomputable def toGenerators (I : Ideal (LocalRing f)) : I →ₗ[ℂ] Generators I where
  toFun x := Submodule.Quotient.mk x
  map_add' _ _ := rfl
  map_smul' c x := Submodule.Quotient.mk_smul (S := ℂ)
    (maximalIdeal f • ⊤ : Submodule (LocalRing f) I) (r := c) (x := x)

/-- Every element of `I/𝔪I` is the class of an element of `I`. -/
theorem toGenerators_surjective : Function.Surjective (toGenerators I) :=
  Submodule.Quotient.mk_surjective (maximalIdeal f • ⊤ : Submodule (LocalRing f) I)

/-- The class of an element of `I` in `I/𝔪I` is zero exactly when the element lies in `𝔪I`. -/
theorem toGenerators_eq_zero_iff (x : I) :
    toGenerators I x = 0 ↔ (x : LocalRing f) ∈ maximalIdeal f * I := by
  refine (Submodule.Quotient.mk_eq_zero (maximalIdeal f • ⊤ : Submodule (LocalRing f) I)).trans ?_
  rw [Submodule.mem_smul_top_iff, smul_eq_mul]

/-- An element of the local ring is a constant up to the maximal ideal. -/
theorem exists_sub_algebraMap_mem (r : LocalRing f) :
    ∃ c : ℂ, r - algebraMap ℂ (LocalRing f) c ∈ maximalIdeal f := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨a, b, h⟩ := exists_eq_algebraMap_add g
  refine ⟨MvPowerSeries.constantCoeff (g : MvPowerSeries (Fin 2) ℂ), ?_⟩
  have hg : g - algebraMap ℂ convergentSeries
      (MvPowerSeries.constantCoeff (g : MvPowerSeries (Fin 2) ℂ)) ∈ origin := by
    rw [Ideal.mem_span_pair]
    refine ⟨a, b, eq_sub_of_add_eq ?_⟩
    rw [add_comm, mul_comm a, mul_comm b]
    exact h.symm
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {f})) hg
  rwa [map_sub] at this

/-- The local ring acts on `I/𝔪I` through the numbers. -/
theorem exists_toGenerators_mul_eq (r : LocalRing f) (x : I) :
    ∃ c : ℂ, toGenerators I ⟨r * x, I.mul_mem_left r x.2⟩ = c • toGenerators I x := by
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem r
  refine ⟨c, ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  refine (toGenerators_eq_zero_iff _).2 ?_
  have : ((⟨r * x, I.mul_mem_left r x.2⟩ - c • x : I) : LocalRing f) =
      (r - algebraMap ℂ (LocalRing f) c) * x := by
    rw [sub_mul, ← Algebra.smul_def]
    rfl
  exact this ▸ Ideal.mul_mem_mul hc x.2

/-- The codimension of a subspace `B` of a subspace `A` is that of `A` plus the dimension of any
quotient of `A` by `B`. -/
theorem rank_quotient_eq_add {K : Type*} {E M : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup M] [Module K M] {A B : Submodule K E} (hB : B ≤ A) (π : A →ₗ[K] M)
    (hπ : Function.Surjective π) (hker : ∀ x : A, (x : E) ∈ B ↔ π x = 0) :
    Module.rank K (E ⧸ B) = Module.rank K (E ⧸ A) + Module.rank K M := by
  have hr : LinearMap.range (B.mkQ.comp A.subtype) = LinearMap.ker (Submodule.factor hB) := by
    ext x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective B x
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero A).2 y.2
    · intro hr
      exact ⟨⟨r, (Submodule.Quotient.mk_eq_zero A).1 hr⟩, rfl⟩
  have hk : LinearMap.ker (B.mkQ.comp A.subtype) = LinearMap.ker π := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero B).trans (hker x)
  rw [← LinearMap.rank_range_add_rank_ker (Submodule.factor hB), ← hr,
    LinearMap.range_eq_top.2 (Submodule.factor_surjective hB), rank_top,
    ← (B.mkQ.comp A.subtype).quotKerEquivRange.rank_eq, (Submodule.quotEquivOfEq _ _ hk).rank_eq,
    (π.quotKerEquivOfSurjective hπ).rank_eq]

/-- The colength of an ideal between `𝔪I` and `I` is that of `I` plus the codimension of its image
in `I/𝔪I`. -/
theorem rank_quotient_add {J : Ideal (LocalRing f)} (hJ : J ≤ I)
    {W : Submodule ℂ (Generators I)}
    (hW : ∀ x : I, (x : LocalRing f) ∈ J ↔ toGenerators I x ∈ W) :
    Module.rank ℂ (LocalRing f ⧸ J) =
      Module.rank ℂ (LocalRing f ⧸ I) + Module.rank ℂ (Generators I ⧸ W) := by
  have h := rank_quotient_eq_add (K := ℂ) (A := I.restrictScalars ℂ) (B := J.restrictScalars ℂ) hJ
    (W.mkQ.comp (toGenerators I))
    ((Submodule.mkQ_surjective _).comp toGenerators_surjective)
    fun x => (hW x).trans (Submodule.Quotient.mk_eq_zero W).symm
  rwa [(Submodule.Quotient.restrictScalarsEquiv ℂ I).rank_eq,
    (Submodule.Quotient.restrictScalarsEquiv ℂ J).rank_eq] at h

/-- The ideal of the elements of `I` with class in the subspace `W` of `I/𝔪I`. -/
def preimage (W : Submodule ℂ (Generators I)) : Ideal (LocalRing f) where
  carrier := {r | ∃ h : r ∈ I, toGenerators I ⟨r, h⟩ ∈ W}
  zero_mem' := ⟨I.zero_mem, (map_zero (toGenerators I)).symm ▸ W.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩
    exact ⟨I.add_mem ha hb, W.add_mem hWa hWb⟩
  smul_mem' := by
    rintro r a ⟨ha, hWa⟩
    obtain ⟨c, hc⟩ := exists_toGenerators_mul_eq r ⟨a, ha⟩
    exact ⟨I.mul_mem_left r ha, hc ▸ W.smul_mem c hWa⟩

/-- An element of `I` lies in the ideal `preimage W` exactly when its class lies in `W`. -/
theorem coe_mem_preimage_iff {W : Submodule ℂ (Generators I)} (x : I) :
    (x : LocalRing f) ∈ preimage W ↔ toGenerators I x ∈ W :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

/-- **The fibre of the nested scheme over an ideal.** The ideals `J` with `(I, J)` in
`C^{[l ≤ l+m]}` correspond to the subspaces of codimension `m` of `I/𝔪I`, an ideal `J` to the
classes of its elements. -/
theorem exists_equiv_fibre (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) :
    ∃ e : {J : Ideal (LocalRing f) // (I, J) ∈ nestedPairs f l m} ≃
        Grassmannian ℂ (Generators I) m,
      ∀ (J : {J : Ideal (LocalRing f) // (I, J) ∈ nestedPairs f l m}) (r : LocalRing f),
        r ∈ J.1 ↔ ∃ h : r ∈ I, toGenerators I ⟨r, h⟩ ∈ (e J).toSubmodule := by
  have hmem : ∀ (J : {J : Ideal (LocalRing f) // (I, J) ∈ nestedPairs f l m}) (x : I),
      (x : LocalRing f) ∈ J.1 ↔
        toGenerators I x ∈ ((J.1.restrictScalars ℂ).comap (I.subtype.restrictScalars ℂ)).map
          (toGenerators I) := by
    rintro ⟨J, hJ⟩ x
    refine ⟨fun h => Submodule.mem_map_of_mem h, ?_⟩
    rintro ⟨y, hy, hyx⟩
    rw [← sub_eq_zero, ← map_sub] at hyx
    have := hJ.2.1 ((toGenerators_eq_zero_iff _).1 hyx)
    have h2 := J.sub_mem hy this
    simpa using h2
  have hW : ∀ J : {J : Ideal (LocalRing f) // (I, J) ∈ nestedPairs f l m},
      ∃ W : Grassmannian ℂ (Generators I) m,
        ∀ x : I, (x : LocalRing f) ∈ J.1 ↔ toGenerators I x ∈ W.toSubmodule := by
    intro J
    obtain ⟨W, hW⟩ := Grassmannian.exists_toSubmodule_eq (l := m)
      (((J.1.restrictScalars ℂ).comap (I.subtype.restrictScalars ℂ)).map (toGenerators I)) (by
        have h := rank_quotient_add J.2.1 (hmem J)
        rw [J.2.2.2.2, hI, Nat.cast_add] at h
        exact (Cardinal.eq_of_add_eq_add_left h Cardinal.natCast_lt_aleph0).symm)
    exact ⟨W, fun x => by rw [hW]; exact hmem J x⟩
  choose e he using hW
  have hP : ∀ W : Grassmannian ℂ (Generators I) m,
      (I, preimage W.toSubmodule) ∈ nestedPairs f l m := by
    refine fun W => ⟨fun x hx => hx.1, fun x hx => ⟨Ideal.mul_le_right hx, ?_⟩, hI, ?_⟩
    · rw [(toGenerators_eq_zero_iff ⟨x, Ideal.mul_le_right hx⟩).2 hx]
      exact W.toSubmodule.zero_mem
    · have h := rank_quotient_add (I := I) (J := preimage W.toSubmodule) (fun x hx => hx.1)
        fun x => coe_mem_preimage_iff x
      rw [h, hI, Grassmannian.rank_quotient W, Nat.cast_add]
  refine ⟨⟨e, fun W => ⟨_, hP W⟩, fun J => Subtype.ext (Ideal.ext fun r => ?_), fun W =>
    Grassmannian.ext (Submodule.ext fun q => ?_)⟩,
    fun J r => ⟨fun h => ⟨J.2.1 h, (he J ⟨r, J.2.1 h⟩).1 h⟩, fun h => (he J ⟨r, h.1⟩).2 h.2⟩⟩
  · exact ⟨fun h => (he J ⟨r, h.1⟩).2 h.2, fun h => ⟨J.2.1 h, (he J ⟨r, J.2.1 h⟩).1 h⟩⟩
  · obtain ⟨x, rfl⟩ := toGenerators_surjective q
    exact (he ⟨_, hP W⟩ x).symm.trans (coe_mem_preimage_iff x)

/-- The pairs with larger ideal `I`, seen in `R/𝔪^(l+m)`, are given by their smaller ideals. -/
theorem exists_equiv_image (hI : Module.rank ℂ (LocalRing f ⧸ I) = l)
    (hIN : maximalIdeal f ^ (l + m) ≤ I) :
    ∃ e : {J : Ideal (LocalRing f) // (I, J) ∈ nestedPairs f l m} ≃
        {P : nestedHilbertImage f l m (l + m) // P.1.1.toSubmodule = truncate f (l + m) I},
      ∀ J, (e J).1.1.2.toSubmodule = truncate f (l + m) J.1 := by
  obtain ⟨u, hu⟩ := exists_nestedPairsEquiv (f := f) (l := l) (m := m) le_rfl
  let g : {J : Ideal (LocalRing f) // (I, J) ∈ nestedPairs f l m} →
      {P : nestedHilbertImage f l m (l + m) // P.1.1.toSubmodule = truncate f (l + m) I} :=
    fun J => ⟨u ⟨(I, J.1), J.2⟩, (hu _).1⟩
  refine ⟨Equiv.ofBijective g ⟨fun J J' h => ?_, ?_⟩, fun J => (hu _).2⟩
  · have h1 := u.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun p : nestedPairs f l m => p.1.2) h1)
  · rintro ⟨P, hP⟩
    obtain ⟨⟨⟨I', J⟩, hp⟩, rfl⟩ := u.surjective P
    obtain rfl : I' = I :=
      truncate_injective (pow_le_fst hp le_rfl) hIN ((hu ⟨(I', J), hp⟩).1.symm.trans hP)
    exact ⟨⟨J, hp⟩, rfl⟩

section Topology

attribute [local instance] Grassmannian.classicalTopology

/-- A map between Grassmannians is continuous if it is given by a continuous map of coframes. -/
theorem continuous_of_coframe {V V' : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {c c' : ℕ} (g : Grassmannian ℂ V c → Grassmannian ℂ V' c')
    (F : (Fin c → Dual ℂ V) → Fin c' → Dual ℂ V')
    (hF : letI : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
      letI : TopologicalSpace (Dual ℂ V') := moduleTopology ℂ (Dual ℂ V')
      Continuous F)
    (h : ∀ W φ, W.IsCoframe φ → (g W).IsCoframe (F φ)) : Continuous g := by
  let : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
  let : TopologicalSpace (Dual ℂ V') := moduleTopology ℂ (Dual ℂ V')
  classical
  let : TopologicalSpace (Submodule ℂ V) :=
    .coinduced (fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  let : TopologicalSpace (Submodule ℂ V') :=
    .coinduced (fun φ : {φ : Fin c' → Dual ℂ V' // LinearIndependent ℂ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  have hcoframe : ∀ φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ},
      ∃ W : Grassmannian ℂ V c, W.IsCoframe φ.1 := fun φ => by
    have h := Grassmannian.exists_isCoframe_rowForms (B := Module.finBasis ℂ V)
      (A := Grassmannian.formsMatrix (Module.finBasis ℂ V) φ.1)
      (by rw [Grassmannian.rowForms_formsMatrix]; exact φ.2)
    rwa [Grassmannian.rowForms_formsMatrix] at h
  refine continuous_induced_rng.2 ?_
  let H : Submodule ℂ V → Submodule ℂ V' := fun U =>
    if h : ∃ W : Grassmannian ℂ V c, W.toSubmodule = U then (g h.choose).toSubmodule else ⊤
  have hH : ∀ W : Grassmannian ℂ V c, H W.toSubmodule = (g W).toSubmodule := fun W => by
    have h : ∃ W' : Grassmannian ℂ V c, W'.toSubmodule = W.toSubmodule := ⟨W, rfl⟩
    simp only [H, dif_pos h, show h.choose = W from Grassmannian.ext h.choose_spec]
  rw [← show H ∘ (fun W : Grassmannian ℂ V c => W.toSubmodule) =
    (fun W : Grassmannian ℂ V' c' => W.toSubmodule) ∘ g from funext hH]
  refine Continuous.comp ?_ continuous_induced_dom
  rw [continuous_coinduced_dom]
  have hi : ∀ φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ}, LinearIndependent ℂ (F φ.1) :=
    fun φ => by
      obtain ⟨W, hW⟩ := hcoframe φ
      exact (h W φ.1 hW).linearIndependent
  have hc : Continuous fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
      (⟨F φ.1, hi φ⟩ : {φ : Fin c' → Dual ℂ V' // LinearIndependent ℂ φ}) :=
    (Continuous.comp hF continuous_subtype_val).subtype_mk _
  have hq : Continuous fun φ : {φ : Fin c' → Dual ℂ V' // LinearIndependent ℂ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i) := continuous_coinduced_rng
  refine (hq.comp hc).congr fun φ => ?_
  obtain ⟨W, hW⟩ := hcoframe φ
  exact (h W φ.1 hW).trans ((hH W).symm.trans (congrArg H hW.symm))

/-- Coframes of the subspaces `A` and `W` give one of the subspace of the vectors of `A` with image
in `W`. -/
theorem isCoframe_append {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] {a b : ℕ} {A : Grassmannian ℂ V a} {W : Grassmannian ℂ V' b}
    {P : Grassmannian ℂ V (a + b)} {ψ : Fin a → Dual ℂ V} {φ : Fin b → Dual ℂ V'} (s : V →ₗ[ℂ] V')
    (hψ : A.IsCoframe ψ) (hφ : W.IsCoframe φ)
    (h : ∀ v, v ∈ P.toSubmodule ↔ v ∈ A.toSubmodule ∧ s v ∈ W.toSubmodule) :
    P.IsCoframe (Fin.append ψ fun i => (φ i).comp s) := by
  refine Submodule.ext fun v => ?_
  rw [h, hψ.mem_iff, hφ.mem_iff, Submodule.mem_iInf, Fin.forall_fin_add]
  simp

/-- A linear map on `R/𝔪^N` that reads off the class in `I/𝔪I` of an element of `I`. -/
theorem exists_linearMap_toTruncation {N : ℕ} (hN : maximalIdeal f ^ N ≤ maximalIdeal f * I) :
    ∃ s : Truncation f N →ₗ[ℂ] Generators I,
      ∀ x : I, s (toTruncation f N x) = toGenerators I x := by
  let L : I →ₗ[ℂ] Truncation f N :=
    (toTruncation f N).toLinearMap.comp (I.subtype.restrictScalars ℂ)
  obtain ⟨t, ht⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨s, hs⟩ := ((toGenerators I).comp t).exists_extend
  refine ⟨s, fun x => ?_⟩
  have h1 : s (L x) = toGenerators I (t (L.rangeRestrict x)) :=
    LinearMap.congr_fun hs (L.rangeRestrict x)
  refine h1.trans (sub_eq_zero.1 ?_)
  rw [← map_sub, toGenerators_eq_zero_iff]
  refine hN ?_
  rw [← ker_toTruncation, RingHom.mem_ker]
  have h2 : L (t (L.rangeRestrict x)) = L x :=
    congrArg Subtype.val (LinearMap.congr_fun ht (L.rangeRestrict x))
  exact (map_sub L _ _).trans (sub_eq_zero.2 h2)

/-- An ideal of colength `l` contains `𝔪^(l+m)`. -/
theorem pow_add_le (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) (m : ℕ) :
    maximalIdeal f ^ (l + m) ≤ I :=
  (Ideal.pow_le_pow_right (Nat.le_add_right l m)).trans (maximalIdeal_pow_le_of_rank_eq hI)

/-- For `m > 0` the ideal `𝔪I` of an ideal `I` of colength `l` contains `𝔪^(l+m)`. -/
theorem pow_add_le_mul (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) (hm : 0 < m) :
    maximalIdeal f ^ (l + m) ≤ maximalIdeal f * I := by
  refine (Ideal.pow_le_pow_right (show l + 1 ≤ l + m by omega)).trans ?_
  rw [pow_succ']
  exact Ideal.mul_mono_right (maximalIdeal_pow_le_of_rank_eq hI)

/-- The space `I/𝔪I` of an ideal of finite colength has finite dimension. -/
theorem finite_generators (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) :
    Module.Finite ℂ (Generators I) := by
  obtain ⟨s, hs⟩ := exists_linearMap_toTruncation (pow_add_le_mul hI one_pos)
  have := finite_truncation f (l + 1)
  refine Module.Finite.of_surjective s fun q => ?_
  obtain ⟨x, rfl⟩ := toGenerators_surjective q
  exact ⟨_, hs x⟩

/-- The smaller ideal of a pair with larger ideal `I` depends continuously on its image in
`I/𝔪I`. -/
theorem continuous_of_mem_iff (hI : Module.rank ℂ (LocalRing f ⧸ I) = l)
    (G : Grassmannian ℂ (Generators I) m → Grassmannian ℂ (Truncation f (l + m)) (l + m))
    (hG : ∀ W (r : LocalRing f), toTruncation f (l + m) r ∈ (G W).toSubmodule ↔
      ∃ h : r ∈ I, toGenerators I ⟨r, h⟩ ∈ W.toSubmodule) : Continuous G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have htop : ∀ W : Grassmannian ℂ (Generators I) 0, W.toSubmodule = ⊤ := fun W =>
      Submodule.Quotient.subsingleton_iff.1
        (rank_zero_iff.1 ((Grassmannian.rank_quotient W).trans Nat.cast_zero))
    exact continuous_of_const fun W W' =>
      congrArg G (Grassmannian.ext ((htop W).trans (htop W').symm))
  · obtain ⟨s, hs⟩ := exists_linearMap_toTruncation (pow_add_le_mul hI hm)
    have := finite_generators hI
    obtain ⟨A, hA⟩ := Grassmannian.exists_toSubmodule_eq (l := l) (truncate f (l + m) I)
      ((rank_quotient_truncate (pow_add_le hI m)).trans hI)
    obtain ⟨ψ, hψ⟩ := Grassmannian.exists_isCoframe A
    refine continuous_of_coframe G (fun φ => Fin.append ψ fun i => (φ i).comp s) ?_ ?_
    · let : TopologicalSpace (Dual ℂ (Generators I)) := moduleTopology ℂ _
      let : TopologicalSpace (Dual ℂ (Truncation f (l + m))) := moduleTopology ℂ _
      have : IsModuleTopology ℂ (Dual ℂ (Generators I)) := ⟨rfl⟩
      have : IsModuleTopology ℂ (Dual ℂ (Truncation f (l + m))) := ⟨rfl⟩
      have := IsModuleTopology.toContinuousAdd ℂ (Dual ℂ (Truncation f (l + m)))
      refine continuous_pi fun i => ?_
      induction i using Fin.addCases with
      | left i => simpa using continuous_const
      | right i =>
        simp only [Fin.append_right]
        exact (IsModuleTopology.continuous_of_linearMap (LinearMap.lcomp ℂ ℂ s)).comp
          (continuous_apply i)
    · intro W φ hφ
      refine isCoframe_append s hψ hφ fun v => ?_
      obtain ⟨r, rfl⟩ := toTruncation_surjective f (l + m) v
      rw [hG, hA, toTruncation_mem_truncate_iff (pow_add_le hI m)]
      refine ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
      · rw [show s (toTruncation f (l + m) r) = _ from hs ⟨r, h⟩]
        exact h'
      · rw [← hs ⟨r, h⟩]
        exact h'

/-- **The fibre of the nested scheme over an ideal is a Grassmannian.** The pairs of
`C^{[l ≤ l+m]}` with larger ideal `I` form a space homeomorphic to the Grassmannian of the
subspaces of codimension `m` of `I/𝔪I`; the pair of a subspace `W` has as smaller ideal the
elements of `I` with class in `W`. -/
theorem exists_homeomorph_fibre (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) (m : ℕ) :
    ∃ e : Grassmannian ℂ (Generators I) m ≃ₜ
        {P : nestedHilbertSpace f l m // P.1.1.toSubmodule = truncate f (l + m) I},
      ∀ (W : Grassmannian ℂ (Generators I) m) (r : LocalRing f),
        toTruncation f (l + m) r ∈ (e W).1.1.2.toSubmodule ↔
          ∃ h : r ∈ I, toGenerators I ⟨r, h⟩ ∈ W.toSubmodule := by
  obtain ⟨e₀, he₀⟩ := exists_equiv_fibre (m := m) hI
  obtain ⟨e₁, he₁⟩ := exists_equiv_image (m := m) hI (pow_add_le hI m)
  have hg : ∀ (W : Grassmannian ℂ (Generators I) m) (r : LocalRing f),
      toTruncation f (l + m) r ∈ (e₁ (e₀.symm W)).1.1.2.toSubmodule ↔
          ∃ h : r ∈ I, toGenerators I ⟨r, h⟩ ∈ W.toSubmodule := fun W r => by
    rw [he₁, toTruncation_mem_truncate_iff (pow_le_snd (e₀.symm W).2 le_rfl), he₀,
      e₀.apply_symm_apply]
  have := finite_generators hI
  have := finite_truncation f (l + m)
  have hcompact : CompactSpace (Grassmannian ℂ (Generators I) m) := by
    obtain ⟨e, -⟩ := Grassmannian.exists_homeomorph_projectors (Module.finBasis ℂ (Generators I)) m
    have := isCompact_iff_compactSpace.1
      (Grassmannian.isCompact_projectorSet (finrank ℂ (Generators I)) m)
    exact e.symm.compactSpace
  have ht2 : ∀ c, T2Space (Grassmannian ℂ (Truncation f (l + m)) c) := fun c => by
    obtain ⟨e, -⟩ := Grassmannian.exists_homeomorph_projectors
      (Module.finBasis ℂ (Truncation f (l + m))) c
    exact e.isEmbedding.t2Space
  have := ht2 l
  have := ht2 (l + m)
  have hcont : Continuous (e₀.symm.trans e₁) := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 (Continuous.prodMk ?_
      (continuous_of_mem_iff hI _ hg)))
    exact continuous_of_const fun W W' =>
      Grassmannian.ext ((e₁ (e₀.symm W)).2.trans (e₁ (e₀.symm W')).2.symm)
  exact ⟨hcont.homeoOfEquivCompactToT2, hg⟩

end Topology

end Checks.PlaneCurve
