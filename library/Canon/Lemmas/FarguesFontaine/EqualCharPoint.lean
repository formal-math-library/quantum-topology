import Canon.AlgebraicGeometry.Perfectoid.SpaceOverFq
import Canon.Lemmas.AdicSpace.NormPoint
import Canon.Lemmas.FarguesFontaine.RamifiedFrobenius
import Canon.Lemmas.HuberRing.PerfectoidFieldFp
import Mathlib.NumberTheory.LocalField.Basic

/-!
# A point over `𝔽_p((X))` in the setting of the relative Fargues–Fontaine curve

`E = 𝔽_p((X))` is a nonarchimedean local field with residue field `𝔽_p`, the completion `C` of an
algebraic closure of `E` is a perfectoid field over that residue field, and evaluation `X ↦ X`,
`[a] ↦ a` is a homomorphism `θ` from `W_{O_E}(O_C)` to `O_C`.
-/

noncomputable section

open ValuativeRel TensorProduct WittVector Filter Topology

open scoped PowerSeries LaurentSeries

namespace FarguesFontaine.EqualChar

variable (p : ℕ) [Fact p.Prime]

open PerfectoidFieldFp

/-- The valuative relation of the norm of `E = 𝔽_p((X))`. -/
@[instance_reducible]
def valuativeRel : ValuativeRel (LaurentFp p) :=
  .ofValuation (NormedField.valuation (K := LaurentFp p))

attribute [local instance] valuativeRel PerfectoidFieldFp.isRankOneDiscrete
  PerfectoidFieldFp.rankOne PerfectoidFieldFp.normedLaurent PerfectoidFieldFp.ultrametricLaurent
  PerfectoidFieldFp.normedAlgClosure PerfectoidFieldFp.normedAlgebraAlgClosure
attribute [local instance] Fintype.ofFinite WittVector.algebraOfAlgebra

/-- The valuation orders `E` as the norm does. -/
theorem vle_iff (a b : LaurentFp p) : a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖ := Iff.rfl

/-- The valuation orders `E` strictly as the norm does. -/
theorem valuation_lt_iff (a b : LaurentFp p) :
    valuation (LaurentFp p) a < valuation (LaurentFp p) b ↔ ‖a‖ < ‖b‖ := by
  rw [lt_iff_not_ge, lt_iff_not_ge, ← (valuation (LaurentFp p)).vle_iff_le]
  exact not_congr (vle_iff p b a)

/-- The norm topology is the topology of the valuation. -/
theorem isValuativeTopology : IsValuativeTopology (LaurentFp p) where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨y, hy0, hy⟩ := NormedField.exists_norm_lt (LaurentFp p) hε
      refine ⟨Units.mk0 (valuation (LaurentFp p) y) (by simpa using norm_pos_iff.1 hy0), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      refine hs ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((valuation_lt_iff p z y).1 hz).trans hy
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero (LaurentFp p))
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      change valuation (LaurentFp p) (w - x) < γ
      rw [← hy, valuation_lt_iff, ← dist_eq_norm]
      exact hw

/-- A power series as an element of `E`. -/
def ofSeries (F : (ZMod p)⟦X⟧) : LaurentFp p :=
  HahnSeries.ofPowerSeries ℤ (ZMod p) F

/-- The unit ball of `E` consists of the power series. -/
theorem norm_le_one_iff (a : LaurentFp p) : ‖a‖ ≤ 1 ↔ ∃ F, ofSeries p F = a := by
  refine (Valued.toNormedField.norm_le_one_iff (L := (ZMod p)⸨X⸩) (x := a)).trans ?_
  exact LaurentSeries.val_le_one_iff_eq_coe _ _

/-- The variable `X` of `E`. -/
def X : LaurentFp p := ofSeries p PowerSeries.X

/-- The valuation of `X ^ n`. -/
theorem valued_X_pow (n : ℕ) :
    Valued.v (show (ZMod p)⸨X⸩ from X p ^ n) = WithZero.exp (-(n : ℤ)) :=
  LaurentSeries.valuation_X_pow (ZMod p) n

/-- `0 < ‖X‖ < 1`. -/
theorem norm_X : 0 < ‖X p‖ ∧ ‖X p‖ < 1 := by
  have h := valued_X_pow p 1
  rw [pow_one] at h
  refine ⟨norm_pos_iff.2 fun e => ?_, (Valued.toNormedField.norm_lt_one_iff
    (L := (ZMod p)⸨X⸩) (x := X p)).2 ?_⟩
  · rw [e] at h
    exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))
  · rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

/-- A series with vanishing coefficients below `n` has norm at most `‖X‖ ^ n`. -/
theorem norm_le_of_coeff_eq_zero (F : (ZMod p)⟦X⟧) (n : ℕ)
    (h : ∀ m < n, PowerSeries.coeff m F = 0) : ‖ofSeries p F‖ ≤ ‖X p‖ ^ n := by
  rw [← norm_pow]
  refine (Valued.toNormedField.norm_le_iff (L := (ZMod p)⸨X⸩)).2 ?_
  refine le_of_le_of_eq ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod p)).2 ?_)
    (valued_X_pow p n).symm
  intro m hm
  rcases m with m | m
  · rw [Int.ofNat_eq_natCast] at hm ⊢
    exact (LaurentSeries.coeff_coe_powerSeries F m).trans (h m (by omega))
  · exact (PowerSeries.coeff_coe F _).trans (by simp)

/-- The unit ball of `E` is compact. -/
theorem isCompact_closedBall : IsCompact (Metric.closedBall (0 : LaurentFp p) 1) := by
  let : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  have hc : Continuous fun f : ℕ → ZMod p => ofSeries p (PowerSeries.mk f) := by
    refine continuous_iff_continuousAt.2 fun f => Metric.continuousAt_iff'.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_X p).2
    filter_upwards [(isOpen_set_pi (Set.finite_Iio n)
      (fun m _ => isOpen_discrete ({f m} : Set (ZMod p)))).mem_nhds
      (fun m _ => Set.mem_singleton (f m))] with g hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (norm_le_of_coeff_eq_zero p
      (PowerSeries.mk g - PowerSeries.mk f) n fun m hm => ?_)) hn
    · exact congrArg _ (map_sub (HahnSeries.ofPowerSeries ℤ (ZMod p)) _ _).symm
    · simp [show g m = f m from hg m hm]
  convert isCompact_univ.image hc
  ext a
  rw [Metric.mem_closedBall, dist_zero_right, norm_le_one_iff, Set.image_univ]
  exact ⟨fun ⟨F, hF⟩ => ⟨fun m => PowerSeries.coeff m F,
    (congrArg (ofSeries p) (PowerSeries.ext fun m => by simp)).trans hF⟩, fun ⟨f, hf⟩ => ⟨_, hf⟩⟩

/-- `E` is a nonarchimedean local field. -/
theorem isNonarchimedeanLocalField : IsNonarchimedeanLocalField (LaurentFp p) where
  mem_nhds_iff := (isValuativeTopology p).mem_nhds_iff
  toLocallyCompactSpace := IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (isCompact_closedBall p) (Metric.closedBall_mem_nhds 0 zero_lt_one)
  condition := by
    refine ⟨valuation (LaurentFp p) (X p), ?_, fun h => ?_⟩
    · simpa using norm_pos_iff.1 (norm_X p).1
    · rw [← map_one (valuation (LaurentFp p))] at h
      have : valuation (LaurentFp p) (X p) < valuation (LaurentFp p) 1 := by
        rw [valuation_lt_iff, norm_one]; exact (norm_X p).2
      exact this.ne h

attribute [local instance] isNonarchimedeanLocalField

/-- Membership in `O_E`. -/
theorem mem_integer_iff (a : LaurentFp p) : a ∈ 𝒪[LaurentFp p] ↔ ‖a‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← not_lt, ← map_one (valuation (LaurentFp p)),
    valuation_lt_iff, norm_one, not_lt]

/-- `X` as an element of `O_E`. -/
def π : 𝒪[LaurentFp p] := ⟨X p, (mem_integer_iff p _).2 (norm_X p).2.le⟩

/-- An element of `O_E` is a unit iff its norm is `1`. -/
theorem not_isUnit_iff (a : 𝒪[LaurentFp p]) : ¬ IsUnit a ↔ ‖(a : LaurentFp p)‖ < 1 := by
  rw [(Valuation.integer.integers (valuation (LaurentFp p))).isUnit_iff_valuation_eq_one]
  have hle : valuation (LaurentFp p) (a : LaurentFp p) ≤ 1 := a.2
  constructor
  · intro h
    have := lt_of_le_of_ne hle h
    rwa [← map_one (valuation (LaurentFp p)), valuation_lt_iff, norm_one] at this
  · intro h e
    have : valuation (LaurentFp p) (a : LaurentFp p) < valuation (LaurentFp p) 1 := by
      rw [valuation_lt_iff, norm_one]; exact h
    rw [map_one] at this
    exact this.ne e

/-- The constant series `c` in `O_E`. -/
def const : ZMod p →+* 𝒪[LaurentFp p] :=
  ((HahnSeries.ofPowerSeries ℤ (ZMod p)).comp (PowerSeries.C (R := ZMod p))
    : ZMod p →+* LaurentFp p).codRestrict _ fun _ =>
      (mem_integer_iff p _).2 ((norm_le_one_iff p _).2 ⟨_, rfl⟩)

/-- Every element of `O_E` is a constant plus a multiple of `X`. -/
theorem exists_eq_const_add (a : 𝒪[LaurentFp p]) : ∃ c b, a = const p c + π p * b := by
  obtain ⟨F, hF⟩ := (norm_le_one_iff p _).1 ((mem_integer_iff p _).1 a.2)
  refine ⟨PowerSeries.constantCoeff F,
    ⟨ofSeries p (PowerSeries.mk fun m => PowerSeries.coeff (m + 1) F),
      (mem_integer_iff p _).2 ((norm_le_one_iff p _).2 ⟨_, rfl⟩)⟩, Subtype.ext ?_⟩
  refine hF.symm.trans ?_
  show ofSeries p F = ofSeries p _ + ofSeries p _ * ofSeries p _
  exact (congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p))
    ((PowerSeries.eq_X_mul_shift_add_const F).trans (add_comm _ _))).trans
      ((map_add _ _ _).trans (congrArg _ (map_mul _ _ _)))

/-- `X` is a uniformizer. -/
theorem irreducible_π : Irreducible (π p) := by
  have h0 : π p ≠ 0 := fun h => (norm_pos_iff.1 (norm_X p).1) (congrArg Subtype.val h)
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  refine le_antisymm (fun a ha => ?_) (Ideal.span_singleton_le_iff_mem _ |>.2 ?_)
  · obtain ⟨c, b, rfl⟩ := exists_eq_const_add p a
    rcases eq_or_ne c 0 with rfl | hc'
    · rw [map_zero, zero_add]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · refine absurd ?_ ((IsLocalRing.mem_maximalIdeal _).1 ha)
      have hX : π p * b ∈ IsLocalRing.maximalIdeal 𝒪[LaurentFp p] :=
        Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2
          ((not_isUnit_iff p _).2 (norm_X p).2))
      refine IsLocalRing.notMem_maximalIdeal.1 fun h => ?_
      exact IsLocalRing.notMem_maximalIdeal.2 ((IsUnit.mk0 c hc').map (const p))
        ((Ideal.add_mem_iff_left _ hX).1 h)
  · exact (IsLocalRing.mem_maximalIdeal _).2 ((not_isUnit_iff p _).2 (norm_X p).2)

/-- The residue field of `E` is `𝔽_p`. -/
theorem bijective_residue :
    Function.Bijective ((IsLocalRing.residue 𝒪[LaurentFp p]).comp (const p)) := by
  refine ⟨RingHom.injective _, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨c, b, rfl⟩ := exists_eq_const_add p a
  refine ⟨c, ?_⟩
  rw [RingHom.comp_apply, map_add, map_mul, IsLocalRing.residue_eq_zero_iff _ |>.2
    ((IsLocalRing.mem_maximalIdeal _).2 ((not_isUnit_iff p (π p)).2 (norm_X p).2)), zero_mul,
    add_zero]

/-- The isomorphism `𝔽_p ≅ 𝓀[E]`. -/
def residueEquiv : ZMod p ≃+* 𝓀[LaurentFp p] :=
  RingEquiv.ofBijective _ (bijective_residue p)

/-- The residue field has characteristic `p`. -/
theorem charP_residue : CharP 𝓀[LaurentFp p] p :=
  charP_of_injective_ringHom (f := (residueEquiv p).toRingHom) (residueEquiv p).injective p

/-- The map `W(𝔽_p) → O_E` through the constants. -/
@[instance_reducible]
def wittAlgebra : Algebra (WittVector p 𝓀[LaurentFp p]) 𝒪[LaurentFp p] :=
  (((const p).comp (residueEquiv p).symm.toRingHom).comp WittVector.constantCoeff).toAlgebra

/-- `W(k) → O_E` lifts the identity of the residue field. -/
theorem residue_algebraMap :
    let _ := wittAlgebra p
    ∀ w : WittVector p 𝓀[LaurentFp p],
      IsLocalRing.residue 𝒪[LaurentFp p] (algebraMap _ 𝒪[LaurentFp p] w) =
        WittVector.constantCoeff w :=
  fun _ => (residueEquiv p).apply_symm_apply _

attribute [local instance] charP_residue wittAlgebra

/-- The embedding of `E` into `C`. -/
def embed : LaurentFp p →+* PerfectoidFp p :=
  (UniformSpace.Completion.coeRingHom (α := AlgebraicClosure (ZMod p)⸨X⸩)).comp
    (algebraMap (ZMod p)⸨X⸩ (AlgebraicClosure (ZMod p)⸨X⸩))

/-- The embedding keeps the norm. -/
theorem norm_embed (a : LaurentFp p) : ‖embed p a‖ = ‖a‖ :=
  (UniformSpace.Completion.norm_coe _).trans
    (norm_algebraMap' (𝕜' := AlgebraicClosure (ZMod p)⸨X⸩) (show (ZMod p)⸨X⸩ from a))

/-- `C` as an algebra over the residue field of `E`. -/
@[instance_reducible]
def residueAlgebra : Algebra 𝓀[LaurentFp p] (PerfectoidFp p) :=
  ((algebraMap (ZMod p) (PerfectoidFp p)).comp (residueEquiv p).symm.toRingHom).toAlgebra

attribute [local instance] residueAlgebra

/-- `C` is a perfectoid Tate algebra over the residue field of `E`. -/
theorem isPerfectoid : IsPerfectoidTateAlgebra 𝓀[LaurentFp p] (PerfectoidFp p) := by
  refine ⟨NonarchimedeanField.isTateRing, inferInstance,
    fun G hG hC => NonarchimedeanField.exists_le_nhds_of_cauchy G hG hC, ?_⟩
  rw [ringChar.eq 𝓀[LaurentFp p] p]
  exact bijective_frobenius (PerfectoidFp p) p

/-- The Huber pair `(C, O_C)`. -/
abbrev pair : HuberPair (PerfectoidFp p) := NonarchimedeanField.huberPair (PerfectoidFp p)

/-- The image of `X` in `O_C`. -/
def ϖ : (pair p).plus :=
  ⟨embed p (X p), NonarchimedeanField.mem_unitBall_iff.2
    ((norm_embed p _).trans_le (norm_X p).2.le)⟩

/-- `0 < ‖ϖ‖ < 1`. -/
theorem norm_ϖ : 0 < ‖(ϖ p : PerfectoidFp p)‖ ∧ ‖(ϖ p : PerfectoidFp p)‖ < 1 := by
  show 0 < ‖embed p (X p)‖ ∧ ‖embed p (X p)‖ < 1
  rw [norm_embed]
  exact norm_X p

/-- `ϖ` is a pseudo-uniformizer of `C`. -/
theorem isPseudoUniformizer_ϖ : IsPseudoUniformizer (ϖ p : PerfectoidFp p) :=
  NonarchimedeanField.isPseudoUniformizer_iff.2 ⟨norm_pos_iff.1 (norm_ϖ p).1, (norm_ϖ p).2⟩

/-- The residue field acts on `O_C`. -/
theorem algebraMap_mem (a : 𝓀[LaurentFp p]) :
    algebraMap 𝓀[LaurentFp p] (PerfectoidFp p) a ∈ (pair p).plus := by
  have h : ∀ c : ZMod p, (algebraMap (ZMod p) (PerfectoidFp p)) c = embed p (const p c).1 :=
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) (PerfectoidFp p))
      ((embed p).comp ((Subring.subtype _).comp (const p))))
  refine NonarchimedeanField.mem_unitBall_iff.2 ?_
  show ‖algebraMap (ZMod p) (PerfectoidFp p) ((residueEquiv p).symm a)‖ ≤ 1
  rw [h, norm_embed]
  exact (mem_integer_iff p _).1 (const p _).2

/-- `O_C` as an algebra over the residue field of `E`. -/
@[instance_reducible]
def ballAlgebra : Algebra 𝓀[LaurentFp p] (pair p).plus :=
  ((algebraMap 𝓀[LaurentFp p] (PerfectoidFp p)).codRestrict (pair p).plus
    (algebraMap_mem p)).toAlgebra

attribute [local instance] ballAlgebra

/-- `O_C` is perfect. -/
theorem perfectRing_ball : PerfectRing (pair p).plus p := by
  refine ⟨⟨fun x y h => Subtype.ext (frobenius_inj (PerfectoidFp p) p (congrArg Subtype.val h :)),
    fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := PerfectoidFp.exists_pow_eq p (y : PerfectoidFp p)
  refine ⟨⟨x, NonarchimedeanField.mem_unitBall_iff.2 ?_⟩, Subtype.ext hx⟩
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 ?_
  rw [← norm_pow, hx]
  exact NonarchimedeanField.mem_unitBall_iff.1 y.2

/-- `O_C` is complete for the `ϖ`-adic topology. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {ϖ p}) (pair p).plus := by
  have h0 := norm_pos_iff.1 (norm_ϖ p).1
  have hle := NonarchimedeanField.mem_span_singleton_pow_iff (K := PerfectoidFp p) (a := ϖ p) h0
  have mem : ∀ {n : ℕ} {x y : (pair p).plus},
      x ≡ y [SMOD (Ideal.span {ϖ p} ^ n • ⊤ : Submodule (pair p).plus (pair p).plus)] ↔
        ‖(x : PerfectoidFp p) - y‖ ≤ ‖(ϖ p : PerfectoidFp p)‖ ^ n := fun {n x y} => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact hle n (x - y)
  refine { haus' := fun x hx => Subtype.ext (norm_eq_zero.1 ?_), prec' := fun f hf => ?_ }
  · refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_ϖ p).2) fun n => ?_) (norm_nonneg _)
    have h := mem.1 (hx n)
    rwa [ZeroMemClass.coe_zero, sub_zero] at h
  · have hc : CauchySeq fun n => (f n : PerfectoidFp p) := cauchySeq_of_le_geometric _ 1
      (norm_ϖ p).2 fun n => by
        rw [dist_eq_norm, one_mul]; exact mem.1 (hf n.le_succ)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨L, NonarchimedeanField.mem_unitBall_iff.2 (le_of_tendsto' hL.norm fun n =>
      NonarchimedeanField.mem_unitBall_iff.1 (f n).2)⟩, fun n => mem.2 ?_⟩
    refine le_of_tendsto (((tendsto_const_nhds (x := (f n : PerfectoidFp p))).sub hL).norm)
      (eventually_atTop.2 ⟨n, fun m hm => mem.1 (hf hm)⟩)

/-- The ring `W_{O_E}(O_C)`. -/
abbrev Ring : Type :=
  RamifiedWittVector p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus

/-- The evaluation `O_E → O_C`, `X ↦ ϖ`. -/
def evalCoeff : 𝒪[LaurentFp p] →+* (pair p).plus :=
  ((embed p).comp (Subring.subtype _)).codRestrict _ fun a =>
    NonarchimedeanField.mem_unitBall_iff.2 ((norm_embed p _).trans_le ((mem_integer_iff p _).1 a.2))

/-- The map `O_E → k → O_C`, `X ↦ 0`. -/
def residueCoeff : 𝒪[LaurentFp p] →+* (pair p).plus :=
  (algebraMap 𝓀[LaurentFp p] (pair p).plus).comp (IsLocalRing.residue _)

/-- `O_C` as an algebra over `W(k)`. -/
@[instance_reducible]
def wittBallAlgebra : Algebra (WittVector p 𝓀[LaurentFp p]) (pair p).plus :=
  ((algebraMap 𝓀[LaurentFp p] (pair p).plus).comp WittVector.constantCoeff).toAlgebra

attribute [local instance] wittBallAlgebra

/-- Evaluation restricts to the action of `k` on `W(k)`. -/
theorem evalCoeff_algebraMap (w : WittVector p 𝓀[LaurentFp p]) :
    evalCoeff p (algebraMap _ _ w) = algebraMap _ (pair p).plus w :=
  Subtype.ext (RingHom.congr_fun (Subsingleton.elim
    ((embed p).comp ((Subring.subtype _).comp (const p)))
    (algebraMap (ZMod p) (PerfectoidFp p))) ((residueEquiv p).symm w.constantCoeff))

/-- Reduction restricts to the action of `k` on `W(k)`. -/
theorem residueCoeff_algebraMap (w : WittVector p 𝓀[LaurentFp p]) :
    residueCoeff p (algebraMap _ _ w) = algebraMap _ (pair p).plus w :=
  congrArg (algebraMap 𝓀[LaurentFp p] (pair p).plus) (residue_algebraMap p w)

variable (ev : 𝒪[LaurentFp p] →+* (pair p).plus)
  (hev : ∀ w : WittVector p 𝓀[LaurentFp p],
    ev (algebraMap _ _ w) = algebraMap _ (pair p).plus w)
  (hπ : ev (π p) ∈ Ideal.span {ϖ p})

/-- The map `a ⊗ w ↦ ev(a) · w₀` on `O_E ⊗ W(O_C)`. -/
def thetaTensor :
    𝒪[LaurentFp p] ⊗[WittVector p 𝓀[LaurentFp p]] WittVector p (pair p).plus →ₐ[
      WittVector p 𝓀[LaurentFp p]] (pair p).plus :=
  Algebra.TensorProduct.lift
    { toRingHom := ev
      commutes' := hev }
    { toRingHom := WittVector.constantCoeff
      commutes' := fun _ => rfl }
    fun _ _ => Commute.all _ _

/-- `thetaTensor` on a pure tensor. -/
theorem thetaTensor_tmul (a : 𝒪[LaurentFp p]) (w : WittVector p (pair p).plus) :
    thetaTensor p ev hev (a ⊗ₜ w) = ev a * w.constantCoeff :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

include hπ in
/-- `thetaTensor` maps `(π ⊗ 1)ⁿ` into `(ϖ)ⁿ`. -/
theorem pow_le_comap (n : ℕ) :
    Ideal.span {π p ⊗ₜ[WittVector p 𝓀[LaurentFp p]] (1 : WittVector p (pair p).plus)} ^ n ≤
      (Ideal.span {ϖ p} ^ n).comap (thetaTensor p ev hev).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  refine Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_) n
  show thetaTensor p ev hev (π p ⊗ₜ 1) ∈ _
  rwa [thetaTensor_tmul, map_one, mul_one]

/-- The maps to the quotients of a completion induced by a ring map are compatible. -/
theorem quotientMap_compat {A S : Type*} [CommRing A] [CommRing S] (I : Ideal A) (J : Ideal S)
    (f : A →+* S) (h : ∀ n, I ^ n ≤ (J ^ n).comap f) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp
        ((Ideal.quotientMap (J ^ n) f (h n)).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (J ^ m) f (h m)).comp (AdicCompletion.evalₐ I m).toRingHom :=
  RingHom.ext fun x => by
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I _ x
    have h' := AdicCompletion.Ideal.mk_eq_mk I hmn s
    rw [Ideal.Quotient.eq] at h'
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    change Ideal.Quotient.factor _ _ = _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact h m h'

/-- The homomorphism `W_{O_E}(O_C) → O_C` with `a ↦ ev(a)` and `[x] ↦ x`. -/
def theta : Ring p →+* (pair p).plus :=
  haveI := isAdicComplete p
  IsAdicComplete.liftRingHom (Ideal.span {ϖ p})
    (fun n => (Ideal.quotientMap (Ideal.span {ϖ p} ^ n) (thetaTensor p ev hev).toRingHom
      (pow_le_comap p ev hev hπ n)).comp (AdicCompletion.evalₐ _ n).toRingHom)
    (quotientMap_compat _ _ _ (pow_le_comap p ev hev hπ))

/-- `theta` extends `thetaTensor`. -/
theorem theta_algebraMap
    (s : 𝒪[LaurentFp p] ⊗[WittVector p 𝓀[LaurentFp p]] WittVector p (pair p).plus) :
    theta p ev hev hπ (algebraMap _ (Ring p) s) = thetaTensor p ev hev s := by
  have := isAdicComplete p
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {ϖ p})]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, theta]
  refine (IsAdicComplete.mk_liftRingHom _ _
    (quotientMap_compat _ _ _ (pow_le_comap p ev hev hπ)) n _).trans ?_
  simp [AdicCompletion.algebraMap_apply]

/-- `theta` on the coefficients. -/
theorem theta_coeffHom (a : 𝒪[LaurentFp p]) :
    theta p ev hev hπ (RamifiedWittVector.coeffHom p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus a) = ev a := by
  refine (theta_algebraMap p ev hev hπ (a ⊗ₜ 1)).trans ?_
  rw [thetaTensor_tmul, map_one, mul_one]

/-- `theta` on Teichmüller lifts. -/
theorem theta_teichmuller (a : (pair p).plus) :
    theta p ev hev hπ (WittVector.RamifiedWittVector.teichmuller p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ a) = a := by
  refine (theta_algebraMap p ev hev hπ (1 ⊗ₜ WittVector.teichmuller p a)).trans ?_
  rw [thetaTensor_tmul, map_one, one_mul]
  exact WittVector.teichmuller_coeff_zero p a

/-- The valuation `a ↦ ‖θ(a)‖` of `W_{O_E}(O_C)`. -/
@[instance_reducible]
def value : ValuativeRel (Ring p) :=
  (ValuativeRel.ofValuation (NormedField.valuation (K := PerfectoidFp p))).comap
    ((Subring.subtype _).comp (theta p ev hev hπ))

/-- The order of `value`. -/
theorem value_vle_iff (a b : Ring p) :
    (value p ev hev hπ).vle a b ↔
      ‖(theta p ev hev hπ a : PerfectoidFp p)‖ ≤ ‖(theta p ev hev hπ b : PerfectoidFp p)‖ :=
  Iff.rfl

/-- `value` is at most `1`. -/
theorem value_le_one (a : Ring p) : (value p ev hev hπ).vle a 1 := by
  rw [value_vle_iff, map_one, OneMemClass.coe_one, norm_one]
  exact NonarchimedeanField.mem_unitBall_iff.1 (theta p ev hev hπ a).2

/-- `value` is continuous for the `(π, [ϖ])`-adic topology. -/
theorem isContinuous_value :
    @ValuativeRel.IsContinuous _ _
      (RamifiedWittVector.definingIdeal p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus (ϖ p)).adicTopology
      (value p ev hev hπ) := by
  let I := RamifiedWittVector.definingIdeal p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus (ϖ p)
  let _ := I.adicTopology
  have hI : I.map (theta p ev hev hπ) ≤ Ideal.span {ϖ p} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩
    · rw [theta_coeffHom]; exact hπ
    · rw [theta_teichmuller]; exact Ideal.mem_span_singleton_self _
  have h0 := norm_pos_iff.1 (norm_ϖ p).1
  intro b
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : ‖(theta p ev hev hπ a : PerfectoidFp p)‖ <
      ‖(theta p ev hev hπ b : PerfectoidFp p)‖ := not_le.1 ha
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt ha') (norm_ϖ p).2
  rw [(Ideal.hasBasis_nhds_adic I a).mem_iff]
  refine ⟨n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' := Ideal.mem_map_of_mem (theta p ev hev hπ) hy
  rw [Ideal.map_pow] at hy'
  replace hy' := (NonarchimedeanField.mem_span_singleton_pow_iff h0 n _).1
    (Ideal.pow_right_mono hI n hy')
  change ¬ (_ ≤ ‖(theta p ev hev hπ (a + y) : PerfectoidFp p)‖)
  rw [not_le, map_add, Subring.coe_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha' (hy'.trans_lt hn))

/-- The hypothesis of `theta` for evaluation. -/
theorem evalCoeff_π_mem : evalCoeff p (π p) ∈ Ideal.span {ϖ p} :=
  Ideal.mem_span_singleton_self _

/-- The hypothesis of `theta` for reduction. -/
theorem residueCoeff_π : residueCoeff p (π p) = 0 := by
  rw [residueCoeff, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2
    ((IsLocalRing.mem_maximalIdeal _).2 ((not_isUnit_iff p (π p)).2 (norm_X p).2)), map_zero]

/-- The hypothesis of `theta` for reduction. -/
theorem residueCoeff_π_mem : residueCoeff p (π p) ∈ Ideal.span {ϖ p} := by
  rw [residueCoeff_π]; exact Ideal.zero_mem _

/-- The valuation of the point `X ↦ ϖ` of the punctured locus. -/
abbrev pointValue : ValuativeRel (Ring p) :=
  value p (evalCoeff p) (evalCoeff_algebraMap p) (evalCoeff_π_mem p)

/-- The valuation of the point `X ↦ 0`, outside the punctured locus. -/
abbrev outsideValue : ValuativeRel (Ring p) :=
  value p (residueCoeff p) (residueCoeff_algebraMap p) (residueCoeff_π_mem p)

/-- `|π[ϖ]| ≠ 0` at the point `X ↦ ϖ`. -/
theorem not_vle_puncture :
    ¬ (pointValue p).vle (RamifiedWittVector.puncture p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus (ϖ p)) 0 := by
  rw [value_vle_iff, map_zero, ZeroMemClass.coe_zero, norm_zero, map_mul, theta_coeffHom,
    theta_teichmuller]
  rw [not_le, Subring.coe_mul, norm_mul]
  exact mul_pos (norm_ϖ p).1 (norm_ϖ p).1

/-- `|π[ϖ]| = 0` at the point `X ↦ 0`. -/
theorem vle_puncture_outside :
    (outsideValue p).vle (RamifiedWittVector.puncture p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus (ϖ p)) 0 := by
  rw [value_vle_iff, map_mul, theta_coeffHom, residueCoeff_π, zero_mul, map_zero]

/-- The iterated Frobenius raises Teichmüller lifts to powers and fixes the coefficients. -/
theorem theta_frobenius_iterate (j : ℕ) :
    let _ := perfectRing_ball p
    theta p ev hev hπ ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus)^[j]
        (WittVector.RamifiedWittVector.teichmuller p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (ϖ p))) =
      ϖ p ^ Fintype.card 𝓀[LaurentFp p] ^ j ∧
    theta p ev hev hπ ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus)^[j]
        (RamifiedWittVector.coeffHom p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (π p))) = ev (π p) := by
  intro _
  constructor
  · suffices h : (FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus)^[j]
        (WittVector.RamifiedWittVector.teichmuller p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (ϖ p)) =
        WittVector.RamifiedWittVector.teichmuller p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _
          (ϖ p ^ Fintype.card 𝓀[LaurentFp p] ^ j) by
      rw [h, theta_teichmuller]
    induction j with
    | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, RamifiedWittVector.frobenius_teichmuller, ← map_pow,
        ← pow_mul, pow_succ]
  · suffices h : (FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus)^[j]
        (RamifiedWittVector.coeffHom p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (π p)) =
        RamifiedWittVector.coeffHom p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (π p) by
      rw [h, theta_coeffHom]
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, RamifiedWittVector.frobenius_coeffHom]

/-- At the point `X ↦ ϖ` one has `|π| = |[ϖ]|`. -/
theorem pointValue_vle :
    (pointValue p).vle (RamifiedWittVector.coeffHom p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (π p))
      (WittVector.RamifiedWittVector.teichmuller p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus (ϖ p)) := by
  rw [value_vle_iff, theta_coeffHom, theta_teichmuller]
  rfl

/-- At a proper Frobenius translate of the point `X ↦ ϖ` one has `|[ϖ]| < |π|`. -/
theorem not_pointValue_vle_iterate {j : ℕ} (hj : 0 < j) :
    let _ := perfectRing_ball p
    ¬ (pointValue p).vle
      ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus)^[j]
        (RamifiedWittVector.coeffHom p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (π p)))
      ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus)^[j]
        (WittVector.RamifiedWittVector.teichmuller p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) _ (ϖ p))) := by
  intro _
  have h := theta_frobenius_iterate p (evalCoeff p) (evalCoeff_algebraMap p) (evalCoeff_π_mem p) j
  rw [value_vle_iff, h.1, h.2, not_le, SubmonoidClass.coe_pow, norm_pow]
  exact lt_of_lt_of_eq (pow_lt_self_of_lt_one₀ (norm_ϖ p).1 (norm_ϖ p).2
    (Nat.one_lt_pow hj.ne' Fintype.one_lt_card)) rfl

/-- The point `X ↦ ϖ` pulled back along the Frobenius. -/
@[instance_reducible]
def translateValue : ValuativeRel (Ring p) :=
  haveI := perfectRing_ball p
  (pointValue p).comap
    (FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p)
      (pair p).plus : Ring p →+* Ring p)

/-- `translateValue` is continuous for the `(π, [ϖ])`-adic topology. -/
theorem isContinuous_translateValue :
    @ValuativeRel.IsContinuous _ _
      (RamifiedWittVector.definingIdeal p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus
        (ϖ p)).adicTopology (translateValue p) := by
  have := perfectRing_ball p
  let _ := (RamifiedWittVector.definingIdeal p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus
        (ϖ p)).adicTopology
  intro b
  exact (isContinuous_value p _ _ _ _).preimage
    (RamifiedWittVector.continuous_frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus
      (ϖ p))

/-- `translateValue` is at most `1`. -/
theorem translateValue_le_one (a : Ring p) : (translateValue p).vle a 1 := by
  have := perfectRing_ball p
  show (pointValue p).vle _ ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p]
    𝒪[LaurentFp p] (π p) (pair p).plus : Ring p →+* Ring p) 1)
  rw [map_one]
  exact value_le_one p _ _ _ _

/-- `|π[ϖ]| ≠ 0` at the translated point. -/
theorem not_vle_puncture_translate :
    ¬ (translateValue p).vle
      (RamifiedWittVector.puncture p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p) (pair p).plus (ϖ p)) 0 := by
  have := perfectRing_ball p
  have h := theta_frobenius_iterate p (evalCoeff p) (evalCoeff_algebraMap p) (evalCoeff_π_mem p) 1
  simp only [Function.iterate_one, pow_one] at h
  show ¬ (pointValue p).vle ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p]
    𝒪[LaurentFp p] (π p) (pair p).plus : Ring p →+* Ring p) _)
      ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p)
        (pair p).plus : Ring p →+* Ring p) 0)
  rw [map_zero, value_vle_iff, RingEquiv.coe_toRingHom, RamifiedWittVector.puncture, map_mul,
    map_mul, h.1, h.2, map_zero, ZeroMemClass.coe_zero, norm_zero, not_le, Subring.coe_mul,
    norm_mul, SubmonoidClass.coe_pow, norm_pow]
  exact mul_pos (norm_ϖ p).1 (pow_pos (norm_ϖ p).1 _)

/-- If no proper iterate of a surjection `f` preserves a pair in a relation, two different
iterates of `f` induce different relations. -/
theorem iterate_ne_of_surjective {α : Type*} (r : α → α → Prop) {f : α → α}
    (hf : Function.Surjective f) {c d : α} (hcd : r c d)
    (h : ∀ j : ℕ, 0 < j → ¬ r (f^[j] c) (f^[j] d)) {k l : ℕ} (hkl : k < l) :
    ¬ ∀ a b, r (f^[k] a) (f^[k] b) ↔ r (f^[l] a) (f^[l] b) := fun hiff => by
  obtain ⟨a, rfl⟩ := hf.iterate k c
  obtain ⟨b, rfl⟩ := hf.iterate k d
  refine h (l - k) (Nat.sub_pos_of_lt hkl) ?_
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hkl.le]
  exact (hiff a b).1 hcd

/-- Different iterates of the Frobenius move the point `X ↦ ϖ` to different valuations. -/
theorem pointValue_iterate_ne {k l : ℕ} (hkl : k < l) :
    let _ := perfectRing_ball p
    ¬ ∀ a b, (pointValue p).vle
        ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p)
          (pair p).plus)^[k] a)
        ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p)
          (pair p).plus)^[k] b) ↔
      (pointValue p).vle
        ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p)
          (pair p).plus)^[l] a)
        ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[LaurentFp p] 𝒪[LaurentFp p] (π p)
          (pair p).plus)^[l] b) := by
  intro _
  exact iterate_ne_of_surjective (pointValue p).vle (RingEquiv.surjective _) (pointValue_vle p)
    (fun j hj => not_pointValue_vle_iterate p hj) hkl

end FarguesFontaine.EqualChar
