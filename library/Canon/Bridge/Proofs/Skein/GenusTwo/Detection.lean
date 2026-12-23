/-
Detection of classical skeins of the surface of genus two by three twists.
-/
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Detection

/-!
# Detection by the twists about the three circles of the upper sheet

A non-zero skein at `A = -1` of the standard surface of genus two has a non-zero trace in the
standard handlebody after a product of twists about the circles of the upper sheet round one or
both holes. The twists of tuples round the last holes on the lower sheet act, up to conjugation,
as such twists.

## Main results

* `Canon.StandardSurface.eq_zero_of_forall_traceForm_twists`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff MatrixGroups Topology
open Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The `n`-fold twist round the first `j` holes conjugates their loops and moves the arcs. -/
private theorem loopAction_twist_zero {j : ℕ} (hj0 : 0 < j) (hjg : j ≤ g) (n : ℤ) (k : ℕ) :
    loopAction (twist g hj0 hjg n) (twist_base _ _ _) ((loops g).x k) =
        (if k < j then prefixProd (loops g).x j ^ (-n) * (loops g).x k *
          prefixProd (loops g).x j ^ n else (loops g).x k) ∧
      loopAction (twist g hj0 hjg n) (twist_base _ _ _) ((loops g).s k) =
        if k < j then (loops g).s k * prefixProd (loops g).x j ^ n else (loops g).s k := by
  obtain ⟨hA, hF⟩ := mapOfEq_twist_loops hj0 hjg n k
  obtain ⟨hA', -⟩ := mapOfEq_twist_loops hj0 hjg n (k + 1)
  simp only [prefixProd_upperLoop]
  simp only [loopAction, loops, upperLoop, arcLoop, map_mul, map_inv, hA, hA', hF,
    crossing_zero, Nat.zero_le, true_and]
  constructor
  · rcases lt_trichotomy (k + 1) j with hk | rfl | hk
    · simp only [show k < j by omega, hk, if_true]
      group
    · simp only [k.lt_succ_self, if_true, lt_irrefl, if_false]
      group
    · simp only [show ¬k < j by omega, show ¬k + 1 < j by omega, if_false]
  · split_ifs with hk
    · group
    · group

/-- The single twist along the `i`-th hole multiplies its arc by its loop. -/
private theorem loopAction_twist_handle {i : ℕ} (hi : i < g) (k : ℕ) :
    loopAction (twist g i.lt_succ_self hi 1) (twist_base _ _ _) ((loops g).x k) = (loops g).x k ∧
      loopAction (twist g i.lt_succ_self hi 1) (twist_base _ _ _) ((loops g).s k) =
        if k = i then (loops g).s k * (loops g).x i else (loops g).s k := by
  obtain ⟨hA, hF⟩ := mapOfEq_twist_loops i.lt_succ_self hi 1 k
  obtain ⟨hA', -⟩ := mapOfEq_twist_loops i.lt_succ_self hi 1 (k + 1)
  simp only [loopAction, loops, upperLoop, arcLoop, map_mul, map_inv, hA, hA', hF]
  constructor
  · rcases lt_trichotomy k i with hk | rfl | hk
    · rcases eq_or_ne (k + 1) i with rfl | hk'
      · simp only [show ¬(k + 1 ≤ k ∧ k < k + 1 + 1) by omega, if_false,
          show k + 1 ≤ k + 1 ∧ k + 1 < k + 1 + 1 by omega, and_self, if_true]
        group
      · simp only [show ¬(i ≤ k ∧ k < i + 1) by omega, if_false,
          show ¬(i ≤ k + 1 ∧ k + 1 < i + 1) by omega]
    · simp only [show k ≤ k ∧ k < k + 1 by omega, and_self, if_true,
        show ¬(k ≤ k + 1 ∧ k + 1 < k + 1) by omega, if_false]
      group
    · simp only [show ¬(i ≤ k ∧ k < i + 1) by omega, if_false,
        show ¬(i ≤ k + 1 ∧ k + 1 < i + 1) by omega]
  · rcases eq_or_ne k i with rfl | hk
    · simp only [show k ≤ k ∧ k < k + 1 by omega, and_self, if_true]
      group
    · simp only [show ¬(i ≤ k ∧ k < i + 1) by omega, hk, if_false]
      group

/-- The action of `φ` on the loops is that of the tuple `Q` up to one conjugation. -/
private def ActsAs (φ : Surface 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface 2)
    (Q : Tuple (FundamentalGroup (Surface 2) (base 2))) : Prop :=
  ∃ (hb : φ (base 2) = base 2) (a : FundamentalGroup (Surface 2) (base 2)), ∀ k < 2,
    loopAction φ hb ((loops 2).x k) = a * Q.x k * a⁻¹ ∧
      loopAction φ hb ((loops 2).s k) = a * Q.s k * a⁻¹

/-- The identity acts as the loops. -/
private theorem actsAs_refl : ActsAs (Diffeomorph.refl (𝓡 2) (Surface 2) ∞) (loops 2) :=
  ⟨rfl, 1, fun k _ => by simp only [loopAction_refl, one_mul, inv_one, mul_one, and_self]⟩

/-- Each twist of tuples is, up to conjugation, trivial or one of the twists of the three
circles. -/
private theorem exists_twist_actsAs {τ : Twist} (hτ : τ.Valid 2) :
    ActsAs (Diffeomorph.refl (𝓡 2) (Surface 2) ∞) (τ.self 2 (loops 2)) ∨
      ∃ (i j : ℕ) (h : i < j) (hj : j ≤ 2) (n : ℤ), (n = 1 ∨ n = -1) ∧
        ActsAs (twist 2 h hj n) (τ.self 2 (loops 2)) := by
  have hrel : prefixProd (loops 2).y 2 = prefixProd (loops 2).x 2 := relation_loops
  cases τ with
  | handle i =>
    refine Or.inr ⟨i, i + 1, i.lt_succ_self, hτ, 1, Or.inl rfl, twist_base _ _ _, 1, fun k _ => ?_⟩
    obtain ⟨hx, hs⟩ := loopAction_twist_handle (show i < 2 from hτ) k
    simp only [one_mul, inv_one, mul_one, hx, hs, Twist.self, Twist.act, Twist.center, and_self]
  | inner j =>
    have hj : j ≤ 2 := hτ
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine Or.inl ⟨rfl, 1, fun k _ => ?_⟩
      simp only [loopAction_refl, Twist.self, Twist.act, Nat.not_lt_zero, if_false, one_mul,
        inv_one, mul_one, and_self]
    · refine Or.inr ⟨0, j, hj0, hj, -1, Or.inr rfl, twist_base _ _ _, 1, fun k _ => ?_⟩
      obtain ⟨hx, hs⟩ := loopAction_twist_zero hj0 hj (-1) k
      simp only [one_mul, inv_one, mul_one, hx, hs, Twist.self, Twist.act, Twist.center]
      constructor <;> split_ifs <;> group
  | outer j =>
    have hj : j ≤ 2 := hτ
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · refine Or.inr ⟨0, 2, two_pos, le_rfl, 1, Or.inl rfl, twist_base _ _ _,
        (prefixProd (loops 2).x 2)⁻¹, fun k hk => ?_⟩
      obtain ⟨hx, hs⟩ := loopAction_twist_zero two_pos le_rfl 1 k
      simp only [hx, hs, hk, if_true, Twist.self, Twist.act, Twist.center, Nat.zero_le,
        suffixProd_zero, hrel]
      constructor <;> group
    · refine Or.inr ⟨1, 2, Nat.one_lt_two, le_rfl, 1, Or.inl rfl, twist_base _ _ _, 1,
        fun k hk => ?_⟩
      obtain ⟨hx, hs⟩ := loopAction_twist_handle (show 1 < 2 from Nat.one_lt_two) k
      have hm : suffixProd 2 (loops 2).y 1 =
          (loops 2).s 1 * (loops 2).x 1 * ((loops 2).s 1)⁻¹ := by
        rw [suffixProd_eq_mul, suffixProd_self, mul_one]; rfl
      simp only [one_mul, inv_one, mul_one, hx, hs, Twist.self, Twist.act, Twist.center, hm,
        true_and]
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · simp
      · simp only [le_refl, if_true]
        group
    · refine Or.inl ⟨rfl, 1, fun k hk => ?_⟩
      simp only [loopAction_refl, Twist.self, Twist.act, Nat.not_le.2 hk, if_false, one_mul,
        inv_one, mul_one, and_self]

/-- Actions up to conjugation compose. -/
private theorem ActsAs.trans {T φ : Surface 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface 2} {τ : Twist}
    (hτ : τ.Valid 2) {Q : Tuple (FundamentalGroup (Surface 2) (base 2))}
    (hT : ActsAs T (τ.self 2 (loops 2))) (hφ : ActsAs φ Q) :
    ActsAs (T.trans φ) (τ.self 2 Q) := by
  obtain ⟨hb, b, hT⟩ := hT
  obtain ⟨ha, a, hφ⟩ := hφ
  refine ⟨by simp [hb, ha], loopAction φ ha b * a, fun k hk => ?_⟩
  have hc := Twist.self_congr hτ (P := (loops 2).map (loopAction φ ha))
    (P' := Q.map (MulAut.conj a).toMonoidHom) (fun i hi => (hφ i hi).1) fun i hi => (hφ i hi).2
  rw [Twist.self_map, Twist.self_map] at hc
  have hcx : loopAction φ ha ((τ.self 2 (loops 2)).x k) = a * (τ.self 2 Q).x k * a⁻¹ := hc.1 k hk
  have hcs : loopAction φ ha ((τ.self 2 (loops 2)).s k) = a * (τ.self 2 Q).s k * a⁻¹ := hc.2 k hk
  rw [loopAction_trans T φ hb ha, loopAction_trans T φ hb ha, (hT k hk).1, (hT k hk).2]
  simp only [map_mul, map_inv, hcx, hcs]
  constructor <;> group

/-- Conjugate representations have one trace on every skein. -/
private theorem traceHom_conj (M : SL(2, ℂ))
    (ρ : FundamentalGroup (Surface g) (base g) →* SL(2, ℂ))
    (u : SkeinAlgebra (StandardCollar.orientation g) ℂ (-1)) :
    Skein.traceHom ((MulAut.conj M).toMonoidHom.comp ρ) (StandardCollar.orientation g) u =
      Skein.traceHom ρ (StandardCollar.orientation g) u := by
  induction u using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmk c L =>
    have hg : ∀ i, ∃ γ : FundamentalGroup (Surface g) (base g),
        LoopRepresents (fun t => (L.curve i t).1) γ := fun i =>
      Skein.exists_loopRepresents
        ((Skein.thickeningProjection (Surface g)).comp (Skein.curveMap L i))
        ((Skein.isCircuit_curveMap L i).periodic.comp Prod.fst) (base g)
    choose γ hγ using hg
    rw [map_smul, map_smul, Skein.traceHom_mk _ _ L γ hγ, Skein.traceHom_mk ρ _ L γ hγ]
    refine congrArg (c • ·) (Finset.prod_congr rfl fun i _ => congrArg Neg.neg ?_)
    show Matrix.trace ((M * ρ (γ i) * M⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **Detection.** A skein at `A = -1` of the standard surface of genus two vanishes if its traces
in the standard handlebody vanish after every diffeomorphism of a class that holds the identity
and is closed under composition with the twists of the three circles. -/
theorem eq_zero_of_forall_traceForm_twists {u : SkeinAlgebra (StandardCollar.orientation 2) ℂ (-1)}
    (P : (Surface 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface 2) → Prop)
    (hP₁ : P (Diffeomorph.refl (𝓡 2) (Surface 2) ∞))
    (hP₂ : ∀ {i j : ℕ} (h : i < j) (hj : j ≤ 2) {n : ℤ}, (n = 1 ∨ n = -1) →
      ∀ φ, P φ → P ((twist 2 h hj n).trans φ))
    (hall : ∀ φ, P φ → ∀ (hφ : IsOrientationPreserving (StandardCollar.orientation 2)
        (StandardCollar.orientation 2) φ) (y : standardHandlebodyUnion [2])
      (rep : FundamentalGroup (standardHandlebodyUnion [2]) y →* SL(2, ℂ)),
      Skein.traceForm rep (standardHandlebodyOrientation [2])
        (SkeinModule.map ℂ (-1)
          ((StandardCollar.isBoundaryCollar 2).contMDiff_upperEmbedding φ.contMDiff)
          ((StandardCollar.isBoundaryCollar 2).injective_upperEmbedding φ.injective)
          ((StandardCollar.isBoundaryCollar 2).isOrientationPreserving_upperEmbedding
              φ.contMDiff hφ)
          u) = 0) :
    u = 0 := by
  by_contra hu
  obtain ⟨f, hf⟩ := exists_evalRepresentation_eq_traceHom u
  suffices h0 : ∀ ρ : FundamentalGroup (Surface 2) (base 2) →* SL(2, ℂ),
      Skein.traceHom ρ (StandardCollar.orientation 2) u = 0 by
    have hred : IsReduced (characterRing (FundamentalGroup (Surface 2) (base 2))) :=
      Relator.isReduced_characterRing_of_surfaceGroup
        (SurfaceCells.isFreeGroup_or_surfaceGroup (𝓡 2) finrank_euclideanSpace_fin (base 2))
    obtain ⟨ρ, hρ⟩ := SkeinAlgebra.exists_traceHom_ne_zero
      finrank_euclideanSpace_fin (StandardCollar.orientation 2) (base 2) hu
    exact hρ (h0 ρ)
  intro ρ
  rw [← hf]
  refine eval_eq_zero_of_forall_twisted_handlebody f (fun X L hL ρ₁ hρ₁ => ?_) _
  obtain ⟨φ, hφP, hφe, hb, a, hact⟩ : ∃ φ, P φ ∧ ⇑φ =ᶠ[𝓝 (base 2)] id ∧
      ActsAs φ (Twist.seq 2 L (loops 2)) := by
    clear hρ₁ hf hu hall ρ₁ ρ f X
    induction L with
    | nil => exact ⟨_, hP₁, .rfl, actsAs_refl⟩
    | cons τ L ih =>
      obtain ⟨φ, hφP, hφe, hφ⟩ := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
      have hτ := hL τ List.mem_cons_self
      rcases exists_twist_actsAs hτ with h | ⟨i, j, hij, hj, n, hn, h⟩
      · exact ⟨φ, hφP, hφe, by
          simpa [Twist.seq, show (Diffeomorph.refl (𝓡 2) (Surface 2) ∞).trans φ = φ from
            Diffeomorph.ext fun _ => rfl] using ActsAs.trans hτ h hφ⟩
      · refine ⟨_, hP₂ hij hj hn φ hφP, ?_, ActsAs.trans hτ h hφ⟩
        filter_upwards [twist_eventuallyEq_id (g := 2) hij hj n, hφe] with p h1 h2
        show φ (twist 2 hij hj n p) = p
        rw [h1]; exact h2
  have hφ := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation 2) φ hφe
  obtain ⟨τ, hτ⟩ := exists_planeHom (g := 2) X
  let T : FundamentalGroup (Surface 2) (base 2) →* SL(2, ℂ) :=
    τ.comp (FundamentalGroup.mapOfEq (planeMap 2) rfl)
  let ρ₂ := T.comp (loopAction φ hb)
  let ρ' := (MulAut.conj (T a)⁻¹).toMonoidHom.comp ρ₂
  have hTL : ((Twist.seq 2 L (loops 2)).map T) = Twist.seq 2 L ((loops 2).map T) :=
    (Twist.seq_map T 2 L (loops 2)).symm
  have hρ' : ρ'.comp (presentation 2) = ρ₁ := PresentedGroup.ext fun x => by
    rw [hρ₁]
    have hof : presentation 2 (PresentedGroup.of x) = (loops 2).standard 2 x := by
      unfold presentation representationOfTuple
      exact PresentedGroup.toGroup.of _
    rw [MonoidHom.comp_apply, hof]
    show ((ρ' : _ → _) ∘ (loops 2).standard 2) x = _
    rw [← Tuple.standard_map]
    refine congrFun (Tuple.standard_congr (fun i hi => ?_) fun i hi => ?_) x
    · show (T a)⁻¹ * T (loopAction φ hb ((loops 2).x i)) * ((T a)⁻¹)⁻¹ = _
      rw [(hact i hi).1, map_mul, map_mul, map_inv]
      have e : T ((Twist.seq 2 L (loops 2)).x i) = (Twist.seq 2 L (Tuple.handlebody X)).x i := by
        refine Eq.trans (congrFun (congrArg Tuple.x hTL) i) ?_
        exact (Twist.seq_congr hL (fun k hk => (hτ k hk).1) fun k hk => (hτ k hk).2).1 i hi
      rw [e]; group
    · show (T a)⁻¹ * T (loopAction φ hb ((loops 2).s i)) * ((T a)⁻¹)⁻¹ = _
      rw [(hact i hi).2, map_mul, map_mul, map_inv]
      have e : T ((Twist.seq 2 L (loops 2)).s i) = (Twist.seq 2 L (Tuple.handlebody X)).s i := by
        refine Eq.trans (congrFun (congrArg Tuple.s hTL) i) ?_
        exact (Twist.seq_congr hL (fun k hk => (hτ k hk).1) fun k hk => (hτ k hk).2).2 i hi
      rw [e]; group
  rw [← hρ', hf, traceHom_conj]
  let hc := StandardCollar.isBoundaryCollar 2
  let e₀ : C(Surface 2 × openUnitInterval, standardHandlebodyUnion [2]) :=
    ⟨IsBoundaryCollar.upperEmbedding (StandardCollar.collar 2) φ,
      (hc.contMDiff_upperEmbedding φ.contMDiff).continuous⟩
  let F : C(Surface 2 × openUnitInterval, PuncturedPlane 2) :=
    ((planeMap 2).comp ⟨φ, φ.continuous⟩).comp (Skein.thickeningProjection (Surface 2))
  have hhom : F.Homotopic ((handlebodyPlane 2).comp e₀) := by
    refine ((planeMap_homotopic_collar (g := 2) middleHeight).comp
      (ContinuousMap.Homotopic.refl
        ((⟨φ, φ.continuous⟩ : C(Surface 2, Surface 2)).comp
          (Skein.thickeningProjection (Surface 2))))).trans ?_
    refine ⟨⟨⟨fun z => handlebodyPlane 2 (StandardCollar.collar 2 (φ z.2.1,
      ⟨(1 - (z.1 : ℝ)) * (middleHeight : ℝ) + z.1 * (Skein.raise z.2).2,
        convex_Ioo (0 : ℝ) 1 middleHeight.2 (Skein.raise z.2).2.2
          (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩)),
        (handlebodyPlane 2).continuous.comp ((StandardCollar.contMDiff_collar 2).continuous.comp
          ((φ.continuous.comp (by fun_prop)).prodMk (Continuous.subtype_mk (by
            have := (Skein.contMDiff_raise (I := 𝓡 2) (F := Surface 2)).continuous
            fun_prop) _)))⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact congrArg (fun t => handlebodyPlane 2 (StandardCollar.collar 2 (φ p.1, t)))
        (Subtype.ext (by simp))
    · exact congrArg (fun t => handlebodyPlane 2 (StandardCollar.collar 2 (φ p.1, t)))
        (Subtype.ext (by simp [Skein.raise]))
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic hhom (x := (base 2, middleHeight))
    (y := planeMap 2 (base 2)) (congrArg (planeMap 2) hb) rfl
  let rep := (τ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom).comp
    (FundamentalGroup.mapOfEq (handlebodyPlane 2)
      (x := e₀ (base 2, middleHeight)) rfl)
  refine Eq.trans (?_ : _ = Skein.traceForm rep _ _) (hall φ hφP hφ _ rep)
  refine Eq.trans ?_ (Skein.traceForm_map rep (hc.contMDiff_upperEmbedding φ.contMDiff)
    (hc.injective_upperEmbedding φ.injective)
    (hc.isOrientationPreserving_upperEmbedding φ.contMDiff hφ) rfl u).symm
  show Skein.traceForm (Skein.thickenedRepresentation ρ₂) _ u = _
  congr 2
  ext1 γ
  show T (loopAction φ hb (FundamentalGroup.mapOfEq (Skein.thickeningProjection (Surface 2))
      Skein.thickeningProjection_base γ)) =
    τ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
      (FundamentalGroup.mapOfEq (handlebodyPlane 2) rfl (FundamentalGroup.mapOfEq e₀ rfl γ)))
  rw [mapOfEq_comp (handlebodyPlane 2) e₀ rfl rfl rfl, ← hp γ, MulEquiv.symm_apply_apply]
  refine congrArg τ ?_
  rw [loopAction, mapOfEq_comp (⟨φ, φ.continuous⟩ : C(Surface 2, Surface 2))
      (Skein.thickeningProjection (Surface 2)) Skein.thickeningProjection_base hb hb,
    mapOfEq_comp (planeMap 2) _ hb rfl (congrArg (planeMap 2) hb)]
  rfl

end Canon.StandardSurface

end
