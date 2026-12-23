/-
Tests for the operations of loops as maps.
-/
import Canon.GoldmanTuraev.SurfaceOperations
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.KappaIdentities
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.RegularHomotopy
import Canon.Lemmas.GoldmanTuraev.Bialgebra.Surface
import Canon.Lemmas.GoldmanTuraev.FigureEight
import Canon.Lemmas.GoldmanTuraev.Gap.Jacobi
import Canon.Lemmas.GoldmanTuraev.Geometry.Representatives
import Canon.Lemmas.GoldmanTuraev.Surface.Operations

/-!
# Tests for Goldman's bracket and Turaev's cobrackets as maps

* Their values on generic curves are the crossing sums, and no other linear maps have these
  values; `{ , }` is the negative sum.
* Goldman's bracket obeys the Jacobi identity, `1` is central for it, and so is each loop of a
  standard system against the others; these loops go to `|γᵢ| ∧ 1` under `δ⁺` and to `0` under `δ`.
* Both brackets are skew, the framed cobracket has skew values, kills the trivial loop and lifts
  Turaev's cobracket: `(ϖ ⊗ ϖ) ∘ δ⁺ = δ ∘ ϖ`.
* Bracket and cobrackets form involutive Lie bialgebras: each cobracket is a cocycle, obeys the
  co-Jacobi identity and is killed by the bracket; and `δ⁺` is given by the self-intersection map,
  `δ⁺|x| = -alt (1 ⊗ |·|) μ(x) + |x| ∧ 1`, with `μ` fixed by the product rule and `μ(γᵢ) = 0`.
* `{ , }` is `κ` with its entries multiplied, and `κ` has its two symmetries.  Rotation numbers
  add with half a turn at a monogon.  On a generic immersion of rotation number `r` the sum over
  the self-crossings is `δ⁺|α| + r |α| ∧ 1`, and `δ⁺` is also
  `-(1 ⊗ |·|) μ - (|·| ⊗ 1) ν` for the map `ν` with the two base points exchanged.
* On a pair of pants with boundary loops `a`, `b` the values on `|a⁻¹b|`, `|ab⁻¹|` fix the signs:
  `[ , ]` gives `|a⁻¹bab⁻¹| - |a⁻¹b⁻¹ab|`, `{ , }` the opposite, and `δ⁺` and `δ` give
  `|a| ⊗ |b⁻¹| - |b⁻¹| ⊗ |a|` on `|ab⁻¹|`, not zero.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev.SurfaceOperationsSanity

open scoped Manifold ContDiff TensorProduct

open PlanarSurface

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n}

/-- The crossing sums of generic pairs are the values of Goldman's bracket. -/
theorem isGoldmanBracket_goldmanBracket : IsGoldmanBracket K (goldmanBracket K P) :=
  (existsUnique_isGoldmanBracket K P).exists.choose_spec

/-- The crossing sums are the values of Turaev's cobracket. -/
theorem isTuraevCobracket_turaevCobracket : IsTuraevCobracket K (turaevCobracket K P) :=
  (existsUnique_isTuraevCobracket K P).exists.choose_spec

/-- The crossing sums at rotation number `0` are the values of the framed cobracket. -/
theorem isFramedTuraevCobracket_framedTuraevCobracket :
    IsFramedTuraevCobracket K (framedTuraevCobracket K P) :=
  (existsUnique_isFramedTuraevCobracket K P).exists.choose_spec

/-- No other map is a Goldman bracket. -/
theorem eq_goldmanBracket {br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P}
    (h : IsGoldmanBracket K br) : br = goldmanBracket K P :=
  (existsUnique_isGoldmanBracket K P).unique h isGoldmanBracket_goldmanBracket

/-- No other map is a Turaev cobracket. -/
theorem eq_turaevCobracket
    {δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P}
    (h : IsTuraevCobracket K δ) : δ = turaevCobracket K P :=
  (existsUnique_isTuraevCobracket K P).unique h isTuraevCobracket_turaevCobracket

/-- No other map is a framed cobracket. -/
theorem eq_framedTuraevCobracket {δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P}
    (h : IsFramedTuraevCobracket K δ) : δ = framedTuraevCobracket K P :=
  (existsUnique_isFramedTuraevCobracket K P).unique h isFramedTuraevCobracket_framedTuraevCobracket

/-- On a generic pair `{α, β}` is minus the signed sum of the products at the crossings. -/
theorem curveBracket_generic (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    (h : Goldman.IsGenericPair α β) :
    curveBracket K P (Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1)
        (Finsupp.single (interiorClass ⟨β, β.contMDiff.continuous⟩) 1) =
      -((Goldman.loopBracket P.orientation α β).sum fun c k => (k : K) • Finsupp.single
              (Quotient.map (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
                (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) (1 : K)) := by
  rw [curveBracket, LinearMap.neg_apply, LinearMap.neg_apply]
  exact congrArg Neg.neg (isGoldmanBracket_goldmanBracket α β h)

/-- The framed cobracket lifts Turaev's, and both kill the trivial loop. -/
theorem framed_lift :
    (trivialPairs K P).mkQ ∘ₗ framedTuraevCobracket K P = turaevCobracket K P ∧
      framedTuraevCobracket K P (trivialLoop K P) = 0 ∧
      turaevCobracket K P (trivialLoop K P) = 0 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, δ, -, -, hδ, -, h0, hT, -⟩ := exists_operations K hγ
  rw [← eq_framedTuraevCobracket hδ, ← eq_turaevCobracket hT]
  exact ⟨rfl, h0, by rw [LinearMap.comp_apply, h0, map_zero]⟩

/-- Both brackets are skew. -/
theorem bracket_skew (x y : LoopModule K P) :
    goldmanBracket K P x y = -goldmanBracket K P y x ∧
      curveBracket K P x y = -curveBracket K P y x := by
  suffices h : goldmanBracket K P = -(goldmanBracket K P).flip by
    have h1 : goldmanBracket K P x y = -goldmanBracket K P y x :=
      LinearMap.congr_fun₂ h x y
    exact ⟨h1, by simp only [curveBracket, LinearMap.neg_apply, h1]⟩
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, -, hbr, -, -, -, -, -, -, hval, -⟩ := exists_operations K hγ
  rw [← eq_goldmanBracket hbr]
  refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring (Finsupp.lhom_ext' fun Y =>
    LinearMap.ext_ring ?_)
  obtain ⟨a, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
  obtain ⟨b, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 Y
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, hval]
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective a
  obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective b
  rw [Gap.classBracket_mk, Gap.classBracket_mk, Gap.push_doubleBracket_swap a b]
  exact ((congrArg Neg.neg (map_neg (Finsupp.lmapDomain K K
    (classMap (P := P) (FreeGroup.lift γ))) _)).trans (neg_neg _)).symm

/-- The values of the framed cobracket are skew. -/
theorem framed_skew (x : LoopModule K P) :
    TensorProduct.comm K (LoopModule K P) (LoopModule K P) (framedTuraevCobracket K P x) =
      -framedTuraevCobracket K P x := by
  suffices h : (TensorProduct.comm K _ _).toLinearMap ∘ₗ framedTuraevCobracket K P =
      -framedTuraevCobracket K P from LinearMap.congr_fun h x
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, δ, -, -, hδ, -, -, -, -, -, hval⟩ := exists_operations K hγ
  rw [← eq_framedTuraevCobracket hδ]
  refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring ?_
  obtain ⟨a, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply, hval]
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective a
  rw [Gap.classCobracket_mk, Gap.skewClasses_apply, map_sub, LinearEquiv.coe_coe, map_sub,
    neg_sub]
  have hswap : ∀ u : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K,
      TensorProduct.comm K _ _ (classPairs K (classMap (P := P) (FreeGroup.lift γ)) u) =
        classPairs K (classMap (FreeGroup.lift γ)) (Gap.push K Prod.swap u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single z r => simp [classPairs]
  simp only [hswap, Gap.push_push, ← Function.comp_assoc, Prod.swap_swap_eq, Function.id_comp]

/-- In the classes of a standard system Goldman's bracket is that of the classes of words. -/
theorem goldmanBracket_words {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ)
    (u v : ConjClasses (FreeGroup (Fin n)) →₀ K) :
    goldmanBracket K P (Finsupp.mapDomain (classMap (FreeGroup.lift γ)) u)
        (Finsupp.mapDomain (classMap (FreeGroup.lift γ)) v) =
      Finsupp.mapDomain (classMap (FreeGroup.lift γ)) (Gap.classBracketLinear K u v) := by
  obtain ⟨br, -, hbr, -, -, -, -, -, -, hval, -⟩ := exists_operations K hγ
  rw [← eq_goldmanBracket hbr]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' h h' => simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, h, h']
  | single x r =>
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' h h' => simp only [Finsupp.mapDomain_add, map_add, h, h']
  | single y s =>
    simp only [Finsupp.mapDomain_single]
    rw [← Finsupp.smul_single_one (classMap (P := P) (FreeGroup.lift γ) x) r,
      ← Finsupp.smul_single_one (classMap (P := P) (FreeGroup.lift γ) y) s,
      ← Finsupp.smul_single_one x r, ← Finsupp.smul_single_one y s]
    simp only [map_smul, LinearMap.smul_apply, hval, Gap.classBracketLinear_single,
      Finsupp.mapDomain_smul]

/-- **The Jacobi identity.** -/
theorem bracket_jacobi (x y z : LoopModule K P) :
    goldmanBracket K P x (goldmanBracket K P y z) +
      goldmanBracket K P y (goldmanBracket K P z x) +
        goldmanBracket K P z (goldmanBracket K P x y) = 0 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  have hs := Finsupp.mapDomain_surjective (M := K)
    (classMap_bijective hγ.1 P.classOf_surjective).2
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  obtain ⟨z, rfl⟩ := hs z
  simp only [goldmanBracket_words hγ, ← Finsupp.mapDomain_add, Gap.classBracketLinear_jacobi,
    Finsupp.mapDomain_zero]

/-- `K1` is an ideal for Goldman's bracket: it is central. -/
theorem bracket_trivialLoop (x : LoopModule K P) :
    goldmanBracket K P (trivialLoop K P) x = 0 ∧ goldmanBracket K P x (trivialLoop K P) = 0 := by
  suffices h : goldmanBracket K P (trivialLoop K P) = 0 by
    have h1 : goldmanBracket K P (trivialLoop K P) x = 0 := by rw [h, LinearMap.zero_apply]
    exact ⟨h1, by rw [(bracket_skew x _).1, h1, neg_zero]⟩
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring ?_
  obtain ⟨b, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
  have ht : trivialLoop K P = Finsupp.mapDomain (classMap (FreeGroup.lift γ))
      (Finsupp.single (ConjClasses.mk 1) (1 : K)) := by
    rw [Finsupp.mapDomain_single, trivialLoop, ← map_one (FreeGroup.lift γ)]
    rfl
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [ht, ← Finsupp.mapDomain_single (f := classMap (P := P) (FreeGroup.lift γ)),
    goldmanBracket_words hγ, Gap.classBracketLinear_single,
    Gap.classBracket_one_left, Finsupp.mapDomain_zero]

/-- The loops of a standard system, which are parallel to the boundary, have no bracket with one
another. -/
theorem bracket_standard {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) (i j : Fin n) :
    goldmanBracket K P (Finsupp.single (P.classOf (γ i)) 1)
      (Finsupp.single (P.classOf (γ j)) 1) = 0 := by
  obtain ⟨br, -, hbr, -, -, -, -, -, -, hval, -⟩ := exists_operations K hγ
  have hc : ∀ k, P.classOf (γ k) =
      classMap (FreeGroup.lift γ) (ConjClasses.mk (FreeGroup.of k)) := fun k =>
    (congrArg P.classOf FreeGroup.lift_apply_of).symm
  rw [← eq_goldmanBracket hbr, hc, hc, hval, Gap.classBracket_mk]
  have hcom : ∀ a b : FreeGroup (Fin n), ConjClasses.mk (a * b) = ConjClasses.mk (b * a) :=
    Gap.conjClasses_mk_mul_comm
  by_cases h : i = j
  · subst h
    simp only [Gap.doubleBracket_of_self, map_smul, map_add, map_neg, Gap.push_single, mul_one,
      one_mul, neg_add_cancel, smul_zero, Finsupp.mapDomain_zero]
  · simp only [Gap.doubleBracket_of_ne h, map_smul, map_add, map_sub, map_neg, Gap.push_single,
      mul_one, one_mul, hcom (.of j) (.of i), neg_add_cancel, zero_add, sub_self, smul_zero,
      Finsupp.mapDomain_zero]

/-- The loops of a standard system are simple: read at rotation number `0` they give `|γᵢ| ∧ 1`,
as `μ(γᵢ) = 0` in the formula for `δ⁺`, and Turaev's cobracket kills them. -/
theorem cobracket_standard {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) (i : Fin n) :
    framedTuraevCobracket K P (Finsupp.single (P.classOf (γ i)) 1) =
        Finsupp.single (P.classOf (γ i)) 1 ⊗ₜ[K] trivialLoop K P -
          trivialLoop K P ⊗ₜ[K] Finsupp.single (P.classOf (γ i)) 1 ∧
      turaevCobracket K P (Finsupp.single (P.classOf (γ i)) 1) = 0 := by
  have hc : P.classOf (γ i) =
      classMap (FreeGroup.lift γ) (ConjClasses.mk (FreeGroup.of i)) :=
    (congrArg P.classOf FreeGroup.lift_apply_of).symm
  have h1 : classMap (P := P) (FreeGroup.lift γ) (ConjClasses.mk 1) = P.classOf 1 :=
    congrArg P.classOf (map_one _)
  obtain ⟨-, δ, -, -, hδ, -, -, hT, -, -, hval⟩ := exists_operations K hγ
  have hv : δ (Finsupp.single (P.classOf (γ i)) 1) =
      Finsupp.single (P.classOf (γ i)) 1 ⊗ₜ[K] trivialLoop K P -
        trivialLoop K P ⊗ₜ[K] Finsupp.single (P.classOf (γ i)) 1 := by
    rw [hc, hval, Gap.classCobracket_mk, Gap.basedCobracket_of]
    simp only [map_smul, map_sub, Gap.skewClasses_apply, Gap.push_single, classPairs,
      Finsupp.linearCombination_single, one_smul, h1, trivialLoop, Prod.swap, loopGen]
    module
  rw [← eq_framedTuraevCobracket hδ, ← eq_turaevCobracket hT]
  refine ⟨hv, ?_⟩
  rw [LinearMap.comp_apply, hv, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact sub_mem (Submodule.subset_span (Or.inr ⟨_, rfl⟩))
    (Submodule.subset_span (Or.inl ⟨_, rfl⟩))

/-- The two commutators in the value of the bracket are not conjugate: in a group of
permutations of nine points they go to inverse central elements of order three. -/
theorem not_isConj_commutators :
    ¬IsConj (FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true), (1, false)])
      (FreeGroup.mk [((0 : Fin 2), false), (1, false), (0, true), (1, true)]) := by
  let A : Equiv.Perm (ZMod 3 × ZMod 3) :=
    ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), fun p => by simp, fun p => by simp⟩
  let B : Equiv.Perm (ZMod 3 × ZMod 3) :=
    ⟨fun p => (p.1, p.2 + p.1), fun p => (p.1, p.2 - p.1), fun p => by simp, fun p => by simp⟩
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (ZMod 3 × ZMod 3) := FreeGroup.lift ![A, B]
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  set z := φ (FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true), (1, false)])
  have hz : (MulAut.conj z).toMonoidHom.comp φ = φ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> decide +revert
  have hcz : z * φ c * z⁻¹ = φ c := DFunLike.congr_fun hz c
  have h2 : z = φ (FreeGroup.mk [((0 : Fin 2), false), (1, false), (0, true), (1, true)]) := by
    rw [← hc, map_mul, map_mul, map_inv]
    show z = φ c * z * (φ c)⁻¹
    conv_rhs => enter [1]; rw [show φ c * z = z * φ c by
      calc φ c * z = z * φ c * z⁻¹ * z := by rw [hcz]
        _ = z * φ c := inv_mul_cancel_right _ _]
    rw [mul_inv_cancel_right]
  exact absurd (congrArg (fun e => e (0, 0)) h2) (by decide)

/-- **Brackets that are not zero.** -/
theorem exists_bracket_value (P : PlanarSurface 2) :
    ∃ γ : Fin 2 → P.Pi, P.IsStandardSystem γ ∧ ∃ v : LoopModule K P,
      v = Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1 * γ 0 * (γ 1)⁻¹)) 1 -
          Finsupp.single (P.classOf ((γ 0)⁻¹ * (γ 1)⁻¹ * γ 0 * γ 1)) 1 ∧
      v ≠ 0 ∧
      goldmanBracket K P (Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1)) 1)
        (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) = v ∧
      curveBracket K P (Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1)) 1)
        (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) = -v ∧
      ∃ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, Goldman.IsGenericPair α β ∧
          interiorClass ⟨α, α.contMDiff.continuous⟩ = P.classOf ((γ 0)⁻¹ * γ 1) ∧
          interiorClass ⟨β, β.contMDiff.continuous⟩ = P.classOf (γ 0 * (γ 1)⁻¹) ∧
          ((Goldman.loopBracket P.orientation α β).sum fun c k => (k : K) • Finsupp.single
              (Quotient.map (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
                (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) (1 : K)) = v := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, -, hbr, -, -, -, -, -, -, hval, -⟩ := exists_operations K hγ
  have hc : ∀ w : List (Gap.Letter 2), classMap (FreeGroup.lift γ) (Gap.wordClass w) =
      P.classOf (FreeGroup.lift γ (FreeGroup.mk w)) := fun _ => rfl
  have e₁ : FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true), (1, false)] =
      (.of 0)⁻¹ * .of 1 * .of 0 * (.of 1)⁻¹ := rfl
  have e₂ : FreeGroup.mk [((0 : Fin 2), false), (1, false), (0, true), (1, true)] =
      (.of 0)⁻¹ * (.of 1)⁻¹ * .of 0 * .of 1 := rfl
  have hvalue : br (Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1)) 1)
      (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) =
      Finsupp.single (P.classOf ((γ 0)⁻¹ * γ 1 * γ 0 * (γ 1)⁻¹)) 1 -
        Finsupp.single (P.classOf ((γ 0)⁻¹ * (γ 1)⁻¹ * γ 0 * γ 1)) 1 := by
    have h := hval (Gap.wordClass [((0 : Fin 2), false), (1, true)])
      (Gap.wordClass [((0 : Fin 2), true), (1, false)])
    rw [Gap.classBracket_wordClass] at h
    have hb : Gap.bracket K [((0 : Fin 2), false), (1, true)] [((0 : Fin 2), true), (1, false)] =
        Finsupp.single (Gap.wordClass [((0 : Fin 2), false), (1, true), (0, true), (1, false)]) 1 -
          Finsupp.single
            (Gap.wordClass [((0 : Fin 2), false), (1, false), (0, true), (1, true)]) 1 := by
      have hrot : Gap.wordClass [((1 : Fin 2), true), (0, false), (1, false), (0, true)] =
          Gap.wordClass [((0 : Fin 2), false), (1, false), (0, true), (1, true)] :=
        ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨(FreeGroup.of 1)⁻¹, by decide⟩)
      simp [Gap.bracket, Fin.sum_univ_two, Gap.linking, Gap.gapStart, Gap.gapEnd, Gap.entry,
        Gap.exit, hrot, sub_eq_add_neg]
    rw [hb, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hc, hc,
      hc, hc] at h
    rw [show FreeGroup.mk [((0 : Fin 2), false), (1, true)] = (.of 0)⁻¹ * .of 1 from rfl,
      show FreeGroup.mk [((0 : Fin 2), true), (1, false)] = .of 0 * (.of 1)⁻¹ from rfl,
      e₁, e₂] at h
    simpa only [map_mul, map_inv, FreeGroup.lift_apply_of] using h
  obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_isGenericPair_interiorClass (P := P)
    (P.classOf ((γ 0)⁻¹ * γ 1)) (P.classOf (γ 0 * (γ 1)⁻¹))
  rw [eq_goldmanBracket hbr] at hvalue hbr
  refine ⟨γ, hγ, _, rfl, fun h => ?_, hvalue, by rw [curveBracket, LinearMap.neg_apply,
    LinearMap.neg_apply, hvalue], α, β, hαβ, hα, hβ, ?_⟩
  · obtain ⟨c, hcj⟩ := exists_eq_conj_of_classOf_eq
      (Finsupp.single_left_injective one_ne_zero (sub_eq_zero.1 h))
    obtain ⟨d, rfl⟩ := hγ.1.2 c
    refine not_isConj_commutators (isConj_iff.2 ⟨d, hγ.1.1 ?_⟩)
    rw [map_mul, map_mul, map_inv]
    rw [e₁, e₂]
    simpa only [map_mul, map_inv, FreeGroup.lift_apply_of] using hcj.symm
  · refine (hbr α β hαβ).symm.trans ?_
    rw [hα, hβ]
    exact hvalue

/-- **Cobrackets that are not zero.** -/
theorem exists_cobracket_value (P : PlanarSurface 2) :
    ∃ γ : Fin 2 → P.Pi, P.IsStandardSystem γ ∧ ∃ v : LoopModule K P ⊗[K] LoopModule K P,
      v = Finsupp.single (P.classOf (γ 0)) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 1)⁻¹) 1 -
        Finsupp.single (P.classOf (γ 1)⁻¹) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 0)) 1 ∧
      v ∉ trivialPairs K P ∧
      framedTuraevCobracket K P (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) = v ∧
      turaevCobracket K P (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) = (trivialPairs K P).mkQ v ∧
      ∃ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α ∧ HasRotationNumberZero α ∧
        interiorClass ⟨α, α.contMDiff.continuous⟩ = P.classOf (γ 0 * (γ 1)⁻¹) ∧
        selfCobracket K α = v := by
  classical
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, δ₀, -, -, hδ₀, -, -, hT, -, -, hval⟩ := exists_operations K hγ
  set A : FreeGroup (Fin 2) := .of 0 with hA
  set B : FreeGroup (Fin 2) := (.of 1)⁻¹ with hB
  set c := classMap (P := P) (FreeGroup.lift γ) with hc
  have hcm : ∀ a, c (ConjClasses.mk a) = P.classOf (FreeGroup.lift γ a) := fun _ => rfl
  have hinj : Function.Injective c := (classMap_bijective hγ.1 P.classOf_surjective).1
  have hv : δ₀ (Finsupp.single (P.classOf (γ 0 * (γ 1)⁻¹)) 1) =
      Finsupp.single (P.classOf (γ 0)) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 1)⁻¹) 1 -
        Finsupp.single (P.classOf (γ 1)⁻¹) 1 ⊗ₜ[K] Finsupp.single (P.classOf (γ 0)) 1 := by
    have h := hval (Gap.wordClass [((0 : Fin 2), true), (1, false)])
    rw [Gap.classCobracket_wordClass] at h
    have hb : Gap.cobracket K [((0 : Fin 2), true), (1, false)] =
        Finsupp.single (ConjClasses.mk A, ConjClasses.mk B) 1 -
          Finsupp.single (ConjClasses.mk B, ConjClasses.mk A) 1 := by
      simp [Gap.cobracket, Gap.exponentSum, Fin.sum_univ_two, Gap.linking, Gap.gapStart,
        Gap.gapEnd, Gap.entry, Gap.exit, Gap.between, Gap.wordClass, sub_eq_add_neg]
      rfl
    rw [hb, map_sub, classPairs, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul, hcm, hcm,
      show Gap.wordClass [((0 : Fin 2), true), (1, false)] = ConjClasses.mk (A * B) from rfl,
      hcm] at h
    simpa [hA, hB, map_mul, map_inv, FreeGroup.lift_apply_of] using h
  refine ⟨γ, hγ, _, rfl, fun hmem => ?_, ?_, ?_, ?_⟩
  · let q : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift fun _ => .ofAdd 1
    have hne : ∀ a b, q a ≠ q b → c (ConjClasses.mk a) ≠ c (ConjClasses.mk b) := fun a b h e =>
      h (isConj_iff_eq.1 (q.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 (hinj e))))
    have hA1 : P.classOf (γ 0) ≠ P.classOf 1 := by
      simpa [hcm] using hne (.of 0) 1 (by simp [q])
    have hB1 : P.classOf (γ 1)⁻¹ ≠ P.classOf 1 := by
      simpa [hcm] using hne (.of 1)⁻¹ 1 (by simp [q])
    have hAB : P.classOf (γ 0) ≠ P.classOf (γ 1)⁻¹ := by
      simpa [hcm] using hne (.of 0) (.of 1)⁻¹ (by decide)
    let f : LoopModule K P ⊗[K] LoopModule K P →ₗ[K] K := TensorProduct.lift ((LinearMap.mul K K).compl₁₂
      (Finsupp.lapply (P.classOf (γ 0))) (Finsupp.lapply (P.classOf (γ 1)⁻¹)))
    have hle : trivialPairs K P ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;>
        simp only [f, trivialLoop, SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul,
          LinearMap.compl₁₂_apply, Finsupp.lapply_apply, LinearMap.mul_apply',
          Finsupp.single_eq_of_ne hA1, Finsupp.single_eq_of_ne hB1, mul_zero, zero_mul]
    have h0 := hle hmem
    simp [f, Finsupp.single_eq_of_ne hAB, Finsupp.single_eq_of_ne hAB.symm] at h0
  · rw [← eq_framedTuraevCobracket hδ₀, hv]
  · rw [← eq_turaevCobracket hT, LinearMap.comp_apply, hv]
  · obtain ⟨α, hα, hrot, hcl⟩ :=
      exists_isGenericImmersion_hasRotationNumberZero (P := P) (P.classOf (γ 0 * (γ 1)⁻¹))
    exact ⟨α, hα, hrot, hcl, by rw [← hδ₀ α hα hrot, hcl, hv]⟩

/-! ### The Lie bialgebra -/

/-- **The cocycle identity** of the framed cobracket, a loop acting on both factors by the bracket:
`δ⁺[x, y] = x · δ⁺y - y · δ⁺x`. -/
theorem framed_cocycle (x y : LoopModule K P) :
    framedTuraevCobracket K P (goldmanBracket K P x y) =
      (TensorProduct.map (goldmanBracket K P x) LinearMap.id (framedTuraevCobracket K P y) +
          TensorProduct.map LinearMap.id (goldmanBracket K P x) (framedTuraevCobracket K P y)) -
        (TensorProduct.map (goldmanBracket K P y) LinearMap.id (framedTuraevCobracket K P x) +
          TensorProduct.map LinearMap.id (goldmanBracket K P y) (framedTuraevCobracket K P x)) :=
  framedTuraevCobracket_goldmanBracket x y

/-- The cocycle identity of Turaev's cobracket, on any lifts of its values. -/
theorem turaev_cocycle (x y : LoopModule K P) {u v : LoopModule K P ⊗[K] LoopModule K P}
    (hu : (trivialPairs K P).mkQ u = turaevCobracket K P x)
    (hv : (trivialPairs K P).mkQ v = turaevCobracket K P y) :
    turaevCobracket K P (goldmanBracket K P x y) = (trivialPairs K P).mkQ
      ((TensorProduct.map (goldmanBracket K P x) LinearMap.id v +
          TensorProduct.map LinearMap.id (goldmanBracket K P x) v) -
        (TensorProduct.map (goldmanBracket K P y) LinearMap.id u +
          TensorProduct.map LinearMap.id (goldmanBracket K P y) u)) :=
  turaevCobracket_goldmanBracket x y hu hv

/-- **The co-Jacobi identity** of the framed cobracket: `(δ⁺ ⊗ 1) δ⁺x` and its two cyclic
permutations sum to zero. -/
theorem framed_coJacobi (x : LoopModule K P) :
    let σ := (TensorProduct.assoc K (LoopModule K P) (LoopModule K P)
      (LoopModule K P)).symm.toLinearMap ∘ₗ (TensorProduct.comm K _ _).toLinearMap
    let w := TensorProduct.map (framedTuraevCobracket K P) LinearMap.id
      (framedTuraevCobracket K P x)
    w + σ w + σ (σ w) = 0 :=
  framedTuraevCobracket_coJacobi x

/-- The co-Jacobi identity of Turaev's cobracket, for any linear lift `D`, in the cube of
`K|π|/K1`. -/
theorem turaev_coJacobi {D : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P}
    (hD : (trivialPairs K P).mkQ ∘ₗ D = turaevCobracket K P) (x : LoopModule K P) :
    let σ := (TensorProduct.assoc K (LoopModule K P) (LoopModule K P)
      (LoopModule K P)).symm.toLinearMap ∘ₗ (TensorProduct.comm K _ _).toLinearMap
    let ϖ := (Submodule.span K {trivialLoop K P}).mkQ
    let w := TensorProduct.map D LinearMap.id (D x)
    TensorProduct.map (TensorProduct.map ϖ ϖ) ϖ (w + σ w + σ (σ w)) = 0 :=
  turaevCobracket_coJacobi hD x

/-- **Involutivity**: the bracket kills the values of both cobrackets. -/
theorem bracket_cobracket_eq_zero (x : LoopModule K P) :
    TensorProduct.lift (goldmanBracket K P) (framedTuraevCobracket K P x) = 0 ∧
      ∀ u, (trivialPairs K P).mkQ u = turaevCobracket K P x →
        TensorProduct.lift (goldmanBracket K P) u = 0 :=
  ⟨goldmanBracket_framedTuraevCobracket x, fun _ hu => goldmanBracket_turaevCobracket x hu⟩

/-- **The formula of the framed cobracket by the self-intersection map** `μ`, which the double
bracket `κ` determines by the product rule and `μ(γᵢ) = 0`. -/
theorem framed_selfIntersection {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) :
    ∃ (κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K))
      (μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)),
      (∀ x, framedTuraevCobracket K P (Finsupp.single (P.classOf x) 1) =
        -(classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)) -
          TensorProduct.comm K _ _
            (classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)))) +
          (Finsupp.single (P.classOf x) 1 ⊗ₜ[K] trivialLoop K P -
            trivialLoop K P ⊗ₜ[K] Finsupp.single (P.classOf x) 1)) ∧
      (∀ i, μ (γ i) = 0) ∧
      (∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
          Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) ∧
      (∀ i j, κ (γ i) (γ j) =
        if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
        else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
          Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
        else 0) ∧
      (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
      (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
        Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)) ∧
      ∀ μ', (∀ x y, μ' (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ' x) +
          Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ' y) +
            Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) →
        (∀ i, μ' (γ i) = 0) → μ' = μ := by
  obtain ⟨κ, μ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_selfIntersection_formula (K := K) hγ
  exact ⟨κ, μ, h7, h5, h4, h3, h1, h2, h6⟩

/-! ### The double bracket, regular homotopy and the two base points -/

/-- **`{ , }` is induced by `κ`**: the double bracket of a standard system, fixed by its product
rules and its values on the loops of the system, gives the bracket on multiplying the two entries,
and has the source's values on exchanged and on inverted arguments. -/
theorem curveBracket_doubleBracket {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) :
    ∃ κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K),
      (∀ x y, curveBracket K P (Finsupp.single (P.classOf x) 1)
          (Finsupp.single (P.classOf y) 1) =
        Finsupp.mapDomain (fun q => P.classOf (q.1 * q.2)) (κ x y)) ∧
      (∀ x y, κ y x = -Finsupp.mapDomain Prod.swap (κ x y) +
        (Finsupp.single (x * y, 1) 1 + Finsupp.single (1, y * x) 1 -
          Finsupp.single (x, y) 1 - Finsupp.single (y, x) 1)) ∧
      (∀ x y, κ x⁻¹ y⁻¹ = Finsupp.mapDomain (fun q => (q.2⁻¹, q.1⁻¹)) (κ x y)) ∧
      (∀ i j, κ (γ i) (γ j) =
        if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
        else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
          Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
        else 0) ∧
      (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
      (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
        Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)) ∧
      ∀ κ' : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K),
        (∀ x y z, κ' (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ' x z) +
          Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ' y z)) →
        (∀ x y z, κ' x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ' x y) +
          Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ' x z)) →
        (∀ i j, κ' (γ i) (γ j) = κ (γ i) (γ j)) → κ' = κ := by
  obtain ⟨κ, ⟨hl, hr, hof⟩, huniq⟩ := FurtherTheory.existsUnique_kappa (K := K) hγ
  exact ⟨κ, FurtherTheory.curveBracket_kappa hγ hl hr hof,
    fun x y => by rw [FurtherTheory.kappa_swap hγ hl hr hof x y]; abel,
    FurtherTheory.kappa_inv hγ hl hr hof, hof, hl, hr, fun κ' hl' hr' hof' =>
      huniq κ' ⟨hl', hr', fun i j => (hof' i j).trans (hof i j)⟩⟩

/-- **The product formula of rotation numbers**: an arc, a monogon of half a turn and another
arc turn by the turns of the two arcs and `1/2`. -/
theorem rotationNumber_product {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hv : ContinuousOn v (Set.Icc a d))
    (hne : ∀ t ∈ Set.Icc a d, v t ≠ 0) (hmon : rotationNumber v b c = 1 / 2) :
    rotationNumber v a d = rotationNumber v a b + rotationNumber v c d + 1 / 2 := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn (hab.trans (hbc.trans hcd)) hv hne
  have e : ∀ x y, a ≤ x → x ≤ y → y ≤ d →
      rotationNumber v x y = (φ y - φ x) / (2 * Real.pi) := fun x y hax hxy hyd =>
    rotationNumber_eq hxy (fun t ht => hne t ⟨hax.trans ht.1, ht.2.trans hyd⟩)
      ⟨hφ.1.mono (Set.Icc_subset_Icc hax hyd),
        fun t ht => hφ.2 t ⟨hax.trans ht.1, ht.2.trans hyd⟩⟩
  rw [← hmon, e a d le_rfl (hab.trans (hbc.trans hcd)) le_rfl, e a b le_rfl hab (hbc.trans hcd),
    e b c hab hbc hcd, e c d (hab.trans hbc) hcd le_rfl]
  ring

/-- **`δ⁺` of immersed free loops**: for every generic immersion the sum over the self-crossings
is the framed cobracket of the free class plus the rotation number times `|α| ∧ 1`. -/
theorem framed_regular (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (hα : IsGenericImmersion α) :
    ∃ r : ℤ,
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * Real.pi) = r ∧
      selfCobracket K α =
        framedTuraevCobracket K P
            (Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1) +
          (r : K) • (Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1 ⊗ₜ[K]
              trivialLoop K P -
            trivialLoop K P ⊗ₜ[K]
              Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1) :=
  FurtherTheory.GoldmanTuraev.selfCobracket_eq_framed_add_rotation K
    isFramedTuraevCobracket_framedTuraevCobracket α hα

/-- **The closing `|·|⁺` of the section `i`**: an immersed loop made of an arc of rotation number
`-1/2` and a monogon of half a turn has the value of `δ⁺` as its sum over the self-crossings. -/
theorem framed_closing (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (hα : IsGenericImmersion α)
    {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 2 * Real.pi)
    (harc : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 m = -(1 / 2))
    (hmon : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) m (2 * Real.pi) =
      1 / 2) :
    framedTuraevCobracket K P (Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1) =
      selfCobracket K α := by
  obtain ⟨hne, -, -⟩ := isGenericImmersion_facts α hα
  obtain ⟨φ, hφ⟩ := exists_isAngleOn Real.two_pi_pos.le (continuous_planeVel α).continuousOn
    fun t _ => hne t
  have e : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * Real.pi →
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) x y =
        (φ y - φ x) / (2 * Real.pi) := fun x y hx hxy hy =>
    rotationNumber_eq hxy (fun t _ => hne t)
      ⟨hφ.1.mono (Set.Icc_subset_Icc hx hy), fun t ht => hφ.2 t ⟨hx.trans ht.1, ht.2.trans hy⟩⟩
  refine isFramedTuraevCobracket_framedTuraevCobracket α hα
    ⟨fun z => by obtain ⟨u, rfl⟩ := Circle.exp_surjective z; exact hne u, ?_⟩
  rw [e 0 m le_rfl h0 h1] at harc
  rw [e m _ h0 h1 le_rfl] at hmon
  rw [e 0 _ le_rfl Real.two_pi_pos.le le_rfl]
  field_simp at harc hmon ⊢
  linarith

/-- **Products in the section `i`**: an arc of rotation number `-1/2`, a monogon of half a turn and
another such arc again turn by `-1/2`, so that closing them by a monogon gives the value of `δ⁺`. -/
theorem framed_product (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (hα : IsGenericImmersion α)
    {a b m : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) (h1 : m ≤ 2 * Real.pi)
    (hA : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 a = -(1 / 2))
    (hM : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) a b = 1 / 2)
    (hB : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) b m = -(1 / 2))
    (hmon : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) m (2 * Real.pi) =
      1 / 2) :
    rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 m = -(1 / 2) ∧
      framedTuraevCobracket K P (Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1) =
        selfCobracket K α := by
  have harc : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 m = -(1 / 2) := by
    rw [rotationNumber_product (v := fun u => Goldman.circleVelocity α (Circle.exp u)) h0 hab hbm
      (continuous_planeVel α).continuousOn
      (fun t _ => (isGenericImmersion_facts α hα).1 t) hM, hA, hB]
    norm_num
  exact ⟨harc, framed_closing α hα (h0.trans (hab.trans hbm)) h1 harc hmon⟩

/-- **`δ⁺(|γ|⁺)` and `δ` by `μ`**: with `μ` fixed by the product rule and `μ(γᵢ) = 0`, the sum
over the self-crossings of a generic loop in the class of `x` with rotation number `r` is
`-alt (1 ⊗ |·|) μ(x) + (r + 1) |x| ∧ 1`, and `δ|x|` is `-alt (1 ⊗ |·|) μ(x)`. -/
theorem cobrackets_selfIntersection {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) :
    ∃ (κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K))
      (μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)),
      (∀ x, let u := classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x))
        let a := TensorProduct.comm K _ _ u - u
        turaevCobracket K P (Finsupp.single (P.classOf x) 1) = (trivialPairs K P).mkQ a ∧
        ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α →
          interiorClass ⟨α, α.contMDiff.continuous⟩ = P.classOf x →
          ∃ r : ℤ,
            rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * Real.pi) =
              r ∧
            selfCobracket K α = a + ((r + 1 : ℤ) : K) •
              (Finsupp.single (P.classOf x) 1 ⊗ₜ[K] trivialLoop K P -
                trivialLoop K P ⊗ₜ[K] Finsupp.single (P.classOf x) 1)) ∧
      (∀ i, μ (γ i) = 0) ∧
      (∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
          Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) ∧
      (∀ i j, κ (γ i) (γ j) =
        if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
        else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
          Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
        else 0) ∧
      (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
      (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
        Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)):= by
  obtain ⟨κ, μ, h7, h5, h4, h1, h2, h3, -⟩ := framed_selfIntersection (K := K) hγ
  refine ⟨κ, μ, fun x => ⟨?_, fun α hα hcl => ?_⟩, h5, h4, h1, h2, h3⟩
  · rw [← framed_lift.1, LinearMap.comp_apply, h7, map_add, map_sub, Submodule.mkQ_apply,
      neg_sub]
    refine add_eq_left.2 ?_
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.sub_mem _
      (Submodule.subset_span (Or.inr ⟨_, rfl⟩)) (Submodule.subset_span (Or.inl ⟨_, rfl⟩)))
  · obtain ⟨r, hr, hsum⟩ := framed_regular (K := K) α hα
    refine ⟨r, hr, ?_⟩
    rw [hsum, hcl, h7]
    push_cast
    module

/-- **The two base points**: the map `ν` with the base points exchanged is fixed by its product
rule and its vanishing on the inverses of the loops of a standard system, and
`δ⁺|x| = -(1 ⊗ |·|) μ(x) - (|·| ⊗ 1) ν(x)`. -/
theorem framed_twoBasePoints {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) :
    ∃ (κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K))
      (μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K))
      (ν : P.Pi → (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K)),
      (∀ x, framedTuraevCobracket K P (Finsupp.single (P.classOf x) 1) =
        -classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)) -
          classPairs K id (Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (ν x))) ∧
      (∀ i, ν (γ i)⁻¹ = 0) ∧
      (∀ x y, ν (x * y) = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (ν x) +
        Finsupp.mapDomain (fun q => (x * q.1, q.2)) (ν y) +
          Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (κ y x)) ∧
      (∀ i, μ (γ i) = 0) ∧
      (∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
          Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) ∧
      (∀ i j, κ (γ i) (γ j) =
        if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
        else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
          Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
        else 0) ∧
      (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
      (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
        Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)) ∧
      ∀ ν', (∀ x y, ν' (x * y) = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (ν' x) +
          Finsupp.mapDomain (fun q => (x * q.1, q.2)) (ν' y) +
            Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (κ y x)) →
        (∀ i, ν' (γ i)⁻¹ = 0) → ν' = ν := by
  obtain ⟨κ₀, μ, g7, g5, g4, g1, g2, g3, -⟩ := framed_selfIntersection (K := K) hγ
  obtain ⟨κ, -, hswap, -, hgen, hl, hr, huniq⟩ := curveBracket_doubleBracket (K := K) hγ
  obtain rfl : κ₀ = κ := huniq κ₀ g2 g3 fun i j => by rw [g1, hgen]
  let ν : P.Pi → (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K) := fun x =>
    -Finsupp.lmapDomain K K Prod.swap (μ x) +
      (Finsupp.single (1, P.classOf x) 1 - Finsupp.single (x, P.classOf 1) 1)
  have hν : ∀ x y, ν (x * y) = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (ν x) +
      Finsupp.mapDomain (fun q => (x * q.1, q.2)) (ν y) +
        Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (κ₀ y x) := fun x y => by
    simp only [ν, g4, hswap x y, ← Finsupp.lmapDomain_apply K K, map_add, map_sub, map_neg]
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_single,
      Function.comp_def, Prod.swap, mul_one, one_mul, classOf_mul_comm y x]
    module
  have hν0 : ∀ i, ν (γ i)⁻¹ = 0 := fun i => by
    have hμ1 : μ 1 = 0 := by
      have h := g4 1 1
      have hκ : κ₀ 1 1 = 0 := by
        have h := hl 1 1 1
        simp only [mul_one, one_mul, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id] at h
        exact left_eq_add.1 h
      simp only [hκ, mul_one, one_mul, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id,
        Finsupp.mapDomain_zero, add_zero] at h
      exact left_eq_add.1 h
    have hκ1 : κ₀ (γ i) 1 = 0 := by
      have h := hr (γ i) 1 1
      simp only [mul_one, one_mul, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id] at h
      exact left_eq_add.1 h
    have hκ : κ₀ (γ i) (γ i)⁻¹ =
        Finsupp.single (1, 1) 1 - Finsupp.single ((γ i)⁻¹, γ i) 1 := by
      have h := hr (γ i) (γ i) (γ i)⁻¹
      rw [mul_inv_cancel, hκ1, g1, if_pos rfl] at h
      have h' := congrArg (Finsupp.lmapDomain K K fun q : P.Pi × P.Pi => ((γ i)⁻¹ * q.1, q.2)) h
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_zero, Finsupp.mapDomain_add,
        Finsupp.mapDomain_sub, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp,
        Function.comp_def, inv_mul_cancel_left, mul_inv_cancel_right, mul_inv_cancel, mul_one,
        inv_mul_cancel, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id] at h'
      rw [eq_neg_of_add_eq_zero_right h'.symm]
      abel
    have hμ : μ (γ i)⁻¹ = Finsupp.single (P.classOf (γ i)⁻¹, 1) 1 -
        Finsupp.single (P.classOf 1, (γ i)⁻¹) 1 := by
      have h := g4 (γ i) (γ i)⁻¹
      rw [mul_inv_cancel, hμ1, g5, Finsupp.mapDomain_zero, zero_add, hκ] at h
      have h' := congrArg (Finsupp.lmapDomain K K
        fun q : Goldman.FreeLoopClass P.carrier × P.Pi => (q.1, (γ i)⁻¹ * q.2)) h
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_zero, Finsupp.mapDomain_add,
        Finsupp.mapDomain_sub, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp,
        Function.comp_def, inv_mul_cancel_left, inv_mul_cancel, mul_one, Prod.mk.eta,
        ← Function.id_def, Finsupp.mapDomain_id] at h'
      rw [eq_neg_of_add_eq_zero_left h'.symm]
      abel
    simp only [ν, hμ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single, Prod.swap]
    abel
  refine ⟨κ₀, μ, ν, fun x => ?_, hν0, hν, g5, g4, g1, g2, g3, fun ν' h h' => funext fun x => ?_⟩
  · rw [g7]
    have hcomm : ∀ v, TensorProduct.comm K _ _ (classPairs K id v) =
        classPairs (P := P) K id (Finsupp.mapDomain Prod.swap v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, Finsupp.mapDomain_add, ha, hb]
      | single z r => simp [classPairs]
    simp only [ν, hcomm, ← Finsupp.lmapDomain_apply K K, map_add, map_sub, map_neg]
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_single,
      Function.comp_def, Prod.swap, classPairs, Finsupp.linearCombination_single, one_smul, id,
      trivialLoop, loopGen]
    abel
  · set e := MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1
    let d : FreeGroup (Fin n) → (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K) :=
      fun a => ν' (e a) - ν (e a)
    let L : FreeGroup (Fin n) → (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K) →+
        (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K) :=
      fun a => Finsupp.mapDomain.addMonoidHom fun q => (e a * q.1, q.2)
    let R : FreeGroup (Fin n) → (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K) →+
        (P.Pi × Goldman.FreeLoopClass P.carrier →₀ K) :=
      fun b => Finsupp.mapDomain.addMonoidHom fun q => (q.1 * e b, q.2)
    have hd : ∀ a b, d (a * b) = R b (d a) + L a (d b) := fun a b => by
      simp only [d, L, R, map_mul, h, hν, map_sub, Finsupp.mapDomain.addMonoidHom_apply]
      abel
    have hR : ∀ m, R 1 m = m := fun m => by
      simp only [R, map_one, mul_one, Prod.mk.eta, Finsupp.mapDomain.addMonoidHom_apply]
      exact Finsupp.mapDomain_id
    have hL : ∀ a, Function.Injective (L a) := fun a =>
      Finsupp.mapDomain_injective (M := K) fun p q hpq => by simpa [Prod.ext_iff] using hpq
    obtain ⟨g, rfl⟩ := e.surjective x
    have hd1 : d 1 = 0 := by
      have := hd 1 1
      rw [mul_one, hR, left_eq_add] at this
      exact hL 1 (this.trans (map_zero _).symm)
    have hgen : ∀ i, d (.of i) = 0 := fun i => by
      have hinv : d (FreeGroup.of i)⁻¹ = 0 := by
        simp only [d, map_inv, show e (.of i) = γ i from FreeGroup.lift_apply_of, h', hν0, sub_self]
      have hprod := hd (.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, hd1, hinv, map_zero, add_zero] at hprod
      refine Finsupp.mapDomain_injective (M := K)
        (f := fun q : P.Pi × Goldman.FreeLoopClass P.carrier =>
          (q.1 * e (FreeGroup.of i)⁻¹, q.2))
        (fun p q hpq => by simpa [Prod.ext_iff] using hpq) ?_
      exact hprod.symm.trans (map_zero (R (FreeGroup.of i)⁻¹)).symm
    exact sub_eq_zero.1 (Gap.eq_zero_of_mul_rule d L R hd hR hL hgen g)

end GoldmanTuraev.SurfaceOperationsSanity

end
