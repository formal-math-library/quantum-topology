/-
Sums with twisted cylinders.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.TopReparametrisation
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism

/-!
# Twisted cylinders side by side

The mapping cylinder of the twist along the meridian of a handle is Lagrangian, and put side by
side with a product it is the mapping cylinder of the twist along the same meridian of the sum.
Twists along the meridians of two handles give different cobordisms.

## Main definitions and results

* `FiniteTypeFoundations.IsTwistCylinder i N`: the mapping cylinder of the twist of handle `i`.
* `FiniteTypeFoundations.IsTwistCylinder.isLagrangian`.
* `FiniteTypeFoundations.IsTwistCylinder.isTensor_left`, `isTensor_right`: the values of sums.
* `FiniteTypeFoundations.IsTwistCylinder.not_equivalent`.
-/

open Set AlgebraicTopology CategoryTheory Topology SingularHomology

noncomputable section

namespace FiniteTypeFoundations

open HandleTwist Windings

variable {g f h k : ℕ}

/-- The twist of a handle changes no angle along the handles. -/
theorem alongMap_handleTwist (i j : Fin g) (x : standardSurface g) :
    alongMap j (handleTwist i x) = alongMap j x := by
  show alongMap j (HandleTwist.map i 1 x) = _
  unfold HandleTwist.map
  split_ifs with h
  · have h' := coreDistSq_turn (σ := ((1 : ℤ) : ℝ)) h
    by_cases hji : j = i
    · subst hji
      show (if _ then _ else _) = if _ then _ else _
      rw [if_pos h', if_pos h, angle, angle, radius_turn h, handleCoord_turn h,
        mul_div_assoc, div_self (ne_of_gt (lt_of_lt_of_le (by norm_num)
          (turnedRadius_bounds (σ := ((1 : ℤ) : ℝ)) h).1)), mul_one]
    · rw [alongMap_of_ne hji (abs_handleCoord_le_of_coreDistSq_le h.le),
        alongMap_of_ne hji]
      exact abs_handleCoord_le_of_coreDistSq_le h'.le
  · rfl

/-- The twist of a handle keeps the Lagrangian of the surface. -/
theorem map_surfaceLagrangian_handleTwist (i : Fin g) :
    (surfaceLagrangian g).map
        (firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g))) ≤
      surfaceLagrangian g := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_surfaceLagrangian_iff.2 fun j => ?_
  have e : (alongMap j).comp (handleTwist i : C(standardSurface g, standardSurface g)) =
      alongMap j := ContinuousMap.ext (alongMap_handleTwist i j)
  rw [← winding_comp_apply, e]
  exact mem_surfaceLagrangian_iff.1 hx j

/-- The left summand translates the points over a handle. -/
theorem leftPoint_handlePoint_of_le (i : Fin g) {X : ℝ} (hX : X ≤ 11 / 24) (y z : ℝ) :
    leftPoint g h (handlePoint i X y z) = handlePoint (i.castAdd h) X y z := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hg : ((g : ℝ) + 1) ≠ 0 := by positivity
  have e : ((g : ℝ) + 1) / 2 * (handlePoint i X y z 0 + 1) = (i : ℕ) + 1 + X := by
    simp [handlePoint]; field_simp
  refine space_ext ?_ rfl rfl
  show leftCoord g h (handlePoint i X y z 0) = _
  rw [leftCoord, e, leftStretch_of_le (by linarith)]
  simp [handlePoint]

/-- The right summand translates the points over a handle. -/
theorem rightPoint_handlePoint_of_ge (i : Fin h) {X : ℝ} (hX : -(11 / 24) ≤ X) (y z : ℝ) :
    rightPoint g h (handlePoint i X y z) = handlePoint (i.natAdd g) X y z := by
  have hh : ((h : ℝ) + 1) ≠ 0 := by positivity
  have e : ((h : ℝ) + 1) / 2 * (handlePoint i X y z 0 + 1) = (i : ℕ) + 1 + X := by
    simp [handlePoint]; field_simp
  refine space_ext ?_ rfl rfl
  show rightCoord g h (handlePoint i X y z 0) = _
  rw [rightCoord, e, rightStretch_of_ge g
    (by linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])]
  simp [handlePoint]
  ring

/-- The twist of a handle of the left summand moves the left summand as in the surface itself. -/
theorem sumLeft_handleTwist (i : Fin g) (h : ℕ) (x : standardSurface g) :
    handleTwist (i.castAdd h) (sumLeft g h x) = sumLeft g h (handleTwist i x) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hg : ((g : ℝ) + 1) ≠ 0 := by positivity
  show HandleTwist.map (i.castAdd h) 1 _ = sumLeft g h (HandleTwist.map i 1 x)
  have key : ∀ {q : Space}, |handleCoord g i q| ≤ 1 / 3 →
      handleCoord (g + h) (i.castAdd h) (leftPoint g h q) = handleCoord g i q ∧
        coreDistSq (g + h) (i.castAdd h) (leftPoint g h q) = coreDistSq g i q := fun {q} hq => by
    have hX : ((g : ℝ) + 1) / 2 * (q 0 + 1) ≤ g + 11 / 24 := by
      have := (abs_le.1 hq).2
      unfold handleCoord at this
      linarith
    refine ⟨?_, coreDistSq_leftPoint i hX⟩
    rw [handleCoord_leftPoint, leftStretch_of_le hX]
    rfl
  by_cases hx : coreDistSq g i x = (1 / 12) ^ 2
  · obtain ⟨e1, e2⟩ := key (abs_handleCoord_le hx.le)
    have hx' : coreDistSq (g + h) (i.castAdd h) (sumLeft g h x : Space) = (1 / 12) ^ 2 :=
      e2.trans hx
    rw [HandleTwist.map, HandleTwist.map, dif_pos hx', dif_pos hx]
    refine Subtype.ext ?_
    show turn (i.castAdd h) _ (leftPoint g h x) = leftPoint g h (turn i _ x)
    have hr : radius (i.castAdd h) (leftPoint g h x) = radius i x := by
      rw [radius, radius, e1]; rfl
    have hT := abs_handleCoord_le (coreDistSq_turn (σ := ((1 : ℤ) : ℝ)) hx).le
    rw [handleCoord_turn hx] at hT
    simp only [turn, turnedRadius, turnedDepth, angle, hr, e1] at hT ⊢
    exact (leftPoint_handlePoint_of_le i ((le_abs_self _).trans (hT.trans (by norm_num))) _ _).symm
  · rw [HandleTwist.map, HandleTwist.map, dif_neg hx, dif_neg]
    intro hc
    have hd := (abs_le.1 (abs_handleCoord_le hc.le)).2
    rw [show ((sumLeft g h x : standardSurface (g + h)) : Space) = leftPoint g h x from rfl,
      handleCoord_leftPoint, Fin.val_castAdd] at hd
    have hX : ((g : ℝ) + 1) / 2 * ((x : Space) 0 + 1) ≤ g + 11 / 24 := by
      by_contra hlt
      have := (strictMono_leftStretch g).monotone (not_le.1 hlt).le
      rw [leftStretch_of_le le_rfl] at this
      linarith
    exact hx ((coreDistSq_leftPoint i hX).symm.trans hc)

/-- The twist of a handle of the left summand fixes the right summand. -/
theorem sumRight_fixed_of_handleTwist (i : Fin g) (y : standardSurface h) :
    handleTwist (i.castAdd h) (sumRight g h y) = sumRight g h y := by
  show HandleTwist.map (i.castAdd h) 1 _ = _
  rw [HandleTwist.map, dif_neg]
  intro hc
  have hd := (abs_le.1 (abs_handleCoord_le hc.le)).2
  rw [show ((sumRight g h y : standardSurface (g + h)) : Space) = rightPoint g h y from rfl,
    handleCoord_rightPoint, Fin.val_castAdd] at hd
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hm := (strictMono_rightStretch g).monotone
    (show (0 : ℝ) ≤ ((h : ℝ) + 1) / 2 * ((y : Space) 0 + 1) by
      nlinarith [(abs_le.1 y.2.1).1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
  rw [rightStretch_zero] at hm
  linarith

/-- The twist of a handle of the right summand moves the right summand as in the surface. -/
theorem sumRight_handleTwist (g : ℕ) (i : Fin h) (y : standardSurface h) :
    handleTwist (i.natAdd g) (sumRight g h y) = sumRight g h (handleTwist i y) := by
  show HandleTwist.map (i.natAdd g) 1 _ = sumRight g h (HandleTwist.map i 1 y)
  have key : ∀ {q : Space}, |handleCoord h i q| ≤ 1 / 3 →
      handleCoord (g + h) (i.natAdd g) (rightPoint g h q) = handleCoord h i q ∧
        coreDistSq (g + h) (i.natAdd g) (rightPoint g h q) = coreDistSq h i q := fun {q} hq => by
    have hX : 13 / 24 ≤ ((h : ℝ) + 1) / 2 * (q 0 + 1) := by
      have := (abs_le.1 hq).1
      unfold handleCoord at this
      linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
    refine ⟨?_, coreDistSq_rightPoint i hX⟩
    rw [handleCoord_rightPoint, rightStretch_of_ge g hX, Fin.val_natAdd, handleCoord]
    push_cast
    ring
  by_cases hy : coreDistSq h i y = (1 / 12) ^ 2
  · obtain ⟨e1, e2⟩ := key (abs_handleCoord_le hy.le)
    have hy' : coreDistSq (g + h) (i.natAdd g) (sumRight g h y : Space) = (1 / 12) ^ 2 :=
      e2.trans hy
    rw [HandleTwist.map, HandleTwist.map, dif_pos hy', dif_pos hy]
    refine Subtype.ext ?_
    show turn (i.natAdd g) _ (rightPoint g h y) = rightPoint g h (turn i _ y)
    have hr : radius (i.natAdd g) (rightPoint g h y) = radius i y := by
      rw [radius, radius, e1]; rfl
    have hT := abs_handleCoord_le (coreDistSq_turn (σ := ((1 : ℤ) : ℝ)) hy).le
    rw [handleCoord_turn hy] at hT
    simp only [turn, turnedRadius, turnedDepth, angle, hr, e1] at hT ⊢
    exact (rightPoint_handlePoint_of_ge i ((neg_le_neg (hT.trans (by norm_num))).trans
      (neg_abs_le _)) _ _).symm
  · rw [HandleTwist.map, HandleTwist.map, dif_neg hy, dif_neg]
    intro hc
    have hd := (abs_le.1 (abs_handleCoord_le hc.le)).1
    rw [show ((sumRight g h y : standardSurface (g + h)) : Space) = rightPoint g h y from rfl,
      handleCoord_rightPoint, Fin.val_natAdd] at hd
    push_cast at hd
    have hX : 13 / 24 ≤ ((h : ℝ) + 1) / 2 * ((y : Space) 0 + 1) := by
      by_contra hlt
      have := (strictMono_rightStretch g).monotone (not_le.1 hlt).le
      rw [rightStretch_of_ge g le_rfl] at this
      linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
    exact hy ((coreDistSq_rightPoint i hX).symm.trans hc)

/-- The twist of a handle of the right summand fixes the left summand. -/
theorem sumLeft_fixed_of_handleTwist (g : ℕ) (i : Fin h) (x : standardSurface g) :
    handleTwist (i.natAdd g) (sumLeft g h x) = sumLeft g h x := by
  show HandleTwist.map (i.natAdd g) 1 _ = _
  rw [HandleTwist.map, dif_neg]
  intro hc
  have hd := (abs_le.1 (abs_handleCoord_le hc.le)).1
  rw [show ((sumLeft g h x : standardSurface (g + h)) : Space) = leftPoint g h x from rfl,
    handleCoord_leftPoint, Fin.val_natAdd] at hd
  push_cast at hd
  have hm := (strictMono_leftStretch g).monotone
    (show ((g : ℝ) + 1) / 2 * ((x : Space) 0 + 1) ≤ g + 1 by
      nlinarith [(abs_le.1 x.2.1).2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [leftStretch_end] at hm
  linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]

namespace Cobordism

/-- The manifold of `M` with its top parametrised after `φ`. -/
def IsTopTwisted (M : Cobordism g f) (φ : standardSurface g → standardSurface g)
    (N : Cobordism g f) : Prop :=
  ∃ e : M.carrier ≃ₜ N.carrier, (∀ x, N.top x = e (M.top (φ x))) ∧
    (∀ p, N.side p = e (M.side p)) ∧ ∀ x, N.bottom x = e (M.bottom x)

/-- Two such cobordisms are equivalent. -/
theorem IsTopTwisted.equivalent {M N N' : Cobordism g f}
    {φ : standardSurface g → standardSurface g} (hN : M.IsTopTwisted φ N)
    (hN' : M.IsTopTwisted φ N') : N.Equivalent N' := by
  obtain ⟨e, ht, hs, hb⟩ := hN
  obtain ⟨e', ht', hs', hb'⟩ := hN'
  refine equivalent_of_homeomorph (e.symm.trans e') fun p => ?_
  show e' (e.symm (N.param p)) = _
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · show e' (e.symm (N.top x)) = N'.top x
    rw [ht, ht', e.symm_apply_apply]
  · show e' (e.symm (N.side x)) = N'.side x
    rw [hs, hs', e.symm_apply_apply]
  · show e' (e.symm (N.bottom x)) = N'.bottom x
    rw [hb, hb', e.symm_apply_apply]

/-- **Sums of cobordisms with tops parametrised anew** are sums with the top parametrised by the
two maps on the two summands. -/
theorem IsTensor.topTwisted {M M' : Cobordism g f} {N N' : Cobordism h k}
    {P P' : Cobordism (g + h) (f + k)} {φ : standardSurface g → standardSurface g}
    {ψ : standardSurface h → standardSurface h}
    {Φ : standardSurface (g + h) → standardSurface (g + h)} (hP : IsTensor M N P)
    (hM : M.IsTopTwisted φ M') (hN : N.IsTopTwisted ψ N') (hP' : P.IsTopTwisted Φ P')
    (hl : ∀ x, Φ (sumLeft g h x) = sumLeft g h (φ x))
    (hr : ∀ y, Φ (sumRight g h y) = sumRight g h (ψ y)) : IsTensor M' N' P' := by
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  obtain ⟨a, at', as, ab⟩ := hM
  obtain ⟨b, bt, bs, bb⟩ := hN
  obtain ⟨e, et, es, eb⟩ := hP'
  refine ⟨((e : C(P.carrier, P'.carrier)).comp i).comp (a.symm : C(M'.carrier, M.carrier)),
    ((e : C(P.carrier, P'.carrier)).comp j).comp (b.symm : C(N'.carrier, N.carrier)),
    (e.isEmbedding.comp hi).comp a.symm.isEmbedding,
    (e.isEmbedding.comp hj).comp b.symm.isEmbedding, ?_, fun x y => ?_, fun x => ?_, fun y => ?_,
    fun x => ?_, fun y => ?_, fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · show range ((e ∘ i) ∘ a.symm) ∪ range ((e ∘ j) ∘ b.symm) = univ
    rw [EquivLike.range_comp, EquivLike.range_comp, range_comp, range_comp, ← image_union, hc,
      image_univ, e.surjective.range_eq]
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, e.injective.eq_iff, hm,
      a.symm_apply_eq, b.symm_apply_eq, as, bs]
  all_goals simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, et, eb, es, at', ab, as,
    bt, bb, bs, hl, hr, Homeomorph.symm_apply_apply]
  exacts [congrArg e (t1 _), congrArg e (t2 _), congrArg e (b1 _), congrArg e (b2 _),
    congrArg e (s1 p q h0 h1 h2), congrArg e (s2 p q h0 h1 h2)]

/-- A cobordism is its own, parametrised anew by the identity. -/
theorem isTopTwisted_id (M : Cobordism g f) : M.IsTopTwisted id M :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Cobordism

/-- `N` is the mapping cylinder of the twist of handle `i`. -/
def IsTwistCylinder (i : Fin g) (N : Cobordism g g) : Prop :=
  (Cobordism.identity g).IsTopTwisted (handleTwist i) N

theorem exists_isTwistCylinder (i : Fin g) : ∃ N, IsTwistCylinder i N :=
  let ⟨N, e, h⟩ := exists_reparametrised_side (Cobordism.identity g) (handleTwist i)
    fun x hx => handleTwist_of_eq_zero i (apply_two_of_rim x.2 hx)
  ⟨N, e, h⟩

namespace IsTwistCylinder

/-- The mapping cylinder of the twist along a meridian is Lagrangian. -/
theorem isLagrangian {i : Fin g} {N : Cobordism g g} (hN : IsTwistCylinder i N) :
    N.IsLagrangian := by
  obtain ⟨e, ht, -, hb⟩ := hN
  let τ : C(standardSurface g, standardSurface g) := handleTwist i
  let E : C((Cobordism.identity g).carrier, N.carrier) := e
  have et : firstHomologyMap N.top = (firstHomologyMap E).comp
      ((firstHomologyMap (Cobordism.identity g).top).comp (firstHomologyMap τ)) := by
    rw [show N.top = (E.comp (Cobordism.identity g).top).comp τ from
      ContinuousMap.ext fun x => ht x]
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have eb : firstHomologyMap N.bottom = (firstHomologyMap E).comp
      (firstHomologyMap (Cobordism.identity g).bottom) := by
    rw [show N.bottom = E.comp (Cobordism.identity g).bottom from ContinuousMap.ext fun x => hb x]
    rw [← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl
  obtain ⟨bt, -, he⟩ := Cobordism.firstHomologyMap_identity_ends g
  have be : Function.Surjective (firstHomologyMap E) :=
    (ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom).2
  have bτ : Function.Surjective (firstHomologyMap τ) :=
    (ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (handleTwist i)).hom).2
  unfold Cobordism.IsLagrangian
  rw [et, eb]
  refine lagrangian_map (φ := firstHomologyMap E) be ?_ ?_
  · rw [LinearMap.range_eq_top.2 (by rw [LinearMap.coe_comp]; exact bt.2.comp bτ)]
    exact sup_top_eq _
  · rw [Submodule.map_comp, he]
    exact Submodule.map_mono (map_surfaceLagrangian_handleTwist i)

/-- **A twisted cylinder left of a product** is the cylinder of the twist of the same handle. -/
theorem isTensor_left {i : Fin g} {N : Cobordism g g} {Q : Cobordism (g + h) (g + h)}
    (hN : IsTwistCylinder i N) (hQ : IsTwistCylinder (i.castAdd h) Q) :
    Cobordism.IsTensor N (Cobordism.identity h) Q :=
  (Cobordism.isTensor_identity g h).topTwisted hN (Cobordism.isTopTwisted_id _) hQ
    (sumLeft_handleTwist i h)
    (sumRight_fixed_of_handleTwist i)

/-- **A twisted cylinder right of a product** is the cylinder of the twist of the handle moved
by the genus of the product. -/
theorem isTensor_right {i : Fin h} {N : Cobordism h h} {Q : Cobordism (g + h) (g + h)}
    (hN : IsTwistCylinder i N) (hQ : IsTwistCylinder (i.natAdd g) Q) :
    Cobordism.IsTensor (Cobordism.identity g) N Q :=
  (Cobordism.isTensor_identity g h).topTwisted (Cobordism.isTopTwisted_id _) hN hQ
    (sumLeft_fixed_of_handleTwist g i)
    (sumRight_handleTwist g i)

/-- Twists of two handles give different cobordisms. -/
theorem not_equivalent {i j : Fin g} (hij : i ≠ j) {N N' : Cobordism g g}
    (hN : IsTwistCylinder i N) (hN' : IsTwistCylinder j N') : ¬ N.Equivalent N' := by
  rintro ⟨F, hF, -⟩
  obtain ⟨e, ht, -, hb⟩ := hN
  obtain ⟨e', ht', -, hb'⟩ := hN'
  let τ : C(standardSurface g, standardSurface g) := handleTwist i
  let τ' : C(standardSurface g, standardSurface g) := handleTwist j
  let I := Cobordism.identity g
  let G : C(I.carrier, I.carrier) :=
    ⟨fun x => e'.symm (F (e x)), e'.symm.continuous.comp (F.continuous.comp e.continuous)⟩
  have h1 : (G.comp I.top).comp τ = I.top.comp τ' := ContinuousMap.ext fun x => by
    show e'.symm (F (e (I.top (handleTwist i x)))) = I.top (handleTwist j x)
    rw [← ht, e'.symm_apply_eq, ← ht']
    exact hF _
  have h2 : G.comp I.bottom = I.bottom := ContinuousMap.ext fun x => by
    show e'.symm (F (e (I.bottom x))) = I.bottom x
    rw [← hb, e'.symm_apply_eq, ← hb']
    exact hF _
  obtain ⟨hbij, -, he⟩ := Cobordism.firstHomologyMap_identity_ends g
  have h0 : integralH1.map I.top = integralH1.map I.bottom := he
  have h3 : ∀ a, integralH1.map G (integralH1.map I.top a) = integralH1.map I.top a := fun a => by
    rw [h0, ← SingularHomology.integralH1.map_comp_apply, h2]
  have h4 : ∀ a, integralH1.map τ a = integralH1.map τ' a := fun a => hbij.1 (by
    show integralH1.map I.top (integralH1.map τ a) = integralH1.map I.top (integralH1.map τ' a)
    rw [← h3, ← SingularHomology.integralH1.map_comp_apply,
      ← SingularHomology.integralH1.map_comp_apply, ← SingularHomology.integralH1.map_comp_apply,
      h1])
  have hfix : firstHomologyMap τ' (parallelClass i) = parallelClass i := by
    refine map_loopHomology τ' _ _ _ _ _ _ fun t => ?_
    show HandleTwist.map j 1 _ = _
    rw [HandleTwist.map, dif_neg]
    exact (lt_coreDistSq_of_ne (Ne.symm hij)
      (by linarith [abs_handleCoord_parallelPoint i t] :
        |handleCoord g i (parallelPoint i t)| < 1 / 2)).ne'
  exact HandleTwist.angleMap_moves i (congrArg _ ((h4 _).trans hfix))

end IsTwistCylinder

end FiniteTypeFoundations

end
