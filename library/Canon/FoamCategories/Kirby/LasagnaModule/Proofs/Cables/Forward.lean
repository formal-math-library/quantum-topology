/-
The relators of cabled homology go to relators of the halves of the Kirby colour.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Cabled
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.BirthTargets
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CableStrands
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Index
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Operators
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.RaiseFactor
import Canon.Lemmas.Lasagna.CableBraid.AdjacentSwaps

/-!
# Relators of cabled homology into cups

The classes of the cables in the quotient of the values at the cables by the cable relators kill
births and absorb dotted births, so on the strands of one component they are maps that do not see
exchanges of like parallels.  Hence they do not see the permutations of the copies, and the
relators of braids, of dotted annuli and of annuli with fewer dots retract into the cable relators.

## Main results

* `FoamCat.KirbyColour.pickedProj_mem_span_cableRelators`: relators go to relators.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ}

/-- Numbers of parallels are twice the pairs more than the winding numbers. -/
theorem exists_eq_classWindings_add {α : Fin n → ℤ} (hα : ∀ l, α l = 0 ∨ α l = 1) {M : Fin n → ℕ}
    (h : ∀ l, (((halves M).1 l : ℕ) : ℤ) - (halves M).2 l = α l) :
    ∃ r : Fin n → ℕ, M = fun l => classWindings α l + 2 * r l :=
  ⟨fun l => M l / 2, funext fun l => by
    have h' := h l
    rcases hα l with e | e <;> simp only [halves, classWindings, e] at h' ⊢ <;> omega⟩

/-- Every class of numbers of copies is the class of an index. -/
theorem exists_cableIndex_fst {α : Fin n → ℤ} (q : ℤ × ℤ) (K : Multiplicity α) :
    ∃ r, (cableIndex α q r).1 = K := by
  obtain ⟨r, hr⟩ := (exists_cableIndex_eq_iff (q := q)
    (K, q - (0, (1 - ((2 : ℕ) : ℤ)) * ∑ i, ((K.1.1 i : ℤ) + K.1.2 i)))).2 (sub_add_cancel _ _)
  exact ⟨r, congrArg Prod.fst hr⟩

/-- Two indices with one cable are one. -/
theorem cableIndex_fst_injective (α : Fin n → ℤ) (q : ℤ × ℤ) :
    Function.Injective fun r => (cableIndex α q r).1 := fun r r' h => funext fun i => by
  have := congrFun (congrArg (fun x => x.1.1) h) i
  simpa [cableIndex] using this

/-- An even parallel at a target by halves. -/
theorem levelTarget_inl {m : Fin n → ℕ} {c : (Fin n → ℕ) × (Fin n → ℕ)} (hc : c = halves m)
    {i : Fin n} (x : Fin (c.1 i)) (a : Parallel m) (ha : a.1 = i) (ha' : (a.2 : ℕ) = 2 * x) :
    levelTarget hc a = ⟨i, .inl x⟩ := by
  subst hc ha
  obtain ⟨l, y⟩ := a
  simp only at ha'
  exact Sigma.ext rfl (heq_of_eq ((dif_pos (show (y : ℕ) % 2 = 0 by omega)).trans
    (congrArg Sum.inl (Fin.ext (show (y : ℕ) / 2 = x by omega)))))

/-- An odd parallel at a target by halves. -/
theorem levelTarget_inr {m : Fin n → ℕ} {c : (Fin n → ℕ) × (Fin n → ℕ)} (hc : c = halves m)
    {i : Fin n} (x : Fin (c.2 i)) (a : Parallel m) (ha : a.1 = i) (ha' : (a.2 : ℕ) = 2 * x + 1) :
    levelTarget hc a = ⟨i, .inr x⟩ := by
  subst hc ha
  obtain ⟨l, y⟩ := a
  simp only at ha'
  exact Sigma.ext rfl (heq_of_eq ((dif_neg (show ¬ (y : ℕ) % 2 = 0 by omega)).trans
    (congrArg Sum.inr (Fin.ext (show (y : ℕ) / 2 = x by omega)))))

/-- The swap of two copies of positive direction on the strands. -/
theorem onStrands_mulSingle_left {c : (Fin n → ℕ) × (Fin n → ℕ)} (i : Fin n) (u v : Fin (c.1 i))
    (b : Strand c) :
    CablePerm.onStrands (Pi.mulSingle i (Equiv.swap u v, 1) : CablePerm c) b =
      Equiv.swap (⟨i, .inl u⟩ : Strand c) ⟨i, .inl v⟩ b := by
  obtain ⟨l, y | y⟩ := b <;> rcases eq_or_ne l i with rfl | h <;>
    simp [CablePerm.onStrands, Equiv.swap_apply_def, *]
  split_ifs <;> simp_all

/-- The swap of two copies of negative direction on the strands. -/
theorem onStrands_mulSingle_right {c : (Fin n → ℕ) × (Fin n → ℕ)} (i : Fin n) (u v : Fin (c.2 i))
    (b : Strand c) :
    CablePerm.onStrands (Pi.mulSingle i (1, Equiv.swap u v) : CablePerm c) b =
      Equiv.swap (⟨i, .inr u⟩ : Strand c) ⟨i, .inr v⟩ b := by
  obtain ⟨l, y | y⟩ := b <;> rcases eq_or_ne l i with rfl | h <;>
    simp [CablePerm.onStrands, Equiv.swap_apply_def, *]
  split_ifs <;> simp_all

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
  {Φ : MultilinearFunctor k n} {p : ℤ × ℤ} {d : (Fin n → ZMod 2) → ℤ × ℤ}
  {α : Fin n → ℤ} {q : ℤ × ℤ} (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)
  (e : ∀ r, ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k] cableSummand A T.toSphere α q r)

/-- The values at the cables modulo their relators. -/
abbrev ValueQuotient (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (α : Fin n → ℤ) : Type :=
  CableValueSum Φ p (classWindings α) ⧸ Submodule.span k (cableRelators Φ p (classWindings α))

/-- The class of a value at a cable in the quotient. -/
abbrev valueMk (r : Fin n → ℕ) :
    ↥(cableValue Φ p (classWindings α) r) →ₗ[k] ValueQuotient Φ p α :=
  (Submodule.mkQ _).comp (cableClass Φ p (classWindings α) r)

/-- The class of a cable after the retraction. -/
def classMap (K : Multiplicity α) :
    CableSpaces A T.toSphere K.1 →ₗ[k] ValueQuotient Φ p α :=
  (Submodule.mkQ _).comp ((DirectSum.pickedProj (V := cableSpace A T.toSphere α)
    (cableIndex_injective α q) e).comp (lev K))

/-- The class of an alternating cable: zero unless its halves are numbers of copies of the class. -/
def parallelClass (M : Fin n → ℕ) :
    (⨁ s, A.space (framedCable T M) s) →ₗ[k] ValueQuotient Φ p α :=
  if h : ∀ l, (((halves M).1 l : ℕ) : ℤ) - (halves M).2 l = α l then
    (classMap e ⟨halves M, h⟩).comp
      (targetMap T hfac (isTarget_levelTarget (c := halves M) (m := M) rfl)).toLinearMap
  else 0

omit [CharZero k] in
/-- The class of an alternating cable through the target of any equal numbers of copies. -/
theorem parallelClass_eq {K : Multiplicity α} {M : Fin n → ℕ} (hK : K.1 = halves M) :
    parallelClass hfac e M =
      (classMap e K).comp (targetMap T hfac (isTarget_levelTarget hK)).toLinearMap := by
  obtain ⟨c, hc⟩ := K
  dsimp only at hK
  subst hK
  rw [parallelClass, dif_pos hc]

variable (hα : ∀ l, α l = 0 ∨ α l = 1) (hq : q = p - d fun l => (classWindings α l : ZMod 2))
  (η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
    A.space (framedCable T m) (KirbyColour.cableDegree t m p d))

omit [CharZero k] in
/-- The values with any fixed shifts span the homology of an alternating cable. -/
theorem linearMap_ext_values {Z : Type} [AddCommGroup Z] [Module k Z] {M : Fin n → ℕ}
    (t : Fin n → ℤ) {f g : (⨁ s, A.space (framedCable T M) s) →ₗ[k] Z}
    (h : ∀ p' y, f (DirectSum.of (fun s => A.space (framedCable T M) s) _ (η t M p' y)) =
      g (DirectSum.of (fun s => A.space (framedCable T M) s) _ (η t M p' y))) : f = g := by
  refine DirectSum.linearMap_ext k fun s => LinearMap.ext fun v => ?_
  obtain ⟨p', rfl⟩ : ∃ p', KirbyColour.cableDegree t M p' d = s :=
    ⟨(s.1, s.2 + ∑ l, t l) + d fun l => (M l : ZMod 2), by simp [KirbyColour.cableDegree]⟩
  obtain ⟨y, rfl⟩ := (η t M p').surjective v
  simpa only [LinearMap.comp_apply, DirectSum.lof_eq_of] using h p' y

variable
  (he : ∀ r (t : Fin n → ℤ) (M : Fin n → ℕ)
    (ht : t = fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ))
    (hM : M = fun l => classWindings α l + 2 * r l)
    (hc : (cableIndex α q r).1.1 = halves M) y,
    lev (cableIndex α q r).1 (targetMap T hfac (isTarget_levelTarget hc)
        (DirectSum.of (fun s => A.space (framedCable T M) s)
          (KirbyColour.cableDegree t M p d) (η t M p y))) =
      DirectSum.lof k _ (cableSpace A T.toSphere α) (cableIndex α q r)
        (e r ((Φ.toFunctor.map (eqToHom (show powers k t M =
          cablePowers k (classWindings α) r by rw [ht, hM])) p).hom y)))

include hα he in
omit [CharZero k] in
/-- The class of a value at the cable of an index is that value. -/
theorem parallelClass_of {r : Fin n → ℕ} {t : Fin n → ℤ} {M : Fin n → ℕ}
    (ht : t = fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ))
    (hM : M = fun l => classWindings α l + 2 * r l) (y) :
    parallelClass hfac e M (DirectSum.of (fun s => A.space (framedCable T M) s)
        (KirbyColour.cableDegree t M p d) (η t M p y)) =
      valueMk r ((Φ.toFunctor.map (eqToHom (show powers k t M =
        cablePowers k (classWindings α) r by rw [ht, hM])) p).hom y) := by
  have hc : (cableIndex α q r).1.1 = halves M := by rw [hM, halves_cableIndex hα q r]
  rw [parallelClass_eq hfac e hc, classMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.comp_apply, LinearMap.comp_apply, he r t M ht hM hc y, DirectSum.pickedProj_lof,
    LinearEquiv.symm_apply_apply]
  rfl

include hα hq in
omit [CharZero k] in
/-- The other bidegrees have the class zero. -/
theorem parallelClass_of_ne {r : Fin n → ℕ} {t : Fin n → ℤ} {M : Fin n → ℕ}
    (ht : t = fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ))
    (hM : M = fun l => classWindings α l + 2 * r l) {p' : ℤ × ℤ} (hp : p' ≠ p)
    (v : A.space (framedCable T M) (KirbyColour.cableDegree t M p' d)) :
    parallelClass hfac e M (DirectSum.of (fun s => A.space (framedCable T M) s)
        (KirbyColour.cableDegree t M p' d) v) = 0 := by
  have hc : (cableIndex α q r).1.1 = halves M := by rw [hM, halves_cableIndex hα q r]
  obtain ⟨e₀, he₀⟩ := exists_targetPiece (A := A) hfac (isTarget_levelTarget hc)
  rw [parallelClass_eq hfac e hc, classMap, LinearMap.comp_apply, LinearEquiv.coe_coe, he₀,
    LinearMap.comp_apply, LinearMap.comp_apply, lev_of, ← DirectSum.lof_eq_of k,
    DirectSum.pickedProj_lof_of_ne _ _ fun r' h => hp ?_, map_zero]
  obtain rfl : r' = r := cableIndex_fst_injective α q
    (congrArg Prod.fst h :)
  have h' := congrArg Prod.snd h
  subst ht hM hq
  have hpar : (fun l => ((classWindings α l + 2 * r' l : ℕ) : ZMod 2)) =
      fun l => (classWindings α l : ZMod 2) := funext fun l => by
    simp [show (2 : ZMod 2) = 0 from rfl]
  simp only [KirbyColour.cableDegree, cableIndex, hpar, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Finset.sum_neg_distrib] at h'
  refine Prod.ext ?_ ?_ <;> linarith [h'.1, h'.2]

variable (hbirth : ∀ t m i j, ∀ hj : j ≤ m i, ∀ p y,
  birthMap A T hj rfl (DirectSum.of (fun q => A.space (framedCable T m) q) _ (η t m p y)) =
    DirectSum.of (fun q => A.space (framedCable T (addPair m i)) q) _
      (η t (addPair m i) p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom y)))
  {m M : Fin n → ℕ} {i : Fin n} {j : ℕ}

include hα hq he hbirth in
omit [CharZero k] in
/-- **Births have the class zero.** -/
theorem parallelClass_birthMap (hm : addPair m i = M) (hj : j ≤ m i)
    (v : ⨁ s, A.space (framedCable T m) s) :
    parallelClass hfac e M (birthMap A T hj hm v) = 0 := by
  subst hm
  by_cases hcl : ∀ l, (((halves (addPair m i)).1 l : ℕ) : ℤ) - (halves (addPair m i)).2 l = α l
  swap
  · rw [parallelClass, dif_neg hcl, LinearMap.zero_apply]
  obtain ⟨r, hM⟩ := exists_eq_classWindings_add hα hcl
  set t : Fin n → ℤ := fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ) with ht
  refine LinearMap.congr_fun (f := (parallelClass hfac e _).comp (birthMap A T hj rfl)) (g := 0)
    (linearMap_ext_values η t fun p' y => ?_) v
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hbirth]
  rcases eq_or_ne p' p with rfl | hp
  · rw [parallelClass_of hfac e hα η he ht hM, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span (Or.inl ⟨r, m, i, j, hj, hM, y, congrArg _ ?_⟩)
    rw [cupInto, Φ.toFunctor.map_comp]
    rfl
  · exact parallelClass_of_ne hfac e hα hq ht hM hp _

variable {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
  (hdot : ∀ t m, ∀ a : Parallel m, ∀ p y,
    parallelDot T A a x (DirectSum.of (fun q => A.space (framedCable T m) q) _ (η t m p y)) =
      DirectSum.of (fun q => A.space (framedCable T m) q) _
        (η (t - Pi.single a.1 2) m p ((Φ.toFunctor.map (dotAt t m a) p).hom y)))

include hα hq he hbirth hdot in
omit [CharZero k] in
/-- A birth after the parallels with a dot on the last keeps the class. -/
theorem parallelClass_dot_birth_last (a : Parallel (addPair m i)) (ha : a.1 = i)
    (ha' : (a.2 : ℕ) = m i + 1) (v : ⨁ s, A.space (framedCable T m) s) :
    parallelClass hfac e (addPair m i) (parallelDot T A a x (birthMap A T le_rfl rfl v)) =
      parallelClass hfac e m v := by
  by_cases hcl : ∀ l, (((halves m).1 l : ℕ) : ℤ) - (halves m).2 l = α l
  swap
  · rw [parallelClass, parallelClass, dif_neg hcl, dif_neg ?_]
    rfl
    intro h
    refine hcl fun l => ?_
    have := h l
    simp only [halves_addPair, Lasagna.addPair, Pi.add_apply, Nat.cast_add] at this
    linarith
  obtain ⟨r, rfl⟩ := exists_eq_classWindings_add hα hcl
  obtain rfl : a = ⟨i, ⟨classWindings α i + 2 * r i + 1, by simp [addPair]⟩⟩ :=
    parallel_ext ha ha'
  set M₀ : Fin n → ℕ := fun l => classWindings α l + 2 * r l with hM₀
  set t : Fin n → ℤ := fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ) with ht
  have hM : addPair M₀ i =
      fun l => classWindings α l + 2 * Function.update r i (r i + 1) l := funext fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simp [addPair, M₀, mul_add]
      omega
    · simp [addPair, M₀, hl]
  have ht' : t - Pi.single i 2 =
      fun l => -((classWindings α l + 2 * Function.update r i (r i + 1) l : ℕ) : ℤ) :=
    funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp [t]
        ring
      · simp [t, hl]
  refine LinearMap.congr_fun (f := (parallelClass hfac e (addPair M₀ i)).comp
    ((parallelDot T A _ x).comp (birthMap A T le_rfl rfl))) (g := parallelClass hfac e M₀)
    (linearMap_ext_values η t fun p' y => ?_) _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hbirth, hdot]
  rcases eq_or_ne p' p with rfl | hp
  · rw [parallelClass_of hfac e hα η he ht' hM, parallelClass_of hfac e hα η he ht hM₀,
      eqToHom_refl, Φ.toFunctor.map_id, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.subset_span (Or.inr ⟨r, _, i, rfl, y, congrArg (· - _) (congrArg _ ?_)⟩)
    rw [raiseAt_eq_cupAt_dotAt, Φ.toFunctor.map_comp, Φ.toFunctor.map_comp]
    rfl
  · rw [parallelClass_of_ne hfac e hα hq ht' hM hp, parallelClass_of_ne hfac e hα hq ht hM₀ hp]

variable (hF : A.IgnoresSweptFields T.toSphere) (hU : HasUniqueGeneratorShells A T)
  (hH : HasDottedHandles A T x) (hD : DotsAtTargets A T hfac x) (hΦ : IsCablingFunctor A T Φ d)

include hα hq he hbirth hdot hF hU hH hD hΦ in
/-- **The classes kill cups and absorb dotted cups.** -/
theorem isCupKiller_parallelClass (m₀ : Fin n → ℕ) (i : Fin n) :
    (cableStrands hfac hF hU m₀ i hΦ hH Even.zero hD).IsCupKiller
      fun N => parallelClass hfac e (levelMult m₀ i N) := by
  set S := cableStrands hfac hF hU m₀ i hΦ hH Even.zero hD
  have kill : ∀ {N j : ℕ}, j ≤ N → ∀ v,
      parallelClass hfac e (levelMult m₀ i (N + 2)) (S.cup N j v) = 0 := fun {N j} h v => by
    change parallelClass hfac e _ (levelCup A T m₀ i N j v) = 0
    rw [levelCup, dif_pos h]
    exact parallelClass_birthMap hfac e hα hq η he hbirth _ _ v
  have top : ∀ N v, parallelClass hfac e (levelMult m₀ i (N + 2))
      (S.dot (N + 2) N (S.cup N N v)) = parallelClass hfac e (levelMult m₀ i N) v := fun N v => by
    rw [← S.dot_cup le_rfl]
    change parallelClass hfac e _ (levelDot A T m₀ i x _ (N + 1) (levelCup A T m₀ i N N v)) = _
    rw [levelDot, levelCup, dif_pos le_rfl, dif_pos (show N + 1 < N + 2 by omega)]
    have key : ∀ (M : Fin n → ℕ) (hm : addPair (levelMult m₀ i N) i = M)
        (hj : levelMult m₀ i N i ≤ levelMult m₀ i N i) (a : Parallel M),
        a.1 = i → (a.2 : ℕ) = levelMult m₀ i N i + 1 →
        parallelClass hfac e M (parallelDot T A a x (birthMap A T hj hm v)) =
          parallelClass hfac e (levelMult m₀ i N) v := by
      rintro M rfl hj a ha ha'
      exact parallelClass_dot_birth_last hfac e hα hq η he hbirth hdot a ha ha' v
    have hN : N = levelMult m₀ i N i := (levelMult_self m₀ i N).symm
    have hb : ∀ j (hj : j ≤ levelMult m₀ i N i), j = levelMult m₀ i N i →
        birthMap A T hj (addPair_levelMult m₀ i N) v =
          birthMap A T le_rfl (addPair_levelMult m₀ i N) v := by
      rintro j hj rfl
      rfl
    rw [hb N _ hN]
    exact key _ _ le_rfl _ rfl (show N + 1 = _ by rw [← hN])
  refine ⟨fun h v => kill h v, fun {N j} h v => ?_⟩
  induction h using Nat.decreasingInduction with
  | self => exact top N v
  | of_succ j hj ih =>
    have hn := congrArg (parallelClass hfac e (levelMult m₀ i (N + 2)))
      (S.neck (show j + 1 ≤ N from hj) (S.cup N j v))
    rw [S.dot_cup hj.le, S.cap_cup_left hj, S.dot_cup_right le_rfl hj, map_add, map_add,
      kill hj.le, kill hj] at hn
    simp only [add_zero] at hn
    exact hn.trans ih

include hα hq he hbirth hdot hF hU hH hD hΦ in
/-- **The classes do not see exchanges of like neighbours.** -/
theorem parallelClass_swapMap {M : Fin n → ℕ} {a : ℕ} (h : a + 2 < M i)
    (hm : (a : ℕ) % 2 = (a + 2) % 2) (v : ⨁ s, A.space (framedCable T M) s) :
    parallelClass hfac e M (swapMap M i T hfac a (a + 2) (by omega) h hm v) =
      parallelClass hfac e M v := by
  have key : ∀ (M' : Fin n → ℕ) (hM : M' = M) (ha : a < M' i) (hb : a + 2 < M' i),
      (∀ w, parallelClass hfac e M' (swapMap M' i T hfac a (a + 2) ha hb hm w) =
        parallelClass hfac e M' w) →
      parallelClass hfac e M (swapMap M i T hfac a (a + 2) (by omega) h hm v) =
        parallelClass hfac e M v := by
    rintro M' rfl ha hb hh
    exact hh v
  refine key (levelMult M i (M i)) (Function.update_eq_self i M)
    (by rw [levelMult_self]; omega) (by rw [levelMult_self]; omega) fun w => ?_
  have := Strands.cupKiller_exchange
    (isCupKiller_parallelClass hfac e hα hq η he hbirth hdot hF hU hH hD hΦ M i)
    (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : k) ≠ 0)) h w
  change parallelClass hfac e _ (levelExchange A T M i hfac (M i) a w) = _ at this
  rw [levelExchange, dif_pos h] at this
  exact this

include hα hq he hbirth hdot hF hU hH hD hΦ in
/-- **The classes do not see permutations of the copies.** -/
theorem classMap_permMap (K : Multiplicity α) (σ : CablePerm K.1)
    (w : CableSpaces A T.toSphere K.1) :
    classMap e K (A.permMap (hfac K.1) σ w) = classMap e K w := by
  obtain ⟨r, rfl⟩ := exists_cableIndex_fst q K
  set K := (cableIndex α q r).1
  set M : Fin n → ℕ := fun l => classWindings α l + 2 * r l
  have hc : K.1 = halves M := halves_cableIndex hα q r
  have hf := isTarget_levelTarget hc
  let S : Submonoid (CablePerm K.1) :=
    { carrier := {σ | ∀ w, classMap e K (A.permMap (hfac K.1) σ w) = classMap e K w}
      one_mem' := fun w => by rw [Theory.permMap_one hfac]; rfl
      mul_mem' := fun {σ τ} hσ hτ w => by
        rw [Theory.permMap_mul_apply hfac, hσ, hτ] }
  suffices hS : S = ⊤ from (hS.ge (Submonoid.mem_top _) : _ ∈ S) _
  have swaps : ∀ (i : Fin n) (a b : ℕ) (ha : a < M i) (hb : b < M i), b = a + 2 →
      ∀ (u u' : Strand K.1) (τ : CablePerm K.1), levelTarget hc ⟨i, ⟨a, ha⟩⟩ = u →
        levelTarget hc ⟨i, ⟨b, hb⟩⟩ = u' → (∀ c, τ.onStrands c = Equiv.swap u u' c) → τ ∈ S := by
    rintro i a _ ha hb rfl u u' τ rfl rfl hτ w
    obtain ⟨v, rfl⟩ := (targetMap T hfac hf).surjective w
    have hm : a % 2 = (a + 2) % 2 := by omega
    have hπ := isParallelPerm_swapParallel ha hb hm
    have e₁ := LinearMap.congr_fun (targetMap_trans (A := A) (T := T) hfac hf
      (hπ.trans_target hf) τ fun c => by
        rw [hτ, (levelTarget hc).injective.swap_apply]
        rfl) v
    simp only [LinearEquiv.coe_coe, LinearMap.comp_apply] at e₁
    rw [← e₁, ← targetMap_parallelPerm hfac hπ hc hf]
    have h₁ := parallelClass_swapMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ hb hm v
    rw [parallelClass_eq hfac e hc] at h₁
    exact h₁
  refine CablePerm.eq_top_of_adjacent_swaps S (fun i x h => ?_) fun i x h => ?_
  · have hx : 2 * x + 2 < M i := by
      have := congrFun (congrArg Prod.fst hc) i
      simp only [halves] at this
      omega
    refine swaps i (2 * x) (2 * x + 2) (by omega) hx rfl _ _ _ ?_ ?_
      (onStrands_mulSingle_left i _ _)
    · exact levelTarget_inl hc ⟨x, by omega⟩ _ rfl rfl
    · exact levelTarget_inl hc ⟨x + 1, h⟩ _ rfl (show 2 * x + 2 = 2 * (x + 1) by omega)
  · have hx : 2 * x + 3 < M i := by
      have := congrFun (congrArg Prod.snd hc) i
      simp only [halves] at this
      omega
    refine swaps i (2 * x + 1) (2 * x + 3) (by omega) hx rfl _ _ _ ?_ ?_
      (onStrands_mulSingle_right i _ _)
    · exact levelTarget_inr hc ⟨x, by omega⟩ _ rfl rfl
    · exact levelTarget_inr hc ⟨x + 1, h⟩ _ rfl (show 2 * x + 3 = 2 * (x + 1) + 1 by omega)

include hα hq he hbirth hdot hF hU hH hD hΦ in
/-- The class through any target is that through the target by halves. -/
theorem classMap_targetMap {K : Multiplicity α} {M : Fin n → ℕ} (hK : K.1 = halves M)
    {g : Parallel M ≃ Strand K.1} (hg : IsTarget g) (v : ⨁ s, A.space (framedCable T M) s) :
    classMap e K (targetMap T hfac hg v) = parallelClass hfac e M v := by
  have hf := isTarget_levelTarget hK
  obtain ⟨τ, hτ⟩ := Strand.exists_cablePerm ((levelTarget hK).symm.trans g) fun a => by
    have h₀ := hf ((levelTarget hK).symm a)
    rw [(levelTarget hK).apply_symm_apply] at h₀
    exact ⟨(hg _).1.trans h₀.1.symm, (hg _).2.trans h₀.2.symm⟩
  have e₁ := LinearMap.congr_fun (targetMap_trans (A := A) (T := T) hfac hf hg τ fun a => by
    simp [hτ]) v
  simp only [LinearEquiv.coe_coe, LinearMap.comp_apply] at e₁
  rw [e₁, classMap_permMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ,
    parallelClass_eq hfac e hK]
  rfl

include hα hq he hbirth hdot hF hU hH hD hΦ in
/-- **A bare annulus has the class zero.** -/
theorem classMap_bareMap (K : Multiplicity α) (i : Fin n) (w : CableSpaces A T.toSphere K.1) :
    classMap e (K.raise i) (A.bareMap T.toSphere K.1 i w) = 0 := by
  obtain ⟨r, hr⟩ := exists_cableIndex_fst q K
  have hc : K.1 = halves fun l => classWindings α l + 2 * r l := by
    rw [← hr, halves_cableIndex hα]
  obtain ⟨v, rfl⟩ := (targetMap T hfac (isTarget_levelTarget hc)).surjective w
  have hf := isTarget_levelTarget hc
  have hx := isExtendedTarget_extendTarget (i := i) (le_refl _) (levelTarget hc)
  rw [← targetMap_birthMap hfac hF hU le_rfl hf hx,
    classMap_targetMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ (K := K.raise i)
      (by rw [halves_addPair, ← hc]) (hx.isTarget hf)]
  exact parallelClass_birthMap hfac e hα hq η he hbirth rfl le_rfl v

include hα hq he hbirth hdot hF hU hH hD hΦ in
/-- **A dotted annulus keeps the class.** -/
theorem classMap_bornMap (K : Multiplicity α) (i : Fin n) (w : CableSpaces A T.toSphere K.1) :
    classMap e (K.raise i) (A.bornMap T.toSphere K.1 i x w) = classMap e K w := by
  obtain ⟨r, hr⟩ := exists_cableIndex_fst q K
  set M : Fin n → ℕ := fun l => classWindings α l + 2 * r l
  have hc : K.1 = halves M := by rw [← hr, halves_cableIndex hα]
  obtain ⟨v, rfl⟩ := (targetMap T hfac (isTarget_levelTarget hc)).surjective w
  have hf := isTarget_levelTarget hc
  have hg := isExtendedTarget_extendTarget (i := i) (le_refl _) (levelTarget hc)
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then posNumber (M i) else negNumber (M i)) = M i + 1 := by
    rcases posNumber_cases (M i) with ⟨e, e'⟩ | ⟨e, e'⟩
    exacts [⟨false, by simp [e']⟩, ⟨true, by simp [e]⟩]
  have hs : extendTarget (le_refl (M i)) (levelTarget hc) (signedParallel (le_refl (M i)) b) =
      Strand.born K.1 i b := by
    rw [show signedParallel (le_refl (M i)) b = pairEquiv (le_refl (M i)) (.inr b) from rfl]
    simp [extendTarget]
    rfl
  rw [Theory.bornMap_eq i b Even.zero x, LinearMap.comp_apply, ← hs,
    ← targetMap_birthMap hfac hF hU le_rfl hf hg, ← hD _ _ _ (hg.isTarget hf),
    classMap_targetMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ (K := K.raise i)
      (by rw [halves_addPair, ← hc]) (hg.isTarget hf),
    classMap_targetMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ hc hf]
  exact parallelClass_dot_birth_last hfac e hα hq η he hbirth hdot _ rfl hb v

variable (hA : A.IsKhRTwo) (hx : A.IsDot x)

include hα hq he hbirth hdot hF hU hH hD hΦ hA hx in
/-- **The relators of cabled homology retract into the relators of the halves.** -/
theorem pickedProj_mem_span_cableRelators {z : CableSum A T.toSphere α}
    (hz : z ∈ cabledRelators A T.toSphere α) :
    DirectSum.pickedProj (V := cableSpace A T.toSphere α) (cableIndex_injective α q) e z ∈
      Submodule.span k (cableRelators Φ p (classWindings α)) := by
  rw [← Submodule.Quotient.mk_eq_zero]
  set G : CableSum A T.toSphere α →ₗ[k] ValueQuotient Φ p α :=
    (Submodule.mkQ _).comp (DirectSum.pickedProj (V := cableSpace A T.toSphere α)
      (cableIndex_injective α q) e)
  have hG : ∀ K v, G (lev K v) = classMap e K v := fun _ _ => rfl
  change G z = 0
  rcases hz with ⟨K, b, E, s, v, hE, rfl⟩ | ⟨K, i, E, y, s, v, hy, hE, rfl⟩ |
    ⟨K, i, E, c, y, s, v, hc, hE, rfl⟩
  · rw [← lev_of, ← lev_of, ← Theory.totalMap_of, Theory.totalMap_eq_permMap hfac hE, map_sub,
      sub_eq_zero, hG, hG, classMap_permMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ]
  · obtain rfl := Theory.isDot_unique hA.hasUnlinkValues hx hy
    suffices h : G (lev K (DirectSum.of (fun d => A.space (cable T.toSphere K.1) d) s v) -
        lev (K.raise i) (A.dotMap E x
          (DirectSum.of (fun d => A.space (cable T.toSphere K.1) d) s v))) = 0 by
      rw [Theory.dotMap_of, lev_of, lev_of] at h
      exact h
    rw [A.dotMap_eq_strandDot_born_comp_bareMap hE true Even.zero, map_sub, sub_eq_zero, hG,
      hG, ← Theory.bornMap_eq i true Even.zero x,
      classMap_bornMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ]
  · obtain ⟨a, ha⟩ := Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE
      (show c < 1 by norm_num at hc; exact hc) y
    suffices h : G (lev (K.raise i) (A.dotMap E y
        (DirectSum.of (fun d => A.space (cable T.toSphere K.1) d) s v))) = 0 by
      rw [Theory.dotMap_of, lev_of] at h
      exact h
    rw [ha, LinearMap.smul_apply, map_smul, map_smul, hG,
      classMap_bareMap hfac e hα hq η he hbirth hdot hF hU hH hD hΦ, smul_zero]

end FoamCat.KirbyColour

end
