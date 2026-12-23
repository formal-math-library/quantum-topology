import Canon.Bridge.Proofs.StableHomotopy.ThomModel
import Canon.Lemmas.StableHomotopy.ThomLoop

/-!
# The comparison of the two models is natural

The comparison of a Thom spectrum of discs with one of compactified fibres commutes, at every
stage of its homotopy to the radial one, with maps over the universal spaces, with stabilisation,
with appended coordinate vectors and with translations.

## Main statements

* `StiefelThom.Comparison.classFun_map`, `StiefelThom.Comparison.classFun_stab`,
  `StiefelThom.Comparison.classFun_extend`, `StiefelThom.Comparison.classFun_translate`.
-/

noncomputable section

open CategoryTheory OnePoint Matrix
open scoped unitInterval

open Canon.StableHomotopy (Ambient Frame ThomDatum UniversalSpace ballClass gain frameProj
  pushVector sum_pushVector_mul fieldAt)

namespace Canon.StableHomotopy

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] (c : ι ↪ ι') {q : ℕ}

theorem pushVector_dotProduct (u v : Ambient ι q) :
    pushVector c u ⬝ᵥ pushVector c v = u ⬝ᵥ v :=
  sum_pushVector_mul c u v

omit [Fintype ι] [Fintype ι'] in
theorem pushVector_add (u v : Ambient ι q) :
    pushVector c (u + v) = pushVector c u + pushVector c v := by
  funext k
  rcases k with a | a
  · by_cases h : ∃ i, c i = a
    · obtain ⟨i, rfl⟩ := h
      simp [pushVector, c.injective.extend_apply]
    · simp [pushVector, Function.extend_apply' _ _ _ h]
  · rfl

omit [Fintype ι] [Fintype ι'] in
theorem pushVector_smul (r : ℝ) (u : Ambient ι q) :
    pushVector c (r • u) = r • pushVector c u := by
  funext k
  rcases k with a | a
  · by_cases h : ∃ i, c i = a
    · obtain ⟨i, rfl⟩ := h
      simp [pushVector, c.injective.extend_apply]
    · simp [pushVector, Function.extend_apply' _ _ _ h]
  · rfl

/-- The field commutes with new coordinates. -/
theorem gain_pushVector (u : Ambient ι q) : gain (pushVector c u) = pushVector c (gain u) := by
  funext k
  rcases k with a | a
  · by_cases h : ∃ i, c i = a
    · obtain ⟨i, rfl⟩ := h
      show pushVector c u (Sum.inl (c i)) / √(1 - pushVector c u ⬝ᵥ pushVector c u) = _
      rw [pushVector_dotProduct]
      simp [gain, pushVector, c.injective.extend_apply]
    · simp [gain, pushVector, Function.extend_apply' _ _ _ h]
  · rfl

variable [DecidableEq ι] [DecidableEq ι']

/-- The projection commutes with completing the frame. -/
theorem frameProj_complete (f : Frame ι q) (w : Ambient ι q) :
    frameProj (Frame.complete c f) (pushVector c w) = pushVector c (frameProj f w) := by
  have hsum : ∑ a, ((Frame.complete c f).1 a ⬝ᵥ pushVector c w) • (Frame.complete c f).1 a =
      pushVector c (∑ i, (f.1 i ⬝ᵥ w) • f.1 i) := by
    have hlin : pushVector c (∑ i, (f.1 i ⬝ᵥ w) • f.1 i) =
        ∑ i, (f.1 i ⬝ᵥ w) • pushVector c (f.1 i) := by
      let L : Ambient ι q →ₗ[ℝ] Ambient ι' q :=
        { toFun := pushVector c, map_add' := pushVector_add c, map_smul' := pushVector_smul c }
      show L _ = ∑ i, (f.1 i ⬝ᵥ w) • L (f.1 i)
      simp
    rw [hlin]
    refine (Fintype.sum_of_injective c c.injective _ _ (fun a ha => ?_) fun i => ?_).symm
    · have h : ¬∃ i, c i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
      rw [show (Frame.complete c f).1 a ⬝ᵥ pushVector c w = 0 from ?_, zero_smul]
      simp [Frame.complete, dotProduct, Fintype.sum_sum_type, pushVector,
        Function.extend_apply' _ _ _ h]
    · rw [show (Frame.complete c f).1 (c i) = pushVector c (f.1 i) from by
          simp [Frame.complete, c.injective.extend_apply],
        pushVector_dotProduct]
  rw [frameProj, frameProj, hsum, sub_eq_add_neg, sub_eq_add_neg, pushVector_add, ← neg_one_smul ℝ,
    ← neg_one_smul ℝ (∑ i, (f.1 i ⬝ᵥ w) • f.1 i), pushVector_smul]

theorem fieldAt_pushVector (τ : unitInterval) (f : Frame ι q) (u : Ambient ι q) :
    fieldAt τ (Frame.complete c f) (pushVector c u) = pushVector c (fieldAt τ f u) := by
  rw [fieldAt, fieldAt, gain_pushVector, frameProj_complete, pushVector_dotProduct, pushVector_add,
    pushVector_smul, pushVector_smul, pushVector_smul]

end Canon.StableHomotopy

namespace StiefelThom

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {N N' q : ℕ}
  {e : ι ≃ Fin N} {e' : ι' ≃ Fin N'} {c : ι ↪ ι'} {s : Fin N → Fin N'}

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem reindex_push (he : ∀ i, e' (c i) = s (e i)) {v : Fin q ⊕ Fin N → ℝ}
    {v' : Fin q ⊕ Fin N' → ℝ} (hl : ∀ a, v' (Sum.inl a) = v (Sum.inl a))
    (hr : ∀ j, v' (Sum.inr (s j)) = v (Sum.inr j))
    (h0 : ∀ b, b ∉ Set.range s → v' (Sum.inr b) = 0) :
    reindex e' v' = pushVector c (reindex e v) := by
  funext k
  rcases k with a | a
  · by_cases h : ∃ i, c i = a
    · obtain ⟨i, rfl⟩ := h
      simp [reindex, pushVector, c.injective.extend_apply, he, hr]
    · refine (h0 (e' a) fun ⟨j, hj⟩ => h ⟨e.symm j, e'.injective ?_⟩).trans ?_
      · rw [he, e.apply_symm_apply, hj]
      · simp [pushVector, Function.extend_apply' _ _ _ h]
  · exact hl _

variable {P P' : Type}

theorem reindexFrame_complete (he : ∀ i, e' (c i) = s (e i)) {x : Disc P true q N N}
    {x' : Disc P' true q N' N'}
    (hcol : ∀ j a, x'.1.2.1 (Sum.inl a) (s j) = x.1.2.1 (Sum.inl a) j)
    (hblock : ∀ j i, x'.1.2.1 (Sum.inr (s i)) (s j) = x.1.2.1 (Sum.inr i) j)
    (hzero : ∀ j b, b ∉ Set.range s → x'.1.2.1 (Sum.inr b) (s j) = 0)
    (hout : ∀ b, b ∉ Set.range s → x'.1.2.1ᵀ b = Pi.single (Sum.inr b) 1) :
    reindexFrame e' x' = Frame.complete c (reindexFrame e x) := by
  refine Subtype.ext (funext fun a => ?_)
  show reindex e' (x'.1.2.1ᵀ (e' a)) = (Frame.complete c (reindexFrame e x)).1 a
  by_cases h : ∃ i, c i = a
  · obtain ⟨i, rfl⟩ := h
    rw [show (Frame.complete c (reindexFrame e x)).1 (c i) =
      pushVector c ((reindexFrame e x).1 i) from by
        simp [Frame.complete, c.injective.extend_apply], he]
    exact reindex_push he (v := x.1.2.1ᵀ (e i)) (fun a => hcol (e i) a) (fun j => hblock (e i) j)
      fun b hb => hzero (e i) b hb
  · have hb : e' a ∉ Set.range s := fun ⟨j, hj⟩ => h ⟨e.symm j, e'.injective (by
      rw [he, e.apply_symm_apply, hj])⟩
    rw [hout _ hb, show (Frame.complete c (reindexFrame e x)).1 a =
      Sum.elim (fun b => if a = b then 1 else 0) 0 from by
        simp [Frame.complete, Function.extend_apply' _ _ _ h]]
    funext k
    rcases k with b | b <;> simp [reindex, Pi.single_apply, eq_comm]

namespace Comparison

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {ρ : Γ →* orthogonalGroup (Fin N) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin N') ℝ} [TopologicalSpace P] [TopologicalSpace P']
  [MulAction Γ P] [MulAction Γ' P'] {D : ThomDatum ι} {D' : ThomDatum ι'}
  {C : Comparison ρ P D} {C' : Comparison ρ' P' D'} {F : D.Map D'}

/-- A map of discs that completes the frame and pushes the vector goes to the map of data. -/
theorem point_natural (τ : I) {x : Disc P true q N N} {x' : Disc P' true q N' N'}
    (hspace : C'.toSpace x'.1.1 = UniversalSpace.map F.hom (C.toSpace x.1.1))
    (hshift : C'.shift (C'.sgn x'.1.1) = F.hom (C.shift (C.sgn x.1.1)))
    (hframe : reindexFrame C'.e x' = Frame.complete F.coord (reindexFrame C.e x))
    (hvec : reindex C'.e x'.1.2.2 = pushVector F.coord (reindex C.e x.1.2.2)) :
    C'.point τ x' = F.point (C.point τ x) := by
  refine Eq.trans ?_ (F.point_smul _ _).symm
  rw [point, hshift]
  refine congrArg _ (Subtype.ext (Prod.ext hspace (Prod.ext hframe ?_)))
  show ballClass (reindex C'.e x'.1.2.2) (fieldAt τ (reindexFrame C'.e x') (reindex C'.e x'.1.2.2))
      =
    OnePoint.map (pushVector F.coord)
      (ballClass (reindex C.e x.1.2.2) (fieldAt τ (reindexFrame C.e x) (reindex C.e x.1.2.2)))
  rw [hframe, hvec, Canon.StableHomotopy.fieldAt_pushVector]
  by_cases h : reindex C.e x.1.2.2 ⬝ᵥ reindex C.e x.1.2.2 < 1
  · rw [Canon.StableHomotopy.ballClass_of_lt h, Canon.StableHomotopy.ballClass_of_lt
      (by rwa [Canon.StableHomotopy.pushVector_dotProduct]), OnePoint.map_some]
  · rw [Canon.StableHomotopy.ballClass_of_not_lt h, Canon.StableHomotopy.ballClass_of_not_lt
      (by rwa [Canon.StableHomotopy.pushVector_dotProduct]), OnePoint.map_infty]

theorem classFun_base_natural (τ : I) :
    C'.classFun (q := q) τ (Space.base ρ') = F.pointClass (C.classFun τ (Space.base ρ)) := by
  rw [C'.classFun_base, C.classFun_base]
  exact (F.spectrumMap.map_base q).symm

variable {φ : Γ →* Γ'} {f : P → P'} (hf : ∀ γ p, f (γ • p) = φ γ • f p)
  (hspace : ∀ p, C'.toSpace (f p) = UniversalSpace.map F.hom (C.toSpace p))
  (hshift : ∀ p, C'.shift (C'.sgn (f p)) = F.hom (C.shift (C.sgn p)))

include hspace hshift in
/-- The comparison commutes with appended coordinate vectors. -/
theorem classFun_extend {h : N ≤ N'} (hρ : ∀ γ, (ρ' (φ γ)).1 = extendMatrix h (ρ γ).1)
    (he : ∀ i, C'.e (F.coord i) = Fin.castLE h (C.e i)) (τ : I) (z : Space ρ P true N q) :
    C'.classFun τ (Space.extend h hρ hf z) = F.pointClass (C.classFun τ z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine (C'.classFun_mk τ (Disc.extend h f x)).trans ?_
      have hout : ∀ b, b ∉ Set.range (Fin.castLE h) → N ≤ (b : ℕ) := fun b hb =>
        not_lt.1 fun hlt => hb ⟨⟨b, hlt⟩, rfl⟩
      refine (congrArg (Quotient.mk _) (point_natural τ (hspace _) (hshift _)
        (reindexFrame_complete he (fun j a => ?_) (fun j i => ?_) (fun j b hb => ?_)
          fun b hb => transpose_extendFrame_of_le h _ _ (hout b hb))
        (reindex_push he (fun a => rfl) (fun j => ?_) fun b hb => ?_))).trans
        (congrArg F.pointClass (C.classFun_mk τ x)).symm
      · exact congrFun (transpose_extendFrame_castLE h x.1.2.1 j) (Sum.inl a)
      · refine (congrFun (transpose_extendFrame_castLE h x.1.2.1 j) (Sum.inr _)).trans ?_
        simp [extendZero]
      · refine (congrFun (transpose_extendFrame_castLE h x.1.2.1 j) (Sum.inr b)).trans ?_
        simp [extendZero, not_lt.2 (hout b hb)]
      · simp [Disc.extend, extendZero]
      · simp [Disc.extend, extendZero, not_lt.2 (hout b hb)]
    · exact classFun_base_natural τ

end Comparison

namespace Comparison

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {ρ : Γ →* orthogonalGroup (Fin N) ℝ}
  {ρ₁ : Γ' →* orthogonalGroup (Fin N) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin (N + 1)) ℝ}
  [TopologicalSpace P] [TopologicalSpace P']
  [MulAction Γ P] [MulAction Γ' P'] {D : ThomDatum ι} {D' : ThomDatum ι'}
  {φ : Γ →* Γ'} {f : P → P'} (hf : ∀ γ p, f (γ • p) = φ γ • f p)

/-- The comparison commutes with stabilisation. -/
theorem classFun_stab {C : Comparison ρ P D} {C' : Comparison ρ' P' D'} {F : D.Map D'}
    (hspace : ∀ p, C'.toSpace (f p) = UniversalSpace.map F.hom (C.toSpace p))
    (hshift : ∀ p, C'.shift (C'.sgn (f p)) = F.hom (C.shift (C.sgn p)))
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = succDiag (ρ γ))
    (he : ∀ i, C'.e (F.coord i) = (C.e i).succ) (τ : I) (z : Space ρ P true N q) :
    C'.classFun τ (Space.stab hρ hf z) = F.pointClass (C.classFun τ z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine (C'.classFun_mk τ (Disc.stab f x)).trans ?_
      have hout : ∀ b : Fin (N + 1), b ∉ Set.range Fin.succ → b = 0 := fun b hb =>
        by_contra fun h => hb ⟨b.pred h, Fin.succ_pred b h⟩
      refine (congrArg (Quotient.mk _) (point_natural τ (hspace _) (hshift _)
        (reindexFrame_complete he (fun j a => consFrame_inl_succ _ a j)
          (fun j i => consFrame_inr_succ_succ _ i j) (fun j b hb => ?_) (fun b hb => ?_))
        (reindex_push he (fun a => rfl) (fun j => cons_inr_succ x.1.2.2 0 j) fun b hb => ?_))).trans
        (congrArg F.pointClass (C.classFun_mk τ x)).symm
      · obtain rfl := hout b hb
        exact consFrame_inr_zero_succ _ j
      · obtain rfl := hout b hb
        funext k
        rcases k with a | j
        · simp [Disc.stab]
        · induction j using Fin.cases <;> simp [Disc.stab]
      · obtain rfl := hout b hb
        exact cons_inr_zero x.1.2.2 0
    · exact classFun_base_natural τ

/-- The comparison commutes with maps over the universal spaces. -/
theorem classFun_map {C : Comparison ρ P D} {C' : Comparison ρ₁ P' D'} {F : D.Map D'}
    (hspace : ∀ p, C'.toSpace (f p) = UniversalSpace.map F.hom (C.toSpace p))
    (hshift : ∀ p, C'.shift (C'.sgn (f p)) = F.hom (C.shift (C.sgn p)))
    (hρ : ∀ γ, ρ₁ (φ γ) = ρ γ) (he : ∀ i, C'.e (F.coord i) = C.e i) (τ : I)
    (z : Space ρ P true N q) :
    C'.classFun τ (Space.map hρ hf z) = F.pointClass (C.classFun τ z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine (C'.classFun_mk τ (Disc.map f x)).trans ?_
      have hout : ∀ {b : Fin N}, b ∉ Set.range (id : Fin N → Fin N) → False := fun h => h ⟨_, rfl⟩
      exact (congrArg (Quotient.mk _) (point_natural τ (hspace _) (hshift _)
        (reindexFrame_complete (s := id) he (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ hb => (hout hb).elim) fun _ hb => (hout hb).elim)
        (reindex_push (s := id) he (fun _ => rfl) (fun _ => rfl)
          fun _ hb => (hout hb).elim))).trans (congrArg F.pointClass (C.classFun_mk τ x)).symm
    · exact classFun_base_natural τ

/-- A map of the universal spaces over the identity that multiplies the translation by an element
goes to the translation by that element. -/
theorem classFun_translate [D.N.Normal] (C : Comparison ρ P D) {g : P → P}
    (hg : ∀ (γ : Γ) p, g (γ • p) = γ • g p) (a : D.K) (hspace : ∀ p, C.toSpace (g p) = C.toSpace p)
    (hshift : ∀ p, C.shift (C.sgn (g p)) = a * C.shift (C.sgn p)) (τ : I)
    (z : Space ρ P true N q) :
    C.classFun τ (Space.map (φ := MonoidHom.id Γ) (fun _ => rfl) hg z) =
      D.smulClass a (C.classFun τ z) := by
  induction z using Quotient.inductionOn with
  | _ w =>
    rcases w with x | u
    · refine (C.classFun_mk τ (Disc.map g x)).trans
        (Eq.trans (congrArg (Quotient.mk _) ?_) (congrArg (D.smulClass a) (C.classFun_mk τ x)).symm)
      show C.shift (C.sgn (g x.1.1)) • C.plainPoint τ (Disc.map g x) =
        a • C.shift (C.sgn x.1.1) • C.plainPoint τ x
      rw [smul_smul, hshift]
      exact congrArg _ (Subtype.ext (Prod.ext (hspace _) rfl))
    · refine (C.classFun_base τ).trans
        (Eq.trans ?_ (congrArg (D.smulClass a) (C.classFun_base τ)).symm)
      exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)

end Comparison

end StiefelThom

end
