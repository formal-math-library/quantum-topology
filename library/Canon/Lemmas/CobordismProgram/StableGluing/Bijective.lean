import Canon.Lemmas.CobordismProgram.StableGluing.Extension
import Canon.Lemmas.CobordismProgram.StableGluing.Loops

/-!
# Stable lifting characterises the weak equivalences of spectra

A map of spectra lifts stably exactly when it is bijective on all stable homotopy groups.

## Main results

* `CobordismProgram.StableGluing.weakEquivalences_iff_liftsStably`
-/

universe u

open CategoryTheory Set SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.StableGluing

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) {k m : ℕ}

open Classical in
/-- A problem whose boundary is homotopic to the base point is solvable when a loop obtained from
it lifts stably. -/
theorem solvable_of_liftsLoop {h : GenLoop (Fin m) (Y.space k) (Y.base k)}
    (hh : LiftsLoop f k m h) :
    ∀ {γ : (Fin m → I) → X.space k} {H : (Fin m → I) → Y.space k}
      {M : I × (Fin m → I) → X.space k} (L : C(I × (Fin m → I), Y.space k)),
      ContinuousOn M (univ ×ˢ Cube.boundary (Fin m)) →
      (∀ x ∈ Cube.boundary (Fin m), M (0, x) = γ x ∧ M (1, x) = X.base k) →
      (∀ x, L (0, x) = H x ∧ L (1, x) = h x) →
      (∀ s, ∀ x ∈ Cube.boundary (Fin m), L (s, x) = Hom.app f k (M (s, x))) →
      Solvable f (fun _ => univ) k m γ H := by
  induction hh with
  | @suspended k m h _ ih =>
    intro γ H M L hM hM' hL hLM
    refine .suspended (ih (M := suspendHomotopy M)
      ⟨fun p : I × (Fin (m + 1) → I) => Y.structMap k (p.2 0, L (p.1, fun i => p.2 i.succ)),
        (Y.structMap k).continuous.comp (((continuous_apply 0).comp continuous_snd).prodMk
          (L.continuous.comp (continuous_fst.prodMk
            (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))))⟩
      (suspendSet_boundary (m := m) ▸ continuousOn_suspendHomotopy (isClosed_cubeBoundary m) hM)
      (fun y hy => ?_) (fun y => ⟨?_, ?_⟩) fun s y hy => ?_)
    · rw [← suspendSet_boundary] at hy
      rcases hy with h | h | h
      · exact ⟨(suspend_end _ (Or.inl h)).trans (suspend_end _ (Or.inl h)).symm,
          suspend_end _ (Or.inl h)⟩
      · exact ⟨(suspend_end _ (Or.inr h)).trans (suspend_end _ (Or.inr h)).symm,
          suspend_end _ (Or.inr h)⟩
      · exact ⟨congrArg (fun z => X.structMap k (y 0, z)) (hM' _ h).1,
          (congrArg (fun z => X.structMap k (y 0, z)) (hM' _ h).2).trans (X.structMap_base k _)⟩
    · exact congrArg (fun z => Y.structMap k (y 0, z)) (hL _).1
    · exact congrArg (fun z => Y.structMap k (y 0, z)) (hL _).2
    · rw [← suspendSet_boundary] at hy
      rw [show Hom.app f (k + 1) (suspendHomotopy M (s, y)) =
        Y.structMap k (y 0, Hom.app f k (M (s, fun i => y i.succ))) from app_suspend f _ _]
      rcases hy with h | h | h
      · show Y.structMap k (y 0, _) = _
        rw [h, Y.structMap_zero, Y.structMap_zero]
      · show Y.structMap k (y 0, _) = _
        rw [h, Y.structMap_one, Y.structMap_one]
      · exact congrArg (fun z => Y.structMap k (y 0, z)) (hLM s _ h)
  | @lifted k m h q hq =>
    intro γ H M L hM hM' hL hLM
    obtain ⟨J⟩ := hq.symm
    obtain ⟨LX, hLX0, hLX⟩ := exists_cylinder_extension (A := fun x => q x) q.1.continuous
      (B := fun p => M (unitInterval.symm p.1, p.2))
      (hM.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd).continuousOn fun p hp => ⟨trivial, hp.2⟩)
      (fun x hx => by
        show M (unitInterval.symm 0, x) = q x
        rw [unitInterval.symm_zero, (hM' x hx).2]
        exact (q.2 x hx).symm)
    let G : C(Fin m → I, X.space k) := LX.comp ⟨fun x => (1, x), by fun_prop⟩
    have hG : ∀ x ∈ Cube.boundary (Fin m), G x = γ x := fun x hx => by
      show LX (1, x) = _
      rw [hLX 1 x hx, unitInterval.symm_one, (hM' x hx).1]
    let H0 : C(Fin m → I, Y.space k) := L.comp ⟨fun x => (0, x), by fun_prop⟩
    let F1 : H0.Homotopy h.1 :=
      ⟨L, fun _ => rfl, fun x => (hL x).2⟩
    let F3 : (Hom.mapLoop f k q).1.Homotopy ((Hom.app f k).comp G) :=
      ⟨(Hom.app f k).comp LX, fun x => congrArg (Hom.app f k) (hLX0 x), fun _ => rfl⟩
    let Φ : H0.Homotopy ((Hom.app f k).comp G) := F1.trans (J.toHomotopy.trans F3)
    let τ : I → I := fun s =>
      projIcc 0 1 zero_le_one (min 1 (min (2 * (s : ℝ)) (4 - 4 * (s : ℝ))))
    have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
    have hτe : ∀ s : I, (s : ℝ) = 0 ∨ (s : ℝ) = 1 → τ s = 0 := fun s hs => by
      rcases hs with hs | hs <;> simp [τ, hs]
    have hside : ∀ s, ∀ x ∈ Cube.boundary (Fin m),
        Φ (s, x) = Hom.app f k (M (τ s, x)) := by
      intro s x hx
      show (F1.trans (J.toHomotopy.trans F3)) (s, x) = _
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with h1
      · show L (_, x) = _
        rw [hLM _ x hx]
        congr 3
        refine Subtype.ext ?_
        show (2 : ℝ) * s = _
        simp only [τ]
        rw [show min 1 (min (2 * (s : ℝ)) (4 - 4 * (s : ℝ))) = 2 * (s : ℝ) by
          rw [min_eq_left (by linarith : 2 * (s : ℝ) ≤ 4 - 4 * s), min_eq_right (by linarith)]]
        rw [Set.projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]
      · rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs with h2
        · refine (J.eq_fst _ hx).trans ?_
          rw [show τ s = 1 from Subtype.ext ?_, (hM' x hx).2, Hom.app_base]
          · exact h.2 x hx
          · simp only [τ]
            rw [min_eq_left (le_min (by linarith) (by simp only at h2; linarith)),
              Set.projIcc_right]
            rfl
        · show Hom.app f k (LX (_, x)) = _
          rw [hLX _ x hx]
          congr 3
          refine Subtype.ext ?_
          simp only [τ, unitInterval.coe_symm_eq]
          have h2' : (1 : ℝ) / 2 < 2 * (s : ℝ) - 1 := not_le.1 h2
          rw [min_eq_right (min_le_of_right_le (by linarith)), min_eq_right (by linarith [s.2.2]),
            Set.projIcc_of_mem _ ⟨by linarith [s.2.2], by linarith⟩]
          show 1 - (2 * (2 * (s : ℝ) - 1) - 1) = 4 - 4 * (s : ℝ)
          ring
    let B : I × (Fin (m + 1) → I) → Y.space k := fun p =>
      if p.2 0 = 0 then H0 (fun i => p.2 i.succ)
      else if p.2 0 = 1 then Hom.app f k (G fun i => p.2 i.succ)
      else Hom.app f k (M (⟨(1 - (p.1 : ℝ)) * (τ (p.2 0) : ℝ),
        unitInterval.mul_mem (Icc.mem_iff_one_sub_mem.1 p.1.2) (τ (p.2 0)).2⟩,
          fun i => p.2 i.succ))
    have hBs : ∀ (u : I) (y : Fin (m + 1) → I), (fun i => y i.succ) ∈ Cube.boundary (Fin m) →
        B (u, y) = Hom.app f k (M (⟨(1 - (u : ℝ)) * (τ (y 0) : ℝ),
          unitInterval.mul_mem (Icc.mem_iff_one_sub_mem.1 u.2) (τ (y 0)).2⟩,
            fun i => y i.succ)) := by
      intro u y hy
      have h00 : ∀ (a : I), τ a = 0 → (⟨(1 - (u : ℝ)) * (τ a : ℝ),
          unitInterval.mul_mem (Icc.mem_iff_one_sub_mem.1 u.2) (τ a).2⟩ : I) = 0 :=
        fun a ha => Subtype.ext (by simp [ha])
      simp only [B]
      split_ifs with h0 h1
      · rw [h00 _ (hτe _ (Or.inl (by simp [h0]))), ← hLM 0 _ hy]
        rfl
      · rw [h00 _ (hτe _ (Or.inr (by simp [h1]))), (hM' _ hy).1, hG _ hy]
      · rfl
    have hBc : ContinuousOn B (univ ×ˢ Cube.boundary (Fin (m + 1))) := by
      have c0 : Continuous fun p : I × (Fin (m + 1) → I) => p.2 0 := by fun_prop
      have ct : Continuous fun (p : I × (Fin (m + 1) → I)) (i : Fin m) => p.2 i.succ := by fun_prop
      refine ContinuousOn.mono (ContinuousOn.union_of_isClosed
        ((H0.continuous.comp ct).continuousOn.congr fun p hp => if_pos hp)
        (ContinuousOn.union_of_isClosed
          (((Hom.app f k).continuous.comp (G.continuous.comp ct)).continuousOn.congr
            fun p (hp : p.2 0 = 1) => by
              show B p = _
              simp only [B]
              rw [if_neg (by rw [hp]; exact one_ne_zero), if_pos hp]
              rfl)
          (((Hom.app f k).continuous.comp_continuousOn (hM.comp
            ((Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp
              continuous_fst)).mul (continuous_subtype_val.comp (hτ.comp c0))) _).prodMk
                ct).continuousOn fun p hp => ⟨trivial, hp⟩)).congr fun p hp => hBs p.1 p.2 hp)
          (isClosed_eq c0 continuous_const) ((isClosed_cubeBoundary m).preimage ct))
        (isClosed_eq c0 continuous_const)
        ((isClosed_eq c0 continuous_const).union ((isClosed_cubeBoundary m).preimage ct))) ?_
      intro p hp
      have h' : p.2 ∈ suspendSet (Cube.boundary (Fin m)) := by
        rw [suspendSet_boundary]; exact hp.2
      exact h'
    obtain ⟨Big, hBig0, hBig⟩ := exists_cylinder_extension
      (A := fun y : Fin (m + 1) → I => Φ (y 0, fun i => y i.succ))
      (Φ.continuous.comp (by fun_prop)) hBc (fun y hy => by
        show B (0, y) = Φ (y 0, fun i => y i.succ)
        rw [← suspendSet_boundary] at hy
        by_cases h0 : y 0 = 0
        · simp only [B]; rw [if_pos h0, h0, Φ.apply_zero]
        · by_cases h1 : y 0 = 1
          · simp only [B]; rw [if_neg h0, if_pos h1, h1, Φ.apply_one]
            rfl
          · have ht := (hy.resolve_left h0).resolve_left h1
            rw [hBs 0 y ht, hside _ _ ht]
            congr 3
            exact Subtype.ext (by simp))
    have hcons : ∀ (s : I) (x : Fin m → I),
        (fun i : Fin m => (Fin.cons s x : Fin (m + 1) → I) i.succ) = x := fun s x => by
      funext i; simp
    refine .solved ⟨⟨G, fun p => Big (1, Fin.cons p.1 p.2), G.continuous,
      Big.continuous.comp (continuous_const.prodMk (continuous_pi (Fin.cases
        (by simp only [Fin.cons_zero]; exact continuous_fst) fun i => by
          simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_snd))),
      fun x => ?_, fun x => ?_, hG, fun s x hx => ?_, fun _ => trivial⟩⟩
    · rw [hBig 1 _ ⟨0, Or.inl (by simp)⟩]
      simp only [B, Fin.cons_zero, ↓reduceIte, hcons]
      exact (hL x).1
    · rw [hBig 1 _ ⟨0, Or.inr (by simp)⟩]
      simp only [B, Fin.cons_zero, hcons, (one_ne_zero : (1 : I) ≠ 0), ↓reduceIte]
    · obtain ⟨i, hi⟩ := hx
      rw [hBig 1 _ ⟨i.succ, by simpa using hi⟩, hBs 1 _ ⟨i, by simpa using hi⟩, hcons,
        ← (hL x).1, hLM 0 x ⟨i, hi⟩]
      congr 3
      exact Subtype.ext (by simp)

/-- A problem whose lift is the base point on `F` and comes from a stably null loop on `S` is
solvable. -/
theorem solvable_of_nullStably (hf : weakEquivalences f)
    {q : GenLoop (Fin m) (X.space k) (X.base k)} (hq : NullStably k m q) :
    ∀ {γ : (Fin (m + 1) → I) → X.space k} {H : (Fin (m + 1) → I) → Y.space k}
      {F S : Set (Fin (m + 1) → I)} (P : C(Fin (m + 1) → I, Fin m → I)),
      IsClosed F → IsClosed S → Continuous H →
      Cube.boundary (Fin (m + 1)) ⊆ F ∪ S →
      (∀ y ∈ Cube.boundary (Fin (m + 1)), y ∈ F → γ y = X.base k) →
      (∀ y ∈ Cube.boundary (Fin (m + 1)), y ∈ S → γ y = q (P y) ∧
        (y ∈ F → P y ∈ Cube.boundary (Fin m))) →
      (∀ y ∈ Cube.boundary (Fin (m + 1)), Hom.app f k (γ y) = H y) →
      Solvable f (fun _ => univ) k (m + 1) γ H := by
  induction hq with
  | @suspended k m q _ ih =>
    intro γ H F S P hFc hSc hH hsub hF hS hfac
    have ct : Continuous fun (y : Fin (m + 2) → I) (i : Fin (m + 1)) => y i.succ := by fun_prop
    refine .suspended (ih (F := suspendSet F) (S := (fun y i => y i.succ) ⁻¹' S)
      ⟨fun y => Fin.cons (α := fun _ => I) (y 0) (P fun i => y i.succ), continuous_pi (Fin.cases
        (by simp only [Fin.cons_zero]; exact continuous_apply 0) fun i => by
          simp only [Fin.cons_succ]; exact (continuous_apply i).comp (P.continuous.comp ct))⟩
      (isClosed_suspendSet hFc) (hSc.preimage ct)
      ((Y.structMap k).continuous.comp ((continuous_apply 0).prodMk (hH.comp ct))) ?_ ?_ ?_ ?_)
    · rw [← suspendSet_boundary]
      rintro y (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact (hsub h).imp (fun h => Or.inr (Or.inr h)) id
    · rintro y hy (h | h | h)
      · exact suspend_end _ (Or.inl h)
      · exact suspend_end _ (Or.inr h)
      · rw [← suspendSet_boundary] at hy
        rcases hy with h' | h' | h'
        · exact suspend_end _ (Or.inl h')
        · exact suspend_end _ (Or.inr h')
        · exact (congrArg (fun z => X.structMap k (y 0, z)) (hF _ h' h)).trans
            (X.structMap_base k _)
    · intro y hy hyS
      rw [← suspendSet_boundary] at hy
      constructor
      · show X.structMap k (y 0, γ fun i => y i.succ) = X.structMap k _
        simp only [ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ]
        rcases hy with h | h | h
        · simp only [h, X.structMap_zero]
        · simp only [h, X.structMap_one]
        · rw [(hS _ h hyS).1]
      · intro hyF
        rw [← suspendSet_boundary]
        simp only [suspendSet, mem_ofPred_eq, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ]
        rcases hy with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases hyF with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ((hS _ h hyS).2 h'))
    · intro y hy
      rw [app_suspend]
      rw [← suspendSet_boundary] at hy
      rcases hy with h | h | h
      · exact (suspend_end _ (Or.inl h)).trans (suspend_end _ (Or.inl h)).symm
      · exact (suspend_end _ (Or.inr h)).trans (suspend_end _ (Or.inr h)).symm
      · exact congrArg (fun z => Y.structMap k (y 0, z)) (hfac _ h)
  | @null k m q hq =>
    intro γ H F S P hFc hSc hH hsub hF hS hfac
    obtain ⟨N⟩ := hq
    classical
    let M : I × (Fin (m + 1) → I) → X.space k := fun p =>
      if p.2 ∈ F then X.base k else N (p.1, P p.2)
    have hMS : ∀ p : I × (Fin (m + 1) → I), p.2 ∈ Cube.boundary (Fin (m + 1)) → p.2 ∈ S →
        M p = N (p.1, P p.2) := fun p hp hpS => by
      by_cases h : p.2 ∈ F
      · exact (if_pos h).trans ((N.eq_fst p.1 ((hS _ hp hpS).2 h)).trans
          (q.2 _ ((hS _ hp hpS).2 h))).symm
      · exact if_neg h
    have hM : ContinuousOn M (univ ×ˢ Cube.boundary (Fin (m + 1))) := by
      have hb : IsClosed (Prod.snd ⁻¹' Cube.boundary (Fin (m + 1)) :
          Set (I × (Fin (m + 1) → I))) := (isClosed_cubeBoundary _).preimage continuous_snd
      refine ContinuousOn.mono (s := (Prod.snd ⁻¹' F) ∪
        (Prod.snd ⁻¹' S ∩ Prod.snd ⁻¹' Cube.boundary (Fin (m + 1))))
        (ContinuousOn.union_of_isClosed (continuousOn_const.congr fun p hp => if_pos hp)
          ((N.continuous.comp (continuous_fst.prodMk (P.continuous.comp
            continuous_snd))).continuousOn.congr fun p hp => hMS p hp.2 hp.1)
          (hFc.preimage continuous_snd) ((hSc.preimage continuous_snd).inter hb)) ?_
      exact fun p hp => (hsub hp.2).imp id fun h => ⟨h, hp.2⟩
    have hM' : ∀ y ∈ Cube.boundary (Fin (m + 1)), M (0, y) = γ y ∧ M (1, y) = X.base k := by
      intro y hy
      by_cases h : y ∈ F
      · exact ⟨(if_pos h).trans (hF y hy h).symm, if_pos h⟩
      · refine ⟨(if_neg h).trans ((N.apply_zero _).trans ?_), (if_neg h).trans (N.apply_one _)⟩
        exact (hS y hy ((hsub hy).resolve_left h)).1.symm
    obtain ⟨L, hL0, hL⟩ := exists_cylinder_extension hH
      ((Hom.app f k).continuous.comp_continuousOn hM)
      (fun y hy => (congrArg (Hom.app f k) (hM' y hy).1).trans (hfac y hy))
    let h : GenLoop (Fin (m + 1)) (Y.space k) (Y.base k) :=
      ⟨L.comp ⟨fun x => (1, x), by fun_prop⟩, fun y hy => (hL 1 y hy).trans
        ((congrArg (Hom.app f k) (hM' y hy).2).trans (f.app_base k))⟩
    exact solvable_of_liftsLoop f (liftsLoop_of_weakEquivalence f hf k (m + 1) h) L hM hM'
      (fun x => ⟨hL0 x, rfl⟩) hL

/-- Weak equivalences of spectra lift stably. -/
theorem liftsStably_of_weakEquivalence (hf : weakEquivalences f) :
    LiftsStably f fun _ => univ := by
  intro k m γ H hγ hH _ hfac
  refine .suspended ?_
  have hγ' : ContinuousOn (suspend γ) (Cube.boundary (Fin (m + 1))) :=
    suspendSet_boundary (m := m) ▸ continuousOn_suspend (isClosed_cubeBoundary m) hγ
  have hH' : Continuous (suspend H) := (Y.structMap k).continuous.comp
    ((continuous_apply 0).prodMk (hH.comp (continuous_pi fun i => continuous_apply i.succ)))
  have hfac' : ∀ y ∈ Cube.boundary (Fin (m + 1)),
      Hom.app f (k + 1) (suspend γ y) = suspend H y := fun y hy => by
    rw [app_suspend]
    rw [← suspendSet_boundary] at hy
    rcases hy with h | h | h
    · exact (suspend_end _ (Or.inl h)).trans (suspend_end _ (Or.inl h)).symm
    · exact (suspend_end _ (Or.inr h)).trans (suspend_end _ (Or.inr h)).symm
    · exact congrArg (fun z => Y.structMap k (y 0, z)) (hfac _ h)
  obtain ⟨P, Q, hQ, hQ0, hPQ⟩ := exists_face_projection m
  let q : GenLoop (Fin m) (X.space (k + 1)) (X.base (k + 1)) :=
    ⟨⟨fun x => suspend γ (Q x), hγ'.comp_continuous Q.continuous hQ⟩,
      fun x hx => suspend_end γ (Or.inl (hQ0 x hx))⟩
  have hq : GenLoop.Homotopic (Hom.mapLoop f (k + 1) q) GenLoop.const := by
    let seg : I × (Fin m → I) → Fin (m + 1) → I := fun p =>
      Fin.cons (α := fun _ => I) ⟨(1 - (p.1 : ℝ)) * (Q p.2 0 : ℝ),
        unitInterval.mul_mem (Icc.mem_iff_one_sub_mem.1 p.1.2) (Q p.2 0).2⟩
        fun i => projIcc 0 1 zero_le_one
          ((1 - (p.1 : ℝ)) * (Q p.2 i.succ : ℝ) + (p.1 : ℝ) * (p.2 i : ℝ))
    have hseg : Continuous seg := continuous_pi (Fin.cases
      (by simp only [seg, Fin.cons_zero]; exact Continuous.subtype_mk (by fun_prop) _)
      fun i => by simp only [seg, Fin.cons_succ]; exact continuous_projIcc.comp (by fun_prop))
    exact ⟨{
      toFun := fun p => suspend H (seg p)
      continuous_toFun := hH'.comp hseg
      map_zero_left := fun x => by
        have : seg (0, x) = Q x := funext (Fin.cases (by simp [seg]) fun i => by simp [seg])
        rw [this]
        exact (hfac' _ (hQ x)).symm
      map_one_left := fun x => suspend_end H (Or.inl (Subtype.ext (by simp [seg])))
      prop' := fun s x hx => by
        have h0 : seg (s, x) 0 = 0 := Subtype.ext (by simp [seg, hQ0 x hx])
        show suspend H (seg (s, x)) = Hom.app f (k + 1) (suspend γ (Q x))
        rw [app_suspend, suspend_end H (Or.inl h0), suspend_end _ (Or.inl (hQ0 x hx))] }⟩
  refine solvable_of_nullStably f hf (nullStably_of_weakEquivalence f hf _ _ q hq)
    (F := {y | y 0 = 0}) (S := {y | y 0 = 1} ∪ (fun y i => y i.succ) ⁻¹' Cube.boundary (Fin m)) P
    (isClosed_eq (continuous_apply 0) continuous_const)
    ((isClosed_eq (continuous_apply 0) continuous_const).union
      ((isClosed_cubeBoundary m).preimage (continuous_pi fun i => continuous_apply i.succ)))
    hH' ?_ (fun y _ h => suspend_end γ (Or.inl h)) (fun y _ h => ?_) hfac'
  · rw [← suspendSet_boundary]
    exact fun y hy => hy
  · obtain ⟨h1, h2⟩ := hPQ y h
    exact ⟨by show suspend γ y = suspend γ (Q (P y)); rw [h1], h2⟩

/-- A solvable problem with based boundary gives an element of the stable group with the given
image. -/
theorem exists_of_solvable (n : ℤ) {W : ∀ k, Set (Y.space k)} {γ : (Fin m → I) → X.space k}
    {H : (Fin m → I) → Y.space k} (h : Solvable f W k m γ H) :
    ∀ j, k = (-n).toNat + 2 + j → m = n.toNat + 2 + j →
      ∀ p : GenLoop (Fin m) (Y.space k) (Y.base k), (∀ x, H x = p x) →
        (∀ x ∈ Cube.boundary (Fin m), γ x = X.base k) →
          ∃ (i : ℕ) (q : GenLoop (Fin (n.toNat + 2 + i)) (X.space ((-n).toNat + 2 + i))
            (X.base ((-n).toNat + 2 + i))),
            ∀ (_ : k = (-n).toNat + 2 + j) (p' : GenLoop (Fin (n.toNat + 2 + j))
              (Y.space ((-n).toNat + 2 + j)) (Y.base ((-n).toNat + 2 + j))), HEq p p' →
              Hom.homotopyGroupMap f n (X.homotopyGroupOf n i ⟦q⟧) =
                Y.homotopyGroupOf n j ⟦p'⟧ := by
  induction h with
  | @solved k m γ H S =>
    intro j hk hm p hp hγ
    subst hk hm
    obtain ⟨S⟩ := S
    let q : GenLoop (Fin (n.toNat + 2 + j)) (X.space ((-n).toNat + 2 + j))
        (X.base ((-n).toNat + 2 + j)) :=
      ⟨⟨S.lift, S.continuous_lift⟩, fun x hx => (S.lift_boundary x hx).trans (hγ x hx)⟩
    refine ⟨j, q, fun _ p' hp' => ?_⟩
    obtain rfl := eq_of_heq hp'
    refine (Hom.homotopyGroupMap_of f n j _).trans (congrArg (Y.homotopyGroupOf n j)
      (Quotient.sound (?_ : GenLoop.Homotopic (Hom.mapLoop f _ q) p)))
    exact Nonempty.intro (ContinuousMap.HomotopyRel.symm
      { toFun := S.homotopy
        continuous_toFun := S.continuous_homotopy
        map_zero_left := fun x => (S.homotopy_zero x).trans (hp x)
        map_one_left := fun x => S.homotopy_one x
        prop' := fun s x hx => (S.homotopy_boundary s x hx).trans (hp x) })
  | @suspended k m γ H _ ih =>
    intro j hk hm p hp hγ
    subst hk hm
    obtain ⟨i, q, hq⟩ := ih (j + 1) rfl rfl (Y.suspendLoop _ _ p)
      (fun x => congrArg (fun z => Y.structMap _ (x 0, z)) (hp _))
      (fun x hx => by
        rw [← suspendSet_boundary] at hx
        rcases hx with h | h | h
        · exact suspend_end _ (Or.inl h)
        · exact suspend_end _ (Or.inr h)
        · exact (congrArg (fun z => X.structMap _ (x 0, z)) (hγ _ h)).trans
            (X.structMap_base _ _))
    refine ⟨i, q, fun _ p' hp' => ?_⟩
    obtain rfl := eq_of_heq hp'
    refine (hq rfl _ HEq.rfl).trans ?_
    exact (congrArg (Y.homotopyGroupOf n (j + 1)) (bonding_succ_mk Y _ _ j p)).symm.trans
      (Y.homotopyGroupOf_bonding n (Nat.le_succ j) _)

/-- A solvable problem from a null homotopy of the image of a loop kills the class of the loop. -/
theorem eq_one_of_solvable (n : ℤ) {W : ∀ k, Set (Y.space k)} {γ : (Fin m → I) → X.space k}
    {H : (Fin m → I) → Y.space k} (h : Solvable f W k m γ H) :
    ∀ j, k = (-n).toNat + 2 + j → m = n.toNat + 2 + j + 1 →
      ∀ p' : GenLoop (Fin (n.toNat + 2 + j)) (X.space ((-n).toNat + 2 + j))
        (X.base ((-n).toNat + 2 + j)),
      (∀ (γ' : (Fin (n.toNat + 2 + j + 1) → I) → X.space ((-n).toNat + 2 + j)), HEq γ γ' →
        ∀ y ∈ Cube.boundary (Fin (n.toNat + 2 + j + 1)),
          (y (Fin.last _) = 0 → γ' y = p' (Fin.init y)) ∧
            (y (Fin.last _) ≠ 0 → γ' y = X.base _)) →
        X.homotopyGroupOf n j ⟦p'⟧ = 1 := by
  induction h with
  | @solved k m γ H S =>
    intro j hk hm p hγ
    subst hk hm
    obtain ⟨S⟩ := S
    have hγ' := hγ γ HEq.rfl
    refine (congrArg (X.homotopyGroupOf n j) (Quotient.sound
      (?_ : GenLoop.Homotopic p GenLoop.const))).trans (map_one _)
    have hc : Continuous fun q : I × (Fin (n.toNat + 2 + j) → I) =>
        (Fin.snoc q.2 q.1 : Fin (n.toNat + 2 + j + 1) → I) :=
      Continuous.finSnoc (A := fun _ => I) continuous_snd continuous_fst
    exact ⟨{
      toFun := fun q => S.lift (Fin.snoc q.2 q.1)
      continuous_toFun := S.continuous_lift.comp hc
      map_zero_left := fun x => by
        rw [S.lift_boundary _ ⟨Fin.last _, Or.inl (by simp)⟩,
          (hγ' _ ⟨Fin.last _, Or.inl (by simp)⟩).1 (by simp), Fin.init_snoc]
        rfl
      map_one_left := fun x => by
        rw [S.lift_boundary _ ⟨Fin.last _, Or.inr (by simp)⟩,
          (hγ' _ ⟨Fin.last _, Or.inr (by simp)⟩).2 (by simp)]
        rfl
      prop' := fun s x ⟨i, hi⟩ => by
        have hy : (Fin.snoc x s : Fin _ → I) ∈ Cube.boundary (Fin (n.toNat + 2 + j + 1)) :=
          ⟨i.castSucc, by simpa using hi⟩
        show S.lift (Fin.snoc x s) = p x
        rw [S.lift_boundary _ hy, show p x = X.base _ from p.2 x ⟨i, hi⟩]
        by_cases hs : s = 0
        · rw [(hγ' _ hy).1 (by simpa using hs), Fin.init_snoc]
          exact p.2 x ⟨i, hi⟩
        · exact (hγ' _ hy).2 (by simpa using hs) }⟩
  | @suspended k m γ H _ ih =>
    intro j hk hm p hγ
    subst hk hm
    refine (X.homotopyGroupOf_bonding n (Nat.le_succ j) _).symm.trans
      ((congrArg (X.homotopyGroupOf n (j + 1)) (bonding_succ_mk X _ _ j p)).trans
        (ih (j + 1) rfl rfl (X.suspendLoop _ _ p) ?_))
    intro γ' hγ'' y hy
    obtain rfl := eq_of_heq hγ''
    have hlast : (fun i : Fin (n.toNat + 2 + j + 1) => y i.succ) (Fin.last _) = y (Fin.last _) :=
      congrArg y (Fin.succ_last _)
    have hinit : (fun i : Fin (n.toNat + 2 + j) => Fin.init y i.succ) =
        Fin.init (fun i => y i.succ) := funext fun i => congrArg y (Fin.succ_castSucc i).symm
    rw [← suspendSet_boundary] at hy
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · show X.structMap _ (y 0, γ fun i => y i.succ) =
        X.structMap _ (Fin.init y 0, p fun i => Fin.init y i.succ)
      rw [show Fin.init y 0 = y 0 from rfl, hinit]
      rcases hy with h | h | h
      · rw [h, X.structMap_zero, X.structMap_zero]
      · rw [h, X.structMap_one, X.structMap_one]
      · exact congrArg (fun z => X.structMap _ (y 0, z)) ((hγ γ HEq.rfl _ h).1 (hlast.trans h0))
    · rcases hy with h | h | h
      · exact suspend_end _ (Or.inl h)
      · exact suspend_end _ (Or.inr h)
      · show X.structMap _ (y 0, γ fun i => y i.succ) = _
        exact (congrArg (fun z => X.structMap _ (y 0, z))
          ((hγ γ HEq.rfl _ h).2 fun h' => h0 (hlast.symm.trans h'))).trans (X.structMap_base _ _)

open Classical in
/-- **Stable lifting characterises weak equivalences.** A map of spectra is bijective on every
stable homotopy group exactly when it lifts stably. -/
theorem weakEquivalences_iff_liftsStably :
    weakEquivalences f ↔ LiftsStably f fun _ => univ := by
  refine ⟨liftsStably_of_weakEquivalence f, fun hf n => ⟨?_, fun y => ?_⟩⟩
  · refine (injective_iff_map_eq_one _).2 fun x hx => ?_
    obtain ⟨i, x, rfl⟩ := X.homotopyGroupOf_surjective n x
    rw [Hom.homotopyGroupMap_of] at hx
    obtain ⟨l, hl, hl'⟩ := (Y.homotopyGroupOf_eq_one_iff n _ _).1 hx
    rw [← Hom.mapHomotopyGroup_bonding] at hl'
    rw [← X.homotopyGroupOf_bonding n hl]
    revert hl'
    induction X.bonding _ _ i l hl x using Quotient.inductionOn with
    | _ p =>
      intro hl'
      obtain ⟨N⟩ := (Quotient.exact hl' : GenLoop.Homotopic (Hom.mapLoop f _ p) GenLoop.const)
      let γ : (Fin (n.toNat + 2 + l + 1) → I) → X.space ((-n).toNat + 2 + l) := fun y =>
        if y (Fin.last _) = 0 then p (Fin.init y) else X.base _
      refine eq_one_of_solvable f n (hf _ _ γ (fun y => N (y (Fin.last _), Fin.init y)) ?_ ?_
        (fun _ => trivial) ?_) l rfl rfl p fun γ' hγ' y _ => ?_
      · have hsides : IsClosed {y : Fin (n.toNat + 2 + l + 1) → I |
            y (Fin.last _) = 1 ∨ Fin.init y ∈ Cube.boundary (Fin (n.toNat + 2 + l))} :=
          (isClosed_eq (continuous_apply _) continuous_const).union
            ((isClosed_cubeBoundary _).preimage
              (continuous_pi fun i => continuous_apply i.castSucc))
        refine ContinuousOn.mono (ContinuousOn.union_of_isClosed
          ((p.1.continuous.comp (continuous_pi fun i => continuous_apply
            i.castSucc)).continuousOn.congr
            fun y hy => if_pos hy)
          ((continuousOn_const (c := X.base _)).congr fun y hy => ?_ :
            ContinuousOn γ {y : Fin (n.toNat + 2 + l + 1) → I |
              y (Fin.last _) = 1 ∨ Fin.init y ∈ Cube.boundary (Fin (n.toNat + 2 + l))})
          (isClosed_eq (continuous_apply _) continuous_const) hsides) ?_
        · by_cases h : y (Fin.last _) = 0
          · exact (if_pos h).trans (p.2 _ (hy.resolve_left (by rw [h]; exact zero_ne_one)))
          · exact if_neg h
        · rintro y ⟨i, hi⟩
          induction i using Fin.lastCases with
          | last => exact hi.imp id Or.inl
          | cast i => exact Or.inr (Or.inr ⟨i, hi⟩)
      · exact N.continuous.comp ((continuous_apply _).prodMk
          (continuous_pi fun i => continuous_apply i.castSucc))
      · intro y hy
        show Hom.app f _ (γ y) = N (y (Fin.last _), Fin.init y)
        by_cases h : y (Fin.last _) = 0
        · rw [show γ y = p (Fin.init y) from if_pos h, h, N.apply_zero]
          rfl
        · rw [show γ y = X.base _ from if_neg h, Hom.app_base]
          obtain ⟨i, hi⟩ := hy
          induction i using Fin.lastCases with
          | last => rw [hi.resolve_left h, N.apply_one]; rfl
          | cast i =>
            rw [N.eq_fst _ ⟨i, hi⟩]
            exact ((Hom.mapLoop f _ p).2 _ ⟨i, hi⟩).symm
      · obtain rfl := eq_of_heq hγ'
        exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  · obtain ⟨j, y, rfl⟩ := Y.homotopyGroupOf_surjective n y
    induction y using Quotient.inductionOn with
    | _ p =>
      obtain ⟨i, q, hq⟩ := exists_of_solvable f n (hf _ _ (fun _ => X.base _) (fun x => p x)
        continuousOn_const p.1.continuous (fun _ => trivial)
        (fun x hx => (f.app_base _).trans (p.2 x hx).symm)) j rfl rfl p
          (fun _ => rfl) fun _ _ => rfl
      exact ⟨_, hq rfl p HEq.rfl⟩

end CobordismProgram.StableGluing
