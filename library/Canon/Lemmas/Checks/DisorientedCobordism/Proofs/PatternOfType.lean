/-
A pattern for every type of disoriented surfaces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Pattern
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.OpenClosedTFT.Marked.Proofs.FreeCollars
import Canon.Lemmas.OpenClosedTFT.Marked.Realisation

/-!
# Patterns of types

The regions of a type of disoriented surfaces, with their circles, seam sides and intervals, are the
datum of an open-closed surface, and a marked surface with this datum is a pattern.

## Main result

* `ClarkMorrisonWalker.exists_pattern`: every type has a pattern.
-/

open Set Function Sum OpenClosedTFT Manifold ClarkMorrisonWalker.SmoothCobordism.Cut
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

section OtherEnd

/-- The side of a mark at the other end of the interval of an end that begins or ends there. -/
def otherEnd : EndMark S T × Bool → EndMark S T × Bool
  | (inl (inl x), b) => (inl (inr (S.interval (x, b)).1), (S.interval (x, b)).2)
  | (inl (inr t), b) => (inl (inl (S.interval.symm (t, b)).1), (S.interval.symm (t, b)).2)
  | (inr (inl x), b) => (inr (inr (T.interval (x, b)).1), (T.interval (x, b)).2)
  | (inr (inr t), b) => (inr (inl (T.interval.symm (t, b)).1), (T.interval.symm (t, b)).2)

theorem otherEnd_otherEnd (k : EndMark S T × Bool) : otherEnd (otherEnd k) = k := by
  rcases k with ⟨(x | t) | (x | t), b⟩ <;> simp [otherEnd]

theorem isEntry_otherEnd (k : EndMark S T × Bool) :
    (otherEnd k).1.isEntry = !k.1.isEntry := by
  rcases k with ⟨(x | t) | (x | t), b⟩ <;> rfl

theorem otherEnd_start (i : EndInterval S T) : otherEnd i.start = i.finish := by
  rcases i with x | x <;> rfl

theorem otherEnd_finish (i : EndInterval S T) : otherEnd i.finish = i.start := by
  rw [← otherEnd_start, otherEnd_otherEnd]

/-- The exit at which the boundary of the regions leaves the ends along an interval, against the
orientation. -/
def EndInterval.exit (i : EndInterval S T) : EndMark S T × Bool :=
  if i.isRight then i.finish else i.start

theorem EndInterval.isEntry_exit (i : EndInterval S T) : i.exit.1.isEntry = false := by
  rcases i with x | x <;> rfl

theorem EndInterval.exit_injective : Injective (EndInterval.exit (S := S) (T := T)) := by
  rintro (⟨x, b⟩ | x) (⟨x', b'⟩ | x') h
  · cases h
    rfl
  · cases h
  · cases h
  · have h2 := congrArg Prod.snd h
    exact congrArg inr (T.interval.injective
      (Prod.ext (inr_injective (inr_injective (congrArg Prod.fst h))) h2))

theorem EndInterval.exists_exit_eq {k : EndMark S T × Bool} (h : k.1.isEntry = false) :
    ∃ i : EndInterval S T, i.exit = k := by
  rcases k with ⟨(x | t) | (x | t), b⟩
  · exact ⟨inl (x, b), rfl⟩
  · cases h
  · cases h
  · refine ⟨inr (T.interval.symm (t, b)), ?_⟩
    show (inr (inr (T.interval (T.interval.symm (t, b))).1), (T.interval _).2) = _
    rw [T.interval.apply_symm_apply]

variable {Arc : Type} (E : Arc × Bool ≃ EndMark S T) (hE : ∀ k, (E k).isEntry = k.2)

include hE in
theorem apply_symm_fst (m : EndMark S T) : E ((E.symm m).1, m.isEntry) = m := by
  obtain ⟨k, rfl⟩ := E.surjective m
  rw [E.symm_apply_apply, hE]

/-- The successor of the side of a seam arc: the side at which the interval of an end arrives which
leaves from its exit. -/
def succOf : Equiv.Perm (Arc × Bool) where
  toFun a := ((E.symm (otherEnd (E (a.1, false), a.2)).1).1, (otherEnd (E (a.1, false), a.2)).2)
  invFun a := ((E.symm (otherEnd (E (a.1, true), a.2)).1).1, (otherEnd (E (a.1, true), a.2)).2)
  left_inv a := by
    have h := apply_symm_fst E hE (otherEnd (E (a.1, false), a.2)).1
    rw [isEntry_otherEnd, hE] at h
    simp only [Bool.not_false] at h
    simp only [h, Prod.mk.eta, otherEnd_otherEnd, E.symm_apply_apply]
  right_inv a := by
    have h := apply_symm_fst E hE (otherEnd (E (a.1, true), a.2)).1
    rw [isEntry_otherEnd, hE] at h
    simp only [Bool.not_true] at h
    simp only [h, Prod.mk.eta, otherEnd_otherEnd, E.symm_apply_apply]

theorem succOf_apply {k : EndMark S T × Bool} (h : k.1.isEntry = false) :
    succOf E hE ((E.symm k.1).1, k.2) = ((E.symm (otherEnd k).1).1, (otherEnd k).2) := by
  have h1 := apply_symm_fst E hE k.1
  rw [h] at h1
  show ((E.symm (otherEnd (E ((E.symm k.1).1, false), k.2)).1).1, (otherEnd (E _, k.2)).2) = _
  rw [h1]

end OtherEnd

/-- The marks of the seams with ends, by the seams. -/
theorem bijective_seamOf (Y : DisorientedSurface S T) :
    Bijective fun m : EndMark S T =>
      ((⟨Y.seamOf m, m, rfl⟩, m.isEntry) : {z // ∃ m, Y.seamOf m = z} × Bool) := by
  constructor
  · intro m m' h
    have hz : Y.seamOf m = Y.seamOf m' := congrArg Subtype.val (congrArg Prod.fst h)
    have he : m.isEntry = m'.isEntry := congrArg Prod.snd h
    rcases Y.seam_ends (Y.seamOf m') with h' | ⟨a, b, ha, hb, h'⟩
    · exact absurd rfl (h' m')
    · rcases (h' m).1 hz with rfl | rfl <;> rcases (h' m').1 rfl with h2 | h2
      · exact h2.symm
      · rw [h2, ha, hb] at he
        cases he
      · rw [h2, ha, hb] at he
        cases he
      · exact h2.symm
  · rintro ⟨⟨_, m, rfl⟩, e⟩
    rcases Y.seam_ends (Y.seamOf m) with h' | ⟨a, b, ha, hb, h'⟩
    · exact absurd rfl (h' m)
    · cases e
      · exact ⟨b, Prod.ext (Subtype.ext ((h' b).2 (.inr rfl))) hb⟩
      · exact ⟨a, Prod.ext (Subtype.ext ((h' a).2 (.inl rfl))) ha⟩

/-- An interval of an end is in one region with its ends. -/
theorem regionOf_otherEnd (Y : DisorientedSurface S T) (k : EndMark S T × Bool) :
    Y.regionOf (sidePiece Y.seamOf (otherEnd k).1 (otherEnd k).2) =
      Y.regionOf (sidePiece Y.seamOf k.1 k.2) := by
  obtain ⟨i, h | h⟩ := exists_start_or_finish k.1 k.2
  · rw [← show i.start = k from h, otherEnd_start]
    exact (Y.regionOf_step _ _ (intervalStep_iff.2 ⟨i, rfl, rfl⟩)).symm
  · rw [← show i.finish = k from h, otherEnd_finish]
    exact Y.regionOf_step _ _ (intervalStep_iff.2 ⟨i, rfl, rfl⟩)

/-- **Collars of the intervals of the ends**: those of the free arcs, with the time reversed along
the intervals of the target. -/
theorem exists_intervalCollar {Arc Loop : Type} [Finite Arc] [Finite Loop]
    {E : Arc × Bool ≃ EndMark S T} (hE : ∀ k, (E k).isEntry = k.2)
    (M : MarkedSurface (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (Arc × Bool))
    (A : BoundaryArcs M.free (Arc × Bool))
    (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) (hw : IsEmpty A.Window)
    (hsucc : A.succ = succOf E hE) :
    ∃ f : EndInterval S T → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → M.carrier,
      (∀ i, IsLocalDiffeomorph quarterPlane quarterPlane ∞ (f i)) ∧ (∀ i, Injective (f i)) ∧
      (Pairwise fun i j => Disjoint (range (f i)) (range (f j))) ∧
      (∀ i, (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).Preserves
        (if i.isRight then -M.orientation else M.orientation) (f i)) ∧
      (∀ i k, E k = i.start.1 →
        f i (halfLineMk 0, 0) = M.intervalEnd (k.1, i.start.2) (time k.2)) ∧
      (∀ i k, E k = i.finish.1 →
        f i (halfLineMk 0, 1) = M.intervalEnd (k.1, i.finish.2) (time k.2)) ∧
      (∀ x ∈ M.free, ∃ i t, f i (halfLineMk 0, t) = x) ∧
      (∀ i p, (∃ a t, M.intervalEnd a t = f i p) ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ i p c z, M.circleEnd c z ≠ f i p := by
  obtain ⟨c, hcd, hci, hcdis, hco, hc0, hc1, hcfree, hcside, hcc⟩ := M.exists_freeCollar A hs hf hw
  let ρ (b : Bool) : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
    if b then BordismB.intervalFlip else Diffeomorph.refl _ _ _
  have hρ (b) (t : Icc (0 : ℝ) 1) : ρ b t = 0 ∨ ρ b t = 1 ↔ t = 0 ∨ t = 1 := by
    cases b
    · rfl
    · show BordismB.intervalFlip t = 0 ∨ BordismB.intervalFlip t = 1 ↔ _
      simp only [Subtype.ext_iff, BordismB.coe_intervalFlip]
      constructor <;> rintro (h | h) <;> simp_all [sub_eq_zero]
  let a (i : EndInterval S T) : Arc × Bool := ((E.symm i.exit.1).1, i.exit.2)
  have ha : Injective a := fun i j h => by
    have h1 : (E.symm i.exit.1).1 = (E.symm j.exit.1).1 := (Prod.mk.inj h).1
    have h2 : i.exit.2 = j.exit.2 := (Prod.mk.inj h).2
    refine EndInterval.exit_injective (Prod.ext ?_ h2)
    rw [← apply_symm_fst E hE i.exit.1, ← apply_symm_fst E hE j.exit.1, i.isEntry_exit,
      j.isEntry_exit, h1]
  have hsurj (a' : Arc × Bool) : ∃ i, a i = a' := by
    obtain ⟨i, hi⟩ := EndInterval.exists_exit_eq (k := (E (a'.1, false), a'.2)) (hE _)
    exact ⟨i, by simp only [a, hi, E.symm_apply_apply]⟩
  -- the ends of the free arcs
  have hexit {i k} (hk : E k = i.exit.1) :
      c (a i) (halfLineMk 0, 0) = M.intervalEnd (k.1, i.exit.2) (time k.2) := by
    rw [hc0, ← hE k, hk, i.isEntry_exit]
    simp only [a, ← hk, E.symm_apply_apply]
    rfl
  have hentry {i k} (hk : E k = (otherEnd i.exit).1) : c (a i) (halfLineMk 0, 1) =
      M.intervalEnd (k.1, (otherEnd i.exit).2) (time k.2) := by
    rw [hc1, ← hE k, hk, isEntry_otherEnd, i.isEntry_exit, hsucc,
      succOf_apply E hE i.isEntry_exit, ← hk, E.symm_apply_apply]
    rfl
  refine ⟨fun i => c (a i) ∘ Prod.map id (ρ i.isRight), fun i p => ?_,
    fun i => (hci _).comp (injective_id.prodMap (ρ _).injective), fun i j h =>
      (hcdis (ha.ne h)).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _),
    ?_, ?_, ?_, fun x hx => ?_, fun i p => (hcside _ _).trans (hρ _ _),
    fun i p c' z => hcc _ _ c' z⟩
  · exact (IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
        (ρ i.isRight).isLocalDiffeomorph p).comp quarterPlane _ (hcd _ _)
  · rintro (x | x)
    · exact hco _
    · have h1 : (BordismB.halfLine.prod (-Manifold.Orientation.icc 0 1)).Preserves
          (-M.orientation) (c (a (inr x))) := by
        rw [Manifold.Orientation.prod_neg]
        exact Manifold.Orientation.preserves_neg_neg_iff.2 (hco _)
      exact fun p => (h1 _).comp (Manifold.Orientation.Preserves.prodMap
        (Manifold.Orientation.Preserves.id BordismB.halfLine) BordismB.reverses_intervalFlip
          mdifferentiable_id (BordismB.intervalFlip.mdifferentiable (by simp)) p)
        ((hcd _ _).mdifferentiableAt (by simp))
        ((mdifferentiable_id.prodMap (BordismB.intervalFlip.mdifferentiable (by simp))) p)
  · rintro (x | x) k hk
    · exact hexit hk
    · have h0 : BordismB.intervalFlip 0 = 1 := Subtype.ext (sub_zero 1)
      have h1 : otherEnd (EndInterval.exit (inr x : EndInterval S T)) = EndInterval.start (inr x) :=
        otherEnd_finish (inr x : EndInterval S T)
      have h2 := hentry (i := inr x) (k := k) (by rw [h1, hk])
      rw [h1] at h2
      exact (congrArg (fun t => c (a (inr x)) (halfLineMk 0, t)) h0).trans h2
  · rintro (x | x) k hk
    · exact hentry hk
    · have h0 : BordismB.intervalFlip 1 = 0 := Subtype.ext (sub_self 1)
      exact (congrArg (fun t => c (a (inr x)) (halfLineMk 0, t)) h0).trans (hexit hk)
  · obtain ⟨a', t, rfl⟩ := hcfree x hx
    obtain ⟨i, rfl⟩ := hsurj a'
    exact ⟨i, (ρ i.isRight).symm t, congrArg (fun t => c (a i) (halfLineMk 0, t))
      ((ρ i.isRight).apply_symm_apply t)⟩

/-- **Every type has a pattern**, with regions of the prescribed Euler characteristics. -/
theorem exists_pattern (Y : DisorientedSurface S T) :
    ∃ (P : Pattern S T)
      (d : SurfaceDatum.{0, 0, 0} (P.Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (P.Arc × Bool))
      (e : d.Comp ≃ ConnectedComponents P.surface.carrier) (s : P.Arc ⊕ P.Loop ≃ Y.Seam)
      (r : d.Comp ≃ Y.Region),
      (∀ c z, ConnectedComponents.mk (P.surface.circleEnd c z) = e (d.circ c)) ∧
      (∀ a t, ConnectedComponents.mk (P.surface.intervalEnd a t) = e (d.intv a)) ∧
      (∀ p, AlgebraicTopology.eulerCharacteristic (P.surface.component (e p)) = d.eulerChar p) ∧
      (∀ m, Y.seamOf m = s (inl (P.endMark.symm m).1)) ∧
      (∀ x, Y.regionOf (pieceEquiv s x) = r (Sum.elim d.circ d.intv x)) ∧
      ∀ p, Y.euler (r p) = d.eulerChar p := by
  classical
  let Arc : Type := {z // ∃ m, Y.seamOf m = z}
  let Loop : Type := {z // ¬ ∃ m, Y.seamOf m = z}
  let s : Arc ⊕ Loop ≃ Y.Seam := Equiv.sumCompl _
  let E : Arc × Bool ≃ EndMark S T := (Equiv.ofBijective _ (bijective_seamOf Y)).symm
  have hE (k) : (E k).isEntry = k.2 :=
    congrArg Prod.snd ((Equiv.ofBijective _ (bijective_seamOf Y)).apply_symm_apply k)
  have hm (m) : Y.seamOf m = s (inl (E.symm m).1) := rfl
  have hexit (a : Arc × Bool) : ∃ i : EndInterval S T, ((E.symm i.exit.1).1, i.exit.2) = a := by
    obtain ⟨i, hi⟩ := EndInterval.exists_exit_eq (k := (E (a.1, false), a.2)) (hE _)
    exact ⟨i, by rw [hi, E.symm_apply_apply]⟩
  choose g hg using Y.exists_genus
  let d : SurfaceDatum.{0, 0, 0} (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (Arc × Bool) :=
    { Comp := Y.Region
      circ := fun c => Y.regionOf (pieceEquiv s (inl c))
      intv := fun a => Y.regionOf (pieceEquiv s (inr a))
      succ := succOf E hE
      intv_succ := fun a => by
        obtain ⟨i, rfl⟩ := hexit a
        rw [succOf_apply E hE i.isEntry_exit]
        exact regionOf_otherEnd Y i.exit
      windows := fun _ => 0
      genus := g }
  have hr (x) : Y.regionOf (pieceEquiv s x) = Equiv.refl _ (Sum.elim d.circ d.intv x) := by
    rcases x with c | a <;> rfl
  have heuler (p) : Y.euler p = d.eulerChar p := by
    refine (hg p).trans (congrArg (fun n : ℕ => 2 - 2 * (g p : ℤ) - n)
      (natCard_boundaryCurveOf d s (Equiv.refl _) (fun m => (E.symm m).1) hm hr (fun a =>
        ⟨E (a, false), hE _, congrArg Prod.fst (E.symm_apply_apply (a, false))⟩)
        (fun k k' h _ ⟨i, hi⟩ => ?_) p rfl))
    have h1 : otherEnd k = k' := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact otherEnd_start i
      · exact otherEnd_finish i
    exact (succOf_apply E hE h).trans (by rw [h1])
  obtain ⟨M, e, A, hs, hf, hsucc, hc, hi, hp⟩ := MarkedSurface.exists_of_datum d
  have hw : IsEmpty A.Window := by
    have := M.finite_connectedComponents_free
    have := A.finite_window
    refine ⟨fun w => ?_⟩
    obtain ⟨p, hp'⟩ := e.surjective (Continuous.connectedComponentsMap continuous_subtype_val w.1)
    have : Nonempty {w : A.Window //
        Continuous.connectedComponentsMap continuous_subtype_val w.1 = e p} := ⟨w, hp'.symm⟩
    exact Nat.card_pos.ne (hp p).1
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_intervalCollar hE M A hs hf hw hsucc
  exact ⟨⟨Arc, Loop, M, E, hE, f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, d, e, s, Equiv.refl _, hc,
    hi, fun p => (hp p).2, hm, hr, heuler⟩

end ClarkMorrisonWalker
