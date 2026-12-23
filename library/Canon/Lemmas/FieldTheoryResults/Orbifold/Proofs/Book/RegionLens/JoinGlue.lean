/-
A cut system with collar systems in its place.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.GluedSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexWeight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Cut

/-!
# A cut system with bands in the cuts

Systems on cylinders whose upper ends are the triangles that came apart in a cut system fill the
cuts.  When a glued system is cut, the bands of different cuts meet only where nothing came
apart, and two faces that came apart border one band, the result is glued: a chain of steps
downstairs either lifts or goes around through the band of one cut.

## Main definitions

* `FieldTheoryResults.Orbifold.IsAttached`: bands attached along the free faces of a cut system.
* `FieldTheoryResults.Orbifold.joinSystem`: the joined system.

## Main results

* `FieldTheoryResults.Orbifold.isGlued_joinSystem`: it is glued.
* `FieldTheoryResults.Orbifold.joinMateSum_eq_none_iff`: its free faces are the bottoms of the bands.
-/

open Set Function DefectTQFT
open scoped Manifold
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X M W : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace W] {B : Set M}
  {ι : Type} {S : ι → BordismB.ClosedOrientedManifold 2} {c : C(X, M)}
  {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
  {P : ∀ i, SurfacePattern (S i)}
  {C : ∀ i, TetraSystem (BordismB.cylinder (S i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier)}
  {face : ∀ i, Fin (P i).card → Fin (C i).card × Fin 4}
  {f : C(X, W)} {β : ∀ i, C((BordismB.cylinder (S i)).carrier, W)}
  {att : {a // cutMate T ℓ a = none} ≃ Σ i, Fin (P i).card}

/-- The height of a point of a cylinder. -/
def cylinderHeight (S : BordismB.ClosedOrientedManifold 2)
    (z : (BordismB.cylinder S).carrier) : ℝ :=
  ((BordismB.cylinderDiffeomorph S z).1 : ℝ)

variable (c T ℓ P C face f β att) in
/-- **Bands attached along the free faces of a cut system**: the lower space by `f`, the bands by
`β`, the free faces upstairs numbered by `att` as the triangles of the upper ends of the bands. -/
structure IsAttached : Prop where
  /-- The cut system lies over the glued one. -/
  collapse : ∀ t y, c (ℓ t y) = T.cell t y
  /-- The cut system covers the space upstairs. -/
  cover : ∀ x, ∃ t y, ℓ t y = x
  /-- Downstairs the system is glued. -/
  isGlued : T.IsGlued
  /-- Downstairs there are no free faces. -/
  mate_ne_none : ∀ a, T.mate a ≠ none
  /-- The space upstairs lies in the joined space. -/
  injective : Injective f
  /-- The triangles are the upper ends of the bands. -/
  isTop : ∀ i, (P i).IsTop (C i) (face i)
  /-- The bands lie in the joined space. -/
  band_injective : ∀ i, Injective (β i)
  /-- A free face is its triangle at the height one of its band. -/
  attach_eq : ∀ a q, f (ℓ a.1.1 (stdSimplex.map a.1.2.succAbove q)) =
    β (att a).1 (cylinderLevel (S (att a).1)
      (⟨1, right_mem_Icc.2 zero_le_one⟩, (P (att a).1).tri (att a).2 q))
  /-- The dual strand leaves one side and enters the other. -/
  outgoing_eq : ∀ a, T.outgoing a.1 = !(P (att a).1).positive (att a).2
  /-- Two faces that came apart border one band. -/
  same_band : ∀ a b, T.mate a.1 = some b.1 → (att a).1 = (att b).1
  /-- A band meets the space upstairs at its upper end only. -/
  height_eq_one : ∀ i z x, β i z = f x → cylinderHeight (S i) z = 1
  /-- Two bands meet in the space upstairs only. -/
  mem_range_of_eq : ∀ i k z z', i ≠ k → β i z = β k z' → β i z ∈ range f
  /-- Where two bands meet nothing came apart. -/
  single : ∀ i k z z' x, i ≠ k → β i z = f x → β k z' = f x → ∀ x', c x' = c x → x' = x
  /-- The bands fill the rest. -/
  cover_join : ∀ w, w ∈ range f ∨ ∃ i, w ∈ range (β i)

open scoped Classical in
variable (att face) in
/-- The gluing of the joined system, the tetrahedra being those upstairs or those of the bands. -/
def joinMateSum :
    (Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4 →
      Option ((Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4) := fun a =>
  match a.1 with
  | .inl t => if h : cutMate T ℓ (t, a.2) = none then
      let x := att ⟨(t, a.2), h⟩
      some (.inr ⟨x.1, (face x.1 x.2).1⟩, (face x.1 x.2).2)
    else (cutMate T ℓ (t, a.2)).map fun b => (.inl b.1, b.2)
  | .inr t => if h : ∃ x, face t.1 x = (t.2, a.2) then
      some (.inl (att.symm ⟨t.1, h.choose⟩).1.1, (att.symm ⟨t.1, h.choose⟩).1.2)
    else ((C t.1).mate (t.2, a.2)).map fun b => (.inr ⟨t.1, b.1⟩, b.2)

/-- A free face upstairs is glued to its band. -/
theorem joinMateSum_free (a : {a // cutMate T ℓ a = none}) :
    joinMateSum face att (.inl a.1.1, a.1.2) =
      some (.inr ⟨(att a).1, (face (att a).1 (att a).2).1⟩, (face (att a).1 (att a).2).2) := by
  simp only [joinMateSum]
  rw [dif_pos a.2]

/-- A face that stayed glued keeps its partner. -/
theorem joinMateSum_cut {t : Fin T.card} {l : Fin 4} {b : Fin T.card × Fin 4}
    (h : cutMate T ℓ (t, l) = some b) :
    joinMateSum face att (.inl t, l) = some (.inl b.1, b.2) := by
  simp [joinMateSum, h]

variable (hJ : IsAttached c T ℓ P C face f β att)
include hJ

/-- A face at the upper end of a band is glued to its free face. -/
theorem joinMateSum_face (i : ι) (x : Fin (P i).card) :
    joinMateSum face att (.inr ⟨i, (face i x).1⟩, (face i x).2) =
      some (.inl (att.symm ⟨i, x⟩).1.1, (att.symm ⟨i, x⟩).1.2) := by
  have h : ∃ y, face i y = ((face i x).1, (face i x).2) := ⟨x, rfl⟩
  have e : h.choose = x := (hJ.isTop i).injective h.choose_spec
  simp only [joinMateSum]
  rw [dif_pos h, e]

/-- A glued face of a band keeps its partner. -/
theorem joinMateSum_band {i : ι} {t : Fin (C i).card} {l : Fin 4} {b : Fin (C i).card × Fin 4}
    (h : (C i).mate (t, l) = some b) :
    joinMateSum face att (.inr ⟨i, t⟩, l) = some (.inr ⟨i, b.1⟩, b.2) := by
  have hn : ¬ ∃ x, face i x = (t, l) := fun ⟨x, hx⟩ => by
    rw [← hx, (hJ.isTop i).mate_eq_none] at h
    exact Option.some_ne_none _ h.symm
  simp only [joinMateSum]
  rw [dif_neg hn, h]
  rfl

/-- The cases of a glued pair. -/
theorem joinMateSum_cases {a b : (Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4}
    (h : joinMateSum face att a = some b) :
    (∃ a' b', cutMate T ℓ a' = some b' ∧ a = (.inl a'.1, a'.2) ∧ b = (.inl b'.1, b'.2)) ∨
    (∃ x : {x // cutMate T ℓ x = none}, a = (.inl x.1.1, x.1.2) ∧
      b = (.inr ⟨(att x).1, (face (att x).1 (att x).2).1⟩, (face (att x).1 (att x).2).2)) ∨
    (∃ x : {x // cutMate T ℓ x = none}, b = (.inl x.1.1, x.1.2) ∧
      a = (.inr ⟨(att x).1, (face (att x).1 (att x).2).1⟩, (face (att x).1 (att x).2).2)) ∨
    ∃ i a' b', (C i).mate a' = some b' ∧ a = (.inr ⟨i, a'.1⟩, a'.2) ∧
      b = (.inr ⟨i, b'.1⟩, b'.2) := by
  rcases a with ⟨t | ⟨i, t⟩, l⟩
  · cases hc : cutMate T ℓ (t, l) with
    | none =>
      rw [joinMateSum_free ⟨(t, l), hc⟩] at h
      exact Or.inr (Or.inl ⟨⟨(t, l), hc⟩, rfl, (Option.some.inj h).symm⟩)
    | some d =>
      rw [joinMateSum_cut hc] at h
      exact Or.inl ⟨(t, l), d, hc, rfl, (Option.some.inj h).symm⟩
  · by_cases hf : ∃ x, face i x = (t, l)
    · obtain ⟨x, hx⟩ := hf
      have hfree := joinMateSum_face hJ i x
      rw [hx] at hfree
      refine Or.inr (Or.inr (Or.inl ⟨att.symm ⟨i, x⟩, ?_, ?_⟩))
      · exact Option.some.inj (h.symm.trans hfree)
      · rw [Equiv.apply_symm_apply, hx]
    · simp only [joinMateSum, dif_neg hf, Option.map_eq_some_iff] at h
      obtain ⟨d, hd, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨i, (t, l), d, hd, rfl, rfl⟩))

omit hJ

variable [Fintype ι]

variable (T C) in
/-- The numbering of the joined tetrahedra. -/
def joinIndex : (Fin T.card ⊕ Σ i, Fin (C i).card) ≃
    Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) :=
  ((Equiv.refl _).sumCongr (Fintype.equivFin _)).trans finSumFinEquiv

variable (att face) in
/-- The gluing of the joined system. -/
def joinMate (a : Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) × Fin 4) :
    Option (Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) × Fin 4) :=
  (joinMateSum face att ((joinIndex T C).symm a.1, a.2)).map fun b => (joinIndex T C b.1, b.2)

variable (T C ℓ f β) in
/-- The tetrahedra of the joined system. -/
def joinCell (t : Fin (T.card + Fintype.card (Σ i, Fin (C i).card))) :
    C(stdSimplex ℝ (Fin 4), W) :=
  Sum.elim (fun b => f.comp (ℓ b)) (fun b => (β b.1).comp ((C b.1).cell b.2))
    ((joinIndex T C).symm t)

variable (T C) in
/-- The signs of the joined system. -/
def joinPositive (t : Fin (T.card + Fintype.card (Σ i, Fin (C i).card))) : Bool :=
  Sum.elim T.positive (fun b => (C b.1).positive b.2) ((joinIndex T C).symm t)

variable (face att) in
/-- Two numbered points of the joined tetrahedra joined by steps. -/
def IsJoined (z z' : (Fin T.card ⊕ Σ i, Fin (C i).card) × stdSimplex ℝ (Fin 4)) : Prop :=
  EqvGen (FaceStep (joinMate face att)) (joinIndex T C z.1, z.2) (joinIndex T C z'.1, z'.2)

/-- A glued pair is a step. -/
theorem isJoined_of_mate {a b : (Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4}
    (h : joinMateSum face att a = some b) (q : stdSimplex ℝ (Fin 3)) :
    IsJoined face att (a.1, stdSimplex.map a.2.succAbove q)
      (b.1, stdSimplex.map b.2.succAbove q) :=
  EqvGen.rel _ _ ⟨a.2, b.2, q, by simp [joinMate, h], rfl, rfl⟩

variable (face att f β) in
/-- A point upstairs is joined to a point of a band at its place. -/
def IsBandAt (i : ι) (z : Fin T.card × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ (t : Fin (C i).card) (y : stdSimplex ℝ (Fin 4)), β i ((C i).cell t y) = f (ℓ z.1 z.2) ∧
    IsJoined face att (.inr ⟨i, t⟩, y) (.inl z.1, z.2)

include hJ

/-- Joined points of one band. -/
theorem isJoined_band {i : ι} {z z' : Fin (C i).card × stdSimplex ℝ (Fin 4)}
    (h : (C i).cell z.1 z.2 = (C i).cell z'.1 z'.2) :
    IsJoined face att (.inr ⟨i, z.1⟩, z.2) (.inr ⟨i, z'.1⟩, z'.2) := by
  have h' := (hJ.isTop i).isGlued z z' h
  induction h' with
  | rel a b hab =>
    obtain ⟨j, j', q, hm, ha, hb⟩ := hab
    rw [ha, hb]
    exact isJoined_of_mate (joinMateSum_band hJ hm) q
  | refl a => exact EqvGen.refl _
  | symm a b hab ih => exact (ih h.symm).symm
  | trans a b d hab hbd ih₁ ih₂ =>
    have e₁ : (C i).cell a.1 a.2 = (C i).cell b.1 b.2 := by
      clear ih₁ ih₂ h hbd
      induction hab with
      | rel a b hab => exact (C i).cell_eq_of_glue hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (ih₁ e₁).trans _ _ _ (ih₂ (e₁.symm.trans h))

/-- A free face upstairs is at its band. -/
theorem isBandAt_free (a : {a // cutMate T ℓ a = none}) (q : stdSimplex ℝ (Fin 3)) :
    IsBandAt face f β att (att a).1 (a.1.1, stdSimplex.map a.1.2.succAbove q) := by
  refine ⟨_, stdSimplex.map (face (att a).1 (att a).2).2.succAbove q, ?_,
    (isJoined_of_mate (joinMateSum_free a) q).symm⟩
  rw [(hJ.isTop _).cell_apply]
  exact (hJ.attach_eq a q).symm

omit hJ in
/-- Points joined at one place are at the same bands. -/
theorem IsBandAt.congr {i : ι} {z z' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : IsBandAt face f β att i z) (e : ℓ z.1 z.2 = ℓ z'.1 z'.2)
    (hz : IsJoined face att (.inl z.1, z.2) (.inl z'.1, z'.2)) :
    IsBandAt face f β att i z' := by
  obtain ⟨t, y, h₁, h₂⟩ := h
  exact ⟨t, y, e ▸ h₁, h₂.trans _ _ _ hz⟩

/-- Points of one band at one place are joined. -/
theorem isJoined_of_isBandAt {i : ι} {z z' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : IsBandAt face f β att i z) (h' : IsBandAt face f β att i z')
    (e : ℓ z.1 z.2 = ℓ z'.1 z'.2) : IsJoined face att (.inl z.1, z.2) (.inl z'.1, z'.2) := by
  obtain ⟨t, y, h₁, h₂⟩ := h
  obtain ⟨t', y', h₁', h₂'⟩ := h'
  exact h₂.symm.trans _ _ _ ((isJoined_band hJ (z := (t, y)) (z' := (t', y'))
    (hJ.band_injective i (h₁.trans ((congrArg f e).trans h₁'.symm)))).trans _ _ _ h₂')

omit [Fintype ι] in
/-- Points over one point downstairs. -/
theorem collapse_eq_of_glue {z z' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : EqvGen T.Glue z z') : c (ℓ z.1 z.2) = c (ℓ z'.1 z'.2) := by
  induction h with
  | rel a b hab => rw [hJ.collapse, hJ.collapse, T.cell_eq_of_glue hab]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Chains downstairs**: over one point either the places are one and the points are joined, or
both are at one band. -/
theorem isJoined_or_isBandAt {z z' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : EqvGen T.Glue z z') :
    (ℓ z.1 z.2 = ℓ z'.1 z'.2 → IsJoined face att (.inl z.1, z.2) (.inl z'.1, z'.2)) ∧
      (ℓ z.1 z.2 ≠ ℓ z'.1 z'.2 →
        ∃ i, IsBandAt face f β att i z ∧ IsBandAt face f β att i z') := by
  induction h with
  | rel z z' hab =>
    obtain ⟨t, y⟩ := z
    obtain ⟨t', y'⟩ := z'
    obtain ⟨j, j', q, hm, rfl, rfl⟩ := hab
    cases hc : cutMate T ℓ (t, j) with
    | some d =>
      obtain ⟨hd, hq⟩ := cutMate_eq_some_iff.1 hc
      obtain rfl : d = (t', j') := Option.some.inj (hd.symm.trans hm)
      exact ⟨fun _ => isJoined_of_mate (joinMateSum_cut hc) q, fun hne => absurd (hq q) hne⟩
    | none =>
      have hc' : cutMate T ℓ (t', j') = none := Option.eq_none_iff_forall_ne_some.2 fun d hd => by
        obtain ⟨h₁, h₂⟩ := cutMate_eq_some_iff.1 hd
        obtain rfl : d = (t, j) := Option.some.inj (h₁.symm.trans (T.mate_symm _ _ hm))
        rw [cutMate_eq_some_iff.2 ⟨hm, fun q => (h₂ q).symm⟩] at hc
        exact Option.some_ne_none _ hc
      have hs := hJ.same_band ⟨_, hc⟩ ⟨_, hc'⟩ hm
      exact ⟨isJoined_of_isBandAt hJ (isBandAt_free hJ ⟨_, hc⟩ q)
          (hs.symm ▸ isBandAt_free hJ ⟨_, hc'⟩ q),
        fun _ => ⟨_, isBandAt_free hJ ⟨_, hc⟩ q, hs.symm ▸ isBandAt_free hJ ⟨_, hc'⟩ q⟩⟩
  | refl a => exact ⟨fun _ => EqvGen.refl _, fun hne => absurd rfl hne⟩
  | symm a b _ ih => exact ⟨fun e => (ih.1 e.symm).symm,
      fun hne => (ih.2 (Ne.symm hne)).imp fun i h => h.symm⟩
  | trans a b d hab hbd ih₁ ih₂ =>
    by_cases e₁ : ℓ a.1 a.2 = ℓ b.1 b.2
    · have r₁ := ih₁.1 e₁
      refine ⟨fun e => r₁.trans _ _ _ (ih₂.1 (e₁.symm.trans e)), fun hne => ?_⟩
      obtain ⟨i, hb, hd⟩ := ih₂.2 fun e => hne (e₁.trans e)
      exact ⟨i, hb.congr e₁.symm r₁.symm, hd⟩
    obtain ⟨i, ha, hb⟩ := ih₁.2 e₁
    by_cases e₂ : ℓ b.1 b.2 = ℓ d.1 d.2
    · exact ⟨fun e => absurd (e.trans e₂.symm) e₁, fun _ => ⟨i, ha, hb.congr e₂ (ih₂.1 e₂)⟩⟩
    obtain ⟨k, hb', hd⟩ := ih₂.2 e₂
    obtain rfl : i = k := by
      by_contra hik
      obtain ⟨t, y, h₁, -⟩ := hb
      obtain ⟨t', y', h₂, -⟩ := hb'
      exact e₁ (hJ.single i k _ _ _ hik h₁ h₂ _ (collapse_eq_of_glue hJ hab))
    exact ⟨fun e => isJoined_of_isBandAt hJ ha hd e, fun _ => ⟨i, ha, hd⟩⟩

/-- Equal points upstairs are joined. -/
theorem isJoined_upstairs {z z' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : ℓ z.1 z.2 = ℓ z'.1 z'.2) : IsJoined face att (.inl z.1, z.2) (.inl z'.1, z'.2) :=
  (isJoined_or_isBandAt hJ (hJ.isGlued z z'
    ((hJ.collapse _ _).symm.trans ((congrArg c h).trans (hJ.collapse _ _))))).1 h

/-- A point of a band in the space upstairs is joined to a point there. -/
theorem exists_isJoined_lens {i : ι} {t : Fin (C i).card} {y : stdSimplex ℝ (Fin 4)} {x : X}
    (h : β i ((C i).cell t y) = f x) :
    ∃ z : Fin T.card × stdSimplex ℝ (Fin 4), ℓ z.1 z.2 = x ∧
      IsJoined face att (.inr ⟨i, t⟩, y) (.inl z.1, z.2) := by
  set w := (C i).cell t y
  obtain ⟨x₀, q, hq⟩ := (P i).surjective (BordismB.cylinderDiffeomorph (S i) w).2
  have hw : w = cylinderLevel (S i) (⟨1, right_mem_Icc.2 zero_le_one⟩, (P i).tri x₀ q) := by
    refine (BordismB.cylinderDiffeomorph (S i)).injective ?_
    change BordismB.cylinderDiffeomorph (S i) w = BordismB.cylinderDiffeomorph (S i) _
    rw [SurfacePattern.cylinderDiffeomorph_level]
    exact Prod.ext (Subtype.ext (hJ.height_eq_one i w x h)) hq.symm
  set a := att.symm ⟨i, x₀⟩
  have ha := hJ.attach_eq a q
  rw [show att a = ⟨i, x₀⟩ from att.apply_symm_apply _] at ha
  refine ⟨(a.1.1, stdSimplex.map a.1.2.succAbove q),
    hJ.injective (ha.trans ((congrArg (β i) hw.symm).trans h)), ?_⟩
  exact (isJoined_band hJ (z := (t, y))
    (z' := ((face i x₀).1, stdSimplex.map (face i x₀).2.succAbove q))
    (hw.trans ((hJ.isTop i).cell_apply x₀ q).symm)).trans _ _ _
    (isJoined_of_mate (joinMateSum_face hJ i x₀) q)

/-- **Equal points are joined.** -/
theorem eqvGen_joinCell
    (a a' : Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) × stdSimplex ℝ (Fin 4))
    (h : joinCell T ℓ C f β a.1 a.2 = joinCell T ℓ C f β a'.1 a'.2) :
    EqvGen (FaceStep (joinMate face att)) a a' := by
  obtain ⟨t, y⟩ := a
  obtain ⟨t', y'⟩ := a'
  obtain ⟨b, rfl⟩ := (joinIndex T C).surjective t
  obtain ⟨b', rfl⟩ := (joinIndex T C).surjective t'
  simp only [joinCell, Equiv.symm_apply_apply] at h
  show IsJoined face att (b, y) (b', y')
  rcases b with b | ⟨i, b⟩ <;> rcases b' with b' | ⟨k, b'⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply] at h
  · exact isJoined_upstairs hJ (z := (b, y)) (z' := (b', y')) (hJ.injective h)
  · obtain ⟨z, hz, hz'⟩ := exists_isJoined_lens hJ h.symm
    exact (isJoined_upstairs hJ (z := (b, y)) hz.symm).trans _ _ _ hz'.symm
  · obtain ⟨z, hz, hz'⟩ := exists_isJoined_lens hJ h
    exact hz'.trans _ _ _ (isJoined_upstairs hJ (z' := (b', y')) hz)
  · rcases eq_or_ne i k with rfl | hik
    · exact isJoined_band hJ (z := (b, y)) (z' := (b', y')) (hJ.band_injective i h)
    obtain ⟨x, hx⟩ := hJ.mem_range_of_eq i k _ _ hik h
    obtain ⟨z, hz, hz'⟩ := exists_isJoined_lens hJ hx.symm
    obtain ⟨z₁, hz₁, hz₁'⟩ := exists_isJoined_lens hJ (h.symm.trans hx.symm)
    exact hz'.trans _ _ _
      ((isJoined_upstairs hJ (hz.trans hz₁.symm)).trans _ _ _ hz₁'.symm)

omit [Fintype ι] in
/-- The gluing is mutual. -/
theorem joinMateSum_symm {a b : (Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4}
    (h : joinMateSum face att a = some b) : joinMateSum face att b = some a := by
  rcases joinMateSum_cases hJ h with ⟨a', b', hc, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
    ⟨i, a', b', hc, rfl, rfl⟩
  · obtain ⟨h₁, h₂⟩ := cutMate_eq_some_iff.1 hc
    exact joinMateSum_cut (cutMate_eq_some_iff.2 ⟨T.mate_symm _ _ h₁, fun q => (h₂ q).symm⟩)
  · rw [joinMateSum_face hJ, Sigma.eta, Equiv.symm_apply_apply]
  · exact joinMateSum_free x
  · exact joinMateSum_band hJ ((C i).mate_symm _ _ hc)

omit [Fintype ι] in
/-- No face is glued to itself. -/
theorem joinMateSum_ne (a : (Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4) :
    joinMateSum face att a ≠ some a := fun h => by
  rcases joinMateSum_cases hJ h with ⟨a', b', hc, rfl, e⟩ | ⟨x, rfl, e⟩ | ⟨x, rfl, e⟩ |
    ⟨i, a', b', hc, rfl, e⟩
  · obtain rfl : a' = b' := by
      simpa [Prod.ext_iff] using e
    exact T.mate_ne a' (cutMate_eq_some_iff.1 hc).1
  · simp [Prod.ext_iff] at e
  · simp [Prod.ext_iff] at e
  · obtain rfl : a' = b' := by
      simpa [Prod.ext_iff] using e
    exact (C i).mate_ne a' hc

/-- Glued faces of the joined system are equal. -/
theorem joinCell_face (a b : Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) × Fin 4)
    (h : joinMate face att a = some b) (q : stdSimplex ℝ (Fin 3)) :
    joinCell T ℓ C f β a.1 (stdSimplex.map a.2.succAbove q) =
      joinCell T ℓ C f β b.1 (stdSimplex.map b.2.succAbove q) := by
  obtain ⟨t, l⟩ := a
  obtain ⟨a₁, rfl⟩ := (joinIndex T C).surjective t
  simp only [joinMate, Equiv.symm_apply_apply, Option.map_eq_some_iff] at h
  obtain ⟨b', hb', rfl⟩ := h
  simp only [joinCell, Equiv.symm_apply_apply]
  rcases joinMateSum_cases hJ hb' with ⟨a', b'', hc, e, rfl⟩ | ⟨x, e, rfl⟩ | ⟨x, rfl, e⟩ |
      ⟨i, a', b'', hc, e, rfl⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e <;>
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply]
  · exact congrArg f ((cutMate_eq_some_iff.1 hc).2 q)
  · rw [(hJ.isTop _).cell_apply]
    exact hJ.attach_eq x q
  · rw [(hJ.isTop _).cell_apply]
    exact (hJ.attach_eq x q).symm
  · exact congrArg (β i) ((C i).cell_face a' b'' hc q)

/-- The dual strands agree. -/
theorem joinPositive_direction (a b : Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) × Fin 4)
    (h : joinMate face att a = some b) :
    (joinPositive T C a.1 == DualModel.isUpper a.2) =
      !(joinPositive T C b.1 == DualModel.isUpper b.2) := by
  obtain ⟨t, l⟩ := a
  obtain ⟨a₁, rfl⟩ := (joinIndex T C).surjective t
  simp only [joinMate, Equiv.symm_apply_apply, Option.map_eq_some_iff] at h
  obtain ⟨b', hb', rfl⟩ := h
  simp only [joinPositive, Equiv.symm_apply_apply]
  rcases joinMateSum_cases hJ hb' with ⟨a', b'', hc, e, rfl⟩ | ⟨x, e, rfl⟩ | ⟨x, rfl, e⟩ |
      ⟨i, a', b'', hc, e, rfl⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e <;>
    simp only [Sum.elim_inl, Sum.elim_inr]
  · exact T.direction a' b'' (cutMate_eq_some_iff.1 hc).1
  · show T.outgoing x.1 = !(C (att x).1).outgoing (face (att x).1 (att x).2)
    rw [(hJ.isTop _).outgoing_eq, hJ.outgoing_eq]
  · show (C (att x).1).outgoing (face (att x).1 (att x).2) = !T.outgoing x.1
    rw [(hJ.isTop _).outgoing_eq, hJ.outgoing_eq, Bool.not_not]
  · exact (C i).direction a' b'' hc

/-- The joined tetrahedra cover. -/
theorem joinCell_surjective (w : W) : ∃ t y, joinCell T ℓ C f β t y = w := by
  rcases hJ.cover_join w with ⟨x, rfl⟩ | ⟨i, z, rfl⟩
  · obtain ⟨t, y, rfl⟩ := hJ.cover x
    exact ⟨joinIndex T C (.inl t), y, by simp [joinCell]⟩
  · obtain ⟨t, y, rfl⟩ := (C i).cell_surjective z
    exact ⟨joinIndex T C (.inr ⟨i, t⟩), y, by simp [joinCell]⟩

omit [Fintype ι] in
/-- The triangles of the upper end of a band are at height one. -/
theorem cylinderHeight_face (i : ι) (x : Fin (P i).card) (q : stdSimplex ℝ (Fin 3)) :
    cylinderHeight (S i)
      ((C i).cell (face i x).1 (stdSimplex.map (face i x).2.succAbove q)) = 1 := by
  rw [(hJ.isTop i).cell_apply]
  simp [cylinderHeight, SurfacePattern.cylinderDiffeomorph_level]

omit [Fintype ι] in
/-- The free faces of the joined system are those of the bands off their upper ends. -/
theorem joinMateSum_eq_none_iff (a : (Fin T.card ⊕ Σ i, Fin (C i).card) × Fin 4) :
    joinMateSum face att a = none ↔ ∃ i t, a.1 = .inr ⟨i, t⟩ ∧ (C i).mate (t, a.2) = none ∧
      ∀ x, face i x ≠ (t, a.2) := by
  rcases a with ⟨t | ⟨i, t⟩, l⟩
  · refine ⟨fun h => ?_, fun ⟨i, t, h, _⟩ => by simp at h⟩
    cases hc : cutMate T ℓ (t, l) with
    | none => simp [joinMateSum_free ⟨(t, l), hc⟩] at h
    | some d => simp [joinMateSum_cut hc] at h
  · constructor
    · intro h
      refine ⟨i, t, rfl, Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_, fun x hx => ?_⟩
      · simp [joinMateSum_band hJ hd] at h
      · have := joinMateSum_face hJ i x
        rw [hx] at this
        simp [this] at h
    · rintro ⟨i', t', h, hm, hn⟩
      obtain ⟨rfl, rfl⟩ : i = i' ∧ HEq t t' := by simpa using h
      simp only [joinMateSum]
      rw [dif_neg (fun ⟨x, hx⟩ => hn x hx)]
      simp [hm]

/-- **Exactly the bottoms of the bands are free.** -/
theorem joinCell_mem_boundary (t : Fin (T.card + Fintype.card (Σ i, Fin (C i).card)))
    (y : stdSimplex ℝ (Fin 4)) (hy : (Finset.univ.filter fun l => y l = 0).card ≤ 1) :
    joinCell T ℓ C f β t y ∈ ⋃ i, β i '' {z | cylinderHeight (S i) z = 0} ↔
      ∃ l, y l = 0 ∧ joinMate face att (t, l) = none := by
  obtain ⟨b, rfl⟩ := (joinIndex T C).surjective t
  simp only [joinMate, joinCell, Equiv.symm_apply_apply, Option.map_eq_none_iff,
    joinMateSum_eq_none_iff hJ, mem_iUnion, mem_image, mem_ofPred_eq]
  rcases b with b | ⟨i, b⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply, reduceCtorEq, false_and,
      exists_false, and_false, iff_false, not_exists, not_and]
  · exact fun k z hz e => one_ne_zero ((hJ.height_eq_one k z _ e).symm.trans hz)
  constructor
  · rintro ⟨k, z, hz, e⟩
    obtain rfl : k = i := by
      by_contra hki
      obtain ⟨x, hx⟩ := hJ.mem_range_of_eq k i _ _ hki e
      exact one_ne_zero ((hJ.height_eq_one k z x hx.symm).symm.trans hz)
    obtain rfl := hJ.band_injective k e
    obtain ⟨l, hl, hm⟩ := ((C k).mem_boundary b y hy).1 <| by
      rw [← (BordismB.cylinderDiffeomorph (S k)).symm_apply_apply ((C k).cell b y)]
      exact (cylinderLevel_mem_boundary_iff _ _).2 (Or.inl hz)
    refine ⟨l, hl, k, b, rfl, hm, fun x hx => ?_⟩
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
    have h1 := cylinderHeight_face hJ k x q
    rw [hx, hz] at h1
    exact zero_ne_one h1
  · rintro ⟨l, hl, i', b', h, hm, hn⟩
    obtain ⟨rfl, rfl⟩ : i = i' ∧ HEq b b' := by simpa using h
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
    rcases (hJ.isTop i).eq_face_or (b, l) hm with ⟨x, hx⟩ | h0
    · exact absurd hx (hn x)
    · exact ⟨i, _, h0 q, rfl⟩

/-- **The joined system.** -/
def joinSystem : TetraSystem W (⋃ i, β i '' {z | cylinderHeight (S i) z = 0}) :=
  systemOfGluing (joinCell T ℓ C f β) (joinPositive T C) (joinMate face att)
    (fun a b h => by
      obtain ⟨t, l⟩ := a
      obtain ⟨a₁, rfl⟩ := (joinIndex T C).surjective t
      simp only [joinMate, Equiv.symm_apply_apply, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      simp [joinMate, joinMateSum_symm hJ hb'])
    (fun a h => by
      obtain ⟨t, l⟩ := a
      obtain ⟨a₁, rfl⟩ := (joinIndex T C).surjective t
      simp only [joinMate, Equiv.symm_apply_apply, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', e⟩ := h
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain rfl := (joinIndex T C).injective e₁
      exact joinMateSum_ne hJ (b'.1, l) (e₂ ▸ hb'))
    (joinCell_face hJ) (joinPositive_direction hJ) (eqvGen_joinCell hJ) (joinCell_surjective hJ)
    (joinCell_mem_boundary hJ)

/-- **The joined system is glued.** -/
theorem isGlued_joinSystem : (joinSystem hJ).IsGlued :=
  eqvGen_joinCell hJ

end FieldTheoryResults.Orbifold

end
