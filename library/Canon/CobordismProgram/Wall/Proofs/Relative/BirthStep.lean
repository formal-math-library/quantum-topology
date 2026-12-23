import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthExistence
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthWindow
import Canon.CobordismGeneral.Generation.Proofs.Slopes.AxisOpen
import Canon.CobordismGeneral.Generation.Proofs.Star.Part
import Canon.CobordismGeneral.Generation.Proofs.Steps.CentreSection
import Canon.CobordismProgram.Wall.Proofs.Relative.LocallyMember
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseStep

/-!
# The steps of births on the wall

At the step of births with axis `p` along the wall the data at the points of the wall are allowed
with the slope of the step and a part is allowed when these are in the middle of the step or it has
the form of a birth.  At the parameter of a birth the family of one such part has no other centre,
so near it all centres are on the wall as soon as the class keeps centres there.  Hence inside such
a class the bordisms of one allowed part which are in the middle or have all centres on the wall
include locally in all of those of one allowed part.

## Main definitions

* `CobordismProgram.Relative.centresOnWallSub D`: all centres are on the wall.
* `CobordismProgram.Relative.wallBirthPart p`, `wallBirthSub p`, `wallBirthStep p C`: the allowed
  parts of the step, the bordisms which are one of them, those of the class in the middle or with
  all centres on the wall.

## Main results

* `CobordismProgram.Relative.exists_wallBirthPart_nhds`: each point has an allowed neighbourhood.
* `CobordismProgram.Relative.eq_of_isCentre_of_birth`: a birth is the only centre of its member.
* `CobordismProgram.Relative.isLocal_wallBirthStep`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Sub IsLocal)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (CriticalData labelType IsCriticalIn IsOpenCondition IsKernelDetermined
  isPointProperty_isCriticalIn)
open CobordismGeneral.Generation (IsCentre family birthFormPart birthFormPart_mono
  birthFormPart_univ
  isPartProperty_birthFormPart isOpenCondition_axisStep isOpenCondition_birthStep
  isOpenCondition_isBeforeBirths)
open scoped Topology

noncomputable section

namespace CobordismProgram.Relative

section OnWall

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory}
  {m' : ℕ} {k' : Fin (n + 1) → ℕ} {D : FieldType (n + 1)}

/-- A centre of a piece is a centre of the family. -/
theorem isCentre_of_piece {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)} {i : ℕ}
    (hτ : Stage.IsPiece i σ τ u) {e : Bordism.Ambient (n + 1)}
    {s : Canon.TopologicalSimplex b.len} (h : IsCentre τ e s) : IsCentre σ e (u s) :=
  ⟨hτ.mem_total (e, s) h.1, fun hs ↦ h.2 (by
    rwa [Strata.verticalTangent_eq_of_isAlikeAt (Tower.isAlikeAt_of_isPiece hτ ⟨_, h.1⟩)])⟩

/-- All centres are on the wall. -/
def CentresOnWall (σ : StructuredFamily (fieldStructure D) m k a) : Prop :=
  ∀ q : σ.family.total, IsCentre σ q.1.1 q.1.2 → q.1.1.1 0 = 0

/-- So it is on pieces. -/
theorem CentresOnWall.piece {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)} {i : ℕ}
    (h : CentresOnWall σ) (hτ : Stage.IsPiece i σ τ u) : CentresOnWall τ :=
  fun q hq ↦ h ⟨(q.1.1, u q.1.2), hτ.mem_total q.1 q.2⟩ (isCentre_of_piece hτ hq)

/-- The bordisms with all centres on the wall. -/
def centresOnWallSub (D : FieldType (n + 1)) : Sub (fieldBord D) :=
  Sub.ofMem
    (fun {_ _} σ ↦ CentresOnWall (σ : StructuredFamily (fieldStructure D) _ _ _))
    (fun f σ h ↦ h.piece (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (Stage.isPiece_map 0 f σ)

/-- It contains with a family all its pieces. -/
theorem isHereditary_centresOnWallSub (i : ℕ) : Stage.IsHereditary (centresOnWallSub D) i :=
  fun _ _ _ _ _ _ _ hτ h ↦ h.piece hτ

end OnWall

variable {j : ℕ} (p : Fin (j + 2))

/-- The parts allowed at the step of births with axis `p` along the wall. -/
abbrev wallBirthPart : Tower.PartProperty (labelType (j + 2)) :=
  Tower.siteParts
    (atWall (IsCriticalIn fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)))
    (atWall (IsCriticalIn fun J : CriticalData (j + 1 + 1) ↦ J.IsBeforeBirths ((p : ℕ) + 1)))
    (birthFormPart (n := j + 1) p fun J ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ))

/-- They form a property of parts. -/
theorem isPartProperty_wallBirthPart : Tower.IsPartProperty (wallBirthPart p) :=
  Tower.IsPartProperty.siteParts
    (isPointProperty_atWall (isPointProperty_isCriticalIn (isOpenCondition_birthStep _)))
    (isPointProperty_atWall (isPointProperty_isCriticalIn (isOpenCondition_isBeforeBirths _)))
    (isPartProperty_birthFormPart (isOpenCondition_axisStep _)) birthFormPart_mono

/-- The bordisms which are one allowed part of the step. -/
abbrev wallBirthSub : Sub (fieldBord (labelType (j + 2))) :=
  Tower.singleSub (isPartProperty_wallBirthPart p)

/-- Their data on the wall are those of the step. -/
theorem wallBirthSub_le : wallBirthSub p ≤
    wallCriticalSub (n := j + 1) (isOpenCondition_birthStep (p : ℕ)) := by
  rintro _ _ σ ⟨-, W, -, hW⟩ q
  exact (hW q).2.1 q (hW q).1

/-- The bordisms with the data of the middle on the wall are among them. -/
theorem wallCriticalSub_le_wallBirthSub :
    wallCriticalSub (n := j + 1) (isOpenCondition_isBeforeBirths ((p : ℕ) + 1)) ≤ wallBirthSub p :=
  fun _ _ _ h ↦ ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦
    ⟨mem_univ _, fun q _ h0 c hc hcrit ↦ ⟨(h q h0 c hc hcrit).isAllowed,
      CobordismGeneral.Generation.isBirthSlope_of_isBeforeBirths
        (CobordismGeneral.Generation.isRegular_criticalData hc.contDiffAt_snd _)
        (h q h0 c hc hcrit)⟩,
      Or.inl fun q _ ↦ h q⟩⟩

/-- **A point with the data of the step on the wall has an allowed neighbourhood.** -/
theorem exists_wallBirthPart_nhds {m : ℕ} {k : Fin (j + 2) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (j + 2))) m k ⦋0⦌)
    (hy : ∀ q, atWall (IsCriticalIn fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) y q) (e : Bordism.Ambient (j + 2))
    (he : (e, stdSimplex.vertex 0) ∈ y.family.total) :
    ∃ W : Set (Point (j + 2) 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
      wallBirthPart p y W := by
  refine Tower.exists_siteParts_nhds
    (isPointProperty_atWall (isPointProperty_isCriticalIn (isOpenCondition_isBeforeBirths _)))
    y hy e he fun h₀ ↦ ?_
  obtain ⟨h0, h₀⟩ := not_forall.1 h₀
  obtain ⟨hc, hdata⟩ := CobordismGeneral.Generation.isCriticalIn_and_not_of_not
    (isOpenCondition_isBeforeBirths ((p : ℕ) + 1)).isKernelDetermined (hy _ h0) h₀
  exact CobordismGeneral.Generation.exists_birthFormPart_nhds y ⟨_, he⟩ hc fun c h₁ h₂ ↦
    ⟨CobordismGeneral.Generation.isBirth_of_not_isBeforeBirths (hdata c h₁ h₂).1.1
      (hdata c h₁ h₂).2, (hdata c h₁ h₂).1.2⟩

/-- **A birth is the only centre of its member** in a family with the form on all members. -/
theorem eq_of_isCentre_of_birth {m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
    {Q : CriticalData (j + 2) → Prop} (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (hform : birthFormPart (n := j + 1) p Q σ univ) {x q : σ.family.total}
    (hx : ¬ IsCriticalIn (fun J : CriticalData (j + 1 + 1) ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ x)
    (hq : IsCentre σ q.1.1 q.1.2) (hs : q.1.2 = x.1.2) : q = x := by
  obtain ⟨C⟩ := CobordismGeneral.Generation.nonempty_birthChart hform hQ fun h ↦ hx (h x)
  have hfalse : IsKernelDetermined fun _ : CriticalData (j + 1 + 1) ↦ False :=
    fun _ _ _ _ _ _ h ↦ h
  have haxis : ∀ y : σ.family.total, IsCentre σ y.1.1 y.1.2 →
      ∃ X, (X, y.1.2) ∈ CobordismGeneral.Generation.axisSet C.dom
          (CobordismGeneral.Generation.axisLine p) ∧
        deriv (fun Y ↦ C.profile (Y, y.1.2)) X = 0 ∧ C.axisPoint (X, y.1.2) = y.1.1 := by
    intro y hy
    obtain ⟨q', hq', hqy⟩ := C.exists_eq y
    obtain ⟨c, hc, hcrit⟩ := (CobordismGeneral.Generation.isCentre_iff_exists_frameChart σ y).1 hy
    have h := fun hh ↦ (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hq' hqy
      hfalse).2 hh c hc hcrit
    simp only [imp_false] at h
    obtain ⟨hax, hd⟩ := Classical.not_imp.1 fun hh ↦ h hh
    have e2 : q'.2 = y.1.2 := by rw [← hqy]; simp [inclPoint_eq]
    refine ⟨q'.1 p, ?_, ?_, ?_⟩
    · rw [← e2, CobordismGeneral.Generation.mem_axisSet, CobordismGeneral.Generation.axisLine,
        ← hax]
      exact hq'
    · rw [← e2]
      exact not_not.1 hd
    · rw [← e2, ← hqy, CobordismGeneral.Generation.BirthChart.axisPoint,
        CobordismGeneral.Generation.axisLine, ← hax]
  obtain ⟨X, hX, hX₁, hXp⟩ := haxis q hq
  obtain ⟨Y, hY, hY₁, hYp⟩ :=
    haxis x (CobordismGeneral.Generation.isCentre_of_not_isCriticalIn hx)
  have hY₂ : iteratedDeriv 2 (fun Z ↦ C.profile (Z, x.1.2)) Y = 0 := by
    obtain ⟨q', hq', hqx⟩ := C.exists_eq x
    have h := hx
    rw [C.isPatch.isCriticalIn_isBeforeBirths_iff C.smooth C.axis C.time_last hq' hqx
      (C.isCriticalIn_isAllowed hQ x), Classical.not_imp, Classical.not_imp, not_not] at h
    obtain ⟨hax, -, hd₂⟩ := h
    rw [C.iteratedDeriv_two_profile]
    have e2 : q'.2 = x.1.2 := by rw [← hqx]; simp [inclPoint_eq]
    have eX : q'.1 p = Y := by
      have h₁ := (C.time_axisPoint (s := x.1.2) hY).1
      rw [hYp, ← hqx] at h₁
      simp only [inclPoint_eq] at h₁
      exact (C.time_axis q' hq').symm.trans h₁
    rw [← e2, ← eX]
    exact hd₂
  rw [hs] at hX hX₁ hXp
  have hXY : X = Y := by
    by_contra hne
    have := (C.isFoldCurve.third x.1.2).deriv_inflection_lt hY₂
      (C.isFoldCurve.differentiable_deriv x.1.2) hne
    rw [hY₁, hX₁] at this
    exact lt_irrefl _ this
  exact Subtype.ext (Prod.ext (hXp.symm.trans (hXY ▸ hYp)) hs)

variable {C : Sub (fieldBord (labelType (j + 2)))}

/-- The bordisms of the class which are one allowed part of the step and are in its middle or have
all centres on the wall. -/
abbrev wallBirthStep (C : Sub (fieldBord (labelType (j + 2)))) :
    Sub (fieldBord (labelType (j + 2))) :=
  Sub.inter (Sub.inter (wallBirthSub p) C)
    (Sub.union (wallCriticalSub (n := j + 1) (isOpenCondition_isBeforeBirths ((p : ℕ) + 1)))
      (centresOnWallSub _))

/-- **Near each parameter all centres are on the wall or the middle holds.** -/
theorem isLocal_wallBirthStep (hCh : Stage.IsHereditary C 0) (hC : KeepsCentresOnWall C) :
    IsLocal (Sub.homOfLE (Sub.inter_le_left _ _ :
      wallBirthStep p C ≤ Sub.inter (wallBirthSub p) C)) := by
  have hsingle : ∀ {d : Local.Index (j + 2)} {m n : ℕ}
      (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n))
      {σ : ((fieldBord (labelType (j + 2))).obj d) _⦋n⦌},
      (Sub.inter (wallBirthSub p) C).Mem σ → (Sub.inter (wallBirthSub p) C).Mem
        ((Stage.fieldPullbacks (labelType (j + 2))).pull u σ) := fun {_ _ _} u {σ} h ↦
    ⟨Tower.isHereditary_singleSub _ σ _ u (Stage.isPiece_pullField 0 _ u) h.1,
      hCh σ _ u (Stage.isPiece_pullField 0 _ u) h.2⟩
  have hmid := isPointProperty_atWall (isPointProperty_isCriticalIn
    (isOpenCondition_isBeforeBirths (n := j + 1) ((p : ℕ) + 1)))
  refine isLocal_of_locally_mem (Stage.fieldPullbacks _) _
    (fun {_ _ _} u {σ} h ↦ ⟨hsingle u h.1, h.2.imp
      (fun h' ↦ Tower.isHereditary_pointSub hmid 0 σ _ u (Stage.isPiece_pullField 0 _ u) h')
      fun h' ↦ isHereditary_centresOnWallSub 0 σ _ u (Stage.isPiece_pullField 0 _ u) h'⟩)
    hsingle fun {d n} σ hσ x ↦ ?_
  let σ' : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋n⦌ := σ
  by_cases hmidx : ∀ q : σ'.family.total, q.1.2 = x →
      atWall (IsCriticalIn fun J : CriticalData (j + 1 + 1) ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ' q
  · -- near the parameter the middle holds
    let B : Set (Point (j + 2) n) := {z | IsCentre σ' z.1 z.2 ∧ ∀ hz : z ∈ σ'.family.total,
      ¬ atWall (IsCriticalIn fun J : CriticalData (j + 1 + 1) ↦ J.IsBeforeBirths ((p : ℕ) + 1))
        σ' ⟨z, hz⟩}
    have hB : IsClosed B := by
      obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hmid.isOpen σ')
      have e : B = ({z | IsCentre σ' z.1 z.2} : Set (Point (j + 2) n)) ∩ Vᶜ := by
        ext z
        refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun hzV ↦ h₂ h₁.1 ((Set.ext_iff.1 hVP ⟨z, h₁.1⟩).1 hzV)⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun hz h ↦ h₂ ((Set.ext_iff.1 hVP ⟨z, hz⟩).2 h)⟩⟩
      rw [e]
      exact (CobordismGeneral.Generation.isCompact_centres σ').isClosed.inter hV.isClosed_compl
    have hBc : IsCompact B := (CobordismGeneral.Generation.isCompact_centres σ').of_isClosed_subset
      hB fun _ h ↦ h.1
    refine ⟨(Prod.snd '' B)ᶜ, (hBc.image continuous_snd).isClosed.isOpen_compl, ?_,
      fun {l} u hu ↦ ⟨hsingle u hσ, Or.inl fun q h0 c hc hcrit ↦ ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz.2 hz.1.1 (hmidx ⟨z, hz.1.1⟩ rfl)
    · by_contra hne
      have hτ := Stage.isPiece_pullField 0 σ' u
      have hnot : ¬ atWall (IsCriticalIn fun J : CriticalData (j + 1 + 1) ↦
          J.IsBeforeBirths ((p : ℕ) + 1)) (DimensionOne.pullField (a := ⦋l⦌) u σ') q :=
        fun h ↦ hne (h h0 c hc hcrit)
      refine hu ⟨q.1.2, rfl⟩ ⟨(q.1.1, u q.1.2), ⟨isCentre_of_piece hτ
        ((CobordismGeneral.Generation.isCentre_iff_exists_frameChart _ q).2 ⟨c, hc, hcrit⟩),
        fun hz h ↦ hnot ((hmid.congr (Tower.isAlikeAt_of_isPiece hτ q)).2 h)⟩, rfl⟩
  · -- the birth is the only centre of its member
    push Not at hmidx
    obtain ⟨q₀, hq₀, hne⟩ := hmidx
    obtain ⟨h00, hne₀⟩ := not_forall.1 hne
    have hF : birthFormPart (n := j + 1) p
        (fun J ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) σ' univ :=
      ((CobordismGeneral.Generation.mem_singleSub_siteParts_iff _
        fun τ W hW ↦ birthFormPart_univ τ W hW).1 hσ.1).2.resolve_left fun h ↦ hne (h q₀ trivial)
    obtain ⟨O₀, hO₀, hO⟩ : ∃ O₀ ∈ 𝓝 q₀.1, ∀ z ∈ O₀, IsCentre σ' z.1 z.2 → z.1.1 0 = 0 := by
      have h := hC hσ.2 q₀ h00
      obtain ⟨U, hU, hUsub⟩ := (mem_nhds_subtype _ q₀ _).1 h
      exact ⟨U, hU, fun z hz hc ↦ hUsub (a := ⟨z, hc.1⟩) hz hc⟩
    obtain ⟨O', hO'sub, hO', hq₀'⟩ := mem_nhds_iff.1 hO₀
    have hBc : IsCompact (({z | IsCentre σ' z.1 z.2} : Set (Point (j + 2) n)) ∩ O'ᶜ) :=
      (CobordismGeneral.Generation.isCompact_centres σ').inter_right hO'.isClosed_compl
    refine ⟨(Prod.snd '' (({z | IsCentre σ' z.1 z.2} : Set (Point (j + 2) n)) ∩ O'ᶜ))ᶜ,
      (hBc.image continuous_snd).isClosed.isOpen_compl, ?_,
      fun {l} u hu ↦ ⟨hsingle u hσ, Or.inr fun q hq ↦ ?_⟩⟩
    · rintro ⟨z, ⟨hz, hzO⟩, hzx⟩
      have := eq_of_isCentre_of_birth p (fun _ h ↦ h.1) hF hne₀ (q := ⟨z, hz.1⟩) hz
        (hzx.trans hq₀.symm)
      exact hzO (by rw [show z = q₀.1 from congrArg Subtype.val this]; exact hq₀')
    · have hc := isCentre_of_piece (Stage.isPiece_pullField 0 σ' u) hq
      by_contra h0
      exact hu ⟨q.1.2, rfl⟩ ⟨(q.1.1, u q.1.2), ⟨hc, fun h ↦ h0 (hO _ (hO'sub h) hc)⟩, rfl⟩

end CobordismProgram.Relative
