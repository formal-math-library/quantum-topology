/-
The whole ball as an outermost blob.
-/
import Canon.BlobComplex.Action
import Canon.Lemmas.BlobComplex.SkeinRelations
import Canon.Lemmas.FieldTheoryResults.BlobAction.EmptySummand

/-!
# The whole ball as a blob

On a ball the whole ball can be added to every diagram as an outermost blob, and the diagrams on
one blob have the local relations of the ball as their fields.

## Main results

* `FieldTheoryResults.BlobAction.gluedBlobLabels_le_consWholeBall`: adding the whole ball.
* `FieldTheoryResults.BlobAction.gluedBlobLabels_one_le_rel`, `FieldTheoryResults.BlobAction.rel_le_gluedBlobLabels`:
  one blob on a ball carries exactly the local relations.
-/

open Set BlobComplex BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  {M : Manifold (n + 1)} {c : S.Field M.boundary}

/-- The whole manifold as a blob. -/
def wholeBall (M : Manifold (n + 1)) : GluedBlob M := parametrisations (P := M) fun x => x

/-- A homeomorphism keeps the whole manifold as a blob. -/
theorem pushBlob_wholeBall {M' : Manifold (n + 1)} (e : M ≃ₜ M') :
    pushBlob (⟨e, e.continuous⟩ : C(M, M')) (wholeBall M) = wholeBall M' := by
  rw [wholeBall, pushBlob_parametrisations (g := fun x => x) _ continuous_id]
  ext b
  refine ⟨fun ⟨φ, hb⟩ => ⟨φ.trans e, hb⟩, fun ⟨φ, hb⟩ => ⟨φ.trans e.symm, hb.trans ?_⟩⟩
  funext x
  exact (e.apply_symm_apply _).symm

/-- A decomposition has its last manifold as a stage. -/
theorem exists_lastStage : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W),
    ∃ (Z : Manifold k) (d₁ : GluingSequence X Z) (e : Z ≃ₜ W), h.IsStage d₁ (.homeo e)
  | _, X, _, .homeo e => ⟨X, _, e, .here _⟩
  | _, _, _, .glue g h =>
    let ⟨Z, d₁, e, he⟩ := exists_lastStage h
    ⟨Z, .glue g d₁, e, .later g he⟩

/-- A tuple with a repeated blob has no fields. -/
theorem gluedBlobLabels_eq_bot {m : ℕ} (B : Fin m → GluedBlob M) (h : ¬Function.Injective B) :
    U.gluedBlobLabels M c B = ⊥ :=
  eq_bot_iff.2 (Submodule.span_le.2 fun _ hx => absurd hx.2.1 h)

/-- On a ball a diagram stays one when the whole ball is added as an outermost blob. -/
theorem gluedBlobLabels_le_consWholeBall (hM : M.IsBall) {m : ℕ}
    (B : Fin (m + 1) → GluedBlob M) (ha : wholeBall M ∉ range B) :
    U.gluedBlobLabels M c B ≤ U.gluedBlobLabels M c (Fin.cons (wholeBall M) B) := by
  refine Submodule.span_mono fun x hx => ?_
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hxy, htwig⟩ := hx
  obtain ⟨Zl, dl, el, hstage⟩ := exists_lastStage h
  let e₀ : M.sum (noPointsManifold (n + 1)) ≃ₜ Zl := (sumEmptyHomeo M).trans el.symm
  have hat : IsGluedBlobAt h (wholeBall M) dl (.homeo el) e₀ :=
    ⟨hstage, hM, congrArg (parametrisations (P := M) (M := M))
      (funext fun p => (el.apply_symm_apply p).symm)⟩
  have hsupp : blobSupport (wholeBall M) = univ :=
    (blobSupport_parametrisations hM continuous_id).trans range_id
  refine ⟨hc, Fin.cons_injective_iff.2 ⟨ha, hB⟩, M₀, h, y,
    fun i => Fin.cases ⟨_, _, _, _, _, _, hat⟩ hh i, hy, hxy, fun i hi => ?_⟩
  induction i using Fin.cases with
  | succ i => exact htwig i fun j hj => hi j.succ (by simpa using hj)
  | zero =>
    have h0 : IsTwigBlob (fun j => blobSupport (B j)) 0 := fun j hj => hi j.succ (by
      simpa [hsupp] using hj.trans_subset (subset_univ _))
    obtain ⟨Z, P, R, d₁, d₂, e, hP, hatB, hmem⟩ := htwig 0 h0
    let d : GluingSequence Z Zl := d₂.append (.homeo el.symm)
    refine ⟨Zl, M, noPointsManifold (n + 1), dl, .homeo el, e₀, hM, hat, ?_⟩
    have hd : ∀ a, S.glueAlong dl a = (S.glueAlong d₁ a).bind (S.glueAlong d) := fun a => by
      have h₁ := (S.glueAlong_stage hstage a).symm.trans (S.glueAlong_stage hatB.1 a)
      have h₂ : ∀ b, S.glueAlong d b =
          (S.glueAlong d₂ b).bind (S.glueAlong (.homeo el.symm)) :=
        fun b => S.glueAlong_append d₂ _ b
      rw [funext h₂, ← Option.bind_assoc, ← h₁, Option.bind_assoc]
      cases S.glueAlong dl a with
      | none => rfl
      | some b =>
        show some b = (some (S.map el b)).bind fun v => some (S.map el.symm v)
        rw [Option.bind_some, ← S.map_trans, Homeomorph.self_trans_symm, S.map_refl]
    rw [glueLinear_of_bind hd, LinearMap.comp_apply]
    refine U.map_restrictionMem_le hP hM e e₀ d (fun p => ?_) (Submodule.mem_map_of_mem hmem)
    obtain ⟨v | v, hv⟩ := e₀.surjective (d.proj (e (Sum.inl p)))
    exacts [⟨v, hv⟩, v.elim]

/-- The coefficient of the field on `∅` in a combination on `M ⊔ ∅` is the combination on `M`. -/
theorem slice_mapLinear_sumEmptyHomeo (r : S.Field (noPointsManifold (n + 1)))
    (u : S.LinearFields K M) :
    S.slice K r (S.mapLinear K (sumEmptyHomeo M).symm u) = u := by
  rw [eq_emptyField S le_rfl r]
  refine Finsupp.ext fun p => ?_
  have hp : S.sumEquiv M (noPointsManifold (n + 1)) (p, emptyField S le_rfl) =
      S.map (sumEmptyHomeo M).symm p := by
    conv_rhs => rw [← map_sumEmptyHomeo S le_rfl M p]
    rw [← S.map_trans, Homeomorph.self_trans_symm, S.map_refl]
  show Finsupp.mapDomain (S.map (sumEmptyHomeo M).symm) u
    (S.sumEquiv M (noPointsManifold (n + 1)) (p, emptyField S le_rfl)) = u p
  rw [hp]
  exact Finsupp.mapDomain_apply (S.map (sumEmptyHomeo M).symm).injective u p

/-- A combination in the sum of the relations over all boundary values, with one boundary value,
is a relation with that boundary value. -/
theorem mem_rel_of_mem_iSup (hM : M.IsBall) {u : S.LinearFields K M}
    (hu : u ∈ ⨆ b, U.rel M hM b) (hc : u ∈ S.withBoundary K M c) : u ∈ U.rel M hM c := by
  classical
  have key : u.filter (fun w => S.bd w = c) ∈ U.rel M hM c := by
    clear hc
    induction hu using Submodule.iSup_induction' with
    | mem b u hu =>
      have hub : ∀ w, u w ≠ 0 → S.bd w = b := fun w hw =>
        U.rel_le M hM b hu (Finsupp.mem_support_iff.2 hw)
      by_cases hb : b = c
      · subst hb
        rw [(Finsupp.filter_eq_self_iff _ _).2 hub]
        exact hu
      · rw [(Finsupp.filter_eq_zero_iff _ _).2 fun w hw => by_contra fun hne =>
          hb ((hub w hne).symm.trans hw)]
        exact zero_mem _
    | zero => rw [Finsupp.filter_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [Finsupp.filter_add]; exact add_mem hu hv
  have hall : ∀ w, u w ≠ 0 → S.bd w = c := fun w hw => hc (Finsupp.mem_support_iff.2 hw)
  rwa [(Finsupp.filter_eq_self_iff _ _).2 hall] at key

/-- The fields of a diagram with one blob on a ball are local relations. -/
theorem gluedBlobLabels_one_le_rel (hM : M.IsBall) (B : Fin 1 → GluedBlob M) :
    U.gluedBlobLabels M c B ≤ U.rel M hM c := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨hc, -, M₀, h, y, -, -, hxy, htwig⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ :=
    htwig 0 fun j => by rw [Subsingleton.elim j 0]; exact fun hs => hs.ne rfl
  have hx : x ∈ S.restrictionMem K U.rel hM (sumEmptyHomeo M) := by
    rw [hxy, glueLinear_of_bind (S.glueAlong_stage hat.1), LinearMap.comp_apply]
    refine U.map_restrictionMem_le hP hM e _ d₂ (fun p => ⟨d₂.proj (e (Sum.inl p)), rfl⟩)
      (Submodule.mem_map_of_mem hmem)
  have hs := (Submodule.mem_iInf _).1 hx (emptyField S le_rfl)
  rw [Submodule.mem_comap, LinearMap.comp_apply, slice_mapLinear_sumEmptyHomeo] at hs
  exact mem_rel_of_mem_iSup U hM hs hc

/-- A local relation of a ball is the field of a diagram with the whole ball as its blob. -/
theorem rel_le_gluedBlobLabels (hM : M.IsBall) :
    U.rel M hM c ≤ U.gluedBlobLabels M c ![wholeBall M] := by
  intro u hu
  have hat : IsGluedBlobAt (.homeo (Homeomorph.refl M)) (wholeBall M)
      (.homeo (Homeomorph.refl M)) (.homeo (Homeomorph.refl M)) (sumEmptyHomeo M) :=
    ⟨.here _, hM, rfl⟩
  have hid : S.glueLinear K (.homeo (Homeomorph.refl M)) u = u := by
    rw [glueLinear, Finsupp.linearCombination_apply]
    simp [S.glueAlong_refl]
  refine Submodule.subset_span ⟨U.rel_le M hM c hu, Function.injective_of_subsingleton _, M,
    .homeo (Homeomorph.refl M), u, fun i => ⟨M, M, noPointsManifold (n + 1),
      .homeo (Homeomorph.refl M), .homeo (Homeomorph.refl M), sumEmptyHomeo M, ?_⟩,
    fun a _ => rfl, hid.symm, fun i _ => ⟨M, M, noPointsManifold (n + 1),
      .homeo (Homeomorph.refl M), .homeo (Homeomorph.refl M), sumEmptyHomeo M, hM, ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]; exact hat
  · rw [Subsingleton.elim i 0]; exact hat
  · refine (Submodule.mem_iInf _).2 fun r => ?_
    rw [Submodule.mem_comap, LinearMap.comp_apply, hid, slice_mapLinear_sumEmptyHomeo]
    exact Submodule.mem_iSup_of_mem c hu

end FieldTheoryResults.BlobAction

end
