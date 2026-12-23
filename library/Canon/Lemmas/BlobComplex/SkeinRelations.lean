/-
Blob diagrams with one blob and the relations of the skein module.
-/
import Canon.BlobComplex.BlobComplex

/-!
# One blob gives the skein relations

Whether a field glues along a gluing decomposition, and the boundary value of the glued field,
depend only on the boundary value of the field.  So a local relation glued to a field either has
one boundary value or vanishes, and the labels of the diagrams with one blob span exactly the
relations of the skein module.

## Main results

* `BlobComplex.SystemOfFields.bd_glueAlong_congr`: gluing depends on the boundary value only.
* `BlobComplex.SystemOfFields.LocalRelations.blobLabels_zero`: diagrams without blobs.
* `BlobComplex.SystemOfFields.LocalRelations.blobLabels_one_le`,
  `BlobComplex.SystemOfFields.LocalRelations.skeinRelations_le_iSup`: diagrams with one blob.
-/

open Set

universe w

noncomputable section

namespace BlobComplex

/-- The map of a decomposition preceded by a homeomorphism. -/
theorem GluingSequence.proj_homeo_append : ∀ {k : ℕ} {X Z W : Manifold k} (e : X ≃ₜ Z)
    (d : GluingSequence Z W) (x : X), ((GluingSequence.homeo e).append d).proj x = d.proj (e x)
  | _, _, _, _, _, .homeo _, _ => rfl
  | _, _, _, _, _, .glue _ _, _ => rfl

namespace SystemOfFields

variable {N : ℕ} (S : SystemOfFields N)

/-- Gluing along a decomposition preceded by a homeomorphism. -/
theorem glueAlong_homeo_append : ∀ {k : ℕ} {X Z W : Manifold k} (e : X ≃ₜ Z)
    (d : GluingSequence Z W) (x : S.Field X),
    S.glueAlong ((GluingSequence.homeo e).append d) x = S.glueAlong d (S.map e x)
  | _, _, _, _, e, .homeo e', x => congrArg some (S.map_trans e e' x)
  | _, _, _, W, e, .glue (Z := Y) g h, x => by
    show (S.glue (g.precomp e) x).bind _ = (S.glue g (S.map e x)).bind _
    congr 1
    rw [S.glue_map (g.precomp e) g e (Homeomorph.refl Y) (fun p => rfl) x]
    cases S.glue (g.precomp e) x with
    | none => rfl
    | some w => exact congrArg some (S.map_refl Y w).symm

/-- Gluing through a stage. -/
theorem glueAlong_stage {k : ℕ} {X W Z : Manifold k} {h : GluingSequence X W}
    {d₁ : GluingSequence X Z} {d₂ : GluingSequence Z W} (H : h.IsStage d₁ d₂) :
    ∀ a, S.glueAlong h a = (S.glueAlong d₁ a).bind (S.glueAlong d₂) := by
  induction H with
  | here h => exact fun a => by rw [S.glueAlong_refl]; rfl
  | later g H ih =>
    intro a
    show (S.glue g a).bind _ = ((S.glue g a).bind _).bind _
    rw [Option.bind_assoc]
    exact Option.bind_congr fun b _ => ih b

/-- Whether a field glues along a decomposition, and with which boundary value, depends only on
its boundary value. -/
theorem bd_glueAlong_congr : ∀ {k : ℕ} {X W : Manifold (k + 1)} (h : GluingSequence X W)
    (x y : S.Field X) (w : S.Field W), S.bd x = S.bd y → S.glueAlong h x = some w →
      ∃ w', S.glueAlong h y = some w' ∧ S.bd w = S.bd w'
  | _, _, _, .homeo e, x, y, w, hxy, hw => by
    obtain rfl : S.map e x = w := Option.some.inj hw
    exact ⟨_, rfl, by rw [S.bd_map, S.bd_map, hxy]⟩
  | _, _, _, .glue g h, x, y, w, hxy, hw => by
    obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨z', hz', hbd⟩ := S.bd_glue_congr g x y z hxy hz
    obtain ⟨w', hw', hbd'⟩ := bd_glueAlong_congr h z z' w hbd hw
    exact ⟨w', Option.bind_eq_some_iff.2 ⟨z', hz', hw'⟩, hbd'⟩

variable (K : Type w) [CommRing K]

/-- The terms of a glued combination are glued terms. -/
theorem exists_of_mem_support_glueLinear {k : ℕ} {X W : Manifold k} {h : GluingSequence X W}
    {z : S.LinearFields K X} {w : S.Field W} (hw : w ∈ (S.glueLinear K h z).support) :
    ∃ a ∈ z.support, S.glueAlong h a = some w := by
  classical
  rw [glueLinear, Finsupp.linearCombination_apply, Finsupp.sum] at hw
  obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw)
  refine ⟨a, ha, ?_⟩
  have hw' := Finsupp.support_smul hw
  cases hc : S.glueAlong h a with
  | none => simp [hc] at hw'
  | some v =>
    simp only [hc, Option.elim_some] at hw'
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hw')]

/-- A combination on a disjoint union is the sum over the fields on the second piece. -/
theorem exists_eq_sum_withField {k : ℕ} {P R : Manifold k} (z : S.LinearFields K (P.sum R)) :
    ∃ F : Finset (S.Field R), z = ∑ r ∈ F, S.withField K r (S.slice K r z) := by
  classical
  refine ⟨z.support.image fun s => ((S.sumEquiv P R).symm s).2, Finsupp.ext fun s => ?_⟩
  obtain ⟨⟨p₀, r₀⟩, rfl⟩ := (S.sumEquiv P R).surjective s
  have hinj : ∀ r, Function.Injective fun p => S.sumEquiv P R (p, r) := fun r a b hab =>
    (Prod.ext_iff.1 ((S.sumEquiv P R).injective hab)).1
  symm
  refine (Finsupp.finsetSum_apply _ _ _).trans ((Finset.sum_eq_single r₀ ?_ ?_).trans ?_)
  · intro r _ hr
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨p, hp⟩
    exact hr (Prod.ext_iff.1 ((S.sumEquiv P R).injective hp)).2
  · intro hr
    refine (Finsupp.mapDomain_apply (hinj r₀) _ p₀).trans
      (Finsupp.notMem_support_iff.1 fun hs => ?_)
    have hs' : S.sumEquiv P R (p₀, r₀) ∈ z.support :=
      Finsupp.mem_support_iff.2 (Finsupp.mem_support_iff.1 hs :)
    exact hr (Finset.mem_image.2 ⟨_, hs', by simp⟩)
  · exact Finsupp.mapDomain_apply (hinj r₀) _ p₀

namespace LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w}

section CommRing

variable [CommRing K] (U : S.LocalRelations K) (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- A local relation glued to a field, cut down to one boundary value, is a skein relation. -/
theorem filter_glueLinear_withField_mem {P R : Manifold (n + 1)} (hP : P.IsBall)
    (h : GluingSequence (P.sum R) M) (hinj : Function.Injective fun p => h.proj (Sum.inl p))
    (r : S.Field R) {b : S.Field P.boundary} {u : S.LinearFields K P} (hu : u ∈ U.rel P hP b)
    [DecidablePred fun w : S.Field M => S.bd w = c] :
    (S.glueLinear K h (S.withField K r u)).filter (fun w => S.bd w = c) ∈
      U.skeinRelations M c := by
  classical
  set y := S.glueLinear K h (S.withField K r u)
  have hub : ∀ p ∈ u.support, S.bd p = b := fun p hp =>
    (Finsupp.mem_supported K u).1 (U.rel_le P hP b hu) hp
  have hbd : ∀ w ∈ y.support, ∀ w' ∈ y.support, S.bd w = S.bd w' := by
    intro w hw w' hw'
    obtain ⟨a, ha, hw⟩ := S.exists_of_mem_support_glueLinear K hw
    obtain ⟨a', ha', hw'⟩ := S.exists_of_mem_support_glueLinear K hw'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha')
    have hpp : S.bd (S.sumEquiv P R (p, r)) = S.bd (S.sumEquiv P R (p', r)) := by
      rw [S.bd_sumEquiv, S.bd_sumEquiv, hub p hp, hub p' hp']
    obtain ⟨v, hv, hbd⟩ := S.bd_glueAlong_congr h _ _ w hpp hw
    obtain rfl : v = w' := Option.some.inj (hv.symm.trans hw')
    exact hbd
  by_cases hc : ∃ w ∈ y.support, S.bd w = c
  · obtain ⟨w, hw, hwc⟩ := hc
    have hall : ∀ v ∈ y.support, S.bd v = c := fun v hv => (hbd v hv w hw).trans hwc
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun v hv => hall v (Finsupp.mem_support_iff.2 hv)]
    exact Submodule.subset_span
      ⟨(Finsupp.mem_supported K y).2 fun v hv => hall v hv, P, R, hP, h, hinj, b, u, r, hu, rfl⟩
  · push Not at hc
    rw [(Finsupp.filter_eq_zero_iff _ _).2 fun v hv => by_contra fun hv' =>
      hc v (Finsupp.mem_support_iff.2 hv') hv]
    exact zero_mem _

/-- Every skein relation is a sum of fields of diagrams with one blob.  The coefficients are in any
commutative ring, so the fields of `blobLabels` are written out. -/
theorem skeinRelations_le_iSup :
    U.skeinRelations M c ≤ ⨆ B : Fin 1 → Set M, Submodule.span K {x | x ∈ S.withBoundary K M c ∧
      Function.Injective B ∧ ∃ (M₀ : Manifold (n + 1)) (h : GluingSequence M₀ M)
        (y : S.LinearFields K M₀), IsCompatible h B ∧ (∀ a ∈ y.support, (S.glueAlong h a).isSome) ∧
          x = S.glueLinear K h y ∧ ∀ i, IsTwigBlob B i →
            ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
              (e : P.sum R ≃ₜ Z) (hP : P.IsBall), IsBlobAt h (B i) d₁ d₂ e ∧
                S.glueLinear K d₁ y ∈ S.restrictionMem K U.rel hP e} := by
  classical
  refine Submodule.span_le.2 ?_
  rintro y ⟨hy, P, R, hP, h, hinj, b, u, r, hu, rfl⟩
  set z := S.withField K r u
  set B : Fin 1 → Set M := fun _ => range fun p => h.proj (Sum.inl p)
  by_cases hglue : ∀ a ∈ z.support, (S.glueAlong h a).isSome
  · refine Submodule.mem_iSup_of_mem B (Submodule.subset_span
      ⟨hy, fun i j _ => Subsingleton.elim i j, P.sum R, h, z, fun i => ?_, hglue, rfl,
        fun i _ => ?_⟩)
    · exact ⟨P.sum R, P, R, .homeo (Homeomorph.refl _), h, Homeomorph.refl _,
        .here h, hP, hinj, rfl⟩
    · refine ⟨P.sum R, P, R, .homeo (Homeomorph.refl _), h, Homeomorph.refl _, hP,
        ⟨.here h, hP, hinj, rfl⟩, ?_⟩
      have hid : S.glueLinear K (.homeo (Homeomorph.refl (P.sum R))) z = z := by
        rw [glueLinear, Finsupp.linearCombination_apply]
        simp [S.glueAlong_refl]
      rw [hid]
      refine (Submodule.mem_iInf _).2 fun r' => ?_
      have hmap : S.mapLinear K (Homeomorph.refl (P.sum R)).symm z = z := by
        show Finsupp.mapDomain _ _ = _
        convert Finsupp.mapDomain_id using 2
        funext a
        exact S.map_refl _ a
      rw [Submodule.mem_comap, LinearMap.comp_apply, hmap]
      by_cases hr : r' = r
      · subst hr
        have hu' : S.slice K r' z = u := Finsupp.ext fun p => Finsupp.mapDomain_apply
          (fun a b hab => (Prod.ext_iff.1 ((S.sumEquiv P R).injective hab)).1) u p
        rw [hu']
        exact Submodule.mem_iSup_of_mem (p := fun b => U.rel P hP b) b hu
      · suffices h0 : S.slice K r' z = 0 by rw [h0]; exact zero_mem _
        refine Finsupp.ext fun p => Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨q, hq⟩
        exact hr (Prod.ext_iff.1 ((S.sumEquiv P R).injective hq)).2.symm
  · suffices h0 : S.glueLinear K h z = 0 by rw [h0]; exact zero_mem _
    push Not at hglue
    obtain ⟨a, ha, hna⟩ := hglue
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun w hw => ?_)
    obtain ⟨a', ha', hw⟩ := S.exists_of_mem_support_glueLinear K hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha')
    have hub : ∀ p ∈ u.support, S.bd p = b := fun p hp =>
      (Finsupp.mem_supported K u).1 (U.rel_le P hP b hu) hp
    obtain ⟨v, hv, -⟩ := S.bd_glueAlong_congr h _ (S.sumEquiv P R (p, r)) w
      (by rw [S.bd_sumEquiv, S.bd_sumEquiv, hub p hp, hub p' hp']) hw
    simp [hv] at hna

end CommRing

variable [_root_.Field K] (U : S.LocalRelations K) (M : Manifold (n + 1))
  (c : S.Field M.boundary)

/-- The diagrams without blobs are the combinations of fields with the boundary value. -/
theorem blobLabels_zero (B : Fin 0 → Set M) : U.blobLabels M c B = S.withBoundary K M c := by
  refine le_antisymm (U.blobLabels_le_withBoundary M c B) fun x hx => Submodule.subset_span ?_
  refine ⟨hx, fun i => i.elim0, M, .homeo (Homeomorph.refl M), x, fun i => i.elim0,
    fun a _ => by rw [S.glueAlong_refl]; rfl, ?_, fun i => i.elim0⟩
  rw [glueLinear, Finsupp.linearCombination_apply]
  simp [S.glueAlong_refl]

/-- The fields of a diagram with one blob are skein relations. -/
theorem blobLabels_one_le (B : Fin 1 → Set M) : U.blobLabels M c B ≤ U.skeinRelations M c := by
  classical
  refine Submodule.span_le.2 ?_
  rintro x ⟨hc, -, M₀, h, y, -, -, rfl, htwig⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, ⟨hstage, -, hinj, -⟩, hmem⟩ :=
    htwig 0 fun j => by rw [Subsingleton.elim j 0]; exact fun hs => hs.ne rfl
  set d : GluingSequence (P.sum R) M := (GluingSequence.homeo e).append d₂
  have hdinj : Function.Injective fun p => d.proj (Sum.inl p) := fun p q hpq =>
    hinj ((GluingSequence.proj_homeo_append e d₂ _).symm.trans
      (hpq.trans (GluingSequence.proj_homeo_append e d₂ _)))
  set z := S.mapLinear K e.symm (S.glueLinear K d₁ y)
  have hz : S.glueLinear K h y = S.glueLinear K d z := by
    rw [glueLinear_of_bind (S.glueAlong_stage hstage), LinearMap.comp_apply]
    have he : S.mapLinear K e z = S.glueLinear K d₁ y := by
      show Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
      rw [← Finsupp.mapDomain_comp]
      convert Finsupp.mapDomain_id using 2
      funext a
      rw [Function.comp_apply, ← S.map_trans, Homeomorph.symm_trans_self, S.map_refl]
      rfl
    rw [← he]
    have key : S.glueLinear K d₂ ∘ₗ S.mapLinear K e = S.glueLinear K d := by
      refine Finsupp.lhom_ext fun a t => ?_
      simp [glueLinear, d, S.glueAlong_homeo_append]
    exact LinearMap.congr_fun key z
  obtain ⟨F, hF⟩ := S.exists_eq_sum_withField K z
  have hfilter : S.glueLinear K h y = (S.glueLinear K h y).filter (fun w => S.bd w = c) :=
    ((Finsupp.filter_eq_self_iff _ _).2 fun v hv =>
      (Finsupp.mem_supported K _).1 hc (Finsupp.mem_support_iff.2 hv)).symm
  rw [SetLike.mem_coe, hfilter, hz, hF, map_sum, Finsupp.filter_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hr : S.slice K r z ∈ ⨆ b, U.rel P hP b := (Submodule.mem_iInf _).1 hmem r
  generalize S.slice K r z = u at hr ⊢
  induction hr using Submodule.iSup_induction' with
  | mem b u hu => exact U.filter_glueLinear_withField_mem M c hP d hdinj r hu
  | zero => rw [map_zero, map_zero, Finsupp.filter_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add, map_add, Finsupp.filter_add]; exact add_mem hu hv

end LocalRelations

end SystemOfFields

end BlobComplex

end
