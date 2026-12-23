import Canon.BlobComplex.SkeinModule
import Canon.BlobComplex.Configuration.Sanity
import Canon.BlobComplex.LocalRelations.Sanity
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.BlobComplex.SkeinRelations

/-!
# Tests for the skein module

* For maps to a discrete space homotopic maps are equal, so there are no relations and the skein
  module is the module of all combinations; with one target point it is the ground ring.
* On a ball homotopic maps have the same class in the skein module.
* A local relation glued from an embedded ball vanishes, also when the manifold is no ball: on a
  disjoint union a homotopy on one ball does not change the class.
* A relation on a half of the circle counts: with all combinations as relations the circle has no
  skein module.
* The coefficient sum vanishes on the relations, so no field becomes zero.
* The ball of a relation is embedded: two maps of the circle related in one step agree somewhere
  outside it, so at two points at least.
-/

noncomputable section

open Finsupp (single)
open Set Topology

namespace BlobComplex.SkeinModuleSanity

open LocalRelationsSanity FieldsSanity MapModel ConfigurationSanity

variable {T : Type} [TopologicalSpace T] [T2Space T] {n : ℕ} {K : Type} [CommRing K]
  {M : Manifold (n + 1)} (c : (S T n).Field M.boundary)

/-- Homotopic maps on a ball have the same class. -/
theorem skeinMk_eq_of_rel (hM : M.IsBall) {f g : (S T n).Field M} (hf : (S T n).bd f = c)
    (h : Rel f g) :
    (homotopic T n K).skeinMk M c ⟨single f 1, Finsupp.single_mem_supported K 1 hf⟩ =
      (homotopic T n K).skeinMk M c
        ⟨single g 1, Finsupp.single_mem_supported K 1
          (show (S T n).bd g = c from h.bd_eq.symm.trans hf)⟩ := by
  refine (Submodule.Quotient.eq _).2 ?_
  show single f 1 - single g 1 ∈ (homotopic T n K).skeinRelations M c
  let r : (S T n).Field (empty (n + 1)) := ⟨⟨Empty.elim, continuous_of_discreteTopology (α := Empty)⟩, le_rfl⟩
  refine Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported K 1 hf)
    (Finsupp.single_mem_supported K 1 (show (S T n).bd g = c from h.bd_eq.symm.trans hf)),
    M, empty (n + 1), hM, .homeo (sumEmpty M), fun _ _ e => e, (S T n).bd f,
    single f 1 - single g 1, r, sub_mem_homotopic K hM h, ?_⟩
  have key : ∀ u : (S T n).Field M,
      (S T n).glueLinear K (.homeo (sumEmpty M)) ((S T n).withField K r (single u 1)) =
        single u 1 := fun u => by
    simp only [SystemOfFields.glueLinear, SystemOfFields.withField, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
    show single ((S T n).map (sumEmpty M) ((S T n).sumEquiv M (empty (n + 1)) (u, r))) 1 = _
    congr 1
  rw [map_sub, map_sub, key, key]

/-- A local relation glued from an embedded ball to any field on the rest vanishes in the skein
module. -/
theorem skeinMk_glued_eq_zero {m : ℕ} {S' : SystemOfFields (m + 1)} {K' : Type} [CommRing K']
    (U : S'.LocalRelations K') {N P R : Manifold (m + 1)} (d : S'.Field N.boundary) (hP : P.IsBall)
    (h : GluingSequence (P.sum R) N) (hinj : Function.Injective fun p => h.proj (Sum.inl p))
    {b : S'.Field P.boundary} {u : S'.LinearFields K' P} (r : S'.Field R) (hu : u ∈ U.rel P hP b)
    (hy : S'.glueLinear K' h (S'.withField K' r u) ∈ S'.withBoundary K' N d) :
    U.skeinMk N d ⟨_, hy⟩ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨hy, P, R, hP, h, hinj, b, u, r, hu, rfl⟩)

/-- If every combination on a ball is a relation, a manifold with a ball as a component has no
skein module: one relation beside any field on the rest kills everything. -/
theorem subsingleton_skeinModule_sum {m : ℕ} {S' : SystemOfFields (m + 1)} {K' : Type}
    [CommRing K'] (U : S'.LocalRelations K') {P R : Manifold (m + 1)} (hP : P.IsBall)
    (hU : ∀ B hB b, U.rel B hB b = S'.withBoundary K' B b) (d : S'.Field (P.sum R).boundary) :
    Subsingleton (U.SkeinModule (P.sum R) d) := by
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine (Submodule.Quotient.mk_eq_zero _).2 (?_ : x ∈ U.skeinRelations (P.sum R) d)
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hd : S'.bd w = d := (Finsupp.mem_supported K' x).1 hx hw
  obtain ⟨⟨p, r⟩, rfl⟩ := (S'.sumEquiv P R).surjective w
  have h1 : S'.glueLinear K' (.homeo (Homeomorph.refl (P.sum R))) (S'.withField K' r (single p 1)) =
      single (S'.sumEquiv P R (p, r)) 1 := by
    simp [SystemOfFields.glueLinear, SystemOfFields.withField, SystemOfFields.glueAlong_refl]
  rw [← Finsupp.smul_single_one]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Finsupp.single_mem_supported K' 1 hd, P, R,
    hP, .homeo (Homeomorph.refl _), Sum.inl_injective, S'.bd p, single p 1, r, ?_, h1.symm⟩)
  rw [hU]
  exact Finsupp.single_mem_supported K' 1 rfl

/-- On a disjoint union, a homotopy of the map on one ball does not change the class. -/
theorem skeinMk_sum_eq {P R : Manifold (n + 1)} (hP : P.IsBall) {f g : (S T n).Field P}
    (h : Rel f g) (r : (S T n).Field R) :
    (homotopic T n K).skeinMk (P.sum R) ((S T n).bd ((S T n).sumEquiv P R (f, r)))
        ⟨single ((S T n).sumEquiv P R (f, r)) 1, Finsupp.single_mem_supported K 1 rfl⟩ =
      (homotopic T n K).skeinMk (P.sum R) ((S T n).bd ((S T n).sumEquiv P R (f, r)))
        ⟨single ((S T n).sumEquiv P R (g, r)) 1, Finsupp.single_mem_supported K 1
          (show (S T n).bd ((S T n).sumEquiv P R (g, r)) = _ by
            rw [SystemOfFields.bd_sumEquiv, SystemOfFields.bd_sumEquiv, h.bd_eq])⟩ := by
  have hbd : (S T n).bd ((S T n).sumEquiv P R (g, r)) =
      (S T n).bd ((S T n).sumEquiv P R (f, r)) := by
    rw [SystemOfFields.bd_sumEquiv, SystemOfFields.bd_sumEquiv, h.bd_eq]
  have key : (S T n).glueLinear K (.homeo (Homeomorph.refl (P.sum R)))
        ((S T n).withField K r (single f 1 - single g 1)) =
      single ((S T n).sumEquiv P R (f, r)) 1 - single ((S T n).sumEquiv P R (g, r)) 1 := by
    simp [SystemOfFields.glueLinear, SystemOfFields.withField, SystemOfFields.glueAlong_refl,
      Finsupp.mapDomain_sub]
  refine (Submodule.Quotient.eq _).2 ?_
  show single _ 1 - single _ 1 ∈ (homotopic T n K).skeinRelations (P.sum R) _
  exact Submodule.subset_span ⟨sub_mem (Finsupp.single_mem_supported K 1 rfl)
    (Finsupp.single_mem_supported K 1 hbd), P, R, hP, .homeo (Homeomorph.refl _),
    Sum.inl_injective, (S T n).bd f, single f 1 - single g 1, r, sub_mem_homotopic K hP h,
    key.symm⟩

omit [T2Space T] in
/-- Fields equal at the boundary glue along a decomposition together. -/
theorem exists_glueAlong {X W : Manifold (n + 1)} (h : GluingSequence X W) {f g : (S T n).Field X}
    (hb : ∀ x ∈ bdry X, f.1 x = g.1 x) {w : (S T n).Field W}
    (hf : (S T n).glueAlong h f = some w) : ∃ w', (S T n).glueAlong h g = some w' := by
  have hf := (glueAlong_eq_some h f w).1 hf
  have hg : ∀ a b, h.proj a = h.proj b → g.1 a = g.1 b := fun a b hab => by
    by_cases ha : a ∈ bdry X
    · by_cases hb' : b ∈ bdry X
      · rw [← hb a ha, ← hb b hb', ← hf, ← hf, hab]
      · rw [h.eq_of_proj_eq hb' hab.symm]
    · rw [h.eq_of_proj_eq ha hab]
  have hq : IsQuotientMap h.proj :=
    h.proj.continuous.isClosedMap.isQuotientMap h.proj.continuous h.proj_surjective
  exact ⟨⟨hq.lift g.1 fun a b => hg a b, g.2⟩, (glueAlong_eq_some h g _).2 fun x =>
    ContinuousMap.congr_fun (hq.lift_comp g.1 fun a b => hg a b) x⟩

omit [T2Space T] in
/-- Homotopic maps on a component glue together. -/
theorem exists_glueAlong_sum {P R : Manifold (n + 1)} (h : GluingSequence (P.sum R) M)
    {a b : (S T n).Field P} (hab : Rel a b) (r : (S T n).Field R) {w : (S T n).Field M}
    (ha : (S T n).glueAlong h ((S T n).sumEquiv P R (a, r)) = some w) :
    ∃ w', (S T n).glueAlong h ((S T n).sumEquiv P R (b, r)) = some w' := by
  refine exists_glueAlong h (fun x hx => ?_) ha
  obtain ⟨H⟩ := hab
  rcases x with p | q
  · exact H.fst_eq_snd ((TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl p).1 hx)
  · rfl

/-- Every gluing of a relation has coefficient sum zero, so no single field is a relation. -/
theorem single_notMem_skeinRelations [Nontrivial K] (f : (S T n).Field M) :
    single f (1 : K) ∉ (homotopic T n K).skeinRelations M c := fun h => by
  have hle : (homotopic T n K).skeinRelations M c ≤
      LinearMap.ker (Finsupp.linearCombination K fun _ : (S T n).Field M => (1 : K)) := by
    refine Submodule.span_le.2 fun y ⟨_, P, R, hP, h, _, b, u, r, hu, hy⟩ => ?_
    subst hy
    suffices Submodule.span K (pairs K P b) ≤ LinearMap.ker
        (Finsupp.linearCombination K (fun _ : (S T n).Field M => (1 : K)) ∘ₗ
          (S T n).glueLinear K h ∘ₗ (S T n).withField K r) from this hu
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, a', -, hab, rfl⟩
    rcases hlift : (S T n).glueAlong h ((S T n).sumEquiv P R (a, r)) with - | w
    all_goals rcases hlift' : (S T n).glueAlong h ((S T n).sumEquiv P R (a', r)) with - | w'
    · simp [SystemOfFields.glueLinear, SystemOfFields.withField, Finsupp.mapDomain_sub, hlift, hlift']
    · obtain ⟨_, e⟩ := exists_glueAlong_sum h hab.symm r hlift'
      rw [hlift] at e; cases e
    · obtain ⟨_, e⟩ := exists_glueAlong_sum h hab r hlift
      rw [hlift'] at e; cases e
    · simp [SystemOfFields.glueLinear, SystemOfFields.withField, Finsupp.mapDomain_sub, hlift, hlift']
  simpa using hle h

/-- Into a discrete space there are no relations. -/
theorem skeinRelations_eq_bot [DiscreteTopology T] :
    (homotopic T n K).skeinRelations M c = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 fun y ⟨_, P, R, hP, h, _, b, u, r, hu, hy⟩ => ?_)
  have hu0 : u = 0 := by
    have hbot : Submodule.span K (pairs K P b) ≤ ⊥ := Submodule.span_le.2 (by
      rintro _ ⟨a, a', -, ⟨H⟩, rfl⟩
      obtain rfl : a = a' := MapField.ext fun p => by
        have := PreconnectedSpace.constant
          (inferInstance : PreconnectedSpace unitInterval) (f := fun t => H (t, p)) (H.continuous.comp (by fun_prop))
          (x := 0) (y := 1)
        rwa [H.apply_zero, H.apply_one] at this
      simp)
    simpa using hbot hu
  simp [hy, hu0]

/-- Into a discrete space the skein module is the module of all combinations. -/
theorem bijective_skeinMk [DiscreteTopology T] :
    Function.Bijective ((homotopic T n K).skeinMk M c) := by
  refine ⟨LinearMap.ker_eq_bot.1 ?_, Submodule.Quotient.mk_surjective _⟩
  show LinearMap.ker (Submodule.mkQ _) = ⊥
  rw [Submodule.ker_mkQ, skeinRelations_eq_bot, Submodule.comap_bot, Submodule.ker_subtype]

/-- With one target point the skein module is the ground ring. -/
theorem nonempty_equiv_ground (c : (S Unit n).Field M.boundary) :
    Nonempty (K ≃ₗ[K] (homotopic Unit n K).SkeinModule M c) := by
  let f : (S Unit n).Field M := ⟨⟨fun _ => (), continuous_const⟩, le_rfl⟩
  have : Unique ((S Unit n).Field M) :=
    { default := f, uniq := fun g => MapField.ext fun _ => rfl }
  have hs : (S Unit n).withBoundary K M c = ⊤ := eq_top_iff.2 fun x _ => by
    rw [Finsupp.mem_supported]
    exact fun g _ => (MapField.ext fun _ => rfl : (S Unit n).bd g = c)
  exact ⟨(Finsupp.uniqueLinearEquiv K K f).symm.trans
    ((LinearEquiv.ofTop _ hs).symm.trans
      (LinearEquiv.ofBijective _ (bijective_skeinMk (T := Unit) c)))⟩

open ManifoldSanity in
/-- If every combination on a ball is a relation, the circle, which has no ball as a component, has
no skein module: a relation on a half glued along both ends to the other half kills every map. -/
theorem subsingleton_skeinModule_circle : ∀ {T : Type} [TopologicalSpace T]
    (U : (maps 1 T).LocalRelations ℚ)
    (_ : ∀ B hB b, U.rel B hB b = (maps 1 T).withBoundary ℚ B b)
    (d : (maps 1 T).Field circle.boundary), Subsingleton (U.SkeinModule circle d) := by
  intro T _ U hU d
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine (Submodule.Quotient.mk_eq_zero _).2 (?_ : x ∈ U.skeinRelations circle d)
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hd : (maps 1 T).bd w = d := (Finsupp.mem_supported ℚ x).1 hx hw
  let h : GluingSequence (interval.sum point.prodInterval) circle :=
    .glue attachEnd (.glue closeDoubled (.homeo (Homeomorph.refl circle)))
  let a : (maps 1 T).Field interval :=
    ⟨w.1.comp (h.proj.comp ⟨Sum.inl, continuous_inl⟩), le_rfl⟩
  let r : (maps 1 T).Field point.prodInterval :=
    ⟨w.1.comp (h.proj.comp ⟨Sum.inr, continuous_inr⟩), le_rfl⟩
  have hw' : (maps 1 T).glueAlong h ((maps 1 T).sumEquiv _ _ (a, r)) = some w :=
    (glueAlong_eq_some h _ w).2 fun z => by
      rcases z with t | t <;> rfl
  have h1 : (maps 1 T).glueLinear ℚ h ((maps 1 T).withField ℚ r (single a 1)) = single w 1 := by
    simp [SystemOfFields.glueLinear, SystemOfFields.withField, hw']
  have hinj : Function.Injective fun t : interval => h.proj (Sum.inl t) := fun s t e => by
    change unitInterval at s t
    change ((((s : ℝ) - 0) / (2 - 0) : ℝ) : UnitAddCircle) =
      ((((t : ℝ) - 0) / (2 - 0) : ℝ) : UnitAddCircle) at e
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩] at e
    exact Subtype.ext (by linarith)
  rw [← Finsupp.smul_single_one]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Finsupp.single_mem_supported ℚ 1 hd,
    interval, point.prodInterval, isBall_interval, h, hinj, (maps 1 T).bd a, single a 1, r, ?_,
    h1.symm⟩)
  rw [hU]
  exact Finsupp.single_mem_supported ℚ 1 rfl

open ManifoldSanity in
/-- Two maps of the circle identified by one relation agree at two points at least: outside
the embedded ball of the relation they agree. -/
theorem exists_agree_circle {T : Type} [TopologicalSpace T] {K : Type} [CommRing K] [Nontrivial K]
    (U : (maps 1 T).LocalRelations K) {f g : (maps 1 T).Field circle} (hfg : f ≠ g)
    (c : (maps 1 T).Field circle.boundary)
    (hy : single f 1 - single g 1 ∈ (maps 1 T).withBoundary K circle c)
    (h : U.IsGluedRelation circle (single f 1 - single g 1)) :
    U.skeinMk circle c ⟨_, hy⟩ = 0 ∧ ∃ x y : circle, x ≠ y ∧ f.1 x = g.1 x ∧ f.1 y = g.1 y := by
  refine ⟨(Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨hy, h⟩), ?_⟩
  classical
  obtain ⟨P, R, hP, d, hinj, b, u, r, -, hy⟩ := h
  have mem : ∀ w ∈ (single f (1 : K) - single g 1).support,
      ∀ q, w.1 (d.proj (Sum.inr q)) = r.1 q := fun w hw q => by
    rw [hy] at hw
    obtain ⟨a, ha, hw⟩ := SystemOfFields.exists_of_mem_support_glueLinear (maps 1 T) K hw
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
    exact (glueAlong_eq_some d _ w).1 hw (Sum.inr q)
  have hc : Continuous fun p => d.proj (Sum.inl p) := d.proj.continuous.comp continuous_inl
  set A := range fun p => d.proj (Sum.inl p)
  have hA : A ≠ univ := fun hA => (isBall_ball_and_not_circle 0).2
    (hP.map fun e => (hc.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨hinj, range_eq_univ.1 hA⟩)).symm.trans e)
  have hagree : ∀ x ∈ Aᶜ, f.1 x = g.1 x := fun x hx => by
    obtain ⟨a, rfl⟩ := d.proj_surjective x
    rcases a with p | q
    · exact absurd ⟨p, rfl⟩ hx
    · rw [mem f (by simp [hfg.symm]) q, mem g (by simp [hfg]) q]
  obtain ⟨x, hx⟩ := nonempty_compl.2 hA
  by_cases hy' : ∃ y ∈ Aᶜ, y ≠ x
  · obtain ⟨y, hy', hne⟩ := hy'
    exact ⟨x, y, hne.symm, hagree x hx, hagree y hy'⟩
  · push Not at hy'
    have heq : Aᶜ = {x} := Set.ext fun y => ⟨hy' y, fun e => e ▸ hx⟩
    have hopen : IsOpen ({x} : Set circle) := heq ▸ (isCompact_range hc).isClosed.isOpen_compl
    have : PreconnectedSpace circle := inferInstanceAs (PreconnectedSpace UnitAddCircle)
    have h1 := (show IsClopen ({x} : Set circle) from ⟨isClosed_singleton, hopen⟩).eq_univ ⟨x, rfl⟩
    have hall : ∀ z : circle, z = x := fun z => h1.symm.subset (mem_univ z)
    have h0 : ((0 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
      (hall _).trans (hall _).symm
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by norm_num) (by norm_num)] at h0
    norm_num at h0

end BlobComplex.SkeinModuleSanity

end
