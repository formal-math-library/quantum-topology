import Canon.BlobComplex.LocalRelations
import Canon.BlobComplex.Fields.Sanity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Monotone.Basic

/-!
# Tests for local relations

* For maps to a space, the differences of maps homotopic relative to the boundary form a local
  relation: collar maps and isotopies relative to the boundary do not change the class.
* A relation on a ball only involves fields with its boundary value; two different isotopic fields
  force a non-zero relation, and so does a collar map that moves a field and keeps its boundary
  value.
* Relations form an ideal: a ball with a related pair of fields, glued to a manifold with a field
  into a ball, gives a related pair there.
-/

noncomputable section

open Set Topology unitInterval

namespace BlobComplex.LocalRelationsSanity

open FieldsSanity MapModel

variable {T : Type} [TopologicalSpace T] {n : ℕ}

/-- The boundary of a manifold as a set of its points. -/
abbrev bdry {k : ℕ} (X : Manifold (k + 1)) : Set X := TopManifold.boundary (k + 1) X

/-- Homotopy relative to the boundary. -/
abbrev Rel {k : ℕ} {X : Manifold (k + 1)} (f g : (maps n T).Field X) : Prop :=
  ContinuousMap.HomotopicRel f.1 g.1 (bdry X)

theorem Rel.bd_eq {k : ℕ} {X : Manifold (k + 1)} {f g : (maps n T).Field X} (h : Rel f g) :
    (maps n T).bd f = (maps n T).bd g := by
  obtain ⟨H⟩ := h
  exact MapField.ext fun x => H.fst_eq_snd x.2

/-! ### Isotopies and collar maps -/

theorem rel_map {k : ℕ} {M : Manifold (k + 1)} {e : M ≃ₜ M} (he : IsIsotopicRelBoundary e)
    (f : (maps n T).Field M) : Rel ((maps n T).map e f) f := by
  obtain ⟨H, -, h₀, h₁, hb⟩ := he
  refine ⟨{ toFun := fun p => f.1 (H (p.1, e.symm p.2))
            continuous_toFun := by fun_prop
            map_zero_left := fun x => by simp [h₀]; rfl
            map_one_left := fun x => by simp [h₁]
            prop' := fun t x hx => ?_ }⟩
  have hex : e.symm x = x :=
    (congrArg e.symm ((h₁ x).symm.trans (hb 1 ⟨x, hx⟩))).symm.trans (e.symm_apply_apply x)
  show f.1 (H (t, e.symm x)) = f.1 (e.symm x)
  rw [hex]
  exact congrArg f.1 (hb t ⟨x, hx⟩)

/-- A continuous map invariant under an increasing map of an interval is constant between a
point and its image. -/
theorem eq_of_comp_eq [T2Space T] {a b : ℝ} {θ : Icc a b → Icc a b} (hθ : Monotone θ)
    {f : Icc a b → T} (hf : Continuous f) (hfix : ∀ s, f (θ s) = f s) {s v : Icc a b}
    (hv : v ∈ uIcc s (θ s)) : f v = f s := by
  have hval : ∀ (w : Icc a b) (i : ℕ), f (θ^[i] w) = f w := fun w i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hfix, ih]
  have key : ∀ L : ℝ, Filter.Tendsto (fun i => (θ^[i] s : ℝ)) Filter.atTop (nhds L) → f v = f s := by
    intro L hL
    have hL' : L ∈ Icc a b := isClosed_Icc.mem_of_tendsto hL (.of_forall fun i => (θ^[i] s).2)
    have hLv : Filter.Tendsto (fun i => (θ^[i] v : ℝ)) Filter.atTop (nhds L) := by
      have hL₁ : Filter.Tendsto (fun i => (θ^[i] (θ s) : ℝ)) Filter.atTop (nhds L) := by
        simpa [Function.iterate_succ_apply] using (Filter.tendsto_add_atTop_iff_nat 1).2 hL
      rcases mem_uIcc.1 hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hL₁ (fun i => hθ.iterate i h₁)
          fun i => hθ.iterate i h₂
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL₁ hL (fun i => hθ.iterate i h₁)
          fun i => hθ.iterate i h₂
    have lim : ∀ w : Icc a b, Filter.Tendsto (fun i => (θ^[i] w : ℝ)) Filter.atTop (nhds L) →
        f w = f ⟨L, hL'⟩ := fun w hw => by
      have := (hf.tendsto ⟨L, hL'⟩).comp (tendsto_subtype_rng.2 hw)
      rw [show f ∘ (fun i => θ^[i] w) = fun _ => f w from funext (hval w)] at this
      exact tendsto_nhds_unique tendsto_const_nhds this
    rw [lim v hLv, lim s hL]
  rcases le_total s (θ s) with h | h
  · exact key _ (tendsto_atTop_ciSup (fun i j hij => hθ.monotone_iterate_of_le_map h hij)
      ⟨b, by rintro _ ⟨i, rfl⟩; exact (θ^[i] s).2.2⟩)
  · exact key _ (tendsto_atTop_ciInf (fun i j hij => hθ.antitone_iterate_of_map_le h hij)
      ⟨a, by rintro _ ⟨i, rfl⟩; exact (θ^[i] s).2.1⟩)

section Collar

variable {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M)

theorem seam_eq (q : C.attach.seam) : ∃ p, q = C.seamEquiv p :=
  ⟨C.seamEquiv.symm q, (C.seamEquiv.apply_symm_apply q).symm⟩

theorem attach_eq_iff (u v : M.sum C.base.prodInterval) :
    C.attach.proj u = C.attach.proj v ↔ u = v ∨ ∃ p,
      (u = Sum.inl (C.incl p).1 ∧ v = Sum.inr (p, 0)) ∨
        (u = Sum.inr (p, 0) ∧ v = Sum.inl (C.incl p).1) := by
  rw [C.attach.proj_eq_iff]
  refine or_congr Iff.rfl ⟨fun ⟨q, h⟩ => ?_, fun ⟨p, h⟩ => ⟨C.seamEquiv p, ?_⟩⟩
  · obtain ⟨p, rfl⟩ := seam_eq C q
    exact ⟨p, by rwa [C.attach_fst, C.attach_snd] at h⟩
  · rwa [C.attach_fst, C.attach_snd]

theorem inl_injective : Function.Injective fun m : M => C.attach.proj (Sum.inl m) := fun m m' h => by
  rcases (attach_eq_iff C _ _).1 h with h | ⟨p, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact Sum.inl.inj h
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr

theorem isQuotientMap_attach : IsQuotientMap C.attach.proj :=
  C.attach.proj.continuous.isClosedMap.isQuotientMap C.attach.proj.continuous
    C.attach.proj_surjective

/-- The retraction `M ∪ (Y × I) → M`. -/
def retract : C(C.total, M) :=
  (isQuotientMap_attach C).lift
    ⟨Sum.elim id fun q : C.base × unitInterval => (C.incl q.1).1,
      continuous_sumElim.2 ⟨continuous_id,
        continuous_subtype_val.comp (C.incl.continuous.comp continuous_fst)⟩⟩
    fun u v h => by
      rcases (attach_eq_iff C u v).1 h with rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl

theorem retract_proj (u : M.sum C.base.prodInterval) :
    retract C (C.attach.proj u) = Sum.elim id (fun q => (C.incl q.1).1) u := by
  show ((retract C).comp C.attach.proj) u = _
  unfold retract
  erw [IsQuotientMap.lift_comp]
  rfl

theorem retract_inl (m : M) : retract C (C.attach.proj (Sum.inl m)) = m :=
  retract_proj C (Sum.inl m)

theorem retract_inr (p : C.base) (t : unitInterval) :
    retract C (C.attach.proj (Sum.inr (p, t))) = (C.incl p).1 :=
  retract_proj C (Sum.inr (p, t))

/-- The lower half of the bicollar in `M`. -/
def lower : C(C.base × Icc (-1 : ℝ) 0, M) :=
  (retract C).comp (C.collar.comp
    ⟨fun q => (q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.trans zero_le_one⟩), by fun_prop⟩)

theorem collar_lower (p : C.base) (s : Icc (-1 : ℝ) 0) :
    C.attach.proj (Sum.inl (lower C (p, s))) =
      C.collar (p, ⟨s.1, s.2.1, s.2.2.trans zero_le_one⟩) := by
  obtain ⟨m, hm⟩ := C.collar_of_nonpos p ⟨s.1, s.2.1, s.2.2.trans zero_le_one⟩ s.2.2
  exact ((congrArg (fun w => C.attach.proj (Sum.inl (retract C w))) hm).trans
    (congrArg (fun w => C.attach.proj (Sum.inl w)) (retract_inl C m))).trans hm.symm

theorem retract_collar (p : C.base) (t : Icc (-1 : ℝ) 1) :
    retract C (C.collar (p, t)) = lower C (p, ⟨min t.1 0, le_min t.2.1 (by norm_num), min_le_right _ _⟩) := by
  rcases le_total t.1 0 with h | h
  · show _ = retract C (C.collar _)
    congr 3
    exact Subtype.ext (min_eq_left h).symm
  · exact ((congrArg (retract C) (C.collar_of_nonneg p ⟨t.1, h, t.2.2⟩ t rfl)).trans
      (retract_inr C p _)).trans ((congrArg (retract C) (C.collar_of_nonneg p 0
        ⟨min t.1 0, le_min t.2.1 (by norm_num), (min_le_right _ _).trans zero_le_one⟩
        (by show min t.1 0 = (0 : ℝ); exact min_eq_right h))).trans (retract_inr C p _)).symm

theorem mem_range_collar (p : C.base) (s : Icc (-1 : ℝ) 0) :
    C.homeo.symm (lower C (p, s)) ∈ range C.collar := by
  by_contra h
  obtain ⟨u, hu⟩ := C.attach.proj_surjective (C.homeo.symm (lower C (p, s)))
  rcases u with m | ⟨q, t⟩
  · have := C.homeo_outside m fun ⟨w, _, hw⟩ => h ⟨w, hw.trans hu⟩
    rw [hu, C.homeo.apply_symm_apply] at this
    exact h ⟨_, ((collar_lower C p s).symm.trans (by rw [this])).trans hu⟩
  · exact h ⟨(q, ⟨t.1, by linarith [t.2.1], t.2.2⟩), (C.collar_of_nonneg q t _ rfl).trans hu⟩

/-- The height to which the collaring sends a point of the lower half. -/
def height : C(C.base × Icc (-1 : ℝ) 0, Icc (-1 : ℝ) 1) :=
  ⟨fun q => ((C.collar.continuous.isClosedEmbedding C.collar_injective).isEmbedding.toHomeomorph.symm
      ⟨C.homeo.symm (lower C q), mem_range_collar C q.1 q.2⟩).2,
    continuous_snd.comp ((Homeomorph.continuous _).comp
      ((C.homeo.symm.continuous.comp (lower C).continuous).subtype_mk _))⟩

theorem homeo_symm_lower (p : C.base) (s : Icc (-1 : ℝ) 0) :
    C.homeo.symm (lower C (p, s)) = C.collar (p, height C (p, s)) := by
  let e := (C.collar.continuous.isClosedEmbedding C.collar_injective).isEmbedding.toHomeomorph
  let q := e.symm ⟨C.homeo.symm (lower C (p, s)), mem_range_collar C p s⟩
  have hq : C.collar q = C.homeo.symm (lower C (p, s)) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_, mem_range_collar C p s⟩)
  obtain ⟨s', -, hs'⟩ := C.homeo_fibre q.1 q.2
  rw [show (q.1, q.2) = q from rfl, hq, C.homeo.apply_symm_apply, collar_lower] at hs'
  have hp : p = q.1 := congrArg Prod.fst (C.collar_injective hs')
  calc C.homeo.symm (lower C (p, s)) = C.collar (q.1, q.2) := hq.symm
    _ = _ := by rw [← hp]; rfl

theorem lower_injective : Function.Injective (lower C) := fun u v h => by
  have := C.collar_injective ((collar_lower C u.1 u.2).symm.trans
    ((congrArg (fun m => C.attach.proj (Sum.inl m)) h).trans (collar_lower C v.1 v.2)))
  exact Prod.ext (congrArg (fun w => w.1) this :)
    (Subtype.ext (congrArg (fun w => (w.2 : ℝ)) this))

theorem height_bot (p : C.base) : (height C (p, ⟨-1, by simp⟩) : ℝ) = -1 := by
  have h : C.attach.proj (Sum.inl (lower C (p, ⟨-1, by simp⟩))) ∉
      C.collar '' {q | -1 < (q.2 : ℝ)} := by
    rw [collar_lower]
    rintro ⟨q, hq, e⟩
    rw [C.collar_injective e] at hq
    simp at hq
  have h' := C.homeo_outside _ h
  rw [collar_lower] at h'
  have := homeo_symm_lower C p ⟨-1, by simp⟩
  conv_lhs at this => rw [← h', C.homeo.symm_apply_apply]
  exact (congrArg (fun w => (w.2 : ℝ)) (C.collar_injective this)).symm

theorem height_strictMono (p : C.base) : StrictMono fun s => height C (p, s) := by
  let g : ℝ → ℝ := fun u => (height C (p, Set.projIcc (-1) 0 (by norm_num) u) : ℝ)
  have hinj : InjOn g (Icc (-1) 0) := fun u hu v hv h => by
    have h1 : height C (p, Set.projIcc (-1) 0 (by norm_num) u) =
        height C (p, Set.projIcc (-1) 0 (by norm_num) v) := Subtype.ext h
    have h2 := lower_injective C (C.homeo.symm.injective
      ((homeo_symm_lower C p _).trans ((congrArg (fun w => C.collar (p, w)) h1).trans
        (homeo_symm_lower C p _).symm)))
    rw [Set.projIcc_of_mem _ hu, Set.projIcc_of_mem _ hv] at h2
    exact congrArg (fun w => (w.2 : ℝ)) h2
  have hc : Continuous g := by fun_prop
  have hbot : g (-1) ≤ g 0 := by
    show (height C (p, _) : ℝ) ≤ _
    rw [Set.projIcc_left, height_bot]
    exact (height C (p, Set.projIcc (-1) 0 (by norm_num) 0)).2.1
  have := hc.continuousOn.strictMonoOn_of_injOn_Icc (by norm_num) hbot hinj
  intro u v huv
  have := this u.2 v.2 huv
  simpa [g, Set.projIcc_val] using this

/-- The height cut off at `0`. -/
def low (q : C.base × Icc (-1 : ℝ) 0) : Icc (-1 : ℝ) 0 :=
  ⟨min (height C q).1 0, le_min (height C q).2.1 (by norm_num), min_le_right _ _⟩

theorem continuous_low : Continuous (low C) := by unfold low; fun_prop

/-- The retraction after the inverse collaring moves points along the fibres. -/
theorem retract_homeo_symm_lower (p : C.base) (s : Icc (-1 : ℝ) 0) :
    retract C (C.homeo.symm (lower C (p, s))) = lower C (p, low C (p, s)) := by
  rw [homeo_symm_lower, retract_collar]
  rfl

theorem exists_lower_or_fixed (m : M) :
    (∃ q, lower C q = m) ∨ retract C (C.homeo.symm m) = m := by
  by_cases h : C.attach.proj (Sum.inl m) ∈ C.collar '' {q | -1 < (q.2 : ℝ)}
  · obtain ⟨⟨p, t⟩, -, hw⟩ := h
    exact Or.inl ⟨_, (retract_collar C p t).symm.trans
      ((congrArg (retract C) hw).trans (retract_inl C m))⟩
  · refine Or.inr ?_
    conv_lhs => rw [← C.homeo_outside m h, C.homeo.symm_apply_apply]
    exact retract_inl C m

theorem mem_boundary_of_inl {m : M} (h : C.attach.proj (Sum.inl m) ∈ bdry C.total) :
    m ∈ bdry M := by
  by_contra hm
  exact C.attach.proj_notMem_boundary (x := Sum.inl m) (fun hb => hm
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl m).1 hb)) h

/-- An open embedding of `M` away from `Y`. -/
theorem isOpenEmbedding_inl :
    IsOpenEmbedding fun m : ((range fun p => (C.incl p).1)ᶜ : Set M) =>
      C.attach.proj (Sum.inl m.1) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop)
    (fun a b h => Subtype.ext (inl_injective C h)) fun V hV => ?_
  have hY : IsOpen ((range fun p => (C.incl p).1)ᶜ) :=
    (isCompact_range (continuous_subtype_val.comp C.incl.continuous)).isClosed.isOpen_compl
  rw [← (C.attach.proj.continuous.isClosedMap.isQuotientMap C.attach.proj.continuous
    C.attach.proj_surjective).isOpen_preimage]
  refine cast (congrArg IsOpen (?_ : Sum.inl '' (Subtype.val '' V) = _))
    (IsOpenEmbedding.inl.isOpenMap _ (hY.isOpenEmbedding_subtypeVal.isOpenMap _ hV))
  symm
  ext u
  constructor
  · rintro ⟨a, ha, e⟩
    rcases (attach_eq_iff C _ u).1 e with e | ⟨p, ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact ⟨a.1, ⟨a, ha, rfl⟩, e⟩
    · exact absurd ⟨p, (Sum.inl.inj e).symm⟩ a.2
    · exact absurd e Sum.inl_ne_inr
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- In the open bicollar, being a boundary point does not depend on the height. -/
theorem lower_mem_boundary {p : C.base} {s s' : Icc (-1 : ℝ) 0} (hs : -1 < s.1) (hs' : -1 < s'.1)
    (hs₀ : s.1 < 0) (hs₀' : s'.1 < 0) (h : lower C (p, s) ∈ bdry M) :
    lower C (p, s') ∈ bdry M := by
  refine mem_boundary_of_inl C ?_
  have hY : ∀ {u : Icc (-1 : ℝ) 0}, u.1 < 0 →
      lower C (p, u) ∉ range fun q => (C.incl q).1 := fun {u} hu ⟨q, hq⟩ => by
    have := (collar_lower C p u).symm.trans
      ((congrArg (fun m => C.attach.proj (Sum.inl m)) hq).symm.trans
        (((attach_eq_iff C _ _).2 (Or.inr ⟨q, Or.inl ⟨rfl, rfl⟩⟩)).trans
          (C.collar_of_nonneg q 0 ⟨0, by simp⟩ rfl).symm))
    have := congrArg (fun w => (w.2 : ℝ)) (C.collar_injective this)
    simp at this
    linarith
  have hb : C.attach.proj (Sum.inl (lower C (p, s))) ∈ bdry C.total :=
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_inl C) ⟨_, hY hs₀⟩).2
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        ((isCompact_range (continuous_subtype_val.comp C.incl.continuous)).isClosed.isOpen_compl
          ).isOpenEmbedding_subtypeVal ⟨_, hY hs₀⟩).1 h)
  let f : C.base × Ioo (-1 : ℝ) 1 → C.total :=
    fun q => C.collar (q.1, ⟨q.2.1, q.2.2.1.le, q.2.2.2.le⟩)
  have hf : IsOpenEmbedding f := by
    refine ⟨(C.collar.continuous.isClosedEmbedding C.collar_injective).isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)), ?_⟩
    have : range f = C.collar '' {q | -1 < (q.2 : ℝ)} \
        C.collar '' {q : C.base × Icc (-1 : ℝ) 1 | (q.2 : ℝ) = 1} := by
      rw [← image_sdiff C.collar_injective]
      ext w
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, ⟨q.2.2.1, q.2.2.2.ne⟩, rfl⟩
      · rintro ⟨q, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨(q.1, ⟨q.2.1, h₁, lt_of_le_of_ne q.2.2.2 h₂⟩), rfl⟩
    rw [this]
    refine C.isOpen_collar.sdiff (IsCompact.isClosed ?_)
    exact ((isClosed_eq (by fun_prop) continuous_const).isCompact).image C.collar.continuous
  let ψ := orderIsoIooNegOneOne ℝ
  let a : Ioo (-1 : ℝ) 1 := ⟨s.1, hs, hs₀.trans one_pos⟩
  let a' : Ioo (-1 : ℝ) 1 := ⟨s'.1, hs', hs₀'.trans one_pos⟩
  let τ : C.base × Ioo (-1 : ℝ) 1 ≃ₜ C.base × Ioo (-1 : ℝ) 1 :=
    (Homeomorph.refl _).prodCongr (ψ.toHomeomorph.symm.trans
      ((Homeomorph.addRight (ψ.symm a' - ψ.symm a)).trans ψ.toHomeomorph))
  have hτ : τ (p, a) = (p, a') := by
    simp [τ]
  rw [collar_lower] at hb ⊢
  have hba : (p, a) ∈ TopManifold.boundary (k + 1) (C.base × Ioo (-1 : ℝ) 1) :=
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf _).1 hb
  have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding τ.isOpenEmbedding _).2 hba
  rw [hτ] at this
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf (p, a')).2 this

/-- The straight segment from `s` to `v`. -/
def segment (u : unitInterval) (s v : Icc (-1 : ℝ) 0) : Icc (-1 : ℝ) 0 :=
  ⟨(1 - (u : ℝ)) * s + u * v, by
    have := u.2.1; have := u.2.2; have := s.2.1; have := s.2.2; have := v.2.1; have := v.2.2
    constructor <;> nlinarith⟩

theorem segment_self (u : unitInterval) (s : Icc (-1 : ℝ) 0) : segment u s s = s :=
  Subtype.ext (by simp [segment]; ring)

theorem segment_mem_uIcc (u : unitInterval) (s v : Icc (-1 : ℝ) 0) :
    segment u s v ∈ uIcc s v := by
  have := u.2.1; have := u.2.2
  rcases le_total s v with h | h
  · rw [uIcc_of_le h]
    have h' : (s : ℝ) ≤ v := h
    constructor <;> (show (_ : ℝ) ≤ _; simp only [segment]; nlinarith)
  · rw [uIcc_of_ge h]
    have h' : (v : ℝ) ≤ s := h
    constructor <;> (show (_ : ℝ) ≤ _; simp only [segment]; nlinarith)

end Collar

/-- A collar map with unchanged boundary value gives a map homotopic relative to the boundary. -/
theorem rel_collar [T2Space T] {k : ℕ} {M : Manifold (k + 1)} (C : CollaringHomeo M) (hk : k < n)
    {x : (maps n T).Field M} {c : (maps n T).Field C.base} {z : (maps n T).Field C.total}
    (hz : (maps n T).glue C.attach ((maps n T).sumEquiv _ _ (x, (maps n T).prod C.base hk c)) =
      some z)
    (hbd : (maps n T).bd x = (maps n T).bd ((maps n T).map C.homeo z)) :
    Rel x ((maps n T).map C.homeo z) := by
  have hz' := glueMaps_eq_some.1 hz
  have hzr : ∀ w, z.1 w = x.1 (retract C w) := fun w => by
    obtain ⟨u, rfl⟩ := C.attach.proj_surjective w
    rw [retract_proj]
    rcases u with m | ⟨p, t⟩
    · exact hz' (Sum.inl m)
    · have h0 := (congrArg z.1 ((attach_eq_iff C _ _).2
        (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))).symm.trans (hz' (Sum.inl (C.incl p).1))
      exact (hz' (Sum.inr (p, t))).trans ((hz' (Sum.inr (p, 0))).symm.trans h0)
  have hy : ∀ m, ((maps n T).map C.homeo z).1 m = x.1 (retract C (C.homeo.symm m)) :=
    fun m => hzr _
  let F : Set M := {m | retract C (C.homeo.symm m) = m}
  have hF : IsClosed F := isClosed_eq (by fun_prop) continuous_id
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  let q : C(unitInterval × ((C.base × Icc (-1 : ℝ) 0) ⊕ F), unitInterval × M) :=
    ⟨fun w => (w.1, Sum.elim (lower C) Subtype.val w.2), continuous_fst.prodMk
      ((continuous_sumElim.2 ⟨(lower C).continuous, continuous_subtype_val⟩).comp continuous_snd)⟩
  have hqs : Function.Surjective q := fun ⟨u, m⟩ => by
    rcases exists_lower_or_fixed C m with ⟨w, rfl⟩ | h
    · exact ⟨(u, Sum.inl w), rfl⟩
    · exact ⟨(u, Sum.inr ⟨m, h⟩), rfl⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hqs
  let G : C(unitInterval × ((C.base × Icc (-1 : ℝ) 0) ⊕ F), T) :=
    ⟨fun w => Sum.elim (fun v => x.1 (lower C (v.1, segment w.1 v.2 (low C v))))
      (fun m => x.1 m.1) w.2, by
      refine (Homeomorph.prodSumDistrib (X := unitInterval) (Y := C.base × Icc (-1 : ℝ) 0)
        (Z := F)).symm.isQuotientMap.continuous_iff.2 ?_
      refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · have := continuous_low C
        show Continuous fun v : unitInterval × (C.base × Icc (-1 : ℝ) 0) =>
          x.1 (lower C (v.2.1, segment v.1 v.2.2 (low C v.2)))
        unfold segment
        fun_prop
      · show Continuous fun v : unitInterval × F => x.1 v.2.1
        fun_prop⟩
  have hfixed : ∀ {v : C.base × Icc (-1 : ℝ) 0}, lower C v ∈ F → low C v = v.2 := fun {v} h =>
    (congrArg Prod.snd (lower_injective C ((retract_homeo_symm_lower C v.1 v.2).symm.trans h)) :)
  have hG : Function.FactorsThrough G q := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain ⟨hu, h'⟩ := Prod.ext_iff.1 h
    obtain rfl : u = u' := hu
    have h'' : Sum.elim (lower C) Subtype.val v = Sum.elim (lower C) Subtype.val v' := h'
    rcases v with v | m <;> rcases v' with v' | m' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h''
    · rw [lower_injective C h'']
    · show x.1 (lower C (v.1, segment u v.2 (low C v))) = x.1 m'.1
      rw [hfixed (v := v) (h'' ▸ m'.2), segment_self, ← h'']
    · show x.1 m.1 = x.1 (lower C (v'.1, segment u v'.2 (low C v')))
      rw [hfixed (v := v') (h''.symm ▸ m.2), segment_self, h'']
    · show x.1 m.1 = x.1 m'.1
      rw [h'']
  let H := hq.lift G hG
  have hH : ∀ w, H (q w) = G w := fun w => DFunLike.congr_fun (hq.lift_comp G hG) w
  refine ⟨{ toContinuousMap := H, map_zero_left := fun m => ?_, map_one_left := fun m => ?_,
            prop' := fun u m hm => ?_ }⟩
  · obtain ⟨⟨u, v⟩, hv⟩ := hqs (0, m)
    obtain rfl : u = 0 := (Prod.ext_iff.1 hv).1
    show H (0, m) = x.1 m
    refine (congrArg H hv).symm.trans ((hH _).trans ?_)
    obtain rfl := (Prod.ext_iff.1 hv).2
    rcases v with v | v
    · show x.1 (lower C (v.1, segment 0 v.2 _)) = _
      congr 2
      exact Prod.ext rfl (Subtype.ext (by simp [segment]))
    · rfl
  · obtain ⟨⟨u, v⟩, hv⟩ := hqs (1, m)
    obtain rfl : u = 1 := (Prod.ext_iff.1 hv).1
    show H (1, m) = ((maps n T).map C.homeo z).1 m
    rw [hy]
    refine (congrArg H hv).symm.trans ((hH _).trans ?_)
    obtain rfl := (Prod.ext_iff.1 hv).2
    rcases v with ⟨p, s⟩ | v
    · show x.1 (lower C (p, segment 1 s _)) = x.1 (retract C (C.homeo.symm (lower C (p, s))))
      rw [retract_homeo_symm_lower]
      congr 2
      exact Prod.ext rfl (Subtype.ext (by simp [segment]))
    · exact (congrArg x.1 v.2).symm
  · obtain ⟨⟨u', v⟩, hv⟩ := hqs (u, m)
    obtain rfl : u' = u := (Prod.ext_iff.1 hv).1
    show H (u', m) = x.1 m
    refine (congrArg H hv).symm.trans ((hH _).trans ?_)
    obtain rfl := (Prod.ext_iff.1 hv).2
    rcases v with ⟨p, s⟩ | v
    swap
    · rfl
    show x.1 (lower C (p, segment u' s (low C (p, s)))) = x.1 (lower C (p, s))
    have hm' : lower C (p, s) ∈ bdry M := hm
    by_cases hls : low C (p, s) = s
    · rw [hls, segment_self]
    -- then some point of the open lower fibre is on the boundary, so all are
    have hs1 : -1 < s.1 := lt_of_le_of_ne s.2.1 fun e => hls (by
      have : s = ⟨-1, by simp⟩ := Subtype.ext e.symm
      subst this
      exact Subtype.ext (by simp [low, height_bot]))
    obtain ⟨s₁, h₁, h₁', hb₁⟩ : ∃ s₁ : Icc (-1 : ℝ) 0, -1 < s₁.1 ∧ s₁.1 < 0 ∧
        lower C (p, s₁) ∈ bdry M := by
      rcases s.2.2.lt_or_eq with h | h
      · exact ⟨s, hs1, h, hm'⟩
      have hlt : (height C (p, s) : ℝ) < 0 := by
        by_contra hge
        exact hls (Subtype.ext (by simp [low, not_lt.1 hge, h]))
      refine ⟨⟨_, (height C (p, s)).2.1, hlt.le⟩, ?_, hlt, mem_boundary_of_inl C ?_⟩
      · have : height C (p, ⟨-1, by simp⟩) < height C (p, s) := height_strictMono C p hs1
        calc (-1 : ℝ) = _ := (height_bot C p).symm
          _ < _ := this
      rw [collar_lower, ← homeo_symm_lower]
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding C.homeo.symm.isOpenEmbedding _).2 hm'
    have hinv : ∀ s' : Icc (-1 : ℝ) 0, x.1 (lower C (p, low C (p, s'))) = x.1 (lower C (p, s')) := by
      have hcl : IsClosed {s' : Icc (-1 : ℝ) 0 |
          x.1 (lower C (p, low C (p, s'))) = x.1 (lower C (p, s'))} :=
        isClosed_eq (by have := continuous_low C; fun_prop) (by fun_prop)
      have hsub : ∀ s' : Icc (-1 : ℝ) 0, -1 < s'.1 → s'.1 < 0 →
          x.1 (lower C (p, low C (p, s'))) = x.1 (lower C (p, s')) := fun s' ha hb => by
        have := congrArg (fun f : (maps n T).Field M.boundary =>
          f.1 ⟨_, lower_mem_boundary C h₁ ha h₁' hb hb₁⟩) hbd
        refine Eq.trans ?_ this.symm
        show _ = ((maps n T).map C.homeo z).1 (lower C (p, s'))
        rw [hy, retract_homeo_symm_lower]
      intro s'
      have hmem : s'.1 ∈ closure (Ioo (-1 : ℝ) 0) := by
        rw [closure_Ioo (by norm_num)]; exact s'.2
      have : s' ∈ closure {w : Icc (-1 : ℝ) 0 | w.1 ∈ Ioo (-1 : ℝ) 0} := by
        rw [closure_subtype]
        convert hmem
        ext w
        exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun hw => ⟨⟨w, Ioo_subset_Icc_self hw⟩, hw, rfl⟩⟩
      exact hcl.closure_subset_iff.2 (fun w hw => hsub w hw.1 hw.2) this
    exact eq_of_comp_eq (θ := fun s' => low C (p, s'))
      (fun a b hab => show (_ : ℝ) ≤ _ from min_le_min ((height_strictMono C p).monotone hab) le_rfl)
      (f := fun s' => x.1 (lower C (p, s'))) (by fun_prop) hinv (segment_mem_uIcc _ _ _)

/-! ### The relations of homotopic maps -/

section Homotopic

open Finsupp (single)

variable (T n) (K : Type) [CommRing K]

/-- Maps to `T` as fields in dimensions at most `n + 1`. -/
abbrev S : SystemOfFields (n + 1) := maps (n + 1) T

variable {T n}

/-- The differences of fields homotopic relative to the boundary, with boundary value `b`. -/
def pairs (B : Manifold (n + 1)) (b : (S T n).Field B.boundary) : Set ((S T n).LinearFields K B) :=
  {z | ∃ f g, (S T n).bd f = b ∧ Rel f g ∧ z = single f 1 - single g 1}

/-- All such differences. -/
def allPairs (B : Manifold (n + 1)) : Set ((S T n).LinearFields K B) :=
  {z | ∃ f g, Rel f g ∧ z = single f 1 - single g 1}

theorem iSup_span_pairs (B : Manifold (n + 1)) :
    ⨆ b, Submodule.span K (pairs (T := T) K B b) = Submodule.span K (allPairs K B) := by
  rw [← Submodule.span_iUnion]
  congr 1
  ext z
  simp only [mem_iUnion, pairs, allPairs, mem_ofPred_eq]
  exact ⟨fun ⟨_, f, g, _, h⟩ => ⟨f, g, h⟩, fun ⟨f, g, h⟩ => ⟨_, f, g, rfl, h⟩⟩

theorem span_pairs_le (B : Manifold (n + 1)) (b : (S T n).Field B.boundary) :
    Submodule.span K (pairs K B b) ≤ (S T n).withBoundary K B b :=
  Submodule.span_le.2 fun z ⟨f, g, hf, hfg, hz⟩ => hz ▸
    sub_mem (Finsupp.single_mem_supported K 1 hf)
      (Finsupp.single_mem_supported K 1 (show (S T n).bd g = b from hfg.bd_eq.symm.trans hf))

theorem Rel.map {k : ℕ} {X Y : Manifold (k + 1)} (e : X ≃ₜ Y) {f g : (maps n T).Field X}
    (h : Rel f g) : Rel ((maps n T).map e f) ((maps n T).map e g) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun w => H (w.1, e.symm w.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun x => H.apply_zero _
           map_one_left := fun x => H.apply_one _
           prop' := fun t x hx => H.eq_fst t
             ((TopManifold.mem_boundary_iff_of_isOpenEmbedding e.symm.isOpenEmbedding x).2 hx) }⟩

theorem map_pairs (B B' : Manifold (n + 1)) (e : B ≃ₜ B') (b : (S T n).Field B.boundary) :
    (Submodule.span K (pairs K B b)).map ((S T n).mapLinear K e) =
      Submodule.span K (pairs K B' ((S T n).map (Manifold.boundaryMap e) b)) := by
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨f, g, hf, hfg, rfl⟩, rfl⟩
    refine ⟨(S T n).map e f, (S T n).map e g, ?_, hfg.map e, by
      simp [Finsupp.mapDomain_sub]⟩
    rw [(S T n).bd_map, hf]
  · rintro ⟨f, g, hf, hfg, rfl⟩
    refine ⟨_, ⟨(S T n).map e.symm f, (S T n).map e.symm g, ?_, hfg.map e.symm, rfl⟩, ?_⟩
    · rw [(S T n).bd_map, hf]
      exact MapField.ext fun x => congrArg b.1 ((Manifold.boundaryMap e).symm_apply_apply x)
    · rw [map_sub]
      simp only [SystemOfFields.mapLinear, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 2 <;>
        exact MapField.ext fun x => congrArg _ (e.apply_symm_apply x)

/-- Extended isotopic maps have the same boundary value and are homotopic relative to it. -/
theorem rel_of_extendedIsotopic [T2Space T] {B : Manifold (n + 1)} {f g : (S T n).Field B}
    (h : (S T n).ExtendedIsotopic f g) : Rel f g := by
  induction h with
  | rel a b h =>
    rcases h with ⟨hbd, ⟨e, he, rfl⟩ | ⟨C, hk, c, z, hz, rfl⟩⟩
    · exact (rel_map he a).symm
    · exact rel_collar C hk hz hbd
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {P R X : Manifold (n + 1)}

/-- Fields equal off the component `P` and homotopic on it relative to its boundary. -/
def RelOn (e : P.sum R ≃ₜ X) (f g : (S T n).Field X) : Prop :=
  (∀ r, f.1 (e (Sum.inr r)) = g.1 (e (Sum.inr r))) ∧
    Rel (X := P) (n := n + 1) ⟨f.1.comp ⟨fun p => e (Sum.inl p), e.continuous.comp continuous_inl⟩, f.2⟩
      ⟨g.1.comp ⟨fun p => e (Sum.inl p), e.continuous.comp continuous_inl⟩, g.2⟩

open Classical in
theorem slice_single (r r' : (S T n).Field R) (p : (S T n).Field P) :
    (S T n).slice K r (single ((S T n).sumEquiv P R (p, r')) 1) =
      if r' = r then single p 1 else 0 := by
  ext q
  show single ((S T n).sumEquiv P R (p, r')) (1 : K) ((S T n).sumEquiv P R (q, r)) = _
  split_ifs with h
  · subst h
    by_cases hq : p = q
    · subst hq; simp
    · rw [Finsupp.single_eq_of_ne' (fun h => hq (Prod.ext_iff.1 ((S T n).sumEquiv P R |>.injective h)).1),
        Finsupp.single_eq_of_ne' hq]
  · rw [Finsupp.single_eq_of_ne' (fun e => h (Prod.ext_iff.1 ((S T n).sumEquiv P R |>.injective e)).2),
      Finsupp.zero_apply]

theorem sub_mem_restrictionMem (hP : P.IsBall) (e : P.sum R ≃ₜ X) {f g : (S T n).Field X}
    (h : RelOn e f g) :
    single f 1 - single g 1 ∈ (S T n).restrictionMem K
      (fun B _ b => Submodule.span K (pairs K B b)) hP e := by
  obtain ⟨hR, hP'⟩ := h
  simp only [SystemOfFields.restrictionMem, Submodule.mem_iInf, Submodule.mem_comap]
  intro r
  rw [iSup_span_pairs]
  obtain ⟨⟨fP, fR⟩, hf⟩ := ((S T n).sumEquiv P R).surjective ((S T n).map e.symm f)
  obtain ⟨⟨gP, gR⟩, hg⟩ := ((S T n).sumEquiv P R).surjective ((S T n).map e.symm g)
  have hfv := fun u => congrArg (fun v : (S T n).Field (P.sum R) => v.1 u) hf
  have hgv := fun u => congrArg (fun v : (S T n).Field (P.sum R) => v.1 u) hg
  obtain rfl : fR = gR := MapField.ext fun u => by
    exact ((hfv (Sum.inr u)).trans (hR u)).trans (hgv (Sum.inr u)).symm
  simp only [LinearMap.comp_apply, map_sub, SystemOfFields.mapLinear, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rw [← hf, ← hg, slice_single, slice_single]
  split_ifs
  · refine Submodule.subset_span ⟨fP, gP, ?_, rfl⟩
    have hfP : fP = ⟨f.1.comp ⟨fun p => e (Sum.inl p), e.continuous.comp continuous_inl⟩, f.2⟩ :=
      MapField.ext fun u => hfv (Sum.inl u)
    have hgP : gP = ⟨g.1.comp ⟨fun p => e (Sum.inl p), e.continuous.comp continuous_inl⟩, g.2⟩ :=
      MapField.ext fun u => hgv (Sum.inl u)
    rw [hfP, hgP]
    exact hP'
  · simp

theorem restrictionMem_le (hP : P.IsBall) (e : P.sum R ≃ₜ X) :
    (S T n).restrictionMem K (fun B _ b => Submodule.span K (pairs K B b)) hP e ≤
      Submodule.span K {z | ∃ f g, RelOn e f g ∧ z = single f 1 - single g 1} := by
  intro x hx
  simp only [SystemOfFields.restrictionMem, Submodule.mem_iInf, Submodule.mem_comap,
    iSup_span_pairs, LinearMap.comp_apply] at hx
  classical
  let x' := (S T n).mapLinear K e.symm x
  let supp := x'.support.image fun u => (((S T n).sumEquiv P R).symm u).2
  have hsum : x' = ∑ r ∈ supp, (S T n).withField K r ((S T n).slice K r x') := by
    ext u
    obtain ⟨⟨p, r₀⟩, rfl⟩ := ((S T n).sumEquiv P R).surjective u
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single r₀]
    · rw [SystemOfFields.withField, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply
        (fun a b h => (Prod.ext_iff.1 (((S T n).sumEquiv P R).injective h)).1)]
      rfl
    · intro r _ hr
      rw [SystemOfFields.withField, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨q, hq⟩
      exact hr (Prod.ext_iff.1 (((S T n).sumEquiv P R).injective hq)).2
    · intro hr₀
      rw [SystemOfFields.withField, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply
        (fun a b h => (Prod.ext_iff.1 (((S T n).sumEquiv P R).injective h)).1)]
      show x' ((S T n).sumEquiv P R (p, r₀)) = 0
      rw [← Finsupp.notMem_support_iff]
      exact fun h => hr₀ (Finset.mem_image.2 ⟨_, h, by rw [Equiv.symm_apply_apply]⟩)
  have hx' : x = (S T n).mapLinear K e x' := by
    simp only [x', SystemOfFields.mapLinear, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    conv_lhs => rw [← Finsupp.mapDomain_id (v := x)]
    congr 1
    exact funext fun u => MapField.ext fun w => (congrArg u.1 (e.apply_symm_apply w)).symm
  rw [hx', hsum, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  suffices h : (Submodule.span K (allPairs K P)).map
      ((S T n).mapLinear K e ∘ₗ (S T n).withField K r) ≤
        Submodule.span K {z | ∃ f g, RelOn e f g ∧ z = single f 1 - single g 1} from
    h (Submodule.mem_map_of_mem (hx r))
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
  refine ⟨(S T n).map e ((S T n).sumEquiv P R (a, r)), (S T n).map e ((S T n).sumEquiv P R (b, r)),
    ⟨fun u => ?_, ?_⟩, by simp [SystemOfFields.withField, Finsupp.mapDomain_sub]⟩
  · exact (congrArg ((S T n).sumEquiv P R (a, r)).1 (e.symm_apply_apply (Sum.inr u))).trans
      (congrArg ((S T n).sumEquiv P R (b, r)).1 (e.symm_apply_apply (Sum.inr u))).symm
  · obtain ⟨H⟩ := hab
    refine ⟨H.cast ?_ ?_⟩
    all_goals refine ContinuousMap.ext fun p => ?_
    · exact (congrArg ((S T n).sumEquiv P R (a, r)).1 (e.symm_apply_apply (Sum.inl p))).symm
    · exact (congrArg ((S T n).sumEquiv P R (b, r)).1 (e.symm_apply_apply (Sum.inl p))).symm

/-- Gluing preserves being homotopic on a component relative to its boundary. -/
theorem RelOn.glue {Q R' Z : Manifold (n + 1)} (e : P.sum R ≃ₜ X) (e' : Q.sum R' ≃ₜ Z)
    (h : GluingSequence X Z) (himg : ∀ p, h.proj (e (Sum.inl p)) ∈ range fun q => e' (Sum.inl q))
    {f g : (S T n).Field X} (hfg : RelOn e f g) :
    ((S T n).glueAlong h f = none ∧ (S T n).glueAlong h g = none) ∨
      ∃ f' g', (S T n).glueAlong h f = some f' ∧ (S T n).glueAlong h g = some g' ∧
        RelOn e' f' g' := by
  obtain ⟨hR, ⟨H⟩⟩ := hfg
  have hb : ∀ x ∈ bdry X, f.1 x = g.1 x := fun x hx => by
    obtain ⟨u, rfl⟩ := e.surjective x
    rcases u with p | r
    · exact H.fst_eq_snd ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 hx)
    · exact hR r
  have hq : IsQuotientMap h.proj :=
    h.proj.continuous.isClosedMap.isQuotientMap h.proj.continuous h.proj_surjective
  have hlift : ∀ (f g : (S T n).Field X), (∀ x ∈ bdry X, f.1 x = g.1 x) →
      ∀ f', (S T n).glueAlong h f = some f' → ∃ g', (S T n).glueAlong h g = some g' := by
    intro f g hb f' hf'
    have hf := (glueAlong_eq_some h f f').1 hf'
    have hg : ∀ a b, h.proj a = h.proj b → g.1 a = g.1 b := fun a b hab => by
      by_cases ha : a ∈ bdry X
      · by_cases hb' : b ∈ bdry X
        · rw [← hb a ha, ← hb b hb', ← hf, ← hf, hab]
        · rw [h.eq_of_proj_eq hb' hab.symm]
      · rw [h.eq_of_proj_eq ha hab]
    refine ⟨⟨hq.lift g.1 fun a b => hg a b, g.2⟩, (glueAlong_eq_some h g _).2 fun x => ?_⟩
    exact ContinuousMap.congr_fun (hq.lift_comp g.1 fun a b => hg a b) x
  rcases hf' : (S T n).glueAlong h f with - | f'
  · rcases hg' : (S T n).glueAlong h g with - | g'
    · exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨_, h'⟩ := hlift g f (fun x hx => (hb x hx).symm) g' hg'
      rw [hf'] at h'
      cases h'
  obtain ⟨g', hg'⟩ := hlift f g hb f' hf'
  refine Or.inr ⟨f', g', rfl, hg', ?_, ?_⟩
  all_goals have hf := (glueAlong_eq_some h f f').1 hf'
  all_goals have hg := (glueAlong_eq_some h g g').1 hg'
  · intro r'
    obtain ⟨x, hx⟩ := h.proj_surjective (e' (Sum.inr r'))
    obtain ⟨u, rfl⟩ := e.surjective x
    rcases u with p | r
    · obtain ⟨q, hq'⟩ := himg p
      exact absurd (e'.injective (hq'.trans hx)) Sum.inl_ne_inr
    · rw [← hx, hf, hg]; exact hR r
  -- the homotopy, constant off the component, descends to the glued manifold
  let G : C(unitInterval × X, T) :=
    ⟨fun w => Sum.elim (fun p => H (w.1, p)) (fun r => f.1 (e (Sum.inr r))) (e.symm w.2), by
      refine Continuous.comp (g := fun w : unitInterval × (P ⊕ R) =>
        Sum.elim (fun p => H (w.1, p)) (fun r => f.1 (e (Sum.inr r))) w.2)
        ?_ (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
      refine (Homeomorph.prodSumDistrib (X := unitInterval) (Y := P)
        (Z := R)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
      · exact H.continuous
      · exact f.1.continuous.comp (e.continuous.comp (continuous_inr.comp continuous_snd))⟩
  have hconst : ∀ (t : unitInterval) (x : X), x ∈ bdry X → G (t, x) = f.1 x := fun t x hx => by
    obtain ⟨u, rfl⟩ := e.surjective x
    show Sum.elim _ _ (e.symm (e u)) = _
    rw [e.symm_apply_apply]
    rcases u with p | r
    · exact H.eq_fst t ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 hx)
    · rfl
  let π : C(unitInterval × X, unitInterval × Z) := ⟨Prod.map id h.proj, by fun_prop⟩
  have hπs : Function.Surjective π := Function.surjective_id.prodMap h.proj_surjective
  have hπ : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous hπs
  have hG : Function.FactorsThrough G π := by
    rintro ⟨t, a⟩ ⟨t', b⟩ hab
    obtain ⟨ht, hab⟩ := Prod.ext_iff.1 hab
    obtain rfl : t = t' := ht
    have hab : h.proj a = h.proj b := hab
    by_cases ha : a ∈ bdry X
    · by_cases hb' : b ∈ bdry X
      · rw [hconst t a ha, hconst t b hb', ← hf, ← hf, hab]
      · rw [h.eq_of_proj_eq hb' hab.symm]
    · rw [h.eq_of_proj_eq ha hab]
  let L := hπ.lift G hG
  have hL : ∀ t x, L (t, h.proj x) = G (t, x) := fun t x =>
    ContinuousMap.congr_fun (hπ.lift_comp G hG) (t, x)
  refine ⟨{ toContinuousMap := L.comp ⟨fun w => (w.1, e' (Sum.inl w.2)),
            continuous_fst.prodMk (e'.continuous.comp (continuous_inl.comp continuous_snd))⟩
            map_zero_left := fun q => ?_, map_one_left := fun q => ?_,
            prop' := fun t q hq => ?_ }⟩
  all_goals
    obtain ⟨x, hx⟩ := h.proj_surjective (e' (Sum.inl q))
    obtain ⟨u, rfl⟩ := e.surjective x
  · show L (0, e' (Sum.inl q)) = f'.1 (e' (Sum.inl q))
    rw [← hx, hL, hf]
    show Sum.elim _ _ (e.symm (e u)) = _
    rw [e.symm_apply_apply]
    rcases u with p | r
    · exact H.apply_zero p
    · rfl
  · show L (1, e' (Sum.inl q)) = g'.1 (e' (Sum.inl q))
    rw [← hx, hL, hg]
    show Sum.elim _ _ (e.symm (e u)) = _
    rw [e.symm_apply_apply]
    rcases u with p | r
    · exact H.apply_one p
    · exact hR r
  · show L (t, e' (Sum.inl q)) = f'.1 (e' (Sum.inl q))
    have hb' : e' (Sum.inl q) ∈ bdry Z := (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e'.isOpenEmbedding.comp IsOpenEmbedding.inl) q).2 hq
    have : e u ∈ bdry X := by
      by_contra hn
      exact h.proj_notMem_boundary hn (hx ▸ hb')
    rw [← hx, hL, hf, hconst t _ this]

variable (T n) in
/-- Differences of maps homotopic relative to the boundary form a local relation. -/
def homotopic [T2Space T] : (S T n).LocalRelations K where
  rel B _ b := Submodule.span K (pairs K B b)
  rel_le B _ b := span_pairs_le K B b
  map_rel B B' _ _ e b := map_pairs K B B' e b
  sub_mem_of_extendedIsotopic B _ x y h :=
    Submodule.subset_span ⟨x, y, rfl, rel_of_extendedIsotopic h, rfl⟩
  ideal {P R Q} hP hQ h b u r hu := by
    rw [iSup_span_pairs]
    refine (Submodule.span_le.2 ?_ : Submodule.span K (pairs K P b) ≤
      (Submodule.span K (allPairs K Q)).comap
        ((S T n).glueLinear K h ∘ₗ (S T n).withField K r)) hu
    rintro _ ⟨f, g, -, hfg, rfl⟩
    let E : Manifold (n + 1) :=
      { carrier := Empty, isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩ }
    let e' : Q.sum E ≃ₜ Q := Homeomorph.sumEmpty Q Empty
    have hon : RelOn (Homeomorph.refl (P.sum R)) ((S T n).sumEquiv P R (f, r))
        ((S T n).sumEquiv P R (g, r)) := ⟨fun _ => rfl, hfg⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, map_sub,
      SystemOfFields.withField, SystemOfFields.glueLinear, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
    rcases hon.glue (Homeomorph.refl _) e' h (fun p => ⟨_, rfl⟩) with
      ⟨hf, hg⟩ | ⟨f', g', hf, hg, h'⟩
    · simp [hf, hg]
    · rw [hf, hg]
      exact Submodule.subset_span ⟨f', g', h'.2, rfl⟩

/-- Two homotopic maps with the same boundary value differ by a relation. -/
theorem sub_mem_homotopic [T2Space T] {B : Manifold (n + 1)} (hB : B.IsBall)
    {f g : (S T n).Field B} (h : Rel f g) :
    single f 1 - single g 1 ∈ (homotopic T n K).rel B hB ((S T n).bd f) :=
  Submodule.subset_span ⟨f, g, rfl, h, rfl⟩

/-- A single map is no relation: the coefficients of a relation add up to zero. -/
theorem single_notMem_homotopic [T2Space T] [Nontrivial K] {B : Manifold (n + 1)} (hB : B.IsBall)
    (f : (S T n).Field B) (b : (S T n).Field B.boundary) :
    single f (1 : K) ∉ (homotopic T n K).rel B hB b := fun h => by
  have hle : (homotopic T n K).rel B hB b ≤
      LinearMap.ker (Finsupp.linearCombination K fun _ => (1 : K)) :=
    Submodule.span_le.2 fun z ⟨f, g, _, _, hz⟩ => by subst hz; simp
  simpa using hle h

end Homotopic

/-- A field that is a relation has the boundary value of the relation. -/
theorem bd_eq_of_single_mem {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type} [CommRing K]
    [Nontrivial K] (U : S.LocalRelations K) (B : Manifold (n + 1)) (hB : B.IsBall)
    {b : S.Field B.boundary} {f : S.Field B} (h : Finsupp.single f (1 : K) ∈ U.rel B hB b) :
    S.bd f = b :=
  (Finsupp.mem_supported K _).1 (U.rel_le B hB b h)
    (Finsupp.mem_support_iff.2 (by simp))

/-- Different isotopic fields force a non-zero relation. -/
theorem rel_ne_bot_of_extendedIsotopic {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type} [CommRing K]
    [Nontrivial K] (U : S.LocalRelations K) (B : Manifold (n + 1)) (hB : B.IsBall)
    {x y : S.Field B} (h : S.ExtendedIsotopic x y) (hne : x ≠ y) : U.rel B hB (S.bd x) ≠ ⊥ := by
  intro e
  have h0 := (Submodule.mem_bot K).1 (e ▸ U.sub_mem_of_extendedIsotopic B hB x y h)
  exact hne ((Finsupp.single_left_injective (one_ne_zero : (1 : K) ≠ 0)) (sub_eq_zero.1 h0))

/-- A collar map that keeps the boundary value does not change the class. -/
theorem sub_mem_of_isCollarImage {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type} [CommRing K]
    (U : S.LocalRelations K) (B : Manifold (n + 1)) (hB : B.IsBall) {x y : S.Field B}
    (h : S.IsCollarImage x y) (hbd : S.bd x = S.bd y) :
    Finsupp.single x 1 - Finsupp.single y 1 ∈ U.rel B hB (S.bd x) :=
  U.sub_mem_of_extendedIsotopic B hB x y (extendedIsotopic_of_isCollarImage _ S h hbd)

/-- Two intervals glued to one are a case of the ideal property: a relation on the first
together with a field on the second gives relations on the whole. -/
theorem glue_halves_mem {S' : SystemOfFields 1} {K' : Type} [CommRing K'] (U : S'.LocalRelations K')
    (hI : ManifoldSanity.point.prodInterval.IsBall)
    {b : S'.Field ManifoldSanity.point.prodInterval.boundary}
    {u : S'.LinearFields K' ManifoldSanity.point.prodInterval}
    (hu : u ∈ U.rel ManifoldSanity.point.prodInterval hI b)
    (r : S'.Field ManifoldSanity.point.prodInterval) :
    S'.glueLinear K' (.glue ManifoldSanity.halves (.homeo (Homeomorph.refl _))) (S'.withField K' r u) ∈
      ⨆ b', U.rel ManifoldSanity.point.prodInterval hI b' :=
  U.ideal hI hI _ b u r hu

/-- The product of a point with the interval is a ball. -/
theorem isBall_point_prodInterval : ManifoldSanity.point.prodInterval.IsBall := by
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  exact ⟨(Homeomorph.punitProd unitInterval).trans
    ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans (φ.subtype fun v => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _)]
      exact abs_le).symm)⟩

/-- Relations form an ideal: related maps on a ball, continued by a common map on a manifold
glued to it, are related on the ball obtained; the ball may be glued to itself on the way. -/
theorem single_sub_single_glue_mem {T : Type} [TopologicalSpace T] {n : ℕ} {K : Type} [CommRing K]
    (U : (maps (n + 1) T).LocalRelations K) {P R B : Manifold (n + 1)} (hP : P.IsBall)
    (hB : B.IsBall) (g : Gluing (P.sum R) B)
    {b : (maps (n + 1) T).Field P.boundary} {f f' : (maps (n + 1) T).Field P}
    (hff' : Finsupp.single f (1 : K) - Finsupp.single f' 1 ∈ U.rel P hP b)
    {F F' : (maps (n + 1) T).Field B} (hF : ∀ p, F.1 (g.proj (Sum.inl p)) = f.1 p)
    (hF' : ∀ p, F'.1 (g.proj (Sum.inl p)) = f'.1 p)
    (hR : ∀ r, F.1 (g.proj (Sum.inr r)) = F'.1 (g.proj (Sum.inr r))) :
    Finsupp.single F (1 : K) - Finsupp.single F' 1 ∈ ⨆ c, U.rel B hB c := by
  let r : (S T n).Field R :=
    ⟨F.1.comp (g.proj.comp ⟨Sum.inr, continuous_inr⟩), le_rfl⟩
  let h : GluingSequence (P.sum R) B := .glue g (.homeo (Homeomorph.refl B))
  have hmem := U.ideal hP hB h b _ r hff'
  have hglue : ∀ (a : (S T n).Field P) (A : (S T n).Field B),
      (∀ p, A.1 (g.proj (Sum.inl p)) = a.1 p) → (∀ q, A.1 (g.proj (Sum.inr q)) = r.1 q) →
        (S T n).glueLinear K h ((S T n).withField K r (Finsupp.single a 1)) =
          Finsupp.single A 1 := by
    intro a A ha hq
    have h' : (S T n).glueAlong h ((S T n).sumEquiv P R (a, r)) = some A :=
      (glueAlong_eq_some h _ A).2 fun x => by
        rcases x with p | q
        · exact ha p
        · exact hq q
    simp [SystemOfFields.glueLinear, SystemOfFields.withField, h']
  rwa [map_sub, map_sub, hglue f F hF fun _ => rfl, hglue f' F' hF' fun q => (hR q).symm] at hmem

end BlobComplex.LocalRelationsSanity

end
