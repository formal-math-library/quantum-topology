/-
Pieces of a space in its universal cover.
-/
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.Topology.SuperlevelComponent
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Quotient

/-!
# Pieces of a space in its universal cover

Let `p : Y → S` be a covering with `Y` simply connected and let `P` be an open piece of `S`, closed
up to collars.  If the loops of the collars which die in `S` die in the collars, then the components
of the preimage of `P` are simply connected: they are universal covers of the components of `P`.
Loops of `P` which do not commute give deck transformations which keep such a component and do not
commute.

## Main results

* `IsCoveringMap.simplyConnectedSpace_connectedComponentIn`
* `IsQuotientCoveringMap.exists_not_commute_of_loops`
-/

open Set Topology

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {p : Y → S}

/-- **Pieces of the universal cover are simply connected.**  The open set `P` is closed up to the
collars `W`, and every loop of `W` which is null-homotopic in `S` is null-homotopic in `W`. -/
theorem IsCoveringMap.simplyConnectedSpace_connectedComponentIn [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (hp : IsCoveringMap p) {P W : Set S} (hP : IsOpen P)
    (hWP : W ⊆ P) (hPW : IsClosed (P \ W)) (hloop : ∀ (w : W) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : S)) → q.Homotopic (Path.refl w))
    {y : Y} (hy : p y ∈ P) : SimplyConnectedSpace (connectedComponentIn (p ⁻¹' P) y) := by
  have hU : IsOpen (p ⁻¹' P) := hP.preimage hp.continuous
  set A := connectedComponentIn (p ⁻¹' P) y with hA
  have hAo : IsOpen A := hU.connectedComponentIn
  have hAU : A ⊆ p ⁻¹' P := connectedComponentIn_subset _ _
  have hcl : closure A ∩ p ⁻¹' P ⊆ A := closure_connectedComponentIn_inter_subset
  have hB : IsClosed (A \ p ⁻¹' W) := by
    have : A \ p ⁻¹' W = closure A ∩ p ⁻¹' (P \ W) := Subset.antisymm
      (fun x hx => ⟨subset_closure hx.1, hAU hx.1, hx.2⟩) fun x hx => ⟨hcl ⟨hx.1, hx.2.1⟩, hx.2.2⟩
    exact this ▸ isClosed_closure.inter (hPW.preimage hp.continuous)
  refine Separation.simplyConnectedSpace_of_union (B := (A \ p ⁻¹' W)ᶜ) hAo hB.isOpen_compl
    (by rw [compl_sdiff, union_comm _ Aᶜ, ← union_assoc, union_compl_self, univ_union])
    (hAo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hy))
    fun x q hq => ?_
  -- the loop runs in the collars, and so does the homotopy
  have hmem : ∀ t, (q t : Y) ∈ p ⁻¹' W := fun t => by_contra fun h => hq t ⟨(q t).2, h⟩
  obtain ⟨H⟩ := Separation.homotopic_refl_of_isCoveringMap hp hloop _
    ((q.map continuous_subtype_val).subtypeMk hmem)
  have hHA : ∀ z, (H z : Y) ∈ A := fun z => by
    have hc : Continuous fun z => (H z : Y) := continuous_subtype_val.comp H.continuous
    have hx : (H (0, 0) : Y) = x := congrArg Subtype.val (H.source 0)
    have := (isPreconnected_range hc).subset_connectedComponentIn (F := p ⁻¹' P)
      (mem_range_self (0, 0)) (range_subset_iff.2 fun z => hWP (H z).2) (mem_range_self z)
    rwa [hx, ← connectedComponentIn_eq x.2] at this
  exact ⟨{
    toFun := fun z => ⟨H z, hHA z⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext ((congrArg Subtype.val (H.apply_zero t)).trans rfl)
    map_one_left := fun t => Subtype.ext ((congrArg Subtype.val (H.apply_one t)).trans rfl)
    prop' := fun t s hs => Subtype.ext ((congrArg Subtype.val (H.prop' t s hs)).trans rfl) }⟩

/-- A loop of `P` lifts to a path of the component, which ends at a translate of its source. -/
theorem IsQuotientCoveringMap.exists_lift_smul {Γ : Type*} [Group Γ] [MulAction Γ Y]
    (hp : IsQuotientCoveringMap p Γ) {P : Set S} {y : Y} {x : P} (hx : p y = x) (q : Path x x) :
    ∃ (g : Γ) (Q : Path y (g • y)), (∀ t, p (Q t) = q t) ∧
      ∀ t, Q t ∈ connectedComponentIn (p ⁻¹' P) y := by
  have hcov := hp.isCoveringMap
  let q' : C(unitInterval, S) := ⟨fun t => q t, continuous_subtype_val.comp q.continuous⟩
  have h0 : q' 0 = p y := by simp [q', hx]
  have hl := hcov.liftPath_lifts q' y h0
  have h1 : p (hcov.liftPath q' y h0 1) = p y := by
    rw [show p (hcov.liftPath q' y h0 1) = q' 1 from congrFun hl 1]
    simp [q', hx]
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h1
  refine ⟨g, ⟨hcov.liftPath q' y h0, hcov.liftPath_zero q' y h0, hg.symm⟩, fun t => congrFun hl t,
    fun t => ?_⟩
  refine (isPreconnected_range (hcov.liftPath q' y h0).continuous).subset_connectedComponentIn
    ⟨0, hcov.liftPath_zero q' y h0⟩ (range_subset_iff.2 fun t => ?_) (mem_range_self t)
  rw [mem_preimage, show p (hcov.liftPath q' y h0 t) = q' t from congrFun hl t]
  exact (q t).2

/-- **Loops which do not commute** give deck transformations which do not commute. -/
theorem IsQuotientCoveringMap.exists_not_commute_of_loops {Γ : Type*} [Group Γ] [MulAction Γ Y]
    (hp : IsQuotientCoveringMap p Γ) {P : Set S} {y : Y}
    (hsc : SimplyConnectedSpace (connectedComponentIn (p ⁻¹' P) y)) {x : P} (hx : p y = x)
    {q q' : Path x x} (h : ¬ (q.trans q').Homotopic (q'.trans q)) :
    ∃ g g' : Γ, (∀ z ∈ connectedComponentIn (p ⁻¹' P) y,
        g • z ∈ connectedComponentIn (p ⁻¹' P) y ∧ g' • z ∈ connectedComponentIn (p ⁻¹' P) y) ∧
      ¬ Commute g g' := by
  set A := connectedComponentIn (p ⁻¹' P) y with hA
  have hAP : ∀ z ∈ A, p z ∈ P := connectedComponentIn_subset (p ⁻¹' P) y
  obtain ⟨g, Q, hQ, hQA⟩ := hp.exists_lift_smul hx q
  obtain ⟨g', Q', hQ', hQA'⟩ := hp.exists_lift_smul hx q'
  have hcont := hp.toContinuousConstSMul
  have hmaps : ∀ k : Γ, k • y ∈ A → ∀ z ∈ A, k • z ∈ A := fun k hk z hz => by
    have h1 : IsPreconnected ((k • ·) '' A) :=
      isPreconnected_connectedComponentIn.image _ (continuous_const_smul k).continuousOn
    have hy : y ∈ A := Q.source ▸ hQA 0
    have h2 := h1.subset_connectedComponentIn (F := p ⁻¹' P) (mem_image_of_mem (k • ·) hy) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_preimage, hp.map_smul]
      exact hAP w hw)
    rw [hA, connectedComponentIn_eq hk]
    exact h2 (mem_image_of_mem _ hz)
  have hg : g • y ∈ A := Q.target ▸ hQA 1
  have hg' : g' • y ∈ A := Q'.target ▸ hQA' 1
  refine ⟨g, g', fun z hz => ⟨hmaps g hg z hz, hmaps g' hg' z hz⟩, fun hcomm => h ?_⟩
  let R : Path y (g • g' • y) := Q.trans (Q'.map (continuous_const_smul g))
  let R' : Path y (g • g' • y) := (Q'.trans (Q.map (continuous_const_smul g'))).cast rfl
    (by rw [← mul_smul, hcomm.eq, mul_smul])
  have hR : ∀ t, R t ∈ A := fun t => by
    simp only [R, Path.trans_apply]
    split_ifs
    exacts [hQA _, hmaps g hg _ (hQA' _)]
  have hR' : ∀ t, R' t ∈ A := fun t => by
    simp only [R', Path.cast_coe, Path.trans_apply]
    split_ifs
    exacts [hQA' _, hmaps g' hg' _ (hQA _)]
  let π : C(A, P) := ⟨fun z => ⟨p z, hAP z z.2⟩,
    (hp.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h1 := (SimplyConnectedSpace.paths_homotopic (R.subtypeMk hR) (R'.subtypeMk hR')).map π
  refine Path.Homotopic.of_forall_eq (fun t => Subtype.ext (Eq.symm ?_))
    (fun t => Subtype.ext (Eq.symm ?_)) h1
  · show p (R t) = (q.trans q' t : S)
    simp only [R, Path.trans_apply]
    split_ifs
    · exact hQ _
    · exact (hp.map_smul g).trans (hQ' _)
  · show p (R' t) = (q'.trans q t : S)
    simp only [R', Path.cast_coe, Path.trans_apply]
    split_ifs
    · exact hQ' _
    · exact (hp.map_smul g').trans (hQ _)
