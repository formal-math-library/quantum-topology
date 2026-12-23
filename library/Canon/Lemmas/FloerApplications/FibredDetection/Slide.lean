/-
Sets whose compact subsets slide into an equivalent subset.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv
import Canon.Lemmas.FundamentalGroup.CocycleHom

/-!
# Slides

Paths in an equivalent subset that are homotopic in the large set are homotopic in the subset, as
cocycles with values in the fundamental group see.  So if `R` is an equivalence into `M`, lies in
`W ⊆ M`, and every compact part of `W` slides inside `W` into `R`, then `W` is an equivalence
into `M`.

## Main results

* `FarFloer.FibredDetection.IsGroupoidEquiv.homotopicIn`
* `FarFloer.FibredDetection.IsGroupoidEquiv.of_slide`
-/

open Set Topology unitInterval VanKampen

namespace FarFloer.FibredDetection

namespace IsGroupoidEquiv

variable {X : Type} [TopologicalSpace X] {R W M : Set X}

/-- A loop of `R` that is null in `M` is null in `R`. -/
theorem homotopicIn_refl (h : IsGroupoidEquiv R M) {a : X} {l : Path a a} (hl : ∀ t, l t ∈ R)
    (hM : l.HomotopicIn M (Path.refl a)) : l.HomotopicIn R (Path.refl a) := by
  classical
  have ha : a ∈ R := by simpa using hl 0
  set S := pathComponentIn R a with hS
  have hSR : S ⊆ R := pathComponentIn_subset
  have haS : a ∈ S := mem_pathComponentIn_self ha
  have hpath : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ R) → x ∈ S → ∀ t, p t ∈ S := by
    intro x y p hp hx t
    have hj : JoinedIn R x (p t) := ⟨(p.subpath 0 t).cast p.source.symm rfl, fun s => hp _⟩
    exact hx.trans hj
  obtain ⟨Φ, hΦ, hΦl⟩ := exists_isCocycleOn_of_hom (isPathConnected_pathComponentIn ha) haS
    (MonoidHom.id (FundamentalGroup S ⟨a, haS⟩))
  let Φ' : ∀ x y : X, Path x y → FundamentalGroup S ⟨a, haS⟩ := fun x _ p =>
    if x ∈ S then Φ _ _ p else 1
  have hΦ' : IsCocycleOn R Φ' := by
    refine ⟨fun {x y z} p q hp hq => ?_, fun {x y} p q hp hq hpq => ?_⟩
    · by_cases hx : x ∈ S
      · have hy : y ∈ S := by simpa using hpath p hp hx 1
        simp only [Φ', if_pos hx, if_pos hy]
        exact hΦ.1 p q (hpath p hp hx) (hpath q hq hy)
      · have hy : y ∉ S := fun hy => hx <| by
          simpa using hpath p.symm (Path.symm_mem hp) hy 1
        simp [Φ', hx, hy]
    · by_cases hx : x ∈ S
      · simp only [Φ', if_pos hx]
        obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy (⟨hp, hq, hpq⟩ : p.HomotopicIn R q)
        exact (Path.HomotopicIn.of_homotopy F (S := S) fun z => by
          have := hpath (F.evalAt z.2) (fun u => hF (u, z.2)) (hpath p hp hx z.2) z.1
          exact this).cocycle_eq hΦ
      · simp [Φ', hx]
  obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' hΦ'
  have h1 : Φ _ _ l = 1 := by
    have h2 : Ψ _ _ l = 1 :=
      (hM.cocycle_eq hΨ).trans (hΨ.refl (h.subset ha))
    rw [hΨe l hl] at h2
    simpa [Φ', haS] using h2
  have hlS := hpath l hl haS
  rw [hΦl l hlS, MonoidHom.id_apply, inv_eq_one] at h1
  exact Path.HomotopicIn.mono
    ⟨hlS, fun _ => haS, Path.Homotopic.Quotient.exact h1⟩ hSR

/-- Paths of `R` that are homotopic in `M` are homotopic in `R`. -/
theorem homotopicIn (h : IsGroupoidEquiv R M) {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ R)
    (hq : ∀ t, q t ∈ R) (hM : p.HomotopicIn M q) : p.HomotopicIn R q := by
  have hqM := fun t => h.subset (hq t)
  have hl := h.homotopicIn_refl (Path.trans_mem hp (Path.symm_mem hq))
    ((hM.hcomp (.refl (Path.symm_mem hqM))).trans (Path.HomotopicIn.trans_symm' hqM))
  exact (Path.HomotopicIn.trans_refl' hp).symm.trans
    (((Path.HomotopicIn.refl hp).hcomp (Path.HomotopicIn.symm_trans' hq).symm).trans
      ((Path.HomotopicIn.assoc hp (Path.symm_mem hq) hq).symm.trans
        ((hl.hcomp (.refl hq)).trans (Path.HomotopicIn.refl_trans' hq))))

/-- **Slides.**  If every compact part of `W` slides in `W` into `R`, and `R` is an equivalence
into `M`, then so is `W`. -/
theorem of_slide (h : IsGroupoidEquiv R M) (hRW : R ⊆ W) (hWM : W ⊆ M)
    (hslide : ∀ K, IsCompact K → K ⊆ W → ∃ F : ℝ × X → X, ContinuousOn F (Icc 0 1 ×ˢ K) ∧
      (∀ x ∈ K, F (0, x) = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (u, x) ∈ W) ∧
      ∀ x ∈ K, F (1, x) ∈ R) :
    IsGroupoidEquiv W M := by
  refine h.of_subset ⟨hRW, fun x hx => ?_, fun {a a'} ha ha' p hp => ?_⟩ hWM
  · obtain ⟨F, hF, h0, hW, h1⟩ := hslide {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact ⟨_, h1 x rfl,
      { toFun := fun u : I => F (u, x)
        continuous_toFun := hF.comp_continuous (by fun_prop) fun u => ⟨u.2, rfl⟩
        source' := h0 x rfl
        target' := rfl }, fun u => hW u u.2 x rfl⟩
  obtain ⟨q, hq, hpq⟩ := h.onto ha ha' p fun t => hWM (hp t)
  refine ⟨q, hq, ?_⟩
  obtain ⟨F, hF, h0, hW, h1⟩ := hslide (range p ∪ range q)
    ((isCompact_range p.continuous).union (isCompact_range q.continuous))
    (union_subset (range_subset_iff.2 hp) (range_subset_iff.2 fun t => hRW (hq t)))
  -- the moved path and the two tracks
  have key : ∀ r : Path a a', range r ⊆ range p ∪ range q →
      ∃ r' : Path (F (1, a)) (F (1, a')), (∀ t, r' t ∈ R) ∧
        ∀ (α : Path a (F (1, a))) (β : Path a' (F (1, a'))),
          (∀ u : I, α u = F (u, a)) → (∀ u : I, β u = F (u, a')) →
            r.HomotopicIn W ((α.trans r').trans β.symm) := by
    intro r hr
    have hmem : ∀ t, r t ∈ range p ∪ range q := fun t => hr (mem_range_self t)
    refine ⟨{ toFun := fun t => F (1, r t)
              continuous_toFun := hF.comp_continuous (by fun_prop)
                fun t => ⟨right_mem_Icc.2 zero_le_one, hmem t⟩
              source' := by simp
              target' := by simp }, fun t => h1 _ (hmem t), fun α β hα hβ => ?_⟩
    let S : C(I × I, W) := ⟨fun z => ⟨F (z.1, r z.2), hW _ z.1.2 _ (hmem _)⟩,
      Continuous.subtype_mk (hF.comp_continuous (by fun_prop) fun z => ⟨z.1.2, hmem _⟩) _⟩
    let e₁ : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun u => (u, 0), by fun_prop⟩, rfl, rfl⟩
    let e₂ : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
    let e₃ : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
    let e₄ : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun u => (u, 1), by fun_prop⟩, rfl, rfl⟩
    have := unitInterval.simplyConnectedSpace_prod
    have g := (SimplyConnectedSpace.paths_homotopic e₃ ((e₁.trans e₂).trans e₄.symm)).map S
    refine ⟨fun t => by simpa [h0 _ (hmem t)] using hW 0 (left_mem_Icc.2 zero_le_one) _ (hmem t),
      Path.trans_mem (Path.trans_mem (fun u => (hα u).symm ▸ hW _ u.2 _ (by simp))
        fun t => hW _ (right_mem_Icc.2 zero_le_one) _ (hmem t))
        (Path.symm_mem fun u => (hβ u).symm ▸ hW _ u.2 _ (by simp)),
      Path.Homotopic.of_forall_eq (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) g⟩
    · exact (h0 _ (hmem t)).symm
    · show ((α.trans _).trans β.symm) t = F (((((e₁.trans e₂).trans e₄.symm) t).1 : ℝ),
        r (((e₁.trans e₂).trans e₄.symm) t).2)
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact (hα _).trans (congrArg (fun x => F (_, x)) r.source.symm)
      · rfl
      · exact (hβ _).trans (congrArg (fun x => F (_, x)) r.target.symm)
  have haK : a ∈ range p ∪ range q := Or.inl ⟨0, p.source⟩
  have ha'K : a' ∈ range p ∪ range q := Or.inl ⟨1, p.target⟩
  obtain ⟨p', hp', hpp⟩ := key p subset_union_left
  obtain ⟨q', hq', hqq⟩ := key q subset_union_right
  let α : Path a (F (1, a)) :=
    { toFun := fun u : I => F (u, a)
      continuous_toFun := hF.comp_continuous (by fun_prop) fun u => ⟨u.2, haK⟩
      source' := h0 a haK
      target' := rfl }
  let β : Path a' (F (1, a')) :=
    { toFun := fun u : I => F (u, a')
      continuous_toFun := hF.comp_continuous (by fun_prop) fun u => ⟨u.2, ha'K⟩
      source' := h0 a' ha'K
      target' := rfl }
  have hαW : ∀ u, α u ∈ W := fun u => hW u u.2 a haK
  have hβW : ∀ u, β u ∈ W := fun u => hW u u.2 a' ha'K
  have hp1 := hpp α β (fun _ => rfl) fun _ => rfl
  have hq1 := hqq α β (fun _ => rfl) fun _ => rfl
  refine hp1.trans (Path.HomotopicIn.trans ?_ hq1.symm)
  refine ((Path.HomotopicIn.refl hαW).hcomp ?_).hcomp (.refl (Path.symm_mem hβW))
  refine (h.homotopicIn hp' hq' ?_).mono hRW
  have hαM := fun u => hWM (hαW u)
  have hβM := fun u => hWM (hβW u)
  have hp'M := fun t => h.subset (hp' t)
  have hq'M := fun t => h.subset (hq' t)
  -- cancel the tracks in `M`
  have strip : ∀ {r : Path (F (1, a)) (F (1, a'))}, (∀ t, r t ∈ M) →
      r.HomotopicIn M (α.symm.trans (((α.trans r).trans β.symm).trans β)) := by
    intro r hr
    refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl (Path.symm_mem hαM)).hcomp
      (Path.HomotopicIn.assoc (Path.trans_mem hαM hr) (Path.symm_mem hβM) hβM).symm)
    refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl (Path.symm_mem hαM)).hcomp
      (((Path.HomotopicIn.refl (Path.trans_mem hαM hr))).hcomp
        (Path.HomotopicIn.symm_trans' hβM).symm))
    refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl (Path.symm_mem hαM)).hcomp
      (Path.HomotopicIn.trans_refl' (Path.trans_mem hαM hr)).symm)
    refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc (Path.symm_mem hαM) hαM hr)
    exact (Path.HomotopicIn.refl_trans' hr).symm.trans
      ((Path.HomotopicIn.symm_trans' hαM).symm.hcomp (.refl hr))
  exact (strip hp'M).trans (((Path.HomotopicIn.refl (Path.symm_mem hαM)).hcomp
    ((((hp1.mono hWM).symm.trans hpq).trans (hq1.mono hWM)).hcomp (.refl hβM))).trans
      (strip hq'M).symm)

end IsGroupoidEquiv

end FarFloer.FibredDetection
