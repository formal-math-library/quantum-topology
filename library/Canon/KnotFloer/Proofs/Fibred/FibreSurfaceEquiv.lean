/-
Inclusions that are equivalences of fundamental groupoids, on fundamental groups.
-/
import Canon.KnotFloer.Proofs.Fibred.Inclusions
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CocycleHom

/-!
# Equivalences of fundamental groupoids on fundamental groups

An inclusion that is an equivalence of fundamental groupoids is bijective on fundamental groups
at every point.  So are the inclusions between sets that are equivalences into a common one.

## Main results

* `FarFloer.FibredDetection.IsGroupoidEquiv.bijective_map`
* `FarFloer.FibredDetection.IsGroupoidEquiv.bijective_map_of_common`
-/

open Set Function Topology unitInterval VanKampen
open Path.Homotopic.Quotient renaming mk → qmk

namespace FarFloer.FibredDetection

variable {X : Type} [TopologicalSpace X] {A B C : Set X}

/-- An equivalence of fundamental groupoids is injective on fundamental groups. -/
theorem IsGroupoidEquiv.injective_map (h : IsGroupoidEquiv A B) (x : A) :
    Injective (FundamentalGroup.map (ContinuousMap.inclusion h.subset) x) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
  set l : Path (x : X) x := p.map continuous_subtype_val
  have hlA : ∀ t, l t ∈ A := fun t => (p t).2
  set U := pathComponentIn A (x : X)
  have hxU : (x : X) ∈ U := mem_pathComponentIn_self x.2
  have hUA : U ⊆ A := pathComponentIn_subset
  -- a path in `A` that meets the component stays in it
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hin : ∀ {a b : X} (q : Path a b), (∀ t, q t ∈ A) → ∀ s, q s ∈ U → ∀ t, q t ∈ U :=
    fun q hq s hs t => by
      have := (isPathConnected_range q.continuous).subset_pathComponentIn (mem_range_self s)
        (range_subset_iff.2 hq) (mem_range_self t)
      rwa [pathComponentIn_congr hs] at this
  obtain ⟨Φ, hΦ, hΦl⟩ := exists_isCocycleOn_of_hom (isPathConnected_pathComponentIn x.2) hxU
    (MonoidHom.id _)
  let Φ' : ∀ a b : X, Path a b → FundamentalGroup U ⟨x, hxU⟩ := fun a b q =>
    if ∀ t, q t ∈ U then Φ a b q else 1
  have hΦ' : IsCocycleOn A Φ' := by
    refine ⟨fun {a b c} q r hq hr => ?_, fun {a b} q r hq hr hqr => ?_⟩
    · by_cases hb : b ∈ U
      · have h1 := hin q hq 1 (by simpa using hb)
        have h2 := hin r hr 0 (by simpa using hb)
        simp only [Φ', if_pos (Path.trans_mem h1 h2), if_pos h1, if_pos h2]
        exact hΦ.1 q r h1 h2
      · have h1 : ¬ ∀ t, q t ∈ U := fun h => hb (by simpa using h 1)
        have h2 : ¬ ∀ t, r t ∈ U := fun h => hb (by simpa using h 0)
        have h3 : ¬ ∀ t, (q.trans r) t ∈ U := fun h => h1 fun t => by
          have := hin q hq 0 (by simpa using h 0) t
          exact this
        simp only [Φ', if_neg h3, if_neg h1, if_neg h2, one_mul]
    · by_cases ha : a ∈ U
      · have h1 := hin q hq 0 (by simpa using ha)
        have h2 := hin r hr 0 (by simpa using ha)
        simp only [Φ', if_pos h1, if_pos h2]
        obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy (⟨hq, hr, hqr⟩ : q.HomotopicIn A r)
        refine (Path.HomotopicIn.of_homotopy F fun z => ?_).cocycle_eq hΦ
        have hj := (isPathConnected_range F.continuous).subset_pathComponentIn
          (mem_range_self ((0 : I), (0 : I))) (range_subset_iff.2 hF) (mem_range_self z)
        have h0 : F ((0 : I), (0 : I)) ∈ U := by simpa using ha
        rwa [pathComponentIn_congr h0] at hj
      · have h1 : ¬ ∀ t, q t ∈ U := fun h => ha (by simpa using h 0)
        have h2 : ¬ ∀ t, r t ∈ U := fun h => ha (by simpa using h 0)
        simp only [Φ', if_neg h1, if_neg h2]
  obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' hΦ'
  have hrefl : ∀ t, (Path.refl (x : X)) t ∈ U := fun _ => hxU
  have hlU : ∀ t, l t ∈ U := hin l hlA 0 (by simpa using hxU)
  have hnull : l.HomotopicIn B (Path.refl (x : X)) :=
    ⟨fun t => h.subset (hlA t), fun _ => h.subset x.2,
      Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
        (Path.Homotopic.Quotient.eq.1 hg)⟩
  have key := hnull.cocycle_eq hΨ
  rw [hΨe l hlA, hΨe _ fun _ => x.2] at key
  simp only [Φ', if_pos hlU, if_pos hrefl] at key
  rw [hΦl l hlU, hΦl _ hrefl, inv_inj, MonoidHom.id_apply, MonoidHom.id_apply] at key
  have hU : (l.HomotopicIn U (Path.refl (x : X))) :=
    ⟨hlU, hrefl, Path.Homotopic.Quotient.eq.1 key⟩
  obtain ⟨h1, h2, hom⟩ := hU.mono hUA
  exact Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hom)

/-- An equivalence of fundamental groupoids is bijective on fundamental groups. -/
theorem IsGroupoidEquiv.bijective_map (h : IsGroupoidEquiv A B) (x : A) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion h.subset) x) :=
  ⟨h.injective_map x, h.toIsGroupoidOnto.surjective_map x⟩

/-- If two sets, one in the other, are equivalences into a third, the inclusion of the one in the
other is bijective on fundamental groups. -/
theorem IsGroupoidEquiv.bijective_map_of_common (hA : IsGroupoidEquiv A C)
    (hB : IsGroupoidEquiv B C) (hAB : A ⊆ B) (x : A) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x) := by
  have hcomp : (FundamentalGroup.map (ContinuousMap.inclusion hA.subset) x : _ → _) =
      FundamentalGroup.map (ContinuousMap.inclusion hB.subset)
          (ContinuousMap.inclusion hAB x) ∘
        FundamentalGroup.map (ContinuousMap.inclusion hAB) x :=
    funext fun g => FundamentalGroup.map_comp_apply (ContinuousMap.inclusion hB.subset)
      (ContinuousMap.inclusion hAB) x g
  have hb := hA.bijective_map x
  rw [hcomp] at hb
  exact (Bijective.of_comp_iff' (hB.bijective_map _) _).1 hb

end FarFloer.FibredDetection
