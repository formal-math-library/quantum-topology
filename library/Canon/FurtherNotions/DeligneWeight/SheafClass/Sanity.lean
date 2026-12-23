/-
Tests for the singular classes of cocycles of the constant sheaf.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.Classes
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.LocallyContractible
import Canon.FurtherNotions.DeligneWeight.Godement.Sanity
import Canon.FurtherNotions.DeligneWeight.SheafClass

/-!
# Tests for singular classes of sheaf cocycles

On a locally contractible metrizable space singular cohomology is the cohomology of the constant
sheaf: each singular class belongs to a cocycle of Godement's resolution (`singularClasses_top`),
and only the class zero belongs to a coboundary (`singularClasses_bot`, `singularClasses_range`).
The constant cochains belong to the constant sections (`mk_mem_singularClasses_span`).
-/

noncomputable section

namespace SheafClassSanity

open AlgebraicTopology ComparisonTheorems.DeligneWeight CategoryTheory FarTopology.CochainSheaf Opposite
  TopologicalSpace

variable {M : Type} [TopologicalSpace M] {i : ℕ}

/-- **Each singular class belongs to a cocycle of the constant sheaf.** -/
theorem singularClasses_top (hM : LocallyContractibleSpace M) :
    singularClasses (M := M) (i := i) ⊤ = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨s, v, hs, h⟩ := exists_ofSingular_eq hM a.2
  exact (mem_singularClasses_iff a).2 ⟨s, trivial, hs, v, h⟩

/-- In a total complex the coboundary of the part of one degree is the part of the next degree. -/
theorem totalD_degree {K : ℕ → ℕ → Type} [∀ i j, AddCommGroup (K i j)]
    (h : ∀ i j, K i j →+ K (i + 1) j) (v : ∀ i j, K i j →+ K i (j + 1)) (n : ℕ)
    (x : ∀ i j, K i j) (i j : ℕ) :
    totalD h v (fun i j => if i + j + 1 = n then x i j else 0) i j =
      if i + j = n then totalD h v x i j else 0 := by
  by_cases hn : i + j = n
  · rw [if_pos hn]
    refine congrArg₂ (fun a b : K i j => a + b) ?_ ?_
    · cases i with
      | zero => rfl
      | succ i => exact congrArg (h i j) (if_pos (by omega))
    · cases j with
      | zero => rfl
      | succ j => exact congrArg (v i j) (if_pos hn)
  · rw [if_neg hn]
    exact totalD_eq_zero (fun _ _ h => if_neg h) hn

/-- A singular cocycle that is a coboundary in the complex `RΓ(M, S)` is one of a cochain. -/
theorem mk_eq_zero_of_ofSingular_eq [MetrizableSpace M] (a : singularCocyclesB ℚ M ℚ i) {v}
    (h : ofSingular i (a : singularCochain M ℚ i) =
      DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) v) :
    (Submodule.Quotient.mk a : singularCohomologyB ℚ M ℚ i) = 0 := by
  rw [← sectionsD_top] at h
  have hv : ofSingular i (a : singularCochain M ℚ i) =
      sectionsD (cochainPresheafD ℚ (TopCat.of M)) ⊤
        fun b q => if b + q + 1 = i then v b q else 0 := by
    funext b q
    refine Eq.trans ?_ (totalD_degree _ _ i v b q).symm
    by_cases hi : b + q = i
    · exact (congrFun (congrFun h b) q).trans (if_pos hi).symm
    · exact (single_single_of_add_ne (K := fun b q =>
        (godement (cochainPresheaf ℚ (TopCat.of M) q) (b + 1)).obj (op ⊤)) (by omega) _).trans
          (if_neg hi).symm
  let e := singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ i (Homeomorph.Set.univ M).toHomotopyEquiv
  refine e.injective (Eq.trans (singularCohomologyB.mk_eq_zero_iff.2 ?_) (map_zero e).symm)
  exact mem_singularCoboundaries_of_sectionsD (X := TopCat.of M) (W := ⊤) paracompactSpace_opens
    (singularCocycleMap ℚ ℚ i _ a).2 (fun b q hbq => if_neg hbq) hv

/-- **Only the class zero belongs to the cocycle zero.** -/
theorem singularClasses_bot [MetrizableSpace M] : singularClasses (M := M) (i := i) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨s, hs, -, v, h⟩ := (mem_singularClasses_iff a).1 hc
  rw [(Submodule.mem_bot ℚ).1 hs, map_zero, zero_add] at h
  exact (Submodule.mem_bot ℚ).2 (mk_eq_zero_of_ofSingular_eq a h)

/-- The constants have no coboundary as singular cochains. -/
theorem constantPresheafHom_comp (X : TopCat.{0}) :
    constantPresheafHom ℚ X ≫ cochainPresheafD ℚ X 0 = 0 :=
  NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun c => funext fun σ =>
    (singularCoboundary_zero_apply ℚ U.unop ℚ _ σ).trans (sub_self c)))

/-- The map from the sections of the resolution of the constants to `RΓ(M, S)` commutes with the
coboundaries. -/
theorem coboundary_ofConstant (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :
    DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) (ofConstant i s) =
      ofConstant (i + 1) ((godementCoboundary _ (i + 1)).app (op ⊤) s) := by
  have h : columnD (cochainPresheafD ℚ (TopCat.of M)) ⊤ i 0 (constantGerms ⊤ s) = 0 :=
    (congrArg (fun φ => φ.app (op ⊤) s) (godementMap_comp
      (constantPresheafHom ℚ (TopCat.of M)) (cochainPresheafD ℚ _ 0) (i + 1)).symm).trans
      ((congrArg (fun φ => (godementMap φ (i + 1)).app (op ⊤) s) (constantPresheafHom_comp _)).trans
        (congrArg (fun φ : _ ⟶ godement (cochainPresheaf ℚ (TopCat.of M) 1) (i + 1) =>
          φ.app (op ⊤) s) (godementMap_zero (i + 1))))
  exact (sectionsD_top _ _).symm.trans ((GodementSanity.totalD_single' h).trans
    (congrArg (Pi.single (i + 1)) (congrArg (Pi.single 0) ((one_smul ℚ _).trans
      (godementCoboundary_constantGerms s)))))

/-- **Only the class zero belongs to a coboundary.** -/
theorem singularClasses_range [MetrizableSpace M] : singularClasses (M := M) (i := i + 1)
    (LinearMap.range ((godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app
      (op ⊤)).hom) = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨_, ⟨s, rfl⟩, -, v, h⟩ := (mem_singularClasses_iff a).1 hc
  refine (Submodule.mem_bot ℚ).2 (mk_eq_zero_of_ofSingular_eq a (v := ofConstant i s + v) ?_)
  rw [map_add, coboundary_ofConstant]
  exact h

/-- **The constant cochains belong to the constant sections.** -/
theorem mk_mem_singularClasses_span (a : singularCocyclesB ℚ M ℚ 0) {c : ℚ}
    (ha : ∀ σ, (a : singularCochain M ℚ 0) σ = c) :
    Submodule.Quotient.mk a ∈ singularClasses (Submodule.span ℚ
      {(godementCoboundary (constantPresheaf (TopCat.of M)) 0).app (op ⊤) c}) := by
  refine (mem_singularClasses_iff a).2 ⟨_, Submodule.mem_span_singleton_self _,
    congrArg (fun φ => φ.app (op ⊤) (c : (constantPresheaf (TopCat.of M)).obj (op ⊤)))
      (godementCoboundary_comp (constantPresheaf (TopCat.of M)) 0), 0, ?_⟩
  rw [map_zero, add_zero]
  let X := TopCat.of M
  have hc : singularCochainMap ℚ ℚ 0
      (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens M), M)) a =
        (constantPresheafHom ℚ X).app (op ⊤) c := funext fun σ => ha _
  exact congrArg (Pi.single 0) (congrArg (Pi.single 0) ((congrArg
    ((toDiscontinuous (cochainPresheaf ℚ X 0)).app (op ⊤)) hc).trans
      (congrArg (fun φ => φ.app (op ⊤) c) (comp_toDiscontinuous (constantPresheafHom ℚ X)))))

end SheafClassSanity

end
