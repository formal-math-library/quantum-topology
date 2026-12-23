import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace CoordinateFree

open CategoryTheory OnePoint Topology

/-- Over this topology, Elmendorf's criterion stated for every space `T` is false at
universe level `0`: the real line with the cocountable topology, a two-valued family into
`S(X, Y)` over `ℝ⁰`, and evaluation at `true`, which is continuous on `S(X, Y)`. -/
theorem restored_row_false :
    ¬ (∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      {U' : Type} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
      {L : Type} [TopologicalSpace L]
      (ι : C(L, LinearIsometrySpace U U')) (X : Spectrum.{0, 0} (IndexingSet.univ (U := U)))
      (Y : Spectrum.{0, 0} (IndexingSet.univ (U := U'))) {T : Type}
      [TopologicalSpace T] (h : T → ParamMapSpace ι X Y) (hc : Continuous fun t => (h t).1)
      (g : TwistedHom (ι.comp ⟨fun t => (h t).1, hc⟩) X.obj Y.obj) (_ : ∀ t, g.hom t = (h t).2),
      Continuous h) := by
  intro H
  have hE : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {E' : Type}
      [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (f : E →ₗᵢ[ℝ] E')
      (X : Spectrum.{0, 0} (IndexingSet.univ (U := E)))
      (Y : Spectrum.{0, 0} (IndexingSet.univ (U := E'))) (V : (IndexingSet.univ : IndexingSet E))
      (x : X.obj.space V),
      Continuous fun s : ParamMapSpace (ContinuousMap.const Unit (⟨f⟩ : LinearIsometrySpace E E'))
        X Y => show Y.obj.space (IndexingSet.mapIsometry f V) from s.2.map V x := by
    intro E _ _ E' _ _ f X Y V x
    refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun τ =>
      continuous_iSup_dom.2 fun hT => continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun h =>
        continuous_iSup_dom.2 fun hc => continuous_iSup_dom.2 fun hg =>
          continuous_coinduced_dom.2 ?_
    letI := τ
    haveI := hT
    obtain ⟨g, hg⟩ := hg
    have hK : ∀ t ∈ (Set.univ : Set T), (IndexingSet.mapIsometry (((ContinuousMap.const Unit
        (⟨f⟩ : LinearIsometrySpace E E')).comp ⟨fun t => (h t).1, hc⟩) t).toLinearIsometry
          V).1 ≤ (IndexingSet.mapIsometry f V).1 := fun _ _ => le_rfl
    have hs : Continuous fun t : T => ((OnePoint.some ⟨(t, 0), Set.mem_univ t,
        Submodule.zero_mem _⟩ : OnePoint {p : T × (IndexingSet.mapIsometry f V).1 //
          p.1 ∈ Set.univ ∧ (p.2 : E') ∈ (IndexingSet.mapIsometry (((ContinuousMap.const Unit
            (⟨f⟩ : LinearIsometrySpace E E')).comp ⟨fun t => (h t).1, hc⟩) p.1).toLinearIsometry
              V).1ᗮ}), x) :=
      (OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk _)).prodMk
        continuous_const
    refine ((g.continuous_thom Set.univ isCompact_univ V (IndexingSet.mapIsometry f V) hK).comp
      hs).congr fun t => ?_
    change Y.obj.structureMap _ _ _ ((g.hom t).map V x, _) = (h t).2.map V x
    rw [hg t]
    exact Y.obj.structureMap_self _ _
  haveI hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩
  have hdisc : ∀ (V W : (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 0)))),
      DiscreteTopology (Bool × OnePoint ↥(W.1 ⊓ V.1ᗮ)) := fun V W => by
    haveI : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
    exact Finite.instDiscreteTopology
  let P : Prespectrum.{0, 0} (IndexingSet.univ (U := EuclideanSpace ℝ (Fin 0))) :=
    { space := fun _ => Bool
      topologicalSpace := fun _ => inferInstance
      base := fun _ => false
      structureMap := fun V W _ => ⟨fun p => p.2.elim false fun _ => p.1, by
        haveI := hdisc V W
        exact continuous_of_discreteTopology⟩
      structureMap_base := fun _ _ _ a => by induction a using OnePoint.rec <;> rfl
      structureMap_infty := fun _ _ _ _ => rfl
      structureMap_self := fun _ _ => rfl
      structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }
  have hPs : Prespectrum.IsSpectrum P := by
    intro V W h
    obtain rfl : V = W := Subtype.ext ((Submodule.eq_bot_of_subsingleton).trans
      (Submodule.eq_bot_of_subsingleton).symm)
    let e : P.space V ≃ₜ
        ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (P.base V) :=
      { toFun := P.adjointStructureMap V V h
        invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
        left_inv := fun x => P.structureMap_self V x
        right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
          induction a using OnePoint.rec with
          | infty => exact φ.2.symm
          | coe a =>
            rw [Subsingleton.elim a 0]
            exact P.structureMap_self V _)
        continuous_toFun := (P.structureMap V V h).curry.continuous.subtype_mk _
        continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
    exact e.isHomeomorph
  let S : Spectrum.{0, 0} (IndexingSet.univ (U := EuclideanSpace ℝ (Fin 0))) := ⟨P, hPs⟩
  let f : EuclideanSpace ℝ (Fin 0) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) := LinearIsometry.id
  let φ₁ : P ⟶ P.pullback f := ⟨fun _ => ContinuousMap.id Bool, fun _ => rfl, fun _ _ _ p => by
    obtain ⟨x, a⟩ := p
    induction a using OnePoint.rec <;> rfl⟩
  let φ₀ : P ⟶ P.pullback f := Prespectrum.constHom P (P.pullback f)
  let V₀ : (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 0))) :=
    ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 0))) from inferInstance⟩
  have hF := @hE (EuclideanSpace ℝ (Fin 0)) _ _ (EuclideanSpace ℝ (Fin 0)) _ _ f S S V₀ true
  letI τ : TopologicalSpace ℝ :=
    { IsOpen := fun s => s = ∅ ∨ sᶜ.Countable
      isOpen_univ := Or.inr (by rw [Set.compl_univ]; exact Set.countable_empty)
      isOpen_inter := fun s t hs ht => by
        rcases hs with rfl | hs
        · exact Or.inl (Set.empty_inter t)
        rcases ht with rfl | ht
        · exact Or.inl (Set.inter_empty s)
        exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
      isOpen_sUnion := fun S hS => by
        by_cases h : ∃ s ∈ S, s ≠ ∅
        · obtain ⟨s, hs, hne⟩ := h
          exact Or.inr (((hS s hs).resolve_left hne).mono
            (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hs)))
        · push_neg at h
          exact Or.inl (Set.sUnion_eq_empty.2 h) }
  haveI : T1Space ℝ := ⟨fun x => isOpen_compl_iff.1
    (Or.inr (by rw [compl_compl]; exact Set.countable_singleton x))⟩
  have hcomp : ∀ K : Set ℝ, IsCompact K → K.Finite := by
    intro K hK
    by_contra hinf
    let e := Set.Infinite.natEmbedding K hinf
    let D : Set ℝ := Set.range fun n => (e n : ℝ)
    have hD : D.Countable := Set.countable_range _
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n : ℕ => (D \ {(e n : ℝ)})ᶜ)
      (fun n => Or.inr (by rw [compl_compl]; exact hD.mono Set.diff_subset))
      (fun x _ => Set.mem_iUnion.2 (by
        by_cases hxD : x ∈ D
        · obtain ⟨n, rfl⟩ := hxD
          exact ⟨n, fun h => h.2 rfl⟩
        · exact ⟨0, fun h => hxD h.1⟩))
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
    have hmem := ht (e n).2
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i, hi, hmem⟩ := hmem
    have hni : (e n : ℝ) = e i := by
      by_contra hne
      exact hmem ⟨⟨n, rfl⟩, hne⟩
    exact hn (e.injective (Subtype.ext hni) ▸ hi)
  let ι := ContinuousMap.const Unit (⟨f⟩ : LinearIsometrySpace (EuclideanSpace ℝ (Fin 0))
    (EuclideanSpace ℝ (Fin 0)))
  classical
  let h : ℝ → ParamMapSpace ι S S := fun t => ⟨(), if t = 0 then φ₁ else φ₀⟩
  have hc : Continuous fun t => (h t).1 := continuous_const
  let g : TwistedHom (ι.comp ⟨fun t => (h t).1, hc⟩) S.obj S.obj :=
    { hom := fun t => (h t).2
      continuous_thom := fun K hK V W _ => by
        haveI : Finite K := (hcomp K hK).to_subtype
        haveI : Finite {p : ℝ × W.1 // p.1 ∈ K ∧ (p.2 : EuclideanSpace ℝ (Fin 0)) ∈
            (IndexingSet.mapIsometry ((ι.comp ⟨fun t => (h t).1, hc⟩) p.1).toLinearIsometry
              V).1ᗮ} :=
          Finite.of_injective (fun p => (⟨p.1.1, p.2.1⟩ : K)) fun p q hpq =>
            Subtype.ext (Prod.ext (congrArg Subtype.val hpq) (Subsingleton.elim _ _))
        haveI : Finite (OnePoint {p : ℝ × W.1 // p.1 ∈ K ∧ (p.2 : EuclideanSpace ℝ (Fin 0)) ∈
            (IndexingSet.mapIsometry ((ι.comp ⟨fun t => (h t).1, hc⟩) p.1).toLinearIsometry
              V).1ᗮ}) :=
          inferInstanceAs (Finite (Option _))
        have key : ∀ (A B C : Type) {tA : TopologicalSpace A} {tB : TopologicalSpace B}
            {tC : TopologicalSpace C}, Finite A → T1Space A → Finite B → T1Space B →
            ∀ F : A × B → C, Continuous F := fun _ _ _ _ _ _ _ _ _ _ _ =>
          continuous_of_discreteTopology
        refine key _ _ _ ?_ ?_ ?_ ?_ _
        · infer_instance
        · infer_instance
        · exact inferInstanceAs (Finite Bool)
        · exact inferInstanceAs (T1Space Bool) }
  have hcont : Continuous h := H ι S S h hc g fun _ => rfl
  have hopen := (isOpen_discrete ({true} : Set Bool)).preimage (hF.comp hcont)
  have hpre : (fun t => (show S.obj.space (IndexingSet.mapIsometry f V₀) from
      (h t).2.map V₀ true)) ⁻¹' {true} = {0} := by
    ext t
    show ((if t = 0 then φ₁ else φ₀).map V₀ true = true) ↔ t = 0
    by_cases ht : t = 0
    · rw [if_pos ht]
      exact iff_of_true rfl ht
    · rw [if_neg ht]
      exact iff_of_false Bool.false_ne_true ht
  change IsOpen ((fun t => (show S.obj.space (IndexingSet.mapIsometry f V₀) from
      (h t).2.map V₀ true)) ⁻¹' {true}) at hopen
  rw [hpre] at hopen
  rcases hopen with h0 | h0
  · exact Set.singleton_ne_empty 0 h0
  · exact Cardinal.not_countable_real (by
      rw [← Set.union_compl_self ({0} : Set ℝ)]
      exact (Set.countable_singleton 0).union h0)

end CoordinateFree
