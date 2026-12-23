/-
The associativity and unit laws of the disjoint union of vectors.
-/
import Canon.CGP.StructureCylinder
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.RelabelUnion
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.CGP.UnionAssociative
import Canon.Lemmas.CGP.UnionMapExists

/-!
# The laws of the disjoint union of vectors

The values of the pairings of a filling do not see how its incoming surface without points is
labelled.  So the maps of the associators and of the unitors carry the vectors of disjoint unions to
vectors of fillings with the pairings of the other disjoint unions.  Let `Z` have at most one value
on every closed decorated cobordism, as an invariant does.  Then a vector is fixed by the values of
its pairings, and these maps carry the vectors of the disjoint unions to one another.

## Main results

* `CGP.StateSpace.of_eq_of_pairingValues`: vectors with the same values of pairings are equal.
* `CGP.IsStateMap.exists_of_isAssociator`, `CGP.IsStateMap.exists_of_isLeftUnitor`,
  `CGP.IsStateMap.exists_of_isRightUnitor`: the same pairings, for any `Z`.
* `CGP.IsStateMap.apply_of_isAssociator`, `CGP.IsStateMap.apply_of_isLeftUnitor`,
  `CGP.IsStateMap.apply_of_isRightUnitor`: the maps of the structure cobordisms on the vectors of
  disjoint unions.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S T U E E₁ E₂ E₃ : DecoratedSurface r}
  (hZ : ∀ (F G : DecoratedSurface r) (_ : IsEmpty F.surface.carrier) (_ : IsEmpty G.surface.carrier)
    (X : DecoratedCobordism F G), {v | X.IsValue v}.Subsingleton)
include hZ

/-- A pairing with a surface without points at the far end has at most one value. -/
theorem subsingleton_pairingValues {F : DecoratedSurface r} [IsEmpty F.surface.carrier]
    (N : DecoratedCobordism S F) (M : Filling S) : (pairingValues N M).Subsingleton := by
  have := M.1.2
  obtain ⟨X, hX⟩ := M.2.exists_isGluing N
  rw [pairingValues_eq N M hX]
  exact hZ _ _ M.1.2 inferInstance X

/-- Two fillings with the same values of all pairings have the same vector. -/
theorem StateSpace.of_eq_of_pairingValues [hE : IsEmpty E.surface.carrier]
    [hE₁ : IsEmpty E₁.surface.carrier] {M : DecoratedCobordism E S}
    {M' : DecoratedCobordism E₁ S}
    (h : ∀ (F : DecoratedSurface r) (_ : IsEmpty F.surface.carrier) (N : DecoratedCobordism S F),
      pairingValues N ⟨⟨E, hE⟩, M⟩ = pairingValues N ⟨⟨E₁, hE₁⟩, M'⟩) :
    StateSpace.of M = StateSpace.of M' := by
  refine (Submodule.Quotient.eq (stateKernel S) (x := Finsupp.single (⟨⟨E, hE⟩, M⟩ : Filling S) 1)
    (y := Finsupp.single (⟨⟨E₁, hE₁⟩, M'⟩ : Filling S) 1)).2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  intro F N z
  have := F.2
  have e : ∀ W : Filling S, Finsupp.linearCombination ℂ z.1 (Finsupp.single W 1) = z.1 W :=
    fun W => by rw [Finsupp.linearCombination_single, one_smul]
  refine (map_sub _ _ _).trans (sub_eq_zero.2 ((e _).trans (Eq.trans ?_ (e _).symm)))
  rcases (z.2 ⟨⟨E, hE⟩, M⟩).1 with h1 | ⟨h1, h1'⟩ <;>
    rcases (z.2 ⟨⟨E₁, hE₁⟩, M'⟩).1 with h2 | ⟨h2, h2'⟩
  · exact subsingleton_pairingValues hZ N _ (h F.1 F.2 N ▸ h1) h2
  · exact absurd h1 (by rw [h F.1 F.2 N, h2]; exact Set.notMem_empty _)
  · exact absurd h2 (by rw [← h F.1 F.2 N, h1]; exact Set.notMem_empty _)
  · rw [h1', h2']

omit hZ in
/-- The values of the pairings of a filling do not change when its incoming end is relabelled. -/
theorem pairingValues_relabelIn [hE : IsEmpty E.surface.carrier] [hE₁ : IsEmpty E₁.surface.carrier]
    (M : DecoratedCobordism E S) (e : E₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (he : E₁.surface.orientation.Preserves E.surface.orientation e)
    (hem : MarkedPoint.map e '' E₁.marks = E.marks) (heb : ∀ i, e (E₁.base i) ∈ range E.base)
    (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      E₁.cohomologyClass E.cohomologyClass) {F : DecoratedSurface r} [IsEmpty F.surface.carrier]
    (N : DecoratedCobordism S F) :
    pairingValues N ⟨⟨E₁, hE₁⟩, M.relabelIn e he hem heb hec⟩ = pairingValues N ⟨⟨E, hE⟩, M⟩ := by
  obtain ⟨Y, hY⟩ := M.exists_isGluing N
  refine ((pairingValues_eq N (⟨⟨E₁, inferInstance⟩, M.relabelIn e he hem heb hec⟩ : Filling S)
    (hY.relabelIn e he hem heb hec)).trans ?_).trans
      (pairingValues_eq N (⟨⟨E, inferInstance⟩, M⟩ : Filling S) hY).symm
  exact Set.ext fun v => DecoratedCobordism.isValue_relabelIn_iff e he hem heb hec v

omit hZ in
/-- The map of a mapping cylinder of `f`, which carries the Lagrangian subspace, sends the vector
of `W` to that of every `W'` which is `W` with its outgoing end read through `f⁻¹`. -/
theorem IsStateMap.apply_of_isMappingCylinder [IsEmpty E.surface.carrier]
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) (hb : ∀ i, f (S.base i) ∈ range T.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass T.cohomologyClass)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    {C : DecoratedCobordism S T} (hC : C.IsMappingCylinder f)
    {g : StateSpace r S →ₗ[ℂ] StateSpace r T} (hg : IsStateMap C g)
    (W : DecoratedCobordism E T) :
    g (StateSpace.of (W.relabelOut f hf hm hb hc)) = StateSpace.of W := by
  obtain ⟨C₀, hC₀, hglue⟩ :=
    DecoratedCobordism.exists_isGluing_isMappingCylinder f hf hm hb hc
  have hmap : T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      S.lagrangian := by
    rw [← hL]
    refine Submodule.map_comap_eq_of_surjective (fun a => ?_) _
    refine ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩ a, ?_⟩
    rw [map_map_singularCohomology, show (ContinuousMap.comp ⟨f.symm, f.symm.continuous⟩
        ⟨f, f.continuous⟩ : C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id _ from
      ContinuousMap.ext f.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  have h := (hglue E (W.relabelOut f hf hm hb hc)).2 hmap
  have e : (W.relabelOut f hf hm hb hc).relabelOut f.symm (preserves_symm f hf)
      (MarkedPoint.map_symm_image f hm) (DecoratedSurface.symm_base_mem_range hb)
      (DecoratedSurface.isPullbackOn_symm hb hm hc) = W :=
    DecoratedCobordism.relabelOut_symm_relabelOut W (preserves_symm f hf)
      (MarkedPoint.map_symm_image f hm) (DecoratedSurface.symm_base_mem_range hb)
      (DecoratedSurface.isPullbackOn_symm hb hm hc)
  rw [e] at h
  exact hg E _ W (h.congr_isMappingCylinder hC₀ hC)

omit hZ in
/-- The incoming and the outgoing end are relabelled in any order. -/
theorem DecoratedCobordism.relabelOut_relabelIn (M : DecoratedCobordism E S)
    (f : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : T.surface.orientation.Preserves S.surface.orientation f)
    (hm : MarkedPoint.map f '' T.marks = S.marks) (hb : ∀ i, f (T.base i) ∈ range S.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      T.cohomologyClass S.cohomologyClass)
    (e : E₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (he : E₁.surface.orientation.Preserves E.surface.orientation e)
    (hem : MarkedPoint.map e '' E₁.marks = E.marks) (heb : ∀ i, e (E₁.base i) ∈ range E.base)
    (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      E₁.cohomologyClass E.cohomologyClass) :
    (M.relabelOut f hf hm hb hc).relabelIn e he hem heb hec =
      (M.relabelIn e he hem heb hec).relabelOut f hf hm hb hc := by
  let G := (M.relabelOut f hf hm hb hc).relabelInGraph e he hem
  let i₁ : C(↥G.supportᶜ, ↥((M.relabelOut f hf hm hb hc).graph.support)ᶜ) :=
    (M.relabelOut f hf hm hb hc).relabelInCompl e he hem
  let i₂ : C(↥G.supportᶜ, ↥((M.relabelIn e he hem heb hec).graph.support)ᶜ) :=
    (M.relabelIn e he hem heb hec).relabelOutCompl f hf hm
  have h₁ : MapsTo i₁ G.basePoints (M.relabelOut f hf hm hb hc).graph.basePoints :=
    (M.relabelOut f hf hm hb hc).mapsTo_relabelInCompl e he hem heb
  have h₂ : MapsTo i₂ G.basePoints (M.relabelIn e he hem heb hec).graph.basePoints :=
    (M.relabelIn e he hem heb hec).mapsTo_relabelOutCompl f hf hm hb
  have h : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 i₁ h₁
        (M.relabelOut f hf hm hb hc).cohomologyClass =
      relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 i₂ h₂
        (M.relabelIn e he hem heb hec).cohomologyClass := by
    have h₁' : MapsTo ((M.relabelOutCompl f hf hm).comp i₁) G.basePoints M.graph.basePoints :=
      (M.mapsTo_relabelOutCompl f hf hm hb).comp h₁
    have h₂' : MapsTo ((M.relabelInCompl e he hem).comp i₂) G.basePoints M.graph.basePoints :=
      (M.mapsTo_relabelInCompl e he hem heb).comp h₂
    refine (relativeCohomology.map_map ℤ _ 1 _ i₁ _ h₁ M.cohomologyClass h₁').trans ?_
    refine Eq.trans ?_ (relativeCohomology.map_map ℤ _ 1 _ i₂ _ h₂ M.cohomologyClass h₂').symm
    exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 h₁' h₂'
      (ContinuousMap.ext fun _ => rfl)) _
  have key {B : BordismB E₁.surface T.surface} {G : CobordismGraph (S := E₁) (S' := T) B} {c c' w}
      (h : c = c') (h1 h2 h3 h4 h1' h2' h3' h4') :
      (⟨B, G, c, h1, h2, h3, w, h4⟩ : DecoratedCobordism E₁ T) =
        ⟨B, G, c', h1', h2', h3', w, h4'⟩ := by
    subst h
    rfl
  exact key h _ _ _ _ _ _ _ _

omit hZ in
/-- The map of an associator carries the vector of `(W₁ ⊔ W₂) ⊔ W₃` to that of a filling with the
pairings of `W₁ ⊔ (W₂ ⊔ W₃)`. -/
theorem IsStateMap.exists_of_isAssociator [IsEmpty E₁.surface.carrier]
    [IsEmpty E₂.surface.carrier] [IsEmpty E₃.surface.carrier]
    {W₁ : DecoratedCobordism E₁ S} {W₂ : DecoratedCobordism E₂ T} {W₃ : DecoratedCobordism E₃ U}
    {A : DecoratedCobordism (E₁.sum E₂) (S.sum T)}
    {X : DecoratedCobordism ((E₁.sum E₂).sum E₃) ((S.sum T).sum U)}
    {B : DecoratedCobordism (E₂.sum E₃) (T.sum U)}
    {Y : DecoratedCobordism (E₁.sum (E₂.sum E₃)) (S.sum (T.sum U))}
    (hA : W₁.IsDisjointUnion W₂ A) (hX : A.IsDisjointUnion W₃ X)
    (hB : W₂.IsDisjointUnion W₃ B) (hY : W₁.IsDisjointUnion B Y)
    {C : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (hC : C.IsAssociator)
    {g : StateSpace r ((S.sum T).sum U) →ₗ[ℂ] StateSpace r (S.sum (T.sum U))}
    (hg : IsStateMap C g) : ∃ (G : DecoratedSurface r) (hG : IsEmpty G.surface.carrier)
      (M : DecoratedCobordism G (S.sum (T.sum U))), g (StateSpace.of X) = StateSpace.of M ∧
        ∀ (F : DecoratedSurface r) (_ : IsEmpty F.surface.carrier)
          (N : DecoratedCobordism (S.sum (T.sum U)) F), pairingValues N ⟨⟨G, hG⟩, M⟩ =
            pairingValues N ⟨⟨E₁.sum (E₂.sum E₃), inferInstance⟩, Y⟩ := by
  obtain ⟨e, he, hem, heb, hec⟩ := DecoratedSurface.exists_relabelling_of_isEmpty
    ((E₁.sum E₂).sum E₃) (E₁.sum (E₂.sum E₃))
  let f : ((S.sum T).sum U).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S.sum (T.sum U)).surface.carrier :=
    ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface
  have hf : ((S.sum T).sum U).surface.orientation.Preserves
      (S.sum (T.sum U)).surface.orientation f :=
    ClosedOrientedManifold.preserves_sumAssoc S.surface T.surface U.surface
  have hm : MarkedPoint.map f '' ((S.sum T).sum U).marks = (S.sum (T.sum U)).marks :=
    DecoratedSurface.map_sumAssoc_image_marks S T U
  have hb : ∀ i, f (((S.sum T).sum U).base i) ∈ range (S.sum (T.sum U)).base :=
    DecoratedSurface.sumAssoc_base_mem_range S T U
  have hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      ((S.sum T).sum U).cohomologyClass (S.sum (T.sum U)).cohomologyClass :=
    DecoratedSurface.isPullbackOn_sumAssoc S T U
  have hd := hA.isDiffeomorphic_assoc hX hB hY f (fun _ => rfl) hf hm hb hc e he hem heb hec
  refine ⟨_, inferInstance, Y.relabelIn e he hem heb hec, ?_, fun F _ N =>
    pairingValues_relabelIn Y e he hem heb hec N⟩
  refine (congrArg g (hd.mk_eq_mk.trans (congrArg StateSpace.of
    (Y.relabelOut_relabelIn f hf hm hb hc e he hem heb hec)))).trans ?_
  exact IsStateMap.apply_of_isMappingCylinder hf hm hb hc
    (sumLagrangian_comap_sumAssoc S.lagrangian T.lagrangian U.lagrangian) hC hg _

/-- The map of an associator carries the vector of `(W₁ ⊔ W₂) ⊔ W₃` to that of
`W₁ ⊔ (W₂ ⊔ W₃)`. -/
theorem IsStateMap.apply_of_isAssociator [IsEmpty E₁.surface.carrier]
    [IsEmpty E₂.surface.carrier] [IsEmpty E₃.surface.carrier]
    {W₁ : DecoratedCobordism E₁ S} {W₂ : DecoratedCobordism E₂ T} {W₃ : DecoratedCobordism E₃ U}
    {A : DecoratedCobordism (E₁.sum E₂) (S.sum T)}
    {X : DecoratedCobordism ((E₁.sum E₂).sum E₃) ((S.sum T).sum U)}
    {B : DecoratedCobordism (E₂.sum E₃) (T.sum U)}
    {Y : DecoratedCobordism (E₁.sum (E₂.sum E₃)) (S.sum (T.sum U))}
    (hA : W₁.IsDisjointUnion W₂ A) (hX : A.IsDisjointUnion W₃ X)
    (hB : W₂.IsDisjointUnion W₃ B) (hY : W₁.IsDisjointUnion B Y)
    {C : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (hC : C.IsAssociator)
    {g : StateSpace r ((S.sum T).sum U) →ₗ[ℂ] StateSpace r (S.sum (T.sum U))}
    (hg : IsStateMap C g) : g (StateSpace.of X) = StateSpace.of Y := by
  obtain ⟨G, hG, M, h, hM⟩ := IsStateMap.exists_of_isAssociator hA hX hB hY hC hg
  exact h.trans (StateSpace.of_eq_of_pairingValues hZ hM)

omit hZ in
/-- The map of a left unitor carries the vector of `∅ ⊔ W` to that of a filling with the pairings
of `W`. -/
theorem IsStateMap.exists_of_isLeftUnitor [IsEmpty E.surface.carrier]
    {W : DecoratedCobordism E S}
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum E)
      ((DecoratedSurface.empty r).sum S)}
    (hX : (DecoratedCobordism.empty (r := r) 0).IsDisjointUnion W X)
    {C : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (hC : C.IsLeftUnitor)
    {g : StateSpace r ((DecoratedSurface.empty r).sum S) →ₗ[ℂ] StateSpace r S}
    (hg : IsStateMap C g) : ∃ (G : DecoratedSurface r) (hG : IsEmpty G.surface.carrier)
      (M : DecoratedCobordism G S), g (StateSpace.of X) = StateSpace.of M ∧
        ∀ (F : DecoratedSurface r) (_ : IsEmpty F.surface.carrier) (N : DecoratedCobordism S F),
          pairingValues N ⟨⟨G, hG⟩, M⟩ = pairingValues N ⟨⟨E, inferInstance⟩, W⟩ := by
  obtain ⟨e, he, hem, heb, hec⟩ := DecoratedSurface.exists_relabelling_of_isEmpty
    ((DecoratedSurface.empty r).sum E) E
  have := DecoratedCobordism.isEmpty_carrier_empty (r := r) 0
  let f : ((DecoratedSurface.empty r).sum S).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    ClosedOrientedManifold.emptySum S.surface
  have hf : ((DecoratedSurface.empty r).sum S).surface.orientation.Preserves
      S.surface.orientation f :=
    ClosedOrientedManifold.preserves_emptySum S.surface
  have hm : MarkedPoint.map f '' ((DecoratedSurface.empty r).sum S).marks = S.marks :=
    DecoratedSurface.map_emptySum_image_marks S
  have hb : ∀ i, f (((DecoratedSurface.empty r).sum S).base i) ∈ range S.base :=
    DecoratedSurface.emptySum_base_mem_range S
  have hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      ((DecoratedSurface.empty r).sum S).cohomologyClass S.cohomologyClass :=
    DecoratedSurface.isPullbackOn_emptySum S
  have hd := hX.isDiffeomorphic (DecoratedCobordism.isDisjointUnion_relabel_emptySum W
    (DecoratedCobordism.empty (r := r) 0) rfl e he hem heb hec)
  refine ⟨_, inferInstance, W.relabelIn e he hem heb hec, ?_, fun F _ N =>
    pairingValues_relabelIn W e he hem heb hec N⟩
  refine (congrArg g hd.mk_eq_mk).trans ?_
  exact IsStateMap.apply_of_isMappingCylinder hf hm hb hc
    (sumLagrangian_comap_emptySum S.lagrangian) hC hg _

/-- The map of a left unitor carries the vector of `∅ ⊔ W` to that of `W`. -/
theorem IsStateMap.apply_of_isLeftUnitor [IsEmpty E.surface.carrier]
    {W : DecoratedCobordism E S}
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum E)
      ((DecoratedSurface.empty r).sum S)}
    (hX : (DecoratedCobordism.empty (r := r) 0).IsDisjointUnion W X)
    {C : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (hC : C.IsLeftUnitor)
    {g : StateSpace r ((DecoratedSurface.empty r).sum S) →ₗ[ℂ] StateSpace r S}
    (hg : IsStateMap C g) : g (StateSpace.of X) = StateSpace.of W := by
  obtain ⟨G, hG, M, h, hM⟩ := IsStateMap.exists_of_isLeftUnitor hX hC hg
  exact h.trans (StateSpace.of_eq_of_pairingValues hZ hM)

omit hZ in
/-- The map of a right unitor carries the vector of `W ⊔ ∅` to that of a filling with the pairings
of `W`. -/
theorem IsStateMap.exists_of_isRightUnitor [IsEmpty E.surface.carrier]
    {W : DecoratedCobordism E S}
    {X : DecoratedCobordism (E.sum (DecoratedSurface.empty r))
      (S.sum (DecoratedSurface.empty r))}
    (hX : W.IsDisjointUnion (DecoratedCobordism.empty (r := r) 0) X)
    {C : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (hC : C.IsRightUnitor)
    {g : StateSpace r (S.sum (DecoratedSurface.empty r)) →ₗ[ℂ] StateSpace r S}
    (hg : IsStateMap C g) : ∃ (G : DecoratedSurface r) (hG : IsEmpty G.surface.carrier)
      (M : DecoratedCobordism G S), g (StateSpace.of X) = StateSpace.of M ∧
        ∀ (F : DecoratedSurface r) (_ : IsEmpty F.surface.carrier) (N : DecoratedCobordism S F),
          pairingValues N ⟨⟨G, hG⟩, M⟩ = pairingValues N ⟨⟨E, inferInstance⟩, W⟩ := by
  obtain ⟨e, he, hem, heb, hec⟩ := DecoratedSurface.exists_relabelling_of_isEmpty
    (E.sum (DecoratedSurface.empty r)) E
  have := DecoratedCobordism.isEmpty_carrier_empty (r := r) 0
  let f : (S.sum (DecoratedSurface.empty r)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    ClosedOrientedManifold.sumEmpty S.surface
  have hf : (S.sum (DecoratedSurface.empty r)).surface.orientation.Preserves
      S.surface.orientation f :=
    ClosedOrientedManifold.preserves_sumEmpty S.surface
  have hm : MarkedPoint.map f '' (S.sum (DecoratedSurface.empty r)).marks = S.marks :=
    DecoratedSurface.map_sumEmpty_image_marks S
  have hb : ∀ i, f ((S.sum (DecoratedSurface.empty r)).base i) ∈ range S.base :=
    DecoratedSurface.sumEmpty_base_mem_range S
  have hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      (S.sum (DecoratedSurface.empty r)).cohomologyClass S.cohomologyClass :=
    DecoratedSurface.isPullbackOn_sumEmpty S
  have hd := hX.isDiffeomorphic (DecoratedCobordism.isDisjointUnion_relabel_sumEmpty W
    (DecoratedCobordism.empty (r := r) 0) rfl e he hem heb hec)
  refine ⟨_, inferInstance, W.relabelIn e he hem heb hec, ?_, fun F _ N =>
    pairingValues_relabelIn W e he hem heb hec N⟩
  refine (congrArg g hd.mk_eq_mk).trans ?_
  exact IsStateMap.apply_of_isMappingCylinder hf hm hb hc
    (sumLagrangian_comap_sumEmpty S.lagrangian) hC hg _

/-- The map of a right unitor carries the vector of `W ⊔ ∅` to that of `W`. -/
theorem IsStateMap.apply_of_isRightUnitor [IsEmpty E.surface.carrier]
    {W : DecoratedCobordism E S}
    {X : DecoratedCobordism (E.sum (DecoratedSurface.empty r))
      (S.sum (DecoratedSurface.empty r))}
    (hX : W.IsDisjointUnion (DecoratedCobordism.empty (r := r) 0) X)
    {C : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (hC : C.IsRightUnitor)
    {g : StateSpace r (S.sum (DecoratedSurface.empty r)) →ₗ[ℂ] StateSpace r S}
    (hg : IsStateMap C g) : g (StateSpace.of X) = StateSpace.of W := by
  obtain ⟨G, hG, M, h, hM⟩ := IsStateMap.exists_of_isRightUnitor hX hC hg
  exact h.trans (StateSpace.of_eq_of_pairingValues hZ hM)

end CGP

end
