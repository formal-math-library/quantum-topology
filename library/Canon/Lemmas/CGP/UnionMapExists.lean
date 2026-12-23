/-
The disjoint union of vectors.
-/
import Canon.CGP.StateSpace
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.EmptyGluing
import Canon.Lemmas.CGP.EmptyGluingRight
import Canon.Lemmas.CGP.GluingAssociative
import Canon.Lemmas.CGP.GluingExists.Join
import Canon.Lemmas.CGP.RelabelEmpty
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.VectorEq

/-!
# The disjoint union of vectors exists

For decorated surfaces of every genus, every pairing with the disjoint unions of the fillings of
one surface and a fixed filling `M'` of another is a pairing with the fillings of the one: for `N`
from the union, glue `Id ⊔ M'` and `N` and read its incoming end through the unit
diffeomorphism.  So the disjoint union descends to the quotients by the kernels.

## Main results

* `CGP.pairingValues_eq`: the values of a pairing are those of one gluing.
* `CGP.exists_pairingValues_eq`: the fillings composed with a fixed cobordism.
* `CGP.exists_linearMap_mk_disjointUnion`: the bilinear map
  `[M] ⊗ [M'] ↦ [M ⊔ M']` exists.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' T U F : DecoratedSurface r}

/-- The values of the pairing of `N` with `M` are the values of any gluing of the two. -/
theorem pairingValues_eq (N : DecoratedCobordism S F) (M : Filling S)
    {Z : DecoratedCobordism M.1.1 F} (hZ : DecoratedCobordism.IsGluing M.2 N Z) :
    pairingValues N M = {v | Z.IsValue v} := by
  refine Subset.antisymm ?_ fun v hv => ⟨M.2, Z, .refl _, hZ, hv⟩
  rintro v ⟨M', X, hd, hX, hv⟩
  exact hv.of_isDiffeomorphic (hX.isDiffeomorphic_congr hd.symm (.refl _) hZ)

/-- Composed with a fixed decorated cobordism `K`, after their two ends have been relabelled, the
fillings of `S` pair with `N` as they pair with one decorated cobordism from `S`. -/
theorem exists_pairingValues_eq
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S'.surface.orientation.Preserves S.surface.orientation f)
    (hm : MarkedPoint.map f '' S'.marks = S.marks) (hb : ∀ i, f (S'.base i) ∈ range S.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S'.cohomologyClass S.cohomologyClass)
    (hL : S'.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (K : DecoratedCobordism S' U) (N : DecoratedCobordism U F) [IsEmpty F.surface.carrier] :
    ∃ N₀ : DecoratedCobordism S F, ∀ (W : Filling S) (G : Filling U)
      (e : G.1.1.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ W.1.1.surface.carrier)
      (he : G.1.1.surface.orientation.Preserves W.1.1.surface.orientation e)
      (hem : MarkedPoint.map e '' G.1.1.marks = W.1.1.marks)
      (heb : ∀ i, e (G.1.1.base i) ∈ range W.1.1.base)
      (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
        G.1.1.cohomologyClass W.1.1.cohomologyClass),
      ((DecoratedCobordism.relabelIn W.2 e he hem heb hec).relabelOut f hf hm hb hc).IsGluing K
          G.2 → pairingValues N G = pairingValues N₀ W := by
  obtain ⟨N₁, hN₁⟩ := K.exists_isGluing N
  let N₀ := N₁.relabelIn f.symm (preserves_symm f hf) (MarkedPoint.map_symm_image f hm)
    (DecoratedSurface.symm_base_mem_range hb) (DecoratedSurface.isPullbackOn_symm hb hm hc)
  refine ⟨N₀, fun W G e he hem heb hec hG => ?_⟩
  have := W.1.2
  have := G.1.2
  obtain ⟨Z, hZ⟩ := DecoratedCobordism.exists_isGluing G.2 N
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing W.2 N₀
  have hZ' := hG.assoc hN₁ hZ
  obtain ⟨w, hw, hwe⟩ := hZ'.relabel_middle f.symm (preserves_symm f hf)
    (MarkedPoint.map_symm_image f hm) (DecoratedSurface.symm_base_mem_range hb)
    (DecoratedSurface.isPullbackOn_symm hb hm hc)
  obtain rfl : w = Z.weight := hwe <| by
    rw [← hL]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b hb => ?_) fun a ha => ⟨_, ha, ?_⟩
    · show singularCohomologyB.map ℝ ℝ 1 _ (singularCohomologyB.map ℝ ℝ 1 _ b) ∈ S'.lagrangian
      rw [map_map_singularCohomology, show (ContinuousMap.comp ⟨f.symm, f.symm.continuous⟩
          ⟨f, f.continuous⟩ : C(S'.surface.carrier, S'.surface.carrier)) = ContinuousMap.id _ from
        ContinuousMap.ext f.symm_apply_apply, singularCohomologyB.map_id]
      exact hb
    · rw [map_map_singularCohomology, show (ContinuousMap.comp ⟨f, f.continuous⟩
          ⟨f.symm, f.symm.continuous⟩ : C(S.surface.carrier, S.surface.carrier)) =
            ContinuousMap.id _ from ContinuousMap.ext f.apply_symm_apply,
        singularCohomologyB.map_id, LinearMap.id_apply]
  have hW : ((DecoratedCobordism.relabelIn W.2 e he hem heb hec).relabelOut f hf hm hb
      hc).relabelOut f.symm (preserves_symm f hf) (MarkedPoint.map_symm_image f hm)
        (DecoratedSurface.symm_base_mem_range hb)
        (DecoratedSurface.isPullbackOn_symm hb hm hc) =
      DecoratedCobordism.relabelIn W.2 e he hem heb hec :=
    DecoratedCobordism.relabelOut_symm_relabelOut _ (preserves_symm f hf)
      (MarkedPoint.map_symm_image f hm) (DecoratedSurface.symm_base_mem_range hb)
      (DecoratedSurface.isPullbackOn_symm hb hm hc)
  rw [hW] at hw
  have hd' := hw.isDiffeomorphic (hY.relabelIn e he hem heb hec)
  rw [pairingValues_eq N G hZ, pairingValues_eq N₀ W hY]
  ext v
  exact ⟨fun h => (DecoratedCobordism.isValue_relabelIn_iff (X := Y) e he hem heb hec v).1
      (h.of_isDiffeomorphic hd'),
    fun h => ((DecoratedCobordism.isValue_relabelIn_iff (X := Y) e he hem heb hec v).2
      h).of_isDiffeomorphic hd'.symm⟩

/-- A function of two basis vectors which carries two submodules into a third induces a bilinear
map of the quotients. -/
theorem exists_linearMap₂_quotient {R : Type*} [CommRing R] {α β γ : Type*}
    (g : α → β → γ) {K : Submodule R (α →₀ R)} {L : Submodule R (β →₀ R)}
    {P : Submodule R (γ →₀ R)} (hl : ∀ b, ∀ x ∈ K, x.mapDomain (fun a => g a b) ∈ P)
    (hr : ∀ a, ∀ y ∈ L, y.mapDomain (g a) ∈ P) :
    ∃ u : (α →₀ R) ⧸ K →ₗ[R] (β →₀ R) ⧸ L →ₗ[R] (γ →₀ R) ⧸ P,
      ∀ a b, u (Submodule.Quotient.mk (Finsupp.single a 1))
        (Submodule.Quotient.mk (Finsupp.single b 1)) =
          Submodule.Quotient.mk (Finsupp.single (g a b) 1) := by
  let c : α → (β →₀ R) ⧸ L →ₗ[R] (γ →₀ R) ⧸ P := fun a =>
    L.liftQ (P.mkQ.comp (Finsupp.lmapDomain R R (g a))) fun y hy =>
      (Submodule.Quotient.mk_eq_zero P).2 (hr a y hy)
  have hc : K ≤ LinearMap.ker (Finsupp.linearCombination R c) := fun x hx => by
    refine LinearMap.mem_ker.2 (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun b t => ?_))
    have e : (LinearMap.applyₗ (Submodule.Quotient.mk (p := L) (Finsupp.single b t))).comp
          (Finsupp.linearCombination R c) =
        t • P.mkQ.comp (Finsupp.lmapDomain R R fun a => g a b) :=
      Finsupp.lhom_ext fun a s => by
        rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
          LinearMap.smul_apply]
        show s • P.mkQ (Finsupp.mapDomain (g a) (Finsupp.single b t)) =
          t • P.mkQ (Finsupp.mapDomain (fun a => g a b) (Finsupp.single a s))
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← map_smul, ← map_smul,
          Finsupp.smul_single', Finsupp.smul_single', mul_comm]
    exact (LinearMap.congr_fun e x).trans
      (by simp [(Submodule.Quotient.mk_eq_zero P).2 (hl b x hx)])
  refine ⟨K.liftQ _ hc, fun a b => ?_⟩
  show Finsupp.linearCombination R c (Finsupp.single a 1) _ = _
  rw [Finsupp.linearCombination_single, one_smul]
  exact congrArg P.mkQ Finsupp.mapDomain_single

/-- A map of fillings which turns every pairing into a pairing carries the kernel into the
kernel. -/
theorem mapDomain_mem_stateKernel_of_pairingValues {g : Filling S → Filling U}
    (hex : ∀ (E : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (N : DecoratedCobordism U E), ∃ (E₀ : DecoratedSurface r) (_ : IsEmpty E₀.surface.carrier)
        (N₀ : DecoratedCobordism S E₀), ∀ M, pairingValues N (g M) = pairingValues N₀ M)
    (hcongr : ∀ (M : Filling S) (M' : DecoratedCobordism M.1.1 S), M.2.IsDiffeomorphic M' →
      ∀ (E : DecoratedSurface r) (N : DecoratedCobordism U E) (z : Filling U → ℂ),
        IsPairing N z → z (g ⟨M.1, M'⟩) = z (g M))
    {x : Filling S →₀ ℂ} (hx : x ∈ stateKernel S) : x.mapDomain g ∈ stateKernel U := by
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  rintro ⟨E, hE⟩ N ⟨z, hz⟩
  obtain ⟨E₀, hE₀, N₀, hN₀⟩ := hex E hE N
  rw [Finsupp.linearCombination_mapDomain]
  exact hx ⟨E₀, hE₀⟩ N₀ ⟨z ∘ g, fun M =>
    ⟨by rw [← hN₀ M]; exact (hz (g M)).1, fun M' h => hcongr M M' h E N z hz⟩⟩

/-- A filling is the gluing of an empty decorated cobordism and itself with its incoming end read
as another surface without points. -/
theorem exists_isGluing_relabelIn {E E₁ : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E₁.surface.carrier] (M : DecoratedCobordism E T)
    (e : E₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (he : E₁.surface.orientation.Preserves E.surface.orientation e)
    (hem : MarkedPoint.map e '' E₁.marks = E.marks) (heb : ∀ i, e (E₁.base i) ∈ range E.base)
    (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      E₁.cohomologyClass E.cohomologyClass) :
    ∃ (O : DecoratedCobordism E E₁) (_ : IsEmpty O.toBordismB.carrier),
      O.weight = 0 ∧ O.IsGluing (M.relabelIn e he hem heb hec) M := by
  have := DecoratedCobordism.subsingleton_singularCohomology_surface E
  have := DecoratedCobordism.subsingleton_singularCohomology_surface E₁
  refine ⟨(DecoratedCobordism.ofIsEmpty E E 0).relabelOut e he hem heb hec,
    inferInstanceAs (IsEmpty (DecoratedCobordism.ofIsEmpty E E 0).toBordismB.carrier), rfl, ?_⟩
  obtain ⟨w, hw, hwe⟩ :=
    (DecoratedCobordism.isGluing_ofIsEmpty_left E M 0).relabel_middle e he hem heb hec
  have hM : ({ M with weight := w } : DecoratedCobordism E T) = M := by
    rw [hwe (Subsingleton.elim _ _)]
    simp
  rwa [hM] at hw

/-- The union with a fixed filling `M'` of `T` on the right turns pairings into pairings. -/
theorem exists_pairingValues_union_right
    {E' : DecoratedSurface r} [IsEmpty E'.surface.carrier] (M' : DecoratedCobordism E' T)
    [IsEmpty F.surface.carrier] (N : DecoratedCobordism (S.sum T) F) :
    ∃ N₀ : DecoratedCobordism S F, ∀ (W : Filling S) (he : IsEmpty (W.1.1.sum E').surface.carrier)
      (X : DecoratedCobordism (W.1.1.sum E') (S.sum T)),
      DecoratedCobordism.IsDisjointUnion W.2 M' X →
        pairingValues N ⟨⟨_, he⟩, X⟩ = pairingValues N₀ W := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  obtain ⟨ε, hε, hεm, hεb, hεc⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty (DecoratedSurface.empty r) E'
  obtain ⟨O, hOe, hO, hOg⟩ := exists_isGluing_relabelIn M' ε hε hεm hεb hεc
  obtain ⟨K, hK⟩ := I.exists_isDisjointUnion (M'.relabelIn ε hε hεm hεb hεc)
  obtain ⟨N₀, hN₀⟩ := exists_pairingValues_eq _
    (ClosedOrientedManifold.preserves_sumEmpty S.surface)
    (DecoratedSurface.map_sumEmpty_image_marks S) (DecoratedSurface.sumEmpty_base_mem_range S)
    (DecoratedSurface.isPullbackOn_sumEmpty S) (sumLagrangian_comap_sumEmpty S.lagrangian) K N
  refine ⟨N₀, fun W hWE X hX => ?_⟩
  have := W.1.2
  obtain ⟨e, he, hem, heb, hec⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty (W.1.1.sum E') W.1.1
  exact hN₀ W ⟨⟨_, hWE⟩, X⟩ e he hem heb hec <| (hI W.1.1 W.2).disjointUnion
    hOg (DecoratedCobordism.isDisjointUnion_relabel_sumEmpty W.2 O hO e he hem heb hec) hK hX

/-- The union with a fixed filling `M'` of `T` on the left turns pairings into pairings. -/
theorem exists_pairingValues_union_left
    {E' : DecoratedSurface r} [IsEmpty E'.surface.carrier] (M' : DecoratedCobordism E' T)
    [IsEmpty F.surface.carrier] (N : DecoratedCobordism (T.sum S) F) :
    ∃ N₀ : DecoratedCobordism S F, ∀ (W : Filling S) (he : IsEmpty (E'.sum W.1.1).surface.carrier)
      (X : DecoratedCobordism (E'.sum W.1.1) (T.sum S)),
      M'.IsDisjointUnion W.2 X →
        pairingValues N ⟨⟨_, he⟩, X⟩ = pairingValues N₀ W := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  obtain ⟨ε, hε, hεm, hεb, hεc⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty (DecoratedSurface.empty r) E'
  obtain ⟨O, hOe, hO, hOg⟩ := exists_isGluing_relabelIn M' ε hε hεm hεb hεc
  obtain ⟨K, hK⟩ := (M'.relabelIn ε hε hεm hεb hεc).exists_isDisjointUnion I
  obtain ⟨N₀, hN₀⟩ := exists_pairingValues_eq _
    (ClosedOrientedManifold.preserves_emptySum S.surface)
    (DecoratedSurface.map_emptySum_image_marks S) (DecoratedSurface.emptySum_base_mem_range S)
    (DecoratedSurface.isPullbackOn_emptySum S) (sumLagrangian_comap_emptySum S.lagrangian) K N
  refine ⟨N₀, fun W hWE X hX => ?_⟩
  have := W.1.2
  obtain ⟨e, he, hem, heb, hec⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty (E'.sum W.1.1) W.1.1
  exact hN₀ W ⟨⟨_, hWE⟩, X⟩ e he hem heb hec <| hOg.disjointUnion
    (hI W.1.1 W.2) (DecoratedCobordism.isDisjointUnion_relabel_emptySum W.2 O hO e he hem heb hec)
      hK hX

/-- **The disjoint union of vectors exists**, for decorated surfaces of every genus. -/
theorem exists_linearMap_mk_disjointUnion (S T : DecoratedSurface r) :
    ∃ u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T),
      ∀ (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
        (X : DecoratedCobordism (E.sum E') (S.sum T)),
        M.IsDisjointUnion M' X → u (StateSpace.of M) (StateSpace.of M') = StateSpace.of X := by
  choose X hX using fun (M : Filling S) (M' : Filling T) =>
    DecoratedCobordism.exists_isDisjointUnion M.2 M'.2
  let g : Filling S → Filling T → Filling (S.sum T) := fun M M' =>
    haveI := M.1.2
    haveI := M'.1.2
    ⟨⟨M.1.1.sum M'.1.1, inferInstance⟩, X M M'⟩
  have hl : ∀ M' : Filling T, ∀ x ∈ stateKernel S,
      x.mapDomain (fun M => g M M') ∈ stateKernel (S.sum T) := fun M' x hx => by
    have := M'.1.2
    refine mapDomain_mem_stateKernel_of_pairingValues (fun E hE N => ?_)
      (fun M M₁ h E N z hz => ?_) hx
    · obtain ⟨N₀, hN₀⟩ := exists_pairingValues_union_right M'.2 N
      exact ⟨E, hE, N₀, fun M => hN₀ M _ _ (hX M M')⟩
    · exact (hz (g M M')).2 _ ((hX M M').isDiffeomorphic_of_isDiffeomorphic (hX ⟨M.1, M₁⟩ M') h
        (.refl _))
  have hr : ∀ M : Filling S, ∀ y ∈ stateKernel T,
      y.mapDomain (g M) ∈ stateKernel (S.sum T) := fun M y hy => by
    have := M.1.2
    refine mapDomain_mem_stateKernel_of_pairingValues (fun E hE N => ?_)
      (fun M' M₁ h E N z hz => ?_) hy
    · obtain ⟨N₀, hN₀⟩ := exists_pairingValues_union_left M.2 N
      exact ⟨E, hE, N₀, fun M' => hN₀ M' _ _ (hX M M')⟩
    · exact (hz (g M M')).2 _ ((hX M M').isDiffeomorphic_of_isDiffeomorphic (hX M ⟨M'.1, M₁⟩)
        (.refl _) h)
  obtain ⟨u, hu⟩ := exists_linearMap₂_quotient g hl hr
  refine ⟨u, fun E E' hE hE' M M' Y hY => ?_⟩
  exact (hu ⟨⟨E, hE⟩, M⟩ ⟨⟨E', hE'⟩, M'⟩).trans
    ((hX ⟨⟨E, hE⟩, M⟩ ⟨⟨E', hE'⟩, M'⟩).isDiffeomorphic hY).mk_eq_mk

end CGP
