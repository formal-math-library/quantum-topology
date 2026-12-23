/-
The weight of a double presented by surgery on circles and two halves of a link.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.Core
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.Values
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm

/-!
# The weight of a double presented by a link

The double of a filling `H` receives the complement of a link in space, some components of which
lie on tubes `τ` in the first copy, some on tubes `τ'` in the second, and the longitudes of the
others bound discs off both.  Surgery along `τ'` in the second copy makes the longitudes of the
second kind bound, so the linking matrix allows the values on `τ` of what extends over that
surgered filling.  With the same for the first copy alone this gives the weight of the double.

## Main definitions

* `Canon.Bordism.compSurgeryMap`: the map of composites that is the surgery on the second factor.

## Main results

* `Canon.Bordism.relationPreimage_le_linkingRelation_of_double`
* `Canon.WeightedBordism.weight_comp_reverse_eq_signature`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff Matrix

namespace Canon

namespace Bordism

variable {X Y : ClosedOrientedManifold 2} {ι' : Type*} {H W' : Bordism X Y}
  {τ' : ι' → Circle × ℂ → H.carrier} {σ' : ι' → Circle × ℂ → W'.carrier}
  {ψ' : H.carrier → W'.carrier} (h' : H.IsSurgeryAlong W' τ' σ' ψ')

/-- The map of the composites with the two reversed bordisms that is the surgery on the second
factor. -/
def compSurgeryMap : (H.comp H.reverse).carrier → (H.comp W'.reverse).carrier :=
  Quot.lift (Sum.elim (H.gluing W'.reverse).inl fun w => (H.gluing W'.reverse).inr (ψ' w))
    fun _ _ ⟨y, ha, hb⟩ => by
      subst ha hb
      exact (H.gluing W'.reverse).inl_eq_inr_iff.2 ⟨y, rfl, (h'.comp_outCollar y).self_of_nhds⟩

/-- The map keeps the first factor. -/
theorem compSurgeryMap_inl (w : H.carrier) :
    compSurgeryMap h' ((H.gluing H.reverse).inl w) = (H.gluing W'.reverse).inl w :=
  rfl

/-- The map is the surgery on the second factor. -/
theorem compSurgeryMap_inr (w : H.carrier) :
    compSurgeryMap h' ((H.gluing H.reverse).inr w) = (H.gluing W'.reverse).inr (ψ' w) :=
  rfl

/-- The map is continuous off the cores in the second factor. -/
theorem continuousOn_compSurgeryMap :
    ContinuousOn (compSurgeryMap h')
      {p | ∀ i z, p ≠ (H.gluing H.reverse).inr (τ' i (z, 0))} := by
  have := h'.gluing.link.finite
  set U : Set (H.comp H.reverse).carrier :=
    {p | ∀ i z, p ≠ (H.gluing H.reverse).inr (τ' i (z, 0))}
  have hoff : ∀ (y : Y.carrier) i z, τ' i (z, 0) ≠ H.outCollar (y, 0) := fun y i z e =>
    H.tube_mem_away₁ h'.range_subset H.reverse i (z, 0) ⟨y, e.symm⟩
  have hl : ∀ w, (H.gluing H.reverse).inl w ∈ U := fun w i z e => by
    obtain ⟨y, -, hy⟩ := (H.gluing H.reverse).inl_eq_inr_iff.1 e
    exact hoff y i z hy
  have hr : ∀ w, (H.gluing H.reverse).inr w ∈ U ↔ w ∈ coresExterior τ' := fun w => by
    refine ⟨fun hw hc => ?_, fun hw i z e => hw ?_⟩
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
      exact hw i z (congrArg _ hz.symm)
    · exact mem_iUnion.2 ⟨i, z, ((H.gluing H.reverse).inr_injective e).symm⟩
  have hE : IsOpen (coresExterior τ') := h'.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior
  have hψ : ContinuousOn (fun w => (H.gluing W'.reverse).inr (ψ' w)) (coresExterior τ') :=
    (H.gluing W'.reverse).continuous_inr.comp_continuousOn h'.gluing.contMDiffOn.continuousOn
  have hU : IsOpen U := by
    refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
    · convert isOpen_univ
      exact eq_univ_of_forall hl
    · show IsOpen ((fun w : H.carrier => (H.gluing H.reverse).inr w) ⁻¹' U)
      rwa [show (fun w : H.carrier => (H.gluing H.reverse).inr w) ⁻¹' U = coresExterior τ'
        from Set.ext hr]
  refine (continuousOn_open_iff hU).2 fun V hV => isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert hV.preimage (H.gluing W'.reverse).continuous_inl using 1
    exact Set.ext fun w => ⟨fun hw => hw.2, fun hw => ⟨hl w, hw⟩⟩
  · show IsOpen ((fun w : H.carrier => (H.gluing H.reverse).inr w) ⁻¹'
      (U ∩ compSurgeryMap h' ⁻¹' V))
    rw [show (fun w : H.carrier => (H.gluing H.reverse).inr w) ⁻¹'
        (U ∩ compSurgeryMap h' ⁻¹' V) =
          coresExterior τ' ∩ (fun w => (H.gluing W'.reverse).inr (ψ' w)) ⁻¹' V from
      Set.ext fun w => and_congr_left' (hr w)]
    exact hψ.isOpen_inter_preimage hE hV

/-- Off the cores of both families the map avoids the cores in the first factor. -/
theorem compSurgeryMap_mem_coresExterior {ι : Type*} {τ : ι → Circle × ℂ → H.carrier}
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior H.carrier)
    {p : (H.comp H.reverse).carrier}
    (hp : ∀ i z, p ≠ (H.gluing H.reverse).inl (τ i (z, 0))) :
    compSurgeryMap h' p ∈ coresExterior (H.compTubes W'.reverse τ) := fun hc => by
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
  rcases (H.gluing H.reverse).exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact hp i z (congrArg _ ((H.gluing W'.reverse).inl_injective hz).symm)
  · exact (H.gluing W'.reverse).inl_ne_inr (H.tube_mem_away₁ hint W'.reverse i (z, 0)) hz

end Bordism

section

variable {κ ι ι' : Type*} [Fintype κ] [Fintype ι] [Fintype ι'] {T : SpatialFramedLink}
  (e : (κ ⊕ ι') ⊕ ι ≃ Fin T.numComponents)
  {τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {S : ExtendedSurface}
  {H : Bordism ExtendedSurface.empty.surface S.surface}

namespace Bordism

variable {W' : Bordism ExtendedSurface.empty.surface S.surface}
  {τ : ι → Circle × ℂ → H.carrier} {τ' : ι' → Circle × ℂ → H.carrier}
  {σ' : ι' → Circle × ℂ → W'.carrier} {ψ' : H.carrier → W'.carrier}

/-- If the complement of a link maps to the double off both families of cores, the components of
`τ` going onto the tubes in the first copy, the longitudes of those of `τ'` onto longitudes in the
second and the other longitudes to boundaries of discs, then what extends over the surgery along
`τ'` has values on `τ` among those the linking matrix allows. -/
theorem relationPreimage_le_linkingRelation_of_double (h : IsFramedLinkTubes H.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior H.carrier)
    (h' : H.IsSurgeryAlong W' τ' σ' ψ') (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hpos : ∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τT a) 0)
    (f : C(↥(T.toLink.sphereImage)ᶜ, (H.comp H.reverse).carrier))
    (hf : ∀ q i z, f q ≠ (H.gluing H.reverse).inl (τ i (z, 0)))
    (hf' : ∀ q i z, f q ≠ (H.gluing H.reverse).inr (τ' i (z, 0)))
    {δ : ℝ} (hδ : 0 < δ)
    (hτ : ∀ j p (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inr j)) p) →
      f q = (H.gluing H.reverse).inl (τ j (Link.tubeCover (p.1, squeeze δ p.2))))
    (hτ' : ∀ j, ∃ a : ℂ, a ≠ 0 ∧ ∃ r : C(ℂ, ℂ), ∀ (t : unitInterval)
      (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inl (.inr j))) (t, 1)) →
        ∃ z : Circle, r (unitPoint t) = z ∧ f q = (H.gluing H.reverse).inr (τ' j (z, a)))
    (hdisc : ∀ c, ∃ D : C(ℂ, (H.comp H.reverse).carrier),
      (∀ w i z, D w ≠ (H.gluing H.reverse).inl (τ i (z, 0))) ∧
      (∀ w i z, D w ≠ (H.gluing H.reverse).inr (τ' i (z, 0))) ∧
      ∀ (t : unitInterval) (q : ↥(T.toLink.sphereImage)ᶜ),
        q.1 = toSphereThree (τT (e (.inl (.inl c))) (t, 1)) → D (unitPoint t) = f q) :
    relationPreimage (H.exteriorRelation h.isEmbeddedTubeFamily hint)
        (W'.pushLagrangian ExtendedSurface.empty.lagrangian) ≤
      linkingRelation (T.linkingMatrix.submatrix e e) := by
  have lift : ∀ {P : Type} [TopologicalSpace P] (g : C(P, (H.comp H.reverse).carrier)),
      (∀ q i z, g q ≠ (H.gluing H.reverse).inl (τ i (z, 0))) →
      (∀ q i z, g q ≠ (H.gluing H.reverse).inr (τ' i (z, 0))) →
      ∃ G : C(P, coresExterior (H.compTubes W'.reverse τ)),
        ∀ q, (G q : (H.comp W'.reverse).carrier) = compSurgeryMap h' (g q) :=
    fun g hg hg' => ⟨⟨fun q => ⟨_, compSurgeryMap_mem_coresExterior h' hint (hg q)⟩,
      ((continuousOn_compSurgeryMap h').comp_continuous g.continuous hg').subtype_mk _⟩,
      fun _ => rfl⟩
  obtain ⟨F, hF⟩ := lift f hf hf'
  refine relationPreimage_le_linkingRelation_of_map e W'.reverse h hint hτT hpos F hδ
    (fun j p q hq => by rw [hF, hτ j p q hq, compSurgeryMap_inl]) fun b => ?_
  rcases b with c | j
  · obtain ⟨D, hD, hD', hDf⟩ := hdisc c
    obtain ⟨D₀, hD₀⟩ := lift D hD hD'
    exact ⟨D₀, fun t q hq => Subtype.ext (by rw [hD₀, hF, hDf t q hq])⟩
  · obtain ⟨a, ha, r, hr⟩ := hτ' j
    have hmem : ∀ w, (H.gluing W'.reverse).inr
        (σ' j (Circle.exp a.arg, (‖a‖ : ℂ) * r w)) ∈ coresExterior (H.compTubes W'.reverse τ) :=
      fun w hc => by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact (H.gluing W'.reverse).inl_ne_inr (H.tube_mem_away₁ hint W'.reverse i (z, 0)) hz
    refine ⟨⟨fun w => ⟨_, hmem w⟩, ((H.gluing W'.reverse).continuous_inr.comp
      ((h'.gluing.newTube_isOpenEmbedding j).continuous.comp
        (continuous_const.prodMk (continuous_const.mul r.continuous)))).subtype_mk _⟩,
      fun t q hq => Subtype.ext ?_⟩
    obtain ⟨z, hz, hfq⟩ := hr t q hq
    rw [hF, hfq, compSurgeryMap_inr, h'.gluing.gluing j z a ha]
    show (H.gluing W'.reverse).inr (σ' j (Circle.exp a.arg, (‖a‖ : ℂ) * r (unitPoint t))) = _
    rw [hz]
    rfl

end Bordism

/-- When two links present the double and the first copy alone, and the block of the first
belonging to the second copy is minus the second up to signs, whose block of circles vanishes, the
weight of one filling glued to the reverse of another is the difference of their reduced weights
plus the signature of the linking matrix. -/
theorem WeightedBordism.weight_comp_reverse_eq_signature
    (x y : WeightedBordism ExtendedSurface.empty S) [DecidableEq κ] [DecidableEq ι]
    [DecidableEq ι'] {τ : ι → Circle × ℂ → H.carrier} {σ : ι → Circle × ℂ → x.bordism.carrier}
    {ψ : H.carrier → x.bordism.carrier} {τ' : ι' → Circle × ℂ → H.carrier}
    {σ' : ι' → Circle × ℂ → y.bordism.carrier} {ψ' : H.carrier → y.bordism.carrier}
    (h : H.IsSurgeryAlong x.bordism τ σ ψ) (h' : H.IsSurgeryAlong y.bordism τ' σ' ψ')
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hpos : ∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τT a) 0)
    (f : C(↥(T.toLink.sphereImage)ᶜ, (H.comp H.reverse).carrier))
    (hf : ∀ q i z, f q ≠ (H.gluing H.reverse).inl (τ i (z, 0)))
    (hf' : ∀ q i z, f q ≠ (H.gluing H.reverse).inr (τ' i (z, 0)))
    {δ : ℝ} (hδ : 0 < δ)
    (hτ : ∀ j p (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inr j)) p) →
      f q = (H.gluing H.reverse).inl (τ j (Link.tubeCover (p.1, squeeze δ p.2))))
    (hτ' : ∀ j, ∃ a : ℂ, a ≠ 0 ∧ ∃ r : C(ℂ, ℂ), ∀ (t : unitInterval)
      (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inl (.inr j))) (t, 1)) →
        ∃ z : Circle, r (unitPoint t) = z ∧ f q = (H.gluing H.reverse).inr (τ' j (z, a)))
    (hdisc : ∀ c, ∃ D : C(ℂ, (H.comp H.reverse).carrier),
      (∀ w i z, D w ≠ (H.gluing H.reverse).inl (τ i (z, 0))) ∧
      (∀ w i z, D w ≠ (H.gluing H.reverse).inr (τ' i (z, 0))) ∧
      ∀ (t : unitInterval) (q : ↥(T.toLink.sphereImage)ᶜ),
        q.1 = toSphereThree (τT (e (.inl (.inl c))) (t, 1)) → D (unitPoint t) = f q)
    {T' : SpatialFramedLink} (e' : κ ⊕ ι' ≃ Fin T'.numComponents)
    {τT' : Fin T'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτT' : T'.toLink.HasTubeFramings τT' T'.framingNumber)
    (hpos' : ∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τT' a) 0)
    (f' : C(↥(T'.toLink.sphereImage)ᶜ, coresExterior (H.compTubes H.reverse τ')))
    {δ' : ℝ} (hδ' : 0 < δ')
    (hτT'f : ∀ j p (q : ↥(T'.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT' (e' (.inr j)) p) →
      (f' q : (H.comp H.reverse).carrier) =
        (H.gluing H.reverse).inl (τ' j (Link.tubeCover (p.1, squeeze δ' p.2))))
    (hdisc' : ∀ c, ∃ D : C(ℂ, coresExterior (H.compTubes H.reverse τ')), ∀ (t : unitInterval)
      (q : ↥(T'.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT' (e' (.inl c)) (t, 1)) →
        D (unitPoint t) = f' q)
    (hzero : ∀ c d, T'.linkingMatrix (e' (.inl c)) (e' (.inl d)) = 0) (s : κ ⊕ ι' → ℤˣ)
    (hmirror : ∀ i j, T.linkingMatrix (e (.inl i)) (e (.inl j)) =
      -(s i * s j : ℤ) * T'.linkingMatrix (e' i) (e' j)) :
    (x.comp y.reverse).weight = x.reducedWeight h - y.reducedWeight h' +
      IntegralForm.signature T.linkingMatrix := by
  rw [← IntegralForm.signature_submatrix_equiv e T.linkingMatrix]
  exact x.weight_comp_reverse_eq_of_le_linkingRelation y h h'
    (T.isSymm_linkingMatrix.submatrix e) (T'.isSymm_linkingMatrix.submatrix e')
    (Matrix.ext hzero) s hmirror
    (Bordism.relationPreimage_le_linkingRelation_of_double e h.gluing.link h.range_subset h'
      hτT hpos f hf hf' hδ hτ hτ' hdisc)
    (Bordism.relationPreimage_le_linkingRelation_of_map e' H.reverse h'.gluing.link
      h'.range_subset hτT' hpos' f' hδ' hτT'f hdisc')

end

end Canon

end
