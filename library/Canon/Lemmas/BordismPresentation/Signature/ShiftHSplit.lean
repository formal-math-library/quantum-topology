/-
Splitting shifts over horizontal composites.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Loops
import Canon.Lemmas.BordismPresentation.Signature.ShiftedHGluing

/-!
# Exactness of horizontal composition

Where every shift is realised, differences of signatures are local and signatures determine the
classes, every 2-morphism over the class of a horizontal composite is a composite of 2-morphisms
over the classes of the factors; if the class is tame, two such factorisations differ by a shift
of the circles of the middle object, one way at the outgoing end of the target of the first
factor and back at the incoming end of the source of the second.

## Main results

* `BordismPresentation.Signature.exists_hfactors`: totality.
* `BordismPresentation.Signature.exists_hseam`: uniqueness over tame classes.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B C : Obj}

/-- The outgoing end of the bounding surface lies in the closed-up surface as the outgoing end
of the surface. -/
theorem inclOut_outEnd (f : CSig.Hom A B) (q : B.manifold.carrier) :
    f.inclOut (B.bounding.outEnd q) = f.inclBordism (outPoint f q) := by
  obtain ⟨G, a₁, a₂, c, hG, hC, -, hS⟩ := f.isClosedUp
  obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
    ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε
  rw [congrFun hS, comp_apply, show a₂ (outPoint f q) = _ from he _ h0]
  exact ((hC.eq_iff _ _).2 ⟨q, rfl, rfl⟩).symm

/-- The outgoing end of the bounding surface lies in the closed-up surface as the incoming end
of a surface out of it. -/
theorem inclIn_outEnd (g : CSig.Hom B C) (q : B.manifold.carrier) :
    g.inclIn (B.bounding.outEnd q) = g.inclBordism (inPoint g q) := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, hS⟩ := g.isClosedUp
  rw [congrFun hI, congrFun hS, comp_apply, comp_apply]
  exact congrArg c ((hG.eq_iff _ _).2 ⟨q, rfl, rfl⟩)

/-- The two points over a point of the outgoing end lie in one component, along the side. -/
theorem targetPoint_outPoint_mem {f f' : CSig.Hom A B} (x : TwoHom f f')
    (q : B.manifold.carrier) :
    targetPoint x (outPoint f' q) ∈ connectedComponent (sourcePoint x (outPoint f q)) := by
  obtain ⟨ε, hε, hs⟩ := x.bordism.exists_sourceCollar_outCollar
  obtain ⟨δ, hδ, ht⟩ := x.bordism.exists_targetCollar_outCollar
  have hs0 := ((halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl).trans_lt hε
  have ht0 := ((halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl).trans_lt hδ
  rw [show sourcePoint x (outPoint f q) = _ from hs _ _ _ hs0 hs0,
    show targetPoint x (outPoint f' q) = _ from ht _ _ _ ht0 ht0]
  exact mem_connectedComponent_map
    (f := fun u : Icc (0 : ℝ) 1 => x.bordism.outCollar (Manifold.halfLineMk 0, (u, q)))
    (x.bordism.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      ((continuous_const (y := Manifold.halfLineMk 0)).prodMk
        (continuous_id.prodMk continuous_const)))
    (a := ((BordismB.cylinder B.manifold).outCollar (Manifold.halfLineMk 0, q)).1)
    (b := ((BordismB.cylinder B.manifold).inCollar (Manifold.halfLineMk 0, q)).1)
    (PreconnectedSpace.connectedComponent_eq_univ
      ((BordismB.cylinder B.manifold).inCollar (Manifold.halfLineMk 0, q)).1 ▸ mem_univ _)

variable {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}

/-- **Totality**: a 2-morphism over the class of a horizontal composite is a composite of
2-morphisms over the classes of the factors. -/
theorem exists_hfactors (hdet : WeightsDetermine A C) (hloc : HorizontalGluingLocality A B C)
    (hall : HasAllShifts A B) (hall' : HasAllShifts B C) {a : TwoClass f f'} {b : TwoClass g g'}
    {c d : TwoClass h h'} (hc : TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a b c)
    (hd : d.bordismClass = c.bordismClass) :
    ∃ (a' : TwoClass f f') (b' : TwoClass g g'), a'.bordismClass = a.bordismClass ∧
      b'.bordismClass = b.bordismClass ∧
      ∀ d', TwoClass.IsHComp a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ a' b' d' → d' = d := by
  obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := hc
  obtain ⟨w, rfl⟩ := Quot.exists_rep d
  obtain ⟨j, j', i, i', hg⟩ := exists_isHGluedBy hz
  obtain ⟨ψ, hψ⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hd.symm
  obtain ⟨r, hr⟩ := exists_shiftsBy z w ψ hψ
  obtain ⟨hX, -⟩ := id hg
  obtain ⟨s, t, hst⟩ := exists_mapDomain_add_eq hg.continuous_maps.1 hg.continuous_maps.2
    hX.2.2.1.2.2.1.1 r
  obtain ⟨x', ψ₁, hs⟩ := hall x s
  obtain ⟨y', ψ₂, ht⟩ := hall' y t
  refine ⟨TwoClass.mk x', TwoClass.mk y',
    (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ₁, hs.1⟩).symm,
    (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ₂, ht.1⟩).symm, ?_⟩
  rintro _ ⟨x'', y'', z', hx'', hy'', rfl, hz'⟩
  obtain ⟨_, _, _, _, hg'⟩ := exists_isHGluedBy hz'
  obtain ⟨ρ₁, hρ₁⟩ := (isRelated_of_mk_eq_mk hx''.symm).exists_shiftsBy
  obtain ⟨ρ₂, hρ₂⟩ := (isRelated_of_mk_eq_mk hy''.symm).exists_shiftsBy
  obtain ⟨φ, hφ, -⟩ := hg.exists_shiftsBy hloc hg' (hs.trans hρ₁) (ht.trans hρ₂)
  refine (hr.mk_eq_mk hdet hφ fun U hU => ?_).symm
  simp only [pushComponents, Finsupp.mapDomain_zero, add_zero, ← hst]

/-- **Uniqueness over tame classes**: pieces shifted by `s` and by `t` with gluings of one class
are shifted, one way and back, by one function of the circles of the middle object. -/
theorem exists_hseam (hloc : HorizontalGluingLocality A B C) {x x' : TwoHom f f'}
    {y y' : TwoHom g g'} {z z' : TwoHom h h'}
    (hz : x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂)
    (hz' : x'.IsHorizontalGluing y' z' a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂)
    (htame : IsTame z.bordism) (he : TwoClass.mk z = TwoClass.mk z')
    {ψ₁ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier}
    {ψ₂ : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier}
    {s : ConnectedComponents x.bordism.carrier →₀ ℤ}
    {t : ConnectedComponents y.bordism.carrier →₀ ℤ} (hs : ShiftsBy ψ₁ s) (ht : ShiftsBy ψ₂ t) :
    ∃ u : ConnectedComponents B.manifold.carrier →₀ ℤ,
      ShiftsBy ψ₁ (pushComponents (continuous_targetPoint x)
          (pushComponents (continuous_outPoint f') u)) ∧
        ShiftsBy ψ₂ (-pushComponents (continuous_sourcePoint y)
          (pushComponents (continuous_inPoint g) u)) := by
  obtain ⟨j, j', i, i', hg⟩ := exists_isHGluedBy hz
  obtain ⟨_, _, _, _, hg'⟩ := exists_isHGluedBy hz'
  obtain ⟨ψ, hψ, -⟩ := hg.exists_shiftsBy hloc hg' hs ht
  obtain ⟨φ, hφ⟩ := (isRelated_of_mk_eq_mk he).exists_shiftsBy
  obtain ⟨-, hP, -, -, -, -, e₁, e₂, -⟩ := id hg
  have hzero : ∀ U : Opens z.bounding.carrier, IsClosed (U : Set z.bounding.carrier) →
      componentSum s (boundingTrace x ⟨i ⁻¹' U, U.2.preimage hP.1.1⟩) +
        componentSum t (boundingTrace y ⟨i' ⁻¹' U, U.2.preimage hP.1.2⟩) = 0 := by
    intro U hU
    obtain ⟨U', hU', hUU'⟩ := exists_part_of_trace hψ.1 U hU
    have hUU'' : ∀ p, p ∈ boundingTrace z U ↔ φ p ∈ boundingTrace z' U' := fun p => by
      refine (hUU' p).trans (mem_iff_of_mem_connectedComponent
        (U := ⟨boundingTrace z' U', (isClopen_trace z' hU').2⟩) (isClopen_trace z' hU').1 ?_)
      refine htame.mem_connectedComponent φ.toHomeomorph ψ.toHomeomorph (fun q hq => ?_) p
      rcases hq with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (hφ.1.apply_endPoints.1 q).trans (hψ.1.apply_endPoints.1 q).symm
      · exact (hφ.1.apply_endPoints.2 q).trans (hψ.1.apply_endPoints.2 q).symm
    obtain ⟨n, hn⟩ := z.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
    have := z'.bounding.isSignature_restrictOpens_unique U' hU'
      ((hψ.2 U U' hU hU' hUU' n).1 hn) ((hφ.2 U U' hU hU' hUU'' n).1 hn)
    rw [componentSum_zero, componentSum_add,
      componentSum_pushComponents _ (isClopen_trace z hU),
      componentSum_pushComponents _ (isClopen_trace z hU),
      show j ⁻¹' boundingTrace z U = boundingTrace x ⟨i ⁻¹' U, U.2.preimage hP.1.1⟩ from
        Set.ext fun p => iff_of_eq (congrArg (· ∈ U) (e₁ p)),
      show j' ⁻¹' boundingTrace z U = boundingTrace y ⟨i' ⁻¹' U, U.2.preimage hP.1.2⟩ from
        Set.ext fun p => iff_of_eq (congrArg (· ∈ U) (e₂ p))] at this
    omega
  have hcx : Continuous fun r : (TwoBordism.cylinder B.bounding).carrier =>
      x.collarOut (Manifold.halfLineMk 0, r) :=
    (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp x.continuous_incl_and_cover.1.2.2.2.1
  have hcy : Continuous fun r : (TwoBordism.cylinder B.bounding).carrier =>
      y.collarIn (Manifold.halfLineMk 0, r) :=
    (y.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp y.continuous_incl_and_cover.1.2.1
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, -⟩ := id hP
  obtain ⟨u, hux, huy⟩ := exists_seam_additive (hc₁.isClosedEmbedding hi₁)
    (hc₂.isClosedEmbedding hi₂) hcov hcx hcy (fun p q => (heq p q).1)
    (fun D => componentSum (pushComponents (continuous_boundaryIncl_inclBordism x) s) D)
    (fun D D' hd => (congrArg _ (Clopens.coe_sup D D')).trans
      (componentSum_union _ D.isClopen D'.isClopen hd))
    (fun D => componentSum (pushComponents (continuous_boundaryIncl_inclBordism y) t) D)
    (fun D D' hd => (congrArg _ (Clopens.coe_sup D D')).trans
      (componentSum_union _ D.isClopen D'.isClopen hd)) fun D => by
      simp only [Clopens.coe_mk]
      rw [componentSum_pushComponents _ (D.isClopen.preimage hP.1.1),
        componentSum_pushComponents _ (D.isClopen.preimage hP.1.2)]
      exact hzero ⟨D, D.isClopen.2⟩ D.isClopen.1
  -- the seam is read on the circles
  have hcirc : Continuous fun q : B.manifold.carrier =>
      (TwoBordism.cylinder B.bounding).sourceCollar (Manifold.halfLineMk 0, B.bounding.outEnd q) :=
    ((TwoBordism.cylinder B.bounding).isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
      (Continuous.prodMk_right _)).comp
        (B.bounding.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
          (Continuous.prodMk_right _))
  obtain ⟨v, rfl⟩ := Finsupp.mapDomain_surjective (f := hcirc.connectedComponentsMap) (fun c => by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨q, hq⟩ := B.componentwise.1 w.2
    refine ⟨q, ConnectedComponents.coe_eq_coe'.2 (mem_connectedComponent_trans
      (mem_connectedComponent_map
        (f := fun p => (TwoBordism.cylinder B.bounding).sourceCollar (Manifold.halfLineMk 0, p))
        ((TwoBordism.cylinder B.bounding).isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
          (Continuous.prodMk_right _)) hq)
      (sourceCollar_cylinder_mem B.bounding w))⟩) u
  have hxq : ∀ q, x.collarOut (Manifold.halfLineMk 0, (TwoBordism.cylinder B.bounding).sourceCollar
      (Manifold.halfLineMk 0, B.bounding.outEnd q)) =
      x.boundaryIncl (x.inclBordism (sourcePoint x (outPoint f q))) := fun q =>
    congrArg x.boundaryIncl ((x.incl_faces.2.2.2 (B.bounding.outEnd q)).trans
      ((congrArg (fun r => x.inclSource (f.boundaryIncl r)) (inclOut_outEnd f q)).trans
        (x.incl_faces.1 _).symm))
  have hyq : ∀ q, y.collarIn (Manifold.halfLineMk 0, (TwoBordism.cylinder B.bounding).sourceCollar
      (Manifold.halfLineMk 0, B.bounding.outEnd q)) =
      y.boundaryIncl (y.inclBordism (sourcePoint y (inPoint g q))) := fun q =>
    congrArg y.boundaryIncl ((y.incl_faces.2.2.1 (B.bounding.outEnd q)).trans
      ((congrArg (fun r => y.inclSource (g.boundaryIncl r)) (inclIn_outEnd g q)).trans
        (y.incl_faces.1 _).symm))
  refine ⟨v, hs.congr fun U hU => ?_, ht.congr fun U hU => ?_⟩
  · have hD : IsClopen (U : Set x.bounding.carrier) := ⟨hU, U.2⟩
    have hT := isClopen_trace x hU
    rw [componentSum_pushComponents _ hT,
      componentSum_pushComponents (continuous_outPoint f')
        (hT.preimage (continuous_targetPoint x))]
    have hu := hux ⟨U, hD⟩
    simp only [Clopens.coe_mk] at hu
    rw [componentSum_pushComponents _ hD, ← pushComponents,
      componentSum_pushComponents hcirc (hD.preimage hcx)] at hu
    refine (congrArg (componentSum v) (Set.ext fun q => ?_)).trans hu.symm
    refine (mem_iff_of_mem_connectedComponent (U := ⟨boundingTrace x U, hT.2⟩) hT.1
      (targetPoint_outPoint_mem x q)).trans ?_
    exact iff_of_eq (congrArg (· ∈ U) (hxq q).symm)
  · have hD : IsClopen (U : Set y.bounding.carrier) := ⟨hU, U.2⟩
    have hT := isClopen_trace y hU
    rw [componentSum_neg, componentSum_pushComponents _ hT,
      componentSum_pushComponents (continuous_inPoint g)
        (hT.preimage (continuous_sourcePoint y))]
    have hu := huy ⟨U, hD⟩
    simp only [Clopens.coe_mk] at hu
    rw [componentSum_pushComponents _ hD, ← pushComponents,
      componentSum_pushComponents hcirc (hD.preimage hcy)] at hu
    refine (congrArg (fun D => -componentSum v D) (Set.ext fun q => ?_)).trans hu.symm
    exact iff_of_eq (congrArg (· ∈ U) (hyq q).symm)

end BordismPresentation.Signature

end
