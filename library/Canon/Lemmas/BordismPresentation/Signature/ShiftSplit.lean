/-
Splitting shifts over vertical composites.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.MappingCylinderMap
import Canon.Lemmas.BordismPresentation.Signature.ShiftClasses
import Canon.Lemmas.BordismPresentation.Signature.ShiftedGluing

/-!
# Exactness of vertical composition

Where every shift is realised, differences of signatures are local and signatures determine the
classes, every 2-morphism over the class of a composite is a composite of 2-morphisms over the
classes of the factors; if the class is tame, two such factorisations differ by a shift of the
seam, one way on the first factor and back on the second.

## Main definitions

* `BordismPresentation.Signature.HasAllShifts A B`: every function is the shift of something.
* `BordismPresentation.Signature.IsSeamShift K u`: `K` is the identity shifted by `u`.

## Main results

* `BordismPresentation.Signature.exists_factors`: totality.
* `BordismPresentation.Signature.exists_seam`: uniqueness over tame classes.
* `BordismPresentation.Signature.eq_of_isVComp_seamShift_right`, `…_left`: composites with a
  shift of a seam.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B : Obj} {f g h : Hom A B}

/-- Every integer function of the components of a representative shifts it to another. -/
def HasAllShifts (A B : Obj) : Prop :=
  ∀ {f g : Hom A B} (x : TwoHom f g) (s : ConnectedComponents x.bordism.carrier →₀ ℤ),
    ∃ (y : TwoHom f g) (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier), ShiftsBy ψ s

/-- The sum over the components of two disjoint open and closed parts is the sum of the two
sums. -/
theorem componentSum_union {X : Type*} [TopologicalSpace X] (s : ConnectedComponents X →₀ ℤ)
    {D D' : Set X} (hD : IsClopen D) (hD' : IsClopen D') (hd : Disjoint D D') :
    componentSum s (D ∪ D') = componentSum s D + componentSum s D' := by
  classical
  simp only [componentSum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  simp only [mk_mem_image_iff hD, mk_mem_image_iff hD', mk_mem_image_iff (hD.union hD'), mem_union]
  by_cases h : x ∈ D
  · simp [h, disjoint_left.1 hd h]
  · simp [h]

/-- The point of the source over `p`. -/
def sourcePoint (x : TwoHom f g) (p : f.bordism.carrier) : x.bordism.carrier :=
  x.bordism.sourceCollar (Manifold.halfLineMk 0, p)

/-- The point of the target over `p`. -/
def targetPoint (x : TwoHom f g) (p : g.bordism.carrier) : x.bordism.carrier :=
  x.bordism.targetCollar (Manifold.halfLineMk 0, p)

theorem continuous_sourcePoint (x : TwoHom f g) : Continuous (sourcePoint x) :=
  x.bordism.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
    (Continuous.prodMk_right _)

theorem continuous_targetPoint (x : TwoHom f g) : Continuous (targetPoint x) :=
  x.bordism.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
    (Continuous.prodMk_right _)

/-- A diffeomorphism which respects the collars carries end points to end points. -/
theorem RespectsCollars.apply_endPoints {x y : TwoHom f g}
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier} (h : RespectsCollars x.bordism y.bordism ψ) :
    (∀ p, ψ (sourcePoint x p) = sourcePoint y p) ∧
      ∀ p, ψ (targetPoint x p) = targetPoint y p := by
  obtain ⟨-, ε, hε, hs, ht, -, -⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
    ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε
  exact ⟨fun p => hs _ h0, fun p => ht _ h0⟩

/-- A seam shift: the class of a representative shifted from one of the cylinder class of weight
zero by a function of the components of the surface, read at the source. -/
def IsSeamShift (K : TwoClass g g) (u : ConnectedComponents g.bordism.carrier →₀ ℤ) : Prop :=
  ∃ (e k : TwoHom g g) (ψ : e.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ k.bordism.carrier),
    TwoClass.mk k = K ∧ e.bounding.HasZeroSignature ∧
      TwoBordism.Class.mk e.bordism = TwoBordism.Class.id g.bordism ∧
      ShiftsBy ψ (pushComponents (continuous_sourcePoint e) u)

/-- In a representative of the class of the cylinder the two ends of a point share a
component. -/
theorem targetPoint_mem_of_class_eq_id {e : TwoHom g g}
    (he : TwoBordism.Class.mk e.bordism = TwoBordism.Class.id g.bordism) (p : g.bordism.carrier) :
    targetPoint e p ∈ connectedComponent (sourcePoint e p) := by
  obtain ⟨ψ, -, ε, hε, hs, ht, -, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 he.symm
  have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
    ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε
  have hsp : ψ (cylinderInCollar g.bordism.carrier (Manifold.halfLineMk 0, p)) = sourcePoint e p :=
    hs _ h0
  have htp : ψ (cylinderOutCollar g.bordism.carrier (Manifold.halfLineMk 0, p)) = targetPoint e p :=
    ht _ h0
  rw [← hsp, ← htp]
  refine mem_connectedComponent_map ψ.continuous ?_
  exact mem_connectedComponent_map
    (f := fun u : Icc (0 : ℝ) 1 => ((u, p) : Icc (0 : ℝ) 1 × g.bordism.carrier)) (by fun_prop)
    (a := (cylinderOutCollar g.bordism.carrier (Manifold.halfLineMk 0, p)).1)
    (b := (cylinderInCollar g.bordism.carrier (Manifold.halfLineMk 0, p)).1)
    (PreconnectedSpace.connectedComponent_eq_univ
      (cylinderInCollar g.bordism.carrier (Manifold.halfLineMk 0, p)).1 ▸ mem_univ _)

/-- Every function on the components of a gluing comes from the factors. -/
theorem exists_push_eq {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hz : IsGluedBy x y z j₁ j₂ i₁ i₂) (r : ConnectedComponents z.bordism.carrier →₀ ℤ) :
    ∃ s t, pushComponents hz.continuous_maps.1 s + pushComponents hz.continuous_maps.2 t = r := by
  obtain ⟨-, -, hX, -⟩ := id hz
  exact exists_mapDomain_add_eq _ _ hX.1.2.2.1.1 r

/-- **Totality**: a 2-morphism over the class of a composite is a composite of 2-morphisms over
the classes of the factors. -/
theorem exists_factors (hdet : WeightsDetermine A B) (hloc : GluingLocality A B)
    (hall : HasAllShifts A B) {a : TwoClass f g} {b : TwoClass g h} {c d : TwoClass f h}
    (hc : a.IsVComp b c) (hd : d.bordismClass = c.bordismClass) :
    ∃ (a' : TwoClass f g) (b' : TwoClass g h), a'.bordismClass = a.bordismClass ∧
      b'.bordismClass = b.bordismClass ∧ ∀ d', a'.IsVComp b' d' → d' = d := by
  obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := hc
  obtain ⟨w, rfl⟩ := Quot.exists_rep d
  obtain ⟨j₁, j₂, i₁, i₂, hg⟩ := exists_isGluedBy hz
  obtain ⟨ψ, hψ⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hd.symm
  obtain ⟨r, hr⟩ := exists_shiftsBy z w ψ hψ
  obtain ⟨s, t, hst⟩ := exists_push_eq hg r
  obtain ⟨x', ψ₁, hs⟩ := hall x s
  obtain ⟨y', ψ₂, ht⟩ := hall y t
  refine ⟨TwoClass.mk x', TwoClass.mk y',
    (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ₁, hs.1⟩).symm,
    (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ₂, ht.1⟩).symm, ?_⟩
  rintro _ ⟨x'', y'', z', hx'', hy'', rfl, hz'⟩
  obtain ⟨j₁', j₂', i₁', i₂', hg'⟩ := exists_isGluedBy hz'
  obtain ⟨ρ₁, hρ₁⟩ := (isRelated_of_mk_eq_mk hx''.symm).exists_shiftsBy
  obtain ⟨ρ₂, hρ₂⟩ := (isRelated_of_mk_eq_mk hy''.symm).exists_shiftsBy
  obtain ⟨φ, hφ⟩ := hg.exists_shiftsBy hloc hg' (hs.trans hρ₁) (ht.trans hρ₂)
  refine (hr.mk_eq_mk hdet hφ fun U hU => ?_).symm
  simp only [pushComponents, Finsupp.mapDomain_zero, add_zero, ← hst]

/-- **Uniqueness over tame classes**: pieces shifted by `s` and by `t` with gluings of one class
are shifted, one way and back, by one function of the seam. -/
theorem exists_seam (hloc : GluingLocality A B) {x x' : TwoHom f g} {y y' : TwoHom g h}
    {z z' : TwoHom f h} (hz : x.IsVerticalGluing y z) (hz' : x'.IsVerticalGluing y' z')
    (htame : IsTame z.bordism) (he : TwoClass.mk z = TwoClass.mk z')
    {ψ₁ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier}
    {ψ₂ : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier}
    {s : ConnectedComponents x.bordism.carrier →₀ ℤ}
    {t : ConnectedComponents y.bordism.carrier →₀ ℤ} (hs : ShiftsBy ψ₁ s) (ht : ShiftsBy ψ₂ t) :
    ∃ u : ConnectedComponents g.bordism.carrier →₀ ℤ,
      ShiftsBy ψ₁ (pushComponents (continuous_targetPoint x) u) ∧
        ShiftsBy ψ₂ (-pushComponents (continuous_sourcePoint y) u) := by
  obtain ⟨j₁, j₂, i₁, i₂, hg⟩ := exists_isGluedBy hz
  obtain ⟨j₁', j₂', i₁', i₂', hg'⟩ := exists_isGluedBy hz'
  obtain ⟨ψ, hψ⟩ := hg.exists_shiftsBy hloc hg' hs ht
  obtain ⟨φ, hφ⟩ := (isRelated_of_mk_eq_mk he).exists_shiftsBy
  obtain ⟨-, -, -, hP, -, -, e₁, e₂, -⟩ := id hg
  -- the two diffeomorphisms agree up to components, so the total shift vanishes
  have hzero : ∀ U : Opens z.bounding.carrier, IsClosed (U : Set z.bounding.carrier) →
      componentSum s (boundingTrace x ⟨i₁ ⁻¹' U, U.2.preimage hP.1.1⟩) +
        componentSum t (boundingTrace y ⟨i₂ ⁻¹' U, U.2.preimage hP.1.2⟩) = 0 := by
    intro U hU
    obtain ⟨U', hU', hUU'⟩ := exists_part_of_trace hψ.1 U hU
    have hUU'' : ∀ p, p ∈ boundingTrace z U ↔ φ p ∈ boundingTrace z' U' := fun p => by
      refine (hUU' p).trans (mem_iff_of_mem_connectedComponent
        (U := ⟨boundingTrace z' U', (isClopen_trace z' hU').2⟩) (isClopen_trace z' hU').1 ?_)
      refine htame.mem_connectedComponent φ.toHomeomorph ψ.toHomeomorph (fun q hq => ?_) p
      rcases hq with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (hφ.1.apply_endPoints.1 q).trans (hψ.1.apply_endPoints.1 q).symm
      · exact (hφ.1.apply_endPoints.2 q).trans (hψ.1.apply_endPoints.2 q).symm
    obtain ⟨n, hn⟩ := (z.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U
      hU).exists
    have h₁ := (hψ.2 U U' hU hU' hUU' n).1 hn
    have h₂ := (hφ.2 U U' hU hU' hUU'' n).1 hn
    have := z'.bounding.isSignature_restrictOpens_unique U' hU' h₁ h₂
    rw [componentSum_zero, componentSum_add,
      componentSum_pushComponents _ (isClopen_trace z hU),
      componentSum_pushComponents _ (isClopen_trace z hU),
      show j₁ ⁻¹' boundingTrace z U = boundingTrace x ⟨i₁ ⁻¹' U, U.2.preimage hP.1.1⟩ from
        Set.ext fun p => iff_of_eq (congrArg (· ∈ U) (e₁ p)),
      show j₂ ⁻¹' boundingTrace z U = boundingTrace y ⟨i₂ ⁻¹' U, U.2.preimage hP.1.2⟩ from
        Set.ext fun p => iff_of_eq (congrArg (· ∈ U) (e₂ p))] at this
    omega
  have hcx : Continuous fun q : g.bounding.carrier => x.collarTarget (Manifold.halfLineMk 0, q) :=
    (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp x.continuous_incl_and_cover.1.2.2.2.2
  have hcy : Continuous fun q : g.bounding.carrier => y.collarSource (Manifold.halfLineMk 0, q) :=
    (y.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp y.continuous_incl_and_cover.1.1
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
  -- the seam is read on the surface
  have hsurf : Continuous fun p => g.boundaryIncl (g.inclBordism p) :=
    (g.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp g.continuous_incl.1.1
  obtain ⟨v, rfl⟩ := Finsupp.mapDomain_surjective (f := hsurf.connectedComponentsMap) (fun c => by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, hp⟩ := g.exists_boundaryIncl_inclBordism_mem w
    exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hp⟩) u
  refine ⟨v, hs.congr fun U hU => ?_, ht.congr fun U hU => ?_⟩
  · have hD : IsClopen (U : Set x.bounding.carrier) := ⟨hU, U.2⟩
    rw [componentSum_pushComponents _ (isClopen_trace x hU)]
    have hu := hux ⟨U, hD⟩
    simp only [Clopens.coe_mk] at hu
    rw [componentSum_pushComponents _ hD, ← pushComponents,
      componentSum_pushComponents hsurf (hD.preimage hcx)] at hu
    refine (congrArg (componentSum v) (Set.ext fun p => ?_)).trans hu.symm
    exact iff_of_eq (congrArg (fun q => x.boundaryIncl q ∈ U) (x.incl_faces.2.1 p))
  · have hD : IsClopen (U : Set y.bounding.carrier) := ⟨hU, U.2⟩
    rw [componentSum_neg, componentSum_pushComponents _ (isClopen_trace y hU)]
    have hu := huy ⟨U, hD⟩
    simp only [Clopens.coe_mk] at hu
    rw [componentSum_pushComponents _ hD, ← pushComponents,
      componentSum_pushComponents hsurf (hD.preimage hcy)] at hu
    refine (congrArg (fun D => -componentSum v D) (Set.ext fun p => ?_)).trans hu.symm
    exact iff_of_eq (congrArg (fun q => y.boundaryIncl q ∈ U) (y.incl_faces.1 p))

/-- **A composite with a seam shift at the target** is the first factor shifted at its target. -/
theorem eq_of_isVComp_seamShift_right (hdet : WeightsDetermine A B) (hloc : GluingLocality A B)
    {x x' : TwoHom f g} {K : TwoClass g g} {u : ConnectedComponents g.bordism.carrier →₀ ℤ}
    (hK : IsSeamShift K u) (hid : ∀ e : TwoHom g g, e.bounding.HasZeroSignature →
      TwoBordism.Class.mk e.bordism = TwoBordism.Class.id g.bordism →
      (TwoClass.mk x).IsVComp (TwoClass.mk e) (TwoClass.mk x))
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier} (hx : ShiftsBy ψ (pushComponents (continuous_targetPoint x) u))
    {d : TwoClass f g} (hd : (TwoClass.mk x).IsVComp K d) : d = TwoClass.mk x' := by
  obtain ⟨e, k, ρ, rfl, he0, heid, hρ⟩ := hK
  obtain ⟨x₁, e₁, z, hx₁, he₁, hz, hg⟩ := hid e he0 heid
  obtain ⟨x₂, k₂, w, hx₂, hk₂, rfl, hg'⟩ := hd
  obtain ⟨j₁, j₂, i₁, i₂, G⟩ := exists_isGluedBy hg
  obtain ⟨j₁', j₂', i₁', i₂', G'⟩ := exists_isGluedBy hg'
  obtain ⟨σ₁, hσ₁⟩ := (isRelated_of_mk_eq_mk (hx₁.trans hx₂.symm)).exists_shiftsBy
  obtain ⟨σ₂, hσ₂⟩ := (isRelated_of_mk_eq_mk he₁).exists_shiftsBy
  obtain ⟨σ₃, hσ₃⟩ := (isRelated_of_mk_eq_mk hk₂.symm).exists_shiftsBy
  obtain ⟨Φ, hΦ⟩ := G.exists_shiftsBy hloc G' hσ₁ ((hσ₂.trans hρ).trans hσ₃)
  obtain ⟨τ, hτ⟩ := (isRelated_of_mk_eq_mk hz.symm).exists_shiftsBy
  refine ((hτ.trans hΦ).mk_eq_mk hdet hx fun U hU => ?_)
  have hU₁ := (isClopen_trace x hU).preimage τ.symm.continuous
  have hU₂ := hU₁.preimage G.continuous_maps.2
  have hU₃ := hU₂.preimage σ₂.symm.continuous
  simp only [pushComponents, Finsupp.mapDomain_zero, zero_add, add_zero]
  rw [componentSum_pushComponents τ.symm.continuous (isClopen_trace x hU),
    componentSum_pushComponents G.continuous_maps.2 hU₁,
    componentSum_pushComponents σ₂.symm.continuous hU₂,
    componentSum_pushComponents (continuous_sourcePoint e) hU₃,
    componentSum_pushComponents (continuous_targetPoint x) (isClopen_trace x hU)]
  refine congrArg (componentSum u) (Set.ext fun p => ?_)
  refine mem_iff_of_mem_connectedComponent (U := ⟨boundingTrace x U, (isClopen_trace x hU).2⟩)
    (isClopen_trace x hU).1 ?_
  -- the seam point meets the target of the cylinder, which is the target of the gluing
  obtain ⟨-, -, hX, -⟩ := id G
  obtain ⟨ε, hε, hzt⟩ := hX.2.2.1
  have h₁ : σ₂.symm (sourcePoint e p) = sourcePoint e₁ p := by
    rw [← hσ₂.1.apply_endPoints.1 p, σ₂.symm_apply_apply]
  have h₂ : targetPoint e₁ p ∈ connectedComponent (sourcePoint e₁ p) := by
    refine targetPoint_mem_of_class_eq_id (Eq.trans ?_ heid) p
    exact congrArg TwoClass.bordismClass he₁
  have h₃ : τ.symm (j₂ (targetPoint e₁ p)) = targetPoint x p := by
    rw [show j₂ (targetPoint e₁ p) = targetPoint z p from
      hzt _ (((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε), ← hτ.1.apply_endPoints.2 p,
      τ.symm_apply_apply]
  have h₄ := mem_connectedComponent_map (τ.symm.continuous.comp G.continuous_maps.2) h₂
  simp only [comp_apply] at h₄ ⊢
  rw [h₃, ← h₁] at h₄
  exact connectedComponent_eq h₄ ▸ mem_connectedComponent

/-- **A composite with a seam shift at the source** is the second factor shifted at its
source. -/
theorem eq_of_isVComp_seamShift_left (hdet : WeightsDetermine A B) (hloc : GluingLocality A B)
    {y y' : TwoHom g h} {K : TwoClass g g} {u : ConnectedComponents g.bordism.carrier →₀ ℤ}
    (hK : IsSeamShift K u) (hid : ∀ e : TwoHom g g, e.bounding.HasZeroSignature →
      TwoBordism.Class.mk e.bordism = TwoBordism.Class.id g.bordism →
      (TwoClass.mk e).IsVComp (TwoClass.mk y) (TwoClass.mk y))
    {ψ : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier} (hy : ShiftsBy ψ (pushComponents (continuous_sourcePoint y) u))
    {d : TwoClass g h} (hd : K.IsVComp (TwoClass.mk y) d) : d = TwoClass.mk y' := by
  obtain ⟨e, k, ρ, rfl, he0, heid, hρ⟩ := hK
  obtain ⟨e₁, y₁, z, he₁, hy₁, hz, hg⟩ := hid e he0 heid
  obtain ⟨k₂, y₂, w, hk₂, hy₂, rfl, hg'⟩ := hd
  obtain ⟨j₁, j₂, i₁, i₂, G⟩ := exists_isGluedBy hg
  obtain ⟨j₁', j₂', i₁', i₂', G'⟩ := exists_isGluedBy hg'
  obtain ⟨σ₁, hσ₁⟩ := (isRelated_of_mk_eq_mk (hy₁.trans hy₂.symm)).exists_shiftsBy
  obtain ⟨σ₂, hσ₂⟩ := (isRelated_of_mk_eq_mk he₁).exists_shiftsBy
  obtain ⟨σ₃, hσ₃⟩ := (isRelated_of_mk_eq_mk hk₂.symm).exists_shiftsBy
  obtain ⟨Φ, hΦ⟩ := G.exists_shiftsBy hloc G' ((hσ₂.trans hρ).trans hσ₃) hσ₁
  obtain ⟨τ, hτ⟩ := (isRelated_of_mk_eq_mk hz.symm).exists_shiftsBy
  refine ((hτ.trans hΦ).mk_eq_mk hdet hy fun U hU => ?_)
  have hU₁ := (isClopen_trace y hU).preimage τ.symm.continuous
  have hU₂ := hU₁.preimage G.continuous_maps.1
  have hU₃ := hU₂.preimage σ₂.symm.continuous
  simp only [pushComponents, Finsupp.mapDomain_zero, zero_add, add_zero]
  rw [componentSum_pushComponents τ.symm.continuous (isClopen_trace y hU),
    componentSum_pushComponents G.continuous_maps.1 hU₁,
    componentSum_pushComponents σ₂.symm.continuous hU₂,
    componentSum_pushComponents (continuous_sourcePoint e) hU₃,
    componentSum_pushComponents (continuous_sourcePoint y) (isClopen_trace y hU)]
  refine congrArg (componentSum u) (Set.ext fun p => ?_)
  obtain ⟨-, -, hX, -⟩ := id G
  obtain ⟨ε, hε, hzs⟩ := hX.2.1
  have h₁ : σ₂.symm (sourcePoint e p) = sourcePoint e₁ p := by
    rw [← hσ₂.1.apply_endPoints.1 p, σ₂.symm_apply_apply]
  have h₂ : τ.symm (j₁ (sourcePoint e₁ p)) = sourcePoint y p := by
    rw [show j₁ (sourcePoint e₁ p) = sourcePoint z p from
      hzs _ (((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε), ← hτ.1.apply_endPoints.1 p,
      τ.symm_apply_apply]
  simp only [mem_preimage, h₁, h₂]

end BordismPresentation.Signature
