import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Bridge.Proofs.CGP.State.Reflect.Cobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarClass

/-!
# Recognising reflected recoloured pants

A cobordism whose graph a diffeomorphism carries to the turned and recoloured graph of planar
pants, and whose class vanishes on some low path between any two base points, is the reflection
of the pants, recoloured: the meridians fix the class up to values on paths, and the low paths
fix those.

## Main results

* `Canon.DecoratedCobordism.IsPants.isDiffeomorphic_reflect_recolour`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval

namespace Canon.DecoratedCobordism

open RoundPants
open DecoratedSurface (gradingSphere gradingColour)
open UnrolledWeightModule (Recolouring weightDegree_of_iso weightDegree_inj)

variable {r : ℕ} [r.AtLeastTwo]

/-- A meridian of a strand, read on the turned graph for the opposite orientation, is a meridian
of the turned strand. -/
lemma isMeridianLoop_turnAround_of {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    (e : M.graph.Strand) {γ : C(Circle, M.Complement)}
    {γ' : C(Circle, ↥M.graph.turnAround.imageᶜ)} (hγ' : ∀ w, (γ' w : M.Carrier) = γ w)
    (h : IsMeridianLoop M.bordism.orientation M.graph.image (M.graph.curve e) (M.graph.domain e)
      γ) :
    IsMeridianLoop (-M.bordism.orientation) M.graph.turnAround.image
      (M.graph.turnAround.curve e) (M.graph.turnAround.domain e) γ' := by
  obtain ⟨φ, hφ, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  obtain ⟨c, hc, hdom⟩ := M.graph.exists_curve_turnAround e
  refine ⟨φ ∘ axisFlip, fun x ↦ ?_, hinj.comp axisFlip.injective, ?_, fun x ↦ ?_,
    ⟨fun z ↦ c - s (-z), fun a b hab ↦ sub_lt_sub_left (hs (neg_lt_neg hab)) _,
      continuous_const.sub (hsc.comp continuous_neg), fun z ↦ ⟨?_, ?_⟩⟩, fun w ↦ ?_⟩
  · exact (axisFlip.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hφ _)
  · have h1 : IsOrientationPreserving (-standardOrientation 3) (-M.bordism.orientation) φ :=
      isOrientationPreserving_neg_neg_iff.2 hor
    exact h1.comp isOrientationReversing_axisFlip (fun x ↦ (hφ x).mdifferentiableAt (by simp))
      (axisFlip.toDiffeomorph.mdifferentiable (by simp))
  · rw [M.graph.image_turnAround]
    simp [hK, axisFlip_apply]
  · exact hdom (hsa (-z)).1
  · show φ (axisFlip !₂[0, 0, z]) = M.graph.turnAround.curve e (c - s (-z))
    rw [axisFlip_apply, hc, sub_sub_cancel]
    exact (by simpa using (hsa (-z)).2)
  · show (γ' w : M.Carrier) = φ (axisFlip _)
    rw [axisFlip_apply, hγ' w, hw w]
    simp

/-- The colours of grading spheres are non-zero. -/
private lemma nontrivial_gradingColour (k : ℤ) (j : Fin 3) :
    Nontrivial (gradingColour r k j).obj := by
  fin_cases j
  · exact inferInstanceAs (Nontrivial (Fin r → ℂ))
  · exact inferInstanceAs (Nontrivial ℂ)
  · exact inferInstanceAs (Nontrivial (Fin r → ℂ))

variable {k l : ℤ}

/-- The boundary of planar pants goes off the open region. -/
private lemma notMem_inner_of_boundary {N : DecoratedCobordism (source k l r) (target k l r)}
    {ι : N.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hl : ∀ x, ι (N.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (N.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (N.bordism.outFace y) = (4 : ℝ) • Subtype.val y) :
    ∀ x ∈ (collarModel 2).boundary N.Carrier, ι x ∉ RoundRegion.pants.inner := by
  intro x hx
  rw [N.bordism.boundary_eq] at hx
  have hn : ∀ v : UnitSphere 2, ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun v ↦
    mem_sphere_zero_iff_norm.1 v.2
  rcases hx with ⟨⟨y, u⟩, rfl : u = 0, rfl⟩ | ⟨⟨y, u⟩, rfl : u = 0, rfl⟩
  · rcases y with y | y <;> intro h <;> have h' := (RoundRegion.pants.mem_inner.1 h).2
    · have := h' ⟨0, two_pos⟩
      rw [show ι (N.bordism.inCollar (Sum.inl y, 0)) = _ from hl y] at this
      simp [RoundRegion.pants, dist_eq_norm] at this
      exact this.ne' (hn y)
    · have := h' ⟨1, one_lt_two⟩
      rw [show ι (N.bordism.inCollar (Sum.inr y, 0)) = _ from hr y] at this
      simp [RoundRegion.pants, dist_eq_norm] at this
      exact this.ne' (hn y)
  · intro h
    have := (RoundRegion.pants.mem_inner.1 h).1
    rw [show ι (N.bordism.outCollar (y, 0)) = _ from ho y] at this
    simp [RoundRegion.pants, dist_eq_norm, norm_smul] at this
    exact this.ne (hn y)

/-- The class of planar pants is the only one with the degrees of the colours on the meridians
that is zero on some low path between any two base points. -/
theorem IsPants.eq_omega_of_exists_path {N : DecoratedCobordism (source k l r) (target k l r)}
    (hN : N.IsPants k l) {ι : N.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι : N.IsPlanarIn RoundPants.region ι)
    (hl : ∀ x, ι (N.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (N.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (N.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    {ω' : RelativeCohomologyOne N.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' N.basePoints)}
    (hm : ∀ (e : N.graph.Strand) (γ : C(Circle, N.Complement)),
      IsMeridianLoop N.bordism.orientation N.graph.image (N.graph.curve e) (N.graph.domain e) γ →
        UnrolledWeightModule.weightDegree
          (RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass γ))
          (N.graph.strandColour e))
    (hp : ∀ (p q : N.Complement) (hp : p.1 ∈ N.basePoints) (hq : q.1 ∈ N.basePoints),
      ∃ γ : Path p q, (∀ t, ι (γ t).1 2 ≤ 0) ∧
        RelativeCohomologyOne.pathValue γ hp hq ω' = 0) :
    ω' = N.omega := by
  obtain ⟨-, -, hloops, -, -, -, hfree, -⟩ := hN
  have hι' : N.IsPlanarIn RoundRegion.pants.closed ι := by
    rw [RoundRegion.closed_pants]
    exact hι
  have hcol : ∀ (e : N.graph.Strand) g g',
      UnrolledWeightModule.weightDegree g (N.graph.strandColour e) →
        UnrolledWeightModule.weightDegree g' (N.graph.strandColour e) → g = g' := by
    rintro (i | i)
    · exact (Fin.cast hloops i).elim0
    obtain ⟨k', j, hj⟩ := exists_edgeColour hfree i
    have : Nontrivial (N.graph.edgeColour i).obj := hj.symm ▸ nontrivial_gradingColour k' j
    exact fun g g' h h' ↦ weightDegree_inj (X := N.graph.edgeColour i) h h'
  have hhom : RelativeCohomologyOne.toHomologyHom ω' =
      RelativeCohomologyOne.toHomologyHom N.omega :=
    hι'.hom_ext (notMem_inner_of_boundary hl hr ho) fun e γ hγ ↦
      hcol e _ _ (hm e γ hγ) (N.omega_meridian e γ hγ)
  refine sub_eq_zero.1 (RelativeCohomologyOne.eq_zero_of_joined _
    (by rw [map_sub, hhom, sub_self]) fun p hp' q hq' _ ↦ ?_)
  obtain ⟨γ, hγ, hv⟩ := hp p q hp' hq'
  exact ⟨γ, by rw [map_sub, hv, hι.2.2.2.2.2.2.2 p q γ hp' hq' hγ, sub_self]⟩

section Carried

variable {S T S' T' : DecoratedSurface r} {N : DecoratedCobordism S T}
  {W : DecoratedCobordism S' T'} {θ : Recolouring r}
  (φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.Carrier)

/-- The degrees of the colours on the meridians, read back on the graph before turning. -/
lemma weightDegree_map_of_isCarriedBy
    (hφ : IsOrientationPreserving W.bordism.orientation (-N.bordism.orientation) φ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy φ W.graph (N.graph.turnAround.recolourAlong θ))
    (f : C(N.Complement, W.Complement)) (hfv : ∀ p, (f p : W.Carrier) = φ.symm p)
    (hf : MapsTo f (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' W.basePoints))
    (e : N.graph.Strand) (γ : C(Circle, N.Complement))
    (hγ : IsMeridianLoop N.bordism.orientation N.graph.image (N.graph.curve e)
      (N.graph.domain e) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map f hf W.omega)
        (loopHomologyClass γ)) (N.graph.strandColour e) := by
  have himg : φ '' W.graph.image = N.graph.image :=
    hc.image_eq.trans N.graph.image_turnAround
  have hγ₁ := isMeridianLoop_turnAround_of e (γ' := N.complementReflect.comp γ)
    (fun w ↦ N.coe_complementReflect (γ w)) hγ
  obtain ⟨e', ρ, hρ, hρc, hD, hcol', hcurve⟩ := hc.symm.exists_strand e
  have hγ₂ : IsMeridianLoop W.bordism.orientation W.graph.image (W.graph.curve e')
      (W.graph.domain e') (f.comp γ) := by
    refine hγ₁.map_isLocalDiffeomorph φ.symm.isLocalDiffeomorph φ.symm.injective
      hφ.symm_diffeomorph (fun x ↦ ?_) hρ hρc hD hcurve fun w ↦
        (hfv _).trans (congrArg φ.symm (N.coe_complementReflect (γ w)).symm)
    rw [N.graph.image_turnAround, ← himg]
    exact ⟨fun hx ↦ ⟨_, hx, φ.apply_symm_apply x⟩,
      fun ⟨y, hy, e⟩ ↦ φ.symm_apply_eq.2 e.symm ▸ hy⟩
  have hdeg := W.omega_meridian e' _ hγ₂
  rw [hcol'] at hdeg
  rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
  rcases e with i | i
  · exact weightDegree_of_iso (θ.iso _).symm hdeg
  · exact weightDegree_of_iso (θ.iso _).symm hdeg

end Carried

/-- Three maps that compose to the identity pull a class back to itself. -/
private lemma map_map_map_eq_self {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Type} [AddCommGroup A] {s : Set X} {t : Set Y} {u : Set Z}
    {a : C(X, Y)} {ha : MapsTo a s t} {b : C(Y, Z)} {hb : MapsTo b t u} {c : C(Z, X)}
    (hc : MapsTo c u s) (d : RelativeCohomologyOne X A s) (h : ∀ x, c (b (a x)) = x) :
    RelativeCohomologyOne.map a ha (RelativeCohomologyOne.map b hb
      (RelativeCohomologyOne.map c hc d)) = d := by
  rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map,
    RelativeCohomologyOne.map_congr (g := ContinuousMap.id X) (ContinuousMap.ext h) _ (mapsTo_id _),
    RelativeCohomologyOne.map_id]

/-- A cobordism carried onto a turned recoloured graph with the class pulled back is diffeomorphic
to the recoloured reflection. -/
lemma isDiffeomorphic_reflect_recolour_of_map_eq {S T : DecoratedSurface r}
    {N : DecoratedCobordism S T} {θ : Recolouring r}
    {W : DecoratedCobordism (S.reflect.recolour θ) (T.reflect.recolour θ)}
    (hw : W.weight = -N.weight)
    (φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.Carrier)
    (hφ : IsOrientationPreserving W.bordism.orientation (-N.bordism.orientation) φ)
    (hin : ∀ x, φ (W.bordism.inFace x) = N.bordism.inFace x)
    (hout : ∀ y, φ (W.bordism.outFace y) = N.bordism.outFace y)
    (hc : EmbeddedRibbonGraph.IsCarriedBy φ W.graph (N.graph.turnAround.recolourAlong θ))
    (f : C(N.Complement, W.Complement)) (hfv : ∀ p, (f p : W.Carrier) = φ.symm p)
    (hf : MapsTo f (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' W.basePoints))
    (key : RelativeCohomologyOne.map f hf W.omega = N.omega) :
    W.IsDiffeomorphic (N.reflect.recolour θ) := by
  have himg : φ '' W.graph.image = N.graph.image :=
    hc.image_eq.trans N.graph.image_turnAround
  let F : C(W.Complement, (N.reflect.recolour θ).Complement) :=
    ⟨fun p ↦ ⟨φ p.1, fun h ↦ p.2 (φ.injective.mem_set_image.1
        (himg.superset (N.graph.image_turnAround.subset h)))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hF : MapsTo F (Subtype.val ⁻¹' W.basePoints)
      (Subtype.val ⁻¹' (N.reflect.recolour θ).basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, (N.bordism.inFace_reflect x).trans ((hin x).symm.trans (congrArg φ e))⟩
    · exact Or.inr ⟨y, hy, (N.bordism.outFace_reflect y).trans
        ((hout y).symm.trans (congrArg φ e))⟩
  let R : C((N.reflect.recolour θ).Complement, N.Complement) := N.reflectComplement
  have hR : MapsTo R (Subtype.val ⁻¹' (N.reflect.recolour θ).basePoints)
      (Subtype.val ⁻¹' N.basePoints) := fun _ hp ↦ N.mem_basePoints_reflect.1 hp
  have eo : (N.reflect.recolour θ).omega = RelativeCohomologyOne.map R hR N.omega := rfl
  refine ⟨hw, φ, hφ, fun x ↦ (hin x).trans (N.bordism.inFace_reflect x).symm,
    fun y ↦ (hout y).trans (N.bordism.outFace_reflect y).symm, hc, F, hF, fun _ ↦ rfl, ?_⟩
  rw [eo, ← key]
  exact map_map_map_eq_self hf W.omega
    fun p ↦ Subtype.ext ((hfv _).trans
      ((congrArg φ.symm (N.coe_reflectComplement _)).trans (φ.symm_apply_apply p.1)))

/-- A cobordism carried onto turned recoloured pants, with a class that is zero on low paths, is
diffeomorphic to the recoloured reflection of the pants. -/
theorem IsPants.isDiffeomorphic_reflect_recolour
    {N : DecoratedCobordism (source k l r) (target k l r)} (hN : N.IsPants k l)
    {ι : N.Carrier → EuclideanSpace ℝ (Fin 3)} (hι : N.IsPlanarIn RoundPants.region ι)
    (hl : ∀ x, ι (N.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (N.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (N.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    (θ : Recolouring r)
    {W : DecoratedCobordism ((source k l r).reflect.recolour θ)
      ((target k l r).reflect.recolour θ)}
    (hw : W.weight = -N.weight)
    (φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.Carrier)
    (hφ : IsOrientationPreserving W.bordism.orientation (-N.bordism.orientation) φ)
    (hin : ∀ x, φ (W.bordism.inFace x) = N.bordism.inFace x)
    (hout : ∀ y, φ (W.bordism.outFace y) = N.bordism.outFace y)
    (hc : EmbeddedRibbonGraph.IsCarriedBy φ W.graph (N.graph.turnAround.recolourAlong θ))
    (hlow : ∀ (p q : W.Complement) (hp : p.1 ∈ W.basePoints) (hq : q.1 ∈ W.basePoints),
      ∃ γ : Path p q, (∀ t, ι (φ (γ t).1) 2 ≤ 0) ∧
        RelativeCohomologyOne.pathValue γ hp hq W.omega = 0) :
    W.IsDiffeomorphic (N.reflect.recolour θ) := by
  have himg : φ '' W.graph.image = N.graph.image :=
    hc.image_eq.trans N.graph.image_turnAround
  -- the class, read on the pants
  let f : C(N.Complement, W.Complement) :=
    ⟨fun p ↦ ⟨φ.symm p.1, fun h ↦ p.2 (himg.subset ⟨_, h, φ.apply_symm_apply p.1⟩)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' W.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, (φ.symm_apply_eq.2 (e.symm.trans (hin x).symm)).symm⟩
    · exact Or.inr ⟨y, hy, (φ.symm_apply_eq.2 (e.symm.trans (hout y).symm)).symm⟩
  refine isDiffeomorphic_reflect_recolour_of_map_eq hw φ hφ hin hout hc f (fun _ ↦ rfl) hf
    (hN.eq_omega_of_exists_path hι hl hr ho
      (weightDegree_map_of_isCarriedBy φ hφ hc f (fun _ ↦ rfl) hf) fun p q hp hq ↦ ?_)
  obtain ⟨γ, hγ, hv⟩ := hlow (f p) (f q) (hf hp) (hf hq)
  let δ : Path p q :=
    { toFun := fun t ↦ ⟨φ (γ t).1, fun h ↦ (γ t).2 (φ.injective.mem_set_image.1
        (himg.superset h))⟩
      continuous_toFun := (φ.continuous.comp
        (continuous_subtype_val.comp γ.continuous)).subtype_mk _
      source' := Subtype.ext ((congrArg (fun z ↦ φ z.1) γ.source).trans
        (φ.apply_symm_apply p.1))
      target' := Subtype.ext ((congrArg (fun z ↦ φ z.1) γ.target).trans
        (φ.apply_symm_apply q.1)) }
  refine ⟨δ, hγ, ?_⟩
  have hδ : δ.map f.continuous = γ :=
    Path.ext (funext fun t ↦ Subtype.ext (φ.symm_apply_apply (γ t).1))
  rw [RelativeCohomologyOne.pathValue_map, hδ]
  exact hv

end Canon.DecoratedCobordism

end
