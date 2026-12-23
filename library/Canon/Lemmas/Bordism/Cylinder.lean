/-
The cylinder over a closed oriented manifold: collars, orientation, unit laws.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Lemmas on the cylinder and on the bordism attached to a diffeomorphism

The cylinder `BordismB.cylinder M` over a closed oriented manifold `M` is the product
`[0, 1] × M` with the standard collars of its two ends.  This file records its values, shows that
these data characterise it up to equivalence, and proves that it is a unit for gluing on both
sides.  For the bordism `BordismB.ofDiffeo f hf` attached to an orientation-preserving
diffeomorphism `f : M ≃ N` it gives the values of the collars, compatibility with composition
and inverses, and the fact that gluing with it is relabelling an end.

## Main results

* `BordismB.cylinderDiffeomorph_inCollar_zero`, `BordismB.cylinderDiffeomorph_outCollar_zero`: the
  incoming end of the cylinder is `{0} × M` and its outgoing end is `{1} × M`.
* `BordismB.preserves_cylinderDiffeomorph`: the orientation of the cylinder is the product
  orientation.
* `BordismB.preserves_of_cylinderInCollar`, `BordismB.equiv_cylinder_of_diffeomorph`: a bordism on
  `[0, 1] × M` with the standard collars carries the product orientation and is equivalent to
  the cylinder.
* `BordismB.exists_isGluing_self_cylinder`, `BordismB.exists_isGluing_cylinder_self`: the unit laws;
  `BordismB.IsGluing.equiv_of_cylinder_right`, `BordismB.IsGluing.equiv_of_cylinder_left`: every
  gluing with a cylinder is equivalent to the other piece.
* `BordismB.ofDiffeo_refl`, `BordismB.exists_isGluing_ofDiffeo`,
  `BordismB.exists_isGluing_ofDiffeo_symm`: the bordism attached to the identity is the cylinder,
  the one attached to a composite is a gluing, and the one attached to an inverse is an inverse
  up to gluing.
* `BordismB.IsGluing.equiv_relabelIn_of_ofDiffeo`, `BordismB.IsGluing.equiv_relabelOut_of_ofDiffeo`:
  gluing with the bordism attached to a diffeomorphism is relabelling.
* `BordismB.ofDiffeo_equiv_relabelIn_cylinder`: the bordism attached to `f : M ≃ N` may be built
  on the cylinder over `M` or on the cylinder over `N`.
-/

open scoped ContDiff Topology Manifold
open Set Manifold Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

section Collars

/-- The in-collar of the cylinder, read in the product `[0, 1] × M`, is the standard collar of
the end `{0} × M`. -/
theorem cylinderDiffeomorph_inCollar (M : ClosedOrientedManifold m)
    (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderDiffeomorph M ((cylinder M).inCollar p) = cylinderInCollar M.carrier p :=
  rfl

/-- The out-collar of the cylinder, read in the product `[0, 1] × M`, is the standard collar of
the end `{1} × M`. -/
theorem cylinderDiffeomorph_outCollar (M : ClosedOrientedManifold m)
    (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderDiffeomorph M ((cylinder M).outCollar p) = cylinderOutCollar M.carrier p :=
  rfl

/-- The incoming end of the cylinder is `{0} × M`: the in-collar sends `(0, x)` to `(0, x)`. -/
theorem cylinderDiffeomorph_inCollar_zero (x : M.carrier) :
    cylinderDiffeomorph M ((cylinder M).inCollar (halfLineMk 0, x)) = (⟨0, by simp⟩, x) := by
  rw [cylinderDiffeomorph_inCollar]
  refine Prod.ext (Subtype.ext ?_) rfl
  refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
  show halfLineCoord (halfLineMk 0) = 0
  simp

/-- The outgoing end of the cylinder is `{1} × M`: the out-collar sends `(0, x)` to `(1, x)`. -/
theorem cylinderDiffeomorph_outCollar_zero (x : M.carrier) :
    cylinderDiffeomorph M ((cylinder M).outCollar (halfLineMk 0, x)) = (⟨1, by simp⟩, x) := by
  rw [cylinderDiffeomorph_outCollar]
  refine Prod.ext (Subtype.ext ?_) rfl
  refine (cylinderOutCollar_fst_eq_one_iff _).2 ?_
  show halfLineCoord (halfLineMk 0) = 0
  simp

end Collars

section Orientation

/-- The identity map from the cylinder to the product `[0, 1] × M` preserves orientation, for the
product of the standard orientation of the segment and the orientation of `M`. -/
theorem preserves_cylinderDiffeomorph (M : ClosedOrientedManifold m) :
    (cylinder M).orientation.Preserves ((Manifold.Orientation.icc 0 1).prod M.orientation)
      (cylinderDiffeomorph M) :=
  Manifold.ModelChange.preserves_equiv_symm (M := Icc (0 : ℝ) 1 × M.carrier)
    (contMDiffOn_halfSpaceProdHomeomorph m 1 _) (contMDiffOn_halfSpaceProdHomeomorph_symm m 1 _)
    ((Manifold.Orientation.icc 0 1).prod M.orientation)

/-- The identity map from the product `[0, 1] × M` to the cylinder preserves orientation. -/
theorem preserves_cylinderDiffeomorph_symm (M : ClosedOrientedManifold m) :
    ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves (cylinder M).orientation
      (cylinderDiffeomorph M).symm :=
  Manifold.ModelChange.preserves_equiv (M := Icc (0 : ℝ) 1 × M.carrier)
    (contMDiffOn_halfSpaceProdHomeomorph m 1 _) (contMDiffOn_halfSpaceProdHomeomorph_symm m 1 _)
    ((Manifold.Orientation.icc 0 1).prod M.orientation)

end Orientation

section Recognition

variable (C : BordismB M M)
  (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))

/-- The orientation of a bordism on `[0, 1] × M` whose in-collar is the standard collar of the
end `{0} × M` is the product orientation: a diffeomorphism from a bordism `C` from `M` to `M`
onto the product `[0, 1] × M` which carries the in-collar of `C` to the standard collar
preserves orientation. -/
theorem preserves_of_cylinderInCollar
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p) :
    C.orientation.Preserves ((Manifold.Orientation.icc 0 1).prod M.orientation) e := by
  intro w
  set x : M.carrier := (e w).2 with hx
  -- the incoming end of the curve through `w`
  have he₀ : e (C.inCollar (halfLineMk 0, x)) = (⟨0, by simp⟩, x) := by
    rw [hin]
    refine Prod.ext (Subtype.ext ?_) rfl
    refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
    show halfLineCoord (halfLineMk 0) = 0
    simp
  have h₀ : C.orientation.PreservesAt ((Manifold.Orientation.icc 0 1).prod M.orientation) e
      (C.inCollar (halfLineMk 0, x)) := by
    have hj : (halfLine.prod M.orientation).PreservesAt C.orientation C.inCollar
        (halfLineMk 0, x) := C.preserves_inCollar _
    have hψj : (halfLine.prod M.orientation).PreservesAt
        ((Manifold.Orientation.icc 0 1).prod M.orientation) (e ∘ C.inCollar)
        (halfLineMk 0, x) := by
      have hfun : (e ∘ C.inCollar) = cylinderInCollar M.carrier := funext hin
      rw [hfun]
      exact preserves_cylinderInCollar M.orientation _
    exact Orientation.PreservesAt.of_comp_right hj hψj (e.mdifferentiable (by simp) _)
      ((C.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
  -- propagation along the curve `u ↦ (u, x)`, `0 ≤ u ≤ 1`
  have hg : Continuous fun t : ℝ => e.symm (projIcc (0 : ℝ) 1 zero_le_one t, x) :=
    e.symm.continuous.comp (Continuous.prodMk continuous_projIcc continuous_const)
  have hU : IsPreconnected ((fun t : ℝ => e.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ''
      Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ hg.continuousOn
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => e.isLocalDiffeomorph y) ?_ ?_
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    refine e.injective ?_
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one 0, x)) = e (C.inCollar (halfLineMk 0, x))
    rw [e.apply_symm_apply, he₀]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp
  · refine ⟨((e w).1 : ℝ), (e w).1.2, ?_⟩
    refine e.injective ?_
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one ((e w).1 : ℝ), x)) = e w
    rw [e.apply_symm_apply, projIcc_val]

/-- The cylinder is characterised by its manifold and its collars: a bordism from `M` to `M`
whose manifold is diffeomorphic to `[0, 1] × M`, its collars becoming the standard collars of the
two ends, is equivalent to the cylinder over `M`. -/
theorem equiv_cylinder_of_diffeomorph
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p) :
    C.Equiv (cylinder M) := by
  refine ⟨e.trans (cylinderDiffeomorph M).symm, ?_, ⟨1, one_pos, fun p _ => ?_⟩,
    ⟨1, one_pos, fun p _ => ?_⟩⟩
  · exact (preserves_of_cylinderInCollar C e hin).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm M)
  · show (cylinderDiffeomorph M).symm (e (C.inCollar p)) = (cylinder M).inCollar p
    rw [hin]
    rfl
  · show (cylinderDiffeomorph M).symm (e (C.outCollar p)) = (cylinder M).outCollar p
    rw [hout]
    rfl

end Recognition

section UnitLaws

variable (W : BordismB M N)

/-- The right unit law: every bordism `W` from `M` to `N` is a gluing of `W` and the cylinder
over `N`. -/
theorem exists_isGluing_self_cylinder :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
      IsGluing W (cylinder N) W j₁ j₂ :=
  exists_isGluing_cylinder_right W (cylinder N) (cylinderDiffeomorph N) (fun _ => rfl)
    (fun _ => rfl)

/-- The left unit law: every bordism `W` from `M` to `N` is a gluing of the cylinder over `M`
and `W`. -/
theorem exists_isGluing_cylinder_self :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsGluing (cylinder M) W W j₁ j₂ :=
  exists_isGluing_cylinder_left W (cylinder M) (cylinderDiffeomorph M) (fun _ => rfl)
    (fun _ => rfl)

variable {W} {X : BordismB M N}

/-- A gluing of a bordism `W` with the cylinder over its target is equivalent to `W`. -/
theorem IsGluing.equiv_of_cylinder_right {j₁ : W.carrier → X.carrier}
    {j₂ : (cylinder N).carrier → X.carrier} (h : IsGluing W (cylinder N) X j₁ j₂) :
    X.Equiv W := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_self_cylinder W
  exact h.equiv hk

/-- A gluing of the cylinder over the source of a bordism `W` with `W` is equivalent to `W`. -/
theorem IsGluing.equiv_of_cylinder_left {j₁ : (cylinder M).carrier → X.carrier}
    {j₂ : W.carrier → X.carrier} (h : IsGluing (cylinder M) W X j₁ j₂) :
    X.Equiv W := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_cylinder_self W
  exact h.equiv hk

end UnitLaws

section OfDiffeo

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)

/-- The bordism attached to a diffeomorphism is the cylinder, relabelled on the outgoing side. -/
theorem ofDiffeo_eq_relabelOut : ofDiffeo f hf = (cylinder M).relabelOut f hf :=
  rfl

/-- The in-collar of the bordism attached to a diffeomorphism `f : M ≃ N`, read in the product
`[0, 1] × M`, is the standard collar of the end `{0} × M`. -/
theorem cylinderDiffeomorph_ofDiffeo_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderDiffeomorph M ((ofDiffeo f hf).inCollar p) = cylinderInCollar M.carrier p :=
  rfl

/-- The out-collar of the bordism attached to a diffeomorphism `f : M ≃ N`, read in the product
`[0, 1] × M`, is the standard collar of the end `{1} × M` composed with the inverse of `f`. -/
theorem cylinderDiffeomorph_ofDiffeo_outCollar (p : EuclideanHalfSpace 1 × N.carrier) :
    cylinderDiffeomorph M ((ofDiffeo f hf).outCollar p) =
      cylinderOutCollar M.carrier (p.1, f.symm p.2) :=
  rfl

/-- The outgoing end of the bordism attached to `f : M ≃ N` is `{1} × M`, parametrised by `N`
through `f`: the out-collar sends `(0, y)` to `(1, f⁻¹ y)`. -/
theorem cylinderDiffeomorph_ofDiffeo_outCollar_zero (y : N.carrier) :
    cylinderDiffeomorph M ((ofDiffeo f hf).outCollar (halfLineMk 0, y)) =
      (⟨1, by simp⟩, f.symm y) :=
  cylinderDiffeomorph_outCollar_zero (f.symm y)

/-- The bordism attached to the identity diffeomorphism is the cylinder. -/
theorem ofDiffeo_refl
    (h : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 m) M.carrier ∞)) :
    ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) h = cylinder M :=
  rfl

/-- Relabelling the outgoing end of the bordism attached to `f` along `g` gives the bordism
attached to the composite of `f` and `g`. -/
theorem ofDiffeo_relabelOut (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (h : M.orientation.Preserves P.orientation (f.trans g)) :
    (ofDiffeo f hf).relabelOut g hg = ofDiffeo (f.trans g) h :=
  relabelOut_relabelOut (cylinder M) f hf g hg h

/-- Composition of the bordisms attached to diffeomorphisms: the bordism attached to the
composite of `f : M ≃ N` and `g : N ≃ P` is a gluing of the bordisms attached to `f` and to
`g`. -/
theorem exists_isGluing_ofDiffeo (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (h : M.orientation.Preserves P.orientation (f.trans g)) :
    ∃ (j₁ : (ofDiffeo f hf).carrier → (ofDiffeo (f.trans g) h).carrier)
      (j₂ : (ofDiffeo g hg).carrier → (ofDiffeo (f.trans g) h).carrier),
      IsGluing (ofDiffeo f hf) (ofDiffeo g hg) (ofDiffeo (f.trans g) h) j₁ j₂ := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder (ofDiffeo f hf)
  exact ⟨j₁, j₂, hj.relabelOut g hg⟩

/-- The bordism attached to a diffeomorphism is invertible up to gluing: the cylinder over `M` is
a gluing of the bordism attached to `f : M ≃ N` and the bordism attached to the inverse of
`f`. -/
theorem exists_isGluing_ofDiffeo_symm (hf' : N.orientation.Preserves M.orientation f.symm) :
    ∃ (j₁ : (ofDiffeo f hf).carrier → (cylinder M).carrier)
      (j₂ : (ofDiffeo f.symm hf').carrier → (cylinder M).carrier),
      IsGluing (ofDiffeo f hf) (ofDiffeo f.symm hf') (cylinder M) j₁ j₂ := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder (ofDiffeo f hf)
  have key : ∃ (j₁ : (ofDiffeo f hf).carrier → ((ofDiffeo f hf).relabelOut f.symm hf').carrier)
      (j₂ : (ofDiffeo f.symm hf').carrier → ((ofDiffeo f hf).relabelOut f.symm hf').carrier),
      IsGluing (ofDiffeo f hf) (ofDiffeo f.symm hf') ((ofDiffeo f hf).relabelOut f.symm hf')
        j₁ j₂ := ⟨j₁, j₂, hj.relabelOut f.symm hf'⟩
  rwa [ofDiffeo_eq_relabelOut f hf, relabelOut_relabelOut_symm] at key

variable {f hf}

/-- Gluing the bordism attached to a diffeomorphism `f : M ≃ N` to the incoming end of a bordism
`W` out of `N` is relabelling the incoming end of `W` along `f`. -/
theorem IsGluing.equiv_relabelIn_of_ofDiffeo {W : BordismB N P} {X : BordismB M P}
    {j₁ : (ofDiffeo f hf).carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    (h : IsGluing (ofDiffeo f hf) W X j₁ j₂) : X.Equiv (W.relabelIn f hf) := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_cylinder_self (W.relabelIn f hf)
  exact IsGluing.equiv_relabelIn_of_unit h hk

/-- Gluing the bordism attached to a diffeomorphism `f : M ≃ N` to the outgoing end of a bordism
`W` into `M` is relabelling the outgoing end of `W` along `f`. -/
theorem IsGluing.equiv_relabelOut_of_ofDiffeo {W : BordismB P M} {X : BordismB P N}
    {j₁ : W.carrier → X.carrier} {j₂ : (ofDiffeo f hf).carrier → X.carrier}
    (h : IsGluing W (ofDiffeo f hf) X j₁ j₂) : X.Equiv (W.relabelOut f hf) := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_self_cylinder W
  exact IsGluing.equiv_relabelOut_of_unit h hk

variable (f hf)

/-- The bordism attached to a diffeomorphism `f : M ≃ N` may be built on either manifold: the
cylinder over `M` with its outgoing end relabelled along `f` is equivalent to the cylinder over
`N` with its incoming end relabelled along `f`. -/
theorem ofDiffeo_equiv_relabelIn_cylinder :
    (ofDiffeo f hf).Equiv ((cylinder N).relabelIn f hf) := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder (ofDiffeo f hf)
  exact IsGluing.equiv_relabelIn_of_ofDiffeo hj

end OfDiffeo

/-- The bordisms attached to two diffeomorphisms `f, g : M ≃ N` are equivalent only if `f` and
`g` carry every point into the same connected component of `N`. -/
theorem apply_mem_connectedComponent_of_ofDiffeo_equiv
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} {hf : M.orientation.Preserves N.orientation f}
    {hg : M.orientation.Preserves N.orientation g}
    (h : (ofDiffeo f hf).Equiv (ofDiffeo g hg)) (x : M.carrier) :
    f x ∈ connectedComponent (g x) := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  obtain ⟨φ, hφ, hφin, hφout⟩ : ∃ φ : (cylinder M).carrier → (cylinder M).carrier,
      Continuous φ ∧
      (∀ x, φ ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) =
        (cylinder M).inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, φ ((cylinder M).outCollar (Manifold.halfLineMk 0, f.symm y)) =
        (cylinder M).outCollar (Manifold.halfLineMk 0, g.symm y) :=
    ⟨fun w => ψ w, ψ.continuous,
      fun x => hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε),
      fun y => hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hδ)⟩
  let e := cylinderDiffeomorph M
  let γ : Set.Icc (0 : ℝ) 1 → M.carrier := fun t => (e (φ (e.symm (t, x)))).2
  have hγ : Continuous γ :=
    continuous_snd.comp (e.continuous.comp (hφ.comp
      (e.symm.continuous.comp (continuous_id.prodMk continuous_const))))
  have h0 : γ ⟨0, by simp⟩ = x := by
    have hs : e.symm (⟨0, by simp⟩, x) = (cylinder M).inCollar (Manifold.halfLineMk 0, x) :=
      e.injective ((e.apply_symm_apply _).trans (cylinderDiffeomorph_inCollar_zero x).symm)
    calc γ ⟨0, by simp⟩
        = (e (φ ((cylinder M).inCollar (Manifold.halfLineMk 0, x)))).2 :=
          congrArg (fun w => (e (φ w)).2) hs
      _ = (e ((cylinder M).inCollar (Manifold.halfLineMk 0, x))).2 :=
          congrArg (fun w => (e w).2) (hφin x)
      _ = x := congrArg Prod.snd (cylinderDiffeomorph_inCollar_zero x)
  have h1 : γ ⟨1, by simp⟩ = g.symm (f x) := by
    have hs : e.symm (⟨1, by simp⟩, x) =
        (cylinder M).outCollar (Manifold.halfLineMk 0, f.symm (f x)) := by
      rw [f.symm_apply_apply]
      exact e.injective ((e.apply_symm_apply _).trans (cylinderDiffeomorph_outCollar_zero x).symm)
    calc γ ⟨1, by simp⟩
        = (e (φ ((cylinder M).outCollar (Manifold.halfLineMk 0, f.symm (f x))))).2 :=
          congrArg (fun w => (e (φ w)).2) hs
      _ = (e ((cylinder M).outCollar (Manifold.halfLineMk 0, g.symm (f x)))).2 :=
          congrArg (fun w => (e w).2) (hφout (f x))
      _ = g.symm (f x) := congrArg Prod.snd (cylinderDiffeomorph_outCollar_zero (g.symm (f x)))
  have h3 : g.symm (f x) ∈ connectedComponent x := by
    have := (isPreconnected_range hγ).subset_connectedComponent ⟨⟨0, by simp⟩, h0⟩
      ⟨⟨1, by simp⟩, rfl⟩
    rwa [h1] at this
  have h4 := g.continuous.image_connectedComponent_subset x ⟨_, h3, rfl⟩
  rwa [g.apply_symm_apply] at h4

end BordismB
