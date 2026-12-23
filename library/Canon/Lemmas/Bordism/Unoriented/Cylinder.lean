/-
The cylinder over a closed manifold: collars and unit laws.
-/
import Canon.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.CylinderUnitLeft
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Bordism.Unoriented.Relabel

/-!
# Lemmas on the cylinder and on the bordism attached to a diffeomorphism

The cylinder `Unoriented.BordismB.cylinder M` over a closed manifold `M` is the product `[0, 1] × M`
with the standard collars of its two ends.  This file records its values, shows that these data
characterise it up to equivalence, and proves that it is a unit for gluing on both sides.  For
the bordism `Unoriented.BordismB.ofDiffeo f` attached to a diffeomorphism `f : M ≃ N` it gives
compatibility with composition and inverses, and the fact that gluing with it is relabelling an
end.

## Main results

* `Unoriented.BordismB.cylinderDiffeomorph_inCollar_zero`,
  `Unoriented.BordismB.cylinderDiffeomorph_outCollar_zero`: the incoming end of the cylinder is
  `{0} × M` and its outgoing end is `{1} × M`.
* `Unoriented.BordismB.equiv_cylinder_of_diffeomorph`: a bordism on `[0, 1] × M` with the standard
  collars is equivalent to the cylinder.
* `Unoriented.BordismB.exists_isGluing_self_cylinder`,
  `Unoriented.BordismB.exists_isGluing_cylinder_self`: the unit laws;
  `Unoriented.BordismB.IsGluing.equiv_of_cylinder_right`,
  `Unoriented.BordismB.IsGluing.equiv_of_cylinder_left`: every gluing with a cylinder is equivalent
  to the other piece.
* `Unoriented.BordismB.ofDiffeo_refl`, `Unoriented.BordismB.exists_isGluing_ofDiffeo`,
  `Unoriented.BordismB.exists_isGluing_ofDiffeo_symm`: the bordism attached to the identity is the
  cylinder, the one attached to a composite is a gluing, and the one attached to an inverse is an
  inverse up to gluing.
* `Unoriented.BordismB.IsGluing.equiv_relabelIn_of_ofDiffeo`,
  `Unoriented.BordismB.IsGluing.equiv_relabelOut_of_ofDiffeo`: gluing with the bordism attached to a
  diffeomorphism is relabelling.
-/

namespace Unoriented

open scoped ContDiff Topology Manifold
open Set Manifold Function _root_.BordismB

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m}

section Collars

/-- The in-collar of the cylinder, read in the product `[0, 1] × M`, is the standard collar of
the end `{0} × M`. -/
theorem cylinderDiffeomorph_inCollar (M : ClosedManifold m)
    (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderDiffeomorph M ((cylinder M).inCollar p) = cylinderInCollar M.carrier p :=
  rfl

/-- The out-collar of the cylinder, read in the product `[0, 1] × M`, is the standard collar of
the end `{1} × M`. -/
theorem cylinderDiffeomorph_outCollar (M : ClosedManifold m)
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

section Recognition

variable (C : BordismB M M)
  (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))

/-- The cylinder is characterised by its manifold and its collars: a bordism from `M` to `M`
whose manifold is diffeomorphic to `[0, 1] × M`, its collars becoming the standard collars of the
two ends, is equivalent to the cylinder over `M`. -/
theorem equiv_cylinder_of_diffeomorph
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p) :
    C.Equiv (cylinder M) := by
  refine ⟨e.trans (cylinderDiffeomorph M).symm, ⟨1, one_pos, fun p _ => ?_⟩,
    ⟨1, one_pos, fun p _ => ?_⟩⟩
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

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- The bordism attached to a diffeomorphism is the cylinder, relabelled on the outgoing side. -/
theorem ofDiffeo_eq_relabelOut : ofDiffeo f = (cylinder M).relabelOut f :=
  rfl

/-- The bordism attached to the identity diffeomorphism is the cylinder. -/
theorem ofDiffeo_refl :
    ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) = cylinder M :=
  rfl

/-- Composition of the bordisms attached to diffeomorphisms: the bordism attached to the
composite of `f : M ≃ N` and `g : N ≃ P` is a gluing of the bordisms attached to `f` and to
`g`. -/
theorem exists_isGluing_ofDiffeo (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    ∃ (j₁ : (ofDiffeo f).carrier → (ofDiffeo (f.trans g)).carrier)
      (j₂ : (ofDiffeo g).carrier → (ofDiffeo (f.trans g)).carrier),
      IsGluing (ofDiffeo f) (ofDiffeo g) (ofDiffeo (f.trans g)) j₁ j₂ := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder (ofDiffeo f)
  exact ⟨j₁, j₂, hj.relabelOut g⟩

/-- The bordism attached to a diffeomorphism is invertible up to gluing: the cylinder over `M` is
a gluing of the bordism attached to `f : M ≃ N` and the bordism attached to the inverse of
`f`. -/
theorem exists_isGluing_ofDiffeo_symm :
    ∃ (j₁ : (ofDiffeo f).carrier → (cylinder M).carrier)
      (j₂ : (ofDiffeo f.symm).carrier → (cylinder M).carrier),
      IsGluing (ofDiffeo f) (ofDiffeo f.symm) (cylinder M) j₁ j₂ := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder (ofDiffeo f)
  have key : ∃ (j₁ : (ofDiffeo f).carrier → ((ofDiffeo f).relabelOut f.symm).carrier)
      (j₂ : (ofDiffeo f.symm).carrier → ((ofDiffeo f).relabelOut f.symm).carrier),
      IsGluing (ofDiffeo f) (ofDiffeo f.symm) ((ofDiffeo f).relabelOut f.symm)
        j₁ j₂ := ⟨j₁, j₂, hj.relabelOut f.symm⟩
  rwa [ofDiffeo_eq_relabelOut f, relabelOut_relabelOut_symm] at key

variable {f}

/-- Gluing the bordism attached to a diffeomorphism `f : M ≃ N` to the incoming end of a bordism
`W` out of `N` is relabelling the incoming end of `W` along `f`. -/
theorem IsGluing.equiv_relabelIn_of_ofDiffeo {W : BordismB N P} {X : BordismB M P}
    {j₁ : (ofDiffeo f).carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    (h : IsGluing (ofDiffeo f) W X j₁ j₂) : X.Equiv (W.relabelIn f) := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_cylinder_self (W.relabelIn f)
  exact IsGluing.equiv_relabelIn_of_unit h hk

/-- Gluing the bordism attached to a diffeomorphism `f : M ≃ N` to the outgoing end of a bordism
`W` into `M` is relabelling the outgoing end of `W` along `f`. -/
theorem IsGluing.equiv_relabelOut_of_ofDiffeo {W : BordismB P M} {X : BordismB P N}
    {j₁ : W.carrier → X.carrier} {j₂ : (ofDiffeo f).carrier → X.carrier}
    (h : IsGluing W (ofDiffeo f) X j₁ j₂) : X.Equiv (W.relabelOut f) := by
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_self_cylinder W
  exact IsGluing.equiv_relabelOut_of_unit h hk

end OfDiffeo

/-- The bordisms attached to two diffeomorphisms `f, g : M ≃ N` are equivalent only if `f` and
`g` carry every point into the same connected component of `N`. -/
theorem apply_mem_connectedComponent_of_ofDiffeo_equiv
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (h : (ofDiffeo f).Equiv (ofDiffeo g)) (x : M.carrier) :
    f x ∈ connectedComponent (g x) := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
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

end

end Unoriented
