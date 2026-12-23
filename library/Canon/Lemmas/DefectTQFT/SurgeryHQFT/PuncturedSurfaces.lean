/-
Extended coloured surfaces for the trivial group are punctured surfaces.
-/
import Canon.DGGPR.DecoratedSurface
import Canon.DefectTQFT.HQFT.Surgery.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Symm
import Canon.Lemmas.Supplements.GraphHQFT.ForgetBasepoints

/-!
# Extended coloured surfaces without their base points

For the trivial group and a one-point space an extended coloured surface is a closed oriented
surface with a Lagrangian subspace, coloured marked points and base points.  Without the base points
it is an object of the category of ribbon cobordisms on which the theory of Reshetikhin and Turaev
is defined.

## Main results

* `DefectTQFT.ExtendedColouredSurface.exists_isPunctured`: up to isomorphism the extended coloured
  surfaces are the punctured surfaces with a Lagrangian subspace, wherever their base points are.
-/

open AlgebraicTopology CategoryTheory FurtherTheory.GraphHQFT MonoidalCategory Set TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

namespace DefectTQFT.ExtendedColouredSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Isomorphic extended coloured surfaces: an isomorphism of the coloured surfaces carries the
Lagrangian subspaces to each other. -/
def IsIsomorphic (E E' : ExtendedColouredSurface S φ) : Prop :=
  ∃ F : E.toColouredSurface.IsoOnto E'.toColouredSurface univ,
    E'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨F.toFun, F.isLocalDiffeomorph.contMDiff.continuous⟩) = E.lagrangian

/-- The diffeomorphism `f` carries the orientation, the Lagrangian subspace and the marked points of
`E`, with their signs, tangent directions and colours, to those of the punctured surface `D`. -/
structure IsReading (E : ExtendedColouredSurface S φ) (D : DGGPR.DecoratedSurface C)
    (f : E.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ D.surface.carrier) (e : E.marks ≃ D.marks) : Prop where
  preserves : E.orientation.toOrientation.Preserves D.surface.orientation f
  map_lagrangian : D.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = E.lagrangian
  pt_eq (a) : (e a).1.pt = f a
  positive_eq (a) : (e a).1.positive = E.sign a
  sameRay_vec (a : E.marks) : SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) f (a : E.M)
    (E.direction a).someVector : EuclideanSpace ℝ (Fin 2)) (e a).1.vec
  nonempty_iso {p a} (γ : E.Track p a) : Nonempty (E.colour γ ≅ (e a).1.colour)

/-- The extended coloured surface `E` without its base points and its class of maps is the punctured
surface `D` with a Lagrangian subspace. -/
def IsPunctured (E : ExtendedColouredSurface S φ) (D : DGGPR.DecoratedSurface C) : Prop :=
  ∃ f e, IsReading E D f e

variable {E E' : ExtendedColouredSurface S φ} {D : DGGPR.DecoratedSurface C}

/-- A diffeomorphism of surfaces carries directions to directions. -/
theorem injective_mfderiv {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    (f : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N) (m : M) : Function.Injective (mfderiv (𝓡 2) (𝓡 2) f m) := by
  rw [← f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) _).injective

/-- Isomorphic surfaces are the same without their base points. -/
theorem IsPunctured.of_isIsomorphic (h : IsIsomorphic E' E) (hE : IsPunctured E D) :
    IsPunctured E' D := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨f, e, h⟩ := hE
  have hb : Function.Bijective F.mark := by
    refine ⟨fun a b hab => Subtype.ext (F.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    obtain ⟨m, hm⟩ := range_eq_univ.1 F.range_eq b.1
    exact ⟨⟨m, (F.mem_marks m).1 (hm ▸ b.2)⟩, Subtype.ext hm⟩
  have hdF := F.isLocalDiffeomorph.mdifferentiable (by simp)
  have hdf := f.mdifferentiable (by simp)
  refine ⟨F.toDiffeomorph.trans f, (Equiv.ofBijective _ hb).trans e, ?_, ?_, fun a => h.pt_eq _,
    fun a => (h.positive_eq _).trans (F.sign_eq a), fun a => ?_, fun {p a} γ => ?_⟩
  · exact h.preserves.comp ((E'.orientation.isPreserving_iff_preservesAt E.orientation).1
      F.isPreserving) hdf hdF
  · rw [← hF, ← h.map_lagrangian, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
    rfl
  · have hi := injective_mfderiv f (F.toFun a)
    have h₁ := (F.direction_eq a).map (mfderiv (𝓡 2) (𝓡 2) f (F.toFun a)).toLinearMap
    have h₂ := h.sameRay_vec (F.mark a)
    have h₃ := h₁.trans h₂ fun h0 => Or.inl ((Module.Ray.someVector_ne_zero _
      (hi (h0.trans (map_zero _).symm))).elim)
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => SameRay ℝ v (e (F.mark a)).1.vec)
      (mfderiv_comp_apply (a : E'.M) (hdf _) (hdF _) _)).mpr h₃
  · exact ⟨F.colourIso γ _ rfl ≪≫ (h.nonempty_iso (F.track γ)).some⟩

/-- Two surfaces that are the same without their base points are isomorphic. -/
theorem IsPunctured.isIsomorphic [Subsingleton G] [Subsingleton X] (hE : IsPunctured E D)
    (hE' : IsPunctured E' D) : IsIsomorphic E E' := by
  obtain ⟨f, e, h⟩ := hE
  obtain ⟨f', e', h'⟩ := hE'
  let g : E.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ E'.M := f.trans f'.symm
  have hg (m : E.M) : f' (g m) = f m := f'.apply_symm_apply _
  have hga (a : E.marks) : g a = (e'.symm (e a)).1 := by
    have hi : Function.Injective f' := f'.injective
    refine hi ((hg a).trans ?_)
    rw [← h.pt_eq, ← h'.pt_eq, Equiv.apply_symm_apply]
  have hgm (m : E.M) : g m ∈ E'.marks ↔ m ∈ E.marks := by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have : g (e.symm (e' ⟨g m, hm⟩)) = g m := by
        rw [hga, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact g.injective this ▸ Subtype.coe_prop _
    · rw [hga ⟨m, hm⟩]
      exact Subtype.coe_prop _
  have hmark (a : E.marks) : e' ⟨g a, (hgm a).2 a.2⟩ = e a :=
    (Equiv.eq_symm_apply _).1 (Subtype.ext (hga a))
  have hdf := f.mdifferentiable (by simp)
  have hdf' := f'.mdifferentiable (by simp)
  have hds := f'.symm.mdifferentiable (by simp)
  have hd (a : E.marks) : SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) g (a : E.M) (E.direction a).someVector)
      (E'.direction ⟨g a, (hgm a).2 a.2⟩).someVector := by
    have hi := injective_mfderiv f' (g a)
    have e₀ := (DFunLike.congr_fun (mfderiv_congr (I := 𝓡 2) (I' := 𝓡 2) (x := (a : E.M))
      (funext hg : f' ∘ g = f)) (E.direction a).someVector).symm.trans
        (mfderiv_comp_apply (a : E.M) (hdf' _) (g.mdifferentiable (by simp) _) _)
    have h₁ := (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => SameRay ℝ u (e a).1.vec) e₀).mp
      (h.sameRay_vec a)
    have h₂ := h'.sameRay_vec ⟨g a, (hgm a).2 a.2⟩
    rw [hmark] at h₂
    exact hi.sameRay_map_iff.1 (h₁.trans h₂.symm fun h0 => absurd h0 (e a).1.vec_ne_zero)
  obtain ⟨F, hF⟩ := Supplements.GraphHQFT.exists_isoOnto_homotopic (M := E.toColouredSurface)
    (N := E'.toColouredSurface) g
    ((E.orientation.isPreserving_iff_preservesAt E'.orientation).2
      ((h'.preserves.of_inverse f'.apply_symm_apply hdf' hds).comp h.preserves hds hdf))
    hgm hd (fun a => by rw [← h'.positive_eq, hmark, h.positive_eq]) fun a {p q} γ γ' => by
      have hγ := h'.nonempty_iso γ'
      rw [hmark] at hγ
      exact ⟨(h.nonempty_iso γ).some ≪≫ hγ.some.symm⟩
  refine ⟨F, ?_⟩
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hF, ← h'.map_lagrangian,
    ← h.map_lagrangian, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
  exact congrArg (fun f => D.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 f))
    (ContinuousMap.ext hg)

/-- For the trivial group every object has degree one. -/
theorem component_one [Subsingleton G] (U : C) : S.grading.component 1 U := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := S.grading.exists_decomposition U
  have := S.grading.isClosedUnderIsomorphisms 1
  exact (S.grading.component 1).prop_of_iso e.symm
    (S.grading.biproduct_mem 1 b hb fun i => Subsingleton.elim (g i) 1 ▸ hY i)

/-- For the trivial group every extended coloured surface is a punctured surface with base points
and a class of maps. -/
theorem exists_isPunctured_left [Subsingleton G] (E : ExtendedColouredSurface S φ) :
    ∃ D, IsPunctured E D := by
  choose p t using fun a => E.exists_track a
  let m (a : E.marks) : DGGPR.MarkedPoint C (closedSurface E.toColouredSurface) :=
    ⟨a.1, E.sign a, (E.direction a).someVector, (E.direction a).someVector_ne_zero,
      E.colour (t a).some⟩
  have hm : Function.Injective m := fun a b h => Subtype.ext (congrArg DGGPR.MarkedPoint.pt h)
  have := E.finite_marks.to_subtype
  refine ⟨⟨⟨closedSurface E.toColouredSurface, E.lagrangian, E.isLagrangian⟩, range m,
    finite_range m, ?_⟩, .refl _ _ _, Equiv.ofInjective m hm, .id _, ?_, fun _ => rfl,
      fun _ => rfl, fun a => ?_, fun {q a} γ => ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact congrArg m (Subtype.ext h)
  · exact (congrArg (fun f => E.lagrangian.map f) (singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.map_id _)
  · change SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) id (a : E.M) (E.direction a).someVector) _
    rw [mfderiv_id]
    exact SameRay.rfl
  · exact ⟨E.frame (t a).some γ 1 (Subsingleton.elim _ _) ≪≫ S.action.unitIso.app _⟩

variable (S φ) in
/-- For the trivial group every punctured surface has base points. -/
theorem exists_isPunctured_right [Subsingleton G] (D : DGGPR.DecoratedSurface C) :
    ∃ E : ExtendedColouredSurface S φ, IsPunctured E D := by
  obtain ⟨B, hB, hB'⟩ := Supplements.exists_basepoints two_pos
    (D.finite_marks.image DGGPR.MarkedPoint.pt)
  choose q hq hqp using fun a : (DGGPR.MarkedPoint.pt '' D.marks : Set D.surface.carrier) => a.2
  let M : MarkedSurface X x :=
    { M := D.surface.carrier
      orientation := SphereCobordism.ofOrientation D.surface.orientation
      basepoints := B
      existsUnique_basepoint := hB'
      marks := DGGPR.MarkedPoint.pt '' D.marks
      finite_marks := D.finite_marks.image _
      disjoint_marks := hB
      direction := fun a => rayOfNeZero ℝ (M := TangentSpace (𝓡 2) a.1)
        (show EuclideanSpace ℝ (Fin 2) from (q a).vec) (q a).vec_ne_zero
      sign := fun a => (q a).positive
      mapClass := .mk ⟨.const _ x, fun _ _ => rfl⟩ }
  have ho : M.orientation.toOrientation = D.surface.orientation :=
    SphereCobordism.toOrientation_ofOrientation _
  choose p t using fun a : M.marks => M.exists_track a
  let E : ExtendedColouredSurface S φ :=
    { toColouredSurface := .ofTracks M (fun a => (t a).some) (fun a => (q a).colour)
        fun a => Subsingleton.elim 1 (MarkedSurface.elem φ _) ▸ component_one _
      lagrangian := D.lagrangian
      isLagrangian := by
        change BordismB.ClosedOrientedManifold.IsLagrangianB ⟨M.M, M.orientation.toOrientation⟩ _
        rw [ho]
        exact D.isLagrangian }
  refine ⟨E, .refl _ _ _, ⟨fun a => ⟨q a, hq a⟩, fun p => ⟨p.1.pt, p.1, p.2, rfl⟩,
    fun a => Subtype.ext (hqp a), fun p => Subtype.ext (D.injOn_pt (hq _) p.2 (hqp _))⟩, ?_, ?_,
    hqp, fun _ => rfl, fun a => ?_, fun {p a} γ => ?_⟩
  · change M.orientation.toOrientation.Preserves _ _
    rw [ho]
    exact .id _
  · exact (congrArg (fun f => D.lagrangian.map f) (singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.map_id _)
  · change SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) id (a.1 : M.M) (M.direction a).someVector) _
    rw [mfderiv_id]
    exact (ray_eq_iff _ _).1 (M.direction a).someVector_ray
  · exact ⟨(S.action.congrIso (Subsingleton.elim _ 1)).app _ ≪≫ S.action.unitIso.app _⟩

/-- **Extended coloured surfaces for the trivial group.**  Over a one-point space every extended
coloured surface is a punctured surface with base points, and the base points of a punctured surface
exist and do not matter: the surfaces over it are isomorphic to each other, and only they. -/
theorem exists_isPunctured [Subsingleton G] [Subsingleton X] :
    (∀ E : ExtendedColouredSurface S φ, ∃ D, IsPunctured E D) ∧
      ∀ D, ∃ E : ExtendedColouredSurface S φ, ∀ E', IsPunctured E' D ↔ IsIsomorphic E' E := by
  refine ⟨exists_isPunctured_left, fun D => ?_⟩
  obtain ⟨E, hE⟩ := exists_isPunctured_right S φ D
  exact ⟨E, fun E' => ⟨fun h => h.isIsomorphic hE, fun h => hE.of_isIsomorphic h⟩⟩

end DefectTQFT.ExtendedColouredSurface
