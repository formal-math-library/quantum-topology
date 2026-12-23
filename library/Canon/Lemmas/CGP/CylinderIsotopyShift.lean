/-
Mapping cylinders of isotopic diffeomorphisms whose isotopy moves the base points.
-/
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Isotopies which move the base points

An isotopy of the target surface whose end carries base points to base points changes a mapping
cylinder only in its class: the values on closed curves stay, and the value on a path from an
incoming base point gains the value of the class on the track of that base point.  This is the
degree shift by a function on the components.

## Main results

* `AlgebraicTopology.relativeCohomology.evalPath_add_evalPath_of_homotopy`: the values on a path
  of the two pull-backs of a class along homotopic maps differ by the values on the tracks of the
  ends.
* `CGP.DecoratedCobordism.IsMappingCylinder.exists_degreeShift_trans_isotopy`: a degree shift of
  a mapping cylinder of `f` is a mapping cylinder of the end of an isotopy after `f`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace AlgebraicTopology

/-- The values of a class on a path carried by the two ends of a homotopy differ by the values
on the tracks of the two ends of the path, when these tracks start and end in the subspace. -/
theorem relativeCohomology.evalPath_add_evalPath_of_homotopy {R : Type*} [CommRing R]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type*} [AddCommGroup A]
    [Module R A] {T : Set Y} (K : C(unitInterval × X, Y)) {f g : C(X, Y)}
    (h0 : ∀ z, K (0, z) = f z) (h1 : ∀ z, K (1, z) = g z) {x y : X} (γ : Path x y)
    (hfx : f x ∈ T) (hgx : g x ∈ T) (hfy : f y ∈ T) (hgy : g y ∈ T)
    (τx : Path (f x) (g x)) (τy : Path (f y) (g y)) (hx : ∀ u, τx u = K (u, x))
    (hy : ∀ u, τy u = K (u, y)) (c : relativeCohomology R Y A T 1) :
    evalPath R A T hfx hfy (γ.map f.continuous) c + evalPath R A T hfy hgy τy c =
      evalPath R A T hfx hgx τx c + evalPath R A T hgx hgy (γ.map g.continuous) c := by
  have := unitInterval.simplyConnectedSpace_prod
  let pid : Path (0 : unitInterval) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  let b : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    (Path.refl (0 : unitInterval)).prod pid
  let r : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    pid.prod (Path.refl (1 : unitInterval))
  let l : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    pid.prod (Path.refl (0 : unitInterval))
  let u : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    (Path.refl (1 : unitInterval)).prod pid
  have hΦ : Continuous fun p : unitInterval × unitInterval => K (p.1, γ p.2) := by fun_prop
  have hsq : ((b.trans r).map hΦ).Homotopic ((l.trans u).map hΦ) :=
    (SimplyConnectedSpace.paths_homotopic (b.trans r) (l.trans u)).map ⟨_, hΦ⟩
  have key : ((γ.map f.continuous).trans τy).Homotopic (τx.trans (γ.map g.continuous)) := by
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) hsq
    · simp only [Path.map_coe, Function.comp, Path.trans_apply]
      split_ifs
      · exact (h0 _).symm
      · exact (hy _).trans (congrArg (fun z => K (_, z)) γ.target.symm)
    · simp only [Path.map_coe, Function.comp, Path.trans_apply]
      split_ifs
      · exact (hx _).trans (congrArg (fun z => K (_, z)) γ.source.symm)
      · exact (h1 _).symm
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have hφ := relativeCocycles_mem_oneCocycles T φ
    change (φ : singularCochain Y A 1) (SingularSimplex.ofPath _) +
        (φ : singularCochain Y A 1) (SingularSimplex.ofPath _) =
      (φ : singularCochain Y A 1) (SingularSimplex.ofPath _) +
        (φ : singularCochain Y A 1) (SingularSimplex.ofPath _)
    rw [← SingularCochain.map_ofPath_trans hφ, ← SingularCochain.map_ofPath_trans hφ]
    exact SingularCochain.map_ofPath_eq_of_homotopic hφ key

end AlgebraicTopology

namespace CGP.DecoratedCobordism

open AlgebraicTopology BordismB

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- **Mapping cylinders and isotopies which move the base points.**  Let `M` be a mapping
cylinder of `f` and `H` a smooth family of diffeomorphisms of the target surface with `H 0 = id`,
which fixes every marked point with the ray of its tangent vector, and with `H 1 ∘ f` carrying
base points to base points.  Then a degree shift of `M` is a mapping cylinder of `H 1 ∘ f`. -/
theorem IsMappingCylinder.exists_degreeShift_trans_isotopy
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (hM : M.IsMappingCylinder f)
    (H : ℝ → S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × S'.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (hfix : ∀ t, ∀ p ∈ S'.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ S'.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (hbase : ∀ i, H 1 (f (S.base i)) ∈ range S'.base) :
    ∃ φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (M.degreeShift φ).IsMappingCylinder (f.trans (H 1)) := by
  obtain ⟨ψ, ι, ι', hι, hι', K, hψ, hιc, hιv, hK0, hK1, hK, hcyl⟩ :=
    hM.exists_isotopy_projection H hH h0 hfix hray hbase
  -- the values of the class on the tracks of the base points
  let trk : ∀ z : ↥(M.graph.support)ᶜ, Path (ι z) (ι' z) := fun z =>
    { toFun := fun u => K (u, z)
      continuous_toFun := by fun_prop
      source' := hK0 z
      target' := hK1 z }
  classical
  let τ : ↥(M.graph.support)ᶜ → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun z =>
    if hz : z ∈ M.graph.basePoints then
      relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ (hι hz) (hι' hz)
        (trk z) S'.cohomologyClass
    else 0
  let d : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun i =>
    if h : ∃ z : ↥(M.graph.support)ᶜ, M.toBordismB.inEnd (S.base i) = z.1 then τ h.choose else 0
  let φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun j =>
    -d (S.componentIndex (f.symm (S'.base j)))
  refine ⟨φ, hcyl _ _ _ _ (relativeCohomology.eq_of_evalLoop_of_evalPath M.graph.basePoints _ _
    (fun x γ => ?_) fun x y hx hy γ => ?_)⟩
  · rw [map_add, evalLoop_shiftClass, add_zero, ← hιc, relativeCohomology.evalLoop_map,
      relativeCohomology.evalLoop_map]
    exact (relativeCohomology.evalLoop_eq_of_freeHomotopy _
      ⟨fun p : unitInterval × unitInterval => K (p.1, γ p.2), by fun_prop⟩
      (fun u => by
        show K (u, γ 0) = K (u, γ 1)
        rw [γ.source, γ.target]) _ _
      (fun s => (hK0 (γ s)).symm) (fun s => (hK1 (γ s)).symm) S'.cohomologyClass).symm
  · -- the projection of a base point of either end, and the track over it
    have key : ∀ z ∈ M.graph.basePoints,
        τ z - M.outFunction φ z = d (S.componentIndex (f.symm (ψ z.1).2)) := by
      rintro z (⟨w, ⟨i, rfl⟩, hwz⟩ | ⟨w, ⟨j, rfl⟩, hwz⟩)
      · rw [M.outFunction_inEnd φ hwz, sub_zero, ← hwz, hψ.apply_inEnd_eq]
        change τ z = d (S.componentIndex (f.symm (f (S.base i))))
        rw [f.symm_apply_apply, S.componentIndex_base]
        have hex : ∃ z : ↥(M.graph.support)ᶜ, M.toBordismB.inEnd (S.base i) = z.1 := ⟨z, hwz⟩
        simp only [d, dif_pos hex]
        exact congrArg τ (Subtype.ext (hwz.symm.trans hex.choose_spec))
      · have hz : z ∈ M.graph.basePoints := Or.inr ⟨_, ⟨j, rfl⟩, hwz⟩
        have hc : ∀ u, trk z u = ι z := fun u => Subtype.ext (by
          change (K (u, z) : S'.surface.carrier) = (ι z : S'.surface.carrier)
          rw [hK, hιv, ← hwz, hψ.apply_outEnd_eq]
          change H ((u : ℝ) * isotopyTime (1 : ℝ)) _ = _
          rw [isotopyTime_of_ge (by norm_num), mul_zero, h0])
        have hτ : τ z = 0 := by
          simp only [τ, dif_pos hz]
          refine (relativeCohomology.evalPath_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (hι hz) (hι' hz) (hι hz) (hι hz) (trk z) (Path.refl (ι z)) (fun u => hc u) _).trans ?_
          rw [relativeCohomology.evalPath_eq_evalLoop, relativeCohomology.evalLoop_refl]
        rw [hτ, M.outFunction_outEnd φ hwz, zero_sub, S'.componentIndex_base, ← hwz,
          hψ.apply_outEnd_eq]
        exact neg_neg _
    have hσ : S.componentIndex (f.symm (ψ x.1).2) = S.componentIndex (f.symm (ψ y.1).2) :=
      S.componentIndex_eq_of_joined ⟨γ.map (by fun_prop :
        Continuous fun z : ↥(M.graph.support)ᶜ => f.symm (ψ z.1).2)⟩
    have hτy : τ y = relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ (hι hy)
        (hι' hy) (trk y) S'.cohomologyClass := dif_pos hy
    have hτx : τ x = relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ (hι hx)
        (hι' hx) (trk x) S'.cohomologyClass := dif_pos hx
    have hk := (key x hx).trans ((congrArg d hσ).trans (key y hy).symm)
    have hsq := relativeCohomology.evalPath_add_evalPath_of_homotopy K hK0 hK1 γ (hι hx) (hι' hx)
      (hι hy) (hι' hy) (trk x) (trk y) (fun _ => rfl) (fun _ => rfl) S'.cohomologyClass
    rw [← hτy, ← hτx] at hsq
    rw [map_add, shiftClass, relativeCohomology.evalPath_coboundaryClass, ← hιc,
      relativeCohomology.evalPath_map,
      relativeCohomology.evalPath_map]
    linear_combination (norm := abel) -hsq - hk

end CGP.DecoratedCobordism
