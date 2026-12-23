import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs

/-!
# Framed loops read in a second surgery

Framed loops of space whose images in a surgery avoid the new cores and the point at infinity of
a second one are carried to framed loops of space that have the same images there.

## Main results

* `Canon.SpinModular.exists_carried_loops`
* `Canon.SpinModular.isFrameCurve_iff_of_carried`
-/

noncomputable section

open Function Set Topology
open scoped Manifold ContDiff

namespace Canon.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}
  {F' : SpatialFramedLink} {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M}
  {σ' : Fin F'.numComponents → ℝ × ℂ → M}

/-- **Framed loops carried from one gluing to another.** -/
theorem exists_carried_loops (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (g' : F'.toLink.IsSurgeryGluing o τ' ψ' σ') (K : SpatialFramedLink)
    (hK : ∀ i t, K.curve i t ∉ F.toLink.image)
    (hcore : ∀ i t j s, σ' j (s, 0) ≠ ψ (toSphereThree (K.curve i t)))
    (hpole : ∀ i t, ψ' SphereThree.northPole ≠ ψ (toSphereThree (K.curve i t))) :
    ∃ (K' : SpatialFramedLink) (_ : K'.IsApart F')
      (e : Fin K.numComponents ≃ Fin K'.numComponents),
      ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
            ⟨K'.curve (e i) t, deriv (K'.curve (e i)) t⟩ =
          tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, deriv (K.curve i) t⟩ ∧
        tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
            ⟨K'.curve (e i) t, K'.framing (e i) t⟩ =
          tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, K.framing i t⟩ := by
  obtain ⟨φ, -, hφ⟩ := g'.exists_exteriorInverse
  set f : E3 → M := ψ ∘ toSphereThree with hf
  set f' : E3 → M := ψ' ∘ toSphereThree with hf'
  set W : Set M := (tubeCores σ')ᶜ ∩ {ψ' SphereThree.northPole}ᶜ with hWdef
  have hW : IsOpen W :=
    g'.isSurgeryExchange.target_tubes.isOpen_compl_tubeCores.inter isOpen_compl_singleton
  have hfd : ∀ x ∉ F.toLink.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp (K := 𝓡 3) (P := M)
      (g.exterior_localDiffeomorph _ fun h => hx (toSphereThree_injective.mem_set_image.1 h))
  set U : Set E3 := F.toLink.imageᶜ ∩ f ⁻¹' W with hUdef
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (fun x hx => (hfd x hx).contMDiffAt.continuousAt
      |>.continuousWithinAt) F.toLink.isCompact_image.isClosed.isOpen_compl hW
  have hKU : ∀ i t, K.curve i t ∈ U := fun i t => ⟨hK i t, fun hm => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    exact hcore i t j s hs, fun hm => hpole i t hm.symm⟩
  have hne : ∀ y ∈ W, φ y ≠ SphereThree.northPole := fun y hy e => hy.2 (by
    rw [← (hφ y hy.1).2.1, e]
    rfl)
  set h : E3 → E3 := fun x => ofSphereThree (φ (f x)) with hh
  have hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x := fun x hx =>
    ((hfd x hx.1).comp (K := 𝓡 3) (P := SphereThree) (hφ _ hx.2.1).2.2.1).comp (K := 𝓡 3)
      (P := E3) (isLocalDiffeomorphAt_ofSphereThree (hne _ hx.2)).1
  have hback : ∀ x ∈ U, f' (h x) = f x := fun x hx => by
    show ψ' (toSphereThree (ofSphereThree (φ (f x)))) = f x
    rw [toSphereThree_ofSphereThree (hne _ hx.2)]
    exact (hφ _ hx.2.1).2.1
  have hinj : InjOn h U := fun x hx y hy e => by
    have e' : f x = f y := by rw [← hback x hx, ← hback y hy, e]
    exact toSphereThree_injective (g.exterior_injective
      (fun m => hx.1 (toSphereThree_injective.mem_set_image.1 m))
      (fun m => hy.1 (toSphereThree_injective.mem_set_image.1 m)) e')
  have hoff : ∀ x ∈ U, h x ∉ F'.toLink.image := fun x hx hm =>
    (hφ _ hx.2.1).1 ⟨_, hm, toSphereThree_ofSphereThree (hne _ hx.2)⟩
  have hh' : ∀ x ∈ U, HasFDerivAt h (fderiv ℝ h x) x := fun x hx =>
    (mdifferentiableAt_iff_differentiableAt.1 ((hd x hx).mdifferentiableAt (by simp))).hasFDerivAt
  have hbij : ∀ x ∈ U, Injective (fderiv ℝ h x) := fun x hx => by
    have hb := bijective_differential (hd x hx) (by simp)
    rw [differential, mfderiv_eq_fderiv] at hb
    exact hb.1
  have hs : ContDiffOn ℝ ∞ h U := fun x hx =>
    (contMDiffAt_iff_contDiffAt.1 (hd x hx).contMDiffAt).contDiffWithinAt
  have hder : ∀ i t, deriv (h ∘ K.curve i) t = fderiv ℝ h (K.curve i t) (deriv (K.curve i) t) :=
    fun i t => ((hh' _ (hKU i t)).comp_hasDerivAt t
      ((K.smooth i).differentiable (by simp) t).hasDerivAt).deriv
  let K' : SpatialFramedLink :=
    { numComponents := K.numComponents
      curve := fun i => h ∘ K.curve i
      smooth := fun i => hs.comp_contDiff (K.smooth i) (hKU i)
      periodic := fun i t => congrArg h (K.periodic i t)
      deriv_ne_zero := fun i t e => K.deriv_ne_zero i t (hbij _ (hKU i t)
        ((hder i t).symm.trans (e.trans (map_zero _).symm)))
      eq_imp := fun i j s t e => K.eq_imp i j s t (hinj (hKU i s) (hKU j t) e)
      framing := fun i t => fderiv ℝ h (K.curve i t) (K.framing i t)
      isFraming := fun i =>
        { smooth := ((hs.fderiv_of_isOpen hU (by simp)).comp_contDiff (K.smooth i)
            (hKU i)).clm_apply (K.isFraming i).smooth
          periodic := fun t => by simp only [K.periodic i t, (K.isFraming i).periodic t]
          ne_smul_deriv := fun t c e => (K.isFraming i).ne_smul_deriv t c
            (hbij _ (hKU i t) (e.trans (by rw [hder, map_smul]))) } }
  have key : ∀ x ∈ U, ∀ w : E3, tangentMap (𝓡 3) (𝓡 3) f' ⟨h x, fderiv ℝ h x w⟩ =
      tangentMap (𝓡 3) (𝓡 3) f ⟨x, w⟩ := fun x hx w => by
    have hev : f =ᶠ[𝓝 x] f' ∘ h := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hback y hy).symm
    have hf'd : MDifferentiableAt (𝓡 3) (𝓡 3) f' (h x) :=
      ((g'.exterior_localDiffeomorph _ fun m => hoff x hx
        (toSphereThree_injective.mem_set_image.1 m)).mdifferentiableAt (by simp)).comp _
          ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).mdifferentiableAt (by simp))
    have hcomp := mfderiv_comp x hf'd (hh' x hx).differentiableAt.mdifferentiableAt
    rw [← hev.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
    exact Bundle.TotalSpace.ext (hback x hx) (heq_of_eq (DFunLike.congr_fun hcomp w).symm)
  refine ⟨K', fun i j s t e => hoff _ (hKU i s) (mem_iUnion.2 ⟨j, t, e.symm⟩), Equiv.refl _,
    fun i t => ⟨?_, key _ (hKU i t) _⟩⟩
  show tangentMap (𝓡 3) (𝓡 3) f' ⟨h (K.curve i t), deriv (h ∘ K.curve i) t⟩ = _
  exact (congrArg (fun w => tangentMap (𝓡 3) (𝓡 3) f'
    ⟨h (K.curve i t), w⟩) (hder i t)).trans (key _ (hKU i t) _)

omit [T2Space M] in
/-- Carried loops have the same curves of frames. -/
theorem isFrameCurve_iff_of_carried {K K' : SpatialFramedLink} {i : Fin K.numComponents}
    {i' : Fin K'.numComponents}
    (h : ∀ t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
          ⟨K'.curve i' t, deriv (K'.curve i') t⟩ =
        tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, deriv (K.curve i) t⟩ ∧
      tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) ⟨K'.curve i' t, K'.framing i' t⟩ =
        tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, K.framing i t⟩)
    (γ : C(Circle, PositiveFrames o 3)) :
    K'.IsFrameCurve (ψ' ∘ toSphereThree) i' γ ↔ K.IsFrameCurve (ψ ∘ toSphereThree) i γ :=
  forall_congr' fun t => by rw [(h t).1, (h t).2]

end Canon.SpinModular

end
