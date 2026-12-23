/-
Four-chains and brane data along a path of almost complex structures.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Deformation
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Path.FourChains
import Canon.Lemmas.Manifold.TransverseCarry

/-!
# Brane data along a path of almost complex structures

Let `J t` be almost complex structures for which a closed threefold is Lagrangian for forms that
tame them, and let `v` be a field without zeros on the threefold.  The field `J v` is nowhere
tangent to the threefold, so it is carried along by an isotopy that fixes the threefold.  The
isotopy carries four-chains, and with them brane data, along the path.

## Main results

* `BareCurves.exists_isotopy_of_path`: the isotopy.
* `BareCurves.exists_isFourChain`: four-chains move with the structure.
* `BareCurves.exists_isDeformation`: brane data move with the structure.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t) {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  (hσ : ∀ t, (σ t).IsTamed (J t)) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
  (hc : IsClosed (range i)) {v : ∀ m : M, TangentSpace (𝓡 3) m}

include hJ hσ hi hc

/-- **An isotopy for a path of almost complex structures**: it fixes a Lagrangian threefold and
carries the turned fields into each other. -/
theorem exists_isotopy_of_path (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m =>
      (⟨m, v m⟩ : TangentBundle (𝓡 3) M)) (hv0 : ∀ m, v m ≠ 0) (t₀ : ℝ) :
    ∃ ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X, ψ t₀ = Diffeomorph.refl _ _ _ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × X => ψ q.1 q.2) ∧
      IsProperMap (fun q : ℝ × X => (q.1, ψ q.1 q.2)) ∧ (∀ t m, ψ t (i m) = i m) ∧
      ∀ t m, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) (i m) (turnedField (E := E) (J t₀) i v m) : E) =
        turnedField (J t) i v m := by
  have : LocallyCompactSpace X := locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hi0 := (hi t₀).1
  obtain ⟨V, hV, hVi⟩ := exists_contMDiff_extension hc hi0.exists_localRetraction
    (v := fun m => mfderiv (𝓡 3) 𝓘(ℝ, E) i m (v m))
    (contMDiffOn_univ.1 (contMDiffOn_mfderiv_along isOpen_univ hi0.contMDiff.contMDiffOn
      hv.contMDiffOn))
  let U : ℝ × X → E := fun q => J q.1 q.2 (V q.2)
  have hUi : ∀ t m, U (t, i m) = turnedField (J t) i v m := fun t m =>
    congrArg (J t (i m)) (hVi m)
  have hU : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, U q⟩ : TangentBundle 𝓘(ℝ, E) X) := fun q => by
    obtain ⟨O, hO, -, hJO⟩ := hJ q.1
    exact (hJO.contMDiffAt (prod_mem_nhds hO Filter.univ_mem)).clm_bundle_apply
      ((hV.comp contMDiff_snd) q)
  have hUn : ∀ t m w, (mfderiv (𝓡 3) 𝓘(ℝ, E) i m w : E) ≠ U (t, i m) := fun t m w => by
    rw [hUi]
    exact mfderiv_ne_turnedField (hσ t) (hi t) hv0 m w
  obtain ⟨ψ, h0, hψ, hp, hψi, h, -⟩ := exists_isotopy_carrying hi0 hc hU hUn t₀
  exact ⟨ψ, h0, hψ, hp, hψi, fun t m => by simpa only [hUi] using h t m⟩

/-- **Four-chains move with the almost complex structure.** -/
theorem exists_isFourChain {t₀ : ℝ} {o : Orientation (𝓡 3) M} (C : FourChain (J t₀) i o v) :
    ∃ f : ℝ → C.carrier → X, f t₀ = C.toFun ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞ (fun q : ℝ × C.carrier => f q.1 q.2) ∧
      IsProperMap (fun q : ℝ × C.carrier => (q.1, f q.1 q.2)) ∧
      ∀ t, IsFourChain (J t) i o v C.orientation (f t) C.edge := by
  have hC := C.isFourChain
  obtain ⟨ψ, h0, hψ, hp, hψi, h⟩ :=
    exists_isotopy_of_path hJ hσ hi hc hC.contMDiff_field hC.field_ne_zero t₀
  refine ⟨fun t => ψ t ∘ C.toFun, ?_, hψ.comp (contMDiff_fst.prodMk (hC.contMDiff.comp
    contMDiff_snd)), hp.comp ((Homeomorph.refl ℝ).isProperMap.prodMap hC.isProperMap), fun t =>
      hC.diffeomorph_comp (by
        obtain ⟨O, hO, h, -⟩ := hJ t
        exact h t (mem_of_mem_nhds hO)) (hσ t) (hi t) (ψ t) (hψi t) fun m => ⟨1, one_pos, 0, ?_⟩⟩
  · change ψ t₀ ∘ C.toFun = C.toFun
    rw [h0]
    rfl
  · rw [one_smul]
    refine Eq.trans (b := (turnedField (J t) i v m : E)) (h t m) ?_
    exact (add_zero _).symm.trans (congrArg (_ + ·) (map_zero _).symm)

/-- **Brane data move with the almost complex structure**, with the same field. -/
theorem exists_isDeformation [ConnectedSpace M] {o : Orientation (𝓡 3) M}
    {p₀ : OrientedFrameBundle o} {𝔰 : SpinStructureB o p₀} {t₀ : ℝ} (B₀ : Brane (J t₀) i 𝔰) :
    ∃ B : ∀ s, Brane (J s) i 𝔰, B t₀ = B₀ ∧ IsDeformation B ∧
      ∀ s m, (B s).field m = B₀.field m := by
  obtain ⟨f, hf0, hf, hp, hC⟩ := exists_isFourChain hJ hσ hi hc B₀.chain
  let C : ∀ s, FourChain (J s) i o B₀.field := fun s =>
    { hC s with
      carrier := B₀.chain.carrier
      orientation := B₀.chain.orientation
      toFun := f s
      edge := B₀.chain.edge }
  have hC0 : ∀ g (hg : IsFourChain (J t₀) i o B₀.field B₀.chain.orientation g B₀.chain.edge),
      g = B₀.chain.toFun → ({ hg, B₀.chain with toFun := g } :
        FourChain (J t₀) i o B₀.field) = B₀.chain := by
    rintro _ _ rfl
    rfl
  exact ⟨fun s =>
    { field := B₀.field
      chain := C s }, congrArg (fun C : FourChain (J t₀) i o B₀.field =>
        ({ B₀ with chain := C } : Brane (J t₀) i 𝔰)) (hC0 _ (hC t₀) hf0),
    ⟨fun q => (hJ q.1).elim fun _ h => h.2.2.contMDiffAt (prod_mem_nhds h.1 Filter.univ_mem),
      B₀.chain.isFourChain.contMDiff_field.comp contMDiff_snd, fun s => Diffeomorph.refl _ _ _,
      fun s => Orientation.preserves_diffeomorph_refl _, hf, hp⟩, fun _ _ => rfl⟩

end BareCurves
