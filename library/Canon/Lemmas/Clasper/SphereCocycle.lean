/-
Surgery along solid tori of the model space carried into the 3-sphere: a cocycle which kills the
parallels and not a loop makes the result not simply connected.
-/
import Canon.Lemmas.Clasper.SphereEdge
import Canon.Lemmas.Clasper.TorusY.SurgeryGroup
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Manifold3.SurgeryFactor

/-!
# Cocycles in the model space and surgery in the sphere

The model space `ℝ × ℂ` is the 3-sphere without one point (`Clasper.modelToSphere`).  For a link
in the model space a cocycle on the paths in its complement gives a homomorphism of the group of
the link in the sphere, so by
`Manifold3.IsOrientedDehnSurgery.exists_continuousMap_complementOf_factor`
a cocycle which is trivial on the framing parallels and not on some closed curve shows that the
surgered manifold is not simply connected.

## Main results

* `Clasper.range_modelToSphere`: the image of the model space in the sphere.
* `Clasper.isPathConnected_compl_of_modelToSphere`: a closed set of the sphere that misses the
  pole keeps a path connected complement when it is read in space.
* `Clasper.not_simplyConnectedSpace_of_isCocycleOn`: the conclusion.
-/

open Set Metric FundamentalGroup Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper

/-- The end of the inverse stereographic projection which the model space misses. -/
theorem range_modelToSphere :
    range modelToSphere = {Knot.spherePole}ᶜ := by
  rw [← Knot.range_stereoInv_eq_compl_pole]
  exact modelToEuclidean.surjective.range_comp Knot.stereoInv

/-- **Path connectedness.**  If a closed set of the 3-sphere misses the pole and has path
connected complement, its preimage in the model space has path connected complement. -/
theorem isPathConnected_compl_of_modelToSphere {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : IsClosed A) (hpole : Knot.spherePole ∉ A) (hAc : IsPathConnected Aᶜ) :
    IsPathConnected (modelToSphere ⁻¹' A)ᶜ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  set j : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => -Knot.stereoInv y with hjdef
  have hj : IsOpenEmbedding j :=
    (Homeomorph.neg _).isOpenEmbedding.comp Knot.isOpenEmbedding_stereoInv
  have h0 : j 0 = Knot.spherePole := by
    apply Subtype.ext
    rw [hjdef, coe_neg_sphere, Knot.stereoInv_zero]
    ext i
    fin_cases i <;> simp [Knot.spherePole]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hA.isOpen_compl.preimage hj.continuous).mem_nhds (show j 0 ∈ Aᶜ by rwa [h0]))
  have : PathConnectedSpace ↥Aᶜ := isPathConnected_iff_pathConnectedSpace.1 hAc
  set N : ↥Aᶜ := ⟨j 0, by rwa [h0]⟩ with hN
  set V : Set ↥Aᶜ := Subtype.val ⁻¹' (j '' ball 0 r) with hV
  have hVo : IsOpen V := (hj.isOpenMap _ isOpen_ball).preimage continuous_subtype_val
  have hUV : ({N}ᶜ : Set ↥Aᶜ) ∪ V = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases eq_or_ne y N with rfl | hy
    · exact Or.inr ⟨0, mem_ball_self hr, rfl⟩
    · exact Or.inl hy
  have himg : Subtype.val '' (({N}ᶜ : Set ↥Aᶜ) ∩ V) = j '' (ball 0 r \ {0}) := by
    ext q
    constructor
    · rintro ⟨y, ⟨hyN, z, hz, hzy⟩, rfl⟩
      refine ⟨z, ⟨hz, fun h => hyN (Subtype.ext ?_)⟩, hzy⟩
      rw [← hzy, show z = 0 from h]
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨⟨j z, hball hz⟩, ⟨fun h => hz0 (hj.injective (congrArg Subtype.val h)), z, hz, rfl⟩,
        rfl⟩
  have hW : IsPathConnected (({N}ᶜ : Set ↥Aᶜ) ∩ V) := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, himg]
    exact (Metric.isSimplyConnected_ball_diff_singleton hr).isPathConnected.image hj.continuous
  have hU := isPathConnected_of_isOpen_union_of_inter isClosed_singleton.isOpen_compl hVo hUV hW
  rw [isEmbedding_modelToSphere.isInducing.isPathConnected_iff]
  have he : modelToSphere '' (modelToSphere ⁻¹' A)ᶜ = Subtype.val '' ({N}ᶜ : Set ↥Aᶜ) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨modelToSphere p, hp⟩, fun h => ?_, rfl⟩
      have h1 : modelToSphere p ∈ range modelToSphere := mem_range_self p
      rw [range_modelToSphere] at h1
      exact h1 ((congrArg Subtype.val h).trans h0)
    · rintro ⟨⟨q, hq⟩, hqN, rfl⟩
      have h1 : q ∈ range modelToSphere := by
        rw [range_modelToSphere]
        exact fun h => hqN (Subtype.ext ((show q = Knot.spherePole from h).trans h0.symm))
      obtain ⟨p, rfl⟩ := h1
      exact ⟨p, hq, rfl⟩
  rw [he, ← Topology.IsInducing.subtypeVal.isPathConnected_iff]
  exact hU

variable {c : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c}
  {T : Knot.Tube L}

/-- **A cocycle detects a surgery.**  Let `T` be a tube in the sphere which on the closed unit
discs is the image of the standard solid tori placed by maps `τ j` in the model space, and let
`Φ` be a cocycle on the complement `E` of their cores which is trivial on the parallels and not on
a closed curve `m`.  Then no manifold obtained from the sphere by surgery along `T`, framed by
the parallels, is simply connected. -/
theorem not_simplyConnectedSpace_of_isCocycleOn (τ : Fin c → ℝ × ℂ → ℝ × ℂ)
    (hT : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = modelToSphere (τ j (stdTube (t, w))))
    {E : Set (ℝ × ℂ)} (hE : ∀ p, p ∈ E ↔ ∀ j t, τ j (stdTube (t, 0)) ≠ p)
    {G : Type*} [Group G] {Φ : ∀ a b : ℝ × ℂ, Path a b → G} (hΦ : VanKampen.IsCocycleOn E Φ)
    (hpar : ∀ j, (∀ s, τ j (stdTube (s, 1)) ∈ E) →
      VanKampen.segOn Φ (fun s => τ j (stdTube (s, 1))) 0 (2 * π) = 1)
    {m : ℝ → ℝ × ℂ} (hmc : Continuous m) (hloop : m 0 = m 1) (hmE : ∀ s, m s ∈ E)
    (hval : VanKampen.segOn Φ m 0 1 ≠ 1)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oN) : ¬ SimplyConnectedSpace N := by
  intro hN
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨ε, -, -, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  -- the cores
  set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {q | q ∉ L.complementOf Finset.univ} with hA
  have hL : ∀ j t, L j t = modelToSphere (τ j (stdTube (t, 0))) := fun j t => by
    rw [← T.core j t, hT j t 0 (by simp)]
  have hmemA : ∀ q, q ∈ A ↔ ∃ p, modelToSphere p = q ∧ p ∉ E := by
    intro q
    rw [hA, mem_ofPred_eq, Knot.Link.mem_complementOf]
    simp only [hE, not_forall, not_ne_iff]
    constructor
    · rintro ⟨j, -, t, rfl⟩
      exact ⟨_, (hL j t).symm, j, t, rfl⟩
    · rintro ⟨_, rfl, j, t, rfl⟩
      exact ⟨j, Finset.mem_univ _, t, hL j t⟩
  have hpreA : ∀ p, modelToSphere p ∈ A ↔ p ∈ Eᶜ := by
    intro p
    rw [hmemA, mem_compl_iff]
    exact ⟨fun ⟨q, hq, hx⟩ => injective_modelToSphere hq ▸ hx, fun hx => ⟨p, rfl, hx⟩⟩
  have hpole : Knot.spherePole ∉ A := by
    rw [hmemA]
    rintro ⟨p, hp, -⟩
    have h : modelToSphere p ∈ range modelToSphere := mem_range_self p
    rw [range_modelToSphere, hp] at h
    exact h rfl
  have hAclosed : IsClosed A := (L.complementOf Finset.univ).isOpen.isClosed_compl
  have hAc : Aᶜ = (L.complementOf Finset.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    compl_compl _
  have hpc : IsPathConnected Aᶜ := by
    rw [hAc]
    exact T.isPathConnected_complementOf Finset.univ
  have : PathConnectedSpace ↥Aᶜ := isPathConnected_iff_pathConnectedSpace.1 hpc
  have hpre : (modelToSphere ⁻¹' A)ᶜ = E := by
    ext p
    rw [mem_compl_iff, mem_preimage, hpreA, mem_compl_iff, not_not]
  have hEc : IsPathConnected E := hpre ▸ isPathConnected_compl_of_modelToSphere hAclosed hpole hpc
  have : PathConnectedSpace ↥(Eᶜᶜ) := isPathConnected_iff_pathConnectedSpace.1
      (by rwa [compl_compl])
  -- the two complements
  let ι : C(↥(Eᶜᶜ), ↥Aᶜ) := ⟨fun p => ⟨modelToSphere p, fun h => p.2 ((hpreA p).1 h)⟩,
    (contMDiff_modelToSphere.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let Θ : L.complementOf Finset.univ ≃ₜ ↥Aᶜ := Homeomorph.setCongr hAc.symm
  -- the homomorphism of the model, which does not kill the loop
  set x₀ : ↥(Eᶜᶜ) := ⟨m 0, fun h => h (hmE 0)⟩
  let l : Path x₀ x₀ :=
    { toFun := fun s => ⟨m s, fun h => h (hmE s)⟩
      continuous_toFun := (hmc.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext hloop.symm }
  have hΦ' : VanKampen.IsCocycleOn (Eᶜᶜ) Φ := by rwa [compl_compl]
  obtain ⟨φ, hφ, hkill⟩ := hΦ'.exists_monoidHom_killsLoop x₀
  have hφl : φ (fromPath (Path.Homotopic.Quotient.mk l)) ≠ 1 := by
    rwa [hφ, Ne, inv_eq_one,
      ← VanKampen.segOn_zero_one_eq Φ (F := m) (l.map continuous_subtype_val) fun s => rfl]
  -- carried to the sphere
  have hj : IsOpenEmbedding fun y : EuclideanSpace ℝ (Fin 3) => -Knot.stereoInv y :=
    (Homeomorph.neg _).isOpenEmbedding.comp Knot.isOpenEmbedding_stereoInv
  have hj0 : -Knot.stereoInv (0 : EuclideanSpace ℝ (Fin 3)) = Knot.spherePole := by
    apply Subtype.ext
    rw [coe_neg_sphere, Knot.stereoInv_zero]
    ext i
    fin_cases i <;> simp [Knot.spherePole]
  have hbij := FundamentalGroup.map_bijective_of_range_eq_compl_singleton isEmbedding_modelToSphere
    hj (by rw [range_modelToSphere, hj0]) hAclosed (by rw [hj0]; exact hpole) hpreA ι
    (fun _ => rfl) x₀
  let e := MulEquiv.ofBijective _ hbij
  set φA : FundamentalGroup ↥Aᶜ (ι x₀) →* G := φ.comp e.symm.toMonoidHom
    with hφA
  have hcomp : φA.comp (FundamentalGroup.map ι x₀) = φ :=
    MonoidHom.ext fun g => congrArg φ (e.symm_apply_apply g)
  let y₀ : L.complementOf Finset.univ := Θ.symm (ι x₀)
  let φL : FundamentalGroup (L.complementOf Finset.univ) y₀ →* G :=
    φA.comp (FundamentalGroup.map (Θ : C(L.complementOf Finset.univ, ↥Aᶜ)) y₀)
  -- the parallels are killed
  have hpar' : ∀ (i : Fin c) (γ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i ((z : ℂ).arg, 1)) →
        KillsLoop φL γ := by
    intro i γ hγ
    have hγF : ∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        modelToSphere (τ i (stdTube ((z : ℂ).arg, 1))) := fun z => by
      rw [hγ z, hT i _ _ (by simp)]
    have hmem : ∀ z : Circle, τ i (stdTube ((z : ℂ).arg, 1)) ∈ Eᶜᶜ := fun z h => by
      have h1 := (hpreA _).2 h
      rw [← hγF z] at h1
      exact h1 (γ z).2
    let γ' : C(Circle, ↥(Eᶜᶜ)) := ⟨fun z => ⟨_, hmem z⟩, by
      refine Continuous.subtype_mk (isEmbedding_modelToSphere.isInducing.continuous_iff.2 ?_) _
      refine (continuous_subtype_val.comp γ.continuous).congr fun z => hγF z⟩
    have hk : KillsLoop φ γ' := by
      refine hkill γ' 0 ?_
      rw [zero_add]
      have hF : (fun s : ℝ => ((γ' (Circle.exp s) : ↥(Eᶜᶜ)) : ℝ × ℂ)) =
          fun s => τ i (stdTube (s, 1)) := funext fun s => by
        show τ i (stdTube (((Circle.exp s : Circle) : ℂ).arg, 1)) = _
        rw [TorusY.stdTube_arg_exp]
      rw [hF]
      refine hpar i fun s => ?_
      have h := hmem (Circle.exp s)
      rw [TorusY.stdTube_arg_exp, compl_compl] at h
      exact h
    have hk' : KillsLoop φA (ι.comp γ') := KillsLoop.of_comp_map ι (by rw [hcomp]; exact hk)
    have heq : (Θ : C(L.complementOf Finset.univ, ↥Aᶜ)).comp γ = ι.comp γ' :=
      ContinuousMap.ext fun z => Subtype.ext (hγF z)
    refine KillsLoop.comp_map (Θ : C(L.complementOf Finset.univ, ↥Aᶜ)) ?_
    rw [heq]
    exact hk'
  obtain ⟨ψ, hψ⟩ := hεf y₀ φL hpar'
  -- the loop survives
  obtain ⟨g, hg⟩ := (map_homeomorph_bijective Θ y₀).2
    (FundamentalGroup.map ι x₀ (fromPath (Path.Homotopic.Quotient.mk l)))
  have h1 : φL g = φ (fromPath (Path.Homotopic.Quotient.mk l)) := by
    show φA (FundamentalGroup.map (Θ : C(L.complementOf Finset.univ, ↥Aᶜ)) y₀ g) = _
    rw [hg, ← MonoidHom.comp_apply, hcomp]
  have h2 : FundamentalGroup.map ε y₀ g = 1 := Subsingleton.elim _ _
  rw [← hψ, MonoidHom.comp_apply, h2, map_one] at h1
  exact hφl h1.symm

end Clasper
