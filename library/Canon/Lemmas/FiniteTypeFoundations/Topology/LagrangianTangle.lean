/-
Lagrangian cobordisms and bottom-top tangles in homology cubes.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceLoops
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.AttachHandles
import Canon.Lemmas.FiniteTypeFoundations.Topology.HomologyBallCriterion
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleFill

/-!
# The tangle of a Lagrangian cobordism

A Lagrangian cobordism is presented by a bottom-top tangle in a homology cube, and the linking
matrix of such a tangle vanishes between top components.

Route: the cube has no first homology as the bottom surface extends over the handlebody and the
top one adds only meridians; the other degrees follow from the criterion for homology balls.

## Main results

* `FiniteTypeFoundations.Cobordism.IsLagrangian.exists_presents_isHomologyCube`
* `FiniteTypeFoundations.Cobordism.IsLagrangian.linkingMatrix_inl_inl`
-/

open Set Topology TopManifold CategoryTheory AlgebraicTopology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

open Windings

/-- The model surface is path connected. -/
theorem isPathConnected_modelSurface (g f : ℕ) : IsPathConnected (modelSurface g f) := by
  have col : ∀ (a b : ℝ), max |a| |b| = 1 → ∀ s : I, (!₂[a, b, 2 * (s : ℝ) - 1] : Space) ∈ sideFaces :=
    fun a b h s => ⟨by simpa using h, by
      show |2 * (s : ℝ) - 1| ≤ 1
      rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2]⟩
  have hcol : ∀ (a b : ℝ), max |a| |b| = 1 → ∀ z ∈ Icc (-1 : ℝ) 1,
      JoinedIn (modelSurface g f) !₂[a, b, z] !₂[a, b, 1] := fun a b h z hz => by
    let s₀ : I := ⟨(z + 1) / 2, by linarith [hz.1], by linarith [hz.2]⟩
    have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
    have h' := (isPathConnected_range (X := I) (f := fun s : I => (!₂[a, b, 2 * (s : ℝ) - 1] :
      Space)) (by fun_prop)).joinedIn _ ⟨s₀, rfl⟩ _ ⟨1, rfl⟩
    have e₀ : 2 * ((s₀ : I) : ℝ) - 1 = z := by simp [s₀]; ring
    have e₁ : 2 * ((1 : I) : ℝ) - 1 = 1 := by norm_num
    simp only [e₀, e₁] at h'
    exact h'.mono (range_subset_iff.2 fun s => Or.inl (Or.inr (col a b h s)))
  let p₀ : Space := surfaceBasepoint g + vertical
  have htop : ∀ q ∈ standardSurface g, JoinedIn (modelSurface g f) (q + vertical) p₀ := fun q hq => by
    have := ((isPathConnected_standardSurface g).image (f := (· + vertical))
      (continuous_id.add continuous_const)).joinedIn _ ⟨q, hq, rfl⟩ _ ⟨_, (surfaceBasepoint g).2, rfl⟩
    exact this.mono fun _ hx => Or.inl (Or.inl hx)
  have hside : ∀ a b z, max |a| |b| = 1 → z ∈ Icc (-1 : ℝ) 1 →
      JoinedIn (modelSurface g f) !₂[a, b, z] p₀ := fun a b z h hz => by
    have hm : (!₂[a, b, 0] : Space) ∈ standardSurface g :=
      edge_mem_standardSurface (le_of_max_le_left h.le) (le_of_max_le_right h.le) rfl
        ((max_choice |a| |b|).imp (fun e => e.symm.trans h) fun e => e.symm.trans h)
    have e : (!₂[a, b, 0] : Space) + vertical = !₂[a, b, 1] := by
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [vertical]
    exact (hcol a b h z hz).trans (e ▸ htop _ hm)
  refine ⟨p₀, Or.inl (Or.inl ⟨_, (surfaceBasepoint g).2, rfl⟩), fun {x} hx => JoinedIn.symm ?_⟩
  rcases hx with (⟨q, hq, rfl⟩ | hx) | ⟨q, hq, rfl⟩
  · exact htop q hq
  · have e : x = !₂[x 0, x 1, x 2] := PiLp.ext fun k => by fin_cases k <;> rfl
    rw [e]
    exact hside _ _ _ hx.1 (abs_le.1 hx.2)
  · have hbot := (((isPathConnected_standardSurface f).image (f := (· - vertical))
      (continuous_id.sub continuous_const)).joinedIn _ ⟨q, hq, rfl⟩ _
        ⟨_, (surfaceBasepoint f).2, rfl⟩).mono (V := modelSurface g f) fun _ hy => Or.inr hy
    have e : ((surfaceBasepoint f : Space) - vertical) = !₂[0, -1, -1] := by
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [surfaceBasepoint, vertical]
    simp only [e] at hbot
    exact hbot.trans (hside 0 (-1) (-1) (by norm_num) ⟨le_rfl, by norm_num⟩)

/-- The loop `αᵢ` dies in the handlebody. -/
theorem loopClassInt_alphaLoop_mem {n : ℕ} (i : Fin n) :
    loopClassInt (alphaLoop i) ∈ surfaceLagrangian n :=
  Windings.mem_surfaceLagrangian_iff.2 fun k => along_alphaLoop k i

/-- With the loops `βᵢ` the Lagrangian spans the first homology of the surface. -/
theorem add_sum_betaLoop_mem {n : ℕ} (x : firstHomology (standardSurface n)) :
    x + ∑ i, Windings.winding (Windings.alongMap i) x • loopClassInt (betaLoop i) ∈
      surfaceLagrangian n :=
  Windings.mem_surfaceLagrangian_iff.2 fun i => by simp [along_betaLoop]

namespace BottomTopTangle

variable {g f : ℕ} {T : BottomTopTangle g f} {M : Cobordism g f}

/-- The classes of the bottom Lagrangian die in the cobordism of a presenting tangle and link no
top component. -/
theorem exists_map_lagrangian (J : M.carrier ≃ₜ T.exterior)
    (hflat : ∀ (q : standardSurface f) (q' : standardSurface 0),
      (q' : Space) = q → (J (M.bottom q) : T.carrier) = T.bottom q')
    (htube : ∀ (i : Fin f) (t : I) (θ : ℝ) (q : standardSurface f),
      (q : Space) = handleTubePoint i t θ → (J (M.bottom q) : T.carrier) =
        T.tube (.inr i) (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num)))
    (c : firstHomology (standardSurface f)) (hc : c ∈ surfaceLagrangian f) :
    firstHomologyMap T.exteriorIncl (firstHomologyMap J (firstHomologyMap M.bottom c)) = 0 ∧
      ∀ (i : Fin g) (κ : C(T.exterior, ↥(T.core (.inl i))ᶜ)), (∀ x, (κ x : T.carrier) = x) →
        firstHomologyMap κ (firstHomologyMap J (firstHomologyMap M.bottom c)) = 0 := by
  obtain ⟨G, hG, havoid⟩ := T.exists_bottom_extension
    (j := T.exteriorIncl.comp (J : C(M.carrier, T.exterior))) hflat htube
  have hc0 : integralH1.map (handlebodyInclusion f) c = 0 := hc
  have chain : ∀ {Z : Type} [TopologicalSpace Z] (u : C(T.exterior, Z))
      (G' : C(standardHandlebody f, Z)),
      G'.comp (handlebodyInclusion f) = (u.comp (J : C(M.carrier, T.exterior))).comp M.bottom →
      firstHomologyMap u (firstHomologyMap J (firstHomologyMap M.bottom c)) = 0 := by
    intro Z _ u G' h
    have e1 := integralH1.map_comp_apply (u.comp (J : C(M.carrier, T.exterior))) M.bottom c
    have e2 := integralH1.map_comp_apply u (J : C(M.carrier, T.exterior))
      (integralH1.map M.bottom c)
    have e3 := integralH1.map_comp_apply G' (handlebodyInclusion f) c
    exact e2.symm.trans (e1.symm.trans ((congrArg (fun k => integralH1.map k c) h.symm).trans
      (e3.trans ((congrArg _ hc0).trans (map_zero _)))))
  refine ⟨chain _ G hG, fun i κ hκ => chain κ ⟨fun x => ⟨G x, havoid x i⟩, by fun_prop⟩ ?_⟩
  exact ContinuousMap.ext fun q => Subtype.ext
    ((ContinuousMap.congr_fun hG q).trans (hκ _).symm)

/-- **The cobordism of a tangle presenting a Lagrangian cobordism has no first homology.** -/
theorem Presents.subsingleton_firstHomology (h : T.Presents M) (hM : M.IsLagrangian) :
    Subsingleton (firstHomology T.carrier) := by
  obtain ⟨J, hJ, hflat, htube⟩ := h.exists_map
  have := M.connectedSpace
  have := M.isTopologicalManifold.pathConnectedSpace
  have : PathConnectedSpace T.exterior := J.surjective.pathConnectedSpace J.continuous
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x, rfl⟩ := T.surjective_map_exteriorIncl y
  obtain ⟨m, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id
    (f := (J : C(M.carrier, T.exterior))) (g := (J.symm : C(T.exterior, M.carrier))) (by
      rw [show (J : C(M.carrier, T.exterior)).comp J.symm = ContinuousMap.id _ from
        ContinuousMap.ext fun x => J.apply_symm_apply x]) x
  have hzero : ∀ c ∈ (surfaceLagrangian f).map (firstHomologyMap M.bottom),
      firstHomologyMap T.exteriorIncl (firstHomologyMap J c) = 0 := by
    rintro _ ⟨c, hc, rfl⟩
    exact (exists_map_lagrangian J hflat htube c hc).1
  obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hM.1.ge (Submodule.mem_top (x := m)))
  have hbeta : ∀ i, firstHomologyMap T.exteriorIncl (firstHomologyMap J
      (firstHomologyMap M.top (loopClassInt (betaLoop i)))) = 0 := fun i =>
    (congrArg (firstHomologyMap T.exteriorIncl) (hJ (.inl i)).2).trans
      (T.map_exteriorIncl_meridian _)
  have hb : firstHomologyMap T.exteriorIncl (firstHomologyMap J (firstHomologyMap M.top b)) = 0 := by
    have := hzero _ (hM.2 (Submodule.mem_map_of_mem (add_sum_betaLoop_mem b)))
    simpa only [map_add, map_sum, map_zsmul, hbeta, zsmul_zero, Finset.sum_const_zero,
      add_zero] using this
  show firstHomologyMap T.exteriorIncl (firstHomologyMap J (a + firstHomologyMap M.top b)) = 0
  rw [map_add, map_add, hzero a ha, hb, add_zero]

/-- **The cobordism of a tangle presenting a Lagrangian cobordism is a homology cube.** -/
theorem Presents.isHomologyCube (h : T.Presents M) (hM : M.IsLagrangian) :
    T.toCobordism.IsHomologyCube := by
  have := T.compactSpace
  have := T.connectedSpace
  refine hasHomologyOfPoint_of_subsingleton_homology_one T.isTopologicalManifold ?_
    (h.subsingleton_firstHomology hM)
  show IsPathConnected (manifoldBoundary 3 T.carrier)
  rw [← T.range_param]
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface 0 0)
  exact isPathConnected_range T.param.continuous

end BottomTopTangle

namespace Cobordism.IsLagrangian

variable {g f : ℕ} {M : Cobordism g f}

/-- **A Lagrangian cobordism is presented in a homology cube.** -/
theorem exists_presents_isHomologyCube (hM : M.IsLagrangian) :
    ∃ T : BottomTopTangle g f, T.toCobordism.IsHomologyCube ∧ T.Presents M := by
  obtain ⟨T, hT⟩ := M.exists_presents
  exact ⟨T, hT.isHomologyCube hM, hT⟩

/-- **The linking matrix of a Lagrangian cobordism vanishes between top components.** -/
theorem linkingMatrix_inl_inl (hM : M.IsLagrangian) {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hL : M.IsLinkingMatrix L) (i j : Fin g) : L (Sum.inl i) (Sum.inl j) = 0 := by
  obtain ⟨T, hT, hTM, hTL⟩ := hL
  obtain ⟨J, hJ, hflat, htube⟩ := hTM.exists_map
  let κ := T.toCoreCompl (.inl i)
  refine T.eq_zero_of_map_toCoreCompl
    (BottomTopTangle.subsingleton_of_isHomologyCube hT two_ne_zero) (fun a => L a (.inl j)) (.inl i) ?_
  rw [← hTL (.inl j), ← (hJ (.inl j)).1]
  obtain ⟨c, hc, he⟩ := hM.2 (Submodule.mem_map_of_mem (loopClassInt_alphaLoop_mem j))
  show firstHomologyMap κ (firstHomologyMap J (firstHomologyMap M.top _)) = 0
  rw [← he]
  exact (BottomTopTangle.exists_map_lagrangian J hflat htube c hc).2 i κ fun _ => rfl

end Cobordism.IsLagrangian

end FiniteTypeFoundations

end
