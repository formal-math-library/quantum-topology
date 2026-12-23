/-
The upper factor of a Lagrangian composite is Lagrangian when the lower one creates no classes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorLagrangian
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TopKernel
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamKernel

/-!
# Lagrangian upper factors

In a composite the classes of the two factors agree only through the seam.  So a composite of
`M` on top of `N` is Lagrangian only if `M` is, provided that every class of the seam which dies
or comes from the bottom Lagrangian in `N` lies in the Lagrangian of the seam.  The product
juxtaposed with a Lagrangian cobordism to `F_0` has this property.

## Main results

* `FiniteTypeFoundations.Cobordism.IsLagrangian.upper_of_isComposite`.
* `FiniteTypeFoundations.Cobordism.comap_top_idTensor`.
-/

open Set Topology SingularHomology

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g h f m : ℕ}

/-- The map of a composite on first homology, at a class. -/
theorem firstHomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (q : C(Y, Z)) (p : C(X, Y)) (x : firstHomology X) :
    firstHomologyMap (q.comp p) x = firstHomologyMap q (firstHomologyMap p x) :=
  integralH1.map_comp_apply q p x

/-- **The upper factor of a Lagrangian composite is Lagrangian** when the lower factor brings only
classes of `A_h` from its top into the image of `A_f`. -/
theorem IsLagrangian.upper_of_isComposite {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} (hP : IsComposite M N P) (hPL : P.IsLagrangian)
    (hN : ((surfaceLagrangian f).map (firstHomologyMap N.bottom)).comap (firstHomologyMap N.top) ≤
      surfaceLagrangian h) :
    M.IsLagrangian := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, -, -⟩ := hP
  have hs := isSeamGluing_of_isComposite hi hj hc hm
  have et : ∀ y, firstHomologyMap P.top y = firstHomologyMap i (firstHomologyMap M.top y) :=
    fun y => by
      rw [← firstHomologyMap_comp_apply, ← show P.top = i.comp M.top from ContinuousMap.ext ht]
  have eb : ∀ a, firstHomologyMap P.bottom a = firstHomologyMap j (firstHomologyMap N.bottom a) :=
    fun a => by
      rw [← firstHomologyMap_comp_apply,
        ← show P.bottom = j.comp N.bottom from ContinuousMap.ext hb]
  -- a class of `M` which in `P` comes from `A_f` comes from `A_h`
  have key : ∀ (u : firstHomology M.carrier) a, a ∈ surfaceLagrangian f →
      firstHomologyMap i u = firstHomologyMap j (firstHomologyMap N.bottom a) →
      u ∈ (surfaceLagrangian h).map (firstHomologyMap M.bottom) := fun u a ha e => by
    obtain ⟨z, hzu, hza⟩ := hs.exists_of_map_eq e
    exact ⟨z, hN ⟨a, ha, hza.symm⟩, hzu⟩
  refine ⟨eq_top_iff.2 fun u _ => ?_, ?_⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1
      (hPL.1.ge (Submodule.mem_top : firstHomologyMap i u ∈ ⊤))
    rw [eb, et] at e
    refine Submodule.mem_sup.2 ⟨u - firstHomologyMap M.top y,
      key _ a ha (by rw [map_sub, ← e, add_sub_cancel_right]), _, ⟨y, rfl⟩, ?_⟩
    exact sub_add_cancel u _
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, e⟩ := hPL.2 ⟨y, hy, rfl⟩
    rw [eb, et] at e
    exact key _ a ha e.symm

/-- **The product beside a Lagrangian cobordism to `F_0` creates no classes**: what its top has
from the bottom Lagrangian is in the Lagrangian of the top. -/
theorem comap_top_idTensor {C : Cobordism m 0} (hC : C.IsLagrangian)
    {N : Cobordism (f + m) (f + 0)} (hN : IsTensor (Cobordism.identity f) C N) :
    ((surfaceLagrangian (f + 0)).map (firstHomologyMap N.bottom)).comap (firstHomologyMap N.top) ≤
      surfaceLagrangian (f + m) := by
  intro z hz
  obtain ⟨i, j, hij, t₁, t₂, b₁, b₂⟩ := hN.exists_isSeamGluing
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hsq : Subsingleton (integralH1 (unitInterval × unitInterval)) :=
    AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _
  obtain ⟨c, hc, e⟩ := hz
  rw [SetLike.mem_coe, surfaceLagrangian_add f 0, Submodule.mem_sup] at hc
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩ := hc
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((range_sumLeft_sup_range_sumRight (g := f) (h := m)).ge (Submodule.mem_top : z ∈ ⊤))
  have comm : ∀ {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      [TopologicalSpace W] (p : C(X, Y)) (q : C(Y, W)) (r : C(X, Z)) (s : C(Z, W)),
      (∀ x, q (p x) = s (r x)) → ∀ x,
      firstHomologyMap q (firstHomologyMap p x) = firstHomologyMap s (firstHomologyMap r x) := by
    intro X Y Z W _ _ _ _ p q r s h x
    rw [← firstHomologyMap_comp_apply, ← firstHomologyMap_comp_apply,
      show q.comp p = s.comp r from ContinuousMap.ext h]
  have := subsingleton_firstHomology_surface_zero
  rw [show b = 0 from Subsingleton.elim _ _, map_zero, map_add, map_add, map_zero,
    add_zero (firstHomologyMap N.bottom (firstHomologyMap (sumLeft f 0) a))] at e
  have e' : firstHomologyMap i (firstHomologyMap (Cobordism.identity f).bottom a -
      firstHomologyMap (Cobordism.identity f).top u) =
      firstHomologyMap j (firstHomologyMap C.top w) := by
    rw [map_sub, ← comm _ _ _ _ b₁, ← comm _ _ _ _ t₁, ← comm _ _ _ _ t₂]
    exact sub_eq_iff_eq_add'.2 e
  obtain ⟨p, hp, hp'⟩ := hij.exists_of_map_eq e'
  rw [Subsingleton.elim p 0, map_zero] at hp hp'
  obtain ⟨htop, -, heq⟩ := Cobordism.firstHomologyMap_identity_ends f
  have hu : u = a := htop.1 <| by
    refine (sub_eq_zero.1 hp.symm).symm.trans ?_
    exact (congrArg (fun L => L a) heq).symm
  have hw : w ∈ surfaceLagrangian m := hC.comap_top_le <| Submodule.mem_comap.2 <| by
    rw [← hp']
    exact zero_mem _
  subst hu
  exact add_mem (map_surfaceLagrangian_sumLeft f m ⟨_, ha, rfl⟩)
    (map_surfaceLagrangian_sumRight f m ⟨_, hw, rfl⟩)

end FiniteTypeFoundations.Cobordism

end
