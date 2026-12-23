import Canon.FactorizationHomology.MfldOperad
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FactorizationHomology.Components
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Connected.PathConnected

/-!
# Embeddings of disjoint unions of Euclidean spaces up to isotopy

An embedding between finite disjoint unions of copies of `ℝ^n` that is bijective on connected
components has an inverse up to isotopy.  The proof uses invariance of domain and no theorem on
the homotopy type of the group of homeomorphisms of `ℝ^n`: the identity of a disjoint union of
Euclidean spaces is isotopic to an embedding with image inside the image of any given embedding
that meets every component, so such an embedding has a right inverse up to isotopy, and in a
monoid in which every element has a right inverse all elements are invertible.

## Main results

* `FactorizationHomology.exists_continuous_shrink`: the identity of a Euclidean space is joined
  to an embedding in a given ball by a path of open embeddings.
* `FactorizationHomology.Mfld.components_map_eq_of_joined`: isotopic embeddings induce the same
  map of connected components.
* `FactorizationHomology.Mfld.exists_rightInverse_of_surjective`: an embedding between disjoint
  unions of Euclidean spaces that meets every component has a right inverse up to isotopy.
* `FactorizationHomology.Mfld.bijective_components_iff`: such an embedding is bijective on
  components if and only if it has a left and a right inverse up to isotopy.
-/

universe u

open CategoryTheory Topology Metric Set

namespace FactorizationHomology

/-- The identity of a finite-dimensional real inner product space is joined by a continuous
family of open embeddings to an embedding in the ball with a given centre and radius. -/
theorem exists_continuous_shrink {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ F : unitInterval → E → E, Continuous (fun p : unitInterval × E => F p.1 p.2) ∧
      (∀ x, F 0 x = x) ∧ (∀ t, IsOpenEmbedding (F t)) ∧ ∀ x, F 1 x ∈ ball c r := by
  let F : unitInterval → E → E := fun t x =>
    ((1 - (t : ℝ)) + t * r) • ((√(1 + ‖(t : ℝ) • x‖ ^ 2))⁻¹ • x) + (t : ℝ) • c
  have hsq : ∀ y : E, √(1 + ‖y‖ ^ 2) ≠ 0 := fun y => (Real.sqrt_pos.2 (by positivity)).ne'
  have hc : Continuous (fun p : unitInterval × E => F p.1 p.2) := by
    refine ((Continuous.smul (by fun_prop) ((Continuous.inv₀ (by fun_prop) fun p => hsq _).smul
      continuous_snd)).add (by fun_prop))
  have hpos : ∀ t : unitInterval, (1 - (t : ℝ)) + t * r ≠ 0 := fun t => by
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h]; simp
    · exact (add_pos_of_nonneg_of_pos (by linarith [t.2.2]) (mul_pos h hr)).ne'
  refine ⟨F, hc, fun x => by simp [F], fun t => ?_, fun x => ?_⟩
  · have hinj : Function.Injective (F t) := by
      intro x y hxy
      have h1 := smul_right_injective E (hpos t) (add_right_cancel hxy)
      rcases eq_or_ne (t : ℝ) 0 with h | h
      · simpa [h] using h1
      · have hu : InjOn (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E) univ :=
          (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E).injOn
        have h2 : (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E) ((t : ℝ) • x) =
            (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E) ((t : ℝ) • y) := by
          simp only [OpenPartialHomeomorph.univUnitBall_apply]
          rw [smul_comm, h1, smul_comm]
        exact smul_right_injective E h (hu (mem_univ _) (mem_univ _) h2)
    have hct : Continuous (F t) := hc.comp (Continuous.prodMk_right t)
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hct hinj fun U hU =>
      Brouwer.isOpen_image_of_injOn hU hct.continuousOn hinj.injOn
  · have h := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E).map_source
      (x := x) (mem_univ x)
    rw [OpenPartialHomeomorph.univUnitBall_apply] at h
    rw [mem_ball_iff_norm]
    have h' : ‖(√(1 + ‖x‖ ^ 2))⁻¹ • x‖ < 1 := mem_ball_zero_iff.1 h
    simp only [F, Set.Icc.coe_one, one_smul, sub_self, zero_add, one_mul, add_sub_cancel_right]
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left h' hr

namespace Mfld

variable {n : ℕ}

/-- Isotopic embeddings induce the same map of connected components. -/
theorem components_map_eq_of_joined {M N : Mfld.{u} n} {f g : M ⟶ N}
    (h : Joined (X := Emb M N) f g) :
    (Mfld.components n).map f = (Mfld.components n).map g := by
  obtain ⟨γ⟩ := h
  ext x
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  change ConnectedComponents.mk (f.1 x) = ConnectedComponents.mk (g.1 x)
  have hc : Continuous fun t : unitInterval => (γ t).1 x :=
    (continuous_eval_const x).comp (continuous_induced_dom.comp γ.continuous)
  refine ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range hc).subset_connectedComponent
    ⟨1, ?_⟩ ⟨0, ?_⟩)
  · exact congrArg (fun e : Emb M N => e.1 x) γ.target
  · exact congrArg (fun e : Emb M N => e.1 x) γ.source

/-- Composition with a fixed embedding on either side carries isotopies to isotopies. -/
theorem joined_comp {L M N P : Mfld.{u} n} (a : L ⟶ M) {f g : M ⟶ N} (b : N ⟶ P)
    (h : Joined (X := Emb M N) f g) : Joined (X := Emb L P) (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  obtain ⟨γ⟩ := h
  let Φ : Emb M N → Emb L P := fun e => a ≫ (e : M ⟶ N) ≫ b
  have hc : Continuous Φ := by
    refine continuous_induced_rng.2 ?_
    exact ((ContinuousMap.continuous_precomp a.1).comp
      (ContinuousMap.continuous_postcomp b.1)).comp continuous_induced_dom
  exact ⟨γ.map hc⟩

/-- Isotopic embeddings stay isotopic after composition with an embedding on the right. -/
theorem joined_comp_right {M N P : Mfld.{u} n} {f g : M ⟶ N} (b : N ⟶ P)
    (h : Joined (X := Emb M N) f g) : Joined (X := Emb M P) (f ≫ b) (g ≫ b) := by
  simpa using joined_comp (𝟙 M) b h

/-- Isotopic embeddings stay isotopic after composition with an embedding on the left. -/
theorem joined_comp_left {L M N : Mfld.{u} n} (a : L ⟶ M) {f g : M ⟶ N}
    (h : Joined (X := Emb M N) f g) : Joined (X := Emb L N) (a ≫ f) (a ≫ g) := by
  simpa using joined_comp a (𝟙 N) h

/-- Let `g` be an embedding between manifolds that are disjoint unions of finitely many copies
of `ℝ^n`, whose image meets every component of the target.  Then `g` has a right inverse up to
isotopy: an embedding `h` back such that `h` followed by `g` is isotopic to the identity. -/
theorem exists_rightInverse_of_surjective {D N : Mfld.{u} n} {k m : ℕ}
    (eD : D ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) (eN : N ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))
    (g : D ⟶ N) (hg : Function.Surjective ((Mfld.components n).map g)) :
    ∃ h : N ⟶ D, Joined (X := Emb N N) (h ≫ g) (𝟙 N) := by
  -- the image contains a ball in each copy of the Euclidean space
  have hball : ∀ j : Fin m, ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      ∀ w ∈ ball c r, eN.symm (j, w) ∈ range g.1 := by
    intro j
    obtain ⟨z, hz⟩ := hg (ConnectedComponents.mk (eN.symm (j, 0)))
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    replace hz : g.1 x ∈ connectedComponent (eN.symm (j, 0)) :=
      ConnectedComponents.coe_eq_coe'.1 hz
    have hj : ∀ y ∈ connectedComponent (eN.symm (j, 0)), (eN y).1 = j := fun y hy => by
      have := (isPreconnected_connectedComponent.image (fun y => (eN y).1)
        (by fun_prop)).subsingleton ⟨y, hy, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩
      simpa using this
    set i := (eD x).1 with hi
    let ψ : EuclideanSpace ℝ (Fin n) → Fin m × EuclideanSpace ℝ (Fin n) :=
      fun w => eN (g.1 (eD.symm (i, w)))
    have hψ : Continuous ψ := by fun_prop
    have hψ1 : ∀ w, (ψ w).1 = j := fun w => by
      have h1 := (isPreconnected_range (continuous_fst.comp hψ)).subsingleton
        ⟨w, rfl⟩ ⟨(eD x).2, rfl⟩
      simp only [Function.comp_apply] at h1
      rw [h1]
      exact hj _ (by simpa [hi] using hz)
    have hinj : Function.Injective fun w => (ψ w).2 := fun v w hvw => by
      have h1 : ψ v = ψ w := Prod.ext ((hψ1 v).trans (hψ1 w).symm) hvw
      exact (Prod.ext_iff.1 (eD.symm.injective (g.2.injective (eN.injective h1)))).2
    have hopen : IsOpen (range fun w => (ψ w).2) := by
      rw [← image_univ]
      exact Brouwer.isOpen_image_of_injOn isOpen_univ (continuous_snd.comp hψ).continuousOn
        hinj.injOn
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen _ ⟨0, rfl⟩
    refine ⟨(ψ 0).2, r, hr, fun w hw => ?_⟩
    obtain ⟨v, hv⟩ := hsub hw
    refine ⟨eD.symm (i, v), eN.injective ?_⟩
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext (hψ1 v) hv
  choose c r hr hball using hball
  choose F hFc hF0 hFo hF1 using fun j => exists_continuous_shrink (c j) (hr j)
  -- the componentwise shrinking is an isotopy of the target
  let S : unitInterval → Fin m × EuclideanSpace ℝ (Fin n) → Fin m × EuclideanSpace ℝ (Fin n) :=
    fun t p => (p.1, F p.1 t p.2)
  have hSc : Continuous fun q : unitInterval × Fin m × EuclideanSpace ℝ (Fin n) => S q.1 q.2 := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    have : Continuous fun q : Fin m × (unitInterval × EuclideanSpace ℝ (Fin n)) =>
        F q.1 q.2.1 q.2.2 := continuous_prod_of_discrete_left.2 hFc
    exact this.comp (f := fun q : unitInterval × Fin m × EuclideanSpace ℝ (Fin n) =>
      (q.2.1, q.1, q.2.2)) (by fun_prop)
  have hSe : ∀ t, IsEmbedding (S t) := fun t => by
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hSc.comp (Continuous.prodMk_right t)) ?_ ?_).isEmbedding
    · rintro ⟨i, v⟩ ⟨j, w⟩ h
      obtain rfl : i = j := congrArg Prod.fst h
      exact Prod.ext rfl ((hFo i t).injective (congrArg Prod.snd h))
    · refine IsOpenMap.of_nhds_le fun p => Filter.le_map fun U hU => ?_
      have hV : (fun v => (p.1, v)) ⁻¹' U ∈ 𝓝 p.2 :=
        (Continuous.prodMk_right p.1).continuousAt.preimage_mem_nhds hU
      have h1 := (hFo p.1 t).isOpenMap.image_mem_nhds hV
      have h2 : {q : Fin m × EuclideanSpace ℝ (Fin n) | q.1 = p.1 ∧
          q.2 ∈ F p.1 t '' ((fun v => (p.1, v)) ⁻¹' U)} ∈ 𝓝 (S t p) :=
        Filter.inter_mem
          ((continuous_fst.continuousAt (x := S t p)).preimage_mem_nhds
            ((isOpen_discrete {p.1}).mem_nhds rfl))
          ((continuous_snd.continuousAt (x := S t p)).preimage_mem_nhds h1)
      refine Filter.mem_of_superset h2 ?_
      rintro ⟨j, w⟩ ⟨rfl, v, hv, rfl⟩
      exact ⟨(p.1, v), hv, rfl⟩
  let T : unitInterval → Emb N N := fun t =>
    ⟨⟨fun y => eN.symm (S t (eN y)),
      eN.symm.continuous.comp (((hSc.comp (Continuous.prodMk_right t))).comp eN.continuous)⟩,
      eN.symm.isEmbedding.comp ((hSe t).comp eN.isEmbedding)⟩
  have hT : Continuous T := by
    refine continuous_induced_rng.2 ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact eN.symm.continuous.comp (hSc.comp (continuous_fst.prodMk
      (eN.continuous.comp continuous_snd)))
  have hT1 : ∀ y, (T 1).1 y ∈ range g.1 := fun y => hball _ _ (hF1 _ _)
  let h : Emb N D := ⟨⟨fun y => g.2.toHomeomorph.symm ⟨(T 1).1 y, hT1 y⟩, by fun_prop⟩,
    g.2.toHomeomorph.symm.isEmbedding.comp ((T 1).2.codRestrict (range g.1) hT1)⟩
  refine ⟨h, Joined.symm ⟨⟨⟨T, hT⟩, ?_, ?_⟩⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    change eN.symm ((eN y).1, F (eN y).1 0 (eN y).2) = y
    rw [hF0, Prod.mk.eta, Homeomorph.symm_apply_apply]
  · refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    change (T 1).1 y = g.1 (g.2.toHomeomorph.symm ⟨(T 1).1 y, hT1 y⟩)
    exact (congrArg Subtype.val (g.2.toHomeomorph.apply_symm_apply ⟨_, hT1 y⟩)).symm

/-- An embedding between disjoint unions of finitely many copies of `ℝ^n` is bijective on
connected components if and only if it has a left and a right inverse up to isotopy. -/
theorem bijective_components_iff {D N : Mfld.{u} n} {k m : ℕ}
    (eD : D ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) (eN : N ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))
    (g : D ⟶ N) :
    Function.Bijective ((Mfld.components n).map g) ↔
      ∃ h l : N ⟶ D, Joined (X := Emb D D) (g ≫ h) (𝟙 D) ∧
        Joined (X := Emb N N) (l ≫ g) (𝟙 N) := by
  constructor
  · intro hg
    obtain ⟨h, hh⟩ := exists_rightInverse_of_surjective eD eN g hg.2
    have hk : ∀ z, (Mfld.components n).map g ((Mfld.components n).map h z) = z := fun z => by
      have h1 := congrArg (fun F => F z) (components_map_eq_of_joined hh)
      simpa [Functor.map_comp] using h1
    have hsurj : Function.Surjective ((Mfld.components n).map h) := fun z =>
      ⟨(Mfld.components n).map g z, hg.1 (hk _)⟩
    obtain ⟨p, hp⟩ := exists_rightInverse_of_surjective eN eD h hsurj
    have h1 : Joined (X := Emb D N) p g := by
      have a := joined_comp_right g hp
      have b := joined_comp_left p hh
      rw [Category.assoc, Category.id_comp] at a
      rw [Category.comp_id] at b
      exact b.symm.trans a
    exact ⟨h, h, (joined_comp_right h h1.symm).trans hp, hh⟩
  · rintro ⟨h, l, hh, hl⟩
    have e1 := components_map_eq_of_joined hh
    have e2 := components_map_eq_of_joined hl
    refine ⟨fun a b hab => ?_, fun z => ⟨(Mfld.components n).map l z, ?_⟩⟩
    · have ha := congrArg (fun F => F a) e1
      have hb := congrArg (fun F => F b) e1
      rw [Functor.map_comp] at ha hb
      rw [CategoryTheory.Functor.map_id] at ha hb
      exact ha.symm.trans ((congrArg ((Mfld.components n).map h) hab).trans hb)
    · simpa [Functor.map_comp] using congrArg (fun F => F z) e2

end Mfld

end FactorizationHomology
