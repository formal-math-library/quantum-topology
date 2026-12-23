import Canon.Lemmas.ComplementaryLemmas.LinearSmash.ActionPoints

/-!
# Bilinear maps and isometries

Lemmas on an isometric isomorphism `e : U ⊕ U ≅ U` and on the bilinear maps of points for `e`.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U) {𝕃 : LinearIsometriesMonad.{u, u} U}

/-- The isometry `g e⁻¹`. -/
def after (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) : U →ₗᵢ[ℝ] U :=
  g.toLinearIsometry.comp e.symm.toLinearIsometry

@[simp]
theorem after_pair (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) (a c : U) :
    after e g (pair e a c) = g (toLp 2 ![a, c]) :=
  congrArg g (e.symm_apply_apply _)

theorem after_self : after e ⟨e.toLinearIsometry⟩ = 1 :=
  isometry_ext e fun a c => by
    rw [after_pair]
    rfl

theorem after_comp (c : LinearIsometrySpace U U)
    (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    after e ⟨c.toLinearIsometry.comp g.toLinearIsometry⟩ = c.toLinearIsometry * after e g := rfl

theorem mapIsometry_after (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U)
    (V : Fin 2 → Level U) : mapIsometry (after e g) (sumLevel e (V 0) (V 1)) = imageLevel g V := by
  refine Subtype.ext (le_antisymm ?_ ?_)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := (mem_sumLevel e).1 hu
    refine ⟨_, ⟨Fin.cons ⟨a, ha⟩ (Fin.cons ⟨c, hc⟩ finZeroElim), rfl⟩, ?_⟩
    refine Eq.trans ?_ (after_pair e g a c).symm
    exact congrArg g (PiLp.ext fun i => by fin_cases i <;> rfl)
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨pair e (y 0) (y 1), (pair_mem_sumLevel e).2 ⟨(y 0).2, (y 1).2⟩, ?_⟩
    refine (after_pair e g _ _).trans ?_
    exact congrArg g (PiLp.ext fun i => by fin_cases i <;> rfl)

theorem continuous_after : Continuous fun g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U =>
    (⟨after e g⟩ : LinearIsometrySpace U U) := by
  let _ := colimitTopology U
  let _ := colimitTopology (PiLp 2 fun _ : Fin 2 => U)
  exact continuous_induced_rng.2 ((ContinuousMap.continuous_precomp
    (⟨e.symm.toLinearIsometry⟩ : LinearIsometrySpace U _).toContinuousMap).comp
      (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap)))

variable {e} {M N P : LSpectrum 𝕃}
  {b : (pointSystem M).Point → (pointSystem N).Point → (pointSystem P).Point}

/-- The value of the structure map at a vector outside the complement is the base point. -/
theorem push_eq_base_of_ne (X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) {W : Level U}
    {a : U} (ha : a ≠ 0) {x : Σ V : Level U, X.space V} (hx : x.1 = W) :
    push X W a x = ⟨W, X.base W⟩ := by
  obtain ⟨V, x⟩ := x
  obtain rfl : V = W := hx
  exact push_of_not X (fun h => ha ((Submodule.mem_bot ℝ).1 (V.1.orthogonal_disjoint.le_bot h.2))) x

/-- Bilinear maps respect base points in the first variable. -/
theorem IsBilinear.base_left [Nontrivial U] (hb : IsBilinear e b) (V : Level U)
    (y : (pointSystem N).Point) :
    b ⟨V, M.A.obj.base V⟩ y = ⟨sumLevel e V y.1, P.A.obj.base _⟩ := by
  obtain ⟨a, ha⟩ := exists_ne (0 : U)
  have h := hb.push V y.1 a 0 ⟨V, M.A.obj.base V⟩ y
  refine ((congrArg₂ b (push_eq_base_of_ne M.A.obj ha rfl).symm
    ((pointSystem N).push_self y).symm).trans h).trans
      (push_eq_base_of_ne P.A.obj (fun h => ha ?_) (hb.level _ _))
  exact ((pair_inj e).1 (h.trans (pair_zero e).symm)).1

/-- Bilinear maps respect base points in the second variable. -/
theorem IsBilinear.base_right [Nontrivial U] (hb : IsBilinear e b) (x : (pointSystem M).Point)
    (W : Level U) : b x ⟨W, N.A.obj.base W⟩ = ⟨sumLevel e x.1 W, P.A.obj.base _⟩ := by
  obtain ⟨a, ha⟩ := exists_ne (0 : U)
  have h := hb.push x.1 W 0 a x ⟨W, N.A.obj.base W⟩
  refine ((congrArg₂ b ((pointSystem M).push_self x).symm
    (push_eq_base_of_ne N.A.obj ha rfl).symm).trans h).trans
      (push_eq_base_of_ne P.A.obj (fun h => ha ?_) (hb.level _ _))
  exact ((pair_inj e).1 (h.trans (pair_zero e).symm)).2

/-- The complements of sums of levels are the sums of the complements. -/
theorem sumLevel_complement_iff {V V' W W' : Level U} {a c : U} :
    ((sumLevel e V V').1 ≤ (sumLevel e W W').1 ∧
      pair e a c ∈ (sumLevel e W W').1 ⊓ (sumLevel e V V').1ᗮ) ↔
        (V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ) ∧ V'.1 ≤ W'.1 ∧ c ∈ W'.1 ⊓ V'.1ᗮ := by
  constructor
  · rintro ⟨h, hm, ho⟩
    obtain ⟨ha, hc⟩ := (pair_mem_sumLevel e).1 hm
    refine ⟨⟨fun v hv => ((pair_mem_sumLevel e).1 (h ((pair_mem_sumLevel e).2
      ⟨hv, V'.1.zero_mem⟩))).1, ha, fun v hv => ?_⟩, fun v hv => ((pair_mem_sumLevel e).1
        (h ((pair_mem_sumLevel e).2 ⟨V.1.zero_mem, hv⟩))).2, hc, fun v hv => ?_⟩
    · have := ho _ ((pair_mem_sumLevel e).2 ⟨hv, V'.1.zero_mem⟩)
      rwa [inner_pair, inner_zero_left, add_zero] at this
    · have := ho _ ((pair_mem_sumLevel e).2 ⟨V.1.zero_mem, hv⟩)
      rwa [inner_pair, inner_zero_left, zero_add] at this
  · rintro ⟨⟨h, ha, hoa⟩, h', hc, hoc⟩
    refine ⟨fun u hu => ?_, (pair_mem_sumLevel e).2 ⟨ha, hc⟩, fun u hu => ?_⟩
    · obtain ⟨v, hv, w, hw, rfl⟩ := (mem_sumLevel e).1 hu
      exact (pair_mem_sumLevel e).2 ⟨h hv, h' hw⟩
    · obtain ⟨v, hv, w, hw, rfl⟩ := (mem_sumLevel e).1 hu
      rw [inner_pair, hoa v hv, hoc w hw, add_zero]

end ComplementaryLemmas.LinearSmash
