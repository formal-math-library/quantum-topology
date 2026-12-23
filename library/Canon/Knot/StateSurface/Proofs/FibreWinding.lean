/-
The winding about a fibre surface on the complement of a link.
-/
import Canon.Knot.StateSurface.Proofs.FibreKernel
import Canon.Lemmas.SkeinStructure.StateSurface.RadialPush
import Canon.Lemmas.Topology.CircleFibre

/-!
# The winding about a fibre surface on the complement of a link

When an exterior adapted to a surface fibres over the circle with a fibre isotopic to the surface,
pushing the complement of the link onto the exterior gives a map to the circle whose fibre over
one point is exactly the surface off the link.  Its winding is a homomorphism of the fundamental
group of the complement: its kernel consists of the loops of the surface, and it is trivial on
every conjugate of a loop that misses the surface.

## Main results

* `SkeinStructure.Fibre.exists_winding_hom`
-/

open scoped Manifold unitInterval
open Metric Set Bundle

namespace SkeinStructure.Fibre

/-- A loop of the circle that misses a point is null homotopic. -/
theorem homotopic_refl_of_ne {z w : Circle} (l : Path w w) (h : ∀ t, l t ≠ z) :
    l.Homotopic (Path.refl w) := by
  let l' : Path (⟨w, l.source ▸ h 0⟩ : ↥({z}ᶜ : Set Circle)) ⟨w, l.source ▸ h 0⟩ :=
    { toFun := fun t => ⟨l t, h t⟩
      source' := Subtype.ext l.source
      target' := Subtype.ext l.target }
  exact Quotient.exact (Circle.map_eq_one_of_forall_ne ⟨Subtype.val, continuous_subtype_val⟩ z
    (fun a => a.2) _ (Quotient.mk _ l'))

/-- A null homotopic loop stays so when conjugated by a path. -/
theorem homotopic_refl_conj {X : Type*} [TopologicalSpace X] {a b : X} (δ : Path a b)
    {l : Path b b} (hl : l.Homotopic (Path.refl b)) :
    ((δ.trans l).trans δ.symm).Homotopic (Path.refl a) := by
  have hl' : Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.mk (Path.refl b) :=
    Quotient.sound hl
  apply Path.Homotopic.Quotient.exact
  simp [hl']

/-- A loop is the conjugate of its image under a map homotopic to the identity by the track of
its base point. -/
theorem homotopic_conj_evalAt {X : Type*} [TopologicalSpace X] {g : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy g) {a : X} (γ : Path a a) {l : Path (g a) (g a)}
    (hl : l.Homotopic (γ.map g.continuous)) :
    (((H.evalAt a).trans l).trans (H.evalAt a).symm).Homotopic γ := by
  suffices ∀ τ : Path a (g a), (γ.trans τ).Homotopic (τ.trans (γ.map g.continuous)) →
      ((τ.trans l).trans τ.symm).Homotopic γ by
    refine this (H.evalAt a) ?_
    have h := Path.Homotopic.map_trans_evalAt H γ
    rwa [show γ.map (map_continuous (ContinuousMap.id X)) = γ from Path.ext rfl] at h
  intro τ h
  have h' : Path.Homotopic.Quotient.mk (γ.trans τ) =
      Path.Homotopic.Quotient.mk (τ.trans (γ.map g.continuous)) := Quotient.sound h
  apply Path.Homotopic.Quotient.exact
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h' ⊢
  have hl' : Path.Homotopic.Quotient.mk l =
      Path.Homotopic.Quotient.mk (γ.map g.continuous) := Quotient.sound hl
  rw [hl', ← h']
  simp

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The winding about a fibre surface.**  Let an exterior of a link adapted to a surface fibre
over the circle with a fibre isotopic to the surface.  At a point of the surface off the link the
fundamental group of the complement of the link has a homomorphism to the integers whose kernel is
the image of that of the surface off the link and which is trivial on the conjugate, by any path,
of a loop that misses the surface. -/
theorem exists_winding_hom (h : L.IsExteriorAdaptedTo F E) {p : C(E, Circle)}
    (hp : ∀ b, ∃ e : Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet) {z : Circle}
    (hS : Knot.AmbientIsotopic (Subtype.val ⁻¹' F : Set E) (p ⁻¹' {z}))
    (x : ↥(F \ L.carrier)) :
    ∃ f : FundamentalGroup ↥(L.carrierᶜ) ⟨x, x.2.2⟩ →* Multiplicative ℤ,
      f.ker = (FundamentalGroup.map
        (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ : C(↥(F \ L.carrier), ↥(L.carrierᶜ))) x).range ∧
      ∀ (y : ↥(L.carrierᶜ)) (δ : Path (⟨x, x.2.2⟩ : ↥(L.carrierᶜ)) y) (γ : Path y y),
        (∀ t, (γ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ F) →
          f (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((δ.trans γ).trans δ.symm))) = 1 := by
  obtain ⟨q, -, hq, hloc⟩ := exists_fibration_preimage_eq hp hS
  obtain ⟨G, h0, h1, -, hGF, hGF'⟩ := exists_radialPush h
  let P : C(↥(L.carrierᶜ), E) := ⟨fun y => ⟨G (1, y), h1 y⟩, by fun_prop⟩
  let q' : C(↥(L.carrierᶜ), Circle) := q.comp P
  have hmem : ∀ y, q' y = z ↔ (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F := fun y =>
    (Set.ext_iff.1 hq (P y)).trans ⟨hGF' 1 y, hGF 1 y⟩
  let incl : C(↥(F \ L.carrier), ↥(L.carrierᶜ)) := ⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩
  let x₀ : ↥(L.carrierᶜ) := ⟨x, x.2.2⟩
  have hx : q' x₀ = z := (hmem x₀).2 x.2.1
  refine ⟨(Circle.fundamentalGroupEquiv z).toMonoidHom.comp (FundamentalGroup.mapOfEq q' hx),
    Subgroup.ext fun g => ?_, fun y δ γ hγ => ?_⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff]
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    rw [FundamentalGroup.mapOfEq_apply]
    constructor
    · intro hw
      -- the pushed loop shrinks into the fibre
      obtain ⟨ε, hε, hγε⟩ :=
        exists_path_fibre_homotopic hloc hx hx (γ.map P.continuous) (Quotient.exact hw)
      let τ : Path x ⟨G (1, x₀), hGF 1 x₀ x.2.1, (G (1, x₀)).2⟩ :=
        { toFun := fun t => ⟨G (t, x₀), hGF t x₀ x.2.1, (G (t, x₀)).2⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext
            (congrArg (fun w : ↥(L.carrierᶜ) => (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
              (h0 x₀))
          target' := rfl }
      let ε' : Path (⟨G (1, x₀), hGF 1 x₀ x.2.1, (G (1, x₀)).2⟩ : ↥(F \ L.carrier))
          ⟨G (1, x₀), hGF 1 x₀ x.2.1, (G (1, x₀)).2⟩ :=
        { toFun := fun t => ⟨ε t, (Set.ext_iff.1 hq (ε t)).1 (hε t),
            exterior_subset_compl_carrier h (ε t).2⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext
            (congrArg (fun w : E => (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ε.source)
          target' := Subtype.ext
            (congrArg (fun w : E => (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ε.target) }
      let toCompl : C(E, ↥(L.carrierᶜ)) := ⟨Set.inclusion (exterior_subset_compl_carrier h),
        continuous_inclusion _⟩
      let H : ContinuousMap.Homotopy (ContinuousMap.id _) (toCompl.comp P) :=
        { toFun := fun w => G w
          map_zero_left := h0
          map_one_left := fun _ => rfl }
      refine ⟨FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((τ.trans ε').trans τ.symm)), ?_⟩
      have hτ : τ.map incl.continuous = H.evalAt x₀ := Path.ext rfl
      have hε' : ε'.map incl.continuous = ε.map toCompl.continuous := Path.ext rfl
      apply Quotient.sound
      show Path.Homotopic (((τ.trans ε').trans τ.symm).map incl.continuous) γ
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, hτ, hε']
      exact homotopic_conj_evalAt H γ (hγε.symm.map toCompl)
    · rintro ⟨g, hg⟩
      obtain ⟨ε, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      refine Quotient.sound (Path.Homotopic.trans
        (((Quotient.exact hg).symm.map q').pathCast hx.symm hx.symm) ?_)
      rw [show ((ε.map incl.continuous).map q'.continuous).cast hx.symm hx.symm =
          Path.refl z from Path.ext (funext fun t => (hmem _).2 (ε t).2.1)]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, EmbeddingLike.map_eq_one_iff]
    rw [FundamentalGroup.mapOfEq_apply]
    have hl : (γ.map q'.continuous).Homotopic (Path.refl (q' y)) :=
      homotopic_refl_of_ne (z := z) _ fun t e => hγ t ((hmem _).1 e)
    refine Quotient.sound (Path.Homotopic.trans (Path.Homotopic.pathCast ?_ hx.symm hx.symm)
      (show ((Path.refl (q' x₀)).cast hx.symm hx.symm).Homotopic (Path.refl z) by
        rw [show (Path.refl (q' x₀)).cast hx.symm hx.symm = Path.refl z from
          Path.ext (funext fun _ => hx)]))
    show Path.Homotopic (((δ.trans γ).trans δ.symm).map q'.continuous) (Path.refl _)
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact homotopic_refl_conj _ hl

end SkeinStructure.Fibre
