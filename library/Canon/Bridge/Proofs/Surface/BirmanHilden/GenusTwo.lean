/-
Every mapping class of the standard surface of genus two commutes with the half turn.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.StandardChain
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Global

/-!
# Symmetric representatives on the standard surface of genus two

The twists about Humphries' symmetric circles generate the mapping class group and are homotopic to
homeomorphisms that commute with the half turn; so every homeomorphism that preserves the
orientation is.

## Main results

* `Canon.StandardSurface.exists_commute_homotopic_diffeo`: for diffeomorphisms;
* `Canon.StandardSurface.exists_commute_homotopic`: for homeomorphisms.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile

variable {M : Type*} [TopologicalSpace M]

/-- Homotopic homeomorphisms have homotopic inverses. -/
private theorem homotopic_symm {f g : M ≃ₜ M} (h : (f : C(M, M)).Homotopic (g : C(M, M))) :
    (f.symm : C(M, M)).Homotopic (g.symm : C(M, M)) := by
  have h2 := ((ContinuousMap.Homotopic.refl (f.symm : C(M, M))).comp h.symm).comp
    (ContinuousMap.Homotopic.refl (g.symm : C(M, M)))
  have e1 : ((f.symm : C(M, M)).comp (g : C(M, M))).comp (g.symm : C(M, M)) =
      (f.symm : C(M, M)) := ContinuousMap.ext fun x => by simp
  have e2 : ((f.symm : C(M, M)).comp (f : C(M, M))).comp (g.symm : C(M, M)) =
      (g.symm : C(M, M)) := ContinuousMap.ext fun x => by simp
  rwa [e1, e2] at h2

/-- **Symmetric representatives of diffeomorphisms.** An orientation-preserving diffeomorphism of
the standard surface of genus two is homotopic to a homeomorphism that commutes with the half
turn. -/
theorem exists_commute_homotopic_diffeo (o : ManifoldOrientation (𝓡 2) (Surface 2))
    (φ : markedDiffeomorphismGroup o (∅ : Set (Surface 2))) :
    ∃ k : Surface 2 ≃ₜ Surface 2, (∀ x, k (halfTurn 2 x) = halfTurn 2 (k x)) ∧
      ((φ : Surface 2 ≃ₜ Surface 2) : C(Surface 2, Surface 2)).Homotopic
        (k : C(Surface 2, Surface 2)) := by
  let S : ClosedOrientedManifold 2 := { carrier := Surface 2, orientation := o }
  let H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier)) :=
    { carrier := {x | ∃ (ψ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
        (k : Surface 2 ≃ₜ Surface 2), MappingClassGroup.mk S.orientation ∅ ψ = x ∧
          (∀ x, k (halfTurn 2 x) = halfTurn 2 (k x)) ∧
          ((ψ : Surface 2 ≃ₜ Surface 2) : C(Surface 2, Surface 2)).Homotopic
            (k : C(Surface 2, Surface 2))}
      one_mem' := ⟨1, 1, map_one _, fun _ => rfl, .refl _⟩
      mul_mem' := by
        rintro x y ⟨ψ, k, hx, hk, hψ⟩ ⟨ψ', k', hy, hk', hψ'⟩
        refine ⟨ψ * ψ', k * k', by rw [map_mul, hx, hy], fun z => ?_, hψ.comp hψ'⟩
        show k (k' (halfTurn 2 z)) = halfTurn 2 (k (k' z))
        rw [hk', hk]
      inv_mem' := by
        rintro x ⟨ψ, k, hx, hk, hψ⟩
        refine ⟨ψ⁻¹, k.symm, by rw [map_inv, hx], fun z => k.injective ?_, homotopic_symm hψ⟩
        rw [k.apply_symm_apply, hk, k.apply_symm_apply] }
  obtain ⟨c, hc, hband⟩ := exists_symmetricChain o
  choose e he hp hcore k hk hcont hhom using hband
  have hS : IsSurfaceOfType 2 0 S.carrier := isSurfaceOfType 2
  have hsys : _root_.Surface.IsHumphriesSystem 2 fun i => ((he i).parallel 0).range := by
    rwa [show (fun i => ((he i).parallel 0).range) = c from funext hcore]
  obtain ⟨c', hmeet, hdisj, -, hcls⟩ := hsys.exists_isTransverse (S := S)
  have hH : H = ⊤ := _root_.Surface.DehnLickorish.eq_top_of_system (by norm_num) hS H c' hmeet
    hdisj fun i hi b hb hpos hr => by
      rw [← hcls i hi (e i) b (he i) hb (hp i) hpos rfl hr]
      exact ⟨Band.twistDiffeo o (he i) 1, k i, rfl, hk i, (hhom i).symm⟩
  obtain ⟨ψ, k, hψ, hk, hψk⟩ := hH ▸ Subgroup.mem_top (MappingClassGroup.mk S.orientation ∅ φ)
  exact ⟨k, hk, (QuantumRep.homotopic_of_mk_eq hψ.symm).trans hψk⟩

/-- **Symmetric representatives.** A homeomorphism of the standard surface of genus two which
preserves the orientation is homotopic to one that commutes with the half turn. -/
theorem exists_commute_homotopic (o : Manifold.Orientation (𝓡 2) (Surface 2))
    {h : Surface 2 ≃ₜ Surface 2} (hh : o.HomeomorphPreserves o h) :
    ∃ k : Surface 2 ≃ₜ Surface 2, (∀ x, k (halfTurn 2 x) = halfTurn 2 (k x)) ∧
      (h : C(Surface 2, Surface 2)).Homotopic (k : C(Surface 2, Surface 2)) := by
  have : ConnectedSpace (Surface 2) := (isSurfaceOfType 2).connectedSpace
  obtain ⟨Φ, F, hF, hF0, hF1⟩ := exists_diffeomorph_areIsotopic h
  -- the diffeomorphism preserves the orientation
  have hlev : ∀ (t : I) y, (F.symm (t, y)).1 = t := fun t y => by
    rw [← hF (F.symm (t, y)), F.apply_symm_apply]
  have hiso : Homeomorph.IsotopicThrough ⊤ (h.symm * Φ.toHomeomorph) 1 := by
    refine (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun z => h.symm (F z).2,
      h.symm.continuous.comp (continuous_snd.comp F.continuous)⟩,
      fun x => by simp [hF0], fun x => by simp [hF1], fun t =>
      ⟨{ toFun := fun x => h.symm (F (t, x)).2
         invFun := fun y => (F.symm (t, h y)).2
         left_inv := fun x => by
           dsimp only
           rw [Homeomorph.apply_symm_apply, show (t, (F (t, x)).2) = F (t, x) from
             Prod.ext (hF (t, x)).symm rfl, F.symm_apply_apply]
         right_inv := fun y => by
           dsimp only
           rw [show (t, (F.symm (t, h y)).2) = F.symm (t, h y) from
             Prod.ext (hlev _ _).symm rfl, F.apply_symm_apply, Homeomorph.symm_apply_apply]
         continuous_toFun := by fun_prop
         continuous_invFun := by fun_prop }, trivial, fun x => rfl⟩⟩ :
      Homeomorph.IsotopicThrough ⊤ (1 : Surface 2 ≃ₜ Surface 2)
        (h.symm * Φ.toHomeomorph)).symm
  have hΦ : Φ.toHomeomorph ∈ _root_.Surface.homeoGroup o (∅ : Set (Surface 2)) := by
    have h1 := (_root_.Surface.isotopicThrough_homeoGroup_of_top (o := o) hiso).mem_left
    have h2 := mul_mem (_root_.Surface.mem_homeoGroup_empty hh) h1
    rwa [show h * (h.symm * Φ.toHomeomorph) = Φ.toHomeomorph from
      Homeomorph.ext fun x => h.apply_symm_apply _] at h2
  have htop := (o.homeomorphPreserves_toOther_iff o Φ.toHomeomorph).2 hΦ.1
  let φ : markedDiffeomorphismGroup o.toOther (∅ : Set (Surface 2)) :=
    ⟨Φ.toHomeomorph, ⟨Φ.contMDiff, Φ.symm.contMDiff⟩, fun x => htop.preservesOrientation
      (Φ.mdifferentiable (by simp) x) (bijective_differential_of_leftInverse
        (Φ.mdifferentiable (by simp) x) (Φ.symm.mdifferentiable (by simp) _) Φ.left_inv),
      image_empty _⟩
  obtain ⟨k, hk, hkh⟩ := exists_commute_homotopic_diffeo o.toOther φ
  refine ⟨k, hk, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun z => (F z).2
    continuous_toFun := continuous_snd.comp F.continuous
    map_zero_left := fun z => congrArg Prod.snd (hF0 z)
    map_one_left := fun z => congrArg Prod.snd (hF1 z) }⟩ hkh⟩

end Canon.StandardSurface
