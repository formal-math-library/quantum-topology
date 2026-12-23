/-
The piece of a punctured disc at a loop round the puncture.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.PunctureLoops
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.StableMappingClass.NonseparatingCurve.CollarBasis

/-!
# The piece at a circle

An element that goes once round the unit circle of a punctured disc, up to a path, fixes the piece
of the disc at that path and generates what fixes it.

## Main results

* `CyclicSurgery.exists_piece_of_representsLoop`
-/

noncomputable section

open Set Metric Function Topology Canon MulAction FundamentalGroup
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

/-- **The piece at a circle round a puncture.** -/
theorem exists_piece_of_representsLoop {S : Type*} [TopologicalSpace S] {P : Set S} {d : ℂ → S}
    (hd : IsOpenEmbedding d) (hd0 : d 0 ∈ P) (hdP : range d ∩ P ⊆ {d 0}) {x₀ : (Pᶜ : Set S)}
    {g : FundamentalGroup (Pᶜ : Set S) x₀} {f : C(Circle, (Pᶜ : Set S))}
    (hf : ∀ u, (f u : S) = d u) (hg : RepresentsLoop g f) :
    ∃ v : Piece x₀ (Subtype.val ⁻¹' range d : Set (Pᶜ : Set S)), g • v = v ∧
      ∀ h, h • v = v → h ∈ Subgroup.zpowers g := by
  obtain ⟨r, hr⟩ := hg
  let k := planeMap hd hdP
  let inc : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun u => ⟨u, Circle.coe_ne_zero u⟩, by fun_prop⟩
  have hinc : (inc 1 : ℂ) = 1 := Circle.coe_one
  obtain rfl : f = k.comp inc := ContinuousMap.ext fun u => Subtype.ext (hf u)
  let Ψ : FundamentalGroup {z : ℂ // z ≠ 0} (inc 1) →* FundamentalGroup (Pᶜ : Set S) x₀ :=
    (fundamentalGroupMulEquivOfPath r.symm).toMonoidHom.comp (FundamentalGroup.map k (inc 1))
  have hΨ : ∀ a : FundamentalGroup {z : ℂ // z ≠ 0} (inc 1),
      Ψ a = FundamentalGroup.fromPath ((qmk r).trans ((a.toPath.map k).trans (qmk r).symm)) := by
    intro a
    show (qmk r.symm).symm.trans ((a.toPath.map k).trans (qmk r.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_symm]
  -- the unit circle generates the group of the punctured plane
  let rad : C({z : ℂ // z ≠ 0}, Circle) :=
    ⟨fun z => ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀ fun z =>
        norm_ne_zero_iff.2 z.2).smul continuous_subtype_val).subtype_mk _⟩
  have hrad : rad (inc 1) = 1 := Circle.ext <| by
    show ((‖((1 : Circle) : ℂ)‖⁻¹ : ℝ) • ((1 : Circle) : ℂ)) = ((1 : Circle) : ℂ)
    simp
  have hhom : (inc.comp rad).HomotopicRel (ContinuousMap.id _) {inc 1} :=
    ⟨{ toFun := fun p => ⟨((1 - (p.1 : ℝ)) * ‖(p.2 : ℂ)‖⁻¹ + p.1) • (p.2 : ℂ), by
         refine smul_ne_zero (ne_of_gt ?_) p.2.2
         have := inv_pos.2 (norm_pos_iff.2 p.2.2)
         rcases p.1.2.1.lt_or_eq with h | h
         · nlinarith [p.1.2.2]
         · rw [← h]; simpa⟩
       continuous_toFun := by
         refine Continuous.subtype_mk (Continuous.smul (Continuous.add (Continuous.mul
           (by fun_prop) ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
             fun p => norm_ne_zero_iff.2 p.2.2)) (by fun_prop)) (by fun_prop)) _
       map_zero_left := fun z => Subtype.ext (by
         show ((1 - ((0 : I) : ℝ)) * ‖(z : ℂ)‖⁻¹ + ((0 : I) : ℝ)) • (z : ℂ) =
           (‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)
         simp)
       map_one_left := fun z => Subtype.ext (by simp)
       prop' := fun s z hz => by
         rw [mem_singleton_iff.1 hz]
         refine Subtype.ext ?_
         show ((1 - (s : ℝ)) * ‖((1 : Circle) : ℂ)‖⁻¹ + (s : ℝ)) • ((1 : Circle) : ℂ) =
           (‖((1 : Circle) : ℂ)‖⁻¹ : ℝ) • ((1 : Circle) : ℂ)
         simp }⟩
  have hgen : ∀ a, a ∈ Subgroup.zpowers
      (FundamentalGroup.map inc 1 (circleClass (ContinuousMap.id Circle))) := fun a => by
    have h := DFunLike.congr_fun ((mapOfEq_comp rad inc hrad rfl (congrArg inc hrad)).trans
      (mapOfEq_eq_id_of_homotopicRel hhom _)) a
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, mapOfEq_rfl_apply] at h
    obtain ⟨n, hn⟩ := StableMappingClass.forall_mem_zpowers_circleClass_id (mapOfEq rad hrad a)
    refine ⟨n, ?_⟩
    exact ((map_zpow (FundamentalGroup.map inc 1) _ n).symm.trans (congrArg _ hn)).trans h
  have hgΨ : g = Ψ (FundamentalGroup.map inc 1 (circleClass (ContinuousMap.id Circle))) := by
    refine ((fundamentalGroupMulEquivOfPath_symm_apply r g).symm.trans (congrArg _ hr)).trans ?_
    rfl
  have hrange : (k.comp inc) 1 ∈ (Subtype.val ⁻¹' range d : Set (Pᶜ : Set S)) :=
    ⟨1, (hf 1).symm ▸ by rw [Circle.coe_one]⟩
  refine ⟨Piece.of hrange (qmk r), ?_, fun h hh => ?_⟩
  · rw [hgΨ]
    generalize FundamentalGroup.map inc 1 (circleClass (ContinuousMap.id Circle)) = a
    rw [← mem_stabilizer_iff, ← inv_mem_iff, mem_stabilizer_iff, Piece.smul_of, inv_inv]
    induction a using Path.Homotopic.Quotient.ind with | mk ζ => ?_
    symm
    rw [Piece.of_eq_of_iff]
    refine ⟨ζ.map k.continuous, fun t => mem_range_self _, ?_⟩
    rw [hΨ, Path.Homotopic.Quotient.mk_map]
    show (((qmk r).trans (((qmk ζ).map k).trans (qmk r).symm))).trans (qmk r) = _
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  · rw [Piece.smul_of, Piece.of_eq_of_iff] at hh
    obtain ⟨η, hη, hq⟩ := hh
    obtain ⟨z, ζ, hz, hζ⟩ := exists_planeLoop hd hd0 η.symm fun t => hη _
    obtain rfl : z = inc 1 := Subtype.ext (hd.injective hz)
    have hζη : ζ.map k.continuous = η.symm := Path.ext (funext fun t => Subtype.ext (hζ t))
    rw [← inv_mem_iff]
    obtain ⟨n, hn⟩ := hgen (FundamentalGroup.fromPath (qmk ζ))
    refine ⟨n, ?_⟩
    show g ^ n = h⁻¹
    rw [hgΨ, ← map_zpow]
    rw [show (FundamentalGroup.map inc 1 (circleClass (ContinuousMap.id Circle))) ^ n =
      FundamentalGroup.fromPath (qmk ζ) from hn, hΨ]
    show (qmk r).trans (((qmk ζ).map k).trans (qmk r).symm) = h⁻¹.toPath
    rw [← Path.Homotopic.Quotient.mk_map, hζη, Path.Homotopic.Quotient.mk_symm]
    have hc := congrArg (fun p => p.trans ((qmk η).symm.trans (qmk r).symm)) hq
    simp only [← Path.Homotopic.Quotient.trans_assoc] at hc
    simp only [Path.Homotopic.Quotient.trans_assoc] at hc ⊢
    rw [hc]
    simp [← Path.Homotopic.Quotient.trans_assoc (qmk η)]

end CyclicSurgery

end
