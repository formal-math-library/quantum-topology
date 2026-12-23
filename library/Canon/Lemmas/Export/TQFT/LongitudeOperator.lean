/-
Adding a longitude above a link is an operator of the state spaces of standard handlebodies.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Export.TQFT.LongitudeBand
import Canon.Lemmas.Export.TQFT.SlabSqueeze

/-!
# The operator of a longitude

Lowering the tops of the slabs and putting a fixed longitude in the space so gained is a linear
map of the skein module.  It sends a link to the link with a longitude above it and carries the
radical of the pairing into itself.

## Main results

* `Export.exists_longitude_operator`: adding a longitude round a hole is an operator of the state
  space.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Export

open SlabSqueeze LongitudeBand

namespace LongitudeOperator

variable {genera : List ℕ} {k : Fin genera.length} {j : Fin (genera.get k)} {R : Type*}
  [CommRing R] {A : Rˣ}

theorem height_one (h : ℕ) : height 1 (2 * h + 1) = 2 * h + 3 / 4 := by
  rw [height_two_mul_add_one, drop_one]
  ring

/-- The squeeze carries a band to the band at the moved heights. -/
theorem squeeze_image_rim (u lo hi : ℝ) :
    squeeze u '' rim k j lo hi = rim k j (height u lo) (height u hi) := by
  have key : ∀ p : EuclideanSpace ℝ (Fin 3),
      squeeze u p ∈ rim k j (height u lo) (height u hi) ↔ p ∈ rim k j lo hi := fun p => by
    show _ ∧ ‖spacePlaneCoord (squeeze u p) - _‖ = _ ↔ _ ∧ ‖spacePlaneCoord p - _‖ = _
    rw [squeeze_two, spacePlaneCoord_squeeze]
    exact and_congr_left' (and_congr (strictMono_height u).le_iff_le
      (strictMono_height u).le_iff_le)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (key p).2 hp
  · intro hq
    refine ⟨unsqueeze u q, (key _).1 ?_, squeeze_unsqueeze u q⟩
    rwa [squeeze_unsqueeze]

variable {C₀ : FramedLink (𝓡 3) (standardHandlebodies genera)}
  (hC₀ : Subtype.val '' (C₀ : Set (standardHandlebodies genera)) =
    rim k j (2 * (k : ℕ) + 13 / 16) (2 * (k : ℕ) + 15 / 16))

include hC₀

theorem squeeze_notMem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardHandlebodies genera) :
    squeeze 1 x ∉ Subtype.val '' (C₀ : Set (standardHandlebodies genera)) := by
  rw [hC₀]
  rintro ⟨hq, -⟩
  have h := squeeze_mem_slab 1 hx (m := (k : ℕ)) ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [drop_one] at h
  linarith [h.2, hq.1]

theorem disjoint_range_squeeze :
    Disjoint (range (squeezeHandlebodies (genera := genera) 1))
      (C₀ : Set (standardHandlebodies genera)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hx
  exact squeeze_notMem hC₀ x.2 ⟨_, hx, rfl⟩

variable (R A) in
/-- A link with a longitude above it is isotopic to the squeezed link with the fixed one. -/
theorem unionRight_mk_eq {L W : FramedLink (𝓡 3) (standardHandlebodies genera)}
    (hW : IsLongitudeAddition k j L W) :
    SkeinModule.unionRight (standardHandlebodiesOrientation genera)
        (standardHandlebodiesOrientation genera) R A (squeezeHandlebodies 1) C₀
        (SkeinModule.mk _ R A L) =
      SkeinModule.mk (standardHandlebodiesOrientation genera) R A W := by
  set o := standardHandlebodiesOrientation genera
  obtain ⟨C, h, w, ⟨hw, hlo, hhi, hC⟩, habove, hWs⟩ := hW
  have hq := contMDiff_squeezeHandlebodies_apply (genera := genera) 1
  have hqi := injective_squeezeHandlebodies (genera := genera) 1
  have hqo := preserves_squeezeHandlebodies (genera := genera) 1
  have hfam := LinearMap.congr_fun (SkeinModule.map_eq_of_family (o := o) (o' := o) (R := R)
    (A := A) (G := fun u => squeezeHandlebodies (genera := genera) u)
    contMDiff_squeezeHandlebodies (fun u _ => injective_squeezeHandlebodies u)
    fun u _ => preserves_squeezeHandlebodies u) (SkeinModule.mk o R A W)
  rw [squeezeHandlebodies_zero, SkeinModule.map_id, LinearMap.id_apply,
    SkeinModule.map_mk hq hqi hqo] at hfam
  rw [hfam, SkeinModule.unionRight_mk hq hqi hqo (disjoint_range_squeeze hC₀)]
  refine (SkeinModule.mk_eq_of_isotopic o R A (isotopicB_of_rim k j
    (L := L.map (squeezeHandlebodies 1))
    (lo₀ := height 1 (h - w)) (hi₀ := height 1 (h + w))
    (lo₁ := 2 * (k : ℕ) + 13 / 16) (hi₁ := 2 * (k : ℕ) + 15 / 16)
    ?_ (strictMono_height 1 (by linarith)) ?_ (by linarith) (by linarith) (by linarith) ?_ ?_
    ?_)).symm
  · exact (height_mem_slab 1 ⟨hlo, by linarith⟩).1
  · have := (height_mem_slab 1 (m := (k : ℕ)) ⟨by linarith, hhi⟩).2
    rw [drop_one] at this
    linarith
  · intro x hx hslab
    replace hx : x ∈ ((L.map (squeezeHandlebodies 1) :
        FramedLink (𝓡 3) (standardHandlebodies genera)) : Set (standardHandlebodies genera)) := hx
    rw [FramedLink.coe_map hq hqi hqo] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hy2, hlt⟩ := squeeze_mem_slab 1 y.2 hslab
    rw [drop_one] at hlt
    show squeeze 1 y 2 < _ ∧ squeeze 1 y 2 < _
    refine ⟨?_, by linarith⟩
    rw [squeeze_two]
    exact strictMono_height 1 (habove y hy hy2)
  · have hC' : Subtype.val '' (squeezeHandlebodies 1 '' (C : Set (standardHandlebodies genera))) =
        rim k j (height 1 (h - w)) (height 1 (h + w)) := by
      rw [← squeeze_image_rim, show rim k j (h - w) (h + w) = _ from hC.symm, image_image,
        image_image]
      rfl
    rw [FramedLink.coe_map hq hqi hqo, FramedLink.coe_map hq hqi hqo, hWs, image_union,
      image_union, hC']
  · rw [FramedLink.coe_map_union hq hqi hqo L (disjoint_range_squeeze hC₀), image_union, hC₀,
      FramedLink.coe_map hq hqi hqo]

variable (R A) in
/-- The operator keeps the radical: a link outside, moved up, is again a link outside. -/
theorem radical_le_comap :
    StandardStateSpace.radical genera R A ≤ (StandardStateSpace.radical genera R A).comap
      (SkeinModule.unionRight (standardHandlebodiesOrientation genera)
        (standardHandlebodiesOrientation genera) R A (squeezeHandlebodies 1) C₀) := by
  intro x hx
  simp only [Submodule.mem_comap, StandardStateSpace.radical, Submodule.mem_iInf,
    LinearMap.mem_ker] at hx ⊢
  intro V hV
  set M := StandardStateSpace.linkWith genera V hV C₀ with hM
  have hU : ContMDiff (𝓡 3) (𝓡 3) ∞ (unsqueeze 1) := (contDiff_unsqueeze 1).contMDiff
  have hS : ContMDiff (𝓡 3) (𝓡 3) ∞ (squeeze 1) := (contDiff_squeeze_apply 1).contMDiff
  set V' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := M.map (unsqueeze 1)
  have hV' : (V' : Set (EuclideanSpace ℝ (Fin 3))) = unsqueeze 1 '' (M : Set _) :=
    FramedLink.coe_map hU (injective_unsqueeze 1) (preserves_unsqueeze 1) M
  have hd : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (V' : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hV', Set.disjoint_left]
    rintro _ hxH ⟨q, hq, rfl⟩
    rw [hM, StandardStateSpace.coe_linkWith rfl] at hq
    rcases hq with hq | hq
    · exact squeeze_notMem hC₀ hxH (by rwa [squeeze_unsqueeze])
    · exact Set.disjoint_left.1 hV (by simpa [squeeze_unsqueeze] using squeeze_mem 1 hxH) hq
  have key : (StandardStateSpace.pairing genera R A V hV).comp
      (SkeinModule.unionRight (standardHandlebodiesOrientation genera)
        (standardHandlebodiesOrientation genera) R A (squeezeHandlebodies 1) C₀) =
      (SkeinModule.map (Manifold.Orientation.euclidean 3) (Manifold.Orientation.euclidean 3) R A
        (squeeze 1)).comp (StandardStateSpace.pairing genera R A V' hd) := by
    refine SkeinModule.hom_ext _ R A fun L => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      SkeinModule.unionRight_mk (contMDiff_squeezeHandlebodies_apply 1)
        (injective_squeezeHandlebodies 1) (preserves_squeezeHandlebodies 1)
        (disjoint_range_squeeze hC₀), StandardStateSpace.pairing_mk, StandardStateSpace.pairing_mk]
    refine (SkeinModule.map_mk_of_coe_eq hS (injective_squeeze 1) (preserves_squeeze 1) ?_).symm
    rw [StandardStateSpace.coe_linkWith rfl, StandardStateSpace.coe_linkWith hV', image_union,
      hM, StandardStateSpace.coe_linkWith rfl,
      FramedLink.coe_map_union (contMDiff_squeezeHandlebodies_apply 1)
        (injective_squeezeHandlebodies 1) (preserves_squeezeHandlebodies 1) L
        (disjoint_range_squeeze hC₀), image_union, union_assoc]
    simp only [image_image, squeeze_unsqueeze, image_id']
    rfl
  have := LinearMap.congr_fun key x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx _ hd, map_zero] at this
  exact this

end LongitudeOperator

/-- Adding a longitude round a hole is an operator of the state space of standard handlebodies. -/
theorem exists_longitude_operator (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ)
    (k : Fin genera.length) (j : Fin (genera.get k)) :
    ∃ T : Module.End R (StandardStateSpace genera R A),
      ∀ L W : FramedLink (𝓡 3) (standardHandlebodies genera),
        IsLongitudeAddition k j L W →
        T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W := by
  obtain ⟨C₀, hC₀⟩ := exists_rim k j (lo := 2 * (k : ℕ) + 13 / 16)
    (hi := 2 * (k : ℕ) + 15 / 16) (by linarith) (by linarith) (by linarith)
  refine ⟨Submodule.mapQ _ _ _ (LongitudeOperator.radical_le_comap R A hC₀), fun L W h => ?_⟩
  exact congrArg Submodule.Quotient.mk (LongitudeOperator.unionRight_mk_eq R A hC₀ h)

end Export

end
