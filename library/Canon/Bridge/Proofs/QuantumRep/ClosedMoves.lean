/-
The word of twists in the handles moves a link modulo the radical.
-/
import Canon.Bridge.Proofs.QuantumRep.NullSkein
import Canon.Bridge.Proofs.QuantumRep.NullSkeinMap
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Surface.ClosedFamilySetting
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.TorusTwelfthRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Handle.WordMoves

/-!
# The word of twists in the handles, on skeins modulo the radical

At large odd levels every power of the word of twists in the handles of the closed surface moves
an operator of the surface with marked points on the far side.  By linearity it moves the operator
of one link avoiding the points.  A difference of two links that lies in the radical vanishes in
every embedding into space, in either part of the library, and so is a null skein; hence that link and its
image differ modulo the radical.

## Main results

* `QuantumRep.exists_avoiding_moved_of_operator_moved`: a moved operator of a punctured surface
  gives a link off the punctures moved modulo the radical.
* `QuantumRep.exists_forall_handleWord_moves_avoiding`: the word of twists in the handles.
-/

open Set Function Module
open scoped Manifold ContDiff
open Skein.OtherBridge Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction

noncomputable section

namespace QuantumRep

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ)

/-- If a power of a diffeomorphism moves, as an operator, a skein of the surface punctured at `P`,
then it moves a link off `P` modulo the radical, provided homomorphisms from the skein modules of
the other part of the library to ours thicken links. -/
theorem exists_avoiding_moved_of_operator_moved
    {P : Finset S} (f : Surface.diffeoGroup o (∅ : Set S))
    (h : ∃ x ∈ range (Canon.QuantumRep.fillOperator o.toOther ℂ A (P := P)),
      Canon.quantumRepresentation o.toOther ℂ A
        (Canon.MappingClassGroup.mk _ ∅ (Surface.diffeoGroupEquivOther o ∅ f)) x ≠ x) :
    ∃ K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      Disjoint (shadow K) ((P : Set S) ×ˢ univ) ∧
      shadow K' = Prod.map (f : S ≃ₜ S) id '' shadow K ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o
          (punctured (∅ : Set S)))) ℂ A K - Skein.SkeinModule.mk (Skein.thickenedOrientation
          (Manifold.Orientation.restrictOpens o (punctured (∅ : Set S)))) ℂ A K' ∉ radical
          (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (∅ : Set
          S)))) A := by
  by_contra hcon
  obtain ⟨x, ⟨y, rfl⟩, hne⟩ := h
  apply hne
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  let F₀ := punctured (∅ : Set S)
  let o₀ := o.restrictOpens F₀
  let fo := (Surface.diffeoGroupEquivOther o ∅ f)
  have hfs : ContMDiff (𝓡 2) (𝓡 2) ∞ (f : S ≃ₜ S) := Surface.contMDiff_of_mem_diffeoGroup f.2
  have hfP : (f : S ≃ₜ S) '' (∅ : Set S) = ∅ := image_empty _
  let w : F₀ → S := Subtype.val
  have hw : ContMDiff (𝓡 2) (𝓡 2) ∞ w := contMDiff_subtype_val
  have hwi : Injective w := Subtype.val_injective
  have hwo : Canon.IsOrientationPreserving o₀.toOther o.toOther w :=
    (o₀.preserves_toOther_iff o w).2 (o.restrictOpens_preserves F₀)
  let i : Canon.QuantumRep.puncturedOpens P → F₀ := fun p => ⟨p, mem_punctured_empty (p : S)⟩
  have hi : ContMDiff (𝓡 2) (𝓡 2) ∞ i :=
    (ContMDiff.subtypeVal_comp_iff F₀ _).1 contMDiff_subtype_val
  have hii : Injective i := fun p q e => Subtype.ext (congrArg w e :)
  have hio : Canon.IsOrientationPreserving
      (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) o₀.toOther i := fun p =>
    Canon.PreservesOrientationAt.of_comp_left (hwo (i p))
      (o.toOther.isOrientationPreserving_restrict _ p)
      (hw.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) _)
  let G : F₀ → F₀ := puncturedHomeo (f : S ≃ₜ S) hfP
  have hG : ContMDiff (𝓡 2) (𝓡 2) ∞ G := contMDiff_puncturedHomeo _ hfP hfs
  have hGi : Injective G := (puncturedHomeo (f : S ≃ₜ S) hfP).injective
  have hGo' : o₀.Preserves o₀ G := preserves_puncturedHomeo o _ hfP hfs f.2.1.1.2.2
  have hGo : Canon.IsOrientationPreserving o₀.toOther o₀.toOther G :=
    (o₀.preserves_toOther_iff o₀ G).2 hGo'
  -- each link off the punctures is fixed as an operator of the thickened surface
  have key : ∀ z : Canon.SkeinAlgebra (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A,
      Canon.SkeinAlgebra.inducedMap ℂ A hi hii hio z -
        Canon.SkeinAlgebra.inducedMap ℂ A hG hGi hGo
          (Canon.SkeinAlgebra.inducedMap ℂ A hi hii hio z) ∈
      Canon.QuantumRep.nullSkeinIdeal o₀.toOther ℂ A := by
    intro z
    induction z using Canon.SkeinAlgebra.induction_on with
    | h0 => simp only [map_zero, sub_zero]; exact Submodule.zero_mem _
    | hadd a b ha hb =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    | hmk r L =>
      rw [map_smul, map_smul, ← smul_sub]
      refine Submodule.smul_of_tower_mem _ r ?_
      set L₁ := L.map (Canon.Skein.contMDiff_thicken hi) (hii.prodMap injective_id)
        (Canon.Skein.isOrientationPreserving_thicken hi hio).injective_mfderiv with hL₁
      set L₂ := L₁.map (Canon.Skein.contMDiff_thicken hG) (hGi.prodMap injective_id)
        (Canon.Skein.isOrientationPreserving_thicken hG hGo).injective_mfderiv with hL₂
      rw [Canon.SkeinAlgebra.inducedMap_mk, Canon.SkeinAlgebra.inducedMap_mk]
      refine mem_nullSkeinIdeal_of_forall_unionMap_eq_zero o₀ A
        fun j hj hji hjo K₀ hK₀ V hV hK₀V hjV => ?_
      set M₁ := L₁.map contMDiff_fromThickening fromThickening_injective
        (isOrientationPreserving_fromThickening o₀).injective_mfderiv
      let U : Set (F₀ × ℝ) := (Prod.map w id) ⁻¹' (((P : Set S) ×ˢ univ)ᶜ)
      have hU : IsOpen U := ((P.finite_toSet.isClosed.prod isClosed_univ).isOpen_compl).preimage
        (continuous_subtype_val.prodMap continuous_id)
      have hMU : M₁.image ⊆ U := by
        rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map]
        rintro _ ⟨_, ⟨⟨p, t⟩, -, rfl⟩, rfl⟩ ⟨hp, -⟩
        exact p.2 hp
      obtain ⟨K, hKU, hK⟩ := exists_linkClass_eq_subset M₁ hU hMU
      have hts := contMDiff_thickenedHomeo (f : S ≃ₜ S) hfP hfs
      have hto := preserves_thickenedHomeo o (f : S ≃ₜ S) hfP hfs f.2.1.1.2.2
      have hto' : Canon.IsOrientationPreserving (Skein.thickenedOrientation
          (Manifold.Orientation.restrictOpens o (punctured (∅ : Set S)))).toOther
          (Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (∅ : Set
          S)))).toOther
          (thickenedHomeo (f : S ≃ₜ S) hfP) :=
        ((Skein.thickenedOrientation (Manifold.Orientation.restrictOpens o (punctured (∅ : Set
            S)))).preserves_toOther_iff (Skein.thickenedOrientation
            (Manifold.Orientation.restrictOpens o (punctured (∅ : Set S)))) _).2 hto
      have hmap := linkClass_map hts (thickenedHomeo (f : S ≃ₜ S) hfP).injective hto
        hto'.injective_mfderiv (fun _ _ => BoundarylessManifold.isInteriorPoint) hK
      have hd : Disjoint (shadow (I := 𝓡 2) K) ((P : Set S) ×ˢ univ) := by
        rw [Set.disjoint_left]
        rintro _ ⟨q, hq, rfl⟩
        exact hKU hq
      have hK' : shadow (I := 𝓡 2) (K.map (thickenedHomeo (f : S ≃ₜ S) hfP)) =
          Prod.map (f : S ≃ₜ S) id '' shadow K := by
        unfold shadow
        rw [Skein.FramedLink.coe_map hts (thickenedHomeo (f : S ≃ₜ S) hfP).injective hto]
        exact image_thickenedHomeo _ hfP _
      have hrad := not_not.1 fun hnot => hcon ⟨K, _, hd, hK', hnot⟩
      let Ψ := skeinModuleEquiv (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin ℂ A
      have hΨ := skeinModuleEquiv_mk (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin
        ℂ A
      obtain ⟨W, hW, hWeq⟩ := exists_unionRight_mk_eq_of_hom Ψ.toLinearMap hΨ hj hji hjo K₀ hK₀
        hV hK₀V hjV
      refine Ψ.injective ((Eq.trans ?_ ((mem_radical_iff.1 hrad) j W hj hji
        ((Manifold.Orientation.preserves_toOther_iff _ _ j).1 hjo) hW)).trans Ψ.map_zero.symm)
      rw [map_sub, ← hWeq M₁ K hK, ← hWeq _ _ hmap, ← map_sub, ← map_sub]
      refine congrArg _ (congrArg _ ?_)
      show Canon.SkeinModule.map ℂ A contMDiff_fromThickening fromThickening_injective
          (isOrientationPreserving_fromThickening o₀)
          (Canon.SkeinModule.mk _ ℂ A L₁ - Canon.SkeinModule.mk _ ℂ A L₂) = _
      refine Eq.symm (Eq.trans ?_ (map_sub _ _ _).symm)
      refine congrArg₂ (· - ·) (Canon.SkeinModule.map_mk ..).symm ?_
      rw [Canon.SkeinModule.map_mk]
      refine (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
        (Canon.FramedLink.isIsotopic_of_support_eq ?_))
      simp only [M₁, L₂, Canon.FramedLink.support_map, image_image]
      refine image_congr fun v _ => ?_
      rw [← tangentMap_comp_at v (hts.mdifferentiableAt (by simp))
          (contMDiff_fromThickening.mdifferentiableAt (by simp)),
        ← tangentMap_comp_at v (contMDiff_fromThickening.mdifferentiableAt (by simp))
          ((Canon.Skein.contMDiff_thicken hG).mdifferentiableAt (by simp))]
      rfl
  have hnull := inducedMap_mem_nullSkeinIdeal hw hwi hwo (key y)
  rw [map_sub, ← Canon.SkeinAlgebra.map_map hw hwi hwo hi hii hio,
    ← Canon.SkeinAlgebra.map_map hw hwi hwo hG hGi hGo] at hnull
  refine (Ideal.Quotient.eq.2 ?_).symm
  convert hnull using 2
  · rfl
  · rw [Canon.SkeinAlgebra.map_map hw hwi hwo hG hGi hGo]
    exact ((Canon.SkeinAlgebra.map_map fo.2.1.1 (fo : S ≃ₜ S).injective fo.2.2.1 hw hwi hwo
      (Canon.SkeinAlgebra.inducedMap ℂ A hi hii hio y)).trans
      (congrArg _ (Canon.SkeinAlgebra.map_map hw hwi hwo hi hii hio y).symm)).symm.trans
        (Canon.SkeinAlgebra.map_map hw hwi hwo hG hGi hGo _)

variable {g : ℕ}

/-- At large odd levels every power of the word of twists in the handles moves, modulo the
radical, a link that avoids given points on the far side. -/
theorem exists_forall_handleWord_moves_avoiding
    (hg : 2 ≤ g) (k : ℕ → ℤ) (hk : 0 < k 0) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∀ P : Finset (Surface g), (∀ q ∈ P, 2 ≤ incl q 1) →
      ∀ f : Surface.diffeoGroup (closedModelOrientation g) (∅ : Set (Surface g)),
        ⇑(f : Surface g ≃ₜ Surface g) = handleWord g k g → ∀ m : ℕ, 0 < m →
        ∃ K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (Surface g)) × ℝ),
          Disjoint (shadow K) ((P : Set (Surface g)) ×ˢ univ) ∧
          shadow K' = Prod.map (((f ^ m : Surface.diffeoGroup (closedModelOrientation g)
            (∅ : Set (Surface g))) : Surface g ≃ₜ Surface g)) id '' shadow K ∧
          Skein.SkeinModule.mk (Skein.thickenedOrientation
              ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) ℂ A K -
            Skein.SkeinModule.mk (Skein.thickenedOrientation
              ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) ℂ A K' ∉
            radical (Skein.thickenedOrientation
              ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) A := by
  obtain ⟨r₀, hr⟩ := Canon.QuantumRep.exists_forall_handleWord_moves hg k hk
  refine ⟨r₀, fun r hr₀ hodd A hA P hP f hf m hm => ?_⟩
  refine exists_avoiding_moved_of_operator_moved _ A (f ^ m) ?_
  obtain ⟨x, hx, hne⟩ := hr r hr₀ hodd A hA P hP
    (Surface.diffeoGroupEquivOther (closedModelOrientation g) ∅ f) hf m hm
  refine ⟨x, hx, ?_⟩
  rwa [map_pow, map_pow, map_pow]

end QuantumRep
