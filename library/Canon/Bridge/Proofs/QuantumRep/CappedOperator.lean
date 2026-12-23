/-
Infinite order on a bordered surface with colour zero, detected in the capped surface.
-/
import Canon.Bridge.Proofs.QuantumRep.CappedBoundaryCurve
import Canon.Bridge.Proofs.Surface.CappingPush
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition

/-!
# The operator space at colour zero of a capped surface

At colour `0` on every circle the operator space of a bordered surface maps to the skeins of the
capped surface modulo the radical, and every framed link of the capped surface missing the centres
comes from the bordered surface.

## Main results

* `QuantumRep.Capping.map_mem_radical_of_mem_relations`, `QuantumRep.Capping.exists_map_mk_eq`.
* `QuantumRep.not_isOfFinOrder_rep_of_capping`: if no power of the capped map fixes the skeins
  off the centres modulo the radical, the bordered class acts with infinite order.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
      [IsManifold (𝓡 2) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X} {n : ℕ}

/-- The relations of colour `0` of the bordered surface go into the radical of the capped
surface. -/
theorem Capping.map_mem_radical_of_mem_relations (κ : Capping S X n) (hκ : o.Preserves o' κ.map)
    (A : ℂˣ) {x : Skein.SkeinModule
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A}
    (hx : x ∈ relations
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A (fun _ => 0) 0) :
    Skein.SkeinModule.map _
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) ℂ A κ.thickMap x ∈
      radical (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) A := by
  obtain ⟨hG, hGi, hGo⟩ := κ.thickMap_spec hκ
  rw [relations, markedPointRelators_empty, empty_union] at hx
  refine Submodule.mem_comap.1 (SetLike.le_def.1 (sup_le (fun y hy => ?_) ?_) hx)
  · exact map_mem_radical hG hGi hGo hy
  · refine Submodule.span_le.2 fun y hy => ?_
    show _ ∈ radical _ _
    rw [κ.map_eq_zero_of_mem_boundaryRelators hκ A hy]
    exact Submodule.zero_mem _

omit [CompactSpace S] [CompactSpace X] [ConnectedSpace X] in
/-- A framed link of the capped surface missing the centres has the class of the image of a
framed link of the bordered surface. -/
theorem Capping.exists_map_mk_eq (κ : Capping S X n) (hκ : o.Preserves o' κ.map) (A : ℂˣ)
    (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set X) × ℝ))
    (hK : Disjoint (shadow K) (κ.centres ×ˢ univ)) :
    ∃ L, Skein.SkeinModule.map
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))))
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) ℂ A κ.thickMap
        (Skein.SkeinModule.mk _ ℂ A L) =
      Skein.SkeinModule.mk _ ℂ A K := by
  obtain ⟨hG, hGi, hGo⟩ := κ.thickMap_spec hκ
  obtain ⟨m, b, hb, hKb₀⟩ := K.exists_bands
  have hKb : (K : Set (punctured (∅ : Set X) × ℝ)) = Skein.bandSet b := hKb₀
  -- the push
  have hQ : IsCompact (Prod.fst '' shadow K) := by
    rw [shadow, hKb, Skein.bandSet_eq_iUnion]
    exact ((isCompact_iUnion fun i => hb.isCompact_band i).image
      (continuous_subtype_val.prodMap continuous_id)).image continuous_fst
  obtain ⟨Φ, hΦs, hΦi, hΦo, hΦ0, hΦ1⟩ := κ.exists_push o' hQ (by
    rw [disjoint_left]
    rintro _ ⟨⟨y, t⟩, hy, rfl⟩ hc
    exact disjoint_left.1 hK hy ⟨hc, trivial⟩)
  let G : ℝ → punctured (∅ : Set X) × ℝ → punctured (∅ : Set X) × ℝ := fun u =>
    Prod.map (opensMap _ _ (Φ u) fun _ => mem_punctured_empty _) id
  have hΦu : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (Φ u) := fun u =>
    hΦs.comp (contMDiff_const.prodMk contMDiff_id)
  have hGs : ∀ u, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (G u) := fun u =>
    (contMDiff_opensMap (hΦu u) _).prodMap contMDiff_id
  have hGi' : ∀ u, Injective (G u) := fun u =>
    (injective_opensMap (hΦi u) _).prodMap injective_id
  have hGo' : ∀ u, (Skein.thickenedOrientation
      (o'.restrictOpens (punctured (∅ : Set X)))).Preserves
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) (G u) := fun u =>
    Skein.preserves_prodMap_id_of_contMDiff (contMDiff_opensMap (hΦu u) _)
      (preserves_opensMap (hΦu u) (hΦo u) _)
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × (punctured (∅ : Set X) × ℝ) => G p.1 p.2 := by
    refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd)
    exact (ContMDiff.subtypeVal_comp_iff _ _).1 (hΦs.comp (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_snd))))
  have h01 := Skein.SkeinModule.map_eq_of_family (R := ℂ) (A := A) hfam (fun u _ => hGi' u)
    fun u _ => hGo' u
  have h0 : G 0 = id := funext fun p => Prod.ext (Subtype.ext (congrFun hΦ0 _)) rfl
  rw [h0, Skein.SkeinModule.map_id] at h01
  have hmkK := DFunLike.congr_fun h01 (Skein.SkeinModule.mk _ ℂ A K)
  rw [LinearMap.id_apply, Skein.SkeinModule.map_mk (hGs 1) (hGi' 1) (hGo' 1)] at hmkK
  -- pull back along the interior
  let V : TopologicalSpace.Opens S :=
    ⟨(𝓡∂ 2).interior S, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  have : BoundarylessManifold (𝓡∂ 2) V :=
    ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  let j : V × ℝ → punctured (∅ : Set X) × ℝ :=
    Prod.map (opensMap V _ κ.map fun _ => mem_punctured_empty _) id
  let ι : V × ℝ → punctured (∅ : Set S) × ℝ :=
    Prod.map (opensMap V _ id fun _ => mem_punctured_empty _) id
  have hj : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ j :=
    (contMDiff_opensMap κ.contMDiff_map _).prodMap contMDiff_id
  have hji : Injective j := (injective_opensMap κ.injective_map _).prodMap injective_id
  have hjo : (Skein.thickenedOrientation (o.restrictOpens V)).Preserves
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) j :=
    Skein.preserves_prodMap_id_of_contMDiff (contMDiff_opensMap κ.contMDiff_map _)
      (preserves_opensMap κ.contMDiff_map hκ _)
  obtain ⟨m₁, b₁, hb₁, hKb₁₀⟩ := (K.map (G 1) :
    Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set X) × ℝ)).exists_bands
  have hKb₁ : G 1 '' (K : Set (punctured (∅ : Set X) × ℝ)) = Skein.bandSet b₁ :=
    (Skein.FramedLink.coe_map (hGs 1) (hGi' 1) (hGo' 1) K).symm.trans hKb₁₀
  obtain ⟨K₀, hK₀⟩ := hb₁.exists_framedLink_image_eq hj hji
    (fun x => ⟨Skein.injective_mfderiv_of_preservesAt (hjo x),
      Skein.surjective_mfderiv_of_preservesAt (hjo x)⟩) (by
      rw [← hKb₁]
      rintro _ ⟨⟨y, t⟩, hy, rfl⟩
      obtain ⟨s, hs, hsy⟩ := hΦ1 (mem_image_of_mem _ (mem_image_of_mem Prod.fst
        (mem_image_of_mem (Prod.map Subtype.val id) hy)))
      exact ⟨(⟨s, hs⟩, t), Prod.ext (Subtype.ext hsy) rfl⟩)
  have hι : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι :=
    (contMDiff_opensMap contMDiff_id _).prodMap contMDiff_id
  have hιi : Injective ι := (injective_opensMap injective_id _).prodMap injective_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens V)).Preserves
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ι :=
    Skein.preserves_prodMap_id_of_contMDiff (contMDiff_opensMap contMDiff_id _)
      (preserves_opensMap contMDiff_id (Manifold.Orientation.Preserves.id o) _)
  refine ⟨K₀.map ι, ?_⟩
  rw [hmkK, Skein.SkeinModule.map_mk hG hGi hGo]
  refine congrArg _ (Skein.FramedLink.ext ?_)
  rw [Skein.FramedLink.coe_map hG hGi hGo, Skein.FramedLink.coe_map hι hιi hιo,
    Skein.FramedLink.coe_map (hGs 1) (hGi' 1) (hGo' 1), hKb₁, ← hK₀, image_image]
  rfl

/-- **Infinite order from the capped surface.**  Let the class of `f` on the bordered surface,
with colour `0` on every circle, extend to `F` on the capped surface.  If every power of `F`
moves, modulo the radical, some framed link missing the centres, then the quantum representation
of the class of `f` has infinite order. -/
theorem not_isOfFinOrder_rep_of_capping
    (o : Manifold.Orientation (𝓡∂ 2) S) (o' : Manifold.Orientation (𝓡 2) X)
    (κ : Capping S X n) (hκ : o.Preserves o' κ.map) (A : ℂˣ)
    (f : Surface.diffeoGroup o (∅ : Set S)) (F : Surface.diffeoGroup o' (∅ : Set X))
    (hF : ∀ x, (F : X ≃ₜ X) (κ.map x) = κ.map ((f : S ≃ₜ S) x))
    (hmove : ∀ m : ℕ, 0 < m →
      ∃ K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set X) × ℝ),
        Disjoint (shadow K) (κ.centres ×ˢ univ) ∧
        shadow K' = Prod.map (((F ^ m : Surface.diffeoGroup o' (∅ : Set X))) : X ≃ₜ X) id ''
          shadow K ∧
        Skein.SkeinModule.mk (Skein.thickenedOrientation
            (o'.restrictOpens (punctured (∅ : Set X)))) ℂ A K -
          Skein.SkeinModule.mk (Skein.thickenedOrientation
            (o'.restrictOpens (punctured (∅ : Set X)))) ℂ A K' ∉
        radical (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set X)))) A) :
    ¬ IsOfFinOrder (rep o ∅ A (fun _ => 0) 0 (QuotientGroup.mk f)) := by
  intro hfin
  obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [← repHom_apply (preservesColours_empty 0), ← map_pow, ← QuotientGroup.mk_pow,
    repHom_apply] at h1
  have hFm : ∀ k : ℕ, ∀ x, ((F ^ k : Surface.diffeoGroup o' (∅ : Set X)) : X ≃ₜ X) (κ.map x) =
      κ.map (((f ^ k : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Subgroup.coe_mul, Subgroup.coe_mul]
      show ((F ^ k : Surface.diffeoGroup o' (∅ : Set X)) : X ≃ₜ X) ((F : X ≃ₜ X) (κ.map x)) =
        κ.map (((f ^ k : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) ((f : S ≃ₜ S) x))
      rw [hF, ih]
  obtain ⟨K, K', hKc, hK', hne⟩ := hmove m hm
  obtain ⟨hG, hGi, hGo⟩ := κ.thickMap_spec hκ
  obtain ⟨L, hL⟩ := κ.exists_map_mk_eq hκ A K hKc
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image (f ^ m).2 L
  have hval := rep_mk_of_shadow (A := A) (c := fun _ => 0) (preservesColours_empty 0 _)
    (f ^ m) rfl hL'
  rw [h1] at hval
  have hrel := (Submodule.Quotient.eq _).1 hval
  have hrad := κ.map_mem_radical_of_mem_relations hκ A hrel
  rw [map_sub, hL] at hrad
  -- the images correspond
  have hsh : shadow (L'.map κ.thickMap : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set X) × ℝ)) =
      Prod.map ((F ^ m : Surface.diffeoGroup o' (∅ : Set X)) : X ≃ₜ X) id ''
        shadow (L.map κ.thickMap : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (punctured (∅ : Set X) × ℝ)) := by
    have hsh₀ : ∀ M, shadow (M.map κ.thickMap : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctured (∅ : Set X) × ℝ)) = Prod.map κ.map id '' shadow M := fun M => by
      unfold shadow
      rw [Skein.FramedLink.coe_map hG hGi hGo, image_image, image_image]
      rfl
    rw [hsh₀, hsh₀, hL', image_image, image_image]
    exact image_congr fun p _ => Prod.ext (hFm m p.1).symm rfl
  have h2 := skeinMap_mk (F ^ m).2 A hsh
  rw [← Skein.SkeinModule.map_mk hG hGi hGo, hL, skeinMap_mk (F ^ m).2 A hK',
    ← Skein.SkeinModule.map_mk hG hGi hGo] at h2
  rw [← h2] at hrad
  exact hne hrad

end QuantumRep
