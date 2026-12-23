/-
Maps of a surface with boundary extended over discs glued to its circles.
-/
import Canon.Bridge.Proofs.Surface.RelHomotopy
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Surface.MappingClassGroup

/-!
# Extension of maps of a surface over the discs of a capping

A surface with boundary placed in a surface as the complement of disjoint open discs is capped.
A map of the bordered surface fixing the boundary extends by the identity.  A family of
homeomorphisms, whatever it does on the circles, extends by cones over the discs, so its ends
extend to maps homotopic relative to the centres.

## Main definitions

* `QuantumRep.Capping`, `QuantumRep.Capping.centres`, `QuantumRep.Capping.extendHom`.

## Main results

* `QuantumRep.Capping.homotopicRel_extendHom`: isotopic maps extend to maps homotopic relative
  to the centres.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantumRep

/-- A bordered surface as the complement of `n` disjoint open discs of a surface. -/
structure Capping (S X : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (n : ℕ) where
  /-- The bordered surface in the surface. -/
  map : S → X
  /-- The planes about the discs. -/
  disc : Fin n → EuclideanSpace ℝ (Fin 2) → X
  contMDiff_map : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ map
  injective_map : Injective map
  bijective_mfderiv_map : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) map x)
  contMDiff_disc : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (disc i)
  injective_disc : ∀ i, Injective (disc i)
  bijective_mfderiv_disc : ∀ i z, Bijective (mfderiv (𝓡 2) (𝓡 2) (disc i) z)
  disjoint : Pairwise fun i j => Disjoint (range (disc i)) (range (disc j))
  range_map : range map = (⋃ i, disc i '' ball 0 1)ᶜ
  image_boundary : map '' (𝓡∂ 2).boundary S = ⋃ i, disc i '' sphere 0 1

namespace Capping

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {n : ℕ} (c : Capping S X n)

/-- The centres of the discs. -/
def centres : Set X := range fun i => c.disc i 0

/-- The map of the bordered surface is a closed embedding. -/
theorem isClosedEmbedding_map [CompactSpace S] [T2Space X] : IsClosedEmbedding c.map :=
  c.contMDiff_map.continuous.isClosedEmbedding c.injective_map

/-- The index of a disc is unique. -/
theorem eq_of_disc_eq {i j : Fin n} {z w : EuclideanSpace ℝ (Fin 2)} (h : c.disc i z = c.disc j w)
    : i = j ∧ z = w := by
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, c.injective_disc i h⟩
  · exact absurd ⟨w, h.symm⟩ (disjoint_left.1 (c.disjoint hij) ⟨z, rfl⟩)

/-- The open discs miss the bordered surface. -/
theorem one_le_norm_of_eq {x : S} {i : Fin n} {z : EuclideanSpace ℝ (Fin 2)}
    (h : c.map x = c.disc i z) : 1 ≤ ‖z‖ := by
  have hx : c.map x ∈ range c.map := mem_range_self x
  rw [c.range_map, mem_compl_iff, mem_iUnion, not_exists] at hx
  exact not_lt.1 fun hz => hx i ⟨z, by simpa using hz, h.symm⟩

/-- Every point is in the bordered surface or in an open disc. -/
theorem exists_eq_map_or_disc (y : X) :
    (∃ x, c.map x = y) ∨ ∃ i z, ‖z‖ < 1 ∧ c.disc i z = y := by
  by_cases hy : y ∈ range c.map
  · exact Or.inl hy
  · rw [c.range_map, mem_compl_iff, not_not, mem_iUnion] at hy
    obtain ⟨i, z, hz, rfl⟩ := hy
    exact Or.inr ⟨i, z, by simpa using hz, rfl⟩

/-- A point of a boundary circle comes from the boundary. -/
theorem exists_boundary_eq_disc (i : Fin n) (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ b ∈ (𝓡∂ 2).boundary S, c.map b = c.disc i θ := by
  have : c.disc i θ ∈ c.map '' (𝓡∂ 2).boundary S := by
    rw [c.image_boundary]; exact mem_iUnion.2 ⟨i, θ, θ.2, rfl⟩
  exact this

/-- The lift of a boundary circle. -/
def circleLift (i : Fin n) (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : S :=
    (c.exists_boundary_eq_disc i θ).choose

/-- The lift is on the boundary. -/
theorem circleLift_mem (i : Fin n) (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    c.circleLift i θ ∈ (𝓡∂ 2).boundary S :=
  (c.exists_boundary_eq_disc i θ).choose_spec.1

/-- The lift lies over the circle. -/
theorem map_circleLift (i : Fin n) (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    c.map (c.circleLift i θ) = c.disc i θ :=
  (c.exists_boundary_eq_disc i θ).choose_spec.2

/-- Extension of a self-map by the identity on the open discs. -/
def extendMap (f : S → S) : X → X := extend c.map (c.map ∘ f) id

/-- The extension on the bordered surface. -/
theorem extendMap_map (f : S → S) (x : S) : c.extendMap f (c.map x) = c.map (f x) :=
  c.injective_map.extend_apply _ _ x

/-- The extension is the identity off the bordered surface. -/
theorem extendMap_of_notMem (f : S → S) {y : X} (hy : y ∉ range c.map) : c.extendMap f y = y :=
  extend_apply' _ _ _ hy

/-- The extension on a closed disc, for a map fixing the boundary. -/
theorem extendMap_disc {f : S → S} (hf : ∀ b ∈ (𝓡∂ 2).boundary S, f b = b) (i : Fin n)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ≤ 1) : c.extendMap f (c.disc i z) = c.disc i z := by
  by_cases hr : c.disc i z ∈ range c.map
  · obtain ⟨x, hx⟩ := hr
    have h1 : ‖z‖ = 1 := le_antisymm hz (c.one_le_norm_of_eq hx)
    obtain rfl : x = c.circleLift i ⟨z, by simpa using h1⟩ :=
      c.injective_map (hx.trans (c.map_circleLift i ⟨z, by simpa using h1⟩).symm)
    rw [← hx, c.extendMap_map, hf _ (c.circleLift_mem i _)]
  · exact c.extendMap_of_notMem f hr

/-- The extension of a map fixing the boundary fixes the centres. -/
theorem extendMap_centre {f : S → S} (hf : ∀ b ∈ (𝓡∂ 2).boundary S, f b = b) {p : X}
    (hp : p ∈ c.centres) : c.extendMap f p = p := by
  obtain ⟨i, rfl⟩ := hp
  exact c.extendMap_disc hf i (by simp)

/-- The extension respects composition. -/
theorem extendMap_comp (f g : S → S) :
    c.extendMap (f ∘ g) = c.extendMap f ∘ c.extendMap g := by
  funext y
  by_cases hy : y ∈ range c.map
  · obtain ⟨x, rfl⟩ := hy
    simp [extendMap_map]
  · simp [c.extendMap_of_notMem _ hy]

/-- The extension of the identity. -/
theorem extendMap_id : c.extendMap id = id := by
  funext y
  by_cases hy : y ∈ range c.map
  · obtain ⟨x, rfl⟩ := hy
    exact c.extendMap_map id x
  · exact c.extendMap_of_notMem _ hy

variable [CompactSpace S] [T2Space X]

omit [CompactSpace S] in
/-- A family of maps preserving the boundary keeps each circle on itself when one member
fixes it. -/
theorem exists_sphere_eq {F : ℝ → S → S} (hF : Continuous fun p : ℝ × S => F p.1 p.2)
    (hb : ∀ t, MapsTo (F t) ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S))
    (h0 : ∀ b ∈ (𝓡∂ 2).boundary S, F 0 b = b) (i : Fin n)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ) :
    ∃ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, c.disc i w = c.map (F t (c.circleLift i θ)) := by
  let γ : ℝ → X := fun t => c.map (F t (c.circleLift i θ))
  have hγ : Continuous γ :=
    c.contMDiff_map.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
  let A : Set X := c.disc i '' sphere 0 1
  let B : Set X := ⋃ j : {j : Fin n // j ≠ i}, c.disc j '' sphere 0 1
  have hA : IsClosed A :=
    ((isCompact_sphere _ _).image (c.contMDiff_disc i).continuous).isClosed
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j =>
    ((isCompact_sphere _ _).image (c.contMDiff_disc j).continuous).isClosed
  have hsub : range γ ⊆ A ∪ B := by
    rintro _ ⟨s, rfl⟩
    have : γ s ∈ c.map '' (𝓡∂ 2).boundary S :=
      mem_image_of_mem _ (hb s (c.circleLift_mem i θ))
    rw [c.image_boundary, mem_iUnion] at this
    obtain ⟨j, hj⟩ := this
    by_cases hji : j = i
    · subst hji; exact Or.inl hj
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hne : (range γ ∩ A).Nonempty := by
    refine ⟨γ 0, mem_range_self _, θ, θ.2, ?_⟩
    simp only [γ, h0 _ (c.circleLift_mem i θ), c.map_circleLift]
  have hAB : ∀ y, y ∈ A → y ∈ B → False := by
    rintro _ ⟨z, -, rfl⟩ h
    obtain ⟨⟨j, hji⟩, w, -, hw⟩ := mem_iUnion.1 h
    exact hji (c.eq_of_disc_eq hw).1
  have hrange : γ t ∈ A := by
    rcases hsub (mem_range_self t) with h | h
    · exact h
    · obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hγ) A B hA hB
        hsub hne ⟨_, mem_range_self t, h⟩
      exact (hAB y hyA hyB).elim
  obtain ⟨w, hw, hwe⟩ := hrange
  exact ⟨⟨w, hw⟩, hwe⟩

/-- A family of maps preserving the boundary extends by cones over the discs; where it fixes the
boundary the cones are the identity. -/
theorem exists_coneExtension {F : ℝ → S → S} (hF : Continuous fun p : ℝ × S => F p.1 p.2)
    (hb : ∀ t, MapsTo (F t) ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S))
    (h0 : ∀ b ∈ (𝓡∂ 2).boundary S, F 0 b = b) :
    ∃ G : C(I × X, X),
      (∀ t : I, (∀ b ∈ (𝓡∂ 2).boundary S, F t b = b) → ∀ y, G (t, y) = c.extendMap (F t) y) ∧
        ∀ t : I, ∀ i, G (t, c.disc i 0) = c.disc i 0 := by
  choose W hW using fun i (q : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) => c.exists_sphere_eq
      hF hb h0 i q.2 q.1
  have hmapc := c.contMDiff_map.continuous
  have hWc : ∀ i, Continuous (W i) := fun i => by
    have hlift : Continuous (c.circleLift i) := by
      rw [c.isClosedEmbedding_map.isInducing.continuous_iff]
      simp only [comp_def, map_circleLift]
      exact (c.contMDiff_disc i).continuous.comp continuous_subtype_val
    have he : IsClosedEmbedding fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => c.disc i θ :=
      ((c.contMDiff_disc i).continuous.comp continuous_subtype_val).isClosedEmbedding
        fun a b h => Subtype.ext (c.injective_disc i h)
    rw [he.isInducing.continuous_iff]
    simp only [comp_def, hW]
    exact hmapc.comp (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hlift.comp continuous_snd)))
  have hn : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere
      (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z hz => by
    simp [norm_smul, norm_ne_zero_iff.2 hz]
  let κ : Fin n → I × (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun i q =>
    if h : q.2 = 0 then 0 else ‖q.2‖ • (W i (q.1, ⟨_, hn q.2 h⟩) : EuclideanSpace ℝ (Fin 2))
  have hκn : ∀ i q, ‖κ i q‖ = ‖q.2‖ := fun i q => by
    by_cases h : q.2 = 0
    · simp [κ, h]
    · simp [κ, h, norm_smul]
  have hκc : ∀ i, Continuous (κ i) := fun i => by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases h : q.2 = 0
    · show Filter.Tendsto (κ i) (𝓝 q) (𝓝 (κ i q))
      rw [show κ i q = 0 by simp [κ, h]]
      refine squeeze_zero_norm (fun p => (hκn i p).le) ?_
      have := ((continuous_snd.norm).tendsto q : Filter.Tendsto
          (fun p : I × (EuclideanSpace ℝ (Fin 2)) => ‖p.2‖) _ _)
      rwa [h, norm_zero] at this
    · have hU : IsOpen {p : I × (EuclideanSpace ℝ (Fin 2)) | p.2 ≠ 0} := isOpen_ne_fun
          continuous_snd continuous_const
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun p : {p : I × (EuclideanSpace ℝ (Fin 2)) // p.2 ≠ 0} =>
          (p.1.1, (⟨_, hn p.1.2 p.2⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
        refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
        exact ((continuous_snd.comp continuous_subtype_val).norm.inv₀
          fun p => norm_ne_zero_iff.2 p.2).smul (continuous_snd.comp continuous_subtype_val)
      have h2 : Continuous fun p : {p : I × (EuclideanSpace ℝ (Fin 2)) // p.2 ≠ 0} =>
          ‖p.1.2‖ • (W i (p.1.1, ⟨_, hn p.1.2 p.2⟩) : EuclideanSpace ℝ (Fin 2)) :=
        (continuous_snd.comp continuous_subtype_val).norm.smul
          (continuous_subtype_val.comp ((hWc i).comp h1))
      exact h2.congr fun p => by
        show _ = κ i p.1
        simp only [κ, dif_neg p.2]
  have hκs : ∀ i (t : I) (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), κ i (t, θ) = W i (t, θ) :=
      fun i t θ => by
    have h1 : ‖(θ : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    have h : (θ : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by simp [h] at h1
    simp only [κ, dif_neg h, h1, one_smul]
    congr 3
    exact Subtype.ext (by simp)
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let Dom := (I × S) ⊕ (Σ _ : Fin n, I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let Φ : Dom → I × X := Sum.elim (fun q => (q.1, c.map q.2))
    fun q => (q.2.1, c.disc q.1 (q.2.2 : EuclideanSpace ℝ (Fin 2)))
  let Ψ : Dom → X := Sum.elim (fun q => c.map (F q.1 q.2))
    fun q => c.disc q.1 (κ q.1 (q.2.1, (q.2.2 : EuclideanSpace ℝ (Fin 2))))
  have hPc : Continuous Φ := Continuous.sumElim
    (continuous_fst.prodMk (hmapc.comp continuous_snd)) (continuous_sigma fun i =>
      continuous_fst.prodMk ((c.contMDiff_disc i).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))
  have hΨc : Continuous Ψ := Continuous.sumElim
    (hmapc.comp (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (continuous_sigma fun i => (c.contMDiff_disc i).continuous.comp ((hκc i).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  have hsurj : Surjective Φ := fun ⟨t, y⟩ => by
    rcases c.exists_eq_map_or_disc y with ⟨x, rfl⟩ | ⟨i, z, hz, rfl⟩
    · exact ⟨.inl (t, x), rfl⟩
    · exact ⟨.inr ⟨i, t, z, by simpa using hz.le⟩, rfl⟩
  have hcross : ∀ (t : I) (x : S) (i : Fin n) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      c.map x = c.disc i (z : EuclideanSpace ℝ (Fin 2)) → c.map (F t x) = c.disc i
          (κ i (t, (z : EuclideanSpace ℝ (Fin 2)))) := by
    intro t x i z hxz
    have h1 : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 z.2) (c.one_le_norm_of_eq hxz)
    let θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨z, by simpa using h1⟩
    obtain rfl : x = c.circleLift i θ := c.injective_map (hxz.trans (c.map_circleLift i θ).symm)
    rw [show (z : EuclideanSpace ℝ (Fin 2)) = θ from rfl, hκs, hW]
  have hfac : ∀ a b, Φ a = Φ b → Ψ a = Ψ b := by
    rintro (⟨t, x⟩ | ⟨i, t, z⟩) (⟨s, y⟩ | ⟨j, s, w⟩) h <;>
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    · obtain rfl := c.injective_map h; rfl
    · exact hcross t x j w h
    · exact (hcross t y i z h.symm).symm
    · obtain ⟨rfl, h⟩ := c.eq_of_disc_eq h
      obtain rfl := Subtype.ext h
      rfl
  let G : I × X → X := Ψ ∘ surjInv hsurj
  have hG : ∀ a, G (Φ a) = Ψ a := fun a => hfac _ _ (surjInv_eq hsurj _)
  have hGc : Continuous G := by
    rw [(hPc.isClosedMap.isQuotientMap hPc hsurj).continuous_iff, show G ∘ Φ = Ψ from funext hG]
    exact hΨc
  refine ⟨⟨G, hGc⟩, fun t ht y => ?_, fun t i => ?_⟩
  · rcases c.exists_eq_map_or_disc y with ⟨x, rfl⟩ | ⟨i, z, hz, rfl⟩
    · rw [extendMap_map]; exact hG (.inl (t, x))
    · rw [c.extendMap_disc ht i hz.le]
      refine (hG (.inr ⟨i, t, z, by simpa using hz.le⟩)).trans ?_
      show c.disc i (κ i (t, z)) = c.disc i z
      by_cases h : z = 0
      · simp [κ, h]
      · refine congrArg (c.disc i) ?_
        simp only [κ, dif_neg h]
        have h2 : W i (t, ⟨_, hn z h⟩) = ⟨_, hn z h⟩ := Subtype.ext (c.injective_disc i (by
          rw [hW, ht _ (c.circleLift_mem i _), c.map_circleLift]))
        rw [h2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  · refine (hG (.inr ⟨i, t, 0, by simp⟩)).trans ?_
    show c.disc i (κ i (t, 0)) = _
    simp [κ]

/-- The extension of a continuous map fixing the boundary is continuous. -/
theorem continuous_extendMap {f : S → S} (hf : Continuous f)
    (hb : ∀ b ∈ (𝓡∂ 2).boundary S, f b = b) : Continuous (c.extendMap f) := by
  obtain ⟨G, hG, -⟩ := c.exists_coneExtension (F := fun _ => f) (hf.comp continuous_snd)
    (fun _ b hbm => by rw [hb b hbm]; exact hbm) hb
  exact ((G.continuous.comp (continuous_const.prodMk continuous_id)).congr
    fun y => hG 0 hb y :)

/-- Extension by the identity, on the homeomorphisms fixing the boundary. -/
def extendHom : Homeomorph.fixing ((𝓡∂ 2).boundary S) →* (X ≃ₜ X) where
  toFun f :=
    { toFun := c.extendMap (f : S ≃ₜ S)
      invFun := c.extendMap (f : S ≃ₜ S).symm
      left_inv := fun y => by
        rw [← comp_apply (f := c.extendMap _), ← c.extendMap_comp,
          Homeomorph.symm_comp_self, c.extendMap_id]
        rfl
      right_inv := fun y => by
        rw [← comp_apply (f := c.extendMap _), ← c.extendMap_comp,
          Homeomorph.self_comp_symm, c.extendMap_id]
        rfl
      continuous_toFun := c.continuous_extendMap (Homeomorph.continuous _) f.2
      continuous_invFun := c.continuous_extendMap (Homeomorph.continuous _) (inv_mem f.2) }
  map_one' := Homeomorph.ext fun y => congrFun c.extendMap_id y
  map_mul' f g := Homeomorph.ext fun y =>
    congrFun (c.extendMap_comp (f : S ≃ₜ S) (g : S ≃ₜ S)) y

/-- The extension as a function. -/
theorem coe_extendHom (f : Homeomorph.fixing ((𝓡∂ 2).boundary S)) :
    ⇑(c.extendHom f) = c.extendMap (f : S ≃ₜ S) :=
  rfl

/-- Maps fixing the boundary that are joined by a continuous family of homeomorphisms, which may
move the boundary, extend to maps homotopic relative to the centres. -/
theorem homotopicRel_extendHom (f g : Homeomorph.fixing ((𝓡∂ 2).boundary S))
    (F : ℝ → S ≃ₜ S) (hF : Continuous fun p : ℝ × S => F p.1 p.2)
    (h0 : F 0 = f) (h1 : F 1 = g) :
    (c.extendHom f : C(X, X)).HomotopicRel (c.extendHom g) c.centres := by
  have hb : ∀ t, MapsTo (F t) ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S) := fun t =>
    mapsTo_iff_image_subset.2 (Brouwer.image_boundary_of_homeomorph _ _ (F t)).subset
  have hf0 : ∀ b ∈ (𝓡∂ 2).boundary S, F 0 b = b := fun b hbm => by rw [h0]; exact f.2 b hbm
  obtain ⟨G, hG, hfix⟩ := c.exists_coneExtension (F := fun t => ⇑(F t)) hF hb hf0
  refine ⟨⟨⟨G, fun y => ?_, fun y => ?_⟩, fun t p hp => ?_⟩⟩
  · show G (0, y) = _
    rw [hG 0 (by simpa using hf0) y]
    simp [h0, coe_extendHom]
  · show G (1, y) = _
    rw [hG 1 (fun b hbm => by simp only [Icc.coe_one, h1]; exact g.2 b hbm) y]
    simp [h1, coe_extendHom]
  · obtain ⟨i, rfl⟩ := hp
    show G (t, c.disc i 0) = _
    rw [hfix t i]
    exact (c.extendMap_centre f.2 ⟨i, rfl⟩).symm

end Capping

end QuantumRep
