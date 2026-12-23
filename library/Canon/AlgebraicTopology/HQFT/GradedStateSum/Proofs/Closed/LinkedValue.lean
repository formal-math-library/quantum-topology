/-
The state sum of flat degrees along complexes linked to a triangulation.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.DegreeSum
import Canon.Bridge.Proofs.Stellar.LinkedOrientation

/-!
# The state sum along linked complexes

The vertices of a complex linked to a base carry subsets of the base; a flat degree function of
the base gives degrees by the least vertices of these subsets.  That the sum for every gauge of
these degrees has a given value is kept along linked oriented complexes.

* `HQFT.StateSum.pullDegree`: degrees read through an encoding.
* `HQFT.StateSum.Reps.HasClosedValue`: the property that is kept.
* `HQFT.StateSum.Reps.hasClosedValue_iff_of_linked`: it is kept.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open Canon.Stellar
open StateSum (gaugeDeg IsFlatOn)

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {n : ℕ}

section Pull

variable {U : Type*} (enc : U → ℕ)

/-- Degrees read through an encoding of the vertices, one outside its image. -/
def pullDegree (d : U → U → G) (a b : ℕ) : G :=
  Function.extend (Prod.map enc enc) (fun p => d p.1 p.2) 1 (a, b)

/-- On the image of an injective encoding the degrees are the given ones. -/
theorem pullDegree_apply {enc : U → ℕ} (he : Function.Injective enc) (d : U → U → G) (x y : U) :
    pullDegree enc d (enc x) (enc y) = d x y :=
  (he.prodMap he).extend_apply (fun p => d p.1 p.2) 1 (x, y)

end Pull

/-- The least vertex of the base in the carrier of a name. -/
def low (x : Label (Fin n)) : Fin n :=
  (carrier x).min' (carrier_nonempty x)

/-- The least vertex is in the carrier. -/
theorem low_mem (x : Label (Fin n)) : low x ∈ carrier x :=
  Finset.min'_mem _ _

/-- Names of the same carrier have the same least vertex. -/
theorem low_congr {x y : Label (Fin n)} (h : carrier x = carrier y) : low x = low y := by
  simp only [low, h]

/-- The name of a vertex of the base has it as least vertex. -/
theorem low_baseLabel (v : Fin n) : low (baseLabel v) = v :=
  Finset.mem_singleton.1 (carrier_baseLabel v ▸ low_mem (baseLabel v))

/-- Names can be numbered with the numbers of the base vertices at their names. -/
theorem exists_encoding (n : ℕ) :
    ∃ enc : Label (Fin n) → ℕ, Function.Injective enc ∧ ∀ v : Fin n, enc (baseLabel v) = v := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Label (Fin n))
  refine ⟨Function.extend baseLabel Fin.val fun x => n + e x, fun x y h => ?_,
    baseLabel_injective.extend_apply _ _⟩
  by_cases hx : ∃ v, baseLabel v = x
  · obtain ⟨v, rfl⟩ := hx
    by_cases hy : ∃ v, baseLabel v = y
    · obtain ⟨w, rfl⟩ := hy
      rw [baseLabel_injective.extend_apply, baseLabel_injective.extend_apply] at h
      rw [Fin.ext h]
    · rw [baseLabel_injective.extend_apply, Function.extend_apply' _ _ _ hy] at h
      omega
  · by_cases hy : ∃ v, baseLabel v = y
    · obtain ⟨w, rfl⟩ := hy
      rw [baseLabel_injective.extend_apply, Function.extend_apply' _ _ _ hx] at h
      omega
    · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hy] at h
      exact he (Nat.add_left_cancel h)

/-- For every gauge of the degrees `d`, read at the least vertices of the carriers, the state sum
of the complex `L` oriented by `Q` is `z`. -/
def Reps.HasClosedValue (enc : Canon.Stellar.Label (Fin n) → ℕ) (d : Fin n → Fin n → G) (z : k)
    (L : PreAbstractSimplicialComplex (Canon.Stellar.Label (Fin n)))
    (Q : Set (Fin 4 → Canon.Stellar.Label (Fin n))) : Prop :=
  ∀ l : Canon.Stellar.Label (Fin n) → G, R.degreeSum (L.map enc) ((enc ∘ ·) '' Q)
    (pullDegree enc (gaugeDeg l fun x y => d (low x) (low y))) = z

/-- **The value is kept along linked complexes.** -/
theorem Reps.hasClosedValue_iff_of_linked (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {K : AbstractSimplicialComplex (Fin n)} (hK : ∀ M ∈ baseFaces K, M.card ≤ 4)
    {d : Fin n → Fin n → G} (hd : ∀ s ∈ K.faces, IsFlatOn d (s : Set (Fin n)))
    (hinv : ∀ a b, d b a = (d a b)⁻¹) {enc : Canon.Stellar.Label (Fin n) → ℕ}
    (henc : Function.Injective enc)
    {z : k} {c : (Fin 4 → Fin n) →₀ ℤ} {A B : Set (Finset (Canon.Stellar.Label (Fin n)))}
    (h : Linked carrier (baseFaces K) A B) :
    HasOrientedProperty low c (R.HasClosedValue enc d z) A ↔
      HasOrientedProperty low c (R.HasClosedValue enc d z) B := by
  classical
  refine hasOrientedProperty_iff_of_linked hK low_mem (fun x y h => low_congr h) ?_ ?_ h
  · intro L Q u v w hL hQ he huv hw hcw hcar
    refine forall_congr' fun l => ?_
    have hwV : enc w ∉ (L.map enc).vertices := by
      rw [vertices_map]
      rintro ⟨x, hx, hxw⟩
      exact hw (henc hxw ▸ hx)
    rw [← stellarSubdivision_map L henc, ← stellarOrientation_map Q henc,
      R.degreeSum_stellar hγ hD (hL.map_of_injOn henc.injOn) (hQ.map_of_injOn henc.injOn)
        (mem_faces_map.2 ⟨_, he, rfl⟩)
        (by rw [Finset.card_image_of_injective _ henc, Finset.card_pair huv]) hwV]
    intro T hT _ heT
    obtain ⟨t, ht, rfl⟩ := mem_faces_map.1 hT
    rw [Finset.image_subset_image_iff henc] at heT
    obtain ⟨M, hM, htM⟩ := hcar t ht
    have hmem : ∀ x ∈ insert w t, low x ∈ M := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · have := low_mem x
        rw [hcw] at this
        rcases Finset.mem_union.1 this with h | h
        · exact htM (Finset.mem_biUnion.2 ⟨u, heT (by simp), h⟩)
        · exact htM (Finset.mem_biUnion.2 ⟨v, heT (by simp), h⟩)
      · exact htM (Finset.mem_biUnion.2 ⟨x, hx, low_mem x⟩)
    have hMK : M ∈ K.faces := hM.resolve_left fun h => by
      simpa [h] using hmem w (Finset.mem_insert_self w t)
    have hflat : IsFlatOn (fun x y => d (low x) (low y))
        (insert w t : Finset (Canon.Stellar.Label (Fin n))) :=
      fun a ha b hb c hc => hd M hMK _ (hmem a ha) _ (hmem b hb) _ (hmem c hc)
    rw [← Finset.image_insert]
    intro a ha b hb c hc
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hc
    simp only [pullDegree_apply henc]
    exact hflat.gaugeDeg l a ha' b hb' c hc'
  · intro L Q e hL hQ he hcar _
    let f : ℕ → ℕ := Function.extend enc (enc ∘ e) id
    have hf : ∀ x, f (enc x) = enc (e x) := henc.extend_apply _ _
    have hcomp : f ∘ enc = enc ∘ e := funext hf
    have hmap : (L.map e).map enc = (L.map enc).map f := by rw [map_map, map_map, hcomp]
    have himg : (enc ∘ ·) '' ((fun r => e ∘ r) '' Q) = (f ∘ ·) '' ((enc ∘ ·) '' Q) := by
      simp only [Set.image_image, ← Function.comp_assoc, hcomp]
    have hinj : Set.InjOn f (L.map enc).vertices := by
      rw [vertices_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hf, hf] at h
      rw [he hx hy (henc h)]
    have key : ∀ l l' : Canon.Stellar.Label (Fin n) → G, (∀ x ∈ L.vertices, l' (e x) = l x) →
        R.degreeSum ((L.map e).map enc) ((enc ∘ ·) '' ((fun r => e ∘ r) '' Q))
            (pullDegree enc (gaugeDeg l' fun x y => d (low x) (low y))) =
          R.degreeSum (L.map enc) ((enc ∘ ·) '' Q)
            (pullDegree enc (gaugeDeg l fun x y => d (low x) (low y))) := by
      intro l l' hl
      rw [hmap, himg]
      refine R.degreeSum_map hD (hL.map_of_injOn henc.injOn) (hQ.map_of_injOn henc.injOn) hinj
        (fun a b h => ?_) fun a b h => ?_
      all_goals
        obtain ⟨t, ht, htab⟩ := mem_faces_map.1 h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (show a ∈ t.image enc by rw [htab]; simp)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (show b ∈ t.image enc by rw [htab]; simp)
      · have hxV := subset_vertices_of_mem ht hx
        have hyV := subset_vertices_of_mem ht hy
        simp only [hf, pullDegree_apply henc, gaugeDeg, hl x hxV, hl y hyV,
          low_congr (hcar x hxV), low_congr (hcar y hyV)]
      · simp only [pullDegree_apply henc, gaugeDeg, hinv (low x) (low y), mul_inv_rev, inv_inv,
          mul_assoc]
    constructor
    · intro hP l'
      rw [key (l' ∘ e) l' fun x _ => rfl]
      exact hP _
    · intro hP l
      obtain ⟨l', hl'⟩ : ∃ l' : Canon.Stellar.Label (Fin n) → G, ∀ x ∈ L.vertices, l' (e x) = l x :=
        ⟨fun y => if h : ∃ x ∈ L.vertices, e x = y then l h.choose else 1, fun x hx => by
          have h : ∃ x' ∈ L.vertices, e x' = e x := ⟨x, hx, rfl⟩
          exact (dif_pos h).trans (congrArg l (he h.choose_spec.1 hx h.choose_spec.2))⟩
      rw [← key l l' hl']
      exact hP _

end HQFT.StateSum

end
