/-
Matched thickened spines have matched neighbourhoods.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.BlockMatching
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularClasses

/-!
# The matching of sides

Let two special spines in 3-manifolds be matched by a vertex isomorphism.  At the singular faces
a class goes to the one with the same reach.  At a face of a region the two sides have coherent
names on either spine, and next to the singular set the matching at the singular faces tells
whether the names are to be kept or exchanged; the rim of a region being connected, one answer
serves for the region.  So the classes match at every face, and the spines have neighbourhoods
with a piecewise affine bijection carrying one spine to the other.

## Main results

* `Canon.GluingSpines.IsThickened.exists_classMatching`: the matching of classes.
* `Canon.GluingSpines.IsThickened.exists_neighbourhoodBijection`: the bijection.
-/

noncomputable section

open Set Geometry Topology
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E} {s s' σ τ t : Finset E} {q : E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K' : SimplicialComplex ℝ F} {c' : Finset F → F} {A' : Set F} {φ : E → F}
  (hT : IsThickened K c A) (hT' : IsThickened K' c' A')
  (hφ : IsVertexIso φ (restrict K A) (restrict K' A'))
include hT hT' hφ

/-- Vertices are singular together with their images. -/
theorem mem_singularSet_image_iff (hq : {q} ∈ (restrict K A).faces) :
    φ q ∈ singularSet hT'.spine.finite ↔ q ∈ singularSet hT.spine.finite := by
  obtain ⟨n, hn⟩ := hT.spine.link q hq
  rw [mem_singularSet_iff_ne_zero hT.spine.finite hq hn, mem_singularSet_iff_ne_zero
    hT'.spine.finite (by simpa using hφ.image_mem hq) (isSpineLink_image hT hT' hφ hq hn)]

/-- Faces are singular together with their images. -/
theorem coe_image_subset_singularSet_iff (hs : s ∈ (restrict K A).faces) :
    ↑(s.image φ) ⊆ singularSet hT'.spine.finite ↔ ↑s ⊆ singularSet hT.spine.finite := by
  rw [Finset.coe_image, image_subset_iff]
  exact ⟨fun h v hv ↦ (mem_singularSet_image_iff hT hT' hφ (coe_subset_vertexSet hs hv)).1 (h hv),
    fun h v hv ↦ (mem_singularSet_image_iff hT hT' hφ (coe_subset_vertexSet hs hv)).2 (h hv)⟩

omit hT' hφ in
/-- Two sides at a face of a region in one class at a smaller face are equal. -/
theorem side_unique (hs : s ∈ (restrict K A).faces) (hσ : σ ∈ (restrict K A).faces)
    (hreg : ¬ ↑σ ⊆ singularSet hT.spine.finite) (hsσ : s ⊆ σ) {U S T : Set (Finset E)}
    (hU : IsClassAt K A s U) (hS : IsClassAt K A σ S) (hT₀ : IsClassAt K A σ T) (hSU : S ⊆ U)
    (hTU : T ⊆ U) : S = T := by
  obtain ⟨u, hu, hσu, hu3⟩ := hT.spine.exists_triangle σ hσ
  obtain ⟨P, ⟨hP, hPS⟩, -⟩ := hT.existsUnique_subclass hσ hreg hu hσu hS
  obtain ⟨P', ⟨hP', hP'T⟩, -⟩ := hT.existsUnique_subclass hσ hreg hu hσu hT₀
  obtain ⟨ρ, hρ⟩ := hP.nonempty
  exact hS.eq_of_mem hT₀ (hPS hρ) (hP'T ((hT.sides_ne s u hs hu hu3 (hsσ.trans hσu) U P P' hU hP
    hP' (hPS.trans hSU) (hP'T.trans hTU)) ▸ hρ))

omit hT' hφ in
/-- The class at the image with the same reach contains a side at the image of each face of a
region where the class has one. -/
theorem exists_image_side (hσ : σ ∈ (restrict K A).faces) (hsσ : s ⊆ σ)
    {U S : Set (Finset E)} {V : Set (Finset F)} (hS : IsClassAt K A σ S) (hSU : S ⊆ U)
    (hreg : ¬ ↑σ ⊆ singularSet hT.spine.finite)
    (h : IsReachMatch (K' := K') (A' := A') hT φ s U V) :
    ∃ W, IsClassAt K' A' (σ.image φ) W ∧ W ⊆ V := by
  obtain ⟨u, hu, hσu, hu3⟩ := hT.spine.exists_triangle σ hσ
  obtain ⟨ρ, hρ, huρ⟩ := hT.bounds_of_regional hσ hreg hu hu3 hσu hS
  have hb : Bounds V (u.image φ) := (h.2.2 u ((mem_trianglesAt hT.spine.finite).2
    ⟨⟨hu, hu3⟩, hsσ.trans hσu⟩)).1 ⟨ρ, hSU hρ, huρ⟩
  obtain ⟨P, hP, hPV⟩ := (bounds_iff_exists_subset h.2.1
    (Finset.image_subset_image (hsσ.trans hσu))).1 hb
  obtain ⟨W, ⟨hW, hPW⟩, -⟩ := hP.existsUnique_superset
    (Finset.image_subset_image hσu : σ.image φ ⊆ u.image φ)
  obtain ⟨ρ', hρ'⟩ := hP.nonempty
  refine ⟨W, hW, ?_⟩
  rw [(hW.eq_outerClass (hPW hρ')).2, (h.2.1.eq_outerClass (hPV hρ')).2]
  exact outerClass_subset (Finset.image_subset_image hsσ)

variable {name : Finset E → Set (Finset E) → Bool} {name' : Finset F → Set (Finset F) → Bool}
  (hname : ∀ s ∈ (restrict K A).faces, ¬ ↑s ⊆ singularSet hT.spine.finite →
    BijOn (name s) {S | IsClassAt K A s S} univ)
  (hmono : ∀ s ∈ (restrict K A).faces, ¬ ↑s ⊆ singularSet hT.spine.finite →
    ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U, IsClassAt K A t S → IsClassAt K A s U →
      S ⊆ U → name t S = name s U)
  (hname' : ∀ s ∈ (restrict K' A').faces, ¬ ↑s ⊆ singularSet hT'.spine.finite →
    BijOn (name' s) {S | IsClassAt K' A' s S} univ)
  (hmono' : ∀ s ∈ (restrict K' A').faces, ¬ ↑s ⊆ singularSet hT'.spine.finite →
    ∀ t ∈ (restrict K' A').faces, s ⊆ t → ∀ S U, IsClassAt K' A' t S → IsClassAt K' A' s U →
      S ⊆ U → name' t S = name' s U)

omit hT' hφ in
/-- The matching at the singular face `s` turns the names of the sides at `σ` by `b`. -/
def IsFlip (name : Finset E → Set (Finset E) → Bool) (name' : Finset F → Set (Finset F) → Bool)
    (φ : E → F) (s σ : Finset E) (b : Bool) : Prop :=
  ∀ U S V W, IsClassAt K A σ S → IsReachMatch (K' := K') (A' := A') hT φ s U V → S ⊆ U →
    IsClassAt K' A' (σ.image φ) W → W ⊆ V → name' (σ.image φ) W = xor b (name σ S)

omit hT' hφ in
/-- A singular vertex of a face has classes told by reach. -/
theorem isReachFace_vertex (hfull : IsFullSingular hT.spine.finite)
    (hσ : σ ∈ (restrict K A).faces) (hq : q ∈ σ) (hqA : q ∈ singularSet hT.spine.finite) :
    IsReachFace hT {q} :=
  isReachFace_of_subset hT hfull ((restrict K A).down_closed hσ
    (Finset.singleton_subset_iff.2 hq) (Finset.singleton_nonempty q)) (by simpa using hqA)

omit hT' hφ in
/-- A face with classes told by reach is a face. -/
theorem IsReachFace.mem_faces (hs : IsReachFace hT s) : s ∈ (restrict K A).faces := by
  rcases hs with ⟨q, rfl, hq, -⟩ | he
  exacts [hq, he.1]

include hname hname'

/-- Flips exist, the two sides of a face being in different classes at a singular face. -/
theorem exists_flip (hs : IsReachFace hT s) (hσ : σ ∈ (restrict K A).faces)
    (hreg : ¬ ↑σ ⊆ singularSet hT.spine.finite) (hsσ : s ⊆ σ) :
    ∃ b, IsFlip (K' := K') (A' := A') hT name name' φ s σ b := by
  have hσ' := hφ.image_mem hσ
  have hreg' : ¬ ↑(σ.image φ) ⊆ singularSet hT'.spine.finite := fun h ↦
    hreg ((coe_image_subset_singularSet_iff hT hT' hφ hσ).1 h)
  have hsL := hs.mem_faces
  have hsub := Finset.image_subset_image (f := φ) hsσ
  obtain ⟨S₀, hS₀, hz⟩ := (hname σ hσ hreg).surjOn (mem_univ false)
  obtain ⟨U₀, ⟨hU₀, hSU₀⟩, -⟩ := hS₀.existsUnique_superset hsσ
  obtain ⟨V₀, hV₀, -⟩ := existsUnique_reachMatch hT hT' hφ hs hU₀
  obtain ⟨W₀, hW₀, hWV₀⟩ := exists_image_side hT hσ hsσ hS₀ hSU₀ hreg hV₀
  refine ⟨name' (σ.image φ) W₀, fun U S V W hS hM hSU hW hWV ↦ ?_⟩
  by_cases hSS : S = S₀
  · subst hSS
    obtain rfl := (hS.existsUnique_superset hsσ).unique ⟨hM.1, hSU⟩ ⟨hU₀, hSU₀⟩
    obtain rfl := (existsUnique_reachMatch hT hT' hφ hs hU₀).unique hM hV₀
    obtain rfl := side_unique hT' (hφ.image_mem hsL) hσ' hreg' hsub hM.2.1 hW hW₀ hWV hWV₀
    rw [hz, Bool.xor_false]
  · have h1 : name σ S = true := by
      refine Bool.eq_true_of_not_eq_false fun h ↦ hSS ?_
      exact (hname σ hσ hreg).injOn hS hS₀ (h.trans hz.symm)
    have h2 : W ≠ W₀ := by
      rintro rfl
      obtain rfl := (hW.existsUnique_superset hsub).unique ⟨hM.2.1, hWV⟩ ⟨hV₀.2.1, hWV₀⟩
      obtain rfl := hM.eq_left hT hs hV₀
      exact hSS (side_unique hT hsL hσ hreg hsσ hU₀ hS hS₀ hSU hSU₀)
    have h3 : name' (σ.image φ) W ≠ name' (σ.image φ) W₀ := fun h ↦
      h2 ((hname' _ hσ' hreg').injOn hW hW₀ h)
    rw [h1, Bool.xor_true]
    exact Bool.eq_not.2 h3

omit hname' in
/-- A face has one flip. -/
theorem IsFlip.unique (hs : IsReachFace hT s) (hσ : σ ∈ (restrict K A).faces)
    (hreg : ¬ ↑σ ⊆ singularSet hT.spine.finite) (hsσ : s ⊆ σ) {b b' : Bool}
    (h : IsFlip (K' := K') (A' := A') hT name name' φ s σ b)
    (h' : IsFlip (K' := K') (A' := A') hT name name' φ s σ b') : b = b' := by
  obtain ⟨S, hS, -⟩ := (hname σ hσ hreg).surjOn (mem_univ false)
  obtain ⟨U, ⟨hU, hSU⟩, -⟩ := hS.existsUnique_superset hsσ
  obtain ⟨V, hV, -⟩ := existsUnique_reachMatch hT hT' hφ hs hU
  obtain ⟨W, hW, hWV⟩ := exists_image_side hT hσ hsσ hS hSU hreg hV
  exact Bool.xor_left_inj.1 ((h U S V W hS hV hSU hW hWV).symm.trans
    (h' U S V W hS hV hSU hW hWV))

omit hname hname' in
/-- The flip at a singular edge is that at either end. -/
theorem IsFlip.of_subset (he : IsSingularEdge hT.spine.finite s') (hq : q ∈ s')
    (hqf : IsReachFace hT {q}) {b : Bool}
    (h : IsFlip (K' := K') (A' := A') hT name name' φ {q} σ b) :
    IsFlip (K' := K') (A' := A') hT name name' φ s' σ b := by
  intro U S V W hS hM hSU hW hWV
  have hqs : ({q} : Finset E) ⊆ s' := Finset.singleton_subset_iff.2 hq
  obtain ⟨U', ⟨hU', hUU'⟩, -⟩ := hM.1.existsUnique_superset hqs
  obtain ⟨V', hV', -⟩ := existsUnique_reachMatch hT hT' hφ hqf hU'
  exact h U' S V' W hS hV' (hSU.trans hUU') hW
    (hWV.trans (hM.mono hT hT' hφ he hq hV' hUU'))

include hmono hmono'

omit hname' in
/-- The flips at comparable faces of a rim are equal. -/
theorem IsFlip.eq_of_le (hqf : IsReachFace hT {q}) (hσ : σ ∈ (restrict K A).faces)
    (hreg : ¬ ↑σ ⊆ singularSet hT.spine.finite) (hτ : τ ∈ (restrict K A).faces) (hστ : σ ⊆ τ)
    (hq : q ∈ σ) {b b' : Bool} (h : IsFlip (K' := K') (A' := A') hT name name' φ {q} σ b)
    (h' : IsFlip (K' := K') (A' := A') hT name name' φ {q} τ b') : b = b' := by
  have hregτ : ¬ ↑τ ⊆ singularSet hT.spine.finite := fun h ↦
    hreg ((Finset.coe_subset.2 hστ).trans h)
  have hreg' : ¬ ↑(σ.image φ) ⊆ singularSet hT'.spine.finite := fun h ↦
    hreg ((coe_image_subset_singularSet_iff hT hT' hφ hσ).1 h)
  have hqτ : ({q} : Finset E) ⊆ τ := Finset.singleton_subset_iff.2 (hστ hq)
  refine IsFlip.unique hT hT' hφ hname hqf hτ hregτ hqτ (fun U S V W hS hM hSU hW hWV ↦ ?_) h'
  obtain ⟨S₁, ⟨hS₁, hSS₁⟩, -⟩ := hS.existsUnique_superset hστ
  obtain ⟨W₁, ⟨hW₁, hWW₁⟩, -⟩ := hW.existsUnique_superset
    (Finset.image_subset_image hστ : σ.image φ ⊆ τ.image φ)
  obtain ⟨ρ, hρ⟩ := hS.nonempty
  obtain ⟨ρ', hρ'⟩ := hW.nonempty
  have hS₁U : S₁ ⊆ U := by
    rw [(hS₁.eq_outerClass (hSS₁ hρ)).2, (hM.1.eq_outerClass (hSU hρ)).2]
    exact outerClass_subset (Finset.singleton_subset_iff.2 hq)
  have hW₁V : W₁ ⊆ V := by
    rw [(hW₁.eq_outerClass (hWW₁ hρ')).2, (hM.2.1.eq_outerClass (hWV hρ')).2]
    exact outerClass_subset (Finset.image_subset_image (Finset.singleton_subset_iff.2 hq))
  rw [hmono' _ (hφ.image_mem hσ) hreg' _ (hφ.image_mem hτ) (Finset.image_subset_image hστ) W W₁
    hW hW₁ hWW₁, hmono σ hσ hreg τ hτ hστ S S₁ hS hS₁ hSS₁]
  exact h U S₁ V W₁ hS₁ hM hS₁U hW₁ hW₁V

/-- One flip serves all faces of one region that meet the singular set. -/
theorem exists_flip_region [FiniteDimensional ℝ E] (hfull : IsFullSingular hT.spine.finite)
    (hspec : IsSpecialPolyhedron (restrict K A).space) {σ₀ : Finset E}
    (h₀ : IsOuterAt (restrict K A) (singularSet hT.spine.finite) ∅ σ₀) :
    ∃ b, ∀ σ ∈ outerClass (restrict K A) (singularSet hT.spine.finite) ∅ σ₀,
      ∀ q ∈ σ, q ∈ singularSet hT.spine.finite →
        IsFlip (K' := K') (A' := A') hT name name' φ {q} σ b := by
  classical
  set L := restrict K A
  set Sg := singularSet hT.spine.finite
  set R := outerClass L Sg ∅ σ₀
  have hmem : ∀ {σ}, σ ∈ R → σ ∈ L.faces ∧ ¬ ↑σ ⊆ Sg := fun hσ ↦
    ⟨(isOuterAt_of_mem h₀ hσ).1, (isOuterAt_of_mem h₀ hσ).2.2⟩
  have hsing := image_spineSingularSet hT.spine.finite hspec.1
  -- at one face all singular vertices give one flip
  have hone : ∀ σ ∈ R, ∀ q ∈ σ, q ∈ Sg → ∀ p ∈ σ, p ∈ Sg → ∀ b,
      IsFlip (K' := K') (A' := A') hT name name' φ {q} σ b →
        IsFlip (K' := K') (A' := A') hT name name' φ {p} σ b := by
    intro σ hσ q hq hqA p hp hpA b hb
    rcases eq_or_ne p q with rfl | hpq
    · exact hb
    obtain ⟨hσL, hreg⟩ := hmem hσ
    have hqf := isReachFace_vertex hT hfull hσL hq hqA
    have hpf := isReachFace_vertex hT hfull hσL hp hpA
    have hsub : ({q, p} : Finset E) ⊆ σ := by simp [Finset.insert_subset_iff, hq, hp]
    have he : IsSingularEdge hT.spine.finite {q, p} := isSingularEdge_of_subset hT.spine hfull
      (L.down_closed hσL hsub (Finset.insert_nonempty _ _)) (Finset.card_pair hpq.symm)
      (by rw [Finset.coe_pair]; exact Set.insert_subset hqA (Set.singleton_subset_iff.2 hpA))
    obtain ⟨b', hb'⟩ := exists_flip hT hT' hφ hname hname' hpf hσL hreg
      (Finset.singleton_subset_iff.2 hp)
    obtain rfl : b = b' := IsFlip.unique hT hT' hφ hname (.inr he) hσL hreg hsub
      (hb.of_subset hT hT' hφ he (by simp) hqf)
      (hb'.of_subset hT hT' hφ he (by simp) hpf)
    exact hb'
  by_cases hrim : ∃ σ ∈ R, ∃ q ∈ σ, q ∈ Sg
  swap
  · exact ⟨false, fun σ hσ q hq hqA ↦ absurd ⟨σ, hσ, q, hq, hqA⟩ hrim⟩
  obtain ⟨σ₁, hσ₁, q₁, hq₁, hqA₁⟩ := hrim
  obtain ⟨b, hb⟩ := exists_flip hT hT' hφ hname hname'
    (isReachFace_vertex hT hfull (hmem hσ₁).1 hq₁ hqA₁) (hmem hσ₁).1 (hmem hσ₁).2
    (Finset.singleton_subset_iff.2 hq₁)
  refine ⟨b, fun σ hσ q hq hqA ↦ ?_⟩
  have hrun := reflTransGen_rim hT.spine hfull hspec hsing h₀ hσ₁ ⟨q₁, hq₁, hqA₁⟩ hσ ⟨q, hq, hqA⟩
  suffices key : ∀ ρ, Relation.ReflTransGen (fun a b ↦
      (a ∈ R ∧ ∃ v ∈ a, v ∈ Sg) ∧ (b ∈ R ∧ ∃ v ∈ b, v ∈ Sg) ∧ (a ⊆ b ∨ b ⊆ a)) σ₁ ρ →
      ∀ p ∈ ρ, p ∈ Sg → IsFlip (K' := K') (A' := A') hT name name' φ {p} ρ b from
    key σ hrun q hq hqA
  intro ρ h
  induction h with
  | refl => exact fun p hp hpA ↦ hone σ₁ hσ₁ q₁ hq₁ hqA₁ p hp hpA b hb
  | @tail α β _ h ih =>
    obtain ⟨⟨hα, u, hu, huA⟩, ⟨hβ, w, hw, hwA⟩, hcmp⟩ := h
    intro p hp hpA
    rcases hcmp with hαβ | hβα
    · obtain ⟨b', hb'⟩ := exists_flip hT hT' hφ hname hname'
        (isReachFace_vertex hT hfull (hmem hβ).1 (hαβ hu) huA) (hmem hβ).1 (hmem hβ).2
        (Finset.singleton_subset_iff.2 (hαβ hu))
      obtain rfl : b = b' := IsFlip.eq_of_le hT hT' hφ hname hmono hmono'
        (isReachFace_vertex hT hfull (hmem hα).1 hu huA) (hmem hα).1 (hmem hα).2 (hmem hβ).1 hαβ
        hu (ih u hu huA) hb'
      exact hone β hβ u (hαβ hu) huA p hp hpA b hb'
    · obtain ⟨b', hb'⟩ := exists_flip hT hT' hφ hname hname'
        (isReachFace_vertex hT hfull (hmem hβ).1 hw hwA) (hmem hβ).1 (hmem hβ).2
        (Finset.singleton_subset_iff.2 hw)
      obtain rfl : b' = b := IsFlip.eq_of_le hT hT' hφ hname hmono hmono'
        (isReachFace_vertex hT hfull (hmem hβ).1 hw hwA) (hmem hβ).1 (hmem hβ).2 (hmem hα).1 hβα
        hw hb' (ih w (hβα hw) hwA)
      exact hone β hβ w hw hwA p hp hpA b' hb'

omit hname hmono hname' hmono' in
/-- The classes at the singular faces are all matched. -/
theorem IsReachFace.exists_reachMatch (hs : IsReachFace hT s) {V : Set (Finset F)}
    (hV : IsClassAt K' A' (s.image φ) V) :
    ∃ U, IsReachMatch (K' := K') (A' := A') hT φ s U V := by
  classical
  have hsL := hs.mem_faces
  obtain ⟨t', ht', hb⟩ : ∃ t' ∈ trianglesAt hT'.spine.finite (s.image φ), Bounds V t' := by
    rcases hs with ⟨q, rfl, hq, -⟩ | he
    · rw [Finset.image_singleton] at hV ⊢
      obtain ⟨f, hf, hb⟩ := hT'.exists_bounds (φ q) (by simpa using hφ.image_mem hq) V hV
      exact ⟨_, insert_mem_trianglesAt _ hf, hb⟩
    · obtain ⟨t, ht⟩ := Set.nonempty_of_ncard_ne_zero
        (show _ ≠ 0 from (hT'.edge_pair _ (hφ.image_mem he.1)
          ((hφ.card_image he.1).trans he.2.1) V hV).trans_ne two_ne_zero)
      exact ⟨t, ht.1, ht.2⟩
  have ht'' := ht'
  rw [hφ.trianglesAt_image (hL := hT.spine.finite) hsL, Finset.mem_image] at ht''
  obtain ⟨t, ht, rfl⟩ := ht''
  obtain ⟨U₁, U₂, hne, hpair⟩ := ncard_eq_two.1 (ncard_bounds hT hsL ht)
  have hU₁ : IsClassAt K A s U₁ ∧ Bounds U₁ t := hpair.ge (.inl rfl)
  have hU₂ : IsClassAt K A s U₂ ∧ Bounds U₂ t := hpair.ge (.inr rfl)
  obtain ⟨V₁, hV₁, -⟩ := existsUnique_reachMatch hT hT' hφ hs hU₁.1
  obtain ⟨V₂, hV₂, -⟩ := existsUnique_reachMatch hT hT' hφ hs hU₂.1
  have hne' : V₁ ≠ V₂ := fun h ↦ hne (hV₁.eq_left hT hs (h ▸ hV₂))
  have hcard := ncard_bounds hT' (hφ.image_mem hsL) ht'
  have hsub : ({V₁, V₂} : Set (Set (Finset F))) ⊆
      {W | IsClassAt K' A' (s.image φ) W ∧ Bounds W (t.image φ)} :=
    Set.insert_subset ⟨hV₁.2.1, (hV₁.2.2 t ht).1 hU₁.2⟩
      (Set.singleton_subset_iff.2 ⟨hV₂.2.1, (hV₂.2.2 t ht).1 hU₂.2⟩)
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, ncard_pair hne'])
    (Set.finite_of_ncard_ne_zero (by rw [hcard]; exact two_ne_zero))
  rcases heq.ge (show V ∈ {W | IsClassAt K' A' (s.image φ) W ∧ Bounds W (t.image φ)} from
    ⟨hV, hb⟩) with rfl | rfl
  exacts [⟨U₁, hV₁⟩, ⟨U₂, hV₂⟩]

/-- **The classes of two matched thickened spines match.** -/
theorem IsThickened.exists_classMatching [FiniteDimensional ℝ E]
    (hfull : IsFullSingular hT.spine.finite)
    (hspec : IsSpecialPolyhedron (restrict K A).space) :
    ∃ ψ : Finset E → Set (Finset E) → Set (Finset F),
      (∀ s ∈ (restrict K A).faces,
        BijOn (ψ s) {S | IsClassAt K A s S} {S | IsClassAt K' A' (s.image φ) S}) ∧
      ∀ s ∈ (restrict K A).faces, ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U,
        IsClassAt K A t S → IsClassAt K A s U → S ⊆ U → ψ t S ⊆ ψ s U := by
  classical
  set L := restrict K A
  set Sg := singularSet hT.spine.finite
  -- one flip for each region
  have hflip : ∀ R : Set (Finset E), ∃ b, ∀ σ₀, IsOuterAt L Sg ∅ σ₀ → outerClass L Sg ∅ σ₀ = R →
      ∀ σ ∈ R, ∀ q ∈ σ, q ∈ Sg →
        IsFlip (K' := K') (A' := A') hT name name' φ {q} σ b := fun R ↦ by
    by_cases h : ∃ σ₀, IsOuterAt L Sg ∅ σ₀ ∧ outerClass L Sg ∅ σ₀ = R
    · obtain ⟨σ₀, h₀, rfl⟩ := h
      obtain ⟨b, hb⟩ := exists_flip_region hT hT' hφ hname hmono hname' hmono' hfull hspec h₀
      exact ⟨b, fun _ _ _ ↦ hb⟩
    · exact ⟨false, fun σ₀ h₁ h₂ ↦ absurd ⟨σ₀, h₁, h₂⟩ h⟩
  choose flip hflip using hflip
  let fl : Finset E → Bool := fun s ↦ flip (outerClass L Sg ∅ s)
  let ψ : Finset E → Set (Finset E) → Set (Finset F) := fun s U ↦
    if ↑s ⊆ Sg then Classical.epsilon fun V ↦ IsReachMatch (K' := K') (A' := A') hT φ s U V
    else Classical.epsilon fun V ↦
      IsClassAt K' A' (s.image φ) V ∧ name' (s.image φ) V = xor (fl s) (name s U)
  have hregimg : ∀ {s}, s ∈ L.faces → ¬ ↑s ⊆ Sg →
      ¬ ↑(s.image φ) ⊆ singularSet hT'.spine.finite := fun hs h h' ↦
    h ((coe_image_subset_singularSet_iff hT hT' hφ hs).1 h')
  have hψs : ∀ {s U}, s ∈ L.faces → ↑s ⊆ Sg → IsClassAt K A s U →
      IsReachMatch (K' := K') (A' := A') hT φ s U (ψ s U) := fun {s U} hs hsA hU ↦ by
    simp only [ψ, if_pos hsA]
    exact Classical.epsilon_spec
      (existsUnique_reachMatch hT hT' hφ (isReachFace_of_subset hT hfull hs hsA) hU).exists
  have hψr : ∀ {s U}, s ∈ L.faces → ¬ ↑s ⊆ Sg → IsClassAt K' A' (s.image φ) (ψ s U) ∧
      name' (s.image φ) (ψ s U) = xor (fl s) (name s U) := fun {s U} hs hsA ↦ by
    simp only [ψ, if_neg hsA]
    obtain ⟨W, hW, hW'⟩ := (hname' _ (hφ.image_mem hs) (hregimg hs hsA)).surjOn
      (mem_univ (xor (fl s) (name s U)))
    exact Classical.epsilon_spec
      (p := fun V ↦ IsClassAt K' A' (s.image φ) V ∧ _ = xor (fl s) (name s U)) ⟨W, hW, hW'⟩
  refine ⟨ψ, fun s hs ↦ ?_, fun s hs t ht hst S U hS hU hSU ↦ ?_⟩
  · by_cases hsA : ↑s ⊆ Sg
    · have hsf := isReachFace_of_subset hT hfull hs hsA
      refine ⟨fun U hU ↦ (hψs hs hsA hU).2.1, fun U hU U' hU' h ↦ ?_, fun V hV ↦ ?_⟩
      · exact (hψs hs hsA hU).eq_left hT hsf (h ▸ hψs hs hsA hU')
      · obtain ⟨U, hU⟩ := hsf.exists_reachMatch hT hT' hφ hV
        exact ⟨U, hU.1,
          (existsUnique_reachMatch hT hT' hφ hsf hU.1).unique (hψs hs hsA hU.1) hU⟩
    · refine ⟨fun U _ ↦ (hψr hs hsA).1, fun U hU U' hU' h ↦ ?_, fun V hV ↦ ?_⟩
      · have h₂ := (hψr (U := U) hs hsA).2
        rw [h, (hψr hs hsA).2] at h₂
        exact ((hname s hs hsA).injOn hU hU' (Bool.xor_right_inj.1 h₂).symm)
      · obtain ⟨U, hU, hU'⟩ :=
          (hname s hs hsA).surjOn (mem_univ (xor (fl s) (name' (s.image φ) V)))
        refine ⟨U, hU, (hname' _ (hφ.image_mem hs) (hregimg hs hsA)).injOn (hψr hs hsA).1 hV ?_⟩
        rw [(hψr hs hsA).2, hU', ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · by_cases htA : ↑t ⊆ Sg
    · have hsA : ↑s ⊆ Sg := (Finset.coe_subset.2 hst).trans htA
      rcases hst.eq_or_ssubset with rfl | hlt
      · obtain ⟨ρ, hρ⟩ := hS.nonempty
        rw [hS.eq_of_mem hU hρ (hSU hρ)]
      have hcard := Finset.card_lt_card hlt
      have hpos := (L.nonempty_of_mem_faces hs).card_pos
      rcases isReachFace_of_subset hT hfull ht htA with ⟨q, rfl, -, -⟩ | he
      · rw [Finset.card_singleton] at hcard
        omega
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.1
        (show s.card = 1 by have := he.2.1; omega)
      exact (hψs ht htA hS).mono hT hT' hφ he (hst (Finset.mem_singleton_self q))
        (hψs hs hsA hU) hSU
    obtain ⟨hW, hW'⟩ := hψr (U := S) ht htA
    by_cases hsA : ↑s ⊆ Sg
    · obtain ⟨q, hq⟩ := L.nonempty_of_mem_faces hs
      have hqA : q ∈ Sg := hsA hq
      have h₀ : IsOuterAt L Sg ∅ t := ⟨ht, Finset.empty_subset _, htA⟩
      have hb := hflip _ t h₀ rfl t .refl q (hst hq) hqA
      have hsf := isReachFace_of_subset hT hfull hs hsA
      have hbs : IsFlip (K' := K') (A' := A') hT name name' φ s t (fl t) := by
        rcases hsf with ⟨q', rfl, -, -⟩ | he
        · obtain rfl := Finset.mem_singleton.1 hq
          exact hb
        · exact hb.of_subset hT hT' hφ he hq
            (isReachFace_vertex hT hfull ht (hst hq) hqA)
      obtain ⟨W, hWc, hWV⟩ := exists_image_side hT ht hst hS hSU htA (hψs hs hsA hU)
      have hval := hbs U S _ W hS (hψs hs hsA hU) hSU hWc hWV
      rwa [(hname' _ (hφ.image_mem ht) (hregimg ht htA)).injOn hW hWc (hW'.trans hval.symm)]
    · have hts : t ∈ outerClass L Sg ∅ s :=
        mem_outerClass_empty ⟨hs, Finset.empty_subset _, hsA⟩ .refl ht htA (.inl hst)
      have hfl : fl t = fl s := congrArg flip (outerClass_eq hts)
      obtain ⟨W₁, ⟨hW₁, hWW₁⟩, -⟩ := hW.existsUnique_superset
        (Finset.image_subset_image hst : s.image φ ⊆ t.image φ)
      have := hmono' _ (hφ.image_mem hs) (hregimg hs hsA) _ (hφ.image_mem ht)
        (Finset.image_subset_image hst) _ _ hW hW₁ hWW₁
      rw [hW', hfl, hmono s hs hsA t ht hst S U hS hU hSU, ← (hψr hs hsA).2] at this
      rwa [(hname' _ (hφ.image_mem hs) (hregimg hs hsA)).injOn (hψr hs hsA).1 hW₁ this]

omit hname hmono hname' hmono' in
/-- **Matched thickened special spines have matched neighbourhoods.** -/
theorem IsThickened.exists_neighbourhoodBijection [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hc : IsCentreMap K c) (hc' : IsCentreMap K' c') (hfull : IsFullSingular hT.spine.finite)
    (hfull' : IsFullSingular hT'.spine.finite)
    (hspec : IsSpecialPolyhedron (restrict K A).space)
    (hspec' : IsSpecialPolyhedron (restrict K' A').space) :
    ∃ g, IsPiecewiseAffineBijOn g (⋃ i : BlockIndex K A, chainSet K c i.1)
        (⋃ i : BlockIndex K' A', chainSet K' c' i.1) ∧ g '' A = A' ∧
      ∀ s ∈ (restrict K A).faces, g (c s) = c' (s.image φ) := by
  obtain ⟨name, hname, hmono⟩ := hT.exists_names hfull hspec
    (image_spineSingularSet hT.spine.finite hspec.1)
  obtain ⟨name', hname', hmono'⟩ := hT'.exists_names hfull' hspec'
    (image_spineSingularSet hT'.spine.finite hspec'.1)
  obtain ⟨ψ, hψ, hψmono⟩ := IsThickened.exists_classMatching hT hT' hφ hname hmono hname' hmono'
    hfull hspec
  exact hT.exists_bijection hT' hc hc' hφ ψ hψ hψmono

end Canon.GluingSpines
