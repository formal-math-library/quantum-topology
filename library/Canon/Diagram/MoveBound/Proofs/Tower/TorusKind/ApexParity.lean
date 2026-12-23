/-
Coordinates whose colours tell the apexes apart.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ComplementColour
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedCollapse
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedExact
import Canon.Lemmas.NormalSurfaces.Closing.TwoSided
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum

/-!
# The parity of the apexes

Coordinates in a coned gluing tell the apexes apart when colours of the corners that change along
each edge by the number of its points are not constant on the apexes.  This kind of coordinates
meets every split and every division of its members.  Cut off below the apexes, the flat surface
of such coordinates separates two boundary components that make up the whole frontier; one of
other coordinates has a side without frontier points.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsApexSeparating`.
* `LowDimensionalTopology.Tower.IsApexSeparating.pick`, `LowDimensionalTopology.Tower.IsApexSeparating.part`.
* `LowDimensionalTopology.Tower.IsApexSeparating.separates`.
* `LowDimensionalTopology.Tower.exists_component_without_frontier`.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken
open Port (IsPLManifoldSet)
open LowDimensionalTopology.Tower.Carried (exists_complementColour)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- Coordinates with colours of the corners that are not constant on the apexes. -/
def IsApexSeparating (y : Fin (conedTets hK).card × Fin 10 → ℕ) : Prop :=
  (∀ f b, arcSum y f b = arcSum y ((conedGluing hK hX).partner f)
    ((conedGluing hK hX).vertexMap f b)) ∧
  ∃ u, IsVertexColour (conedGluing hK hX) y u ∧ ∃ t i t' i',
    conedVertex hK hX t i = none ∧ conedVertex hK hX t' i' = none ∧ u t i ≠ u t' i'

variable {hK hX}

/-- Coordinates of the coned gluing have colours. -/
theorem exists_isVertexColour_coned {y : Fin (conedTets hK).card × Fin 10 → ℕ}
    (hy : ∀ f b, arcSum y f b = arcSum y ((conedGluing hK hX).partner f)
      ((conedGluing hK hX).vertexMap f b)) :
    ∃ u, IsVertexColour (conedGluing hK hX) y u := by
  obtain ⟨u, hglue, hdiff⟩ := isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin
    (isEdgeCocycle_edgeParity (((conedGluing hK hX).solvesAll_matchingEquations_iff y).2 hy))
  refine ⟨u, hglue, fun ⟨(t, i, j), hij⟩ => ?_⟩
  have h := hdiff t i j
  rw [edgeParity, dif_neg hij, CharTwo.sub_eq_add, add_comm] at h
  exact h.symm

/-- One of two summands tells the apexes apart when their sum does. -/
theorem IsApexSeparating.of_add {y z : Fin (conedTets hK).card × Fin 10 → ℕ}
    (h : IsApexSeparating hK hX (y + z))
    (hy : ∀ f b, arcSum y f b = arcSum y ((conedGluing hK hX).partner f)
      ((conedGluing hK hX).vertexMap f b)) :
    IsApexSeparating hK hX y ∨ IsApexSeparating hK hX z := by
  obtain ⟨hm, u, hu, t, i, t', i', ht, ht', hne⟩ := h
  obtain ⟨v, hv⟩ := exists_isVertexColour_coned hy
  by_cases hc : v t i = v t' i'
  · refine Or.inr ⟨fun f b => ?_, fun s j => u s j + v s j,
      ⟨fun f j hj => by simp only [hu.glue f j hj, hv.glue f j hj], fun o => ?_⟩,
      t, i, t', i', ht, ht', fun e => hne ?_⟩
    · have h := hm f b
      rw [arcSum_add, arcSum_add, hy f b] at h
      omega
    · show u o.1.1 o.1.2.1 + v o.1.1 o.1.2.1 + (u o.1.1 o.1.2.2 + v o.1.1 o.1.2.2) = _
      rw [add_add_add_comm, hu.edge o, hv.edge o, edgeCount_add, Nat.cast_add]
      linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero]))
    · change u t i + v t i = u t' i' + v t' i' at e
      rw [hc] at e
      exact add_right_cancel e
  · exact Or.inl ⟨hy, v, hv, t, i, t', i', ht, ht', hc⟩

/-- **Every split has such a side.** -/
theorem IsApexSeparating.pick {x y : Fin (conedTets hK).card × Fin 10 → ℕ}
    (h : IsApexSeparating hK hX x) (hyx : y ≤ x)
    (hy : ∀ f b, arcSum y f b = arcSum y ((conedGluing hK hX).partner f)
      ((conedGluing hK hX).vertexMap f b)) :
    IsApexSeparating hK hX y ∨ IsApexSeparating hK hX (x - y) := by
  have hrest : y + (x - y) = x := funext fun i => Nat.add_sub_cancel' (hyx i)
  exact IsApexSeparating.of_add (hrest.symm ▸ h) hy

/-- **Every division of such coordinates has such a side.** -/
theorem IsApexSeparating.part {z : Fin (conedTets hK).card × Fin 10 → ℕ}
    (h : IsApexSeparating hK hX z) (hc : IsCompatible z)
    {R : Set (Fin (conedTets hK).card × Fin 10 × ℕ)} (hR : IsPieceSet (conedGluing hK hX) z R) :
    IsApexSeparating hK hX (NormalSurfaces.piecePart z R) ∨
      IsApexSeparating hK hX (NormalSurfaces.piecePart z Rᶜ) :=
  IsApexSeparating.of_add ((piecePart_add_compl (x := z) (R := R)).symm ▸ h)
    (arcSum_piecePart_eq hc h.1 hR)

variable {y : Fin (conedTets hK).card × Fin 10 → ℕ} {b : ℝ}

/-- The weight of a point of a tetrahedron with an apex. -/
theorem apexWeight_mk_of_apex {t : Fin (conedTets hK).card} {i : Fin 4}
    (hi : conedVertex hK hX t i = none) (z : stdSimplex ℝ (Fin 4)) :
    apexWeight hK hX (Quot.mk _ ⟨t, z⟩) = (z : Fin 4 → ℝ) i := by
  show ∑ j, (z : Fin 4 → ℝ) j • (conedVertex hK hX t j).elim (1 : ℝ) (fun _ => 0) = _
  rw [Finset.sum_eq_single i (fun j _ hj => by
    cases h : conedVertex hK hX t j with
    | none => exact absurd (conedVertex_injective hK hX t (h.trans hi.symm)) hj
    | some a => simp) (by simp), hi]
  simp

/-- A point of positive weight has an apex in its tetrahedron. -/
theorem exists_apex_of_pos {t : Fin (conedTets hK).card} {z : stdSimplex ℝ (Fin 4)}
    (h : 0 < apexWeight hK hX (Quot.mk _ ⟨t, z⟩)) : ∃ i, conedVertex hK hX t i = none := by
  by_contra! hn
  refine h.ne' ((Finset.sum_eq_zero fun i _ => ?_ :
    ∑ i, (z : Fin 4 → ℝ) i • (conedVertex hK hX t i).elim (1 : ℝ) (fun _ => 0) = 0))
  cases hv : conedVertex hK hX t i with
  | none => exact absurd hv (hn i)
  | some a => simp

/-- A preconnected set off the surface has one colour. -/
theorem colour_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {S T : Set X}
    {col : X → ZMod 2} (hopen : ∀ c, IsOpen {q | q ∉ S ∧ col q = c}) (hT : IsPreconnected T)
    (hTS : Disjoint T S) {p q : X} (hp : p ∈ T) (hq : q ∈ T) : col p = col q := by
  have hsub : T ⊆ {r | r ∉ S ∧ col r = col p} ∪ {r | r ∉ S ∧ col r = col p + 1} :=
    fun r hr => by
      have hrS := disjoint_left.1 hTS hr
      rcases (by decide : ∀ c d : ZMod 2, c = d ∨ c = d + 1) (col r) (col p) with e | e
      exacts [Or.inl ⟨hrS, e⟩, Or.inr ⟨hrS, e⟩]
  have hdisj : Disjoint {r | r ∉ S ∧ col r = col p} {r | r ∉ S ∧ col r = col p + 1} :=
    disjoint_left.2 fun r h h' =>
      (by decide : ∀ c : ZMod 2, c ≠ c + 1) (col p) (h.2.symm.trans h'.2)
  have h := hT.subset_left_of_subset_union (hopen _) (hopen _) hdisj hsub
    ⟨p, hp, disjoint_left.1 hTS hp, rfl⟩
  exact (h hq).2.symm

/-- A point at the level of the cut has the colour of the apex of its tetrahedron. -/
theorem colour_eq_apexColour {u : Fin (conedTets hK).card → Fin 4 → ZMod 2}
    {col : (conedGluing hK hX).space → ZMod 2}
    (hopen : ∀ c, IsOpen {q | q ∉ flatSurface y (conedGluing hK hX) ∧ col q = c})
    (hcorner : ∀ t i, toSpace (conedGluing hK hX) t (cornerPoint i) ∉
      flatSurface y (conedGluing hK hX) ∧ col (toSpace _ t (cornerPoint i)) = u t i)
    (hS : ∀ z ∈ flatSurface y (conedGluing hK hX), apexWeight hK hX z < b)
    {t : Fin (conedTets hK).card} {i : Fin 4} (hi : conedVertex hK hX t i = none)
    {z : stdSimplex ℝ (Fin 4)} (hz : b ≤ apexWeight hK hX (toSpace _ t z)) :
    col (toSpace (conedGluing hK hX) t z) = u t i := by
  rw [← (hcorner t i).2]
  have hpre : IsPreconnected (range fun r : unitInterval =>
      toSpace (conedGluing hK hX) t (segPoint z (cornerPoint i) r)) :=
    isPreconnected_range (continuous_quot_mk.comp
      (continuous_sigmaMk.comp (continuous_segPoint.comp
        ((continuous_const (y := (z, cornerPoint i))).prodMk continuous_id))))
  refine colour_eq_of_isPreconnected hopen hpre (disjoint_left.2 ?_)
    ⟨⟨0, le_rfl, zero_le_one⟩, congrArg _ (Subtype.ext (funext fun j => ?_))⟩
    ⟨⟨1, zero_le_one, le_rfl⟩, congrArg _ (Subtype.ext (funext fun j => ?_))⟩
  · rintro _ ⟨r, rfl⟩ hmem
    have h := hS _ hmem
    rw [apexWeight_mk_of_apex hi] at h hz
    have he : (segPoint z (cornerPoint i) r : Fin 4 → ℝ) i =
        (1 - (r : ℝ)) * (z : Fin 4 → ℝ) i + r := by
      show (1 - (r : ℝ)) * (z : Fin 4 → ℝ) i + r * (Pi.single i 1 : Fin 4 → ℝ) i = _
      rw [Pi.single_eq_same, mul_one]
    rw [he] at h
    nlinarith [r.2.1, r.2.2, coord_le_one z i]
  · show (1 - (0 : ℝ)) * (z : Fin 4 → ℝ) j + 0 * _ = _
    rw [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · show (1 - (1 : ℝ)) * (z : Fin 4 → ℝ) j + 1 * _ = _
    rw [sub_self, zero_mul, zero_add, one_mul]
    rfl

/-- **Coordinates that tell the apexes apart separate the two boundary components.** -/
theorem IsApexSeparating.separates (hy : IsFlatCoordinates (conedGluing hK hX) y)
    (hP : IsApexSeparating hK hX y) (hb0 : 0 < b) (hb1 : b < 1)
    (hS : ∀ z ∈ flatSurface y (conedGluing hK hX), apexWeight hK hX z < b)
    (e : {z // apexWeight hK hX z ≤ b} ≃ₜ K.space)
    (hfr : ∀ z, (e z : EuclideanSpace ℝ (Fin 3)) ∈ frontier K.space ↔
      apexWeight hK hX z = b)
    {A B : Set K.space} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hcover : ∀ p : K.space, (p : EuclideanSpace ℝ (Fin 3)) ∈ frontier K.space ↔ p ∈ A ∪ B)
    {a a' : K.space} (ha : a ∈ A) (ha' : a' ∈ B) :
    let F := e '' (Subtype.val ⁻¹' flatSurface y (conedGluing hK hX))
    a ∉ F ∧ a' ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ a' := by
  intro F
  obtain ⟨-, u, hu, t, i, t', i', ht, ht', hne⟩ := hP
  obtain ⟨col, hopen, hcorner, -⟩ := exists_complementColour hy hu
  let colK : K.space → ZMod 2 := fun p => col (e.symm p).1
  have hmem : ∀ p, p ∈ F ↔ (e.symm p).1 ∈ flatSurface y (conedGluing hK hX) := fun p =>
    ⟨fun ⟨z, hz, he⟩ => by rw [← he, e.symm_apply_apply]; exact hz,
      fun h => ⟨_, h, e.apply_symm_apply p⟩⟩
  have hopenK : ∀ c, IsOpen {p | p ∉ F ∧ colK p = c} := fun c => by
    simp only [hmem]
    exact (hopen c).preimage (continuous_subtype_val.comp e.symm.continuous)
  have hlevel : ∀ p ∈ A ∪ B, apexWeight hK hX (e.symm p).1 = b := fun p hp =>
    (hfr _).1 (by rw [e.apply_symm_apply]; exact (hcover p).2 hp)
  have hoff : ∀ p ∈ A ∪ B, p ∉ F := fun p hp h => (hS _ ((hmem p).1 h)).ne (hlevel p hp)
  -- a point at the level below each apex
  have hbelow : ∀ {t i}, conedVertex hK hX t i = none →
      ∃ p ∈ A ∪ B, colK p = u t i := fun {t i} ht => by
    obtain ⟨j, hj⟩ := exists_ne i
    let z := segPoint (cornerPoint j) (cornerPoint i) ⟨b, hb0.le, hb1.le⟩
    have hz : apexWeight hK hX (toSpace _ t z) = b := by
      rw [apexWeight_mk_of_apex ht]
      show (1 - b) * (Pi.single j 1 : Fin 4 → ℝ) i + b * (Pi.single i 1 : Fin 4 → ℝ) i = b
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hj.symm]
      ring
    refine ⟨e ⟨_, hz.le⟩, (hcover _).1 ((hfr _).2 hz), ?_⟩
    simp only [colK, e.symm_apply_apply]
    exact colour_eq_apexColour hopen hcorner hS ht hz.ge
  have hsame : ∀ {T : Set K.space}, IsPreconnected T → T ⊆ A ∪ B → ∀ p ∈ T, ∀ q ∈ T,
      colK p = colK q := fun hT hsub p hp q hq =>
    colour_eq_of_isPreconnected hopenK hT
      (disjoint_left.2 fun r hr => hoff r (hsub hr)) hp hq
  obtain ⟨p, hp, hpc⟩ := hbelow ht
  obtain ⟨q, hq, hqc⟩ := hbelow ht'
  have hcol : colK a ≠ colK a' := fun h => hne (by
    rw [← hpc, ← hqc]
    have hval : ∀ r ∈ A ∪ B, colK r = colK a := by
      rintro r (hr | hr)
      · exact hsame hA subset_union_left r hr a ha
      · exact (hsame hB subset_union_right r hr a' ha').trans h.symm
    rw [hval p hp, hval q hq])
  refine ⟨hoff a (Or.inl ha), hoff a' (Or.inr ha'), fun h => hcol ?_⟩
  exact colour_eq_of_isPreconnected hopenK isPreconnected_connectedComponentIn
    (disjoint_left.2 fun r hr => connectedComponentIn_subset _ _ hr)
    (mem_connectedComponentIn (hoff a (Or.inl ha)))
    (h ▸ mem_connectedComponentIn (hoff a' (Or.inr ha')))

/-- **Other coordinates have a side without frontier points.** -/
theorem exists_component_without_frontier (hy : IsFlatCoordinates (conedGluing hK hX) y)
    (hP : ¬ IsApexSeparating hK hX y) (hb0 : 0 < b)
    (hne : (flatSurface y (conedGluing hK hX)).Nonempty)
    (hS : ∀ z ∈ flatSurface y (conedGluing hK hX), apexWeight hK hX z < b)
    (e : {z // apexWeight hK hX z ≤ b} ≃ₜ K.space)
    (hfr : ∀ z, (e z : EuclideanSpace ℝ (Fin 3)) ∈ frontier K.space ↔
      apexWeight hK hX z = b) :
    let F := e '' (Subtype.val ⁻¹' flatSurface y (conedGluing hK hX))
    ∃ q, q ∉ F ∧
      ∀ p ∈ connectedComponentIn Fᶜ q, (p : EuclideanSpace ℝ (Fin 3)) ∉ frontier K.space := by
  intro F
  obtain ⟨u, hu⟩ := exists_isVertexColour_coned (hK := hK) (hX := hX) hy.matching
  obtain ⟨col, hopen, hcorner, hnear⟩ := exists_complementColour hy hu
  -- the colour of all apexes
  obtain ⟨c₀, hc₀⟩ : ∃ c, ∀ t i, conedVertex hK hX t i = none → u t i = c := by
    by_cases h : ∃ t i, conedVertex hK hX t i = none
    · obtain ⟨t, i, hti⟩ := h
      exact ⟨u t i, fun t' i' h' => not_not.1 fun hd =>
        hP ⟨hy.matching, u, hu, t', i', t, i, h', hti, hd⟩⟩
    · exact ⟨0, fun t i hti => absurd ⟨t, i, hti⟩ h⟩
  obtain ⟨s, hs⟩ := hne
  have hW : IsOpen {z | apexWeight hK hX z < b} :=
    isOpen_lt (continuous_vertexSum hK hX _) continuous_const
  obtain ⟨z₀, hz₀b, hz₀, hz₀c⟩ := mem_closure_iff.1 (hnear (c₀ + 1) hs) _ hW (hS s hs)
  let colK : K.space → ZMod 2 := fun p => col (e.symm p).1
  have hmem : ∀ p, p ∈ F ↔ (e.symm p).1 ∈ flatSurface y (conedGluing hK hX) := fun p =>
    ⟨fun ⟨z, hz, he⟩ => by rw [← he, e.symm_apply_apply]; exact hz,
      fun h => ⟨_, h, e.apply_symm_apply p⟩⟩
  have hopenK : ∀ c, IsOpen {p | p ∉ F ∧ colK p = c} := fun c => by
    simp only [hmem]
    exact (hopen c).preimage (continuous_subtype_val.comp e.symm.continuous)
  set q := e ⟨z₀, le_of_lt hz₀b⟩
  have hq : q ∉ F := fun h => hz₀ (by simpa [q] using (hmem q).1 h)
  refine ⟨q, hq, fun p hp hpf => (by decide : ∀ c : ZMod 2, c ≠ c + 1) c₀ ?_⟩
  have hqc : colK q = c₀ + 1 := by simpa [colK, q] using hz₀c
  rw [← hqc, ← colour_eq_of_isPreconnected hopenK isPreconnected_connectedComponentIn
    (disjoint_left.2 fun r hr => connectedComponentIn_subset _ _ hr) hp
    (mem_connectedComponentIn hq)]
  have hw := (hfr (e.symm p)).1 (by rw [e.apply_symm_apply]; exact hpf)
  show c₀ = col (e.symm p).1
  obtain ⟨⟨t, z⟩, hz⟩ := Quot.exists_rep (e.symm p).1
  rw [← hz] at hw ⊢
  obtain ⟨i, hi⟩ := exists_apex_of_pos (hK := hK) (hX := hX) (hw.symm ▸ hb0)
  exact ((colour_eq_apexColour hopen hcorner hS hi hw.ge).trans (hc₀ t i hi)).symm

end LowDimensionalTopology.Tower

end
