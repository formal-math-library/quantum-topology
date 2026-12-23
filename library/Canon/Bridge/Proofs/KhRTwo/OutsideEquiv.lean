/-
Equivalences of labelled states that keep the outside of a disc.
-/
import Canon.Bridge.Proofs.KhRTwo.OneInteger

/-!
# Equivalences that keep the outside of a disc

Two equivalences of the chains of drawn links that keep what lies outside a disc agree on homology,
up to one sign and torsion, if a third one leads to a link with at most one crossing in the disc.

## Main definitions

* `KhRTwo.Matches`: the crossings and arcs over a part of the plane are found again in a second
  link.
* `KhRTwo.IsOutsideEquiv`: equivalences of chains that keep what lies over a part of the plane.

## Main results

* `KhRTwo.IsOutsideEquiv.trans`: they compose.
* `KhRTwo.IsOutsideEquiv.exists_agree`: they agree rationally.
-/

noncomputable section

open Set
open Canon Canon.LinkHomology

namespace KhRTwo

variable {Z W V : Canon.DrawnDiagram} {S : Set (ℝ × ℝ)}

/-- The crossings and arcs of the first link over `S` are found again in the second at their images
under `h`. -/
structure Matches (Z W : Canon.DrawnDiagram) (h : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) : Prop where
  crossing : ∀ x, Z.drawing.crossingPoint x ∈ S →
    ∃ x', W.drawing.crossingPoint x' = h (Z.drawing.crossingPoint x)
  arc : ∀ y ∈ S, ∀ q, IsOver Z q y → ∃ q', IsOver W q' (h y)

/-- The map keeps both degrees of labelled states. -/
def KeepsDegrees (Z W : Canon.DrawnDiagram) (G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram) :
    Prop :=
  ∀ v g', G v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ g.homologicalDegree = g'.homologicalDegree ∧
    g.quantumDegree = g'.quantumDegree

/-- The chain maps `F` and `F'` are inverse on homology and keep the degrees and what lies over `S`,
which `h` takes to its places in the second link. -/
structure IsOutsideEquiv (Z W : Canon.DrawnDiagram) (h : Equiv.Perm (ℝ × ℝ)) (S : Set (ℝ × ℝ))
    (F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram)
    (F' : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ Z.diagram) : Prop where
  matches_to : Matches Z W h S
  matches_from : Matches W Z h.symm (h '' S)
  comm_to : khovanovDifferential ℤ W.diagram ∘ₗ F = F ∘ₗ khovanovDifferential ℤ Z.diagram
  comm_from : khovanovDifferential ℤ Z.diagram ∘ₗ F' = F' ∘ₗ khovanovDifferential ℤ W.diagram
  degrees_to : KeepsDegrees Z W F
  degrees_from : KeepsDegrees W Z F'
  keeps_to : KeepsOutside Z W h S F
  keeps_from : KeepsOutside W Z h.symm (h '' S) F'
  from_to : EqOnHomology ℤ (F' ∘ₗ F) LinearMap.id
  to_from : EqOnHomology ℤ (F ∘ₗ F') LinearMap.id

/-- What is found again over a part of the plane is found again over a smaller part. -/
theorem Matches.mono {h : ℝ × ℝ → ℝ × ℝ} {S' : Set (ℝ × ℝ)} (hm : Matches Z W h S) (hS : S' ⊆ S) :
    Matches Z W h S' :=
  ⟨fun x hx => hm.crossing x (hS hx), fun y hy => hm.arc y (hS hy)⟩

/-- What keeps a part of the plane keeps a smaller part. -/
theorem KeepsOutside.mono {h : ℝ × ℝ → ℝ × ℝ} {S' : Set (ℝ × ℝ)}
    {G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram} (hG : KeepsOutside Z W h S G) (hS : S' ⊆ S) :
    KeepsOutside Z W h S' G :=
  ⟨fun v g' hv => (hG.state v g' hv).imp fun _ h => ⟨h.1, fun x x' hx => h.2 x x' (hS hx)⟩,
    fun y hy => hG.dot y (hS hy)⟩

/-- What is found again twice is found again in the third link. -/
theorem Matches.comp {h k : ℝ × ℝ → ℝ × ℝ} (hk : Matches W V k (h '' S)) (hh : Matches Z W h S) :
    Matches Z V (k ∘ h) S where
  crossing x hx := by
    obtain ⟨x', hx'⟩ := hh.crossing x hx
    obtain ⟨x'', hx''⟩ := hk.crossing x' (hx' ▸ mem_image_of_mem h hx)
    exact ⟨x'', by rw [hx'', hx']; rfl⟩
  arc y hy q hq := by
    obtain ⟨q', hq'⟩ := hh.arc y hy q hq
    exact hk.arc _ (mem_image_of_mem h hy) q' hq'

/-- The composite of maps that keep the degrees does so. -/
theorem KeepsDegrees.comp {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
    {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram} (hG : KeepsDegrees W V G)
    (hF : KeepsDegrees Z W F) : KeepsDegrees Z V (G ∘ₗ F) := fun v g'' hv => by
  obtain ⟨g', hg', h1, h2⟩ := hG _ _ hv
  obtain ⟨g, hg, h3, h4⟩ := hF _ _ hg'
  exact ⟨g, hg, h3.trans h1, h4.trans h2⟩

/-- The composite of maps that keep the outside does so. -/
theorem KeepsOutside.comp {h k : ℝ × ℝ → ℝ × ℝ} {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
    {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram} (hG : KeepsOutside W V k (h '' S) G)
    (hF : KeepsOutside Z W h S F) (hm : Matches Z W h S) : KeepsOutside Z V (k ∘ h) S (G ∘ₗ F) where
  state v g'' hv := by
    obtain ⟨g', hg', hst'⟩ := hG.state _ _ hv
    obtain ⟨g, hg, hst⟩ := hF.state _ _ hg'
    refine ⟨g, hg, fun x x'' hx hx'' => ?_⟩
    obtain ⟨x', hx'⟩ := hm.crossing x hx
    exact (hst x x' hx hx').trans
      (hst' x' x'' (hx' ▸ mem_image_of_mem h hx) (by rw [hx', hx'']; rfl))
  dot y hy q q'' hq hq'' := by
    obtain ⟨q', hq'⟩ := hm.arc y hy q hq
    rw [← LinearMap.comp_assoc, hG.dot _ (mem_image_of_mem h hy) q' q'' hq' hq'',
      LinearMap.comp_assoc, hF.dot y hy q q' hq hq', LinearMap.comp_assoc]

/-- The composite of chain maps is one. -/
theorem comm_comp {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
    {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram}
    (hG : khovanovDifferential ℤ V.diagram ∘ₗ G = G ∘ₗ khovanovDifferential ℤ W.diagram)
    (hF : khovanovDifferential ℤ W.diagram ∘ₗ F = F ∘ₗ khovanovDifferential ℤ Z.diagram) :
    khovanovDifferential ℤ V.diagram ∘ₗ (G ∘ₗ F) =
      (G ∘ₗ F) ∘ₗ khovanovDifferential ℤ Z.diagram := by
  rw [← LinearMap.comp_assoc, hG, LinearMap.comp_assoc, hF, LinearMap.comp_assoc]

namespace IsOutsideEquiv

variable {h k : Equiv.Perm (ℝ × ℝ)} {F B : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
  {F' B' : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ Z.diagram}
  {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram}
  {G' : Chains ℤ V.diagram →ₗ[ℤ] Chains ℤ W.diagram}

/-- An equivalence that keeps a part of the plane keeps a smaller part. -/
theorem mono {S' : Set (ℝ × ℝ)} (hF : IsOutsideEquiv Z W h S F F') (hS : S' ⊆ S) :
    IsOutsideEquiv Z W h S' F F' :=
  ⟨hF.matches_to.mono hS, hF.matches_from.mono (image_mono hS), hF.comm_to, hF.comm_from,
    hF.degrees_to, hF.degrees_from, hF.keeps_to.mono hS, hF.keeps_from.mono (image_mono hS),
    hF.from_to, hF.to_from⟩

/-- The reverse of an equivalence. -/
theorem symm (hF : IsOutsideEquiv Z W h S F F') : IsOutsideEquiv W Z h.symm (h '' S) F' F := by
  have e : h.symm '' (h '' S) = S := h.symm_image_image S
  exact ⟨hF.matches_from, by rw [e]; exact hF.matches_to, hF.comm_from, hF.comm_to,
    hF.degrees_from, hF.degrees_to, hF.keeps_from, by rw [e]; exact hF.keeps_to, hF.to_from,
    hF.from_to⟩

/-- Equivalences compose. -/
theorem trans (hF : IsOutsideEquiv Z W h S F F') (hG : IsOutsideEquiv W V k (h '' S) G G') :
    IsOutsideEquiv Z V (h.trans k) S (G ∘ₗ F) (F' ∘ₗ G') := by
  have e : (h.trans k) '' S = k '' (h '' S) := by rw [image_image]; rfl
  have e' : k.symm '' (k '' (h '' S)) = h '' S := k.symm_image_image _
  have hFf : Matches W Z h.symm (k.symm '' (k '' (h '' S))) := by rw [e']; exact hF.matches_from
  have hFk : KeepsOutside W Z h.symm (k.symm '' (k '' (h '' S))) F' := by
    rw [e']; exact hF.keeps_from
  refine ⟨hG.matches_to.comp hF.matches_to, ?_, comm_comp hG.comm_to hF.comm_to,
    comm_comp hF.comm_from hG.comm_from, hG.degrees_to.comp hF.degrees_to,
    hF.degrees_from.comp hG.degrees_from, hG.keeps_to.comp hF.keeps_to hF.matches_to, ?_, ?_, ?_⟩
  · rw [e]
    exact hFf.comp hG.matches_from
  · rw [e]
    exact hFk.comp hG.keeps_from hG.matches_from
  · exact ((hG.from_to.comp_right hF.comm_to).comp_left hF.comm_from).trans hF.from_to
  · exact ((hF.to_from.comp_right hG.comm_from).comp_left hG.comm_to).trans hG.to_from

/-- **One integer.**  An equivalence of a link with itself that keeps what lies over `S` is an
integer on homology if another one leads to a link with at most one crossing off `S`. -/
theorem exists_eqOnHomology_smul {E E' : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ Z.diagram}
    {R : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ V.diagram}
    {R' : Chains ℤ V.diagram →ₗ[ℤ] Chains ℤ Z.diagram}
    (hE : IsOutsideEquiv Z Z (Equiv.refl _) S E E') (hR : IsOutsideEquiv Z V k S R R')
    (hcross : ∀ x x', V.drawing.crossingPoint x ∉ k '' S → V.drawing.crossingPoint x' ∉ k '' S →
      x = x')
    (hover : ∀ B (c : V.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ k '' S, IsOver V q y ∧
      markedCircle q B = c) :
    ∃ n : ℤ, EqOnHomology ℤ E (n • LinearMap.id) := by
  have e : k.symm '' (k '' S) = S := k.symm_image_image S
  have hE₁ : IsOutsideEquiv Z Z (Equiv.refl _) (k.symm '' (k '' S)) E E' := by rwa [e]
  have hR₁ : IsOutsideEquiv Z V k (Equiv.refl _ '' (k.symm '' (k '' S))) R R' := by
    rwa [e, Equiv.coe_refl, image_id]
  have hT := hR.symm.trans (hE₁.trans hR₁)
  have hid : k.symm.trans ((Equiv.refl _).trans k) = Equiv.refl _ := k.symm_trans_self
  rw [hid] at hT
  obtain ⟨n, hn⟩ := hT.keeps_to.exists_eq_smul hcross hover hT.degrees_to hT.comm_to
  refine ⟨n, ?_⟩
  have h1 : EqOnHomology ℤ (E ∘ₗ (R' ∘ₗ R)) E := hR.from_to.comp_left hE.comm_to
  have h2 : EqOnHomology ℤ ((R' ∘ₗ R) ∘ₗ (E ∘ₗ (R' ∘ₗ R))) (E ∘ₗ (R' ∘ₗ R)) :=
    hR.from_to.comp_right (comm_comp hE.comm_to (comm_comp hR.comm_from hR.comm_to))
  have h3 : (R' ∘ₗ R) ∘ₗ (E ∘ₗ (R' ∘ₗ R)) = n • (R' ∘ₗ R) := by
    calc (R' ∘ₗ R) ∘ₗ (E ∘ₗ (R' ∘ₗ R)) = R' ∘ₗ ((R ∘ₗ E) ∘ₗ R') ∘ₗ R := rfl
      _ = n • (R' ∘ₗ R) := by rw [hn, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp]
  exact (h1.symm.trans h2.symm).trans ((EqOnHomology.of_eq h3).trans (hR.from_to.zsmul n))

/-- **Equivalences that keep the outside agree**, up to one sign and torsion, if another one leads
to a link with at most one crossing in the disc. -/
theorem exists_agree {R : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ V.diagram}
    {R' : Chains ℤ V.diagram →ₗ[ℤ] Chains ℤ Z.diagram}
    (hF : IsOutsideEquiv Z W h S F F') (hB : IsOutsideEquiv Z W h S B B')
    (hR : IsOutsideEquiv Z V k S R R')
    (hcross : ∀ x x', V.drawing.crossingPoint x ∉ k '' S → V.drawing.crossingPoint x' ∉ k '' S →
      x = x')
    (hover : ∀ B (c : V.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ k '' S, IsOver V q y ∧
      markedCircle q B = c) :
    ∃ (ε : ℤˣ) (m : ℤ), m ≠ 0 ∧ ∀ z, khovanovDifferential ℤ Z.diagram z = 0 →
      m • (F z - (ε : ℤ) • B z) ∈ LinearMap.range (khovanovDifferential ℤ W.diagram) := by
  have hid : h.trans h.symm = Equiv.refl _ := h.self_trans_symm
  have hFB := hF.trans hB.symm
  have hBF := hB.trans hF.symm
  rw [hid] at hFB hBF
  obtain ⟨n, hn⟩ := hFB.exists_eqOnHomology_smul hR hcross hover
  obtain ⟨n', hn'⟩ := hBF.exists_eqOnHomology_smul hR hcross hover
  have hFn : EqOnHomology ℤ F (n • B) := (hB.to_from.comp_right hF.comm_to).symm.trans
    ((hn.comp_left hB.comm_to).trans (.of_eq (by rw [LinearMap.comp_smul, LinearMap.comp_id])))
  have hBn : EqOnHomology ℤ B (n' • F) := (hF.to_from.comp_right hB.comm_to).symm.trans
    ((hn'.comp_left hF.comm_to).trans (.of_eq (by rw [LinearMap.comp_smul, LinearMap.comp_id])))
  by_cases hnn : n * n' = 1
  · refine ⟨⟨n, n', hnn, by rwa [mul_comm]⟩, 1, one_ne_zero, fun z hz => ?_⟩
    rw [one_smul]
    exact hFn z hz
  · refine ⟨1, n * n' - 1, sub_ne_zero.2 hnn, fun z hz => ?_⟩
    have h1 : EqOnHomology ℤ F ((n * n') • F) := hFn.trans (by
      rw [mul_smul]
      exact hBn.zsmul n)
    have h2 : EqOnHomology ℤ B ((n * n') • B) := hBn.trans (by
      rw [mul_comm, mul_smul]
      exact hFn.zsmul n')
    have h3 := sub_mem (h2 z hz) (h1 z hz)
    simp only [LinearMap.smul_apply] at h3
    rw [Units.val_one, one_smul, sub_smul, one_smul, smul_sub]
    convert h3 using 1
    abel

end IsOutsideEquiv

end KhRTwo

end
