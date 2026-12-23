/-
Maps of patterns along simplicial permutations.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Simplicial
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscClass
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal

/-!
# Maps of patterns

A renumbering of the points of a pattern, perhaps along a simplicial permutation of the vertices,
that commutes with the arcs takes disc patterns to disc patterns and reduced patterns to reduced
ones, labels being carried back by a homomorphism compatible with the cocycle.

## Main definitions

* `SmithConjecture.Engine.IsPatternMap`: such a map.

## Main results

* `SmithConjecture.Engine.IsPatternMap.isDisc`: disc patterns go to disc patterns.
* `SmithConjecture.Engine.IsPatternMap.isReduced`: reduced patterns go to reduced patterns.
-/

open Finset

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex Exchange

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {σ : Equiv.Perm V}
  {φ : Finset V × ℤ → Finset V × ℤ} {P Q : K.Pattern}

/-- Boundary triangles go to boundary triangles. -/
theorem IsSimplicial.isBoundaryTriangle_image (hσ : IsSimplicial K σ) {F : Finset V}
    (hF : K.IsBoundaryTriangle F) : K.IsBoundaryTriangle (F.image σ) := by
  refine ⟨hσ.image_mem_triangles hF.1, hF.2 ▸ (Finset.card_bij' (fun s _ => s.image σ.symm)
    (fun s _ => s.image σ) (fun s hs => ?_) (fun s hs => ?_)
    (fun s _ => by simp [Finset.image_image]) fun s _ => by simp [Finset.image_image])⟩
  · obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
    refine Finset.mem_filter.2 ⟨hσ.symm.map_mem s hs, ?_⟩
    have := Finset.image_subset_image (f := σ.symm) hFs
    rwa [image_symm_image] at this
  · obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hσ.map_mem s hs, Finset.image_subset_image hFs⟩

/-- A bijection of the points of two patterns over a simplicial permutation that commutes with the
arcs. -/
structure IsPatternMap (σ : Equiv.Perm V) (φ : Finset V × ℤ → Finset V × ℤ) (P Q : K.Pattern) :
    Prop where
  simplicial : IsSimplicial K σ
  bijOn : Set.BijOn φ P.pts Q.pts
  fst_eq : ∀ x ∈ P.pts, (φ x).1 = x.1.image σ
  map_partner : ∀ F x, P.IsIncidence F x → φ (P.partner F x) = Q.partner (F.image σ) (φ x)

/-- The image of a pattern is a map. -/
theorem isPatternMap_mapPattern (hσ : IsSimplicial K σ) (P : K.Pattern) :
    IsPatternMap σ (mapPoint σ) P (mapPattern hσ P) where
  simplicial := hσ
  bijOn := ⟨fun _ hx => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx),
    (Function.LeftInverse.injective (mapPoint_symm_mapPoint σ)).injOn,
    fun _ hy => (Finset.mem_image.1 (Finset.mem_coe.1 hy)).imp fun _ h => h⟩
  fst_eq _ _ := rfl
  map_partner _ _ _ := (partner_mapPattern hσ).symm

namespace IsPatternMap

/-- Incidences go to incidences. -/
theorem isIncidence (h : IsPatternMap σ φ P Q) {F : Finset V} {x : Finset V × ℤ}
    (hi : P.IsIncidence F x) : Q.IsIncidence (F.image σ) (φ x) :=
  ⟨h.simplicial.image_mem_triangles hi.1, h.bijOn.mapsTo hi.2.1,
    h.fst_eq x hi.2.1 ▸ Finset.image_subset_image hi.2.2⟩

/-- The inverse map. -/
theorem symm [Nonempty V] (h : IsPatternMap σ φ P Q) :
    IsPatternMap σ.symm (Function.invFunOn φ P.pts) Q P := by
  have hmem : ∀ y ∈ Q.pts, Function.invFunOn φ P.pts y ∈ P.pts ∧
      φ (Function.invFunOn φ P.pts y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (h.bijOn.surjOn hy), Function.invFunOn_eq (h.bijOn.surjOn hy)⟩
  have hfst : ∀ y ∈ Q.pts, (Function.invFunOn φ P.pts y).1 = y.1.image σ.symm := fun y hy => by
    conv_rhs => rw [← (hmem y hy).2, h.fst_eq _ (hmem y hy).1, image_symm_image]
  refine ⟨h.simplicial.symm, h.bijOn.symm (h.bijOn.invOn_invFunOn).symm, hfst, fun F y hi => ?_⟩
  have hx : P.IsIncidence (F.image σ.symm) (Function.invFunOn φ P.pts y) :=
    ⟨h.simplicial.symm.image_mem_triangles hi.1, (hmem y hi.2.1).1,
      hfst y hi.2.1 ▸ Finset.image_subset_image hi.2.2⟩
  refine h.bijOn.injOn (hmem _ hi.partner.2.1).1 hx.partner.2.1 ?_
  rw [(hmem _ hi.partner.2.1).2, h.map_partner _ _ hx, (hmem y hi.2.1).2]
  simp [Finset.image_image]

/-- A connected pattern goes to a connected one. -/
theorem isConnected (h : IsPatternMap σ φ P Q) (hc : P.IsConnected) : Q.IsConnected := by
  obtain ⟨x₀, hx₀⟩ := hc.1
  refine ⟨⟨φ x₀, h.bijOn.mapsTo hx₀⟩, fun f hf y hy z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn hy
  obtain ⟨w, hw, rfl⟩ := h.bijOn.surjOn hz
  exact hc.2 (f ∘ φ) (fun F u hi => by
    rw [Function.comp_apply, h.map_partner F u hi]
    exact hf _ _ (h.isIncidence hi)) x hx w hw

open Classical in
/-- Functions on the incidences carried back along a map. -/
def pull (σ : Equiv.Perm V) (φ : Finset V × ℤ → Finset V × ℤ) (P : K.Pattern) :
    (Finset V → Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] Finset V → Finset V × ℤ → ZMod 2 where
  toFun c F x := if P.IsIncidence F x then c (F.image σ) (φ x) else 0
  map_add' a b := funext₂ fun F x => by by_cases hi : P.IsIncidence F x <;> simp [hi]
  map_smul' r a := funext₂ fun F x => by by_cases hi : P.IsIncidence F x <;> simp [hi]

/-- Cycles on one tetrahedron are carried back to cycles on one tetrahedron. -/
theorem pull_mem_cyclesIn (h : IsPatternMap σ φ P Q) {s : Finset V}
    {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ Q.cycles) :
    pull σ φ P c ∈ P.cycles ∧
      ((∀ F x, ¬ F ⊆ s → c F x = 0) → pull σ φ P c ∈ P.cyclesIn (s.image σ.symm)) := by
  classical
  obtain ⟨⟨hc₀, hc₁⟩, hb⟩ := hc
  have hcyc : pull σ φ P c ∈ P.cycles := by
    refine ⟨⟨fun F x hi => if_neg hi, fun F x hi => ?_⟩, funext fun x => ?_⟩
    · show (if _ then _ else _) = (if _ then _ else _)
      rw [if_pos hi.partner, if_pos hi, h.map_partner F x hi]
      exact hc₁ _ _ (h.isIncidence hi)
    · show ∑ F ∈ K.trianglesAt x.1, (if P.IsIncidence F x then c (F.image σ) (φ x) else 0) = 0
      by_cases hx : x ∈ P.pts
      · refine Eq.trans ?_ (congrFun hb (φ x))
        refine Finset.sum_bij' (fun F _ => F.image σ) (fun F _ => F.image σ.symm)
          (fun F hF => ?_) (fun F hF => ?_) (fun F _ => by simp [Finset.image_image])
          (fun F _ => by simp [Finset.image_image]) fun F hF => ?_
        · obtain ⟨hF, hxF⟩ := Finset.mem_filter.1 hF
          exact Finset.mem_filter.2 ⟨h.simplicial.image_mem_triangles hF,
            h.fst_eq x hx ▸ Finset.image_subset_image hxF⟩
        · obtain ⟨hF, hxF⟩ := Finset.mem_filter.1 hF
          refine Finset.mem_filter.2 ⟨h.simplicial.symm.image_mem_triangles hF, ?_⟩
          have := Finset.image_subset_image (f := σ.symm) hxF
          rwa [h.fst_eq x hx, image_symm_image] at this
        · obtain ⟨hF, hxF⟩ := Finset.mem_filter.1 hF
          exact if_pos ⟨hF, hx, hxF⟩
      · exact Finset.sum_eq_zero fun F _ => if_neg fun hi => hx hi.2.1
  refine ⟨hcyc, fun hs => ⟨hcyc, fun F x hF => ?_⟩⟩
  show (if _ then _ else _) = (0 : ZMod 2)
  split_ifs
  · refine hs _ _ fun hFs => hF ?_
    simpa [Finset.image_image] using Finset.image_subset_image (f := σ.symm) hFs
  · rfl

/-- An acyclic pattern goes to an acyclic one. -/
theorem isAcyclic [Nonempty V] (h : IsPatternMap σ φ P Q) (hP : P.IsAcyclic) : Q.IsAcyclic := by
  classical
  intro c hc
  set ψ := Function.invFunOn φ P.pts
  have hback : pull σ.symm ψ Q (pull σ φ P c) = c := funext₂ fun F y => by
    show (if _ then (if _ then _ else _) else _) = _
    by_cases hi : Q.IsIncidence F y
    · rw [if_pos hi, if_pos (h.symm.isIncidence hi), Function.invFunOn_eq (h.bijOn.surjOn hi.2.1)]
      simp [Finset.image_image]
    · rw [if_neg hi, hc.1.1 F y hi]
  rw [← hback]
  have hmap : P.boundaries.map (pull σ.symm ψ Q) ≤ Q.boundaries := by
    simp only [Pattern.boundaries, Submodule.map_iSup]
    refine iSup₂_le fun s hs => ?_
    rintro _ ⟨d, hd, rfl⟩
    refine Submodule.mem_iSup_of_mem (s.image σ) (Submodule.mem_iSup_of_mem
      (h.simplicial.map_mem s hs) ?_)
    have := (h.symm.pull_mem_cyclesIn (s := s) hd.1).2 hd.2
    rwa [Equiv.symm_symm] at this
  exact hmap (Submodule.mem_map_of_mem (hP (h.pull_mem_cyclesIn (s := ∅) hc).1))

variable {G : Type*} [Group G] {w : V → V → G}

/-- An essential rim goes to an essential rim. -/
theorem essential (h : IsPatternMap σ φ P Q) (ψ : G →* G)
    (hψ : ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ψ (w (σ a) (σ b)) = w a b)
    (hP : IsEssentialRim P w) : IsEssentialRim Q w := by
  intro f hf
  refine hP (fun x => ψ (f (φ x))) fun F x hi hb a b ha hb' => ?_
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hi.1
  have hleast : ∀ {z : Finset V × ℤ} {c : V}, z ∈ P.pts → z.1 ⊆ F → IsLeast (↑z.1 : Set V) c →
      IsLeast (↑(φ z).1 : Set V) (σ c) := fun {z c} hz hzF hc => by
    rw [h.fst_eq z hz, Finset.coe_image]
    exact (((h.simplicial.strictMonoOn s hs).monotoneOn).mono
      fun u hu => hFs (hzF hu)).map_isLeast hc
  have e := hf (F.image σ) (φ x) (h.isIncidence hi) (h.simplicial.isBoundaryTriangle_image hb)
    (σ a) (σ b) (hleast hi.2.1 hi.2.2 ha)
    (h.map_partner F x hi ▸ hleast hi.partner.2.1 hi.partner.2.2 hb')
  simp only [h.map_partner F x hi, e, map_mul]
  rw [hψ F hb a (hi.2.2 ha.1) b (hi.partner.2.2 hb'.1)]

/-- **Disc patterns go to disc patterns.** -/
theorem isDisc [Nonempty V] (h : IsPatternMap σ φ P Q) (ψ : G →* G)
    (hψ : ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ψ (w (σ a) (σ b)) = w a b)
    (hP : IsDisc w P) : IsDisc w Q :=
  ⟨h.isConnected hP.isConnected, h.isAcyclic hP.isAcyclic, h.essential ψ hψ hP.essential⟩

open Pattern in
/-- The curve at an image point lies in the image of the curve. -/
theorem curve_subset_image (h : IsPatternMap σ φ P Q) {s t : Finset V} (hs : s ∈ K.tets)
    (ht : t ∈ K.tets) (hts : t.image σ = s) (y : Q.ptsIn s) (x : P.ptsIn t) (hxy : φ x = y) :
    Q.curve hs y ⊆ (P.curve ht x).image φ := by
  classical
  subst hts
  have hC := isClosedIn_curve (P := P) ht x
  have hcl : Q.IsClosedIn (t.image σ) ((P.curve ht x).image φ) := by
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha F hF hFs => ?_⟩ <;>
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    · exact h.bijOn.mapsTo (hC.mem_pts b hb)
    · rw [h.fst_eq b (hC.mem_pts b hb)]
      exact Finset.image_subset_image (hC.subset b hb)
    · obtain ⟨hF, hbF⟩ := Finset.mem_filter.1 hF
      have hFi : P.IsIncidence (F.image σ.symm) b := ⟨h.simplicial.symm.image_mem_triangles hF,
        hC.mem_pts b hb, by
          have := Finset.image_subset_image (f := σ.symm) hbF
          rwa [h.fst_eq b (hC.mem_pts b hb), image_symm_image] at this⟩
      refine Finset.mem_image.2 ⟨_, hC.partner_mem b hb _ (Finset.mem_filter.2 ⟨hFi.1, hFi.2.2⟩)
        ((Finset.image_subset_image hFs).trans (image_symm_image σ t).subset), ?_⟩
      rw [h.map_partner _ _ hFi]
      simp [Finset.image_image]
  exact hcl.curve_subset hs (Finset.mem_image.2 ⟨x, self_mem_curve ht x, hxy⟩)

/-- Reduced patterns go to reduced patterns. -/
theorem isReduced (h : IsPatternMap σ φ P Q) (hR : P.IsReduced) : Q.IsReduced := by
  intro s hs y z hyz he
  obtain ⟨x, hx, hxy⟩ := h.bijOn.surjOn (Finset.mem_filter.1 y.2).1
  have hxs : x ∈ P.ptsIn (s.image σ.symm) := Finset.mem_filter.2 ⟨hx, by
    rw [← image_symm_image σ x.1, ← h.fst_eq x hx, hxy]
    exact Finset.image_subset_image (Finset.mem_filter.1 y.2).2⟩
  have hs' := h.simplicial.symm.map_mem s hs
  obtain ⟨u, hu, huz⟩ := Finset.mem_image.1 (h.curve_subset_image hs hs'
    (by simp [Finset.image_image]) y ⟨x, hxs⟩ hxy (Pattern.mem_curve.2 ⟨z.2, hyz⟩))
  obtain ⟨hu', hxu⟩ := Pattern.mem_curve.1 hu
  have hxu' : (⟨x, hxs⟩ : P.ptsIn _) = ⟨u, hu'⟩ := hR _ _ _ _ hxu
    (Finset.image_injective σ.injective (by
      rw [← h.fst_eq x hx, ← h.fst_eq u (Finset.mem_filter.1 hu').1, hxy, huz, he]))
  refine Subtype.ext ?_
  rw [← hxy, ← huz]
  exact congrArg φ (congrArg Subtype.val hxu')

end IsPatternMap

end SmithConjecture.Engine
