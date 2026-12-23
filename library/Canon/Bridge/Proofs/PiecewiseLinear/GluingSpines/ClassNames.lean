/-
Coherent names for the two sides of the regions of a thickened spine.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassPairs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RegionDisc
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalSides

/-!
# Names of the sides of regions

Around a face of a thickened special polyhedron that has a vertex off the singular set there are
two classes of faces, and each of them contains exactly one class at a larger face.  So the sides
form a double cover of the region.  As the core of a region has trivial cocycles the cover is
trivial: the sides can be named by two values, alike along inclusions.  The rim of a region,
being the boundary of a disc, is connected.

## Main results

* `Canon.GluingSpines.IsThickened.exists_names`: coherent names of the sides.
* `Canon.GluingSpines.reflTransGen_rim`: the faces of the rim of a region are joined in it.
-/

noncomputable section

open Set Geometry
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- A complex has a centre in each face. -/
theorem exists_isCentreMap (K : SimplicialComplex ℝ E) : ∃ c, IsCentreMap K c := by
  choose c hc using fun s : Finset E ↦ show ∃ z, s ∈ K.faces → z ∈ openFace s by
    by_cases hs : s ∈ K.faces
    · exact (openFace_nonempty (K.nonempty_of_mem_faces hs)).imp fun z hz _ ↦ hz
    · exact ⟨0, fun h ↦ absurd h hs⟩
  exact ⟨c, hc⟩

section Sides

variable {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E} {s t : Finset E}
  {U : Set (Finset E)}

namespace IsThickened

variable (hT : IsThickened K c A)
include hT

/-- A side of a region at a face reaches every triangle there. -/
theorem bounds_of_regional (hs : s ∈ (restrict K A).faces)
    (hreg : ¬ ↑s ⊆ singularSet hT.spine.finite) (ht : t ∈ (restrict K A).faces) (ht3 : t.card = 3)
    (hst : s ⊆ t) (hU : IsClassAt K A s U) : Bounds U t := by
  have hle := hT.spine.card_le s hs
  have hpos := ((restrict K A).nonempty_of_mem_faces hs).card_pos
  obtain ⟨v, hv, hvA⟩ := Set.not_subset.1 hreg
  obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h
    obtain rfl : v = q := Finset.mem_singleton.1 hv
    obtain ⟨n, hn⟩ := hT.spine.link v hs
    have hn0 : n = 0 := not_not.1 fun h ↦
      hvA ((mem_singularSet_iff_ne_zero hT.spine.finite hs hn).2 h)
    subst hn0
    have hvt : v ∈ t := hst hv
    have hf : t.erase v ∈ linkEdges hT.spine.finite v := Finset.mem_image.2
      ⟨t, Finset.mem_filter.2 ⟨(mem_topFaces hT.spine.finite).2 ⟨ht, ht3⟩, hvt⟩, rfl⟩
    simpa [Finset.insert_erase hvt] using hT.vertex_zero v hs hn U hU _ hf
  · have hall : {t | t ∈ trianglesAt hT.spine.finite s ∧ Bounds U t} =
        ↑(trianglesAt hT.spine.finite s) := by
      refine Set.eq_of_subset_of_ncard_le (fun x hx ↦ hx.1) ?_ (Finset.finite_toSet _)
      rw [ncard_coe_finset, card_trianglesAt_eq_two hT.spine hs h hv hvA,
        hT.edge_pair s hs h U hU]
    exact (hall.symm.subset (Finset.mem_filter.2
      ⟨(mem_topFaces hT.spine.finite).2 ⟨ht, ht3⟩, hst⟩ : t ∈ trianglesAt hT.spine.finite s)).2
  · obtain ⟨σ, hσ⟩ := hU.nonempty
    exact ⟨σ, hσ, Finset.eq_of_subset_of_card_le hst (by omega) ▸ (hU.eq_outerClass hσ).1.2.1⟩

/-- A side at a face of a region contains exactly one side at a larger face. -/
theorem existsUnique_subclass (hs : s ∈ (restrict K A).faces)
    (hreg : ¬ ↑s ⊆ singularSet hT.spine.finite) (ht : t ∈ (restrict K A).faces) (hst : s ⊆ t)
    (hU : IsClassAt K A s U) : ∃! S, IsClassAt K A t S ∧ S ⊆ U := by
  obtain ⟨u, hu, htu, hu3⟩ := hT.spine.exists_triangle t ht
  obtain ⟨P, hP, hPU⟩ := (bounds_iff_exists_subset hU (hst.trans htu)).1
    (hT.bounds_of_regional hs hreg hu hu3 (hst.trans htu) hU)
  obtain ⟨S, ⟨hS, hPS⟩, -⟩ := hP.existsUnique_superset htu
  obtain ⟨σ, hσ⟩ := hP.nonempty
  have hSU : S ⊆ U := by
    rw [(hS.eq_outerClass (hPS hσ)).2, (hU.eq_outerClass (hPU hσ)).2]
    exact outerClass_subset hst
  refine ⟨S, ⟨hS, hSU⟩, fun S' ⟨hS', hS'U⟩ ↦ ?_⟩
  obtain ⟨P', hP', hP'S'⟩ := (bounds_iff_exists_subset hS' htu).1
    (hT.bounds_of_regional ht (fun h ↦ hreg ((Finset.coe_subset.2 hst).trans h)) hu hu3 htu hS')
  exact hS'.eq_of_mem hS (hP'S'
    ((hT.sides_ne s u hs hu hu3 (hst.trans htu) U P P' hU hP hP' hPU (hP'S'.trans hS'U)) ▸ hσ))
    (hPS hσ)

/-- A face of a region has two sides. -/
theorem ncard_sides (hs : s ∈ (restrict K A).faces)
    (hreg : ¬ ↑s ⊆ singularSet hT.spine.finite) : {S | IsClassAt K A s S}.ncard = 2 := by
  obtain ⟨u, hu, hsu, hu3⟩ := hT.spine.exists_triangle s hs
  rw [← hT.two_sides u hu hu3]
  refine ncard_congr (fun S hS ↦ (hT.existsUnique_subclass hs hreg hu hsu hS).choose)
    (fun S hS ↦ (hT.existsUnique_subclass hs hreg hu hsu hS).choose_spec.1.1)
    (fun S S' hS hS' h ↦ ?_) fun P hP ↦ ?_
  · have hPS := (hT.existsUnique_subclass hs hreg hu hsu hS).choose_spec.1
    have hPS' := (hT.existsUnique_subclass hs hreg hu hsu hS').choose_spec.1
    rw [← h] at hPS'
    obtain ⟨σ, hσ⟩ := hPS.1.nonempty
    exact hS.eq_of_mem hS' (hPS.2 hσ) (hPS'.2 hσ)
  · obtain ⟨U, ⟨hU, hPU⟩, -⟩ := hP.existsUnique_superset hsu
    exact ⟨U, hU, ((hT.existsUnique_subclass hs hreg hu hsu hU).choose_spec.2 P ⟨hP, hPU⟩).symm⟩

end IsThickened

end Sides

section Names

variable [FiniteDimensional ℝ E] {L : SimplicialComplex ℝ E} (hL : IsSpineComplex L)
  (hfull : IsFullSingular hL.finite) (hspec : IsSpecialPolyhedron L.space)
  (hsing : Subtype.val '' spineSingularSet L.space = singularSet hL.finite)
include hfull hspec hsing

/-- A change of value along the inclusions in a region, additive along chains, is the change of a
function of the faces. -/
theorem exists_primitive {σ₀ : Finset E} (h₀ : IsOuterAt L (singularSet hL.finite) ∅ σ₀)
    (δ : Finset E → Finset E → ZMod 2)
    (hδ : ∀ a b d, a ∈ outerClass L (singularSet hL.finite) ∅ σ₀ →
      d ∈ outerClass L (singularSet hL.finite) ∅ σ₀ → b ∈ L.faces → a ⊆ b → b ⊆ d →
        δ a d = δ a b + δ b d) :
    ∃ p : Finset E → ZMod 2, ∀ a ∈ outerClass L (singularSet hL.finite) ∅ σ₀,
      ∀ b ∈ outerClass L (singularSet hL.finite) ∅ σ₀, a ⊆ b → δ a b = p a + p b := by
  classical
  obtain ⟨c, hc⟩ := exists_isCentreMap L
  set R := outerClass L (singularSet hL.finite) ∅ σ₀
  have hR : ∀ σ ∈ R, σ ∈ L.faces := fun σ hσ ↦ (isOuterAt_of_mem h₀ hσ).1
  let P : Finset E → Finset E × Finset E → Prop := fun X p ↦
    p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ⊂ p.2 ∧ X = {c p.1, c p.2}
  let κ : Finset E → ZMod 2 := fun X ↦
    if h : ∃ p, P X p then δ h.choose.1 h.choose.2 else 0
  have hκ : ∀ {a b}, a ∈ R → b ∈ R → a ⊂ b → κ {c a, c b} = δ a b := by
    intro a b ha hb hab
    have h : ∃ p, P {c a, c b} p := ⟨(a, b), ha, hb, hab, rfl⟩
    obtain ⟨hp1, hp2, hplt, heq⟩ := h.choose_spec
    simp only [κ, dif_pos h]
    have h1 : c a ∈ ({c h.choose.1, c h.choose.2} : Finset E) := heq ▸ by simp
    have h2 : c b ∈ ({c h.choose.1, c h.choose.2} : Finset E) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have inj : ∀ {x y}, x ∈ R → y ∈ R → c x = c y → x = y := fun hx hy h ↦
      hc.injOn (hR _ hx) (hR _ hy) h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd ((inj ha hp1 h1).trans (inj hb hp1 h2).symm) hab.ne
    · rw [← inj ha hp1 h1, ← inj hb hp2 h2]
    · rw [← inj ha hp2 h1, ← inj hb hp1 h2] at hplt
      exact absurd hab.subset hplt.2
    · exact absurd ((inj ha hp2 h1).trans (inj hb hp2 h2).symm) hab.ne
  obtain ⟨ψ, hψ⟩ := hasTrivialCocycles_coreTriangles hL hc hfull hspec hsing h₀ κ fun Y hY ↦ by
    obtain ⟨C, hC, h3, hCR, rfl⟩ := (mem_coreTriangles hL.finite).1 hY
    obtain ⟨v, e, t, ⟨hv, he, ht, hve, het, he2, ht3⟩, rfl⟩ :=
      exists_flag_of_card_three hL.card_le hC h3 hCR
    have l1 : ({v} : Finset E) ⊂ e := (Finset.singleton_subset_iff.2 hve).ssubset_of_ne
      fun h ↦ by simp [← h] at he2
    have l2 : e ⊂ t := het.ssubset_of_ne fun h ↦ by simp [h, ht3] at he2
    have n : ∀ {x y}, x ∈ R → y ∈ R → x ⊂ y → c x ≠ c y := fun hx hy h he ↦
      h.ne (hc.injOn (hR _ hx) (hR _ hy) he)
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      sum_pairs κ (n hv he l1) (n hv ht (l1.trans l2)) (n he ht l2), hκ hv he l1,
      hκ hv ht (l1.trans l2), hκ he ht l2,
      hδ {v} e t hv ht (hR e he) l1.subset l2.subset]
    generalize δ {v} e = x, δ e t = y
    revert x y
    decide
  refine ⟨fun s ↦ ψ (c s), fun a ha b hb hab ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hne
  · rw [CharTwo.add_self_eq_zero]
    have := hδ a a a ha ha (hR a ha) subset_rfl subset_rfl
    simpa using this
  have hlt := hab.ssubset_of_ne hne
  obtain ⟨v, e, t, hflag, hsub⟩ := exists_flag hL h₀ (C := {a, b})
    ⟨by simpa using ⟨hR a ha, hR b hb⟩, by
      intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [.inl subset_rfl, .inl hab, .inr hab, .inl subset_rfl]⟩
    (Finset.insert_nonempty _ _)
    (by rw [Finset.coe_pair]; exact Set.insert_subset ha (Set.singleton_subset_iff.2 hb))
  have hcne : c a ≠ c b := fun h ↦ hne (hc.injOn (hR a ha) (hR b hb) h)
  obtain ⟨h1, h2, h3⟩ := hflag.chain hR
  have hX : ({c a, c b} : Finset E) ∈ edges (coreTriangles hL.finite c R) :=
    mem_edges.2 ⟨Finset.card_pair hcne, _,
      (mem_coreTriangles hL.finite).2 ⟨_, h1, h2, h3, rfl⟩,
      by simpa using Finset.image_subset_image (f := c) hsub⟩
  rw [← hκ ha hb hlt, hψ _ hX, Finset.sum_pair hcne]

/-- The faces of one region that meet the singular set are joined among themselves. -/
theorem reflTransGen_rim {σ₀ σ τ : Finset E} (h₀ : IsOuterAt L (singularSet hL.finite) ∅ σ₀)
    (hσ : σ ∈ outerClass L (singularSet hL.finite) ∅ σ₀)
    (hσA : ∃ v ∈ σ, v ∈ singularSet hL.finite)
    (hτ : τ ∈ outerClass L (singularSet hL.finite) ∅ σ₀)
    (hτA : ∃ v ∈ τ, v ∈ singularSet hL.finite) :
    Relation.ReflTransGen (fun a b ↦
      (a ∈ outerClass L (singularSet hL.finite) ∅ σ₀ ∧ ∃ v ∈ a, v ∈ singularSet hL.finite) ∧
      (b ∈ outerClass L (singularSet hL.finite) ∅ σ₀ ∧ ∃ v ∈ b, v ∈ singularSet hL.finite) ∧
      (a ⊆ b ∨ b ⊆ a)) σ τ := by
  classical
  obtain ⟨c, hc⟩ := exists_isCentreMap L
  set R := outerClass L (singularSet hL.finite) ∅ σ₀
  set W := {σ ∈ R | ∃ v ∈ σ, v ∈ singularSet hL.finite}
  set J := Relation.ReflTransGen fun a b ↦ a ∈ W ∧ b ∈ W ∧ (a ⊆ b ∨ b ⊆ a)
  show J σ τ
  by_contra hno
  set P : Set (Finset E) := {ρ ∈ W | J σ ρ}
  set Q : Set (Finset E) := {ρ ∈ W | ¬ J σ ρ}
  have hconn := ((isPLCell_chainSet_region hL hc hfull hspec hsing h₀).rim).1.isPreconnected
  have hsub : regionRim L c (singularSet hL.finite) R ⊆ chainSet L c P ∪ chainSet L c Q := by
    intro x hx
    obtain ⟨C, ⟨hC, hCW⟩, hxC⟩ := mem_iUnion₂.1 hx
    by_cases h : ∃ ρ ∈ C, J σ ρ
    · obtain ⟨ρ, hρ, hJ⟩ := h
      exact .inl (mem_iUnion₂.2 ⟨C, ⟨hC, fun u hu ↦ ⟨hCW hu,
        hJ.tail ⟨hCW hρ, hCW hu, hC.2 ρ hρ u hu⟩⟩⟩, hxC⟩)
    · push Not at h
      exact .inr (mem_iUnion₂.2 ⟨C, ⟨hC, fun u hu ↦ ⟨hCW hu, h u hu⟩⟩, hxC⟩)
  have hmem : ∀ {ρ} {S : Set (Finset E)}, ρ ∈ S → ρ ∈ L.faces → c ρ ∈ chainSet L c S :=
    fun {ρ S} hρ hρL ↦ mem_iUnion₂.2 ⟨{ρ}, ⟨⟨by simpa using hρL, by simp⟩, by simpa using hρ⟩,
      by simp⟩
  have hWL : ∀ {ρ}, ρ ∈ W → ρ ∈ L.faces := fun h ↦ (isOuterAt_of_mem h₀ h.1).1
  have hclosed : ∀ S, IsClosed (chainSet L c S) := fun S ↦
    (isCompact_chainSet hL.finite).isClosed
  have hσW : σ ∈ W := ⟨hσ, hσA⟩
  have hτW : τ ∈ W := ⟨hτ, hτA⟩
  obtain ⟨x, -, hxP, hxQ⟩ := isPreconnected_closed_iff.1 hconn _ _ (hclosed P) (hclosed Q) hsub
    ⟨c σ, hmem (S := W) hσW (hWL hσW), hmem ⟨hσW, .refl⟩ (hWL hσW)⟩
    ⟨c τ, hmem (S := W) hτW (hWL hτW), hmem ⟨hτW, hno⟩ (hWL hτW)⟩
  obtain ⟨C, hC, ⟨ρ, hρ⟩, hx⟩ := exists_chain_openFace hc (chainSet_subset_space hc hxP)
  exact ((mem_chainSet_iff hc hC ⟨ρ, hρ⟩ hx).1 hxQ hρ).2
    ((mem_chainSet_iff hc hC ⟨ρ, hρ⟩ hx).1 hxP hρ).2

end Names

/-- **The sides of a thickened special polyhedron have coherent names.** -/
theorem IsThickened.exists_names [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {c : Finset E → E} {A : Set E} (hT : IsThickened K c A)
    (hfull : IsFullSingular hT.spine.finite)
    (hspec : IsSpecialPolyhedron (restrict K A).space)
    (hsing : Subtype.val '' spineSingularSet (restrict K A).space =
      singularSet hT.spine.finite) :
    ∃ name : Finset E → Set (Finset E) → Bool,
      (∀ s ∈ (restrict K A).faces, ¬ ↑s ⊆ singularSet hT.spine.finite →
        BijOn (name s) {S | IsClassAt K A s S} univ) ∧
      ∀ s ∈ (restrict K A).faces, ¬ ↑s ⊆ singularSet hT.spine.finite →
        ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U, IsClassAt K A t S → IsClassAt K A s U →
          S ⊆ U → name t S = name s U := by
  classical
  set L := restrict K A
  set Sg := singularSet hT.spine.finite
  -- arbitrary names
  have hβ : ∀ s, ∃ β : Set (Finset E) → ZMod 2, s ∈ L.faces → ¬ ↑s ⊆ Sg →
      BijOn β {S | IsClassAt K A s S} univ := by
    intro s
    by_cases h : s ∈ L.faces ∧ ¬ ↑s ⊆ Sg
    swap
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    obtain ⟨S, T, hne, hST⟩ := ncard_eq_two.1 (hT.ncard_sides h.1 h.2)
    refine ⟨fun X ↦ if X = S then 0 else 1, fun _ _ ↦ ⟨mapsTo_univ _ _, ?_, ?_⟩⟩
    · rw [hST]
      rintro X (rfl | rfl) Y (rfl | rfl) hXY <;> simp_all
    · rw [hST]
      intro z _
      fin_cases z
      · exact ⟨S, by simp, by simp; rfl⟩
      · exact ⟨T, by simp, by simp [hne.symm]; rfl⟩
  choose β hβ using hβ
  have hreg' : ∀ {s t : Finset E}, ¬ ↑s ⊆ Sg → s ⊆ t → ¬ ↑t ⊆ Sg := fun h hst h' ↦
    h ((Finset.coe_subset.2 hst).trans h')
  -- along an inclusion the names change by a constant
  have hδ : ∀ s t, ∃ δ : ZMod 2, s ∈ L.faces → ¬ ↑s ⊆ Sg → t ∈ L.faces → s ⊆ t →
      ∀ S U, IsClassAt K A t S → IsClassAt K A s U → S ⊆ U → β s U = β t S + δ := by
    intro s t
    by_cases h : s ∈ L.faces ∧ ¬ ↑s ⊆ Sg ∧ t ∈ L.faces ∧ s ⊆ t
    swap
    · exact ⟨0, fun h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ h⟩
    obtain ⟨hs, hreg, ht, hst⟩ := h
    obtain ⟨S₀, hS₀, hz⟩ := (hβ t ht (hreg' hreg hst)).surjOn (mem_univ 0)
    obtain ⟨U₀, ⟨hU₀, hSU₀⟩, huniq⟩ := IsClassAt.existsUnique_superset hS₀ hst
    refine ⟨β s U₀, fun _ _ _ _ S U hS hU hSU ↦ ?_⟩
    rcases eq_or_ne S S₀ with rfl | hne
    · rw [huniq U ⟨hU, hSU⟩, hz, zero_add]
    · have h1 : β t S ≠ 0 := fun h ↦
        hne ((hβ t ht (hreg' hreg hst)).injOn hS hS₀ (h.trans hz.symm))
      have h2 : β s U ≠ β s U₀ := fun h ↦ by
        rw [(hβ s hs hreg).injOn hU hU₀ h] at hSU
        exact hne ((hT.existsUnique_subclass hs hreg ht hst hU₀).unique ⟨hS, hSU⟩ ⟨hS₀, hSU₀⟩)
      revert h1 h2
      generalize β t S = x, β s U = y, β s U₀ = z
      revert x y z
      decide
  choose δ hδ using hδ
  have hcocycle : ∀ a b d, a ∈ L.faces → ¬ ↑a ⊆ Sg → b ∈ L.faces → d ∈ L.faces → a ⊆ b → b ⊆ d →
      δ a d = δ a b + δ b d := by
    intro a b d ha hreg hb hd hab hbd
    have hregb := hreg' hreg hab
    obtain ⟨S, hS, -⟩ := (hβ d hd (hreg' hregb hbd)).surjOn (mem_univ 0)
    obtain ⟨U, ⟨hU, hSU⟩, -⟩ := IsClassAt.existsUnique_superset hS hbd
    obtain ⟨W, ⟨hW, hUW⟩, -⟩ := IsClassAt.existsUnique_superset hU hab
    have e1 := hδ a d ha hreg hd (hab.trans hbd) S W hS hW (hSU.trans hUW)
    rw [hδ a b ha hreg hb hab U W hU hW hUW, hδ b d hb hregb hd hbd S U hS hU hSU] at e1
    rw [add_comm (δ a b)]
    exact (add_left_cancel (by rwa [← add_assoc])).symm
  -- corrections, chosen region by region
  let Good : Set (Finset E) → (Finset E → ZMod 2) → Prop := fun R p ↦
    ∀ a ∈ R, ∀ b ∈ R, a ⊆ b → δ a b = p a + p b
  let corr : Set (Finset E) → Finset E → ZMod 2 := fun R ↦
    if h : ∃ p, Good R p then h.choose else 0
  let reg : Finset E → Set (Finset E) := outerClass L Sg ∅
  have hcorr : ∀ s ∈ L.faces, ¬ ↑s ⊆ Sg → Good (reg s) (corr (reg s)) := by
    intro s hs hreg
    have h₀ : IsOuterAt L Sg ∅ s := ⟨hs, Finset.empty_subset _, hreg⟩
    have h : ∃ p, Good (reg s) p := exists_primitive hT.spine hfull hspec hsing h₀ δ
      fun a b d ha hd hb hab hbd ↦ hcocycle a b d (isOuterAt_of_mem h₀ ha).1
        (isOuterAt_of_mem h₀ ha).2.2 hb (isOuterAt_of_mem h₀ hd).1 hab hbd
    simp only [corr, dif_pos h]
    exact h.choose_spec
  refine ⟨fun s S ↦ decide (β s S + corr (reg s) s = 1), fun s hs hreg ↦ ?_,
    fun s hs hreg t ht hst S U hS hU hSU ↦ ?_⟩
  · have hb : Function.Bijective fun x : ZMod 2 ↦ decide (x + corr (reg s) s = 1) := by
      generalize corr (reg s) s = z
      revert z
      decide
    exact hb.bijOn_univ.comp (hβ s hs hreg)
  · have h₀ : IsOuterAt L Sg ∅ s := ⟨hs, Finset.empty_subset _, hreg⟩
    have hts : t ∈ reg s := mem_outerClass_empty h₀ .refl ht (hreg' hreg hst) (.inl hst)
    have hsame : reg t = reg s := outerClass_eq hts
    have e1 := hcorr s hs hreg s .refl t hts hst
    have e2 := hδ s t hs hreg ht hst S U hS hU hSU
    simp only [hsame, e2, e1]
    generalize β t S = x, corr (reg s) s = p, corr (reg s) t = q
    revert x p q
    decide

end Canon.GluingSpines
