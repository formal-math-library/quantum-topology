/-
The chains inside a triangle.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.TriangleSides

/-!
# Chains inside a triangle

The rim inside of the block of a triangle is the union of the stars of the centres of its edges
and vertices.  The star of the centre of an edge and the union of the other five stars meet in the
two points of the chains triangle, edge, end, and neither contains the other.

## Main results

* `HandleCalculus.mem_lowRim_iff`, `HandleCalculus.lowRim_eq_biUnion`: the rim.
* `HandleCalculus.exists_edge_division`: the division at an edge.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet mem_chainSet_iff)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {σ e : Finset E}

/-- A chain set only depends on the faces of the complex in the set. -/
theorem chainSet_mono_faces {T : SimplicialComplex ℝ E} {S S' : Set (Finset E)}
    (h : ∀ r ∈ T.faces, r ∈ S → r ∈ S') : chainSet T c₁ S ⊆ chainSet T c₁ S' :=
  (chainSet_congr (S' := T.faces ∩ S) fun _ hr ↦ ⟨fun hS ↦ ⟨hr, hS⟩, And.right⟩).subset.trans
    (chainSet_mono fun r hr ↦ h r hr.1 hr.2)

/-- The centre of a face is in a chain set when the face is in the set. -/
theorem centre_mem_chainSet_iff {T : SimplicialComplex ℝ E} (hc₁ : IsCentreMap T c₁)
    {S : Set (Finset E)} {r : Finset E} (hr : r ∈ T.faces) :
    c₁ r ∈ chainSet T c₁ S ↔ r ∈ S := by
  rw [mem_chainSet_iff hc₁ (C := {r}) ⟨by simpa using hr, by simp⟩ (Finset.singleton_nonempty r)
    (by rw [Finset.image_singleton, openFace_singleton]; rfl)]
  simp

/-- The rim inside is made of the chains with the centre of a proper face. -/
theorem mem_lowRim_iff (hσ : σ ∈ K.faces) {r : Finset E} (hr : r ∈ (derived K c hc).faces) :
    r ∈ lowChains K c σ \ {{c σ}} ↔
      r ∈ lowChains K c σ ∧ ∃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, c τ ∈ r := by
  refine and_congr_right fun hl ↦ ⟨fun hne ↦ ?_, fun ⟨τ, hτ, hτr⟩ he ↦ ?_⟩
  · obtain ⟨z, hz, hzσ⟩ := (ne_singleton_iff hl.1).1 hne
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ hr hl.1 hz
    exact ⟨τ, ⟨hτ, (hl.2 τ hτ hz).ssubset_of_ne fun h ↦ hzσ (by rw [h])⟩, hz⟩
  · rw [mem_singleton_iff.1 he, Finset.mem_singleton] at hτr
    exact hτ.2.ne (hc.injOn hτ.1 hσ hτr)

/-- The rim inside is the union of the stars. -/
theorem lowRim_eq_biUnion (hσ : σ ∈ K.faces) (hc₁ : IsCentreMap (derived K c hc) c₁) :
    chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) =
      ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ},
        chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} := by
  rw [← chainSet_lowStars hc₁]
  exact chainSet_congr fun r hr ↦ mem_lowRim_iff hσ hr

variable (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3) (he : e ⊂ σ) (he2 : e.card = 2)
include hσ hσ3 he he2

/-- A chain inside with the centres of an edge and of an end has no other vertices. -/
theorem eq_triple {v : E} (hv : v ∈ e) {r : Finset E} (hr : r ∈ (derived K c hc).faces)
    (hl : r ∈ lowChains K c σ) (hvr : c {v} ∈ r) (her : c e ∈ r) : r = {c σ, c e, c {v}} := by
  refine Finset.Subset.antisymm (fun z hz ↦ ?_)
    (by simp [Finset.insert_subset_iff, hl.1, her, hvr])
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hr
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
  have heK : e ∈ K.faces := K.down_closed hσ he.subset ⟨v, hv⟩
  have hmem : ∀ q ∈ K.faces, c q ∈ C.image c → q ∈ C := fun q hq h ↦ by
    obtain ⟨q', hq', he'⟩ := Finset.mem_image.1 h
    exact hc.injOn (hC.1 q' hq') hq he' ▸ hq'
  have hτσ := hl.2 τ (hC.1 τ hτ) hz
  have hτne := (K.nonempty_of_mem_faces (hC.1 τ hτ)).card_pos
  rcases hC.2 τ hτ e (hmem e heK her) with h | h
  · rcases hC.2 τ hτ {v} (hmem {v} (K.down_closed heK (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v)) hvr) with h' | h'
    · rw [Finset.eq_of_subset_of_card_le h' (by simpa using hτne)]
      simp
    · rcases (show τ.card = 1 ∨ τ.card = 2 by have := Finset.card_le_card h; omega) with h1 | h2
      · rw [← Finset.eq_of_subset_of_card_le h' (by simp [h1])]
        simp
      · rw [Finset.eq_of_subset_of_card_le h (by omega)]
        simp
  · rcases (show τ.card = 2 ∨ τ.card = 3 by
      have := Finset.card_le_card hτσ; have := Finset.card_le_card h; omega) with h2 | h3
    · rw [← Finset.eq_of_subset_of_card_le h (by omega)]
      simp
    · rw [Finset.eq_of_subset_of_card_le hτσ (by omega)]
      simp

omit he2 in
/-- The chain triangle, edge, end. -/
theorem triple_mem {v : E} (hv : v ∈ e) :
    ({c σ, c e, c {v}} : Finset E) ∈ (derived K c hc).faces ∧
      ({c σ, c e, c {v}} : Finset E) ∈ lowChains K c σ := by
  have heK : e ∈ K.faces := K.down_closed hσ he.subset ⟨v, hv⟩
  have hvK : ({v} : Finset E) ∈ K.faces :=
    K.down_closed heK (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  refine ⟨mem_derived.2 ⟨{σ, e, {v}}, ⟨by simp [hσ, heK, hvK], ?_⟩, Finset.insert_nonempty _ _,
    by simp [Finset.image_insert]⟩, by simp, fun τ hτ hτr ↦ ?_⟩
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [he.subset, Finset.singleton_subset_iff, hv, he.subset hv]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hτr
    rcases hτr with h | h | h
    · rw [hc.injOn hτ hσ h]
    · rw [hc.injOn hτ heK h]
      exact he.subset
    · rw [hc.injOn hτ hvK h, Finset.singleton_subset_iff]
      exact he.subset hv

/-- **The division at an edge.**  The star of an edge and the union of the other stars cover the
rim inside, meet in two points and are not nested. -/
theorem exists_edge_division (hc₁ : IsCentreMap (derived K c hc) c₁) :
    ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧
      c₁ {c σ, c e, c {a}} ≠ c₁ {c σ, c e, c {b}} ∧
      chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} ∩
          (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ ∧ τ ≠ e},
            chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) =
        {c₁ {c σ, c e, c {a}}, c₁ {c σ, c e, c {b}}} ∧
      chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} ∩
          chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c {a} ∈ r} =
        {c₁ {c σ, c e, c {a}}} ∧
      ¬chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} ⊆
          (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ ∧ τ ≠ e},
            chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) ∧
      ¬(⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ ∧ τ ≠ e},
            chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) ⊆
          chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
  set e : Finset E := {a, b} with hedef
  have ha : a ∈ e := by simp [e]
  have hb : b ∈ e := by simp [e]
  have heK : e ∈ K.faces := K.down_closed hσ he.subset ⟨a, ha⟩
  have hvK : ∀ {v}, v ∈ e → ({v} : Finset E) ∈ K.faces := fun hv ↦
    K.down_closed heK (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
  have hP : ∀ {v}, v ∈ e → ({v} : Finset E) ∈ {τ ∈ K.faces | τ ⊂ σ ∧ τ ≠ e} := fun {v} hv ↦
    ⟨hvK hv, (Finset.singleton_subset_iff.2 (he.subset hv)).ssubset_of_ne fun h ↦ by
      simp [← h] at hσ3, fun h ↦ by simp [← h] at he2⟩
  have hnot : c {a} ∉ ({c σ, c e, c {b}} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ hab ?_⟩
    · simp [← hc.injOn (hvK ha) hσ h] at hσ3
    · simp [← hc.injOn (hvK ha) heK h] at he2
    · simpa using hc.injOn (hvK ha) (hvK hb) h
  have hnot' : c {b} ∉ ({c σ, c e, c {a}} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ hab ?_⟩
    · simp [← hc.injOn (hvK hb) hσ h] at hσ3
    · simp [← hc.injOn (hvK hb) heK h] at he2
    · exact (by simpa using hc.injOn (hvK hb) (hvK ha) h : b = a).symm
  obtain ⟨hra, hra'⟩ := triple_mem (hc := hc) hσ hσ3 he ha
  obtain ⟨hrb, hrb'⟩ := triple_mem (hc := hc) hσ hσ3 he hb
  have hne : c₁ {c σ, c e, c {a}} ≠ c₁ {c σ, c e, c {b}} := fun h ↦
    hnot (hc₁.injOn hra hrb h ▸ by simp)
  refine ⟨a, ha, b, hb, hab, hne, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← chainSet_lowStars hc₁, chainSet_inter hc₁]
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨C, l, hC, hCS, -, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
      have hmem : ∀ r ∈ C, r = {c σ, c e, c {a}} ∨ r = {c σ, c e, c {b}} := fun r hr ↦ by
        obtain ⟨⟨hl, her⟩, -, τ, ⟨hτ, hτσ, hτe⟩, hτr⟩ := hCS hr
        obtain ⟨D, hD, -, hDr⟩ := mem_derived.1 (hC.1 r hr)
        have hmem : ∀ q ∈ K.faces, c q ∈ r → q ∈ D := fun q hq h ↦ by
          obtain ⟨q', hq', he'⟩ := Finset.mem_image.1 (hDr ▸ h)
          exact hc.injOn (hD.1 q' hq') hq he' ▸ hq'
        rcases hD.2 τ (hmem τ hτ hτr) e (hmem e heK her) with h | h
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show τ.card = 1 by
            have := Finset.card_lt_card (h.ssubset_of_ne hτe)
            have := (K.nonempty_of_mem_faces hτ).card_pos
            omega)
          have hv : v ∈ e := Finset.singleton_subset_iff.1 h
          rw [eq_triple hσ hσ3 he he2 hv (hC.1 r hr) hl hτr her]
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact .inl rfl
          · exact .inr (by rw [Finset.mem_singleton.1 hv])
        · exact absurd (Finset.eq_of_subset_of_card_le h
            (by have := Finset.card_lt_card hτσ; omega)).symm hτe
      have hconst : ∀ r ∈ C, ∀ r' ∈ C, r = r' := fun r hr r' hr' ↦ by
        rcases hmem r hr with rfl | rfl <;> rcases hmem r' hr' with rfl | rfl
        · rfl
        · exact (hC.2 _ hr _ hr').elim (fun h ↦ absurd (h (by simp)) hnot)
            fun h ↦ absurd (h (by simp)) hnot'
        · exact (hC.2 _ hr _ hr').elim (fun h ↦ absurd (h (by simp)) hnot')
            fun h ↦ absurd (h (by simp)) hnot
        · rfl
      obtain ⟨r, hr⟩ := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
      rw [Finset.sum_congr rfl fun r' hr' ↦ show l r' • c₁ r' = l r' • c₁ r by
        rw [hconst r' hr' r hr], ← Finset.sum_smul, hl1, one_smul]
      rcases hmem r hr with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rintro _ (rfl | rfl)
      · exact (centre_mem_chainSet_iff hc₁ hra).2
          ⟨⟨hra', by simp⟩, hra', {a}, hP ha, by simp⟩
      · exact (centre_mem_chainSet_iff hc₁ hrb).2
          ⟨⟨hrb', by simp⟩, hrb', {b}, hP hb, by simp⟩
  · rw [chainSet_inter hc₁]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (singleton_subset_iff.2 ((centre_mem_chainSet_iff hc₁ hra).2
        ⟨⟨hra', by simp⟩, hra', by simp⟩))
    obtain ⟨C, l, hC, hCS, -, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    rw [Finset.sum_congr rfl fun r hr ↦ show l r • c₁ r = l r • c₁ {c σ, c e, c {a}} by
      rw [eq_triple hσ hσ3 he he2 ha (hC.1 r hr) (hCS hr).1.1 (hCS hr).2.2 (hCS hr).1.2],
      ← Finset.sum_smul, hl1, one_smul]
    exact mem_singleton _
  · -- the chain triangle, edge
    have hmid : ({c σ, c e} : Finset E) ∈ (derived K c hc).faces ∧
        ({c σ, c e} : Finset E) ∈ lowChains K c σ := by
      refine ⟨mem_derived.2 ⟨{σ, e}, ⟨by simp [hσ, heK], ?_⟩, Finset.insert_nonempty _ _,
        by simp [Finset.image_insert]⟩, by simp, fun τ hτ hτr ↦ ?_⟩
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [he.subset]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hτr
        rcases hτr with h | h
        · rw [hc.injOn hτ hσ h]
        · rw [hc.injOn hτ heK h]
          exact he.subset
    have := h ((centre_mem_chainSet_iff hc₁ hmid.1).2 ⟨hmid.2, by simp⟩)
    rw [← chainSet_lowStars hc₁, centre_mem_chainSet_iff hc₁ hmid.1] at this
    obtain ⟨-, τ, ⟨hτ, hτσ, hτe⟩, hτr⟩ := this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτr
    rcases hτr with h' | h'
    · exact hτσ.ne (hc.injOn hτ hσ h')
    · exact hτe (hc.injOn hτ heK h')
  · -- the chain triangle, vertex
    have hpair : ({c σ, c {a}} : Finset E) ⊆ {c σ, c e, c {a}} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    have hf : ({c σ, c {a}} : Finset E) ∈ (derived K c hc).faces :=
      (derived K c hc).down_closed hra hpair (Finset.insert_nonempty _ _)
    have hl : ({c σ, c {a}} : Finset E) ∈ lowChains K c σ :=
      ⟨by simp, fun τ hτ hτr ↦ hra'.2 τ hτ (hpair hτr)⟩
    have := h (mem_biUnion (hP ha) ((centre_mem_chainSet_iff hc₁ hf).2 ⟨hl, by simp⟩))
    have he' := ((centre_mem_chainSet_iff hc₁ hf).1 this).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with h' | h'
    · exact he.ne (hc.injOn heK hσ h')
    · simp [hc.injOn heK (hvK ha) h'] at he2

end HandleCalculus
