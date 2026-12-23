import Canon.Lemmas.Checks.PlaneMap.FaceMap
import Canon.Lemmas.Checks.PlaneMap.Walk

/-!
# Drawings of a map with faces that are discs

A combinatorial map is a finite set of darts with a permutation `σ`, the turn about the vertices,
and an involution `α`, the flip of the edges.  A drawing of a part of it in the closed unit disc is
cellular when the cycles of `σ` are its vertices and every face inside the unit circle is an open
disc whose boundary walk is a cycle of `σ * α`.  The unit circle is the edge of the dart `o`, which
has the outside of the disc on its side.

## Main definitions and results

* `Checks.PlaneMap.IsCellular`: cellular drawings.
* `Checks.PlaneMap.IsCellular.extend`: a new edge in one of the faces.
-/

open Set Metric Topology Equiv

namespace Checks.PlaneMap

variable {D : Type*}

/-- A cellular drawing, inside the unit circle, of the part `S` of the map with turn `σ` and flip
`α`: the dart `d` is the curve `γ d`, and `Φ` is the set of the faces inside the circle, each given
by its boundary walk and its points.  The turn fixes the darts outside `S`, and the dart `o` of the
circle is followed by itself on the side of the outer face. -/
structure IsCellular (α σ : Perm D) (o : D) (S : Set D) (γ : D → ℝ → ℂ)
    (Φ : Set (List D × Set ℂ)) : Prop where
  flip_mem : ∀ d ∈ S, α d ∈ S
  apply_eq : ∀ d ∉ S, σ d = d
  outer_mem : o ∈ S
  outer : σ (α o) = o
  continuousOn : ∀ d ∈ S, ContinuousOn (γ d) (Icc 0 1)
  flip : ∀ d ∈ S, ∀ t, γ (α d) t = γ d (1 - t)
  inj : ∀ d ∈ S, ∀ e ∈ S, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ d s = γ e t →
    e = d ∧ t = s ∨ e = α d ∧ t = 1 - s
  vertex : ∀ d ∈ S, ∀ e ∈ S, γ d 0 = γ e 0 ↔ σ.SameCycle d e
  walk : ∀ f ∈ Φ, IsWalk (σ * α) f.1
  map : ∀ f ∈ Φ, ∃ F, IsFaceMap γ f.1 F ∧ F '' ball 0 1 = f.2
  mem : ∀ f ∈ Φ, ∀ d ∈ f.1, d ∈ S ∧ d ≠ o
  exists_face : ∀ d ∈ S, d ≠ o → ∃ f ∈ Φ, d ∈ f.1
  disjoint : ∀ f ∈ Φ, ∀ g ∈ Φ, f ≠ g → f.1.Disjoint g.1 ∧ Disjoint f.2 g.2
  edge : ∀ f ∈ Φ, ∀ d ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, γ d t ∉ f.2

/-- A face map depends on the curves of its boundary walk only. -/
theorem IsFaceMap.congr {γ γ' : D → ℝ → ℂ} {w : List D} {F : ℂ → ℂ} (h : IsFaceMap γ w F)
    (h' : ∀ d ∈ w, γ' d = γ d) : IsFaceMap γ' w F :=
  ⟨h.continuousOn, h.injOn, h.disjoint, fun i hi t ht => by
    rw [h.apply_turn i hi t ht, h' _ (List.getElem_mem hi)]⟩

namespace IsCellular

variable {α σ τ : Perm D} {o a : D} {S : Set D} {γ γ' : D → ℝ → ℂ} {Φ N : Set (List D × Set ℂ)}
  {f : List D × Set ℂ}

/-- A cellular drawing is extended by a new edge in the face `f`, which is replaced by the faces
in `N`. -/
theorem extend (h : IsCellular α σ o S γ Φ) (hα : ∀ d, α (α d) = d) (hf : f ∈ Φ) (ha : a ∉ S)
    (hτ : ∀ d ∉ insert a (insert (α a) S), τ d = d) (hτo : τ (α o) = o)
    (hτf : ∀ d ∈ S, σ (α d) ∉ f.1 → τ (α d) = σ (α d)) (hγ : ∀ d ∈ S, γ' d = γ d)
    (hc : ContinuousOn (γ' a) (Icc 0 1)) (hflip : ∀ t, γ' (α a) t = γ' a (1 - t))
    (hinj : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ' a s = γ' a t → t = s)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, γ' a t ∈ f.2)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, γ' a t ∈ f.2 ∨ ∃ y ∈ S, γ' a t = γ y 0)
    (hvertex : ∀ d ∈ insert a (insert (α a) S), ∀ e ∈ insert a (insert (α a) S),
      γ' d 0 = γ' e 0 ↔ τ.SameCycle d e)
    (hN : ∀ g ∈ N, IsWalk (τ * α) g.1 ∧ (∃ F, IsFaceMap γ' g.1 F ∧ F '' ball 0 1 = g.2) ∧
      g.2 ⊆ f.2 ∧ (∀ d ∈ g.1, d ∈ f.1 ∨ d = a ∨ d = α a) ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ' a t ∉ g.2)
    (hNf : ∀ d, d ∈ f.1 ∨ d = a ∨ d = α a → ∃ g ∈ N, d ∈ g.1)
    (hNd : ∀ g ∈ N, ∀ g' ∈ N, g ≠ g' → g.1.Disjoint g'.1 ∧ Disjoint g.2 g'.2) :
    IsCellular α τ o (insert a (insert (α a) S)) γ' (Φ \ {f} ∪ N) := by
  have hb : α a ∉ S := fun hb => ha (hα a ▸ h.flip_mem _ hb)
  have hsymm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsymm' : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- the new curve does not meet the inner points of the old edges, nor its own inner points theirs
  have key1 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ e ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, γ' a s ≠ γ' e t := by
    intro s hs e he t ht hst
    rw [hγ e he] at hst
    exact h.edge f hf e he t ht (hst ▸ hin s hs)
  have key2 : ∀ d ∈ S, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ' d s ≠ γ' a t := by
    intro d hd s hs t ht hst
    rw [hγ d hd] at hst
    rcases hend t ht with h1 | ⟨y, hy, h1⟩
    · exact h.edge f hf d hd s (Ioo_subset_Icc_self hs) (hst ▸ h1)
    · rcases h.inj d hd y hy s hs 0 ⟨le_rfl, zero_le_one⟩ (hst.trans h1) with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hs.1.ne h2
      · linarith [hs.2]
  have hout : ∀ g ∈ Φ, g ≠ f → ∀ t ∈ Icc (0 : ℝ) 1, γ' a t ∉ g.2 := by
    intro g hg hgf t ht h1
    rcases hend t ht with h2 | ⟨y, hy, h2⟩
    · exact (h.disjoint g hg f hf hgf).2.le_bot ⟨h1, h2⟩
    · exact h.edge g hg y hy 0 ⟨le_rfl, zero_le_one⟩ (h2 ▸ h1)
  refine ⟨?_, hτ, Or.inr (Or.inr h.outer_mem), hτo, ?_, ?_, ?_, hvertex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro d (rfl | rfl | hd)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hα _)
    · exact Or.inr (Or.inr (h.flip_mem d hd))
  · rintro d (rfl | rfl | hd)
    · exact hc
    · exact (hc.comp (f := fun t : ℝ => 1 - t) (by fun_prop) hsymm).congr fun t _ => hflip t
    · rw [hγ d hd]
      exact h.continuousOn d hd
  · rintro d (rfl | rfl | hd) t
    · exact hflip t
    · rw [hα, hflip, sub_sub_cancel]
    · rw [hγ d hd, hγ _ (h.flip_mem d hd), h.flip d hd]
  · rintro d (rfl | rfl | hd) e (rfl | rfl | he) s hs t ht hst
    · exact Or.inl ⟨rfl, hinj s hs t ht hst⟩
    · rw [hflip] at hst
      exact Or.inr ⟨rfl, by linarith [hinj s hs _ (hsymm t ht) hst]⟩
    · exact absurd hst (key1 s hs e he t ht)
    · rw [hflip] at hst
      exact Or.inr ⟨(hα _).symm, hinj _ (hsymm' s hs) t ht hst⟩
    · rw [hflip, hflip] at hst
      exact Or.inl ⟨rfl, by linarith [hinj _ (hsymm' s hs) _ (hsymm t ht) hst]⟩
    · rw [hflip] at hst
      exact absurd hst (key1 _ (hsymm' s hs) e he t ht)
    · exact absurd hst (key2 d hd s hs t ht)
    · rw [hflip] at hst
      exact absurd hst (key2 d hd s hs _ (hsymm t ht))
    · rw [hγ d hd, hγ e he] at hst
      exact h.inj d hd e he s hs t ht hst
  · rintro g (⟨hg, hgf⟩ | hg)
    · refine (h.walk g hg).congr fun d hd => hτf d (h.mem g hg d hd).1 fun h1 => ?_
      exact (h.disjoint g hg f hf hgf).1 ((h.walk g hg).apply_mem hd) h1
    · exact (hN g hg).1
  · rintro g (⟨hg, -⟩ | hg)
    · obtain ⟨F, hF, hF2⟩ := h.map g hg
      exact ⟨F, hF.congr fun d hd => hγ d (h.mem g hg d hd).1, hF2⟩
    · exact (hN g hg).2.1
  · rintro g (⟨hg, -⟩ | hg) d hd
    · exact ⟨Or.inr (Or.inr (h.mem g hg d hd).1), (h.mem g hg d hd).2⟩
    · rcases (hN g hg).2.2.2.1 d hd with h1 | rfl | rfl
      · exact ⟨Or.inr (Or.inr (h.mem f hf d h1).1), (h.mem f hf d h1).2⟩
      · exact ⟨Or.inl rfl, fun h1 => ha (h1 ▸ h.outer_mem)⟩
      · exact ⟨Or.inr (Or.inl rfl), fun h1 => hb (h1 ▸ h.outer_mem)⟩
  · have hnew : ∀ d, d ∈ f.1 ∨ d = a ∨ d = α a → ∃ g ∈ Φ \ {f} ∪ N, d ∈ g.1 := fun d hd =>
      (hNf d hd).imp fun g hg => ⟨Or.inr hg.1, hg.2⟩
    rintro d (rfl | rfl | hd) hdo
    · exact hnew _ (Or.inr (Or.inl rfl))
    · exact hnew _ (Or.inr (Or.inr rfl))
    · obtain ⟨g, hg, hdg⟩ := h.exists_face d hd hdo
      by_cases hgf : g = f
      · exact hnew d (Or.inl (hgf ▸ hdg))
      · exact ⟨g, Or.inl ⟨hg, hgf⟩, hdg⟩
  · have hmix : ∀ g ∈ Φ, g ≠ f → ∀ g' ∈ N, g.1.Disjoint g'.1 ∧ Disjoint g.2 g'.2 := by
      intro g hg hgf g' hg'
      refine ⟨fun d hd hd' => ?_, (h.disjoint g hg f hf hgf).2.mono_right (hN g' hg').2.2.1⟩
      rcases (hN g' hg').2.2.2.1 d hd' with h1 | rfl | rfl
      · exact (h.disjoint g hg f hf hgf).1 hd h1
      · exact ha (h.mem g hg _ hd).1
      · exact hb (h.mem g hg _ hd).1
    rintro g (⟨hg, hgf⟩ | hg) g' (⟨hg', hgf'⟩ | hg') hne
    · exact h.disjoint g hg g' hg' hne
    · exact hmix g hg hgf g' hg'
    · exact ⟨(hmix g' hg' hgf' g hg).1.symm, (hmix g' hg' hgf' g hg).2.symm⟩
    · exact hNd g hg g' hg' hne
  · rintro g (⟨hg, hgf⟩ | hg) d (rfl | rfl | hd) t ht
    · exact hout g hg hgf t ht
    · rw [hflip]
      exact hout g hg hgf _ (hsymm t ht)
    · rw [hγ d hd]
      exact h.edge g hg d hd t ht
    · exact (hN g hg).2.2.2.2 t ht
    · rw [hflip]
      exact (hN g hg).2.2.2.2 _ (hsymm t ht)
    · rw [hγ d hd]
      exact fun h1 => h.edge f hf d hd t ht ((hN g hg).2.2.1 h1)

end IsCellular

end Checks.PlaneMap
