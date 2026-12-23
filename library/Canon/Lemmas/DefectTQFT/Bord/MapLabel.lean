/-
Change of labels and decorated spheres.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.IsoComp

/-!
# Change of labels

A change of labels that keeps the indices carries isomorphisms to isomorphisms, and decorated
spheres to decorated spheres when it commutes with the adjacency maps.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.mapLabel`
* `DefectTQFT.StratifiedComplex.IsDefectSphere.mapLabel`
* `DefectTQFT.StratifiedComplex.mapLabel_reverse`
-/

open Finset

noncomputable section

universe u v

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (n + 1) → Type v} (f : ∀ i, L i → L' i)

theorem faces_mapLabel (P : StratifiedComplex L c) : (P.mapLabel f).faces = P.faces := by
  ext s
  simp [mem_faces, mapLabel]

theorem vertexFinset_mapLabel (P : StratifiedComplex L c) :
    (P.mapLabel f).vertexFinset = P.vertexFinset := by
  ext v
  simp [vertexFinset, vertices, faces_mapLabel]

theorem support_mapLabel (P : StratifiedComplex L c) (w : ℕ → ℝ) :
    (P.mapLabel f).support w = P.support w := by
  simp [support, vertexFinset_mapLabel]

theorem points_mapLabel (P : StratifiedComplex L c) : (P.mapLabel f).points = P.points := by
  ext w
  simp [points, support_mapLabel, faces_mapLabel, vertexFinset_mapLabel]

theorem isTop_mapLabel {P : StratifiedComplex L c} {s : Finset ℕ} :
    (P.mapLabel f).IsTop s ↔ P.IsTop s := by
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨y, hy, hc⟩
  · rintro ⟨y, hy, hc⟩
    exact ⟨⟨y.1, f y.1 y.2⟩, by simp [mapLabel, hy], hc⟩

/-- The same piecewise linear homeomorphism after a change of labels. -/
def Iso.mapLabel {P Q : StratifiedComplex L c} (e : Iso P Q) :
    Iso (P.mapLabel f) (Q.mapLabel f) where
  toHomeomorph := (Homeomorph.setCongr (points_mapLabel f P)).trans
    (e.toHomeomorph.trans (Homeomorph.setCongr (points_mapLabel f Q)).symm)
  isPL x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL (Homeomorph.setCongr (points_mapLabel f P) x)
    exact ⟨_, (Homeomorph.setCongr (points_mapLabel f P)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  isPL_symm x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL_symm (Homeomorph.setCongr (points_mapLabel f Q) x)
    exact ⟨_, (Homeomorph.setCongr (points_mapLabel f Q)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  labelAt_eq x := by
    have h := e.labelAt_eq (Homeomorph.setCongr (points_mapLabel f P) x)
    simp only [labelAt, support_mapLabel] at h ⊢
    exact congrArg (Option.map fun y => (⟨y.1, f y.1 y.2⟩ : Σ i, L' i)) h
  orientation_eq s t k hs ht p hsT htT hps hpt ha h0 h0' := by
    refine e.orientation_eq s t k hs ht
      (fun a => Homeomorph.setCongr (points_mapLabel f P) (p a))
      ((isTop_mapLabel f).1 hsT) ((isTop_mapLabel f).1 htT)
      (fun a => (support_mapLabel f P _).symm.trans_subset (hps a))
      (fun a => (support_mapLabel f Q _).symm.trans_subset (hpt a)) (fun w hw => ?_) h0 h0'
    obtain ⟨x, hx, hx'⟩ := ha w hw
    exact ⟨Homeomorph.setCongr (points_mapLabel f P) x, hx, hx'⟩

theorem Equivalent.mapLabel {P Q : StratifiedComplex L c} (h : Equivalent P Q) :
    Equivalent (P.mapLabel f) (Q.mapLabel f) :=
  h.map (Iso.mapLabel f)

theorem link_mapLabel (P : StratifiedComplex L c) (v : ℕ) :
    (P.mapLabel f).link v = (P.link v).mapLabel f := by
  have hl : ∀ u, ((P.mapLabel f).link v).label u = ((P.link v).mapLabel f).label u := fun u => by
    simp only [link, StratifiedComplex.mapLabel]
    split_ifs <;> simp
  refine StratifiedComplex.ext (funext hl) (funext fun u => ?_)
  simp only [link, StratifiedComplex.mapLabel, topOrient]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨x, hx, hc⟩
    split_ifs at hx ⊢ with h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨y, hy, hc⟩
  · rintro ⟨y, hy, hc⟩
    split_ifs at hy ⊢ with h
    exact ⟨⟨y.1, f y.1 y.2⟩, by simp [hy], hc⟩

theorem underlying_mapLabel (P : StratifiedComplex L c) :
    ∀ {L₀ : Fin (n + 1) → Type u} (g : ∀ i, L i → L₀ i),
      (P.mapLabel g).underlying = P.underlying := fun g => by
  refine StratifiedComplex.ext (funext fun s => ?_) (funext fun s => ?_)
  · simp [underlying, StratifiedComplex.mapLabel, Function.comp_def]
  · simp [underlying, StratifiedComplex.mapLabel, Function.comp_def]

theorem empty_mapLabel (c : ℕ) : (empty L c).mapLabel f = empty L' c :=
  rfl

theorem joinSphere_mapLabel (c : ℕ) (x : Σ i, L i) (o : ℤˣ)
    (S : StratifiedComplex L (x.1 + 1)) :
    (joinSphere c x o S).mapLabel f = joinSphere c ⟨x.1, f x.1 x.2⟩ o (S.mapLabel f) := by
  have hl : ∀ u, (joinLabel c x S u).map (fun y => (⟨y.1, f y.1 y.2⟩ : Σ i, L' i)) =
      joinLabel c ⟨x.1, f x.1 x.2⟩ (S.mapLabel f) u := fun u => by
    simp only [joinLabel]
    split_ifs <;> simp [StratifiedComplex.mapLabel]
  refine StratifiedComplex.ext (funext hl) (funext fun u => ?_)
  simp only [joinSphere, StratifiedComplex.mapLabel, topOrient]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨y, hy, hc⟩
    refine ⟨⟨y.1, f y.1 y.2⟩, ?_, hc⟩
    have h := hl u
    rw [hy] at h
    exact h.symm
  · rintro ⟨y, hy, hc⟩
    have h := hl u
    replace h := h.trans hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨z, hz, hc⟩

/-- The simplices that are top in their strata are the same after a change of labels. -/
theorem topOrient_map (lab : Finset ℕ → Option (Σ i, L i)) (c : ℕ) (g : Finset ℕ → ℤˣ)
    (s : Finset ℕ) :
    topOrient (fun s => (lab s).map fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i)) c g s =
      topOrient lab c g s := by
  simp only [topOrient]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx, hc⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨y, hy, hc⟩
  · rintro ⟨y, hy, hc⟩
    exact ⟨⟨y.1, f y.1 y.2⟩, by simp [hy], hc⟩

/-- Reversal commutes with changes of labels. -/
theorem mapLabel_reverse (K : StratifiedComplex L c) :
    K.reverse.mapLabel f = (K.mapLabel f).reverse := by
  simp only [mapLabel, reverse, StratifiedComplex.mk.injEq, true_and]
  funext s
  exact (topOrient_map f _ _ _ s).symm

/-- Being modelled on adjacency maps passes along a change of labels that commutes with them. -/
theorem IsModelledAt.mapLabel {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    {adj' : ∀ i : Fin n, L' i.castSucc → ℤˣ → Class L' (i + 1)}
    (hf : ∀ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ) (S : StratifiedComplex L (i + 1)),
      Class.mk S = adj i y ε → Class.mk (S.mapLabel f) = adj' i (f _ y) ε)
    {P : StratifiedComplex L c} {v : ℕ} (h : IsModelledAt adj P v) :
    IsModelledAt adj' (P.mapLabel f) v := by
  obtain ⟨x, o, hx, hcx, h⟩ := h
  have hlink : ∀ {R}, Equivalent (P.link v) R →
      Equivalent ((P.mapLabel f).link v) (R.mapLabel f) := fun h => by
    rw [link_mapLabel]; exact h.mapLabel f
  refine ⟨⟨x.1, f x.1 x.2⟩, o, by simp [StratifiedComplex.mapLabel, hx], hcx, ?_⟩
  rcases h with ⟨hn, ho, he⟩ | ⟨i, y, ε, S, hxy, hS, ho, hε, h0, he⟩
  · refine Or.inl ⟨hn, ho, ?_⟩
    rw [← empty_mapLabel f (x.1 + 1), ← joinSphere_mapLabel f]
    exact hlink he
  · subst hxy
    refine Or.inr ⟨i, f _ y, ε, S.mapLabel f, rfl, hf i y ε S hS, ho, hε, h0, ?_⟩
    rw [← joinSphere_mapLabel f _ ⟨i.castSucc, y⟩]
    exact hlink he

/-- A decorated sphere stays one under a change of labels that commutes with the adjacency
maps. -/
theorem IsDefectSphere.mapLabel {L' : Fin (n + 1) → Type u} (f : ∀ i, L i → L' i)
    {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    {adj' : ∀ i : Fin n, L' i.castSucc → ℤˣ → Class L' (i + 1)}
    (hf : ∀ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ) (S : StratifiedComplex L (i + 1)),
      Class.mk S = adj i y ε → Class.mk (S.mapLabel f) = adj' i (f _ y) ε)
    {i : Fin n} {S : StratifiedComplex L (i + 1)} (h : IsDefectSphere adj S) :
    IsDefectSphere adj' (S.mapLabel f) := by
  refine ⟨fun v hv => (h.1 v ?_).mapLabel f hf, ?_⟩
  · simpa [vertices, faces_mapLabel] using hv
  · rw [underlying_mapLabel]
    exact h.2

end DefectTQFT.StratifiedComplex

end
