/-
Planar arc diagrams: placing diagrams into holes does not depend on the records.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionSubstUnique

/-!
# Placing diagrams into the holes of a diagram: independence of the records

Whether a record is a record of the result of placing diagrams into the holes of a diagram does
not depend on the records chosen for the diagrams.  Hence the relation on planar arc diagrams can
be read off any records, and the result of placing diagrams into holes is unique.

## Main results

* `BarNatan.PlanarArcCode.IsGluing.of_isRenaming`,
  `BarNatan.PlanarArcCode.IsGluing.of_isRenaming_right`: renamed records are glued by the same
  map, up to the renaming.
* `BarNatan.PlanarArcCode.IsSubst.of_iso`: other records of the diagram and of the diagrams
  placed into its holes have the same results.
* `BarNatan.PlanarArcCode.IsSubst.of_iso_right`: another record of the result is a result.
* `BarNatan.PlanarArcDiagram.isSubst_mk_iff`: the classes of records are related exactly when
  the records are.
* `BarNatan.PlanarArcDiagram.IsSubst.unique`: the result of placing diagrams into the holes of a
  diagram is unique.
-/

namespace BarNatan

/-- Mapping a pair along a bijection gives a given pair exactly when the pair is the given pair
mapped back. -/
theorem sym2_map_equiv_eq_iff {α β : Type*} (e : α ≃ β) (s : Sym2 α) (t : Sym2 β) :
    s.map e = t ↔ s = t.map e.symm := by
  constructor
  · rintro rfl
    rw [Sym2.map_map]
    simp
  · rintro rfl
    rw [Sym2.map_map]
    simp

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Renaming the closed arcs and the regions of the result of a gluing gives a gluing: the
regions are glued by the old map followed by the renaming. -/
theorem IsGluing.of_isRenaming_right {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    {eL : Fin F.toArcDiagram.loops ≃ Fin F'.toArcDiagram.loops}
    {eR : Fin F.regions ≃ Fin F'.regions} {J : SubstRegion D E → Fin F.regions}
    (r : F.IsRenaming F' eL eR) (g : IsGluing D E τ F J) :
    IsGluing D E τ F' fun a => eR (J a) := by
  have hside : ∀ e' : Sym2 (Fin F'.regions),
      (∃ l', F'.sides l' = e') ↔ ∃ l, F.sides l = e'.map eR.symm := by
    intro e'
    constructor
    · rintro ⟨l', rfl⟩
      refine ⟨eL.symm l', ?_⟩
      have h1 := r.sides (eL.symm l')
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Sym2.map_map]
      simp
    · rintro ⟨l, hl⟩
      exact ⟨eL l, by rw [r.sides l, hl, Sym2.map_map]; simp⟩
  refine ⟨eR.surjective.comp g.surjective, fun i p => congrArg eR (g.seam i p),
    fun i => congrArg eR (g.seam_base i),
    fun f h1 h2 a b hab => g.exact f h1 h2 a b (eR.injective hab),
    fun q => by rw [r.region, g.region_outer], fun c p => by rw [r.region, g.region_hole],
    by rw [r.base, g.base_outer], fun c => by rw [r.base, g.base_hole], fun e' => ?_⟩
  rw [hside e', g.sides (e'.map eR.symm)]
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine exists_congr fun l => ?_
    rw [← sym2_map_equiv_eq_iff eR, Sym2.map_map]
    rfl
  · refine exists_congr fun i => exists_congr fun l => ?_
    rw [← sym2_map_equiv_eq_iff eR, Sym2.map_map]
    rfl
  · refine exists_congr fun i => exists_congr fun p => and_congr_right fun _ => ?_
    rw [← sym2_map_equiv_eq_iff eR, Sym2.map_mk]

/-- Another record of the result of placing diagrams into the holes of a diagram is a record of
the result. -/
theorem IsSubst.of_iso_right {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    (hF : F.Iso F') (h : D.IsSubst E τ F) : D.IsSubst E τ F' := by
  obtain ⟨eL, eR, r⟩ := hF
  obtain ⟨hw, J, g⟩ := h
  exact ⟨(Iso.toArcDiagram_eq ⟨eL, eR, r⟩).symm.trans hw, _, g.of_isRenaming_right r⟩

/-- The regions of renamed records of a diagram and of the diagrams placed into its holes,
named as before the renaming. -/
def substRegionEquiv {D D' : PlanarArcCode ι ks k} {E E' : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
    (eR : Fin D.regions ≃ Fin D'.regions) (eRi : ∀ i, Fin (E i).regions ≃ Fin (E' i).regions) :
    SubstRegion D' E' ≃ SubstRegion D E :=
  Equiv.sumCongr eR.symm (Equiv.sigmaCongrRight fun i => (eRi i).symm)

/-- Renaming the closed arcs and the regions of a diagram and of the diagrams placed into its
holes gives a gluing: the regions, named as before the renaming, are glued by the old map. -/
theorem IsGluing.of_isRenaming {D D' : PlanarArcCode ι ks k}
    {E E' : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
    {eR : Fin D.regions ≃ Fin D'.regions}
    {eLi : ∀ i, Fin (E i).toArcDiagram.loops ≃ Fin (E' i).toArcDiagram.loops}
    {eRi : ∀ i, Fin (E i).regions ≃ Fin (E' i).regions} {J : SubstRegion D E → Fin F.regions}
    (r : D.IsRenaming D' eL eR) (ri : ∀ i, (E i).IsRenaming (E' i) (eLi i) (eRi i))
    (g : IsGluing D E τ F J) : IsGluing D' E' τ F fun a => J (substRegionEquiv eR eRi a) := by
  have hDw : D'.toArcDiagram = D.toArcDiagram := (Iso.toArcDiagram_eq ⟨eL, eR, r⟩).symm
  have hEw : (fun i => (E' i).toArcDiagram) = fun i => (E i).toArcDiagram :=
    funext fun i => (Iso.toArcDiagram_eq ⟨eLi i, eRi i, ri i⟩).symm
  set ρ : SubstRegion D' E' ≃ SubstRegion D E := substRegionEquiv eR eRi
  have hρl : ∀ x, ρ (Sum.inl (D'.region x)) = Sum.inl (D.region x) := fun x => by
    change Sum.inl (eR.symm (D'.region x)) = _
    rw [r.region, Equiv.symm_apply_apply]
  have hρb : ∀ c, ρ (Sum.inl (D'.base c)) = Sum.inl (D.base c) := fun c => by
    change Sum.inl (eR.symm (D'.base c)) = _
    rw [r.base, Equiv.symm_apply_apply]
  have hρr : ∀ i x, ρ (Sum.inr ⟨i, (E' i).region x⟩) = Sum.inr ⟨i, (E i).region x⟩ :=
    fun i x => by
      change Sum.inr (⟨i, (eRi i).symm ((E' i).region x)⟩ : Σ i, Fin (E i).regions) = _
      rw [(ri i).region, Equiv.symm_apply_apply]
  have hρrb : ∀ i c, ρ (Sum.inr ⟨i, (E' i).base c⟩) = Sum.inr ⟨i, (E i).base c⟩ :=
    fun i c => by
      change Sum.inr (⟨i, (eRi i).symm ((E' i).base c)⟩ : Σ i, Fin (E i).regions) = _
      rw [(ri i).base, Equiv.symm_apply_apply]
  refine ⟨g.surjective.comp ρ.surjective,
    fun i p => by simp only [hρl, hρr]; exact g.seam i p,
    fun i => by simp only [hρb, hρrb]; exact g.seam_base i, fun f h1 h2 a b hab => ?_,
    fun q => by simp only [hρl]; exact g.region_outer q,
    fun c p => by simp only [hρr]; exact g.region_hole c p,
    by simp only [hρb]; exact g.base_outer, fun c => by simp only [hρrb]; exact g.base_hole c,
    fun e => ?_⟩
  · have key := g.exact (fun w => f (ρ.symm w))
      (fun i p => by
        have h3 := h1 i p
        rw [← ρ.symm_apply_apply (Sum.inl (D'.region (Sum.inr ⟨i, p⟩))),
          ← ρ.symm_apply_apply (Sum.inr ⟨i, (E' i).region
            (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩), hρl, hρr] at h3
        exact h3)
      (fun i => by
        have h3 := h2 i
        rw [← ρ.symm_apply_apply (Sum.inl (D'.base (some i))),
          ← ρ.symm_apply_apply (Sum.inr ⟨i, (E' i).base none⟩), hρb, hρrb] at h3
        exact h3) (ρ a) (ρ b) hab
    simp only [Equiv.symm_apply_apply] at key
    exact key
  · rw [g.sides e]
    refine or_congr ?_ (or_congr ?_ ?_)
    · constructor
      · rintro ⟨l, rfl⟩
        refine ⟨eL l, ?_⟩
        rw [r.sides l, Sym2.map_map]
        refine congrFun (congrArg Sym2.map (funext fun a => ?_)) _
        change J (Sum.inl (eR.symm (eR a))) = _
        rw [Equiv.symm_apply_apply]
      · rintro ⟨l', rfl⟩
        refine ⟨eL.symm l', ?_⟩
        have h1 := r.sides (eL.symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, Sym2.map_map]
        refine congrFun (congrArg Sym2.map (funext fun a => ?_)) _
        change _ = J (Sum.inl (eR.symm (eR a)))
        rw [Equiv.symm_apply_apply]
    · constructor
      · rintro ⟨i, l, rfl⟩
        refine ⟨i, eLi i l, ?_⟩
        rw [(ri i).sides l, Sym2.map_map]
        refine congrFun (congrArg Sym2.map (funext fun a => ?_)) _
        change J (Sum.inr (⟨i, (eRi i).symm (eRi i a)⟩ : Σ i, Fin (E i).regions)) = _
        rw [Equiv.symm_apply_apply]
      · rintro ⟨i, l', rfl⟩
        refine ⟨i, (eLi i).symm l', ?_⟩
        have h1 := (ri i).sides ((eLi i).symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, Sym2.map_map]
        refine congrFun (congrArg Sym2.map (funext fun a => ?_)) _
        change _ = J (Sum.inr (⟨i, (eRi i).symm (eRi i a)⟩ : Σ i, Fin (E i).regions))
        rw [Equiv.symm_apply_apply]
    · refine exists_congr fun i => exists_congr fun p => ?_
      simp only [hDw, hEw, hρl, ← r.pair]

/-- Other records of a diagram and of the diagrams placed into its holes have the same
results. -/
theorem IsSubst.of_iso {D D' : PlanarArcCode ι ks k}
    {E E' : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    (hD : D.Iso D') (hE : ∀ i, (E i).Iso (E' i)) (h : D.IsSubst E τ F) : D'.IsSubst E' τ F := by
  have hDw : D'.toArcDiagram = D.toArcDiagram := hD.toArcDiagram_eq.symm
  have hEw : (fun i => (E' i).toArcDiagram) = fun i => (E i).toArcDiagram :=
    funext fun i => (hE i).toArcDiagram_eq.symm
  obtain ⟨eL, eR, r⟩ := hD
  choose eLi eRi ri using hE
  obtain ⟨hw, J, g⟩ := h
  exact ⟨by rw [hw, hDw, hEw], _, g.of_isRenaming r ri⟩

end PlanarArcCode

namespace PlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The classes of records are related by placing diagrams into holes exactly when the records
are: the relation does not depend on the records chosen. -/
theorem isSubst_mk_iff {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
    {τ : (Σ i, κ i) ≃ ι'} {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} :
    (mk D).IsSubst (fun i => mk (E i)) τ (mk F) ↔ D.IsSubst E τ F := by
  constructor
  · rintro ⟨d, e, f, hd, he, hf, h⟩
    exact (h.of_iso (mk_eq_mk_iff.1 hd) fun i => mk_eq_mk_iff.1 (he i)).of_iso_right
      (mk_eq_mk_iff.1 hf)
  · exact fun h => ⟨D, E, F, rfl, fun _ => rfl, rfl, h⟩

/-- The result of placing diagrams into the holes of a diagram is unique. -/
theorem IsSubst.unique {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    (h : D.IsSubst E τ F) (h' : D.IsSubst E τ F') : F = F' := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain ⟨d', e', f', hd', he', rfl, h'⟩ := h'
  have h'' := h'.of_iso (mk_eq_mk_iff.1 hd') fun i => mk_eq_mk_iff.1 ((he' i).trans (he i).symm)
  exact mk_eq_mk_iff.2 (h.iso h'')

end PlanarArcDiagram

end BarNatan
