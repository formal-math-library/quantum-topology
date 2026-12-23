/-
Results of placing renamed records of planar arc diagrams into the holes of a record.
-/
import Canon.Lemmas.BarNatan.RegionSubstAssoc
import Canon.Lemmas.BarNatan.RegionTree

/-!
# Renaming the pieces of a composite planar arc diagram

If records of planar arc diagrams are placed into the holes of a record, and the records placed
are replaced by records whose regions and closed arcs are renamed, the regions and the closed
arcs of the two results correspond.  This is the statement without directions of
`BarNatan.OrientedPlanarArcCode.IsLeftGluing.exists_equiv_of_renaming`.

## Main results

* `BarNatan.PlanarArcCode.IsGluing.exists_equiv_of_renaming`: the renaming of the result.
-/

namespace BarNatan

open ArcDiagram

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {κ' : ι → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] {ls' : ∀ i, κ' i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {ι'' : Type} [Fintype ι''] [DecidableEq ι'']
  {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {E' : ∀ i, PlanarArcCode (κ' i) (ls' i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
  {τ' : (Σ i, κ' i) ≃ ι''}
  {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {F' : PlanarArcCode ι'' (fun c => ls' (τ'.symm c).1 (τ'.symm c).2) k}
  {J : SubstRegion D E → Fin F.regions} {J' : SubstRegion D E' → Fin F'.regions}

/-- **The closed arcs of one result seen in another.**  Let `F` and `F'` be results of placing
records `E i` and `E' i` into the holes of `D`, and let maps `ρ i` of the regions and `lam i` of
the closed arcs of `E i` to those of `E' i` keep the sides of the closed arcs.  If a map `e` of
the regions of `F` to those of `F'` is compatible with the gluings and the `ρ i`, and the marked
points of the holes of `D` that lie on closed curves with the `E i` do so with the `E' i`, then
every closed arc of `F` has a closed arc of `F'` with the corresponding sides. -/
theorem IsGluing.exists_sides_of_map (g : IsGluing D E τ F J) (g' : IsGluing D E' τ' F' J')
    (ρ : ∀ i, Fin (E i).regions → Fin (E' i).regions)
    (lam : ∀ i, Fin (E i).toArcDiagram.loops → Fin (E' i).toArcDiagram.loops)
    (e : Fin F.regions → Fin F'.regions) (he : ∀ a, e (J (Sum.inl a)) = J' (Sum.inl a))
    (he' : ∀ i b, e (J (Sum.inr ⟨i, b⟩)) = J' (Sum.inr ⟨i, ρ i b⟩))
    (hsides : ∀ i l, (E' i).sides (lam i l) = ((E i).sides l).map (ρ i))
    (hloop : ∀ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p →
      OnSubstLoop D.toArcDiagram (fun i => (E' i).toArcDiagram) i p)
    (l : Fin F.toArcDiagram.loops) : ∃ l', F'.sides l' = (F.sides l).map e := by
  rcases (g.sides (F.sides l)).1 ⟨l, rfl⟩ with ⟨l₁, h₁⟩ | ⟨i, l₁, h₁⟩ | ⟨i, p, hp, h₁⟩
  · refine (g'.sides _).2 (Or.inl ⟨l₁, ?_⟩)
    rw [← h₁, Sym2.map_map]
    exact congrArg (fun f => Sym2.map f (D.sides l₁)) (funext fun a => (he a).symm)
  · refine (g'.sides _).2 (Or.inr (Or.inl ⟨i, lam i l₁, ?_⟩))
    rw [← h₁, Sym2.map_map]
    exact (congrArg (Sym2.map fun b => J' (Sum.inr ⟨i, b⟩)) (hsides i l₁)).trans
      ((Sym2.map_map _).trans (congrArg (fun f => Sym2.map f ((E i).sides l₁))
        (funext fun b => (he' i b).symm)))
  · refine (g'.sides _).2 (Or.inr (Or.inr ⟨i, p, hloop i p hp, ?_⟩))
    rw [← h₁, Sym2.map_mk, he, he]

/-- **The renaming of the result.**  Let `F` and `F'` be results of placing records `E i` and
`E' i` of planar arc diagrams into the holes of `D`, with gluings `J` and `J'`, and let
renamings `eR i` of the regions and `eL i` of the closed arcs of `E i` to those of `E' i` keep
the regions along the outer circle and at its base point and the sides of the closed arcs.  If
the same marked points of the holes of `D` lie on closed curves with the `E i` and with the
`E' i`, then there are renamings of the regions and of the closed arcs of `F` to those of `F'`
that are compatible with the gluings and keep the sides of the closed arcs. -/
theorem IsGluing.exists_equiv_of_renaming (g : IsGluing D E τ F J)
    (g' : IsGluing D E' τ' F' J')
    (eL : ∀ i, Fin (E i).toArcDiagram.loops ≃ Fin (E' i).toArcDiagram.loops)
    (eR : ∀ i, Fin (E i).regions ≃ Fin (E' i).regions)
    (hout : ∀ i p, (E' i).region (Sum.inl p) = eR i ((E i).region (Sum.inl p)))
    (hbase : ∀ i, (E' i).base none = eR i ((E i).base none))
    (hsides : ∀ i l, (E' i).sides (eL i l) = ((E i).sides l).map (eR i))
    (hloop : ∀ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ↔
      OnSubstLoop D.toArcDiagram (fun i => (E' i).toArcDiagram) i p) :
    ∃ (eLF : Fin F.toArcDiagram.loops ≃ Fin F'.toArcDiagram.loops)
      (eRF : Fin F.regions ≃ Fin F'.regions),
      (∀ a, eRF (J (Sum.inl a)) = J' (Sum.inl a)) ∧
      (∀ i b, eRF (J (Sum.inr ⟨i, b⟩)) = J' (Sum.inr ⟨i, eR i b⟩)) ∧
      ∀ l, F'.sides (eLF l) = (F.sides l).map eRF := by
  -- the regions of `D` and of the `E i`, as regions of `D` and of the `E' i`, and back
  let ρ : SubstRegion D E → SubstRegion D E' := Sum.map id (Sigma.map id fun i => eR i)
  let ρ' : SubstRegion D E' → SubstRegion D E := Sum.map id (Sigma.map id fun i => (eR i).symm)
  have hρ : ∀ u, ρ' (ρ u) = u := by
    rintro (a | ⟨i, b⟩)
    · rfl
    · exact congrArg (fun b' => (Sum.inr ⟨i, b'⟩ : SubstRegion D E))
        ((eR i).symm_apply_apply b)
  have hρ' : ∀ u, ρ (ρ' u) = u := by
    rintro (a | ⟨i, b⟩)
    · rfl
    · exact congrArg (fun b' => (Sum.inr ⟨i, b'⟩ : SubstRegion D E'))
        ((eR i).apply_symm_apply b)
  -- regions glued in one result are glued in the other
  have h1 : ∀ u v, J u = J v → J' (ρ u) = J' (ρ v) := fun u v huv =>
    g.apply_eq_of_seam (fun u => J' (ρ u))
      (fun i p => (g'.seam i p).trans (congrArg (fun b => J' (Sum.inr ⟨i, b⟩)) (hout i _)))
      (fun i => (g'.seam_base i).trans (congrArg (fun b => J' (Sum.inr ⟨i, b⟩)) (hbase i))) huv
  have h2 : ∀ u v, J' u = J' v → J (ρ' u) = J (ρ' v) := fun u v huv =>
    g'.apply_eq_of_seam (fun u => J (ρ' u))
      (fun i p => (g.seam i p).trans (congrArg (fun b => J (Sum.inr ⟨i, b⟩))
        ((Equiv.eq_symm_apply (eR i)).2 (hout i _).symm)))
      (fun i => (g.seam_base i).trans (congrArg (fun b => J (Sum.inr ⟨i, b⟩))
        ((Equiv.eq_symm_apply (eR i)).2 (hbase i).symm))) huv
  choose c hc using g.surjective
  have hφ : ∀ u, J' (ρ (c (J u))) = J' (ρ u) := fun u => h1 _ _ (hc (J u))
  have hbij : Function.Bijective fun r => J' (ρ (c r)) := by
    constructor
    · intro r r' hr
      have h3 := h2 _ _ hr
      rwa [hρ, hρ, hc, hc] at h3
    · intro r'
      obtain ⟨u, hu⟩ := g'.surjective r'
      exact ⟨J (ρ' u), (hφ _).trans ((congrArg J' (hρ' u)).trans hu)⟩
  have heR : ∀ u, Equiv.ofBijective _ hbij (J u) = J' (ρ u) := hφ
  generalize Equiv.ofBijective _ hbij = eRF at heR
  have heR' : ∀ u, eRF.symm (J' u) = J (ρ' u) := fun u => by
    rw [Equiv.symm_apply_eq, heR, hρ']
  -- the closed arcs
  choose ψ hψ using g.exists_sides_of_map g' (fun i => eR i) (fun i => eL i) eRF
    (fun a => heR (Sum.inl a)) (fun i b => heR (Sum.inr ⟨i, b⟩)) hsides
    (fun i p => (hloop i p).1)
  have hback := g'.exists_sides_of_map g (fun i => (eR i).symm) (fun i => (eL i).symm)
    eRF.symm (fun a => heR' (Sum.inl a)) (fun i b => heR' (Sum.inr ⟨i, b⟩))
    (fun i l => by
      have h3 := hsides i ((eL i).symm l)
      rw [Equiv.apply_symm_apply] at h3
      rw [h3, Sym2.map_map]
      simp)
    (fun i p => (hloop i p).2)
  have hψbij : Function.Bijective ψ := by
    constructor
    · intro l₁ l₂ h12
      have h3 : (F.sides l₁).map eRF = (F.sides l₂).map eRF := by rw [← hψ l₁, ← hψ l₂, h12]
      exact F.sides_injective (Sym2.map.injective eRF.injective h3)
    · intro l'
      obtain ⟨l, h3⟩ := hback l'
      refine ⟨l, F'.sides_injective ((hψ l).trans ?_)⟩
      rw [h3, Sym2.map_map]
      simp
  exact ⟨Equiv.ofBijective ψ hψbij, eRF, fun a => heR (Sum.inl a),
    fun i b => heR (Sum.inr ⟨i, b⟩), hψ⟩

end PlanarArcCode

end BarNatan
