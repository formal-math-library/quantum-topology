/-
Placing oriented diagrams into holes: the regions and closed arcs of the result when the regions
of the diagrams placed are renamed.
-/
import Canon.Lemmas.BarNatan.RegionSubstAssoc

/-!
# Results of placing diagrams whose regions correspond

Let records `E i` and `E' i` of oriented planar arc diagrams be placed into the holes of a record
`D`, with results `F` and `F'`.  The records `E i` and `E' i` need not have the same holes; it is
assumed that their regions and their closed arcs correspond, the regions along the outer circle
and at its base point, the sides of the closed arcs and the sides on their left being the same,
and that the same marked points of the holes of `D` lie on closed curves.  Then the regions and
the closed arcs of `F` and `F'` correspond in the same way.  With `E' = E` this is the uniqueness
of the result; it also compares the results for records whose holes have been renumbered and
whose marked points have been renumbered from other base points.

## Main results

* `BarNatan.OrientedPlanarArcCode.IsLeftGluing.exists_sides_left_of_map`: the closed arcs of one
  result seen in the other.
* `BarNatan.OrientedPlanarArcCode.IsLeftGluing.exists_equiv_of_renaming`: the renaming of the
  regions and of the closed arcs of the result.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

open PlanarArcCode (SubstRegion OnSubstLoop IsGluing)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {κ' : ι → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] {ts' : ∀ i, κ' i → List Bool}
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {ι'' : Type} [Fintype ι''] [DecidableEq ι'']
  {D : OrientedPlanarArcCode ι ss s} {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {E' : ∀ i, OrientedPlanarArcCode (κ' i) (ts' i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
  {τ' : (Σ i, κ' i) ≃ ι''}
  {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
  {F' : OrientedPlanarArcCode ι'' (fun c => ts' (τ'.symm c).1 (τ'.symm c).2) s}
  {J : SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) → Fin F.regions}
  {J' : SubstRegion D.toPlanarArcCode (fun i => (E' i).toPlanarArcCode) → Fin F'.regions}

/-- **The closed arcs of one result seen in another.**  Let `F` and `F'` be results of placing
records `E i` and `E' i` into the holes of `D`, and let maps `ρ i` of the regions and `lam i` of
the closed arcs of `E i` to those of `E' i` keep the sides of the closed arcs and the sides on
their left.  If a map `e` of the regions of `F` to those of `F'` is compatible with the gluings
and the `ρ i`, and the marked points of the holes of `D` that lie on closed curves with the
`E i` do so with the `E' i`, then every closed arc of `F` has a closed arc of `F'` with the
corresponding sides and the corresponding side on its left. -/
theorem IsLeftGluing.exists_sides_left_of_map (hl : IsLeftGluing D E τ F J)
    (hl' : IsLeftGluing D E' τ' F' J')
    (ρ : ∀ i, Fin (E i).regions → Fin (E' i).regions)
    (lam : ∀ i, Fin (E i).toArcDiagram.loops → Fin (E' i).toArcDiagram.loops)
    (e : Fin F.regions → Fin F'.regions) (he : ∀ a, e (J (Sum.inl a)) = J' (Sum.inl a))
    (he' : ∀ i b, e (J (Sum.inr ⟨i, b⟩)) = J' (Sum.inr ⟨i, ρ i b⟩))
    (hsides : ∀ i l, (E' i).sides (lam i l) = ((E i).sides l).map (ρ i))
    (hleft : ∀ i l, (E' i).left (lam i l) = ρ i ((E i).left l))
    (hloop : ∀ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p →
      OnSubstLoop D.toArcDiagram (fun i => (E' i).toArcDiagram) i p)
    (l : Fin F.toArcDiagram.loops) :
    ∃ l', F'.sides l' = (F.sides l).map e ∧ F'.left l' = e (F.left l) := by
  rcases (hl (F.sides l) (F.left l)).1 ⟨l, rfl, rfl⟩ with
    ⟨l₁, h₁, h₂⟩ | ⟨i, l₁, h₁, h₂⟩ | ⟨i, p, hp, hst, h₁, h₂⟩
  · refine (hl' _ _).2 (Or.inl ⟨l₁, ?_, ?_⟩)
    · rw [← h₁, Sym2.map_map]
      exact congrArg (fun f => Sym2.map f (D.sides l₁)) (funext fun a => (he a).symm)
    · rw [← h₂, he]
  · refine (hl' _ _).2 (Or.inr (Or.inl ⟨i, lam i l₁, ?_, ?_⟩))
    · rw [← h₁, Sym2.map_map]
      exact (congrArg (Sym2.map fun b => J' (Sum.inr ⟨i, b⟩)) (hsides i l₁)).trans
        ((Sym2.map_map _).trans (congrArg (fun f => Sym2.map f ((E i).sides l₁))
          (funext fun b => (he' i b).symm)))
    · rw [← h₂, he', hleft]
  · refine (hl' _ _).2 (Or.inr (Or.inr ⟨i, p, hloop i p hp, hst, ?_, ?_⟩))
    · rw [← h₁, Sym2.map_mk, he, he]
    · rw [← h₂, he]

/-- **The renaming of the result.**  Let `F` and `F'` be results of placing records `E i` and
`E' i` of oriented planar arc diagrams into the holes of `D`, with gluings `J` and `J'`, and let
renamings `eR i` of the regions and `eL i` of the closed arcs of `E i` to those of `E' i` keep
the regions along the outer circle and at its base point, the sides of the closed arcs and the
sides on their left.  If the same marked points of the holes of `D` lie on closed curves with
the `E i` and with the `E' i`, then there are renamings of the regions and of the closed arcs of
`F` to those of `F'` that are compatible with the gluings and keep the sides of the closed arcs
and the sides on their left. -/
theorem IsLeftGluing.exists_equiv_of_renaming
    (g : IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ F.toPlanarArcCode J)
    (hl : IsLeftGluing D E τ F J)
    (g' : IsGluing D.toPlanarArcCode (fun i => (E' i).toPlanarArcCode) τ' F'.toPlanarArcCode J')
    (hl' : IsLeftGluing D E' τ' F' J')
    (eL : ∀ i, Fin (E i).toArcDiagram.loops ≃ Fin (E' i).toArcDiagram.loops)
    (eR : ∀ i, Fin (E i).regions ≃ Fin (E' i).regions)
    (hout : ∀ i p, (E' i).region (Sum.inl p) = eR i ((E i).region (Sum.inl p)))
    (hbase : ∀ i, (E' i).toPlanarArcCode.base none = eR i ((E i).toPlanarArcCode.base none))
    (hsides : ∀ i l, (E' i).sides (eL i l) = ((E i).sides l).map (eR i))
    (hleft : ∀ i l, (E' i).left (eL i l) = eR i ((E i).left l))
    (hloop : ∀ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ↔
      OnSubstLoop D.toArcDiagram (fun i => (E' i).toArcDiagram) i p) :
    ∃ (eLF : Fin F.toArcDiagram.loops ≃ Fin F'.toArcDiagram.loops)
      (eRF : Fin F.regions ≃ Fin F'.regions),
      (∀ a, eRF (J (Sum.inl a)) = J' (Sum.inl a)) ∧
      (∀ i b, eRF (J (Sum.inr ⟨i, b⟩)) = J' (Sum.inr ⟨i, eR i b⟩)) ∧
      (∀ l, F'.sides (eLF l) = (F.sides l).map eRF) ∧ ∀ l, F'.left (eLF l) = eRF (F.left l) := by
  -- the regions of `D` and of the `E i`, as regions of `D` and of the `E' i`, and back
  let ρ : SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) →
      SubstRegion D.toPlanarArcCode (fun i => (E' i).toPlanarArcCode) :=
    Sum.map id (Sigma.map id fun i => eR i)
  let ρ' : SubstRegion D.toPlanarArcCode (fun i => (E' i).toPlanarArcCode) →
      SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) :=
    Sum.map id (Sigma.map id fun i => (eR i).symm)
  have hρ : ∀ u, ρ' (ρ u) = u := by
    rintro (a | ⟨i, b⟩)
    · rfl
    · exact congrArg (fun b' => (Sum.inr ⟨i, b'⟩ :
        SubstRegion D.toPlanarArcCode fun i => (E i).toPlanarArcCode))
        ((eR i).symm_apply_apply b)
  have hρ' : ∀ u, ρ (ρ' u) = u := by
    rintro (a | ⟨i, b⟩)
    · rfl
    · exact congrArg (fun b' => (Sum.inr ⟨i, b'⟩ :
        SubstRegion D.toPlanarArcCode fun i => (E' i).toPlanarArcCode))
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
  choose ψ hψ hψl using hl.exists_sides_left_of_map hl' (fun i => eR i) (fun i => eL i) eRF
    (fun a => heR (Sum.inl a)) (fun i b => heR (Sum.inr ⟨i, b⟩)) hsides hleft
    (fun i p => (hloop i p).1)
  have hback := hl'.exists_sides_left_of_map hl (fun i => (eR i).symm) (fun i => (eL i).symm)
    eRF.symm (fun a => heR' (Sum.inl a)) (fun i b => heR' (Sum.inr ⟨i, b⟩))
    (fun i l => by
      have h3 := hsides i ((eL i).symm l)
      rw [Equiv.apply_symm_apply] at h3
      rw [h3, Sym2.map_map]
      simp)
    (fun i l => by
      have h3 := hleft i ((eL i).symm l)
      rw [Equiv.apply_symm_apply] at h3
      rw [h3, Equiv.symm_apply_apply])
    (fun i p => (hloop i p).2)
  have hψbij : Function.Bijective ψ := by
    constructor
    · intro l₁ l₂ h12
      have h3 : (F.sides l₁).map eRF = (F.sides l₂).map eRF := by rw [← hψ l₁, ← hψ l₂, h12]
      exact F.toPlanarArcCode.sides_injective (Sym2.map.injective eRF.injective h3)
    · intro l'
      obtain ⟨l, h3, -⟩ := hback l'
      refine ⟨l, F'.toPlanarArcCode.sides_injective ((hψ l).trans ?_)⟩
      rw [h3, Sym2.map_map]
      simp
  exact ⟨Equiv.ofBijective ψ hψbij, eRF, fun a => heR (Sum.inl a),
    fun i b => heR (Sum.inr ⟨i, b⟩), hψ, hψl⟩

end OrientedPlanarArcCode

end BarNatan
