/-
Planar arc diagrams with their regions: the result of placing diagrams into holes is unique.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionTree

/-!
# Placing diagrams into the holes of a diagram: uniqueness

Two planar arc diagrams that are both the result of placing the same diagrams into the holes of
the same diagram are records of one diagram.

## Main results

* `BarNatan.PlanarArcCode.IsGluing.apply_eq_of_apply_eq`: two gluings of the regions of a
  diagram and of the diagrams placed into its holes glue the same regions.
* `BarNatan.PlanarArcCode.IsGluing.exists_sides_eq_map`: the pairs of sides of the closed arcs
  of one result are pairs of sides of closed arcs of the other.
* `BarNatan.PlanarArcCode.IsSubst.iso`: two results of one substitution differ by renaming
  closed arcs and regions.
-/

namespace BarNatan

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Two gluings of the regions of `D` and of the diagrams `E i` glue the same regions: regions
that become one region of the first result become one region of the second.  Indeed regions are
glued only along the seams, and the second gluing respects the seams. -/
theorem IsGluing.apply_eq_of_apply_eq {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    {J : SubstRegion D E → Fin F.regions} {J' : SubstRegion D E → Fin F'.regions}
    (g : IsGluing D E τ F J) (g' : IsGluing D E τ F' J') {u v : SubstRegion D E}
    (huv : J u = J v) : J' u = J' v := by
  have h := g.exact (fun w => decide (J' w = J' u))
    (fun i p => congrArg (fun r => decide (r = J' u)) (g'.seam i p))
    (fun i => congrArg (fun r => decide (r = J' u)) (g'.seam_base i)) u v huv
  have h' : decide (J' u = J' u) = decide (J' v = J' u) := h
  rw [decide_eq_true rfl] at h'
  exact (of_decide_eq_true h'.symm).symm

/-- The two sides of a closed arc of one result of a substitution are, after the passage `e` from
its regions to the regions of a second result, the two sides of a closed arc of the second
result: both lists of closed arcs come from the closed arcs of `D`, those of the diagrams `E i`
and the closed curves through the seams. -/
theorem IsGluing.exists_sides_eq_map {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    {J : SubstRegion D E → Fin F.regions} {J' : SubstRegion D E → Fin F'.regions}
    (g : IsGluing D E τ F J) (g' : IsGluing D E τ F' J') {e : Fin F.regions → Fin F'.regions}
    (he : ∀ u, e (J u) = J' u) (l : Fin F.toArcDiagram.loops) :
    ∃ l', F'.sides l' = (F.sides l).map e := by
  rcases (g.sides (F.sides l)).1 ⟨l, rfl⟩ with ⟨l₁, h₁⟩ | ⟨i, l₁, h₁⟩ | ⟨i, p, hp, h₁⟩
  · refine (g'.sides _).2 (Or.inl ⟨l₁, ?_⟩)
    rw [← h₁, Sym2.map_map]
    exact congrArg (fun f => Sym2.map f (D.sides l₁)) (funext fun a => (he (Sum.inl a)).symm)
  · refine (g'.sides _).2 (Or.inr (Or.inl ⟨i, l₁, ?_⟩))
    rw [← h₁, Sym2.map_map]
    exact congrArg (fun f => Sym2.map f ((E i).sides l₁))
      (funext fun b => (he (Sum.inr ⟨i, b⟩)).symm)
  · refine (g'.sides _).2 (Or.inr (Or.inr ⟨i, p, hp, ?_⟩))
    rw [← h₁, Sym2.map_mk, he, he]

/-- Two results of placing the diagrams `E i` into the holes of `D` are records of one diagram,
when in each of them different closed arcs have different pairs of sides. -/
theorem IsSubst.iso_of_injective {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    (h : D.IsSubst E τ F) (h' : D.IsSubst E τ F') (hF : Function.Injective F.sides)
    (hF' : Function.Injective F'.sides) : F.Iso F' := by
  obtain ⟨code, J, g⟩ := h
  obtain ⟨code', J', g'⟩ := h'
  choose c hc using g.surjective
  have hφ : ∀ u, J' (c (J u)) = J' u := fun u => g.apply_eq_of_apply_eq g' (hc (J u))
  have hbij : Function.Bijective fun r => J' (c r) := by
    constructor
    · intro r r' hr
      have h1 := g'.apply_eq_of_apply_eq g hr
      rwa [hc, hc] at h1
    · intro r'
      obtain ⟨u, hu⟩ := g'.surjective r'
      exact ⟨J u, (hφ u).trans hu⟩
  have heR : ∀ u, Equiv.ofBijective _ hbij (J u) = J' u := hφ
  generalize Equiv.ofBijective _ hbij = eR at heR
  choose ψ hψ using fun l => g.exists_sides_eq_map g' heR l
  have hψbij : Function.Bijective ψ := by
    constructor
    · intro l₁ l₂ hl
      have h1 : (F.sides l₁).map eR = (F.sides l₂).map eR := by rw [← hψ l₁, ← hψ l₂, hl]
      exact hF (Sym2.map.injective eR.injective h1)
    · intro l'
      obtain ⟨l, hl⟩ := g'.exists_sides_eq_map g (e := eR.symm)
        (fun u => by rw [← heR u, Equiv.symm_apply_apply]) l'
      refine ⟨l, hF' ?_⟩
      rw [hψ l, hl, Sym2.map_map]
      simp
  refine ⟨Equiv.ofBijective ψ hψbij, eR,
    fun x => congrArg (fun A : ArcDiagram _ _ _ => A.pair x) (code'.trans code.symm),
    fun x => ?_, fun b => ?_, hψ⟩
  · rcases x with q | ⟨b, p⟩
    · rw [g'.region_outer, g.region_outer, heR]
    · rw [g'.region_hole, g.region_hole, heR]
  · rcases b with _ | b
    · rw [g'.base_outer, g.base_outer, heR]
    · rw [g'.base_hole, g.base_hole, heR]

/-- Two results of placing the diagrams `E i` into the holes of `D` are records of one
diagram. -/
theorem IsSubst.iso {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    (h : D.IsSubst E τ F) (h' : D.IsSubst E τ F') : F.Iso F' :=
  h.iso_of_injective h' F.sides_injective F'.sides_injective

end PlanarArcCode

end BarNatan
