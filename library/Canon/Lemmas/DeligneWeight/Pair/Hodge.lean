/-
Hodge filtrations of Čech complexes, from the global elements of a fine complex.
-/
import Canon.Lemmas.DeligneWeight.Pair.CechHodge

/-!
# Purity

The logarithmic forms of a pair are joined to the smooth forms on the closed manifold of the
multiple points of its divisor by the residues.  So the conditions on a Hodge filtration pass from
the latter to the Čech complex of the former.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.globalHom φ`: the map of the global elements.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.hodgeAt_cechComplex`
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v₁ v₂ v₃

namespace FilteredComplex

variable {K : FilteredComplex.{v₁}} {L : FilteredComplex.{v₂}} {m : ℤ} {f : Hom K L}
  {F : ℤ → AddSubgroup K} {G : ℤ → AddSubgroup L} {c : Hom K K} {c' : Hom L L}

/-- The conditions on a Hodge filtration are carried forward along a map that commutes with the
conjugations. -/
theorem HodgeAt.map_graph (hK : K.HodgeAt F (fun n => SpectralEquiv.graph c n m) m)
    (hf : f.BijectiveBetween (m - 1) m) (hF : f.FilteredBijective F G m)
    (hc : ∀ x, f (c x) = c' (f x)) : L.HodgeAt G (fun n => SpectralEquiv.graph c' n m) m := by
  refine hK.map hf hF (fun hx hy => ?_) fun {n x y} hx hy => ?_
  · exact SpectralEquiv.mem_graph.2
      ⟨coboundaries_le_cocycles (by omega) hx, sub_mem hy (c'.map_mem_coboundaries hx)⟩
  · rw [SpectralEquiv.mem_graph, SpectralEquiv.mem_graph, ← hc, ← map_sub]
    exact ⟨fun h => ⟨f.map_mem_cocycles hx, f.map_mem_coboundaries h.2⟩, fun h =>
      ⟨hx, hf.mem_coboundaries _ _ (sub_mem hy (c.map_mem_cocycles hx)) h.2⟩⟩

end FilteredComplex

namespace LocalComplex

/-- The map of the complexes of global elements. -/
def Hom.globalHom {X : Type u} {F : LocalComplex.{u, v₁} X} {G : LocalComplex.{u, v₂} X}
    (φ : F.Hom G) : FilteredComplex.Hom F.globalComplex G.globalComplex where
  toFun := φ.f
  map_d' := φ.f_d
  map_mem' := φ.f_mem

variable {X : Type u} [TopologicalSpace X] {L : LocalComplex.{u, v₁} X} {R : LocalComplex.{u, v₂} X}
  {S : LocalComplex.{u, v₃} X} {QL : L.LocalFiltration} {QR : R.LocalFiltration}
  {QS : S.LocalFiltration} {ρ : R.Hom L} {σ : R.Hom S} {c : S.Hom S} {m : ℤ}

/-- **Purity**: if maps that are bijective on the cohomology of the steps of the filtrations join
the Čech complex of `L` to the global elements of `S`, the conditions on a Hodge filtration in the
weight `m` pass from the latter to the former.  Two classes of `L` have to be conjugate if and only
if the map `c` takes the class of `S` that corresponds to the first one to that of the second. -/
theorem hodgeAt_cechComplex {T : ℤ → AddSubgroup (L.cechComplex × L.cechComplex)}
    (hρ : ρ.cechHom.FilteredBijective QR.cech QL.cech m)
    (hσ : σ.cechHom.FilteredBijective QR.cech QS.cech m)
    (hS : S.constHom.FilteredBijective (fun a => QS.Q a univ) QS.cech m)
    (hc : S.globalComplex.HodgeAt (fun a => QS.Q a univ)
      (fun n => FilteredComplex.SpectralEquiv.graph c.globalHom n m) m)
    (hT : ∀ {n x y}, x ∈ L.cechComplex.coboundaries n m (m - 1) →
      y ∈ L.cechComplex.coboundaries n m (m - 1) → (x, y) ∈ T n)
    (hRT : ∀ {n x y}, x ∈ R.cechComplex.cocycles n m (m - 1) →
      y ∈ R.cechComplex.cocycles n m (m - 1) → ((ρ.cechHom x, ρ.cechHom y) ∈ T n ↔
        σ.cechHom y - c.cechHom (σ.cechHom x) ∈ S.cechComplex.coboundaries n m (m - 1))) :
    L.cechComplex.HodgeAt QL.cech T m := by
  have hS' := hc.map_graph (c' := c.cechHom) (hS.bijectiveBetween (QS.Q_zero univ) QS.cech_zero) hS
    fun x => funext fun b => funext fun y => by
      rcases b with _ | b
      · rfl
      · exact (map_zero c.f).symm
  refine (hS'.comap (hσ.bijectiveBetween QR.cech_zero QS.cech_zero) hσ (R := fun n =>
    (FilteredComplex.SpectralEquiv.graph c.cechHom n m).comap
      (σ.cechHom.toFun.prodMap σ.cechHom.toFun)) (fun hx hy => ?_) fun _ _ => Iff.rfl).map
    (hρ.bijectiveBetween QR.cech_zero QL.cech_zero) hρ hT fun hx hy => Iff.trans ?_ (hRT hx hy).symm
  · exact FilteredComplex.SpectralEquiv.mem_graph.2
      ⟨FilteredComplex.coboundaries_le_cocycles (by omega) hx,
        sub_mem hy (c.cechHom.map_mem_coboundaries hx)⟩
  · exact ⟨And.right, fun h => ⟨σ.cechHom.map_mem_cocycles hx, h⟩⟩

end LocalComplex

end FurtherNotions.DeligneWeight

end
