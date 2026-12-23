import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Order

namespace SimplicialSpaceWidening

open CategoryTheory Opposite Simplicial

/-- The simplicial space `n ↦ Bool^{n+1} × S` (`S` the Sierpinski space `Prop`): a simplicial
operator reindexes the `Bool` coordinates and fixes the `S` coordinate. -/
def cechBoolSierpinski : SimplicialObject TopCat.{0} where
  obj n := TopCat.of ((Fin (n.unop.len + 1) → Bool) × Prop)
  map θ := TopCat.ofHom ⟨fun x ↦ (x.1 ∘ θ.unop.toOrderHom, x.2), by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial space `n ↦ Bool^{n+1} × S` is proper: each `sX_q` is a union of fibres of the
projection to the discrete factor `Bool^{q+2}`, hence open and closed, and `(X_{q+1}, sX_q)` is
a strong NDR-pair with `u` the indicator of the complement and `h` the constant homotopy.
Catalogue: ht-def-proper-simplicial-space. -/
theorem isProper_cechBoolSierpinski : cechBoolSierpinski.IsProper := by
  classical
  intro q
  have hsat : ∀ x y : (Fin (q + 1 + 1) → Bool) × Prop, x.1 = y.1 →
      x ∈ cechBoolSierpinski.degenerateSubspace q →
        y ∈ cechBoolSierpinski.degenerateSubspace q := by
    rintro x y hxy ⟨m, hm, f, z, hz⟩
    refine ⟨m, hm, f, ((show (Fin (m + 1) → Bool) × Prop from z).1, y.2), ?_⟩
    exact Prod.ext ((congrArg Prod.fst hz).trans hxy) rfl
  let A := cechBoolSierpinski.degenerateSubspace q
  let fst : cechBoolSierpinski _⦋q + 1⦌ → (Fin (q + 1 + 1) → Bool) :=
    fun x ↦ Prod.fst (α := Fin (q + 1 + 1) → Bool) (β := Prop) x
  let g : (Fin (q + 1 + 1) → Bool) → unitInterval := fun b ↦ if (b, True) ∈ A then 0 else 1
  let u : C(cechBoolSierpinski _⦋q + 1⦌, unitInterval) :=
    ⟨fun x ↦ g (fst x), (continuous_of_discreteTopology (f := g)).comp continuous_fst⟩
  have hiff : ∀ x, (fst x, True) ∈ A ↔ x ∈ A := fun x ↦ ⟨hsat _ x rfl, hsat x _ rfl⟩
  have hux : ∀ x, u x = g (fst x) := fun _ ↦ rfl
  have hu : ∀ x, u x = 0 ↔ x ∈ A := by
    intro x
    rw [hux]
    by_cases hx : x ∈ A
    · simp only [g, if_pos ((hiff x).2 hx), hx]
    · simp only [g, if_neg (mt (hiff x).1 hx), hx, one_ne_zero]
  refine ⟨⟨u, ⟨Prod.snd, continuous_snd⟩, Set.ext hu, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun x hx ↦ ?_⟩, fun _ _ hx ↦ hx⟩
  by_contra h
  have h1 : u x = 1 := by
    rw [hux]
    exact if_neg (mt (hiff x).1 h)
  exact (lt_irrefl _ (h1 ▸ hx))

/-- Level `0` of `n ↦ Bool^{n+1} × S` is not compactly generated weak Hausdorff: the image of
the one-point compact Hausdorff space at the point `(false, True)` is not closed (its preimage
under `t ↦ (false, t)` is `{True}`, whose complement `{False}` is not open in `S`).
Catalogue: ht-def-proper-simplicial-space. -/
theorem not_cgwh_cechBoolSierpinski_zero :
    ¬ (UCompactlyGeneratedSpace.{0} (cechBoolSierpinski _⦋0⦌) ∧
      ∀ (K : CompHaus.{0}) (f : C(K, cechBoolSierpinski _⦋0⦌)), IsClosed (Set.range f)) := by
  rintro ⟨-, h⟩
  let pt : cechBoolSierpinski _⦋0⦌ := ((fun _ ↦ false : Fin 1 → Bool), True)
  have hc := h (CompHaus.of PUnit.{1}) (ContinuousMap.const _ pt)
  let ι : C(Prop, cechBoolSierpinski _⦋0⦌) :=
    ⟨fun t ↦ ((fun _ ↦ false : Fin 1 → Bool), t), by fun_prop⟩
  have hpre : ι ⁻¹' Set.range (ContinuousMap.const (CompHaus.of PUnit.{1}) pt) = {True} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_range, ContinuousMap.const_apply, exists_const,
      Set.mem_singleton_iff]
    exact ⟨fun ht ↦ (congrArg Prod.snd ht).symm, fun ht ↦ ht ▸ rfl⟩
  have hT : IsClosed ({True} : Set Prop) := hpre ▸ hc.preimage ι.continuous
  have hmem : ({True} : Set Prop)ᶜ ∈ nhds False := hT.isOpen_compl.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  exact (hmem ▸ Set.mem_univ True : True ∈ ({True} : Set Prop)ᶜ) rfl

end SimplicialSpaceWidening
