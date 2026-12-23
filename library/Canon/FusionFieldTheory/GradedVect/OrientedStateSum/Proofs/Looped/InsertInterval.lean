/-
Bordisms with more intervals than they need.
-/
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Adding intervals where a bordism is already cut

A tuple of bordisms cut by intervals is also one cut by more intervals spanning the same boxes,
if at the points in the new intervals the old ones cut it or its tangent vectors map onto the
later coordinates: the graphs do not change, and leaving out the new intervals gives the tuple
back.  In particular an interval may be added wherever the
tuple has no point, so a disjoint union of bordisms on the two sides of an empty slice is
composable there.

## Main results

* `FusionFieldTheory.exists_reindex_eq`: the tuple with the intervals added.
-/

open Bundle HigherBord

namespace FusionFieldTheory

variable {n d l m : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Intervals added to a tuple.** Intervals which select to those of a tuple, span the same
boxes and contain a coordinate of a point of the tuple only where an interval of the tuple does,
or where the tangent vectors of the tuple map onto the coordinates from that direction on, make
the graphs of the tuple a tuple that selects to it. -/
theorem exists_reindex_eq (p : StableStrTuple F E n d m k' l)
    (I : ∀ i : Fin d, IntSimplex (k i) l) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (hI : (fun i => (I i).reindex (g i)) = p.1.1) (hbox : boxFamily I = boxFamily p.1.1)
    (hcut : ∀ β i j, ∀ x ∈ GraphInf.support F E (p.1.2 β),
      (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
        (∃ j', (p.1.1 i).a j' x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (p.1.1 i).b j' x.2.2) ∨
          ∀ v : Fin d → ℝ, ∃ z ∈ p.1.2 β, z.1.1 = x ∧ ∀ i', i ≤ i' → z.1.2.2 i' = v i') :
    ∃ t : StableStrTuple F E n d m k l, t.1 = (I, p.1.2) ∧ t.reindex g = p := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  have hσ : ∀ β, ∃ τ : StrSimplex F E r n d k l, τ.I = I ∧ τ.graphInf = p.1.2 β := by
    intro β
    obtain ⟨σ, hσI, hσG⟩ := h β
    refine ⟨{
      I := I
      M := σ.M
      subset_box := fun x hx => hbox ▸ hσI ▸ σ.subset_box x hx
      isBounded := σ.isBounded
      isClosed := fun x hx hb => σ.isClosed x hx (hσI.symm ▸ hbox ▸ hb)
      proper := fun K hK => σ.proper K (hσI.symm ▸ hbox ▸ hK)
      submersion := σ.submersion
      cut_submersive := fun i j x hx ha hb => ?_
      base := σ.base
      continuous_base := σ.continuous_base
      triv := σ.triv
      isHomeomorph_triv := σ.isHomeomorph_triv }, rfl, hσG⟩
    obtain ⟨j', hj'⟩ | hv := hcut β i j x.toInf
      (by rw [← hσG, GraphInf.support, σ.image_graphInf]; exact Set.mem_image_of_mem _ hx) ha hb
    · exact σ.cut_submersive i j' x hx (hσI ▸ hj'.1) (hσI ▸ hj'.2)
    obtain ⟨-, c, G, hc, hG, hmaps, hsur⟩ := σ.submersion x hx
    refine ⟨⟨x, hx, rfl⟩, c, G, hc, hG, fun e he => ⟨trivial, hmaps e he⟩, fun w hw => ?_⟩
    obtain ⟨e, he, hes⟩ := hsur w.2 hw.2
    obtain ⟨z, hz, hzx, hzv⟩ :=
      hv fun i' => if h : i ≤ i' then w.1 ⟨i', h⟩ - e.2.1 i' else 0
    obtain ⟨⟨⟨y, u⟩, hu⟩, rfl⟩ := hσG ▸ hz
    obtain rfl : y = x := Total.toInf_injective hzx
    have hu' : fderiv ℝ G _ (u.1, u.2, 0) = 0 :=
      LinearMap.mem_ker.1 (tangentSpace_le_ker hG hu.2)
    refine ⟨e + (u.1, u.2, 0), by rw [map_add, he, hu', add_zero], ?_⟩
    refine Prod.ext (funext fun i' => ?_) ?_
    · have h := hzv i'.1 i'.2
      rw [dif_pos i'.2] at h
      change e.2.1 i'.1 + u.2 i'.1 = w.1 i'
      rw [show u.2 i'.1 = w.1 i' - e.2.1 i'.1 from h]
      ring
    · change e.2.2 + 0 = w.2
      rw [add_zero]
      exact hes
  refine ⟨⟨(I, p.1.2), ⟨r, hσ⟩, hdisj⟩, rfl,
    Subtype.ext (Prod.ext hI (funext fun β => ?_))⟩
  refine Set.inter_eq_left.2 fun z hz => ?_
  obtain ⟨σ, hσI, hσG⟩ := h β
  obtain ⟨q, rfl⟩ := hσG ▸ hz
  show _ ∈ boxFamily fun i => (I i).reindex (g i)
  rw [hI, ← hσI]
  exact σ.subset_box q.1.1 q.2.1

end FusionFieldTheory
