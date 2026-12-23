/-
The surface of a stage in the gluing of two nodal surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Nodal

/-!
# Surfaces of a gluing stage without loops

A stage in the gluing of two surfaces is given by the discs that have been contracted, the nodes and
the marked points.  If a stable surface has these nodes and marked points on the remaining
components, no disc of the stage has just the two branches of one node, and the surface is the one
that the stage presents.

## Main results

* `presents_of_embedding`: the criterion.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)
open StableMappingClass.Moduli (image_connectedComponent_eq)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ}

variable (S T) in
/-- The centre of the hole behind a boundary circle of `S` or `T`. -/
abbrev centre : Fin S.holes ⊕ Fin T.holes → S.carrier ⊕ T.carrier :=
  Sum.map S.coords.point T.coords.point

theorem injective_centre : Injective (centre S T) :=
  (injective_point S.coords).sumMap (injective_point T.coords)

/-- **A stable surface with the nodes and marked points of a stage is the one that it presents**, if
it consists of the components that have not been contracted. -/
theorem presents_of_embedding {G : GluingStage S T} {U : BorderedNodalSurface α γ}
    (e : U.carrier → S.carrier ⊕ T.carrier) (σ : Fin S.holes ⊕ Fin T.holes → Fin U.holes)
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (he' : IsOpenEmbedding e)
    (hr : range e = {x | ∀ i ∈ G.contracted, x ∉ connectedComponent (centre S T i)})
    (hc : ∀ i ∉ G.contracted, e (U.coords.point (σ i)) = centre S T i ∧ ∀ ζ,
      e (U.coords.boundaryParam (σ i) ζ) =
        Sum.map (S.coords.boundaryParam · ζ) (T.coords.boundaryParam · ζ) i)
    (hσ : ∀ j, ∃ i ∉ G.contracted, σ i = j) (hsp : ∀ i ∈ G.contracted, G.special i = ∅)
    (hnode : range (fun k => s((U.node k).1, (U.node k).2)) =
      Sym2.map (fun p => (σ p.1, p.2)) '' G.node)
    (hin : ∀ o, U.openIn o = (σ (G.openIn o).1, (G.openIn o).2))
    (hout : ∀ o, U.openOut o = (σ (G.openOut o).1, (G.openOut o).2))
    (hclosed : ∀ c, U.closedOut c = σ (.inr (T.closedOut c)) ∧ U.closedMark c = T.closedMark c)
    (hlabel : ∀ p, p.1 ∉ G.contracted → p ∉ (nodal S T).special p.1 → U.label (σ p.1, p.2) =
      Sum.elim (fun i => S.label (i, p.2)) (fun i => T.label (i, p.2)) p.1) :
    G.Presents U := by
  have hinj : ∀ i ∉ G.contracted, ∀ j ∉ G.contracted, σ i = σ j → i = j := fun i hi j hj h =>
    injective_centre ((hc i hi).1.symm.trans (h ▸ (hc j hj).1))
  have hcl : IsClosed (range e) := isClosed_of_range_eq hr
  have hmem : ∀ p : (Fin S.holes ⊕ Fin T.holes) × Circle, p ∈ G.special p.1 →
      p.1 ∉ G.contracted := fun p hp h => (hsp _ h ▸ hp : p ∈ (∅ : Set _)).elim
  have hloops : G.loops = ∅ := by
    refine eq_empty_of_forall_notMem fun i => ?_
    rintro ⟨⟨h0, h1⟩, q, r, hqr, hs⟩
    have hq : q ∈ G.special i := hs.symm ▸ mem_insert q {r}
    have hi : i ∉ G.contracted := fun h => (hsp i h ▸ hq : q ∈ (∅ : Set _)).elim
    have h2 : (G.special i).ncard ≤ 2 :=
      hs ▸ (ncard_insert_le q {r}).trans_eq (by rw [ncard_singleton])
    obtain ⟨k, hk⟩ : Sym2.map (fun p => (σ p.1, p.2)) s(q, r) ∈
        range fun k => s((U.node k).1, (U.node k).2) := hnode ▸ ⟨_, hqr, rfl⟩
    have hr' : r ∈ G.special i := hs.symm ▸ mem_insert_of_mem q rfl
    have hk1 : (U.node k).1.1 = σ i := by
      rcases Sym2.eq_iff.1 hk with ⟨h, -⟩ | ⟨h, -⟩
      · exact (congrArg Prod.fst h).trans (congrArg σ hq.1)
      · exact (congrArg Prod.fst h).trans (congrArg σ hr'.1)
    have h3 := three_le_ncard_special U (i := σ i) ?_ ?_ k (.inl hk1)
    · refine absurd h3 (not_le.2 (lt_of_le_of_lt ?_ (Nat.lt_succ_of_le h2)))
      have hfin : (G.special i).Finite := hs ▸ (toFinite {q, r})
      refine (ncard_le_ncard (t := (fun p => (σ p.1, p.2)) '' G.special i) ?_
        (hfin.image _)).trans (ncard_image_le hfin)
      rintro p ⟨hp, hp'⟩
      have key : ∀ x : (Fin S.holes ⊕ Fin T.holes) × Circle, x ∈ G.special x.1 →
          p = (σ x.1, x.2) → p ∈ (fun p => (σ p.1, p.2)) '' G.special i := by
        rintro x hx rfl
        obtain rfl := hinj _ (hmem x hx) i hi hp
        exact ⟨x, hx, rfl⟩
      rcases (mem_range_specialPoints U p).1 hp' with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨l, hl⟩
      · exact key _ ⟨rfl, .inl ⟨a, rfl⟩⟩ (hin a)
      · exact key _ ⟨rfl, .inr (.inl ⟨b, rfl⟩)⟩ (hout b)
      · obtain ⟨z, hz, hz'⟩ : s((U.node l).1, (U.node l).2) ∈
            Sym2.map (fun p => (σ p.1, p.2)) '' G.node := hnode ▸ ⟨l, rfl⟩
        have : p ∈ Sym2.map (fun p => (σ p.1, p.2)) z := hz' ▸ Sym2.mem_iff.2 hl
        obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 this
        exact key x ⟨rfl, .inr (.inr ⟨z, hz, hx⟩)⟩ rfl
    · rw [← hasGenus_image he' hcl, (hc i hi).1]
      exact h0
    · intro j hj
      obtain ⟨i', hi', rfl⟩ := hσ j
      rw [← apply_mem_connectedComponent he' hcl, (hc i hi).1, (hc i' hi').1] at hj
      exact congrArg σ (h1 i' hj)
  refine ⟨e, σ, ?_⟩
  intro f point label
  refine ⟨he, he', hr, hc, fun j hj => ?_, ?_, funext hin, funext hout, hclosed,
    fun p h1 _ h2 => hlabel p h1 h2, fun i hi => (hloops ▸ hi : i ∈ (∅ : Set _)).elim⟩
  · obtain ⟨i, hi, rfl⟩ := hσ j
    exact absurd ⟨i, hi, rfl⟩ hj
  · rw [hnode]
    congr 1
    ext z
    exact ⟨fun hz => ⟨hz, fun p _ h => (hloops ▸ h : p.1 ∈ (∅ : Set _)).elim⟩, fun hz => hz.1⟩

end ComplementaryLemmas.GluingStage
