import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.CobordismLow.Structured.Proofs.Local.Setting

/-!
# The setting of the proof in dimension one

Symmetric monoidal functors out of the framed bordisms are coherent transformations of diagrams
on the product `Γ × Δᵒᵖ`.  Here are the diagrams shared by the parts of the proof: the continuous
model of the framed bordisms and its part of bordisms without compact pieces.

## Main definitions

* `CobordismLow.DimensionOne.Index`, `Index.mk`: the index category `Γ × Δᵒᵖ` and its objects;
  local maps, corepresentable diagrams and diagonals are those of `CobordismLow.Local` at `1`.
* `CobordismLow.DimensionOne.contBord`, `openBord`: the continuous framed bordisms and those
  without compact pieces.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

/-- The index category `Γ × Δᵒᵖ` of diagrams of symmetric monoidal Segal spaces. -/
abbrev Index : Type := Local.Index 1

/-- The index `(⟨m⟩, [k])`. -/
abbrev Index.mk (m k : ℕ) : Index := Local.Index.mk m fun _ => SimplexCategory.mk k

/-- Diagrams of spaces on `Γ × Δᵒᵖ`. -/
abbrev Diagram : Type 1 := Local.Diagram 1

/-- The continuous framed bordisms in dimension one, as a diagram. -/
noncomputable abbrev contBord : Diagram :=
  Functor.uncurry.obj (Bridge.ofGammaSpace (Canon.PBordFr 1))

/-- Restriction of smooth families to topological simplices, as a map of diagrams. -/
noncomputable def toContBord : Functor.uncurry.obj (PBordFrGamma 1 1) ⟶ contBord :=
  Functor.uncurry.map (framedComparison 1)

/-- The restriction to topological simplices is a weak equivalence at every index. -/
theorem isWeakEquivalence_toContBord_app (d : Index) :
    IsWeakEquivalence (toContBord.app d) :=
  isWeakEquivalence_framedComparison_app 1 d.1 d.2

/-- The member of a family at a parameter. -/
def memberAt {m l : ℕ} {k : Fin 1 → ℕ} (σ : BordismFamily 1 m k l)
    (s : Canon.TopologicalSimplex l) : Set (Canon.Bordism.Ambient 1) :=
  fibre σ.total s

/-- A family has no compact piece when no nonempty compact subset of a member is relatively open
in it; for the members, which are manifolds, this says that no component is compact. -/
def HasNoCompactPiece {m l : ℕ} {k : Fin 1 → ℕ} (σ : BordismFamily 1 m k l) : Prop :=
  ∀ s, ∀ U : Set (Canon.Bordism.Ambient 1), IsOpen U → IsCompact (U ∩ memberAt σ s) →
    U ∩ memberAt σ s = ∅

/-- The members of a reindexed family are relatively open pieces of members of the family. -/
theorem memberAt_reindex_subset {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
    (σ : BordismFamily 1 m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) (s : Canon.TopologicalSimplex a.len) :
    memberAt (σ.reindex φ g f) s ⊆ memberAt σ (Canon.TopologicalSimplex.map f s) :=
  fun e he => (σ.isOpenPullback_reindex φ g f (e, s) he).1

/-- Each point of a member of a reindexed family has a neighbourhood in which the member is that
of the family. -/
theorem eventually_memberAt_reindex {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
    (σ : BordismFamily 1 m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {s : Canon.TopologicalSimplex a.len}
    {e : Canon.Bordism.Ambient 1} (he : e ∈ memberAt (σ.reindex φ g f) s) :
    ∀ᶠ x in nhds e, x ∈ memberAt σ (Canon.TopologicalSimplex.map f s) →
      x ∈ memberAt (σ.reindex φ g f) s :=
  (((continuous_id.prodMk continuous_const).tendsto e).eventually
    (σ.isOpenPullback_reindex φ g f (e, s) he).2).mono fun _ hx => hx.2

/-- A relatively open piece of a member of a reindexed family is one of the member of the
family. -/
theorem exists_isOpen_inter_memberAt_reindex {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
    (σ : BordismFamily 1 m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) (s : Canon.TopologicalSimplex a.len)
    {U : Set (Canon.Bordism.Ambient 1)} (hU : IsOpen U) :
    ∃ V, IsOpen V ∧ V ∩ memberAt σ (Canon.TopologicalSimplex.map f s) =
      U ∩ memberAt (σ.reindex φ g f) s := by
  let M := memberAt σ (Canon.TopologicalSimplex.map f s)
  let M' := memberAt (σ.reindex φ g f) s
  refine ⟨U ∩ interior {x | x ∈ M → x ∈ M'}, hU.inter isOpen_interior,
    Set.Subset.antisymm (fun x hx => ⟨hx.1.1, interior_subset (s := {x | x ∈ M → x ∈ M'}) hx.1.2
      hx.2⟩) fun x hx => ⟨⟨hx.1, ?_⟩, memberAt_reindex_subset σ φ g f s hx.2⟩⟩
  exact mem_interior_iff_mem_nhds.2 (eventually_memberAt_reindex σ φ g f hx.2)

/-- Reindexing creates no compact piece. -/
theorem HasNoCompactPiece.reindex {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
    {σ : BordismFamily 1 m k b.len} (h : HasNoCompactPiece σ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    HasNoCompactPiece (σ.reindex φ g f) := by
  intro s U hU hc
  obtain ⟨V, hV, hVU⟩ := exists_isOpen_inter_memberAt_reindex σ φ g f s hU
  rw [← hVU] at hc ⊢
  exact h _ V hV hc

/-- The simplices of the continuous bordisms without compact pieces. -/
def openPart (d : Index) : (contBord.obj d).Subcomplex where
  obj _ := {σ | HasNoCompactPiece σ.1}
  map _ _ h := h.reindex _ _ _

/-- The maps of the continuous bordisms preserve the absence of compact pieces. -/
theorem map_mem_openPart {d d' : Index} (u : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    {σ : (contBord.obj d).obj L} (h : σ ∈ (openPart d).obj L) :
    (contBord.map u).app L σ ∈ (openPart d').obj L :=
  (h.reindex _ _ _).reindex _ _ _

/-- The continuous framed bordisms without compact pieces, as a diagram. -/
noncomputable def openBord : Diagram :=
  Canon.subdiagram contBord openPart fun {_ _} u {_} _ h ↦ map_mem_openPart u h

/-- The inclusion of the bordisms without compact pieces. -/
noncomputable def openBordι : openBord ⟶ contBord :=
  Canon.subdiagramι contBord openPart fun {_ _} u {_} _ h ↦ map_mem_openPart u h

end CobordismLow.DimensionOne
