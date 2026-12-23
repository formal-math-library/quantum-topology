import Canon.Lemmas.Bordism.Higher.PBordSimplex

/-!
# The multi-simplicial spaces of embedded bordisms

For natural numbers `r`, `n`, `d` this file assembles the simplices of
`Canon.Bordism.Higher.PBordSimplex` into the `d`-uple simplicial space `HigherBord.PBordV r n d`
of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d`, following Calaque and Scheimbauer.

## Main definitions

* `HigherBord.PBordSimplex.spatial f`: the spatial structure map `f^Δ`, the pullback of a family
  of bordisms along the map of extended simplices induced by `f`.
* `HigherBord.PBordSimplex.reindex g`: the simplicial structure map `g^*`, which selects intervals
  and cuts the manifold down to the box spanned by the selected ones.
* `HigherBord.PBordV r n d`: the `d`-uple simplicial space.
-/

open CategoryTheory Opposite

namespace HigherBord

namespace PBordSimplex

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The spatial structure map `f^Δ` induced by a map `f` of vertex sets: the intervals are
restricted along the map `|f|` of extended simplices, and the manifold is replaced by its
preimage under the identity of `ℝ^r × ℝ^d` times `|f|`, so that the fibre over `s` becomes the
fibre over `|f| s`. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k m where
  I i := (σ.I i).spatial f
  M := Total.map f ⁻¹' σ.M
  subset_box x hx := σ.spatial_subset_box f x hx
  isBounded := σ.spatial_isBounded f
  isClosed x hx hbox := σ.spatial_isClosed f x hx hbox
  proper K hK hKc := σ.spatial_proper f K hK hKc
  submersion x hx := σ.spatial_submersion f x hx
  cut_submersive i j x hx h1 h2 := σ.spatial_cut_submersive f i j x hx h1 h2

/-- The simplicial structure map `g^*` induced by monotone maps `g i` of the index sets of the
intervals: in each direction `i` the intervals `I_{g i 0} ≤ ⋯ ≤ I_{g i (k' i)}` are selected, and
the manifold is cut down to its part over the box spanned by the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k' l where
  I i := (σ.I i).reindex (g i)
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i)
  subset_box _ hx := hx.2
  isBounded := σ.simplicial_isBounded _
  isClosed x hx hbox := σ.simplicial_isClosed g x hx hbox
  proper K hK hKc := σ.simplicial_proper g K hK hKc
  submersion x hx := σ.simplicial_submersion _ x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := σ.simplicial_cut_submersive g i j x hx.1 hx.2 h1 h2

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (σ : PBordSimplex r n d k l) : σ.spatial id = σ := by
  refine PBordSimplex.ext (funext fun i => IntSimplex.spatial_id (σ.I i)) ?_
  ext x
  change Total.map id x ∈ σ.M ↔ x ∈ σ.M
  rw [Total.map_id]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : PBordSimplex r n d k l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f := by
  refine PBordSimplex.ext (funext fun i => IntSimplex.spatial_comp f g (σ.I i)) ?_
  ext x
  change Total.map (g ∘ f) x ∈ σ.M ↔ Total.map g (Total.map f x) ∈ σ.M
  rw [Total.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : PBordSimplex r n d k l) : σ.reindex (fun _ => OrderHom.id) = σ := by
  refine PBordSimplex.ext rfl ?_
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, σ.subset_box x h⟩⟩

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (σ : PBordSimplex r n d k l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) := by
  refine PBordSimplex.ext rfl ?_
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩, hbox⟩
    exact ⟨hx, hbox⟩
  · rintro ⟨hx, hbox⟩
    exact ⟨⟨hx, boxFamily_reindex_subset (fun i => (σ.I i).reindex (g i)) h hbox⟩, hbox⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (σ : PBordSimplex r n d k l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  PBordSimplex.ext rfl rfl

end PBordSimplex

/-- The `d`-uple simplicial space of `n`-dimensional bordisms embedded in `V × ℝ^d`, `V = ℝ^r`,
with any number `d` of box directions: the space `PBord_n^{d-n,V}` of Calaque and Scheimbauer;
for `d = n` this is their `n`-fold simplicial space `PBord_n^V`.  Its
level `(k_1, …, k_d)` is the simplicial set whose `l`-simplices are the smooth families over
`|Δ^l|_e` of bordisms with `k_i + 1` intervals in the `i`-th direction.  A map of `Δ` acts on the
parameter by pulling the family back along the induced map of extended simplices, and a map
`g : ∏ [k'_i] → ∏ [k_i]` of `Δ^d` selects the intervals `I_{g_i 0} ≤ ⋯ ≤ I_{g_i k'_i}` in each
direction and keeps the part of the manifold over the box that they span.

See more: calaque-scheimbauer-infinity-n-cobordisms p.46
See more: calaque-scheimbauer-infinity-n-cobordisms p.46 ; calaque-scheimbauer-infinity-n-cobordisms p.38 ; calaque-scheimbauer-infinity-n-cobordisms p.39
Convention: the number d of box directions is the parameter, the source's integer, which it calls l, being d - n; V is ℝ^r with its standard coordinates; the simplices are smooth families over the extended simplices, as for d = n; bounded means that the image of M in V is bounded. -/
def PBordV (r n d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => PBordSimplex r n d (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (PBordSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact PBordSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact PBordSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom (PBordSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (PBordSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact PBordSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (PBordSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

end HigherBord
