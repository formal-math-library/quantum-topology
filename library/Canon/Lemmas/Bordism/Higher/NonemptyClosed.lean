import Canon.Lemmas.Bordism.Higher.NonemptyTheory

/-!
# The field theory that records whether a closed manifold is empty, without structure

With no direction, the `Γ`-object of embedded bordisms of dimension `n` is the space of closed
manifolds of dimension `n` under disjoint union.  An idempotent element `c` of a commutative
monoid `M` gives a map of `Γ`-objects from it to `M`, regarded as a symmetric monoidal higher
category with only identity morphisms: a manifold goes to `c` when it is not empty and to `0`
when it is empty.  A family of closed manifolds over the extended simplex that is not empty has
a point over every parameter, so the rule is compatible with the spatial structure maps, and
`c + c = c` makes it compatible with disjoint unions.  This is the version without structure of
`HigherBord.PBordStrGamma.nonemptyTrans`.

## Main definitions and results

* `HigherBord.StablePBordTuple.exists_mem_of_nonempty`: a non-empty entry of a simplex of tuples
  of closed manifolds has a point over every parameter.
* `HigherBord.PBordGamma.nonemptyTrans n c hc`: the map of `Γ`-objects.
-/

open CategoryTheory Simplicial Opposite

namespace HigherBord

open HigherCat

variable {n m m' l l' r : ℕ} {k k' : Fin 0 → ℕ} {M : Type} [AddCommMonoid M]

/-- A family of closed manifolds over the extended simplex that is not empty has a point over
every parameter: the parameters with a point form an open and closed subset of the extended
simplex, which is connected. -/
theorem PBordSimplex.exists_mem_of_nonempty (σ : PBordSimplex r n 0 k l) (h : σ.M.Nonempty)
    (s : ExtSimplex l) : ∃ x ∈ σ.M, x.2.2 = s := by
  have := ExtSimplex.preconnectedSpace l
  have hclopen : IsClopen {s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'} := by
    refine ⟨?_, σ.isOpen_setOf_exists_mem⟩
    have h1 := σ.isClosed_setOf_exists_mem_inter isClosed_univ
    simpa using h1
  obtain ⟨x₀, hx₀⟩ := h
  have hne : ({s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'}).Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hs : s ∈ {s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'} := by
    rw [hclopen.eq_univ hne]
    exact Set.mem_univ s
  exact hs

/-- A non-empty entry of a simplex of tuples of closed manifolds has a point over every
parameter. -/
theorem StablePBordTuple.exists_mem_of_nonempty (p : StablePBordTuple n 0 m k l) (β : Fin m)
    (h : (p.1.2 β).Nonempty) (s : ExtSimplex l) : ∃ z ∈ p.1.2 β, z.2.2 = s := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hM⟩ := hr β
  rw [← hM] at h ⊢
  obtain ⟨x, hx, hxs⟩ := σ.exists_mem_of_nonempty h.of_image s
  exact ⟨x.toInf, ⟨x, hx, rfl⟩, hxs⟩

/-- The preimage of a subset of `ℝ^∞ × ℝ^d × |Δ^l|_e` with a point over every parameter, under
the map induced by a map of vertex sets, is not empty. -/
theorem TotalInf.nonempty_preimage_map {d : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {G : Set (TotalInf d l)} (h : ∀ s : ExtSimplex l, ∃ z ∈ G, z.2.2 = s) :
    (TotalInf.map f ⁻¹' G).Nonempty := by
  obtain ⟨z, hz, hzs⟩ := h (ExtSimplex.map f (ExtSimplex.vertex 0))
  refine ⟨(z.1, z.2.1, ExtSimplex.vertex 0), ?_⟩
  have e : TotalInf.map f (z.1, z.2.1, ExtSimplex.vertex 0) = z :=
    Prod.ext rfl (Prod.ext rfl hzs.symm)
  exact e ▸ hz

/-- The spatial structure maps of the closed manifolds keep the entries that are not empty. -/
theorem StablePBordTuple.nonemptyTuple_spatial (c : M) (f : Fin (l' + 1) → Fin (l + 1))
    (p : StablePBordTuple n 0 m k l) :
    nonemptyTuple c (p.spatial f).1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun β =>
    ⟨fun ⟨z, hz⟩ => ⟨TotalInf.map f z, hz⟩,
      fun h => TotalInf.nonempty_preimage_map f (p.exists_mem_of_nonempty β h)⟩

/-- With no box direction the simplicial structure maps keep every entry. -/
theorem StablePBordTuple.nonemptyTuple_reindex (c : M)
    (g : ∀ i : Fin 0, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordTuple n 0 m k l) :
    nonemptyTuple c (p.reindex g).1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun _ =>
    ⟨fun ⟨z, hz⟩ => ⟨z, hz.1⟩, fun ⟨z, hz⟩ => ⟨z, hz, fun i => i.elim0⟩⟩

/-- The map of `Γ`-objects from the closed manifolds of dimension `n`, the embedded bordisms
with no direction, to a commutative monoid `M` given by an idempotent element `c`: an entry of
a tuple goes to `c` when it is not empty and to `0` when it is empty. -/
noncomputable def PBordGamma.nonemptyTrans (n : ℕ) (c : M) (hc : c + c = c) :
    PBordGamma n 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StablePBordTuple n 0 m (fun i => (K.unop i).len)
            L.unop.len => nonemptyTuple c p.1.2
          naturality := fun L L' f => by
            ext p
            exact StablePBordTuple.nonemptyTuple_spatial c f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p
        exact StablePBordTuple.nonemptyTuple_reindex c (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p
    exact (gammaPush_nonemptyTuple hc f.hom.toFun p.1.2).symm

end HigherBord
