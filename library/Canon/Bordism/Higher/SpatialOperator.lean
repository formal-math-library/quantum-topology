import Canon.Bordism.Higher.PBord

/-!
# The spatial operators on the spaces of embedded bordisms

Each level of the multi-simplicial space of embedded bordisms of Calaque and Scheimbauer is a
space: its `l`-simplices are families of bordisms over the extended simplex `|Δ^l|_e`, and a
map `f : [m] → [l]` of `Δ` acts on them by pulling a family back along the induced map
`|f| : |Δ^m|_e → |Δ^l|_e`.

## Main definitions

* `HigherBord.PBordSimplex.spatialOperator f`: the operator `f^Δ` from `l`-simplices to
  `m`-simplices of a level.
-/

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The spatial operator `f^Δ` induced by a weakly order-preserving map `f : [m] → [l]` on the
simplices of a level of the space of embedded bordisms. It takes an `l`-simplex `(M, I)` to the
`m`-simplex whose intervals are those of `I` reparametrised along the induced map
`|f| : |Δ^m|_e → |Δ^l|_e`, namely `I^i_j(|f|(s))` at `s`, and whose family of manifolds is the
pullback of `M → |Δ^l|_e` along `|f|`: its fibre over `s` is the fibre `M_{|f|(s)}` of `M`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.38
See more: calaque-scheimbauer-infinity-n-cobordisms p.38
Convention: stated for the d-uple simplicial space of n-dimensional bordisms embedded in the product of a vector space and d box directions; the source has d = n. -/
def PBordSimplex.spatialOperator (f : Fin (m + 1) →o Fin (l + 1)) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k m where
  I i :=
    { a := fun j s => (σ.I i).a j (ExtSimplex.map f s)
      b := fun j s => (σ.I i).b j (ExtSimplex.map f s)
      smooth_a := fun j => ((σ.I i).smooth_a j).comp_map f
      smooth_b := fun j => ((σ.I i).smooth_b j).comp_map f
      lt := fun j s => (σ.I i).lt j (ExtSimplex.map f s)
      a_mono := fun j j' h s => (σ.I i).a_mono j j' h (ExtSimplex.map f s)
      b_mono := fun j j' h s => (σ.I i).b_mono j j' h (ExtSimplex.map f s) }
  M := {x | (x.1, x.2.1, ExtSimplex.map f x.2.2) ∈ σ.M}
  subset_box x hx := σ.spatial_subset_box f x hx
  isBounded := σ.spatial_isBounded f
  isClosed x hx hbox := σ.spatial_isClosed f x hx hbox
  proper K hK hKc := σ.spatial_proper f K hK hKc
  submersion x hx := σ.spatial_submersion f x hx
  cut_submersive i j x hx h1 h2 := σ.spatial_cut_submersive f i j x hx h1 h2

end HigherBord
