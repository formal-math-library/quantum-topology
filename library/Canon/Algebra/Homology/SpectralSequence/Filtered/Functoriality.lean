import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic

open CategoryTheory

universe u

noncomputable section

namespace ChainComplex

variable {R : Type u} [Ring R]

namespace Filtration

variable {A B C : ChainComplex (ModuleCat.{u} R) ℤ}

/-- A map of filtered chain complexes `(A, F) → (B, G)`: a chain map `A ⟶ B` sending each
`F_pA` into `G_pB`. This
filtration-preserving chain map is the standard notion of morphism.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §4 (morphism of filtered complexes);
Rognes, Spectral Sequences, Corollary 3.1.7.
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
@[ext]
structure Hom (F : A.Filtration) (G : B.Filtration) where
  /-- The underlying chain map `A ⟶ B`. -/
  toHom : A ⟶ B
  /-- The chain map carries `(F_pA)_n` into `(G_pB)_n`. -/
  map_piece : ∀ p n, ∀ x ∈ F.piece p n, (toHom.f n).hom x ∈ G.piece p n

namespace Hom

variable {F : A.Filtration} {G : B.Filtration} {H : C.Filtration}

/-- The identity map of a filtered chain complex.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §4 (morphism of filtered complexes).
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
def id (F : A.Filtration) : Hom F F where
  toHom := 𝟙 A
  map_piece _ _ _ hx := hx

/-- The composite of two maps of filtered chain complexes.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §4 (morphism of filtered complexes).
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
def comp (φ : Hom F G) (ψ : Hom G H) : Hom F H where
  toHom := φ.toHom ≫ ψ.toHom
  map_piece p n x hx := ψ.map_piece p n _ (φ.map_piece p n x hx)

/-- The zero map of filtered chain complexes: the zero chain map sends every `F_pA` to
`0 ∈ G_pB`. -/
instance : Zero (Hom F G) :=
  ⟨{ toHom := 0, map_piece := fun _ _ _ _ => by simp }⟩

variable (φ : Hom F G)

/-- The restriction `F_pA ⟶ G_pB` of a map of filtered chain complexes.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §4 (morphism of filtered complexes).
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
def subcomplexMap (p : ℤ) : F.subcomplex p ⟶ G.subcomplex p where
  f n := ModuleCat.ofHom ((φ.toHom.f n).hom.restrict (φ.map_piece p n))
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => ModuleCat.Hom.hom f x.1) (φ.toHom.comm i j)))

/-- The induced map `E⁰_pA ⟶ E⁰_pB` of associated graded complexes.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §4 (morphism of filtered complexes).
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
def grMap (p : ℤ) : F.gr p ⟶ G.gr p where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _ ((φ.subcomplexMap p).f n).hom
    fun x hx => φ.map_piece (p - 1) n x.1 hx)
  comm' i j _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg Submodule.Quotient.mk (Subtype.ext
      (congrArg (fun f => ModuleCat.Hom.hom f x.1) (φ.toHom.comm i j)))))

end Hom

end Filtration

end ChainComplex
