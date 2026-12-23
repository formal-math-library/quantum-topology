import Canon.Bordism.Higher.Structured

/-!
# Changing the tangential structure of bordisms along maps of bundles

A continuous family, parametrised by the extended simplex, of maps of vector bundles that are
linear isomorphisms on the fibres turns a bordism with an `(X, E)`-structure into a bordism with
an `(X', E')`-structure: the isomorphism onto the pullback of `E` is followed by the maps of the
family.  Maps of bundles, the rotation of framings by a family of orthogonal matrices, and the
passage from framings to structures along a family of frames are all of this kind.

## Main definitions

* `HigherBord.IsFibrewiseIso Φ`: `Φ` is a continuous family of maps of bundles that are linear
  isomorphisms on the fibres.
* `HigherBord.StrSimplex.postcomp`: the structured simplex obtained by following the structure
  with such a family.
* `HigherBord.StableStrTuple.postcomp Φ hΦ`: the same for tuples of disjoint structured bordisms
  embedded in `ℝ^∞ × ℝ^d`; it commutes with all the structure maps.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

variable {r n d l m m' : ℕ} {k k' : Fin d → ℕ}
variable {X X' X'' : Type} {F F' F'' : Type} {E : X → Type} {E' : X' → Type} {E'' : X'' → Type}

/-- The map of graph spaces given by a map `Φ` of total spaces that depends on a parameter in
the extended simplex: the point of the total space is moved by `Φ` at the simplex coordinate of
the point of `ℝ^∞ × ℝ^d × |Δ^l|_e`. -/
def GraphInf.post (Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E') (z : GraphInf F E d l) :
    GraphInf F' E' d l :=
  (z.1, Φ (z.1.1.2.2, z.2))

variable [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, AddCommGroup (E'' x)] [∀ x, Module ℝ (E'' x)] [TopologicalSpace (TotalSpace F'' E'')]

/-- `Φ` is a continuous family, parametrised by the space `S`, of maps of bundles from `E` to
`E'` that are linear isomorphisms on every fibre: `Φ` is continuous and, for every parameter `s`,
it carries the fibre of `E` over a point `x` by a linear isomorphism onto the fibre of `E'` over
a point `ψ s x`, where `ψ` is a continuous family of maps of the base spaces. -/
def IsFibrewiseIso {S : Type} [TopologicalSpace S] (Φ : S × TotalSpace F E → TotalSpace F' E') :
    Prop :=
  Continuous Φ ∧ ∃ (ψ : S → X → X') (Ψ : ∀ s x, E x ≃ₗ[ℝ] E' (ψ s x)),
    (Continuous fun p : S × X => ψ p.1 p.2) ∧
    ∀ p : S × TotalSpace F E, Φ p = TotalSpace.mk' F' (ψ p.1 p.2.proj) (Ψ p.1 p.2.proj p.2.snd)

/-- The identity of a bundle, constant in the parameter, is a family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_snd {S : Type} [TopologicalSpace S] :
    IsFibrewiseIso (fun p : S × TotalSpace F E => p.2) :=
  ⟨continuous_snd, fun _ x => x, fun _ x => LinearEquiv.refl ℝ (E x), continuous_snd,
    fun _ => rfl⟩

/-- Families of fibrewise linear isomorphisms over the same parameter space compose. -/
theorem IsFibrewiseIso.comp {S : Type} [TopologicalSpace S]
    {Φ : S × TotalSpace F E → TotalSpace F' E'} {Φ' : S × TotalSpace F' E' → TotalSpace F'' E''}
    (hΦ : IsFibrewiseIso Φ) (hΦ' : IsFibrewiseIso Φ') :
    IsFibrewiseIso (fun p : S × TotalSpace F E => Φ' (p.1, Φ p)) := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  obtain ⟨hc', ψ', Ψ', hψ', h'⟩ := hΦ'
  refine ⟨hc'.comp (continuous_fst.prodMk hc), fun s x => ψ' s (ψ s x),
    fun s x => (Ψ s x).trans (Ψ' s (ψ s x)), hψ'.comp (continuous_fst.prodMk hψ), fun p => ?_⟩
  change Φ' (p.1, Φ p) = _
  rw [h', h]
  rfl

/-- A family of fibrewise linear isomorphisms can be reparametrised along a continuous map. -/
theorem IsFibrewiseIso.comp_left {S S' : Type} [TopologicalSpace S] [TopologicalSpace S']
    {Φ : S × TotalSpace F E → TotalSpace F' E'} (hΦ : IsFibrewiseIso Φ) {f : S' → S}
    (hf : Continuous f) : IsFibrewiseIso (fun p : S' × TotalSpace F E => Φ (f p.1, p.2)) := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  exact ⟨hc.comp ((hf.comp continuous_fst).prodMk continuous_snd), fun s x => ψ (f s) x,
    fun s x => Ψ (f s) x, hψ.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    fun p => h (f p.1, p.2)⟩

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [∀ x, TopologicalSpace (E'' x)] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']

/-- The structured simplex obtained from a structured simplex by following its structure with a
family, parametrised by the extended simplex, of maps of bundles that are linear isomorphisms on
the fibres: the family is given by the continuous family of maps `ψ s` of base spaces and the
linear isomorphisms `Ψ s x` of fibres, and at a point of the manifold over the parameter `s` the
new structure is the old one followed by `Ψ s`. -/
noncomputable def StrSimplex.postcomp (ψ : ExtSimplex l → X → X')
    (Ψ : ∀ (s : ExtSimplex l) (x : X), E x ≃ₗ[ℝ] E' (ψ s x))
    (hψ : Continuous fun p : ExtSimplex l × X => ψ p.1 p.2)
    (hΨ : Continuous fun p : ExtSimplex l × TotalSpace F E =>
      TotalSpace.mk' F' (ψ p.1 p.2.proj) (Ψ p.1 p.2.proj p.2.snd))
    (σ : StrSimplex F E r n d k l) : StrSimplex F' E' r n d k l :=
  StrSimplex.ofContinuous σ.toPBordSimplex (fun x => ψ x.1.2.2 (σ.base x))
    (hψ.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        σ.continuous_base))
    (fun x => (σ.triv x).trans (Ψ x.1.2.2 (σ.base x)))
    (hΨ.comp ((continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk σ.continuous_triv))

/-- Following the structure of a structured simplex with a family of fibrewise linear
isomorphisms gives a structured simplex with the same intervals and the same manifold, whose
graph is the image of the graph. -/
theorem StrSimplex.exists_postcomp {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (σ : StrSimplex F E r n d k l) :
    ∃ τ : StrSimplex F' E' r n d k l, τ.I = σ.I ∧ τ.M = σ.M ∧
      τ.graphInf = GraphInf.post Φ '' σ.graphInf := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  have hΨ : Continuous fun p : ExtSimplex l × TotalSpace F E =>
      TotalSpace.mk' F' (ψ p.1 p.2.proj) (Ψ p.1 p.2.proj p.2.snd) := by
    have : (fun p : ExtSimplex l × TotalSpace F E =>
        TotalSpace.mk' F' (ψ p.1 p.2.proj) (Ψ p.1 p.2.proj p.2.snd)) = Φ := funext fun p => (h p).symm
    rw [this]
    exact hc
  refine ⟨σ.postcomp ψ Ψ hψ hΨ, rfl, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q), ⟨q, rfl⟩, ?_⟩
    refine Prod.ext rfl ?_
    exact h (q.1.1.2.2, σ.total q)
  · rintro ⟨z', ⟨q, rfl⟩, rfl⟩
    refine ⟨q, Prod.ext rfl ?_⟩
    exact (h (q.1.1.2.2, σ.total q)).symm

section Support

omit [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, AddCommGroup (E'' x)] [∀ x, Module ℝ (E'' x)] [TopologicalSpace (TotalSpace F'' E'')]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [∀ x, TopologicalSpace (E'' x)] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']

/-- Moving the points of the total space does not change the set of points of
`ℝ^∞ × ℝ^d × |Δ^l|_e` under a subset of the graph space. -/
theorem GraphInf.support_image_post (Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E')
    (G : Set (GraphInf F E d l)) :
    GraphInf.support F' E' (GraphInf.post Φ '' G) = GraphInf.support F E G := by
  unfold GraphInf.support
  rw [Set.image_image]
  rfl

end Support

namespace StableStrTuple

/-- The tuple of disjoint structured bordisms obtained by following the structure of every entry
with a family `Φ` of fibrewise linear isomorphisms: the intervals are kept and every graph is
replaced by its image. -/
def postcomp (Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E') (hΦ : IsFibrewiseIso Φ)
    (p : StableStrTuple F E n d m k l) : StableStrTuple F' E' n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.post Φ '' p.1.2 β), by
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
    · obtain ⟨σ, hI, hG⟩ := h β
      obtain ⟨τ, hτI, -, hτG⟩ := σ.exists_postcomp hΦ
      refine ⟨τ, hτI.trans hI, ?_⟩
      change τ.graphInf = GraphInf.post Φ '' p.1.2 β
      rw [hτG, hG]
    · change Disjoint (GraphInf.support F' E' (GraphInf.post Φ '' p.1.2 β))
        (GraphInf.support F' E' (GraphInf.post Φ '' p.1.2 β'))
      rw [GraphInf.support_image_post, GraphInf.support_image_post]
      exact hdisj hββ'⟩

/-- Following the structures with the identity family changes nothing. -/
theorem postcomp_snd (p : StableStrTuple F E n d m k l) :
    p.postcomp (fun q => q.2) isFibrewiseIso_snd = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  change GraphInf.post (fun q => q.2) '' p.1.2 β = p.1.2 β
  have : (GraphInf.post (fun q : ExtSimplex l × TotalSpace F E => q.2) :
      GraphInf F E d l → GraphInf F E d l) = id := funext fun z => rfl
  rw [this, Set.image_id]

/-- Following the structures with two families in turn is following them with the composite
family. -/
theorem postcomp_postcomp {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    {Φ' : ExtSimplex l × TotalSpace F' E' → TotalSpace F'' E''} (hΦ : IsFibrewiseIso Φ)
    (hΦ' : IsFibrewiseIso Φ') (p : StableStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).postcomp Φ' hΦ' = p.postcomp (fun q => Φ' (q.1, Φ q)) (hΦ.comp hΦ') := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  change GraphInf.post Φ' '' (GraphInf.post Φ '' p.1.2 β) =
    GraphInf.post (fun q => Φ' (q.1, Φ q)) '' p.1.2 β
  rw [Set.image_image]
  rfl

/-- Changing the structures commutes with the spatial structure maps, the family being
reparametrised along the map of extended simplices. -/
theorem postcomp_spatial {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (f : Fin (m' + 1) → Fin (l + 1)) (p : StableStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).spatial f =
      (p.spatial f).postcomp (fun q => Φ (ExtSimplex.map f q.1, q.2))
        (hΦ.comp_left (ExtSimplex.continuous_map f)) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  constructor
  · rintro ⟨z₀, hz₀, hz⟩
    refine ⟨((z.1.1, z.1.2), z₀.2), ?_, ?_⟩
    · have : GraphInf.map f ((z.1.1, z.1.2), z₀.2) = z₀ := by
        have h1 : z₀.1 = (GraphInf.map f z).1 := congrArg Prod.fst hz
        exact Prod.ext h1.symm rfl
      exact this ▸ hz₀
    · have h2 : Φ (z₀.1.1.2.2, z₀.2) = z.2 := congrArg Prod.snd hz
      have h1 : z₀.1.1.2.2 = ExtSimplex.map f z.1.1.2.2 :=
        congrArg (fun y : GraphInf F' E' d l => y.1.1.2.2) hz
      refine Prod.ext rfl ?_
      change Φ (ExtSimplex.map f z.1.1.2.2, z₀.2) = z.2
      rw [← h1, h2]
  · rintro ⟨z₁, hz₁, rfl⟩
    exact ⟨GraphInf.map f z₁, hz₁, rfl⟩

/-- Changing the structures commutes with the simplicial structure maps. -/
theorem postcomp_reindex {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).reindex g = (p.reindex g).postcomp Φ hΦ := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  constructor
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hbox⟩
    exact ⟨z₀, ⟨hz₀, hbox⟩, rfl⟩
  · rintro ⟨z₀, ⟨hz₀, hbox⟩, rfl⟩
    exact ⟨⟨z₀, hz₀, rfl⟩, hbox⟩

/-- Changing the structures commutes with the action of pointed maps. -/
theorem postcomp_gamma {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).gamma f = (p.gamma f).postcomp Φ hΦ := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  change (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), GraphInf.post Φ '' p.1.2 β) =
    GraphInf.post Φ '' ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β
  rw [Set.image_iUnion₂]

/-- Changing the structures does not change the underlying bordisms. -/
theorem forget_postcomp {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (p : StableStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).forget = p.forget := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  exact GraphInf.support_image_post Φ (p.1.2 β)

/-- The result of changing the structures depends on the family only as a map. -/
theorem postcomp_congr {Φ Φ' : ExtSimplex l × TotalSpace F E → TotalSpace F' E'} (h : Φ = Φ')
    (hΦ : IsFibrewiseIso Φ) (hΦ' : IsFibrewiseIso Φ') (p : StableStrTuple F E n d m k l) :
    p.postcomp Φ hΦ = p.postcomp Φ' hΦ' := by
  subst h
  rfl

end StableStrTuple

end HigherBord
