import Canon.AlgebraicTopology.HQFT.Basic

open scoped Manifold ContDiff
open Set

universe u v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

section HomotopyClass

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M} {T : Set N}

variable (X x M S) in
/-- A map of pairs `(M, S) → (X, x)`: a continuous map sending every point of `S` to `x`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap : Type _ := {g : C(M, X) // ∀ p ∈ S, g p = x}

variable (X x M S) in
/-- Homotopy rel `S` as a setoid on maps of pairs.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.setoid : Setoid (BasedMap X x M S) :=
  ⟨fun g g' => g.1.HomotopicRel g'.1 S, fun g => .refl g.1, (·.symm), (·.trans ·)⟩

variable (X x M S) in
/-- `Map(M, X)`: classes of maps of pairs `(M, S) → (X, x)` up to homotopy rel `S`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.HomotopyClass : Type _ := Quotient (BasedMap.setoid X x M S)

/-- The class `[g] ∈ Map(M, X)` of a map of pairs.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.HomotopyClass.mk (g : BasedMap X x M S) : HomotopyClass X x M S := Quotient.mk _ g

/-- The representatives `g ∈ G` of a class.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.HomotopyClass.Rep (G : HomotopyClass X x M S) : Type _ :=
  {g : BasedMap X x M S // HomotopyClass.mk g = G}

/-- Precomposition `g ↦ g ∘ f` with a map of pairs `f : (M, S) → (N, T)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.comap (f : C(M, N)) (hf : MapsTo f S T) (g : BasedMap X x N T) : BasedMap X x M S :=
  ⟨g.1.comp f, fun p hp => g.2 (f p) (hf hp)⟩

/-- Precomposition `G ↦ G ∘ f` of classes, e.g. the restriction of a class to a submanifold.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.HomotopyClass.comap (f : C(M, N)) (hf : MapsTo f S T) :
    HomotopyClass X x N T → HomotopyClass X x M S :=
  Quotient.map (BasedMap.comap f hf) fun g g' (h : g.1.HomotopicRel g'.1 T) =>
    h.map fun F => ⟨F.toHomotopy.compContinuousMap f, fun t _ hp => F.eq_fst t (hf hp)⟩

/-- The representative `g ∘ f ∈ G ∘ f` of a representative `g ∈ G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def BasedMap.HomotopyClass.Rep.comap {G : HomotopyClass X x N T} (f : C(M, N))
    (hf : MapsTo f S T) (g : G.Rep) : (G.comap f hf).Rep :=
  ⟨g.1.comap f hf, congrArg (HomotopyClass.comap f hf) g.2⟩

@[simp] lemma BasedMap.HomotopyClass.comap_mk (f : C(M, N)) (hf : MapsTo f S T)
    (g : BasedMap X x N T) :
    HomotopyClass.comap f hf (HomotopyClass.mk g) = HomotopyClass.mk (g.comap f hf) := rfl

end HomotopyClass

variable (X x n) in
/-- A homotopy X-manifold `(M, G)`: a pointed closed oriented `n`-manifold with a homotopy class
`G ∈ Map(M, X)` rel base points of maps sending every base point to `x`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
structure HomotopyXManifold extends PointedClosedManifold.{u} n where
  /-- The class `G` of characteristic maps. -/
  charClass : BasedMap.HomotopyClass X x M basepoints

/-- The homotopy X-manifold `(M, [g])` of an X-manifold `(M, g)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def XManifold.toHomotopy (M : XManifold.{u} X x n) : HomotopyXManifold.{u} X x n :=
  { M with charClass := BasedMap.HomotopyClass.mk ⟨M.charMap, M.charMap_basepoint⟩ }

namespace HomotopyXManifold

/-- The X-manifold `(M, g)` of a representative `g ∈ G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-manifold. -/
def rep (M : HomotopyXManifold.{u} X x n) (g : M.charClass.Rep) : XManifold.{u} X x n :=
  { M with charMap := g.1.1, charMap_basepoint := g.1.2 }

/-- An X-homeomorphism `f : (M, G) → (N, G')`: an orientation preserving diffeomorphism carrying
the base points onto the base points, with `G = G' ∘ f` as classes rel base points.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-x-homeomorphism-of-homotopy-x-manifolds. -/
structure XHomeomorph (M N : HomotopyXManifold.{u} X x n) where
  /-- The underlying diffeomorphism. -/
  toDiffeomorph : M.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N.M
  isPreserving : M.orientation.IsPreserving N.orientation toDiffeomorph
  image_basepoints : toDiffeomorph '' M.basepoints = N.basepoints
  charClass_comp : N.charClass.comap ⟨toDiffeomorph, toDiffeomorph.continuous⟩
    ((mapsTo_image _ _).mono_right image_basepoints.subset) = M.charClass

/-- `W` is a cylinder `(M × [0, 1], F)` from `(M, g)` to `(M, g')`: a diffeomorphism
`M × [0, 1] ≃ W` matching `M × 0`, `M × 1` with the bases via X-homeomorphisms from `(M, g)`,
`(M, g')`, whose characteristic map `F` is `x` on every base point segment `p × [0, 1]`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-state-module-a-m-g-of-a-homotopy-x-manifold. -/
structure Cylinder (M : HomotopyXManifold.{u} X x n) (g g' : M.charClass.Rep)
    (W : XCobordism.{u} X x n) where
  /-- The product structure. -/
  toDiffeomorph :
    (M.M × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ W.W
  /-- The identification of `(M, g)` with the incoming base. -/
  base₀ : (M.rep g).XHomeomorph W.xBase₀
  /-- The identification of `(M, g')` with the outgoing base. -/
  base₁ : (M.rep g').XHomeomorph W.xBase₁
  zero : ∀ m,
    toDiffeomorph (m, ⟨0, le_rfl, zero_le_one⟩) = W.incl₀ (base₀.toDiffeomorph m)
  one : ∀ m, toDiffeomorph (m, ⟨1, zero_le_one, le_rfl⟩) = W.incl₁ (base₁.toDiffeomorph m)
  charMap_basepoint : ∀ p ∈ M.basepoints, ∀ t, W.charMap (toDiffeomorph (p, t)) = x

end HomotopyXManifold

namespace Data

variable {K : Type w} [CommRing K]

/-- The state module `A(M, G)`: the families `(a_g)_{g ∈ G}`, `a_g ∈ A(M, g)`, with
`τF a_g = a_{g'}` for every cylinder `(M × [0, 1], F)` from `(M, g)` to `(M, g')`; i.e. the
`A(M, g)` identified along all `τF`. A submodule of `∏_{g ∈ G} A(M, g)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-state-module-a-m-g-of-a-homotopy-x-manifold. -/
def stateModule (D : Data.{u} X x n K) (M : HomotopyXManifold.{u} X x n) :
    Submodule K (∀ g : M.charClass.Rep, D.space (M.rep g)) :=
  ⨅ (g : M.charClass.Rep) (g' : M.charClass.Rep) (W : XCobordism.{u} X x n)
    (C : M.Cylinder g g' W), LinearMap.eqLocus
      ((D.act C.base₁).symm.toLinearMap ∘ₗ D.τ W ∘ₗ (D.act C.base₀).toLinearMap ∘ₗ
        .proj g)
      (.proj g')

/-- The canonical map `A(M, G) → A(M, g)` for a representative `g ∈ G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-state-module-a-m-g-of-a-homotopy-x-manifold. -/
def stateProj (D : Data.{u} X x n K) (M : HomotopyXManifold.{u} X x n) (g : M.charClass.Rep) :
    D.stateModule M →ₗ[K] D.space (M.rep g) :=
  .proj g ∘ₗ (D.stateModule M).subtype

end Data

variable (X x n) in
/-- A homotopy X-cobordism `(W, M₀, M₁, G)`: a cobordism with a class `G ∈ Map(W, X)` of maps
sending the base points of `∂W` to `x`, up to homotopies constant on those base points.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-cobordism. -/
structure HomotopyXCobordism extends Cobordism.{u} n where
  /-- The class `G` of characteristic maps. -/
  charClass :
    BasedMap.HomotopyClass X x W (incl₀ '' base₀.basepoints ∪ incl₁ '' base₁.basepoints)

namespace HomotopyXCobordism

variable (W : HomotopyXCobordism.{u} X x n)

/-- The incoming base `(M₀, G₀)`, `G₀` the restriction of `G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-cobordism. -/
def hBase₀ : HomotopyXManifold.{u} X x n :=
  { W.base₀ with
    charClass := W.charClass.comap ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ (fun p hp =>
      Or.inl ⟨p, hp, rfl⟩) }

/-- The outgoing base `(M₁, G₁)`, `G₁` the restriction of `G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-cobordism. -/
def hBase₁ : HomotopyXManifold.{u} X x n :=
  { W.base₁ with
    charClass := W.charClass.comap ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ (fun p hp =>
      Or.inr ⟨p, hp, rfl⟩) }

/-- The restrictions `g|M₀ ∈ G₀`, `g|M₁ ∈ G₁` of a representative `g ∈ G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-cobordism. -/
def res₀ (g : W.charClass.Rep) : W.hBase₀.charClass.Rep :=
  g.comap ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ fun p hp => Or.inl ⟨p, hp, rfl⟩

@[inherit_doc res₀]
def res₁ (g : W.charClass.Rep) : W.hBase₁.charClass.Rep :=
  g.comap ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ fun p hp => Or.inr ⟨p, hp, rfl⟩

/-- The X-cobordism `(W, g)` of a representative `g ∈ G`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-def-homotopy-x-cobordism. -/
def rep (g : W.charClass.Rep) : XCobordism.{u} X x n :=
  { W.toCobordism with
    charMap := g.1.1
    charMap_basepoint₀ := fun p hp => g.1.2 _ (Or.inl ⟨p, hp, rfl⟩)
    charMap_basepoint₁ := fun p hp => g.1.2 _ (Or.inr ⟨p, hp, rfl⟩) }

end HomotopyXCobordism

/-- `τ(W, G) : A(M₀, G₀) → A(M₁, G₁)`, carried with its defining law: for every
representative `g ∈ G` it is `τ(W, g) : A(M₀, g|M₀) → A(M₁, g|M₁)` under the canonical
maps.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-con-homomorphism-w-g-of-a-homotopy-x-cobordism. -/
structure Data.HomotopyTau {K : Type w} [CommRing K] (D : Data.{u} X x n K)
    (W : HomotopyXCobordism.{u} X x n) where
  /-- The homomorphism `τ(W, G)`. -/
  toLinearMap : D.stateModule W.hBase₀ →ₗ[K] D.stateModule W.hBase₁
  proj_comp : ∀ g : W.charClass.Rep,
    D.stateProj W.hBase₁ (W.res₁ g) ∘ₗ toLinearMap =
      D.τ (W.rep g) ∘ₗ D.stateProj W.hBase₀ (W.res₀ g)

/-- The composite `g ∘ f` of X-homeomorphisms of X-manifolds.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-con-action-of-an-x-homeomorphism-of-homotopy-x-manifolds-on-stat. -/
def XManifold.XHomeomorph.trans {M N L : XManifold.{u} X x n} (f : M.XHomeomorph N)
    (g : N.XHomeomorph L) : M.XHomeomorph L where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  isPreserving m := by
    have hf := f.isPreserving m
    have hg := g.isPreserving (f.toDiffeomorph m)
    have hd :
        LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) (g.toDiffeomorph ∘ f.toDiffeomorph) m).toLinearMap =
        LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) g.toDiffeomorph (f.toDiffeomorph m)).toLinearMap *
        LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) f.toDiffeomorph m).toLinearMap :=
      (congrArg (fun A => LinearMap.det (ContinuousLinearMap.toLinearMap A)) (mfderiv_comp m
        (g.toDiffeomorph.mdifferentiable (by simp) _)
        (f.toDiffeomorph.mdifferentiable (by simp) _))).trans (LinearMap.det_comp _ _)
    have key : M.orientation.sign m * L.orientation.sign (g.toDiffeomorph (f.toDiffeomorph m)) =
        M.orientation.sign m * N.orientation.sign (f.toDiffeomorph m) *
          (N.orientation.sign (f.toDiffeomorph m) *
            L.orientation.sign (g.toDiffeomorph (f.toDiffeomorph m))) := by
      rw [mul_assoc, ← mul_assoc (N.orientation.sign _), Int.units_mul_self, one_mul]
    refine lt_of_lt_of_eq (mul_pos hg hf) ?_
    change _ =
      (((M.orientation.sign m * L.orientation.sign (g.toDiffeomorph (f.toDiffeomorph m)) :
        ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) (g.toDiffeomorph ∘ f.toDiffeomorph) m).toLinearMap
    rw [hd, key]
    push_cast
    ring
  image_basepoints := by rw [Diffeomorph.coe_trans, image_comp, f.image_basepoints,
    g.image_basepoints]
  charMap_comp m := (g.charMap_comp _).trans (f.charMap_comp m)

namespace HomotopyXManifold.XHomeomorph

variable {M N : HomotopyXManifold.{u} X x n} (f : M.XHomeomorph N)

/-- The representative `g ∘ f ∈ G` of `M` of a representative `g ∈ G'` of `N`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-con-action-of-an-x-homeomorphism-of-homotopy-x-manifolds-on-stat. -/
def pullRep (g : N.charClass.Rep) : M.charClass.Rep :=
  ⟨(g.comap _ _).1, (g.comap _ _).2.trans f.charClass_comp⟩

/-- `f` as an X-homeomorphism `(M, g ∘ f) → (N, g)` of X-manifolds.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-con-action-of-an-x-homeomorphism-of-homotopy-x-manifolds-on-stat. -/
def atRep (g : N.charClass.Rep) : (M.rep (f.pullRep g)).XHomeomorph (N.rep g) where
  toDiffeomorph := f.toDiffeomorph
  isPreserving := f.isPreserving
  image_basepoints := f.image_basepoints
  charMap_comp _ := rfl

/-- A cylinder from `(N, g)` to `(N, g')` precomposed with `f × id` is one from `(M, g ∘ f)`
to `(M, g' ∘ f)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-con-action-of-an-x-homeomorphism-of-homotopy-x-manifolds-on-stat. -/
def pullCylinder {g g' : N.charClass.Rep} {W : XCobordism.{u} X x n} (C : N.Cylinder g g' W) :
    M.Cylinder (f.pullRep g) (f.pullRep g') W where
  toDiffeomorph :=
    (f.toDiffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞)).trans
      C.toDiffeomorph
  base₀ := (f.atRep g).trans C.base₀
  base₁ := (f.atRep g').trans C.base₁
  zero m := C.zero (f.toDiffeomorph m)
  one m := C.one (f.toDiffeomorph m)
  charMap_basepoint _ hp :=
    C.charMap_basepoint _ (f.image_basepoints ▸ mem_image_of_mem f.toDiffeomorph hp)

end HomotopyXManifold.XHomeomorph

/-- The action `f_# : A(M, G) → A(N, G')` of an X-homeomorphism: on the component of a
representative `g ∈ G'` it is `f_# : A(M, g ∘ f) → A(N, g)` applied to the component
`g ∘ f`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: qt-con-action-of-an-x-homeomorphism-of-homotopy-x-manifolds-on-stat. -/
def homotopyAct {K : Type w} [CommRing K] (H : HQFT.{u} X x n K)
    {M N : HomotopyXManifold.{u} X x n} (f : M.XHomeomorph N) :
    H.toData.stateModule M →ₗ[K] H.toData.stateModule N :=
  LinearMap.codRestrict (H.toData.stateModule N)
    (LinearMap.pi fun g => (H.act (f.atRep g)).toLinearMap ∘ₗ H.toData.stateProj M (f.pullRep g))
    fun a => by
      have ha := a.2
      simp only [Data.stateModule, Submodule.mem_iInf, LinearMap.mem_eqLocus] at ha ⊢
      intro g g' W C
      have e₀ := H.act_comp (f.atRep g) C.base₀ (f.pullCylinder C).base₀ fun _ => rfl
      have e₁ := H.act_comp (f.atRep g') C.base₁ (f.pullCylinder C).base₁ fun _ => rfl
      have h : (H.act (f.atRep g')).symm ((H.act C.base₁).symm (H.τ W (H.act C.base₀
          (H.act (f.atRep g) (a.1 (f.pullRep g)))))) = a.1 (f.pullRep g') := by
        have h := ha _ _ W (f.pullCylinder C)
        rw [e₀, e₁] at h
        exact h
      change
        (H.act C.base₁).symm (H.τ W (H.act C.base₀ (H.act (f.atRep g) (a.1 (f.pullRep g))))) =
          H.act (f.atRep g') (a.1 (f.pullRep g'))
      rw [← h, LinearEquiv.apply_symm_apply]

end HQFT

end
