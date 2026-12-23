import Canon.CategoryTheory.FiberedCategory.Stack
import Canon.Geometry.Manifold.WithInclusions
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Category.TopCat.Basic

open Set Topology CategoryTheory Module Manifold MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The *homotopy quotient* `C_hZ/2` of a symmetric monoidal category by the action `(σ, μ)`,
`μ : σ² ≅ 1`: the quotient of `C ⊠ J` by the diagonal action, presented by its universal
property: a symmetric monoidal category `Q` with a braided functor `π : C ⥤ Q` and a monoidal
`η : π ≅ σπ`, `η_{σc} η_c = π μ⁻¹`, through which every such `(F, θ)` factors, uniquely up to
unique iso.
`μ` is unconstrained: neither `μ_{σc} = σ(μ_c)` nor monoidality of `μ` is asked.
Wider than the source, by our reading; not on the cited pages: pp. 28–29 print no definition
of a `Z/2`-action on `C`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 29, prose.
Catalogue: qt-def-homotopy-quotient-of-a-symmetric-monoidal-category-by-z-2. -/
structure HomotopyQuotientZ2 (σ : C ⥤ C) [σ.Braided] (μ : σ ⋙ σ ≅ 𝟭 C) where
  /-- The quotient `C_hZ/2`. -/
  Q : Type u
  [cat : Category.{v} Q]
  [monoidal : MonoidalCategory Q]
  [symmetric : SymmetricCategory Q]
  /-- The quotient functor. -/
  π : C ⥤ Q
  [braided : π.Braided]
  /-- The homotopy `π ≅ σ ⋙ π`. -/
  η : π ≅ σ ⋙ π
  isMonoidal_η : NatTrans.IsMonoidal η.hom
  cocycle (c : C) : η.hom.app c ≫ η.hom.app (σ.obj c) = π.map (μ.inv.app c)
  lift (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D)
    [F.Braided] (θ : F ≅ σ ⋙ F) [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app (σ.obj c) = F.map (μ.inv.app c)) :
    ∃ (L : Q ⥤ D) (hL : L.Braided), letI := hL; ∃ φ : π ⋙ L ≅ F, NatTrans.IsMonoidal φ.hom ∧
      ∀ c, L.map (η.hom.app c) ≫ φ.hom.app (σ.obj c) = φ.hom.app c ≫ θ.hom.app c
  unique (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (L L' : Q ⥤ D)
    [L.Braided] [L'.Braided] (φ : π ⋙ L ≅ π ⋙ L') [NatTrans.IsMonoidal φ.hom]
    (hφ : ∀ c, L.map (η.hom.app c) ≫ φ.hom.app (σ.obj c) = φ.hom.app c ≫ L'.map (η.hom.app c)) :
    ∃! ψ : L ≅ L', NatTrans.IsMonoidal ψ.hom ∧ ∀ c, ψ.hom.app (π.obj c) = φ.hom.app c

attribute [instance] HomotopyQuotientZ2.cat HomotopyQuotientZ2.monoidal
  HomotopyQuotientZ2.symmetric HomotopyQuotientZ2.braided

end CategoryTheory

/-- An object of `Or_d`: a smooth manifold of dimension `d` together with an orientation of it.
The manifold is an object of `Man_d` (`ManifoldWithInclusions d`): Hausdorff, second countable
and without boundary; it may be empty, disconnected or non-compact.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
structure OrientedManifoldCat (d : ℕ) extends ManifoldWithInclusions.{u} d where
  /-- The orientation. -/
  orientation : TangentOrientation (𝓡 d) carrier d

namespace OrientedManifoldCat

variable {d : ℕ}

/-- A morphism of `Or_d`: a morphism of `Man_d` (an open embedding that is a local
diffeomorphism, i.e. a codimension-`0` embedding) preserving the orientations.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
structure Embedding (M N : OrientedManifoldCat.{u} d) extends
    ManifoldWithInclusions.Hom M.toManifoldWithInclusions N.toManifoldWithInclusions where
  isPreservedBy : M.orientation.IsPreservedBy N.orientation toFun

/-- `Or_d`: oriented `d`-manifolds and orientation-preserving embeddings.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
instance : Category (OrientedManifoldCat.{u} d) where
  Hom := Embedding
  id M := ⟨⟨id, .id, (Diffeomorph.refl (𝓡 d) M.carrier ∞).isLocalDiffeomorph⟩, fun x b b' hb => by
      rw [Basis.eq_of_apply_eq fun i => (hb i).trans (by rw [mfderiv_id]; rfl)]; rfl⟩
  comp f g := ⟨⟨g.toFun ∘ f.toFun, g.isOpenEmbedding.comp f.isOpenEmbedding, fun x =>
      IsLocalDiffeomorphAt.comp (hf := f.isLocalDiffeomorph x) (hg := g.isLocalDiffeomorph _)⟩,
    fun x b b'' hb'' => by
      have : FiniteDimensional ℝ (TangentSpace (𝓡 d) (f.toFun x)) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
      let b' := basisOfLinearIndependentOfCardEqFinrank' _ (b.linearIndependent.map'
        (mfderiv (𝓡 d) (𝓡 d) f.toFun x).toLinearMap
        (LinearMap.ker_eq_bot.2 ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
          (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).injective))
        (by rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)
      have hb' (i) : b' i = mfderiv (𝓡 d) (𝓡 d) f.toFun x (b i) := by
        simp only [b', basisOfLinearIndependentOfCardEqFinrank', ContinuousLinearMap.coe_coe,
          Basis.coe_mk, Function.comp_apply]
      refine (f.isPreservedBy x b b' hb').trans (g.isPreservedBy _ b' b'' fun i => ?_)
      rw [hb'', hb', mfderiv_comp x
        ((g.isLocalDiffeomorph _).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
        ((f.isLocalDiffeomorph x).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))]
      rfl⟩

/-- Morphisms of `Or_d` are determined by their underlying maps.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
@[ext]
theorem hom_ext {M N : OrientedManifoldCat.{u} d} {f g : M ⟶ N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨⟨f, _, _⟩, _⟩ := f
  obtain ⟨⟨g, _, _⟩, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

/-- On the summand `M` of `M ⊔ N`, the derivative of `Sum.elim f g` is that of `f`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
private theorem mfderiv_sumElim_inl {M N P : OrientedManifoldCat.{u} d}
    {f : M.carrier → P.carrier} {g : N.carrier → P.carrier} (hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f)
    (hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g) (x : M.carrier) (v) :
    mfderiv (𝓡 d) (𝓡 d) (Sum.elim f g) (Sum.inl x) v = mfderiv (𝓡 d) (𝓡 d) f x v := by
  have h := mfderiv_comp x
    ((hf.sumElim hg _).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
    ((ContMDiff.inl (n := ∞) (M' := N.carrier) _).mdifferentiableAt
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  rw [show Sum.elim f g ∘ Sum.inl = f from rfl, mfderiv_sumInl (p := Sum.inl x)] at h
  rw [h]
  rfl

/-- On the summand `N` of `M ⊔ N`, the derivative of `Sum.elim f g` is that of `g`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
private theorem mfderiv_sumElim_inr {M N P : OrientedManifoldCat.{u} d}
    {f : M.carrier → P.carrier} {g : N.carrier → P.carrier} (hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f)
    (hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g) (x : N.carrier) (v) :
    mfderiv (𝓡 d) (𝓡 d) (Sum.elim f g) (Sum.inr x) v = mfderiv (𝓡 d) (𝓡 d) g x v := by
  have h := mfderiv_comp x
    ((hf.sumElim hg _).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
    ((ContMDiff.inr (n := ∞) (M := M.carrier) _).mdifferentiableAt
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  rw [show Sum.elim f g ∘ Sum.inr = g from rfl, mfderiv_sumInr] at h
  rw [h]
  rfl

/-- `Sum.elim f g` is injective when `f`, `g` are and their images are disjoint.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
private theorem injective_sumElim {M N P : OrientedManifoldCat.{u} d} (f : M ⟶ P) (g : N ⟶ P)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (h : ∀ x y, f.toFun x ≠ g.toFun y) : Function.Injective (Sum.elim f.toFun g.toFun) := by
  rintro (x | x) (y | y) e
  · exact congrArg _ (hf e)
  · exact (h x y e).elim
  · exact (h y x e.symm).elim
  · exact congrArg _ (hg e)

/-- An open embedding `e` that is smooth and has a smooth left inverse (one for each point of its
source, which may be empty) is a local diffeomorphism.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
private theorem isLocalDiffeomorph_of_leftInverse {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] {e : X → Y} (he : IsOpenEmbedding e)
    (he' : ContMDiff (𝓡 d) (𝓡 d) ∞ e)
    (hr : X → ∃ r : Y → X, ContMDiff (𝓡 d) (𝓡 d) ∞ r ∧ Function.LeftInverse r e) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ e := fun a => by
  obtain ⟨r, hr, hre⟩ := hr a
  exact ⟨{ toFun := e, invFun := r, source := univ, target := range e
           map_source' := fun a _ => mem_range_self a
           map_target' := fun _ _ => mem_univ _
           left_inv' := fun a _ => hre a
           right_inv' := by rintro _ ⟨a, rfl⟩; exact congrArg e (hre a)
           open_source := isOpen_univ
           open_target := he.isOpen_range
           contMDiffOn_toFun := he'.contMDiffOn
           contMDiffOn_invFun := hr.contMDiffOn }, mem_univ a, fun _ _ => rfl⟩

/-- If `F ∘ e` is a local diffeomorphism at `x`, for `e` a smooth open embedding and `F` smooth,
then `F` is a local diffeomorphism at `e x` (used for `Sum.elim f g` at `Sum.inl x`, `Sum.inr x`).
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
private theorem isLocalDiffeomorphAt_of_comp {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Z]
    {e : X → Y} (he : IsOpenEmbedding e) (he' : ContMDiff (𝓡 d) (𝓡 d) ∞ e) {F : Y → Z}
    (hF : ContMDiff (𝓡 d) (𝓡 d) ∞ F) {x : X} (h : IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ (F ∘ e) x) :
    IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ F (e x) := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  refine ⟨{ toFun := F, invFun := e ∘ Φ.invFun, source := e '' Φ.source, target := Φ.target
            map_source' := ?_, map_target' := fun y hy => ⟨_, Φ.map_target hy, rfl⟩
            left_inv' := ?_, right_inv' := fun y hy => ?_
            open_source := he.isOpenMap _ Φ.open_source
            open_target := Φ.open_target
            contMDiffOn_toFun := hF.contMDiffOn
            contMDiffOn_invFun := he'.comp_contMDiffOn Φ.contMDiffOn_invFun },
    ⟨x, hx, rfl⟩, fun _ _ => rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    change (F ∘ e) a ∈ Φ.target
    rw [hΦ ha]
    exact Φ.map_source ha
  · rintro _ ⟨a, ha, rfl⟩
    change e (Φ.invFun ((F ∘ e) a)) = e a
    rw [hΦ ha]
    exact congrArg e (Φ.left_inv ha)
  · change (F ∘ e) (Φ.toPartialEquiv.symm y) = y
    rw [hΦ (Φ.map_target hy)]
    exact Φ.right_inv hy

/-- The orientation of `M ⊔ N`: that of `M` on `M`, that of `N` on `N`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def sumOrientation (M N : OrientedManifoldCat.{u} d) :
    TangentOrientation (𝓡 d) (M.carrier ⊕ N.carrier) d where
  toFun
    | .inl x => M.orientation.toFun x
    | .inr y => N.orientation.toFun y
  exists_frame
    | .inl x₀ => by
      obtain ⟨U, hU, v, hv, s, hs⟩ := M.orientation.exists_frame x₀
      refine ⟨Sum.inl '' U, IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hU,
        fun i p => tangentMap (𝓡 d) (𝓡 d) Sum.inl (v i (Sum.elim id (fun _ => x₀) p)),
        fun i => ?_, s, ?_⟩
      · refine (ContMDiff.continuous_tangentMap (ContMDiff.inl (n := 1) (M' := N.carrier))
          le_rfl).comp_continuousOn ((hv i).comp (continuous_id.sumElim
            continuous_const).continuousOn ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨b, hb, hbo⟩ := hs x hx
        refine ⟨b, fun i => ⟨?_, ?_⟩, hbo⟩
        · simp only [tangentMap, Sum.elim_inl, id_eq, (hb i).1]
        · simp only [tangentMap]
          rw [mfderiv_sumInl (p := Sum.inl (v i x).proj)]
          exact (hb i).2
    | .inr x₀ => by
      obtain ⟨U, hU, v, hv, s, hs⟩ := N.orientation.exists_frame x₀
      refine ⟨Sum.inr '' U, IsOpenEmbedding.inr.isOpenMap.image_mem_nhds hU,
        fun i p => tangentMap (𝓡 d) (𝓡 d) Sum.inr (v i (Sum.elim (fun _ => x₀) id p)),
        fun i => ?_, s, ?_⟩
      · refine (ContMDiff.continuous_tangentMap (ContMDiff.inr (n := 1) (M := M.carrier))
          le_rfl).comp_continuousOn ((hv i).comp (continuous_const.sumElim
            continuous_id).continuousOn ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨b, hb, hbo⟩ := hs x hx
        refine ⟨b, fun i => ⟨?_, ?_⟩, hbo⟩
        · simp only [tangentMap, Sum.elim_inr, id_eq, (hb i).1]
        · simp only [tangentMap]
          rw [mfderiv_sumInr]
          exact (hb i).2

/-- The disjoint union `M ⊔ N`, the tensor product of `Or_d`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
abbrev sum (M N : OrientedManifoldCat.{u} d) : OrientedManifoldCat.{u} d :=
  ⟨⟨M.carrier ⊕ N.carrier⟩, sumOrientation M N⟩

/-- The empty `d`-manifold, the tensor unit of `Or_d`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
abbrev empty (d : ℕ) : OrientedManifoldCat.{u} d :=
  letI := ChartedSpace.empty (EuclideanSpace ℝ (Fin d)) PEmpty.{u + 1}
  ⟨⟨PEmpty⟩, ⟨fun x => x.elim, fun x => x.elim⟩⟩

/-- The inclusion `M ⟶ M ⊔ N`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def inl (M N : OrientedManifoldCat.{u} d) : M ⟶ sum M N where
  toFun := Sum.inl
  isOpenEmbedding := .inl
  isLocalDiffeomorph := isLocalDiffeomorph_of_leftInverse .inl ContMDiff.inl fun x =>
    ⟨Sum.elim id fun _ => x, contMDiff_id.sumElim contMDiff_const, fun _ => rfl⟩
  isPreservedBy x b b' hb := by
    obtain rfl : b' = b := Basis.eq_of_apply_eq fun i => by
      rw [hb i, mfderiv_sumInl (p := Sum.inl x)]; rfl
    rfl

/-- The inclusion `N ⟶ M ⊔ N`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def inr (M N : OrientedManifoldCat.{u} d) : N ⟶ sum M N where
  toFun := Sum.inr
  isOpenEmbedding := .inr
  isLocalDiffeomorph := isLocalDiffeomorph_of_leftInverse .inr ContMDiff.inr fun x =>
    ⟨Sum.elim (fun _ => x) id, contMDiff_const.sumElim contMDiff_id, fun _ => rfl⟩
  isPreservedBy x b b' hb := by
    obtain rfl : b' = b := Basis.eq_of_apply_eq fun i => by rw [hb i, mfderiv_sumInr]; rfl
    rfl

/-- The embedding of the empty manifold.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def fromEmpty (M : OrientedManifoldCat.{u} d) : empty d ⟶ M where
  toFun x := x.elim
  isOpenEmbedding := .of_isEmpty _
  isLocalDiffeomorph x := x.elim
  isPreservedBy x := x.elim

/-- The embedding `M ⊔ N ⟶ P` restricting to `f` and `g`, when their images are disjoint.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def desc {M N P : OrientedManifoldCat.{u} d} (f : M ⟶ P) (g : N ⟶ P)
    (h : Function.Injective (Sum.elim f.toFun g.toFun)) : sum M N ⟶ P where
  toFun := Sum.elim f.toFun g.toFun
  isOpenEmbedding := f.isOpenEmbedding.sumElim g.isOpenEmbedding h
  isLocalDiffeomorph
    | .inl x => isLocalDiffeomorphAt_of_comp .inl ContMDiff.inl
      (f.isLocalDiffeomorph.contMDiff.sumElim g.isLocalDiffeomorph.contMDiff)
      (f.isLocalDiffeomorph x)
    | .inr x => isLocalDiffeomorphAt_of_comp .inr ContMDiff.inr
      (f.isLocalDiffeomorph.contMDiff.sumElim g.isLocalDiffeomorph.contMDiff)
      (g.isLocalDiffeomorph x)
  isPreservedBy
    | .inl x, b, b', hb => f.isPreservedBy x b b' fun i => (hb i).trans
      (mfderiv_sumElim_inl f.isLocalDiffeomorph.contMDiff g.isLocalDiffeomorph.contMDiff x _)
    | .inr x, b, b', hb => g.isPreservedBy x b b' fun i => (hb i).trans
      (mfderiv_sumElim_inr f.isLocalDiffeomorph.contMDiff g.isLocalDiffeomorph.contMDiff x _)

local macro "sum_ext" : tactic =>
  `(tactic| (ext x; repeat' (first | rfl | (cases x; done) | rcases x with x | x)))

/-- The disjoint union `f ⊔ g` of two embeddings.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def sumMap {M M' N N' : OrientedManifoldCat.{u} d} (f : M ⟶ M') (g : N ⟶ N') :
    sum M N ⟶ sum M' N' :=
  desc (f ≫ inl _ _) (g ≫ inr _ _) (injective_sumElim _ _
    (Sum.inl_injective.comp f.isOpenEmbedding.injective)
    (Sum.inr_injective.comp g.isOpenEmbedding.injective) fun _ _ => Sum.inl_ne_inr)

/-- `Or_d` is monoidal under disjoint union, with unit the empty manifold.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
instance instMonoidalCategory : MonoidalCategory (OrientedManifoldCat.{u} d) where
  tensorObj := sum
  whiskerLeft M _ _ g := sumMap (𝟙 M) g
  whiskerRight f N := sumMap f (𝟙 N)
  tensorHom := sumMap
  tensorUnit := empty d
  associator M N P :=
    { hom := desc (desc (inl _ _) (inl _ _ ≫ inr _ _) (injective_sumElim _ _ Sum.inl_injective
          (Sum.inr_injective.comp Sum.inl_injective) fun _ _ => Sum.inl_ne_inr))
        (inr _ _ ≫ inr _ _) (Function.LeftInverse.injective (g := (Equiv.sumAssoc _ _ _).symm)
          (by rintro ((x | x) | x) <;> rfl))
      inv := desc (inl _ _ ≫ inl _ _) (desc (inr _ _ ≫ inl _ _) (inr _ _)
          (injective_sumElim _ _ (Sum.inl_injective.comp Sum.inr_injective) Sum.inr_injective
            fun _ _ => Sum.inl_ne_inr)) (Function.LeftInverse.injective (g := Equiv.sumAssoc _ _ _)
          (by rintro (x | x | x) <;> rfl))
      hom_inv_id := by sum_ext
      inv_hom_id := by sum_ext }
  leftUnitor M :=
    { hom := desc (fromEmpty M) (𝟙 M) (Function.LeftInverse.injective (g := Sum.inr)
        (by rintro (x | x); exacts [PEmpty.elim x, rfl]))
      inv := inr _ _
      hom_inv_id := by sum_ext
      inv_hom_id := by sum_ext }
  rightUnitor M :=
    { hom := desc (𝟙 M) (fromEmpty M) (Function.LeftInverse.injective (g := Sum.inl)
        (by rintro (x | x); exacts [rfl, PEmpty.elim x]))
      inv := inl _ _
      hom_inv_id := by sum_ext
      inv_hom_id := by sum_ext }
  tensorHom_def _ _ := by sum_ext
  id_tensorHom_id _ _ := by sum_ext
  tensorHom_comp_tensorHom _ _ _ _ := by sum_ext
  whiskerLeft_id _ _ := by sum_ext
  id_whiskerRight _ _ := by sum_ext
  associator_naturality _ _ _ := by sum_ext
  leftUnitor_naturality _ := by sum_ext
  rightUnitor_naturality _ := by sum_ext
  pentagon _ _ _ _ := by sum_ext
  triangle _ _ := by sum_ext

/-- The swap `M ⊔ N ⟶ N ⊔ M`.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
def sumSwap (M N : OrientedManifoldCat.{u} d) : sum M N ⟶ sum N M :=
  desc (inr _ _) (inl _ _) (injective_sumElim _ _ Sum.inr_injective Sum.inl_injective
    fun _ _ => Sum.inr_ne_inl)

/-- `Or_d` is symmetric monoidal under disjoint union, braided by the swap.
See more: Schommer-Pries, Classification of 2d extended TQFTs (thesis), §3.6, unnumbered, p. 221.
Catalogue: qt-def-the-category-or-d-of-oriented-d-manifolds. -/
instance instSymmetricCategory : SymmetricCategory (OrientedManifoldCat.{u} d) where
  braiding M N :=
    { hom := sumSwap M N
      inv := sumSwap N M
      hom_inv_id := by sum_ext
      inv_hom_id := by sum_ext }
  braiding_naturality_right _ _ _ _ := by sum_ext
  braiding_naturality_left _ _ := by sum_ext
  hexagon_forward _ _ _ := by sum_ext
  hexagon_reverse _ _ _ := by sum_ext
  symmetry _ _ := by sum_ext

/-- The functor `Or_d ⥤ Man_d` forgetting the orientations.

See more: schommer-pries-thesis-2d-extended-tqft p.247
See more: schommer-pries-thesis-2d-extended-tqft p.247 -/
def forget (d : ℕ) : OrientedManifoldCat.{u} d ⥤ ManifoldWithInclusions.{u} d where
  obj M := M.toManifoldWithInclusions
  map f := f.toHom

end OrientedManifoldCat

namespace ClosedOrientedManifold.Cobordism

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- The *gluing* `W₁ ⊔_{Y₁} W₂` of `W₁ : Y₀ → Y₁` and `W₂ : Y₁ → Y₂` before smoothing: the
topological pushout, `W₁ ⊔ W₂` with `W₁.inclOut y ∼ W₂.inclIn y`, with the quotient topology.
Only the underlying topological space of the composite is rendered; its maps are `glueInl`,
`glueInr`, `glueInclIn`, `glueInclOut`, `glueSeam`. Not claimed: that it is a compact Hausdorff
topological `(n + 1)`-manifold with boundary the images of `Y₀` and `Y₂`, the seam an embedding.
See more: Kock, Frobenius algebras and 2D TQFTs, §1.2, unnumbered (intro).
Catalogue: qt-con-gluing-of-cobordisms-pre-smoothing. -/
def glue (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : TopCat.{u} :=
  TopCat.of (Quot fun p q : W₁.W ⊕ W₂.W => ∃ y, p = .inl (W₁.inclOut y) ∧ q = .inr (W₂.inclIn y))

/-- The inclusion `W₁ → W₁ ⊔_{Y₁} W₂` (the class of `inl w`), continuous.
See more: Kock, Frobenius algebras and 2D TQFTs, §1.2, Theorem 1.2.1 (the embeddings M0 ↪ M0M1, M1 ↪ M0M1; embedding not claimed here).
Catalogue: qt-con-gluing-of-cobordisms-pre-smoothing. -/
def glueInl (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : C(W₁.W, glue W₁ W₂) :=
  ⟨fun w => Quot.mk _ (.inl w), continuous_quot_mk.comp continuous_inl⟩

/-- The inclusion `W₂ → W₁ ⊔_{Y₁} W₂` (the class of `inr w`), continuous.
See more: Kock, Frobenius algebras and 2D TQFTs, §1.2, Theorem 1.2.1 (the embeddings M0 ↪ M0M1, M1 ↪ M0M1; embedding not claimed here).
Catalogue: qt-con-gluing-of-cobordisms-pre-smoothing. -/
def glueInr (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : C(W₂.W, glue W₁ W₂) :=
  ⟨fun w => Quot.mk _ (.inr w), continuous_quot_mk.comp continuous_inr⟩

/-- The in-boundary `Y₀ → W₁ ⊔_{Y₁} W₂`: `W₁.inclIn` followed by `glueInl`.
See more: Kock, Frobenius algebras and 2D TQFTs, §1.2, unnumbered (intro).
Catalogue: qt-con-gluing-of-cobordisms-pre-smoothing. -/
def glueInclIn (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : C(Y₀, glue W₁ W₂) :=
  (glueInl W₁ W₂).comp ⟨W₁.inclIn, W₁.isSmoothEmbedding_inclIn.isEmbedding.continuous⟩

/-- The out-boundary `Y₂ → W₁ ⊔_{Y₁} W₂`: `W₂.inclOut` followed by `glueInr`.
See more: Kock, Frobenius algebras and 2D TQFTs, §1.2, unnumbered (intro).
Catalogue: qt-con-gluing-of-cobordisms-pre-smoothing. -/
def glueInclOut (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : C(Y₂, glue W₁ W₂) :=
  (glueInr W₁ W₂).comp ⟨W₂.inclOut, W₂.isSmoothEmbedding_inclOut.isEmbedding.continuous⟩

/-- The seam `Y₁ → W₁ ⊔_{Y₁} W₂`: `W₁.inclOut` followed by `glueInl` (equal to `W₂.inclIn`
followed by `glueInr`).
See more: Kock, Frobenius algebras and 2D TQFTs, §1.2, unnumbered (intro).
Catalogue: qt-con-gluing-of-cobordisms-pre-smoothing. -/
def glueSeam (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) : C(Y₁, glue W₁ W₂) :=
  (glueInl W₁ W₂).comp ⟨W₁.inclOut, W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous⟩

end ClosedOrientedManifold.Cobordism

namespace InstantonFloer

/-- `π₀(G_{k+1}(Y, K, P))` by generators and relations, for `K` with components `ι` and `Δ` of
monodromy `δ i` on `Kᵢ`: the abelian group on `g₁` and `hᵢ` with `2hᵢ = g₁` when `δ i ≠ 0`,
presented as `(ℤ × (ι →₀ ℤ)) ⧸ ⟨(-1, 2eᵢ) | δ i ≠ 0⟩` (`g₁ = (1, 0)`, `hᵢ = (0, eᵢ)`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.2, p. 28, unnumbered.
Catalogue: qt-con-presentation-of-0-gk-1-y-k-p-by-generators-and-relations. -/
abbrev gaugeComponentGroup (ι : Type*) (δ : ι → ZMod 2) : Type _ :=
  (ℤ × (ι →₀ ℤ)) ⧸ AddSubgroup.closure {x | ∃ i, δ i ≠ 0 ∧ x = (-1, Finsupp.single i 2)}

end InstantonFloer
