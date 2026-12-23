import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Canon.Topology.ThreeManifold.Framing
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

open CategoryTheory MonoidalCategory Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

/-- Euclidean `2`-space. -/
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)
/-- The quadrant model with corners `ℝ²_{≥0}`. -/
local notation "𝓠" => modelWithCornersEuclideanQuadrant 2

namespace OrientedMfldCorners

section Calculus

variable {M N P : Type} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanQuadrant 2) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanQuadrant 2) P]

/-- The chain rule for the Jacobian sign, `sign det D(g ∘ f) = sign det Dg · sign det Df`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem cornerJacobianSign_comp {g : N → P} {f : M → N} {x : M}
    (hg : MDifferentiableAt 𝓠 𝓠 g (f x)) (hf : MDifferentiableAt 𝓠 𝓠 f x) :
    cornerJacobianSign (g ∘ f) x = cornerJacobianSign g (f x) * cornerJacobianSign f x := by
  unfold cornerJacobianSign
  erw [mfderiv_comp x hg hf]
  refine Eq.trans ?_ (sign_mul _ _)
  exact congrArg _ (LinearMap.det_comp _ _)

/-- The inclusion of the first summand has Jacobian sign `+1`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem cornerJacobianSign_inl (x : M) : cornerJacobianSign (@Sum.inl M N) x = 1 := by
  unfold cornerJacobianSign
  erw [mfderiv_sumInl (p := Sum.inl x)]; exact (congrArg _ LinearMap.det_id).trans sign_one

/-- The inclusion of the second summand has Jacobian sign `+1`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem cornerJacobianSign_inr (x : N) : cornerJacobianSign (@Sum.inr M N) x = 1 := by
  unfold cornerJacobianSign
  erw [mfderiv_sumInr]; exact (congrArg _ LinearMap.det_id).trans sign_one

/-- The Jacobian sign of a map out of `M ⊕ N` at `inl x` is that of its restriction.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem cornerJacobianSign_comp_inl {h : M ⊕ N → P} {x : M}
    (hh : MDifferentiableAt 𝓠 𝓠 h (Sum.inl x)) :
    cornerJacobianSign h (Sum.inl x) = cornerJacobianSign (h ∘ Sum.inl) x := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
  rw [cornerJacobianSign_comp hh
    (((ContMDiff.inl : ContMDiff 𝓠 𝓠 ∞ (@Sum.inl M N)) x).mdifferentiableAt hne),
    cornerJacobianSign_inl, mul_one]

/-- The Jacobian sign of a map out of `M ⊕ N` at `inr x` is that of its restriction.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem cornerJacobianSign_comp_inr {h : M ⊕ N → P} {x : N}
    (hh : MDifferentiableAt 𝓠 𝓠 h (Sum.inr x)) :
    cornerJacobianSign h (Sum.inr x) = cornerJacobianSign (h ∘ Sum.inr) x := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
  rw [cornerJacobianSign_comp hh
    (((ContMDiff.inr : ContMDiff 𝓠 𝓠 ∞ (@Sum.inr M N)) x).mdifferentiableAt hne),
    cornerJacobianSign_inr, mul_one]

variable [IsManifold 𝓠 ∞ M] [IsManifold 𝓠 ∞ N]

variable (M N) in
/-- `Sum.inl : M → M ⊕ N` as a partial diffeomorphism onto its (open) range; off the
range its inverse takes the value `x₀`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def inlPartialDiffeomorph (x₀ : M) : PartialDiffeomorph 𝓠 𝓠 M (M ⊕ N) ∞ where
  toFun := Sum.inl
  invFun := Sum.elim id fun _ => x₀
  source := Set.univ
  target := Set.range Sum.inl
  map_source' := fun y _ => ⟨y, rfl⟩
  map_target' := fun _ _ => trivial
  left_inv' := fun _ _ => rfl
  right_inv' := by rintro _ ⟨y, rfl⟩; rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
  contMDiffOn_invFun := by
    have hinv : ContMDiff 𝓠 𝓠 ∞ (Sum.elim (id : M → M) (fun _ : N => x₀)) :=
      ContMDiff.sumElim contMDiff_id contMDiff_const
    exact fun y _ => (hinv y).contMDiffWithinAt

variable (M N) in
/-- `Sum.inr : N → M ⊕ N` as a partial diffeomorphism onto its (open) range; off the
range its inverse takes the value `x₀`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def inrPartialDiffeomorph (x₀ : N) : PartialDiffeomorph 𝓠 𝓠 N (M ⊕ N) ∞ where
  toFun := Sum.inr
  invFun := Sum.elim (fun _ => x₀) id
  source := Set.univ
  target := Set.range Sum.inr
  map_source' := fun y _ => ⟨y, rfl⟩
  map_target' := fun _ _ => trivial
  left_inv' := fun _ _ => rfl
  right_inv' := by rintro _ ⟨y, rfl⟩; rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
  contMDiffOn_invFun := by
    have hinv : ContMDiff 𝓠 𝓠 ∞ (Sum.elim (fun _ : M => x₀) (id : N → N)) :=
      ContMDiff.sumElim contMDiff_const contMDiff_id
    exact fun y _ => (hinv y).contMDiffWithinAt

omit [IsManifold 𝓠 ∞ M] [IsManifold 𝓠 ∞ N] in
/-- The sum `f ⊔ g` of two local diffeomorphisms is a local diffeomorphism.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem isLocalDiffeomorph_sumMap {M' N' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanQuadrant 2) M'] [IsManifold 𝓠 ∞ M'] [TopologicalSpace N']
    [ChartedSpace (EuclideanQuadrant 2) N'] [IsManifold 𝓠 ∞ N'] {f : M → M'} {g : N → N'}
    (hf : IsLocalDiffeomorph 𝓠 𝓠 ∞ f) (hg : IsLocalDiffeomorph 𝓠 𝓠 ∞ g) :
    IsLocalDiffeomorph 𝓠 𝓠 ∞ (Sum.map f g) := by
  rintro (x | x)
  · obtain ⟨Φ, hx, heq⟩ := hf x
    refine ⟨(inlPartialDiffeomorph M N x).symm.trans
      (Φ.trans (inlPartialDiffeomorph M' N' (f x))), ⟨⟨x, rfl⟩, hx, trivial⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, hy, -⟩
    exact congrArg Sum.inl (heq hy)
  · obtain ⟨Φ, hx, heq⟩ := hg x
    refine ⟨(inrPartialDiffeomorph M N x).symm.trans
      (Φ.trans (inrPartialDiffeomorph M' N' (g x))), ⟨⟨x, rfl⟩, hx, trivial⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, hy, -⟩
    exact congrArg Sum.inr (heq hy)

end Calculus

/-- A smooth open embedding `h : M ⊔ N → P` that is a local diffeomorphism, and whose
restrictions to the two summands are (the maps of) morphisms `a : M ⟶ P` and `b : N ⟶ P`, is a
morphism `M ⊔ N ⟶ P` of `Mfld_2^{or}`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def descHom {M N P : OrientedMfldCorners} (h : M.carrier ⊕ N.carrier → P.carrier)
    (he : IsOpenEmbedding h) (hd : IsLocalDiffeomorph 𝓠 𝓠 ∞ h) (a : M ⟶ P) (b : N ⟶ P)
    (ha : h ∘ Sum.inl = a.1) (hb : h ∘ Sum.inr = b.1) : disjointUnion M N ⟶ P :=
  ⟨h, he, hd, by
    have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
    rintro (x | x)
    · have e := cornerJacobianSign_comp_inl (hd.contMDiff.mdifferentiableAt hne (x := .inl x))
      rw [ha] at e
      change P.sign (h (Sum.inl x)) = M.sign x * cornerJacobianSign h (Sum.inl x)
      rw [e, show h (Sum.inl x) = a.1 x from congrFun ha x]
      exact a.2.2.2 x
    · have e := cornerJacobianSign_comp_inr (hd.contMDiff.mdifferentiableAt hne (x := .inr x))
      rw [hb] at e
      change P.sign (h (Sum.inr x)) = N.sign x * cornerJacobianSign h (Sum.inr x)
      rw [e, show h (Sum.inr x) = b.1 x from congrFun hb x]
      exact b.2.2.2 x⟩

/-- The tensor product of embeddings in `Mfld_2^{or}`: `f ⊔ g = Sum.map f g : M ⊔ N ↪ M' ⊔ N'`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def sumMapHom {M M' N N' : OrientedMfldCorners} (f : M ⟶ M') (g : N ⟶ N') :
    disjointUnion M N ⟶ disjointUnion M' N' :=
  descHom (Sum.map f.1 g.1) (f.2.1.sumMap g.2.1) (isLocalDiffeomorph_sumMap f.2.2.1 g.2.2.1)
    (f ≫ inl M' N') (g ≫ inr M' N') rfl rfl

/-- Two morphisms of `Mfld_2^{or}` are equal when their maps are.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem hom_ext {M N : OrientedMfldCorners} {f g : M ⟶ N} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

/-- A goal `f = g` between morphisms of `Mfld_2^{or}` out of iterated disjoint unions is
reduced to the points of each summand, each closed by `rfl`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
scoped macro "sum_hom_ext" : tactic =>
  `(tactic| (apply hom_ext; intro x; repeat' (first | rfl | rcases x with x | x)))

/-- The left unitor map `∅ ⊔ M ⟶ M` of `Mfld_2^{or}`, dropping the empty summand.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def dropLeftHom (M : OrientedMfldCorners) : disjointUnion empty M ⟶ M :=
  letI : TopologicalSpace empty.carrier := empty.str
  letI : ChartedSpace (EuclideanQuadrant 2) empty.carrier := empty.charted
  haveI : IsManifold 𝓠 ∞ empty.carrier := empty.smooth
  let e := (Diffeomorph.sumComm 𝓠 empty.carrier ∞ M.carrier).trans
    (Diffeomorph.sumEmpty 𝓠 M.carrier ∞)
  descHom e e.toHomeomorph.isOpenEmbedding e.isLocalDiffeomorph
    (⟨fun x => x.elim, .of_isEmpty _, fun x => x.elim, fun x => x.elim⟩ : empty ⟶ M) (𝟙 M)
    (funext fun x => x.elim) rfl

/-- The right unitor map `M ⊔ ∅ ⟶ M` of `Mfld_2^{or}`, dropping the empty summand.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def dropRightHom (M : OrientedMfldCorners) : disjointUnion M empty ⟶ M :=
  letI : TopologicalSpace empty.carrier := empty.str
  letI : ChartedSpace (EuclideanQuadrant 2) empty.carrier := empty.charted
  haveI : IsManifold 𝓠 ∞ empty.carrier := empty.smooth
  let e := Diffeomorph.sumEmpty 𝓠 M.carrier (M' := empty.carrier) ∞
  descHom e e.toHomeomorph.isOpenEmbedding e.isLocalDiffeomorph (𝟙 M)
    (⟨fun x => x.elim, .of_isEmpty _, fun x => x.elim, fun x => x.elim⟩ : empty ⟶ M) rfl
    (funext fun x => x.elim)

/-- `Mfld_2^{or}` is monoidal under disjoint union: tensor `disjointUnion` on objects and
`Sum.map` on embeddings, unit the empty surface `empty`, associator `Equiv.sumAssoc`, unitors
dropping the empty summand; associator and unitors are diffeomorphisms.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
instance instMonoidalCategory : MonoidalCategory OrientedMfldCorners where
  tensorObj := disjointUnion
  whiskerLeft M _ _ g := sumMapHom (𝟙 M) g
  whiskerRight f N := sumMapHom f (𝟙 N)
  tensorHom := sumMapHom
  tensorUnit := empty
  associator M N P :=
    { hom := descHom (Diffeomorph.sumAssoc 𝓠 M.carrier ∞ N.carrier P.carrier)
        (Diffeomorph.sumAssoc 𝓠 M.carrier ∞ N.carrier P.carrier).toHomeomorph.isOpenEmbedding
        (Diffeomorph.sumAssoc 𝓠 M.carrier ∞ N.carrier P.carrier).isLocalDiffeomorph
        (sumMapHom (𝟙 M) (inl N P)) (inr N P ≫ inr M (disjointUnion N P))
        (funext fun x => by rcases x with x | x <;> rfl) rfl
      inv := descHom (Diffeomorph.sumAssoc 𝓠 M.carrier ∞ N.carrier P.carrier).symm
        (Diffeomorph.sumAssoc 𝓠 M.carrier ∞ N.carrier P.carrier).symm.toHomeomorph.isOpenEmbedding
        (Diffeomorph.sumAssoc 𝓠 M.carrier ∞ N.carrier P.carrier).symm.isLocalDiffeomorph
        (inl M N ≫ inl (disjointUnion M N) P) (sumMapHom (inr M N) (𝟙 P))
        rfl (funext fun x => by rcases x with x | x <;> rfl)
      hom_inv_id := by sum_hom_ext
      inv_hom_id := by sum_hom_ext }
  leftUnitor M :=
    { hom := dropLeftHom M
      inv := inr empty M
      hom_inv_id := by sum_hom_ext
      inv_hom_id := by sum_hom_ext }
  rightUnitor M :=
    { hom := dropRightHom M
      inv := inl M empty
      hom_inv_id := by sum_hom_ext
      inv_hom_id := by sum_hom_ext }
  tensorHom_def _ _ := by sum_hom_ext
  id_tensorHom_id _ _ := by sum_hom_ext
  tensorHom_comp_tensorHom _ _ _ _ := by sum_hom_ext
  whiskerLeft_id _ _ := by sum_hom_ext
  id_whiskerRight _ _ := by sum_hom_ext
  associator_naturality _ _ _ := by sum_hom_ext
  leftUnitor_naturality _ := by sum_hom_ext
  rightUnitor_naturality _ := by sum_hom_ext
  pentagon _ _ _ _ := by sum_hom_ext
  triangle _ _ := by sum_hom_ext

/-- The swap `M ⊔ N ⟶ N ⊔ M` of the two summands, `Sum.swap`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def swapHom (M N : OrientedMfldCorners) : disjointUnion M N ⟶ disjointUnion N M :=
  descHom (Diffeomorph.sumComm 𝓠 M.carrier ∞ N.carrier)
    (Diffeomorph.sumComm 𝓠 M.carrier ∞ N.carrier).toHomeomorph.isOpenEmbedding
    (Diffeomorph.sumComm 𝓠 M.carrier ∞ N.carrier).isLocalDiffeomorph
    (inr N M) (inl N M) rfl rfl

/-- `Mfld_2^{or}` is symmetric monoidal under disjoint union: the braiding is the swap
`Sum.swap : M ⊔ N ≅ N ⊔ M`, its own inverse.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
instance instSymmetricCategory : SymmetricCategory OrientedMfldCorners where
  braiding M N :=
    { hom := swapHom M N
      inv := swapHom N M
      hom_inv_id := by sum_hom_ext
      inv_hom_id := by sum_hom_ext }
  braiding_naturality_right _ _ _ _ := by sum_hom_ext
  braiding_naturality_left _ _ := by sum_hom_ext
  hexagon_forward _ _ _ := by sum_hom_ext
  hexagon_reverse _ _ _ := by sum_hom_ext
  symmetry _ _ := by sum_hom_ext

/-- An object of `Mfld_2^{fr}`: a smooth `2`-manifold with corners, a paracompact Hausdorff space
modelled on the quadrant (so locally on `ℝᵏ × ℝ_{≥0}^{2-k}`, `0 ≤ k ≤ 2`), with a framing: a
global trivialisation `TM ≅ M × ℝ²`, linear on fibres (`Manifold.TangentFraming`).
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
structure FramedMfldCorners where
  /-- The underlying space. -/
  carrier : Type
  [str : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [paracompact : ParacompactSpace carrier]
  [charted : ChartedSpace (EuclideanQuadrant 2) carrier]
  [smooth : IsManifold 𝓠 ∞ carrier]
  /-- The framing `τ : TM ≅ M × ℝ²`. -/
  framing : Manifold.TangentFraming 𝓠 carrier

namespace FramedMfldCorners

attribute [instance] str t2 paracompact charted smooth

/-- The comparison of framings along `f : M → N` at `x`: `τ_N(f x) ∘ D_x f ∘ τ_M(x)⁻¹`, the
matrix of the pulled-back framing `f^* τ_N` in the framing `τ_M`; it is the identity exactly when
`f` carries the frame of `M` at `x` to the frame of `N` at `f x`. Where `f` is not differentiable
at `x`, Mathlib's `mfderiv` is `0`, so the comparison is `0`; `Emb` never reaches it.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def framingDefect {M N : FramedMfldCorners} (f : M.carrier → N.carrier) (x : M.carrier) :
    𝔼² →L[ℝ] 𝔼² :=
  haveI := M.framing.isLinear
  haveI := N.framing.isLinear
  (N.framing.toTrivialization.continuousLinearMapAt ℝ (f x)).comp
    ((mfderiv 𝓠 𝓠 f x).comp (M.framing.toTrivialization.symmL ℝ x))

/-- A framed embedding `M ↪ N`, a point of `Emb^{fr}(M, N)`: a smooth open embedding `f` that is
a local diffeomorphism, together with a path of framings of `M` from `f^* τ_N` to `τ_M`, given by
a continuous family `H t x` of invertible matrices from the comparison `framingDefect f x`
(`t = 0`) to the identity (`t = 1`); the path of framings is `t ↦ H t ∘ τ_M`. The reading by a
path of framings is not printed on pdf p. 16.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
structure Emb (M N : FramedMfldCorners) where
  /-- The underlying embedding. -/
  toFun : M.carrier → N.carrier
  isOpenEmbedding : IsOpenEmbedding toFun
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓠 𝓠 ∞ toFun
  /-- The path of framings, as matrices in the framing of `M`. -/
  homotopy : C(I × M.carrier, 𝔼² →L[ℝ] 𝔼²)
  isUnit_homotopy (p : I × M.carrier) : IsUnit (homotopy p)
  homotopy_zero (x : M.carrier) : homotopy (0, x) = framingDefect toFun x
  homotopy_one (x : M.carrier) : homotopy (1, x) = ContinuousLinearMap.id ℝ 𝔼²

/-- The space `Emb^{fr}(M, N)`: the topology induced by the underlying embedding in `C(M, N)` and
the path of framings in `C([0, 1] × M, End ℝ²)`, both with the compact-open topology.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
instance instTopologicalSpaceEmb (M N : FramedMfldCorners) : TopologicalSpace (Emb M N) :=
  .induced (fun e => ((⟨e.toFun, e.isOpenEmbedding.continuous⟩ : C(M.carrier, N.carrier)),
    e.homotopy)) inferInstance

/-- The comparison of framings along the identity is the identity matrix.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.

Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem framingDefect_id (M : FramedMfldCorners) (x : M.carrier) :
    framingDefect (M := M) (N := M) id x = ContinuousLinearMap.id ℝ 𝔼² := by
  have := M.framing.isLinear
  ext1 v
  simp only [framingDefect, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  erw [mfderiv_id]
  exact M.framing.toTrivialization.continuousLinearMapAt_symmL
    (M.framing.baseSet_eq_univ ▸ Set.mem_univ x) v

/-- The identity framed embedding: the identity map with the constant path at the identity.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
def Emb.id (M : FramedMfldCorners) : Emb M M where
  toFun := _root_.id
  isOpenEmbedding := .id
  isLocalDiffeomorph := (Diffeomorph.refl 𝓠 M.carrier ∞).isLocalDiffeomorph
  homotopy := ContinuousMap.const _ (ContinuousLinearMap.id ℝ 𝔼²)
  isUnit_homotopy _ := isUnit_one
  homotopy_zero x := (framingDefect_id M x).symm
  homotopy_one _ := rfl

end FramedMfldCorners

end OrientedMfldCorners
