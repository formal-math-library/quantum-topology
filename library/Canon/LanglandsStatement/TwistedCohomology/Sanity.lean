import Canon.DerivedGeometry.AffineLinePrestack
import Canon.InfinityCat.Adjunction.Sanity
import Canon.LanglandsStatement.HalfTwist
import Canon.Lemmas.DerivedGeometry.PullbackZeroValues
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.RightAdjointValueNerve
import Canon.Lemmas.LanglandsTheory.RightAdjointUnique
import Canon.Lemmas.LanglandsStatement.TensorAdjoint
import Canon.Lemmas.LanglandsStatement.TwistAtPoint
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyCorepresented
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyPoint
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyTwoPoints
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyValues
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullback
import Mathlib.Algebra.DualNumber

/-!
# Tests for cohomology twisted by a sheaf

* A functor gives the values of a right adjoint of `F` at all objects exactly when it is right
  adjoint to `F`, and then every slice has a final object; for categories in the classical sense
  these are the right adjoints, for example restriction of presheaves, and the least element is no
  right adjoint of the identity.  Right adjoints on values are unique and compose, and each value is
  the value of a right adjoint; there may be one on some values and none on all.
* `Q ⊗ x` exists, is unique, symmetric and associative, commutes with pullback and has tensor
  products of sheaves as values; `Q ⊗ O` is `Q`, `O ⊗ x` is `x` and `Q ⊗ 0` is zero.  On the point
  `O ⊗ O` is not the zero sheaf.
* On the point `Γ(pt, Q ⊗ x)[n]` is `Q ⊗ x` shifted by `n`, so `Γ(pt, O ⊗ x)` is `x`, and
  `Γ(pt, Q ⊗ O)` is `Q`; `Γ(pt, O ⊗ O)` is `O` and not the zero sheaf.
* If `Z` is two points and `x` is `O` at one of them and zero at the other, then `Γ(Z, Q ⊗ x)` is
  the fibre of `Q` at the first.
* With a right adjoint `Γ` of pullback from the point `Γ(Z, Q ⊗ x)[n]` is `Γ` of `Q ⊗ x` shifted by
  `n`.  The structure sheaf of an affine prestack has the algebra as its classes of degree zero; on
  the affine line its cohomology is not that of the point.
* The functor `F ↦ Γ(Z, Q F ⊗ x)[n]` is unique, exists where `Γ` does, and `n` shifts its values.
  If `x` has the inverse `x'` and `P` is left adjoint to `Q`, it is right adjoint to
  `V ↦ P (V ⊗ x'[-n])`.
* Along maps `p` and `χ` the cohomology is that of `p^* Q` and `χ^* x`; along a point `y` it is the
  fibre of `Q` at `y`.
* For D-modules: the vacuum coefficient `Γ_dR(N, p^* F ⊗ χ^* e)[n]` of a half-twisted D-module `F`
  is corepresented by `p_! (χ^* e'[-n])`, as soon as this object exists.  For a torus, where `N` is
  a point, the coefficient exists and is the fibre there.  De Rham cohomology does not see nilpotent
  functions: the double point has that of a point.
* A functor that reads `Q` at the point is the fibre of `Q` at every point of `Z`, and if `Z` is a
  point the converse holds.  The structure sheaf of every prestack reads as `O`, and on `Spec R` not
  as zero.  Some sheaf on two points is not read by any functor, and a functor with the values of
  `Q` need not read it.
-/

noncomputable section

namespace LanglandsStatement.TwistedCohomologySanity

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry

/-- An invertible edge gives isomorphic objects of the homotopy category. -/
theorem nonempty_iso_of_invertible {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} {f : Edge x y}
    (hf : InfinityCat.IsInvertibleEdge f) : Nonempty (SSet.hoObj x ≅ SSet.hoObj y) :=
  ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class f).1 hf)⟩

section RightAdjoint

variable {C D E : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : D ⟶ E} {G' : E ⟶ D}

/-- **A right adjoint on all values is a right adjoint.** -/
theorem isRightAdjointOn_id_iff_adjunction :
    IsRightAdjointOn F.hom (𝟙 _) G.hom ↔ Nonempty (InfinityCat.Adjunction F G) :=
  isRightAdjointOn_id_iff F G

/-- **A right adjoint exists exactly when every slice has a final object.** -/
theorem exists_isRightAdjointOn_iff :
    (∃ G : D ⟶ C, IsRightAdjointOn F.hom (𝟙 _) G.hom) ↔
      ∀ d : D.obj _⦋0⦌, ∃ v : (overObjects F.hom d) _⦋0⦌, SSet.IsHomTerminal _ v := by
  refine ⟨fun ⟨G, _, _, _, h⟩ d => (h d).imp fun _ hv => hv.1, fun h => ?_⟩
  have := C.property
  have := D.property
  obtain ⟨G, hG⟩ := exists_adjunction_of_overObjects F fun d => (h d).imp fun v hv =>
    have := quasicategory_overObjects F.hom d
    (isStronglyFinal_iff_isHomTerminal v).2 hv
  exact ⟨G, isRightAdjointOn_id_iff_adjunction.2 hG⟩

/-- **For functors of categories** the right adjoints on all values are the right adjoints. -/
theorem isRightAdjointOn_nerveMap_iff {A B : Type u} [Category.{v} A] [Category.{v} B] {L : A ⥤ B}
    {R : B ⥤ A} : IsRightAdjointOn (nerveMap L) (𝟙 _) (nerveMap R) ↔ Nonempty (L ⊣ R) :=
  (isRightAdjointOn_id_iff (nerveQCatMap L) (nerveQCatMap R)).trans
    AdjunctionSanity.nonempty_adjunction_nerve_iff

/-- The right adjoint of a Galois connection is a right adjoint on all values. -/
theorem isRightAdjointOn_galois {P Q : Type u} [Preorder P] [Preorder Q] {l : P → Q} {r : Q → P}
    (gc : GaloisConnection l r) : IsRightAdjointOn (nerveMap gc.monotone_l.functor) (𝟙 (nerve Q))
      (nerveMap gc.monotone_u.functor) :=
  isRightAdjointOn_nerveMap_iff.2 ⟨gc.adjunction⟩

/-- **Restriction of presheaves** along a functor is right adjoint to their left Kan extension. -/
theorem isRightAdjointOn_restriction {A B : Type u} [SmallCategory A] [SmallCategory B]
    (f : A ⥤ B) : IsRightAdjointOn (nerveMap (f.op.lan : (Aᵒᵖ ⥤ Type u) ⥤ Bᵒᵖ ⥤ Type u)) (𝟙 _)
      (nerveMap ((Functor.whiskeringLeft _ _ _).obj f.op)) :=
  isRightAdjointOn_nerveMap_iff.2 ⟨f.op.lanAdjunction _⟩

/-- The least element is no right adjoint of the identity, though it maps to every value. -/
theorem not_isRightAdjointOn_least :
    ¬ IsRightAdjointOn (nerveMap (monotone_id (α := Fin 2)).functor) (𝟙 (nerve (Fin 2)))
      (nerveMap (monotone_const (α := Fin 2) (c := (0 : Fin 2))).functor) := fun h => by
  obtain ⟨adj⟩ := isRightAdjointOn_nerveMap_iff.1 h
  exact absurd (leOfHom (adj.homEquiv 1 1 (𝟙 _))) (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- The values of a right adjoint `G` at `T` are those of `T` followed by `G`. -/
theorem isRightAdjointOn_iff_of_adjunction (adj : InfinityCat.Adjunction F G) {X : SSet.{u}}
    {T : X ⟶ D.obj} {R : X ⟶ C.obj} :
    IsRightAdjointOn F.hom T R ↔ AreNaturallyEquivalent R (T ≫ G.hom) :=
  isRightAdjointOn_iff adj T R

/-- Right adjoints on values compose. -/
theorem isRightAdjointOn_comp (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') {X : SSet.{u}} {T : X ⟶ E.obj} {R : X ⟶ D.obj}
    {S : X ⟶ C.obj} (hR : IsRightAdjointOn F'.hom T R) (hS : IsRightAdjointOn F.hom R S) :
    IsRightAdjointOn (F.hom ≫ F'.hom) T S :=
  isRightAdjointOn_comp_adjunction adj adj' hR hS

/-- **The right adjoint on the values of a functor is unique** up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isRightAdjointOn {X C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {π : C ⟶ D} {T : X ⟶ D} {R R' : X ⟶ C} (h : IsRightAdjointOn π T R)
    (h' : IsRightAdjointOn π T R') : AreNaturallyEquivalent R R' :=
  LanglandsTheory.areNaturallyEquivalent_of_isRightAdjointOn (areNaturallyEquivalent_refl T) h h'

/-- A right adjoint on values has at each object the value of a right adjoint. -/
theorem isRightAdjointValueAt_of_isRightAdjointOn {X C D : SSet.{u}} {π : C ⟶ D} {T : X ⟶ D}
    {R : X ⟶ C} (h : IsRightAdjointOn π T R) (x : X _⦋0⦌) :
    IsRightAdjointValueAt π (T.app _ x) (R.app _ x) := by
  obtain ⟨ε, -, -, h⟩ := h
  obtain ⟨v, hv, hb, -⟩ := h x
  exact ⟨v, hv, hb⟩

/-- On a single value a right adjoint is the value of a right adjoint there. -/
theorem isRightAdjointOn_const_iff {C D : SSet.{u}} {π : C ⟶ D} {d : D _⦋0⦌} {c : C _⦋0⦌} :
    IsRightAdjointOn π (SSet.const d : Δ[0] ⟶ D) (SSet.const c) ↔ IsRightAdjointValueAt π d c := by
  refine ⟨fun h => by simpa only [InfinityCat.const_app_zero] using
    isRightAdjointValueAt_of_isRightAdjointOn h (stdSimplex.obj₀Equiv.symm 0), fun ⟨v, hv, hb⟩ =>
      ⟨overObjects.homotopy (SSet.yonedaEquiv.symm v), ?_, overObjects.ι₁_homotopy _, fun x => ?_⟩⟩
  · rw [overObjects.ι₀_homotopy, ← hb, ← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp]
  · rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero]
    exact ⟨v, hv, hb, by rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const x) (𝟙 _),
      id_whiskerRight, Category.id_comp]⟩

/-- **A right adjoint on some values need not extend to all**: the inclusion of `1` in `{0, 1}` has
one at `1` and none on both values. -/
theorem isRightAdjointOn_one_and_forall_not :
    let π := nerveMap (monotone_const (α := Fin 1) (c := (1 : Fin 2))).functor
    IsRightAdjointOn π (SSet.const (nerveEquiv.symm 1) : Δ[0] ⟶ _)
        (SSet.const (nerveEquiv.symm 0)) ∧ ∀ R, ¬ IsRightAdjointOn π (𝟙 _) R := by
  intro π
  have key (d : Fin 2) (c : Fin 1) :
      IsRightAdjointValueAt π (nerveEquiv.symm d) (nerveEquiv.symm c) ↔ 1 ≤ d :=
    (isRightAdjointValueAt_nerveMap_iff_isGreatest _ d c).trans
      ⟨fun h => h.1, fun h => ⟨h, fun p _ => (Subsingleton.elim p c).le⟩⟩
  refine ⟨isRightAdjointOn_const_iff.2 ((key 1 0).2 le_rfl), fun R h => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, nerveEquiv.symm c =
      R.app (op ⦋0⦌) (nerveEquiv.symm 0 : (nerve (Fin 2)) _⦋0⦌) :=
    ⟨_, nerveEquiv.symm_apply_apply _⟩
  exact absurd ((key 0 c).1 (hc ▸ isRightAdjointValueAt_of_isRightAdjointOn h _)) (by decide)

/-- The right adjoint of the identity is the identity. -/
theorem isRightAdjointOn_id {X D : SSet.{u}} [Quasicategory D] {T R : X ⟶ D} :
    IsRightAdjointOn (𝟙 D) T R ↔ AreNaturallyEquivalent R T := by
  let Q : SSet.QCat.{u} := ⟨D, inferInstance⟩
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory (𝟙 Q) (𝟙 Q)).2
    ⟨Bicategory.Adjunction.id Q⟩
  exact isRightAdjointOn_iff adj T R

end RightAdjoint

section Tensor

open InfinityCat.Operators

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on a prestack as a symmetric monoidal infinity-category. -/
abbrev sheaves [Quasicategory (DGAlgebra k)] (Z : Prestack k) :
    SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, isSymmetricMonoidal_sheaves Z⟩

/-- The sheaves on a prestack form an infinity-category. -/
instance quasicategory_qcoh (Z : Prestack k) :
    Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
  have := (isSymmetricMonoidal_sheaves Z).isCoCartesianFibration.1
  quasicategory_fibre (Prestack.qcohProj Z) _

variable {X : SSet.{u + 1}} {Z : Prestack k} {x y z t : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {Q T U : X ⟶ Prestack.QCoh Z}

/-- **The functor `F ↦ Q F ⊗ x` exists and is unique** up to natural equivalence. -/
theorem exists_isTensorWith_iff (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (Q : X ⟶ Prestack.QCoh Z) :
    ∃ T, IsTensorWith x Q T ∧ ∀ T', IsTensorWith x Q T' ↔ AreNaturallyEquivalent T T' :=
  exists_isTensorWith_and_unique x Q

/-- **The structure sheaf is a unit**: `Q ⊗ O` is `Q`. -/
theorem isTensorWith_structureSheaf_iff :
    IsTensorWith (Prestack.structureSheaf Z) Q T ↔ AreNaturallyEquivalent T Q :=
  have hZ := isSymmetricMonoidal_sheaves Z
  ⟨fun h => h.unit hZ (Prestack.isUnitVertex_structureSheaf Z), fun h =>
    (isTensorWith_structureSheaf_right Q).congr hZ (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _) h.symm⟩

/-- `O ⊗ x` is `x`. -/
theorem isTensorWith_const_structureSheaf :
    IsTensorWith x (SSet.const (Prestack.structureSheaf Z) : X ⟶ Prestack.QCoh Z)
      (SSet.const x) :=
  isTensorWith_structureSheaf_left x

/-- The tensor product of two sheaves is symmetric. -/
theorem isTensorWith_comm :
    IsTensorWith x (SSet.const y) T ↔ IsTensorWith y (SSet.const x) T :=
  have h := isSymmetricMonoidal_sheaves Z
  ⟨fun hT => hT.comm h, fun hT => hT.comm h⟩

/-- The tensor product is associative: `(Q ⊗ x) ⊗ y` is `Q ⊗ (x ⊗ y)`. -/
theorem isTensorWith_assoc (h : IsTensorWith x Q T) (h' : IsTensorWith y T U)
    (hz : IsTensorWith y (SSet.const x : X ⟶ Prestack.QCoh Z) (SSet.const z)) :
    IsTensorWith z Q U :=
  h.assoc (isSymmetricMonoidal_sheaves Z) h' hz

/-- Pullback of sheaves commutes with tensor products. -/
theorem isTensorWith_pullback {Z' : Prestack k} (f : Z' ⟶ Z) (h : IsTensorWith x Q T) :
    IsTensorWith ((Prestack.underlyingPullback f).app _ x) (Q ≫ Prestack.underlyingPullback f)
      (T ≫ Prestack.underlyingPullback f) :=
  have := quasicategory_dgAlgebra k
  h.pullback (isCoCartesianFamily_moduleFamilyProj k) f

/-- The values of `F ↦ Q F ⊗ x` are tensor products of sheaves. -/
theorem isTensorOf_of_isTensorWith (h : IsTensorWith x Q T) (a : X _⦋0⦌) :
    IsTensorOf (Prestack.qcohProj Z) ![(Q.app _ a).1, x.1] (T.app _ a).1 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  let C := sheaves Z
  have hb : IsTensorOf C.proj ![(G₀.app _ (W.app _ a)).1, (G₁.app _ (W.app _ a)).1]
      (F.app _ (W.app _ a)).1 := by
    have key {α : SSet.Edge (NFin.pt.{u + 1} 2) (NFin.pt 1)} {G}
        (hG : IsAssociatedFunctor C.proj α G) :
        ∃ e : SSet.Edge (W.app _ a).1 (G.app _ (W.app _ a)).1, IsCoCartesianEdge C.proj e.edge ∧
          C.proj.app _ e.edge = α.edge :=
      let ⟨g, g₁, g₀, hp, hg⟩ := hG.exists_isCoCartesianEdge (W.app _ a)
      ⟨Edge.mk g g₁ g₀, hg, hp⟩
    exact ⟨_, Fin.forall_fin_two.2 ⟨key hG₀, key hG₁⟩, key hF⟩
  obtain ⟨_, e₀⟩ := h₀.exists_edge a
  obtain ⟨_, e₁⟩ := h₁.exists_edge a
  obtain ⟨_, e⟩ := hT.exists_edge a
  obtain ⟨φ₀⟩ := nonempty_iso_of_invertible e₀
  obtain ⟨φ₁⟩ := nonempty_iso_of_invertible e₁
  obtain ⟨φ⟩ := nonempty_iso_of_invertible e
  rw [InfinityCat.const_app_zero] at φ₁
  obtain ⟨ψ⟩ := (isTensorOf_pair_iff (C := C)).1 hb
  let V := underlyingToColours C
  exact (isTensorOf_pair_iff (C := C)).2
    ⟨(V.mapIso φ).symm ≪≫ ψ ≪≫ tensorIso (V.mapIso φ₀) (V.mapIso φ₁)⟩

/-- **Products of single sheaves** are their tensor products in the symmetric monoidal
infinity-category of sheaves. -/
theorem isTensorWith_const_iff_isTensorOf :
    IsTensorWith x (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _) (SSet.const t) ↔
      IsTensorOf (Prestack.qcohProj Z) ![y.1, x.1] t.1 := by
  have := quasicategory_dgAlgebra k
  let C := sheaves Z
  have key {t : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
      (ht : IsTensorWith x (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _) (SSet.const t)) :
      IsTensorOf C.proj ![y.1, x.1] t.1 := by
    simpa only [InfinityCat.const_app_zero] using
      isTensorOf_of_isTensorWith ht (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨key, fun ht => ?_⟩
  obtain ⟨T, h₀, hT⟩ := exists_isTensorWith_iff x (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _)
  obtain ⟨s, rfl⟩ : ∃ s, T = SSet.const s :=
    ⟨SSet.yonedaEquiv T, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨φ⟩ := (isTensorOf_pair_iff (C := C)).1 (key h₀)
  obtain ⟨ψ⟩ := (isTensorOf_pair_iff (C := C)).1 ht
  have : (underlyingToColours C).IsEquivalence := isEquivalence_underlyingToColours C
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (C := C)
    ((underlyingToColours C).preimageIso (φ ≪≫ ψ.symm))
  exact (hT _).2 (areNaturallyEquivalent_const_of_edge e he)

/-- The tensor product with a zero sheaf is zero. -/
theorem isZeroVertex_of_isTensorWith (hx : IsZeroVertex (Prestack.QCoh Z : SSet.{u + 1}) x)
    (h : IsTensorWith x Q T) (a : X _⦋0⦌) :
    IsZeroVertex (Prestack.QCoh Z : SSet.{u + 1}) (T.app _ a) :=
  h.isZeroVertex hx a

/-- On the point the structure sheaf is not equivalent to the zero sheaf. -/
theorem not_areNaturallyEquivalent_zeroSheaf [Nontrivial k] :
    ¬ AreNaturallyEquivalent (SSet.const (Prestack.zeroSheaf (Prestack.point k)))
      (SSet.const (Prestack.structureSheaf (Prestack.point k)) : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
  fun h => by
    obtain ⟨_, he⟩ := h.exists_edge (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨φ⟩ := nonempty_iso_of_invertible he
    rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero] at φ
    exact Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso φ.symm
      (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex
        (Prestack.isUnitVertex_structureSheaf _))

/-- On the point `O ⊗ O` is not the zero sheaf. -/
theorem not_isTensorWith_zeroSheaf [Nontrivial k] :
    ¬ IsTensorWith (X := (Δ[0] : SSet.{u + 1})) (Prestack.structureSheaf (Prestack.point k))
      (SSet.const (Prestack.structureSheaf (Prestack.point k)))
      (SSet.const (Prestack.zeroSheaf (Prestack.point k))) := fun h =>
  not_areNaturallyEquivalent_zeroSheaf (isTensorWith_structureSheaf_iff.1 h)

end Tensor

section Point

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}
  {Q : X ⟶ Prestack.QCoh Z} {c : X ⟶ Prestack.QCoh (Prestack.point k)}

/-- A functor that reads `Q` at the point is the fibre of `Q` at every point of `Z`. -/
theorem areNaturallyEquivalent_fibre (h : IsPullbackToPoint Q c) (z : Prestack.point k ⟶ Z) :
    AreNaturallyEquivalent c (Q ≫ Prestack.underlyingPullback z) :=
  IsPullbackToPoint.areNaturallyEquivalent h z

/-- **For `Z` a point the functor that reads `Q` is the pullback of `Q` to the point.** -/
theorem isPullbackToPoint_iff_fibre (hZ : SSet.trivialFibrations Z.proj)
    (z : Prestack.point k ⟶ Z) :
    IsPullbackToPoint Q c ↔ AreNaturallyEquivalent c (Q ≫ Prestack.underlyingPullback z) := by
  refine ⟨fun h => areNaturallyEquivalent_fibre h z, fun h => ?_⟩
  obtain ⟨-, -, G, -, hG⟩ := Prestack.isEquivalence_underlyingPullback_toPoint Z hZ
  have hQ : IsPullbackToPoint Q (Q ≫ G) := by simpa [IsPullbackToPoint] using hG.comp_left Q
  exact ((h.trans (areNaturallyEquivalent_fibre hQ z).symm).comp_right _).trans hQ

/-- On the point, reading at the point is being naturally equivalent. -/
theorem isPullbackToPoint_point_iff {Q : X ⟶ Prestack.QCoh (Prestack.point k)} :
    IsPullbackToPoint Q c ↔ AreNaturallyEquivalent c Q := by
  rw [IsPullbackToPoint, show Prestack.toPoint (Prestack.point k) = 𝟙 _ from
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl), Prestack.underlyingPullback_id,
    Category.comp_id]

/-- The structure sheaf of every prestack is read by that of the point. -/
theorem isPullbackToPoint_const_structureSheaf :
    IsPullbackToPoint (SSet.const (Prestack.structureSheaf Z) : X ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf (Prestack.point k))) :=
  isPullbackToPoint_structureSheaf Z

/-- The zero sheaf does not read the structure sheaf at the point. -/
theorem not_isPullbackToPoint_zeroSheaf {k : Type u} [CommRing k] [Algebra ℚ k] [Nontrivial k] :
    ¬ IsPullbackToPoint
      (SSet.const (Prestack.structureSheaf (Prestack.point k)) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (SSet.const (Prestack.zeroSheaf (Prestack.point k))) := fun hp =>
  not_areNaturallyEquivalent_zeroSheaf (isPullbackToPoint_point_iff.1 hp)

/-- **To read a functor is more than to have its values**: a map from `O` to `O` that is zero has
the values of the identity, which does not read it. -/
theorem exists_not_isPullbackToPoint_of_app_eq [Nontrivial k] :
    ∃ c Q : (Δ[1] : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
      (∀ a : (Δ[1] : SSet.{u + 1}) _⦋0⦌, c.app _ a = Q.app _ a) ∧ ¬ IsPullbackToPoint Q c := by
  obtain ⟨c, Q, h, hn⟩ := TwistedValues.exists_not_areNaturallyEquivalent_of_app_eq (k := k)
  exact ⟨c, Q, h, fun hp => hn (isPullbackToPoint_point_iff.1 hp)⟩

/-- **To read a functor is more than to have its fibres at the points over `k`**: on `Spec R` the
zero functor does not read the structure sheaf, even where `Spec R` has no such point. -/
theorem not_isPullbackToPoint_spec {k : Type u} [Field k] [CharZero k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) [Nontrivial R.1.zeroHomology] :
    ¬ IsPullbackToPoint (SSet.const (Prestack.structureSheaf (Prestack.Spec ((toAnimated k).app _
        (algebraVertex R)))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (SSet.const (Prestack.zeroSheaf (Prestack.point k))) := fun h => by
  have hz := (Prestack.isZeroVertex_underlyingPullback_iff (Prestack.toPoint
    (Prestack.Spec ((toAnimated k).app _ (algebraVertex R)))) _).2 fun _ =>
      (Prestack.isZeroVertex_qcoh_iff _ _).1 (Prestack.isZeroVertex_zeroSheaf (Prestack.point k)) _
  obtain ⟨_, he⟩ := h.exists_edge (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨φ⟩ := nonempty_iso_of_invertible he
  rw [const_comp, InfinityCat.const_app_zero, InfinityCat.const_app_zero] at φ
  obtain ⟨c, hc, ⟨e⟩⟩ := exists_isTwistedCohomology_structureSheaf_spec R
  obtain ⟨e'⟩ := hc.nonempty_equiv
  have := (e.symm.trans e').subsingleton_congr.2
    ⟨((isZero_hoObj hz).of_iso φ.symm).eq_of_src⟩
  exact not_subsingleton _ this

/-- **Some sheaf on two points is read by no functor.** -/
theorem exists_not_isPullbackToPoint_twoPoints [Nontrivial k] :
    ∃ s : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌,
      ∀ c, ¬ IsPullbackToPoint (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ _) c :=
  exists_forall_not_isPullbackToPoint

end Point

section Twisted

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **On the point `Γ(pt, Q ⊗ O)` is `Q`.** -/
theorem isTwistedCohomology_point_iff {X : SSet.{u + 1}}
    {Q c : X ⟶ Prestack.QCoh (Prestack.point k)} :
    IsTwistedCohomology Q (Prestack.structureSheaf (Prestack.point k)) 0 c ↔
      AreNaturallyEquivalent c Q := by
  have hp : Prestack.underlyingPullback (Prestack.toPoint (Prestack.point k)) = 𝟙 _ := by
    rw [show Prestack.toPoint (Prestack.point k) = 𝟙 _ from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl), Prestack.underlyingPullback_id]
  refine isTwistedCohomology_iff.trans ⟨fun ⟨T, c₀, hT, hR, hc⟩ => ?_, fun h =>
    ⟨Q, c, isTensorWith_structureSheaf_right Q, ?_, ⟨Iso.refl _⟩⟩⟩
  · rw [hp] at hR
    exact (areNaturallyEquivalent_iff_vertexIso.2 hc).symm.trans
      ((isRightAdjointOn_id.1 hR).trans (isTensorWith_structureSheaf_iff.1 hT))
  · rw [hp]
    exact isRightAdjointOn_id.2 h

/-- On the point, where there is nothing to integrate, `Γ(pt, Q ⊗ x)[n]` is `Q ⊗ x` shifted
by `n`. -/
theorem isTwistedCohomology_point_shift {X : SSet.{u + 1}}
    {Q c : X ⟶ Prestack.QCoh (Prestack.point k)}
    {x : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    IsTwistedCohomology Q x n c ↔ ∃ T, IsTensorWith x Q T ∧
      IsShift ((ihom X).obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) n
        (homVertexEquiv _ _ T) (homVertexEquiv _ _ c) := by
  have hp : Prestack.underlyingPullback (Prestack.toPoint (Prestack.point k)) = 𝟙 _ := by
    rw [show Prestack.toPoint (Prestack.point k) = 𝟙 _ from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl), Prestack.underlyingPullback_id]
  refine isTwistedCohomology_iff.trans
    ⟨fun ⟨T, c₀, hT, hR, hc⟩ => ⟨c₀, ?_, hc⟩, fun ⟨T, hT, hc⟩ => ⟨T, T, hT, ?_, hc⟩⟩
  · rw [hp] at hR
    obtain ⟨T₀, -, h⟩ := exists_isTensorWith_iff x Q
    exact (h _).2 (((h _).1 hT).trans (isRightAdjointOn_id.1 hR).symm)
  · rw [hp]
    exact isRightAdjointOn_id.2 (areNaturallyEquivalent_refl _)

/-- On the point `Γ(pt, O ⊗ x)` is `x`, for every complex `x`. -/
theorem isTwistedCohomology_point_twist {X : SSet.{u + 1}}
    (x : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    IsTwistedCohomology (SSet.const (Prestack.structureSheaf (Prestack.point k)) : X ⟶ _) x 0
      (SSet.const x) :=
  isTwistedCohomology_point_shift.2 ⟨_, isTensorWith_const_structureSheaf, ⟨Iso.refl _⟩⟩

/-- On the point `Γ(pt, O ⊗ O)` is `O`. -/
theorem isTwistedCohomology_structureSheaf :
    IsTwistedCohomology
      (SSet.const (Prestack.structureSheaf (Prestack.point k)) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf (Prestack.point k)) 0
      (SSet.const (Prestack.structureSheaf (Prestack.point k))) :=
  isTwistedCohomology_point_iff.2 (areNaturallyEquivalent_refl _)

/-- On the point `Γ(pt, O ⊗ O)` is not the zero sheaf. -/
theorem not_isTwistedCohomology_zeroSheaf [Nontrivial k] :
    ¬ IsTwistedCohomology
      (SSet.const (Prestack.structureSheaf (Prestack.point k)) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf (Prestack.point k)) 0
      (SSet.const (Prestack.zeroSheaf (Prestack.point k))) := fun h =>
  not_areNaturallyEquivalent_zeroSheaf (isTwistedCohomology_point_iff.1 h)

/-- **A twist that sees one of two points**: for the sheaf `x` that is `O` at one of two points and
zero at the other, `Γ(Z, Q ⊗ x)` is the fibre of `Q` at the first. -/
theorem exists_isTwistedCohomology_twoPoints_iff (b : Bool) :
    ∃ x : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌, ∀ {X : SSet.{u + 1}}
      {Q : X ⟶ Prestack.QCoh (twoPointPrestack k)} {c : X ⟶ Prestack.QCoh (Prestack.point k)},
      IsTwistedCohomology Q x 0 c ↔ AreNaturallyEquivalent c
        (Q ≫ Prestack.underlyingPullback (twoPointPrestack.sect k b)) := by
  obtain ⟨z, hz⟩ := LanglandsTheory.RankOne.exists_isZeroVertex_point (k := k)
  obtain ⟨x, hx, rfl⟩ := exists_sheaf_twoPoints b (Prestack.structureSheaf (Prestack.point k)) z
  exact ⟨x, isTwistedCohomology_twoPoints_iff hx hz⟩

/-- **The cohomology is the right adjoint of pullback from the point**: with such an adjoint `Γ`,
`Γ(Z, Q ⊗ x)[n]` is `Γ` of `Q ⊗ x` shifted by `n`. -/
theorem isTwistedCohomology_iff_globalSections {X : SSet.{u + 1}} {Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Z} {c : X ⟶ Prestack.QCoh (Prestack.point k)}
    {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    IsTwistedCohomology Q x n c ↔ ∃ T c₀, IsTensorWith x Q T ∧
      AreNaturallyEquivalent c₀ (T ≫ Γ) ∧
        IsShift ((ihom X).obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) n
          (homVertexEquiv _ _ c₀) (homVertexEquiv _ _ c) :=
  isTwistedCohomology_iff_of_isLeftAdjoint hΓ

/-- With a right adjoint `Γ` of pullback from the point `Γ(Z, Q ⊗ O)` is `Γ` of `Q`. -/
theorem isTwistedCohomology_structureSheaf_iff {X : SSet.{u + 1}} {Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Z} {c : X ⟶ Prestack.QCoh (Prestack.point k)}
    {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ) :
    IsTwistedCohomology Q (Prestack.structureSheaf Z) 0 c ↔ AreNaturallyEquivalent c (Q ≫ Γ) :=
  isTwistedCohomology_structureSheaf_iff_of_isLeftAdjoint hΓ

/-- **Value: the cohomology of the structure sheaf on `Spec R`** has `H₀(R)` as its classes of
degree zero. -/
theorem exists_isTwistedCohomology_spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ c, IsTwistedCohomology (SSet.const (Prestack.structureSheaf
          (Prestack.Spec ((toAnimated k).app _ (algebraVertex R)))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
        (Prestack.structureSheaf _) 0 (SSet.const c) ∧
      Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶ hoObj c) ≃
        R.1.zeroHomology) :=
  exists_isTwistedCohomology_structureSheaf_spec R

/-- **On the affine line the cohomology of the structure sheaf is not that of the point**, though it
is the structure sheaf of the point that pulls back to it. -/
theorem not_isTwistedCohomology_affineLine [Nontrivial k] :
    ¬ IsTwistedCohomology (SSet.const (Prestack.structureSheaf (Prestack.Spec ((toAnimated k).app _
        (algebraVertex (polynomialDGAlgebra k 1))))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf _) 0 (SSet.const (Prestack.structureSheaf (Prestack.point k))) :=
  not_isTwistedCohomology_line

/-- **The cohomology is unique** up to natural equivalence. -/
theorem isTwistedCohomology_iff_of_isTwistedCohomology {X : SSet.{u + 1}} {Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Z} {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c c' : X ⟶ Prestack.QCoh (Prestack.point k)} (h : IsTwistedCohomology Q x n c) :
    IsTwistedCohomology Q x n c' ↔ AreNaturallyEquivalent c c' :=
  TwistedValues.isTwistedCohomology_iff_areNaturallyEquivalent h

/-- **The cohomology exists** where pullback from the point has a right adjoint. -/
theorem exists_isTwistedCohomology_of_isLeftAdjoint {X : SSet.{u + 1}} {Z : Prestack k}
    {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    (Q : X ⟶ Prestack.QCoh Z) (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c := by
  obtain ⟨T, hT, -⟩ := exists_isTensorWith_iff x Q
  obtain ⟨y, hy⟩ := exists_isShift_of_isStableCategory
    (isStableCategory_ihom X (TwistedValues.isStableCategory_point (k := k))) n
    (homVertexEquiv _ _ (T ≫ Γ))
  exact ⟨(homVertexEquiv _ _).symm y, (isTwistedCohomology_iff_globalSections hΓ).2
    ⟨T, T ≫ Γ, hT, areNaturallyEquivalent_refl _, by rwa [Equiv.apply_symm_apply]⟩⟩

/-- **The number shifts the values**: those for `n` are the shifts by `n` of those for `0`. -/
theorem isShift_of_isTwistedCohomology {X : SSet.{u + 1}} {Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Z} {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c c' : X ⟶ Prestack.QCoh (Prestack.point k)} (h : IsTwistedCohomology Q x 0 c)
    (h' : IsTwistedCohomology Q x n c') (a : X _⦋0⦌) :
    IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n (c.app _ a) (c'.app _ a) :=
  TwistedValues.isShift_app_of_isTwistedCohomology h h' a

/-- **The cohomology is a corepresented functor**: if `x` has the inverse `x'` and `P` is left
adjoint to `Q`, then `F ↦ Γ(Z, Q F ⊗ x)[n]` is right adjoint to `V ↦ P (π^* V ⊗ x'[-n])`, for `π`
the map from `Z` to the point. -/
theorem isTwistedCohomology_iff_isLeftAdjoint {D : SSet.{u + 1}} [Quasicategory D] {Z : Prestack k}
    {Q : D ⟶ Prestack.QCoh Z} {c : D ⟶ Prestack.QCoh (Prestack.point k)}
    {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    {x x' y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    {n : ℤ} (hy : IsShift (Prestack.QCoh Z : SSet.{u + 1}) (-n) x' y)
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hΨ : IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint Z)) Ψ)
    {P : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ D} (hP : InfinityCat.IsLeftAdjoint P Q) :
    IsTwistedCohomology Q x n c ↔ InfinityCat.IsLeftAdjoint (Ψ ≫ P) c :=
  TwistedValues.isTwistedCohomology_iff_isLeftAdjoint hΓ hx hy hΨ hP

/-- **Along maps** the cohomology is that of the pullbacks: `Q F` is pulled back along `p` and `x`
along `χ`. -/
theorem isTwistedCohomology_maps_iff {X : SSet.{u + 1}} {Y A Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Y} {x : (Prestack.QCoh A : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} (p : Z ⟶ Y) (χ : Z ⟶ A) :
    IsTwistedCohomology Q x n c p χ ↔
      IsTwistedCohomology (Q ≫ Prestack.underlyingPullback p)
        ((Prestack.underlyingPullback χ).app _ x) n c :=
  isTwistedCohomology_iff.symm

/-- **Along a point `y` of `Y`** the cohomology of `Q` is the fibre of `Q` at `y`. -/
theorem isTwistedCohomology_fibre_iff {X : SSet.{u + 1}} {Y A : Prestack k}
    {Q : X ⟶ Prestack.QCoh Y} {c : X ⟶ Prestack.QCoh (Prestack.point k)}
    (y : Prestack.point k ⟶ Y) (a : Prestack.point k ⟶ A) :
    IsTwistedCohomology Q (Prestack.structureSheaf A) 0 c y a ↔
      AreNaturallyEquivalent c (Q ≫ Prestack.underlyingPullback y) := by
  have h : (Prestack.underlyingPullback a).app _ (Prestack.structureSheaf A) =
      Prestack.structureSheaf (Prestack.point k) := Subtype.ext (Prestack.pullback_structureSheaf a)
  rw [isTwistedCohomology_maps_iff, h, isTwistedCohomology_point_iff]

end Twisted

section Crystals

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X N : ClassicalPrestack k}

/-- The D-modules on a space: quasi-coherent sheaves on its de Rham prestack. -/
abbrev dModules (N : ClassicalPrestack k) : SSet.{u + 1} :=
  Prestack.QCoh N.deRham

/-- A D-module on a space. -/
abbrev DModule (N : ClassicalPrestack k) : Type (u + 1) :=
  dModules N _⦋0⦌

omit [Algebra ℚ k] in
/-- Maps of spaces. -/
abbrev SpaceMap (N N' : ClassicalPrestack k) :=
  N.toBasedCategory ⥤ᵇ N'.toBasedCategory

/-- The pullback of a D-module along a map of spaces. -/
abbrev along {N' : ClassicalPrestack k} (f : SpaceMap N N') (e : DModule N') : DModule N :=
  (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap f)).app _ e

/-- Pullback of half-twisted D-modules along a map to the gerbe of square roots of the line. -/
abbrev halfTwistedPullback {L : StackLine X} (p : SpaceMap N (squareRootGerbe L)) :
    (halfTwisted L : SSet.{u + 1}) ⟶ dModules N :=
  (halfTwisted L).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap p)

/-- The classes of degree zero in the values of a functor to complexes. -/
abbrev degreeZero {D : SSet.{u + 1}} (c : D ⟶ Prestack.QCoh (Prestack.point k)) :
    hoFunctor.obj D ⥤ Type (u + 1) :=
  (hoFunctor.map c).toFunctor ⋙
    coyoneda.obj (op (hoObj (Prestack.structureSheaf (Prestack.point k))))

/-- **The vacuum coefficient in the source's form**: half-twisted D-modules are pulled back to `N`
along `p` and the exponential D-module along `χ`. -/
theorem isTwistedCohomology_coefficient_iff {L : StackLine X}
    (p : SpaceMap N (squareRootGerbe L)) (χ : SpaceMap N (ClassicalPrestack.affineLine k))
    {e : DModule (ClassicalPrestack.affineLine k)} {n : ℤ}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)} :
    IsTwistedCohomology (halfTwisted L).ι e n c (ClassicalPrestack.deRhamMap p)
        (ClassicalPrestack.deRhamMap χ) ↔
      IsTwistedCohomology (halfTwistedPullback p) (along χ e) n c :=
  isTwistedCohomology_maps_iff _ _

/-- **The coefficient of half-twisted D-modules is corepresented.**  Let `p` map a space `N` to the
gerbe of square roots of a line, `χ` be a function on `N` and `e` a D-module on the affine line with
inverse `e'`.  If the partial left adjoint of `p^*` has the value `P` at `χ^* e'[-n]`, then the maps
from `P` to `F` are the classes of degree zero in `Γ_dR(N, p^* F ⊗ χ^* e)[n]`, naturally in `F`. -/
theorem nonempty_corepresentableBy_coefficient {L : StackLine X}
    (p : SpaceMap N (squareRootGerbe L)) (χ : SpaceMap N (ClassicalPrestack.affineLine k))
    {e e' : DModule (ClassicalPrestack.affineLine k)}
    (he : IsTensorWith e' (SSet.const e : Δ[0] ⟶ _) (SSet.const (Prestack.structureSheaf _)))
    {n : ℤ} {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsTwistedCohomology (halfTwistedPullback p) (along χ e) n c)
    {y : DModule N} (hy : IsShift (dModules N) (-n) (along χ e') y)
    {P : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {a : SSet.Edge y ((halfTwistedPullback p).app _ P)}
    (ha : InfinityCat.IsUniversalArrow (halfTwistedPullback p) a) :
    Nonempty ((degreeZero c).CorepresentableBy (hoObj P)) := by
  have hpull := isTensorWith_pullback (ClassicalPrestack.deRhamMap χ) he
  rw [const_comp, const_comp, show (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app
    _ (Prestack.structureSheaf _) = Prestack.structureSheaf _ from
      Subtype.ext (Prestack.pullback_structureSheaf _)] at hpull
  exact TwistedValues.nonempty_corepresentableBy_of_isTwistedCohomology hpull hy hc ha

/-- **Where `N` is a point there is nothing to integrate**: `Γ_dR(N, Q ⊗ O)` is `Q` read at it. -/
theorem isTwistedCohomology_deRham_iff_isPullbackToPoint [N.p.IsEquivalence]
    (hN : Function.Surjective N.p.obj) {Y : SSet.{u + 1}} {Q : Y ⟶ dModules N}
    {c : Y ⟶ Prestack.QCoh (Prestack.point k)} :
    IsTwistedCohomology Q (Prestack.structureSheaf N.deRham) 0 c ↔ IsPullbackToPoint Q c :=
  TwistedValues.isTwistedCohomology_iff_isPullbackToPoint (N.trivialFibrations_deRham_proj hN)

open AlgebraicGeometry ClassicalLanglands HopfAlgebra in
/-- **For a torus the vacuum coefficient is the fibre at a point.**  There `Bun_N` is a point, so
the coefficient of half-twisted D-modules exists and reads their pullback at it. -/
theorem exists_isTwistedCohomology_torus {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hP : Function.Injective P.torus)
    {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {X : ClassicalPrestack k} {L : StackLine X}
    (p : SpaceMap (bunUnipotentStack P.toBorelTorus C F) (squareRootGerbe L))
    (χ : SpaceMap (bunUnipotentStack P.toBorelTorus C F) (ClassicalPrestack.affineLine k))
    {e : DModule (ClassicalPrestack.affineLine k)} (he : IsExponentialCrystal e) :
    ∃ c, IsTwistedCohomology (halfTwistedPullback p) (along χ e) 0 c ∧
      IsPullbackToPoint (halfTwistedPullback p) c := by
  have hN := TwistedValues.trivialFibrations_deRham_bunUnipotentStack hP (C := C) (F := F)
  obtain ⟨c, hc⟩ := TwistedValues.exists_isPullbackToPoint hN (halfTwistedPullback p)
  obtain ⟨i⟩ := he.1.nonempty_iso_structureSheaf hN χ
  exact ⟨c, (TwistedValues.isTwistedCohomology_iff_of_iso i).2
    ((TwistedValues.isTwistedCohomology_iff_isPullbackToPoint hN).2 hc), hc⟩

open AlgebraicGeometry ClassicalLanglands HopfAlgebra in
/-- **For a torus the coefficient in the source's form** exists and is the fibre at a point. -/
theorem exists_coefficient_torus {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hP : Function.Injective P.torus)
    {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {X : ClassicalPrestack k} {L : StackLine X}
    (p : SpaceMap (bunUnipotentStack P.toBorelTorus C F) (squareRootGerbe L))
    (χ : SpaceMap (bunUnipotentStack P.toBorelTorus C F) (ClassicalPrestack.affineLine k))
    {e : DModule (ClassicalPrestack.affineLine k)} (he : IsExponentialCrystal e) :
    ∃ c, IsTwistedCohomology (halfTwisted L).ι e 0 c (ClassicalPrestack.deRhamMap p)
        (ClassicalPrestack.deRhamMap χ) ∧ IsPullbackToPoint (halfTwistedPullback p) c :=
  let ⟨c, h, h'⟩ := exists_isTwistedCohomology_torus hP p χ he
  ⟨c, (isTwistedCohomology_coefficient_iff p χ).2 h, h'⟩

omit [Algebra ℚ k] in
/-- A reduced algebra has one point of the double point. -/
theorem nonempty_unique_doublePoint (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    Nonempty (Unique ((coyoneda.obj (op (CommAlgCat.of k (DualNumber k)))).obj R)) :=
  have h (f : CommAlgCat.of k (DualNumber k) ⟶ R) : f.hom DualNumber.eps = 0 :=
    hR.eq_zero _ ⟨2, by rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
  ⟨{ default := CommAlgCat.ofHom ((Algebra.ofId k R).comp (TrivSqZeroExt.fstHom k k k))
     uniq := fun f => CommAlgCat.hom_ext (DualNumber.algHom_ext ((h f).trans (h _).symm)) }⟩

/-- **De Rham cohomology does not see nilpotent functions**: that of the double point `Spec k[ε]` is
the cohomology of a point. -/
theorem isTwistedCohomology_deRham_doublePoint :
    let N : ClassicalPrestack k := .ofFunctor (coyoneda.obj (op (CommAlgCat.of k (DualNumber k))))
    IsTwistedCohomology (SSet.const (Prestack.structureSheaf N.deRham) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf N.deRham) 0
      (SSet.const (Prestack.structureSheaf (Prestack.point k))) :=
  (TwistedValues.isTwistedCohomology_iff_isPullbackToPoint
    (TwistedValues.trivialFibrations_deRham_ofFunctor _ nonempty_unique_doublePoint)).2
      isPullbackToPoint_const_structureSheaf

end Crystals

end LanglandsStatement.TwistedCohomologySanity

end
