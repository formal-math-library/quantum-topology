import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.LanglandsStatement.PerverseCrystal
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# Sheaves on the local Hecke stacks, on the Beilinson–Drinfeld Grassmannian

A sheaf on the local Hecke stack of `n + 1` points is a family of modules on its dg points.  The
Grassmannian is a torsor over that stack: its first bundle is trivialised.  Pullback gives a crystal
on the gerbe of square roots over the Grassmannian, a half-twisted D-module if the sheaf is
half-twisted.  Its perversity and its support are what is asked of a Satake functor.

## Main definitions

* `LanglandsStatement.grassmannianRestriction`: the crystal on the Grassmannian of a sheaf on
  the local Hecke stack, its pullback along `RootedGrassmannianPoint.toHeckeSpace`;
* `LanglandsStatement.fibreRestriction`: that on the affine Grassmannian at a rational point;
* `LanglandsStatement.orbitPoints`, `orbitClosurePoints`: Schubert cells and Schubert varieties;
* `LanglandsStatement.IsPerverseOnGrassmannian`, `IsSimpleOfWeightAt`, `IsDeltaAtUnit`: the
  conditions asked of the values of a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory SSet

namespace LanglandsStatement

open FactorisationOperation

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)

/-- The colour of the local Hecke space of `n + 1` points. -/
abbrev heckeColour : FactorisationColour.{u + 1} :=
  FactorisationColour.whole n true

namespace RootedGrassmannianPoint

/-- Forgetting the trivialisation of the first bundle. -/
def toRooted : (grassmannianGerbe k H X n).obj ⥤ RootedChainPoint.{u, u + 1} k H X where
  obj A := A.obj.point
  map f := f.hom.hom

lemma toRooted_toBase :
    toRooted k H X n ⋙ RootedChainPoint.toBase k H X =
      ((Functor.const _).obj (identity (heckeColour n))).prod' (grassmannianGerbe k H X n).p := by
  refine CategoryTheory.Functor.ext (fun A => Prod.ext A.obj.operation_eq rfl) fun A B f => ?_
  refine Prod.ext ?_ ?_
  · change f.hom.hom.chain.operation = _
    rw [f.hom.operation_eq, prod_comp, prod_comp, eqToHom_fst, eqToHom_fst]
    simp
    rfl
  · change f.hom.hom.chain.map = _
    rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
    simp
    rfl

lemma toHeckeSpace_fac :
    (lift (SSet.const (ComposableArrows.mk₀ (identity (heckeColour n))))
        ((fibreProduct (grassmannianGerbe k H X n).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _)) ≫ reducedChains =
      ((fibreProduct (grassmannianGerbe k H X n).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫ nerveMap (toRooted k H X n)) ≫
        nerveMap (RootedChainPoint.toBase k H X) := by
  ext d ⟨⟨σ, A⟩, h⟩
  change Functor.prod' ((Functor.const _).obj (identity (heckeColour n)))
    ((animatedAlgebras.reducedPiZero k).app d A) =
      σ ⋙ toRooted k H X n ⋙ RootedChainPoint.toBase k H X
  rw [toRooted_toBase, show (animatedAlgebras.reducedPiZero k).app d A =
    σ ⋙ (grassmannianGerbe k H X n).p from h.symm]
  rfl

/-- The quotient map from the Grassmannian `LG/L⁺G` to the local Hecke stack `L⁺G\LG/L⁺G`, with
square roots on both sides and on de Rham prestacks: it forgets the trivialisation of the first
bundle. The curve is any proper scheme over a field and the group any affine one of finite type; the
source has a smooth curve and a reductive group.

See more: glc-ii-kac-moody-fle p.23 ; zhu-intro-affine-grassmannians p.40 ; glc-i-construction-functor p.10
Convention: the quotient map of `LG/L⁺G` to `L⁺G\LG/L⁺G` over the powers of the curve, from the gerbe of roots on the Grassmannian, on de Rham prestacks, into the total space of the local Hecke spaces over the operations and animated algebras. -/
def toHeckeSpace : (ClassicalPrestack.deRham (grassmannianGerbe k H X n)).points ⟶
    (automorphicPoints k H X).left :=
  let G := grassmannianGerbe k H X n
  let ι := (fibreProduct G.pointsProjection (animatedAlgebras.reducedPiZero k)).ι
  pullback.lift
    (lift (SSet.const (ComposableArrows.mk₀ (identity (heckeColour n)))) (ι ≫ snd _ _))
    (ι ≫ fst _ _ ≫ nerveMap (toRooted k H X n))
    (toHeckeSpace_fac k H X n)

lemma toHeckeSpace_toAlgebras :
    toHeckeSpace k H X n ≫ automorphicPoints.toAlgebras k H X =
      (ClassicalPrestack.deRham (grassmannianGerbe k H X n)).proj :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

lemma toHeckeSpace_toOperation :
    toHeckeSpace k H X n ≫ automorphicPoints.toOperation k H X =
      SSet.const (ComposableArrows.mk₀ (identity (heckeColour n))) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

end RootedGrassmannianPoint

/-- The single part of the tuple of one colour. -/
noncomputable def singlePart (c : FactorisationColour.{u + 1}) :
    SubOperation FactorisationOperad.toFinPtd
      (ComposableArrows.mk₀ (FactorisationOperad.single c)) :=
  ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩

lemma leaves_singlePart (c : FactorisationColour.{u + 1}) : (singlePart c).leaves.card = 1 := by
  refine Finset.card_eq_one.2 ⟨(0 : Fin 1), ?_⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun a _ => Subsingleton.elim (α := Fin 1) a _⟩
  exact SubOperation.mem_leaves.2 rfl

variable [CharZero k]

/-- The dg points of the Grassmannian as points over the part of the identity operation. -/
def grassmannianParts :
    (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) : SSet.{u + 1}) ⟶
      partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) :=
  let G := grassmannianGerbe k H X n
  let ι := (Prestack.dgPoints (ClassicalPrestack.deRham G)).ι
  pullback.lift
    (SSet.const (ComposableArrows.mk₀ (singlePart (heckeColour n))))
    (pullback.lift (ι ≫ fst _ _ ≫ RootedGrassmannianPoint.toHeckeSpace k H X n) (ι ≫ snd _ _) (by
      rw [Category.assoc, Category.assoc, RootedGrassmannianPoint.toHeckeSpace_toAlgebras]
      ext d ⟨x, hx⟩
      exact hx))
    (by
      simp only [Category.assoc, pullback.lift_fst_assoc,
        RootedGrassmannianPoint.toHeckeSpace_toOperation]
      rfl)

variable {k H X n}

/-- The modules on the dg points of the Grassmannian of a section over the Hecke colour lie over
the algebras, one in number, with coCartesian edges. -/
lemma grassmannianRestriction_mem
    {s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection _ (pullback.snd _ _) (moduleFamilyProj k) _ s) :
    ((homVertexEquiv _ _ (grassmannianParts k H X n ≫ s), NFin.pt.{u + 1} 1) :
      ((ihom (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
        SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
      (Prestack.QCohTensor (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).obj _ := by
  refine Prestack.vertex_mem_QCohTensor _ _ _ ?_ ?_ fun e => ?_
  · have h := congrArg (grassmannianParts k H X n ≫ · ≫ fst _ _) hs.1
    simp only [Category.assoc, moduleFamilyProj, lift_fst, partPoints.base] at h ⊢
    rw [h, grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd]
  · have h := congrArg (grassmannianParts k H X n ≫ · ≫ snd _ _) hs.1
    simp only [Category.assoc, moduleFamilyProj, lift_snd, partPoints.base] at h ⊢
    rw [h, grassmannianParts]
    erw [pullback.lift_fst_assoc]
    refine (SSet.const_comp _ _).trans ?_
    exact congrArg SSet.const (ComposableArrows.ext₀ (congrArg FinPtd.of (leaves_singlePart _)))
  · rw [NatTrans.comp_app_apply]
    exact hs.2 _ (Subsingleton.elim (α := Fin 1) _ _)

/-- **The sheaf on the Grassmannian of a sheaf on the local Hecke stack** of `n + 1` points: its
pullback along the quotient map `LG/L⁺G → L⁺G\LG/L⁺G`.  It is a crystal on the `μ₂`-gerbe of square
roots of the determinant line, and the crystals there on which `μ₂` acts by the sign are by
definition the half-twisted D-modules on the Grassmannian.  A half-twisted sheaf goes to one of
them, so this is the forgetful functor of the spherical category on objects.

See more: glc-ii-kac-moody-fle p.23 ; glc-i-construction-functor p.10
Convention: a vertex of the sheaves on the local Hecke spaces over the tuple of one colour of Hecke kind, half-twisted or not; the crystal lives on the Grassmannian with square roots of the relative determinant; the source's case is a smooth curve and a reductive group. -/
def grassmannianRestriction (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) :
    (Prestack.QCoh (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) : SSet.{u + 1}) _⦋0⦌ :=
  match M, hM with
  | ⟨_, _, hs⟩, rfl => ⟨⟨_, grassmannianRestriction_mem hs⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- A crystal on the gerbe of square roots over the Grassmannian of `n + 1` points is a **perverse
sheaf on the Grassmannian**.  The group is any affine one of finite type; the source's is reductive.

See more: zhu-intro-affine-grassmannians p.71 ; zhu-intro-affine-grassmannians p.72 ; glc-i-construction-functor p.10
Convention: crystals on the gerbe of roots, with `!`-pullback, in place of ℓ-adic sheaves, so their structure crystal is the dualising sheaf, and for the trivial group and one point `O[-1]` is perverse on the curve; only perversity is asked, neither equivariance nor local acyclicity over the power of the curve. -/
def IsPerverseOnGrassmannian [SmoothOfRelativeDimension 1 X.hom] [IsAlgClosed k]
    (N : (Prestack.QCoh (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsPerverse (grassmannianGerbe k H X n) N

/-- The labelled point is the rational point `x`. -/
def RootedGrassmannianPoint.IsAt (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ObjectProperty (grassmannianGerbe k H X 0).obj :=
  fun A => ∀ i, A.obj.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k A.obj.point.chain.algebra)) ≫ x

omit [CharZero k] in
/-- A base change of a point at `x` is at `x`. -/
lemma RootedGrassmannianPoint.IsAt.of_hom {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {A B : (grassmannianGerbe k H X 0).obj} (φ : A ⟶ B) (h : RootedGrassmannianPoint.IsAt x A) :
    RootedGrassmannianPoint.IsAt x B := fun i => by
  rw [φ.hom.hom.chain.points_eq i, h, ← Category.assoc]
  refine congrArg (· ≫ x) ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom ?_))
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- **The `μ₂`-gerbe of square roots of the determinant line on the affine Grassmannian at a
rational point**: the part over the point of the gerbe on the Grassmannian of one point.  The
source's case is a smooth curve and a reductive group.

See more: glc-ii-kac-moody-fle p.16 ; zhu-intro-affine-grassmannians p.40 ; glc-i-construction-functor p.10
Convention: not the affine Grassmannian itself but its gerbe of roots, on which the half-twisted crystals live, so a root is part of a point and over `k` every point of the Grassmannian has one up to isomorphism; the points are those whose labelled point is the constant point. -/
def grassmannianGerbeAt (x : testScheme (CommAlgCat.of k k) ⟶ X) : ClassicalPrestack k :=
  (grassmannianGerbe k H X 0).restrictPoints (RootedGrassmannianPoint.IsAt x)
    RootedGrassmannianPoint.IsAt.of_hom

/-- The pullback of a sheaf on the local Hecke stack of one point to the affine Grassmannian at
a rational point.  As on the whole Grassmannian, it is a crystal on the gerbe of square roots, which
is by definition a half-twisted D-module if `μ₂` acts by the sign.

See more: glc-i-construction-functor p.10 ; zhu-intro-affine-grassmannians p.39
Convention: a crystal on the gerbe of roots over the affine Grassmannian at the point, since Hecke functors need the half twist (GLC I, Remark 1.1.6); what is restricted to the fibre `Gr_x` of `Gr_X` is a sheaf, by `!`-pullback; the source's case is a smooth curve and a reductive group. -/
def fibreRestriction (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (Prestack.QCoh (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
      SSet.{u + 1}) _⦋0⦌ :=
  (ClassicalPrestack.dmodPullback (ClassicalPrestack.restrictPointsι _ _ _)).app _
    (grassmannianRestriction M hM)

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- The **Schubert cell** `Gr_l` of a dominant cocharacter `l` in the affine Grassmannian at `x`:
the points `(x, E, β)` of relative position `l`.

See more: zhu-intro-affine-grassmannians p.24
Convention: as the set of its `k`-points and not as a subscheme; they determine it as a reduced one, since `k` is algebraically closed; for a cocharacter that is not dominant the set is empty; the source's case is a smooth curve and a reductive group. -/
def orbitPoints (x : testScheme (CommAlgCat.of k k) ⟶ X) (l : Λ →+ ℤ) :
    Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)) :=
  {A | A.points 0 = x ∧ P.IsDominant l ∧ A.HasPosition (𝟙 _) P l}

/-- The **Schubert variety** `Gr_{≤ l}` of a dominant cocharacter `l` in the affine Grassmannian at
`x`: the points `(x, E, β)` whose relative position is at most `l` in the dominance order.

See more: zhu-intro-affine-grassmannians p.24
Convention: only `k`-points, as a set and not with the reduced scheme structure, which they determine since `k` is algebraically closed; defined as that union of orbits rather than as a topological closure; for a cocharacter that is not dominant the set is empty; in characteristic zero, where the coroots of the dominance order are defined; the source's case is a smooth curve and a reductive group. -/
def orbitClosurePoints (x : testScheme (CommAlgCat.of k k) ⟶ X) (l : Λ →+ ℤ) :
    Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)) :=
  {A | P.IsDominant l ∧ ∃ μ, P.DominanceLE μ l ∧ A ∈ orbitPoints P x μ}

/-- The rational points of the gerbe over a set of points of the affine Grassmannian. -/
def pointsOver (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (S : Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k))) :
    Set (grassmannianGerbeAt (H := H) x).obj :=
  {A | ∃ e : A.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k,
    A.obj.obj.toGrassmannianPoint.map e.hom ∈ S}

/-- The pullback to the affine Grassmannian at `x` is the half-twisted **intersection cohomology
sheaf** `IC_l` of a dominant cocharacter `l`: among the half-twisted crystals the simple perverse
one whose support is the Schubert variety of `l`.  As the pullback of a sheaf on `L⁺G\LG/L⁺G` it is
equivariant for `L⁺G`, and the simple objects among the equivariant ones are these.  The source's
case is a smooth curve and a reductive group.

See more: glc-i-construction-functor p.10 ; zhu-intro-affine-grassmannians p.24 ; zhu-intro-affine-grassmannians p.58
Convention: false if `l` is not dominant; the closure is `orbitClosurePoints`, the union of the orbits of the dominant cocharacters below; zero on the orbit means supported in the rest of it; half-twisted crystals on the gerbe of roots, with `!`-pullback: a root of the determinant line makes it `IC_l` on `Gr`; the rest of the closure is closed; half-twisted (GLC I, 1.1.6) means that `-1` acts by `-1`, the line is that of GLC II, 1.1.4; named as the simple perverse one with that support, `L⁺G`-equivariant as `M` is on `L⁺G\LG/L⁺G`; no holonomicity is asked, which follows from the equivariance; the half twist is asked of `M` on the local Hecke stack, not of its pullback. -/
def IsSimpleOfWeightAt (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) (l : Λ →+ ℤ) : Prop :=
  P.IsDominant l ∧ IsSimplePerverse _ (fibreRestriction M hM x) ∧
    IsSupportedIn _ (fibreRestriction M hM x) (pointsOver x (orbitClosurePoints P x l)) ∧
    ¬ IsSupportedIn _ (fibreRestriction M hM x)
      (pointsOver x (orbitClosurePoints P x l \ orbitPoints P x l)) ∧ IsHalfTwisted M

/-- The pullback to the affine Grassmannian at `x` is the delta crystal at the unit.

See more: glc-ii-kac-moody-fle p.23 ; zhu-intro-affine-grassmannians p.63 ; glc-i-construction-functor p.10
Convention: on the gerbe of roots; the unit with a root is any rational point of position zero; the source's case is a smooth curve and a reductive group. -/
def IsDeltaAtUnit (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) : Prop :=
  ∃ b ∈ pointsOver x (orbitPoints P x 0), IsDeltaCrystal _ b (fibreRestriction M hM x)

end LanglandsStatement

end
