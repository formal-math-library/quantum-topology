import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.LanglandsStatement.RootedGlobalChain.Sanity
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsTheory.HalfTwist.BundleWitness
import Canon.Lemmas.LanglandsTheory.HalfTwist.FreeNegation
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.DetLineExists
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.UnitSection
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.ReductiveEquivalence
import Canon.Lemmas.LanglandsStatement.CutSigns
import Canon.Lemmas.LanglandsStatement.GlobalDgPoints
import Canon.Lemmas.LanglandsStatement.GlobalTupleExamples
import Canon.Lemmas.LanglandsStatement.GroundChain
import Canon.Lemmas.LanglandsStatement.HeckeTwist.ForgottenLoops
import Canon.Lemmas.LanglandsStatement.MarkedCrystals
import Canon.Lemmas.LanglandsStatement.OperationMaps
import Canon.Lemmas.LanglandsStatement.ReducedGround
import Canon.Lemmas.LanglandsStatement.UntwistedColour

/-!
# Tests for the sheaves on the automorphic spaces over the operations of Hecke actions

* An endomorphism of a chain on the curve with roots is a loop of dg points, and this loop changes
  signs exactly if the endomorphism changes those of all roots.
* Every bundle with marked points and a root has sheaves with homology there, and the crystals on
  these bundles are sheaves.  The structure sheaves form a section over all tuples.
* A map of sheaves over an operation is at each chain of modifications a map from the tensor product
  of the modules of the inputs to that of the output.  For a connected reductive group maps compose.
* For a connected reductive group the sheaves over a tuple are all coCartesian sections at the
  points over its positions.  Over the module without labels they are the crystals on the bundles
  with roots.  On D-modules on bundles the changes of signs act trivially.
* The family is full on its objects and has objects over every tuple. A map in it lies over the
  operation of the chains at which it has modules. A sheaf whose value along a change of signs is
  constant at the ground ring is not in it, be it on the curve or at a colour.
* The half-twisted crystals on bundles are in the family, by their values at the bundle and root of
  each chain; for a reductive group these are all sheaves over the module without labels.  The
  determinant line has its family.
* The restrictions to colours and to scalars keep the modules at these positions and their maps.
-/

noncomputable section

namespace LanglandsStatement.GlobalFamilySanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory
open LanglandsSpectral (globalProjection localOperations localAlgebras)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} {n : ℕ}

/-! ### Points and their chains -/

/-- A simplex of dg points of the global spaces. -/
abbrev DgPoint (hχ : IsDetRatio @χ) (n : ℕ) : Type (u + 1) :=
  (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋n⦌

/-- Its chains. -/
abbrev DgPoint.chains (e : DgPoint hχ n) : ComposableArrows (HeckeChain χ hχ) n :=
  (globalAutomorphicPoints.toChains χ hχ).app _
    ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e)

/-- Its operations. -/
abbrev DgPoint.operations (e : DgPoint hχ n) : ComposableArrows HeckeOperation.{u} n :=
  (globalOperations χ hχ).app _ e

/-- Its dg algebras. -/
abbrev DgPoint.algebras (e : DgPoint hχ n) : (DGAlgebra k) _⦋n⦌ :=
  (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e

/-- The morphism of chains that a morphism of chains on the curve is. -/
abbrev onCurve (hχ : IsDetRatio @χ) {A B : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ B) :
    ComposableArrows (HeckeChain χ hχ) 1 :=
  ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ hχ)).map f)

/-- The chains that chains on discs over colours are. -/
abbrev onDiscs (hχ : IsDetRatio @χ) (B : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n) :
    ComposableArrows (HeckeChain χ hχ) n :=
  B ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight

variable (k) in
/-- The ground field as a dg algebra. -/
abbrev ground : (DGAlgebra k) _⦋0⦌ :=
  algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

/-- The reduced quotient of `π₀` of a dg algebra. -/
abbrev reducedQuotient (R : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) : ComposableArrows _ 0).left

/-- The modules have no homology in a degree. -/
abbrev HomologyVanishes (v : (moduleFamily k) _⦋0⦌) (n : ℤ) : Prop :=
  ∀ i, ((tupleOf v).obj i).toDGModule.HomologyVanishes n

/-! ### Changes of signs -/

omit [Algebra.FiniteType k H] in
/-- The change of all signs is the only endomorphism of a chain that counts as one. -/
theorem isNegation_iff {A : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ A) :
    RootedGlobalChain.IsNegation f ↔ f = RootedGlobalChain.Sanity.negEnd A := by
  refine ⟨fun ⟨hc, hr⟩ => ?_, ?_⟩
  · refine RootedGlobalChain.Hom.ext' hc fun {D c} h h' => AddMonoidHom.ext fun x => ?_
    exact (hr h (RootedGlobalChain.eq_of_eq_lift_id h') x).trans
      ((SquareRootPoint.Hom.root (RootedGlobalChain.castPoint _)).map_neg x).symm
  · rintro rfl
    refine ⟨rfl, fun {D c} h e x => ?_⟩
    show (((gerbeNeg L).hom.app (A.rootPoint D) ≫
      RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h) :
        A.rootPoint D ⟶ A.rootPoint c)).root x = _
    exact (SquareRootPoint.comp_root _ _ x).trans
      ((SquareRootPoint.Hom.root (RootedGlobalChain.castPoint e)).map_neg x)

/-- The chain of a loop, if it is that of an endomorphism of a chain on the curve, is that of one
endomorphism only. -/
theorem onCurve_injective {A B : RootedGlobalChain.{u, u + 1} L} {f : A ⟶ A} {g : B ⟶ B}
    (h : onCurve hχ f = onCurve hχ g) : A = B ∧ HEq f g := by
  obtain rfl : A = B := Collage.left.inj (congrArg (fun z : ComposableArrows _ 1 => z.obj 0) h)
  have h₁ := Functor.congr_hom h (homOfLE (Nat.zero_le 1) : (0 : Fin 2) ⟶ 1)
  refine ⟨rfl, heq_of_eq ?_⟩
  have h₂ : (Collage.inclLeft (P := partMaps χ hχ)).map f = eqToHom rfl ≫
      (Collage.inclLeft (P := partMaps χ hχ)).map g ≫ eqToHom rfl := h₁
  rw [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
  exact h₂

/-- For every dg algebra and every chain with roots over its reduced quotient an endomorphism of the
chain over the identity of its operation and algebra is a loop of dg points, and this loop changes
signs exactly if the endomorphism changes those of all roots. -/
theorem exists_loop_iff (R : (DGAlgebra k) _⦋0⦌) {A : RootedGlobalChain.{u, u + 1} L}
    (hA : A.chain.algebra = reducedQuotient R) (f : A ⟶ A)
    (hf : (RootedGlobalChain.toBase L).map f = 𝟙 _) :
    ∃ e : DgPoint hχ 1, e.chains = onCurve hχ f ∧ e.algebras = (DGAlgebra k).σ 0 R ∧
      (IsGlobalNegationLoop χ hχ e ↔ f = RootedGlobalChain.Sanity.negEnd A) := by
  obtain ⟨e, he, hz, hR⟩ := exists_globalLoop (χ := χ) (hχ := hχ) R hA f hf
  refine ⟨e, he, hR, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨-, -, B, g, hg, h⟩
    obtain ⟨rfl, h'⟩ := onCurve_injective (he.symm.trans h)
    obtain rfl := eq_of_heq h'
    exact (isNegation_iff f).1 hg
  · exact ⟨eq_σ_δ_of_eq_σ hz, eq_σ_δ_of_eq_σ hR, A, f, (isNegation_iff f).2 h, he⟩

/-- **Every chain with roots has a loop that changes their signs**, at every dg algebra with the
algebra of the chain as reduced quotient. -/
theorem exists_negationLoop (R : (DGAlgebra k) _⦋0⦌) {A : RootedGlobalChain.{u, u + 1} L}
    (hA : A.chain.algebra = reducedQuotient R) :
    ∃ e : DgPoint hχ 1, IsGlobalNegationLoop χ hχ e ∧ e.chains.left = .left A := by
  obtain ⟨e, he, -, h⟩ := exists_loop_iff (hχ := hχ) R hA (RootedGlobalChain.Sanity.negEnd A)
    (toBase_map_eq_id (RootedGlobalChain.Sanity.toChain_negEnd A))
  exact ⟨e, h.2 rfl, congrArg ComposableArrows.left he⟩

/-- The endomorphism keeps the root at a bundle of the chain. -/
def KeepsRoot {A : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ A)
    (c : GlobalCut A.chain.operation) : Prop :=
  ∀ (h : c = c.lift f.chain.operation) (x : A.root c), (f.root h).root x = x

/-- The endomorphism changes the sign of the root at a bundle of the chain. -/
def NegatesRoot {A : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ A)
    (c : GlobalCut A.chain.operation) : Prop :=
  ∀ (h : c = c.lift f.chain.operation) (x : A.root c), (f.root h).root x = -x

/-- Where an endomorphism of a chain keeps the root at some bundle, `2` is invertible and that root
is not zero, it is no change of signs: all roots of the chain have to change theirs. -/
theorem not_isGlobalNegationLoop_of_kept_root (e : DgPoint hχ 1)
    {A : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ A) (c : GlobalCut A.chain.operation)
    (h2 : IsUnit (2 : (bunStack X (hopfGroup k H)).p.obj (A.chain.cutBundle c.1 c.2)))
    [Nontrivial (A.root c)] (hf : KeepsRoot f c) (he : e.chains = onCurve hχ f) :
    ¬ IsGlobalNegationLoop χ hχ e := by
  rintro ⟨-, -, B, g, hg, h⟩
  obtain ⟨rfl, h'⟩ := onCurve_injective (he.symm.trans h)
  obtain rfl := eq_of_heq h'
  obtain ⟨x, hx⟩ := exists_ne (0 : A.root c)
  have hc : c = c.lift f.chain.operation := by
    rw [hg.1]
    exact (Subtype.ext c.1.lift_id).symm
  have e : x = -x := (hf hc x).symm.trans (hg.2 hc rfl x)
  refine hx ((h2.smul_eq_zero).1 ?_)
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.1 e

variable [CharZero k]

/-- The condition of the family is not empty: some loops change signs. -/
theorem exists_isGlobalNegationLoop (hχ : IsDetRatio @χ) :
    ∃ e : DgPoint hχ 1, IsGlobalNegationLoop χ hχ e := by
  obtain ⟨A, -, hA⟩ := exists_groundChain L
    ⟨HeckeActionOperad.moduleObject.{u + 1} 0, HeckeActionOperad.moduleObject 0, 𝟙 _⟩ Fin.elim0
  exact (exists_negationLoop (ground k) hA).imp fun _ h => h.1

/-- One Hecke colour acts on the module at a point of the curve, which gives a bundle before and a
bundle after the modification. To change the sign of the root before it alone is a loop, but no
change of signs. -/
theorem exists_one_sign (x : testScheme (reducedQuotient (ground k)) ⟶ X) :
    ∃ (A : RootedGlobalChain.{u, u + 1} L) (f : A ⟶ A) (c d : GlobalCut A.chain.operation)
      (e : DgPoint hχ 1), e.chains = onCurve _ f ∧ NegatesRoot f c ∧ KeepsRoot f d ∧
        ¬ IsGlobalNegationLoop χ hχ e := by
  obtain ⟨A, hρ, hA⟩ := exists_groundChain L GlobalCutFixtures.oneStep.{u + 1} fun _ => x
  obtain ⟨⟨ρ, R, x, t, r, h₁, h₂⟩, N, hN, q, hq⟩ := A
  obtain rfl : ρ = GlobalCutFixtures.oneStep.{u + 1} := hρ
  obtain rfl : R = reducedGround k := hA
  let A : RootedGlobalChain.{u, u + 1} L := ⟨⟨_, _, x, t, r, h₁, h₂⟩, N, hN, q, hq⟩
  let c : GlobalCut A.chain.operation := ⟨GlobalCutFixtures.before GlobalCutFixtures.oneStep, rfl⟩
  let d : GlobalCut A.chain.operation := ⟨GlobalCutFixtures.after GlobalCutFixtures.oneStep, rfl⟩
  have hd : d ∉ ({c} : Set _) := fun h =>
    GlobalCutFixtures.before_ne_after (congrArg Subtype.val h).symm
  let f := A.changeSigns {c}
  obtain ⟨e, he, -⟩ := exists_globalLoop (hχ := hχ) (ground k) (A := A) rfl f (toBase_map_eq_id rfl)
  refine ⟨A, f, c, d, e, he, A.changeSigns_of_mem rfl, A.changeSigns_of_notMem hd, ?_⟩
  have := A.nontrivial_root d
  exact not_isGlobalNegationLoop_of_kept_root e f d
    (isUnit_two_reducedGround k) (A.changeSigns_of_notMem hd) he

/-! ### The bundle and root of a point -/

variable (L n) in
/-- A simplex of dg points of the bundles with roots. -/
abbrev RootPoint : Type (u + 1) :=
  (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋n⦌

/-- Its dg algebras. -/
abbrev RootPoint.algebras (z : RootPoint L n) : (DGAlgebra k) _⦋n⦌ :=
  (Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ z

/-- Its bundles with roots. -/
abbrev RootPoint.bundles (z : RootPoint L n) : ComposableArrows (SquareRootPoint L) n :=
  z.1.1.1.1

/-- A simplex of dg points over the identity of the module without labels. -/
abbrev IdentityPoint (hχ : IsDetRatio @χ) (n : ℕ) : Type (u + 1) :=
  (bunIdentityPoints χ hχ) _⦋n⦌

/-- Its dg points. -/
abbrev IdentityPoint.dgPoint (y : IdentityPoint hχ n) : DgPoint hχ n :=
  (pullback.snd _ (globalOperations χ hχ)).app _ y

/-- Its bundles and roots. -/
abbrev IdentityPoint.root (y : IdentityPoint hχ n) : RootPoint L n :=
  (bunIdentityPoint χ hχ).app _ y

omit [CharZero k] in
/-- The bundle and root of a point over a chain with roots are those at its one cut, over the same
dg algebra. -/
theorem bunIdentityPoint_root (y : IdentityPoint hχ 0) {A : RootedGlobalChain.{u, u + 1} L}
    (hy : y.dgPoint.chains = ComposableArrows.mk₀ (.left A)) :
    deRhamPointObject (squareRootGerbe L) y.root =
        A.rootPoint (GlobalCut.start A.chain.operation) ∧
      y.root.algebras = y.dgPoint.algebras := by
  have key : ∀ (c : HeckeChain χ hχ) (_ : c = .left A) (h : HeckeChain.IsBunLevel χ hχ c),
      HeckeChain.rootPoint χ hχ c h = A.rootPoint (GlobalCut.start A.chain.operation) := by
    rintro _ rfl h
    rfl
  exact ⟨key _ (congrArg ComposableArrows.left hy) (bunIdentityPoints.isBunLevel χ hχ y 0),
    ConcreteCategory.congr_hom (NatTrans.congr_app (bunIdentityPoint_algebra χ hχ) _) y⟩

omit [CharZero k] in
/-- **Along an arrow of chains with roots** the bundle and root go by the map of the arrow at the
one cut, over the same map of dg algebras. -/
theorem bunIdentityPoint_arrow (y : IdentityPoint hχ 1) {A B : RootedGlobalChain.{u, u + 1} L}
    {f : A ⟶ B} (hy : y.dgPoint.chains = onCurve hχ f) :
    (∃ h : GlobalCut.start A.chain.operation =
        (GlobalCut.start B.chain.operation).lift f.chain.operation,
      y.root.bundles = ComposableArrows.mk₁ (f.root h)) ∧
      y.root.algebras = y.dgPoint.algebras := by
  have key : ∀ (c : ComposableArrows (HeckeChain χ hχ) 1) (_ : c = onCurve hχ f)
      (hlev : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i)),
      ∃ h : GlobalCut.start A.chain.operation =
          (GlobalCut.start B.chain.operation).lift f.chain.operation,
        (HeckeChain.IsBunLevel χ hχ).lift c hlev ⋙ HeckeChain.bunRoots χ hχ =
          ComposableArrows.mk₁ (f.root h) := by
    rintro _ rfl hlev
    exact ⟨GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours (hlev 0).1).1 _ _,
      ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)⟩
  exact ⟨key _ hy (bunIdentityPoints.isBunLevel χ hχ y),
    ConcreteCategory.congr_hom (NatTrans.congr_app (bunIdentityPoint_algebra χ hχ) _) y⟩

omit [CharZero k] in
/-- Every chain with roots over the identity of the module without labels is one of a point, over
every dg algebra with its algebra as reduced quotient. -/
theorem exists_identityPoint (R : (DGAlgebra k) _⦋0⦌) (A : RootedGlobalChain.{u, u + 1} L)
    (hρ : A.chain.operation =
      ⟨HeckeActionOperad.moduleObject 0, HeckeActionOperad.moduleObject 0, 𝟙 _⟩)
    (hA : A.chain.algebra = reducedQuotient R) :
    ∃ y : IdentityPoint hχ 0, y.dgPoint.chains = ComposableArrows.mk₀ (.left A) ∧
      y.root.algebras = R := by
  obtain ⟨e, he, hz, hR⟩ := exists_globalVertex (χ := χ) (hχ := hχ) R (.left A) hA
  have h : ComposableArrows.mk₀ (Operation.identity (π := HeckeActionOperad.toFinPtd)
      (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition) =
        ComposableArrows.mk₀ ((HeckeChain.toBase χ hχ).obj (.left A)).1 :=
    congrArg ComposableArrows.mk₀ (congrArg ModuleOperation.toOperationObj hρ).symm
  obtain ⟨y, -, hy⟩ := exists_pullback_app
    (r₁ := (SSet.const (nerveEquiv.symm (Operation.identity (π := HeckeActionOperad.toFinPtd)
      (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) : Δ[0] ⟶ nerve HeckeOperation.{u}))
    (r₂ := globalOperations χ hχ) (SSet.stdSimplex.obj₀Equiv.symm 0) e
    (h.trans (congrArg Prod.fst hz).symm)
  refine ⟨y, (congrArg DgPoint.chains hy).trans he, ?_⟩
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (bunIdentityPoint_algebra χ hχ) _) y).trans ?_
  exact (congrArg DgPoint.algebras hy).trans hR

omit [CharZero k] in
/-- A change of signs goes to a loop of `-1` of the gerbe of square roots. -/
theorem bunIdentityPoint_loop (e : IdentityPoint hχ 1)
    (he : IsGlobalNegationLoop χ hχ e.dgPoint) : e.root ∈ negLoops L :=
  bunIdentityPoint_mem_negLoops χ hχ e he

/-! ### Sheaves -/

/-- A simplex of sheaves on the global spaces: sheaves over the tuples of a chain, with maps. -/
abbrev AnySimplex (hχ : IsDetRatio @χ) (m : ℕ) : Type (u + 1) :=
  (globalHeckeSheaves χ hχ) _⦋m⦌

namespace AnySimplex

variable {m : ℕ} (x : AnySimplex hχ m)

/-- Its tuples. -/
abbrev tuples : ComposableArrows HeckeActionOperad.{u + 1} m :=
  x.1

/-- A simplex of parts of the tuples with dg points over them. -/
abbrev Part (n : ℕ) : Type (u + 1) :=
  (partPoints (globalOperations χ hχ) x.tuples) _⦋n⦌

variable {x}

/-- The parts. -/
abbrev Part.parts (w : x.Part n) :
    ComposableArrows (SubOperation HeckeActionOperad.toFinPtd x.tuples) n :=
  (pullback.fst (nerveMap (SubOperation.toOperation x.tuples)) (globalOperations χ hχ)).app _ w

/-- The dg points. -/
abbrev Part.dgPoint (w : x.Part n) : DgPoint hχ n :=
  (pullback.snd (nerveMap (SubOperation.toOperation x.tuples)) (globalOperations χ hχ)).app _ w

/-- The modules there. -/
abbrev Part.value (w : x.Part n) : (moduleFamily k) _⦋n⦌ :=
  x.2.1.app _ w

end AnySimplex

/-- A sheaf on the global spaces over a tuple. -/
abbrev AnySheaf (hχ : IsDetRatio @χ) : Type (u + 1) :=
  AnySimplex hχ 0

/-- Its tuple. -/
abbrev AnySheaf.tuple (x : AnySheaf hχ) : HeckeActionOperad.{u + 1} :=
  ComposableArrows.left x.1

/-- **Bundles with marked points**: at each chain on the curve over the identity of a tuple, so at a
bundle with a root and the marked points of the tuple, some sheaf over the tuple has homology. -/
theorem exists_marked_homology {Y : HeckeActionOperad.{u + 1}} (A : RootedGlobalChain.{u, u + 1} L)
    (hρ : A.chain.operation = ⟨Y, Y, 𝟙 Y⟩) (hA : A.chain.algebra = reducedQuotient (ground k)) :
    ∃ (x : AnySheaf hχ) (w : x.Part 0), x.tuple = Y ∧
      w.dgPoint.chains = ComposableArrows.mk₀ (.left A) ∧ ¬ HomologyVanishes w.value 0 := by
  obtain ⟨e, he, hz, hR⟩ := exists_globalVertex (χ := χ) (hχ := hχ) (ground k) (.left A) hA
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 0 := ComposableArrows.mk₀ Y
  let P : SubOperation HeckeActionOperad.toFinPtd σ :=
    ⟨0, 0, 0, le_rfl, le_rfl, ModuleOperation.modulePosition Y⟩
  have hP : (nerveMap (SubOperation.toOperation σ)).app (op ⦋0⦌) (ComposableArrows.mk₀ P) =
      (globalOperations χ hχ).app _ e :=
    (ComposableArrows.ext₀ (congrArg ModuleOperation.toOperationObj hρ).symm).trans
      (congrArg Prod.fst hz).symm
  obtain ⟨w, -, hw⟩ := exists_pullback_app (r₁ := nerveMap (SubOperation.toOperation σ))
    (r₂ := globalOperations χ hχ) (ComposableArrows.mk₀ P) e hP
  refine ⟨slotSheaf χ hχ Y fun _ => GrassmannianValueFixtures.unitModules k, w, rfl,
    (congrArg DgPoint.chains hw).trans he, fun h => ?_⟩
  exact unitModules_not_isZeroInDegree (k := k) ((congrArg (fun R =>
    IsZeroInDegree ((GrassmannianValueFixtures.unitModules k).map.app _ R) 0)
      ((congrArg DgPoint.algebras hw).trans hR)).mp h)

variable (L) in
/-- The bundles with a root and `m` points of the curve. -/
abbrev markedBundles (m : ℕ) : ClassicalPrestack k :=
  (squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))

variable (L) in
/-- A dg point of them. -/
abbrev MarkedPoint (m : ℕ) : Type (u + 1) :=
  (Prestack.dgPoints (markedBundles L m).deRham : SSet.{u + 1}) _⦋0⦌

/-- The point has the root of the chain at its start, the points of the chain and the dg algebra. -/
def MarkedPoint.IsOf {m : ℕ} (z : MarkedPoint L m) (A : RootedGlobalChain.{u, u + 1} L)
    (R : (DGAlgebra k) _⦋0⦌) : Prop :=
  (deRhamPointObject _ z).fst = A.rootPoint (GlobalCut.start A.chain.operation) ∧
    (∃ h : m = A.chain.operation.tgt.size,
      (deRhamPointObject _ z).snd = ⟨A.chain.algebra, fun i => A.chain.points (i.down.cast h)⟩) ∧
    (Prestack.dgPoints.algebra _).app _ z = R

variable (L) in
/-- A crystal on the bundles with a root and `m` points of the curve. -/
abbrev MarkedCrystal (m : ℕ) : Type (u + 1) :=
  (Prestack.QCoh (markedBundles L m).deRham : SSet.{u + 1}) _⦋0⦌

/-- Its module at a point. -/
abbrev MarkedCrystal.value {m : ℕ} (F : MarkedCrystal L m) (z : MarkedPoint L m) :
    (moduleFamily k) _⦋0⦌ :=
  (Prestack.sectionMap (markedBundles L m).deRham F).app _ z

/-- **Sheaves see the marked points**: every crystal on the bundles with a root and `m` points of
the curve gives a sheaf over the module with `m` labels. Its module at a chain is the value of the
crystal at the bundle, the root and the points of the chain. -/
theorem exists_of_markedCrystal {m : ℕ} (F : MarkedCrystal L m) :
    ∃ x : AnySheaf hχ, x.tuple = HeckeActionOperad.moduleObject m ∧
      ∀ (w : x.Part 0) (A : RootedGlobalChain.{u, u + 1} L),
        w.dgPoint.chains = ComposableArrows.mk₀ (.left A) →
          ∃ z : MarkedPoint L m, z.IsOf A w.dgPoint.algebras ∧ w.value = F.value z := by
  obtain ⟨x, hx, h⟩ := exists_sheaf_of_markedCrystal (χ := χ) (hχ := hχ) F
  refine ⟨x, congrArg ComposableArrows.left hx, fun w A hw => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄⟩ := h w A hw
  exact ⟨z, ⟨h₃, h₄, h₂⟩, h₁⟩

/-- **The structure sheaves** over all tuples form a section: along every operation those of the
inputs, pulled back and multiplied, go to that of the output. -/
theorem exists_structureSheaves (hχ : IsDetRatio @χ) :
    ∃ s : nerve HeckeActionOperad.{u + 1} ⟶ globalHeckeSheaves @χ hχ,
      s ≫ globalProjection @χ hχ = 𝟙 _ ∧
        ∀ (Y : HeckeActionOperad.{u + 1})
          (w : AnySimplex.Part (hχ := hχ) (s.app _ (ComposableArrows.mk₀ Y)) 0),
          w.value = (unitSection k).app _ w.dgPoint.algebras := by
  refine ⟨LanglandsTheory.sectionFamilyOf (globalOperations χ hχ) (pullback.snd _ _)
    (LanglandsSpectral.UnitPower.section_ k) (LanglandsSpectral.UnitPower.section_comp_proj k)
    fun e => LanglandsSpectral.UnitPower.isCoCartesianEdge_section e, rfl, fun Y w => ?_⟩
  have h : partPoints.base (globalOperations χ hχ) (pullback.snd _ (toAnimated k))
      (ComposableArrows.mk₀ Y) = (pullback.snd _ _ ≫ pullback.snd _ _) ≫
        lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [partPoints.base, toFinPtd_tuple, comp_lift, Category.comp_id, SSet.comp_const]
    rfl
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (· ≫ LanglandsSpectral.UnitPower.section_ k) h) _) w).trans ?_
  exact (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
    (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj)
      ((unitSection k).app _ w.dgPoint.algebras)).symm

/-! ### Maps of sheaves over an operation -/

/-- A map of sheaves over a map of tuples. -/
abbrev SheafMap (hχ : IsDetRatio @χ) : Type (u + 1) :=
  AnySimplex hχ 1

namespace SheafMap

variable (x : SheafMap hχ)

/-- Its source. -/
abbrev source : AnySheaf hχ :=
  (globalHeckeSheaves χ hχ).δ 1 x

/-- Its target. -/
abbrev target : AnySheaf hχ :=
  (globalHeckeSheaves χ hχ).δ 0 x

/-- Its operation with the output `r`. -/
abbrev operation (r : Fin x.target.tuple.positions) : HeckeOperation.{u} :=
  wholeOperation x.tuples r

/-- The inputs over `r`. -/
abbrev inputs (r : Fin x.target.tuple.positions) : Finset (Fin x.source.tuple.positions) :=
  inputsOver (π := HeckeActionOperad.toFinPtd) x.tuples r

end SheafMap

/-- The part is the identity of one position. -/
def AnySimplex.Part.IsAt {s : AnySheaf hχ} (v : s.Part 0) (i : Fin s.tuple.positions) : Prop :=
  v.parts = ComposableArrows.mk₀ ⟨0, 0, 0, le_rfl, le_rfl, i⟩

/-- The map `m` is one from the tensor product of a tuple of `l` modules over the algebra `R`. -/
def IsFromProduct {a b : (moduleFamily k) _⦋0⦌} (m : SSet.Edge a b) (R : (DGAlgebra k) _⦋0⦌)
    (l : ℕ) : Prop :=
  (moduleFamilyProj k).app _ m.edge = ((DGAlgebra k).σ 0 R, ComposableArrows.mk₁ (allPositions l))

/-- Along every restriction `f` of the point `z` to that of `v` the module of the sheaf at `v` is
the base change of the tuple `a` at the positions that `φ` keeps. -/
def RestrictsTo {m : ℕ} {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') (a : (moduleFamily k) _⦋0⦌)
    (z : DgPoint hχ 0) {s : AnySheaf hχ} (v : s.Part 0) (φ : FinPtd.of.{u + 1} m ⟶ FinPtd.of 1) :
    Prop :=
  ∀ w : SSet.Edge z v.dgPoint, DgPoint.operations (n := 1) w.edge = ComposableArrows.mk₁ f →
    ∃ c : SSet.Edge a v.value, IsCoCartesianEdge (moduleFamilyProj k) c.edge ∧
      (moduleFamilyProj k).app _ c.edge =
        (DgPoint.algebras (n := 1) w.edge, ComposableArrows.mk₁ φ)

/-- The tuple `a` at the point `z` restricts to the modules of the source at the inputs over `r`. -/
def SheafMap.RestrictsToInputs (x : SheafMap hχ) (r : Fin x.target.tuple.positions)
    (z : DgPoint hχ 0) (a : (moduleFamily k) _⦋0⦌) : Prop :=
  ∀ i hi (v : x.source.Part 0), v.IsAt i →
    RestrictsTo (toInput x.tuples r i hi) a z v (onePosition (x.inputs r) i)

/-- The module `b` at the point `z` restricts to that of the target at the output `r`. -/
def SheafMap.RestrictsToOutput (x : SheafMap hχ) (r : Fin x.target.tuple.positions)
    (z : DgPoint hχ 0) (b : (moduleFamily k) _⦋0⦌) : Prop :=
  ∀ v : x.target.Part 0, v.IsAt r → RestrictsTo (toOutput x.tuples r) b z v (allPositions 1)

omit [CharZero k] in
/-- **Maps of sheaves over an operation** are maps from tensor products of pullbacks: at every point
over the operation with an output, so at a chain of modifications, there is a map from a tuple of
modules to a module, where the tuple restricts to the modules of the inputs and the module to that
of the output. -/
theorem exists_map_at (x : SheafMap hχ) (r : Fin x.target.tuple.positions) (z : DgPoint hχ 0)
    (hz : z.operations = ComposableArrows.mk₀ (x.operation r)) :
    ∃ (a b : (moduleFamily k) _⦋0⦌) (m : SSet.Edge a b),
      IsFromProduct m z.algebras (x.inputs r).card ∧
        x.RestrictsToInputs r z a ∧ x.RestrictsToOutput r z b := by
  obtain ⟨a, b, m, h, h₁, h₂⟩ := exists_edge_at x r z hz
  exact ⟨a, b, m, h, fun i hi v hv w hw => h₁ i hi ⟨v, hv⟩ w hw, fun v hv w hw => h₂ ⟨v, hv⟩ w hw⟩

/-- **Chains of modifications restrict to the parts of their operation**, for a connected reductive
group on a smooth projective curve. -/
theorem exists_restriction [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} (z : DgPoint hχ 0)
    {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') (hz : z.operations = ComposableArrows.mk₀ ρ) :
    ∃ (y : DgPoint hχ 0) (w : SSet.Edge z y),
      DgPoint.operations (n := 1) w.edge = ComposableArrows.mk₁ f ∧
        DgPoint.algebras (n := 1) w.edge = (DGAlgebra k).σ 0 z.algebras := by
  obtain ⟨w, h₁, h₂⟩ := SSet.leftFibrations.exists_lift_edge
    (LanglandsSpectral.leftFibrations_globalOperations χ hχ
      ((LanglandsTheory.leftFibrations_chains hH).2 L χ hχ)) z
    (ComposableArrows.mk₁ f, (DGAlgebra k).σ 0 z.algebras) (by
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ hz.symm
        exact ComposableArrows.ext₀ rfl
      · exact SSet.δ_comp_σ_succ_apply (S := DGAlgebra k) (i := (0 : Fin 1)) z.algebras)
  exact ⟨_, SSet.Edge.mk w h₁ rfl, congrArg Prod.fst h₂, congrArg Prod.snd h₂⟩

/-- **Maps of sheaves compose**: for a connected reductive group on a smooth projective curve the
sheaves form a family of `∞`-categories over the operators of Hecke actions. -/
theorem innerFibration_globalProjection [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio @χ) :
    SSet.InnerFibration (globalProjection @χ hχ) := by
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  exact LanglandsSpectral.innerFibration_proj_of_leftFibration _ _
    (LanglandsSpectral.leftFibrations_globalOperations χ hχ
      ((LanglandsTheory.leftFibrations_chains hH).2 L χ hχ))
    (isCoCartesianFibration_moduleFamilyProj k)
    (LanglandsSpectral.hasPartitionExtensions_moduleFamilyProj k)

/-! ### Crystals on the bundles with roots -/

/-- A crystal on the bundles with roots as a sheaf over the module without labels. -/
abbrev ofCrystal (hχ : IsDetRatio @χ)
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) : AnySheaf hχ :=
  (correspondenceFamily.ofSections eq_bunPosition.{u} (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
    (bunIdentityPoint_algebra χ hχ)).app _ F

/-- The modules of a crystal on the bundles with roots are its values at the bundles and roots. -/
theorem value_ofCrystal (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (w : (ofCrystal hχ F).Part n) :
    w.value = (Prestack.sectionMap (squareRootGerbe L).deRham F).app _
      (IdentityPoint.root (hχ := hχ)
        ((partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0).app _ w)) :=
  congrArg (fun f : partPoints (globalOperations χ hχ)
      (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0) ⟶ moduleFamily k => f.app _ w)
    (globalHeckeSheaves.sectionsToSimplex_eq χ hχ eq_bunPosition.{u} F)

/-- The structure sheaf of the bundles with roots gives at every point the algebra of the point. -/
theorem value_structureSheaf
    (w : (ofCrystal hχ (Prestack.structureSheaf (squareRootGerbe L).deRham)).Part n) :
    w.value = (unitSection k).app _ w.dgPoint.algebras := by
  have h : partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0 ≫
      bunIdentityPoint χ hχ ≫ Prestack.sectionMap _ (Prestack.structureSheaf _) =
        pullback.snd _ _ ≫ pullback.snd _ _ ≫ unitSection k := by
    rw [show Prestack.sectionMap (squareRootGerbe L).deRham (Prestack.structureSheaf _) =
        Prestack.dgPoints.algebra (squareRootGerbe L).deRham ≫ unitSection k from
          Equiv.symm_apply_apply _ _, ← Category.assoc (bunIdentityPoint χ hχ),
      bunIdentityPoint_algebra, Category.assoc, ← Category.assoc, bunIdentityPoints.toIdentity_snd]
  exact (value_ofCrystal _ w).trans (congrArg (fun f : partPoints (globalOperations χ hχ)
    (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0) ⟶ moduleFamily k => f.app _ w) h)

/-- The crystals on the bundles with roots as sheaves over the module without labels. -/
abbrev crystals (hχ : IsDetRatio @χ) :
    (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶
      fibre (globalProjection χ hχ) (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) :=
  correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
    (bunIdentityPoint_algebra χ hχ)

/-- **All sheaves over the module without labels are crystals on the bundles with roots**, for a
connected reductive group on a smooth projective curve. -/
theorem isEquivalence_crystals [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio @χ) : IsEquivalence (crystals hχ) := by
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := innerFibration_globalProjection hH hχ
  have : SSet.Quasicategory (LanglandsSpectral.tupleFibre (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} 0))) :=
    quasicategory_fibre (globalProjection χ hχ) _
  exact LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre _ _ _ _ _ _ _ hp
    (LanglandsTheory.IdentityPoints.descends_bunIdentityPoint χ hχ hp.1)

/-- **The sheaves over a tuple are all coCartesian sections of modules** at the points over its
positions, for a connected reductive group on a smooth projective curve. Over the module with labels
these points are bundles with a root and marked points, and a sheaf may vary with the latter. -/
theorem isEquivalence_sections [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio @χ) (Y : HeckeActionOperad.{u + 1}) :
    IsEquivalence (LanglandsSpectral.toFibre (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)) := by
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := innerFibration_globalProjection hH hχ
  have : SSet.Quasicategory (LanglandsSpectral.tupleFibre (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)) :=
    quasicategory_fibre (globalProjection χ hχ) _
  exact LanglandsTheory.LevelFibre.isEquivalence_toFibre _ _ _ _
    (isCoCartesianFibration_moduleFamilyProj k)

/-- A D-module on bundles as a sheaf over the module without labels: it is pulled back to the
bundles with roots. -/
abbrev untwisted (hχ : IsDetRatio @χ)
    (F : (Prestack.QCoh (bunStack X (hopfGroup k H)).deRham : SSet.{u + 1}) _⦋0⦌) : AnySheaf hχ :=
  ofCrystal hχ ((Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (squareRootGerbeProj L))).app _ F)

/-- **On a D-module on bundles the changes of signs of the roots act trivially.** -/
theorem untwisted_value_loop
    (F : (Prestack.QCoh (bunStack X (hopfGroup k H)).deRham : SSet.{u + 1}) _⦋0⦌)
    (e : (untwisted hχ F).Part 1) (he : IsGlobalNegationLoop χ hχ e.dgPoint) :
    e.value = (moduleFamily k).σ 0 ((moduleFamily k).δ 1 e.value) := by
  let y : IdentityPoint hχ 1 :=
    (partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0).app _ e
  have hy : y.dgPoint = e.dgPoint :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (bunIdentityPoints.toIdentity_snd χ hχ 0) _) e
  have hn : y.root ∈ negLoops L := bunIdentityPoint_loop y (hy ▸ he)
  let p := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (squareRootGerbeProj L))
  have hs : Prestack.sectionMap (squareRootGerbe L).deRham ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (squareRootGerbeProj L))).app _ F) =
      p ≫ Prestack.sectionMap _ F := by
    unfold Prestack.sectionMap
    rfl
  refine eq_σ_δ_of_eq_σ (v := (Prestack.sectionMap _ F).app _ (p.app _
    ((Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 y.root))) ?_
  refine (value_ofCrystal _ e).trans ?_
  rw [hs, NatTrans.comp_app_apply,
    dgPointsMap_automorphismLoop (squareRootGerbeProj L) (fun _ => rfl) hn]
  exact SSet.σ_naturality_apply _ (0 : Fin 1) _

/-! ### The half twist -/

/-- A sheaf lies in the family exactly if it is half-twisted on the curve and on the colours. -/
theorem vertex_mem_iff (x : AnySheaf hχ) :
    x ∈ (globalAutomorphicFamily χ hχ).obj _ ↔ IsHalfTwistedOnCurve χ hχ x ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) :=
  vertex_mem_fullSubcomplex_iff _

/-- A map of sheaves lies in the family exactly if its two ends do. -/
theorem edge_mem_iff {x y : AnySheaf hχ} (e : SSet.Edge x y) :
    e.edge ∈ (globalAutomorphicFamily χ hχ).obj _ ↔
      x ∈ (globalAutomorphicFamily χ hχ).obj _ ∧ y ∈ (globalAutomorphicFamily χ hχ).obj _ := by
  refine ⟨fun h => ⟨e.src_eq ▸ (globalAutomorphicFamily χ hχ).map (SimplexCategory.δ 1).op h,
    e.tgt_eq ▸ (globalAutomorphicFamily χ hχ).map (SimplexCategory.δ 0).op h⟩, fun ⟨hx, hy⟩ => ?_⟩
  exact mem_fullSubcomplex_of_edge e ((vertex_mem_iff x).1 hx) ((vertex_mem_iff y).1 hy)

/-- The family too is one of `∞`-categories over the operators of Hecke actions. -/
theorem innerFibration_proj [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio @χ) :
    SSet.InnerFibration (globalAutomorphicFamily.proj @χ hχ) :=
  ⟨SSet.innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem
    (innerFibration_globalProjection hH hχ).mem⟩

/-- A sheaf that stays the ground ring along a loop changing the signs is not in the family. -/
theorem not_mem_of_constant {x : AnySheaf hχ} (e : x.Part 1) {P : SubOperation _ x.1}
    (hP : e.parts = ComposableArrows.mk₁ (𝟙 P)) (he : IsGlobalNegationLoop χ hχ e.dgPoint)
    (h : e.value = (moduleFamily k).σ 0 ((unitSection k).app _ (ground k))) :
    x ∉ (globalAutomorphicFamily χ hχ).obj _ := fun hx => by
  let e₀ : x.Part 0 := (partPoints (globalOperations χ hχ) x.1).δ 1 e
  have h₀ : e₀.value = (unitSection k).app _ (ground k) :=
    (NatTrans.naturality_apply x.2.1 (SimplexCategory.δ (1 : Fin 2)).op e).trans
      ((congrArg ((moduleFamily k).δ 1) h).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _))
  have hx₁ : x.2.1 ≫ moduleFamilyToAlgebra k = pullback.snd _ _ ≫ pullback.snd _ _ := by
    rw [show moduleFamilyToAlgebra k = moduleFamilyProj k ≫ fst _ _ from (lift_fst _ _).symm,
      ← Category.assoc, x.2.2.1]
    exact lift_fst _ _
  have hR : e₀.dgPoint.algebras = ground k :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hx₁ _) e₀).symm.trans
      ((congrArg ((moduleFamilyToAlgebra k).app _) h₀).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (unitSection_algebra k) _) (ground k)))
  have key : ∀ {R : (DGAlgebra k) _⦋0⦌} {v : (moduleFamily k) _⦋0⦌} (_ : R = ground k)
      (_ : v = (unitSection k).app _ (ground k)),
      ¬ Prestack.IsNegationEdge R v ((moduleFamily k).σ 0 v) := by
    rintro _ _ rfl rfl
    rw [unitSection_algebraVertex]
    exact LanglandsTheory.not_isNegationEdge_free k
  have h' := ((vertex_mem_iff x).1 hx).1 e (eq_σ_δ_of_eq_σ (hP.trans (nerve.σ₀_mk₀_eq P).symm)) he
  exact key hR h₀ (Eq.mp (congrArg (Prestack.IsNegationEdge _ _)
    (h.trans (congrArg ((moduleFamily k).σ 0) h₀.symm))) h')

/-- The crystals on bundles without their twist are not in the family: the structure sheaf is not,
once some bundle has a root over the reduced ground ring. -/
theorem structureSheaf_not_mem (A : RootedGlobalChain.{u, u + 1} L)
    (hρ : A.chain.operation =
      ⟨HeckeActionOperad.moduleObject 0, HeckeActionOperad.moduleObject 0, 𝟙 _⟩)
    (hA : A.chain.algebra = reducedQuotient (ground k)) :
    ofCrystal hχ (Prestack.structureSheaf (squareRootGerbe L).deRham) ∉
      (globalAutomorphicFamily χ hχ).obj _ := by
  obtain ⟨e, he, hz, hR⟩ := exists_globalLoop (χ := χ) (hχ := hχ) (ground k) hA
    (RootedGlobalChain.Sanity.negEnd A)
    (toBase_map_eq_id (RootedGlobalChain.Sanity.toChain_negEnd A))
  let σ := constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0
  let P : SubOperation HeckeActionOperad.toFinPtd σ := ⟨0, 0, 0, le_rfl, le_rfl, bunPosition.{u}⟩
  have hP : (nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 P)) =
      (globalOperations χ hχ).app _ e := by
    refine (congrArg _ (nerve.σ₀_mk₀_eq P).symm).trans ?_
    refine (SSet.σ_naturality_apply (nerveMap (SubOperation.toOperation σ)) (0 : Fin 1) _).trans
      (Eq.trans ?_ (congrArg Prod.fst hz).symm)
    exact congrArg ((nerve HeckeOperation.{u}).σ 0) (ComposableArrows.ext₀
      ((congrArg ModuleOperation.toOperationObj hρ).symm))
  obtain ⟨ε, h₁, h₂⟩ := exists_pullback_app (r₁ := nerveMap (SubOperation.toOperation σ))
    (r₂ := globalOperations χ hχ) (ComposableArrows.mk₁ (𝟙 P)) e hP
  refine not_mem_of_constant (x := ofCrystal hχ _) ε h₁ ?_ ?_
  · exact Eq.mpr (congrArg (IsGlobalNegationLoop χ hχ) h₂) ⟨eq_σ_δ_of_eq_σ hz, eq_σ_δ_of_eq_σ hR,
      A, _, (isNegation_iff _).2 rfl, he⟩
  · refine (value_structureSheaf ε).trans ((congrArg (fun z : DgPoint hχ 1 =>
      (unitSection k).app _ z.algebras) h₂).trans ((congrArg _ hR).trans ?_))
    exact SSet.σ_naturality_apply (unitSection k) (0 : Fin 1) (ground k)

/-- So the family leaves sheaves out. -/
theorem exists_not_mem (hχ : IsDetRatio @χ) :
    ∃ x : AnySheaf hχ, x ∉ (globalAutomorphicFamily χ hχ).obj _ := by
  obtain ⟨A, hρ, hA⟩ := exists_groundChain L
    ⟨HeckeActionOperad.moduleObject.{u + 1} 0, HeckeActionOperad.moduleObject 0, 𝟙 _⟩ Fin.elim0
  exact ⟨_, structureSheaf_not_mem A hρ hA⟩

/-- **The colours have a twist of their own**: where a chain on discs with roots lies over the
identity of a colour of Hecke kind, some sheaf that is half-twisted on the curve is not in the
family. -/
theorem exists_not_mem_colour {Y : HeckeActionOperad.{u + 1}} {a : Fin Y.points.index.card}
    (ha : (Y.points.colour a).isHecke = true) (A : RootedChainPoint.{u, u + 1} k H X)
    (hρ : A.chain.operation = ⟨Y.points, Y.points, 𝟙 _, a⟩)
    (hA : A.chain.algebra = reducedQuotient (ground k)) :
    ∃ x : AnySheaf hχ, x.tuple = Y ∧ IsHalfTwistedOnCurve χ hχ x ∧
      x ∉ (globalAutomorphicFamily χ hχ).obj _ :=
  ⟨slotSheaf χ hχ Y (unitAt (.colour a)), rfl, isHalfTwistedOnCurve_slotSheaf (unitAt_of_ne nofun),
    slotSheaf_unitAt_colour_notMem ha A hρ hA⟩

/-- A simplex of the family: objects over the tuples of a chain, with maps. -/
abbrev Simplex (hχ : IsDetRatio @χ) (m : ℕ) : Type (u + 1) :=
  (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋m⦌

/-- As a simplex of sheaves. -/
abbrev Simplex.toAny {m : ℕ} (s : Simplex hχ m) : AnySimplex hχ m :=
  s.1

/-- An object of the family. -/
abbrev Sheaf (hχ : IsDetRatio @χ) : Type (u + 1) :=
  Simplex hχ 0

/-- Its tuple. -/
abbrev Sheaf.tuple (s : Sheaf hχ) : HeckeActionOperad.{u + 1} :=
  ((globalAutomorphicFamily.proj χ hχ).app _ s : ComposableArrows _ 0).left

/-- Over every tuple there is an object. -/
theorem exists_over (Y : HeckeActionOperad.{u + 1}) : ∃ s : Sheaf hχ, s.tuple = Y :=
  ⟨⟨slotSheaf χ hχ Y fun _ => GrassmannianValueFixtures.zeroModules k,
    slotSheaf_mem rfl fun _ _ => rfl⟩, rfl⟩

/-- The map of sheaves has a module at the chain of modifications, as a part of its operation from
the source to the target. -/
def SheafMap.IsDefinedAt (x : SheafMap hχ) (A : RootedGlobalChain.{u, u + 1} L) : Prop :=
  ∃ (r : Fin x.target.tuple.positions) (w : x.Part 0),
    w.parts = ComposableArrows.mk₀ ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ ∧
      w.dgPoint.chains = ComposableArrows.mk₀ (.left A)

/-- A map of tuples as an operation on the module. -/
abbrev moduleOperation (f : ComposableArrows HeckeActionOperad.{u + 1} 1) :
    ModuleOperation.{u + 1} :=
  ⟨_, _, f.hom⟩

/-- **The projection gives the operation of a map in the family**: the map has modules at the chains
of modifications of this operation and at no others. -/
theorem isDefinedAt_iff (x : Simplex hχ 1) {A : RootedGlobalChain.{u, u + 1} L}
    (hA : A.chain.algebra = reducedQuotient (ground k)) :
    SheafMap.IsDefinedAt x.toAny A ↔
      A.chain.operation = moduleOperation ((globalAutomorphicFamily.proj χ hχ).app _ x) := by
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 := x.toAny.tuples
  constructor
  · rintro ⟨r, w, hw, hc⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := globalOperations χ hχ)) _) w
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) _)
      ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
        ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _ w))
    have h : (⟨_, _, σ.hom, r⟩ : HeckeOperation.{u}) = A.chain.operation.toOperationObj :=
      (congrArg (fun z => (SubOperation.toOperation σ).obj (ComposableArrows.left z)) hw).symm.trans
        ((congrArg ComposableArrows.left h₁).trans
          ((congrArg (fun z => (ComposableArrows.left z).1) h₂).trans
            (congrArg (fun z => ((HeckeChain.toBase χ hχ).obj (ComposableArrows.left z)).1) hc)))
    exact (congrArg (fun o : HeckeOperation.{u} => ModuleOperation.mk o.src o.tgt o.hom) h).symm
  · intro h
    obtain ⟨e, he, hz, -⟩ := exists_globalVertex (χ := χ) (hχ := hχ) (ground k) (.left A) hA
    let P : SubOperation HeckeActionOperad.toFinPtd σ :=
      ⟨0, 0, 1, le_rfl, Fin.zero_le _, ModuleOperation.modulePosition _⟩
    obtain ⟨w, hw, hw'⟩ := exists_pullback_app (r₁ := nerveMap (SubOperation.toOperation σ))
      (r₂ := globalOperations χ hχ) (ComposableArrows.mk₀ P) e
      ((ComposableArrows.ext₀ (congrArg ModuleOperation.toOperationObj h).symm).trans
        (congrArg Prod.fst hz).symm)
    exact ⟨_, w, hw, (congrArg DgPoint.chains hw').trans he⟩

/-! ### Half-twisted crystals on bundles -/

variable (L) in
/-- A half-twisted crystal on bundles. -/
abbrev Crystal : Type (u + 1) :=
  (halfTwisted L : SSet.{u + 1}) _⦋0⦌

/-- Its module at a bundle with a root. -/
abbrev Crystal.value (F : Crystal L) (z : RootPoint L 0) : (moduleFamily k) _⦋0⦌ :=
  (Prestack.sectionMap (squareRootGerbe L).deRham F.1).app _ z

/-- The crystal as an object of the family over the module without labels. -/
abbrev bunSheaf (hχ : IsDetRatio @χ) (F : Crystal L) : Sheaf hχ :=
  ((globalAutomorphicFamily.fromBunSheaves χ hχ).app _ F).1

/-- It lies over the module without labels. -/
theorem fromBunSheaves_tuple (F : Crystal L) :
    (bunSheaf hχ F).tuple = HeckeActionOperad.moduleObject.{u + 1} 0 :=
  rfl

/-- **The modules of a crystal on bundles in the family** are its values at the bundles and roots:
at a point over a chain with roots that of the dg point with the root at the one cut of the chain
and the same dg algebra. -/
theorem fromBunSheaves_value {F : Crystal L} (w : (bunSheaf hχ F).toAny.Part 0)
    {A : RootedGlobalChain.{u, u + 1} L} (hw : w.dgPoint.chains = ComposableArrows.mk₀ (.left A))
    (z : RootPoint L 0)
    (hz : deRhamPointObject (squareRootGerbe L) z =
      A.rootPoint (GlobalCut.start A.chain.operation))
    (hR : z.algebras = w.dgPoint.algebras) : w.value = F.value z := by
  let y : IdentityPoint hχ 0 :=
    (partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0).app _ w
  have hy : y.dgPoint = w.dgPoint :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (bunIdentityPoints.toIdentity_snd χ hχ 0) _) w
  obtain ⟨h₁, h₂⟩ := bunIdentityPoint_root y ((congrArg DgPoint.chains hy).trans hw)
  have h : y.root = z :=
    LanglandsTheory.dgPoint_ext (ComposableArrows.ext₀ (h₁.trans hz.symm))
      (h₂.trans ((congrArg DgPoint.algebras hy).trans hR.symm))
  exact (value_ofCrystal F.1 w).trans
    (congrArg ((Prestack.sectionMap (squareRootGerbe L).deRham F.1).app _) h)

/-- For a trivialised line some half-twisted crystal gives a sheaf with homology at a bundle. -/
theorem exists_fromBunSheaves_homology (e : StackLine.Iso (StackLine.trivial _) L) :
    ∃ (F : Crystal L) (w : (bunSheaf hχ F).toAny.Part 0), ¬ HomologyVanishes w.value 0 :=
  LanglandsTheory.exists_fromBunSheaves_not_isZeroInDegree e χ hχ

/-- **All sheaves over the module without labels come from bundles** for a connected reductive group
on a smooth projective curve. -/
theorem isEquivalence_fromBunSheaves [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))}
    (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ) :
    IsEquivalence (globalAutomorphicFamily.fromBunSheaves χ hχ) :=
  LanglandsTheory.isEquivalence_fromBunSheaves_of_isReductive hH χ hχ

/-- **The determinant line has its family**, in which the sheaves over the module without labels are
the half-twisted crystals on bundles. -/
theorem exists_detLine_family [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] :
    ∃ (L : StackLine (bunStack C (hopfGroup k H))) (χ : RatioFamily.{u, u + 1} L)
      (hχ : IsDetRatio @χ), IsDetLine L ∧
        IsEquivalence (globalAutomorphicFamily.fromBunSheaves @χ hχ) := by
  obtain ⟨L, hL⟩ := LanglandsTheory.exists_detLine H C
  obtain ⟨χ, hχ⟩ := LanglandsTheory.exists_isDetRatio.{u, u + 1} hH hL
  exact ⟨L, χ, hχ, hL, isEquivalence_fromBunSheaves hH χ hχ⟩

/-! ### The restrictions to colours and scalars -/

namespace Simplex

variable {m : ℕ} (s : Simplex hχ m)

/-- Its restriction to the colours. -/
abbrev colours : (automorphicFamily k H X : SSet.{u + 1}) _⦋m⦌ :=
  (globalAutomorphicFamily.keepColours χ hχ).app _ s

/-- Its restriction to the scalars. -/
abbrev scalars : (scalarFamily k) _⦋m⦌ :=
  (globalAutomorphicFamily.keepScalars χ hχ).app _ s

/-- A simplex of parts of its colours with chains on discs and dg algebras over them. -/
abbrev ColourPart (n : ℕ) : Type (u + 1) :=
  (partPoints (localOperations k H X) (s.toAny.tuples ⋙ HeckeActionOperad.algebraPart)) _⦋n⦌

/-- A simplex of parts of its scalars with dg algebras over them. -/
abbrev ScalarPart (n : ℕ) : Type (u + 1) :=
  (partPoints (scalarOperations k) (s.toAny.tuples ⋙ HeckeActionOperad.scalarPart)) _⦋n⦌

variable {s}

/-- The parts. -/
abbrev ColourPart.parts (w : s.ColourPart n) :
    ComposableArrows (SubOperation FactorisationOperad.toFinPtd
      (s.toAny.tuples ⋙ HeckeActionOperad.algebraPart)) n :=
  (pullback.fst (nerveMap (SubOperation.toOperation _)) (localOperations k H X)).app _ w

/-- The chains on discs. -/
abbrev ColourPart.chains (w : s.ColourPart n) :
    ComposableArrows (RootedChainPoint.{u, u + 1} k H X) n :=
  (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X).app _ w

/-- The dg algebras. -/
abbrev ColourPart.algebras (w : s.ColourPart n) : (DGAlgebra k) _⦋n⦌ :=
  (pullback.snd _ _ ≫ localAlgebras k H X).app _ w

/-- The modules of the restriction there. -/
abbrev ColourPart.value (w : s.ColourPart n) : (moduleFamily k) _⦋n⦌ :=
  s.colours.1.2.1.app _ w

/-- The parts. -/
abbrev ScalarPart.parts (w : s.ScalarPart n) :
    ComposableArrows (SubOperation (𝟭 FinPtd.{u + 1})
      (s.toAny.tuples ⋙ HeckeActionOperad.scalarPart)) n :=
  (pullback.fst (nerveMap (SubOperation.toOperation _)) (scalarOperations k)).app _ w

/-- The dg algebras. -/
abbrev ScalarPart.algebras (w : s.ScalarPart n) : (DGAlgebra k) _⦋n⦌ :=
  (pullback.snd _ _ ≫ scalarAlgebras k).app _ w

/-- The modules of the restriction there. -/
abbrev ScalarPart.value (w : s.ScalarPart n) : (moduleFamily k) _⦋n⦌ :=
  s.scalars.2.1.app _ w

end Simplex

/-- **The restriction to the colours keeps the modules and the maps** between them: at chains on
discs over colours they are those of the sheaves at the same chains over the positions of the
colours. -/
theorem keepColours_value {m : ℕ} (s : Simplex hχ m) (w : s.ColourPart n) :
    ∃ w' : s.toAny.Part n,
      w'.parts = w.parts ⋙ SubOperation.keep HeckeActionOperad.algebraEmbedding _ ∧
      (∃ B : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n,
        B ⋙ RootedColourChain.toPoint k H X = w.chains ∧ w'.dgPoint.chains = onDiscs hχ B) ∧
      w'.dgPoint.algebras = w.algebras ∧ w.value = w'.value :=
  LanglandsStatement.keepColours_value χ hχ s w

/-- Some object over a tuple has, after restriction to the colours, homology at one given colour of
base kind and at no other: so at the points over the ground field of this colour. -/
theorem exists_keepColours_homology {Y : HeckeActionOperad.{u + 1}} {a : Fin Y.points.index.card}
    (ha : (Y.points.colour a).isHecke = false) :
    ∃ s : Sheaf hχ, s.tuple = Y ∧ ∀ w : s.ColourPart 0, w.algebras = ground k →
      (HomologyVanishes w.value 0 ↔ (w.parts.left.root : ℕ) ≠ a) :=
  ⟨⟨slotSheaf χ hχ Y (unitAt (.colour a)), slotSheaf_unitAt_colour_mem ha⟩, rfl, fun _ hw =>
    (keepColours_unitAt_isZeroInDegree_iff ha hw).trans (not_congr Fin.ext_iff)⟩

/-- When the curve has a point, two objects over one tuple have different restrictions to the
colours. -/
theorem exists_keepColours_ne (x : testScheme (reducedQuotient (ground k)) ⟶ X) :
    ∃ s t : Sheaf hχ, s.tuple = t.tuple ∧ s.colours ≠ t.colours := by
  obtain ⟨s, t, h, h'⟩ := LanglandsStatement.exists_keepColours_ne χ hχ x
  exact ⟨s, t, congrArg ComposableArrows.left h, h'⟩

/-- **The restriction to the scalars keeps the complexes and the maps** between them: at algebras
over scalars they are those of the sheaves at the same algebras over the positions of the
scalars. -/
theorem keepScalars_value {m : ℕ} (s : Simplex hχ m) (w : s.ScalarPart n) :
    ∃ w' : s.toAny.Part n,
      w'.parts = w.parts ⋙ SubOperation.keep HeckeActionOperad.scalarEmbedding _ ∧
      w'.dgPoint.algebras = w.algebras ∧ w.value = w'.value :=
  LanglandsStatement.keepScalars_value χ hχ s w

/-- Some object over a tuple has, after restriction to the scalars, homology at one given scalar and
at no other. -/
theorem exists_keepScalars_homology {Y : HeckeActionOperad.{u + 1}} (i : Fin Y.scalars.card) :
    ∃ s : Sheaf hχ, s.tuple = Y ∧ ∀ w : s.ScalarPart 0, w.algebras = ground k →
      (HomologyVanishes w.value 0 ↔ (w.parts.left.root : ℕ) ≠ i) :=
  ⟨⟨slotSheaf χ hχ Y (unitAt (.scalar i)), slotSheaf_unitAt_scalar_mem i⟩, rfl, fun _ hw =>
    (keepScalars_unitAt_isZeroInDegree_iff hw).trans (not_congr Fin.ext_iff)⟩

/-- Two objects over one tuple have different restrictions to the scalars. -/
theorem exists_keepScalars_ne : ∃ s t : Sheaf hχ, s.tuple = t.tuple ∧ s.scalars ≠ t.scalars := by
  obtain ⟨s, t, h, h'⟩ := LanglandsStatement.exists_keepScalars_ne χ hχ
  exact ⟨s, t, congrArg ComposableArrows.left h, h'⟩

/-- The restrictions lie over forgetting the other colours. -/
theorem keep_proj :
    globalAutomorphicFamily.keepColours χ hχ ≫ automorphicFamily.proj k H X =
        globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.algebraPart ∧
      globalAutomorphicFamily.keepScalars χ hχ ≫ scalarFamily.proj k =
        globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.scalarPart :=
  ⟨globalAutomorphicFamily.keepColours_proj χ hχ, rfl⟩

end LanglandsStatement.GlobalFamilySanity

end
