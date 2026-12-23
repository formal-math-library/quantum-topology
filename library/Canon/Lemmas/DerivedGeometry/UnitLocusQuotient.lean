import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.QuotientStack
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.StackificationPoints
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ZeroHomologyIso
import Canon.Lemmas.DerivedGeometry.InvertingLocusStack
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Quotients by groups over open subsets of the base

For a family `c` of elements of `k` the algebras in which the `c i` generate the unit ideal are
the points of the union of the open subsets `c i ≠ 0` of `Spec k`.  Over a classifying stack
`pt/G` they cut out a derived stack, the quotient by `G` of the corresponding subset of the fibre
at the base point.  For the empty family this quotient is of the empty scheme, on which every
sheaf is ample.  For infinitely many variables the union is not quasi-compact, and no sheaf is
ample on the fibre.

## Main results

* `DerivedGeometry.UnitLocusQuotient.isQuotientStack`
* `DerivedGeometry.UnitLocusQuotient.isAmpleOnClassicalPoints_of_isEmpty`
* `DerivedGeometry.UnitLocusQuotient.not_isAmpleOnClassicalPoints`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry.UnitLocusQuotient

variable {k : Type u} [CommRing k] {ι : Type} (c : ι → k)

/-- The images of the `c i` in `R` generate the unit ideal. -/
def HasUnitValues (R : CommAlgCat.{u} k) : Prop :=
  Ideal.span (Set.range fun i => algebraMap k R (c i)) = ⊤

variable {c}

/-- The condition passes along maps of algebras. -/
theorem HasUnitValues.map {R S : CommAlgCat.{u} k} (g : R ⟶ S) (h : HasUnitValues c R) :
    HasUnitValues c S := by
  have h' := congrArg (Ideal.map g.hom.toRingHom) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  refine Eq.trans ?_ h'
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext fun i => (g.hom.commutes (c i)).symm)

/-- The condition descends along faithfully flat maps. -/
theorem HasUnitValues.of_faithfullyFlat {R S : CommAlgCat.{u} k} (g : R ⟶ S)
    (hg : g.hom.toRingHom.FaithfullyFlat) (h : HasUnitValues c S) : HasUnitValues c R := by
  have hmap : Ideal.map g.hom.toRingHom
      (Ideal.span (Set.range fun i => algebraMap k R (c i))) = ⊤ := by
    rw [Ideal.map_span, ← Set.range_comp]
    refine Eq.trans ?_ h
    exact congrArg (fun f => Ideal.span (Set.range f)) (funext fun i => g.hom.commutes (c i))
  algebraize [g.hom.toRingHom]
  unfold HasUnitValues
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S)
    (Ideal.span (Set.range fun i => algebraMap k R (c i)))]
  exact (congrArg (Ideal.comap _) hmap).trans (Ideal.comap_top)

/-- The condition holds in a finite product if it holds in every factor. -/
theorem HasUnitValues.of_bijective {n : ℕ} {R : CommAlgCat.{u} k} {S : Fin n → CommAlgCat.{u} k}
    (g : ∀ i, R ⟶ S i) (hg : Function.Bijective fun (a : R) i => (g i).hom a)
    (h : ∀ i, HasUnitValues c (S i)) : HasUnitValues c R := by
  classical
  let I := Ideal.span (Set.range fun i => algebraMap k R (c i))
  have hs : ∀ j, Function.Surjective (g j).hom := fun j b => by
    obtain ⟨a, ha⟩ := hg.2 (Function.update 0 j b)
    exact ⟨a, (congrFun ha j).trans (by rw [Function.update_self])⟩
  have hI : ∀ j, ∃ a ∈ I, (g j).hom a = 1 := fun j => by
    refine (Ideal.mem_map_iff_of_surjective (g j).hom.toRingHom (hs j)).1 ?_
    rw [Ideal.map_span, ← Set.range_comp]
    have e := h j
    unfold HasUnitValues at e
    rw [show (fun i => algebraMap k (S j) (c i)) =
      (g j).hom.toRingHom ∘ fun i => algebraMap k R (c i) from
        funext fun i => ((g j).hom.commutes (c i)).symm] at e
    rw [e]
    exact Submodule.mem_top
  choose a haI ha using hI
  choose e he using fun j => hg.2 (Function.update 0 j 1)
  have he' : ∀ j l, (g l).hom (e j) = Function.update (0 : ∀ i, S i) j 1 l :=
    fun j l => congrFun (he j) l
  refine (Ideal.eq_top_iff_one _).2 ?_
  have key : ∑ j, e j * a j = 1 := hg.1 (funext fun l => by
    simp only [map_sum, map_mul, map_one]
    rw [Finset.sum_eq_single l (fun j _ hj => ?_) (fun hl => absurd (Finset.mem_univ l) hl)]
    · rw [ha l, mul_one, he' l l, Function.update_self]
    · rw [he' j l, Function.update_of_ne (Ne.symm hj), Pi.zero_apply, zero_mul])
  rw [← key]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (haI j)

/-- If a combination of the `c i` is one and those in its support map to zero, so does one. -/
theorem one_eq_zero_of_sum {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {d : ι →₀ R}
    (hd : (d.sum fun i a => a • algebraMap k R (c i)) = 1)
    (h : ∀ i ∈ d.support, algebraMap k S (c i) = 0) : (1 : S) = 0 := by
  have h' := congrArg φ.hom hd
  rw [map_one, map_finsuppSum] at h'
  refine h'.symm.trans (Finset.sum_eq_zero fun i hi => ?_)
  dsimp only
  rw [smul_eq_mul, map_mul, AlgHom.commutes, h i hi, mul_zero]

variable (c) (W : Over (animatedAlgebras k))

/-- The points of `W` over algebras in which the `c i` generate the unit ideal. -/
def locusSet : Set (W.left _⦋0⦌) :=
  {x | HasUnitValues c (piZeroObj (W.hom.app _ x))}

variable {W}

/-- Edges preserve the condition. -/
theorem locusSet_edge {x y : W.left _⦋0⦌} (e : SSet.Edge x y) (h : x ∈ locusSet c W) :
    y ∈ locusSet c W :=
  (nonempty_hom_piZero (e.map W.hom)).elim fun g => HasUnitValues.map g h

/-- The condition is local along descent cones. -/
theorem locusSet_cone (d : DescentCone k) (f : d.cone ⟶ W)
    (hd : ∀ t, f.left.app _ (d.inclusion.left.app _ t) ∈ locusSet c W) :
    ∀ t, f.left.app (op ⦋0⦌) t ∈ locusSet c W := by
  intro t
  have hf : ∀ t, W.hom.app (op ⦋0⦌) (f.left.app _ t) = d.cone.hom.app (op ⦋0⦌) t := fun t =>
    (congrArg (fun φ => φ.app (op ⦋0⦌) t) (Over.w f))
  refine (congrArg (fun A => HasUnitValues c (piZeroObj A)) (hf t)).mpr ?_
  rcases d with ⟨n, F, hF⟩ | ⟨A, B, g, X, hX⟩
  · have hF' : ∀ i, HasUnitValues c (piZeroObj (F.app (op ⦋0⦌) (nerveEquiv.symm
        (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n))))) := fun i =>
      (hf _) ▸ hd (nerveEquiv.symm (op (Discrete.mk i)))
    obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective t
    induction v using Opposite.rec with | op v => ?_
    cases v with
    | of i => exact hF' i.as
    | star =>
      exact HasUnitValues.of_bijective
        (fun i => (nerve.homEquiv ((productLeg F ⟨i⟩).map (animatedAlgebras.piZero k))))
        (animatedAlgebras.bijective_piZero_productLeg hF) fun i => hF' ⟨i⟩
  · refine hX.forall_vertex (P := fun C => HasUnitValues c (piZeroObj C))
      (fun e h => (nonempty_hom_piZero e).elim fun a => HasUnitValues.map a h) (fun h => ?_)
      (fun a => ?_) t
    · obtain ⟨e₀, e₁⟩ := InfinityCat.obj_app_edge (animatedAlgebras.piZero k) g.1
      exact (congrArg (HasUnitValues c) e₀).mp (HasUnitValues.of_faithfullyFlat
        ((animatedAlgebras.piZeroChain g.1.edge).map (homOfLE (Fin.zero_le (1 : Fin 2))))
        g.2.2.2 ((congrArg (HasUnitValues c) e₁).mpr h))
    · exact (congrArg (fun u => HasUnitValues c (piZeroObj (X.app (op ⦋0⦌) u)))
        (ComposableArrows.ext₀ rfl)).mp ((hf _) ▸ hd (nerveEquiv.symm (AsSmall.up.obj a)))

variable (W : Prestack k)

/-- The part of a prestack over the algebras in which the `c i` generate the unit ideal. -/
def locus : Prestack k :=
  ⟨Over.mk ((InfinityCat.fullSubcomplex W.obj.left (locusSet c W.obj)).ι ≫ W.obj.hom),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ fun _ _ e h => locusSet_edge c e h) W.property⟩

/-- In a derived stack it is a derived stack. -/
theorem isDerivedStack_locus (hW : IsDerivedStack W.obj) : IsDerivedStack (locus c W).obj :=
  isDerivedStack_fullSubcomplex hW _ (fun _ _ e h => locusSet_edge c e h) (locusSet_cone c)

/-- A fibre of a map of prestacks at a point is a prestack. -/
theorem leftFibrations_fibre {Z BG : Prestack k} (f : Z.obj ⟶ BG.obj) (b : BG.obj.left _⦋0⦌) :
    leftFibrations (basePointFibre f b).hom := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  have h : leftHornInclusions.{u + 1}.rlp ((pointFibreProduct f.left b).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback
      (isPullback_fibreProduct f.left (altSlice.forget (SSet.const b : Δ[0] ⟶ BG.obj.left))).flip
      (altSlice.leftFibrations_forget _)
  change leftHornInclusions.{u + 1}.rlp ((pointFibreProduct f.left b).ι ≫ fst _ _ ≫ Z.obj.hom)
  rw [← Category.assoc]
  exact MorphismProperty.comp_mem _ _ _ h Z.property

/-- An edge of the base lifts to a prestack with given source. -/
theorem exists_edge_lift_source {Y : Prestack k} (x : Y.obj.left _⦋0⦌)
    {b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge (Y.obj.hom.app _ x) b) :
    ∃ y : Y.obj.left _⦋0⦌, Y.obj.hom.app _ y = b ∧ Nonempty (SSet.Edge x y) := by
  have : HasLiftingProperty (horn.{u + 1} 1 0).ι Y.obj.hom :=
    Y.property _ (leftHornInclusions.intro (n := 0) 0 (by decide))
  have sq : CommSq (SSet.const x) (horn.{u + 1} 1 0).ι Y.obj.hom (yonedaEquiv.symm e.edge) := ⟨by
    rw [InfinityCat.horn_one_zero_ι, SSet.const_comp, SSet.const_comp,
      InfinityCat.yonedaEquiv_symm_app_zero]
    exact congrArg SSet.const e.src_eq.symm⟩
  refine ⟨sq.lift.app _ (stdSimplex.obj₀Equiv.symm 1), ?_,
    ⟨Edge.mk (yonedaEquiv sq.lift) ?_ ?_⟩⟩
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      sq.fac_right).trans ?_
    rw [InfinityCat.yonedaEquiv_symm_app_one]
    exact e.tgt_eq
  · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    have h := congrArg (fun φ => φ.app (op ⦋0⦌)
      (⟨stdSimplex.obj₀Equiv.symm 0, InfinityCat.hornZeroVertex.2⟩ :
        (Λ[1, 0] : SSet.{u + 1}) _⦋0⦌)) sq.fac_left
    exact h.trans (InitialVertex.const_app_zero _ _)
  · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {W} (η : classifyingPoints k H ⟶ W.obj)

/-- The inclusion of the part. -/
def toStack : (locus c W).obj ⟶ W.obj :=
  Over.homMk (InfinityCat.fullSubcomplex W.obj.left (locusSet c W.obj)).ι rfl

/-- Its fibre at the base point. -/
def source : Prestack k :=
  ⟨_, leftFibrations_fibre (Z := locus c W) (toStack c)
    (η.left.app _ (trivialTorsor k H))⟩

/-- Over a classifying stack it is the quotient stack of its fibre at the base point. -/
theorem isQuotientStack (hη : IsClassifyingStack k H η) :
    ∃ q : source c η ⟶ locus c W, IsQuotientStack k H q := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (source c η).obj.hom := (source c η).property.innerFibration
  have : Quasicategory (source c η).obj.left := quasicategory_of_innerFibration (source c η).obj.hom
  exact ⟨ObjectProperty.homMk (basePointFibre.fst (toStack c) _), isDerivedStack_locus c W hη.2.1,
    W, η, toStack c, 𝟙 _, hη, isEquivalence_of_isIso_map (𝟙 _), Category.id_comp _⟩

/-- The algebras of the points of the fibre satisfy the condition. -/
theorem hasUnitValues_source (x : (source c η).obj.left _⦋0⦌) :
    HasUnitValues c (piZeroObj ((source c η).proj.app _ x)) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.1.1.2

open Prestack

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The algebra of a dg point of the fibre has `π₀` with the condition. -/
theorem hasUnitValues_dgPoint (y : (dgPoints (source c η) : SSet.{u + 1}) _⦋0⦌) :
    HasUnitValues c (piZeroObj ((toAnimated k).app _ y.1.2)) := by
  have h := hasUnitValues_source c η y.1.1
  rwa [show (source c η).proj.app _ y.1.1 = (toAnimated k).app _ y.1.2 from y.2] at h

/-- For the empty family every line bundle is ample on the fibre, as it has no points over
fields. -/
theorem isAmpleOnClassicalPoints_of_isEmpty [IsEmpty ι]
    {L : (QCoh (source c η) : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle (source c η) L) :
    IsAmpleOnClassicalPoints (source c η) L := by
  refine ⟨hL, 0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun y hy => ?_⟩
  have h := hasUnitValues_dgPoint c η y.1
  rw [HasUnitValues, Set.range_eq_empty, Ideal.span_empty] at h
  have : Nontrivial (simplexAlgebra y.1.1.2 (0 : Fin 1)).1.zeroHomology := hy.nontrivial
  have hne : Nontrivial (piZeroObj ((toAnimated k).app _ y.1.1.2)) :=
    (zeroHomologyEquiv y.1.1.2 0).injective.nontrivial
  exact absurd h bot_ne_top

omit [Algebra ℚ k] in
/-- The value of a composite of three maps. -/
theorem app_app_app {A B C D : SSet.{u + 1}} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {φ : A ⟶ D}
    (e : f ≫ g ≫ h = φ) (x : A _⦋0⦌) : h.app _ (g.app _ (f.app _ x)) = φ.app _ x := by
  subst e
  rfl

omit [Algebra ℚ k] in
/-- The components of the animated algebra of an object are those of its points. -/
theorem piZeroObj_toAnimated (X : (semifreeAlgebras k).Obj) :
    piZeroObj ((toAnimated k).app _ (algebraVertex X)) =
      (RanContractible.semifreePiZero k).obj X := by
  have h := app_app_app (RanContractible.ofNerve_piZero k) (nerveEquiv.symm X)
  refine (congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) h).trans ?_
  rfl

/-- `π₀` of the animated algebra of a resolution is the algebra. -/
def piZeroResolvedIso (R : CommAlgCat.{u} k) :
    piZeroObj ((toAnimated k).app _ (algebraVertex (resolvedObj k R))) ≅ R :=
  eqToIso (piZeroObj_toAnimated (resolvedObj k R)) ≪≫ (resolvedPiZeroIso k).app R

/-- The algebra of a resolved point is the resolution. -/
theorem resolvedPoints_app (R : CommAlgCat.{u} k) :
    (resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) = algebraVertex (resolvedObj k R) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- Two edges lead from the discrete animated algebra of the ground ring to the animated algebra of
the resolution of an algebra. -/
theorem exists_edges_resolved (R : CommAlgCat.{u} k) :
    ∃ a : (animatedAlgebras k) _⦋0⦌,
      Nonempty (SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) a) ∧
      Nonempty (SSet.Edge a ((toAnimated k).app _ (algebraVertex (resolvedObj k R)))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨E, h₀, h₁, hE⟩ := areNaturallyEquivalent_resolvedPoints_toAnimated k
  obtain ⟨I⟩ := (hE (ComposableArrows.mk₀ R)).nonempty_invStruct
  exact ⟨_, ⟨discreteEdge (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R)⟩,
    ⟨I.inv.ofEq ((δ_zero_component E _).trans
        (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ R)) h₁))
      (((δ_one_component E _).trans
        (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ R)) h₀)).trans
          (congrArg ((toAnimated k).app (op ⦋0⦌)) (resolvedPoints_app R)))⟩⟩

/-! ### Infinitely many variables -/

section Variables

variable {H : Type} [CommRing H] [HopfAlgebra (MvPolynomial ℕ ℚ) H]
  {W : Prestack (MvPolynomial ℕ ℚ)} (η : classifyingPoints (MvPolynomial ℕ ℚ) H ⟶ W.obj)

/-- The rationals, as the algebra at the coordinate point of `N`. -/
def coordinateAlgebra (N : ℕ) : CommAlgCat.{0} (MvPolynomial ℕ ℚ) :=
  letI : Algebra (MvPolynomial ℕ ℚ) ℚ :=
    (MvPolynomial.aeval (R := ℚ) fun i => if i = N then (1 : ℚ) else 0).toRingHom.toAlgebra
  CommAlgCat.of (MvPolynomial ℕ ℚ) ℚ

/-- It is a field. -/
theorem isField_coordinateAlgebra (N : ℕ) : IsField (coordinateAlgebra N) :=
  Field.toIsField ℚ

/-- Only the `N`th variable is nonzero there. -/
theorem algebraMap_coordinateAlgebra (N i : ℕ) :
    algebraMap (MvPolynomial ℕ ℚ) (coordinateAlgebra N) (MvPolynomial.X i) =
      if i = N then (1 : coordinateAlgebra N) else 0 :=
  MvPolynomial.aeval_X (R := ℚ) (S₁ := ℚ) (fun i => if i = N then 1 else 0) i

/-- The resolution of the coordinate algebra. -/
abbrev coordinateResolution (N : ℕ) : (DGAlgebra (MvPolynomial ℕ ℚ)) _⦋0⦌ :=
  algebraVertex (resolvedObj (MvPolynomial ℕ ℚ) (coordinateAlgebra N))

/-- `π₀` of its animated algebra is the coordinate algebra. -/
def piZeroCoordinateIso (N : ℕ) :
    piZeroObj ((toAnimated (MvPolynomial ℕ ℚ)).app _ (coordinateResolution N)) ≅
      coordinateAlgebra N :=
  piZeroResolvedIso (coordinateAlgebra N)

/-- The variables generate the unit ideal at a coordinate point. -/
theorem hasUnitValues_coordinateAlgebra (N : ℕ) :
    HasUnitValues MvPolynomial.X (coordinateAlgebra N) :=
  (Ideal.eq_top_iff_one _).2
    (Ideal.subset_span ⟨N, (algebraMap_coordinateAlgebra N N).trans (if_pos rfl)⟩)

/-- The coordinate point gives a dg point of the fibre. -/
theorem exists_dgPoint (N : ℕ) :
    ∃ p : (dgPoints (source MvPolynomial.X η) : SSet.{1}) _⦋0⦌,
      (dgPoints.algebra (source MvPolynomial.X η)).app _ p = coordinateResolution N := by
  let k := MvPolynomial ℕ ℚ
  let R := coordinateAlgebra N
  have := animatedAlgebras.quasicategory k
  obtain ⟨a, ⟨d₁⟩, ⟨d₂⟩⟩ := exists_edges_resolved (k := MvPolynomial ℕ ℚ) R
  let b := η.left.app _ (trivialTorsor k H)
  have hb : W.obj.hom.app _ b = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  obtain ⟨y₁, hy₁, ⟨e₁⟩⟩ :=
    exists_edge_lift_source b (d₁.ofEq hb.symm rfl)
  obtain ⟨y₂, hy₂, ⟨e₂⟩⟩ :=
    exists_edge_lift_source y₁ (d₂.ofEq hy₁.symm rfl)
  have : InnerFibration W.obj.hom := W.property.innerFibration
  have : Quasicategory W.obj.left := quasicategory_of_innerFibration W.obj.hom
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq
    (SSet.Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk e₂.toTruncated)
  have hy : y₂ ∈ locusSet MvPolynomial.X W.obj :=
    (congrArg (fun A => HasUnitValues MvPolynomial.X (piZeroObj A)) hy₂).mpr
      (HasUnitValues.map (piZeroCoordinateIso N).inv (hasUnitValues_coordinateAlgebra N))
  exact ⟨⟨(⟨(⟨y₂, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy⟩,
      altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm e.edge) _
        (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq])
        (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq])),
      (SSet.yonedaEquiv_const y₂).symm⟩, coordinateResolution N), hy₂⟩, rfl⟩

/-- The resolution has homology in degree zero only. -/
theorem homologyVanishes_coordinateResolution (N : ℕ) (i : ℤ) (hi : i ≠ 0) :
    (DGModule.self (algebraOf (coordinateResolution N)).1.obj).HomologyVanishes i := fun x hx => by
  let R := resolvedObj (MvPolynomial ℕ ℚ) (coordinateAlgebra N)
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
    rw [show x = 0 from G.eq_zero_of_neg h hx.1]
    exact zero_mem _
  · lift i to ℕ using h.le
    exact mem_homogeneousBoundaries_resolvedAlgebras (MvPolynomial ℕ ℚ) (coordinateAlgebra N)
      (by omega) ⟨x, hx⟩

/-- Its homology in degree zero is a field. -/
theorem isField_coordinateResolution (N : ℕ) :
    IsField (algebraOf (coordinateResolution N)).1.zeroHomology :=
  MulEquiv.isField (isField_coordinateAlgebra N)
    ((zeroHomologyEquiv (coordinateResolution N) 0).trans
      (CommAlgCat.algEquivOfIso (piZeroCoordinateIso N))).toRingEquiv.toMulEquiv

/-- No sheaf is ample on the fibre over the complement of the origin of infinite-dimensional
affine space: finitely many affine loci meet only finitely many coordinate axes. -/
theorem not_isAmpleOnClassicalPoints
    (L : (QCoh (source MvPolynomial.X η) : SSet.{1}) _⦋0⦌) :
    ¬ IsAmpleOnClassicalPoints (source MvPolynomial.X η) L := by
  classical
  intro hL
  obtain ⟨-, m, n, s, -, haff, hcov⟩ := hL
  choose v hv using haff
  let A : Fin m → CommAlgCat.{0} (MvPolynomial ℕ ℚ) := fun j =>
    piZeroObj ((source MvPolynomial.X η).proj.app _ (v j).1.1.1.1)
  have hA : ∀ j, ∃ d : ℕ →₀ A j,
      (d.sum fun i a => a • algebraMap (MvPolynomial ℕ ℚ) (A j) (MvPolynomial.X i)) = 1 := fun j =>
    Finsupp.mem_span_range_iff_exists_finsupp.1
      ((Ideal.eq_top_iff_one _).1 (hasUnitValues_source MvPolynomial.X η (v j).1.1.1.1))
  choose d hd using hA
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (Finset.univ.biUnion fun j => (d j).support)
  obtain ⟨p, hp⟩ := exists_dgPoint η N
  let y : (classicalDGPoints (source MvPolynomial.X η) : SSet.{1}) _⦋0⦌ :=
    ⟨p, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun i hi =>
      hp.symm ▸ homologyVanishes_coordinateResolution N i hi⟩
  have hy : IsField (algebraOf ((classicalDGPoints.algebra _).app _ y)).1.zeroHomology :=
    (congrArg (fun σ => IsField (algebraOf σ).1.zeroHomology) hp).mpr
      (isField_coordinateResolution N)
  obtain ⟨j, hj⟩ := hcov y hy
  obtain ⟨a⟩ := (hv j).nonempty_edge ⟨y, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hj⟩
  obtain ⟨g⟩ := nonempty_hom_piZero ((((a.map (InfinityCat.fullSubcomplex _ _).ι).map
    (classicalDGPoints _).ι).map ((dgPoints (source MvPolynomial.X η)).ι ≫ fst _ _)).map
      (source MvPolynomial.X η).proj)
  have hg : piZeroObj ((source MvPolynomial.X η).proj.app _ p.1.1) =
      piZeroObj ((toAnimated _).app _ (coordinateResolution N)) :=
    congrArg piZeroObj (p.2.trans (congrArg ((toAnimated _).app _) hp))
  let φ : A j ⟶ coordinateAlgebra N := g ≫ eqToHom hg ≫ (piZeroCoordinateIso N).hom
  have := (isField_coordinateAlgebra N).nontrivial
  refine one_ne_zero (α := coordinateAlgebra N) (one_eq_zero_of_sum φ (hd j) fun i hi => ?_)
  rw [algebraMap_coordinateAlgebra, if_neg]
  rintro rfl
  exact hN (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hi⟩)

end Variables

end DerivedGeometry.UnitLocusQuotient

end
