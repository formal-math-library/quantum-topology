import Canon.DerivedGeometry.AlgebrasAgree
import Canon.DerivedGeometry.ConnectiveComplexes.Sanity
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexesHeart
import Canon.Lemmas.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.CircleExtension
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Points
import Canon.Lemmas.InfinityCat.SpacesIsDiscrete

/-!
# Tests of polynomial algebras and discrete objects

The image of the algebra in `n` variables is free on `n` elements.  The discrete animated algebras
are those equivalent to ordinary algebras, and over a ring containing `ℚ` those of dg algebras with
homology in degree zero alone; the square-zero extension of the ground ring by a circle is none.
The discrete connective complexes are equivalent to the category of modules.  Multiplication by an
element is one exactly when the element is no zero divisor, and the ground ring in a positive
degree is none.
-/

namespace DerivedGeometry.AlgebrasAgreeSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  CircleExtension

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### Polynomial algebras -/

/-- The image of a polynomial algebra. -/
abbrev image (R : PolynomialAlgebraCat k) : CommAlgCat.{u} k :=
  ((polynomialIncl k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (AsSmall.up.obj R) :
      (nerve (AsSmall.{u + 1} (PolynomialAlgebraCat k)) : SSet.{u + 1}) _⦋0⦌) :
        ComposableArrows (CommAlgCat.{u} k) 0).obj 0

/-- Maps out of the image of the algebra in `n` variables are the `n`-tuples of elements. -/
theorem nonempty_homEquiv_polynomialIncl (R : PolynomialAlgebraCat k) (A : CommAlgCat.{u} k) :
    Nonempty ((image R ⟶ A) ≃ (Fin R.arity → A)) :=
  ⟨{ toFun := fun f i => f.hom (MvPolynomial.X i)
     invFun := fun v => CommAlgCat.ofHom (MvPolynomial.aeval v)
     left_inv := fun _ => CommAlgCat.hom_ext
      (MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i)
     right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i }⟩

/-- A morphism of polynomial algebras goes to the map of algebras that it is. -/
theorem polynomialIncl_edge {R S : PolynomialAlgebraCat k} (f : R ⟶ S) :
    ((polynomialIncl k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map f) :
        (nerve (AsSmall.{u + 1} (PolynomialAlgebraCat k)) : SSet.{u + 1}) _⦋1⦌) :
          ComposableArrows (CommAlgCat.{u} k) 1).map' 0 1 = CommAlgCat.ofHom f :=
  rfl

/-! ### Discrete animated algebras -/

/-- A constant simplicial set is discrete, as an object of spaces. -/
theorem isDiscrete_of_const (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) (T : Type u)
    (hx : SSet.simplexSpace x 0 = (Functor.const SimplexCategoryᵒᵖ).obj T) :
    SSet.infinityCategoryOfSpaces.IsDiscrete x := by
  intro v n
  revert v
  rw [hx]
  intro v
  have := SSet.kanComplex_const T
  refine subsingleton_homotopyGroup_of_fillers n v fun m s hs => ⟨SSet.const v, ?_⟩
  refine hom_ext_constant fun w => ?_
  obtain ⟨e⟩ := nonempty_edge_of_π₀_eq (hs w)
  have h : s.app _ w = v := e.src_eq.symm.trans e.tgt_eq
  exact (SSet.const_app_vertex v _).trans h.symm

/-- An ordinary algebra is discrete. -/
theorem ofAlgebra_mem (A : Type u) [CommRing A] [Algebra k A] :
    animatedAlgebras.ofAlgebra (k := k) A ∈ discreteAnimatedObjects k := by
  intro R
  change SSet.infinityCategoryOfSpaces.IsDiscrete
    ((SSet.homOfVertex (SSet.diagramVertex (spacesOfFunctor (pointsFunctor (k := k) A)))).app _
      (opVertex R))
  rw [SSet.homOfVertex_diagramVertex_eq]
  exact isDiscrete_of_const _ (R.Ring →ₐ[k] A) rfl

/-- Discreteness passes to equivalent animated algebras. -/
theorem mem_discreteAnimatedObjects_of_isInvertibleEdge {A B : (animatedAlgebras k) _⦋0⦌}
    {e : Edge A B} (he : IsInvertibleEdge e) (hA : A ∈ discreteAnimatedObjects k) :
    B ∈ discreteAnimatedObjects k :=
  DerivedGeometry.mem_discreteAnimatedObjects_of_isInvertibleEdge k he hA

/-- **Discrete animated algebras are ordinary algebras**: they are the objects equivalent to the
animated algebra of an algebra. -/
theorem mem_discreteAnimatedObjects_iff_exists (A : (animatedAlgebras k) _⦋0⦌) :
    A ∈ discreteAnimatedObjects k ↔ ∃ (B : CommAlgCat.{u} k)
      (e : Edge ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ B)) A),
        IsInvertibleEdge e := by
  refine ⟨fun h => ?_, fun ⟨B, e, he⟩ => mem_discreteAnimatedObjects_of_isInvertibleEdge he
    (ofAlgebraFunctor_mem_discreteAnimatedObjects k _)⟩
  have := (vertex_mem_fullSubcomplex_iff _).2 h
  rw [← essentialImage_ofAlgebraFunctor k] at this
  obtain ⟨c, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 this
  obtain ⟨B, rfl⟩ := ComposableArrows.mk₀_surjective c
  exact ⟨B, e, he⟩

/-- Over a ring that contains `ℚ`, the animated algebra of a commutative dg algebra is discrete
exactly when the homology of the dg algebra is in degree zero alone. -/
theorem toAnimated_mem_discreteAnimatedObjects_iff [Algebra ℚ k] (R : (DGAlgebra k) _⦋0⦌) :
    (toAnimated k).app _ R ∈ discreteAnimatedObjects k ↔
      ∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf R).1.obj).HomologyVanishes i := by
  refine ⟨fun h i hi => ?_, toAnimated_mem_discreteAnimatedObjects⟩
  obtain hi | hi := hi.lt_or_gt
  · rintro x ⟨hx, -⟩
    have h₀ : x = 0 := by
      have := IsSemifree.deg_eq_bot (algebraOf R).2 i hi
      change x ∈ (algebraOf R).1.obj.deg i at hx
      rwa [this] at hx
    rw [h₀]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    have h₁ := (animatedAlgebras.isTruncated_zero_iff _).2
      ((mem_discreteAnimatedObjects_iff k _).1 h).2 n (by omega)
    rintro x ⟨hx, hd⟩
    exact (homotopyClass_eq_zero_iff (m := op ⦋0⦌) R 0 n ⟨x, hx, hd⟩).1 (h₁.elim _ _)

/-- An antisymmetric function on three vertices that is no cocycle. -/
def winding (i j : Fin 3) : k :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem winding_cocycle (a b d : Fin 3) (h : a = b ∨ b = d ∨ a = d) :
    winding (k := k) a b + winding b d = winding a d := by
  have hs : ∀ i : Fin 3, winding (k := k) i i = 0 := by
    intro i; fin_cases i <;> simp [winding]
  have ha : ∀ i j : Fin 3, winding (k := k) i j + winding j i = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [winding]
  rcases h with rfl | rfl | rfl <;> simp [hs, ha]

/-- On a simplex of the boundary no three values are distinct. -/
theorem eq_of_not_surjective {m : ℕ} (f : Fin m → Fin 3) (hf : ¬ Function.Surjective f)
    (a b d : Fin m) : f a = f b ∨ f b = f d ∨ f a = f d := by
  by_contra h
  refine hf fun j => ?_
  have h3 : j = f a ∨ j = f b ∨ j = f d := by omega
  rcases h3 with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

variable (k) in
/-- A loop winding once around the circle, as a sphere in the points of `circleAlgebra` in one
variable. -/
def sphere : (∂Δ[2] : SSet.{u}) ⟶ ((tupleFunctor (circleAlgebra k)).obj (op ⟨1⟩)).obj where
  app m := ↾fun θ => fun _ : Fin 1 => TrivSqZeroExt.inr
    ⟨fun i j => winding (stdSimplex.asOrderHom θ.1 i) (stdSimplex.asOrderHom θ.1 j),
      fun a b d => winding_cocycle _ _ _ (eq_of_not_surjective _ θ.2 a b d)⟩
  naturality m m' g := by
    ext θ
    funext _
    change _ = levelMap (k := k) g.unop.toOrderHom (TrivSqZeroExt.inr
      ⟨fun i j => winding (stdSimplex.asOrderHom θ.1 i) (stdSimplex.asOrderHom θ.1 j),
        fun a b d => winding_cocycle _ _ _ (eq_of_not_surjective _ θ.2 a b d)⟩)
    rw [levelMap, TrivSqZeroExt.map_inr]
    rfl

/-- The circle extension of a nontrivial ring is not discrete. -/
theorem circleAlgebra_not_mem [Nontrivial k] :
    animatedOfSimplicial (circleAlgebra k) ∉ discreteAnimatedObjects k := by
  intro h
  have h1 : SSet.infinityCategoryOfSpaces.IsDiscrete
      ((spacesOfFunctor ((simplicialPoints k).obj (circleAlgebra k))).app _
        (opVertex (⟨1⟩ : PolynomialAlgebraCat k))) := by
    have := h ⟨1⟩
    change SSet.infinityCategoryOfSpaces.IsDiscrete
      ((SSet.homOfVertex (SSet.diagramVertex (spacesOfFunctor
        ((simplicialPoints k).obj (circleAlgebra k))))).app _ (opVertex ⟨1⟩)) at this
    rwa [SSet.homOfVertex_diagramVertex_eq] at this
  let X : SSet.{u} := ((tupleFunctor (circleAlgebra k)).obj (op ⟨1⟩)).obj
  have : SSet.KanComplex X := ((tupleFunctor (circleAlgebra k)).obj (op ⟨1⟩)).property
  let v : X _⦋0⦌ := fun _ : Fin 1 => (0 : TrivSqZeroExt k (cocycles k (Fin 1)))
  have hv : ∀ w, (sphere k).app (op ⦋0⦌) w = v := fun w => funext fun _ => by
    refine Eq.trans (congrArg TrivSqZeroExt.inr (Subtype.ext (funext fun i => funext fun j => ?_)))
      (TrivSqZeroExt.inr_zero k)
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    have := winding_cocycle (k := k) (stdSimplex.asOrderHom w.1 i) (stdSimplex.asOrderHom w.1 i)
      (stdSimplex.asOrderHom w.1 i) (Or.inl rfl)
    simpa using this
  obtain ⟨τ, hτ⟩ := exists_filler_of_subsingleton_homotopyGroup (K := X) 1 v (h1 v) (sphere k)
    fun w => congrArg π₀.mk (hv w)
  let y : Fin 1 → TrivSqZeroExt k (cocycles k (Fin 3)) := SSet.yonedaEquiv τ
  let d : cocycles k (Fin 3) := (y 0).snd
  have he : ∀ j : Fin 3, d.1 ((SimplexCategory.δ j).toOrderHom 0)
      ((SimplexCategory.δ j).toOrderHom 1) =
        winding ((SimplexCategory.δ j).toOrderHom 0) ((SimplexCategory.δ j).toOrderHom 1) := by
    intro j
    have hj : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
        (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := fun hs => by
      obtain ⟨i, hi⟩ := hs j
      exact Fin.succAbove_ne j i hi
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋1⦌))
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hj⟩
    have e' : X.map (SimplexCategory.δ j).op (SSet.yonedaEquiv τ) =
        (sphere k).app _ ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hj⟩ := by
      have e₁ := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv τ) (SimplexCategory.δ j)
      rw [Equiv.symm_apply_apply] at e₁
      exact e₁.symm.trans e
    have e'' := congrArg (fun z : Fin 1 → TrivSqZeroExt k (cocycles k (Fin 2)) =>
      (z 0).snd.1 0 1) e'
    have e₃ : (levelMap (SimplexCategory.δ j).toOrderHom (y 0)).snd.1 0 1 =
        winding ((SimplexCategory.δ j).toOrderHom 0) ((SimplexCategory.δ j).toOrderHom 1) := e''
    rwa [levelMap, TrivSqZeroExt.snd_map] at e₃
  have h01 : d.1 0 1 = 1 := (he 2).trans (show winding (k := k) 0 1 = 1 by simp [winding])
  have h12 : d.1 1 2 = 0 := (he 0).trans (show winding (k := k) 1 2 = 0 by simp [winding])
  have h02 : d.1 0 2 = 0 := (he 1).trans (show winding (k := k) 0 2 = 0 by simp [winding])
  have := d.2 0 1 2
  rw [h01, h12, h02, add_zero] at this
  exact one_ne_zero this

/-! ### Discrete connective complexes -/

open ConnectiveComplexesSanity in
/-- The line in a degree at least zero, as a connective complex. -/
def lineObject {e : ℤ} (he : 0 ≤ e) :
    (underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨line k e, line_mem he⟩, (vertex_mem_fibre_iff _ _ _).2 (proj_line he)⟩

/-- The ground ring in degree zero is discrete. -/
theorem line_zero_mem : lineObject (k := k) (e := 0) le_rfl ∈ discreteConnectiveComplexes k :=
  fun a _ hi => ConnectiveComplexesSanity.homologyVanishes_line hi a

/-- The ground ring in a positive degree is connective and not discrete. -/
theorem line_not_mem [Nontrivial k] {e : ℤ} (he : 0 < e) :
    lineObject (k := k) he.le ∉ discreteConnectiveComplexes k :=
  fun h => ConnectiveComplexesSanity.not_homologyVanishes_line e
    (h (⟨0, Nat.one_pos⟩ : Fin 1) e he.ne')

open ConnectiveComplexesSanity in
/-- The complex `k → k` with multiplication by `a`, in degrees one and zero, is discrete exactly
when `a` is no zero divisor.  Its homology is then `k / a`, which need not be free. -/
theorem exists_twoTerm_mem_iff (a : k) :
    ∃ x : (underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌,
      (connectiveToModules k).app _ x = moduleObject (groundSemifree k) (twoTerm 0 a) ∧
        (x ∈ discreteConnectiveComplexes k ↔ a ∈ nonZeroDivisors k) := by
  refine ⟨⟨⟨(moduleObject (groundSemifree k) (twoTerm 0 a)).1,
    (twoTerm_mem_iff 0 a).2 (Or.inl le_rfl)⟩, (moduleObject (groundSemifree k) (twoTerm 0 a)).2⟩,
    rfl, fun h => mem_nonZeroDivisors_iff_right.2 fun c hc => ?_, fun h _ i hi =>
    (homologyVanishes_twoTerm_iff 0 i a).2
      ⟨fun h' => absurd h' hi, fun _ c hc => mem_nonZeroDivisors_iff_right.1 h c hc⟩⟩
  exact ((homologyVanishes_twoTerm_iff 0 1 a).1
    (h (⟨0, Nat.one_pos⟩ : Fin 1) 1 one_ne_zero)).2 rfl c hc

/-- A retract of a discrete complex in the homotopy category is discrete; in particular a complex
equivalent to a discrete one is. -/
theorem mem_discreteConnectiveComplexes_of_retract [Algebra ℚ k]
    {x y : (underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (SSet.hoObj x) (SSet.hoObj y)) (hy : y ∈ discreteConnectiveComplexes k) :
    x ∈ discreteConnectiveComplexes k := fun a i hi =>
  forall_tupleOf_of_retract (r.map (SSet.hoFunctor.map (connectiveToModules k)).toFunctor)
    (fun M => M.HomologyVanishes i) (fun g h hgh hN => hN.of_maps g h hgh)
    (fun a => hy a i hi) a

/-- The discrete connective complexes are the heart of the modules over the ground ring. -/
theorem exists_isIso_heart :
    ∃ c : (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k)) : SSet.{u + 1}),
      IsIso c ∧ c ≫ (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))).ι =
        (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k)).ι ≫
          connectiveToModules k := by
  let D := InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k)
  let T := InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))
  let c : (D : SSet.{u + 1}) ⟶ (T : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (D.ι ≫ connectiveToModules k) (range_le_fullSubcomplex _ fun v =>
      (vertex_mem_fullSubcomplex_iff _).1 v.2)
  refine ⟨c, ?_, SSet.Subcomplex.lift_ι _ _⟩
  have : ∀ d, IsIso (c.app d) := fun d => (isIso_iff_bijective _).2 ⟨fun x y h => by
    have h' : (connectiveToModules k).app d x.1 = (connectiveToModules k).app d y.1 :=
      congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1) h'))), fun z =>
    ⟨⟨⟨⟨z.1.1, fun v a i hi => z.2 v a i hi.ne⟩, z.1.2⟩, fun v => z.2 v⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

variable (k) in
/-- The ground ring is the homology in degree zero of itself. -/
def groundHomologyEquiv : k ≃+* CommDGAlgCat.zeroHomology (groundAlgebra k) :=
  RingEquiv.ofBijective (algebraMap k _) ⟨(injective_iff_map_eq_zero _).2 fun c hc => by
    obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc
    exact hy.symm, fun c => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨a.1, congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)⟩⟩

theorem moduleHomology_moduleObject [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (P : SemifreeModule R.1.obj) :
    ((moduleHomology R).app (op ⦋0⦌) (moduleObject R P)).obj 0 =
      ModuleCat.of _ (P.toDGModule.homology 0) := by
  have h : (moduleHomology R).app (op ⦋0⦌) (moduleObject R P) = _ :=
    (congrArg _ (chainMapEdge (R := R) (P := P) (Q := P) 0).src_eq.symm).trans
      (δ_naturality_apply (moduleHomology R) 1 (chainMapEdge (R := R) (P := P) (Q := P) 0).edge)
  rw [h, moduleHomology_chainMapEdge]
  rfl

/-- **The discrete connective complexes are the modules**: over a ring that contains `ℚ`, the
homology in degree zero is an equivalence to the category of modules. -/
theorem exists_isEquivalence_modules [Algebra ℚ k] :
    ∃ H : (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k) : SSet.{u + 1}) ⟶
        nerve (ModuleCat.{u} k), InfinityCat.IsEquivalence H ∧ ∀ x a,
      Nonempty ((H.app _ x).obj 0 ≃+
        ((tupleOf ((connectiveVect k).ι.app _ x.1.1).1).obj a).toDGModule.homology 0) := by
  obtain ⟨c, hc, hcι⟩ := exists_isIso_heart (k := k)
  let F := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (groundHomologyEquiv k)).functor
  refine ⟨c ≫ (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))).ι ≫
    moduleHomology (groundSemifree k) ≫ nerveMap F, ?_, fun x a => ?_⟩
  · have h := isEquivalence_heart_moduleHomology (groundSemifree k)
    have hT : SSet.Quasicategory (InfinityCat.fullSubcomplex _
      (heartObjects (groundSemifree k)) : SSet.{u + 1}) := h.1
    have hD : SSet.Quasicategory (InfinityCat.fullSubcomplex _
      (discreteConnectiveComplexes k) : SSet.{u + 1}) := quasicategory_of_iso (asIso c).symm
    simpa only [Category.assoc] using ((isEquivalence_of_isIso c).comp h).comp
      (CoherentNerve.isEquivalence_nerveMap
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (groundHomologyEquiv k)))
  · obtain ⟨M, hM⟩ := exists_eq_moduleObject (R := groundSemifree k)
      ((connectiveToModules k).app _ x.1)
    have h : ((moduleHomology (groundSemifree k)).app _
        ((connectiveToModules k).app _ x.1)).obj 0 = ModuleCat.of _ (M.toDGModule.homology 0) := by
      rw [hM, moduleHomology_moduleObject]
    have h' : tupleOf ((connectiveVect k).ι.app _ x.1.1).1 =
        ⟨groundSemifree k, FinPtd.of 1, fun _ => M⟩ :=
      congrArg (fun v => tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ v)) hM
    have hc₀ : (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))).ι.app _
        (c.app _ x) = (connectiveToModules k).app _ x.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcι _) x
    have e : ((c ≫ (InfinityCat.fullSubcomplex _ (heartObjects (groundSemifree k))).ι ≫
        moduleHomology (groundSemifree k) ≫ nerveMap F).app _ x).obj 0 =
          F.obj (ModuleCat.of _ (M.toDGModule.homology 0)) := by
      rw [← h, ← hc₀]
      rfl
    rw [e]
    revert a
    rw [h']
    exact fun _ => ⟨AddEquiv.refl _⟩

end

end DerivedGeometry.AlgebrasAgreeSanity
