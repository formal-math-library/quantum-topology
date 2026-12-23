import Canon.DerivedGeometry.AnimatedModule.Sanity
import Canon.DerivedGeometry.Derivation
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Discrete
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.IdentityArrows
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroTriangle
import Canon.Lemmas.InfinityCat.IsofibrationFibres
import Canon.Lemmas.InfinityCat.OrientedPairs
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.FurtherNotions.DerivationExamples.DerivationFibration
import Canon.Lemmas.FurtherNotions.DerivationExamples.EquivalenceCotangent
import Canon.Lemmas.FurtherNotions.DerivationExamples.ModuleEdges
import Canon.Lemmas.FurtherNotions.DerivationExamples.OrdinaryDerivations
import Canon.Lemmas.FurtherNotions.DerivationExamples.PolynomialCotangent
import Canon.Lemmas.SSet.SpacesDiscreteInvariant
import Mathlib.Data.ZMod.Basic

/-!
# Tests of derivations of animated algebras

* The triangle of a pair runs through its trivial square-zero extension; for an ordinary algebra
  and module it is `A ⟶ A ⊕ M ⟶ A`.
* The derivations of ordinary algebras into an ordinary module are the ordinary ones, and every
  derivation is a section of `B ⊕ M ⟶ B`.
* The source of a derivation of `f : A ⟶ B` is `A`, and its pair is a module over `B`.
* Derivations and modules lie over maps and algebras as an isofibration, so the fibres are
  infinity-categories that depend on the map or algebra up to equivalence only.
* A map of modules over `B`, or of derivations of `f`, lies over the identity.
* Every pair has its zero derivation over the identity of its algebra.
* The constant diagram at the algebra is not a derivation into a non-zero module.
* A zero derivation into a non-zero module is not universal: the zero map of the module and its
  identity are different maps of derivations.
* A derivation need not be zero: `d/dx` differs from the zero derivation of the same map into
  the same module.
* The identity map of every algebra has a cotangent complex, that of an equivalence is zero, and
  that of `k ⟶ k[x₁, …, xₙ]` is free on the differentials of the variables.
* A cotangent complex maps to every derivation of the same map.
* A map of derivations over an edge joins derivations of its two ends and lies over this edge; the
  squares of a triangle have its three edges as sides and are filled by it.
-/

namespace DerivedGeometry.DerivationSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

open DerivationShape

variable (k : Type u) [CommRing k]

/-- The shape: the base is below everything, the two copies of the algebra are incomparable and
both are below the extension, which is below the target. -/
theorem shape_order :
    (∀ x, base ≤ x) ∧ (∀ x, x ≤ target) ∧ (∀ b, overBase b ≤ extension) ∧
      ¬ overBase true ≤ overBase false ∧ ¬ overBase false ≤ overBase true ∧
        ¬ extension ≤ overBase true ∧ ¬ target ≤ extension := by
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_, by decide, by decide, by decide, by decide⟩
  · rcases x with _ | b | _ | _ <;> try cases b
    all_goals decide
  · rcases x with _ | b | _ | _ <;> try cases b
    all_goals decide
  · cases b <;> decide

/-- **A derivation is a map, a pair and a diagram of this shape**, in which the two copies of the
algebra are not comparable: these three determine it. -/
theorem eq_of_diagram_eq :
    ((∀ x, base ≤ x) ∧ (∀ x, x ≤ target) ∧ (∀ b, overBase b ≤ extension) ∧
      ¬ overBase true ≤ overBase false ∧ ¬ overBase false ≤ overBase true ∧
        ¬ extension ≤ overBase true ∧ ¬ target ≤ extension) ∧
    ∀ d d' : (derivations k : SSet.{u + 1}) _⦋0⦌,
      (derivations.toMap k).app _ d = (derivations.toMap k).app _ d' →
      (derivations.toPair k).app _ d = (derivations.toPair k).app _ d' →
      (derivationData.diagram k).app _ d.1 = (derivationData.diagram k).app _ d'.1 → d = d' :=
  ⟨shape_order, fun _ _ h₁ h₂ h₃ => Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))⟩

/-- The order-preserving map from the shape to three vertices that puts the two copies of the
algebra at the start, with the base. -/
def collapseVertex (x : DerivationShape) : Fin 3 :=
  match x with
  | .base => 0
  | .overBase _ => 0
  | .extension => 1
  | .target => 2

/-- The shape collapsed to the triangle `b ≤ e ≤ b'`. -/
noncomputable def collapse : nerve (ULift.{u} DerivationShape) ⟶ (Δ[2] : SSet.{u}) :=
  nerveMap (Monotone.functor (f := fun x : ULift.{u} DerivationShape =>
    (ULift.up (collapseVertex x.down) : ULift.{u} (Fin 3))) (fun x y h => by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      change collapseVertex x ≤ collapseVertex y
      rcases h with h | h
      · exact (congrArg collapseVertex (show x = y from h)).le
      · revert h
        cases x <;> cases y <;> simp [DerivationShape.height, collapseVertex])) ≫
    (SSet.stdSimplex.isoNerve.{u} 2).inv

theorem extensionTriangle_collapse : extensionTriangle.{u} ≫ collapse = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i; fin_cases i <;> rfl

theorem sourceTriangle_collapse :
    sourceTriangle.{u} ≫ collapse = SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i; fin_cases i <;> rfl

theorem algebraTriangle_collapse :
    algebraTriangle.{u} ≫ collapse = SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i; fin_cases i <;> rfl

/-- Restricting a constant diagram leaves it constant. -/
theorem curry_snd_pre {X K L : SSet.{u}} (g : K ⟶ L) :
    curry (snd L X) ≫ (pre g).app X = curry (snd K X) := by
  rw [curry_pre_app, whiskerRight_snd]

theorem curry_snd_map {X Y K : SSet.{u}} (f : X ⟶ Y) :
    curry (snd K X) ≫ (ihom K).map f = f ≫ curry (snd K Y) := by
  rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

theorem curry_snd_evalAt {X K : SSet.{u}} (v : K _⦋0⦌) :
    curry (snd K X) ≫ SSet.evalAt X v = 𝟙 X := by
  rw [SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  refine Eq.trans (congrArg (· ≫ (ihom.ev K).app X)
    (show _ = lift (SSet.const v) (𝟙 X) ≫ K ◁ curry (snd K X) by
      rw [lift_whiskerLeft, Category.id_comp])) ?_
  rw [Category.assoc, whiskerLeft_curry_ihom_ev_app]
  exact lift_snd _ _

theorem range_le_equalizerSubcomplex {W X Y : SSet.{u}} {f g : X ⟶ Y} {h : W ⟶ X}
    (e : h ≫ f = h ≫ g) : SSet.Subcomplex.range h ≤ equalizerSubcomplex f g := by
  rintro n _ ⟨x, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) x

/-- The zero derivation of a pair, as a datum: the identity of the algebra, the pair and the
diagram through the zero section. -/
noncomputable def zeroData : animatedModules k ⟶ derivationData k :=
  lift (animatedModules.toAlgebra k ≫ curry (snd _ _))
    (lift (𝟙 _) (squareZeroTriangle k ≫ (pre collapse).app _))

theorem zeroData_source (T : (Δ[2] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} DerivationShape))
    (hT : T ≫ collapse = SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1) :
    zeroData k ≫ derivationData.diagram k ≫ (pre T).app _ =
      zeroData k ≫ derivationData.map k ≫ (pre (SSet.stdSimplex.σ 1)).app _ := by
  simp only [zeroData, derivationData.diagram, derivationData.map, lift_fst_assoc, lift_snd_assoc,
    Category.assoc]
  rw [← NatTrans.comp_app, ← pre_map, hT, pre_map, NatTrans.comp_app,
    reassoc_of% (squareZeroTriangle_edge k), reassoc_of% (curry_snd_map (animatedAlgebras.ι k)),
    curry_snd_pre, curry_snd_pre]

/-- Every pair has its zero derivation over the identity of its algebra. -/
theorem zeroData_mem : SSet.Subcomplex.range (zeroData k) ≤ derivations k := by
  have h₀ : zeroData k ≫ derivationData.pair k ≫ animatedModules.toAlgebra k ≫
      animatedAlgebras.ι k = zeroData k ≫ derivationData.map k ≫
        SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
    simp only [zeroData, derivationData.pair, derivationData.map, lift_fst_assoc, lift_snd_assoc,
      Category.assoc, Category.id_comp]
    rw [reassoc_of% (curry_snd_map (animatedAlgebras.ι k)), curry_snd_evalAt, Category.comp_id]
  have h₃ : zeroData k ≫ derivationData.diagram k ≫ (pre extensionTriangle).app _ =
      zeroData k ≫ derivationData.pair k ≫ squareZeroTriangle k := by
    simp only [zeroData, derivationData.pair, derivationData.diagram, lift_fst_assoc,
      lift_snd_assoc, Category.assoc, Category.id_comp]
    rw [← NatTrans.comp_app, ← pre_map, extensionTriangle_collapse, pre_id, NatTrans.id_app,
      Category.comp_id]
  exact le_inf (range_le_equalizerSubcomplex h₀) (le_inf
    (range_le_equalizerSubcomplex (zeroData_source k _ sourceTriangle_collapse))
    (le_inf (range_le_equalizerSubcomplex (zeroData_source k _ algebraTriangle_collapse))
      (range_le_equalizerSubcomplex h₃)))

/-- The zero derivations of all pairs. -/
noncomputable def zeroDerivation : animatedModules k ⟶ (derivations k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (zeroData k) (zeroData_mem k)

/-- The zero derivation is over the identity map. -/
theorem zeroDerivation_toMap :
    zeroDerivation k ≫ derivations.toMap k = animatedModules.toAlgebra k ≫ curry (snd _ _) := by
  rw [zeroDerivation, derivations.toMap, SSet.Subcomplex.lift_ι_assoc, zeroData, lift_fst]

/-- The module of the zero derivation of a pair is that of the pair. -/
theorem zeroDerivation_toPair : zeroDerivation k ≫ derivations.toPair k = 𝟙 _ := by
  rw [zeroDerivation, derivations.toPair, SSet.Subcomplex.lift_ι_assoc, zeroData,
    derivationData.pair, lift_snd_assoc, lift_fst]

section zeroEndomorphism

/-- The natural endomorphism of the identity of pairs that sends every basis vector to zero. -/
noncomputable def killModule :
    𝟭 (PolynomialModuleCat k) ⟶ 𝟭 (PolynomialModuleCat k) where
  app P := ⟨AlgHom.id k P.algebra.Ring, 0⟩
  naturality P Q f := by
    refine PolynomialModuleCat.hom_ext ?_ ?_
    · exact (AlgHom.id_comp f.algebraMap).trans (AlgHom.comp_id f.algebraMap).symm
    · change (f.matrix.map id : Matrix (Fin P.rank) (Fin Q.rank) Q.algebra.Ring) *
          (0 : Matrix (Fin Q.rank) (Fin Q.rank) Q.algebra.Ring) =
        (0 : Matrix (Fin P.rank) (Fin P.rank) P.algebra.Ring).map f.algebraMap * f.matrix
      rw [Matrix.mul_zero, Matrix.map_zero _ (map_zero _), Matrix.zero_mul]

/-- The endomorphism, as a chain of one map on the index of pairs. -/
noncomputable def killChain :
    ComposableArrows (AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ ⥤
      AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ) 1 :=
  ComposableArrows.mk₁
    (Functor.whiskerLeft AsSmall.down
      (Functor.whiskerRight (NatTrans.op (killModule k)) AsSmall.up))

/-- The homotopy from the identity of the index of pairs to itself given by the endomorphism. -/
noncomputable def killHomotopy :
    opIndex (PolynomialModuleCat k) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ opIndex (PolynomialModuleCat k) where
  app d := ↾fun x =>
    let y : ComposableArrows (AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ) d.unop.len := x.1
    let i : Fin (d.unop.len + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom x.2
    ((i.monotone.functor ⋙ killChain k).prod' y) ⋙ Functor.uncurry.obj (𝟭 _)
  naturality _ _ _ := rfl

theorem killHomotopy_vertex (f : ⦋0⦌ ⟶ ⦋1⦌) :
    opIndex (PolynomialModuleCat k) ◁ SSet.stdSimplex.map f ≫ killHomotopy k = fst _ _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, i⟩ := x
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ) d.unop.len := y
  let i' : Fin (d.unop.len + 1) →o Fin 1 := SSet.stdSimplex.asOrderHom i
  refine CategoryTheory.Functor.ext (fun l => ?_) fun a b g => ?_
  · change ((killChain k).obj (f.toOrderHom (i' l))).obj (y'.obj l) = y'.obj l
    generalize f.toOrderHom (i' l) = t
    fin_cases t <;> rfl
  · have hid : ∀ {s t : Fin 2} (h : s ⟶ t), s = t →
        ∀ (R : AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ)
        {S : AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ} (r : R ⟶ S) (e₁ e₂),
        ((killChain k).map h).app R ≫ ((killChain k).obj t).map r =
          eqToHom e₁ ≫ r ≫ eqToHom e₂ := by
      intro s t h hst R S r e₁ e₂
      subst hst
      rw [Subsingleton.elim h (𝟙 s), CategoryTheory.Functor.map_id]
      fin_cases s <;> exact (Category.id_comp _).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact hid (s := f.toOrderHom (i' a)) (t := f.toOrderHom (i' b))
      (homOfLE (f.toOrderHom.monotone (i'.monotone (leOfHom g))))
      (congrArg f.toOrderHom (Subsingleton.elim (i' a) (i' b))) _ (y'.map g) _ _

theorem killChain_map_zeroModule {s t : Fin 2} (h : s ⟶ t)
    {R S : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ} (r : R ⟶ S) :
    let m : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ ⥤
        AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ :=
      AsSmall.down ⋙ (PolynomialModuleCat.zeroModule k).op ⋙ AsSmall.up
    ∀ e₁ e₂, ((killChain k).map h).app (m.obj R) ≫ ((killChain k).obj t).map (m.map r) =
      eqToHom e₁ ≫ m.map r ≫ eqToHom e₂ := by
  intro m e₁ e₂
  let Z := (PolynomialModuleCat.zeroModule k).obj (AsSmall.down.obj R).unop
  have hz : (killModule k).app Z = 𝟙 Z :=
    PolynomialModuleCat.hom_ext rfl (Matrix.ext fun i => i.elim0)
  have hle := leOfHom h
  have hid : ((killChain k).map (homOfLE (Fin.zero_le (1 : Fin 2)))).app (m.obj R) = 𝟙 _ := by
    change AsSmall.up.map ((killModule k).app Z).op = _
    rw [hz]
    exact CategoryTheory.Functor.map_id _ _
  fin_cases s <;> fin_cases t
  · rw [Subsingleton.elim h (𝟙 _), CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [Subsingleton.elim h (homOfLE (Fin.zero_le (1 : Fin 2)))]
    exact (congrArg (fun q => CategoryStruct.comp q _) hid).trans ((Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact absurd hle (by decide)
  · rw [Subsingleton.elim h (𝟙 _), CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem killHomotopy_zeroModule :
    opIndexMap (PolynomialModuleCat.zeroModule k) ▷ (Δ[1] : SSet.{u + 1}) ≫ killHomotopy k =
      fst _ _ ≫ opIndexMap (PolynomialModuleCat.zeroModule k) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, i⟩ := x
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := y
  let i' : Fin (d.unop.len + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom i
  let m : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ ⥤ AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ :=
    AsSmall.down ⋙ (PolynomialModuleCat.zeroModule k).op ⋙ AsSmall.up
  refine CategoryTheory.Functor.ext (fun l => ?_) fun a b g => ?_
  · change ((killChain k).obj (i' l)).obj (m.obj (y'.obj l)) = m.obj (y'.obj l)
    generalize i' l = t
    fin_cases t <;> rfl
  · exact killChain_map_zeroModule k (i'.monotone.functor.map g) (y'.map g) _ _

variable {k}

/-- The edge from a pair to itself given by the zero map of its module. -/
noncomputable def killEdge (X : (animatedModules k) _⦋0⦌) : (animatedModules k) _⦋1⦌ :=
  ⟨SSet.yonedaEquiv (curry (killHomotopy k ≫ SSet.homOfVertex X.1)), fun v => by
    have h : ((ihom (opIndex (PolynomialModuleCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).map v.op
          (SSet.yonedaEquiv (curry (killHomotopy k ≫ SSet.homOfVertex X.1))) = X.1 := by
      rw [SSet.yonedaEquiv_naturality, ← curry_natural_left, reassoc_of% (killHomotopy_vertex k v)]
      exact SSet.diagramVertex_homOfVertex_eq X.1
    have h₁ := X.2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h₁
    exact (congrArg (· ∈ {F | IsProductPreservingModule k (SSet.homOfVertex F)}) h).mpr h₁⟩

theorem killEdge_δ (X : (animatedModules k) _⦋0⦌) (j : Fin 2) :
    (animatedModules k).δ j (killEdge X) = X := by
  refine Subtype.ext ?_
  change ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map
    (SimplexCategory.δ j).op (SSet.yonedaEquiv (curry (killHomotopy k ≫ SSet.homOfVertex X.1))) = _
  rw [SSet.yonedaEquiv_naturality, ← curry_natural_left, reassoc_of% (killHomotopy_vertex k _)]
  exact SSet.diagramVertex_homOfVertex_eq X.1

/-- The zero map of the module does nothing to the algebra. -/
theorem toAlgebra_killEdge (X : (animatedModules k) _⦋0⦌) :
    (animatedModules.toAlgebra k).app _ (killEdge X) =
      (animatedAlgebras k).σ 0 ((animatedModules.toAlgebra k).app _ X) := by
  refine Subtype.ext ?_
  change ((pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app
      SSet.infinityCategoryOfSpaces.{u}).app _
        (SSet.yonedaEquiv (curry (killHomotopy k ≫ SSet.homOfVertex X.1))) =
    ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map
      (SimplexCategory.σ 0).op (((pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u}).app _ X.1)
  rw [SSet.pre_app_yonedaEquiv_curry, reassoc_of% (killHomotopy_zeroModule k),
    ← SSet.diagramVertex_homOfVertex_eq X.1, SSet.homOfVertex_diagramVertex_eq,
    SSet.pre_app_diagramVertex, SSet.map_diagramVertex]

end zeroEndomorphism

section notUniversal

variable {k}

/-- The identity map of an algebra, as a map of animated algebras. -/
noncomputable def identityMap (X : (animatedModules k) _⦋0⦌) : (animatedAlgebraMaps k) _⦋0⦌ :=
  (curry (snd (Δ[1] : SSet.{u + 1}) (animatedAlgebras k))).app _
    ((animatedModules.toAlgebra k).app _ X)

theorem app_app_eq {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ W} {l : W ⟶ Z}
    (e : f ≫ g = h ≫ l) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    g.app n (f.app n x) = l.app n (h.app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e n) x

theorem toMap_zeroDerivation {n : SimplexCategoryᵒᵖ} (x : (animatedModules k).obj n) :
    (derivations.toMap k).app n ((zeroDerivation k).app n x) =
      (curry (snd (Δ[1] : SSet.{u + 1}) (animatedAlgebras k))).app n
        ((animatedModules.toAlgebra k).app n x) :=
  app_app_eq (zeroDerivation_toMap k) n x

theorem toPair_zeroDerivation {n : SimplexCategoryᵒᵖ} (x : (animatedModules k).obj n) :
    (derivations.toPair k).app n ((zeroDerivation k).app n x) = x :=
  app_app_eq ((zeroDerivation_toPair k).trans (Category.comp_id _).symm) n x

/-- The zero derivation, in the fibre over the identity. -/
noncomputable def zeroVertex (X : (animatedModules k) _⦋0⦌) :
    (InfinityCat.fibre (derivations.toMap k) (identityMap X) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(zeroDerivation k).app _ X, by
    change _ ∈ (SSet.Subcomplex.ofSimplex (identityMap X)).obj _
    rw [SSet.vertex_mem_ofSimplex_iff]
    exact toMap_zeroDerivation X⟩

/-- The module of the zero derivation of a pair is that of the pair. -/
theorem derivationsOf_pair_zeroVertex (X : (animatedModules k) _⦋0⦌) :
    derivationsOf.pair (zeroVertex X) = X :=
  toPair_zeroDerivation X

/-- The zero map of the module, as an edge of derivations in the fibre over the identity. -/
noncomputable def killDerivation (X : (animatedModules k) _⦋0⦌) :
    (InfinityCat.fibre (derivations.toMap k) (identityMap X) : SSet.{u + 1}) _⦋1⦌ :=
  ⟨(zeroDerivation k).app _ (killEdge X), by
    change (derivations.toMap k).app _ _ ∈ (SSet.Subcomplex.ofSimplex (identityMap X)).obj _
    rw [toMap_zeroDerivation, toAlgebra_killEdge, SSet.Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨(SimplexCategory.σ 0), (NatTrans.naturality_apply _ _ _).symm⟩⟩

/-- The same, as an edge from the zero derivation to itself. -/
noncomputable def killLoop (X : (animatedModules k) _⦋0⦌) :
    SSet.Edge (zeroVertex X) (zeroVertex X) :=
  SSet.Edge.mk (killDerivation X)
    (Subtype.ext ((NatTrans.naturality_apply (zeroDerivation k) _ _).symm.trans
      (congrArg _ (killEdge_δ X 1))))
    (Subtype.ext ((NatTrans.naturality_apply (zeroDerivation k) _ _).symm.trans
      (congrArg _ (killEdge_δ X 0))))

/-- The value of a simplex of pairs at the pair with no variable and one basis vector. -/
noncomputable def valueAtVector : animatedModules k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  animatedModules.ι k ≫
    SSet.evalAt _ (opVertex (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))

theorem valueAtVector_ofModule (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] :
    valueAtVector.app _ (animatedModules.ofModule (k := k) A M) =
      (spacesOfFunctor (modulePointsFunctor (k := k) A M)).app _
        (opVertex (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) :=
  SSet.evalAt_app_diagramVertex (spacesOfFunctor (modulePointsFunctor (k := k) A M))
    (opVertex (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))

theorem valueAtVector_killEdge (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] :
    valueAtVector.app _ (killEdge (animatedModules.ofModule (k := k) A M)) =
      (spacesOfFunctor (modulePointsFunctor (k := k) A M)).app _
        (opEdge ((killModule k).app (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))) := by
  change (SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
      (opVertex (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))).app _
    (SSet.yonedaEquiv (curry (killHomotopy k ≫
      SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1))) = _
  rw [← SSet.yonedaEquiv_comp, SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const,
    Category.comp_id, show SSet.homOfVertex (animatedModules.ofModule (k := k) A M).1 = _ from
      SSet.homOfVertex_diagramVertex_eq _]
  refine (congrArg (fun h => SSet.yonedaEquiv (h ≫ (ihom.ev _).app _))
    (show _ = lift (SSet.const (opVertex (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ opIndex (PolynomialModuleCat k) ◁
          curry (killHomotopy k ≫ spacesOfFunctor (modulePointsFunctor (k := k) A M)) by
      rw [lift_whiskerLeft, Category.id_comp])).trans ?_
  rw [Category.assoc, whiskerLeft_curry_ihom_ev_app]
  exact congrArg ((spacesOfFunctor (modulePointsFunctor (k := k) A M)).app _)
    (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- A zero derivation into a non-zero module is not universal: it has two different maps to
itself. -/
theorem not_isCotangentComplex_zero {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Nontrivial M] :
    ¬ IsCotangentComplex (identityMap (animatedModules.ofModule (k := k) A M))
      (zeroVertex (animatedModules.ofModule (k := k) A M)) := by
  intro hd
  let X := animatedModules.ofModule (k := k) A M
  let F := (InfinityCat.fibre (derivations.toMap k) (identityMap X)).ι ≫ derivations.toPair k ≫
    valueAtVector
  obtain ⟨σ, h₀, hσ⟩ := InfinityCat.exists_boundary_two (killLoop X) (SSet.Edge.id (zeroVertex X))
    (SSet.Edge.id (zeroVertex X))
  obtain ⟨c⟩ := hσ.1 (hd 1 σ h₀)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let P : PolynomialModuleCat k := ⟨⟨0⟩, 1⟩
  let x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M) :=
    (MvPolynomial.aeval fun i : Fin 0 => i.elim0, fun _ => m)
  let q : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M) → ULift.{u} Bool :=
    fun z => ⟨@decide (z.2 ⟨0, Nat.zero_lt_one⟩ = 0) (Classical.propDecidable _)⟩
  let v := (spacesOfFunctor (modulePointsFunctor (k := k) A M)).app _ (opVertex P)
  have hF₀ : F.app _ (zeroVertex X) = v :=
    (congrArg (valueAtVector.app _) (toPair_zeroDerivation X)).trans (valueAtVector_ofModule A M)
  have hF₁ : F.app _ (killLoop X).edge = (spacesOfFunctor (modulePointsFunctor (k := k) A M)).app _
      (opEdge ((killModule k).app P)) :=
    (congrArg (valueAtVector.app _) (toPair_zeroDerivation (killEdge X))).trans
      (valueAtVector_killEdge A M)
  let g : (v.obj ⟨⟨0⟩⟩).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) :=
    (Functor.const SimplexCategoryᵒᵖ).map (↾q)
  let e₀₁ : SSet.Truncated.Edge (X := (SSet.truncation 2).obj SSet.infinityCategoryOfSpaces.{u})
      v v :=
    { edge := (spacesOfFunctor (modulePointsFunctor (k := k) A M)).app _
        (opEdge ((killModule k).app P))
      src_eq := (NatTrans.naturality_apply (spacesOfFunctor (modulePointsFunctor (k := k) A M))
        (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
      tgt_eq := (NatTrans.naturality_apply (spacesOfFunctor (modulePointsFunctor (k := k) A M))
        (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)) }
  have hd₁ : SSet.infinityCategoryOfSpaces.{u}.σ 0 v = F.app _ (SSet.Edge.id (zeroVertex X)).edge :=
    ((congrArg _ hF₀.symm).trans (NatTrans.naturality_apply F _ _).symm)
  have := SSet.kanComplexNerve.truncEdgeMap_comp (e₀₁ := e₀₁)
    (e₁₂ := SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj SSet.infinityCategoryOfSpaces.{u})
      v)
    (e₀₂ := SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj SSet.infinityCategoryOfSpaces.{u})
      v)
    ⟨F.app _ c.simplex, (NatTrans.naturality_apply F _ _).symm.trans ((congrArg _ c.d₂).trans hF₁),
      (NatTrans.naturality_apply F _ _).symm.trans ((congrArg _ c.d₀).trans hd₁.symm),
      (NatTrans.naturality_apply F _ _).symm.trans ((congrArg _ c.d₁).trans hd₁.symm)⟩ g
  rw [SSet.kanComplexNerve.truncEdgeMap_id, Category.id_comp] at this
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) x
  have hmap : (SSet.kanComplexNerve.truncEdgeMap e₀₁).app (op ⦋0⦌) x =
      (x.1.comp (AlgHom.id k P.algebra.Ring), fun _ => (0 : M)) := by
    have e : SSet.kanComplexNerve.edgeMap e₀₁.edge =
        ((modulePointsFunctor (k := k) A M).map ((killModule k).app P).op).hom :=
      edgeMap_spacesOfFunctor _ ((killModule k).app P)
    refine (congrArg (fun f => f.app (op ⦋0⦌) x) e).trans ?_
    refine Prod.ext rfl (funext fun i => ?_)
    have z : ∀ i : Fin P.rank,
        ∑ j, x.1 ((0 : Matrix (Fin P.rank) (Fin P.rank) P.algebra.Ring) i j) • x.2 j = 0 := by
      simp
    exact z i
  replace h := ((congrArg (g.app (op ⦋0⦌)) hmap).symm.trans h)
  have h' : q (x.1.comp (AlgHom.id k P.algebra.Ring), fun _ => (0 : M)) = q x := h
  simp [q, x, hm] at h'

/-- Over every non-zero ring some derivation is not universal. -/
theorem exists_derivation_not_universal [Nontrivial k] :
    ∃ f d, ¬ IsCotangentComplex (k := k) f d :=
  ⟨_, _, not_isCotangentComplex_zero (k := k) (A := k) (M := k)⟩

end notUniversal

section mapsOver

variable {k}

/-- The source of a derivation over the identity of an algebra is that algebra. -/
theorem source_zeroVertex (X : (animatedModules k) _⦋0⦌) :
    derivationsOf.source (zeroVertex X) = (animatedModules.toAlgebra k).app _ X := by
  change (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
    ((derivations.toMap k).app _ ((zeroDerivation k).app _ X)) = _
  rw [toMap_zeroDerivation]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (curry_snd_evalAt (X := animatedAlgebras k)
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (op ⦋0⦌)) _

/-- The module of a pair is a module over its algebra. -/
theorem mem_modulesOver (X : (animatedModules k) _⦋0⦌) :
    ∃ M : (modulesOver ((animatedModules.toAlgebra k).app _ X)) _⦋0⦌, M.1 = X :=
  ⟨⟨X, (SSet.vertex_mem_ofSimplex_iff _ _).2 rfl⟩, rfl⟩

/-- A module over `B` is a pair whose algebra is `B`. -/
theorem toAlgebra_of_modulesOver {B : (animatedAlgebras k) _⦋0⦌} (M : (modulesOver B) _⦋0⦌) :
    (animatedModules.toAlgebra k).app _ M.1 = B :=
  (SSet.vertex_mem_ofSimplex_iff _ _).1 M.2

/-- In every dimension the modules over `B` are the pairs with constant algebra `B`: a family of
pairs is one of modules over `B` exactly if its algebras are constantly `B`. -/
theorem exists_family_modulesOver_iff {T : SSet.{u + 1}} (F : T ⟶ animatedModules k)
    (B : (animatedAlgebras k) _⦋0⦌) :
    (∃ G : T ⟶ modulesOver B, G ≫ SSet.Subcomplex.ι _ = F) ↔
      F ≫ animatedModules.toAlgebra k = SSet.const B := by
  refine ⟨?_, fun h => ⟨SSet.Subcomplex.lift F (InfinityCat.range_le_fibre _ _ _ h),
    SSet.Subcomplex.lift_ι _ _⟩⟩
  rintro ⟨G, rfl⟩
  rw [Category.assoc, InfinityCat.fibre_ι_comp, SSet.comp_const]

/-- A map of derivations over an edge runs from a derivation of its source to one of its
target. -/
theorem ends_of_isMapOver {s : (animatedAlgebraMaps k) _⦋1⦌} {f f' : (animatedAlgebraMaps k) _⦋0⦌}
    {d : (derivationsOf f) _⦋0⦌} {d' : (derivationsOf f') _⦋0⦌}
    {e : (derivations k : SSet.{u + 1}) _⦋1⦌} (h : derivations.IsMapOver s d d' e) :
    (animatedAlgebraMaps k).δ 1 s = f ∧ (animatedAlgebraMaps k).δ 0 s = f' := by
  constructor
  · rw [← h.1]
    exact (NatTrans.naturality_apply (derivations.toMap k) _ e).symm.trans
      ((congrArg _ h.2.1).trans ((SSet.vertex_mem_ofSimplex_iff _ _).1 d.2))
  · rw [← h.1]
    exact (NatTrans.naturality_apply (derivations.toMap k) _ e).symm.trans
      ((congrArg _ h.2.2).trans ((SSet.vertex_mem_ofSimplex_iff _ _).1 d'.2))

/-- The zero map of a module is a map of derivations over the identity of its algebra. -/
theorem isMapOver_killDerivation (X : (animatedModules k) _⦋0⦌) :
    derivations.IsMapOver ((animatedAlgebraMaps k).σ 0 (identityMap X)) (zeroVertex X)
      (zeroVertex X) (killDerivation X).1 := by
  refine ⟨?_, congrArg Subtype.val (killLoop X).src_eq, congrArg Subtype.val (killLoop X).tgt_eq⟩
  change (derivations.toMap k).app _ ((zeroDerivation k).app _ (killEdge X)) = _
  rw [toMap_zeroDerivation, toAlgebra_killEdge]
  exact NatTrans.naturality_apply _ _ _

/-- A map of pairs `(B, M) ⟶ (B', M')` is a map of their zero derivations over the square from the
identity of `B` to the identity of `B'`. -/
theorem isMapOver_zeroDerivation (x : (animatedModules k) _⦋1⦌) :
    derivations.IsMapOver
      ((curry (snd (Δ[1] : SSet.{u + 1}) (animatedAlgebras k))).app _
        ((animatedModules.toAlgebra k).app _ x))
      (zeroVertex ((animatedModules k).δ 1 x)) (zeroVertex ((animatedModules k).δ 0 x))
      ((zeroDerivation k).app _ x) := by
  refine ⟨toMap_zeroDerivation x, ?_, ?_⟩
  · exact SSet.δ_naturality_apply (zeroDerivation k) 1 x
  · exact SSet.δ_naturality_apply (zeroDerivation k) 0 x

end mapsOver

section squares

variable {k}

/-- The maps at the two ends of a square named by a homotopy are its restrictions to the vertices
of the interval. -/
theorem homOfVertex_δ_yonedaEquiv (G : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k) :
    SSet.homOfVertex ((animatedAlgebraMaps k).δ 1 (SSet.yonedaEquiv (curry G))) =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G ∧
      SSet.homOfVertex ((animatedAlgebraMaps k).δ 0 (SSet.yonedaEquiv (curry G))) =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G := by
  constructor
  · rw [← SSet.yonedaEquiv_symm_app_vertex_zero, Equiv.symm_apply_apply, homOfVertex_curry]
  · rw [← SSet.yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply, homOfVertex_curry]

/-- An edge of `Δ[2]` composed with a triangle is the face of the triangle. -/
theorem face_eq (σ : (animatedAlgebras k) _⦋2⦌) (j : Fin 3) (l : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])
    (hl : l = SSet.stdSimplex.δ j) :
    l ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm ((animatedAlgebras k).δ j σ) := by
  rw [hl, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]

/-- For a triangle `A ⟶ B ⟶ C` the first square runs from `A ⟶ B` to `A ⟶ C`. -/
theorem ends_firstSquare (σ : (animatedAlgebras k) _⦋2⦌) :
    SSet.homOfVertex ((animatedAlgebraMaps k).δ 1 (firstSquare σ)) =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 σ) ∧
      SSet.homOfVertex ((animatedAlgebraMaps k).δ 0 (firstSquare σ)) =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 1 σ) := by
  rw [firstSquare, (homOfVertex_δ_yonedaEquiv _).1, (homOfVertex_δ_yonedaEquiv _).2]
  refine ⟨(Category.assoc _ _ _).symm.trans (face_eq σ 2 _ ?_),
    (Category.assoc _ _ _).symm.trans (face_eq σ 1 _ ?_)⟩ <;>
  · apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i; fin_cases i <;> rfl

/-- For a triangle `A ⟶ B ⟶ C` the second square runs from `A ⟶ C` to `B ⟶ C`. -/
theorem ends_secondSquare (σ : (animatedAlgebras k) _⦋2⦌) :
    SSet.homOfVertex ((animatedAlgebraMaps k).δ 1 (secondSquare σ)) =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 1 σ) ∧
      SSet.homOfVertex ((animatedAlgebraMaps k).δ 0 (secondSquare σ)) =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 0 σ) := by
  rw [secondSquare, (homOfVertex_δ_yonedaEquiv _).1, (homOfVertex_δ_yonedaEquiv _).2]
  refine ⟨(Category.assoc _ _ _).symm.trans (face_eq σ 1 _ ?_),
    (Category.assoc _ _ _).symm.trans (face_eq σ 0 _ ?_)⟩ <;>
  · apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i; fin_cases i <;> rfl

/-- The sides of the two squares of a triangle `A ⟶ B ⟶ C` that are not its ends: the identity of
`A` and `B ⟶ C` for the first, and `A ⟶ B` and the identity of `C` for the second. -/
theorem sides_squares (σ : (animatedAlgebras k) _⦋2⦌) :
    (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ (firstSquare σ) =
        (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 σ)) ∧
      (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ (firstSquare σ) =
        (animatedAlgebras k).δ 0 σ ∧
      (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ (secondSquare σ) =
        (animatedAlgebras k).δ 2 σ ∧
      (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ (secondSquare σ) =
        (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 σ)) := by
  have key (g : Fin 2 → Fin 2 → Fin 3) (hg) (i : Fin 2) (l : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])
      (hl : ∀ j : Fin 2, SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv l) j = g i j) :
      (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)).app _ (SSet.yonedaEquiv (curry
        (squareToTriangle g hg ≫ SSet.yonedaEquiv.symm σ))) =
        SSet.yonedaEquiv (l ≫ SSet.yonedaEquiv.symm σ) := by
    rw [← SSet.yonedaEquiv_comp, SSet.curry_comp_evalAt, ← Category.assoc]
    refine congrArg (fun f => SSet.yonedaEquiv (f ≫ SSet.yonedaEquiv.symm σ)) ?_
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    exact fun j => (hl j).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (key _ _ 0 (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 2) ?_).trans ?_
    · intro j; fin_cases j <;> rfl
    · rw [Category.assoc, Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply]
  · refine (key _ _ 1 (SSet.stdSimplex.δ 0) ?_).trans ?_
    · intro j; fin_cases j <;> rfl
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  · refine (key _ _ 0 (SSet.stdSimplex.δ 2) ?_).trans ?_
    · intro j; fin_cases j <;> rfl
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  · refine (key _ _ 1 (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0) ?_).trans ?_
    · intro j; fin_cases j <;> rfl
    · rw [Category.assoc, Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply]

/-- The map from the source to the source, or from the target to the target, of a square between two
maps of algebras. -/
noncomputable def side (i : Fin 2) (s : (animatedAlgebraMaps k) _⦋1⦌) : (animatedAlgebras k) _⦋1⦌ :=
  (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)).app _ s

/-- The same sides, by name. -/
theorem side_squares (σ : (animatedAlgebras k) _⦋2⦌) :
    side 0 (firstSquare σ) =
        (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 σ)) ∧
      side 1 (firstSquare σ) = (animatedAlgebras k).δ 0 σ ∧
      side 0 (secondSquare σ) = (animatedAlgebras k).δ 2 σ ∧
      side 1 (secondSquare σ) =
        (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 σ)) :=
  sides_squares σ

/-- In both squares of a triangle `A ⟶ B ⟶ C` the half with the corners `A`, `B`, `C` is the
triangle itself, and the other half is the map `A ⟶ C` after the identity of `A` or before that of
`C`. -/
theorem triangles_squares (σ : (animatedAlgebras k) _⦋2⦌) :
    lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0) ≫
        uncurry (SSet.yonedaEquiv.symm (firstSquare σ)) = SSet.yonedaEquiv.symm σ ∧
      lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1) ≫
        uncurry (SSet.yonedaEquiv.symm (firstSquare σ)) =
          SSet.yonedaEquiv.symm ((animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 1 σ)) ∧
      lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1) ≫
        uncurry (SSet.yonedaEquiv.symm (secondSquare σ)) = SSet.yonedaEquiv.symm σ ∧
      lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0) ≫
        uncurry (SSet.yonedaEquiv.symm (secondSquare σ)) =
          SSet.yonedaEquiv.symm ((animatedAlgebras k).σ 1 ((animatedAlgebras k).δ 1 σ)) := by
  have key (g : Fin 2 → Fin 2 → Fin 3) (hg) (i j : Fin 2) (l : (Δ[2] : SSet.{u + 1}) ⟶ Δ[2])
      (h : ∀ v : Fin 3, g (i.predAbove v) (j.predAbove v) =
        SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv l) v) :
      lift (SSet.stdSimplex.σ i) (SSet.stdSimplex.σ j) ≫ uncurry (SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (curry (squareToTriangle.{u + 1} g hg ≫ SSet.yonedaEquiv.symm σ)))) =
          l ≫ SSet.yonedaEquiv.symm σ := by
    rw [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ SSet.yonedaEquiv.symm σ) ?_
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ h
  have hδ (i : Fin 2) : (SSet.stdSimplex.σ i ≫ SSet.stdSimplex.δ 1) ≫ SSet.yonedaEquiv.symm σ =
      SSet.yonedaEquiv.symm ((animatedAlgebras k).σ i ((animatedAlgebras k).δ 1 σ)) := by
    rw [Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.σ_comp_yonedaEquiv_symm]
  exact ⟨(key _ _ 1 0 (𝟙 _) (by decide)).trans (Category.id_comp _),
    (key _ _ 0 1 _ (by decide)).trans (hδ 0),
    (key _ _ 0 1 (𝟙 _) (by decide)).trans (Category.id_comp _),
    (key _ _ 1 0 _ (by decide)).trans (hδ 1)⟩

/-- One of the two triangles into which the diagonal cuts a square between two maps of algebras: for
`i = 1` it runs along the first map and then along the targets, for `i = 0` along the sources and
then along the second map. -/
noncomputable def half (i : Fin 2) (s : (animatedAlgebraMaps k) _⦋1⦌) :
    (Δ[2] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  lift (SSet.stdSimplex.σ i) (SSet.stdSimplex.σ i.rev) ≫ uncurry (SSet.yonedaEquiv.symm s)

/-- The same triangles, by name. -/
theorem half_squares (σ : (animatedAlgebras k) _⦋2⦌) :
    half 1 (firstSquare σ) = SSet.yonedaEquiv.symm σ ∧
      half 0 (firstSquare σ) =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 1 σ)) ∧
      half 0 (secondSquare σ) = SSet.yonedaEquiv.symm σ ∧
      half 1 (secondSquare σ) =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).σ 1 ((animatedAlgebras k).δ 1 σ)) :=
  triangles_squares σ

end squares

/-- The middle vertex of the triangle of a pair is its trivial square-zero extension. -/
theorem squareZeroTriangle_middle (k : Type u) [CommRing k] :
    squareZeroTriangle k ≫ SSet.evalAt (algebraPresheaves k)
        (SSet.stdSimplex.obj₀Equiv.symm 1) =
      animatedModules.trivialSquareZero k ≫ animatedAlgebras.ι k :=
  squareZeroTriangle_vertex_one k

section notDerivation

variable (k : Type) [CommRing k]

/-- The pair with the diagram constant at its algebra. -/
noncomputable def constantData : animatedModules k ⟶ derivationData k :=
  lift (animatedModules.toAlgebra k ≫ curry (snd _ _))
    (lift (𝟙 _) (animatedModules.toAlgebra k ≫ animatedAlgebras.ι k ≫ curry (snd _ _)))

/-- The constant diagram at the algebra is not a derivation into a non-zero module: its middle
vertex is not the square-zero extension. -/
theorem constantData_not_mem (A M : Type) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Finite A] [Nontrivial A] [Finite M] [Nontrivial M] :
    (constantData k).app _ (animatedModules.ofModule (k := k) A M) ∉
      (derivations k).obj (op ⦋0⦌) := by
  intro h
  have h₄ := congrArg ((SSet.evalAt (algebraPresheaves k)
    (SSet.stdSimplex.obj₀Equiv.symm 1)).app _) h.2.2.2
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (squareZeroTriangle_vertex_one k)
    (op ⦋0⦌)) (animatedModules.ofModule (k := k) A M)
  have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (show constantData k ≫ derivationData.diagram k ≫ (pre extensionTriangle).app _ ≫
        SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k by
      simp only [constantData, derivationData.diagram, lift_snd_assoc, Category.assoc]
      rw [reassoc_of% (curry_snd_pre (X := algebraPresheaves k) extensionTriangle),
        curry_snd_evalAt, Category.comp_id]) (op ⦋0⦌)) (animatedModules.ofModule (k := k) A M)
  have e := (e₀.symm.trans h₄).trans e₁
  have hw := congrArg (fun F => spaceAt (SSet.homOfVertex F) (⟨1⟩ : PolynomialAlgebraCat k)) e
  obtain ⟨a⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points k A M
  obtain ⟨b⟩ := AnimatedModuleSanity.nonempty_trivialSquareZero_points k A M
  have hc := Nat.card_congr (a.symm.trans ((Equiv.cast (congrArg (fun S : SSet.{0} => S _⦋0⦌)
    hw)).trans b))
  rw [Nat.card_prod] at hc
  have := Finite.one_lt_card (α := M)
  nlinarith [Finite.one_lt_card (α := A)]

/-- The middle vertex of the triangle of a non-zero module is not the algebra. -/
theorem squareZeroTriangle_middle_ne (A M : Type) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Finite A] [Nontrivial A] [Finite M] [Nontrivial M] :
    (squareZeroTriangle k ≫ SSet.evalAt (algebraPresheaves k)
        (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ (animatedModules.ofModule (k := k) A M) ≠
      (animatedModules.toAlgebra k ≫ animatedAlgebras.ι k).app _
        (animatedModules.ofModule (k := k) A M) := by
  rw [squareZeroTriangle_vertex_one]
  intro e
  have hw := congrArg (fun F => spaceAt (SSet.homOfVertex F) (⟨1⟩ : PolynomialAlgebraCat k)) e
  obtain ⟨a⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points k A M
  obtain ⟨b⟩ := AnimatedModuleSanity.nonempty_trivialSquareZero_points k A M
  have hc := Nat.card_congr (b.symm.trans ((Equiv.cast (congrArg (fun S : SSet.{0} => S _⦋0⦌)
    hw)).trans a))
  rw [Nat.card_prod] at hc
  have := Finite.one_lt_card (α := M)
  nlinarith [Finite.one_lt_card (α := A)]

end notDerivation

section examples

/-- The zero derivation of `F₂ × F₂` over `F₂` into itself. -/
noncomputable abbrev zeroOfSquare : Derivation (ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) := 0

/-- The map `F₂ ⟶ F₂ × F₂` has different ends. -/
theorem ends_discreteDerivationMap_ne :
    (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
        (discreteDerivationMap (ZMod 2) zeroOfSquare) ≠
      (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
        (discreteDerivationMap (ZMod 2) zeroOfSquare) := by
  intro h
  have h₀ : ((SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (discreteDerivationMap (ZMod 2) zeroOfSquare)).1 =
      SSet.diagramVertex (spacesOfFunctor
        (PolynomialAlgebraCat.points (k := ZMod 2) (ZMod 2) ⋙ discreteKanComplex)) := by
    rw [discreteDerivationMap, SSet.evalAt_app_diagramVertex]
    exact (congrArg ((shapeDiagram (k := ZMod 2) zeroOfSquare).app (op ⦋0⦌))
      (baseTargetEdge_vertex 0)).trans (shapeDiagram_vertex _ _)
  have h₁ : ((SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
      (discreteDerivationMap (ZMod 2) zeroOfSquare)).1 =
      ((animatedModules.toAlgebra (ZMod 2)).app _
        (animatedModules.ofModule (k := ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2))).1 := by
    rw [discreteDerivationMap, SSet.evalAt_app_diagramVertex]
    exact (congrArg ((shapeDiagram (k := ZMod 2) zeroOfSquare).app (op ⦋0⦌))
      (baseTargetEdge_vertex 1)).trans (shapeDiagram_target _)
  have hw := congrArg (fun F => spaceAt (SSet.homOfVertex F) (⟨1⟩ : PolynomialAlgebraCat (ZMod 2)))
    (h₀.symm.trans ((congrArg Subtype.val h).trans h₁))
  obtain ⟨b⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points (ZMod 2) (ZMod 2 × ZMod 2)
    (ZMod 2 × ZMod 2)
  have a : (spaceAt (SSet.homOfVertex (SSet.diagramVertex (spacesOfFunctor
      (PolynomialAlgebraCat.points (k := ZMod 2) (ZMod 2) ⋙ discreteKanComplex))))
      (⟨1⟩ : PolynomialAlgebraCat (ZMod 2))) _⦋0⦌ ≃ ZMod 2 := by
    rw [SSet.homOfVertex_diagramVertex_eq, spaceAt_spacesOfFunctor]
    exact { toFun := fun φ =>
              (show MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] ZMod 2 from φ) (MvPolynomial.X 0)
            invFun := fun a =>
              (MvPolynomial.aeval fun _ => a : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] ZMod 2)
            left_inv := fun φ => MvPolynomial.algHom_ext fun i => by
              rw [Subsingleton.elim i 0]; simp
            right_inv := fun a => by simp }
  exact absurd (Fintype.card_congr (a.symm.trans ((Equiv.cast (congrArg (fun S : SSet.{0} =>
    S _⦋0⦌) hw)).trans b))) (by decide)

/-- The map of a derivation need not be an identity: some derivation has different source and
target. -/
theorem exists_toMap_ends_ne :
    ∃ d : (derivations (ZMod 2) : SSet.{1}) _⦋0⦌,
      (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
          ((derivations.toMap (ZMod 2)).app _ d) ≠
        (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
          ((derivations.toMap (ZMod 2)).app _ d) :=
  ⟨discreteDerivation (ZMod 2) zeroOfSquare, ends_discreteDerivationMap_ne⟩

/-- The source of a derivation need not be the target of its map. -/
theorem exists_source_ne_target :
    ∃ (f : (animatedAlgebraMaps (ZMod 2)) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌),
      derivationsOf.source d ≠
        (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ f :=
  ⟨discreteDerivationMap (ZMod 2) zeroOfSquare,
    ⟨discreteDerivation (ZMod 2) zeroOfSquare, (SSet.vertex_mem_ofSimplex_iff _ _).2 rfl⟩,
    ends_discreteDerivationMap_ne⟩

/-- The two squares of a triangle differ for the triangle `A ⟶ A ⟶ B` of a map that is no
identity. -/
theorem exists_firstSquare_ne_secondSquare :
    ∃ σ : (animatedAlgebras (ZMod 2)) _⦋2⦌, firstSquare σ ≠ secondSquare σ := by
  let p := SSet.homOfVertex (discreteDerivationMap (ZMod 2) zeroOfSquare)
  let e := SSet.yonedaEquiv p
  refine ⟨(animatedAlgebras (ZMod 2)).σ 0 e, fun h => ?_⟩
  have h' := congrArg (fun s => SSet.homOfVertex ((animatedAlgebraMaps (ZMod 2)).δ 1 s)) h
  rw [(ends_firstSquare _).1, (ends_secondSquare _).1] at h'
  replace h' := SSet.yonedaEquiv.symm.injective h'
  have e₁ : (animatedAlgebras (ZMod 2)).δ (1 : Fin 3)
      ((animatedAlgebras (ZMod 2)).σ (0 : Fin 2) e) = e := SSet.δ_comp_σ_succ_apply (i := 0) e
  have e₂ : (animatedAlgebras (ZMod 2)).δ (2 : Fin 3)
      ((animatedAlgebras (ZMod 2)).σ (0 : Fin 2) e) =
        (animatedAlgebras (ZMod 2)).σ 0 ((animatedAlgebras (ZMod 2)).δ 1 e) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e
  rw [e₁, e₂] at h'
  refine ends_discreteDerivationMap_ne ?_
  have hv := congrArg ((animatedAlgebras (ZMod 2)).δ 0) h'
  have e₃ : ∀ v, (animatedAlgebras (ZMod 2)).δ (0 : Fin 2)
      ((animatedAlgebras (ZMod 2)).σ (0 : Fin 1) v) = v := fun v =>
    SSet.δ_comp_σ_self_apply (i := 0) v
  rw [e₃] at hv
  have hp : ∀ j, (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm j)).app _
      (discreteDerivationMap (ZMod 2) zeroOfSquare) = p.app _ (SSet.stdSimplex.obj₀Equiv.symm j) :=
    fun j => by
      conv_lhs => rw [← SSet.diagramVertex_homOfVertex_eq
        (discreteDerivationMap (ZMod 2) zeroOfSquare)]
      exact SSet.evalAt_app_diagramVertex _ _
  rw [hp, hp]
  have h0 := SSet.yonedaEquiv_symm_app_vertex_zero e
  have h1 := SSet.yonedaEquiv_symm_app_vertex_one e
  rw [show SSet.yonedaEquiv.symm e = p from SSet.yonedaEquiv.symm_apply_apply p] at h0 h1
  rw [h0, h1]
  exact hv

/-- An edge of derivations over a square joins only its own two ends: the zero map of one module
does not end at the zero derivation of another. -/
theorem exists_not_isMapOver :
    ∃ (f f' : (animatedAlgebraMaps (ZMod 2)) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌)
      (d' : (derivationsOf f') _⦋0⦌) (e : (derivations (ZMod 2) : SSet.{1}) _⦋1⦌),
      (derivations (ZMod 2) : SSet.{1}).δ 1 e = d.1 ∧
        ¬ derivations.IsMapOver ((derivations.toMap (ZMod 2)).app _ e) d d' e := by
  let X := animatedModules.ofModule (k := ZMod 2) (ZMod 2) (ZMod 2)
  let Y := animatedModules.ofModule (k := ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2)
  refine ⟨_, _, zeroVertex X, zeroVertex Y, (killDerivation X).1,
    congrArg Subtype.val (killLoop X).src_eq, fun h => ?_⟩
  have hp := congrArg ((derivations.toPair (ZMod 2)).app _)
    ((congrArg Subtype.val (killLoop X).tgt_eq).symm.trans h.2.2)
  change (derivations.toPair (ZMod 2)).app _ ((zeroDerivation (ZMod 2)).app _ X) =
    (derivations.toPair (ZMod 2)).app _ ((zeroDerivation (ZMod 2)).app _ Y) at hp
  rw [toPair_zeroDerivation, toPair_zeroDerivation] at hp
  have hw := congrArg (fun P => spaceAt (SSet.homOfVertex
    ((animatedModules.toAlgebra (ZMod 2)).app _ P).1) (⟨1⟩ : PolynomialAlgebraCat (ZMod 2))) hp
  obtain ⟨a⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points (ZMod 2) (ZMod 2) (ZMod 2)
  obtain ⟨b⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points (ZMod 2) (ZMod 2 × ZMod 2)
    (ZMod 2 × ZMod 2)
  exact absurd (Fintype.card_congr (a.symm.trans ((Equiv.cast (congrArg (fun S : SSet.{0} =>
    S _⦋0⦌) hw)).trans b))) (by decide)

end examples

section identity

open InfinityCat Limits

variable {k}

/-- The identity map of every algebra has a cotangent complex: among the arrows into square-zero
triangles the identity of the zero module is initial under the constant triangle of the algebra. -/
theorem exists_isCotangentComplex_identity (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ d, IsCotangentComplex (k := k)
      ((curry (snd (Δ[1] : SSet.{u + 1}) (animatedAlgebras k))).app _ A) d := by
  have hc : (animatedAlgebras.ι k ≫ curry (snd (Δ[2] : SSet.{u + 1}) (algebraPresheaves k))) =
      curry (snd (Δ[1] : SSet.{u + 1}) (animatedAlgebras k)) ≫ Cotangent.mapTriangle k := by
    rw [Cotangent.mapTriangle, reassoc_of% (curry_snd_map (animatedAlgebras.ι k)), curry_snd_pre]
  let c := SSet.diagramVertex (Cotangent.topTriangle
    ((curry (snd (Δ[1] : SSet.{u + 1}) (animatedAlgebras k))).app _ A))
  let y := (Cotangent.identityArrows k).app _ ((Cotangent.zeroSection k).app _ A)
  have hy : (Cotangent.arrowsBase k).app _ y = c := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Cotangent.identityArrows_base k)
      (op ⦋0⦌)) _).trans ?_
    refine (app_app_eq ((Cotangent.zeroSection_squareZeroTriangle k).trans hc) _ _).trans ?_
    exact Cotangent.mapTriangle_app _
  let G := squareZeroTriangle k
  let back {T : SSet.{u + 1}} (l : T ⟶ Cotangent.triangleArrows k)
      (hl : l ≫ Cotangent.arrowsBase k = SSet.const c) : T ⟶ underObjects G c :=
    pullback.lift (l ≫ pullback.snd _ _) (l ≫ pullback.fst _ _) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, SSet.comp_const]
      · exact hl
      · exact congrArg (l ≫ ·) pullback.condition.symm)
  let i : (Δ[0] : SSet.{u + 1}) ⟶ Cotangent.triangleArrows k := SSet.const y
  have hi : i ≫ Cotangent.arrowsBase k = SSet.const c := by rw [SSet.const_comp, hy]
  let u := SSet.yonedaEquiv (back i hi)
  refine Cotangent.exists_isCotangentComplex_of_initial u fun n σ hσ => ?_
  have hF : underToArrowsInto G c ≫ pullback.fst _ _ = underObjects.base G c :=
    pullback.lift_fst _ _ _
  have hS : underToArrowsInto G c ≫ pullback.snd _ _ = pullback.fst _ _ :=
    pullback.lift_snd _ _ _
  have hbase : underToArrowsInto G c ≫ Cotangent.arrowsBase k = SSet.const c := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hS)).trans ?_
    have h := (pullback.condition (f := lift (arrowEnd _ 0) (arrowEnd _ 1))
      (g := lift (SSet.const c) G)) =≫ fst _ _
    simp only [Category.assoc, lift_fst, SSet.comp_const] at h
    exact h
  have hu : (underToArrowsInto G c).app _ u = y := by
    rw [← SSet.yonedaEquiv_comp,
      show back i hi ≫ underToArrowsInto G c = i from pullback.hom_ext
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans (pullback.lift_snd _ _ _)))
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hS).trans (pullback.lift_fst _ _ _)))]
    exact (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_zero y).symm).trans
      (SSet.yonedaEquiv.apply_symm_apply y)
  obtain ⟨l, hl, hlb⟩ := Cotangent.isInitialOver_identityArrows A n
    (σ ≫ underToArrowsInto G c) (SSet.const c)
    (by rw [Category.assoc, hbase, SSet.comp_const, SSet.comp_const])
    ((congrArg ((underToArrowsInto G c).app _) hσ).trans hu)
  refine ⟨back l hlb, pullback.hom_ext ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    rw [← Category.assoc, hl, Category.assoc]
    exact congrArg (σ ≫ ·) hS
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [← Category.assoc, hl, Category.assoc]
    exact congrArg (σ ≫ ·) hF

/-- A cotangent complex maps to every derivation of the same map: it is at the source of maps,
not at their target. -/
theorem nonempty_edge_of_isCotangentComplex {f : (animatedAlgebraMaps k) _⦋0⦌}
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) (d' : (derivationsOf f) _⦋0⦌) :
    Nonempty (SSet.Edge d d') := by
  obtain ⟨σ, h₀, h₁⟩ := InfinityCat.exists_boundary_one d d'
  obtain ⟨e⟩ := (InfinityCat.boundary_one_extension_iff σ).1 (hd 0 σ h₀)
  rw [h₀, h₁] at e
  exact ⟨e⟩

end identity

section twoPairs

/-- `F₂` as a module over `F₂ × F₂` through the first projection. -/
noncomputable abbrev byFirst : Module (ZMod 2 × ZMod 2) (ZMod 2) :=
  Module.compHom (ZMod 2) (RingHom.fst (ZMod 2) (ZMod 2))

/-- `F₂` as a module over `F₂ × F₂` through the second projection. -/
noncomputable abbrev bySecond : Module (ZMod 2 × ZMod 2) (ZMod 2) :=
  Module.compHom (ZMod 2) (RingHom.snd (ZMod 2) (ZMod 2))

/-- The pair of `F₂ × F₂` and such a module. -/
noncomputable abbrev squarePair (m : Module (ZMod 2 × ZMod 2) (ZMod 2)) :
    (animatedModules (ZMod 2)) _⦋0⦌ :=
  letI := m
  animatedModules.ofModule (k := ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2)

theorem toAlgebra_squarePair :
    (animatedModules.toAlgebra (ZMod 2)).app _ (squarePair byFirst) =
      (animatedModules.toAlgebra (ZMod 2)).app _ (squarePair bySecond) := by
  refine Subtype.ext ((SSet.diagramVertex_homOfVertex_eq _).symm.trans
    ((congrArg SSet.diagramVertex ?_).trans (SSet.diagramVertex_homOfVertex_eq _)))
  rw [animatedModules.homOfVertex_toAlgebra, animatedModules.homOfVertex_toAlgebra,
    show SSet.homOfVertex (squarePair byFirst).1 = _ from SSet.homOfVertex_diagramVertex_eq _,
    show SSet.homOfVertex (squarePair bySecond).1 = _ from SSet.homOfVertex_diagramVertex_eq _]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b g => heq_of_eq ?_
  refine congrArg discreteKanComplex.map (ConcreteCategory.hom_ext _ _ fun y => ?_)
  exact Prod.ext rfl (funext fun i => Fin.elim0 (α := _) i)

/-- A functor to Kan complexes is determined on maps by its map to spaces. -/
theorem map_heq_of_spacesOfFunctor_eq {C : Type} [Category.{0} C]
    {G G' : Cᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{0} => SSet.KanComplex Y}
    (h : spacesOfFunctor G = spacesOfFunctor G') {a b : C} (f : a ⟶ b) :
    HEq (G.map f.op).hom (G'.map f.op).hom := by
  have key : ∀ p q : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{0}, p = q →
      HEq (spaceMap p f) (spaceMap q f) := fun p q e => by subst e; rfl
  exact (heq_of_eq (spaceMap_spacesOfFunctor G f).symm).trans ((key _ _ h).trans
    (heq_of_eq (spaceMap_spacesOfFunctor G' f)))

/-- The discrete pair determines the action of the algebra on the module. -/
theorem smul_eq_of_ofModule_eq {k A M : Type} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] (m m' : Module A M)
    (h : @animatedModules.ofModule k _ A _ _ M _ m = @animatedModules.ofModule k _ A _ _ M _ m')
    (a : A) (x : M) : (letI := m; a • x) = (letI := m'; a • x) := by
  have h' : spacesOfFunctor (@modulePointsFunctor k _ A _ _ M _ m) =
      spacesOfFunctor (@modulePointsFunctor k _ A _ _ M _ m') :=
    (SSet.homOfVertex_diagramVertex_eq _).symm.trans
      ((congrArg (fun X : (animatedModules k) _⦋0⦌ => SSet.homOfVertex X.1) h).trans
        (SSet.homOfVertex_diagramVertex_eq _))
  let P : PolynomialModuleCat k := ⟨⟨1⟩, 1⟩
  let s : P ⟶ P :=
    ⟨AlgHom.id k P.algebra.Ring, fun _ _ => (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)⟩
  have he := eq_of_heq (map_heq_of_spacesOfFunctor_eq h' s)
  let φ : P.algebra.Ring →ₐ[k] A := MvPolynomial.aeval fun _ => a
  let z : (P.algebra.Ring →ₐ[k] A) × (Fin 1 → M) := (φ, fun _ => x)
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) z
  have h₁ : (letI := m; ∑ _j : Fin 1, φ (MvPolynomial.X 0) • x) =
      (letI := m'; ∑ _j : Fin 1, φ (MvPolynomial.X 0) • x) :=
    congrFun (congrArg (fun w : (P.algebra.Ring →ₐ[k] A) × (Fin 1 → M) => w.2) hz) (0 : Fin 1)
  simpa [φ] using h₁

theorem squarePair_ne : squarePair byFirst ≠ squarePair bySecond := fun h => by
  have h₁ := smul_eq_of_ofModule_eq byFirst bySecond h ((1, 0) : ZMod 2 × ZMod 2) 1
  exact absurd (show (1 : ZMod 2) * 1 = 0 * 1 from h₁) (by decide)

/-- An algebra has different modules: `F₂` is one over `F₂ × F₂` in two ways. -/
theorem exists_modulesOver_ne :
    ∃ (B : (animatedAlgebras (ZMod 2)) _⦋0⦌) (M M' : (modulesOver B) _⦋0⦌), M ≠ M' :=
  ⟨_, ⟨squarePair byFirst, (SSet.vertex_mem_ofSimplex_iff _ _).2 rfl⟩,
    ⟨squarePair bySecond, (SSet.vertex_mem_ofSimplex_iff _ _).2 toAlgebra_squarePair.symm⟩,
    fun h => squarePair_ne (congrArg Subtype.val h)⟩

/-- The pair of a derivation is not fixed by its map: the identity of `F₂ × F₂` has zero
derivations into two different modules. -/
theorem exists_pair_ne :
    ∃ (f : (animatedAlgebraMaps (ZMod 2)) _⦋0⦌) (d d' : (derivationsOf f) _⦋0⦌),
      derivationsOf.pair d ≠ derivationsOf.pair d' :=
  ⟨identityMap (squarePair byFirst), zeroVertex (squarePair byFirst),
    ⟨(zeroDerivation (ZMod 2)).app _ (squarePair bySecond),
      (SSet.vertex_mem_ofSimplex_iff _ _).2 (by
        rw [toMap_zeroDerivation, ← toAlgebra_squarePair]
        rfl)⟩,
    fun h => squarePair_ne ((toPair_zeroDerivation _).symm.trans
      (h.trans (toPair_zeroDerivation _)))⟩

end twoPairs

section fibres

/-- The modules `F₂` over `F₂` and `F₂ × F₂` over itself have different algebras. -/
theorem toAlgebra_ne :
    (animatedModules.toAlgebra (ZMod 2)).app _
        (animatedModules.ofModule (k := ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2)) ≠
      (animatedModules.toAlgebra (ZMod 2)).app _
        (animatedModules.ofModule (k := ZMod 2) (ZMod 2) (ZMod 2)) := fun h => by
  obtain ⟨a⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points (ZMod 2) (ZMod 2) (ZMod 2)
  obtain ⟨b⟩ := AnimatedModuleSanity.nonempty_toAlgebra_points (ZMod 2) (ZMod 2 × ZMod 2)
    (ZMod 2 × ZMod 2)
  exact absurd (Fintype.card_congr (b.symm.trans ((Equiv.cast (congrArg
    (fun B : (animatedAlgebras (ZMod 2)) _⦋0⦌ => (spaceAt (SSet.homOfVertex B.1)
      (⟨1⟩ : PolynomialAlgebraCat (ZMod 2))) _⦋0⦌) h)).trans a))) (by decide)

/-- The module `F₂ × F₂` over itself is not among the modules over `F₂`. -/
theorem exists_forall_modulesOver_ne :
    ∃ (B : (animatedAlgebras (ZMod 2)) _⦋0⦌) (X : (animatedModules (ZMod 2)) _⦋0⦌),
      ∀ M : (modulesOver B) _⦋0⦌, M.1 ≠ X :=
  ⟨_, _, fun M h => toAlgebra_ne ((congrArg _ h).symm.trans (toAlgebra_of_modulesOver M))⟩

/-- Derivations are linear over the source of their map: those of `F₂ ⟶ F₂ × F₂` are not among
those of the identity of `F₂ × F₂`, though the two maps have one target. -/
theorem exists_forall_source_ne :
    ∃ (f g : (animatedAlgebraMaps (ZMod 2)) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌),
      (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ f =
          (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ g ∧
        ∀ d' : (derivationsOf g) _⦋0⦌, derivationsOf.source d' ≠ derivationsOf.source d := by
  let f := discreteDerivationMap (ZMod 2) zeroOfSquare
  let t := (SSet.evalAt (animatedAlgebras (ZMod 2)) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ f
  let c := curry (snd (Δ[1] : SSet.{1}) (animatedAlgebras (ZMod 2)))
  have hc (i : Fin 2) : (SSet.evalAt (animatedAlgebras (ZMod 2))
      (SSet.stdSimplex.obj₀Equiv.symm i)).app _ (c.app _ t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (curry_snd_evalAt
      (SSet.stdSimplex.obj₀Equiv.symm i)) (op ⦋0⦌)) t
  refine ⟨f, c.app _ t, ⟨discreteDerivation (ZMod 2) zeroOfSquare,
    (SSet.vertex_mem_ofSimplex_iff _ _).2 rfl⟩, (hc 1).symm, fun d' h => ?_⟩
  exact ends_discreteDerivationMap_ne (h.symm.trans
    ((congrArg _ ((SSet.vertex_mem_ofSimplex_iff _ _).1 d'.2)).trans (hc 0)))

end fibres

section nonZero

open InfinityCat

/-- The map of a derivation of ordinary algebras does not depend on the derivation. -/
theorem discreteDerivationMap_eq {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module B M]
    [Module A M] (D D' : Derivation A B M) :
    discreteDerivationMap k D = discreteDerivationMap k D' := by
  refine congrArg SSet.diagramVertex ?_
  rw [← cancel_mono (SSet.Subcomplex.ι _), SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι,
    shapeDiagram, shapeDiagram, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Distinct derivations of ordinary algebras give distinct derivations of animated algebras. -/
theorem derivation_eq {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module B M]
    [Module A M] (D D' : Derivation A B M)
    (h : discreteDerivation k D = discreteDerivation k D') (b : B) : D b = D' b := by
  have e := NatTrans.congr_app
    (mk₁_injective ((componentsValue_discreteDerivationVertex (k := k) D).symm.trans
      ((congrArg (fun d => ComposableArrows.mk₁ (derivations.componentsValue d)) h).trans
        (componentsValue_discreteDerivationVertex (k := k) D'))))
    (op (⟨1⟩ : PolynomialAlgebraCat k))
  have hφ : (derivationMap (k := k) D).app (op (⟨1⟩ : PolynomialAlgebraCat k)) =
      (derivationMap (k := k) D').app (op (⟨1⟩ : PolynomialAlgebraCat k)) := by
    rw [← cancel_epi (componentsConstantIso.hom.app _)]
    exact (componentsConstantIso.hom.naturality _).symm.trans
      ((congrArg (· ≫ _) e).trans (componentsConstantIso.hom.naturality _))
  let x : (MvPolynomial (Fin 1) k →ₐ[k] B) × (Fin 0 → M) :=
    (MvPolynomial.aeval fun _ => b, fun i => i.elim0)
  have hx := congrFun (congrArg Prod.snd (ConcreteCategory.congr_hom hφ x)) (0 : Fin 1)
  change D (MvPolynomial.aeval (fun _ => b) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)) =
    D' (MvPolynomial.aeval (fun _ => b) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)) at hx
  simpa using hx

/-- A derivation of animated algebras need not be zero: `d/dx` and `0` are two derivations of
one map into one module, and they differ. -/
theorem exists_derivations_ne {k : Type u} [CommRing k] [Nontrivial k] :
    ∃ d d' : (derivations k : SSet.{u + 1}) _⦋0⦌,
      (derivations.toMap k).app _ d = (derivations.toMap k).app _ d' ∧
        (derivations.toPair k).app _ d = (derivations.toPair k).app _ d' ∧ d ≠ d' :=
  let D : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k) := MvPolynomial.pderiv 0
  let D₀ : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k) := 0
  have hp : (discreteDerivation k D).1.2.1 = (discreteDerivation k D₀).1.2.1 := by
    simp only [discreteDerivation, discreteDerivationData]
  ⟨discreteDerivation k D, discreteDerivation k D₀, discreteDerivationMap_eq D D₀, hp,
    fun h => one_ne_zero ((MvPolynomial.pderiv_X_self (R := k) (0 : Fin 1)).symm.trans
      (derivation_eq D 0 h (MvPolynomial.X 0)))⟩

end nonZero

section ordinary

open InfinityCat.FunctorNerve
open PolynomialAlgebraCat (mapPoints)
open TrivSqZeroExt (inlAlgHom fstHom)

/-- The long edge of the triangle of `(B, M)` is the identity of `B`. -/
theorem squareZeroTriangle_long_edge :
    squareZeroTriangle k ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app _ =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k ≫ curry (snd _ _) :=
  squareZeroTriangle_edge k

/-- For an ordinary algebra `A` and an `A`-module `M` the triangle is the chain `A ⟶ A ⊕ M ⟶ A` of
the maps `a ↦ (a, 0)` and `(a, m) ↦ a`. -/
theorem squareZeroTriangle_ofModule (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    ∃ C : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2,
      Nonempty (C ≅ ComposableArrows.mk₂ (mapPoints (inlAlgHom k A M))
        (mapPoints (fstHom k A M))) ∧
      (squareZeroTriangle k).app (op ⦋0⦌) (animatedModules.ofModule A M) =
        SSet.diagramVertex (SSet.yonedaEquiv.symm C ≫
          discretePresheaves (PolynomialAlgebraCat k)) :=
  exists_iso_squareZeroTriangle k A M

/-- The derivations of the map of ordinary algebras `A ⟶ B` with the pair `(B, M)` of an ordinary
module are the `A`-derivations of `B` in `M`. -/
theorem bijective_derivations (A B M : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] :
    Function.Bijective fun D : Derivation A B M =>
      (⟨derivationVertex k D, pair_derivationVertex D⟩ :
        {d : (derivationsOf (discreteDerivationMap k (0 : Derivation A B M))) _⦋0⦌ //
          derivationsOf.pair d = animatedModules.ofModule B M}) :=
  bijective_derivationVertex k A B M

/-- Every ordinary module over an ordinary algebra `A`, such as `A` itself, is a module over the
animated algebra of `A`. -/
theorem exists_modulesOver_ofModule (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] :
    ∃ (N : (modulesOver (animatedAlgebras.ofAlgebra (k := k) A)) _⦋0⦌)
      (e : SSet.Edge (animatedModules.ofModule (k := k) A M) N.1), Nonempty e.InvStruct :=
  exists_modulesOver_ofAlgebra k A M

/-- The cotangent complex of `k ⟶ k[x₁, …, xₙ]` is the module of Kähler differentials, which is
free on `dx₁, …, dxₙ`, with the universal derivation. -/
theorem isCotangentComplex_polynomial (n : ℕ) :
    IsCotangentComplex (k := k)
      (discreteDerivationMap k (KaehlerDifferential.D k (MvPolynomial (Fin n) k)))
      (discreteDerivationVertex k (KaehlerDifferential.D k (MvPolynomial (Fin n) k))) :=
  isCotangentComplex_kaehlerDifferential k n

end ordinary

section sections

variable {k} {f : (animatedAlgebraMaps k) _⦋0⦌}

/-- A derivation into `M` is a section of the projection `B ⊕ M ⟶ B` of its pair `(B, M)`. -/
theorem exists_section (d : (derivationsOf f) _⦋0⦌) :
    ∃ s : (algebraPresheaves k) _⦋2⦌,
      (algebraPresheaves k).δ 0 s = (algebraPresheaves k).δ 0 (SSet.yonedaEquiv
        (SSet.homOfVertex ((squareZeroTriangle k).app _ (derivationsOf.pair d)))) ∧
      (algebraPresheaves k).δ 1 s = (algebraPresheaves k).σ 0 ((animatedModules.toAlgebra k ≫
        animatedAlgebras.ι k).app _ (derivationsOf.pair d)) := by
  let G := SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1)
  have h₀ : sourceTriangle ≫ G = SSet.stdSimplex.σ 1 ≫
      SSet.homOfVertex ((derivationData.map k).app _ d.1.1) := by
    rw [← SSet.homOfVertex_pre_app_vertex, ← SSet.homOfVertex_pre_app_vertex]
    exact congrArg SSet.homOfVertex d.1.2.2.1
  have h₁ : extensionTriangle ≫ G =
      SSet.homOfVertex ((squareZeroTriangle k).app _ (derivationsOf.pair d)) := by
    rw [← SSet.homOfVertex_pre_app_vertex]
    exact congrArg SSet.homOfVertex d.1.2.2.2.2
  let t : (Δ[2] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} DerivationShape) :=
    triangle ![overBase true, extension, target] (Fin.monotone_iff_le_succ.2 (by decide))
  have hδ : ∀ {X : SSet.{u + 1}} (i : Fin 3) (g : (Δ[2] : SSet.{u + 1}) ⟶ X),
      X.δ i (SSet.yonedaEquiv g) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ g) := fun i g =>
    SSet.yonedaEquiv_naturality (SimplexCategory.δ i) g
  refine ⟨SSet.yonedaEquiv (t ≫ G), ?_, ?_⟩
  · rw [hδ, ← h₁, hδ]
    rfl
  · have ht : SSet.stdSimplex.δ 1 ≫ t = SSet.stdSimplex.δ 0 ≫ sourceTriangle := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
      have key : ∀ i : Fin 2, (![overBase true, extension, target] : Fin 3 → _)
          (Fin.succAbove 1 i) = (![base, overBase true, target] : Fin 3 → _)
            (Fin.succAbove 0 i) := by decide
      exact Prism.shape_ext fun i => key _
    rw [hδ, reassoc_of% ht, h₀, reassoc_of% Cotangent.δ_zero_σ_one, SSet.const_comp,
      SSet.yonedaEquiv_const_one]
    exact congrArg ((algebraPresheaves k).σ 0)
      ((SSet.evalAt_app_eq_homOfVertex_app _ _).symm.trans d.1.2.1.symm)

/-- The source of a derivation of `f : A ⟶ B` is `A`. -/
theorem source_eq (d : (derivationsOf f) _⦋0⦌) :
    derivationsOf.source d =
      (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f :=
  congrArg _ ((SSet.vertex_mem_ofSimplex_iff _ _).1 d.2)

/-- A derivation of `f : A ⟶ B` has its values in a module over `B`. -/
theorem toAlgebra_pair (d : (derivationsOf f) _⦋0⦌) :
    (animatedModules.toAlgebra k).app _ (derivationsOf.pair d) =
      (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ f := by
  have h {T : SSet.{u + 1}} (g : T ⟶ (ihom Δ[1]).obj (animatedAlgebras k)) :
      (g ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫
        SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1) =
          (g ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ animatedAlgebras.ι k := by
    rw [InfinityCat.comp_evalAt, uncurry_natural_right, InfinityCat.comp_evalAt, Category.assoc]
  exact (Subtype.ext (d.1.2.1.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (h (𝟙 _)) (op ⦋0⦌)) _))).trans
      (congrArg _ ((SSet.vertex_mem_ofSimplex_iff _ _).1 d.2))

/-- The derivation of an ordinary derivation of `B` into `M` has the pair `(B, M)`. -/
theorem pair_discreteDerivation {A B M : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] (D : Derivation A B M) :
    ∃ d : (derivationsOf (discreteDerivationMap k D)) _⦋0⦌, d.1 = discreteDerivation k D ∧
      derivationsOf.pair d = animatedModules.ofModule B M :=
  ⟨⟨discreteDerivation k D, (SSet.vertex_mem_ofSimplex_iff _ _).2 rfl⟩, rfl, rfl⟩

end sections

section fibration

open InfinityCat

variable {k}

/-- The derivations of a map form an infinity-category. -/
theorem quasicategory_derivationsOf (f : (animatedAlgebraMaps k) _⦋0⦌) :
    SSet.Quasicategory (derivationsOf f) :=
  DerivedGeometry.quasicategory_derivationsOf f

/-- Equivalent maps of algebras have equivalent infinity-categories of derivations. -/
theorem exists_isEquivalence_derivationsOf {f f' : (animatedAlgebraMaps k) _⦋0⦌}
    (e : SSet.Edge f f') (he : IsInvertibleEdge e) :
    ∃ F : derivationsOf f ⟶ derivationsOf f', IsEquivalence F :=
  (isIsofibration_toMap k).exists_isEquivalence_fibre e he

/-- A derivation of a map equivalent to `f` is equivalent to a derivation of `f`: the fibre on the
nose has every object of the fibre up to equivalence. -/
theorem exists_derivationsOf_invStruct (d : (derivations k : SSet.{u + 1}) _⦋0⦌)
    {f : (animatedAlgebraMaps k) _⦋0⦌} (e : SSet.Edge ((derivations.toMap k).app _ d) f)
    (he : Nonempty e.InvStruct) :
    ∃ (d' : (derivationsOf f) _⦋0⦌) (e' : SSet.Edge d d'.1),
      Nonempty e'.InvStruct ∧ (derivations.toMap k).app _ e'.edge = e.edge := by
  obtain ⟨d', e', he', h⟩ := (isIsofibration_toMap k).2.2.2 _ _ e he
  refine ⟨⟨d', (vertex_mem_fibre_iff _ _ _).2 ?_⟩, e', he', h⟩
  exact (congrArg ((derivations.toMap k).app _) e'.tgt_eq).symm.trans
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ h).trans e.tgt_eq))

/-- The modules over an algebra form an infinity-category. -/
theorem quasicategory_modulesOver (B : (animatedAlgebras k) _⦋0⦌) :
    SSet.Quasicategory (modulesOver B) :=
  have := (isIsofibration_toAlgebra k).2.2.1
  quasicategory_fibre _ _

/-- Equivalent algebras have equivalent infinity-categories of modules. -/
theorem exists_isEquivalence_modulesOver {B B' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge B B')
    (he : IsInvertibleEdge e) : ∃ F : modulesOver B ⟶ modulesOver B', IsEquivalence F :=
  (isIsofibration_toAlgebra k).exists_isEquivalence_fibre e he

/-- Over every algebra there is a zero module. -/
theorem exists_isZeroVertex_modulesOver (B : (animatedAlgebras k) _⦋0⦌) :
    ∃ Z : (modulesOver B) _⦋0⦌, SSet.IsZeroVertex (modulesOver B) Z :=
  ⟨_, Cotangent.isZeroVertex_zeroObject B⟩

end fibration

section edges

variable {k} in
/-- A semilinear endomorphism of an ordinary module over `A` is a map of modules over `A` exactly
when it is linear. -/
theorem exists_modulesOver_iff {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] (f : A →ₐ[k] A) (g : M →+ M) (hg : ∀ a m, g (a • m) = f a • g m) :
    (∃ e : (modulesOver ((animatedModules.toAlgebra k).app _
        (animatedModules.ofModule A M))) _⦋1⦌, e.1 = (semilinearEdge f g hg).edge) ↔
      f = AlgHom.id k A :=
  exists_modulesOver_eq_iff f g hg

/-- A map of pairs between modules over `B` need not be a map of modules over `B`: it can lie over
another map from `B` to itself, such as the exchange of the factors of `F₂ × F₂`. -/
theorem exists_edge_not_modulesOver :
    ∃ (B : (animatedAlgebras (ZMod 2)) _⦋0⦌) (M : (modulesOver B) _⦋0⦌) (e : SSet.Edge M.1 M.1),
      ∀ x : (modulesOver B) _⦋1⦌, x.1 ≠ e.edge :=
  exists_edge_forall_modulesOver_ne (ZMod 2)

/-- A map between derivations of `f` need not be one of derivations of `f`: it can lie over another
map from `f` to itself. -/
theorem exists_edge_not_derivationsOf :
    ∃ (f : (animatedAlgebraMaps (ZMod 2)) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌)
      (e : SSet.Edge d.1 d.1), ∀ x : (derivationsOf f) _⦋1⦌, x.1 ≠ e.edge := by
  obtain ⟨B, M, e, he⟩ := exists_edge_not_modulesOver
  refine ⟨_, zeroVertex M.1, e.map (zeroDerivation (ZMod 2)), fun x hx => ?_⟩
  let c := curry (snd (Δ[1] : SSet.{1}) (animatedAlgebras (ZMod 2)))
  have hc : Function.Injective (c.app (op ⦋1⦌)) := Function.LeftInverse.injective
    (g := (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _) fun y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (curry_snd_evalAt
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (op ⦋1⦌)) y
  refine he ⟨e.edge, (edge_mem_fibre_iff _ _ _).2 ((hc ?_).trans
    (congrArg ((animatedAlgebras (ZMod 2)).σ 0) (toAlgebra_of_modulesOver M)))⟩ rfl
  refine (toMap_zeroDerivation e.edge).symm.trans ((congrArg _ hx.symm).trans
    (((edge_mem_fibre_iff _ _ _).1 x.2).trans ?_))
  exact (SSet.σ_naturality_apply c _ _).symm

/-- An edge between derivations of `f` that lies over another map from `f` to itself is no map of
derivations over the identity of `f`. -/
theorem exists_not_isMapOver_identity :
    ∃ (f : (animatedAlgebraMaps (ZMod 2)) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌)
      (e : SSet.Edge d.1 d.1),
      ¬ derivations.IsMapOver ((animatedAlgebraMaps (ZMod 2)).σ 0 f) d d e.edge := by
  obtain ⟨f, d, e, he⟩ := exists_edge_not_derivationsOf
  exact ⟨f, d, e, fun h => he ⟨e.edge, (edge_mem_fibre_iff _ _ _).2 h.1⟩ rfl⟩

end edges

section cotangentComplexes

variable {k}

/-- The cotangent complex of an equivalence exists. -/
theorem exists_isCotangentComplex_of_equivalence {f : (animatedAlgebraMaps k) _⦋0⦌}
    (hf : (animatedAlgebras k).IsInvertibleEdge (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    ∃ d, IsCotangentComplex f d :=
  (exists_isCotangentComplex_of_isInvertibleEdge hf).imp fun _ h => h.1

/-- The cotangent complex of an equivalence is zero. -/
theorem isZero_of_isCotangentComplex {f : (animatedAlgebraMaps k) _⦋0⦌}
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (hf : (animatedAlgebras k).IsInvertibleEdge (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    animatedModules.IsZero (derivationsOf.pair d) :=
  hd.isZero_of_isInvertibleEdge hf

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Two cotangent complexes of one map are equivalent. -/
theorem exists_invStruct_of_isCotangentComplex {f : (animatedAlgebraMaps k) _⦋0⦌}
    {d d' : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) (hd' : IsCotangentComplex f d') :
    ∃ e : SSet.Edge d d', Nonempty e.InvStruct :=
  InfinityCat.IsStronglyInitial.exists_invStruct hd hd'

end cotangentComplexes

end DerivedGeometry.DerivationSanity
