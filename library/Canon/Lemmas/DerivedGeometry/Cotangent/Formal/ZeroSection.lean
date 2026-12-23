import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroPair
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroTriangle
import Canon.Lemmas.InfinityCat.ChainHomotopy
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# The zero section of pairs and its unit

An algebra `B` gives the pair `(B, 0)`, whose square-zero triangle is constant, and a pair `(B, M)`
has a natural map to `(B, 0)`.  The square-zero triangle of that map is the composite of the
triangle of `(B, M)` with the collapse of the prism onto its last vertex on the second row.

## Main definitions and results

* `DerivedGeometry.Cotangent.zeroSection_squareZeroTriangle`: the triangle of `(B, 0)`.
* `DerivedGeometry.Cotangent.unitFamily`, with `DerivedGeometry.Cotangent.uncurry_unitFamily_squareZeroTriangle`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

variable (k : Type u) [CommRing k]

open PolynomialModuleCat in
/-- The natural map from the pair of the algebra and the zero module. -/
def algebraInclusion : algebraPart k ⋙ zeroModule k ⟶ 𝟭 (PolynomialModuleCat k) where
  app P := ⟨AlgHom.id k P.algebra.Ring, 0⟩
  naturality _ _ _ := hom_ext ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm)
    (Matrix.ext fun i => i.elim0)

/-- The chain from the identity of pairs to forgetting the module. -/
def unitChain :
    ComposableArrows (AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ ⥤
      AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ) 1 :=
  ComposableArrows.mk₁
    (Functor.whiskerLeft AsSmall.down
      (Functor.whiskerRight (NatTrans.op (algebraInclusion k)) AsSmall.up))

/-- The homotopy from the identity of pairs to forgetting the module. -/
def unitHomotopy : opIndex (PolynomialModuleCat k) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    opIndex (PolynomialModuleCat k) :=
  InfinityCat.chainHomotopy (unitChain k)

theorem unitHomotopy_zero :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ unitHomotopy k = 𝟙 _ := by
  rw [unitHomotopy, InfinityCat.chainHomotopy_vertex]
  rfl

theorem unitHomotopy_one :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ unitHomotopy k =
      opIndexMap (algebraPart k) ≫ opIndexMap (PolynomialModuleCat.zeroModule k) := by
  rw [unitHomotopy, InfinityCat.chainHomotopy_vertex]
  rfl

/-- The collapse of the prism onto the last vertex on the second row. -/
def collapseLast : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[2] :=
  InfinityCat.mapOfPair ⟨fun a => if a.2 = 0 then a.1 else 2, fun a b h => by
    obtain ⟨i, s⟩ := a
    obtain ⟨j, t⟩ := b
    have key : ∀ (i j : Fin 3) (s t : Fin 2), i ≤ j → s ≤ t →
        (if s = 0 then i else 2) ≤ (if t = 0 then j else (2 : Fin 3)) := by decide
    exact key i j s t h.1 h.2⟩

theorem chainHomotopy_app_edge {A B : Type (u + 1)} [Category.{u + 1} A] [Category.{u + 1} B] {n : ℕ}
    (c : ComposableArrows (A ⥤ B) n) {R S : A} (g : R ⟶ S) (i j : Fin (n + 1)) (h : i ≤ j) :
    (InfinityCat.chainHomotopy c).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g, SSet.stdSimplex.edge n i j h) =
      ComposableArrows.mk₁ ((c.map (homOfLE h)).app R ≫ (c.obj j).map g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem squareZeroHomotopy_eq :
    squareZeroHomotopy k = InfinityCat.chainHomotopy (squareZeroChain k) :=
  rfl

/-- The chain of the square-zero extension followed by the unit is its collapse. -/
theorem squareZeroHomotopy_unitHomotopy :
    squareZeroHomotopy k ▷ (Δ[1] : SSet.{u + 1}) ≫ unitHomotopy k =
      (α_ _ _ _).hom ≫ opIndex (PolynomialAlgebraCat k) ◁ collapseLast ≫ squareZeroHomotopy k := by
  refine InfinityCat.hom_ext_of_app_one fun e => ?_
  obtain ⟨⟨y, i⟩, t⟩ := e
  obtain ⟨R, S, g, rfl⟩ := ComposableArrows.mk₁_surjective y
  obtain ⟨i₀, i₁, hi, rfl⟩ : ∃ (i₀ i₁ : Fin 3) (hi : i₀ ≤ i₁),
      SSet.stdSimplex.edge 2 i₀ i₁ hi = i :=
    ⟨SSet.stdSimplex.asOrderHom i 0, SSet.stdSimplex.asOrderHom i 1,
      (SSet.stdSimplex.asOrderHom i).monotone (Fin.zero_le _),
      SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl⟩
  obtain ⟨t₀, t₁, ht, rfl⟩ : ∃ (t₀ t₁ : Fin 2) (ht : t₀ ≤ t₁),
      SSet.stdSimplex.edge 1 t₀ t₁ ht = t :=
    ⟨SSet.stdSimplex.asOrderHom t 0, SSet.stdSimplex.asOrderHom t 1,
      (SSet.stdSimplex.asOrderHom t).monotone (Fin.zero_le _),
      SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl⟩
  have hc : (if t₀ = 0 then i₀ else 2) ≤ (if t₁ = 0 then i₁ else (2 : Fin 3)) := by
    have key : ∀ (i j : Fin 3) (s t : Fin 2), i ≤ j → s ≤ t →
        (if s = 0 then i else 2) ≤ (if t = 0 then j else (2 : Fin 3)) := by decide
    exact key _ _ _ _ hi ht
  change (unitHomotopy k).app (op ⦋1⦌) ((squareZeroHomotopy k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g, SSet.stdSimplex.edge 2 i₀ i₁ hi), SSet.stdSimplex.edge 1 t₀ t₁ ht) =
    (squareZeroHomotopy k).app (op ⦋1⦌) (ComposableArrows.mk₁ g,
      collapseLast.app (op ⦋1⦌) (SSet.stdSimplex.edge 2 i₀ i₁ hi, SSet.stdSimplex.edge 1 t₀ t₁ ht))
  rw [show collapseLast.app (op ⦋1⦌) (SSet.stdSimplex.edge 2 i₀ i₁ hi,
      SSet.stdSimplex.edge 1 t₀ t₁ ht) = SSet.stdSimplex.edge.{u + 1} 2 _ _ hc from
    SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl]
  rw [squareZeroHomotopy_eq, chainHomotopy_app_edge, chainHomotopy_app_edge, unitHomotopy,
    chainHomotopy_app_edge]
  fin_cases t₁
  · obtain rfl : t₀ = 0 := le_antisymm ht (Fin.zero_le _)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun φ : (unitChain k).obj 0 ⟶ (unitChain k).obj 0 => φ.app _ ≫ _)
      ((unitChain k).map_id (0 : Fin 2))).trans (Category.id_comp _)
  · fin_cases t₀ <;> fin_cases i₀ <;> fin_cases i₁ <;> first
      | exact absurd hi (by decide)
      | exact ComposableArrows.ext₁ rfl rfl (ULift.ext _ _ (Quiver.Hom.unop_inj
          (PolynomialModuleCat.hom_ext rfl (Matrix.ext fun a => a.elim0))))

/-- The chain of the square-zero extension is constant on algebras. -/
theorem squareZeroHomotopy_algebraPart :
    squareZeroHomotopy k ≫ opIndexMap (algebraPart k) = fst _ _ := by
  have := mono_opIndexMap_zeroModule k
  rw [← cancel_mono (opIndexMap (PolynomialModuleCat.zeroModule k)), Category.assoc,
    ← unitHomotopy_one, ← Category.assoc]
  have h : squareZeroHomotopy k ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
        squareZeroHomotopy k ▷ (Δ[1] : SSet.{u + 1}) := by
    rw [comp_lift, lift_whiskerRight, Category.comp_id, Category.id_comp, SSet.comp_const]
  rw [h, Category.assoc, squareZeroHomotopy_unitHomotopy]
  have hv : lift (𝟙 ((Δ[2] : SSet.{u + 1}))) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      collapseLast = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) :=
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y =>
      SSet.stdSimplex.ext _ _ fun j => rfl)
  have hpre : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ (α_ _ _ _).hom ≫
      opIndex (PolynomialAlgebraCat k) ◁ collapseLast =
      fst _ (Δ[2] : SSet.{u + 1}) ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    have e : lift (𝟙 (opIndex (PolynomialAlgebraCat k) ⊗ (Δ[2] : SSet.{u + 1})))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ (α_ _ _ (Δ[1] : SSet.{u + 1})).hom ≫ snd _ _ =
          snd _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    simp only [Category.assoc, whiskerLeft_snd, comp_lift, lift_snd, SSet.comp_const]
    rw [reassoc_of% e, hv, SSet.comp_const]
  rw [reassoc_of% hpre, squareZeroHomotopy_vertex]
  rfl

/-- The triangle of the zero section is constant. -/
theorem zeroSection_squareZeroTriangle :
    zeroSection k ≫ squareZeroTriangle k = animatedAlgebras.ι k ≫ curry (snd _ _) := by
  refine uncurry_injective (uncurry_injective ?_)
  rw [uncurry_natural_left, squareZeroTriangle, uncurry_curry, uncurry_natural_left,
    uncurry_curry, uncurry_natural_left, uncurry_curry]
  have e : opIndex (PolynomialAlgebraCat k) ◁ ((Δ[2] : SSet.{u + 1}) ◁ zeroSection k) ≫
      (α_ _ _ _).inv ≫ squareZeroHomotopy k ▷ animatedModules k =
      (α_ _ _ _).inv ≫ squareZeroHomotopy k ▷ animatedAlgebras k ≫
        opIndex (PolynomialModuleCat k) ◁ zeroSection k := by
    rw [← whisker_exchange]
    simp
  rw [reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp_assoc, zeroSection_ι, ← uncurry_eq,
    uncurry_pre_app, ← comp_whiskerRight_assoc, squareZeroHomotopy_algebraPart,
    uncurry_natural_left (f := (Δ[2] : SSet.{u + 1}) ◁ _)]
  have e' : (α_ (opIndex (PolynomialAlgebraCat k)) (Δ[2] : SSet.{u + 1}) (animatedAlgebras k)).inv ≫
      fst _ _ ▷ animatedAlgebras k = opIndex (PolynomialAlgebraCat k) ◁ snd _ _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [reassoc_of% e', uncurry_eq, uncurry_eq, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd]

variable {k} {T : SSet.{u + 1}}

/-- The family from a family of pairs to its algebras with the zero module, in functors. -/
def unitMap (m : T ⟶ animatedModules k) :
    (Δ[1] : SSet.{u + 1}) ⊗ T ⟶
      (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  curry ((α_ _ _ _).inv ≫ unitHomotopy k ▷ T ≫ uncurry (m ≫ animatedModules.ι k))

theorem endMap_zero_unitMap (m : T ⟶ animatedModules k) :
    InfinityCat.HomInitial.endMap 0 T ≫ unitMap m = m ≫ animatedModules.ι k := by
  refine uncurry_injective ?_
  rw [unitMap, uncurry_natural_left, uncurry_curry]
  have e : opIndex (PolynomialModuleCat k) ◁ InfinityCat.HomInitial.endMap 0 T ≫ (α_ _ _ _).inv =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ▷ T :=
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (by simp [InfinityCat.HomInitial.endMap]) (by simp [InfinityCat.HomInitial.endMap]))
      (by simp [InfinityCat.HomInitial.endMap])
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, unitHomotopy_zero, id_whiskerRight,
    Category.id_comp]

theorem endMap_one_unitMap (m : T ⟶ animatedModules k) :
    InfinityCat.HomInitial.endMap 1 T ≫ unitMap m =
      (m ≫ animatedModules.toAlgebra k ≫ zeroSection k) ≫ animatedModules.ι k := by
  refine uncurry_injective ?_
  rw [unitMap, uncurry_natural_left, uncurry_curry]
  have e : opIndex (PolynomialModuleCat k) ◁ InfinityCat.HomInitial.endMap 1 T ≫ (α_ _ _ _).inv =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ▷ T :=
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (by simp [InfinityCat.HomInitial.endMap]) (by simp [InfinityCat.HomInitial.endMap]))
      (by simp [InfinityCat.HomInitial.endMap])
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, unitHomotopy_one, Category.assoc, Category.assoc,
    zeroSection_ι, reassoc_of% toAlgebra_ι, ← NatTrans.comp_app, ← pre_map, ← Category.assoc m,
    uncurry_pre_app]

theorem range_unitMap_le (m : T ⟶ animatedModules k) :
    SSet.Subcomplex.range (unitMap m) ≤ InfinityCat.fullSubcomplex _
      {F | IsProductPreservingModule k (SSet.homOfVertex F)} :=
  InfinityCat.range_le_fullSubcomplex _ fun c => by
    obtain ⟨i, v, rfl⟩ : ∃ i v, (InfinityCat.HomInitial.endMap i T).app _ v = c :=
      ⟨SSet.stdSimplex.obj₀Equiv c.1, c.2, Prod.ext (SSet.stdSimplex.ext _ _ fun j => by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl) rfl⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · rw [← NatTrans.comp_app_apply, endMap_zero_unitMap]
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (m.app _ v).2
    · rw [← NatTrans.comp_app_apply, endMap_one_unitMap]
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
        ((m ≫ animatedModules.toAlgebra k ≫ zeroSection k).app _ v).2

/-- The family of maps from pairs to their algebras with the zero module. -/
def unitFamily (m : T ⟶ animatedModules k) : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ animatedModules k :=
  SSet.Subcomplex.lift (unitMap m) (range_unitMap_le m)

theorem unitFamily_ι (m : T ⟶ animatedModules k) :
    unitFamily m ≫ animatedModules.ι k = unitMap m :=
  SSet.Subcomplex.lift_ι _ _

theorem endMap_zero_unitFamily (m : T ⟶ animatedModules k) :
    InfinityCat.HomInitial.endMap 0 T ≫ unitFamily m = m := by
  rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (unitFamily_ι m)).trans
    (endMap_zero_unitMap m))

theorem endMap_one_unitFamily (m : T ⟶ animatedModules k) :
    InfinityCat.HomInitial.endMap 1 T ≫ unitFamily m =
      m ≫ animatedModules.toAlgebra k ≫ zeroSection k := by
  rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (unitFamily_ι m)).trans
    (endMap_one_unitMap m))

/-- The triangle of the unit is the collapse of the triangle of the pair. -/
theorem uncurry_unitFamily_squareZeroTriangle (m : T ⟶ animatedModules k) :
    uncurry (unitFamily m ≫ squareZeroTriangle k) =
      (α_ _ _ _).inv ≫ collapseLast ▷ T ≫ uncurry (m ≫ squareZeroTriangle k) := by
  have key : ∀ {Z : SSet.{u + 1}} (g : Z ⟶ animatedModules k),
      uncurry (uncurry (g ≫ squareZeroTriangle k)) =
        (α_ _ _ _).inv ≫ squareZeroHomotopy k ▷ Z ≫ uncurry (g ≫ animatedModules.ι k) := by
    intro Z g
    rw [uncurry_natural_left, squareZeroTriangle, uncurry_curry, uncurry_natural_left,
      uncurry_curry, uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc]
    have e : opIndex (PolynomialAlgebraCat k) ◁ ((Δ[2] : SSet.{u + 1}) ◁ g) ≫
        (α_ _ _ _).inv ≫ squareZeroHomotopy k ▷ animatedModules k =
        (α_ _ _ _).inv ≫ squareZeroHomotopy k ▷ Z ≫
          opIndex (PolynomialModuleCat k) ◁ g := by
      rw [← whisker_exchange]
      simp
    rw [reassoc_of% e]
  refine uncurry_injective ?_
  rw [key, unitFamily_ι, unitMap, uncurry_curry,
    ← Category.assoc (α_ (Δ[2] : SSet.{u + 1}) Δ[1] T).inv,
    uncurry_natural_left (f := (α_ (Δ[2] : SSet.{u + 1}) Δ[1] T).inv ≫ collapseLast ▷ T),
    MonoidalCategory.whiskerLeft_comp, Category.assoc, key]
  have e : (α_ (opIndex (PolynomialAlgebraCat k)) (Δ[2] : SSet.{u + 1}) ((Δ[1] : SSet.{u + 1}) ⊗ T)).inv ≫
      squareZeroHomotopy k ▷ ((Δ[1] : SSet.{u + 1}) ⊗ T) ≫ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (squareZeroHomotopy k ▷ Δ[1]) ▷ T := by
    simp
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, squareZeroHomotopy_unitHomotopy]
  simp

end DerivedGeometry.Cotangent
