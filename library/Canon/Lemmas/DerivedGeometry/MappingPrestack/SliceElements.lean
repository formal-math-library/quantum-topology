import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesNerve
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceNerve
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Arrows out of an object in the image of a fully faithful functor

Let `p : P ⥤ C` be a functor, `a` an object of `C` and `w : nerve C ⟶ S` a fully faithful functor.
The pairs of an object `x` and an arrow from `a` to `p x` form a category.  Its nerve is
equivalent over `P` to the pairs of a point of `P` and an arrow of `S` out of the image of `a` to
the image of the point, so the two have the same maps into left fibrations.

## Main definitions

* `InfinityCat.mappingFibration.ArrowsUnder p a`: the category.
* `InfinityCat.mappingFibration.slicePairs p w a`: the map of its nerve to the pairs.

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_fibre_sliceMap`.
* `InfinityCat.mappingFibration.isWeakEquivalence_precomp_slicePairs`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A map of discrete left fibrations over a base that is bijective on vertices is an
isomorphism. -/
theorem IsDiscreteLeftFibration.isIso_of_bijective {X Y T : SSet.{u}} {p : X ⟶ T} {q : Y ⟶ T}
    (hp : IsDiscreteLeftFibration p) (hq : IsDiscreteLeftFibration q) (f : X ⟶ Y)
    (hf : f ≫ q = p) (h : Function.Bijective (f.app (op ⦋0⦌))) : IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  have hpq : ∀ x : X _⦋n⦌, q.app _ (f.app _ x) = p.app _ x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hf _) x
  refine ⟨fun x x' e ↦ hp.eq_of_app_eq (by rw [← hpq, ← hpq, e]) (h.1 ?_), fun y ↦ ?_⟩
  · rw [← vertexOf_app, ← vertexOf_app, e]
  · obtain ⟨x₀, hx₀⟩ := h.2 (vertexOf y 0)
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hp n (q.app _ y) x₀ (by
      rw [← ConcreteCategory.congr_hom (NatTrans.congr_app hf _) x₀, vertexOf_app]
      exact congrArg (q.app _) hx₀)
    exact ⟨x, hq.eq_of_app_eq ((hpq x).trans hx) (by rw [vertexOf_app, hx', hx₀])⟩

namespace mappingFibration

open LeftLocalization

/-- A fibre of the arrows out of a point is a fibre of the pairs of their ends. -/
theorem exists_iso_pullback_lift {A Z P : SSet.{u}} (hP : ∀ {T : SSet.{u}} (f g : T ⟶ P), f = g)
    (s t : A ⟶ Z) (a b : P ⟶ Z) :
    ∃ e : pullback (pullback.snd a s ≫ t) b ≅ pullback (lift s t) (lift a b),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ∧
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have h₀ : pullback.fst (lift s t) (lift a b) ≫ s = pullback.snd _ _ ≫ a :=
    (congrArg (pullback.fst _ _ ≫ ·) (lift_fst s t).symm).trans
      ((pullback.condition_assoc _).trans (congrArg (pullback.snd _ _ ≫ ·) (lift_fst a b)))
  have h₁ : pullback.fst (lift s t) (lift a b) ≫ t = pullback.snd _ _ ≫ b :=
    (congrArg (pullback.fst _ _ ≫ ·) (lift_snd s t).symm).trans
      ((pullback.condition_assoc _).trans (congrArg (pullback.snd _ _ ≫ ·) (lift_snd a b)))
  refine ⟨⟨pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) ?_,
    pullback.lift (pullback.lift (pullback.snd _ _) (pullback.fst _ _) h₀.symm) (pullback.snd _ _)
      (by rw [pullback.lift_snd_assoc, h₁]), ?_, ?_⟩, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      rw [← pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ a) (hP _ _)
    · simp only [Category.assoc, lift_snd]
      exact pullback.condition
  · refine pullback.hom_ext (pullback.hom_ext (hP _ _) ?_) ?_
    · simp only [Category.assoc, Category.id_comp]
      erw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp]
      erw [pullback.lift_snd, pullback.lift_snd]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, Category.id_comp]
      erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
    · simp only [Category.assoc, Category.id_comp]
      erw [pullback.lift_snd, pullback.lift_snd]

/-- A fully faithful functor induces equivalences from the arrows out of a point with a given end
to those between the images. -/
theorem isWeakEquivalence_fibre_sliceMap {X S : SSet.{u}} [SSet.Quasicategory X]
    [SSet.Quasicategory S] {F : X ⟶ S} (hF : IsFullyFaithful F) (x y : X _⦋0⦌) :
    HigherCat.IsWeakEquivalence (pullback.map (sliceEnd x) (SSet.const (X := Δ[0]) y)
      (sliceEnd (F.app _ x)) (SSet.const (F.app _ y)) (sliceMap F x) (𝟙 _) F
      (sliceMap_sliceEnd F x).symm ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  obtain ⟨e, he₀, he₁⟩ := exists_iso_pullback_lift (fun f g ↦
    SSet.stdSimplex.isTerminalObj₀.hom_ext f g) (arrowSource X) (arrowTarget X)
      (SSet.const (X := Δ[0]) x) (SSet.const y)
  obtain ⟨e', he₀', he₁'⟩ := exists_iso_pullback_lift (fun f g ↦
    SSet.stdSimplex.isTerminalObj₀.hom_ext f g) (arrowSource S) (arrowTarget S)
      (SSet.const (X := Δ[0]) (F.app _ x)) (SSet.const (F.app _ y))
  let m := pullback.map (sliceEnd x) (SSet.const (X := Δ[0]) y)
      (sliceEnd (F.app _ x)) (SSet.const (F.app _ y)) (sliceMap F x) (𝟙 _) F
      (sliceMap_sliceEnd F x).symm ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
  have key : m ≫ e'.hom = e.hom ≫ mapSpaceMap F x y := by
    apply pullback.hom_ext
    · rw [Category.assoc, he₀', pullback.lift_fst_assoc, sliceMap, Category.assoc,
        pullback.lift_snd, ← reassoc_of% he₀]
      exact ((congrArg (e.hom ≫ ·) (pullback.lift_fst _ _ _)).symm).trans
        (Category.assoc _ _ _).symm
    · rw [Category.assoc, he₁', pullback.lift_snd, Category.comp_id, ← he₁]
      exact ((congrArg (e.hom ≫ ·) ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).symm).trans (Category.assoc _ _ _).symm
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso e'.hom) ?_
  change HigherCat.IsWeakEquivalence (m ≫ e'.hom)
  rw [key]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (IsHomotopyEquivalence.isWeakEquivalence (isFullyFaithful_iff.1 hF x y))

section Pairs

variable {P C : Type (u + 1)} [Category.{u} P] [Category.{u} C] (p : P ⥤ C) {S : SSet.{u + 1}}
  (w : nerve C ⟶ S) (a : C)

/-- The objects `x` of `P` with an arrow from `a` to `p x`. -/
abbrev ArrowsUnder : Type (u + 1) :=
  (p ⋙ coyoneda.obj (op a) ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).Elements

/-- The point of an object of `ArrowsUnder p a`. -/
abbrev arrowsUnderπ : ArrowsUnder p a ⥤ P := CategoryOfElements.π _

/-- The arrows of the objects of `ArrowsUnder p a`, as a natural map. -/
def arrowsUnderHom : (Functor.const (ArrowsUnder p a)).obj a ⟶
    𝟭 _ ⋙ arrowsUnderπ p a ⋙ p where
  app e := e.2.down
  naturality e e' f := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg ULift.down f.2).symm

/-- The nerve of `ArrowsUnder p a` as pairs of a point and an arrow. -/
def slicePairs : nerve (ArrowsUnder p a) ⟶
    pullback (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))) :=
  pullback.lift (nerveMap (arrowsUnderπ p a))
    (sliceOfNatTrans (arrowsUnderπ p a ⋙ p) w (arrowsUnderHom p a))
    (sliceOfNatTrans_end (arrowsUnderπ p a ⋙ p) w (arrowsUnderHom p a)).symm

/-- The pairs lie over the points. -/
theorem slicePairs_fst : slicePairs p w a ≫ pullback.fst _ _ = nerveMap (arrowsUnderπ p a) :=
  pullback.lift_fst _ _ _

/-- The arrows given by a natural map are compatible with images. -/
theorem sliceOfNatTrans_sliceMap {L : P ⥤ P} (ι : (Functor.const P).obj a ⟶ L ⋙ p) :
    sliceOfNatTrans p (𝟙 (nerve C)) ι ≫ sliceMap w (nerveEquiv.symm a) =
      sliceOfNatTrans p w ι := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
  refine ((pullback.lift_snd_assoc _ _ _ _).trans ?_).trans (pullback.lift_snd _ _ _).symm
  rw [toArrows, toArrows, Category.comp_id, ← MonoidalClosed.curry_natural_right, Category.assoc]

/-- The edge of an arrow given by a natural map is its component. -/
theorem sliceEdge_sliceOfNatTrans {L : P ⥤ P} (ι : (Functor.const P).obj a ⟶ L ⋙ p) (x : P) :
    (sliceEdge (S := nerve C) (s := nerveEquiv.symm a)
      ((sliceOfNatTrans p (𝟙 (nerve C)) ι).app (op ⦋0⦌) (nerveEquiv.symm x))).edge =
      ComposableArrows.mk₁ (ι.app x) := by
  let z : (nerve P) _⦋1⦌ := (nerve P).σ 0 (nerveEquiv.symm x)
  have h : (Δ[1] ◁ sliceOfNatTrans p (𝟙 (nerve C)) ι) ≫ sliceEval _ =
      (β_ Δ[1] (nerve P)).hom ≫ nerveHomotopy ι := by
    rw [sliceEval, ← MonoidalClosed.uncurry_natural_left, sliceOfNatTrans, pullback.lift_snd,
      toArrows, MonoidalClosed.uncurry_curry, Category.comp_id]
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    ((arrow, z) : (Δ[1] ⊗ nerve P : SSet) _⦋1⦌)).trans ?_)
  · exact congrArg (fun t ↦ (sliceEval _).app _ (cyl arrow t))
      (NatTrans.naturality_apply (sliceOfNatTrans p (𝟙 (nerve C)) ι)
        (SimplexCategory.σ (0 : Fin 1)).op (nerveEquiv.symm x)).symm
  · refine ComposableArrows.ext₁ rfl rfl ?_
    change (transformationFunctor ι).map (X := ((0 : Fin 2), x)) (Y := ((1 : Fin 2), x))
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 x) = 𝟙 _ ≫ ι.app x ≫ 𝟙 _
    simp only [transformationFunctor, Functor.uncurry_obj_map, ComposableArrows.mk₁_map,
      ComposableArrows.Mk₁.map, Category.id_comp, Category.comp_id]
    exact (congrArg (ι.app x ≫ ·) ((L ⋙ p).map_id x)).trans (Category.comp_id _)

/-- Two points of a pullback with the same components are equal. -/
theorem pullback_vertex_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {m m' : (pullback f g) _⦋0⦌}
    (h₁ : (pullback.fst f g).app _ m = (pullback.fst f g).app _ m')
    (h₂ : (pullback.snd f g).app _ m = (pullback.snd f g).app _ m') : m = m' :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₁]))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₂])))

/-- The nerve of `ArrowsUnder p a` as pairs in the nerve of the category. -/
def arrowsUnderPairs :
    nerve (ArrowsUnder p a) ⟶ pullback (nerveMap p) (sliceEnd (nerveEquiv.symm a)) :=
  pullback.lift (nerveMap (arrowsUnderπ p a))
    (sliceOfNatTrans (arrowsUnderπ p a ⋙ p) (𝟙 (nerve C)) (arrowsUnderHom p a))
    ((sliceOfNatTrans_end (arrowsUnderπ p a ⋙ p) (𝟙 _) (arrowsUnderHom p a)).trans
      (Category.comp_id _)).symm

/-- The point of such a pair. -/
theorem arrowsUnderPairs_fst :
    arrowsUnderPairs p a ≫ pullback.fst _ _ = nerveMap (arrowsUnderπ p a) :=
  pullback.lift_fst _ _ _

/-- The arrow of such a pair. -/
theorem arrowsUnderPairs_snd : arrowsUnderPairs p a ≫ pullback.snd _ _ =
    sliceOfNatTrans (arrowsUnderπ p a ⋙ p) (𝟙 (nerve C)) (arrowsUnderHom p a) :=
  pullback.lift_snd _ _ _

/-- The edge of the arrow of such a pair. -/
theorem sliceEdge_arrowsUnderPairs (e : ArrowsUnder p a) :
    (sliceEdge (S := nerve C) (s := nerveEquiv.symm a)
      ((pullback.snd (nerveMap p) (sliceEnd (nerveEquiv.symm a))).app (op ⦋0⦌)
        ((arrowsUnderPairs p a).app (op ⦋0⦌) (nerveEquiv.symm e)))).edge =
      ComposableArrows.mk₁ e.2.down := by
  refine Eq.trans ?_ (sliceEdge_sliceOfNatTrans (arrowsUnderπ p a ⋙ p) a (arrowsUnderHom p a) e)
  exact congrArg (fun t : (slice (S := nerve C) (nerveEquiv.symm a)) _⦋0⦌ ↦
    (sliceEdge (S := nerve C) (s := nerveEquiv.symm a) t).edge)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsUnderPairs_snd p a) (op ⦋0⦌))
      (nerveEquiv.symm e))

/-- Different objects give different pairs. -/
theorem injective_arrowsUnderPairs :
    Function.Injective ((arrowsUnderPairs p a).app (op ⦋0⦌)) := by
  intro e e' h
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective e
  obtain ⟨d', rfl⟩ := nerveEquiv.symm.surjective e'
  have hf : ∀ v : (nerve (ArrowsUnder p a)) _⦋0⦌,
      (pullback.fst (nerveMap p) (sliceEnd (nerveEquiv.symm a))).app (op ⦋0⦌)
        ((arrowsUnderPairs p a).app (op ⦋0⦌) v) =
      (nerveMap (arrowsUnderπ p a)).app (op ⦋0⦌) v :=
    fun v ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsUnderPairs_fst p a) (op ⦋0⦌)) v
  have hx : d.1 = d'.1 := congrArg (nerveEquiv (C := P))
    ((hf _).symm.trans ((congrArg _ h).trans (hf _)))
  obtain ⟨x, f⟩ := d
  obtain ⟨x', f'⟩ := d'
  dsimp only at hx
  subst hx
  have hff : ComposableArrows.mk₁ f.down = ComposableArrows.mk₁ f'.down :=
    (sliceEdge_arrowsUnderPairs p a ⟨x, f⟩).symm.trans
      ((congrArg (fun t ↦ (sliceEdge (S := nerve C) (s := nerveEquiv.symm a)
        ((pullback.snd (nerveMap p) (sliceEnd (nerveEquiv.symm a))).app (op ⦋0⦌) t)).edge) h).trans
        (sliceEdge_arrowsUnderPairs p a ⟨x, f'⟩))
  exact congrArg (fun g ↦ (nerveEquiv (C := ArrowsUnder p a)).symm ⟨x, g⟩)
    (ULift.ext _ _ (mk₁_injective hff))

/-- Every pair comes from an object. -/
theorem surjective_arrowsUnderPairs :
    Function.Surjective ((arrowsUnderPairs p a).app (op ⦋0⦌)) := by
  intro m
  let x : P := nerveEquiv ((pullback.fst (nerveMap p) (sliceEnd (nerveEquiv.symm a))).app
    (op ⦋0⦌) m)
  let z : (slice (S := nerve C) (nerveEquiv.symm a)) _⦋0⦌ :=
    (pullback.snd (nerveMap p) (sliceEnd (nerveEquiv.symm a))).app (op ⦋0⦌) m
  let y : (nerve P) _⦋0⦌ :=
    (pullback.fst (nerveMap p) (sliceEnd (nerveEquiv.symm a))).app (op ⦋0⦌) m
  have hc : (nerveMap p).app (op ⦋0⦌) y =
      (sliceEnd (S := nerve C) (nerveEquiv.symm a)).app (op ⦋0⦌) z := by
    have := NatTrans.congr_app
      (pullback.condition (f := nerveMap p) (g := sliceEnd (nerveEquiv.symm a))) (op ⦋0⦌)
    exact ConcreteCategory.congr_hom this m
  have hy : (nerveMap p).app (op ⦋0⦌) y = nerveEquiv.symm (p.obj x) := ComposableArrows.ext₀ rfl
  have hend := hc.symm.trans hy
  obtain ⟨f, hf⟩ := exists_eq_mk₁ (sliceEdge z).edge (sliceEdge z).src_eq
    ((sliceEdge z).tgt_eq.trans hend)
  let v : (nerve (ArrowsUnder p a)) _⦋0⦌ := (nerveEquiv (C := ArrowsUnder p a)).symm ⟨x, ⟨f⟩⟩
  have hv : (nerveMap (arrowsUnderπ p a)).app (op ⦋0⦌) v = y := ComposableArrows.ext₀ rfl
  refine ⟨v, pullback_vertex_ext ?_ ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsUnderPairs_fst p a) (op ⦋0⦌))
      v).trans hv
  · exact eq_of_sliceEdge_eq (S := nerve C)
      ((sliceEdge_arrowsUnderPairs p a ⟨x, ⟨f⟩⟩).trans hf.symm)

/-- The nerve of `ArrowsUnder p a` is the pairs in the nerve of the category. -/
theorem isIso_arrowsUnderPairs : IsIso (arrowsUnderPairs p a) :=
  IsDiscreteLeftFibration.isIso_of_bijective (isDiscreteLeftFibration_nerveMap_π _)
    (IsDiscreteLeftFibration.pullback_fst (isDiscreteLeftFibration_sliceEnd _) _) _
    (arrowsUnderPairs_fst p a) ⟨injective_arrowsUnderPairs p a, surjective_arrowsUnderPairs p a⟩

/-- The fibres of pairs over a map of bases are fibres of the second components. -/
theorem isWeakEquivalence_fibre_map {X Z Z' B B' : SSet.{u}} (q : X ⟶ B) (z : Z ⟶ B)
    (w' : B ⟶ B') (z' : Z' ⟶ B') (φ : Z ⟶ Z') (hφ : φ ≫ z' = z ≫ w') (x : X _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (pullback.map z (SSet.const (X := Δ[0]) (q.app _ x)) z'
      (SSet.const (w'.app _ (q.app _ x))) φ (𝟙 _) w' hφ.symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (j : pullback q z ⟶ pullback (q ≫ w') z')
    (hj₁ : j ≫ pullback.fst _ _ = pullback.fst _ _)
    (hj₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ φ) :
    HigherCat.IsWeakEquivalence (pullback.map (pullback.fst q z) (SSet.const (X := Δ[0]) x)
      (pullback.fst (q ≫ w') z') (SSet.const x) j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hj₁.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have key : ∀ {Z : SSet.{u}} {B : SSet.{u}} (q : X ⟶ B) (z : Z ⟶ B),
      ∃ e : pullback (pullback.fst q z) (SSet.const (X := Δ[0]) x) ≅
          pullback z (SSet.const (X := Δ[0]) (q.app _ x)),
        e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ∧
          e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := fun {Z B} q z ↦ by
    refine ⟨⟨pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) ?_,
      pullback.lift (pullback.lift (pullback.snd _ _ ≫ SSet.const x) (pullback.fst _ _) ?_)
        (pullback.snd _ _) (pullback.lift_fst _ _ _), ?_, ?_⟩, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
    · rw [Category.assoc, ← pullback.condition, pullback.condition_assoc, SSet.const_comp]
    · rw [Category.assoc, SSet.const_comp]
      exact pullback.condition.symm
    · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
      · simp only [Category.assoc, Category.id_comp]
        erw [pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc]
        exact pullback.condition.symm
      · simp only [Category.assoc, Category.id_comp]
        erw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_fst]
      · simp only [Category.assoc, Category.id_comp]
        erw [pullback.lift_snd, pullback.lift_snd]
    · refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, Category.id_comp]
        erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
      · simp only [Category.assoc, Category.id_comp]
        erw [pullback.lift_snd, pullback.lift_snd]
  obtain ⟨e, he₁, he₂⟩ := key q z
  obtain ⟨e', he₁', he₂'⟩ := key (q ≫ w') z'
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso e'.hom) ?_
  have he : pullback.map (pullback.fst q z) (SSet.const (X := Δ[0]) x)
      (pullback.fst (q ≫ w') z') (SSet.const x) j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hj₁.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ e'.hom =
      e.hom ≫ pullback.map z (SSet.const (X := Δ[0]) (q.app _ x)) z'
        (SSet.const (w'.app _ (q.app _ x))) φ (𝟙 _) w' hφ.symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm) := by
    refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, he₁', pullback.lift_fst_assoc, Category.assoc, hj₂, Category.assoc,
        pullback.lift_fst, ← Category.assoc e.hom, he₁, Category.assoc]
    · erw [Category.assoc, he₂', pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← Category.assoc e.hom, he₂, Category.comp_id]
  rw [he]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp h

/-- **Pairs over a fully faithful functor.** The nerve of `ArrowsUnder p a` and the pairs of a
point and an arrow have the same maps into left fibrations. -/
theorem isWeakEquivalence_precomp_slicePairs [SSet.Quasicategory S] (hw : IsFullyFaithful w)
    (W : Over S)
    (h : slicePairs p w a ≫ pullback.snd _ _ ≫ sliceEnd (w.app _ (nerveEquiv.symm a)) =
      nerveMap (arrowsUnderπ p a ⋙ p) ≫ w) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (slicePairs p w a) h W.hom) := by
  let q := nerveMap p ≫ w
  let z := sliceEnd (w.app _ (nerveEquiv.symm a))
  let M := pullback (nerveMap p) (sliceEnd (nerveEquiv.symm a))
  let i : nerve (ArrowsUnder p a) ⟶ M := arrowsUnderPairs p a
  have : IsIso i := isIso_arrowsUnderPairs p a
  let j : M ⟶ pullback q z := pullback.map _ _ _ _ (𝟙 _) (sliceMap w (nerveEquiv.symm a)) w
    (Category.id_comp _).symm (sliceMap_sliceEnd w _).symm
  have hj₁ : j ≫ pullback.fst q z = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hj₂ : j ≫ pullback.snd q z = pullback.snd _ _ ≫ sliceMap w _ := pullback.lift_snd _ _ _
  have hij : i ≫ j = slicePairs p w a := by
    refine pullback.hom_ext ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hj₁).trans
        (pullback.lift_fst _ _ _))).trans (slicePairs_fst p w a).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hj₂).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans
          (sliceOfNatTrans_sliceMap (arrowsUnderπ p a ⋙ p) w a _)))).trans
        (pullback.lift_snd _ _ _).symm
  have hl := IsDiscreteLeftFibration.leftFibrations
    (IsDiscreteLeftFibration.pullback_fst
      (isDiscreteLeftFibration_sliceEnd (nerveEquiv.symm a)) (nerveMap p))
  have hr : SSet.leftFibrations (pullback.fst q z) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_hasPullback q z).flip (leftFibrations_sliceEnd _)
  obtain ⟨g, hg, ⟨Φ, Φ₀, Φ₁, hΦ⟩, Ψ, Ψ₀, Ψ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over hl hr j hj₁ fun x ↦
      isWeakEquivalence_fibre_map (nerveMap p) _ w z _ (sliceMap_sliceEnd w _) x
        (by
          exact isWeakEquivalence_fibre_sliceMap hw _ _)
        j hj₁ hj₂
  let πM : M ⟶ S := pullback.fst _ _ ≫ q
  have hjπ : j ≫ pullback.snd q z ≫ z = πM := by
    rw [← pullback.condition, ← Category.assoc, hj₁]
  have hgπ : g ≫ πM = pullback.snd q z ≫ z := by
    rw [← pullback.condition, ← Category.assoc, hg]
  have hiπ : i ≫ πM = nerveMap (arrowsUnderπ p a ⋙ p) ≫ w := by
    rw [← h, ← hij, ← hjπ, Category.assoc]
  have hj' : HigherCat.IsWeakEquivalence (mapOver.precomp j hjπ W.hom) := by
    obtain ⟨K⟩ := exists_homotopy_precomp W.hom (by rw [Category.assoc, hgπ, hjπ])
      (Category.id_comp πM) Φ Φ₀ Φ₁ (by rw [← Category.assoc, hΦ, Category.assoc])
    obtain ⟨K'⟩ := exists_homotopy_precomp W.hom (Category.id_comp (pullback.snd q z ≫ z))
      (by rw [Category.assoc, hjπ, hgπ]) Ψ Ψ₀ Ψ₁
      (by rw [← pullback.condition, ← Category.assoc, hΨ, Category.assoc])
    rw [precomp_id W.hom (𝟙 _) _ rfl] at K K'
    refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (mapOver.precomp g hgπ W.hom) ?_ ?_
    · rw [precomp_comp]
      exact (HigherCat.HomotopyClass.mk_eq_of_homotopy K').symm
    · rw [precomp_comp]
      exact HigherCat.HomotopyClass.mk_eq_of_homotopy K
  have hi' : IsIso (mapOver.precomp i hiπ W.hom) := by
    refine ⟨mapOver.precomp (inv i) (by rw [IsIso.inv_comp_eq, hiπ]) W.hom, ?_, ?_⟩
    · rw [precomp_comp, precomp_id W.hom _ _ (IsIso.inv_hom_id i)]
    · rw [precomp_comp, precomp_id W.hom _ _ (IsIso.hom_inv_id i)]
  have e : mapOver.precomp j hjπ W.hom ≫ mapOver.precomp i hiπ W.hom =
      mapOver.precomp (slicePairs p w a) h W.hom := by
    rw [precomp_comp]
    congr 1
  rw [← e]
  exact hj'.comp (HigherCat.isWeakEquivalence_of_isIso _)

end Pairs

end mappingFibration

end InfinityCat
