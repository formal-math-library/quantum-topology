/-
The rectified diagram of a coCartesian fibration over the nerve of a category.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Extension
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The rectified diagram

For `p : C ⟶ nerve I` the value of `straighten p` at an object `i` consists of the lifts to `C`
of the arrows out of `i` which send every edge to a coCartesian one, and arrows act by
precomposition.  When `p` is a coCartesian fibration a lift is determined, up to a contractible
choice, by its value at the identity of `i`.

## Main results

* `InfinityCat.Rectification.straighten`, `evalId`.
* `InfinityCat.Rectification.exists_straighten_extension`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- The simplex of `Δ[m]` given by the identity. -/
abbrev genericSimplex (Δ : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj Δ.unop : SSet.{u}).obj Δ :=
  stdSimplex.objEquiv.symm (𝟙 _)

/-- A family of lifts of the arrows out of `i`, coCartesian over the vertices of the parameters. -/
def IsUnderSection (p : C ⟶ nerve I) (i : I) {A : SSet.{u}}
    (s : A ⊗ nerve (Under i) ⟶ C) : Prop :=
  s ≫ p = snd _ _ ≫ nerveMap (Under.forget i) ∧
    ∀ (v : A _⦋0⦌) (e : (nerve (Under i)) _⦋1⦌), IsCoCartesianEdge p (s.app _ (A.σ 0 v, e))

/-- Families pull back along maps of the parameters. -/
theorem IsUnderSection.whiskerRight {i : I} {A A' : SSet.{u}} {s : A ⊗ nerve (Under i) ⟶ C}
    (hs : IsUnderSection p i s) (f : A' ⟶ A) : IsUnderSection p i (f ▷ _ ≫ s) := by
  refine ⟨by rw [Category.assoc, hs.1, whiskerRight_snd_assoc], fun v e => ?_⟩
  show IsCoCartesianEdge p (s.app _ (f.app _ (A'.σ 0 v), e))
  rw [σ_naturality_apply]
  exact hs.2 _ _

/-- Families push forward along arrows. -/
theorem IsUnderSection.map {i j : I} (g : i ⟶ j) {A : SSet.{u}} {s : A ⊗ nerve (Under i) ⟶ C}
    (hs : IsUnderSection p i s) : IsUnderSection p j (A ◁ nerveMap (Under.map g) ≫ s) :=
  ⟨by rw [Category.assoc, hs.1]; rfl, fun v e => hs.2 v _⟩

variable (p) in
/-- The simplicial set of lifts of the arrows out of `i` with coCartesian edges. -/
def straightenObj (i : I) : SSet.{u} where
  obj m := {s : SSet.stdSimplex.obj m.unop ⊗ nerve (Under i) ⟶ C // IsUnderSection p i s}
  map g := ↾fun s ↦ ⟨SSet.stdSimplex.map g.unop ▷ _ ≫ s.1, s.2.whiskerRight _⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext <|
    (congrArg (fun φ ↦ φ ▷ _ ≫ s.1) (SSet.stdSimplex.map_id m.unop)).trans (by simp)
  map_comp g h := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext <|
    (congrArg (fun φ ↦ φ ▷ _ ≫ s.1) (SSet.stdSimplex.map_comp h.unop g.unop)).trans (by simp)

variable (p) in
/-- The rectified diagram. -/
def straighten : I ⥤ SSet.{u} where
  obj := straightenObj p
  map {i j} g :=
    { app := fun m ↦ ↾fun s ↦ ⟨_ ◁ nerveMap (Under.map g) ≫ s.1, s.2.map g⟩ }
  map_id i := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext <| by
    refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    exact congrArg (s.1.app Δ) (Prod.ext rfl
      (congrArg (fun G : Under i ⥤ Under i ↦ z.2 ⋙ G) (Under.mapId_eq i))))
  map_comp {i j k} g h := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext <| by
      refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
      exact congrArg (s.1.app Δ) (Prod.ext rfl
        (congrArg (fun G : Under k ⥤ Under i ↦ z.2 ⋙ G) (Under.mapComp_eq g h))))

/-- A map into the rectified value as one family. -/
def uncurryValue {i : I} {A : SSet.{u}} (g : A ⟶ straightenObj p i) :
    A ⊗ nerve (Under i) ⟶ C where
  app Δ := ↾fun z ↦ (g.app Δ z.1).1.app Δ (genericSimplex Δ, z.2)
  naturality Δ Δ' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    show (g.app Δ' (A.map f z.1)).1.app Δ' (genericSimplex Δ', (nerve (Under i)).map f z.2) =
      C.map f ((g.app Δ z.1).1.app Δ (genericSimplex Δ, z.2))
    refine Eq.trans ?_ (NatTrans.naturality_apply (g.app Δ z.1).1 f _)
    refine (congrArg (fun r : (straightenObj p i).obj Δ' ↦ r.1.app Δ' _)
      (NatTrans.naturality_apply g f z.1)).trans ?_
    refine congrArg ((g.app Δ z.1).1.app Δ') (Prod.ext ?_ rfl)
    exact stdSimplex.objEquiv.injective
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- The value of the uncurried family over a simplex of the parameters. -/
theorem uncurryValue_app {i : I} {A : SSet.{u}} (g : A ⟶ straightenObj p i)
    {m : SimplexCategoryᵒᵖ} (x : A.obj m) {Δ : SimplexCategoryᵒᵖ}
    (β : (SSet.stdSimplex.obj m.unop : SSet.{u}).obj Δ) (c : (nerve (Under i)).obj Δ) :
    (uncurryValue g).app Δ ((SSet.yonedaEquiv.symm x).app Δ β, c) =
      (g.app m x).1.app Δ (β, c) := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective β
  show (g.app Δ (A.map f.op x)).1.app Δ (genericSimplex Δ, c) = _
  refine (congrArg (fun r : (straightenObj p i).obj Δ ↦ r.1.app Δ _)
    (NatTrans.naturality_apply g f.op x)).trans ?_
  refine congrArg ((g.app m x).1.app Δ) (Prod.ext ?_ rfl)
  exact stdSimplex.objEquiv.injective (Category.id_comp f)

/-- The uncurried map is a family. -/
theorem isUnderSection_uncurryValue {i : I} {A : SSet.{u}} (g : A ⟶ straightenObj p i) :
    IsUnderSection p i (uncurryValue g) := by
  refine ⟨NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (g.app Δ z.1).2.1 Δ)
      ((genericSimplex Δ, z.2) :
        (SSet.stdSimplex.obj Δ.unop ⊗ nerve (Under i) : SSet.{u}).obj Δ)), fun v e => ?_⟩
  have h := (uncurryValue_app g v
    ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) e).trans rfl
  refine (congrArg (IsCoCartesianEdge p) ?_).mp
    ((g.app (op ⦋0⦌) v).2.2 (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) e)
  refine h.symm.trans ?_
  refine congrArg ((uncurryValue g).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map φ.op v) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A family as a map into the rectified value. -/
def curryValue {i : I} {A : SSet.{u}} (s : A ⊗ nerve (Under i) ⟶ C) (hs : IsUnderSection p i s) :
    A ⟶ straightenObj p i where
  app m := ↾fun x ↦ ⟨SSet.yonedaEquiv.symm x ▷ _ ≫ s, hs.whiskerRight _⟩
  naturality m m' f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
    refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine congrArg (s.app Δ) (Prod.ext ?_ rfl)
    exact (A.map_comp_apply f _ x).symm

/-- Uncurrying a curried family gives it back. -/
theorem uncurryValue_curryValue {i : I} {A : SSet.{u}} (s : A ⊗ nerve (Under i) ⟶ C)
    (hs : IsUnderSection p i s) : uncurryValue (curryValue s hs) = s := by
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine congrArg (s.app Δ) (Prod.ext ?_ rfl)
  exact A.map_id_apply Δ z.1

/-- A map into the rectified value is determined by its family. -/
theorem value_ext {i : I} {A : SSet.{u}} {g g' : A ⟶ straightenObj p i}
    (h : uncurryValue g = uncurryValue g') : g = g' :=
  NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <|
    NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      have e := uncurryValue_app g x z.1 z.2
      rw [h] at e
      exact e.symm.trans (uncurryValue_app g' x z.1 z.2)))

/-- The identity of `i` as a vertex of the nerve of the arrows out of it, degenerated. -/
abbrev idChain (i : I) (Δ : SimplexCategoryᵒᵖ) : (nerve (Under i)).obj Δ :=
  (Functor.const _).obj (Under.mk (𝟙 i))

variable (p) in
/-- Evaluation at the identity. -/
def evalId (i : I) : straightenObj p i ⟶ C where
  app Δ := ↾fun s ↦ s.1.app Δ (genericSimplex Δ, idChain i Δ)
  naturality Δ Δ' f := ConcreteCategory.hom_ext _ _ fun s ↦ by
    refine Eq.trans ?_ (NatTrans.naturality_apply s.1 f _)
    refine congrArg (s.1.app Δ') (Prod.ext ?_ rfl)
    exact stdSimplex.objEquiv.injective
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- The constant chain at an object. -/
def constChain (K : SSet.{u}) (i : I) : K ⟶ nerve I where
  app _ := ↾fun _ ↦ (Functor.const _).obj i
  naturality _ _ _ := rfl

/-- An arrow out of `i` as an arrow. -/
def underArrow (i : I) : Under i ⥤ Arrow I where
  obj f := Arrow.mk f.hom
  map {f f'} φ := Arrow.homMk (𝟙 i) φ.right ((Category.id_comp _).trans (Under.w φ).symm)

/-- A family of arrows out of `i` as arrows out of a constant simplicial set. -/
def toArrOver (i : I) (K : SSet.{u}) :
    K ⊗ nerve (Under i) ⟶ (arrOver (constChain K i) : SSet.{u}) :=
  Subcomplex.lift (K ◁ nerveMap (underArrow i)) (by
    rintro Δ _ ⟨z, rfl⟩
    rfl)

/-- A chain of arrows starting at `i` as a chain of arrows out of `i`. -/
def underChain {i : I} {m : ℕ} (c : ComposableArrows (Arrow I) m)
    (h : (Functor.const _).obj i = c ⋙ Arrow.leftFunc) : ComposableArrows (Under i) m where
  obj l := Under.mk (eqToHom (Functor.congr_obj h l) ≫ (c.obj l).hom)
  map {l l'} g := Under.homMk (c.map g).right (by
    have e : (c.map g).left = _ := Functor.congr_hom h.symm g
    have hw := Arrow.w (c.map g)
    show (eqToHom _ ≫ (c.obj l).hom) ≫ (c.map g).right = eqToHom _ ≫ (c.obj l').hom
    rw [Category.assoc, ← hw, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [e]
    simp
    exact eqToHom_trans _ _)

/-- Arrows out of a constant simplicial set as a family of arrows out of `i`. -/
def fromArrOver (i : I) (K : SSet.{u}) :
    (arrOver (constChain K i) : SSet.{u}) ⟶ K ⊗ nerve (Under i) where
  app _ := ↾fun z ↦ (z.1.1, underChain z.1.2 z.2)
  naturality _ _ _ := rfl

/-- The target component of a transport between arrows out of `i`. -/
theorem under_eqToHom_right {i : I} {f f' : Under i} (h : f = f') :
    (eqToHom h).right = eqToHom (congrArg (fun t : Under i => t.right) h) := by
  subst h
  rfl

/-- A chain of arrows out of `i` is recovered from its chain of arrows. -/
theorem underChain_underArrow {i : I} {m : ℕ} (c : ComposableArrows (Under i) m)
    (h : (Functor.const _).obj i = (c ⋙ underArrow i) ⋙ Arrow.leftFunc) :
    underChain (c ⋙ underArrow i) h = c :=
  CategoryTheory.Functor.ext (fun l => congrArg Under.mk (Category.id_comp (c.obj l).hom))
    fun l l' g => by
      refine Under.UnderMorphism.ext ?_
      refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ (c.map g).right ≫ b)
        (under_eqToHom_right _) (under_eqToHom_right _)).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Arrows out of `i` go to themselves. -/
theorem toArrOver_fromArrOver (i : I) (K : SSet.{u}) :
    toArrOver i K ≫ fromArrOver i K = 𝟙 _ := by
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Prod.ext rfl ?_
  exact underChain_underArrow z.2 rfl

/-- A family on the parameters and lifts extends to one with the given values at the identity. -/
theorem exists_straighten_extension (hp : IsCoCartesianFibration p) {i : I} {B : SSet.{u}}
    (A : B.Subcomplex) (g : (A : SSet.{u}) ⟶ straightenObj p i) (t : B ⟶ C)
    (ht : t ≫ p = constChain B i) (hg : g ≫ evalId p i = A.ι ≫ t) :
    ∃ g' : B ⟶ straightenObj p i, A.ι ≫ g' = g ∧ g' ≫ evalId p i = t := by
  have hs' : IsSliceSection p (A.ι ≫ constChain B i)
      (fromArrOver i A ≫ uncurryValue g) := by
    refine ⟨?_, fun e he => ?_⟩
    · refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (isUnderSection_uncurryValue g).1 Δ) ((fromArrOver i A).app Δ z)
    · obtain ⟨v, hv⟩ := he
      show IsCoCartesianEdge p ((uncurryValue g).app _ (e.1.1, underChain e.1.2 e.2))
      rw [show e.1.1 = (A : SSet.{u}).σ 0 v from hv]
      exact (isUnderSection_uncurryValue g).2 _ _
  have hdiag : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (A : SSet.{u}).obj Δ),
      (fromArrOver i A).app Δ ((diag (A.ι ≫ constChain B i)).app Δ x) = (x, idChain i Δ) :=
    fun Δ x => Prod.ext rfl (underChain_underArrow (idChain i Δ) rfl)
  have hev : ∀ {A' : SSet.{u}} (g₀ : A' ⟶ straightenObj p i) (Δ) (x : A'.obj Δ),
      (g₀ ≫ evalId p i).app Δ x = (uncurryValue g₀).app Δ (x, idChain i Δ) := fun _ _ _ => rfl
  have hc : A.ι ≫ t = diag (A.ι ≫ constChain B i) ≫ fromArrOver i A ≫ uncurryValue g := by
    refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Eq.trans ?_ (congrArg ((uncurryValue g).app Δ) (hdiag Δ x)).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg Δ) x).symm.trans (hev g Δ x)
  obtain ⟨s, hs, hsA, hst⟩ := exists_sliceSection hp A _ hs' t ht hc
  have hu : IsUnderSection p i (toArrOver i B ≫ s) := by
    refine ⟨?_, fun v e => hs.2 _ ⟨v, rfl⟩⟩
    rw [Category.assoc, hs.1]
    rfl
  refine ⟨curryValue _ hu, value_ext ?_, ?_⟩
  · refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine (congrArg (fun u : B ⊗ nerve (Under i) ⟶ C ↦ u.app Δ (A.ι.app Δ z.1, z.2))
      (uncurryValue_curryValue (toArrOver i B ≫ s) hu)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsA Δ)
      ((toArrOver i A).app Δ z)).trans ?_
    exact congrArg ((uncurryValue g).app Δ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toArrOver_fromArrOver i A) Δ) z)
  · refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    rw [hev, uncurryValue_curryValue]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hst Δ) x)
    exact congrArg (s.app Δ) (Subtype.ext (Prod.ext rfl rfl))

end

end InfinityCat.Rectification
