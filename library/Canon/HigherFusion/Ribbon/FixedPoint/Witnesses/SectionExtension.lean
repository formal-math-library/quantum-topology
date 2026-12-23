import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Facets
import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Extension of sections over a contractible simplicial set

Let all the maps of an injectively fibrant diagram on the simplices of a simplicial set be weak
equivalences.  Then families of maps to its values extend from one simplex when the inclusion of
this simplex is anodyne: they are the sections of a Kan fibration over the simplicial set, since
restriction to a horn lifts against monomorphisms.

## Main definitions

* `Supplements.total Φ`: the total simplicial set of a diagram of sets on the simplices of a
  simplicial set.

## Main results

* `Supplements.fibration_total_map`: when a map of total simplicial sets is a Kan fibration.
* `Supplements.exists_extension_of_anodyneExtensions`: the extension of families of maps.
-/

open CategoryTheory Simplicial Opposite HigherCat MorphismProperty
open Published3 (IsInjectivelyFibrant)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-! ### Families of maps -/

section Family

variable {C : Type} [SmallCategory C] {W : C ⥤ SSet.{0}} {S T : C ⥤ Type} {A L : SSet.{0}}

/-- Maps to the simplicial set of families of simplices are families of maps. -/
def familyEquiv : (L ⟶ (familySpace W).obj (op S)) ≃ (S ⟶ W ⋙ coyoneda.obj (op L)) where
  toFun φ :=
    { app w := ↾fun s =>
        { app m := ↾fun l => (show S ⟶ W.flip.obj m from φ.app m l).app w s
          naturality _ m' θ := ConcreteCategory.hom_ext _ _ fun l =>
            congrArg (fun z : S ⟶ W.flip.obj m' => z.app w s) (NatTrans.naturality_apply φ θ l) }
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun l =>
          NatTrans.naturality_apply (show S ⟶ W.flip.obj m from φ.app m l) f s }
  invFun v :=
    { app m := ↾fun l =>
        { app w := ↾fun s => (v.app w s).app m l
          naturality _ w' f := ConcreteCategory.hom_ext _ _ fun s =>
            congrArg (fun t : L ⟶ W.obj w' => t.app m l) (NatTrans.naturality_apply v f s) }
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun l => NatTrans.ext <| funext fun w =>
        ConcreteCategory.hom_ext _ _ fun s => NatTrans.naturality_apply (v.app w s) θ l }
  left_inv _ := rfl
  right_inv _ := rfl

/-- If a map lifts against the restriction of families of simplices along a map of diagrams of sets,
the latter lifts against the restriction of families of maps along the former. -/
theorem hasLiftingProperty_families {f : S ⟶ T} {i : A ⟶ L}
    (h : HasLiftingProperty i ((familySpace W).map f.op)) :
    HasLiftingProperty f (Functor.whiskerLeft W (coyoneda.map i.op)) := by
  refine ⟨fun {u v} sq => ?_⟩
  have sq' : CommSq (familyEquiv.symm v) i ((familySpace W).map f.op) (familyEquiv.symm u) :=
    ⟨familyEquiv.injective sq.w.symm⟩
  exact ⟨⟨familyEquiv sq'.lift, congrArg familyEquiv sq'.fac_right,
    congrArg familyEquiv sq'.fac_left⟩⟩

end Family

/-! ### Total simplicial sets -/

variable {X : SSet.{0}} {Φ Ψ : X.Elements ⥤ Type} {w w' : X.Elements}

/-- Two arrows from a simplex with the same operator have the same target. -/
theorem sigma_mk_eq {m : SimplexCategoryᵒᵖ} {b b' : X.obj m} (f : w ⟶ X.elementsMk m b)
    (f' : w ⟶ X.elementsMk m b') (h : f.1 = f'.1) (y : Φ.obj w) :
    (⟨b, Φ.map f y⟩ : Σ b : X.obj m, Φ.obj (X.elementsMk m b)) = ⟨b', Φ.map f' y⟩ := by
  obtain rfl : b = b' := f.2.symm.trans ((congrArg (fun f => X.map f w.2) h).trans f'.2)
  obtain rfl : f = f' := Subtype.ext h
  rfl

/-- The total simplicial set of a diagram of sets on the simplices of a simplicial set. -/
def total (Φ : X.Elements ⥤ Type) : SSet.{0} where
  obj m := Σ a : X.obj m, Φ.obj (X.elementsMk m a)
  map θ := ↾fun x => ⟨X.map θ x.1, Φ.map (elementsPush X θ x.1) x.2⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, y⟩ => ?_
    refine (sigma_mk_eq (elementsPush X (𝟙 m) a) (𝟙 _) rfl y).trans ?_
    rw [Φ.map_id]
    rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, y⟩ => ?_
    refine (sigma_mk_eq (elementsPush X (θ ≫ θ') a)
      (elementsPush X θ a ≫ elementsPush X θ' (X.map θ a)) rfl y).trans ?_
    rw [Φ.map_comp]
    rfl

namespace total

/-- The map of total simplicial sets given by a map of diagrams. -/
def map (p : Φ ⟶ Ψ) : total Φ ⟶ total Ψ where
  app m := ↾fun x => ⟨x.1, p.app _ x.2⟩
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, y⟩ => ?_
    exact congrArg (Sigma.mk (X.map θ a)) (NatTrans.naturality_apply p (elementsPush X θ a) y)

/-- A section of a diagram of sets, as a map to the total simplicial set. -/
def ofSection (z : Φ.sections) : X ⟶ total Φ where
  app m := ↾fun a => ⟨a, z.1 (X.elementsMk m a)⟩
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    exact congrArg (Sigma.mk (X.map θ a)) (z.2 (elementsPush X θ a)).symm

/-- A simplex of the total simplicial set over a given simplex, as an element of the diagram. -/
def fibre (x : (total Φ).obj w.1) (h : x.1 = w.2) : Φ.obj w :=
  Φ.map (X := X.elementsMk w.1 x.1) ⟨𝟙 w.1, (X.map_id_apply _ _).trans h⟩ x.2

/-- The element given by a simplex of the total simplicial set that comes from an element. -/
theorem fibre_eq {x : (total Φ).obj w.1} {y : Φ.obj w} (h : x = ⟨w.2, y⟩) (h' : x.1 = w.2) :
    fibre x h' = y := by
  subst h
  exact Φ.map_id_apply w y

/-- The simplex of the total simplicial set given by its element. -/
theorem mk_fibre (x : (total Φ).obj w.1) (h : x.1 = w.2) :
    (⟨w.2, fibre x h⟩ : (total Φ).obj w.1) = x :=
  (sigma_mk_eq (b := w.2) (b' := x.1) _ (𝟙 (X.elementsMk w.1 x.1)) rfl x.2).trans
    (congrArg (Sigma.mk x.1) (Φ.map_id_apply _ x.2))

/-- Operators act on elements. -/
theorem fibre_map (g : w ⟶ w') {x : (total Φ).obj w.1} (h : x.1 = w.2) {x' : (total Φ).obj w'.1}
    (hx : x' = (total Φ).map g.1 x) (h' : x'.1 = w'.2) : fibre x' h' = Φ.map g (fibre x h) := by
  subst hx
  refine (Φ.map_comp_apply _ _ x.2).symm.trans (Eq.trans ?_ (Φ.map_comp_apply _ _ x.2))
  exact congrArg (fun f => Φ.map f x.2) (Subtype.ext
    ((Category.comp_id g.1).trans (Category.id_comp g.1).symm))

/-- Maps of diagrams act on elements. -/
theorem fibre_app (p : Φ ⟶ Ψ) (x : (total Φ).obj w.1) (h : x.1 = w.2) :
    p.app w (fibre x h) = fibre ((map p).app w.1 x) h :=
  NatTrans.naturality_apply p _ x.2

end total

/-- The operators of a horn are those that miss a vertex other than the given one. -/
theorem mem_horn_iff_mem_missing {n : ℕ} (a : X _⦋n + 1⦌) (j : Fin (n + 2))
    (f : X.elementsMk (op ⦋n + 1⦌) a ⟶ w) :
    SSet.stdSimplex.objEquiv.symm f.1.unop ∈ (SSet.horn.{0} (n + 1) j).obj w.1 ↔
      f ∈ (missing a (Finset.univ.erase j)).obj w := by
  rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_erase.2 ⟨fun h => hi (.inr h), Finset.mem_univ i⟩, fun h => hi (.inl h)⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, fun h' => h'.elim h (Finset.ne_of_mem_erase hi)⟩

/-- A map of total simplicial sets lifts against a horn when the map of diagrams lifts against the
arrows of the horn. -/
theorem hasLiftingProperty_horn_total_map (p : Φ ⟶ Ψ) {n : ℕ} (j : Fin (n + 2))
    (h : ∀ a : X _⦋n + 1⦌, HasLiftingProperty (missing a (Finset.univ.erase j)).ι p) :
    HasLiftingProperty Λ[n + 1, j].ι (total.map p) := by
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨⟨a, z⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  let S := (missing a (Finset.univ.erase j)).toFunctor
  let e {w : X.Elements} (φ : S.obj w) : (Λ[n + 1, j] : SSet.{0}).obj w.1 :=
    ⟨SSet.stdSimplex.objEquiv.symm φ.1.1.unop, (mem_horn_iff_mem_missing a j φ.1).2 φ.2⟩
  have key {w : X.Elements} (φ : S.obj w) :
      (total.map p).app w.1 (f.app w.1 (e φ)) = (total Ψ).map φ.1.1 ⟨a, z⟩ :=
    congrArg (fun t => t.app w.1 (e φ)) sq.w
  have base {w : X.Elements} (φ : S.obj w) : (f.app w.1 (e φ)).1 = w.2 :=
    (congrArg Sigma.fst (key φ)).trans φ.1.2
  let u : S ⟶ Φ :=
    { app w := ↾fun φ => total.fibre (f.app w.1 (e φ)) (base φ)
      naturality w w' g := by
        refine ConcreteCategory.hom_ext _ _ fun φ => ?_
        exact total.fibre_map g (base φ) (NatTrans.naturality_apply f g.1 (e φ))
          (base (S.map g φ)) }
  let w₀ := X.elementsMk (op ⦋n + 1⦌) a
  let v : coyoneda.obj (op w₀) ⟶ Ψ :=
    { app w := ↾fun φ => Ψ.map φ z
      naturality w w' g := by
        refine ConcreteCategory.hom_ext _ _ fun φ => ?_
        exact Ψ.map_comp_apply φ g z }
  have sq' : CommSq u (missing a (Finset.univ.erase j)).ι p v := ⟨by
    ext w φ
    refine (total.fibre_app p _ (base φ)).trans ?_
    exact (total.fibre_map φ.1 rfl (key φ) _).trans (congrArg (Ψ.map φ.1) (total.fibre_eq rfl rfl))⟩
  have := h a
  let i₀ : (coyoneda.obj (op w₀)).obj w₀ := 𝟙 w₀
  let y : Φ.obj w₀ := sq'.lift.app w₀ i₀
  have hy {w : X.Elements} (φ : w₀ ⟶ w) : Φ.map φ y = sq'.lift.app w φ :=
    (ConcreteCategory.congr_hom (sq'.lift.naturality φ) i₀).symm.trans
      (congrArg (sq'.lift.app w)
        (show (coyoneda.obj (op w₀)).map φ i₀ = φ from Category.id_comp φ))
  refine ⟨⟨SSet.yonedaEquiv.symm ⟨a, y⟩, ?_, ?_⟩⟩
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun α => ?_
    obtain ⟨α, hα⟩ := α
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective α
    let φ : S.obj (X.elementsMk m (X.map θ.op a)) :=
      ⟨elementsPush X θ.op a, (mem_horn_iff_mem_missing a j _).1 hα⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left _) φ
    refine Eq.trans ?_ (total.mk_fibre _ (base φ))
    exact congrArg (Sigma.mk _) ((hy φ.1).trans h₁)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans ?_
    exact congrArg (SSet.yonedaEquiv (X := total Ψ)).symm (congrArg (Sigma.mk a)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right w₀) i₀).trans
        (Ψ.map_id_apply _ z)))

/-- A map of total simplicial sets is a Kan fibration when the map of diagrams lifts against the
arrows of all horns. -/
theorem fibration_total_map (p : Φ ⟶ Ψ) (h : ∀ {n : ℕ} (j : Fin (n + 2)) (a : X _⦋n + 1⦌),
    HasLiftingProperty (missing a (Finset.univ.erase j)).ι p) :
    HomotopicalAlgebra.fibrations SSet.{0} (total.map p) := by
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  exact hasLiftingProperty_horn_total_map p j (h j)

/-! ### The extension -/

/-- Sections lift along a map of diagrams with a given value at a simplex whose inclusion is
anodyne. -/
theorem exists_section (p : Φ ⟶ Ψ) (hp : HomotopicalAlgebra.fibrations SSet.{0} (total.map p))
    {n : ℕ} (a : X _⦋n⦌) (ha : SSet.anodyneExtensions (SSet.yonedaEquiv.symm a)) (z : Ψ.sections)
    (y : Φ.obj (X.elementsMk _ a)) (hy : p.app _ y = z.1 (X.elementsMk _ a)) :
    ∃ v : Φ.sections, (∀ w, p.app w (v.1 w) = z.1 w) ∧ v.1 (X.elementsMk _ a) = y := by
  have := ha _ hp
  have sq : CommSq (SSet.yonedaEquiv (X := total Φ).symm ⟨a, y⟩) (SSet.yonedaEquiv.symm a)
      (total.map p) (total.ofSection z) :=
    ⟨(SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg (SSet.yonedaEquiv (X := total Ψ)).symm
      (congrArg (Sigma.mk a) hy)).trans (SSet.yonedaEquiv_symm_comp a (total.ofSection z)).symm)⟩
  have key (w : X.Elements) : (total.map p).app w.1 (sq.lift.app w.1 w.2) = ⟨w.2, z.1 w⟩ :=
    congrArg (fun t => t.app w.1 w.2) sq.fac_right
  have base (w : X.Elements) : (sq.lift.app w.1 w.2).1 = w.2 := congrArg Sigma.fst (key w)
  refine ⟨⟨fun w => total.fibre (sq.lift.app w.1 w.2) (base w), fun {w w'} f => ?_⟩,
    fun w => ?_, ?_⟩
  · exact (total.fibre_map f (base w) ((congrArg (sq.lift.app w'.1) f.2.symm).trans
      (NatTrans.naturality_apply sq.lift f.1 w.2)) (base w')).symm
  · exact (total.fibre_app p _ (base w)).trans (total.fibre_eq (key w) _)
  · exact total.fibre_eq ((SSet.yonedaEquiv (X := total Φ)).symm.injective
      ((SSet.yonedaEquiv_symm_comp _ _).symm.trans sq.fac_left)) (base (X.elementsMk _ a))

/-- **Extension of families of maps.** Let all the maps of an injectively fibrant diagram on the
simplices of a simplicial set be weak equivalences, and let the inclusion of one simplex be
anodyne.  Then families of maps to the values of the diagram extend along monomorphisms, with a
given extension at this simplex. -/
theorem exists_extension_of_anodyneExtensions {W : X.Elements ⥤ SSet.{0}} (hW : IsInjectivelyFibrant W)
    (hc : ∀ {w w' : X.Elements} (f : w ⟶ w'), IsWeakEquivalence (W.map f)) {n : ℕ} (a : X _⦋n⦌)
    (ha : SSet.anodyneExtensions (SSet.yonedaEquiv.symm a)) {A L : SSet.{0}} (i : A ⟶ L) [Mono i]
    (z : (W ⋙ coyoneda.obj (op A)).sections) (y : L ⟶ W.obj (X.elementsMk _ a))
    (hy : i ≫ y = z.1 (X.elementsMk _ a)) :
    ∃ v : (W ⋙ coyoneda.obj (op L)).sections, (∀ w, i ≫ v.1 w = z.1 w) ∧
      v.1 (X.elementsMk _ a) = y :=
  exists_section (Functor.whiskerLeft W (coyoneda.map i.op)) (fibration_total_map _ fun j b =>
    hasLiftingProperty_families (rlp_monomorphisms_missing hW hc b _
      ((exists_ne j).imp fun k hk => Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
      (fun h => Finset.notMem_erase j _ (h ▸ Finset.mem_univ j)) i
      (monomorphisms.infer_property i))) a ha z y hy

end Supplements
