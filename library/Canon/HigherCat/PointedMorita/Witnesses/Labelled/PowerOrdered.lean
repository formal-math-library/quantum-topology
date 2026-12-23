import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.HigherCat.LabelledShape
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedMonoidBar

/-!
# The powers of the families of numbers without labels

Without labels the families of natural numbers form the category of operators of the ordered
monoid of natural numbers.  For every number of tensor products the `k`-th power is the nerve
of the ordered elements of `I ↦ ℕ^(⟨k⟩ ∧ cells of I)`, an infinity-category with compatible
tensor products whose underlying monoidal infinity-categories have good relative tensor
products.

## Main definitions and results

* `InfinityCat.LabFam.shapeOrder n k`: the functor `I ↦ ℕ^(⟨k⟩ ∧ cells of I)`.
* `InfinityCat.LabFam.orderedPowerIso`: the power is the nerve of its ordered elements.
* `InfinityCat.LabFam.isDeltaMonoidal_shapeOrder`
* `InfinityCat.LabFam.hasGoodRelativeTensorProducts_shapeOrder`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace LabFam

/-- The families of numbers ordered member by member, with pushforward. -/
def famOrder : FinPtd.{0} ⥤ PartOrd.{0} where
  obj a := PartOrd.of (Fin a.card → ℕ)
  map α := PartOrd.ofHom ⟨SumFam.push α, fun _ _ h => SumFam.push_mono α h⟩
  map_id a := by
    ext x b
    exact congrFun (SumFam.push_some x) b
  map_comp α β := by
    ext x b
    exact congrFun (SumFam.push_bind α β x) b

variable {A : Type} [AddCommMonoid A] [Subsingleton A]

/-- Without labels a morphism of families is determined by its pointed map. -/
instance faithful_index : (index A).Faithful where
  map_injective h := hom_ext h (Subsingleton.elim _ _)

section Thin

variable {J : Type} [Category.{0} J]

/-- Without labels two functors of families with the same objects over the same pointed maps
are equal. -/
theorem thin_functor_ext {F G : J ⥤ LabFam A} (hidx : F ⋙ index A = G ⋙ index A)
    (hobj : ∀ j, F.obj j = G.obj j) : F = G := by
  refine CategoryTheory.Functor.ext hobj fun i j f => (index A).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hidx f

variable (A) in
/-- The functor of families given by members over a diagram of pointed sets, without labels. -/
def thinLift (G : J ⥤ FinPtd.{0}) (v : ∀ j, Fin (G.obj j).card → ℕ)
    (h : ∀ {i j : J} (f : i ⟶ j) b, SumFam.push (G.map f) (v i) b ≤ v j b) : J ⥤ LabFam A where
  obj j := ⟨(G.obj j).card, v j⟩
  map f := ⟨G.map f, h f, 0, fun _ _ => rfl⟩
  map_id j := hom_ext (G.map_id j) (Subsingleton.elim _ _)
  map_comp f g := hom_ext (G.map_comp f g) (Subsingleton.elim _ _)

/-- Every functor of families over a diagram of pointed sets is given by members. -/
theorem exists_eq_thinLift (G : J ⥤ FinPtd.{0}) (F : J ⥤ LabFam A) (hF : F ⋙ index A = G) :
    ∃ (v : ∀ j, Fin (G.obj j).card → ℕ)
      (h : ∀ {i j : J} (f : i ⟶ j) b, SumFam.push (G.map f) (v i) b ≤ v j b),
      F = thinLift A G v h := by
  subst hF
  exact ⟨fun j => (F.obj j).mem, fun {i j} f => (F.map f).push_le,
    thin_functor_ext rfl fun _ => rfl⟩

end Thin

variable (n : ℕ) (k : HigherCat.SegalGamma)

/-- The families of numbers indexed by the pairs of a point of `⟨k⟩` and a cell, ordered. -/
abbrev shapeOrder : (DeltaN.{0} n)ᵒᵖ ⥤ PartOrd.{0} :=
  cutSmash n (FinPtd.ofGamma.{0}.obj k) ⋙ famOrder

/-- The projection of the ordered elements to the base. -/
abbrev shapeOrderProj : nerve (OrderedElements (shapeOrder n k)) ⟶ NDelta.{0} n :=
  nerveMap (OrderedElements.π (shapeOrder n k))

variable (A) in
/-- The pushforwards of an element along the maps of `⟨k⟩`. -/
def orderedPairFunctor : Under (FinPtd.ofGamma.{0}.obj k) × OrderedElements (shapeOrder n k) ⥤
    LabFam A :=
  thinLift A ((Under.forget (FinPtd.ofGamma.{0}.obj k)).prod
      (OrderedElements.π (shapeOrder n k) ⋙ DeltaN.cut.{0} n) ⋙ FinPtd.smash)
    (fun a => SumFam.push (FinPtd.smash.map (X := (FinPtd.ofGamma.{0}.obj k,
      (DeltaN.cut.{0} n).obj a.2.base)) (Y := (a.1.right, (DeltaN.cut.{0} n).obj a.2.base))
      (CategoryTheory.Prod.mkHom a.1.hom (𝟙 _))) a.2.val)
    (fun {a b} f c => by
      change SumFam.push (FinPtd.smash.map
        (CategoryTheory.Prod.mkHom f.1.right ((DeltaN.cut.{0} n).map f.2.1))) _ c ≤ _
      refine le_trans (le_of_eq ?_) (SumFam.push_mono _ f.2.2 c)
      refine (congrFun (SumFam.push_bind _ _ _) c).symm.trans
        (Eq.trans ?_ (congrFun (SumFam.push_bind _ _ _) c))
      refine congrArg (fun α => SumFam.push α a.2.val c) ?_
      change FinPtd.smash.map (CategoryTheory.Prod.mkHom a.1.hom (𝟙 _)) ≫
          FinPtd.smash.map (CategoryTheory.Prod.mkHom f.1.right ((DeltaN.cut.{0} n).map f.2.1)) =
        FinPtd.smash.map (CategoryTheory.Prod.mkHom (𝟙 _) ((DeltaN.cut.{0} n).map f.2.1)) ≫
          FinPtd.smash.map (CategoryTheory.Prod.mkHom b.1.hom (𝟙 _))
      rw [← FinPtd.smash.map_comp, ← FinPtd.smash.map_comp]
      exact congrArg FinPtd.smash.map (Prod.ext ((Under.w f.1).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)))

variable (A) in
/-- The pushforwards, as a map of two variables. -/
def orderedPairing : gammaUnder.{0}.obj (op k) ⊗ nerve (OrderedElements (shapeOrder n k)) ⟶
    nerve (LabFam A) :=
  nerveProd _ _ ≫ nerveMap (orderedPairFunctor A n k)

/-- The pushforwards lie over the base of the power. -/
theorem orderedPairing_comp : orderedPairing A n k ≫ proj A =
    gammaUnder.{0}.obj (op k) ◁ shapeOrderProj n k ≫ gammaBase.{0} n k := by
  ext Δ σ
  rfl

/-- The pushforwards are related by morphisms onto pushforwards. -/
theorem isCoCartesianEdge_orderedPairing (z : (nerve (OrderedElements (shapeOrder n k))) _⦋0⦌)
    (e : (gammaUnder.{0}.obj (op k)) _⦋1⦌) :
    IsCoCartesianEdge (proj A) ((lift (𝟙 (gammaUnder.{0}.obj (op k))) (SSet.const z) ≫
      orderedPairing A n k).app _ e) := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective z
  obtain ⟨a, b, u, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (lift (𝟙 (gammaUnder.{0}.obj (op k))) (SSet.const (ComposableArrows.mk₀ x)) ≫
      orderedPairing A n k).app (op ⦋1⦌) (ComposableArrows.mk₁ u) =
      ComposableArrows.mk₁ ((orderedPairFunctor A n k).map
        (CategoryTheory.Prod.mkHom u (𝟙 x))) := by
    refine (congrArg ((nerveMap (orderedPairFunctor A n k)).app (op ⦋1⦌)) ?_).trans
      (nerveMap_app_mk₁ _ _)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine h.symm ▸ isCoCartesianEdge_mk₁ _ (fun c => ?_) rfl
  change SumFam.push (FinPtd.smash.map
    (CategoryTheory.Prod.mkHom u.right ((DeltaN.cut.{0} n).map (𝟙 x.base)))) _ c = _
  refine (congrFun (SumFam.push_bind _ _ _) c).symm.trans ?_
  refine congrArg (fun α => SumFam.push α x.val c) ?_
  refine (FinPtd.smash.map_comp _ _).symm.trans (congrArg FinPtd.smash.map ?_)
  exact Prod.ext (Under.w u) ((Category.id_comp _).trans ((DeltaN.cut.{0} n).map_id _))

/-- The sections of pushforwards are simplices of the power. -/
theorem range_lift_orderedPairing_le :
    Subcomplex.range (lift (MonoidalClosed.curry (orderedPairing A n k)) (shapeOrderProj n k)) ≤
      deltaPower (proj A) n k := by
  rintro Δ _ ⟨z, rfl⟩
  refine ⟨?_, ?_⟩
  · have e : MonoidalClosed.curry (orderedPairing A n k) ≫
        (ihom (gammaUnder.{0}.obj (op k))).map (proj A) =
        shapeOrderProj n k ≫ MonoidalClosed.curry (gammaBase.{0} n k) := by
      rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
        orderedPairing_comp]
    exact congrArg (fun φ : nerve (OrderedElements (shapeOrder n k)) ⟶ _ => φ.app Δ z) e
  · have hg : Subcomplex.range (MonoidalClosed.curry (orderedPairing A n k)) ≤
        fullSubcomplex ((ihom (gammaUnder.{0}.obj (op k))).obj (nerve (LabFam A)))
          {x | ∀ e : (gammaUnder.{0}.obj (op k)) _⦋1⦌,
            IsCoCartesianEdge (proj A) (((homVertexEquiv _ _).symm x).app _ e)} :=
      range_le_fullSubcomplex _ fun y e => by
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
        exact isCoCartesianEdge_orderedPairing n k y e
    exact hg Δ ⟨z, rfl⟩

variable (A) in
/-- The map from the ordered elements to the power: an element goes to the section of its
pushforwards. -/
noncomputable def orderedToPower : nerve (OrderedElements (shapeOrder n k)) ⟶
    (deltaPower (proj A) n k : SSet.{0}) :=
  Subcomplex.lift (lift (MonoidalClosed.curry (orderedPairing A n k)) (shapeOrderProj n k))
    (range_lift_orderedPairing_le n k)

/-- The map to the power lies over the base. -/
theorem orderedToPower_proj :
    orderedToPower A n k ≫ deltaPower.proj (proj A) n k = shapeOrderProj n k := by
  rw [orderedToPower, deltaPower.proj, Subcomplex.lift_ι_assoc, lift_snd]

/-- The first component of the map to the power. -/
theorem orderedToPower_ι_fst :
    orderedToPower A n k ≫ (deltaPower (proj A) n k).ι ≫ fst _ _ =
      MonoidalClosed.curry (orderedPairing A n k) := by
  rw [orderedToPower, Subcomplex.lift_ι_assoc, lift_fst]

/-- At the identity of `⟨k⟩` the member of an element is the element. -/
theorem orderedPairFunctor_init_mem (x : OrderedElements (shapeOrder n k)) :
    ((orderedPairFunctor A n k).obj (PropFam.underInit k, x)).mem = x.val :=
  (congrArg (fun α => SumFam.push α x.val) (FinPtd.smash.map_id _)).trans (SumFam.push_some _)

/-- Every simplex of the power is the image of a chain of ordered elements. -/
theorem exists_eq_orderedToPower {J : Type} [Category.{0} J]
    (g : nerve J ⟶ (deltaPower (proj A) n k : SSet.{0})) :
    ∃ G : J ⥤ OrderedElements (shapeOrder n k), nerveMap G ≫ orderedToPower A n k = g := by
  let g₁ := g ≫ (deltaPower (proj A) n k).ι ≫ fst _ _
  have hg₁ : MonoidalClosed.uncurry g₁ ≫ proj A =
      gammaUnder.{0}.obj (op k) ◁ (g ≫ deltaPower.proj (proj A) n k) ≫ gammaBase.{0} n k := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
      deltaPower_ι_fst_comp, ← Category.assoc, ← Category.assoc,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, deltaPower.proj]
    rfl
  let i₀ : (gammaUnder.{0}.obj (op k)) _⦋0⦌ := nerveEquiv.symm (PropFam.underInit k)
  let t := functorOfNerveMap (g ≫ deltaPower.proj (proj A) n k)
  let e := lift (SSet.const i₀) (𝟙 (nerve J)) ≫ MonoidalClosed.uncurry g₁
  obtain ⟨v, hv, hF⟩ := exists_eq_thinLift (t ⋙ cutSmash n (FinPtd.ofGamma.{0}.obj k))
      (functorOfNerveMap e) (by
    apply eq_of_nerveMap_eq
    rw [nerveMap_comp', nerveMap_comp', nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap]
    refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hg₁).trans ?_)
    rw [lift_whiskerLeft_assoc, Category.id_comp]
    ext Δ σ
    rfl)
  let G : J ⥤ OrderedElements (shapeOrder n k) :=
    OrderedElements.lift _ t v fun f b => hv f b
  refine ⟨G, ?_⟩
  rw [← cancel_mono (deltaPower (proj A) n k).ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, orderedToPower_ι_fst, Category.assoc,
      ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff]
    refine tensor_hom_ext_of_isCoCartesianEdge (fun a _ _ => Subsingleton.elim a 0)
      (PropFam.underInitHom k) (fun u => PropFam.underInitHom_comp k u) ?_ (fun z a => ?_)
      (fun z a => ?_) ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (orderedPairing_comp n k)).trans (Eq.trans ?_ hg₁.symm))
      exact (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans
        (congrArg (fun φ => gammaUnder.{0}.obj (op k) ◁ φ ≫ gammaBase.{0} n k)
          ((nerveMap_comp' G (OrderedElements.π _)).symm.trans (nerveMap_functorOfNerveMap _)))
    · have h : lift (𝟙 (gammaUnder.{0}.obj (op k))) (SSet.const z) ≫
          gammaUnder.{0}.obj (op k) ◁ nerveMap G ≫ orderedPairing A n k =
          lift (𝟙 _) (SSet.const ((nerveMap G).app _ z)) ≫ orderedPairing A n k := by
        rw [lift_whiskerLeft_assoc, const_comp]
      exact h.symm ▸ isCoCartesianEdge_orderedPairing n k _ _
    · exact Eq.mp (congrArg (fun φ : gammaUnder.{0}.obj (op k) ⟶ nerve (LabFam A) =>
          IsCoCartesianEdge (proj A) (φ.app (op ⦋1⦌) _))
          (homVertexEquiv_symm_app_eq_lift_comp_uncurry g₁ z))
        ((vertex_mem_fullSubcomplex_iff _).1 (g.app _ z).2.2
          (ComposableArrows.mk₁ (PropFam.underInitHom k a)))
    · refine Eq.trans ?_ ((congrArg nerveMap hF).symm.trans (nerveMap_functorOfNerveMap e))
      have h : G ⋙ CategoryTheory.Prod.sectR (PropFam.underInit k) _ ⋙ orderedPairFunctor A n k =
          thinLift A (t ⋙ cutSmash n (FinPtd.ofGamma.{0}.obj k)) v hv :=
        thin_functor_ext rfl fun j => congrArg (LabFam.mk (A := A) _)
          (orderedPairFunctor_init_mem (A := A) n k (G.obj j))
      rw [← h]
      ext Δ σ
      rfl
  · rw [Category.assoc, Category.assoc]
    exact (congrArg (nerveMap G ≫ ·) (orderedToPower_proj n k)).trans
      ((nerveMap_comp' G _).symm.trans (nerveMap_functorOfNerveMap _))

/-- The map to the power is injective on chains. -/
theorem orderedToPower_injective {J : Type} [Category.{0} J]
    {G G' : J ⥤ OrderedElements (shapeOrder n k)}
    (h : nerveMap G ≫ orderedToPower A n k = nerveMap G' ≫ orderedToPower A n k) : G = G' := by
  have hπ : G ⋙ OrderedElements.π _ = G' ⋙ OrderedElements.π _ := by
    apply eq_of_nerveMap_eq
    have := congrArg (· ≫ deltaPower.proj (proj A) n k) h
    simp only [Category.assoc, orderedToPower_proj] at this
    exact (nerveMap_comp' G _).trans (this.trans (nerveMap_comp' G' _).symm)
  refine OrderedElements.functor_ext _ hπ fun j => ?_
  let i₀ : (gammaUnder.{0}.obj (op k)) _⦋0⦌ := nerveEquiv.symm (PropFam.underInit k)
  have h' := congrArg (fun φ => lift (SSet.const i₀) (𝟙 (nerve J)) ≫
    MonoidalClosed.uncurry (φ ≫ (deltaPower (proj A) n k).ι ≫ fst _ _)) h
  simp only [Category.assoc, orderedToPower_ι_fst, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, lift_whiskerLeft_assoc, Category.id_comp] at h'
  have h'' := congrArg (fun φ : nerve J ⟶ nerve (LabFam A) =>
    (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ j) : ComposableArrows (LabFam A) 0).obj 0) h'
  change (orderedPairFunctor A n k).obj (_, G.obj j) =
    (orderedPairFunctor A n k).obj (_, G'.obj j) at h''
  have hb : (G.obj j).base = (G'.obj j).base := Functor.congr_obj hπ j
  generalize G.obj j = x at h'' hb ⊢
  generalize G'.obj j = y at h'' hb ⊢
  obtain ⟨b, x⟩ := x
  obtain ⟨b', y⟩ := y
  change b = b' at hb
  subst hb
  refine congrArg (OrderedElements.mk b) ?_
  exact (orderedPairFunctor_init_mem (A := A) n k ⟨b, x⟩).symm.trans
    ((eq_of_heq (LabFam.mk.inj h'').2).trans (orderedPairFunctor_init_mem (A := A) n k ⟨b, y⟩))

/-- Without labels the power is the nerve of the ordered elements. -/
theorem isIso_orderedToPower : IsIso (orderedToPower A n k) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ d => ?_
  rw [isIso_iff_bijective]
  let e := stdSimplex.isoNerve.{0} d
  have key : ∀ σ : (nerve (OrderedElements (shapeOrder n k))) _⦋d⦌,
      SSet.yonedaEquiv.symm σ ≫ orderedToPower A n k =
        SSet.yonedaEquiv.symm ((orderedToPower A n k).app (op ⦋d⦌) σ) := fun σ =>
    SSet.yonedaEquiv_symm_comp σ _
  constructor
  · intro σ τ h
    have h' := (key σ).trans ((congrArg SSet.yonedaEquiv.symm h).trans (key τ).symm)
    have hG := orderedToPower_injective (A := A) n k
      (G := functorOfNerveMap (e.inv ≫ SSet.yonedaEquiv.symm σ))
      (G' := functorOfNerveMap (e.inv ≫ SSet.yonedaEquiv.symm τ))
      (by rw [nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap, Category.assoc,
        Category.assoc, h'])
    have := congrArg nerveMap hG
    rw [nerveMap_functorOfNerveMap, nerveMap_functorOfNerveMap, cancel_epi] at this
    exact SSet.yonedaEquiv.symm.injective this
  · intro z
    obtain ⟨G, hG⟩ := exists_eq_orderedToPower n k (e.inv ≫ SSet.yonedaEquiv.symm z)
    refine ⟨SSet.yonedaEquiv (e.hom ≫ nerveMap G), ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hG, e.hom_inv_id_assoc, Equiv.apply_symm_apply]

variable (A) in
/-- The iso of the power with the nerve of the ordered elements. -/
noncomputable def orderedPowerIso :
    nerve (OrderedElements (shapeOrder n k)) ≅ (deltaPower (proj A) n k : SSet.{0}) :=
  haveI := isIso_orderedToPower (A := A) n k
  asIso (orderedToPower A n k)

/-! ### The tensor products -/

/-- The smash product with `⟨k⟩` acts on the cells. -/
theorem cutSmash_map_finProdFinEquiv {J J' : (DeltaN.{0} n)ᵒᵖ} (f : J ⟶ J')
    (p : Fin (FinPtd.ofGamma.{0}.obj k).card) (i : Fin ((DeltaN.cut.{0} n).obj J).card) :
    (cutSmash n (FinPtd.ofGamma.{0}.obj k)).map f (finProdFinEquiv (p, i)) =
      ((DeltaN.cut.{0} n).map f i).map fun y => finProdFinEquiv (p, y) := by
  change ((some (finProdFinEquiv.symm (finProdFinEquiv (p, i))).1).bind fun z =>
    ((DeltaN.cut.{0} n).map f (finProdFinEquiv.symm (finProdFinEquiv (p, i))).2).map
      fun y => finProdFinEquiv (z, y)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The inert morphism of a cell picks out the members at that cell. -/
theorem shapeOrder_map_cellHom (I : Fin n → SimplexCategory) (c : DeltaN.Cell I)
    (x : Fin (shapeCard n k I) → ℕ) (p : Fin (FinPtd.ofGamma.{0}.obj k).card)
    (j : Fin ((DeltaN.cut.{0} n).obj (op (DeltaN.corolla.{0} n))).card) :
    SumFam.push ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map (DeltaN.cellHom.{0} I c).op) x
        (finProdFinEquiv (p, j)) =
      x (finProdFinEquiv (p, DeltaN.cellEquiv I c)) := by
  change ∑ a, (if _ = some _ then x a else 0) = _
  refine (Finset.sum_eq_single (finProdFinEquiv (p, DeltaN.cellEquiv I c)) (fun l _ hl => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans (if_pos ?_)
  · refine if_neg fun h => hl ?_
    obtain ⟨⟨q, i⟩, rfl⟩ := finProdFinEquiv.surjective l
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 ((cutSmash_map_finProdFinEquiv n k
      (DeltaN.cellHom.{0} I c).op q i).symm.trans h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ finProdFinEquiv.injective hy'
    exact congrArg (fun i => finProdFinEquiv (q, i))
      ((DeltaN.cut_map_cellHom_eq_some_iff I c i y).1 hy)
  · refine (cutSmash_map_finProdFinEquiv n k (DeltaN.cellHom.{0} I c).op p
      (DeltaN.cellEquiv I c)).trans ?_
    exact congrArg (Option.map _) ((DeltaN.cut_map_cellHom_eq_some_iff I c _ j).2 rfl)

/-- A family indexed by the pairs is determined by its members at the cells. -/
theorem shapeOrder_ext (I : Fin n → SimplexCategory) {x y : Fin (shapeCard n k I) → ℕ}
    (h : ∀ c : DeltaN.Cell I,
      SumFam.push ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map (DeltaN.cellHom.{0} I c).op) x =
        SumFam.push ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map (DeltaN.cellHom.{0} I c).op) y) :
    x = y := funext fun l => by
  obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective l
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv I).surjective i
  let j : Fin ((DeltaN.cut.{0} n).obj (op (DeltaN.corolla.{0} n))).card :=
    DeltaN.cellEquiv _ fun _ => (0 : Fin 1)
  exact (shapeOrder_map_cellHom n k I c x p j).symm.trans
    ((congrFun (h c) _).trans (shapeOrder_map_cellHom n k I c y p j))

/-- The ordered elements form an infinity-category with `n` compatible tensor products. -/
theorem isDeltaMonoidal_shapeOrder : IsDeltaMonoidal n (shapeOrderProj n k) := by
  refine ⟨OrderedElements.isCoCartesianFibration_nerveMap_π _, fun I => ?_⟩
  let j : Fin ((DeltaN.cut.{0} n).obj (op (DeltaN.corolla.{0} n))).card :=
    DeltaN.cellEquiv _ fun _ => (0 : Fin 1)
  have hj : ∀ j', j' = j := fun j' => Fin.ext (by
    have h1 := j'.2
    have h2 := j.2
    have h3 : ((DeltaN.cut.{0} n).obj (op (DeltaN.corolla.{0} n))).card = 1 :=
      DeltaN.numCells_corolla.{0} n
    omega)
  have hiso := OrderedElements.isIso_pi_lift_pushMap (shapeOrder n k)
    (fun c : DeltaN.Cell I => (DeltaN.cellHom.{0} I c).op)
    (fun a a' h l => by
      obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective l
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv I).surjective i
      exact (shapeOrder_map_cellHom n k I c a p j).symm.le.trans
        ((h c _).trans (shapeOrder_map_cellHom n k I c a' p j).le))
    (fun y => ⟨fun l : Fin (shapeCard n k I) =>
        y ((DeltaN.cellEquiv I).symm (finProdFinEquiv.symm l).2)
          (finProdFinEquiv ((finProdFinEquiv.symm l).1, j)), fun c => funext fun l => by
      obtain ⟨⟨p, j'⟩, rfl⟩ := finProdFinEquiv.surjective l
      rw [hj j']
      refine (shapeOrder_map_cellHom n k I c _ p j).trans ?_
      change y ((DeltaN.cellEquiv I).symm
          (finProdFinEquiv.symm (finProdFinEquiv (p, DeltaN.cellEquiv I c))).2)
        (finProdFinEquiv
          ((finProdFinEquiv.symm (finProdFinEquiv (p, DeltaN.cellEquiv I c))).1, j)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩)
  exact ⟨fun c => OrderedElements.pushMap (shapeOrder n k) (DeltaN.cellHom I c).op,
    fun c => OrderedElements.isAssociatedFunctor_pushMap (shapeOrder n k) _,
    @isEquivalence_of_isIso _ _ _ hiso (@quasicategory_fibre _ _ _
      (OrderedElements.isCoCartesianFibration_nerveMap_π (shapeOrder n k)).1 _)⟩

/-- The monoidal infinity-categories underlying the ordered elements have good relative tensor
products: their underlying infinity-categories are nerves of partial orders. -/
theorem hasGoodRelativeTensorProducts_shapeOrder (i : Fin n) (D : SSet.{0})
    (r : D ⟶ NDelta.{0} 1) (hr : IsUnderlyingMonoidal (shapeOrderProj n k) i r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, sq⟩ := id hr
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective ((NDelta.incl.{0} i).app _ (NDelta.corolla.{0} 1))
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq hb.symm
  have : Quiver.IsThin (OrderedElements.Fibre (shapeOrder n k) b) := fun _ _ => inferInstance
  exact hasGoodRelativeTensorProducts_of_iso_nerve_thin
    (fun x y φ => OrderedElements.Fibre.ext (le_antisymm φ.hom.down φ.inv.down)) r
    (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr)
    (e ≪≫ (OrderedElements.fibreIso (shapeOrder n k) b).symm)

end LabFam

end InfinityCat
