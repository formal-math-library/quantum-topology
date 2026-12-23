import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.ComparisonTheorems.EquivalentOver.RelativeFibre
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# The Cartesian structure of the category of types

Finite families of types form a symmetric monoidal ∞-category over `N(Fin∗)`, with the product of
types as tensor product. The functor that sends a family to its product is a Cartesian structure.

See more: Lurie, *Higher algebra*, Section 2.4.1.

## Main result

* `ComplementaryLemmas.CartesianTypes.isCartesianStructure`: the product of types is a Cartesian structure.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.CartesianTypes

section Nerve

variable (D : Type (u + 1)) [Category.{u} D]

/-- The nerve of a large category is the nerve of the same category with its sets of morphisms
moved to the universe of the objects. -/
def nerveSmall : nerve D ≅ nerve (AsSmall.{u + 1} D) where
  hom := { app := fun _ => ↾fun s => s ⋙ AsSmall.up }
  inv := { app := fun _ => ↾fun s => s ⋙ AsSmall.down }

/-- The functor from the homotopy category of the nerve of `D` to `D`. -/
def hoNerve : hoFunctor.obj (nerve D) ⥤ D :=
  (hoFunctor.map (nerveSmall D).hom).toFunctor ⋙ hoNerveTo (AsSmall.{u + 1} D) ⋙ AsSmall.down

instance : (hoNerve D).IsEquivalence := by
  have h1 : (hoFunctor.map (nerveSmall D).hom).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso (nerveSmall D))).isEquivalence_functor
  have h3 : (AsSmall.down : AsSmall.{u + 1} D ⥤ D).IsEquivalence :=
    AsSmall.equiv.symm.isEquivalence_functor
  unfold hoNerve
  infer_instance

variable {D}

theorem hoNerve_map {a b : (nerve D) _⦋0⦌} (e : Edge a b) :
    (hoNerve D).map (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  let U : D ⥤ AsSmall.{u + 1} D := AsSmall.up
  refine (congrArg AsSmall.down.map (Truncated.HomotopyCategory.descOfTruncation_map_homMk
    (𝟙 ((truncation 2).obj (nerve (AsSmall.{u + 1} D))))
    (((nerve.edgeMk f).map (nerveSmall D).hom).toTruncated))).trans
    (Eq.trans ?_ (nerve.homEquiv_edgeMk f).symm)
  change AsSmall.down.map (𝟙 (U.obj x) ≫ U.map f ≫ 𝟙 (U.obj y)) = f
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- The edge of an isomorphism is an equivalence. -/
theorem isEquivalenceEdge_mk₁ {x y : D} (f : x ⟶ y) [IsIso f] :
    IsEquivalenceEdge (X := nerve D) (ComposableArrows.mk₁ f) := by
  refine (isIso_iff_of_reflects_iso _ (hoNerve D)).1 ?_
  rw [hoNerve_map]
  change IsIso (𝟙 x ≫ f ≫ 𝟙 y)
  infer_instance

theorem isProductCone_of_isLimit {ι : Type} {F : Discrete ι ⥤ hoFunctor.obj (nerve D)} (c : Cone F)
    (hc : IsLimit c) : IsProductCone c := by
  refine CommMonSanity.NerveSegal.isProductCone_of_comp_iso (nerveSmall D).hom (𝟭 _) c ?_
  have h1 : (hoFunctor.map (nerveSmall D).hom).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso (nerveSmall D))).isEquivalence_functor
  exact CommMonSanity.NerveSegal.isProductCone_nerve (AsSmall.{u + 1} D) _
    (isLimitOfPreserves (hoFunctor.map (nerveSmall D).hom).toFunctor hc)

theorem isProductCone_fan {ι : Type} {a : (nerve D) _⦋0⦌} {b : ι → (nerve D) _⦋0⦌}
    (e : ∀ i, Edge a (b i))
    (h : IsLimit (Fan.mk (nerveEquiv a) fun i => nerve.homEquiv (e i))) :
    IsProductCone (X := nerve D) (Fan.mk (f := fun i => hoObj (b i)) (hoObj a) fun i =>
      Truncated.HomotopyCategory.homMk (e i).toTruncated) := by
  refine isProductCone_of_isLimit _ (isLimitOfReflects (hoNerve D) ?_)
  refine (isLimitMapConeFanMkEquiv (hoNerve D) _ _).symm ?_
  exact h.ofIsoLimit (Fan.ext (Iso.refl _) fun i =>
    ((Category.id_comp _).trans (hoNerve_map (e i))).symm)

end Nerve

open InfinityCat

/-- The functor that sends a finite family of types to its product. -/
def piFunctor : TypeProd ⥤ Type where
  obj X := ∀ i, X.mem i
  map f := ↾fun x j => f.map j fun i _ => x i

/-- The nerve of finite families of types, over `N(Fin∗)`. -/
def proj : nerve TypeProd ⟶ finPointedNerve.{1} := TypeProd.proj ≫ nfinIso.hom

theorem isSymmetricMonoidal_proj : IsSymmetricMonoidalInfinityCategory proj :=
  Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff.1 inferInstance

theorem isCocartesianEdge_iff {X Y : TypeProd} (f : X ⟶ Y) :
    IsCocartesianEdge proj (ComposableArrows.mk₁ f) ↔ ∀ j, Function.Bijective (f.map j) := by
  have w : (Iso.refl (nerve TypeProd)).hom ≫ proj = TypeProd.proj ≫ nfinIso.hom :=
    Category.id_comp _
  rw [← TypeProd.isCoCartesianEdge_mk₁_iff]
  exact ⟨fun h => isCoCartesianEdge_of_iso (Iso.refl _) nfinIso w h,
    fun h => isCocartesianEdge_of_iso (Iso.refl _) nfinIso w h⟩

/-- A family of maps out of a type that is a bijection to the product is a product. -/
def isLimitFan {ι : Type} {T : Type} {Y : ι → Type} (g : ∀ i, T ⟶ Y i)
    (h : Function.Bijective fun (t : T) i => g i t) : IsLimit (Fan.mk T g) :=
  Fan.IsLimit.mk _ (fun s => ↾fun t => (Equiv.ofBijective _ h).symm fun i => s.proj i t)
    (fun s i => by
      ext t
      exact congrFun ((Equiv.ofBijective _ h).apply_symm_apply fun i => s.proj i t) i)
    (fun s m hm => by
      ext t
      refine ((Equiv.ofBijective _ h).eq_symm_apply).2 (funext fun i => ?_)
      exact ConcreteCategory.congr_hom (hm i) t)

theorem index_eq {m n : ℕ} {M : Fin m → Type} {N : Fin n → Type}
    (α : FinPointed.of m ⟶ FinPointed.of n) (f : (⟨m, M⟩ : TypeProd) ⟶ ⟨n, N⟩)
    (h : proj.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = finStarEdge α) (i : Fin m) :
    f.index i = α.hom.toFun (some i) := by
  have h' := congrArg (nfinIso.{1}.inv.app _) h
  have h'' : TypeProd.proj.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (FinPtd.ofFinPointed.map α) :=
    h'.trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact congrFun (TypeProd.index_eq_of_proj_app_mk₁ f (FinPtd.ofFinPointed.map α) h'') i

/-- The functor that sends a finite family of types to its product, on nerves. -/
def product : nerve TypeProd ⟶ nerve Type := nerveMap piFunctor

theorem exists_eq_of_card {n : ℕ} {X : TypeProd} (h : X.card = n) :
    ∃ M : Fin n → Type, X = ⟨n, M⟩ := by
  obtain ⟨m, M⟩ := X
  obtain rfl : m = n := h
  exact ⟨M, rfl⟩

theorem isLaxCartesianStructure : IsLaxCartesianStructure proj product := by
  refine ⟨isSymmetricMonoidal_proj.2, inferInstance, fun n x c e hx he => ?_⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  choose Y hY using fun i => nerveEquiv.symm.surjective (c i)
  obtain rfl : (fun i => nerveEquiv.symm (Y i)) = c := funext hY
  choose f hf using fun i => nerve.edgeMk_surjective (e i)
  obtain rfl : (fun i => nerve.edgeMk (f i)) = e := funext hf
  obtain ⟨M, rfl⟩ := exists_eq_of_card (n := n) (X := X)
    (congrArg (fun z : finPointedNerve.{1} _⦋0⦌ => (z.down.obj 0 : ℕ)) hx)
  choose N hN using fun i => exists_eq_of_card (n := 1) (X := Y i)
    (congrArg (fun z : finPointedNerve.{1} _⦋1⦌ => (z.down.obj 1 : ℕ)) (he i).1)
  obtain rfl : Y = fun i => ⟨1, N i⟩ := funext hN
  have hidx : ∀ i k, (f i).index k = some (0 : Fin 1) ↔ k = i := fun i k => by
    rw [index_eq (FinPointed.proj n i) (f i) (he i).1 k]
    change (if k = i then some (0 : Fin 1) else none) = some 0 ↔ k = i
    simp
  have hbij : ∀ i, Function.Bijective ((f i).map (0 : Fin 1)) := fun i =>
    (isCocartesianEdge_iff (f i)).1 (he i).2 0
  refine isProductCone_fan (fun i => (nerve.edgeMk (f i)).map product) ?_
  refine isLimitFan _ ?_
  have hg : ∀ i, nerve.homEquiv ((nerve.edgeMk (f i)).map product) = piFunctor.map (f i) :=
    fun i => nerve.homEquiv_edgeMk_map_nerveMap (f i) piFunctor
  have key : Function.Bijective fun (t : ∀ i, M i) i (j : Fin 1) => (f i).map j fun k _ => t k := by
    refine ⟨fun t t' h => funext fun i => ?_, fun y => ?_⟩
    · exact congrFun (congrFun ((hbij i).1 (congrFun (congrFun h i) 0)) i) ((hidx i i).2 rfl)
    · choose w hw using fun i => (hbij i).2 (y i 0)
      refine ⟨fun i => w i i ((hidx i i).2 rfl), funext fun i => funext fun (j : Fin 1) => ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine Eq.trans (congrArg _ (funext fun k => funext fun hk => ?_)) (hw i)
      obtain rfl := (hidx i k).1 hk
      rfl
  exact (congrArg Function.Bijective (funext fun t => funext fun i =>
    ConcreteCategory.congr_hom (hg i) t)).mpr key

theorem isEquivalenceEdge_product {n : ℕ} (α : FinPointed.of n ⟶ FinPointed.of 1)
    (hα : FinPointed.IsActive α) (e : (nerve TypeProd) _⦋1⦌)
    (he : proj.app (op ⦋1⦌) e = finStarEdge α) (hc : IsCocartesianEdge proj e) :
    IsEquivalenceEdge (product.app (op ⦋1⦌) e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨M, rfl⟩ := exists_eq_of_card (n := n) (X := X)
    (congrArg (fun z : finPointedNerve.{1} _⦋1⦌ => (z.down.obj 0 : ℕ)) he)
  obtain ⟨N, rfl⟩ := exists_eq_of_card (n := 1) (X := Y)
    (congrArg (fun z : finPointedNerve.{1} _⦋1⦌ => (z.down.obj 1 : ℕ)) he)
  have hidx : ∀ k, f.index k = some (0 : Fin 1) := fun k => by
    rw [index_eq α f he k]
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h => Option.some_ne_none k (hα _ h)
    rw [hj]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  have hbij := (isCocartesianEdge_iff f).1 hc (0 : Fin 1)
  have : IsIso (piFunctor.map f) := by
    refine (isIso_iff_bijective _).2 ⟨fun t t' h => funext fun k => ?_, fun y => ?_⟩
    · exact congrFun (congrFun (hbij.1 (congrFun h 0)) k) (hidx k)
    · obtain ⟨w, hw⟩ := hbij.2 (y (0 : Fin 1))
      refine ⟨fun k => w k (hidx k), funext fun (j : Fin 1) => ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hw
  exact (nerveMap_app_mk₁ piFunctor f) ▸ isEquivalenceEdge_mk₁ (piFunctor.map f)

/-- The fibre over `⟨1⟩` as a pullback and as a subcomplex. -/
def underlyingIso' : underlyingCategory proj ≅ (underlying TypeProd.proj : SSet.{1}) where
  hom := Subcomplex.lift (underlyingι proj) (range_le_fibre _ _ _ (by
    rw [← cancel_mono nfinIso.{1}.hom, Category.assoc]
    refine pullback.condition.trans ?_
    rw [comp_const, const_comp, nfinIso_hom_pt]))
  inv := pullback.lift (underlying TypeProd.proj).ι (stdSimplex.isTerminalObj₀.from _) (by
    rw [proj, ← Category.assoc]
    erw [fibre_ι_comp]
    rw [comp_const, const_comp, nfinIso_hom_pt])
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := by
    rw [← cancel_mono (underlying TypeProd.proj).ι, Category.assoc, Subcomplex.lift_ι,
      pullback.lift_fst, Category.id_comp]

/-- The product of a family with one member is this member. -/
def singlePiIso : 𝟭 Type ≅ TypeProd.single ⋙ piFunctor :=
  NatIso.ofComponents fun A => (Equiv.funUnique (Fin 1) A).symm.toIso

/-- The product functor identifies the fibre over `⟨1⟩` with the category of types. -/
theorem isCategoricalEquivalence_product :
    IsCategoricalEquivalence (underlyingι proj ≫ product) := by
  have : (TypeProd.single ⋙ piFunctor).IsEquivalence := Functor.isEquivalence_of_iso singlePiIso
  have h : underlyingι proj = underlyingIso'.hom ≫ TypeProd.underlyingIso.inv ≫
      nerveMap TypeProd.single := by
    rw [← TypeProd.underlyingIso_hom_ι, Iso.inv_hom_id_assoc]
    rfl
  have h' : underlyingι proj ≫ product = underlyingIso'.hom ≫ TypeProd.underlyingIso.inv ≫
      nerveMap (TypeProd.single ⋙ piFunctor).asEquivalence.functor := by
    rw [h, Category.assoc, Category.assoc]
    rfl
  have : Quasicategory (underlyingCategory proj) := quasicategory_of_iso
    (TypeProd.underlyingIso ≪≫ underlyingIso'.symm)
  rw [isCategoricalEquivalence_iff_isEquivalence, h']
  have : Quasicategory (underlying TypeProd.proj : SSet.{1}) :=
    quasicategory_of_iso TypeProd.underlyingIso
  exact (isEquivalence_of_isIso _).comp ((isEquivalence_of_isIso _).comp
    (CoherentNerve.isEquivalence_nerveMap (TypeProd.single ⋙ piFunctor).asEquivalence))

theorem isCartesianStructure : IsCartesianStructure proj product :=
  ⟨⟨isLaxCartesianStructure, isSymmetricMonoidal_proj, fun _ => isEquivalenceEdge_product⟩,
    isCategoricalEquivalence_product⟩

end ComplementaryLemmas.CartesianTypes
