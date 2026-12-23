import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus

/-!
# Maps over the base into equivalent simplicial sets

For a map `t : O ⟶ N((Δⁿ)ᵒᵖ)` and `p : C ⟶ N((Δⁿ)ᵒᵖ)` the maps `O ⟶ C` over the base form the
fibre over `t` of composition with `p`. A map over the base acts on these fibres, a categorical
equivalence of inner fibrations by a categorical equivalence, and a family of maps over the base
which is bijective over each simplex of the base by a bijection.

## Main results

* `HigherCat.Bridge.isCategoricalEquivalence_overHomMap`
* `HigherCat.Bridge.bijective_overHomMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n : ℕ} {C C' C'' O : SSet.{u}} (t : O ⟶ NDelta.{u} n)

/-- The maps over the base from `O` to `C`. -/
noncomputable abbrev overHom (p : C ⟶ NDelta.{u} n) : ((ihom O).obj C).Subcomplex :=
  fibre ((ihom O).map p) (homVertexEquiv O _ t)

/-- A simplex is one of maps over the base if the map it stands for is over the base. -/
theorem mem_overHom_iff (p : C ⟶ NDelta.{u} n) {m : SimplexCategoryᵒᵖ}
    (x : ((ihom O).obj C).obj m) :
    x ∈ (overHom t p).obj m ↔
      MonoidalClosed.uncurry (yonedaEquiv.symm x) ≫ p = fst _ _ ≫ t := by
  have e : (SSet.const (homVertexEquiv O _ t) : SSet.stdSimplex.{u}.obj m.unop ⟶ _) =
      MonoidalClosed.curry (fst O (SSet.stdSimplex.{u}.obj m.unop) ≫ t) := by
    refine SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z => ?_
    apply Functor.functorHom_ext
    intro Y g
    rfl
  have key : MonoidalClosed.uncurry (yonedaEquiv.symm x) ≫ p = fst _ _ ≫ t ↔
      yonedaEquiv.symm x ≫ (ihom O).map p = SSet.const (homVertexEquiv O _ t) := by
    rw [e, ← MonoidalClosed.uncurry_natural_right]
    exact ⟨fun h => (MonoidalClosed.curry_uncurry _).symm.trans (congrArg MonoidalClosed.curry h),
      fun h => (congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_curry _)⟩
  rw [key]
  constructor
  · intro hx
    have hr : Subcomplex.range (yonedaEquiv.symm x) ≤ overHom t p := by
      rintro a _ ⟨g, rfl⟩
      exact Subfunctor.map _ _ hx
    exact (congrArg (· ≫ (ihom O).map p) (Subcomplex.lift_ι _ hr).symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (Subcomplex.lift _ hr ≫ ·) (fibre_ι_comp _ _)))
  · intro h
    exact range_le_fibre _ _ _ h _
      ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv.apply_symm_apply x⟩

variable {p : C ⟶ NDelta.{u} n} {q : C' ⟶ NDelta.{u} n} {r : C'' ⟶ NDelta.{u} n}

theorem range_overHomMap_le (f : C' ⟶ C) (hf : f ≫ p = q) :
    Subcomplex.range ((overHom t q).ι ≫ (ihom O).map f) ≤ overHom t p := by
  rintro m _ ⟨⟨x, hx⟩, rfl⟩
  show (((ihom O).map f ≫ (ihom O).map p).app m x) ∈ (Subcomplex.ofSimplex _).obj m
  rw [← CategoryTheory.Functor.map_comp, hf]
  exact hx

/-- Composition with a map over the base. -/
noncomputable def overHomMap (f : C' ⟶ C) (hf : f ≫ p = q) :
    (overHom t q : SSet.{u}) ⟶ (overHom t p : SSet.{u}) :=
  Subcomplex.lift _ (range_overHomMap_le t f hf)

/-- Composition with a map over the base is composition. -/
theorem overHomMap_app_val (f : C' ⟶ C) (hf : f ≫ p = q) {m : SimplexCategoryᵒᵖ}
    (x : (overHom t q : SSet.{u}).obj m) :
    ((overHomMap t f hf).app m x).1 = ((ihom O).map f).app m x.1 :=
  rfl

/-- A composite acts by the composite. -/
theorem overHomMap_comp (f : C' ⟶ C) (hf : f ≫ p = q) (g : C'' ⟶ C') (hg : g ≫ q = r)
    (h : (g ≫ f) ≫ p = r) :
    overHomMap t g hg ≫ overHomMap t f hf = overHomMap t (g ≫ f) h :=
  (cancel_mono (overHom t p).ι).1
    (congrArg ((overHom t r).ι ≫ ·) ((ihom O).map_comp g f).symm)

/-- A trivial fibration over the base gives one of maps over the base. -/
theorem rlp_overHomMap (f : C' ⟶ C) (hf : f ≫ p = q)
    (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (overHomMap t f hf) := by
  have heq : overHom t q = (overHom t p).preimage ((ihom O).map f) := by
    refine Subfunctor.ext (funext fun m => Set.ext fun x => iff_of_eq ?_)
    show (((ihom O).map q).app m x ∈ (Subcomplex.ofSimplex _).obj m) =
      ((((ihom O).map f ≫ (ihom O).map p).app m x) ∈ (Subcomplex.ofSimplex _).obj m)
    rw [← CategoryTheory.Functor.map_comp, hf]
  have hq := MorphismProperty.of_isPullback
    (SSet.isPullback_fromPreimage ((ihom O).map f) (overHom t p))
    (Canon.rlp_monomorphisms_ihom_map hrlp _)
  have : IsIso (Subcomplex.homOfLE heq.le) := ⟨Subcomplex.homOfLE heq.ge, rfl, rfl⟩
  rw [show overHomMap t f hf =
    Subcomplex.homOfLE heq.le ≫ (overHom t p).fromPreimage ((ihom O).map f) from rfl]
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 hq

/-- A categorical equivalence over the base of inner fibrations gives one of maps over the
base. -/
theorem isCategoricalEquivalence_overHomMap [InnerFibration p] [InnerFibration q] (f : C' ⟶ C)
    (hf : f ≫ p = q) (h : IsCategoricalEquivalence_o f) :
    IsCategoricalEquivalence_o (overHomMap t f hf) := by
  subst hf
  obtain ⟨P, σ, τ, c, hσ, hτ, hbase, hcσ, hcτ⟩ := exists_span_of_isCategoricalEquivalence p f h
  have : InnerFibration (σ ≫ f ≫ p) := (innerFibration_comp_iff_of_rlp hσ _).2 inferInstance
  have hc : c ≫ σ ≫ f ≫ p = f ≫ p := by rw [← Category.assoc, hcσ, Category.id_comp]
  have e₁ : overHomMap t c hc ≫ overHomMap t σ rfl = 𝟙 _ := by
    rw [overHomMap_comp t σ rfl c hc (by rw [hcσ, Category.id_comp])]
    refine (cancel_mono (overHom t (f ≫ p)).ι).1 ?_
    refine (Subcomplex.lift_ι _ _).trans ?_
    rw [hcσ, CategoryTheory.Functor.map_id]
    rfl
  have e₂ : overHomMap t c hc ≫ overHomMap t τ hbase = overHomMap t f rfl := by
    rw [overHomMap_comp t τ hbase c hc (by rw [hcτ])]
    refine (cancel_mono (overHom t p).ι).1 ?_
    refine (Subcomplex.lift_ι _ _).trans (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm)
    rw [hcτ]
  have hc' : IsCategoricalEquivalence_o (overHomMap t c hc) :=
    .of_comp (isCategoricalEquivalence_of_rlp (rlp_overHomMap t σ rfl hσ))
      (e₁ ▸ isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (𝟙 _)))
  exact e₂ ▸ hc'.comp (isCategoricalEquivalence_of_rlp (rlp_overHomMap t τ hbase hτ))

/-- The map a composed simplex stands for is the composite. -/
theorem uncurry_symm_ihom_map_app (g : C' ⟶ C) {m : SimplexCategoryᵒᵖ}
    (x : ((ihom O).obj C').obj m) :
    MonoidalClosed.uncurry (yonedaEquiv.symm (((ihom O).map g).app m x)) =
      MonoidalClosed.uncurry (yonedaEquiv.symm x) ≫ g := by
  rw [← MonoidalClosed.uncurry_natural_right]
  exact congrArg MonoidalClosed.uncurry (yonedaEquiv_symm_comp x ((ihom O).map g)).symm

/-- Compatible maps into the members of a jointly bijective family over the base come from one
map. -/
theorem exists_hom_of_jointly_bijective {ι : Type*} {D : ι → SSet.{u}} {A : SSet.{u}}
    (p : C ⟶ NDelta.{u} n) (d : ∀ i, D i ⟶ NDelta.{u} n) (π : ∀ i, C ⟶ D i)
    (hinj : ∀ {m} (x y : C.obj m), p.app m x = p.app m y →
      (∀ i, (π i).app m x = (π i).app m y) → x = y)
    (hsurj : ∀ {m} (b : (NDelta.{u} n).obj m) (c : ∀ i, (D i).obj m),
      (∀ i, (d i).app m (c i) = b) → ∃ x, p.app m x = b ∧ ∀ i, (π i).app m x = c i)
    (w : A ⟶ NDelta.{u} n) (c : ∀ i, A ⟶ D i) (hc : ∀ i, c i ≫ d i = w) :
    ∃ G : A ⟶ C, G ≫ p = w ∧ ∀ i, G ≫ π i = c i := by
  choose g hgp hgπ using fun a (z : A.obj a) => hsurj (w.app a z) (fun i => (c i).app a z)
    fun i => ConcreteCategory.congr_hom (NatTrans.congr_app (hc i) a) z
  refine ⟨{ app := fun a => ↾fun z => g a z, naturality := fun a a' φ => ?_ },
    SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z => hgp a z,
    fun i => SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z => hgπ a z i⟩
  refine ConcreteCategory.hom_ext _ _ fun z => hinj _ _ ?_ fun i => ?_
  · refine (hgp _ _).trans ((NatTrans.naturality_apply w φ z).trans ?_)
    exact ((congrArg ((NDelta.{u} n).map φ) (hgp a z)).symm).trans
      (NatTrans.naturality_apply p φ (g a z)).symm
  · refine (hgπ _ _ i).trans ((NatTrans.naturality_apply (c i) φ z).trans ?_)
    exact ((congrArg ((D i).map φ) (hgπ a z i)).symm).trans
      (NatTrans.naturality_apply (π i) φ (g a z)).symm

/-- Maps are equal when their composites with a jointly injective family over the base are. -/
theorem hom_ext_of_jointly_injective {ι : Type*} {D : ι → SSet.{u}} {A : SSet.{u}}
    (p : C ⟶ NDelta.{u} n) (π : ∀ i, C ⟶ D i)
    (hinj : ∀ {m} (x y : C.obj m), p.app m x = p.app m y →
      (∀ i, (π i).app m x = (π i).app m y) → x = y)
    (f g : A ⟶ C) (hp : f ≫ p = g ≫ p) (hπ : ∀ i, f ≫ π i = g ≫ π i) : f = g :=
  SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z =>
    hinj (f.app a z) (g.app a z) (ConcreteCategory.congr_hom (NatTrans.congr_app hp a) z)
      fun i => ConcreteCategory.congr_hom (NatTrans.congr_app (hπ i) a) z

/-- A family of maps over the base which is bijective over each simplex of the base gives a
bijection of simplices of maps over the base. -/
theorem bijective_overHomMap {ι : Type*} {D : ι → SSet.{u}} {d : ∀ i, D i ⟶ NDelta.{u} n}
    (π : ∀ i, C ⟶ D i) (hπ : ∀ i, π i ≫ d i = p)
    (hinj : ∀ {m} (x y : C.obj m), p.app m x = p.app m y →
      (∀ i, (π i).app m x = (π i).app m y) → x = y)
    (hsurj : ∀ {m} (b : (NDelta.{u} n).obj m) (c : ∀ i, (D i).obj m),
      (∀ i, (d i).app m (c i) = b) → ∃ x, p.app m x = b ∧ ∀ i, (π i).app m x = c i)
    (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (overHom t p : SSet.{u}).obj m) i =>
      (overHomMap t (π i) (hπ i)).app m x := by
  refine ⟨fun x y h => Subtype.ext ?_, fun c => ?_⟩
  · have key : MonoidalClosed.uncurry (yonedaEquiv.symm x.1) =
        MonoidalClosed.uncurry (yonedaEquiv.symm y.1) := by
      have hb := ((mem_overHom_iff t p _).1 x.2).trans ((mem_overHom_iff t p _).1 y.2).symm
      have he : ∀ i, MonoidalClosed.uncurry (yonedaEquiv.symm x.1) ≫ π i =
          MonoidalClosed.uncurry (yonedaEquiv.symm y.1) ≫ π i := fun i => by
        have e : (overHomMap t (π i) (hπ i)).app m x = (overHomMap t (π i) (hπ i)).app m y :=
          congrFun h i
        rw [← uncurry_symm_ihom_map_app, ← uncurry_symm_ihom_map_app,
          ← overHomMap_app_val t (π i) (hπ i), ← overHomMap_app_val t (π i) (hπ i), e]
      exact hom_ext_of_jointly_injective p π hinj _ _ hb he
    exact yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective key)
  · obtain ⟨G, hG, hGπ⟩ := exists_hom_of_jointly_bijective p d π hinj hsurj
      (fst O (SSet.stdSimplex.{u}.obj m.unop) ≫ t)
      (fun i => MonoidalClosed.uncurry (yonedaEquiv.symm (c i).1))
      fun i => (mem_overHom_iff t (d i) (c i).1).1 (c i).2
    let x := SSet.yonedaEquiv (MonoidalClosed.curry G)
    have hx : MonoidalClosed.uncurry (yonedaEquiv.symm x) = G := by
      show MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) = G
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
    refine ⟨⟨x, (mem_overHom_iff t p x).2 ?_⟩, funext fun i => Subtype.ext
      ((overHomMap_app_val t (π i) (hπ i) _).trans ?_)⟩
    · rw [hx]
      exact hG
    · apply SSet.yonedaEquiv.symm.injective
      apply MonoidalClosed.uncurry_injective
      show MonoidalClosed.uncurry (yonedaEquiv.symm (((ihom O).map (π i)).app m x)) = _
      rw [uncurry_symm_ihom_map_app, hx]
      exact hGπ i

end HigherCat.Bridge
