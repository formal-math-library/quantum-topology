import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.NDelta
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.TensorColimits
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.Order.Interval.Finset.Fin

/-!
# The tensor product of two modules over a commutative algebra

An object `X` of `Mod_A(C)^⊗` over `⟨2⟩` stands for a pair `(M, N)` of `A`-modules.  Its value
at an injective map `⟨2⟩ ⟶ ⟨n⟩` is the family with `M` and `N` at the two points of the image and
with `A` at the others, and an active map multiplies the members with the same image.  The
downward-closed subsets of `[n]`, with the empty one and the full one as marked points, select
the bar construction `[n] ↦ (M, A, …, A, N)`.  An edge from `X` to a module `Y` over the active map
`⟨2⟩ ⟶ ⟨1⟩` gives a cocone from it to the object under `Y`; the module `Y` is `M ⊗_A N` if this
cocone is an operadic colimit diagram.

## Main definitions

* `InfinityCat.TwoPointed`: the category of injective maps out of `⟨2⟩` and active maps.
* `InfinityCat.modulePair q A X`: the values of `X` at these maps.
* `InfinityCat.IsModuleTensor q A M N Y`: the module `Y` is `M ⊗_A N`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace TwoPointed

/-- The *active* maps of pointed finite sets: no point but the base point goes to the base
point. -/
def active : MorphismProperty FinPtd.{u} := fun _ _ f => ∀ i, f i ≠ none

instance : active.{u}.IsMultiplicative where
  id_mem _ i := Option.some_ne_none i
  comp_mem f g hf hg i := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    change (f i).bind g ≠ none
    rw [hj]
    exact hg j

/-- The injective maps of pointed finite sets. -/
def injective : MorphismProperty FinPtd.{u} := fun _ _ f => active f ∧ Function.Injective f

end TwoPointed

/-- The category whose objects are the injective maps `⟨2⟩ ⟶ ⟨n⟩` and whose morphisms are the
active maps under `⟨2⟩`.  It is equivalent to the category of finite sets with two distinct
marked points. -/
abbrev TwoPointed : Type u := TwoPointed.injective.{u}.Under TwoPointed.active (FinPtd.of 2)

namespace TwoPointed

/-- An injective map out of `⟨2⟩` as a semi-inert map. -/
def toSemiInert : TwoPointed.{u} ⥤ FinPtd.SemiInertArrow.{u} where
  obj P := FinPtd.SemiInertArrow.mk P.hom fun _ _ h _ => P.prop.2 h
  map {P P'} u := ObjectProperty.homMk (Arrow.homMk (𝟙 _) u.right
    ((Category.id_comp _).trans (MorphismProperty.Under.w u).symm))
  map_id P := rfl
  map_comp u v := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · rfl

/-- The cocone of the squares from the injective maps `⟨2⟩ ⟶ ⟨n⟩` to the identity of `⟨1⟩` whose
sides are the active maps to `⟨1⟩`. -/
def toPoint : Cocone toSemiInert.{u} where
  pt := FinPtd.SemiInertArrow.mk (𝟙 (FinPtd.of 1)) (FinPtd.isSemiInert_id _)
  ι :=
    { app := fun P => ObjectProperty.homMk
        (Arrow.homMk (FinPtd.fold.{u} 2) (fun _ => some (0 : Fin 1)) (by
          funext i
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 i)
          change some (0 : Fin 1) = (P.hom i).bind _
          rw [hj]
          rfl))
      naturality := fun P P' u => by
        apply ObjectProperty.hom_ext
        apply Arrow.hom_ext
        · rfl
        · funext i
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (u.prop_hom_right i)
          change (u.right i).bind _ = some (0 : Fin 1)
          rw [hj]
          rfl }

/-- The squares of `toPoint` lie over the fold. -/
theorem transformationFunctor_toPoint_left :
    transformationFunctor toPoint.{u}.ι ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc =
      CategoryTheory.Prod.fst _ _ ⋙ ComposableArrows.mk₁ (FinPtd.fold.{u} 2) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, P⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, P⟩ ⟨j, P'⟩ ⟨f, g⟩
    match i, j, f with
    | 0, 0, f => exact heq_of_eq rfl
    | 0, 1, f => exact heq_of_eq rfl
    | 1, 0, f => exact absurd (leOfHom f : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1, f => exact heq_of_eq rfl

/-- The number of elements of the inverse image of `{0, …, k - 1}` under a monotone map. -/
def preimageCard {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (k : Fin (n + 2)) : Fin (m + 2) :=
  ⟨(Finset.univ.filter fun i => (f i : ℕ) < k).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))⟩

/-- The inverse image consists of the elements smaller than their number. -/
theorem lt_preimageCard_iff {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (k : Fin (n + 2))
    (i : Fin (m + 1)) : (i : ℕ) < preimageCard f k ↔ (f i : ℕ) < k := by
  constructor
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun i => (f i : ℕ) < k) ⊆ Finset.Iio i := fun i' hi' => by
      rw [Finset.mem_filter] at hi'
      exact Finset.mem_Iio.2 (lt_of_not_ge fun h' => hn (lt_of_le_of_lt (f.monotone h') hi'.2))
    exact absurd (Finset.card_le_card hsub) (by rw [Fin.card_Iio]; exact not_le.2 h)
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun i => (f i : ℕ) < k := fun i' hi' =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (f.monotone (Finset.mem_Iic.1 hi')) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    exact this

/-- A number up to `m + 1` is determined by the elements of `{0, …, m}` below it. -/
theorem eq_of_forall_lt_iff {m : ℕ} {x y : Fin (m + 2)}
    (h : ∀ i : Fin (m + 1), (i : ℕ) < x ↔ (i : ℕ) < y) : x = y := by
  refine Fin.ext ?_
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_irrefl _ ((h ⟨x, lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 y.isLt)⟩).2 hlt)
  · exact lt_irrefl _ ((h ⟨y, lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 x.isLt)⟩).1 hlt)

/-- The empty subset has an empty inverse image and the full one a full one. -/
theorem preimageCard_ends {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (i : Fin 2) :
    preimageCard f (if i = 0 then 0 else Fin.last _) = if i = 0 then 0 else Fin.last _ := by
  refine eq_of_forall_lt_iff fun j => (lt_preimageCard_iff f _ j).trans ?_
  split_ifs
  · exact iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)
  · exact iff_of_true (f j).isLt j.isLt

/-- The functor from simplicial indices to two-pointed sets that sends `[n]` to the set of its
`n + 2` downward-closed subsets, numbered by their sizes, with the empty and the full one as
first and second point, and a monotone map to the inverse images under it. -/
def cuts : (DeltaN.{u} 1)ᵒᵖ ⥤ TwoPointed.{u} where
  obj X := MorphismProperty.Under.mk active
    (show FinPtd.of.{u} 2 ⟶ FinPtd.of ((X.unop.shape 0).len + 2) from
      fun i => some (if i = (0 : Fin 2) then 0 else Fin.last _))
    ⟨fun _ => Option.some_ne_none _, fun i i' h => by
      have h := Option.some.inj h
      match i, i' with
      | 0, 0 => rfl
      | 0, 1 => exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _).symm
      | 1, 0 => exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _)
      | 1, 1 => rfl⟩
  map {X Y} f := MorphismProperty.Under.homMk
    (fun k => some (preimageCard (f.unop 0).toOrderHom k))
    (funext fun i => congrArg some (preimageCard_ends _ i)) fun _ => Option.some_ne_none _
  map_id X := MorphismProperty.Under.Hom.ext (funext fun k => congrArg some
    (eq_of_forall_lt_iff fun i => lt_preimageCard_iff _ _ i))
  map_comp {X Y Z} f g := MorphismProperty.Under.Hom.ext (funext fun k => congrArg some
    (eq_of_forall_lt_iff fun i => (lt_preimageCard_iff _ _ i).trans
      ((lt_preimageCard_iff _ _ i).trans (lt_preimageCard_iff _ _ _)).symm))

end TwoPointed

variable {C : SSet.{u}} (q : C ⟶ NFin.{u}) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The diagram in `C` that an object `X` of `Mod_A(C)^⊗` over `⟨2⟩` gives on the injective maps
out of `⟨2⟩` and the active maps between them: its value at `⟨2⟩ ⟶ ⟨n⟩` is that of `X`, the family
over `⟨n⟩` with the two modules of `X` at the points of the image and with `A` at the others.

See more: lurie-ha p.600 ; lurie-ha p.599
Convention: `q` may be any map to N(Fin_*); the source's theorem supposes a symmetric monoidal infinity-category whose tensor product commutes with geometric realisations. -/
noncomputable def modulePair
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    nerve TwoPointed.{u} ⟶ C :=
  Subcomplex.lift
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (nerveMap TwoPointed.toSemiInert.{u}))
    (by
      have hchain : X.1.1.chain = SSet.const (NFin.pt 2) :=
        yonedaEquiv.injective
          (((vertex_mem_fibre_iff _ _ _).1 X.2).trans (yonedaEquiv_const _).symm)
      rintro Δ _ ⟨s, rfl⟩
      change X.1.1.chain.app Δ _ = semiInertArrows.source.app Δ ((nerveMap _).app Δ s)
      rw [hchain]
      exact ComposableArrows.ext (fun _ => rfl) fun _ _ => rfl) ≫ X.1.1.map

variable {q A} in
/-- The diagram lies over the one of the targets. -/
theorem modulePair_comp
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    modulePair q A X ≫ q = nerveMap TwoPointed.toSemiInert ≫ semiInertArrows.target :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) X.1.1.map_proj)

/-- The cocone in `C` that an edge `f` of `Mod_A(C)^⊗` over the active map `⟨2⟩ ⟶ ⟨1⟩` gives on the
injective maps out of `⟨2⟩`: the values of `f` at the squares from these maps to the identity of
`⟨1⟩`.  It starts at the diagram `modulePair` of the source of `f` and ends at the object of `C`
under the target of `f`. -/
noncomputable def modulePairCocone {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    (f : Edge X Y)
    (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge) :
    nerve TwoPointed.{u} ⊗ Δ[1] ⟶ C :=
  Subcomplex.lift (lift (snd _ _) (nerveCocone TwoPointed.toPoint.{u}))
    (by
      have hchain : f.edge.1.chain = SSet.yonedaEquiv.symm (NFin.fold.{u} 2).edge :=
        yonedaEquiv.injective (hf.trans (Equiv.apply_symm_apply _ _).symm)
      rintro Δ _ ⟨s, rfl⟩
      change f.edge.1.chain.app Δ s.2 = semiInertArrows.source.app Δ ((nerveCocone _).app Δ s)
      rw [hchain]
      exact (congrArg (fun Φ : Fin 2 × TwoPointed.{u} ⥤ FinPtd.{u} =>
        (SimplexCategory.toCat.map (stdSimplex.objEquiv s.2)).toFunctor.prod' s.1 ⋙ Φ)
          TwoPointed.transformationFunctor_toPoint_left).symm) ≫ f.edge.1.map

section

variable {q A} {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} (f : Edge X Y)
  (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge)

/-- The cocone lies over the one of the targets. -/
theorem modulePairCocone_comp :
    modulePairCocone q A f hf ≫ q = nerveCocone TwoPointed.toPoint ≫ semiInertArrows.target :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) f.edge.1.map_proj)

/-- The cocone starts at the diagram of the source of the edge. -/
theorem ι₀_modulePairCocone
    (hX : X ∈ (fibre (commutativeModulesOver.proj q A) (NFin.pt 2)).obj (op ⦋0⦌)) :
    ι₀ ≫ modulePairCocone q A f hf = modulePair q A ⟨X, hX⟩ := by
  obtain ⟨e, rfl, rfl⟩ := f
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine congrArg (e.1.map.app d) (Subtype.ext (Prod.ext ?_ ?_))
  · exact stdSimplex.ext _ _ fun _ => rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_nerveCocone TwoPointed.toPoint) d) z

/-- The cocone ends at the object under the target of the edge. -/
theorem ι₁_modulePairCocone
    (hY : Y ∈ (fibre (commutativeModulesOver.proj q A) (NFin.pt 1)).obj (op ⦋0⦌)) :
    ι₁ ≫ modulePairCocone q A f hf = SSet.const ((moduleForget q A).app _ ⟨Y, hY⟩).1 := by
  obtain ⟨e, rfl, rfl⟩ := f
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply e.1.map (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
  refine congrArg (e.1.map.app d) (Subtype.ext (Prod.ext ?_ ?_))
  · exact stdSimplex.ext _ _ fun _ => rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ι₁_nerveCocone TwoPointed.toPoint.{u}) d) z).trans ?_
    refine congrArg (semiInertArrows.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) (Eq.trans ?_
      (congrArg (semiInertArrows.diagonal.app _) ((vertex_mem_fibre_iff _ _ _).1 hY)).symm)
    exact ComposableArrows.ext₀ rfl

end

variable {q} in
/-- Let `q` be a symmetric monoidal infinity-category and `p` a diagram in its total space.  A
cocone `F` with active edges from `p` to an object `y` over `⟨1⟩` is an *operadic colimit diagram*
if it is a coCartesian transformation from `p` to a diagram of the underlying infinity-category,
followed by a colimit cocone with vertex `y` that stays a colimit cocone after tensoring with any
object. -/
def IsOperadicColimit {K : SSet.{u}} (p : K ⟶ C) (F : K ⊗ Δ[1] ⟶ C)
    (y : (underlying q : SSet.{u}) _⦋0⦌) : Prop :=
  ι₀ ≫ F = p ∧ ∃ (σ : K ⊗ Δ[2] ⟶ C) (h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})),
    K ◁ stdSimplex.δ 1 ≫ σ = F ∧
      (∀ k : K _⦋0⦌, IsCoCartesianEdge q
        (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ))) ∧
      K ◁ stdSimplex.δ 0 ≫ σ = h ≫ (underlying q).ι ∧ IsColimitCocone h y ∧
      ∀ (V : (underlying q : SSet.{u}) _⦋0⦌) (T : (underlying q : SSet.{u}) ⟶ underlying q),
        IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho 2) (NFin.fold 2) 1
          (fun _ => V) T → IsColimitCocone (h ≫ T) (T.app _ y)

/-- A module `Y` over the commutative algebra object `A` *is a relative tensor product `M ⊗_A N`*
of the modules `M` and `N` if there are an object `X` of `Mod_A(C)^⊗` over `⟨2⟩` with coCartesian
edges over `ρ^1` and `ρ^2` to `M` and to `N`, and an edge from `X` to `Y` over the active map
`⟨2⟩ ⟶ ⟨1⟩` whose cocone, on the bar construction `[n] ↦ (M, A, …, A, N)` of `X`, is an operadic
colimit diagram.  So the object under `Y` is the geometric realisation of
`[n] ↦ M ⊗ A^{⊗n} ⊗ N`.

In the source `M ⊗_A N` is the tensor product of the symmetric monoidal infinity-category
`Mod_A(C)^⊗`, the end of a coCartesian edge over `⟨2⟩ ⟶ ⟨1⟩`.  Here an operadic colimit stands in
place of the coCartesian edge.  The two agree under the source's assumption that `C` has geometric
realisations, preserved by the tensor product in each variable, which makes `Mod_A(C)^⊗` symmetric
monoidal; without it they are not claimed to agree.

See more: lurie-ha p.600 ; lurie-ha p.599 ; entries p.5562
Convention: an operadic colimit of the bar construction in place of the source's coCartesian edge of `Mod_A(C)^⊗`, equal where `C` has geometric realisations preserved by the tensor product, so that `Mod_A(C)^⊗` is symmetric monoidal; `A` is commutative, so that its modules have actions on both sides and `M ⊗_A N` is again one; a relation, the colimit being fixed up to equivalence; the colimit must exist and be preserved by tensoring with objects; the operadic colimit of the source's diagram `F₀` is taken along its cofinal functor `φ`, as a geometric realisation. -/
def IsModuleTensor
    (M N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) : Prop :=
  IsSymmetricMonoidal q ∧
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (e₀ : Edge X.1 M.1) (e₁ : Edge X.1 N.1) (f : Edge X.1 Y.1)
      (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge),
      (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge ∧
        (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge ∧
        IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X)
          (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf) ((moduleForget q A).app _ Y)

end InfinityCat
