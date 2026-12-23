import Canon.InfinityCat.RelativeTensorProduct
import Canon.InfinityCat.RelativeTensor.Sanity
import Canon.Models.FoundationalLemmas.RelativeTensor.GroupSets
import Canon.Lemmas.FoundationalLemmas.RelativeTensor.NonExamples
import Canon.Lemmas.FoundationalLemmas.RelativeTensor.OrderedMonoid
import Canon.Lemmas.FoundationalLemmas.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.BarPushforward
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.TruthValuesBarColimit

/-!
# Tests of the relative tensor product

* A relative tensor product lives in a monoidal infinity-category and belongs to an algebra
  over the cellular objects over `[2]`.  It is a colimit of the bar construction in the sense
  of the tests of good relative tensor products.  In a monoidal infinity-category with good
  relative tensor products every pair of modules has a relative tensor product: the two-sided
  bar construction has an active pushforward, each of its active pushforwards has a colimit,
  and tensoring with an object carries a relative tensor product to a colimit of the tensored
  bar construction.
* In every monoidal infinity-category two colimits of one pushforward of the bar construction
  are equivalent, and any two pushforwards are joined by an invertible transformation.
* For the truth values with disjunction as tensor product, a pair of modules is a monotone
  predicate on the boxes of `[2]`, and a truth value is a relative tensor product of the pair
  exactly when it is the disjunction of the two modules.  So the relative tensor product
  exists, is unique and is the coequaliser of the two maps from `M ∨ A ∨ N` to `M ∨ N`, as in an
  ordinary category; a truth value that is only implied by `M ∨ N`, or only true, is not one.
* For the types with the disjoint union as tensor product, a type `W` is a pair of modules
  over itself, and `W` is a relative tensor product of `W` with itself over `W`, while the
  plain tensor product, the value of the bar construction at `[0]`, is the disjoint union of
  two copies of `W`.
* For the languages with concatenation as tensor product, `1 0∗` and `0∗ 2` over the algebra
  `0∗` have `1 0∗ 2` as relative tensor product, and not the product in the other order.
* For the types with products, a set with a right action and a set with a left action of a
  monoid have their balanced product as relative tensor product: the coequaliser of the two
  action maps, as in an ordinary category.
* For the active morphisms into the cellular objects over `[2]`, the bar construction of the
  universal pair of modules has a pushforward without a colimit.
* In a product of the base with two ordered elements, which is not monoidal, and for a map into
  the languages that is no pair of modules, nothing is a relative tensor product, though the
  pushforwards of the bar constructions have colimits.
-/

namespace InfinityCat

namespace RelativeTensorProductSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open RelativeTensorSanity

/-! ### Formal properties -/

section General

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {B : NDelta.cellOver.{u} DeltaN.two ⟶ C}
  {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}

/-- A relative tensor product lives in a monoidal infinity-category. -/
theorem isDeltaMonoidal_of_isRelativeTensorProduct (h : IsRelativeTensorProduct p B x) :
    IsDeltaMonoidal 1 p :=
  h.1

/-- A relative tensor product belongs to an algebra over the cellular objects over `[2]`: a
pair of modules over a common algebra. -/
theorem isDeltaAlg_of_isRelativeTensorProduct (h : IsRelativeTensorProduct p B x) :
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p B :=
  h.2.1

/-- A vertex is a relative tensor product of a pair of modules exactly when the map is a
monoidal infinity-category and the vertex is a colimit of the bar construction of the pair
through some simplicial object of the underlying infinity-category, in the sense of the tests
of good relative tensor products. -/
theorem isRelativeTensorProduct_iff_exists_isBarColimit :
    IsRelativeTensorProduct p B x ↔ IsDeltaMonoidal 1 p ∧ ∃ d, IsBarColimit p B d x :=
  ⟨fun ⟨hp, hB, d, G, h, hG⟩ => ⟨hp, d, hB, G, h, hG⟩,
    fun ⟨hp, d, hB, G, h, hG⟩ => ⟨hp, hB, d, G, h, hG⟩⟩

/-- In a monoidal infinity-category with good relative tensor products every pair of modules
over a common algebra has a relative tensor product: the two-sided bar construction of the
pair has an active pushforward to the underlying infinity-category, because the map is a
coCartesian fibration, and goodness gives the pushforward a colimit. -/
theorem exists_isRelativeTensorProduct_of_hasGoodRelativeTensorProducts
    (hp : HasGoodRelativeTensorProducts p)
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p B) :
    ∃ y, IsRelativeTensorProduct p B y := by
  obtain ⟨d, G, hG, hG₀, hG₁⟩ :=
    hp.1.isCoCartesianFibration.exists_isActivePushforward_bar B hB.1
  obtain ⟨h, y, hh, hcol⟩ := (hp.2 B d G hB hG hG₀ hG₁).1
  exact ⟨y, hp.1, hB, d, G, h, hG, hG₀, hG₁, hh, hcol⟩

/-- In a monoidal infinity-category with good relative tensor products, every active
pushforward of the two-sided bar construction of a pair of modules has a colimit that is a
relative tensor product of the pair: the choice of the pushforward does not matter for the
existence. -/
theorem exists_isRelativeTensorProduct_of_isActivePushforward
    (hp : HasGoodRelativeTensorProducts p)
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p B)
    {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})} {G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C}
    (hG : IsActivePushforward p G) (hG₀ : ι₀ ≫ G = NDelta.bar ≫ B)
    (hG₁ : ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι) :
    ∃ y, IsRelativeTensorProduct p B y ∧ IsBarColimit p B d y := by
  obtain ⟨h, y, hh, hcol⟩ := (hp.2 B d G hB hG hG₀ hG₁).1
  exact ⟨y, ⟨hp.1, hB, d, G, h, hG, hG₀, hG₁, hh, hcol⟩, hB, G, h, hG, hG₀, hG₁, hh, hcol⟩

/-- In a monoidal infinity-category with good relative tensor products the relative tensor
product is compatible with the tensor product: if `x` is a relative tensor product of a pair
of modules and `T` is a functor of tensoring with an object `y`, on the right or on the left,
then `T x` is a colimit of the two-sided bar construction of the pair tensored with `y`. -/
theorem exists_isColimitCocone_comp_of_isRelativeTensorProduct
    (hp : HasGoodRelativeTensorProducts p) (hx : IsRelativeTensorProduct p B x)
    {y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p} (hT : IsTensorWith p y T) :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ≫ T ∧
          IsColimitCocone h (T.app _ x) := by
  obtain ⟨-, hB, d, G, h, hG, hG₀, hG₁, hh, hcol⟩ := hx
  obtain ⟨h', hh', hcol'⟩ := exists_isColimitCocone_comp_of_isBarColimit hp
    (A := B) (d := d) (x := x) ⟨hB, G, h, hG, hG₀, hG₁, hh, hcol⟩ hT
  exact ⟨d, G, h', hG, hG₀, hG₁, hh', hcol'⟩

/-- Two colimits of one pushforward of the bar construction are joined by an invertible edge: the
choice of the colimit is harmless. -/
theorem exists_isInvertibleEdge_of_isBarColimit
    {y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hp : IsDeltaMonoidal 1 p)
    {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})} (hx : IsBarColimit p B d x)
    (hy : IsBarColimit p B d y) :
    IsRelativeTensorProduct p B x ∧ IsRelativeTensorProduct p B y ∧
      ∃ e : Edge x y, IsInvertibleEdge e := by
  refine ⟨isRelativeTensorProduct_iff_exists_isBarColimit.2 ⟨hp, d, hx⟩,
    isRelativeTensorProduct_iff_exists_isBarColimit.2 ⟨hp, d, hy⟩, ?_⟩
  obtain ⟨-, -, h, -, -, -, hh, hcol⟩ := hx
  obtain ⟨-, -, h', -, -, -, hh', hcol'⟩ := hy
  exact hcol.exists_isInvertibleEdge hcol' (hh.trans hh'.symm)

/-- A relative tensor product does not depend on the pushforward that exhibits it: it is a colimit
of a simplicial object which an invertible transformation of the underlying infinity-category
joins to the end of any active pushforward of the bar construction. -/
theorem exists_invertibleTransformation_of_isRelativeTensorProduct
    (hx : IsRelativeTensorProduct p B x)
    {d' : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})} {G' : NDelta.{u} 1 ⊗ Δ[1] ⟶ C}
    (hG' : IsActivePushforward p G') (hG₀' : ι₀ ≫ G' = NDelta.bar ≫ B)
    (hG₁' : ι₁ ≫ G' = d' ≫ (deltaUnderlying 1 p).ι) :
    ∃ d, IsBarColimit p B d x ∧ ∃ W : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}),
      ι₀ ≫ W = d ∧ ι₁ ≫ W = d' ∧ IsInvertibleTransformation W := by
  obtain ⟨hp, hB, d, G, h, hG, hG₀, hG₁, hh, hcol⟩ := hx
  exact ⟨d, ⟨hB, G, h, hG, hG₀, hG₁, hh, hcol⟩,
    FoundationalLemmas.exists_invertibleTransformation_of_isActivePushforward hp hG hG'
      (hG₀.trans hG₀'.symm) hG₁ hG₁'⟩

end General

/-! ### The truth values with disjunction -/

section TruthValues

open PropFam

/-- **The relative tensor product of truth values.**  In the truth values with one tensor
product, disjunction, a pair of modules is given by a monotone predicate on the boxes of `[2]`:
its value at the cell `{0, 1}` is the module `M` and its value at the cell `{1, 2}` is the
module `N`.  A truth value is a relative tensor product of the pair exactly when it is
`M ∨ N`: the coequaliser of the two maps from `M ∨ A ∨ N` to `M ∨ N`, as in every ordinary
category. -/
theorem isRelativeTensorProduct_boxAlg_iff
    (Pval : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')
    (x : (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct (deltaProj.{u} 1)
        (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
          boxAlg (isPullback_deltaProj.{u} 1) DeltaN.two Pval hmono) x ↔
      (fibreVal (deltaFst.{u} 1) (op (DeltaN.corolla 1)) x ↔
        Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 0) ∨
          Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 1)) :=
  ⟨fun ⟨_, _, h⟩ => (exists_colimit_bar_boxAlg_iff (isPullback_deltaProj.{u} 1) hmono x).1 h,
    fun h => ⟨isDeltaMonoidal_deltaProj 1,
      isDeltaAlg_nerveMap_comp_boxAlg (isPullback_deltaProj.{u} 1) hmono _,
      (exists_colimit_bar_boxAlg_iff (isPullback_deltaProj.{u} 1) hmono x).2 h⟩⟩

/-- In the truth values with disjunction, a truth value is a relative tensor product of the
pair of modules given by two truth values `P` and `Q` over the unit algebra `False` exactly
when it is `P ∨ Q`. -/
theorem isRelativeTensorProduct_bimodules_iff (P Q : Prop)
    (x : (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct (deltaProj.{u} 1) (bimodules P Q) x ↔
      (fibreVal (deltaFst.{u} 1) (op (DeltaN.corolla 1)) x ↔ P ∨ Q) := by
  have h0 : ∀ i : Fin 2, (((DeltaN.cellHom.{u} DeltaN.two fun _ => i) 0).toOrderHom 0 : ℕ) = i :=
    fun i => congrArg Fin.val (SimplexCategory.mkOfSucc_homToOrderHom_zero i)
  have h1 : ∀ i : Fin 2,
      (((DeltaN.cellHom.{u} DeltaN.two fun _ => i) 0).toOrderHom 1 : ℕ) = i + 1 :=
    fun i => congrArg Fin.val (SimplexCategory.mkOfSucc_homToOrderHom_one i)
  refine (isRelativeTensorProduct_boxAlg_iff _ _ x).trans (iff_congr Iff.rfl (or_congr ?_ ?_))
  · rw [h0 0, h1 0]
    simp
  · rw [h0 1, h1 1]
    simp

/-- In the truth values with disjunction the relative tensor product of two truth values `P`
and `Q` over the unit algebra exists: the vertex of `P ∨ Q` is one. -/
theorem isRelativeTensorProduct_bimodules_fibreVertex (P Q : Prop) :
    IsRelativeTensorProduct (deltaProj.{u} 1) (bimodules P Q)
      (fibreVertex (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1) (op (DeltaN.corolla 1))
        fun _ => P ∨ Q) := by
  have h₀ : ((DeltaN.cut.{u} 1).obj (op (DeltaN.corolla 1))).card = 1 :=
    DeltaN.numCells_corolla.{u} 1
  exact (isRelativeTensorProduct_bimodules_iff P Q _).2
    ((fibreVal_fibreVertex (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1) _ _).trans
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, h⟩⟩)

/-- In the truth values with disjunction the relative tensor product of a pair of modules is
unique: two relative tensor products of one pair are the same vertex. -/
theorem eq_of_isRelativeTensorProduct_boxAlg
    (Pval : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')
    (x y : (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌)
    (hx : IsRelativeTensorProduct (deltaProj.{u} 1)
      (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
        boxAlg (isPullback_deltaProj.{u} 1) DeltaN.two Pval hmono) x)
    (hy : IsRelativeTensorProduct (deltaProj.{u} 1)
      (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
        boxAlg (isPullback_deltaProj.{u} 1) DeltaN.two Pval hmono) y) : x = y := by
  have hthin := isThin_fibre (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1)
    (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1)
  have hxy := ((isRelativeTensorProduct_boxAlg_iff Pval hmono x).1 hx).trans
    ((isRelativeTensorProduct_boxAlg_iff Pval hmono y).1 hy).symm
  have hc : (const x : (Δ[0] : SSet.{u}) ⟶ _) = const y :=
    hthin.2.2.1 _ _ _ fun v =>
      (iff_of_eq (congrArg (fibreVal (deltaFst.{u} 1) (op (DeltaN.corolla 1)))
        (const_app_vertex x v))).trans (hxy.trans (iff_of_eq (congrArg
          (fibreVal (deltaFst.{u} 1) (op (DeltaN.corolla 1))) (const_app_vertex y v))).symm)
  have := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    hc
  simpa only [const_app_vertex] using this

/-- The relative tensor product is not the unit, nor any truth value that is only implied by
the two modules: in the truth values with disjunction the vertex of `False` is not a relative
tensor product of the modules `True` and `True` over the unit algebra. -/
theorem not_isRelativeTensorProduct_bimodules_false :
    ¬ IsRelativeTensorProduct (deltaProj.{u} 1) (bimodules True True)
      (fibreVertex (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1) (op (DeltaN.corolla 1))
        fun _ => False) := fun h =>
  Exists.elim ((fibreVal_fibreVertex (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1) _ _).1
    (((isRelativeTensorProduct_bimodules_iff True True _).1 h).2 (Or.inl trivial))) fun _ h => h

/-- The relative tensor product is a colimit and not only the vertex of a cocone: in the truth
values with disjunction the vertex of `True` is not a relative tensor product of the modules
`False` and `False` over the unit algebra, whose relative tensor product is `False`. -/
theorem not_isRelativeTensorProduct_bimodules_true :
    ¬ IsRelativeTensorProduct (deltaProj.{u} 1) (bimodules False False)
      (fibreVertex (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1) (op (DeltaN.corolla 1))
        fun _ => True) := fun h => by
  have h₀ : ((DeltaN.cut.{u} 1).obj (op (DeltaN.corolla 1))).card = 1 :=
    DeltaN.numCells_corolla.{u} 1
  exact (((isRelativeTensorProduct_bimodules_iff False False _).1 h).1
    ((fibreVal_fibreVertex (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1) _ _).2
      ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, trivial⟩)).elim id id

end TruthValues

/-! ### The types with disjoint union -/

section Types

/-- In the types with one tensor product, the disjoint union, a type `W` is a pair of modules
over itself, and `W` is a relative tensor product of `W` with itself over `W`: the pushout of
two identities.  It is a colimit of the bar construction through a simplicial object whose
value at `[0]`, the plain tensor product of `W` with itself, is the disjoint union of two
copies of `W`: the relative tensor product is not the plain one. -/
theorem exists_isRelativeTensorProduct_typeFam (W : Type) :
    ∃ (d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}))
      (x : (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}) _⦋0⦌),
      IsRelativeTensorProduct (TypeFam.deltaProj 1) (TypeFam.barAlg W) x ∧
        IsBarColimit (TypeFam.deltaProj 1) (TypeFam.barAlg W) d x ∧
          TypeFam.deltaVal (d.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)).1 =
            TypeFam.single.obj (Fin 2 × W) ∧
          TypeFam.deltaVal x.1 = TypeFam.single.obj W := by
  obtain ⟨-, d, x, hbar, hd, hx⟩ := exists_isBarColimit_typeFam W
  exact ⟨d, x, isRelativeTensorProduct_iff_exists_isBarColimit.2
    ⟨TypeFam.isDeltaMonoidal_deltaProj 1, d, hbar⟩, hbar, hd, hx⟩

end Types

/-! ### Ordered monoids -/

section OrderedMonoids

open MonoidBar

/-- In the monoidal infinity-category of an ordered monoid the relative tensor products of a
right module `m` and a left module `n` over an algebra `a` are exactly the vertices of `m * n`:
the modules enter in this order. -/
theorem isRelativeTensorProduct_orderedMonoid_iff {M : Type u} [Monoid M] [PartialOrder M]
    [MulLeftMono M] [MulRightMono M] {a m n : M} (ha : 1 ≤ a) (haa : a * a ≤ a) (hm : m * a ≤ m)
    (hn : a * n ≤ n) (x : (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct (orderedBarProj M)
        (FoundationalLemmas.RelativeTensor.modulePair ha haa hm hn) x ↔
      OrderedElements.fibreVal (orderedBarFunctor M) x = fun _ => m * n :=
  FoundationalLemmas.RelativeTensor.isRelativeTensorProduct_modulePair_iff ha haa hm hn x

/-- Example without commutativity: languages over three letters, with a nontrivial algebra and two
modules whose relative tensor product exists and is not their product in the other order. -/
theorem exists_isRelativeTensorProduct_noncommutative :
    ∃ (a m n : Language (Fin 3)) (ha : 1 ≤ a) (haa : a * a ≤ a) (hm : m * a ≤ m)
      (hn : a * n ≤ n) (x : (deltaUnderlying 1 (orderedBarProj (Language (Fin 3))) : SSet) _⦋0⦌),
      a ≠ 1 ∧ m * n ≠ n * m ∧
        IsRelativeTensorProduct (orderedBarProj (Language (Fin 3)))
          (FoundationalLemmas.RelativeTensor.modulePair ha haa hm hn) x ∧
          ∀ y, IsRelativeTensorProduct (orderedBarProj (Language (Fin 3)))
              (FoundationalLemmas.RelativeTensor.modulePair ha haa hm hn) y →
            OrderedElements.fibreVal (orderedBarFunctor (Language (Fin 3))) y ≠ fun _ => n * m :=
  FoundationalLemmas.RelativeTensor.exists_isRelativeTensorProduct_language

end OrderedMonoids

/-! ### Sets with actions of a monoid -/

section Actions

open FoundationalLemmas

/-- In the types with cartesian products, a set `M` with a right action and a set `N` with a left
action of a monoid `G` have the balanced product `M ×_G N`, the coequaliser of the two actions on
`M × G × N`, as relative tensor product. -/
theorem exists_isRelativeTensorProduct_actions (G M N : Type) [Monoid G] [MulAction Gᵐᵒᵖ M]
    [MulAction G N] :
    ∃ x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌,
      IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
          (@Chain.alg FoundationalLemmas.Collage (collageCategory G M N) DeltaN.two
            ![FoundationalLemmas.Collage.left, FoundationalLemmas.Collage.middle,
              FoundationalLemmas.Collage.right]) x ∧
      nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌) x.1) =
        TypeProd.single.obj (Balanced G M N) :=
  exists_isRelativeTensorProduct_balanced G M N

/-- In the types with cartesian products, an ordinary category, the relative tensor product of a
right and a left action is a coequaliser of the two maps from `M × G × N` to `M × N`: the right
action times `N`, and `M` times the left action. -/
theorem exists_isRelativeTensorProduct_coequalizer (G M N : Type) [Monoid G] [MulAction Gᵐᵒᵖ M]
    [MulAction G N] :
    ∃ (Q : Type) (q : M × N → Q)
      (h : (↾fun s : M × G × N => (MulOpposite.op s.2.1 • s.1, s.2.2)) ≫ ↾q =
        (↾fun s : M × G × N => (s.1, s.2.1 • s.2.2)) ≫ ↾q)
      (x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌),
      Nonempty (IsColimit (Cofork.ofπ (↾q) h)) ∧
      IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
          (@Chain.alg FoundationalLemmas.Collage (collageCategory G M N) DeltaN.two
            ![FoundationalLemmas.Collage.left, FoundationalLemmas.Collage.middle,
              FoundationalLemmas.Collage.right]) x ∧
      nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌) x.1) =
        TypeProd.single.obj Q := by
  obtain ⟨x, hx, hval⟩ := exists_isRelativeTensorProduct_actions G M N
  refine ⟨Balanced G M N, fun s => Balanced.mk G M N s.1 s.2,
    ?_, x, ⟨Cofork.IsColimit.mk _ (fun s => ↾(Quot.lift (fun p => s.π p) ?_)) (fun s => rfl) ?_⟩,
    hx, hval⟩
  · ext s
    exact balanced_mk_smul G M N s.2.1 s.1 s.2.2
  · rintro a b ⟨g, h₁, h₂⟩
    have := ConcreteCategory.congr_hom s.condition ((a.1, g, b.2) : M × G × N)
    simp only [comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at this
    rw [h₁, h₂] at this
    exact this.symm
  · intro s m hm
    ext z
    induction z using Quot.ind with
    | mk p => exact ConcreteCategory.congr_hom hm p

/-- Over itself a monoid has itself as balanced product, by multiplication in the order of the
factors: two pairs have one class exactly when their products agree. -/
theorem balanced_self_mk_eq_iff (H : Type) [Monoid H] (a a' b b' : H) :
    Balanced.mk H H H a b = Balanced.mk H H H a' b' ↔ a * b = a' * b' :=
  balanced_mk_eq_iff_mul_eq H a a' b b'

end Actions

/-! ### A bar construction without a colimit -/

/-- Not every bar construction has a colimit.  For the category of active morphisms into the
cellular objects over `[2]`, with the functor that keeps the source, the identities of the
cellular objects form an algebra over the cellular objects over `[2]`, the universal pair of
modules, and its two-sided bar construction has an active pushforward `d` to the fibre over
`[1]`; but `d` has no cocone in that fibre, and no vertex is a colimit of the bar construction
through `d`. -/
theorem not_isBarColimit_actArrow :
    ∃ A d G, IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (nerveMap ActArrow.proj.{u}) A ∧
      IsActivePushforward (nerveMap ActArrow.proj.{u}) G ∧ ι₀ ≫ G = NDelta.bar ≫ A ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 (nerveMap ActArrow.proj.{u})).ι ∧
          ∀ x, ¬ IsBarColimit (nerveMap ActArrow.proj.{u}) A d x :=
  not_hasGoodRelativeTensorProducts_actArrow.2

/-! ### Colimits that are no relative tensor products -/

section NonExamples

open FoundationalLemmas.RelativeTensor MonoidBar Computability

/-- A relative tensor product is formed in a monoidal infinity-category: in the product of the
base with two ordered elements, whose fibre over `[0]` is not a point, there is none. -/
theorem not_isRelativeTensorProduct_twoElements
    (B : NDelta.cellOver.{u} DeltaN.two ⟶ nerve (OrderedElements twoElements.{u}))
    (x : (deltaUnderlying 1 (nerveMap (OrderedElements.π twoElements.{u})) : SSet.{u}) _⦋0⦌) :
    ¬ IsRelativeTensorProduct (nerveMap (OrderedElements.π twoElements.{u})) B x :=
  fun h => not_isDeltaMonoidal_twoElements h.1

/-- A relative tensor product is formed from a pair of modules: in the languages, with an
idempotent language `a` above the unit and different from it, the values that are `1` on the
objects over `[2]` with all places and `a` on the others are no such pair, and have none. -/
theorem not_isRelativeTensorProduct_gappedPair {a : Language Unit} (ha : 1 ≤ a)
    (haa : a * a ≤ a) (ha₁ : a ≠ 1)
    (x : (deltaUnderlying 1 (orderedBarProj (Language Unit)) : SSet.{0}) _⦋0⦌) :
    ¬ IsRelativeTensorProduct (orderedBarProj (Language Unit)) (gappedPair ha haa) x :=
  fun h => not_isDeltaAlg_gappedPair ha haa ha₁ h.2.1

/-- A colimit of a pushforward of the bar construction of a pair of modules is not enough: outside
the monoidal infinity-categories there are such colimits that are no relative tensor products. -/
theorem exists_colimit_bar_not_isRelativeTensorProduct_of_not_monoidal :
    ∃ (C : SSet.{u}) (p : C ⟶ NDelta.{u} 1) (B : NDelta.cellOver.{u} DeltaN.two ⟶ C)
      (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
      (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})),
      IsBarColimit p B d x ∧ ¬ IsRelativeTensorProduct p B x := by
  obtain ⟨C, p, B, x, d, G, h, hn, hB, hG⟩ := exists_colimit_bar_not_isDeltaMonoidal.{u}
  exact ⟨C, p, B, x, d, ⟨hB, G, h, hG⟩, fun hx => hn hx.1⟩

/-- In a monoidal infinity-category a map over the base that is no pair of modules can have a bar
construction whose pushforward has a colimit, and this colimit is no relative tensor product. -/
theorem exists_colimit_bar_not_isRelativeTensorProduct_of_not_alg :
    ∃ (C : SSet.{0}) (p : C ⟶ NDelta.{0} 1) (B : NDelta.cellOver.{0} DeltaN.two ⟶ C)
      (x : (deltaUnderlying 1 p : SSet.{0}) _⦋0⦌) (G : NDelta.{0} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{0} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{0})),
      IsDeltaMonoidal 1 p ∧ IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
        ι₁ ≫ G = (ι₀ ≫ h) ≫ (deltaUnderlying 1 p).ι ∧ IsColimitCocone h x ∧
          ¬ IsRelativeTensorProduct p B x := by
  obtain ⟨C, p, B, x, d, G, h, hp, hn, hG, hG₀, hG₁, hh, hcol⟩ := exists_colimit_bar_not_isDeltaAlg
  exact ⟨C, p, B, x, G, h, hp, hG, hG₀, hh ▸ hG₁, hcol, fun hx => hn hx.2.1⟩

end NonExamples

end RelativeTensorProductSanity

end InfinityCat
