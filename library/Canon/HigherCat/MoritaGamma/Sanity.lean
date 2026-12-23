import Canon.HigherCat.AlgUple.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompleteReflect
import Canon.HigherCat.HigherMorita
import Canon.HigherCat.Morita.Witnesses.Delooping
import Canon.HigherCat.Morita.Witnesses.UnderlyingSegalTwoObjects
import Canon.HigherCat.MoritaGamma
import Canon.HigherCat.MoritaGamma.Witnesses.Delooping
import Canon.HigherCat.MoritaGamma.Witnesses.IteratedDelooping
import Canon.HigherCat.NFold.Sanity
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.InfinityCat.DeltaOfSymmetric.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.HigherCat.AlgGammaNerve
import Canon.Lemmas.HigherCat.AlgGammaTrivial
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.ChainSpaceOne
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.HigherCat.DeltaPowerNatural
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.HigherCat.EmptyCompletion
import Canon.Lemmas.HigherCat.MoritaTrivial
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.InfinityCat.ElementsTensor
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# Tests of the symmetric monoidal structure of the Morita category

A Morita `Γ`-object exists only for a symmetric monoidal infinity-category `q` with good
relative tensor products; the inclusion of the empty simplicial subset of `N(Fin_*)` has none.
Its value at `⟨m⟩` is a completion of the space of composite algebras of the `m`-th power of
`q`, a Morita category of that power as soon as the power is `Δⁿ`-monoidal with good relative
tensor products: it is a complete `(n + 1)`-fold Segal space, and it has an object exactly
when that power has an algebra.  So a constant `Γ`-object at a space that is not complete is
never a Morita `Γ`-object.  Two Morita `Γ`-objects of `q` are joined by a span of natural maps
that are Dwyer–Kan equivalences at every `⟨m⟩`.  For the identity of `N(Fin_*)` the Morita
`Γ`-objects are the value-by-value completions of the constant `Γ`-object at the point: the
point is one, the empty simplicial set and the discrete simplicial set with two points are
not.

The powers are computed for the symmetric monoidal structures given by a functor `G` from
pointed finite sets to sets, such as `{*, 1, …, k} ↦ M^k` for a commutative monoid `M`: the
`m`-th power of the nerve of the category of elements of `G` is the pullback along the cut
functor of the nerve of the category of elements of `⟨k⟩ ↦ G(⟨m⟩ ∧ ⟨k⟩)`.  So, with nothing
assumed of the powers, the value at `⟨1⟩` of a Morita `Γ`-object is a Morita category of every
infinity-category with `n` compatible tensor products that comes from `G`, and for a
commutative monoid `M` the value at `⟨m⟩` is a Morita category of the commutative monoid
`M^m`.

A real example with a tensor product that is not trivial: for a commutative monoid `M`, and
more generally for every such functor `G` giving a symmetric monoidal infinity-category, with
no tensor products used to form algebras (`n = 0`), the functor sending `⟨m⟩` to the `m`-th
power with discrete levels, and a map of `Γ` to the map between the powers, is a Morita
`Γ`-object.  Its objects at `⟨m⟩` are the elements of `G⟨m⟩`, the families of `m` elements of
`M`, and its map induced by a map `f` of `Γ` is `G(f)` on objects, which multiplies the entries
over the fibres of `f`: the map induced by the map `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1`
is the multiplication of `M`.

A real example with bimodules (`n = 1`): for a commutative monoid `M` whose only invertible
element is the unit, such as the natural numbers with multiplication, the delooping of the powers
of `M` is a Morita `Γ`-object.  At `⟨k⟩` it has one object, the only algebra of `M^k`; its
1-morphisms are the families of `k` elements, the bimodules, and the composite of two is their
product, the relative tensor product over the unit.  Every other Morita `Γ`-object of `M` with
one multiplication is a value-by-value completion of this delooping.

A real example whose total space has edges that are not coCartesian: the truth values with
disjunction as tensor product, whose total space is the nerve of the category of finite
families of propositions, again with no tensor products used to form algebras.  The powers
with discrete levels are a Morita `Γ`-object; its objects at `⟨m⟩` are the families of `m`
truth values and its maps take the disjunctions over the fibres.  At `⟨0⟩` every Morita
`Γ`-object of the truth values has only one object up to equivalence.
-/

namespace HigherCat

namespace MoritaGammaSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat NUpleSimplicialSpace

variable {n : ℕ} {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- A subcomplex is determined by its image under an injective map. -/
theorem image_injective_of_mono {X Z : SSet.{u}} (g : X ⟶ Z) [Mono g] {S T : X.Subcomplex}
    (h : S.image g = T.image g) : S = T := by
  have hinj : ∀ Δ, Function.Injective (g.app Δ) := fun Δ =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance Δ)
  have key : ∀ {S T : X.Subcomplex}, S.image g = T.image g → S ≤ T := by
    intro S T h Δ x hx
    have hx' : g.app Δ x ∈ (T.image g).obj Δ := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hx'
    rwa [← hinj Δ hxy]
  exact le_antisymm (key h) (key h.symm)

/-- The value at `⟨m⟩` of the `Γ`-object of composite algebras of `q` is the uple space of
composite algebras of the `m`-th power of `q`. -/
theorem isAlgUple_obj_of_isAlgGamma {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgGamma q n Y) (m : SegalGamma) : IsAlgUple (deltaPower.proj q n m) (Y.obj m) := by
  obtain ⟨ι, hι⟩ := h
  let j : (algAmbient n).obj (deltaPower q n m : SSet.{u}) ⟶ (gammaAmbient V n).obj m :=
    (algAmbient n).map (deltaPower q n m).ι
  have hj : ∀ K : Fin (n + 1) → SimplexCategory, Mono (j.app (op K)) := by
    intro K
    have h1 := AlgUpleSanity.mono_ihom_map (NDelta.over.{u} ((initFunctor n).obj K))
      (deltaPower q n m).ι
    exact @AlgUpleSanity.mono_ihom_map (stdSimplex.{u}.obj (K (Fin.last n))) _ _ _ h1
  have hle : ∀ K : Fin (n + 1) → SimplexCategory,
      Subcomplex.range ((ι.app m).app (op K)) ≤ Subcomplex.range (j.app (op K)) := by
    intro K
    rw [(hι m K).2]
    rintro Δ _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  let φ : ∀ K : Fin (n + 1) → SimplexCategory, (Y.obj m).obj (op K) ⟶
      ((algAmbient n).obj (deltaPower q n m : SSet.{u})).obj (op K) := fun K =>
    haveI := hj K
    Subcomplex.lift ((ι.app m).app (op K)) (hle K) ≫ inv (Subcomplex.toRange (j.app (op K)))
  have hφ : ∀ K, φ K ≫ j.app (op K) = (ι.app m).app (op K) := by
    intro K
    have := hj K
    have h1 : inv (Subcomplex.toRange (j.app (op K))) ≫ j.app (op K) =
        (Subcomplex.range (j.app (op K))).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    simp only [φ, Category.assoc, h1, Subcomplex.lift_ι]
  have hnat : ∀ (K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (f : K ⟶ K'),
      (Y.obj m).map f ≫ φ K'.unop =
        φ K.unop ≫ ((algAmbient n).obj (deltaPower q n m : SSet.{u})).map f := by
    intro K K' f
    have := hj K'.unop
    rw [← cancel_mono (j.app (op K'.unop))]
    calc ((Y.obj m).map f ≫ φ K'.unop) ≫ j.app (op K'.unop)
        = (Y.obj m).map f ≫ (ι.app m).app (op K'.unop) := by rw [Category.assoc, hφ]
      _ = (ι.app m).app (op K.unop) ≫ ((gammaAmbient V n).obj m).map f :=
        (ι.app m).naturality f
      _ = (φ K.unop ≫ j.app (op K.unop)) ≫ ((gammaAmbient V n).obj m).map f := by rw [hφ]
      _ = φ K.unop ≫ ((algAmbient n).obj (deltaPower q n m : SSet.{u})).map f ≫
            j.app (op K'.unop) := by
        rw [Category.assoc]
        exact congrArg (fun t => φ K.unop ≫ t) (j.naturality f).symm
      _ = _ := (Category.assoc _ _ _).symm
  refine ⟨{ app := fun K => φ K.unop, naturality := hnat }, fun K => ⟨?_, ?_⟩⟩
  · have := (hι m K).1
    have : Mono (φ K ≫ j.app (op K)) := by rw [hφ]; infer_instance
    exact mono_of_mono (φ K) (j.app (op K))
  · have := hj K
    refine image_injective_of_mono (j.app (op K)) ?_
    rw [← Subcomplex.range_comp]
    exact (congrArg Subcomplex.range (hφ K)).trans (hι m K).2

/-- The value at `⟨m⟩` of a Morita `Γ`-object of `q` is a completion of the `(n + 1)`-fold Segal
space underlying the uple space of composite algebras of the `m`-th power of `q`. -/
theorem exists_isCompletion_obj_of_isMoritaGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B)
    (m : SegalGamma) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y ⟶ B.obj m),
      IsAlgUple (deltaPower.proj q n m) Y ∧ IsCompletion i := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  exact ⟨Y.obj m, i.app m, isAlgUple_obj_of_isAlgGamma q hY m, hi m⟩

/-- The value at `⟨m⟩` of a Morita `Γ`-object of `q` is a Morita category of the `m`-th power
of `q`, as soon as that power is a `Δⁿ`-monoidal infinity-category each of whose underlying
monoidal infinity-categories has good relative tensor products. -/
theorem isHigherMoritaCategory_obj_of_isMoritaGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B)
    (m : SegalGamma) (hp : IsDeltaMonoidal n (deltaPower.proj q n m))
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (deltaPower.proj q n m) k r → HasGoodRelativeTensorProducts r) :
    IsHigherMoritaCategory (deltaPower.proj q n m) (B.obj m) :=
  let ⟨Y, i, hY, hi⟩ := exists_isCompletion_obj_of_isMoritaGamma q h m
  ⟨hp, hg, Y, i, hY, hi⟩

/-- Only a symmetric monoidal infinity-category has a Morita `Γ`-object. -/
theorem isSymmetricMonoidal_of_isMoritaGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B) :
    InfinityCat.IsSymmetricMonoidal q :=
  h.1

/-- If `q` has a Morita `Γ`-object, its underlying monoidal infinity-category, a pullback of
`q` along the cut functor, has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isMoritaGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B)
    {D : SSet.{u}} (r : D ⟶ NDelta.{u} 1) (hr : IsDeltaOfSymmetric q r) :
    HasGoodRelativeTensorProducts r :=
  h.2.1 D r hr

/-- The values of a Morita `Γ`-object are complete `(n + 1)`-fold Segal spaces. -/
theorem isCompleteNFoldSegal_obj_of_isMoritaGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B)
    (m : SegalGamma) : IsCompleteNFoldSegal (B.obj m) := by
  obtain ⟨Y, i, -, hi⟩ := exists_isCompletion_obj_of_isMoritaGamma q h m
  exact hi.2.1

/-- The constant `Γ`-object at the constant uple space at the interval is not a Morita
`Γ`-object of any `q`: its values are not complete. -/
theorem not_isMoritaGamma_const_interval :
    ¬ IsMoritaGamma q n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[1] : SSet.{u}))) := fun h =>
  not_isCompleteNFoldSegal_const_interval (n + 1)
    (isCompleteNFoldSegal_obj_of_isMoritaGamma q h (0 : ℕ))

/-- The value at `⟨m⟩` of a Morita `Γ`-object of `q` has an object exactly when the `m`-th
power of `q` has an algebra: the objects of the value at `⟨m⟩` are given by the algebras of
that power. -/
theorem nonempty_obj_iff_of_isMoritaGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B)
    (m : SegalGamma) :
    Nonempty (B.obj m).Obj ↔ ∃ M : NDelta.over.{u} (zeroIndex n) ⟶ (deltaPower q n m : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n m) (zeroIndex n) M := by
  obtain ⟨Y, i, ⟨ι, hι⟩, hi⟩ := exists_isCompletion_obj_of_isMoritaGamma q h m
  constructor
  · rintro ⟨x⟩
    obtain ⟨x₀, -⟩ := hi.exists_isEquivalentObj x
    exact ⟨_, AlgUpleSanity.isComposite_of_app_eq_homVertexEquiv _ hι (zeroIndex (n + 1))
      (objMap ((underlyingSegalCounit (n + 1)).app Y) x₀) _
      ((homVertexEquiv _ _).apply_symm_apply _).symm
      (stdSimplex.objEquiv.symm (𝟙 _))⟩
  · rintro ⟨M, hM⟩
    obtain ⟨y, -⟩ := AlgUpleSanity.exists_app_eq_const_of_isComposite _ hι (zeroIndex (n + 1))
      M hM
    obtain ⟨x₀, -⟩ := objMap_underlyingSegalCounit_surjective (n + 1) Y y
    exact ⟨objMap i x₀⟩

/-! ### No unit: a map from a simplicial set without vertices -/

/-- An object of a power of `q` gives an object of `V`: its member at the identity of
`⟨m⟩`. -/
theorem isEmpty_deltaPower_of_isEmpty [IsEmpty (V _⦋0⦌)] (m : SegalGamma) :
    IsEmpty ((deltaPower q n m : SSet.{u}) _⦋0⦌) :=
  ⟨fun z => isEmptyElim (((homVertexEquiv _ V).symm z.1.1).app (op ⦋0⦌)
    (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))))⟩

/-- If `V` has no vertex, `q` has no Morita `Γ`-object: a symmetric monoidal infinity-category
has a unit object. -/
theorem not_isMoritaGamma_of_isEmpty [IsEmpty (V _⦋0⦌)]
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) : ¬ IsMoritaGamma q n B := fun h => by
  have := isSymmetricMonoidal_of_isMoritaGamma q h
  obtain ⟨x, -⟩ := SymmetricMonoidalSanity.exists_vertex_over_pt q 0
  exact isEmptyElim x

/-- The inclusion of the empty simplicial subset of `N(Fin_*)`, which is not a symmetric
monoidal infinity-category, has no Morita `Γ`-object. -/
theorem not_isMoritaGamma_bot (n : ℕ) (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    ¬ IsMoritaGamma (⊥ : NFin.{u}.Subcomplex).ι n B := fun h =>
  SymmetricMonoidalSanity.not_isSymmetricMonoidal_bot (isSymmetricMonoidal_of_isMoritaGamma _ h)

/-- If `V` has no vertex, the constant `Γ`-object at the uple space with empty levels is the
`Γ`-object of composite algebras of `q`: no power of `q` has an algebra of any shape. -/
theorem isAlgGamma_const_bot_of_isEmpty [IsEmpty (V _⦋0⦌)] :
    IsAlgGamma q n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) ((⊥ : V.Subcomplex) : SSet.{u}))) := by
  have he : ∀ Δ : SimplexCategoryᵒᵖ, IsEmpty (((⊥ : V.Subcomplex) : SSet.{u}).obj Δ) :=
    fun Δ => ⟨fun x => x.2.elim⟩
  refine ⟨{ app := fun m =>
              { app := fun K => Subcomplex.isInitialBot.to _
                naturality := fun _ _ _ => Subcomplex.isInitialBot.hom_ext _ _ }
            naturality := fun _ _ _ => ?_ }, fun m K => ⟨?_, ?_⟩⟩
  · ext K : 2
    exact Subcomplex.isInitialBot.hom_ext _ _
  · rw [NatTrans.mono_iff_mono_app]
    intro Δ
    rw [mono_iff_injective]
    intro x
    exact (he Δ).elim x
  · have := isEmpty_deltaPower_of_isEmpty (n := n) q m
    refine le_antisymm ?_ ?_
    · rintro Δ _ ⟨x, rfl⟩
      exact (he Δ).elim x
    · rintro Δ _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact isEmptyElim (AlgUpleSanity.firstValue _ _ (((ihom _).map (compositeAlg _ _).ι).app _
        (((InfinityCat.core _ : SSet.{u}).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op s).1)))

/-! ### The Morita `Γ`-object is determined by `q` -/

/-- Any two `Γ`-objects of composite algebras of `q` are naturally isomorphic. -/
theorem isAlgGamma_nonempty_iso {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgGamma q n Y) (h' : IsAlgGamma q n Y') : Nonempty (Y ≅ Y') := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨ι', hι'⟩ := h'
  have hm : ∀ m K, Mono ((ι.app m).app (op K)) := fun m K => (hι m K).1
  have hm' : ∀ m K, Mono ((ι'.app m).app (op K)) := fun m K => (hι' m K).1
  have hr : ∀ m K, Subcomplex.range ((ι.app m).app (op K)) =
      Subcomplex.range ((ι'.app m).app (op K)) := fun m K => (hι m K).2.trans (hι' m K).2.symm
  let φ : ∀ (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory),
      (Y.obj m).obj (op K) ≅ (Y'.obj m).obj (op K) := fun m K =>
    asIso (Subcomplex.toRange ((ι.app m).app (op K))) ≪≫ Subcomplex.eqToIso (hr m K) ≪≫
      (asIso (Subcomplex.toRange ((ι'.app m).app (op K)))).symm
  have hφ : ∀ m K, (φ m K).hom ≫ (ι'.app m).app (op K) = (ι.app m).app (op K) := by
    intro m K
    have h1 : inv (Subcomplex.toRange ((ι'.app m).app (op K))) ≫ (ι'.app m).app (op K) =
        (Subcomplex.range ((ι'.app m).app (op K))).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    simp only [φ, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Subcomplex.eqToIso_hom,
      Category.assoc, h1, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  have hK : ∀ (m : SegalGamma) (K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (f : K ⟶ K'),
      (Y.obj m).map f ≫ (φ m K'.unop).hom = (φ m K.unop).hom ≫ (Y'.obj m).map f := by
    intro m K K' f
    have := hm' m K'.unop
    rw [← cancel_mono ((ι'.app m).app (op K'.unop))]
    calc ((Y.obj m).map f ≫ (φ m K'.unop).hom) ≫ (ι'.app m).app (op K'.unop)
        = (Y.obj m).map f ≫ (ι.app m).app (op K'.unop) := by rw [Category.assoc, hφ]
      _ = (ι.app m).app (op K.unop) ≫ ((gammaAmbient V n).obj m).map f :=
        (ι.app m).naturality f
      _ = ((φ m K.unop).hom ≫ (ι'.app m).app (op K.unop)) ≫
            ((gammaAmbient V n).obj m).map f := by rw [hφ]
      _ = (φ m K.unop).hom ≫ (Y'.obj m).map f ≫ (ι'.app m).app (op K'.unop) := by
        rw [Category.assoc]
        exact congrArg (fun t => (φ m K.unop).hom ≫ t) ((ι'.app m).naturality f).symm
      _ = _ := (Category.assoc _ _ _).symm
  refine ⟨NatIso.ofComponents (fun m => NatIso.ofComponents (fun K => φ m K.unop) (hK m _ _)) ?_⟩
  intro m m' f
  ext K : 2
  have := hm' m' K.unop
  rw [← cancel_mono ((ι'.app m').app (op K.unop))]
  calc ((Y.map f).app K ≫ (φ m' K.unop).hom) ≫ (ι'.app m').app (op K.unop)
      = (Y.map f).app K ≫ (ι.app m').app (op K.unop) := by rw [Category.assoc, hφ]
    _ = (ι.app m).app (op K.unop) ≫ ((gammaAmbient V n).map f).app K :=
      congrArg (fun t => t.app K) (ι.naturality f)
    _ = ((φ m K.unop).hom ≫ (ι'.app m).app (op K.unop)) ≫
          ((gammaAmbient V n).map f).app K := by rw [hφ]
    _ = (φ m K.unop).hom ≫ (Y'.map f).app K ≫ (ι'.app m').app (op K.unop) := by
      rw [Category.assoc]
      exact congrArg (fun t => (φ m K.unop).hom ≫ t.app K) (ι'.naturality f).symm
    _ = _ := (Category.assoc _ _ _).symm

/-- Any two Morita `Γ`-objects of `q` are joined by a span of natural maps that are
Dwyer–Kan equivalences at every `⟨m⟩`: both are value-by-value completions of the same
`Γ`-object, which `q` determines up to natural isomorphism. -/
theorem exists_span_of_isMoritaGamma {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaGamma q n B) (h' : IsMoritaGamma q n B') :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ B) (g : W ⟶ B'),
      ∀ m, IsDwyerKanEquivalence (f.app m) ∧ IsDwyerKanEquivalence (g.app m) := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨-, -, Y', i', hY', hi'⟩ := h'
  obtain ⟨e⟩ := isAlgGamma_nonempty_iso q hY hY'
  exact ⟨_, i, Functor.whiskerRight e.hom (underlyingSegal (n + 1)) ≫ i', fun m =>
    ⟨(hi m).2.2, (hi' m).2.2.isIso_comp ((underlyingSegal (n + 1)).map (e.hom.app m))⟩⟩

/-! ### The trivial model: the identity of `N(Fin_*)` -/

/-- For the identity of `N(Fin_*)`, the trivial symmetric monoidal infinity-category, the
`Γ`-object of composite algebras is the constant `Γ`-object at the point: every power projects
isomorphically onto the base, and has exactly one algebra of each shape. -/
theorem isAlgGamma_id_const_point (n : ℕ) :
    IsAlgGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) :=
  HigherCat.isAlgGamma_id_const_point n

/-- For the identity of `N(Fin_*)`, the trivial symmetric monoidal infinity-category, the
Morita `Γ`-objects are the value-by-value completions of the constant `Γ`-object at the point:
a `Γ`-object is one exactly when it receives a natural map from the constant `Γ`-object at the
point that is a completion at every `⟨m⟩`. -/
theorem isMoritaGamma_id_iff (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaGamma (𝟙 NFin.{u}) n B ↔
      ∃ i : (Functor.const SegalGamma).obj
          (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) ⟶ B,
        ∀ m, IsCompletion (i.app m) := by
  constructor
  · rintro ⟨-, -, Y, i, hY, hi⟩
    obtain ⟨e⟩ := isAlgGamma_nonempty_iso _ (isAlgGamma_id_const_point n) hY
    have hterm : ∀ m k, Nonempty (Limits.IsTerminal ((Y.obj m).obj k)) := fun m k =>
      ⟨Limits.IsTerminal.ofIso stdSimplex.isTerminalObj₀ ((e.app m).app k)⟩
    have hiso := fun m => isIso_underlyingSegalCounit_of_isTerminal (n + 1) (Y.obj m) (hterm m)
    refine ⟨{ app := fun m => e.hom.app m ≫
                inv ((underlyingSegalCounit (n + 1)).app (Y.obj m)) ≫ i.app m
              naturality := fun m m' f => ?_ }, fun m => ?_⟩
    · have h1 := e.hom.naturality f
      have h2 : (underlyingSegal (n + 1)).map (Y.map f) ≫
          (underlyingSegalCounit (n + 1)).app (Y.obj m') =
          (underlyingSegalCounit (n + 1)).app (Y.obj m) ≫ Y.map f :=
        (underlyingSegalCounit (n + 1)).naturality (Y.map f)
      have h3 : (underlyingSegal (n + 1)).map (Y.map f) ≫ i.app m' = i.app m ≫ B.map f :=
        i.naturality f
      have key : Y.map f ≫ inv ((underlyingSegalCounit (n + 1)).app (Y.obj m')) =
          inv ((underlyingSegalCounit (n + 1)).app (Y.obj m)) ≫
            (underlyingSegal (n + 1)).map (Y.map f) := by
        rw [IsIso.comp_inv_eq, Category.assoc, h2, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (Y.map f), key]
      simp only [Category.assoc, h3]
    · exact ((hi m).isIso_comp _ (isNFoldSegal_of_forall_isTerminal (Y.obj m) (hterm m))).isIso_comp
        _ (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨stdSimplex.isTerminalObj₀⟩)
  · rintro ⟨i, hi⟩
    have hiso := isIso_underlyingSegalCounit_of_isTerminal (n + 1)
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))
      (fun _ => ⟨stdSimplex.isTerminalObj₀⟩)
    refine ⟨inferInstance,
      fun _ r h => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric_id r h,
      (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})),
      { app := fun m => (underlyingSegalCounit (n + 1)).app
          (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) ≫ i.app m
        naturality := fun m m' f => ?_ },
      isAlgGamma_id_const_point n,
      fun m => (hi m).isIso_comp _ (isNFoldSegal_underlyingSegal_of_isTerminal (n + 1) _
        fun _ => ⟨stdSimplex.isTerminalObj₀⟩)⟩
    have h1 : i.app m' = i.app m ≫ B.map f := (Category.id_comp _).symm.trans (i.naturality f)
    change (underlyingSegal (n + 1)).map (𝟙 _) ≫ _ ≫ i.app m' = (_ ≫ i.app m) ≫ B.map f
    rw [(underlyingSegal (n + 1)).map_id, Category.id_comp, Category.assoc, ← h1]

/-- A real example: for the identity of `N(Fin_*)`, the trivial symmetric monoidal
infinity-category, the constant `Γ`-object at the point is a Morita `Γ`-object: every power has
exactly one algebra, whose only bimodules and maps are identities. -/
theorem isMoritaGamma_id_const_point (n : ℕ) :
    IsMoritaGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) :=
  (isMoritaGamma_id_iff _).2
    ⟨𝟙 _, fun _ => (isCompletion_id_iff _).2 (isCompleteNFoldSegal_const_point (n + 1))⟩

/-- For the identity of `N(Fin_*)`, every value of a Morita `Γ`-object has an object to which
all its objects are equivalent: every power has only one algebra. -/
theorem exists_obj_forall_isEquivalentObj_of_isMoritaGamma_id
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma (𝟙 NFin.{u}) n B)
    (m : SegalGamma) : ∃ a : (B.obj m).Obj, ∀ x : (B.obj m).Obj, IsEquivalentObj (B.obj m) a x := by
  obtain ⟨i, hi⟩ := (isMoritaGamma_id_iff B).1 h
  refine ⟨objMap (i.app m) (stdSimplex.obj₀Equiv.symm 0), fun x => ?_⟩
  obtain ⟨b, hb⟩ := (hi m).exists_isEquivalentObj x
  have hb0 : b = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [hb0] at hb

/-- For the identity of `N(Fin_*)`, the constant `Γ`-object at the discrete simplicial set with
two points is not a Morita `Γ`-object, although its values are complete: its two objects are
not equivalent, and there is only one algebra. -/
theorem not_isMoritaGamma_id_const_two (n : ℕ) :
    ¬ IsMoritaGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) (discrete.obj (ULift.{u} Bool)))) := fun h => by
  obtain ⟨a, ha⟩ := exists_obj_forall_isEquivalentObj_of_isMoritaGamma_id h (0 : ℕ)
  have h1 : a = ULift.up false := eq_of_isEquivalentObj_const_discrete (ha (ULift.up false))
  have h2 : a = ULift.up true := eq_of_isEquivalentObj_const_discrete (ha (ULift.up true))
  exact Bool.false_ne_true (congrArg ULift.down (h1.symm.trans h2))

/-- For the identity of `N(Fin_*)`, the constant `Γ`-object at the empty simplicial set is not
a Morita `Γ`-object: the algebra gives an object. -/
theorem not_isMoritaGamma_id_const_bot (n : ℕ) :
    ¬ IsMoritaGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const
      (n + 1) ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))) := fun h => by
  obtain ⟨a, -⟩ := exists_obj_forall_isEquivalentObj_of_isMoritaGamma_id h (0 : ℕ)
  exact a.2.elim

/-! ### Set-valued symmetric monoidal structures: the powers computed -/

section Elements

open SymmetricMonoidalSanity

/-- For a functor `G` from pointed finite sets to sets, the value at `⟨m⟩` of a Morita
`Γ`-object of the nerve of the category of elements of `G` is a Morita category of every `p`
that comes from the nerve of the category of elements of a functor `F` isomorphic to
`⟨k⟩ ↦ G(⟨m⟩ ∧ ⟨k⟩)`, when the latter is a symmetric monoidal infinity-category: the `m`-th
power is computed, and nothing is assumed of it. -/
theorem isHigherMoritaCategory_obj_of_isMoritaGamma_elements (G F : FinPtd.{u} ⥤ Type u)
    (m : SegalGamma)
    (e : (Functor.curry.obj FinPtd.smash.{u}).obj (FinPtd.ofGamma.{u}.obj m) ⋙ G ≅ F)
    (hF : InfinityCat.IsSymmetricMonoidal (C := nerve F.Elements)
      (nerveMap (CategoryOfElements.π F)))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaGamma (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) n B)
    {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaOfSymmetric (V := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) p) :
    IsHigherMoritaCategory p (B.obj m) := by
  obtain ⟨Y, i, hY, hi⟩ := exists_isCompletion_obj_of_isMoritaGamma _ h m
  obtain ⟨ε, hε⟩ := DeltaOfSymmetricSanity.exists_iso_comp_eq
    (isDeltaOfSymmetric_deltaPower_of_iso G n m e) hp
  refine ⟨DeltaOfSymmetricSanity.isDeltaMonoidal hF hp, fun k D r hr => ?_,
    Y, i, (isAlgUple_iff_of_iso_over ε hε Y).1 hY, hi⟩
  obtain ⟨t, sq⟩ := hp
  obtain ⟨-, t', sq'⟩ := id hr
  exact hasGoodRelativeTensorProducts_of_isPullback_elements F (sq'.paste_horiz sq)
    (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr)

/-- For a functor `G` from pointed finite sets to sets, the value at `⟨1⟩` of a Morita
`Γ`-object of the nerve of the category of elements of `G` is a Morita category of every
infinity-category with `n` compatible tensor products that comes from it: the first power is
the symmetric monoidal infinity-category itself. -/
theorem isHigherMoritaCategory_obj_one_of_isMoritaGamma_elements (G : FinPtd.{u} ⥤ Type u)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaGamma (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) n B)
    {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaOfSymmetric (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) p) :
    IsHigherMoritaCategory p (B.obj (1 : ℕ)) :=
  isHigherMoritaCategory_obj_of_isMoritaGamma_elements G G (1 : ℕ)
    (Functor.isoWhiskerRight FinPtd.oneSmashIso.{u} G ≪≫ Functor.leftUnitor G)
    (isSymmetricMonoidal_of_isMoritaGamma _ h) h hp

/-- For a commutative monoid `M`, the value at `⟨m⟩` of a Morita `Γ`-object of the symmetric
monoidal infinity-category of `M` is a Morita category of every infinity-category with `n`
compatible tensor products that comes from the symmetric monoidal infinity-category of the
commutative monoid `M^m`: the `m`-th power of `M`. -/
theorem isHigherMoritaCategory_obj_of_isMoritaGamma_monoid (M : Type u) [CommMonoid M] (m : ℕ)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) n B)
    {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaOfSymmetric (V := nerve (monoidFunctor (Fin m → M)).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor (Fin m → M)))) p) :
    IsHigherMoritaCategory p (B.obj m) :=
  isHigherMoritaCategory_obj_of_isMoritaGamma_elements (monoidFunctor M) (monoidFunctor (Fin m → M))
    m (monoidPowerIso M (FinPtd.ofGamma.{u}.obj m)) (isSymmetricMonoidal_monoid (Fin m → M)) h hp

end Elements

/-! ### A model with a tensor product: a commutative monoid, no tensor products used -/

section Monoid

open SymmetricMonoidalSanity

/-- With no tensor products used to form algebras (`n = 0`), an algebra of a power is an
object.  If `q` is a symmetric monoidal infinity-category with good relative tensor products
each of whose powers is isomorphic to the nerve of a partial order, the functor sending `⟨m⟩`
to the `m`-th power of `q` with discrete levels, and a map of `Γ` to the map between the
powers, is a Morita `Γ`-object of `q`. -/
theorem isMoritaGamma_discreteSpace_deltaPower (hq : InfinityCat.IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (h : ∀ m : SegalGamma, ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (deltaPower q 0 m : SSet.{u}))) :
    IsMoritaGamma q 0 (deltaPowerFunctor q 0 ⋙ discreteSpace) := by
  have hc : ∀ m : SegalGamma,
      IsCompleteNFoldSegal (discreteSpace.obj (deltaPower q 0 m : SSet.{u})) := fun m => by
    obtain ⟨P, _, ⟨e⟩⟩ := h m
    exact (isCompleteNFoldSegal_ofSimplicial_iff ((deltaPower q 0 m : SSet.{u}) ⋙ discrete)).2
      ((isCompleteSegalSpace_nerve_partialOrder P).of_iso (Functor.isoWhiskerRight e discrete))
  exact ⟨hq, hg, deltaPowerFunctor q 0 ⋙ discreteSpace, 𝟙 _,
    isAlgGamma_discreteSpace_deltaPower q h,
    fun m => (isCompletion_id_iff _).2 (hc m)⟩

/-- A real example with a tensor product that is not trivial: a functor `G` from pointed
finite sets to sets whose nerve of the category of elements is a symmetric monoidal
infinity-category, with no tensor products used to form algebras (`n = 0`).  The functor
sending `⟨m⟩` to the `m`-th power with discrete levels, whose objects are the elements of
`G(⟨m⟩ ∧ ⟨1⟩)`, and a map of `Γ` to the map between the powers, is a Morita `Γ`-object. -/
theorem isMoritaGamma_elements_zero (G : FinPtd.{u} ⥤ Type u)
    (hG : InfinityCat.IsSymmetricMonoidal (C := nerve G.Elements)
      (nerveMap (CategoryOfElements.π G))) :
    IsMoritaGamma (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0
      (deltaPowerFunctor (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0 ⋙
        discreteSpace) :=
  isMoritaGamma_discreteSpace_deltaPower _ hG
    (fun D r hr => by
      obtain ⟨t, sq⟩ := id hr
      exact hasGoodRelativeTensorProducts_of_isPullback_elements G sq
        (DeltaOfSymmetricSanity.isDeltaMonoidal hG hr))
    (exists_partialOrder_iso_deltaPower_elements G)

/-- A real example with a tensor product that is not trivial: a commutative monoid `M`, with
no tensor products used to form algebras (`n = 0`).  The functor sending `⟨m⟩` to the `m`-th
power of the symmetric monoidal infinity-category of `M` with discrete levels, whose objects
are the families of `m` elements of `M`, and a map of `Γ` to the map between the powers, is a
Morita `Γ`-object. -/
theorem isMoritaGamma_monoid_zero (M : Type u) [CommMonoid M] :
    IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) :=
  isMoritaGamma_elements_zero (monoidFunctor M) (isSymmetricMonoidal_monoid M)

/-- The maps of the example: for a functor `G` from pointed finite sets to sets whose nerve of
the category of elements is a symmetric monoidal infinity-category, with no tensor products
used to form algebras (`n = 0`), there is a Morita `Γ`-object whose objects at `⟨m⟩` are the
elements of `G⟨m⟩` and whose map induced by a map `f` of `Γ` is, on objects, the map `G(f)`. -/
theorem exists_isMoritaGamma_elements_objEquiv (G : FinPtd.{u} ⥤ Type u)
    (hG : InfinityCat.IsSymmetricMonoidal (C := nerve G.Elements)
      (nerveMap (CategoryOfElements.π G))) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1))
      (e : ∀ m : SegalGamma, (B.obj m).Obj ≃ G.obj (FinPtd.ofGamma.{u}.obj m)),
      IsMoritaGamma (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0 B ∧
        ∀ (m m' : SegalGamma) (f : m ⟶ m') (x : (B.obj m).Obj),
          e m' (objMap (B.map f) x) = G.map (FinPtd.ofGamma.{u}.map f) (e m x) := by
  obtain ⟨e, he⟩ := exists_vertexEquiv_deltaPower G
  exact ⟨deltaPowerFunctor (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0 ⋙
    discreteSpace, fun m => e m, isMoritaGamma_elements_zero G hG, fun m m' f x => he m m' f x⟩

/-- The map `⟨2⟩ ⟶ ⟨1⟩` of `Γ` that sends `1` and `2` to `1`. -/
def foldGamma : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j => (if j.val = 0 then 0 else 1 : Fin _)
      map_point := rfl }

/-- The map of pointed finite sets given by the map `⟨2⟩ ⟶ ⟨1⟩` of `Γ` that sends `1` and `2`
to `1` is the fold map. -/
theorem ofGamma_map_foldGamma : FinPtd.ofGamma.{u}.map foldGamma = FinPtd.fold 2 := by
  funext i
  fin_cases i <;> rfl

/-- A real example with its tensor product: for a commutative monoid `M`, with no tensor
products used to form algebras (`n = 0`), there is a Morita `Γ`-object whose objects at `⟨m⟩`
are the families of `m` elements of `M`, whose map induced by a map `f` of `Γ` multiplies, on
objects, the entries over the fibres of `f`, and whose map induced by the map `⟨2⟩ ⟶ ⟨1⟩`
sending `1` and `2` to `1` is the multiplication of `M`. -/
theorem exists_isMoritaGamma_monoid_objEquiv (M : Type u) [CommMonoid M] :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1))
      (e : ∀ m : ℕ, (B.obj m).Obj ≃ (Fin m → M)),
      IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 B ∧
        (∀ (m m' : ℕ) (f : @Quiver.Hom SegalGamma _ m m') (x : (B.obj m).Obj),
          e m' (objMap (B.map f) x) =
            (monoidFunctor M).map (FinPtd.ofGamma.{u}.map f) (e m x)) ∧
        ∀ x : (B.obj (2 : ℕ)).Obj,
          e 1 (objMap (B.map foldGamma) x) 0 = e 2 x 0 * e 2 x 1 := by
  obtain ⟨B, e, hB, he⟩ := exists_isMoritaGamma_elements_objEquiv (monoidFunctor M)
    (isSymmetricMonoidal_monoid M)
  refine ⟨B, fun m => e m, hB, fun m m' f x => he m m' f x, fun x => ?_⟩
  refine (congrFun (he (2 : ℕ) (1 : ℕ) foldGamma x) (0 : Fin 1)).trans ?_
  rw [ofGamma_map_foldGamma]
  exact monoidFunctor_map_fold_two M _ 0

/-- A real example with one multiplication, in which bimodules are composed by a relative
tensor product that is not trivial.  For a commutative monoid `M` whose only invertible element
is the unit there is a Morita `Γ`-object `B` of `M` for `n = 1` in which `B⟨k⟩` has exactly one
object; its 1-morphisms are the families of `k` elements of `M`, its composable pairs are the
pairs of families, and the composite of a pair, its middle face, is the product of its two
entries. -/
theorem exists_isMoritaGamma_monoid_one (M : Type u) [CommMonoid M]
    (hM : ∀ x : M, IsUnit x → x = 1) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 1 B ∧
      ∀ k : ℕ, Nonempty (Unique (B.obj k).Obj) ∧
        ∃ (e₁ : (((B.obj k).slice 0 (zeroIndex 2)) _⦋1⦌) _⦋0⦌ ≃ (Fin k → M))
          (e₂ : (((B.obj k).slice 0 (zeroIndex 2)) _⦋2⦌) _⦋0⦌ ≃ (Fin k → M) × (Fin k → M)),
          ∀ t : (((B.obj k).slice 0 (zeroIndex 2)) _⦋2⦌) _⦋0⦌,
            e₁ ((((B.obj k).slice 0 (zeroIndex 2)).δ 2).app (op ⦋0⦌) t) = (e₂ t).1 ∧
            e₁ ((((B.obj k).slice 0 (zeroIndex 2)).δ 0).app (op ⦋0⦌) t) = (e₂ t).2 ∧
            e₁ ((((B.obj k).slice 0 (zeroIndex 2)).δ 1).app (op ⦋0⦌) t) =
              (e₂ t).1 * (e₂ t).2 :=
  ⟨elementsGamma (monoidFunctor M) 1, isMoritaGamma_elementsGamma_monoid_one M hM,
    fun k => ⟨nonempty_unique_obj_elementsGamma_monoid M k,
      exists_equiv_slice_elementsGamma_monoid M k⟩⟩

/-- The natural numbers with multiplication, whose only invertible element is `1`, have a
Morita `Γ`-object with one multiplication: their delooping. -/
theorem exists_isMoritaGamma_nat_one :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1),
      IsMoritaGamma (V := nerve (monoidFunctor ℕ).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor ℕ))) 1 B :=
  ⟨_, (exists_isMoritaGamma_monoid_one ℕ fun _ hx => Nat.isUnit_iff.1 hx).choose_spec.1⟩

/-- A real example for every number of multiplications, so also with bimodules between
bimodules: for a commutative monoid `M` whose only invertible element is the unit the iterated
delooping is a Morita `Γ`-object of `M`.  In each of the `n` directions, with every other index
before the last equal to `[1]`, the edges are the families of `k` elements of `M` and composites
are products; with at least one multiplication there is one object. -/
theorem exists_isMoritaGamma_monoid (M : Type u) [CommMonoid M]
    (hM : ∀ x : M, IsUnit x → x = 1) (n : ℕ) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1),
      IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) n B ∧
      (0 < n → ∀ k : ℕ, Nonempty (Unique (B.obj k).Obj)) ∧
      ∀ (k : ℕ) (i : Fin n) (K : Fin (n + 1) → SimplexCategory),
        (∀ j : Fin n, j ≠ i → (K j.castSucc).len = 1) →
        ∃ (e₁ : (((B.obj k).slice i.castSucc K) _⦋1⦌) _⦋0⦌ ≃ (Fin k → M))
          (e₂ : (((B.obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌ ≃ (Fin k → M) × (Fin k → M)),
          ∀ t : (((B.obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌,
            e₁ ((((B.obj k).slice i.castSucc K).δ 2).app (op ⦋0⦌) t) = (e₂ t).1 ∧
            e₁ ((((B.obj k).slice i.castSucc K).δ 0).app (op ⦋0⦌) t) = (e₂ t).2 ∧
            e₁ ((((B.obj k).slice i.castSucc K).δ 1).app (op ⦋0⦌) t) =
              (e₂ t).1 * (e₂ t).2 :=
  ⟨elementsGamma (monoidFunctor M) n, isMoritaGamma_elementsGamma_monoid M n hM,
    fun hn k => nonempty_unique_obj_elementsGamma_monoid_pos M hn k,
    exists_equiv_slice_elementsGamma_monoid_castSucc M⟩

/-- With one multiplication, every Morita `Γ`-object of a commutative monoid `M`, whatever its
invertible elements, is a value-by-value completion of the delooping of the powers of `M`: the
unit is the only algebra, the elements are the bimodules, and they are composed by the
product. -/
theorem exists_isCompletion_of_isMoritaGamma_monoid_one (M : Type u) [CommMonoid M]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (h : IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) 1 B) :
    ∃ i : elementsGamma (monoidFunctor M) 1 ⋙ underlyingSegal (1 + 1) ⟶ B,
      ∀ k, IsCompletion (i.app k) := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨e⟩ := isAlgGamma_nonempty_iso _ hY (isAlgGamma_elementsGamma_monoid M 1)
  exact ⟨Functor.whiskerRight e.inv (underlyingSegal (1 + 1)) ≫ i, fun k =>
    (hi k).isIso_comp ((underlyingSegal (1 + 1)).map (e.inv.app k))
      ((hi k).1.of_iso ((underlyingSegal (1 + 1)).mapIso (e.app k)))⟩

end Monoid

/-! ### A model whose total space is not discrete: the truth values with disjunction -/

section TruthValues

/-- The total space of the truth values, the nerve of the category of finite families of
propositions, is not discrete over the pointed finite sets: the implication from the false
proposition to the true one, over the identity of `{*, 1}`, is an edge that is not
coCartesian. -/
theorem exists_not_isCoCartesianEdge_truthValues :
    ∃ e : (nerve PropFam.{u}) _⦋1⦌, ¬ IsCoCartesianEdge PropFam.proj.{u} e := by
  let f : (PropFam.of.{u} fun _ : Fin 1 => False) ⟶ PropFam.of fun _ : Fin 1 => True :=
    ⟨some, fun _ _ _ h => h.elim⟩
  refine ⟨ComposableArrows.mk₁ f, fun h => ?_⟩
  obtain ⟨_, _, ha⟩ := ((PropFam.isCoCartesianEdge_iff f).1 h 0).1 trivial
  exact ha

/-- A real example whose total space is not discrete: the truth values, with disjunction as
tensor product, and no tensor products used to form algebras (`n = 0`).  The functor sending
`⟨m⟩` to the `m`-th power with discrete levels, and a map of `Γ` to the map between the
powers, is a Morita `Γ`-object. -/
theorem isMoritaGamma_truthValues_zero :
    IsMoritaGamma PropFam.proj.{u} 0 (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) :=
  isMoritaGamma_discreteSpace_deltaPower _ PropFam.isSymmetricMonoidal_proj
    (fun _ _ hr => PropFam.hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hr)
    PropFam.exists_partialOrder_iso_deltaPower_proj

/-- The example with its values and its tensor product: the projection of the truth values has
an edge that is not coCartesian, and, with no tensor products used to form algebras (`n = 0`),
there is a Morita `Γ`-object of the truth values whose objects at `⟨m⟩` are the families of
`m` truth values, whose map induced by a map `f` of `Γ` takes, on objects, the disjunctions
over the fibres of `f`, and whose map induced by the map `⟨2⟩ ⟶ ⟨1⟩` sending `1` and `2` to
`1` is the disjunction.  In particular it has exactly one object at `⟨0⟩`. -/
theorem exists_isMoritaGamma_truthValues_objEquiv :
    (∃ e : (nerve PropFam.{u}) _⦋1⦌, ¬ IsCoCartesianEdge PropFam.proj.{u} e) ∧
      ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1))
        (e : ∀ m : ℕ, (B.obj m).Obj ≃ (Fin m → Prop)),
        IsMoritaGamma PropFam.proj.{u} 0 B ∧
          (∀ (m m' : ℕ) (f : @Quiver.Hom SegalGamma _ m m') (x : (B.obj m).Obj) (j : Fin m'),
            e m' (objMap (B.map f) x) j ↔
              ∃ i, FinPtd.ofGamma.{u}.map f i = some j ∧ e m x i) ∧
          ∀ x : (B.obj (2 : ℕ)).Obj,
            e 1 (objMap (B.map foldGamma) x) 0 ↔ e 2 x 0 ∨ e 2 x 1 := by
  obtain ⟨e, he⟩ := PropFam.exists_vertexEquiv_deltaPower_proj.{u}
  refine ⟨exists_not_isCoCartesianEdge_truthValues,
    deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace, fun m => e m,
    isMoritaGamma_truthValues_zero, fun m m' f x j => he m m' f x j, fun x => ?_⟩
  refine (he 2 1 foldGamma x 0).trans ?_
  rw [ofGamma_map_foldGamma.{u, u}]
  constructor
  · rintro ⟨i, -, hi⟩
    exact Fin.exists_fin_two.1 ⟨i, hi⟩
  · intro h
    obtain ⟨i, hi⟩ := Fin.exists_fin_two.2 h
    exact ⟨i, rfl, hi⟩

/-- For the truth values, with no tensor products used to form algebras, the value at `⟨0⟩` of
every Morita `Γ`-object has an object to which all its objects are equivalent: the `0`-th
power of the truth values has exactly one object, the family of no truth values. -/
theorem exists_obj_forall_isEquivalentObj_zero_of_isMoritaGamma_truthValues
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (h : IsMoritaGamma PropFam.proj.{u} 0 B) :
    ∃ a : (B.obj (0 : ℕ)).Obj, ∀ x : (B.obj (0 : ℕ)).Obj,
      IsEquivalentObj (B.obj (0 : ℕ)) a x := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨e⟩ := isAlgGamma_nonempty_iso _ hY
    (isAlgGamma_discreteSpace_deltaPower PropFam.proj.{u}
      PropFam.exists_partialOrder_iso_deltaPower_proj)
  obtain ⟨ev, -⟩ := PropFam.exists_vertexEquiv_deltaPower_proj.{u}
  have h3 : ∀ c : (Y.obj (0 : ℕ)).Obj,
      objMap (e.inv.app (0 : ℕ)) (objMap (e.hom.app (0 : ℕ)) c) = c := fun c =>
    congrArg (fun φ : Y.obj (0 : ℕ) ⟶ Y.obj (0 : ℕ) => objMap φ c) (e.hom_inv_id_app (0 : ℕ))
  have hsub : ∀ b b' : (Y.obj (0 : ℕ)).Obj, b = b' := fun b b' => by
    have h1 : objMap (e.hom.app (0 : ℕ)) b = objMap (e.hom.app (0 : ℕ)) b' :=
      (ev 0).injective (Subsingleton.elim _ _)
    have h2 := congrArg (objMap (e.inv.app (0 : ℕ))) h1
    rwa [h3, h3] at h2
  refine ⟨objMap (i.app (0 : ℕ)) (objMap (e.inv.app (0 : ℕ)) ((ev 0).symm fun k => k.elim0)),
    fun x => ?_⟩
  obtain ⟨b, hb⟩ := (hi (0 : ℕ)).exists_isEquivalentObj x
  rwa [hsub b (objMap (e.inv.app (0 : ℕ)) ((ev 0).symm fun k => k.elim0))] at hb

end TruthValues

end MoritaGammaSanity

end HigherCat
