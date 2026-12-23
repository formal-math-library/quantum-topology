import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.InfinityCat.FiniteCoproducts
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.CoproductsOnly
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.DiscretisationCoproducts
import Canon.Lemmas.InfinityCat.FiniteColimitsNerve
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Tests for finite coproducts

In the nerve of a preorder a finite coproduct is a least upper bound of a finite set, the empty
set included. The natural numbers have them and lack the least upper bound of the set of all
numbers; an antichain of two elements lacks the empty one, and two incomparable elements above a
least element lack a binary one. A monotone map preserves finite coproducts exactly when it
preserves the least upper bounds of finite sets.

For ordinary categories and functors the notions are the usual ones. Free groups, the components
of spaces, left adjoints and the Yoneda embedding in the presheaves that preserve finite products
preserve finite coproducts; the underlying sets of groups, the Yoneda embedding in all presheaves
and the square of maps of natural numbers do not.
-/

namespace InfinityCat

namespace FiniteCoproductsSanity

universe u

open CategoryTheory Simplicial SSet Opposite

/-- A finite simplicial set has finitely many vertices. -/
theorem finite_vertices (K : SSet.{u}) [K.Finite] : _root_.Finite (K _⦋0⦌) :=
  Finite.of_injective (fun v => SSet.N.mk (X := K) v (by rw [SSet.nondegenerate_zero]; trivial))
    fun v v' e => (SSet.S.ext_iff v v').1 (congrArg SSet.N.toS e)

/-- The constant simplicial set on a type has dimension less than one. -/
theorem hasDimensionLT_one_const (S : Type u) :
    (DiscreteDiagram.sset S).HasDimensionLT 1 := ⟨fun n hn ↦ by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have : Epi ((⦋n⦌ : SimplexCategory).const ⦋0⦌ 0) := by
    rw [SimplexCategory.epi_iff_surjective]
    exact fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  rw [mem_degenerate_iff]
  exact ⟨0, hn, (⦋n⦌ : SimplexCategory).const ⦋0⦌ 0, inferInstance, x, rfl⟩⟩

/-- The constant simplicial set on a finite type is finite. -/
theorem finite_const (S : Type u) [_root_.Finite S] : (DiscreteDiagram.sset S).Finite := by
  have := hasDimensionLT_one_const S
  have hfin (i : ℕ) : _root_.Finite ((DiscreteDiagram.sset S) _⦋i⦌) :=
    (inferInstance : _root_.Finite S)
  exact finite_of_hasDimensionLT _ 1 fun i _ ↦ inferInstance

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The nerve of a preorder has finite coproducts exactly when every finite set of elements,
the empty one included, has a least upper bound. -/
theorem hasFiniteCoproducts_nerve_iff :
    HasFiniteCoproducts (nerve P) ↔ ∀ S : Set P, S.Finite → ∃ b, IsLUB S b := by
  constructor
  · intro h S hS
    have : _root_.Finite S := hS
    have := finite_const S
    have := hasDimensionLT_one_const S
    obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff _).1
      (h (DiscreteDiagram.sset S) (NerveColimit.setDiagram S))
    exact ⟨b, by rwa [NerveColimit.range_setDiagram S] at hb⟩
  · intro h K _ _ p
    have := finite_vertices K
    exact (NerveColimit.exists_isColimitCocone_iff p).2 (h _ (Set.finite_range _))

/-- A monotone map preserves finite coproducts exactly when it preserves the least upper bound
of every finite set that has one, the empty set included. -/
theorem preservesFiniteCoproducts_nerveMap_iff {f : P → Q} (hf : Monotone f) :
    PreservesFiniteCoproducts (nerveMap hf.functor) ↔
      ∀ (S : Set P) (b : P), S.Finite → IsLUB S b → IsLUB (f '' S) (f b) := by
  constructor
  · intro h S b hS hb
    have : _root_.Finite S := hS
    have := finite_const S
    have := hasDimensionLT_one_const S
    have hr := NerveColimit.range_setDiagram S
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound (NerveColimit.setDiagram S) b
      fun k => hb.1 (hr.subset ⟨k, rfl⟩)
    have hcc : SSet.IsColimitCocone c :=
      (isColimitCocone_nerve_iff_isLUB _ c).2 (by rw [hc, hr]; exact hb)
    have h' := (mapsToColimit_nerve_iff_isLUB _ _ c).1 (h _ _ c hcc)
    change IsLUB (Set.range (f ∘ fun k : (DiscreteDiagram.sset S) _⦋0⦌ =>
      nerveEquiv ((NerveColimit.setDiagram S).app _ k))) (f (nerveEquiv (coconeApex c))) at h'
    rwa [Set.range_comp, hr, hc] at h'
  · intro h K _ _ p c hc
    have := finite_vertices K
    rw [mapsToColimit_nerve_iff_isLUB]
    change IsLUB (Set.range (f ∘ fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)))
      (f (nerveEquiv (coconeApex c)))
    rw [Set.range_comp]
    exact h _ _ (Set.finite_range _) ((isColimitCocone_nerve_iff_isLUB p c).1 hc)

end Preorder

/-- The natural numbers have finite coproducts, the largest of finitely many numbers. -/
theorem hasFiniteCoproducts_nat : HasFiniteCoproducts (nerve ℕ) := by
  refine hasFiniteCoproducts_nerve_iff.2 fun S hS => ⟨hS.toFinset.sup id, fun x hx => ?_, ?_⟩
  · exact Finset.le_sup (f := id) (hS.mem_toFinset.2 hx)
  · exact fun b hb => Finset.sup_le fun x hx => hb (hS.mem_toFinset.1 hx)

/-- The natural numbers have finite coproducts, but the set of all of them has no least upper
bound: some discrete diagram that is not finite has no colimit. -/
theorem exists_discrete_diagram_without_colimit_nat :
    ∃ (K : SSet.{0}) (_ : K.HasDimensionLT 1) (p : K ⟶ nerve ℕ),
      ∀ c : (coconeSpace p) _⦋0⦌, ¬ SSet.IsColimitCocone c := by
  refine ⟨_, hasDimensionLT_one_const _, NerveColimit.setDiagram (Set.univ : Set ℕ),
    fun c hc => ?_⟩
  have h := (isColimitCocone_nerve_iff_isLUB _ c).1 hc
  rw [NerveColimit.range_setDiagram] at h
  exact absurd (h.1 (Set.mem_univ (nerveEquiv (coconeApex c) + 1))) (Nat.not_succ_le_self _)

/-- Two incomparable elements. -/
abbrev TwoPoints : Type :=
  {x : Fin 2 × Fin 2 // x = (0, 1) ∨ x = (1, 0)}

/-- An antichain of two elements has no coproduct of the empty family: it has no least element. -/
theorem not_hasFiniteCoproducts_twoPoints : ¬ HasFiniteCoproducts (nerve TwoPoints) := by
  intro h
  obtain ⟨b, hb⟩ := hasFiniteCoproducts_nerve_iff.1 h ∅ Set.finite_empty
  have h1 := hb.2 (show (⟨(0, 1), Or.inl rfl⟩ : TwoPoints) ∈ _ by simp)
  have h2 := hb.2 (show (⟨(1, 0), Or.inr rfl⟩ : TwoPoints) ∈ _ by simp)
  obtain ⟨b, rfl | rfl⟩ := b <;>
    simp [Subtype.mk_le_mk, Prod.mk_le_mk] at h1 h2

/-- The integers have the greatest of every nonempty finite family and no coproduct of the empty
one. -/
theorem not_hasFiniteCoproducts_int : ¬ HasFiniteCoproducts (nerve ℤ) := by
  intro h
  obtain ⟨b, hb⟩ := hasFiniteCoproducts_nerve_iff.1 h ∅ Set.finite_empty
  have h' : b ≤ b - 1 := hb.2 (by simp)
  omega

/-- Two incomparable elements above a least one. -/
abbrev Fork : Type :=
  {x : Fin 2 × Fin 2 // x ≠ (1, 1)}

/-- The two incomparable elements above a least one have no coproduct, although the empty family
has one. -/
theorem not_hasFiniteCoproducts_fork :
    (∃ b : Fork, IsLUB ∅ b) ∧ ¬ HasFiniteCoproducts (nerve Fork) := by
  refine ⟨⟨⟨(0, 0), by decide⟩, by simp, fun x _ => ⟨Fin.zero_le _, Fin.zero_le _⟩⟩, fun h => ?_⟩
  obtain ⟨⟨⟨b₁, b₂⟩, hne⟩, hb⟩ := hasFiniteCoproducts_nerve_iff.1 h
    {⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩} (Set.toFinite _)
  have h1 : (0, 1) ≤ (b₁, b₂) := hb.1 (Set.mem_insert (⟨(0, 1), by decide⟩ : Fork) _)
  have h2 : (1, 0) ≤ (b₁, b₂) :=
    hb.1 (Set.mem_insert_of_mem _ (Set.mem_singleton (⟨(1, 0), by decide⟩ : Fork)))
  obtain ⟨-, h1'⟩ := Prod.mk_le_mk.1 h1
  obtain ⟨h2', -⟩ := Prod.mk_le_mk.1 h2
  exact hne (Prod.ext (le_antisymm (Fin.le_last _) h2') (le_antisymm (Fin.le_last _) h1'))

/-- The four pairs of truth values. -/
abbrev Square : Type :=
  {_x : Fin 2 × Fin 2 // True}

/-- The conjunction of two truth values, as a map to the chain `0 < 1`. -/
def conj (x : Square) : Fin 2 :=
  min x.1.1 x.1.2

/-- The conjunction is monotone. -/
theorem monotone_conj : Monotone conj :=
  fun _ _ h => min_le_min h.1 h.2

/-- The conjunction keeps the least element and does not preserve binary coproducts. -/
theorem not_preservesFiniteCoproducts_conj :
    conj ⟨(0, 0), trivial⟩ = 0 ∧ ¬ PreservesFiniteCoproducts (nerveMap monotone_conj.functor) := by
  refine ⟨rfl, fun h => ?_⟩
  have hl : IsLUB ({⟨(0, 1), trivial⟩, ⟨(1, 0), trivial⟩} : Set Square) ⟨(1, 1), trivial⟩ := by
    refine ⟨fun x _ => ⟨Fin.le_last _, Fin.le_last _⟩, fun b hb => ?_⟩
    exact ⟨(hb (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1, (hb (Set.mem_insert _ _)).2⟩
  have h' := ((preservesFiniteCoproducts_nerveMap_iff monotone_conj).1 h) _ _ (Set.toFinite _) hl
  have : (1 : Fin 2) ≤ 0 := h'.2 (by rintro _ ⟨x, rfl | rfl, rfl⟩ <;> decide)
  exact absurd this (by decide)

/-- The constant map at the greatest element of `0 < 1` does not preserve the empty coproduct,
although it preserves every nonempty one. -/
theorem not_preservesFiniteCoproducts_const_one :
    ¬ PreservesFiniteCoproducts (nerveMap (monotone_const (α := Fin 2) (c := (1 : Fin 2))).functor) := by
  intro h
  have h' := ((preservesFiniteCoproducts_nerveMap_iff monotone_const).1 h) ∅ 0 Set.finite_empty
    ⟨by simp, fun x _ => Fin.zero_le _⟩
  rw [Set.image_empty] at h'
  exact absurd (h'.2 (show (0 : Fin 2) ∈ upperBounds ∅ by simp)) (by decide)

/-- The identity preserves finite coproducts. -/
theorem preservesFiniteCoproducts_id (X : SSet.{u}) : PreservesFiniteCoproducts (𝟙 X) := by
  intro K _ _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- Maps that preserve finite coproducts compose. -/
theorem preservesFiniteCoproducts_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : PreservesFiniteCoproducts F) (hG : PreservesFiniteCoproducts G) :
    PreservesFiniteCoproducts (F ≫ G) := fun K _ _ p c hc => by
  obtain ⟨c₁, h₁, h₂, h₃⟩ := hF K p c hc
  obtain ⟨c₂, h₄, h₅, h₆⟩ := hG K _ c₁ h₃
  refine ⟨c₂, h₄.trans (congrArg _ h₁), h₅.trans ((congrArg _ h₂).trans ?_), h₆⟩
  simp only [Functor.map_comp, NatTrans.comp_app]
  rfl

/-- Finite products are the finite coproducts of the opposite. -/
theorem hasFiniteProducts_iff (X : SSet.{u}) :
    SSet.HasFiniteProducts X ↔ HasFiniteCoproducts X.op :=
  Iff.rfl

/-- A map preserves finite products exactly when its opposite preserves finite coproducts. -/
theorem preservesFiniteProducts_iff {X Y : SSet.{u}} (F : X ⟶ Y) :
    SSet.PreservesFiniteProducts F ↔ PreservesFiniteCoproducts (SSet.opFunctor.map F) :=
  Iff.rfl

section Category

universe v w

open CategoryTheory.Limits

/-- The discrete category on `n` objects, in the universes of another category. -/
abbrev Points (n : ℕ) : Type w :=
  shapeCopy.{v, w} (Discrete (Fin n))

/-- The nerve of a discrete category is the discrete simplicial set on its objects. -/
def pointsIso (n : ℕ) :
    DiscreteDiagram.sset (ULift.{max w v} (Fin n)) ≅ (nerve (Points.{v, w} n) : SSet.{max w v}) :=
  NatIso.ofComponents (fun d => Equiv.toIso
    { toFun := fun s => ((Functor.const (Fin (d.unop.len + 1))).obj
        (⟨⟨s.down⟩⟩ : Points.{v, w} n) : ComposableArrows (Points.{v, w} n) d.unop.len)
      invFun := fun x => ⟨((x : ComposableArrows (Points.{v, w} n) d.unop.len).obj 0).down.as⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by
        have := isThin_shapeCopy.{v, w} (Discrete (Fin n))
        refine nerve.ext_of_isThin (funext fun i => ULift.ext _ _ (Discrete.ext ?_))
        exact Discrete.eq_of_hom ((x : ComposableArrows (Points.{v, w} n) d.unop.len).map
          (homOfLE (Fin.zero_le i))).hom.down })
    fun _ => rfl

instance (n : ℕ) : (nerve (Points.{v, w} n)).Finite :=
  have := finite_const (ULift.{max w v} (Fin n))
  SSet.finite_of_iso (pointsIso.{v, w} n)

instance (n : ℕ) : (nerve (Points.{v, w} n)).HasDimensionLT 1 :=
  have := hasDimensionLT_one_const (ULift.{max w v} (Fin n))
  SSet.hasDimensionLT_of_mono (pointsIso.{v, w} n).inv 1

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

/-- The nerve of a category has finite coproducts exactly when the category has them. -/
theorem hasFiniteCoproducts_nerve_iff_category :
    HasFiniteCoproducts (nerve D) ↔ Limits.HasFiniteCoproducts D := by
  have h (n : ℕ) : HasColimitsOfShape (nerve (Points.{v, max u v} n)) (nerve D) ↔
      Limits.HasColimitsOfShape (Discrete (Fin n)) D :=
    hasColimitsOfShape_nerve_nerve_iff.trans
      ⟨fun _ => hasColimitsOfShape_of_equivalence (shapeCopyEquiv.{v, max u v} _),
        fun _ => hasColimitsOfShape_of_equivalence (shapeCopyEquiv.{v, max u v} _).symm⟩
  refine ⟨fun H => ⟨fun n => (h n).1 fun p =>
    (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1 (H _ p)⟩, fun H K _ _ p => ?_⟩
  obtain ⟨n, ⟨i⟩⟩ := DiscreteDiagram.exists_iso_sset_fin K
  exact (exists_isColimitCocone_nerve_iff_exists_infinityCat p).2
    (hasColimitsOfShape_of_iso_shape (i.symm ≪≫ pointsIso.{v, max u v} n) ((h n).2 (H.out n)) p)

/-- The nerve of a category with finite coproducts has finite coproducts. -/
theorem hasFiniteCoproducts_nerve {D : Type u} [SmallCategory D] [Limits.HasFiniteCoproducts D] :
    HasFiniteCoproducts (nerve D) :=
  hasFiniteCoproducts_nerve_iff_category.{u, u}.2 inferInstance

/-- The nerve of a functor preserves finite coproducts exactly when the functor does. -/
theorem preservesFiniteCoproducts_nerveMap_iff_functor (G : D ⥤ D') :
    PreservesFiniteCoproducts (nerveMap G) ↔ Limits.PreservesFiniteCoproducts G := by
  have h (n : ℕ) : PreservesColimitsOfShape (nerve (Points.{v, max u v} n)) (nerveMap G) ↔
      Limits.PreservesColimitsOfShape (Discrete (Fin n)) G :=
    (preservesColimitsOfShape_nerve_nerveMap_iff G).trans
      ⟨fun _ => preservesColimitsOfShape_of_equiv (shapeCopyEquiv.{v, max u v} _) G,
        fun _ => preservesColimitsOfShape_of_equiv (shapeCopyEquiv.{v, max u v} _).symm G⟩
  refine ⟨fun H => ⟨fun n => (h n).1 fun g x hg => ?_⟩, fun H K _ _ p c hc => ?_⟩
  · obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ g) g x rfl hg.1
    have h₁ := (mapsToColimit_iff_isColimitCocone (nerveMap G) c).1
      (H _ _ c ((isColimitCocone_nerve_iff_infinityCat c).2 (by rwa [hc, hx])))
    rwa [hc, hx] at h₁
  · obtain ⟨n, ⟨i⟩⟩ := DiscreteDiagram.exists_iso_sset_fin K
    exact (mapsToColimit_iff_isColimitCocone (nerveMap G) c).2
      (preservesColimitsOfShape_of_iso_shape (i.symm ≪≫ pointsIso.{v, max u v} n)
        ((h n).2 (H.preserves n)) _ _ ((isColimitCocone_nerve_iff_infinityCat c).1 hc))

/-- The free group on a disjoint union is the free product of the free groups. -/
theorem preservesFiniteCoproducts_free : PreservesFiniteCoproducts (nerveMap GrpCat.free.{0}) := by
  have := GrpCat.adj.{0}.leftAdjoint_preservesColimits
  exact (preservesFiniteCoproducts_nerveMap_iff_functor.{1, 0} _).2 inferInstance

/-- The underlying sets of groups do not preserve finite coproducts: the trivial group is initial,
and its set is not empty. -/
theorem not_preservesFiniteCoproducts_forget :
    ¬ PreservesFiniteCoproducts (nerveMap (forget GrpCat.{0})) := by
  intro h
  have := (preservesFiniteCoproducts_nerveMap_iff_functor.{1, 0} _).1 h
  have hI : IsInitial ((forget GrpCat.{0}).obj (GrpCat.of PUnit)) :=
    (GrpCat.isZero_of_subsingleton (GrpCat.of PUnit)).isInitial.isInitialObj _ _
  exact ((hI.to PEmpty : _ → PEmpty) (1 : GrpCat.of PUnit)).elim

/-- Whether a finite set is empty: on the opposite of the finite sets this is a functor to the
truth values that preserves finite coproducts and not all finite colimits. -/
theorem preservesFiniteCoproducts_isEmptyFunctor :
    PreservesFiniteCoproducts (nerveMap FoundationalLemmas.CoproductsOnly.isEmptyFunctor) ∧
      ¬ SSet.IsRightExact (nerveMap FoundationalLemmas.CoproductsOnly.isEmptyFunctor) :=
  ⟨fun _ _ _ _ _ hc => FoundationalLemmas.CoproductsOnly.mapsToColimit_isEmptyFunctor hc,
    FoundationalLemmas.CoproductsOnly.not_isRightExact_isEmptyFunctor⟩

/-- The square of a map of natural numbers, pairs of numbers being written as numbers. -/
def square : Function.End ℕ →* Function.End ℕ where
  toFun f n := Nat.pair (f n.unpair.1) (f n.unpair.2)
  map_one' := funext Nat.pair_unpair
  map_mul' f g := funext fun n => by
    change Nat.pair (f (g _)) (f (g _)) = Nat.pair (f (Nat.unpair (Nat.pair _ _)).1)
      (f (Nat.unpair (Nat.pair _ _)).2)
    rw [Nat.unpair_pair]

/-- In the category of the set `ℕ` and its maps, `ℕ` is the coproduct of `ℕ` and `ℕ` by the even
and the odd numbers. The square keeps the object and does not preserve this coproduct. -/
theorem not_preservesFiniteCoproducts_square :
    ¬ PreservesFiniteCoproducts (nerveMap (SingleObj.mapHom _ _ square)) := by
  intro h
  have := (preservesFiniteCoproducts_nerveMap_iff_functor.{0, 0} _).1 h
  let X : SingleObj (Function.End ℕ) := SingleObj.star _
  let c : BinaryCofan X X := BinaryCofan.mk (P := X) (fun n : ℕ => 2 * n : Function.End ℕ)
    (fun n : ℕ => 2 * n + 1 : Function.End ℕ)
  have hc : IsColimit c := by
    refine BinaryCofan.IsColimit.mk _ (fun {_} (f g : Function.End ℕ) =>
      (fun n : ℕ => if n % 2 = 0 then f (n / 2) else g (n / 2) : Function.End ℕ)) ?_ ?_ ?_
    · intro _ (f : Function.End ℕ) (g : Function.End ℕ)
      funext n
      change (if 2 * n % 2 = 0 then f (2 * n / 2) else g (2 * n / 2)) = f n
      rw [if_pos (by omega), show 2 * n / 2 = n by omega]
    · intro _ (f : Function.End ℕ) (g : Function.End ℕ)
      funext n
      change (if (2 * n + 1) % 2 = 0 then f ((2 * n + 1) / 2) else g ((2 * n + 1) / 2)) = g n
      rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
    · rintro _ _ _ (m : Function.End ℕ) rfl rfl
      funext n
      change m n = if n % 2 = 0 then m (2 * (n / 2)) else m (2 * (n / 2) + 1)
      split <;> congr 1 <;> omega
  have hc' := isColimitMapCoconeBinaryCofanEquiv (SingleObj.mapHom _ _ square) _ _
    (isColimitOfPreserves (SingleObj.mapHom _ _ square) hc)
  have key := BinaryCofan.IsColimit.hom_ext (W := X) hc' (f := (fun _ : ℕ => 0 : Function.End ℕ))
    (g := (fun n : ℕ => if n = Nat.pair 0 1 then 1 else 0 : Function.End ℕ)) ?_ ?_
  · have := congrFun key (Nat.pair 0 1)
    simp at this
  · funext n
    change 0 = if Nat.pair (2 * n.unpair.1) (2 * n.unpair.2) = Nat.pair 0 1 then 1 else 0
    rw [if_neg]
    rw [Nat.pair_eq_pair]
    omega
  · funext n
    change 0 = if Nat.pair (2 * n.unpair.1 + 1) (2 * n.unpair.2 + 1) = Nat.pair 0 1 then 1 else 0
    rw [if_neg]
    rw [Nat.pair_eq_pair]
    omega

section Yoneda

attribute [local instance] uliftCategory

variable (A : Type u) [SmallCategory A]

/-- The presheaves of sets on a small category that preserve finite products. -/
abbrev ProductPresheaf : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun P : Aᵒᵖ ⥤ Type u => Limits.PreservesFiniteProducts P

/-- The Yoneda embedding of a small category in the presheaves that preserve finite products. -/
def productYoneda : A ⥤ ProductPresheaf A :=
  ObjectProperty.lift _ yoneda fun _ => ⟨fun _ => inferInstance⟩

/-- The Yoneda embedding in the presheaves that preserve finite products preserves finite
coproducts. -/
theorem preservesFiniteCoproducts_productYoneda :
    PreservesFiniteCoproducts
      (nerveMap (ULift.downFunctor.{u, u, u + 1} ⋙ productYoneda A)) := by
  rw [preservesFiniteCoproducts_nerveMap_iff_functor.{u + 1, u}]
  have : Limits.PreservesFiniteCoproducts (productYoneda A) := by
    refine ⟨fun n => ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
    refine (Cocone.isColimitYonedaEquiv _).symm fun P => ?_
    have := P.property
    have := preservesLimitsOfShape_of_equiv (Discrete.opposite (Fin n)).symm P.obj
    let i : (productYoneda A).op ⋙ yoneda.obj P ≅ P.obj :=
      NatIso.ofComponents (fun X => Equiv.toIso ((ObjectProperty.fullyFaithfulι _).homEquiv.trans
        CategoryTheory.yonedaEquiv)) fun f => by
          ext g
          exact (CategoryTheory.yonedaEquiv_naturality g.hom f.unop).symm
    exact IsLimit.mapConeEquiv i.symm (isLimitOfPreserves P.obj hc.op)
  have : (ULift.downFunctor : ULift.{u + 1} A ⥤ A).IsEquivalence :=
    ULift.equivalence.isEquivalence_inverse
  exact inferInstanceAs (Limits.PreservesFiniteCoproducts (_ ⋙ _))

/-- The Yoneda embedding in all presheaves does not preserve an initial object: its presheaf has a
point at the initial object. -/
theorem not_preservesFiniteCoproducts_yoneda [HasInitial A] :
    ¬ PreservesFiniteCoproducts
      (nerveMap (ULift.downFunctor.{u, u, u + 1} ⋙ (yoneda : A ⥤ Aᵒᵖ ⥤ Type u))) := by
  intro h
  have := (preservesFiniteCoproducts_nerveMap_iff_functor.{u + 1, u} _).1 h
  have hI : IsInitial (yoneda.obj (⊥_ A)) :=
    IsInitial.isInitialObj (ULift.downFunctor.{u, u, u + 1} ⋙ (yoneda : A ⥤ Aᵒᵖ ⥤ Type u))
      (ULift.up (⊥_ A)) (IsInitial.ofUniqueHom (fun X => initial.to X.down)
        fun _ _ => initial.hom_ext _ _)
  exact (((hI.to ((Functor.const _).obj PEmpty)).app (op (⊥_ A)) : _ → PEmpty) (𝟙 (⊥_ A))).elim

end Yoneda

/-- Left adjoints preserve finite coproducts. -/
theorem preservesFiniteCoproducts_of_adjunction {X Y : SSet.QCat.{u}} {F : X ⟶ Y} {G : Y ⟶ X}
    (adj : Adjunction F G) : PreservesFiniteCoproducts F.hom :=
  fun _ _ _ _ _ hc => adj.mapsToColimit hc

/-- The components of a disjoint union of spaces are those of the members: replacing a space by
the discrete space of its components preserves finite coproducts. -/
theorem preservesFiniteCoproducts_components :
    PreservesFiniteCoproducts
      (CoherentNerve.mapOfEnriched discreteComponents.{u}) := by
  intro K _ _ p c hc
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨n, ⟨i⟩⟩ := DiscreteDiagram.exists_iso_sset_fin K
  exact (mapsToColimit_iff_isColimitCocone _ c).2 (preservesColimitsOfShape_of_iso_shape i.symm
    (FoundationalLemmas.SigmaInfinity.preservesColimitsOfShape_sset_discreteComponents _) _ _
    (isColimitCocone_of_sset hc))

/-- The finite sets with a free involution, with `n` for the one on `n` orbits. -/
structure FreeInvolution where
  /-- The number of orbits. -/
  orbits : ℕ

instance : Category FreeInvolution where
  Hom a b := Fin a.orbits → Fin b.orbits × Bool
  id _ i := (i, false)
  comp f g i := ((g (f i).1).1, xor (f i).2 (g (f i).1).2)
  id_comp _ := funext fun _ => Prod.ext rfl (Bool.false_xor _)
  comp_id _ := funext fun _ => Prod.ext rfl (Bool.xor_false _)
  assoc _ _ _ := funext fun _ => Prod.ext rfl (Bool.xor_assoc _ _ _)

instance : Limits.HasFiniteCoproducts FreeInvolution := by
  have : HasBinaryCoproducts FreeInvolution := by
    have (a b : FreeInvolution) : HasColimit (pair a b) := by
      refine ⟨⟨⟨BinaryCofan.mk (P := (⟨a.orbits + b.orbits⟩ : FreeInvolution))
        (fun i => (i.castAdd _, false)) (fun i => (i.natAdd _, false)), ?_⟩⟩⟩
      refine BinaryCofan.IsColimit.mk _ (fun f g => Fin.append f g) (fun f g => ?_) (fun f g => ?_)
        (fun f g m hf hg => ?_)
      · funext i
        change ((Fin.append f g (i.castAdd _)).1, xor false (Fin.append f g (i.castAdd _)).2) = f i
        simp only [Bool.false_xor]
        exact Fin.append_left f g i
      · funext i
        change ((Fin.append f g (i.natAdd _)).1, xor false (Fin.append f g (i.natAdd _)).2) = g i
        simp only [Bool.false_xor]
        exact Fin.append_right f g i
      · funext i
        refine i.addCases (fun j => ?_) fun j => ?_
        · have e := congrFun hf j
          change ((m (j.castAdd _)).1, xor false (m (j.castAdd _)).2) = f j at e
          rw [Bool.false_xor] at e
          exact e.trans (Fin.append_left f g j).symm
        · have e := congrFun hg j
          change ((m (j.natAdd _)).1, xor false (m (j.natAdd _)).2) = g j at e
          rw [Bool.false_xor] at e
          exact e.trans (Fin.append_right f g j).symm
    exact hasBinaryCoproducts_of_hasColimit_pair _
  have : HasInitial FreeInvolution := by
    have (a : FreeInvolution) : Unique ((⟨0⟩ : FreeInvolution) ⟶ a) :=
      { default := fun i => i.elim0, uniq := fun _ => funext fun i => i.elim0 }
    exact hasInitial_of_unique ⟨0⟩
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- Finite coproducts are less than finite colimits: the finite sets with a free involution have
the former, and no coequalizer of the identity and the involution of one orbit. -/
theorem hasFiniteCoproducts_not_hasFiniteColimits :
    HasFiniteCoproducts (nerve FreeInvolution) ∧
      ¬ SSet.HasFiniteColimits (nerve FreeInvolution) := by
  refine ⟨hasFiniteCoproducts_nerve_iff_category.{0, 0}.2 inferInstance, fun h => ?_⟩
  have : Limits.HasFiniteColimits FreeInvolution :=
    forall_finite_hasColimitsOfShape_nerve_iff.1 fun K _ p =>
      (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1 (h K p)
  let f : (⟨1⟩ : FreeInvolution) ⟶ ⟨1⟩ := fun i => (i, false)
  let g : (⟨1⟩ : FreeInvolution) ⟶ ⟨1⟩ := fun i => (i, true)
  have hc := congrArg (fun m => (m 0).2) (coequalizer.condition f g)
  change xor false _ = xor true _ at hc
  revert hc
  generalize (coequalizer.π f g : _ → _) 0 = z
  cases z.2 <;> simp

end Category

end FiniteCoproductsSanity

end InfinityCat
