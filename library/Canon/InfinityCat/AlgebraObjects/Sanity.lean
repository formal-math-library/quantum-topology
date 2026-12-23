import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.DeltaAlgebra.Sanity
import Canon.InfinityCat.DeltaOfSymmetric.Sanity
import Canon.InfinityCat.OperadAlgebra.Sanity
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.FurtherTheory.InfinityCat.JoinAlgebraMorphisms
import Canon.Lemmas.FurtherTheory.InfinityCat.OrderedAlgebraMorphisms
import Canon.Lemmas.FurtherTheory.InfinityCat.SetModules
import Canon.Lemmas.InfinityCat.ConstantSections
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SumFamiliesAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.InfinityCat.Witnesses.CommutativeMonoidAlgebras
import Canon.Models.FoundationalLemmas.MonoidDeltaAlgebra
import Mathlib.Computability.Language

/-!
# Tests for associative and commutative algebra objects

The monoidal infinity-category underlying a symmetric monoidal one is the base change along the
cut functor and is monoidal.  In an ordered monoid the algebras are the elements `a` with `1 ≤ a`
and `a * a ≤ a`, with `a` as underlying object: `1` and `⊤` are algebras of the extended natural
numbers with multiplication, `0` and `2` are not.  In a partial order with finite joins every
element is a commutative algebra and an associative one, with itself as underlying object.
In an ordered commutative monoid the commutative algebras are the elements `x` with `0 ≤ x` and
`x + x ≤ x`, so `0` is the only one among the integers; every set is one for the disjoint union,
and for the cartesian product the commutative algebras are the commutative monoids, with the
homomorphisms as morphisms.
Every commutative algebra gives an associative one with the same underlying object; the only
algebra in the bar construction of a monoid is the unit; in the truth values with disjunction
every object underlies exactly one algebra, and over `[0]` there is one object.

The monoidal infinity-category underlying a symmetric one is the planar ∞-operad of the base
change to the associative ∞-operad.  The forgetful maps are tested on morphisms and against their
left adjoints: in languages the free algebra on `L` is the star `L∗`, and in a partial order with
finite joins the free algebra on an element is that element.  On simplices the forgetful map of
commutative algebras is restriction to the one-point object.
-/

namespace InfinityCat.AlgebraObjectsSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-! ### The underlying monoidal infinity-category -/

/-- The monoidal infinity-category underlying `q` comes from `q` along the cut functor. -/
theorem isDeltaOfSymmetric_associativeMonoidal {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    IsDeltaOfSymmetric q (associativeMonoidal q) :=
  DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd q 1

/-- The monoidal infinity-category underlying a symmetric monoidal one is monoidal. -/
theorem isDeltaMonoidal_associativeMonoidal (C : SymmetricMonoidalInfinityCategory.{u}) :
    IsDeltaMonoidal 1 (associativeMonoidal C.proj) :=
  DeltaOfSymmetricSanity.isDeltaMonoidal C.isSymmetricMonoidal
    (isDeltaOfSymmetric_associativeMonoidal C.proj)

/-- The objects of the total space are the pairs of an object `v` and an object `[n]` of the base
with `v` over the pointed set of the cells of `[n]`. -/
theorem existsUnique_vertex_associativeMonoidalTotal {V : SSet.{u}} (q : V ⟶ NFin.{u})
    (v : V _⦋0⦌) (s : (NDelta.{u} 1) _⦋0⦌) (h : q.app _ v = (NDelta.cut.{u} 1).app _ s) :
    ∃! a : (associativeMonoidalTotal q) _⦋0⦌,
      (pullback.fst q (NDelta.cut.{u} 1)).app _ a = v ∧ (associativeMonoidal q).app _ a = s := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  obtain ⟨a, ha, ha'⟩ := exists_app_of_isPullback sq v s h
  exact ⟨a, ⟨ha, ha'⟩, fun b hb =>
    app_ext_of_isPullback sq (hb.1.trans ha.symm) (hb.2.trans ha'.symm)⟩

/-- The monoidal infinity-category underlying `q` is the planar ∞-operad of the base change of
`q` to the associative ∞-operad: the fibre product over that operad with the opposite of the
simplex category. -/
theorem exists_iso_planarOperadOfFibration {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    ∃ e : associativeMonoidalTotal q ≅
        pullback (pullback.snd q FurtherTheory.AssociativeCut.forgetMap.{u}) cutNerve.{u},
      e.hom ≫ planarOperadOfFibration (pullback.snd q FurtherTheory.AssociativeCut.forgetMap.{u}) =
        associativeMonoidal q ≫ FurtherTheory.AssociativeCut.simplexIso.{u}.hom := by
  have sq := ((IsPullback.of_hasPullback
    (pullback.snd q FurtherTheory.AssociativeCut.forgetMap.{u}) cutNerve.{u}).paste_horiz
      (IsPullback.of_hasPullback q FurtherTheory.AssociativeCut.forgetMap.{u}))
  have sq' : IsPullback (pullback.fst q (NDelta.cut.{u} 1))
      (associativeMonoidal q ≫ FurtherTheory.AssociativeCut.simplexIso.{u}.hom) q
      (cutNerve.{u} ≫ FurtherTheory.AssociativeCut.forgetMap.{u}) :=
    (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)).of_iso (Iso.refl _) (Iso.refl _)
      FurtherTheory.AssociativeCut.simplexIso.{u} (Iso.refl _) (by simp)
      (by simp [associativeMonoidal])
      (by simp) (by
        simp [← FurtherTheory.AssociativeCut.simplexMap_comp_cutNerve_comp_forgetMap.{u}])
  exact ⟨sq'.isoIsPullback _ _ sq, sq'.isoIsPullback_hom_snd _ _ sq⟩

/-! ### Associative algebras -/

/-- The vertices of the algebra objects are the sections that are algebras. -/
theorem homVertexEquiv_mem_algebraObjects_iff {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)
    (A : NDelta.{u} 1 ⟶ C) :
    (∃ α : (algebraObjects p) _⦋0⦌, α.1 = homVertexEquiv _ _ A) ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A := by
  rw [← DeltaAlgebraSanity.homVertexEquiv_mem_deltaAlg_iff]
  exact ⟨fun ⟨α, h⟩ => h ▸ α.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- Value: the underlying object of an algebra is its value at `[1]`. -/
theorem algebraForget_app {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) (A : NDelta.{u} 1 ⟶ C)
    (α : (algebraObjects p) _⦋0⦌) (h : α.1 = homVertexEquiv _ _ A) :
    ((algebraForget p).app _ α).1 = A.app _ (NDelta.corolla 1) := by
  change (evalVertex C (NDelta.corolla 1)).app _ α.1 = _
  rw [h, evalVertex_homVertexEquiv]

section Ordered

open OrderedAction MonoidBar

variable (G : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

/-- In the monoidal category of an ordered monoid the algebras are the constant families at the
elements `a` with `1 ≤ a` and `a * a ≤ a`, with `a` as underlying object. -/
theorem exists_eq_algebraSection_ordered (α : (algebraObjects (orderedBarProj G)) _⦋0⦌) :
    ∃ (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a),
      α.1 = homVertexEquiv _ _ (OrderedAction.algebraSection a h₁ h₂) ∧
        (algebraForget (orderedBarProj G)).app _ α = scalar G a := by
  obtain ⟨a, h₁, h₂, h⟩ := exists_eq_algebraSection ((vertex_mem_fullSubcomplex_iff _).1 α.2.2)
  have hα := (homVertexEquiv _ _).symm_apply_eq.1 h
  refine ⟨a, h₁, h₂, hα, Subtype.ext ((algebraForget_app _ _ α hα).trans ?_)⟩
  exact Eq.trans (ComposableArrows.ext₀ rfl)
    (fibrePt_val (F := orderedBarFunctor G) (b := level.{u} 1) (fun _ => a)).symm

/-- In the monoidal category of an ordered monoid the underlying objects of the algebras are the
elements `a` with `1 ≤ a` and `a * a ≤ a`. -/
theorem exists_algebraForget_ordered_iff (a : G) :
    (∃ α, (algebraForget (orderedBarProj G)).app _ α = scalar G a) ↔ 1 ≤ a ∧ a * a ≤ a := by
  constructor
  · rintro ⟨α, h⟩
    obtain ⟨a', h₁, h₂, -, hα⟩ := exists_eq_algebraSection_ordered G α
    exact scalar_injective G (hα.symm.trans h) ▸ ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨α, hα⟩ := (homVertexEquiv_mem_algebraObjects_iff _ _).2
      (isDeltaAlg_algebraFunctor G a h₁ h₂)
    refine ⟨α, Subtype.ext ((algebraForget_app _ _ α hα).trans ?_)⟩
    exact Eq.trans (ComposableArrows.ext₀ rfl)
      (fibrePt_val (F := orderedBarFunctor G) (b := level.{u} 1) (fun _ => a)).symm

/-- In the monoidal category of an ordered monoid an algebra is determined by its underlying
object. -/
theorem algebraForget_ordered_injective :
    Function.Injective ((algebraForget (orderedBarProj G)).app (op ⦋0⦌)) := by
  intro α β h
  obtain ⟨a, h₁, h₂, hα, hα'⟩ := exists_eq_algebraSection_ordered G α
  obtain ⟨b, _, _, hβ, hβ'⟩ := exists_eq_algebraSection_ordered G β
  obtain rfl := scalar_injective G (hα'.symm.trans (h.trans hβ'))
  exact Subtype.ext (hα.trans hβ.symm)

end Ordered

section Morphisms

open OrderedAction MonoidBar

variable {G : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

/-- In the monoidal category of an ordered monoid the forgetful map is full on morphisms: the
morphisms of algebras are those of the underlying objects. -/
theorem nonempty_edge_algebras_iff (α β : (algebraObjects (orderedBarProj G)) _⦋0⦌) (a b : G)
    (hα : (algebraForget (orderedBarProj G)).app _ α = scalar G a)
    (hβ : (algebraForget (orderedBarProj G)).app _ β = scalar G b) :
    Nonempty (Edge α β) ↔ a ≤ b := by
  obtain ⟨a', h₁, h₂, hα', ha⟩ := exists_eq_algebraSection_ordered G α
  obtain ⟨b', k₁, k₂, hβ', hb⟩ := exists_eq_algebraSection_ordered G β
  obtain rfl := scalar_injective G (ha.symm.trans hα)
  obtain rfl := scalar_injective G (hb.symm.trans hβ)
  exact ⟨fun ⟨e⟩ => FurtherTheory.OrderedAlgebraMorphisms.le_of_edge_scalar
    ((e.map (algebraForget (orderedBarProj G))).ofEq hα hβ),
    fun h => FurtherTheory.OrderedAlgebraMorphisms.nonempty_edge h₁ h₂ k₁ k₂ h α β hα' hβ'⟩

end Morphisms

section Languages

open scoped Computability

/-- The free algebra: in the monoidal category of languages with concatenation the algebra with
underlying object `L∗`, the union of the powers of `L`, maps to an algebra exactly when `L` maps
to the object underlying that algebra. -/
theorem algebraForget_language_free (σ : Type u) (L : Language σ) :
    ∃ α, (algebraForget (MonoidBar.orderedBarProj (Language σ))).app _ α =
        OrderedAction.scalar (Language σ) L∗ ∧
      ∀ β M, (algebraForget (MonoidBar.orderedBarProj (Language σ))).app _ β =
          OrderedAction.scalar (Language σ) M →
        (Nonempty (Edge α β) ↔ L ≤ M) := by
  have hpow : ∀ n : ℕ, L ^ n ≤ L∗ := fun n => by
    rw [Language.kstar_eq_iSup_pow]
    exact le_iSup (fun n => L ^ n) n
  obtain ⟨α, hα⟩ := (exists_algebraForget_ordered_iff (Language σ) L∗).2
    ⟨(pow_zero L).symm.le.trans (hpow 0), (kstar_mul_kstar L).le⟩
  refine ⟨α, hα, fun β M hβ => (nonempty_edge_algebras_iff α β _ _ hα hβ).trans
    ⟨fun h => ((pow_one L).symm.le.trans (hpow 1)).trans h, fun h => ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := (exists_algebraForget_ordered_iff (Language σ) M).1 ⟨β, hβ⟩
  rw [Language.kstar_eq_iSup_pow]
  refine iSup_le fun n => ?_
  induction n with
  | zero => rwa [pow_zero]
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih h).trans h₂

/-- Non-example: the language of one word of length one underlies no algebra. -/
theorem not_exists_algebraForget_singleton (σ : Type u) (a : σ) :
    ¬ ∃ α, (algebraForget (MonoidBar.orderedBarProj (Language σ))).app _ α =
      OrderedAction.scalar (Language σ) ({[a]} : Set (List σ)) := fun h => by
  have h' := ((exists_algebraForget_ordered_iff (Language σ) _).1 h).1
  exact List.cons_ne_nil _ _ (Set.mem_singleton_iff.1 (h' Language.nil_mem_one)).symm

end Languages

section Enat

/-- Example and non-example: for the extended natural numbers with multiplication `1` and `⊤`
underlie algebras and `0` and `2` do not. -/
theorem algebras_enat :
    (∃ α, (algebraForget (MonoidBar.orderedBarProj ℕ∞)).app _ α = OrderedAction.scalar ℕ∞ 1) ∧
      (∃ α, (algebraForget (MonoidBar.orderedBarProj ℕ∞)).app _ α = OrderedAction.scalar ℕ∞ ⊤) ∧
      (¬ ∃ α, (algebraForget (MonoidBar.orderedBarProj ℕ∞)).app _ α = OrderedAction.scalar ℕ∞ 0) ∧
      ¬ ∃ α, (algebraForget (MonoidBar.orderedBarProj ℕ∞)).app _ α = OrderedAction.scalar ℕ∞ 2 := by
  simp only [exists_algebraForget_ordered_iff]
  refine ⟨⟨le_rfl, (mul_one _).le⟩, ⟨le_top, le_top⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd h.1 (by decide)
  · exact absurd h.2 (by decide)

end Enat

/-! ### Commutative algebras and algebras in joins -/

/-- The vertices of the commutative algebras of a symmetric monoidal infinity-category are its
commutative algebra objects. -/
theorem homVertexEquiv_mem_commutativeAlgebras_iff (C : SymmetricMonoidalInfinityCategory.{u})
    (E : NFin.{u} ⟶ C.total) :
    (∃ α : (commutativeAlgebras C.proj) _⦋0⦌, α.1 = homVertexEquiv _ _ E) ↔
      C.IsCommutativeAlgebraObject E := by
  rw [← homVertexEquiv_mem_operadAlgebras_comm_iff]
  exact ⟨fun ⟨α, h⟩ => h ▸ α.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- Value: the underlying object of a commutative algebra is its value at `{*, 1}`. -/
theorem commutativeAlgebraForget_app {V : SSet.{u}} (q : V ⟶ NFin.{u}) (E : NFin.{u} ⟶ V)
    (α : (commutativeAlgebras q) _⦋0⦌) (h : α.1 = homVertexEquiv _ _ E) :
    ((commutativeAlgebraForget q).app _ α).1 = E.app _ (NFin.pt 1) := by
  change (evalVertex V (NFin.pt 1)).app _ α.1 = _
  rw [h, evalVertex_homVertexEquiv]

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- In a partial order with finite joins every element underlies a commutative algebra. -/
theorem exists_commutativeAlgebraForget_join (x : L) :
    ∃ α, ((commutativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) α).1 =
      (ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) := by
  refine ⟨⟨homVertexEquiv _ _ (nerveMap (JoinFam.constSection x) : NFin.{u} ⟶ _),
    (homVertexEquiv_mem_operadAlgebras_iff _ _ _).2 (isOperadMap_constSection x)⟩, ?_⟩
  refine (commutativeAlgebraForget_app (JoinFam.proj L)
    (nerveMap (JoinFam.constSection x)) _ rfl).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The cut functor followed by a section of constant families. -/
noncomputable abbrev joinSection (x : L) :
    NDelta.{u} 1 ⟶ associativeMonoidalTotal (JoinFam.proj L) :=
  FurtherTheory.JoinAlgebraMorphisms.cutSection x

/-- The constant family of `x`, restricted along the cut functor, is an algebra. -/
theorem isDeltaAlg_joinSection (x : L) :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (associativeMonoidal (JoinFam.proj L)) (joinSection x) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have hfst := congrFun (congrArg (fun φ : NDelta.{u} 1 ⟶ nerve (JoinFam L) =>
    ⇑(φ.app (op ⦋1⦌))) (show joinSection x ≫ pullback.fst (JoinFam.proj L) (NDelta.cut.{u} 1) =
      NDelta.cut 1 ≫ nerveMap (JoinFam.constSection x) from pullback.lift_fst _ _ _))
    (ComposableArrows.mk₁ f)
  refine (congrArg (IsCoCartesianEdge (JoinFam.proj L)) (hfst.trans ?_)).mpr
    (JoinFam.isCoCartesianEdge_constSection_of_isInert x ((DeltaN.cut.{u} 1).map f) fun b =>
      DeltaN.existsUnique_cut_map_eq_some_of_isInert (f := f.unop) he b)
  exact (congrArg ((nerveMap (JoinFam.constSection x)).app (op ⦋1⦌))
    (nerveMap_app_mk₁ (DeltaN.cut.{u} 1) f)).trans
      (nerveMap_app_mk₁ (JoinFam.constSection x) _)

omit [OrderBot L] in
/-- Value: the underlying object of the algebra of `x` is `x`. -/
theorem associativeAlgebraForget_joinSection
    (α : (algebraObjects (associativeMonoidal (JoinFam.proj L))) _⦋0⦌) (x : L)
    (hα : α.1 = homVertexEquiv _ _ (joinSection x)) :
    ((associativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) α).1 =
      (ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) := by
  change (pullback.fst (JoinFam.proj L) _).app _
    ((algebraForget (associativeMonoidal (JoinFam.proj L))).app _ α).1 = _
  rw [algebraForget_app _ (joinSection x) α hα]
  refine (congrFun (congrArg (fun φ : NDelta.{u} 1 ⟶ nerve (JoinFam L) => ⇑(φ.app (op ⦋0⦌)))
    (show joinSection x ≫ pullback.fst (JoinFam.proj L) (NDelta.cut.{u} 1) =
      NDelta.cut 1 ≫ nerveMap (JoinFam.constSection x) from pullback.lift_fst _ _ _))
      (NDelta.corolla 1)).trans ?_
  exact (congrArg ((nerveMap (JoinFam.constSection x)).app (op ⦋0⦌)) cut_corolla).trans
    (ComposableArrows.ext₀ rfl)

/-- In a partial order with finite joins every element is an associative algebra of the
underlying monoidal infinity-category, with itself as underlying object. -/
theorem exists_associativeAlgebraForget_join (x : L) :
    ∃ α, ((associativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) α).1 =
      (ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) := by
  obtain ⟨α, hα⟩ := (homVertexEquiv_mem_algebraObjects_iff _ (joinSection x)).2
    (isDeltaAlg_joinSection x)
  exact ⟨α, associativeAlgebraForget_joinSection α x hα⟩

/-- The free commutative algebra on `x` in a partial order with finite joins has underlying
object `x`, the join of its powers: it maps to the algebra of `y` exactly when `x ≤ y`. -/
theorem exists_free_commutativeAlgebra_join (x : L) :
    ∃ α, ((commutativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) α).1 =
        (ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) ∧
      ∀ (β : (commutativeAlgebras (JoinFam.proj L)) _⦋0⦌) (y : L),
        β.1 = homVertexEquiv _ _ (nerveMap (JoinFam.constSection y) : NFin.{u} ⟶ _) →
        (Nonempty (Edge α β) ↔ x ≤ y) ∧
          ((commutativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) β).1 =
            (ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) := by
  let α : (commutativeAlgebras (JoinFam.proj L)) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ (nerveMap (JoinFam.constSection x) : NFin.{u} ⟶ _),
      (homVertexEquiv_mem_operadAlgebras_iff _ _ _).2 (isOperadMap_constSection x)⟩
  have val : ∀ (γ : (commutativeAlgebras (JoinFam.proj L)) _⦋0⦌) (z : L),
      γ.1 = homVertexEquiv _ _ (nerveMap (JoinFam.constSection z) : NFin.{u} ⟶ _) →
      ((commutativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) γ).1 =
        (ComposableArrows.mk₀ (⟨1, fun _ => z⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) :=
    fun γ z hγ => (commutativeAlgebraForget_app (JoinFam.proj L) _ γ hγ).trans
      (ComposableArrows.ext₀ rfl)
  refine ⟨α, val α x rfl, fun β y hβ => ⟨⟨fun ⟨e⟩ => ?_, fun h => ?_⟩, val β y hβ⟩⟩
  · exact FurtherTheory.JoinAlgebraMorphisms.le_of_edge
      (e.map (commutativeAlgebraForget (JoinFam.proj L))) (val α x rfl) (val β y hβ)
  · obtain ⟨e, he, h₁, h₀⟩ := (exists_edge_operadAlgebras_constSection_iff x y).2 h
    exact ⟨Edge.mk ⟨e, he⟩ (Subtype.ext h₁) (Subtype.ext (h₀.trans hβ.symm))⟩

/-- The free associative algebra: in a partial order with finite joins the associative algebra
of `x` maps to the one of `y` exactly when `x ≤ y`, and they have these underlying objects. -/
theorem exists_free_associativeAlgebra_join (x : L) :
    ∃ α, ((associativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) α).1 =
        (ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) ∧
      ∀ (y : L) (β : (algebraObjects (associativeMonoidal (JoinFam.proj L))) _⦋0⦌),
        β.1 = homVertexEquiv _ (associativeMonoidalTotal (JoinFam.proj L))
          (FurtherTheory.JoinAlgebraMorphisms.cutSection y) →
        (Nonempty (Edge α β) ↔ x ≤ y) ∧
          ((associativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) β).1 =
            (ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) := by
  obtain ⟨α, hα⟩ := (homVertexEquiv_mem_algebraObjects_iff _ (joinSection x)).2
    (isDeltaAlg_joinSection x)
  have val : ∀ (γ : (algebraObjects (associativeMonoidal (JoinFam.proj L))) _⦋0⦌) (z : L),
      γ.1 = homVertexEquiv _ _ (joinSection z) →
      ((associativeAlgebraForget (JoinFam.proj L)).app (op ⦋0⦌) γ).1 =
        (ComposableArrows.mk₀ (⟨1, fun _ => z⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌) :=
    associativeAlgebraForget_joinSection
  refine ⟨α, val α x hα, fun y β hβ => ⟨⟨fun ⟨e⟩ => ?_, fun h => ?_⟩, val β y hβ⟩⟩
  · exact FurtherTheory.JoinAlgebraMorphisms.le_of_edge
      (e.map (associativeAlgebraForget (JoinFam.proj L))) (val α x hα) (val β y hβ)
  · exact FurtherTheory.JoinAlgebraMorphisms.exists_associative_edge h α β hα hβ

end Join

/-! ### Commutative algebras in ordered monoids and in sets -/

section Genuine

/-- An element of an ordered commutative monoid, as an object of the underlying
infinity-category. -/
def element {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L] (x : L) :
    (underlying (SumFam.proj L) : SSet.{u}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : SumFam L),
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- In an ordered commutative monoid, with the addition as tensor product, the objects that
underlie commutative algebras are the elements `x` with `0 ≤ x`, which is the unit of the algebra,
and `x + x ≤ x`, which is its multiplication. -/
theorem exists_commutativeAlgebraForget_sum_iff {L : Type u} [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] (x : L) :
    (∃ α, (commutativeAlgebraForget (SumFam.proj L)).app (op ⦋0⦌) α = element x) ↔
      0 ≤ x ∧ x + x ≤ x := by
  rw [← SumFam.exists_isOperadMap_iff]
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨E, hE⟩ := (homVertexEquiv NFin.{u} _).surjective α.1
    exact ⟨E, (homVertexEquiv_mem_operadAlgebras_iff _ _ E).1 (hE.symm ▸ α.2),
      (commutativeAlgebraForget_app _ E α hE.symm).symm.trans (congrArg Subtype.val hα)⟩
  · rintro ⟨E, hE, hx⟩
    exact ⟨⟨_, (homVertexEquiv_mem_operadAlgebras_iff _ _ E).2 hE⟩,
      Subtype.ext ((commutativeAlgebraForget_app _ E _ rfl).trans hx)⟩

/-- Example and non-examples: of the integers with addition only `0` underlies a commutative
algebra; `1` has a unit and no multiplication, and `-1` a multiplication and no unit. -/
theorem exists_commutativeAlgebraForget_int_iff (n : ℤ) :
    (∃ α, (commutativeAlgebraForget (SumFam.proj ℤ)).app (op ⦋0⦌) α = element n) ↔ n = 0 := by
  rw [exists_commutativeAlgebraForget_sum_iff]
  omega

/-- For the disjoint union of sets every set underlies a commutative algebra: two copies of it
fold to one, and no copy of it receives the map from the empty set. -/
theorem exists_commutativeAlgebraForget_type (X : Type) :
    ∃ α, ((commutativeAlgebraForget TypeFam.proj).app (op ⦋0⦌) α).1 =
      (ComposableArrows.mk₀ (⟨1, fun _ => X⟩ : TypeFam) : (nerve TypeFam) _⦋0⦌) :=
  ⟨⟨_, (homVertexEquiv_mem_operadAlgebras_iff _ _ _).2
    (FurtherTheory.SetModules.isOperadMap_constants X)⟩,
    (commutativeAlgebraForget_app TypeFam.proj _ _ rfl).trans (ComposableArrows.ext₀ rfl)⟩

end Genuine

/-! ### Monoids -/

section Monoids

/-- The commutative algebra of a commutative monoid in sets with the cartesian product. -/
noncomputable def monoidAlgebra (M : Type) [CommMonoid M] :
    (commutativeAlgebras TypeProd.proj) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (nerveMap (TypeProd.commMonoidFunctor M)),
    (homVertexEquiv_mem_operadAlgebras_iff _ _ _).2 (TypeProd.isOperadMap_commMonoidFunctor M)⟩

/-- A set, as an object of the underlying infinity-category. -/
noncomputable def setObject (X : Type) : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌ :=
  TypeProd.underlyingIso.hom.app _ (ComposableArrows.mk₀ X)

/-- The underlying object of the algebra of a monoid is the underlying set. -/
theorem commutativeAlgebraForget_monoidAlgebra (M : Type) [CommMonoid M] :
    (commutativeAlgebraForget TypeProd.proj).app (op ⦋0⦌) (monoidAlgebra M) = setObject M :=
  Subtype.ext ((commutativeAlgebraForget_app TypeProd.proj _ _ rfl).trans
    (ComposableArrows.ext₀ rfl))

/-- A nonempty set carries a commutative monoid structure. -/
theorem nonempty_commMonoid (X : Type) [Nonempty X] : Nonempty (CommMonoid X) := by
  classical
  obtain ⟨e⟩ := ‹Nonempty X›
  obtain ⟨c, hc⟩ : ∃ c : X, c = e → ∀ x : X, x = e := by
    by_cases h : ∀ x : X, x = e
    · exact ⟨e, fun _ => h⟩
    · push Not at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun h => absurd h hc⟩
  exact ⟨{
    mul := fun a b => if a = e then b else if b = e then a else c
    one := e
    mul_assoc := fun a b d => by
      change (if (if a = e then b else if b = e then a else c) = e then d else if d = e then
        (if a = e then b else if b = e then a else c) else c) = (if a = e then
          (if b = e then d else if d = e then b else c) else if
            (if b = e then d else if d = e then b else c) = e then a else c)
      by_cases ha : a = e <;> by_cases hb : b = e <;> by_cases hd : d = e <;>
        by_cases hce : c = e <;> simp_all
    one_mul := fun a => if_pos rfl
    mul_one := fun a => by
      change (if a = e then e else if e = e then a else c) = a
      by_cases ha : a = e <;> simp_all
    mul_comm := fun a b => by
      change (if a = e then b else if b = e then a else c) =
        if b = e then a else if a = e then b else c
      by_cases ha : a = e <;> by_cases hb : b = e <;> simp_all }⟩

/-- In sets with the cartesian product exactly the nonempty sets underlie commutative algebras:
the empty set has no unit, and every other set carries a commutative monoid structure. -/
theorem exists_commutativeAlgebraForget_prod_iff (X : Type) :
    (∃ α, (commutativeAlgebraForget TypeProd.proj).app (op ⦋0⦌) α = setObject X) ↔
      Nonempty X := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨E, hE⟩ := (homVertexEquiv NFin.{1} _).surjective α.1
    have hop : IsOperadMap (𝟙 NFin.{1}) TypeProd.proj E :=
      (homVertexEquiv_mem_operadAlgebras_iff _ _ E).1 (hE.symm ▸ α.2)
    have hX : E.app _ (NFin.pt 1) = ComposableArrows.mk₀ (TypeProd.single.obj X) :=
      (commutativeAlgebraForget_app _ E α hE.symm).symm.trans
        ((congrArg Subtype.val hα).trans (ComposableArrows.ext₀ rfl))
    let u : FinPtd.of.{1} 0 ⟶ FinPtd.of 1 := fun i => i.elim0
    obtain ⟨Y, Z, f, hf⟩ := ComposableArrows.mk₁_surjective
      (E.app (op ⦋1⦌) (ComposableArrows.mk₁ u))
    have hp := (nerveMap_app_mk₁ TypeProd.index f).symm.trans
      ((congrArg (TypeProd.proj.app (op ⦋1⦌)) hf).symm.trans
        (congrArg (fun φ : NFin.{1} ⟶ NFin.{1} => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ u)) hop.1))
    have hY : Y.card = 0 := congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 0).card) hp
    have hZ : ComposableArrows.mk₀ Z = ComposableArrows.mk₀ (TypeProd.single.obj X) := by
      refine Eq.trans ?_ ((congrArg (E.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
        NFin.{1}.δ 0 (ComposableArrows.mk₁ u) = NFin.pt.{1} 1)).trans hX)
      refine Eq.trans ?_ (SSet.δ_naturality_apply E 0 _).symm
      exact Eq.trans (b := (nerve TypeProd).δ 0 (ComposableArrows.mk₁ f))
        (ComposableArrows.ext₀ rfl) (congrArg ((nerve TypeProd).δ 0) hf).symm
    obtain rfl : Z = TypeProd.single.obj X :=
      congrArg (fun s : ComposableArrows TypeProd 0 => s.obj 0) hZ
    exact ⟨f.map (0 : Fin 1) fun i => (Fin.cast hY i).elim0⟩
  · intro h
    obtain ⟨_⟩ := nonempty_commMonoid X
    exact ⟨monoidAlgebra X, commutativeAlgebraForget_monoidAlgebra X⟩

/-- In sets with the cartesian product every commutative algebra is a commutative monoid: it is a
functor `S`, and there is exactly one commutative monoid structure on the points of the set
`S {*, 1}` for which the map that folds `{*, 1, 2}` onto `{*, 1}` is the multiplication. -/
theorem existsUnique_commMonoid_of_commutativeAlgebras
    (α : (commutativeAlgebras TypeProd.proj) _⦋0⦌) :
    ∃ S : FinPtd.{1} ⥤ TypeProd, α.1 = homVertexEquiv _ _ (nerveMap S) ∧
      ∃! _m : CommMonoid (TypeProd.noMember ⟶ S.obj (FinPtd.of 1)),
        ∀ p : TypeProd.noMember ⟶ S.obj (FinPtd.of 2), p ≫ S.map (FinPtd.fold 2) =
          (p ≫ S.map (FinPtd.rho 2 0)) * (p ≫ S.map (FinPtd.rho 2 1)) := by
  obtain ⟨E, hE⟩ := (homVertexEquiv NFin.{1} _).surjective α.1
  obtain ⟨S, rfl⟩ : ∃ S, nerveMap S = E := ⟨_, nerveMap_functorOfNerveMap E⟩
  exact ⟨S, hE.symm, TypeProd.existsUnique_commMonoid
    ((homVertexEquiv_mem_operadAlgebras_iff _ _ _).1 (hE.symm ▸ α.2))⟩

/-- A homomorphism of commutative monoids, as a transformation of the families of copies. -/
def homTransformation {M N : Type} [CommMonoid M] [CommMonoid N] (φ : M →* N) :
    TypeProd.commMonoidFunctor M ⟶ TypeProd.commMonoidFunctor N where
  app a := ⟨some, fun j x => φ (x j rfl)⟩
  naturality {a b} f := TypeProd.hom_ext (funext fun i => Option.bind_fun_some (f i)) fun j x => by
    let f' : Fin a.card → Option (Fin b.card) := f
    let x' : ∀ i, f' i = some j → M := fun i hi => x i (by
      change (f' i).bind some = some j
      rw [hi]
      rfl)
    change φ (TypeProd.fibreProd M f' j x') = TypeProd.fibreProd N f' j fun i hi => φ (x' i hi)
    refine (map_prod φ _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
    split_ifs
    · rfl
    · exact map_one φ

/-- The value of an edge of maps at a vertex is the restriction of its cylinder. -/
theorem evalVertex_yonedaEquiv_curry {O X : SSet.{u}} (H : O ⊗ Δ[1] ⟶ X) (a : O _⦋0⦌) :
    (evalVertex X a).app (op ⦋1⦌) (yonedaEquiv (MonoidalClosed.curry H)) =
      yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H) := by
  rw [← yonedaEquiv_comp]
  refine congrArg yonedaEquiv ?_
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp (MonoidalClosed.curry H), ← lift_whiskerLeft_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- The morphisms of commutative algebras in sets with the cartesian product are the
homomorphisms: a map between the underlying sets of two commutative monoids underlies a morphism
of algebras exactly when it preserves the unit and the products. -/
theorem exists_edge_monoidAlgebra_iff {M N : Type} [CommMonoid M] [CommMonoid N] (f : M → N) :
    (∃ e : Edge (monoidAlgebra M) (monoidAlgebra N),
      (commutativeAlgebraForget TypeProd.proj).app (op ⦋1⦌) e.edge =
        TypeProd.underlyingIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (↾f))) ↔
      f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y := by
  constructor
  · rintro ⟨⟨⟨e, he⟩, hs, ht⟩, hf⟩
    obtain ⟨g, rfl⟩ := yonedaEquiv.surjective e
    obtain ⟨H, rfl⟩ : ∃ H, MonoidalClosed.curry H = g :=
      ⟨MonoidalClosed.uncurry g, MonoidalClosed.curry_uncurry g⟩
    have h₀ : ι₀ ≫ H = nerveMap (TypeProd.commMonoidFunctor M) :=
      (homVertexEquiv NFin.{1} (nerve TypeProd)).injective
        ((SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H).symm.trans (congrArg Subtype.val hs))
    have h₁ : ι₁ ≫ H = nerveMap (TypeProd.commMonoidFunctor N) :=
      (homVertexEquiv NFin.{1} (nerve TypeProd)).injective
        ((SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H).symm.trans (congrArg Subtype.val ht))
    let T := homotopyTransformation H h₀ h₁
    have hT : T.app (FinPtd.of.{1} 1) = TypeProd.single.map (↾f) := by
      have h : ComposableArrows.mk₁ (T.app (FinPtd.of.{1} 1)) =
          ComposableArrows.mk₁ (TypeProd.single.map (↾f)) := by
        refine (component_nerveHomotopy T (FinPtd.of.{1} 1)).symm.trans ?_
        rw [← eq_nerveHomotopy H h₀ h₁]
        exact (evalVertex_yonedaEquiv_curry H (NFin.pt.{1} 1)).symm.trans
          ((congrArg Subtype.val hf).trans (nerveMap_app_mk₁ TypeProd.single (↾f)))
      obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 h
      exact h'.trans ((Category.id_comp _).trans (Category.comp_id _))
    have key : ∀ {n : ℕ} (α : FinPtd.of.{1} n ⟶ FinPtd.of 1) (x : Fin n → M),
        f (TypeProd.fibreProd M α 0 fun i _ => x i) =
          TypeProd.fibreProd N α 0 fun j _ => (T.app (FinPtd.of.{1} n)).map j fun i _ => x i :=
      fun {n} α x => by
        have h := T.naturality α
        rw [hT] at h
        exact TypeProd.map_eq_of_eq h (0 : Fin 1) fun i _ => x i
    have rho : ∀ {P : Type} [CommMonoid P] (i : Fin 2) (y : Fin 2 → P),
        TypeProd.fibreProd P (FinPtd.rho.{1} 2 i) (0 : Fin 1) (fun j _ => y j) = y i := fun i y =>
      (Finset.prod_eq_single i (fun j _ hj => dif_neg fun h => nomatch h.symm.trans (if_neg hj))
        fun h => absurd (Finset.mem_univ i) h).trans (dif_pos (if_pos rfl))
    have two : ∀ {P : Type} [CommMonoid P] (y : Fin 2 → P),
        TypeProd.fibreProd P (fun _ : Fin 2 => some (0 : Fin 1)) 0 (fun j _ => y j) = y 0 * y 1 :=
      fun y => Fin.prod_univ_two _
    refine ⟨key (fun i => i.elim0) fun i => i.elim0, fun x y => ?_⟩
    let t : Fin 2 → N := fun j => (T.app (FinPtd.of.{1} 2)).map j fun i _ => ![x, y] i
    have hr : ∀ i, f (![x, y] i) = t i := fun i =>
      (congrArg f (rho i ![x, y])).symm.trans ((key (FinPtd.rho.{1} 2 i) ![x, y]).trans (rho i t))
    refine (congrArg f (two ![x, y])).symm.trans
      ((key (fun _ => some 0 : FinPtd.of.{1} 2 ⟶ FinPtd.of 1) ![x, y]).trans ((two t).trans ?_))
    exact (congrArg₂ (· * ·) (hr 0) (hr 1)).symm
  · rintro ⟨h₁, h₂⟩
    let φ : M →* N := ⟨⟨f, h₁⟩, h₂⟩
    obtain ⟨e, he⟩ := FurtherTheory.SectionEdges.exists_edge_of_cylinder TypeProd.proj (𝟙 _) _
      (nerveHomotopy (homTransformation φ))
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight _ TypeProd.index).trans
        ((congrArg nerveHomotopy (by ext n; rfl : Functor.whiskerRight (homTransformation φ)
          TypeProd.index = 𝟙 (TypeProd.commMonoidFunctor M ⋙ TypeProd.index))).trans
            (nerveHomotopy_id _))) (monoidAlgebra M) (monoidAlgebra N)
        (congrArg (homVertexEquiv _ _) (ι₀_nerveHomotopy _))
        (congrArg (homVertexEquiv _ _) (ι₁_nerveHomotopy _))
    refine ⟨e, Subtype.ext ((he _).trans ?_)⟩
    exact (component_nerveHomotopy (homTransformation φ) (FinPtd.of.{1} 1)).trans
      (nerveMap_app_mk₁ TypeProd.single (↾f)).symm

/-- A set may underlie several commutative algebras: the truth values are one by conjunction and
another by disjunction. -/
theorem not_injective_commutativeAlgebraForget_prod :
    ¬ Function.Injective ((commutativeAlgebraForget TypeProd.proj).app (op ⦋0⦌)) := by
  intro h
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂ : CommMonoid Bool, m₁.one ≠ m₂.one :=
    ⟨{ mul := and, one := true, mul_assoc := by decide, one_mul := by decide,
       mul_one := by decide, mul_comm := by decide },
     { mul := or, one := false, mul_assoc := by decide, one_mul := by decide,
       mul_one := by decide, mul_comm := by decide }, Bool.noConfusion⟩
  have key : ∀ β, @monoidAlgebra Bool m₁ = β → ∃ e : Edge (@monoidAlgebra Bool m₁) β,
      (commutativeAlgebraForget TypeProd.proj).app (op ⦋1⦌) e.edge =
        TypeProd.underlyingIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (↾(id : Bool → Bool))) := by
    rintro _ rfl
    exact (@exists_edge_monoidAlgebra_iff Bool Bool m₁ m₁ id).2 ⟨rfl, fun _ _ => rfl⟩
  exact hm ((@exists_edge_monoidAlgebra_iff Bool Bool m₁ m₂ id).1 (key _ (h
    ((@commutativeAlgebraForget_monoidAlgebra Bool m₁).trans
      (@commutativeAlgebraForget_monoidAlgebra Bool m₂).symm)))).1

/-- Every monoid, commutative or not, is an associative algebra in sets with the cartesian
product, and its underlying set is the underlying object. -/
theorem exists_associativeAlgebraForget_monoid (M : Type) [Monoid M] :
    ∃ α, α.1 = homVertexEquiv _ _ (FoundationalLemmas.monoidDeltaMap M) ∧
      (associativeAlgebraForget TypeProd.proj).app (op ⦋0⦌) α = setObject M := by
  obtain ⟨α, hα⟩ := (homVertexEquiv_mem_algebraObjects_iff (associativeMonoidal TypeProd.proj)
    (FoundationalLemmas.monoidDeltaMap M)).2 (FoundationalLemmas.monoidDeltaAlg M).2
  refine ⟨α, hα, ?_⟩
  refine Subtype.ext ((congrArg ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _)
    (algebraForget_app (associativeMonoidal TypeProd.proj) _ α hα)).trans ?_)
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.corolla.{1} 1))
    (FoundationalLemmas.monoidDeltaMap_fst M)).trans ((nerveMap_app_mk₀ _ _).trans ?_)
  exact (congrArg (fun n => (ComposableArrows.mk₀ (⟨n, fun _ => M⟩ : TypeProd) :
    (nerve TypeProd) _⦋0⦌)) (DeltaN.numCells_corolla.{1} 1)).trans (ComposableArrows.ext₀ rfl)

end Monoids

/-- The commutative algebras of a symmetric monoidal infinity-category form an
infinity-category. -/
theorem quasicategory_commutativeAlgebras_proj (C : SymmetricMonoidalInfinityCategory.{u}) :
    Quasicategory (commutativeAlgebras C.proj) :=
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (fibre ((ihom NFin.{u}).map C.proj)
      (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _)) : SSet.{u}) := inferInstance
  quasicategory_inf_fullSubcomplex _ _

/-- The associative algebras of a symmetric monoidal infinity-category form an
infinity-category. -/
theorem quasicategory_algebraObjects_proj (C : SymmetricMonoidalInfinityCategory.{u}) :
    Quasicategory (algebraObjects (associativeMonoidal C.proj)) :=
  have : InnerFibration (associativeMonoidal C.proj) :=
    (isDeltaMonoidal_associativeMonoidal C).isCoCartesianFibration.1
  have : Quasicategory (fibre ((ihom (NDelta.{u} 1)).map (associativeMonoidal C.proj))
      (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) : SSet.{u}) := inferInstance
  quasicategory_inf_fullSubcomplex _ _

/-! ### Compatibility of the forgetful maps -/

section Forget

variable {C V : SSet.{u}}

/-- The object underlying an algebra lies over `[1]`. -/
theorem app_algebraForget_eq_corolla (p : C ⟶ NDelta.{u} 1) (x : (algebraObjects p) _⦋0⦌) :
    p.app _ ((algebraForget p).app _ x).1 = NDelta.corolla 1 :=
  (vertex_mem_fibre_iff _ _ _).1 ((algebraForget p).app _ x).2

/-- The object underlying an associative algebra lies over `{*, 1}`. -/
theorem app_associativeAlgebraForget_eq_pt (q : V ⟶ NFin.{u})
    (x : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    q.app _ ((associativeAlgebraForget q).app _ x).1 = NFin.pt 1 :=
  (vertex_mem_fibre_iff _ _ _).1 ((associativeAlgebraForget q).app _ x).2

/-- The object underlying a commutative algebra lies over `{*, 1}`. -/
theorem app_commutativeAlgebraForget_eq_pt (q : V ⟶ NFin.{u})
    (x : (commutativeAlgebras q) _⦋0⦌) :
    q.app _ ((commutativeAlgebraForget q).app _ x).1 = NFin.pt 1 :=
  (vertex_mem_fibre_iff _ _ _).1 ((commutativeAlgebraForget q).app _ x).2

/-- The object underlying an associative algebra of `q` is the image in `V` of its value at
`[1]`. -/
theorem associativeAlgebraForget_app_val (q : V ⟶ NFin.{u})
    (A : NDelta.{u} 1 ⟶ associativeMonoidalTotal q)
    (x : (algebraObjects (associativeMonoidal q)) _⦋0⦌)
    (hx : x.1 = homVertexEquiv (NDelta.{u} 1) (associativeMonoidalTotal q) A) :
    ((associativeAlgebraForget q).app _ x).1 =
      (pullback.fst q (NDelta.cut.{u} 1)).app _ (A.app _ (NDelta.corolla 1)) :=
  congrArg ((pullback.fst q (NDelta.cut.{u} 1)).app _)
    (algebraForget_app (associativeMonoidal q) A x hx)

/-- A commutative algebra gives an associative algebra with the same underlying object. -/
theorem exists_algebraObjects_of_commutativeAlgebras (q : V ⟶ NFin.{u})
    (x : (commutativeAlgebras q) _⦋0⦌) :
    ∃ y : (algebraObjects (associativeMonoidal q)) _⦋0⦌,
      (associativeAlgebraForget q).app _ y = (commutativeAlgebraForget q).app _ x := by
  obtain ⟨E, hE⟩ := (homVertexEquiv NFin.{u} V).surjective x.1
  have hop : IsOperadMap (𝟙 NFin.{u}) q E :=
    (homVertexEquiv_mem_operadAlgebras_iff _ _ E).1 (hE.symm ▸ x.2)
  let A : NDelta.{u} 1 ⟶ associativeMonoidalTotal q :=
    pullback.lift (NDelta.cut.{u} 1 ≫ E) (𝟙 _)
      (by rw [Category.assoc, hop.1, Category.comp_id, Category.id_comp])
  have hfst : A ≫ pullback.fst q (NDelta.cut.{u} 1) = NDelta.cut.{u} 1 ≫ E :=
    pullback.lift_fst _ _ _
  have hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (associativeMonoidal q) A := by
    refine ⟨pullback.lift_snd _ _ _, fun e _ hi => ?_⟩
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) ?_
    rw [show (pullback.fst q (NDelta.cut.{u} 1)).app _ (A.app _ e) =
      E.app _ ((NDelta.cut.{u} 1).app _ e) from
        congrFun (congrArg (fun φ => φ.app (op ⦋1⦌)) hfst) e]
    have hin : IsInertEdgeOver (𝟙 NFin.{u}) ((NDelta.cut.{u} 1).app _ e) :=
      ⟨fun j => DeltaN.existsUnique_cut_map_eq_some_of_isInert hi j, isCoCartesianEdge_id _⟩
    exact (hop.2 _ hin).2
  obtain ⟨y, hy⟩ := (homVertexEquiv_mem_algebraObjects_iff _ A).2 hA
  refine ⟨y, Subtype.ext ?_⟩
  rw [associativeAlgebraForget_app_val q A y hy, commutativeAlgebraForget_app q E x hE.symm]
  exact (congrFun (congrArg (fun φ => φ.app (op ⦋0⦌)) hfst) _).trans
    (congrArg (E.app _) cut_corolla)

/-- The forgetful map of commutative algebras is restriction to the generating object: on
every simplex it is composition with the inclusion of the point `{*, 1}`, followed by the
identification of the maps out of a point with their values. -/
theorem commutativeAlgebraForget_eq_restriction (q : V ⟶ NFin.{u}) :
    commutativeAlgebraForget q ≫ (underlying q).ι =
      (operadAlgebras (𝟙 NFin.{u}) q).ι ≫
        (MonoidalClosed.pre (SSet.const (X := Δ[0]) (NFin.pt.{u} 1))).app V ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[0]).app V := by
  rw [show commutativeAlgebraForget q ≫ (underlying q).ι =
    (operadAlgebras (𝟙 NFin.{u}) q).ι ≫ evalVertex V (NFin.pt 1) from Subcomplex.lift_ι _ _]
  refine congrArg ((operadAlgebras (𝟙 NFin.{u}) q).ι ≫ ·) ?_
  rw [comp_lift_assoc, comp_const, Category.comp_id, evalVertex]
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      ((MonoidalClosed.pre (SSet.const (X := Δ[0]) (NFin.pt.{u} 1))).app V) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom NFin.{u}).obj V)) ≫
        Δ[0] ◁ (MonoidalClosed.pre (SSet.const (X := Δ[0]) (NFin.pt.{u} 1))).app V := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, MonoidalClosed.id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc,
    const_comp]
  congr 1

end Forget

/-! ### Monoids, truth values and joins -/

/-- Every vertex of the infinity-category of algebras is given by an algebra. -/
theorem exists_isDeltaAlg_vertex {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    (x : (algebraObjects p) _⦋0⦌) :
    ∃ A, IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A ∧ x.1 = homVertexEquiv (NDelta.{u} 1) C A := by
  obtain ⟨A, hA⟩ := (homVertexEquiv (NDelta.{u} 1) C).surjective x.1
  exact ⟨A, (homVertexEquiv_mem_algebraObjects_iff p A).1 ⟨x, hA.symm⟩, hA.symm⟩

/-- In the bar construction of a monoid there is exactly one algebra, and the object underlying
it is the unit: no other element carries an algebra structure. -/
theorem algebraObjects_monoid (M : Type u) [Monoid M] :
    (∃ x : (algebraObjects (nerveMap (CategoryOfElements.π (MonoidBar.barFunctor M)))) _⦋0⦌,
      x.1 = homVertexEquiv (NDelta.{u} 1) (nerve (MonoidBar.barFunctor M).Elements)
        (MonoidBar.unitSection M)) ∧
    ∀ x : (algebraObjects (nerveMap (CategoryOfElements.π (MonoidBar.barFunctor M)))) _⦋0⦌,
      ((algebraForget (nerveMap (CategoryOfElements.π (MonoidBar.barFunctor M)))).app _ x).1.obj 0 =
        ⟨op (DeltaN.corolla.{u} 1), fun _ => 1⟩ := by
  refine ⟨(homVertexEquiv_mem_algebraObjects_iff _ _).2 (MonoidBar.isDeltaAlg_unitSection M),
    fun x => ?_⟩
  obtain ⟨A, hA, hx⟩ := exists_isDeltaAlg_vertex x
  rw [algebraForget_app _ A x hx, MonoidBar.eq_unitSection_of_isDeltaAlg hA]
  exact MonoidBar.unitSection_app_corolla M

/-- The monoidal infinity-category underlying the symmetric monoidal infinity-category of a
commutative monoid is the bar construction of the monoid. -/
theorem exists_iso_bar_associativeMonoidal (M : Type u) [CommMonoid M] :
    ∃ e : nerve (MonoidBar.barFunctor.{u} M).Elements ≅
        associativeMonoidalTotal
          (nerveMap (CategoryOfElements.π (SymmetricMonoidalSanity.monoidFunctor M))),
      e.hom ≫ associativeMonoidal
          (nerveMap (CategoryOfElements.π (SymmetricMonoidalSanity.monoidFunctor M))) =
        nerveMap (CategoryOfElements.π (MonoidBar.barFunctor M)) := by
  obtain ⟨t, sq⟩ := DeltaOfSymmetricSanity.isDeltaOfSymmetric_monoid M
  exact ⟨sq.isoPullback, sq.isoPullback_hom_snd⟩

/-- The monoidal infinity-category underlying the truth values has one object over `[0]`. -/
theorem eq_of_mem_fibre_zero
    (x y : (associativeMonoidalTotal PropFam.proj.{u}) _⦋0⦌)
    (hx : (associativeMonoidal PropFam.proj.{u}).app _ x = NDelta.pt fun _ => ⦋0⦌)
    (hy : (associativeMonoidal PropFam.proj.{u}).app _ y = NDelta.pt fun _ => ⦋0⦌) : x = y := by
  have sq := PropFam.isPullback_deltaProj.{u} 1
  let b : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  obtain ⟨p, hp⟩ := PropFam.exists_eq_pullVertex_of_fibre (Φ := DeltaN.cut.{u} 1) sq b
    ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  obtain ⟨q, hq⟩ := PropFam.exists_eq_pullVertex_of_fibre (Φ := DeltaN.cut.{u} 1) sq b
    ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  refine hp.trans (Eq.trans (congrArg _ (funext fun i => ?_)) hq.symm)
  exact (Fin.cast
    (show DeltaN.numCells (fun _ : Fin 1 => ⦋0⦌) = 0 from Fin.prod_univ_one _) i).elim0

/-- In the truth values with disjunction every object underlies exactly one associative
algebra. -/
theorem bijective_algebraForget_truthValues :
    Function.Bijective ((algebraForget (associativeMonoidal PropFam.proj.{u})).app (op ⦋0⦌)) := by
  have sq := PropFam.isPullback_deltaProj.{u} 1
  constructor
  · intro x y h
    obtain ⟨A, hA, hx⟩ := exists_isDeltaAlg_vertex x
    obtain ⟨B, hB, hy⟩ := exists_isDeltaAlg_vertex y
    obtain ⟨P, rfl⟩ := (PropFam.isDeltaAlg_id_iff sq A).1 hA
    obtain ⟨Q, rfl⟩ := (PropFam.isDeltaAlg_id_iff sq B).1 hB
    have h' := (algebraForget_app _ _ x hx).symm.trans
      ((congrArg Subtype.val h).trans (algebraForget_app _ _ y hy))
    have h'' := ((PropFam.constAlg_app sq P (op (DeltaN.corolla.{u} 1))).symm.trans h').trans
      (PropFam.constAlg_app sq Q (op (DeltaN.corolla.{u} 1)))
    have hPQ : P = Q := congrFun (PropFam.pullVertex_injective (Φ := DeltaN.cut.{u} 1) sq _ h'')
      (Fin.cast (DeltaN.numCells_corolla.{u} 1).symm 0)
    exact Subtype.ext (hx.trans (hPQ ▸ hy.symm))
  · intro v
    obtain ⟨a, ha⟩ := PropFam.exists_eq_pullVertex_of_fibre (Φ := DeltaN.cut.{u} 1) sq
      (op (DeltaN.corolla.{u} 1)) v
    let P : Prop := a (Fin.cast (DeltaN.numCells_corolla.{u} 1).symm 0)
    obtain ⟨x, hx⟩ := (homVertexEquiv_mem_algebraObjects_iff (associativeMonoidal PropFam.proj.{u})
      (PropFam.constAlg sq P)).2 ((PropFam.isDeltaAlg_id_iff sq _).2 ⟨P, rfl⟩)
    refine ⟨x, Subtype.ext ((algebraForget_app _ _ x hx).trans ?_)⟩
    refine (PropFam.constAlg_app sq P _).trans (Eq.trans ?_ ha.symm)
    exact congrArg _ (funext fun i => congrArg a (DeltaN.eq_of_numCells_corolla.{u} _ i))

/-- The infinity-category of commutative algebras of a partial order with finite joins has an
edge between the algebras of two elements exactly when they are in this order. -/
theorem exists_edge_commutativeAlgebras_join_iff {L : Type u} [SemilatticeSup L] [OrderBot L]
    (a b : L) :
    (∃ e : (commutativeAlgebras (JoinFam.proj L)) _⦋1⦌,
      ((commutativeAlgebras (JoinFam.proj L)).δ 1 e).1 =
        homVertexEquiv NFin.{u} (nerve (JoinFam L)) (nerveMap (JoinFam.constSection a)) ∧
      ((commutativeAlgebras (JoinFam.proj L)).δ 0 e).1 =
        homVertexEquiv NFin.{u} (nerve (JoinFam L)) (nerveMap (JoinFam.constSection b))) ↔
      a ≤ b :=
  Iff.trans ⟨fun ⟨e, h⟩ => ⟨e.1, e.2, h⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩
    (exists_edge_operadAlgebras_constSection_iff a b)

/-! ### Sections that are no algebras -/

/-- The base with pairs of morphisms, over itself by the first, has sections, the diagonal for
one, and no algebra: the inclusion of `[0]` at the last vertex of `[1]` is inert, and no
morphism between these two objects is invertible. -/
theorem not_nonempty_algebraObjects_pairs :
    ¬ Nonempty ((algebraObjects (nerveMap
      (inducedFunctor (fun b : (DeltaN.{0} 1)ᵒᵖ => (b, b)) ⋙
        CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (DeltaN.{0} 1)ᵒᵖ) :
      nerve (InducedCategory _ (fun b : (DeltaN.{0} 1)ᵒᵖ => (b, b))) ⟶ NDelta.{0} 1)) _⦋0⦌) := by
  rintro ⟨α⟩
  obtain ⟨A, hA⟩ := (homVertexEquiv (NDelta.{0} 1) _).surjective α.1
  obtain ⟨hsec, h⟩ := (homVertexEquiv_mem_algebraObjects_iff _ A).1 ⟨α, hA.symm⟩
  let f : op (DeltaN.of.{0} fun _ : Fin 1 => ⦋1⦌) ⟶ op (DeltaN.of fun _ => ⦋0⦌) :=
    Quiver.Hom.op fun _ => SimplexCategory.δ (0 : Fin 2)
  have hco := h (ComposableArrows.mk₁ f) (isCoCartesianEdge_id _)
    fun _ i => by fin_cases i; rfl
  obtain ⟨x, y, g, hg⟩ := ComposableArrows.mk₁_surjective
    (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  rw [hg] at hco
  replace hco := (isCoCartesianEdge_nerveMap_mk₁_iff _ _).1 hco
  have hp : ComposableArrows.mk₁ g.hom.1 = ComposableArrows.mk₁ f :=
    ((congrArg ((nerveMap _).app (op ⦋1⦌)) hg).trans (nerveMap_app_mk₁ _ g)).symm.trans
      (congrFun (congrArg (fun φ : NDelta.{0} 1 ⟶ NDelta.{0} 1 => ⇑(φ.app (op ⦋1⦌))) hsec) _)
  obtain rfl : x = op (DeltaN.of.{0} fun _ : Fin 1 => ⦋1⦌) :=
    congrArg (fun s : ComposableArrows (DeltaN.{0} 1)ᵒᵖ 1 => s.obj 0) hp
  obtain rfl : y = op (DeltaN.of.{0} fun _ : Fin 1 => ⦋0⦌) :=
    congrArg (fun s : ComposableArrows (DeltaN.{0} 1)ᵒᵖ 1 => s.obj 1) hp
  obtain ⟨k, ⟨-, hk⟩, -⟩ := hco (z := op (DeltaN.of.{0} fun _ : Fin 1 => ⦋1⦌))
    (InducedCategory.homMk (g.hom.1 ≫ (Quiver.Hom.op fun _ => SimplexCategory.σ (0 : Fin 1) :
      op (DeltaN.of.{0} fun _ : Fin 1 => ⦋0⦌) ⟶ op (DeltaN.of fun _ => ⦋1⦌)), 𝟙 _)) _ rfl
  have e := congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom)
    (congrFun (congrArg Quiver.Hom.unop (congrArg (fun m => m.hom.2) hk)) 0)
  have e0 := congrArg (fun φ => φ 0) e
  have e1 := congrArg (fun φ => φ 1) e
  have key : ∀ (u : ⦋1⦌ ⟶ ⦋0⦌) (v : ⦋0⦌ ⟶ ⦋1⦌), (u ≫ v).toOrderHom 0 = (u ≫ v).toOrderHom 1 :=
    fun u v => congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd ((e0.symm.trans (key _ _)).trans e1)
    (show (0 : Fin 2) ≠ 1 by decide)

/-- The pointed finite sets with pairs of maps, over themselves by the first, have sections and
no commutative algebra: the map from `{*, 1}` to `{*}` is inert, and no map between these two
objects is invertible. -/
theorem not_nonempty_commutativeAlgebras_pairs :
    ¬ Nonempty ((commutativeAlgebras (nerveMap
      (inducedFunctor (fun b : FinPtd.{0} => (b, b)) ⋙
        CategoryTheory.Prod.fst FinPtd.{0} FinPtd.{0}) :
      nerve (InducedCategory _ (fun b : FinPtd.{0} => (b, b))) ⟶ NFin.{0})) _⦋0⦌) := by
  rintro ⟨α⟩
  obtain ⟨A, hA⟩ := (homVertexEquiv NFin.{0} _).surjective α.1
  obtain ⟨hsec, h⟩ := (homVertexEquiv_mem_operadAlgebras_iff (O := NFin.{0}) (𝟙 _) _ A).1
    (hA.symm ▸ α.2)
  let f : FinPtd.of.{0} 1 ⟶ FinPtd.of 0 := fun _ => none
  have hco := (h (ComposableArrows.mk₁ f) ⟨fun b => b.elim0, isCoCartesianEdge_id _⟩).2
  obtain ⟨x, y, g, hg⟩ := ComposableArrows.mk₁_surjective
    (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  rw [hg] at hco
  replace hco := (isCoCartesianEdge_nerveMap_mk₁_iff _ _).1 hco
  have hp : ComposableArrows.mk₁ g.hom.1 = ComposableArrows.mk₁ f :=
    ((congrArg ((nerveMap _).app (op ⦋1⦌)) hg).trans (nerveMap_app_mk₁ _ g)).symm.trans
      (congrFun (congrArg (fun φ : NFin.{0} ⟶ NFin.{0} => ⇑(φ.app (op ⦋1⦌))) hsec) _)
  obtain rfl : x = FinPtd.of.{0} 1 :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 1 => s.obj 0) hp
  obtain rfl : y = FinPtd.of.{0} 0 :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 1 => s.obj 1) hp
  obtain ⟨k, ⟨-, hk⟩, -⟩ := hco (z := FinPtd.of.{0} 1) (InducedCategory.homMk (g.hom.1 ≫
    (fun a => a.elim0 : FinPtd.of.{0} 0 ⟶ FinPtd.of 1), 𝟙 _)) _ rfl
  have e := congrFun (congrArg (fun m => m.hom.2) hk) (0 : Fin 1)
  have key : ∀ (u : FinPtd.of.{0} 1 ⟶ FinPtd.of 0) (v : FinPtd.of.{0} 0 ⟶ FinPtd.of 1),
      (u ≫ v) (0 : Fin 1) = none := fun u v => by
    change (u 0).bind v = none
    cases hu : u (0 : Fin 1) with
    | none => rfl
    | some a => exact a.elim0
  exact Option.some_ne_none _ (e.symm.trans (key _ _))

end InfinityCat.AlgebraObjectsSanity
