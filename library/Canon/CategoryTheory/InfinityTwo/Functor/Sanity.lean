import Canon.CategoryTheory.InfinityTwo.Functor
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityTwo.DiscreteReplete
import Canon.Lemmas.InfinityTwo.OrderedExt
import Canon.Lemmas.InfinityTwo.OrderedLax
import Canon.Lemmas.InfinityTwo.ReflectsVertices
import Canon.Lemmas.InfinityTwo.StepStrings
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Mathlib.Data.ENat.Basic

namespace AdditionalLemmas.TwoReplete

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CategoryTheory.SimplicialObject DiscreteNerve

noncomputable section

/-- A 2-replete functor reflects isomorphism of objects. -/
theorem vertexIso_of_isTwoReplete {S T : SimplicialObject SSet.{u}} {F : StrictFunctor S T}
    (hF : F.IsTwoReplete) {x y : (S _⦋0⦌) _⦋0⦌}
    (h : (T _⦋0⦌).VertexIso ((F.app (op ⦋0⦌)).app _ x) ((F.app (op ⦋0⦌)).app _ y)) :
    (S _⦋0⦌).VertexIso x y :=
  nonempty_hoIso_of_fullyFaithful _ (hF.1 Δ[0]).1 (hF.1 Δ[0]).2 h

/-- A simplicial set as a simplicial object with discrete levels. For the nerve of a partially
ordered set it is the partially ordered set as an `(∞,2)`-category. -/
abbrev levelwise (K : SSet.{u}) : SimplicialObject SSet.{u} :=
  K ⋙ Functor.const SimplexCategoryᵒᵖ

theorem quasicategory_levelwise (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((levelwise K).obj n).Quasicategory := by
  have : SSet.KanComplex ((levelwise K).obj n) := SSet.kanComplex_const _
  infer_instance

/-- The strict functor between simplicial objects with discrete levels that a map of simplicial sets
gives. -/
def levelwiseMap {K L : SSet.{u}} (f : K ⟶ L) : StrictFunctor (levelwise K) (levelwise L) :=
  DeltaMap.ofHom (quasicategory_levelwise K) (quasicategory_levelwise L) (Functor.whiskerRight f _)

/-- A map of simplicial sets that is bijective on vertices, and injective on the edges with given
ends, gives a 2-replete functor. -/
theorem isTwoReplete_levelwiseMap {K L : SSet.{u}} (f : K ⟶ L) [IsIso (f.app (op ⦋0⦌))]
    (hf : ∀ x y : K _⦋1⦌, f.app _ x = f.app _ y → K.δ 1 x = K.δ 1 y → K.δ 0 x = K.δ 0 y → x = y) :
    (levelwiseMap f).IsTwoReplete := by
  have happ (n : SimplexCategoryᵒᵖ) : (levelwiseMap f).app n =
      (Functor.const SimplexCategoryᵒᵖ).map (f.app n) := DeltaMap.ofHom_app _ _ _ n
  have hcell {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) : (levelwiseMap f).cell θ =
      fst _ _ ≫ (levelwise K).map θ ≫ (Functor.const SimplexCategoryᵒᵖ).map (f.app n) :=
    DeltaMap.ofHom_cell _ _ _ θ
  refine ⟨?_, commaLift (lift ((levelwiseMap f).app (op ⦋1⦌))
    (lift ((levelwise K).δ 1) ((levelwise K).δ 0)))
    (lift ((levelwiseMap f).cell (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).op)
      ((levelwiseMap f).cell (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op)) ?_ ?_,
    commaLift_toProd _ _ _ _, commaLift_toArrow _ _ _ _, ?_⟩
  · rw [happ]
    exact fun A => by
      have := isEquivalence_hoEHomMap_of_isIso
        ((Functor.const SimplexCategoryᵒᵖ).map (f.app (op ⦋0⦌))) A
      exact ⟨inferInstance, inferInstance⟩
  · rw [hcell, hcell, happ]
    ext k x
    · exact (NatTrans.naturality_apply f (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).op x)
    · exact (NatTrans.naturality_apply f (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op x)
  · rw [hcell, hcell, happ, happ]
    rfl
  · refine isOneReplete_comma_discrete _ fun x y h => ?_
    rw [commaLift_toProd, happ] at h
    exact hf x y (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h)

/-- The objects of a simplicial set, with their degeneracies. -/
def objects (L : SSet.{u}) : discreteSSet (L _⦋0⦌) ⟶ L where
  app k := ↾fun x => L.map (SimplexCategory.const k.unop ⦋0⦌ 0).op x
  naturality k l f := ConcreteCategory.hom_ext _ _ fun x => by
    change L.map _ x = L.map f (L.map _ x)
    rw [← Functor.map_comp_apply]
    congr 1

/-- The objects of a partially ordered set, with their identities only, form a 2-full
subcategory. -/
theorem isTwoReplete_objects (P : Type u) [PartialOrder P] :
    (levelwiseMap (objects (nerve P))).IsTwoReplete := by
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext; simp
  have h : (objects (nerve P)).app (op ⦋0⦌) = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (nerve P).map g.op x) h₀).trans
      ((nerve P).map_id_apply (op ⦋0⦌) x)
  have : IsIso ((objects (nerve P)).app (op ⦋0⦌)) := h ▸ inferInstance
  exact isTwoReplete_levelwiseMap _ fun _ _ _ h _ => h

/-- The map from two points to one. -/
def collapse : discreteSSet (ULift.{u} Bool) ⟶ discreteSSet PUnit.{u + 1} :=
  (Functor.const _).map (↾fun _ => PUnit.unit)

/-- The functor from two points to one point is not 2-replete: it sends objects that are not
isomorphic to the same object. -/
theorem not_isTwoReplete_collapse : ¬ (levelwiseMap collapse.{u}).IsTwoReplete := fun h => by
  have := eq_of_nonempty_hoIso_discrete (vertexIso_of_isTwoReplete h
    (x := ULift.up true) (y := ULift.up false) ⟨Iso.refl _⟩)
  simp at this

end

end AdditionalLemmas.TwoReplete

namespace AdditionalLemmas.RightLax

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet HigherCat
open CategoryTheory.SimplicialObject

noncomputable section

/-! ### Right-lax functors -/

/-- Value: a map that sends two vertices to the same vertex is idle. -/
theorem isIdle_σ_zero : SimplexCategory.IsIdle (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) :=
  fun _ => (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)).le.trans (Nat.le_succ _)

/-- Value: the face that composes two 1-morphisms is not idle, because it skips a vertex. -/
theorem not_isIdle_δ_one : ¬ SimplexCategory.IsIdle (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌) :=
  fun h => absurd (h 0) (by decide)

section

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S T : SimplicialObject SSet.{u}}

/-- Property: the cells of a lax functor over the chains of maps of `Δ` fit together in all
dimensions: the faces of the cell over a chain are the cells over the sub-chains. So for three maps
the ways to compose their 2-cells agree. -/
theorem whiskerLeft_cells (F : DeltaMap W S T) {m n : SimplexCategory} (φ : m ⟶ n)
    (c : ComposableArrows DeltaOp.{u} n.len) :
    (S.obj (AsSmall.down.obj c.left) ◁ SSet.stdSimplex.map φ) ≫ F.cells c =
      (S.map (AsSmall.down.map (c.map (homOfLE (Fin.zero_le (φ.toOrderHom 0))))) ▷
        SSet.stdSimplex.obj m) ≫
          F.cells (p := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) ≫
            T.map (AsSmall.down.map
              (c.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m.len)))))) :=
  RelativeNerve.whiskerLeft_cells F.hom F.hom_proj φ c

variable (hS : ∀ n, (S.obj n).Quasicategory) (hT : ∀ n, (T.obj n).Quasicategory)
include hS hT

/-- Property: a right-lax functor preserves identities. For an object `x` the 2-cell
`id_{F x} ⇒ F(id_x)` is invertible. -/
theorem isInvertibleEdge_unit (F : LaxMap S T) (x : (S _⦋0⦌) _⦋0⦌) :
    (T _⦋1⦌).IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op)) :=
  F.isInvertibleEdge_cell _ hS hT isIdle_σ_zero x

omit hS hT in
/-- Property: if all 2-morphisms of `T` are invertible, so that `T` is an (∞,1)-category, then each
right-lax functor to `T` is strict. -/
theorem isStrict_of_isOneCategory (hT : IsOneCategory T) (F : LaxMap S T) :
    SSet.PreservesCocartesianEdgesOver (fun _ => True) (totalSpace.proj S) (totalSpace.proj T)
      F.hom := fun e _ he => by
  have hT' (n) : (T.obj n).Quasicategory := have := hT n; inferInstance
  refine (FurtherTheory.InertLifts.isCocartesianEdge_iff _ _).2
    (InfinityCat.Monadicity.isCoCartesianEdge_proj (F := seqDiagram T) (fun _ => hT' _) _ ?_)
  have (i : DeltaOp.{u}) : KanComplex ((seqDiagram T).obj i) := hT _
  exact SSet.nonempty_invStruct_of_kanComplex (Edge.mk' _)

end

/-! ### Right-lax functors between 2-categories with one object -/

section

variable {M N : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M] [CommMonoid N] [Preorder N]
  (f : N → M) (hf : Monotone f) (h₁ : f 1 = 1) (hm : ∀ a b, f a * f b ≤ f (a * b))

/-- Value: a preordered monoid is a 2-category with one object, and a monotone map `f` with
`f 1 = 1` and `f a * f b ≤ f (a * b)` is a right-lax functor. Its composition 2-cell for `a` and `b`
is invertible exactly when `f (a * b) ≤ f a * f b`. -/
theorem isInvertibleEdge_monoidLax_iff (a b : N) :
    ((monoidChainNerve M) _⦋1⦌).IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const (monoidChainNerve.vertex (MonoidChain.ofList [a, b] 2))) (𝟙 Δ[1]) ≫
        (monoidLax f hf h₁ hm).cell (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op)) ↔
      f (a * b) ≤ f a * f b := by
  obtain ⟨ha, hb, hab⟩ := MonoidChain.ofList_two_entries a b
  refine (isInvertibleEdge_cell_iff _ _ _).trans ?_
  rw [stringAt_monoidLax, stringAt_monoidLax, MonoidChain.le_iff_one, MonoidChain.reindex_apply]
  refine iff_of_eq (congrArg₂ (· ≤ ·) ?_ ?_)
  · exact (kernelString_step _ (0 : Fin 1)).trans (congrArg f hab)
  · refine (MonoidChain.apply_mul_apply _ (i := 0) (j := 1) (l := 2) (by decide)
      (by decide)).symm.trans (congrArg₂ (· * ·) ?_ ?_)
    · exact (kernelString_step _ (0 : Fin 2)).trans (congrArg f ha)
    · exact (kernelString_step _ (1 : Fin 2)).trans (congrArg f hb)

/-- The square of a natural number, for the natural numbers as a monoid under addition. -/
def square (n : Multiplicative ℕ) : Multiplicative ℕ := .ofAdd (n.toAdd ^ 2)

/-- Example: a right-lax functor between (∞,2)-categories that is not strict. The natural numbers
under addition are a 2-category with one object, and the square is a right-lax functor, because
`a² + b² ≤ (a + b)²`. Its composition 2-cells are not all invertible. -/
theorem exists_not_isInvertibleEdge_cell :
    ∃ (F : LaxMap (monoidChainNerve (Multiplicative ℕ))
        (monoidChainNerve (Multiplicative ℕ)))
        (x : ((monoidChainNerve (Multiplicative ℕ)) _⦋2⦌) _⦋0⦌),
      ¬ ((monoidChainNerve (Multiplicative ℕ)) _⦋1⦌).IsInvertibleEdge (SSet.yonedaEquiv
        (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op)) := by
  refine ⟨monoidLax square (fun a b h => ?_) rfl fun a b => ?_, _, fun h =>
    absurd ((isInvertibleEdge_monoidLax_iff square _ _ _ (.ofAdd 1) (.ofAdd 1)).1 h) ?_⟩
  · exact Nat.pow_le_pow_left h 2
  · change a.toAdd ^ 2 + b.toAdd ^ 2 ≤ (a.toAdd + b.toAdd) ^ 2
    nlinarith [Nat.zero_le (a.toAdd * b.toAdd)]
  · change ¬ (1 + 1) ^ 2 ≤ 1 ^ 2 + 1 ^ 2
    decide

end

section

variable {S : SimplicialObject SSet.{u}} {M : Type u} [CommMonoid M] [PartialOrder M]

/-- The element of the monoid that a lax functor gives to a 1-morphism. -/
def entry {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop}
    (F : DeltaMap W S (monoidChainNerve M)) (φ : (S _⦋1⦌) _⦋0⦌) : M :=
  (stringAt F (op ⦋1⦌) φ).1 0 1

variable (hS : ∀ n, (S.obj n).Quasicategory) (F : LaxMap S (monoidChainNerve M))
  (x : (S _⦋2⦌) _⦋0⦌)

include hS in
/-- The value of a right-lax functor at the first and the second 1-morphism of a string. -/
theorem entry_face (i : Fin 3) (hi : SimplexCategory.IsIdle (SimplexCategory.δ i)) :
    entry F ((S.δ i).app _ x) = (stringAt F (op ⦋2⦌) x).1 (i.succAbove 0) (i.succAbove 1) :=
  le_antisymm ((isInvertibleEdge_cell_iff F (SimplexCategory.δ i).op x).1
    (F.isInvertibleEdge_cell _ hS (monoidChainNerve_quasicategory M) hi x) 0 1)
    (reindex_stringAt_le F (SimplexCategory.δ i).op x 0 1)

theorem isIdle_δ (i : Fin 3) (hi : i ≠ 1) :
    SimplexCategory.IsIdle (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌) := fun j => by
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  fin_cases i
  exacts [by decide, absurd rfl hi, by decide]

include hS in
/-- Value: right-lax functors to the 2-category of a partially ordered monoid are
supermultiplicative. -/
theorem entry_mul_entry_le :
    entry F ((S.δ 2).app _ x) * entry F ((S.δ 0).app _ x) ≤ entry F ((S.δ 1).app _ x) := by
  rw [entry_face hS F x 2 (isIdle_δ 2 (by decide)), entry_face hS F x 0 (isIdle_δ 0 (by decide))]
  exact (MonoidChain.apply_mul_apply _ (i := 0) (j := 1) (l := 2) (by decide) (by decide)).le.trans
    (reindex_stringAt_le F (SimplexCategory.δ 1).op x 0 1)

include hS in
/-- Value: a right-lax functor to the 2-category of a partially ordered monoid is multiplicative
where its composition 2-cell is invertible. -/
theorem entry_le_entry_mul (h : ((monoidChainNerve M) _⦋1⦌).IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op))) :
    entry F ((S.δ 1).app _ x) ≤ entry F ((S.δ 2).app _ x) * entry F ((S.δ 0).app _ x) := by
  rw [entry_face hS F x 2 (isIdle_δ 2 (by decide)), entry_face hS F x 0 (isIdle_δ 0 (by decide))]
  exact ((isInvertibleEdge_cell_iff F (SimplexCategory.δ 1).op x).1 h 0 1).trans
    (MonoidChain.apply_mul_apply (stringAt F (op ⦋2⦌) x) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide)).ge

end

/-! ### The values of lax functors to a partially ordered monoid -/

section

open SimplexCategory

variable {S : SimplicialObject SSet.{u}} {M : Type u} [CommMonoid M] [PartialOrder M]
  {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop}

/-- The strings of 1-morphisms of `S`, without their 2-morphisms. -/
abbrev strings (S : SimplicialObject SSet.{u}) : SSet.{u} :=
  S ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

section

variable [MulLeftMono M] (hS : ∀ n, (S.obj n).Quasicategory) {f : (S _⦋1⦌) _⦋0⦌ → M}
  (hf : ∀ e : (S _⦋1⦌) _⦋1⦌, f ((S _⦋1⦌).δ 1 e) ≤ f ((S _⦋1⦌).δ 0 e))
  (hcomp : ∀ x : (S _⦋2⦌) _⦋0⦌, f ((S.δ 2).app _ x) * f ((S.δ 0).app _ x) ≤ f ((S.δ 1).app _ x))
  (hid : ∀ x : (S _⦋0⦌) _⦋0⦌, 1 ≤ f ((S.σ 0).app _ x))
  (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), W θ → ∀ (a : (S.obj (op n)) _⦋0⦌) (j : Fin m.len),
    (stepString (K := strings S) f a).1 (θ.toOrderHom j.castSucc) (θ.toOrderHom j.succ) =
      f ((S.map (mkOfLe _ _ (θ.toOrderHom.monotone (Fin.castSucc_le_succ j))).op).app _ a))

/-- The lax functor that a function on the 1-morphisms gives. -/
def ofSteps : DeltaMap W S (monoidChainNerve M) :=
  weightLax (fun _ a => stepString (K := strings S) f a)
    (fun n e => MonoidChain.le_of_steps_le fun j => by
      rw [stepString_eq_of_succ (K := strings S) f _ (Fin.castSucc_le_succ j) rfl,
        stepString_eq_of_succ (K := strings S) f _ (Fin.castSucc_le_succ j) rfl]
      let g : S.obj n ⟶ S _⦋1⦌ := S.map (mkOfLe _ _ (Fin.castSucc_le_succ j)).op
      exact (congrArg f (NatTrans.naturality_apply g (SimplexCategory.δ 1).op e)).le.trans
        ((hf (g.app _ e)).trans
          (congrArg f (NatTrans.naturality_apply g (SimplexCategory.δ 0).op e)).ge))
    (fun m n θ x => MonoidChain.le_of_steps_le fun j => by
      refine le_trans ?_ (stepString_map_step (K := strings S) f x θ.unop j).ge
      exact stepString_rel (K := strings S) f x (r := (· ≤ ·)) (fun _ _ _ h => mul_le_mul_left h _)
        (fun _ _ _ => le_trans) hcomp hid _)
    hS fun m n θ x hθ => MonoidChain.le_of_steps_le fun j =>
      (stepString_map_step (K := strings S) f x θ.unop j).le.trans (hW θ.unop hθ x j).ge

theorem entry_ofSteps : entry (ofSteps hS hf hcomp hid hW) = f := by
  funext a
  refine (congrArg (fun c : MonoidChain M 1 => c.1 0 1)
    (stringAt_weightLax _ _ _ _ _ (op ⦋1⦌) a)).trans ?_
  refine (stepString_eq_of_succ (K := strings S) (n := 1) f a (Fin.zero_le 1) rfl).trans ?_
  have : mkOfLe (n := 1) 0 1 (Fin.zero_le 1) = 𝟙 _ := Hom.ext_one_left _ _
  rw [this]
  exact congrArg f ((strings S).map_id_apply _ a)

end

section

variable (hS : ∀ n, (S.obj n).Quasicategory) (F : DeltaMap W S (monoidChainNerve M))

/-- The strings of a lax functor increase along the 2-morphisms. -/
theorem stringAt_mono {n : SimplexCategoryᵒᵖ} (e : (S.obj n) _⦋1⦌) :
    stringAt F n ((S.obj n).δ 1 e) ≤ stringAt F n ((S.obj n).δ 0 e) :=
  leOfHom (nerve.homEquiv (C := MonoidChain M n.unop.len) ((Edge.mk' e).map (F.app n)))

include hS in
/-- The strings of a lax functor are compatible with the operators at which it is strict. -/
theorem reindex_stringAt {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (hθ : W θ.unop)
    (x : (S.obj m) _⦋0⦌) :
    MonoidChain.reindex θ.unop.toOrderHom (stringAt F m x) = stringAt F n ((S.map θ).app _ x) :=
  Subtype.ext (le_antisymm (reindex_stringAt_le F θ x) ((isInvertibleEdge_cell_iff F θ x).1
    (F.isInvertibleEdge_cell θ hS (monoidChainNerve_quasicategory M) hθ x)))

include hS in
/-- The product of the values at the two steps of a string of 1-morphisms. -/
theorem entry_mul_entry (h₂ : W (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌))
    (h₀ : W (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌)) (x : (S _⦋2⦌) _⦋0⦌) :
    entry F ((S.δ 2).app _ x) * entry F ((S.δ 0).app _ x) = (stringAt F (op ⦋2⦌) x).1 0 2 :=
  (congrArg₂ (fun c d : MonoidChain M 1 => c.1 0 1 * d.1 0 1)
    (reindex_stringAt hS F (SimplexCategory.δ 2).op h₂ x)
    (reindex_stringAt hS F (SimplexCategory.δ 0).op h₀ x)).symm.trans
      (MonoidChain.apply_mul_apply (stringAt F (op ⦋2⦌) x) (i := 0) (j := 1) (l := 2) (by decide)
        (by decide))

end

theorem isInert_δ_two : IsInert (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) :=
  ⟨0, by decide, Hom.ext_one_left _ _⟩

theorem isInert_δ_zero : IsInert (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) :=
  ⟨1, by decide, Hom.ext_one_left _ _⟩

variable [MulLeftMono M] (hS : ∀ n, (S.obj n).Quasicategory) (f : (S _⦋1⦌) _⦋0⦌ → M)
include hS

/-- Value: a function on the 1-morphisms of `S` with values in a partially ordered monoid is given
by a non-unital right-lax functor exactly when it increases along the 2-morphisms and
`f a * f b ≤ f (a * b)` and `1 ≤ f 1`. -/
theorem exists_nonUnitalRightLaxFunctor_iff :
    (∃ F : NonUnitalRightLaxFunctor S (monoidChainNerve M), entry F = f) ↔
      (∀ e : (S _⦋1⦌) _⦋1⦌, f ((S _⦋1⦌).δ 1 e) ≤ f ((S _⦋1⦌).δ 0 e)) ∧
        (∀ x : (S _⦋2⦌) _⦋0⦌, f ((S.δ 2).app _ x) * f ((S.δ 0).app _ x) ≤ f ((S.δ 1).app _ x)) ∧
          ∀ x : (S _⦋0⦌) _⦋0⦌, 1 ≤ f ((S.σ 0).app _ x) := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨fun e => stringAt_mono F e 0 1, fun x => ?_, fun x => ?_⟩
    · rw [entry_mul_entry hS F isInert_δ_two isInert_δ_zero]
      exact reindex_stringAt_le F (SimplexCategory.δ 1).op x 0 1
    · rw [← MonoidChain.apply_self (stringAt F (op ⦋0⦌) x) 0]
      exact reindex_stringAt_le F (SimplexCategory.σ 0).op x 0 1
  · rintro ⟨hf, hcomp, hid⟩
    refine ⟨ofSteps hS hf hcomp hid ?_, entry_ofSteps hS hf hcomp hid _⟩
    rintro m n θ ⟨j, h, rfl⟩ a i
    exact stepString_eq_of_succ (K := strings S) f a _ (Nat.succ_add i j)

/-- Value: it is given by a right-lax functor exactly when also `f 1 = 1`. -/
theorem exists_rightLaxFunctor_iff :
    (∃ F : RightLaxFunctor S (monoidChainNerve M), entry F = f) ↔
      (∀ e : (S _⦋1⦌) _⦋1⦌, f ((S _⦋1⦌).δ 1 e) ≤ f ((S _⦋1⦌).δ 0 e)) ∧
        (∀ x : (S _⦋2⦌) _⦋0⦌, f ((S.δ 2).app _ x) * f ((S.δ 0).app _ x) ≤ f ((S.δ 1).app _ x)) ∧
          ∀ x : (S _⦋0⦌) _⦋0⦌, f ((S.σ 0).app _ x) = 1 := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨fun e => stringAt_mono F e 0 1, fun x => ?_, fun x => ?_⟩
    · rw [entry_mul_entry hS F (by unfold IsIdle; decide) (by unfold IsIdle; decide)]
      exact reindex_stringAt_le F (SimplexCategory.δ 1).op x 0 1
    · rw [← MonoidChain.apply_self (stringAt F (op ⦋0⦌) x) 0]
      exact (congrArg (fun c : MonoidChain M 1 => c.1 0 1)
        (reindex_stringAt hS F (SimplexCategory.σ 0).op (by unfold IsIdle; decide) x)).symm
  · rintro ⟨hf, hcomp, hid⟩
    refine ⟨ofSteps hS hf hcomp (fun x => (hid x).ge) ?_, entry_ofSteps hS hf hcomp _ _⟩
    intro m n θ hθ a i
    exact stepString_eq_of_le_succ (K := strings S) f a hid _ (hθ i)

/-- Value: it is given by a strict functor exactly when `f a * f b = f (a * b)` and `f 1 = 1`. -/
theorem exists_strictFunctor_iff :
    (∃ F : StrictFunctor S (monoidChainNerve M), entry F = f) ↔
      (∀ e : (S _⦋1⦌) _⦋1⦌, f ((S _⦋1⦌).δ 1 e) ≤ f ((S _⦋1⦌).δ 0 e)) ∧
        (∀ x : (S _⦋2⦌) _⦋0⦌, f ((S.δ 2).app _ x) * f ((S.δ 0).app _ x) = f ((S.δ 1).app _ x)) ∧
          ∀ x : (S _⦋0⦌) _⦋0⦌, f ((S.σ 0).app _ x) = 1 := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨fun e => stringAt_mono F e 0 1, fun x => ?_, fun x => ?_⟩
    · rw [entry_mul_entry hS F trivial trivial]
      exact congrArg (fun c : MonoidChain M 1 => c.1 0 1)
        (reindex_stringAt hS F (SimplexCategory.δ 1).op trivial x)
    · rw [← MonoidChain.apply_self (stringAt F (op ⦋0⦌) x) 0]
      exact (congrArg (fun c : MonoidChain M 1 => c.1 0 1)
        (reindex_stringAt hS F (SimplexCategory.σ 0).op trivial x)).symm
  · rintro ⟨hf, hcomp, hid⟩
    refine ⟨ofSteps hS hf (fun x => (hcomp x).le) (fun x => (hid x).ge) ?_,
      entry_ofSteps hS hf _ _ _⟩
    intro m n θ _ a i
    exact stepString_rel (K := strings S) f a (r := (· = ·)) (fun _ _ _ h => congrArg (· * _) h)
      (fun _ _ _ => Eq.trans) hcomp (fun c => (hid c).symm) _

end

/-! ### Right-lax natural transformations -/

theorem quasicategory_arrow (n : SimplexCategoryᵒᵖ) : (arrow.{u}.obj n).Quasicategory := by
  have : KanComplex (arrow.{u}.obj n) := SSet.kanComplex_const _
  infer_instance

section

variable {S T : SimplicialObject SSet.{u}} (hT : ∀ n, (T.obj n).Quasicategory)
  {F G : StrictFunctor S T} (α : RightLaxTrans F G)

include hT in
/-- Property: at the identities of an object `s` all 2-cells of a right-lax transformation are
invertible. -/
theorem isInvertibleEdge_cell_id (s : (S _⦋0⦌) _⦋0⦌) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (y : (arrow.{u}.obj m) _⦋0⦌) :
    (T.obj n).IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const
      (y, (S.map (SimplexCategory.const m.unop ⦋0⦌ 0).op).app _ s)) (𝟙 Δ[1]) ≫ α.lax.cell θ)) := by
  let H : StrictFunctor arrow.{u} T :=
    ⟨totalSpace.map (lift (𝟙 arrow.{u}) (constAt arrow.{u} s)) ≫ α.lax.hom, by
      rw [Category.assoc, α.lax.hom_proj]; rfl, α.strict_left s⟩
  have h := H.isInvertibleEdge_cell θ quasicategory_arrow hT trivial y
  have hH : H.cell θ = _ := DeltaMap.cells_restrict α.lax _ H rfl _
  rw [hH] at h
  exact h

end

section

variable {S T : SimplicialObject SSet.{u}} (hS : ∀ n, (S.obj n).Quasicategory)
  (hT : ∀ n, (T.obj n).Quasicategory) (H : arrow.{u} ⊗ S ⟶ T)

include hS in
theorem quasicategory_arrow_tensor (n : SimplexCategoryᵒᵖ) :
    ((arrow.{u} ⊗ S).obj n).Quasicategory :=
  have := quasicategory_arrow.{u} n
  have := hS n
  InfinityCat.quasicategory_tensorObj (arrow.{u}.obj n) (S.obj n)

/-- Example: a strict natural transformation, given by a map `[1] × S ⟶ T`, is a right-lax one. -/
def strictTrans : RightLaxTrans
    (DeltaMap.ofHom hS hT (lift (constAt S (arrow.vertex 0)) (𝟙 S) ≫ H) : StrictFunctor S T)
    (DeltaMap.ofHom hS hT (lift (constAt S (arrow.vertex 1)) (𝟙 S) ≫ H) : StrictFunctor S T) where
  lax := DeltaMap.ofHom (quasicategory_arrow_tensor hS) hT H
  strict_left y := (DeltaMap.ofHom (W := fun _ _ _ => True) quasicategory_arrow hT
    (lift (𝟙 arrow.{u}) (constAt arrow.{u} y) ≫ H)).preserves
  strict_right x := (DeltaMap.ofHom (W := fun _ _ _ => True) hS hT
    (lift (constAt S x) (𝟙 S) ≫ H)).preserves
  isInvertible _ _ := (DeltaMap.ofHom (W := fun _ _ _ => True)
    (quasicategory_arrow_tensor hS) hT H).isInvertibleEdge_cell _ (quasicategory_arrow_tensor hS)
      hT trivial _
  source := rfl
  target := rfl

end

/-- The 1-morphism `0 → 1` of `[1]`. -/
def arrowEdge : (arrow.{u} _⦋1⦌) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

section

variable {S : SimplicialObject SSet.{u}} {M : Type u} [CommMonoid M] [PartialOrder M]
  (hS : ∀ n, (S.obj n).Quasicategory) {F G : StrictFunctor S (monoidChainNerve M)}
  (α : RightLaxTrans F G)

/-- The component `α(s)` of a right-lax transformation at an object `s`. -/
def component (s : (S _⦋0⦌) _⦋0⦌) : M :=
  entry α.lax (arrowEdge, (S.σ 0).app _ s)

theorem edge_ext {x y : (Δ[1] : SSet.{u}) _⦋1⦌}
    (h : ∀ i : Fin 2, (stdSimplex.objEquiv x).toOrderHom i = (stdSimplex.objEquiv y).toOrderHom i) :
    x = y :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- Over the identity of an object of `[1]` a right-lax transformation is the functor there. -/
theorem entry_vertex (i : Fin 2) (H : StrictFunctor S (monoidChainNerve M))
    (h : totalSpace.map (lift (constAt S (arrow.vertex i)) (𝟙 S)) ≫ α.lax.hom = H.hom)
    (φ : (S _⦋1⦌) _⦋0⦌) :
    entry α.lax ((arrow.{u}.σ 0).app _ (arrow.vertex i), φ) = entry H φ :=
  congrArg (fun f : S.obj (op ⦋1⦌) ⟶ (monoidChainNerve M).obj (op ⦋1⦌) =>
    (nerveEquiv (C := MonoidChain M 1) (f.app (op ⦋0⦌) φ)).1 0 1)
      (DeltaMap.app_restrict α.lax _ H h.symm (op ⦋1⦌)).symm

include hS in
/-- Value: the components of a right-lax transformation `α : F ⇢ G` have 2-cells
`α(s') ∘ F(φ) ⇒ G(φ) ∘ α(s)`. -/
theorem entry_mul_component_le (φ : (S _⦋1⦌) _⦋0⦌) :
    entry F φ * component α ((S.δ 0).app _ φ) ≤ component α ((S.δ 1).app _ φ) * entry G φ := by
  have h₁ := entry_mul_entry_le (quasicategory_arrow_tensor hS) α.lax
    ((arrow.{u}.σ 0).app _ arrowEdge, (S.σ 1).app _ φ)
  have h₂ := entry_le_entry_mul (quasicategory_arrow_tensor hS) α.lax _
    (α.isInvertible arrowEdge φ)
  have e₂ : ((arrow.{u} ⊗ S).δ 2).app (op ⦋0⦌)
      ((arrow.{u}.σ 0).app _ arrowEdge, (S.σ 1).app _ φ) =
        ((arrow.{u}.σ 0).app _ (arrow.vertex 0), φ) :=
    Prod.ext (edge_ext fun i => by fin_cases i <;> rfl)
      congr($(NatTrans.congr_app (S.δ_comp_σ_succ (i := 1)) (op ⦋0⦌)) φ)
  have e₀ : ((arrow.{u} ⊗ S).δ 0).app (op ⦋0⦌)
      ((arrow.{u}.σ 0).app _ arrowEdge, (S.σ 1).app _ φ) =
        (arrowEdge, (S.σ 0).app _ ((S.δ 0).app _ φ)) :=
    Prod.ext (edge_ext fun i => by fin_cases i <;> rfl) congr($(NatTrans.congr_app
      (S.δ_comp_σ_of_le (i := 0) (j := 0) (by decide)) (op ⦋0⦌)) φ)
  have e₁ : ((arrow.{u} ⊗ S).δ 1).app (op ⦋0⦌)
      ((arrow.{u}.σ 0).app _ arrowEdge, (S.σ 1).app _ φ) = (arrowEdge, φ) :=
    Prod.ext (edge_ext fun i => by fin_cases i <;> rfl)
      congr($(NatTrans.congr_app (S.δ_comp_σ_self (i := 1)) (op ⦋0⦌)) φ)
  have f₂ : ((arrow.{u} ⊗ S).δ 2).app (op ⦋0⦌)
      ((arrow.{u}.σ 1).app _ arrowEdge, (S.σ 0).app _ φ) =
        (arrowEdge, (S.σ 0).app _ ((S.δ 1).app _ φ)) :=
    Prod.ext (edge_ext fun i => by fin_cases i <;> rfl) congr($(NatTrans.congr_app
      (S.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) (op ⦋0⦌)) φ)
  have f₀ : ((arrow.{u} ⊗ S).δ 0).app (op ⦋0⦌)
      ((arrow.{u}.σ 1).app _ arrowEdge, (S.σ 0).app _ φ) =
        ((arrow.{u}.σ 0).app _ (arrow.vertex 1), φ) :=
    Prod.ext (edge_ext fun i => by fin_cases i <;> rfl)
      congr($(NatTrans.congr_app (S.δ_comp_σ_self (i := 0)) (op ⦋0⦌)) φ)
  have f₁ : ((arrow.{u} ⊗ S).δ 1).app (op ⦋0⦌)
      ((arrow.{u}.σ 1).app _ arrowEdge, (S.σ 0).app _ φ) = (arrowEdge, φ) :=
    Prod.ext (edge_ext fun i => by fin_cases i <;> rfl)
      congr($(NatTrans.congr_app (S.δ_comp_σ_succ (i := 0)) (op ⦋0⦌)) φ)
  exact ((congrArg₂ (· * ·) ((congrArg (entry α.lax) e₂).trans
    (entry_vertex α 0 F α.source φ)) (congrArg (entry α.lax) e₀)).ge.trans h₁).trans
      ((congrArg (entry α.lax) (e₁.trans f₁.symm)).le.trans (h₂.trans
        (congrArg₂ (· * ·) (congrArg (entry α.lax) f₂)
          ((congrArg (entry α.lax) f₀).trans (entry_vertex α 1 G α.target φ))).le))

end

section

variable {M N : Type u} [CommMonoid M] [PartialOrder M] [IsOrderedCancelMonoid M] [CommMonoid N]
  [Preorder N] (f g : N →* M) (hf : Monotone f) (hg : Monotone g) (h : ∀ a, f a ≤ g a)

/-- The elements that the right-lax transformation for `f ≤ g` gives to the 1-morphisms of
`[1] × N`: `f a` over the object `0` of `[1]`, and `g a` over the object `1` and over the
1-morphism. -/
def leKernel : StringKernel (seqDiagram (arrow.{u} ⊗ monoidChainNerve N)) M :=
  StringKernel.cylinder (fun _ y a => if y = 1 then g a else f a)
    (fun x y => by by_cases hy : y = 1 <;> simp only [hy, if_true, if_false] <;> assumption)
    (fun x => by by_cases hx : x = 1 <;> simp [hx]) fun {x y z} a b h₁ h₂ => by
      by_cases hz : z = 1
      · by_cases hy : y = 1
        · simp [hz, hy]
        · simpa [hz, hy] using h a
      · have hy : y ≠ 1 := fun hy => hz (by omega)
        simp [hz, hy]

/-- Example: for homomorphisms `f ≤ g`, the right-lax transformation with components `1`. -/
def leTrans : RightLaxTrans (monoidStrict f hf) (monoidStrict g hg) where
  lax := kernelLax (quasicategory_arrow_tensor (monoidChainNerve_quasicategory N))
    (leKernel f g hf hg h)
  strict_left y := (kernelStrict quasicategory_arrow ((leKernel f g hf hg h).comap
    (Functor.whiskerLeft AsSmall.down (lift (𝟙 arrow.{u}) (constAt arrow.{u} y))))
      fun i x a b c _ _ => by
        have e (a b) : ((leKernel f g hf hg h).comap (Functor.whiskerLeft AsSmall.down
            (lift (𝟙 arrow.{u}) (constAt arrow.{u} y)))).val i x a b = 1 := by
          change ite _ (g ((nerveEquiv (C := MonoidChain N 0) y).1 0 0))
            (f ((nerveEquiv (C := MonoidChain N 0) y).1 0 0)) = 1
          simp [MonoidChain.apply_self]
        rw [e, e, e, mul_one]).preserves
  strict_right x := (kernelStrict (monoidChainNerve_quasicategory N) ((leKernel f g hf hg h).comap
    (Functor.whiskerLeft AsSmall.down (lift (constAt (monoidChainNerve N) x) (𝟙 _))))
      fun i y a b c h₁ h₂ => by
        let c' := nerveEquiv (C := MonoidChain N (AsSmall.down.obj i).unop.len) y
        let t : Fin 2 := (stdSimplex.objEquiv x).toOrderHom 0
        change ite (t = 1) (g (c'.1 a b)) (f (c'.1 a b)) *
          ite (t = 1) (g (c'.1 b c)) (f (c'.1 b c)) = ite (t = 1) (g (c'.1 a c)) (f (c'.1 a c))
        rw [← MonoidChain.apply_mul_apply c' h₁ h₂, map_mul, map_mul]
        by_cases ht : t = 1 <;> simp [ht]).preserves
  isInvertible φ a := by
    let c := nerveEquiv (C := MonoidChain N 1) a
    let t (i : Fin 2) : Fin 2 := (stdSimplex.objEquiv φ).toOrderHom i
    let x : ((arrow.{u} ⊗ monoidChainNerve N) _⦋2⦌) _⦋0⦌ :=
      ((arrow.{u}.σ 1).app _ φ, ((monoidChainNerve N).σ 0).app _ a)
    let k := (leKernel f g hf hg h).val (AsSmall.up.obj (op ⦋2⦌)) x
    have h₁ : (kernelString k).1 0 2 = k 0 1 * k 1 2 :=
      (MonoidChain.apply_mul_apply _ (i := 0) (j := 1) (l := 2) (by decide) (by decide)).symm.trans
        (congrArg₂ (· * ·) (kernelString_step k (0 : Fin 2)) (kernelString_step k (1 : Fin 2)))
    have h₂ : k 0 1 * k 1 2 = k 0 2 := by
      change ite (t 1 = 1) (g (c.1 0 0)) (f (c.1 0 0)) * ite (t 1 = 1) (g (c.1 0 1)) (f (c.1 0 1)) =
        ite (t 1 = 1) (g (c.1 0 1)) (f (c.1 0 1))
      simp [MonoidChain.apply_self]
    refine (isInvertibleEdge_cell_iff _ _ _).2 ((stringAt_kernelLax _ _ _ _).trans_le
      (LE.le.trans_eq ((MonoidChain.le_iff_one _ _).2 ?_)
        (congrArg (MonoidChain.reindex _) (stringAt_kernelLax _ _ _ _).symm)))
    exact (kernelString_step _ (0 : Fin 1)).trans_le (h₁.trans h₂).ge
  source := rfl
  target := rfl

theorem entry_monoidStrict (a : N) :
    entry (monoidStrict f hf) (monoidChainNerve.vertex (MonoidChain.ofList [a] 1)) = f a := by
  rw [entry, stringAt_monoidStrict]
  exact (kernelString_step _ (0 : Fin 1)).trans (congrArg f (MonoidChain.ofList_one_entry a))

/-- Value: homomorphisms `f` and `g` of ordered monoids are strict functors between 2-categories
with one object. There is a right-lax transformation from `f` to `g` exactly when `f ≤ g`. -/
theorem nonempty_rightLaxTrans_iff :
    Nonempty (RightLaxTrans (monoidStrict f hf) (monoidStrict g hg)) ↔ ∀ a, f a ≤ g a := by
  refine ⟨fun ⟨α⟩ a => ?_, fun h => ⟨leTrans f g hf hg h⟩⟩
  have h := entry_mul_component_le (monoidChainNerve_quasicategory N) α
    (monoidChainNerve.vertex (MonoidChain.ofList [a] 1))
  have : Subsingleton (((monoidChainNerve N) _⦋0⦌) _⦋0⦌) :=
    have := subsingleton_monoidChain_zero (M := N)
    (nerveEquiv (C := MonoidChain N 0)).subsingleton
  rw [entry_monoidStrict, entry_monoidStrict, Subsingleton.elim (((monoidChainNerve N).δ 0).app _ _)
    (((monoidChainNerve N).δ 1).app _ _), mul_comm] at h
  exact le_of_mul_le_mul_left' h

end

end

end AdditionalLemmas.RightLax

namespace AdditionalLemmas.LaxPoint

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.SimplicialObject

noncomputable section

/-- The point, as an `(∞,2)`-category. -/
abbrev point : SimplicialObject SSet.{u} := (Functor.const _).obj Δ[0]

theorem quasicategory_point (n : SimplexCategoryᵒᵖ) : (point.{u}.obj n).Quasicategory :=
  ChainColimit.quasicategory_stdSimplex 0

variable {M : Type u} [CommMonoid M] [Preorder M]
  {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop}

/-- The element of `M` that a lax functor from the point gives to the identity. -/
def value (F : DeltaMap W point (monoidChainNerve M)) : M :=
  (stringAt F (op ⦋1⦌) (stdSimplex.obj₀Equiv.symm 0)).1 0 1

section

variable (F : DeltaMap W point (monoidChainNerve M)) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
  (x : (Δ[0] : SSet.{u}) _⦋0⦌)

/-- The strings are strictly compatible with the maps of `W`. -/
theorem stringAt_le_reindex (h : W θ.unop) :
    stringAt F n x ≤ MonoidChain.reindex θ.unop.toOrderHom (stringAt F m x) :=
  (isInvertibleEdge_cell_iff F θ x).1
    (F.isInvertibleEdge_cell θ quasicategory_point (monoidChainNerve_quasicategory M) h x)

/-- The 2-cell over the degeneracy `[1] → [0]` is the unit of a monad. -/
theorem one_le_value : 1 ≤ value F :=
  (MonoidChain.apply_self (stringAt F (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0).ge.trans
    (reindex_stringAt_le F (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op _ 0 1)

/-- If the functor is strict at the degeneracy `[1] → [0]`, it preserves the identity. -/
theorem value_le_one (h : W (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)) : value F ≤ 1 :=
  (stringAt_le_reindex F (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op _ h 0 1).trans_eq
    (MonoidChain.apply_self (stringAt F (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0)

end

variable [MulLeftMono M]

/-- The 2-cell over the face `[1] → [2]` that composes is the multiplication of a monad. -/
theorem value_mul_value_le (F : NonUnitalRightLaxFunctor point (monoidChainNerve M)) :
    value F * value F ≤ value F := by
  have h₀ : value F ≤ (stringAt F (op ⦋2⦌) (stdSimplex.obj₀Equiv.symm 0)).1 1 2 :=
    stringAt_le_reindex F (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌).op _
      ⟨1, le_rfl, by ext i; fin_cases i <;> rfl⟩ 0 1
  have h₂ : value F ≤ (stringAt F (op ⦋2⦌) (stdSimplex.obj₀Equiv.symm 0)).1 0 1 :=
    stringAt_le_reindex F (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌).op _
      ⟨0, by decide, by ext i; fin_cases i <;> rfl⟩ 0 1
  refine (mul_le_mul' h₂ h₀).trans ?_
  exact (MonoidChain.apply_mul_apply _ (by decide) (by decide)).trans_le
    (reindex_stringAt_le F (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op _ 0 1)

/-- The string with all steps `a`. -/
def powers (a : M) (n : SimplexCategoryᵒᵖ) : MonoidChain M n.unop.len :=
  MonoidChain.ofTuple fun _ => a

omit [Preorder M] [MulLeftMono M] in
theorem powers_step (a : M) (n : SimplexCategoryᵒᵖ) {i j : Fin (n.unop.len + 1)}
    (h : (j : ℕ) = i + 1) : (powers a n).1 i j = a := by
  have hi : (i : ℕ) < n.unop.len := by omega
  obtain rfl : Fin.succ ⟨i, hi⟩ = j := Fin.ext h.symm
  exact MonoidChain.ofTuple_step _ (⟨i, hi⟩ : Fin n.unop.len)

/-- The composites of the string with all steps `a` lie below `a`, if `a` is a monad. -/
theorem powers_le {a : M} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (n : SimplexCategoryᵒᵖ)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j) : (powers a n).1 i j ≤ a := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    exact (MonoidChain.apply_self _ _).trans_le h₁
  | succ k ih =>
    rcases h.eq_or_lt with rfl | h
    · exact (MonoidChain.apply_self _ _).trans_le h₁
    · have hk : i ≤ k.castSucc := Fin.le_castSucc_iff.2 h
      refine (MonoidChain.apply_mul_apply _ hk Fin.castSucc_lt_succ.le).ge.trans ?_
      exact (mul_le_mul' (ih hk) (powers_step a n rfl).le).trans h₂

/-- A monad `a` in the 2-category of `M` gives a lax functor from the point. -/
def ofMonad (a : M) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a)
    (hW : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ n), W θ.unop → ∀ t : Fin n.unop.len,
      a ≤ (powers a m).1 (θ.unop.toOrderHom t.castSucc) (θ.unop.toOrderHom t.succ)) :
    DeltaMap W point (monoidChainNerve M) :=
  weightLax (fun n _ => powers a n) (fun _ _ => le_rfl)
    (fun m n θ _ => MonoidChain.le_of_steps_le fun t =>
      (powers_le h₁ h₂ m (θ.unop.toOrderHom.monotone t.castSucc_lt_succ.le)).trans_eq
        (powers_step a n rfl).symm)
    quasicategory_point
    (fun _ n θ _ hθ => MonoidChain.le_of_steps_le fun t =>
      (powers_step a n (i := t.castSucc) (j := t.succ) rfl).trans_le (hW θ hθ t))

theorem value_ofMonad (a : M) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (hW) :
    value (ofMonad (W := W) a h₁ h₂ hW) = a :=
  (congrArg (fun c : MonoidChain M 1 => c.1 0 1) (stringAt_weightLax _ _ _ _ _ _ _)).trans
    (powers_step a (op ⦋1⦌) rfl)

/-- The non-unital right-lax functors from the point to the 2-category of `M` are the monads in it:
the elements `a` with 2-morphisms `1 ⇒ a` and `a ∘ a ⇒ a`. -/
theorem exists_nonUnital_iff (a : M) :
    (∃ F : NonUnitalRightLaxFunctor point (monoidChainNerve M), value F = a) ↔
      1 ≤ a ∧ a * a ≤ a := by
  refine ⟨fun ⟨F, h⟩ => h ▸ ⟨one_le_value F, value_mul_value_le F⟩, fun h =>
    ⟨ofMonad a h.1 h.2 fun m n θ hθ t => (powers_step a m ?_).ge, value_ofMonad a h.1 h.2 _⟩⟩
  obtain ⟨j, hj, h⟩ := hθ
  rw [h]
  exact Nat.add_right_comm t 1 j

omit [MulLeftMono M] [Preorder M] [CommMonoid M] in
/-- Example: there are several non-unital right-lax functors from the point to the 2-category of the
numbers `0 ≤ n ≤ ∞` under addition, because `∞` is a monad that is not the identity. -/
theorem exists_nonUnital_ne :
    ∃ F G : NonUnitalRightLaxFunctor point (monoidChainNerve (Multiplicative ℕ∞)), F ≠ G := by
  obtain ⟨F, hF⟩ := (exists_nonUnital_iff (1 : Multiplicative ℕ∞)).2 ⟨le_rfl, (mul_one 1).le⟩
  obtain ⟨G, hG⟩ := (exists_nonUnital_iff (Multiplicative.ofAdd (⊤ : ℕ∞))).2
    ⟨(bot_le : (⊥ : ℕ∞) ≤ ⊤), (le_top : (⊤ + ⊤ : ℕ∞) ≤ ⊤)⟩
  exact ⟨F, G, fun h => absurd (hF.symm.trans ((congrArg value h).trans hG)) (by decide)⟩

/-- The functors that preserve identities send the identity of the point to an element isomorphic to
the unit. -/
theorem exists_iff_of_degeneracy (hW : W (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)) (a : M) :
    (∃ F : DeltaMap W point (monoidChainNerve M), value F = a) ↔ 1 ≤ a ∧ a ≤ 1 := by
  refine ⟨fun ⟨F, h⟩ => h ▸ ⟨one_le_value F, value_le_one F hW⟩, fun h => ?_⟩
  have h₂ : a * a ≤ a := (mul_le_mul_right h.2 a).trans_eq (mul_one a)
  refine ⟨ofMonad a h.1 h₂ fun m n θ _ t => h.2.trans ?_, value_ofMonad a h.1 h₂ _⟩
  have h₀ : MonoidChain.reindex (OrderHom.const _ 0) (powers a (op ⦋0⦌)) ≤ powers a m :=
    MonoidChain.le_of_steps_le fun t => (MonoidChain.apply_self (powers a (op ⦋0⦌)) 0).trans_le
      (h.1.trans_eq (powers_step a m rfl).symm)
  exact (MonoidChain.apply_self (powers a (op ⦋0⦌)) 0).ge.trans (h₀ _ _)

/-- A right-lax functor from the point preserves the identity. -/
theorem exists_rightLax_iff (a : M) :
    (∃ F : RightLaxFunctor point (monoidChainNerve M), value F = a) ↔ 1 ≤ a ∧ a ≤ 1 :=
  exists_iff_of_degeneracy (fun _ => by simp) a

omit [MulLeftMono M] [Preorder M] [CommMonoid M] in
/-- Example: there is only one right-lax functor from the point to the 2-category of the numbers
`0 ≤ n ≤ ∞` under addition, because it preserves the identity. -/
theorem subsingleton_laxMap :
    Subsingleton (LaxMap point (monoidChainNerve (Multiplicative ℕ∞))) := by
  have h₀ (F : LaxMap point (monoidChainNerve (Multiplicative ℕ∞))) (n : SimplexCategoryᵒᵖ)
      (x : (Δ[0] : SSet.{0}) _⦋0⦌) : stringAt F n x = MonoidChain.reindex
        (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom (stringAt F (op ⦋0⦌) x) :=
    Subtype.ext (le_antisymm (stringAt_le_reindex F (SimplexCategory.const n.unop ⦋0⦌ 0).op x
      fun _ => by simp) (reindex_stringAt_le F (SimplexCategory.const n.unop ⦋0⦌ 0).op x))
  have := subsingleton_monoidChain_zero (M := Multiplicative ℕ∞)
  refine ⟨fun F G => Subtype.ext (eq_of_valueString F.hom_proj G.hom_proj fun i x => ?_)⟩
  exact (stringAt_eq F (AsSmall.down.obj i) x).symm.trans ((h₀ F _ x).trans
    ((congrArg (MonoidChain.reindex _) (Subsingleton.elim (α := MonoidChain _ 0) _ _)).trans
      ((h₀ G _ x).symm.trans (stringAt_eq G (AsSmall.down.obj i) x))))

/-- A closure operator that is not trivial gives a non-unital right-lax functor that is not
right-lax. -/
theorem exists_nonUnital_not_rightLax :
    (∃ F : NonUnitalRightLaxFunctor point (monoidChainNerve (Multiplicative ℕ∞)),
      value F = .ofAdd ⊤) ∧
    ¬ ∃ F : RightLaxFunctor point (monoidChainNerve (Multiplicative ℕ∞)), value F = .ofAdd ⊤ := by
  rw [exists_nonUnital_iff, exists_rightLax_iff]
  exact ⟨⟨(bot_le : (⊥ : ℕ∞) ≤ ⊤), (le_top : (⊤ + ⊤ : ℕ∞) ≤ ⊤)⟩, fun h => absurd h.2 (by decide)⟩

end

end AdditionalLemmas.LaxPoint
