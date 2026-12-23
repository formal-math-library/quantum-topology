import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Path

/-!
# Auxiliary constructions for correspondences of ∞-operads

Smash products of pointed objects, finite sets split into two parts, families of short intervals in
finite ordinals, and the simplicial sets over finite pointed sets that are built from them.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CategoryTheory.Under

variable {C : Type*} [Category.{w} C] [HasFiniteProducts C] [HasFiniteCoproducts C] [HasPushouts C]

/-- The map from the coproduct of two pointed objects to their product that puts each of them at the
base point of the other. -/
abbrev wedgeToProd (X Y : Under (⊤_ C)) : X.right ⨿ Y.right ⟶ X.right ⨯ Y.right :=
  coprod.desc (prod.lift (𝟙 _) (terminal.from _ ≫ Y.hom))
    (prod.lift (terminal.from _ ≫ X.hom) (𝟙 _))

/-- The smash product of pointed objects: the pushout of their product along the map from their
coproduct to the point, with that point as base point. -/
def smash : Under (⊤_ C) × Under (⊤_ C) ⥤ Under (⊤_ C) where
  obj X := { left := ⟨⟨⟩⟩, right := Limits.pushout (wedgeToProd X.1 X.2) (terminal.from _),
             hom := pushout.inr (wedgeToProd X.1 X.2) (terminal.from _) }
  map {X Y} φ := Under.homMk (pushout.desc (prod.map φ.1.right φ.2.right ≫ pushout.inl _ _)
      (pushout.inr _ _) (by
        rw [← Category.assoc, show wedgeToProd X.1 X.2 ≫ prod.map φ.1.right φ.2.right =
          coprod.map φ.1.right φ.2.right ≫ wedgeToProd Y.1 Y.2 by
            ext <;> simp only [wedgeToProd, coprod.desc_comp, prod.lift_map, Category.id_comp,
              Category.assoc, Under.w, coprod.map_desc, prod.comp_lift, Category.comp_id,
              terminal.comp_from_assoc],
          Category.assoc, pushout.condition, ← Category.assoc, terminal.comp_from]))
    (pushout.inr_desc _ _ _)
  map_id X := by
    ext <;> simp only [prod_id_fst, id_right, prod_id_snd, prod.map_id_id, Category.id_comp,
      pushout.desc_inl_inr, homMk_right, Category.comp_id]
  map_comp f g := by
    ext
    · erw [pushout.inl_desc, pushout.inl_desc_assoc]
      rw [Category.assoc]
      erw [pushout.inl_desc, prod.map_map_assoc]
      all_goals rfl
    · erw [pushout.inr_desc, pushout.inr_desc_assoc, pushout.inr_desc]

end CategoryTheory.Under

/-- The composite of two loops at `x` that runs through `q` first and then through `p`. -/
def Path.loopComp {X : Type*} [TopologicalSpace X] {x : X} (p q : Path x x) : Path x x := q.trans p

namespace CategoryTheory.Abelian

/-- The presheaves of simplicial sets on the projective objects of `A` that preserve finite
products. -/
abbrev ProductPreservingSimplicialPresheaf (A : Type v) [SmallCategory A] [Abelian A]
    [EnoughProjectives A] :=
  ObjectProperty.FullSubcategory
    (fun F : (ObjectProperty.FullSubcategory (fun X : A => Projective X))ᵒᵖ ⥤ SSet.{v} =>
      PreservesFiniteProducts F)

end CategoryTheory.Abelian

namespace CategoryTheory.FinPointed

/-- A finite set `Fin n` split into two parts. A morphism is a map of the pointed sets obtained by
adding a base point that keeps the part of every element which it does not send to the base point.
-/
structure Sub : Type where
  /-- The number of elements. -/
  n : ℕ
  /-- The part in which an element lies. -/
  side : Fin n → Bool

instance : Category Sub where
  Hom a b := {f : of a.n ⟶ of b.n // ∀ i j, f.hom.toFun (some i) = some j → b.side j = a.side i}
  id a := ⟨𝟙 _, fun i j h => by obtain rfl : i = j := Option.some_injective _ h; rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun i j h => by
    change g.1.hom.toFun (f.1.hom.toFun (some i)) = some j at h
    rcases hk : f.1.hom.toFun (some i) with _ | k
    · rw [hk] at h; exact absurd (h.symm.trans g.1.hom.map_point) (Option.some_ne_none j)
    · rw [hk] at h; exact (g.2 k j h).trans (f.2 i k hk)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The elements of the part `b`, numbered in increasing order. -/
abbrev Sub.enum (a : Sub) (b : Bool) :=
  (Finset.univ.filter fun i => a.side i = b).orderIsoOfFin rfl

/-- The part `b` of a split finite set, numbered in increasing order and with a base point added. -/
def Sub.part (b : Bool) : Sub ⥤ FinPointed where
  obj a := of (Finset.univ.filter fun i => a.side i = b).card
  map {a a'} f := ofPartial fun x => (f.1.hom.toFun (some (a.enum b x).1)).bind fun j =>
    if h : a'.side j = b then
      some ((a'.enum b).symm ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
    else none
  map_id a := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | x
    · rfl
    · have hx : a.side (a.enum b x).1 = b := (Finset.mem_filter.1 (a.enum b x).2).2
      show (if h : a.side (a.enum b x).1 = b then some ((a.enum b).symm ⟨(a.enum b x).1, _⟩)
        else none) = some x
      rw [dif_pos hx, Subtype.coe_eta, OrderIso.symm_apply_apply]))
  map_comp {a a' a''} f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | x
    · rfl
    · have hx : a.side (a.enum b x).1 = b := (Finset.mem_filter.1 (a.enum b x).2).2
      show (g.1.hom.toFun (f.1.hom.toFun (some (a.enum b x).1))).bind _ =
        (((f.1.hom.toFun (some (a.enum b x).1)).bind _).bind _)
      rcases hk : f.1.hom.toFun (some (a.enum b x).1) with _ | k
      · rw [show g.1.hom.toFun none = none from g.1.hom.map_point]; rfl
      · rw [Option.bind_some, dif_pos ((f.2 _ k hk).trans hx), Option.bind_some]
        simp only [OrderIso.apply_symm_apply]))

/-- The whole set with a base point added, the splitting forgotten. -/
def Sub.total : Sub ⥤ FinPointed where
  obj a := of a.n
  map f := f.1

end CategoryTheory.FinPointed

namespace SimplexCategory

/-- The map `α` of finite ordinals skips no value: its value at `i + 1` is at most one more than its
value at `i`. -/
def HasConvexImage {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : Prop :=
  ∀ i : Fin n, (α.toOrderHom i.succ : ℕ) ≤ α.toOrderHom i.castSucc + 1

/-- A finite family of intervals of length at most one in the ordinal `⦋k⦌`: the interval with
number `i` runs from `cMinus i` to `cPlus i`. -/
structure TensObj (k : ℕ) where
  /-- The number of intervals. -/
  n : ℕ
  /-- The lower ends of the intervals. -/
  cMinus : Fin n → Fin (k + 1)
  /-- The upper ends of the intervals. -/
  cPlus : Fin n → Fin (k + 1)
  le : ∀ i, cMinus i ≤ cPlus i
  le_succ : ∀ i, (cPlus i : ℕ) ≤ cMinus i + 1

/-- The images of the intervals under a map of finite ordinals that skips no value. -/
def TensObj.map {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) (hα : HasConvexImage α) (X : TensObj k) :
    TensObj k' where
  n := X.n
  cMinus := α.toOrderHom ∘ X.cMinus
  cPlus := α.toOrderHom ∘ X.cPlus
  le i := α.toOrderHom.monotone (X.le i)
  le_succ i := by
    rcases (X.le i).eq_or_lt with h | h
    · simp only [Function.comp_apply, h, le_add_iff_nonneg_right, zero_le]
    · have h2 := X.le_succ i
      have h3 := (X.cPlus i).isLt
      rw [Fin.lt_def] at h
      have hk : (X.cMinus i : ℕ) < k := by omega
      have e2 : X.cPlus i = Fin.succ ⟨X.cMinus i, hk⟩ := Fin.ext (by simp only [Fin.succ_mk]; omega)
      have := hα ⟨X.cMinus i, hk⟩
      rwa [show Fin.castSucc ⟨(X.cMinus i : ℕ), hk⟩ = X.cMinus i from rfl, ← e2] at this

/-- The inner face map that leaves out `i`, seen near `i`: the map to it from the face map of `⦋1⦌`
that leaves out `1`, by the inclusions of the intervals that start at `i - 1`. -/
def faceSquare (n : ℕ) (i : Fin (n + 2)) (h₀ : 0 < (i : ℕ)) (h₁ : (i : ℕ) < n + 1) :
    Arrow.mk (δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ⟶ Arrow.mk (δ i : ⦋n⦌ ⟶ ⦋n + 1⦌) :=
  Arrow.homMk (subinterval (i - 1) 1 (by omega)) (subinterval (i - 1) 2 (by omega)) (by
    ext j : 3
    apply Fin.ext
    fin_cases j
    · show ((i.succAbove ⟨0 + (i - 1), by omega⟩ : Fin (n + 2)) : ℕ) = 0 + (i - 1)
      rw [Fin.succAbove_of_castSucc_lt _ _
        (by rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega)]
      rfl
    · show ((i.succAbove ⟨1 + (i - 1), by omega⟩ : Fin (n + 2)) : ℕ) = 2 + (i - 1)
      rw [Fin.succAbove_of_le_castSucc _ _
        (by rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega)]
      simp only [Fin.val_succ]; omega)

end SimplexCategory

namespace SSet

variable {A C D M O : SSet.{u}}

/-- The part of the square `Δ[1] ⊗ Δ[1]` on the vertices whose first coordinate is at most the
second. -/
def upperTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => stdSimplex.obj₀Equiv v.1 ≤ stdSimplex.obj₀Equiv v.2

/-- The part of `Δ[1] ⊗ A` on the vertices `(t, a)` with `t ≤ f a`. -/
def deltaOneBar (f : A ⟶ Δ[1]) : (Δ[1] ⊗ A).Subcomplex := upperTriangle.preimage (Δ[1] ◁ f)

/-- The graph of `f`, which sends `a` to `(f a, a)`, as a map to `deltaOneBar f`. -/
def deltaOneBarIncl (f : A ⟶ Δ[1]) : A ⟶ deltaOneBar f :=
  Subcomplex.lift (lift f (𝟙 A)) (by
    rintro n _ ⟨a, rfl⟩
    refine (le_sSup (s := {B | ∀ s ∈ B.obj (op ⦋0⦌), _})
      (a := Subcomplex.range (lift (𝟙 Δ[1]) (𝟙 Δ[1]))) ?_) n ⟨f.app n a, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact le_rfl)

/-- There is a Cartesian structure on the symmetric monoidal quasi-category `X`, with values in some
quasi-category. -/
def SymmetricMonoidalQCat.IsCartesian (X : SymmetricMonoidalQCat.{u}) : Prop :=
  ∃ (D : QCat.{u}) (π : X.carrier.obj ⟶ D.obj), IsCartesianStructure X.proj π

/-- The part of the simplicial set of symmetric monoidal quasi-categories on those that have a
Cartesian structure. -/
def cartesianSymmetricMonoidalQuasicategories :
    (symmetricMonoidalQuasicategories.{u}).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => SymmetricMonoidalQCat.IsCartesian
    ((show EnrichedFunctor SSet (SimplicialThickening (ULift (Fin 1)))
      SymmetricMonoidalQCat.KanCore.{u} from v).obj ⟨ULift.up 0⟩)

/-- The maps from `M` to `C` over `O` that send the edges of `M` which are inert over finite pointed
sets to edges of `C` which are inert over finite pointed sets. -/
def correspondenceAlgebrasOver (r : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (m : M ⟶ O) (q : C ⟶ O)
    (pO : O ⟶ finPointedNerve.{u}) : (relativeFunctorSpace m q).Subcomplex :=
  edgePreservingFunctors m q (IsInertOver (r ≫ fst _ _)) (IsInertOver (q ≫ pO))

/-- The nerve of the category of split finite sets, in the universe `u`. -/
abbrev subNerve : SSet.{u} := uliftFunctor.obj (nerve FinPointed.Sub)

/-- The triples of a simplex of `C`, a simplex of `D` and a simplex of split finite sets whose parts
`false` and `true` are the images of the first two in finite pointed sets. -/
def boxSum (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) : SSet.{u} :=
  pullback (pC ⊗ₘ pD) (lift (uliftFunctor.map (nerveMap (FinPointed.Sub.part false)))
    (uliftFunctor.map (nerveMap (FinPointed.Sub.part true))))

/-- The simplex of `C`. -/
def boxSum.fst (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) :
    boxSum pC pD ⟶ C :=
  pullback.fst _ _ ≫ CartesianMonoidalCategory.fst C D

/-- The simplex of `D`. -/
def boxSum.snd (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) :
    boxSum pC pD ⟶ D :=
  pullback.fst _ _ ≫ CartesianMonoidalCategory.snd C D

/-- The projection to finite pointed sets that takes the whole of the split set. -/
def boxSum.proj (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) :
    boxSum pC pD ⟶ finPointedNerve.{u} :=
  pullback.snd _ _ ≫ uliftFunctor.map (nerveMap FinPointed.Sub.total)

/-- The split finite set at a vertex. -/
def boxSum.sub (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u})
    (v : (boxSum pC pD) _⦋0⦌) : FinPointed.Sub :=
  ((pullback.snd _ _ : boxSum pC pD ⟶ subNerve.{u}).app _ v).down.obj 0

/-- The part of `boxSum pC pD` on the vertices whose split set has the part `false` only. -/
def boxSumMinus (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) :
    (boxSum pC pD).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ i, (boxSum.sub pC pD v).side i = false

/-- The part of `boxSum pC pD` on the vertices whose split set has the part `true` only. -/
def boxSumPlus (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) :
    (boxSum pC pD).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ i, (boxSum.sub pC pD v).side i = true

end SSet
