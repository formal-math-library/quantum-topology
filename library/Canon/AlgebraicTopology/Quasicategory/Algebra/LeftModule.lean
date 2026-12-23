import Canon.AlgebraicTopology.Operad.Colored
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.AdditionalLemmas.DiscreteFibres
import Canon.Lemmas.AdditionalLemmas.NerveFamilies
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Left modules in ∞-categories

The ∞-operad `LM^⊗` has two colours, one for an algebra and one for a module over it. A map of an
∞-category to it has an algebra part and a module part. According to the lifts that exist, the
module part is weakly enriched, pseudo-enriched, enriched, cotensored or left tensored over the
algebra part. Left modules are the sections that preserve inert edges.

## Main definitions

* `CategoryTheory.LM`, `SSet.lmNerve`: the ∞-operad `LM^⊗`.
* `SSet.IsPseudoEnriched`, `SSet.IsEnriched`, `SSet.IsCotensored`, `SSet.IsLeftTensored`
* `SSet.MorphismObject`, `SSet.ExponentialObject`: with their universal evaluations.
* `SSet.leftModuleObjects`: the ∞-category of left module objects.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- The two colours of the operad of left modules. -/
inductive LM.Color : Type where
  /-- The colour of the algebra. -/
  | a
  /-- The colour of the module. -/
  | m
deriving DecidableEq

/-- The list `l` of inputs, coloured by `X`, is an admissible linear ordering for an operation
with output colour `Y`: read in order, the colours are `a, …, a` when `Y = a` and `a, …, a, m`
when `Y = m`. -/
def LM.IsColoring {I : Type} (X : I → LM.Color) (Y : LM.Color) (l : List I) : Prop :=
  ∃ k, l.map X = List.replicate k .a ++ if Y = .m then [.m] else []

theorem LM.IsColoring.of_eq {I : Type} {X : I → LM.Color} {Y Y' : LM.Color} {l : List I}
    (h : LM.IsColoring X Y l) (hY : Y = Y') : LM.IsColoring X Y' l :=
  hY ▸ h

theorem LM.IsColoring.map {I I' : Type} {X : I → LM.Color} {Y : LM.Color} {l : List I}
    (h : LM.IsColoring X Y l) (f : I → I') (X' : I' → LM.Color) (hf : ∀ i, X' (f i) = X i) :
    LM.IsColoring X' Y (l.map f) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [List.map_map, ← hk]; exact List.map_congr_left fun i _ => hf i⟩

theorem LM.IsColoring.singleton {I : Type} (X : I → LM.Color) (i : I) :
    LM.IsColoring X (X i) [i] := by
  cases h : X i
  · exact ⟨1, by simp only [List.map_cons, List.map_nil, h, List.replicate_one, reduceCtorEq,
      ↓reduceIte, List.append_nil]⟩
  · exact ⟨0, by simp only [List.map_cons, List.map_nil, h, List.replicate_zero, ↓reduceIte,
      List.nil_append]⟩

theorem LM.IsColoring.const {I : Type} (l : List I) :
    LM.IsColoring (fun _ => LM.Color.a) .a l :=
  ⟨l.length, by simp only [List.map_const', reduceCtorEq, ↓reduceIte, List.append_nil]⟩

theorem LM.IsColoring.flatMap {I J : Type} {X : I → LM.Color} {Y : J → LM.Color} {Z : LM.Color}
    {ω : List J} {φ : J → List I} (hω : LM.IsColoring Y Z ω)
    (hφ : ∀ j, LM.IsColoring X (Y j) (φ j)) : LM.IsColoring X Z (ω.flatMap φ) := by
  obtain ⟨K, hK⟩ := hω
  induction ω generalizing K with
  | nil => exact ⟨K, by simpa only [List.flatMap_nil, List.map_nil] using hK⟩
  | cons j ω ih =>
    obtain ⟨k₁, h₁⟩ := hφ j
    rcases K with _ | K
    · cases Z
      · simp only [List.map_cons, List.replicate_zero, reduceCtorEq, ↓reduceIte,
          List.append_nil] at hK
      · simp only [List.map_cons, List.replicate_zero, List.nil_append, if_true,
          List.cons.injEq, List.map_eq_nil_iff] at hK
        obtain ⟨hj, rfl⟩ := hK
        exact ⟨k₁, by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ↓reduceIte, hj] using h₁⟩
    · simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hK
      obtain ⟨hj, hω⟩ := hK
      obtain ⟨K', hK'⟩ := ih K hω
      refine ⟨k₁ + K', ?_⟩
      rw [hj] at h₁
      simp only [reduceCtorEq, if_false, List.append_nil] at h₁
      rw [List.flatMap_cons, List.map_append, h₁, hK', List.replicate_add, List.append_assoc]

/-- The operations with inputs `X` and output `Y`: the linear orderings of the inputs in which their
colours are admissible. -/
def LM.Mul (I : Type) [Finite I] (X : I → LM.Color) (Y : LM.Color) : Type :=
  {l : List I // l.Nodup ∧ (∀ i, i ∈ l) ∧ LM.IsColoring X Y l}

/-- The operation of the associative operad that underlies an operation. -/
def LM.Mul.toAssoc {I : Type} [Finite I] {X : I → LM.Color} {Y : LM.Color} (φ : LM.Mul I X Y) :
    {l : List I // l.Nodup ∧ ∀ i, i ∈ l} :=
  ⟨φ.1, φ.2.1, φ.2.2.1⟩

/-- The coloured operad of left modules. -/
def LM.operad : ColoredOperad.{0, 0} where
  Color := LM.Color
  Mul := LM.Mul
  str :=
    { relabel := fun {I I'} _ _ {X Y} e φ => ⟨φ.1.map e.symm, φ.2.1.map e.symm.injective,
        fun i => List.mem_map.2 ⟨e i, φ.2.2.1 _, e.symm_apply_apply i⟩,
        φ.2.2.2.map e.symm _ fun i => congrArg X (e.apply_symm_apply i)⟩
      id := fun X => ⟨[PUnit.unit], List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl,
        LM.IsColoring.singleton _ _⟩
      comp := fun {J} _ {I} _ {X Y Z} φ ω =>
        ⟨ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j), by
          refine List.nodup_flatMap.2 ⟨fun j _ => (φ j).2.1.map sigma_mk_injective,
            ω.2.1.imp fun hab x hx hy => ?_⟩
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨_, -, h⟩ := List.mem_map.1 hy
          exact hab (congrArg Sigma.fst h).symm,
        fun x => List.mem_flatMap.2 ⟨x.1, ω.2.2.1 _, List.mem_map.2 ⟨x.2, (φ x.1).2.2.1 _, rfl⟩⟩,
        ω.2.2.2.flatMap fun j => (φ j).2.2.2.map (Sigma.mk j) _ fun _ => rfl⟩
      relabel_refl := fun φ => Subtype.ext (List.map_id _)
      relabel_trans := fun e f φ => Subtype.ext (by
        change (φ.1.map f.symm).map e.symm = φ.1.map (e.trans f).symm
        rw [List.map_map]; rfl)
      id_comp := fun ω => Subtype.ext (by
        change ω.1.flatMap (fun j => [⟨j, PUnit.unit⟩]) = ω.1.map (Equiv.sigmaPUnit _).symm
        induction ω.1 with
        | nil => rfl
        | cons j l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl)
      comp_id := fun φ => Subtype.ext (List.flatMap_singleton _ _)
      comp_assoc := fun φ χ ω => Subtype.ext (by
        simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map,
          Function.comp_def]
        rfl)
      comp_relabel_outer := fun {J J'} _ _ {I} _ {X Y Z} e φ ω => Subtype.ext (by
        change (ω.1.map e.symm).flatMap (fun j' => (φ (e j')).1.map (Sigma.mk j')) =
          (ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j)).map (Equiv.sigmaCongrLeft e).symm
        have key : ∀ (j₀ : J') (j : J), e j₀ = j → (φ (e j₀)).1.map (Sigma.mk j₀) =
            (φ j).1.map ((Equiv.sigmaCongrLeft e).symm ∘ Sigma.mk j) := by
          rintro j₀ _ rfl
          exact List.map_congr_left fun i _ =>
            ((Equiv.sigmaCongrLeft e).symm_apply_apply ⟨j₀, i⟩).symm
        simp only [List.map_flatMap, List.flatMap_map, List.map_map]
        exact List.flatMap_congr fun j _ => key _ _ (e.apply_symm_apply j))
      comp_relabel_inner := fun e φ ω => Subtype.ext (by
        simp only [List.map_flatMap, List.map_map]
        rfl) }

/-- An object of `LM^⊗`: a pair `(⟨n⟩, S)` with `n ≥ 0` and `S ⊆ ⟨n⟩° = {1, …, n}`, stored as the
colouring `col` of `⟨n⟩°` whose value is `m` exactly on `S`. -/
structure LM : Type where
  /-- The number `n` of points. -/
  n : ℕ
  /-- The colours of the points. -/
  col : Fin n → LM.Color

/-- A morphism `(⟨n⟩, S) → (⟨n'⟩, S')` of `LM^⊗`: a morphism `⟨n⟩ → ⟨n'⟩` of `Assoc^⊗` such that,
for every `j` of `⟨n'⟩°`, the fibre over `j`, read in its linear order, is coloured `a, …, a` when
`j ∉ S'` and `a, …, a, m` when `j ∈ S'`. -/
@[ext] structure LM.Hom (x y : LM) where
  /-- The morphism of `Assoc^⊗`. -/
  toAss : Ass.Hom x.n y.n
  /-- The colours of each fibre are admissible. -/
  coloring (j : Fin y.n) : LM.IsColoring x.col (y.col j) (toAss.fibre j)

instance : Category LM where
  Hom := LM.Hom
  id x := ⟨𝟙 (show Assoc from x.n), fun j => LM.IsColoring.singleton x.col j⟩
  comp {x y z} f g := ⟨@CategoryStruct.comp Assoc _ x.n y.n z.n f.toAss g.toAss,
    fun k => (g.coloring k).flatMap f.coloring⟩
  id_comp f := LM.Hom.ext (Category.id_comp (obj := Assoc) f.toAss)
  comp_id f := LM.Hom.ext (Category.comp_id (obj := Assoc) f.toAss)
  assoc f g h := LM.Hom.ext (Category.assoc (obj := Assoc) f.toAss g.toAss h.toAss)

/-- The object with one point, of colour `c`. -/
def LM.ofColor (c : LM.Color) : LM := { n := 1, col := fun _ => c }

/-- The object with `n` points of colour `a`, followed by one of colour `m`. -/
abbrev LM.tuple (n : ℕ) : LM :=
  { n := n + 1, col := fun i => if i = Fin.last n then .m else .a }

theorem LM.tuple_col_zero (n : ℕ) : (LM.tuple (n + 1)).col 0 = .a := by
  change (if (0 : Fin (n + 2)) = Fin.last (n + 1) then LM.Color.m else LM.Color.a) = _
  exact if_neg (Fin.last_pos (n := n)).ne

theorem LM.isColoring_act (n : ℕ) : LM.IsColoring (LM.tuple n).col .m
    ((List.finRange n).map Fin.castSucc ++ [Fin.last n]) :=
  ⟨n, by
    change List.map (fun i => if i = Fin.last n then _ else _) (_ ++ _) = _
    simp only [List.map_append, List.map_map, Function.comp_def, Fin.castSucc_ne_last, ↓reduceIte,
      List.map_const', List.length_finRange, List.map_cons, List.map_nil]⟩

/-- The action of `n` elements of the algebra on one of the module. -/
def LM.act (n : ℕ) : LM.tuple n ⟶ LM.ofColor .m :=
  ⟨Ass.ofOrdering ((List.finRange n).map Fin.castSucc ++ [Fin.last n]) (by
    simp only [List.nodup_append, (List.nodup_finRange n).map (Fin.castSucc_injective n),
      List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_map,
      List.mem_finRange, true_and, List.mem_cons, or_false, ne_eq, forall_eq, forall_exists_index,
      forall_apply_eq_imp_iff, Fin.castSucc_ne_last, implies_true]), fun _ => LM.isColoring_act n⟩

/-- The inert morphism to the first point, of colour `a`. -/
def LM.inertA (n : ℕ) : LM.tuple (n + 1) ⟶ LM.ofColor .a :=
  ⟨Ass.ofOrdering [0] (List.nodup_singleton _), fun _ =>
    (LM.IsColoring.singleton (LM.tuple (n + 1)).col 0).of_eq (LM.tuple_col_zero n)⟩

/-- The inert morphism to the point of colour `m`. -/
def LM.inertM : LM.tuple 1 ⟶ LM.ofColor .m :=
  ⟨Ass.ofOrdering [1] (List.nodup_singleton _), fun _ =>
    LM.IsColoring.singleton (LM.tuple 1).col 1⟩

/-- The functor to `Assoc^⊗` that forgets the colours. -/
def LM.toAss : LM ⥤ Assoc where
  obj x := x.n
  map f := LM.Hom.toAss f

/-- The inclusion of `Assoc^⊗` as the objects with points of colour `a` alone. -/
def Ass.toLM : Assoc ⥤ LM where
  obj n := { n := n, col := fun _ => .a }
  map f := ⟨f, fun j => LM.IsColoring.const (Ass.Hom.fibre f j)⟩


/-- Another spelling of `CategoryTheory.LM.IsColoring`. -/
abbrev LM.IsColouring := @LM.IsColoring

/-- Another spelling of `CategoryTheory.LM.Hom.coloring`. -/
abbrev LM.Hom.colouring := @LM.Hom.coloring

end CategoryTheory

namespace SSet

/-- The ∞-operad of left modules, the nerve of `LM^⊗`. -/
abbrev lmNerve : SSet.{u} := uliftFunctor.obj (nerve LM)

/-- Its map to the associative ∞-operad that forgets the colours. -/
def lmToAss : lmNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap LM.toAss)

/-- Its projection to the finite pointed sets. -/
def lmProj : lmNerve.{u} ⟶ finPointedNerve.{u} := lmToAss ≫ assProj

/-- An object of `LM^⊗` as a vertex. -/
abbrev lmVertex (x : LM) : lmNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)

/-- A morphism of `LM^⊗` as an edge. -/
abbrev lmEdge {x y : LM} (f : x ⟶ y) : lmNerve.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- The inclusion of the associative ∞-operad as the algebra part. -/
def assToLM : assNerve.{u} ⟶ lmNerve.{u} := uliftFunctor.map (nerveMap Ass.toLM)

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u})

/-- The algebra part of an ∞-category over `LM^⊗`. -/
abbrev lmAlgebraPart : SSet.{u} := pullback q assToLM

/-- Its projection to the associative ∞-operad. -/
abbrev lmAlgebraProj : lmAlgebraPart q ⟶ assNerve.{u} := pullback.snd q assToLM

/-- The objects of the algebra part, the fibre over the colour `a`. -/
abbrev lmAlgebraFiber : SSet.{u} := fiber q (lmVertex (LM.ofColor .a))

/-- The objects of the module part, the fibre over the colour `m`. -/
abbrev lmModuleFiber : SSet.{u} := fiber q (lmVertex (LM.ofColor .m))

/-- `p : C ⟶ O` is a *fibration of ∞-operads* for the structure maps `pO : O ⟶ N(Fin∗)` and
`p ≫ pO`: `p` carries inert edges to inert edges and is a categorical fibration. The source `C`
is asked to be an ∞-operad and the target `O` a quasi-category, so the last condition is that `p`
is an isofibration.

See more: standard textbooks
Convention: `pO` is not asked to be an ∞-operad; when it is one this is the source's notion; if `O` is not a quasi-category no map to it is a fibration. -/
def IsFibrationOfOperads {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) : Prop :=
  IsIsofibration p ∧ IsInfinityOperad (p ≫ pO) ∧
    (∀ e, IsInertOver (p ≫ pO) e → IsInertOver pO (p.app _ e)) ∧ Quasicategory O

/-- A *weak enrichment* of the ∞-category `M` over the planar ∞-operad `C`: a fibration of ∞-operads
over `LM^⊗` whose algebra part is equivalent to `C` and whose module part is equivalent to `M`. -/
structure WeakEnrichment (p : C ⟶ assNerve.{u}) (M : SSet.{u}) where
  /-- The ∞-category over `LM^⊗`. -/
  total : SSet.{u}
  /-- Its projection. -/
  q : total ⟶ lmNerve.{u}
  /-- The projection is a fibration of ∞-operads. -/
  isFibration : IsFibrationOfOperads lmProj q
  /-- The map from the algebra part to `C`. -/
  toAlgebra : lmAlgebraPart q ⟶ C
  /-- It is a map over the associative ∞-operad. -/
  toAlgebra_comm : toAlgebra ≫ p = lmAlgebraProj q
  /-- It is an equivalence. -/
  isEquivalence_toAlgebra : IsCategoricalEquivalence toAlgebra
  /-- The map from the module part to `M`. -/
  toModule : lmModuleFiber q ⟶ M
  /-- It is an equivalence. -/
  isEquivalence_toModule : IsCategoricalEquivalence toModule

/-- The space of maps `{c₁, …, c_n} ⊗ M → N`, where `X` is the tuple of `c₁, …, c_n` and `M`. -/
def lmMapSpace (n : ℕ) (X N : C _⦋0⦌) : Subcomplex (SimplexCategory.addTop.op ⋙ C) :=
  homR C X N ⊓ Subcomplex.largestWith _ 0 fun e => q.app _ e = lmEdge (LM.act n)

/-- The edge `e` has the lifting property of a cocartesian edge for the simplices whose later
vertices lie over `⟨1⟩`. -/
def IsCocartesianEdgeOverUnderlying (e : C _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C) (τ : Δ[n + 2] ⟶ lmNerve.{u}),
    σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = e →
    (∀ j : Fin (n + 3), 2 ≤ j.1 →
      (τ ≫ lmProj).app _ (stdSimplex.obj₀Equiv.symm j) = finStarVertex 1) →
    ∀ sq : CommSq σ Λ[n + 2, 0].ι q τ, sq.HasLift

/-- The module part is *pseudo-enriched* over the algebra part: this part is monoidal, and the maps
`{c₁, …, c_n} ⊗ M → N` are the maps `{c₁ ⊗ ⋯ ⊗ c_n} ⊗ M → N`. -/
def IsPseudoEnriched : Prop :=
  IsFibrationOfOperads lmProj q ∧ IsCocartesianFibration (lmAlgebraProj q) ∧
    ∀ (n : ℕ) (β : LM.tuple n ⟶ LM.tuple 1) (x : C _⦋0⦌),
      (LM.Hom.toAss β).fibre 0 = (List.finRange n).map Fin.castSucc →
      (LM.Hom.toAss β).fibre 1 = [Fin.last n] → q.app _ x = lmVertex (LM.tuple n) →
      ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ q.app _ e = lmEdge β ∧ IsCocartesianEdgeOverUnderlying q e

/-- The module part is *left tensored* over the algebra part: the projection is a cocartesian
fibration of ∞-operads. -/
def IsLeftTensored : Prop :=
  IsCocartesianFibration q ∧ IsInfinityOperad (q ≫ lmProj) ∧
    ∀ e, IsInertOver (q ≫ lmProj) e → IsInertOver lmProj (q.app _ e)

/-- The ∞-category of left module objects: the sections of `q` that preserve inert edges. -/
def leftModuleObjects : (relativeFunctorSpace (𝟙 lmNerve.{u}) q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver lmProj) (IsInertOver (q ≫ lmProj))

/-- The algebra object over which a left module object is a module. -/
def leftModuleRestriction :
    (leftModuleObjects q : SSet.{u}) ⟶ relativeFunctorSpace (𝟙 assNerve.{u}) (lmAlgebraProj q) :=
  pullback.lift (curry (pullback.lift
    (uncurry ((leftModuleObjects q).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app C))
    (fst _ _) (by
      rw [← uncurry_natural_right, Category.assoc, Category.assoc,
        ← (pre assToLM).naturality q, ← Category.assoc (pullback.fst _ _), pullback.condition,
        ← Category.assoc, ← Category.assoc, comp_const, uncurry_natural_left, uncurry_pre,
        ← Category.assoc, whisker_exchange, Category.assoc, ← uncurry_eq,
        ← comp_const (stdSimplex.isTerminalObj₀.from _), ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, Category.comp_id,
        whiskerLeft_fst, whiskerRight_fst])))
    ((leftModuleObjects q).ι ≫ pullback.snd _ _) (by
      rw [← curry_natural_right, pullback.lift_snd, Category.assoc, comp_const,
        ← comp_const (stdSimplex.isTerminalObj₀.from _), ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← curry_natural_left, Category.comp_id, whiskerLeft_fst,
        ← curry_natural_left, whiskerLeft_fst])

/-- The left module objects over the algebra object `A`. -/
abbrev leftModuleObjectsOver (A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (leftModuleRestriction q) A.1

/-- The morphism of the homotopy category that an edge represents. -/
abbrev hoHom {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) : hoObj x ⟶ hoObj y :=
  Truncated.HomotopyCategory.homMk e.toTruncated

/-- The edge `e` is inert and lies over the morphism `f` of `LM^⊗`. -/
def IsInertOverLM {x y : LM} (f : x ⟶ y) (e : C _⦋1⦌) : Prop :=
  q.app _ e = lmEdge f ∧ IsInertOver (q ≫ lmProj) e

end SSet

/-! ### Universal evaluations -/

namespace AdditionalLemmas

open SSet

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u}) {obj pair c M N : C _⦋0⦌}

/-- The evaluation `ev : {obj} ⊗ M → N` is universal for single morphisms: for every object `c` of
the algebra part, composition with `ev` is a bijection from the connected components of
`Map(c, obj)` to those of `Map({c} ⊗ M, N)`. The object `pair`, with the inert morphisms `toObj` and
`toM`, is the pair of `obj` and `M`; likewise `y` is the pair of `c` and `M`, and `h` is a morphism
`{c} ⊗ M → N`. -/
def IsMorphismEvaluation (toObj : Edge pair obj) (toM : Edge pair M) (ev : Edge pair N) : Prop :=
  ∀ (c y : C _⦋0⦌) (yc : Edge y c) (yM : Edge y M) (h : Edge y N),
    q.app _ c = lmVertex (LM.ofColor .a) → IsInertOverLM q (LM.inertA 0) yc.edge →
    IsInertOverLM q LM.inertM yM.edge → q.app _ h.edge = lmEdge (LM.act 1) →
    ∃! f : hoObj c ⟶ hoObj obj, ∃ g : hoObj y ⟶ hoObj pair, g ≫ hoHom toObj = hoHom yc ≫ f ∧
      g ≫ hoHom toM = hoHom yM ∧ g ≫ hoHom ev = hoHom h

/-- The evaluation `ev : {obj} ⊗ M → N` is universal for families of morphisms indexed by the
simplicial set `K`: for every object `c` of the algebra part, composition with `ev` is a bijection
from the homotopy classes of maps `K → Map(c, obj)` to those of maps `K → Map({c} ⊗ M, N)`. Such a
family is an edge of `Fun(K, C)` between constant diagrams. -/
def IsFamilyMorphismEvaluation (K : SSet.{u}) (toObj : Edge pair obj) (toM : Edge pair M)
    (ev : Edge pair N) : Prop :=
  let Δ := curry (snd K C)
  ∀ (c y : C _⦋0⦌) (yc : Edge y c) (yM : Edge y M) (h : Edge (Δ.app _ y) (Δ.app _ N)),
    q.app _ c = lmVertex (LM.ofColor .a) → IsInertOverLM q (LM.inertA 0) yc.edge →
    IsInertOverLM q LM.inertM yM.edge →
    ((ihom K).map q).app _ h.edge = (curry (snd K _)).app _ (lmEdge (LM.act 1)) →
    ∃! f : hoObj (Δ.app _ c) ⟶ hoObj (Δ.app _ obj),
      ∃ g : hoObj (Δ.app _ y) ⟶ hoObj (Δ.app _ pair),
        g ≫ hoHom (toObj.map Δ) = hoHom (yc.map Δ) ≫ f ∧
        g ≫ hoHom (toM.map Δ) = hoHom (yM.map Δ) ∧ g ≫ hoHom (ev.map Δ) = hoHom h

/-- The evaluation `ev : {c} ⊗ obj → N` is universal for single morphisms: for every object `c'` of
the algebra part and every object `M` of the module part, composition with `ev` is a bijection from
the connected components of `Map({c'} ⊗ M, obj)` to those of `Map({c, c'} ⊗ M, N)`. The object
`pair`, with the inert morphisms `toC` and `toObj`, is the pair of `c` and `obj`; likewise `y` is
the pair of `c'` and `M`, `t` is the triple of `c`, `c'` and `M`, and `h` is a morphism
`{c, c'} ⊗ M → N`. -/
def IsExponentialEvaluation (toC : Edge pair c) (toObj : Edge pair obj) (ev : Edge pair N) : Prop :=
  ∀ (y t : C _⦋0⦌) (tc : Edge t c) (ty : Edge t y) (δ : LM.tuple 2 ⟶ LM.tuple 1)
    (h : Edge t N), (LM.Hom.toAss δ).fibre 0 = [1] → (LM.Hom.toAss δ).fibre 1 = [2] →
    q.app _ y = lmVertex (LM.tuple 1) → IsInertOverLM q (LM.inertA 1) tc.edge →
    IsInertOverLM q δ ty.edge → q.app _ h.edge = lmEdge (LM.act 2) →
    ∃! φ : hoObj y ⟶ hoObj obj, ∃ g : hoObj t ⟶ hoObj pair, g ≫ hoHom toC = hoHom tc ∧
      g ≫ hoHom toObj = hoHom ty ≫ φ ∧ g ≫ hoHom ev = hoHom h

/-- The evaluation `ev : {c} ⊗ obj → N` is universal for families of morphisms indexed by the
simplicial set `K`: for every object `c'` of the algebra part and every object `M` of the module
part, composition with `ev` is a bijection from the homotopy classes of maps
`K → Map({c'} ⊗ M, obj)` to those of maps `K → Map({c, c'} ⊗ M, N)`. Such a family is an edge of
`Fun(K, C)` between constant diagrams. -/
def IsFamilyExponentialEvaluation (K : SSet.{u}) (toC : Edge pair c) (toObj : Edge pair obj)
    (ev : Edge pair N) : Prop :=
  let Δ := curry (snd K C)
  ∀ (y t : C _⦋0⦌) (tc : Edge t c) (ty : Edge t y) (δ : LM.tuple 2 ⟶ LM.tuple 1)
    (h : Edge (Δ.app _ t) (Δ.app _ N)), (LM.Hom.toAss δ).fibre 0 = [1] →
    (LM.Hom.toAss δ).fibre 1 = [2] → q.app _ y = lmVertex (LM.tuple 1) →
    IsInertOverLM q (LM.inertA 1) tc.edge → IsInertOverLM q δ ty.edge →
    ((ihom K).map q).app _ h.edge = (curry (snd K _)).app _ (lmEdge (LM.act 2)) →
    ∃! φ : hoObj (Δ.app _ y) ⟶ hoObj (Δ.app _ obj),
      ∃ g : hoObj (Δ.app _ t) ⟶ hoObj (Δ.app _ pair),
        g ≫ hoHom (toC.map Δ) = hoHom (tc.map Δ) ∧
        g ≫ hoHom (toObj.map Δ) = hoHom (ty.map Δ) ≫ φ ∧ g ≫ hoHom (ev.map Δ) = hoHom h

/-- The members of a family that lies over the constant family at `e` lie over `e`. -/
theorem app_member_edge {K : SSet.{u}} {x y : C _⦋0⦌}
    (h : Edge ((curry (snd K C)).app _ x) ((curry (snd K C)).app _ y)) {e : lmNerve.{u} _⦋1⦌}
    (he : ((ihom K).map q).app _ h.edge = (curry (snd K _)).app _ e) (k : K _⦋0⦌) :
    q.app _ (NerveFamilies.member h k).edge = e :=
  (congrArg ((NerveFamilies.eval k).app _) he).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NerveFamilies.const_eval k) _) e)

variable {D : Type u} [Category.{u} D] (p : nerve D ⟶ lmNerve.{u})
  {obj pair c M N : (nerve D) _⦋0⦌} {toC : Edge pair c} {toM : Edge pair M} {ev : Edge pair N}

/-- In the nerve of a category, where mapping spaces are discrete, an evaluation that is universal
for single morphisms is universal for families. -/
theorem isFamilyMorphismEvaluation_of_nerve {toObj : Edge pair obj} (K : SSet.{u})
    (H : IsMorphismEvaluation p toObj toM ev) : IsFamilyMorphismEvaluation p K toObj toM ev :=
  fun c y yc yM h hc hyc hyM hh => NerveFamilies.existsUnique_family toObj toM ev yc yM h fun k =>
    H c y yc yM (NerveFamilies.member h k) hc hyc hyM (app_member_edge p h hh k)

/-- In the nerve of a category, where mapping spaces are discrete, an evaluation that is universal
for single morphisms is universal for families. -/
theorem isFamilyExponentialEvaluation_of_nerve {toObj : Edge pair obj} (K : SSet.{u})
    (H : IsExponentialEvaluation p toC toObj ev) :
    IsFamilyExponentialEvaluation p K toC toObj ev :=
  fun y t tc ty δ h h₀ h₁ hy htc hty hh => by
    obtain ⟨φ, ⟨g, k₁, k₂, k₃⟩, hφ⟩ :=
      NerveFamilies.existsUnique_family toObj toC ev ty tc h fun k => by
        obtain ⟨φ, ⟨g, k₁, k₂, k₃⟩, hφ⟩ :=
          H y t tc ty δ (NerveFamilies.member h k) h₀ h₁ hy htc hty (app_member_edge p h hh k)
        exact ⟨φ, ⟨g, k₂, k₁, k₃⟩, fun ψ ⟨g, l₁, l₂, l₃⟩ => hφ ψ ⟨g, l₂, l₁, l₃⟩⟩
    exact ⟨φ, ⟨g, k₂, k₁, k₃⟩, fun ψ ⟨g, l₁, l₂, l₃⟩ => hφ ψ ⟨g, l₂, l₁, l₃⟩⟩

end AdditionalLemmas

namespace SSet

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u})

/-- A *morphism object* of two objects `M` and `N` of the module part (Lurie, *Higher Algebra*,
Definition 4.2.1.28): an object `obj` of the algebra part with an evaluation `ev : {obj} ⊗ M → N`
such that, for every object `c` of the algebra part, composition with `ev` is a homotopy equivalence
`Map(c, obj) → Map({c} ⊗ M, N)`.

A map of Kan complexes is a homotopy equivalence exactly when, for every simplicial set `K`, it is a
bijection on homotopy classes of maps from `K`. The field `universal` says this for a point, and
`families` says that it then holds for every `K`, which is automatic in the nerve of a category. -/
structure MorphismObject (M N : C _⦋0⦌) where
  /-- The morphism object. -/
  obj : C _⦋0⦌
  /-- It belongs to the algebra part. -/
  obj_over : q.app _ obj = lmVertex (LM.ofColor .a)
  /-- The pair of the morphism object and `M`. -/
  pair : C _⦋0⦌
  /-- The projection of the pair to the morphism object. -/
  toObj : Edge pair obj
  /-- The projection of the pair to `M`. -/
  toM : Edge pair M
  /-- The two projections are inert. -/
  inert : IsInertOverLM q (LM.inertA 0) toObj.edge ∧ IsInertOverLM q LM.inertM toM.edge
  /-- The evaluation. -/
  ev : Edge pair N
  /-- It lies over the action. -/
  ev_over : q.app _ ev.edge = lmEdge (LM.act 1)
  /-- The evaluation is universal for single morphisms. -/
  universal : AdditionalLemmas.IsMorphismEvaluation q toObj toM ev
  /-- Then it is universal for families of morphisms. -/
  families : ∀ K : SSet.{u}, AdditionalLemmas.IsMorphismEvaluation q toObj toM ev →
    AdditionalLemmas.IsFamilyMorphismEvaluation q K toObj toM ev := by
      exact AdditionalLemmas.isFamilyMorphismEvaluation_of_nerve _

/-- An *exponential object* of an object `N` of the module part by an object `c` of the algebra part
(Lurie, *Higher Algebra*, Definition 4.2.1.28): an object `obj` of the module part with an
evaluation `ev : {c} ⊗ obj → N` such that, for every object `c'` of the algebra part and every
object `M` of the module part, composition with `ev` is a homotopy equivalence
`Map({c'} ⊗ M, obj) → Map({c, c'} ⊗ M, N)`.

A map of Kan complexes is a homotopy equivalence exactly when, for every simplicial set `K`, it is a
bijection on homotopy classes of maps from `K`. The field `universal` says this for a point, and
`families` says that it then holds for every `K`, which is automatic in the nerve of a category. -/
structure ExponentialObject (c N : C _⦋0⦌) where
  /-- The exponential object. -/
  obj : C _⦋0⦌
  /-- It belongs to the module part. -/
  obj_over : q.app _ obj = lmVertex (LM.ofColor .m)
  /-- The pair of `c` and the exponential object. -/
  pair : C _⦋0⦌
  /-- The projection of the pair to `c`. -/
  toC : Edge pair c
  /-- The projection of the pair to the exponential object. -/
  toObj : Edge pair obj
  /-- The two projections are inert. -/
  inert : IsInertOverLM q (LM.inertA 0) toC.edge ∧ IsInertOverLM q LM.inertM toObj.edge
  /-- The evaluation. -/
  ev : Edge pair N
  /-- It lies over the action. -/
  ev_over : q.app _ ev.edge = lmEdge (LM.act 1)
  /-- The evaluation is universal for single morphisms. -/
  universal : AdditionalLemmas.IsExponentialEvaluation q toC toObj ev
  /-- Then it is universal for families of morphisms. -/
  families : ∀ K : SSet.{u}, AdditionalLemmas.IsExponentialEvaluation q toC toObj ev →
    AdditionalLemmas.IsFamilyExponentialEvaluation q K toC toObj ev := by
      exact AdditionalLemmas.isFamilyExponentialEvaluation_of_nerve _

/-- The module part is *enriched* over the algebra part (Lurie, *Higher Algebra*, Definition
4.2.1.28): it is pseudo-enriched, and any two of its objects have a morphism object. -/
def IsEnriched : Prop :=
  IsPseudoEnriched q ∧ ∀ M N : C _⦋0⦌, q.app _ M = lmVertex (LM.ofColor .m) →
    q.app _ N = lmVertex (LM.ofColor .m) → Nonempty (MorphismObject q M N)

/-- The module part is *cotensored* over the algebra part (Lurie, *Higher Algebra*, Definition
4.2.1.28): it is pseudo-enriched, and each of its objects has an exponential object by every object
of the algebra part. -/
def IsCotensored : Prop :=
  IsPseudoEnriched q ∧ ∀ c N : C _⦋0⦌, q.app _ c = lmVertex (LM.ofColor .a) →
    q.app _ N = lmVertex (LM.ofColor .m) → Nonempty (ExponentialObject q c N)

end SSet

/-! ### Natural evaluations -/

namespace AdditionalLemmas.Exponential

open SSet DiscreteFibres

/-- The sources of the twisted arrows of `X`. -/
def twistedSource (X : SSet.{u}) : (edgewiseSubdivision.obj X).op ⟶ X :=
  opFunctor.map (X.twistedDiagonal ≫ fst _ _) ≫ opFunctorCompOpFunctorIso.hom.app X

/-- The targets of the twisted arrows of `X`. -/
def twistedTarget (X : SSet.{u}) : edgewiseSubdivision.obj X ⟶ X :=
  X.twistedDiagonal ≫ snd _ _

/-- The identity of a vertex, as a twisted arrow. -/
def identityArrow {X : SSet.{u}} (x : X _⦋0⦌) : (edgewiseSubdivision.obj X) _⦋0⦌ := X.σ 0 x

theorem twistedTarget_app (X : SSet.{u}) (e : X _⦋1⦌) :
    (twistedTarget X).app (op ⦋0⦌) e = X.δ 0 e := by
  refine congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map f.op e) ?_
  ext i; fin_cases i; rfl

theorem twistedSource_app (X : SSet.{u}) (e : X _⦋1⦌) :
    (twistedSource X).app (op ⦋0⦌) (opObjEquiv.symm e) = X.δ 1 e := by
  refine congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map f.op e) ?_
  ext i; fin_cases i; rfl

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u})

/-- The objects of the algebra part, as objects of `C`. -/
abbrev algebraι : lmAlgebraFiber q ⟶ C :=
  pullback.fst q (const (X := Δ[0]) (lmVertex (LM.ofColor .a)))

/-- The objects of the module part, as objects of `C`. -/
abbrev moduleι : lmModuleFiber q ⟶ C :=
  pullback.fst q (const (X := Δ[0]) (lmVertex (LM.ofColor .m)))

/-- Maps `{c} ⊗ m ⟶ n` of the module part, indexed by the simplicial set `K` and natural in it:
contravariantly in `c` and `m`, covariantly in `n`. They are arrows of `C` over the action of `a`
on `m`, with inert arrows from their sources to `c` and to `m`. -/
structure ActionFamily (K : SSet.{u}) (c : K.op ⟶ lmAlgebraFiber q) (m : K.op ⟶ lmModuleFiber q)
    (n : K ⟶ lmModuleFiber q) where
  /-- The maps, as arrows of `C`. -/
  act : K ⟶ edgewiseSubdivision.obj C
  /-- They lie over the action. -/
  act_over : act ≫ edgewiseSubdivision.map q =
    const (Y := edgewiseSubdivision.obj lmNerve.{u}) (lmEdge (LM.act 1))
  /-- Their targets are the objects `n`. -/
  act_target : act ≫ twistedTarget C = n ≫ moduleι q
  /-- The arrows from their sources to the objects `c`. -/
  toC : SSet.Homotopy (opFunctor.map act ≫ twistedSource C) (c ≫ algebraι q)
  /-- These arrows are inert. -/
  toC_inert : ∀ k, IsInertOverLM q (LM.inertA 0) (homotopyEdge toC k)
  /-- The arrows from their sources to the objects `m`. -/
  toM : SSet.Homotopy (opFunctor.map act ≫ twistedSource C) (m ≫ moduleι q)
  /-- These arrows are inert. -/
  toM_inert : ∀ k, IsInertOverLM q LM.inertM (homotopyEdge toM k)

/-- Over a discrete simplicial set any maps make up a family. -/
theorem ActionFamily.exists_of_isDiscrete {K : SSet.{u}} (hK : IsDiscrete K)
    {c : K.op ⟶ lmAlgebraFiber q} {m : K.op ⟶ lmModuleFiber q} {n : K ⟶ lmModuleFiber q}
    {t : K _⦋0⦌ → C _⦋0⦌} (ev : ∀ k, Edge (t k) ((moduleι q).app _ (n.app _ k)))
    (a : ∀ k, Edge (t k) ((algebraι q).app _ (c.app _ (opObjEquiv.symm k))))
    (b : ∀ k, Edge (t k) ((moduleι q).app _ (m.app _ (opObjEquiv.symm k))))
    (hev : ∀ k, q.app _ (ev k).edge = lmEdge (LM.act 1))
    (ha : ∀ k, IsInertOverLM q (LM.inertA 0) (a k).edge)
    (hb : ∀ k, IsInertOverLM q LM.inertM (b k).edge) :
    ∃ G : ActionFamily q K c m n, ∀ k, (ev k).edge = G.act.app _ k ∧
      (a k).edge = homotopyEdge G.toC (opObjEquiv.symm k) ∧
      (b k).edge = homotopyEdge G.toM (opObjEquiv.symm k) := by
  let act : K ⟶ edgewiseSubdivision.obj C := hK.lift fun k => (ev k).edge
  have hact : ∀ k, act.app _ k = (ev k).edge := hK.lift_app _
  have hsrc : ∀ k, (opFunctor.map act ≫ twistedSource C).app _ (opObjEquiv.symm k) = t k :=
    fun k => ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg (fun e => (twistedSource C).app
      (op ⦋0⦌) (opObjEquiv.symm e)) (hact k))).trans ((twistedSource_app C _).trans (ev k).src_eq)
  let a' (k : K.op _⦋0⦌) : Edge ((opFunctor.map act ≫ twistedSource C).app _ k)
      ((c ≫ algebraι q).app _ k) :=
    Edge.mk (a (opObjEquiv k)).edge ((a _).src_eq.trans (hsrc _).symm) (a _).tgt_eq
  let b' (k : K.op _⦋0⦌) : Edge ((opFunctor.map act ≫ twistedSource C).app _ k)
      ((m ≫ moduleι q).app _ k) :=
    Edge.mk (b (opObjEquiv k)).edge ((b _).src_eq.trans (hsrc _).symm) (b _).tgt_eq
  refine ⟨{ act := act
            act_over := hK.hom_ext fun k => ?_
            act_target := hK.hom_ext fun k => ?_
            toC := hK.op.toHomotopy a'
            toC_inert := fun k => by rw [hK.op.homotopyEdge_toHomotopy a']; exact ha _
            toM := hK.op.toHomotopy b'
            toM_inert := fun k => by rw [hK.op.homotopyEdge_toHomotopy b']; exact hb _ },
    fun k => ⟨(hact k).symm, (hK.op.homotopyEdge_toHomotopy a' _).symm,
      (hK.op.homotopyEdge_toHomotopy b' _).symm⟩⟩
  · exact ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg _ (hact k))).trans
      ((hev k).trans (firstVertex_eq (K := edgewiseSubdivision.obj lmNerve.{u}) _).symm)
  · exact ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg _ (hact k))).trans
      ((twistedTarget_app C _).trans (ev k).tgt_eq)

/-- A map whose values are exponential objects. -/
structure Values where
  /-- The map. -/
  exp : (lmAlgebraFiber q).op ⊗ lmModuleFiber q ⟶ lmModuleFiber q
  /-- Its values are exponential objects. -/
  isExponentialObject : ∀ (c : (lmAlgebraFiber q) _⦋0⦌) (N : (lmModuleFiber q) _⦋0⦌),
    ∃ W : ExponentialObject q ((algebraι q).app _ c) ((moduleι q).app _ N),
      W.obj = (moduleι q).app _ (exp.app _ (opObjEquiv.symm c, N))

namespace Values

variable {q}

/-- The evaluations `{c} ⊗ exp (c, N) ⟶ N` can be chosen naturally in `c` and `N`: they are the
maps at the identities of a family `{c} ⊗ exp (c', N) ⟶ N'`, indexed by the arrows `c ⟶ c'` and
`N ⟶ N'`. -/
def HasEvaluation (V : Values q) : Prop :=
  let X : SSet.{u} := lmAlgebraFiber q ⊗ lmModuleFiber q
  ∃ G : ActionFamily q (edgewiseSubdivision.obj X) (twistedSource X ≫ fst _ _)
      (lift (opFunctor.map (twistedTarget X ≫ fst _ _)) (twistedSource X ≫ snd _ _) ≫ V.exp)
      (twistedTarget X ≫ snd _ _),
    ∀ v : X _⦋0⦌, ∃ W : ExponentialObject q ((algebraι q).app _ v.1) ((moduleι q).app _ v.2),
      W.ev.edge = G.act.app _ (identityArrow v) ∧
      W.toC.edge = homotopyEdge G.toC (opObjEquiv.symm (identityArrow v)) ∧
      W.toObj.edge = homotopyEdge G.toM (opObjEquiv.symm (identityArrow v))

theorem hasEvaluation_of_isDiscrete (V : Values q) (hA : IsDiscrete (lmAlgebraFiber q))
    (hM : IsDiscrete (lmModuleFiber q)) : V.HasEvaluation := by
  let X : SSet.{u} := lmAlgebraFiber q ⊗ lmModuleFiber q
  have hX : IsDiscrete X := hA.prod hM
  choose W hW using fun v : X _⦋0⦌ => V.isExponentialObject v.1 v.2
  have hs := twistedSource_app X
  have ht := fun k => (twistedTarget_app X k).trans (hX.δ_eq k)
  obtain ⟨G, hG⟩ := ActionFamily.exists_of_isDiscrete q hX.edgewiseSubdivision
    (c := twistedSource X ≫ fst _ _)
    (m := lift (opFunctor.map (twistedTarget X ≫ fst _ _)) (twistedSource X ≫ snd _ _) ≫ V.exp)
    (n := twistedTarget X ≫ snd _ _)
    (fun k => Edge.mk (W (X.δ 1 k)).ev.edge (W (X.δ 1 k)).ev.src_eq ((W _).ev.tgt_eq.trans
      (congrArg (fun v : X _⦋0⦌ => (moduleι q).app _ v.2) (ht k).symm)))
    (fun k => Edge.mk (W (X.δ 1 k)).toC.edge (W _).toC.src_eq ((W _).toC.tgt_eq.trans
      (congrArg (fun v : X _⦋0⦌ => (algebraι q).app _ v.1) (hs k).symm)))
    (fun k => Edge.mk (W (X.δ 1 k)).toObj.edge (W _).toObj.src_eq ((W _).toObj.tgt_eq.trans
      ((hW _).trans (congrArg₂ (fun v w : X _⦋0⦌ =>
        (moduleι q).app _ (V.exp.app _ (opObjEquiv.symm v.1, w.2))) (ht k).symm (hs k).symm))))
    (fun k => (W _).ev_over) (fun k => (W _).inert.1) (fun k => (W _).inert.2)
  refine ⟨G, fun v => ⟨W v, ?_⟩⟩
  have hv : v = X.δ 1 (identityArrow v) := (SSet.δ_comp_σ_succ_apply (0 : Fin 1) v).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG (identityArrow v)
  exact ⟨(congrArg (fun w => (W w).ev.edge) hv).trans h₁,
    (congrArg (fun w => (W w).toC.edge) hv).trans h₂,
    (congrArg (fun w => (W w).toObj.edge) hv).trans h₃⟩

/-- The inclusion of the nerve of `LM^⊗` in its copy in another universe. -/
def toLMNerve : nerve LM ⟶ lmNerve.{0} where
  app _ := TypeCat.ofHom ULift.up

/-- For a set-valued functor on `LM^⊗`, such as a monoid with a set on which it acts, there are no
arrows of either part beside the identities, so the evaluations are natural. -/
theorem hasEvaluation_of_elements {F : LM ⥤ Type}
    (V : Values (nerveMap (CategoryOfElements.π F) ≫ toLMNerve)) : V.HasEvaluation :=
  have h := isDiscrete_fiber (F := F) toLMNerve fun _ _ _ h => congrArg ULift.down h
  V.hasEvaluation_of_isDiscrete (h _) (h _)

end Values

/-- A map whose values are morphism objects. -/
structure MorphismValues where
  /-- The map. -/
  mor : (lmModuleFiber q).op ⊗ lmModuleFiber q ⟶ lmAlgebraFiber q
  /-- Its values are morphism objects. -/
  isMorphismObject : ∀ M N : (lmModuleFiber q) _⦋0⦌,
    ∃ W : MorphismObject q ((moduleι q).app _ M) ((moduleι q).app _ N),
      W.obj = (algebraι q).app _ (mor.app _ (opObjEquiv.symm M, N))

namespace MorphismValues

variable {q}

/-- The evaluations `{mor (M, N)} ⊗ M ⟶ N` can be chosen naturally in `M` and `N`: they are the
maps at the identities of a family `{mor (M', N)} ⊗ M ⟶ N'`, indexed by the arrows `M ⟶ M'` and
`N ⟶ N'`. -/
def HasEvaluation (V : MorphismValues q) : Prop :=
  let X : SSet.{u} := lmModuleFiber q ⊗ lmModuleFiber q
  ∃ G : ActionFamily q (edgewiseSubdivision.obj X)
      (lift (opFunctor.map (twistedTarget X ≫ fst _ _)) (twistedSource X ≫ snd _ _) ≫ V.mor)
      (twistedSource X ≫ fst _ _) (twistedTarget X ≫ snd _ _),
    ∀ v : X _⦋0⦌, ∃ W : MorphismObject q ((moduleι q).app _ v.1) ((moduleι q).app _ v.2),
      W.ev.edge = G.act.app _ (identityArrow v) ∧
      W.toObj.edge = homotopyEdge G.toC (opObjEquiv.symm (identityArrow v)) ∧
      W.toM.edge = homotopyEdge G.toM (opObjEquiv.symm (identityArrow v))

/-- If the module part has no arrows beside the identities, the evaluations are natural. -/
theorem hasEvaluation_of_isDiscrete (V : MorphismValues q) (hM : IsDiscrete (lmModuleFiber q)) :
    V.HasEvaluation := by
  let X : SSet.{u} := lmModuleFiber q ⊗ lmModuleFiber q
  have hX : IsDiscrete X := hM.prod hM
  choose W hW using fun v : X _⦋0⦌ => V.isMorphismObject v.1 v.2
  have hs := twistedSource_app X
  have ht := fun k => (twistedTarget_app X k).trans (hX.δ_eq k)
  obtain ⟨G, hG⟩ := ActionFamily.exists_of_isDiscrete q hX.edgewiseSubdivision
    (c := lift (opFunctor.map (twistedTarget X ≫ fst _ _)) (twistedSource X ≫ snd _ _) ≫ V.mor)
    (m := twistedSource X ≫ fst _ _)
    (n := twistedTarget X ≫ snd _ _)
    (fun k => Edge.mk (W (X.δ 1 k)).ev.edge (W (X.δ 1 k)).ev.src_eq ((W _).ev.tgt_eq.trans
      (congrArg (fun v : X _⦋0⦌ => (moduleι q).app _ v.2) (ht k).symm)))
    (fun k => Edge.mk (W (X.δ 1 k)).toObj.edge (W _).toObj.src_eq ((W _).toObj.tgt_eq.trans
      ((hW _).trans (congrArg₂ (fun v w : X _⦋0⦌ =>
        (algebraι q).app _ (V.mor.app _ (opObjEquiv.symm v.1, w.2))) (ht k).symm (hs k).symm))))
    (fun k => Edge.mk (W (X.δ 1 k)).toM.edge (W _).toM.src_eq ((W _).toM.tgt_eq.trans
      (congrArg (fun v : X _⦋0⦌ => (moduleι q).app _ v.1) (hs k).symm)))
    (fun k => (W _).ev_over) (fun k => (W _).inert.1) (fun k => (W _).inert.2)
  refine ⟨G, fun v => ⟨W v, ?_⟩⟩
  have hv : v = X.δ 1 (identityArrow v) := (SSet.δ_comp_σ_succ_apply (0 : Fin 1) v).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG (identityArrow v)
  exact ⟨(congrArg (fun w => (W w).ev.edge) hv).trans h₁,
    (congrArg (fun w => (W w).toObj.edge) hv).trans h₂,
    (congrArg (fun w => (W w).toM.edge) hv).trans h₃⟩

/-- For a set-valued functor on `LM^⊗`, such as a monoid with a set on which it acts, there are no
arrows of the module part beside the identities, so the evaluations are natural. -/
theorem hasEvaluation_of_elements {F : LM ⥤ Type}
    (V : MorphismValues (nerveMap (CategoryOfElements.π F) ≫ Values.toLMNerve)) :
    V.HasEvaluation :=
  V.hasEvaluation_of_isDiscrete
    (isDiscrete_fiber (F := F) Values.toLMNerve (fun _ _ _ h => congrArg ULift.down h) _)

end MorphismValues

end AdditionalLemmas.Exponential

namespace SSet

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u})

/-- A *morphism object functor* (Lurie, *Higher Algebra*, Remark 4.2.1.31): a functor that carries
two objects `M` and `N` of the module part to a morphism object of `M` and `N`, and whose
evaluations `{mor (M, N)} ⊗ M → N` are natural in `M` and `N`. -/
structure MorphismObjectFunctor extends AdditionalLemmas.Exponential.MorphismValues q where
  /-- The evaluations are natural. -/
  hasEvaluation : toMorphismValues.HasEvaluation := by
    exact AdditionalLemmas.Exponential.MorphismValues.hasEvaluation_of_elements _

/-- An *exponential functor* (Lurie, *Higher Algebra*, Remark 4.2.1.31): a functor that carries an
object `c` of the algebra part and an object `N` of the module part to an exponential object of `N`
by `c`, and whose evaluations `{c} ⊗ exp (c, N) → N` are natural in `c` and `N`. -/
structure ExponentialFunctor extends AdditionalLemmas.Exponential.Values q where
  /-- The evaluations are natural. -/
  hasEvaluation : toValues.HasEvaluation := by
    exact AdditionalLemmas.Exponential.Values.hasEvaluation_of_elements _

end SSet
