import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# Inert maps in the category of operators of a coloured operad

Let `α` be an inert map of pointed sets: each `j` is the image of one element `pre j`.  A sequence
of colours `c` has a map of operators over `α` to the sequence `c ∘ pre`, with units as operations.
Every map of operators over a composite with `α` factors uniquely through it, and the maps over the
projections `ρ^i` exhibit a sequence of colours as the product of its members.  For a simplicial
coloured operad this holds in each dimension, so that these maps are strictly coCartesian in the
simplicial category of operators.

## Main definitions and results

* `ComplementaryLemmas.InertOperators.inertHom`: the map of operators over an inert map.
* `ComplementaryLemmas.InertOperators.existsUnique_inertHom_comp`: the unique factorization.
* `ComplementaryLemmas.InertOperators.existsUnique_comp_inertHom`: the product.
* `ComplementaryLemmas.InertOperators.isStrictlyCoCartesian_inertMap`,
  `ComplementaryLemmas.InertOperators.existsUnique_comp_inertMap`: the same for simplicial operads.

See more: Lurie, *Higher algebra*, 2.1.1.27.
-/

universe u v

open CategoryTheory Simplicial SimplicialCategory Opposite ColoredOperad ColoredOperad.Tensor
open InfinityCat FurtherNotions.SimplicialOperad

noncomputable section

namespace ComplementaryLemmas.InertOperators

section Coloured

variable {O : ColoredOperad.{u, v}}

/-- Relabelling along a bijection of subsets that moves no element. -/
theorem relabel_subtype_heq {ι : Type} [Finite ι] {P Q : ι → Prop} (h : P = Q)
    (F : Subtype P ≃ Subtype Q) (hF : ∀ i, (F i).1 = i.1) {X : ι → O.Color} {Y : O.Color}
    (φ : O.Mul (Subtype Q) (fun i ↦ X i.1) Y) : O.str.relabel F φ ≍ φ := by
  subst h
  exact relabel_heq_self F (fun i ↦ Subtype.ext (hF i)) φ

/-- An operation after units is this operation, relabelled. -/
theorem comp_unit_heq {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
    {X : ∀ j, I j → O.Color} {Y : J → O.Color} {Z : O.Color} (e : ∀ j, I j ≃ PUnit)
    (hX : ∀ j i, X j i = Y j) (φ : ∀ j, O.Mul (I j) (X j) (Y j))
    (hφ : ∀ j, φ j ≍ O.str.relabel (e j) (O.str.id (Y j))) (ψ : O.Mul J Y Z) :
    O.str.comp φ ψ ≍ O.str.relabel ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaPUnit _)) ψ := by
  refine (comp_heq_congr rfl (heq_of_eq (funext fun j ↦ funext fun i ↦ hX j i)) rfl hφ
    HEq.rfl).trans (heq_of_eq ?_)
  refine ((O.str.comp_relabel_inner e (fun j ↦ O.str.id (Y j)) ψ).trans
      (congrArg _ (O.str.id_comp ψ))).trans ?_
  exact O.str.relabel_trans _ _ _

variable {m n : ℕ} {α : Fin m → Option (Fin n)} {pre : Fin n → Fin m}
  (h : ∀ i j, α i = some j ↔ i = pre j)

/-- The map of operators over an inert map of pointed sets that keeps colours, with the units as
operations. -/
def inertHom (c : Fin m → O.Color) : (⟨m, c⟩ : Tensor O) ⟶ ⟨n, c ∘ pre⟩ :=
  Hom.mk (FinPointed.ofPartial α) fun j ↦
    unitMul (fun i : fiber (FinPointed.ofPartial α) j ↦ c i.1) ⟨pre j, (h _ _).2 rfl⟩
      fun i ↦ Subtype.ext ((h _ _).1 i.2)

/-- The bijection of the fibres before and after an inert map. -/
def fiberEquiv {l : ℕ} (β : FinPointed.of n ⟶ FinPointed.of l)
    {γ : FinPointed.of m ⟶ FinPointed.of l} (hγ : γ = FinPointed.ofPartial α ≫ β) (k : Fin l) :
    fiber β k ≃ fiber γ k where
  toFun j := ⟨pre j.1, by
    subst hγ
    exact (congrArg β.hom.toFun ((h _ _).2 rfl)).trans j.2⟩
  invFun i := (compFiberEquiv (FinPointed.ofPartial α) β k ⟨i.1, by subst hγ; exact i.2⟩).1
  left_inv j := by
    subst hγ
    refine Subtype.ext (Option.some_injective _ ?_)
    exact (Option.some_get _).trans ((h _ _).2 rfl)
  right_inv i := by
    subst hγ
    refine Subtype.ext ((h _ _).1 ?_).symm
    exact (Option.some_get _).symm

/-- The operations of a map after an inert map are the operations of this map. -/
theorem inertHom_comp_mul (c : Fin m → O.Color) {Z : Tensor O}
    (g : (⟨n, c ∘ pre⟩ : Tensor O) ⟶ Z) (k : Fin Z.len) :
    (inertHom h c ≫ g).mul k ≍ O.str.relabel (fiberEquiv h g.base rfl k).symm (g.mul k) := by
  have hX (j : fiber g.base k) (i : fiber (FinPointed.ofPartial α) j.1) : c i.1 = c (pre j.1) :=
    congrArg c ((h _ _).1 i.2)
  let e (j : fiber g.base k) : fiber (FinPointed.ofPartial α) j.1 ≃ PUnit :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨pre j.1, (h _ _).2 rfl⟩,
      fun i ↦ Subtype.ext ((h _ _).1 i.2).symm, fun _ ↦ rfl⟩
  refine (relabel_heq_congr (compFiberEquiv (FinPointed.ofPartial α) g.base k)
    (funext fun p ↦ hX p.1 p.2) (comp_unit_heq e hX
      (fun j ↦ (inertHom h c).mul j.1) (fun j ↦ unitMul_heq
        (fun i : fiber (FinPointed.ofPartial α) j.1 ↦ c i.1) ⟨pre j.1, (h _ _).2 rfl⟩
        (fun i ↦ Subtype.ext ((h _ _).1 i.2)) (e j)) (g.mul k))).trans ?_
  exact (heq_of_eq (O.str.relabel_trans _ _ _)).trans
    (relabel_heq_of_eq (Equiv.ext fun _ ↦ rfl) (g.mul k))

/-- **Inert maps are coCartesian**: a map of operators over a composite with an inert map factors
uniquely. -/
theorem existsUnique_inertHom_comp (c : Fin m → O.Color) {Z : Tensor O}
    (β : FinPointed.of n ⟶ FinPointed.of Z.len) (x : (⟨m, c⟩ : Tensor O) ⟶ Z)
    (hx : x.base = FinPointed.ofPartial α ≫ β) :
    ∃! y : (⟨n, c ∘ pre⟩ : Tensor O) ⟶ Z, y.base = β ∧ inertHom h c ≫ y = x := by
  refine ⟨Hom.mk β fun k ↦ O.str.relabel (fiberEquiv h β hx k) (x.mul k), ⟨rfl, ?_⟩, ?_⟩
  · refine Hom.ext' hx.symm fun k ↦ (inertHom_comp_mul h c _ k).trans ?_
    refine (heq_of_eq (O.str.relabel_trans _ _ _)).trans ?_
    exact relabel_subtype_heq (funext fun i ↦ congrArg
      (fun b : FinPointed.of m ⟶ FinPointed.of Z.len ↦ b.hom.toFun (some i) = some k) hx.symm)
      _ (fun i ↦ congrArg Subtype.val ((fiberEquiv h β rfl k).apply_symm_apply i)) (x.mul k)
  · rintro y ⟨rfl, rfl⟩
    refine Hom.ext' rfl fun k ↦ HEq.symm ?_
    refine (relabel_heq_congr (fiberEquiv h y.base rfl k) (funext fun i ↦ ?_)
      (inertHom_comp_mul h c y k)).trans ?_
    · exact congrArg (fun i : fiber (FinPointed.ofPartial α ≫ y.base) k ↦ c i.1)
        ((fiberEquiv h y.base rfl k).apply_symm_apply i).symm
    · refine (heq_of_eq (O.str.relabel_trans _ _ _)).trans (relabel_heq_self _ (fun i ↦ ?_) _)
      exact (fiberEquiv h y.base rfl k).symm_apply_apply i

include h in
/-- The elements before an inert map that go to `j` after it. -/
theorem comp_ofPartial_eq_some_iff {l : ℕ} (β : FinPointed.of l ⟶ FinPointed.of m) (i : Fin l)
    (j : Fin n) : (β ≫ FinPointed.ofPartial α).hom.toFun (some i) = some j ↔
      β.hom.toFun (some i) = some (pre j) := by
  change (β.hom.toFun (some i)).bind α = some j ↔ _
  rcases β.hom.toFun (some i) with _ | a
  · exact iff_of_false (Option.some_ne_none _).symm (Option.some_ne_none _).symm
  · exact (h a j).trans (Option.some_inj (a := a)).symm

/-- The operations of a map before an inert map are operations of this map. -/
theorem comp_inertHom_mul (c : Fin m → O.Color) {Z : Tensor O} (f : Z ⟶ (⟨m, c⟩ : Tensor O))
    (j : Fin n) : (f ≫ inertHom h c).mul j ≍ f.mul (pre j) := by
  let e : fiber (FinPointed.ofPartial α) j ≃ PUnit :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨pre j, (h _ _).2 rfl⟩,
      fun i ↦ Subtype.ext ((h _ _).1 i.2).symm, fun _ ↦ rfl⟩
  let F : fiber (f.base ≫ FinPointed.ofPartial α) j ≃ fiber f.base (pre j) :=
    Equiv.subtypeEquivRight fun i ↦ comp_ofPartial_eq_some_iff h f.base i j
  have hF (l : Fin m) (hl : l = pre j) (x : fiber f.base l) (y : fiber f.base (pre j))
      (hxy : x.1 = y.1) : x ≍ y := by
    subst hl
    exact heq_of_eq (Subtype.ext hxy)
  have key := relabel_comp_unit_heq (I := fiber f.base) (X := fun _ i ↦ Z.color i.1) (Y := c)
    Subtype.val (pre j) (fun l : fiber (FinPointed.ofPartial α) j ↦ (h _ _).1 l.2) e f.mul
    ((inertHom h c).mul j) (unitMul_heq (fun i : fiber (FinPointed.ofPartial α) j ↦ c i.1)
      ⟨pre j, (h _ _).2 rfl⟩ (fun i ↦ Subtype.ext ((h _ _).1 i.2)) e)
    (F.symm.trans (compFiberEquiv f.base (FinPointed.ofPartial α) j))
    (fun i ↦ hF _ ((h _ _).1 (compFiberEquiv f.base (FinPointed.ofPartial α) j (F.symm i)).1.2)
      _ _ rfl)
  refine HEq.trans (heq_of_eq ?_) ((relabel_heq_congr F rfl key).trans
    (relabel_subtype_heq (funext fun i ↦ propext (comp_ofPartial_eq_some_iff h f.base i j)) F
      (fun _ ↦ rfl) (f.mul (pre j))))
  exact (O.str.relabel_trans F
    (F.symm.trans (compFiberEquiv f.base (FinPointed.ofPartial α) j)) _).symm

/-- **A sequence is the product of its members**: maps of operators to the members of a sequence
of colours, over the composites with the projections, come from a unique map to the sequence. -/
theorem existsUnique_comp_inertHom {ρ : Fin n → Fin n → Option (Fin 1)}
    (hρ : ∀ i l j, ρ i l = some j ↔ l = (fun _ : Fin 1 ↦ i) j) (c : Fin n → O.Color) {Z : Tensor O}
    (β : FinPointed.of Z.len ⟶ FinPointed.of n)
    (g : ∀ i, Z ⟶ (⟨1, c ∘ fun _ ↦ i⟩ : Tensor O))
    (hg : ∀ i, (g i).base = β ≫ FinPointed.ofPartial (ρ i)) :
    ∃! f : Z ⟶ (⟨n, c⟩ : Tensor O), f.base = β ∧ ∀ i, f ≫ inertHom (hρ i) c = g i := by
  have hP (i : Fin n) (l : Fin Z.len) :
      β.hom.toFun (some l) = some i ↔ (g i).base.hom.toFun (some l) = some 0 := by
    rw [hg i]
    exact (comp_ofPartial_eq_some_iff (hρ i) β l 0).symm
  refine ⟨Hom.mk β fun i ↦ O.str.relabel (Equiv.subtypeEquivRight (hP i)) ((g i).mul 0),
    ⟨rfl, fun i ↦ Hom.ext' (hg i).symm fun j ↦ ?_⟩, ?_⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (comp_inertHom_mul (hρ i) c _ 0).trans ?_
    exact relabel_subtype_heq (funext fun l ↦ propext (hP i l)) _ (fun _ ↦ rfl) ((g i).mul 0)
  · rintro f ⟨rfl, hf⟩
    refine Hom.ext' rfl fun i ↦ HEq.symm ?_
    refine (relabel_subtype_heq (funext fun l ↦ propext (hP i l)) _ (fun _ ↦ rfl)
      ((g i).mul 0)).trans ?_
    rw [← hf i]
    exact comp_inertHom_mul (hρ i) c f 0

end Coloured

section SimplicialOperators

variable {O : SimplicialColoredOperad.{u, v}}

/-- A simplex of maps of operators lies over a map of pointed sets if this is its map of pointed
sets. -/
theorem over_iff {X Y : Operators O} (γ : (indexFunctor O).obj X ⟶ (indexFunctor O).obj Y)
    {d : SimplexCategoryᵒᵖ} (x : atDim X d ⟶ atDim Y d) :
    CoherentNerve.Over (indexFunctor O) γ (X := X) (Y := Y) (d := d) x ↔
      x.base = FinPointed.ofPartial γ := by
  have hi (i : Fin (d.unop.len + 1)) : (indexFunctor O).map ((homEquiv' X Y).symm
      ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
        fun i ↦ x.base.hom.toFun (some i) := by
    rw [homEquiv'_symm_eq]
    rfl
  refine ⟨fun h ↦ ?_, fun h i ↦ (hi i).trans (by rw [h]; rfl)⟩
  have h₀ := (hi 0).symm.trans (h 0)
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i ↦ ?_))
  rcases i with _ | i
  · exact x.base.hom.map_point
  · exact congrFun h₀ i

variable {m n : ℕ} {α : Fin m → Option (Fin n)} {pre : Fin n → Fin m}
  (h : ∀ i j, α i = some j ↔ i = pre j)

/-- The inert map of operators of a simplicial coloured operad. -/
abbrev inertMap (c : Fin m → O.Color) : (⟨m, c⟩ : Operators O) ⟶ ⟨n, c ∘ pre⟩ :=
  inertHom (O := simplices O (op ⦋0⦌)) h c

/-- The constant simplex at an inert map. -/
theorem constSimplex_inertMap (c : Fin m → O.Color) (d : SimplexCategoryᵒᵖ) :
    CoherentNerve.constSimplex (inertMap h c) d = inertHom (O := simplices O d) h c := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  exact Hom.ext' rfl fun j ↦ heq_of_eq (map_unitMul
    (fun i : fiber (FinPointed.ofPartial α) j ↦ c i.1) ⟨pre j, (h _ _).2 rfl⟩
    (fun i ↦ Subtype.ext ((h _ _).1 i.2)) (d.unop.const ⦋0⦌ 0).op)

/-- The map of pointed sets of a composite. -/
theorem ofPartial_comp {l : ℕ} (β : Fin n → Option (Fin l)) :
    FinPointed.ofPartial (fun i ↦ (α i).bind β) =
      FinPointed.ofPartial α ≫ FinPointed.ofPartial β :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i ↦ by rcases i with _ | i <;> rfl))

/-- The inert maps of operators are strictly coCartesian. -/
theorem isStrictlyCoCartesian_inertMap (c : Fin m → O.Color) :
    CoherentNerve.IsStrictlyCoCartesian (indexFunctor O) (inertMap h c) := by
  intro Z β d x hx
  obtain ⟨y, ⟨hy₁, hy₂⟩, hy⟩ := existsUnique_inertHom_comp (O := simplices O d) h c
    (FinPointed.ofPartial β) (Z := atDim Z d) x (((over_iff _ x).1 hx).trans (ofPartial_comp β))
  have key (y : (sHom (⟨n, c ∘ pre⟩ : Operators O) Z).obj d) :
      CoherentNerve.sComp (CoherentNerve.constSimplex (inertMap h c) d) y =
        (inertHom (O := simplices O d) h c ≫ y : atDim ⟨m, c⟩ d ⟶ atDim Z d) := by
    rw [constSimplex_inertMap]
    rfl
  exact ⟨y, ⟨(over_iff β y).2 hy₁, (key y).trans hy₂⟩,
    fun y' hy' ↦ hy y' ⟨(over_iff β y').1 hy'.1, (key y').symm.trans hy'.2⟩⟩

/-- The inert maps over the projections of a sequence of colours to its members are jointly
universal. -/
theorem existsUnique_comp_inertMap {ρ : Fin n → Fin n → Option (Fin 1)}
    (hρ : ∀ i l j, ρ i l = some j ↔ l = (fun _ : Fin 1 ↦ i) j) (c : Fin n → O.Color)
    (Z : Operators O) (β : (indexFunctor O).obj Z ⟶ (indexFunctor O).obj (⟨n, c⟩ : Operators O))
    (d : SimplexCategoryᵒᵖ) (g : ∀ i, (sHom Z (⟨1, c ∘ fun _ ↦ i⟩ : Operators O)).obj d)
    (hg : ∀ i, CoherentNerve.Over (indexFunctor O)
      (β ≫ (indexFunctor O).map (inertMap (hρ i) c)) (g i)) :
    ∃! f : (sHom Z (⟨n, c⟩ : Operators O)).obj d, CoherentNerve.Over (indexFunctor O) β f ∧
      ∀ i, CoherentNerve.sComp f (CoherentNerve.constSimplex (inertMap (hρ i) c) d) = g i := by
  obtain ⟨f, ⟨hf₁, hf₂⟩, hf⟩ := existsUnique_comp_inertHom (O := simplices O d) hρ c
    (Z := atDim Z d) (FinPointed.ofPartial β) g fun i ↦
      ((over_iff _ (g i)).1 (hg i)).trans (ofPartial_comp (α := β) (ρ i))
  have key (f : (sHom Z (⟨n, c⟩ : Operators O)).obj d) (i : Fin n) :
      CoherentNerve.sComp f (CoherentNerve.constSimplex (inertMap (hρ i) c) d) =
        (f ≫ inertHom (O := simplices O d) (hρ i) c : atDim Z d ⟶ ⟨1, c ∘ fun _ ↦ i⟩) := by
    rw [constSimplex_inertMap]
    rfl
  exact ⟨f, ⟨(over_iff β f).2 hf₁, fun i ↦ (key f i).trans (hf₂ i)⟩, fun f' hf' ↦ hf f'
    ⟨(over_iff β f').1 hf'.1, fun i ↦ (key f' i).symm.trans (hf'.2 i)⟩⟩

end SimplicialOperators

end ComplementaryLemmas.InertOperators
