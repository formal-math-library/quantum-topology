import Canon.CobordismLurie.FibrewiseBounded
import Canon.CobordismLurie.FibrewiseSimplex.Sanity
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Members
import Canon.Bordism.Higher.Structured.Sanity

/-!
# Tests for the `Γ`-object of fibrewise bounded bordisms

The inclusion of the library's bordisms keeps intervals and graphs; it is injective, bijective
over a point, its image consists of the tuples bounded over the whole extended simplex, and it
misses, over the extended `1`-simplex, the framed boxes that slide along `V` with the parameter.
The simplices of the value at `⟨1⟩` are the fibrewise bounded structured families in some
`ℝ^r × ℝ^d`; each vertex of a simplex is a tuple of the library; the source and the target of a
`1`-morphism keep the first and the last interval; two disjoint families form a pair also over
the same boxes; the fold map takes unions, the Segal morphisms pick entries and the swap
exchanges them; a manifold does not occur twice, and no member runs off to infinity.  The member
over every point is a bordism of Definition 5.1, and a family is unbounded in the direction of the
extended simplex unless it is empty.  For framed bordisms the maps of pointed sets are
computed on two parallel sliding boxes, entries with a common point are excluded, and the image of
the inclusion is computed.
-/

namespace CobordismLurie.FibrewiseBoundedSanity

open CategoryTheory Opposite Bundle Simplicial HigherCat HigherBord
open FamilyExamples
open scoped ContDiff

open HigherBord.StructuredSanity (fold swap)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]
variable {r n d l m : ℕ} {k : Fin d → ℕ}
variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The inclusion keeps the intervals and the graphs of the entries. -/
theorem toFib_app (p : (((HigherBord.PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ((((PBordStrGamma.toFib F E n d).app m).app K).app L p).1.1 = p.1.1 ∧
      ((((PBordStrGamma.toFib F E n d).app m).app K).app L p).1.2 β = p.1.2 β :=
  ⟨rfl, rfl⟩

/-- The inclusion is injective. -/
theorem toFib_injective (p q : (((HigherBord.PBordStrGamma F E n d).obj m).obj K).obj L)
    (h : (((PBordStrGamma.toFib F E n d).app m).app K).app L p =
      (((PBordStrGamma.toFib F E n d).app m).app K).app L q) : p = q :=
  Subtype.ext (congrArg (fun z => z.1) h :)

/-- The image of the inclusion: the tuples whose manifolds have bounded coordinates in `ℝ^∞`
over the whole extended simplex, one bound for each entry. -/
theorem exists_toFib_eq_iff (q : (((PBordStrFibGamma F E n d).obj m).obj K).obj L) :
    (∃ p, (((PBordStrGamma.toFib F E n d).app m).app K).app L p = q) ↔
      ∀ β : Fin m, ∃ C : ℝ, ∀ y ∈ GraphInf.support F E (q.1.2 β), ∀ i, |y.1 i| ≤ C := by
  constructor
  · rintro ⟨p, rfl⟩ β
    obtain ⟨⟨r, h⟩, -⟩ := p.2
    obtain ⟨σ, -, hG⟩ := h β
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine ⟨max C 0, fun y hy i => ?_⟩
    have hy' : y ∈ GraphInf.support F E σ.graphInf := hG.symm ▸ hy
    unfold GraphInf.support at hy'
    rw [σ.image_graphInf] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    show |extendZero r x.1 i| ≤ max C 0
    unfold extendZero
    by_cases hi : i < r
    · rw [dif_pos hi, ← Real.norm_eq_abs]
      exact ((norm_le_pi_norm x.1 ⟨i, hi⟩).trans (hC _ ⟨x, hx, rfl⟩)).trans (le_max_left C 0)
    · rw [dif_neg hi, abs_zero]
      exact le_max_right C 0
  · intro hb
    obtain ⟨⟨r, h⟩, hdisj⟩ := q.2
    refine ⟨⟨q.1, ⟨r, fun β => ?_⟩, hdisj⟩, Subtype.ext rfl⟩
    obtain ⟨σ, hI, hG⟩ := h β
    obtain ⟨C, hC⟩ := hb β
    have hbdd : Bornology.IsBounded (Prod.fst '' σ.M) := by
      refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
      rintro v ⟨x, hx, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun i => ?_
      have hy : Total.toInf x ∈ GraphInf.support F E (q.1.2 β) := by
        rw [← hG]
        unfold GraphInf.support
        rw [σ.image_graphInf]
        exact ⟨x, hx, rfl⟩
      have h1 : |extendZero r x.1 i.1| ≤ C := hC _ hy i.1
      unfold extendZero at h1
      rw [dif_pos i.2] at h1
      rw [Real.norm_eq_abs]
      exact h1.trans (le_max_left C 0)
    obtain ⟨τ, hτI, hτG⟩ := (FibrewiseSimplexSanity.exists_str_iff σ).2 hbdd
    exact ⟨τ, hτI.trans hI, hτG.trans hG⟩

/-- Over a point the inclusion is a bijection: there is one member. -/
theorem bijective_toFib_zero :
    Function.Bijective
      ((((PBordStrGamma.toFib F E n d).app m).app K).app (op ⦋0⦌)) := by
  refine ⟨fun p q h => toFib_injective p q h, fun q => ?_⟩
  obtain ⟨⟨r, h⟩, hdisj⟩ := q.2
  refine ⟨⟨q.1, ⟨r, fun β => ?_⟩, hdisj⟩, Subtype.ext rfl⟩
  obtain ⟨σ, hI, hG⟩ := h β
  have hbdd : Bornology.IsBounded (Prod.fst '' σ.M) := by
    obtain ⟨τ, -, hM⟩ := FibrewiseSimplexSanity.exists_pbord_zero σ.toFibPBordSimplex
    exact hM ▸ τ.isBounded
  obtain ⟨τ, hτI, hτG⟩ := (FibrewiseSimplexSanity.exists_str_iff σ).2 hbdd
  exact ⟨τ, hτI.trans hI, hτG.trans hG⟩

/-- A fibrewise bounded structured family is a simplex of the value at `⟨1⟩`. -/
noncomputable def single (σ : FibStrSimplex F E r n d k l) :
    (((PBordStrFibGamma F E n d).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌) :=
  ⟨(σ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim β β') h⟩

/-- The simplices of the value at `⟨1⟩` are those of the fibrewise bounded structured families,
in whatever `ℝ^r`. -/
theorem exists_eq_single
    (p : (((PBordStrFibGamma F E n d).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    ∃ (r : ℕ) (σ : FibStrSimplex F E r n d k l), p = single σ := by
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := h (0 : Fin 1)
  refine ⟨r, σ, Subtype.ext (Prod.ext hI.symm (funext fun β => ?_))⟩
  rw [Fin.fin_one_eq_zero β]
  exact hG.symm

/-- The manifold under the entry of a single family is the family, inside `ℝ^∞`. -/
theorem support_single (σ : FibStrSimplex F E r n d k l) :
    GraphInf.support F E ((single σ).1.2 0) = Total.toInf '' σ.M :=
  σ.image_graphInf

/-- The value at `⟨0⟩` has one simplex for each choice of intervals. -/
theorem existsUnique_zero (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃! p : (((PBordStrFibGamma F E n d).obj (0 : ℕ)).obj K).obj L, p.1.1 = I :=
  ⟨⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, rfl,
    fun _ hq => Subtype.ext (Prod.ext hq (funext fun β => β.elim0))⟩

/-- Two disjoint families with the same intervals form a pair, whatever parts of the boxes they
lie over. -/
theorem exists_pair (σ τ : FibStrSimplex F E r n d k l) (hI : σ.I = τ.I)
    (hM : Disjoint σ.M τ.M) :
    ∃ p : (((PBordStrFibGamma F E n d).obj (2 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌),
      p.1.1 = σ.I ∧ p.1.2 0 = σ.graphInf ∧ p.1.2 1 = τ.graphInf := by
  have hdisj : Disjoint (GraphInf.support F E σ.graphInf) (GraphInf.support F E τ.graphInf) := by
    unfold GraphInf.support
    rw [σ.image_graphInf, τ.image_graphInf]
    exact (Set.disjoint_image_iff Total.toInf_injective).2 hM
  refine ⟨⟨(σ.I, ![σ.graphInf, τ.graphInf]), ⟨r, fun β => ?_⟩, ?_⟩, rfl, rfl, rfl⟩
  · fin_cases β
    · exact ⟨σ, rfl, rfl⟩
    · exact ⟨τ, hI.symm, rfl⟩
  · intro β β' h
    fin_cases β <;> fin_cases β'
    · exact absurd rfl h
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl h

/-- The vertices of a simplex are tuples of the library. -/
theorem exists_vertex (p : (((PBordStrFibGamma F E n d).obj m).obj K).obj (op ⦋l⦌))
    (j : Fin (l + 1)) :
    ∃ q : (((HigherBord.PBordStrGamma F E n d).obj m).obj K).obj (op ⦋0⦌),
      (((PBordStrGamma.toFib F E n d).app m).app K).app (op ⦋0⦌) q =
          (((PBordStrFibGamma F E n d).obj m).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p ∧
        ∀ β, q.1.2 β =
          {z | (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex j), z.1.2), z.2) ∈ p.1.2 β} := by
  obtain ⟨q, hq⟩ := bijective_toFib_zero.2
    ((((PBordStrFibGamma F E n d).obj m).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p)
  refine ⟨q, hq, fun β => ?_⟩
  have hq' : q.1.2 β = ((((PBordStrFibGamma F E n d).obj m).obj K).map
      (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p).1.2 β := by
    rw [← hq]
    rfl
  rw [hq']
  ext z
  change (((z.1.1.1, z.1.1.2.1, ExtSimplex.map _ z.1.1.2.2), z.1.2), z.2) ∈ p.1.2 β ↔ _
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rfl

/-- The source of a `1`-morphism of tuples keeps the first interval and, in every entry, the
points before its right end. -/
theorem entry_source (p : (((PBordStrFibGamma F E n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L)
    (β : Fin m) :
    (∀ s, (((((PBordStrFibGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).b 0 s =
        (p.1.1 0).b 0 s) ∧
      ((((PBordStrFibGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 β =
        {z | z ∈ p.1.2 β ∧ z.1.1.2.1 0 < (p.1.1 0).b 0 z.1.1.2.2} := by
  refine ⟨fun _ => rfl, ?_⟩
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := h β
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    exact ⟨hz, (hbox 0).2⟩
  · rintro ⟨hz, hb⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    rw [← hG] at hz
    obtain ⟨q, rfl⟩ := hz
    exact ⟨(hI ▸ σ.subset_box q.1.1 q.2.1 0).1, hb⟩

/-- The target of a `1`-morphism of tuples keeps the last interval and, in every entry, the
points beyond its left end. -/
theorem entry_target (p : (((PBordStrFibGamma F E n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L)
    (β : Fin m) :
    (∀ s, (((((PBordStrFibGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.1 0).a 0 s =
        (p.1.1 0).a 1 s) ∧
      ((((PBordStrFibGamma F E n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p).1.2 β =
        {z | z ∈ p.1.2 β ∧ (p.1.1 0).a 1 z.1.1.2.2 < z.1.1.2.1 0} := by
  refine ⟨fun _ => rfl, ?_⟩
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := h β
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    exact ⟨hz, (hbox 0).1⟩
  · rintro ⟨hz, ha⟩
    refine ⟨hz, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    rw [← hG] at hz
    obtain ⟨q, rfl⟩ := hz
    exact ⟨ha, (hI ▸ σ.subset_box q.1.1 q.2.1 0).2⟩

/-- The manifolds under the entries of a tuple are disjoint: a nonempty family is no pair with
itself. -/
theorem eq_empty_of_eq (p : (((PBordStrFibGamma F E n d).obj m).obj K).obj L) {β β' : Fin m}
    (h : β ≠ β') (he : p.1.2 β = p.1.2 β') : p.1.2 β = ∅ := by
  have hd : Disjoint (GraphInf.support F E (p.1.2 β)) (GraphInf.support F E (p.1.2 β')) :=
    p.2.2 h
  rw [← he, disjoint_self] at hd
  exact Set.image_eq_empty.1 hd

/-- The fold map takes the union of the two entries of a pair. -/
theorem map_fold (p : (((PBordStrFibGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordStrFibGamma F E n d).map fold).app K).app L p).1.1 = p.1.1 ∧
      ((((PBordStrFibGamma F E n d).map fold).app K).app L p).1.2 0 = p.1.2 0 ∪ p.1.2 1 := by
  refine ⟨rfl, ?_⟩
  ext x
  change x ∈ ⋃ β : Fin 2, ⋃ (_ : fold.hom.toFun β.succ = (0 : Fin 1).succ), p.1.2 β ↔ _
  simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two, Set.mem_union]
  exact or_congr (and_iff_right rfl) (and_iff_right rfl)

/-- The Segal morphism `γ_β` picks the entry `β`. -/
theorem map_segalMorphism (p : (((PBordStrFibGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ((((PBordStrFibGamma F E n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.2 0 =
      p.1.2 β := by
  ext x
  change x ∈ ⋃ β' : Fin m, ⋃ (_ : (if β'.succ.val = β.succ.val then (1 : Fin 2) else 0) =
    (0 : Fin 1).succ), p.1.2 β' ↔ _
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β', h, hx⟩
    by_cases hβ : β'.succ.val = β.succ.val
    · exact Fin.succ_injective _ (Fin.ext hβ) ▸ hx
    · rw [if_neg hβ] at h
      exact absurd h (by decide)
  · intro hx
    exact ⟨β, by rw [if_pos rfl]; rfl, hx⟩

/-- The swap exchanges the entries of a pair. -/
theorem map_swap (p : (((PBordStrFibGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordStrFibGamma F E n d).map swap).app K).app L p).1.2 0 = p.1.2 1 ∧
      ((((PBordStrFibGamma F E n d).map swap).app K).app L p).1.2 1 = p.1.2 0 := by
  constructor
  · ext x
    change x ∈ ⋃ β : Fin 2, ⋃ (_ : swap.hom.toFun β.succ = (0 : Fin 2).succ), p.1.2 β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
    exact ⟨fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h.2,
      fun h => Or.inr ⟨rfl, h⟩⟩
  · ext x
    change x ∈ ⋃ β : Fin 2, ⋃ (_ : swap.hom.toFun β.succ = (1 : Fin 2).succ), p.1.2 β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
    exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (by decide),
      fun h => Or.inl ⟨rfl, h⟩⟩

/-- The framed sliding boxes form a `1`-simplex of fibrewise bounded framed bordisms that is not
in the image of the inclusion: the inclusion is not surjective on `1`-simplices. -/
theorem exists_not_toFib {k : Fin d → ℕ} :
    ∃ q : (((PBordFrFibGamma d d).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋1⦌),
      ∀ p, (((PBordFrGamma.toFib d d).app (1 : ℕ)).app _).app _ p ≠ q := by
  obtain ⟨σ, -, hM, -⟩ := FibrewiseSimplexSanity.exists_framed_slide
    (fun i => IntSimplex.const (k i) 1 0 1 one_pos) 0
  refine ⟨single σ, fun p hp =>
    not_isBounded_slide (fun i => IntSimplex.const (k i) 1 0 1 one_pos) 0 ?_⟩
  rw [← hM]
  obtain ⟨C, hC⟩ := (exists_toFib_eq_iff (single σ)).1 ⟨p, hp⟩ 0
  refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun i => ?_
  have h1 : |extendZero 1 x.1 i.1| ≤ C :=
    hC (Total.toInf x) (by rw [support_single]; exact ⟨x, hx, rfl⟩) i.1
  unfold extendZero at h1
  rw [dif_pos i.2] at h1
  rw [Real.norm_eq_abs]
  exact h1.trans (le_max_left C 0)

/-- Two parallel sliding framed boxes form a pair over the same boxes. -/
theorem exists_slide_pair {k : Fin d → ℕ} :
    ∃ p : (((PBordFrFibGamma d d).obj (2 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋1⦌),
      GraphInf.support _ _ (p.1.2 0) =
          Total.toInf '' slide (fun i => IntSimplex.const (k i) 1 0 1 one_pos) 0 ∧
        GraphInf.support _ _ (p.1.2 1) =
          Total.toInf '' slide (fun i => IntSimplex.const (k i) 1 0 1 one_pos) 1 := by
  obtain ⟨σ, hσI, hσM, -⟩ := FibrewiseSimplexSanity.exists_framed_slide
    (fun i => IntSimplex.const (k i) 1 0 1 one_pos) 0
  obtain ⟨τ, hτI, hτM, -⟩ := FibrewiseSimplexSanity.exists_framed_slide
    (fun i => IntSimplex.const (k i) 1 0 1 one_pos) 1
  obtain ⟨p, -, h0, h1⟩ := exists_pair σ τ (hσI.trans hτI.symm) (by
    rw [hσM, hτM]
    exact disjoint_slide _ zero_ne_one)
  refine ⟨p, ?_, ?_⟩
  · rw [h0, ← hσM]
    exact σ.image_graphInf
  · rw [h1, ← hτM]
    exact τ.image_graphInf

/-- No simplex has a member that runs off to infinity: the curves with an unbounded member over
the midpoint of the simplex are under no fibrewise bounded structured family. -/
theorem not_exists_pole {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] :
    ¬ ∃ σ : FibStrSimplex F E 1 1 1 (fun _ => 0) 1, σ.M = pole :=
  fun ⟨σ, hM⟩ => FibrewiseSimplexSanity.not_exists_pole ⟨σ.toFibPBordSimplex, hM⟩

/-- The target of the inclusion is not the variant of 6.2.1 with no bound, already over a point:
the curve `v (1 - t) = 1` over `0 < t < 1` is closed, proper and submersed as the clauses ask, and
lies under no vertex of the target, whose vertices are those of the library. -/
theorem exists_unbounded_zero :
    ∃ M : Set (Total 1 1 0),
      (∀ x ∈ M, x.2 ∈ boxFamily fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos) ∧
      (∀ x ∈ closure M, x.2 ∈ boxFamily (fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos) →
        x ∈ M) ∧
      (∀ K : Set ((Fin 1 → ℝ) × ExtSimplex 0),
        K ⊆ boxFamily (fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos) → IsCompact K →
          IsCompact (M ∩ Prod.snd ⁻¹' K)) ∧
      (∀ x ∈ M, IsSubmersiveOnAt (1 + 0) (Total.toAmbient '' M) (simplexProj 1 1 0)
        (simplexDirection 0) x.toAmbient) ∧
      (∀ x ∈ M, IsSubmersiveOnAt (1 + 0) (Total.toAmbient '' M) (cutProj 1 1 0 0)
        (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient) ∧
      ¬ ∃ q : (((PBordStrFibGamma F E 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋0⦌)).obj
          (op ⦋0⦌), GraphInf.support F E (q.1.2 0) = Total.toInf '' M := by
  let h : (Fin 1 → ℝ) × (Fin (0 + 1) → ℝ) → ℝ := fun q => 1 - q.1 0
  let g : (Fin 1 → ℝ) × (Fin (0 + 1) → ℝ) → ℝ := fun _ => 1
  have hh : ContDiff ℝ ∞ h := contDiff_const.sub ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)
  have hg : ContDiff ℝ ∞ g := contDiff_const
  have hne : ∀ q ∈ boxFamily (fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos),
      h (q.1, q.2.1) ≠ 0 := fun q hq => (sub_pos.2 (hq 0).2).ne'
  refine ⟨levelFamily (fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos) h g, fun x hx => hx.1,
    levelFamily_isClosed hh hg, levelFamily_proper hh hg hne,
    fun x hx => levelFamily_submersion hh hg hne hx,
    fun x hx => levelFamily_cut_submersive hh hg hne 0 hx, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨p, hp⟩ := bijective_toFib_zero.2 q
  obtain ⟨C, hC⟩ := (exists_toFib_eq_iff q).1 ⟨p, hp⟩ 0
  have hD : 1 < |C| + 2 := by linarith [abs_nonneg C]
  have hmem : (((fun _ => |C| + 2), (fun _ => 1 - 1 / (|C| + 2)), ExtSimplex.vertex 0) :
      Total 1 1 0) ∈ levelFamily (fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos) h g := by
    have h1 : 1 / (|C| + 2) < 1 := (div_lt_one (by linarith)).2 hD
    have h2 : 0 < 1 / (|C| + 2) := by positivity
    refine ⟨fun _ => ⟨?_, ?_⟩, ?_⟩
    · show (0 : ℝ) < 1 - 1 / (|C| + 2)
      linarith
    · show 1 - 1 / (|C| + 2) < (1 : ℝ)
      linarith
    · show (|C| + 2) * (1 - (1 - 1 / (|C| + 2))) = 1
      rw [sub_sub_cancel]
      exact mul_div_cancel₀ 1 (by linarith)
  have h3 : |extendZero 1 (fun _ : Fin 1 => |C| + 2) 0| ≤ C := hC
    (Total.toInf (((fun _ => |C| + 2), (fun _ => 1 - 1 / (|C| + 2)), ExtSimplex.vertex 0) :
      Total 1 1 0)) (by
    rw [hq]
    exact ⟨_, hmem, rfl⟩) 0
  unfold extendZero at h3
  rw [dif_pos one_pos, abs_of_pos (by linarith)] at h3
  linarith [le_abs_self C]

/-- The included framed point is the open unit cube framed by its coordinates. -/
theorem toFib_point (n : ℕ) (z : GraphInf (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) :
    z ∈ ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app _).app _
        (HigherBord.PBordFrGamma.point n)).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ :=
  HigherBord.PBordFrGamma.mem_point_graph n z

/-- The framed inclusion keeps intervals and graphs. -/
theorem toFib_framed_app (p : (((HigherBord.PBordFrGamma n d).obj m).obj K).obj L) :
    ((((PBordFrGamma.toFib n d).app m).app K).app L p).1 = p.1 :=
  rfl

/-- Over a point the framed fibrewise bounded bordisms are the library's framed bordisms. -/
theorem bijective_toFib_framed_zero :
    Function.Bijective ((((PBordFrGamma.toFib n d).app m).app K).app (op ⦋0⦌)) :=
  bijective_toFib_zero

/-- Over each point of a framed fibrewise bounded bordism every vector of `ℝ^n` is the image of
a tangent vector. -/
theorem exists_tangent (p : (((PBordFrFibGamma n d).obj m).obj K).obj L) (β : Fin m)
    {y : TotalInf d L.unop.len}
    (hy : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 β))
    (w : EuclideanSpace ℝ (Fin n)) :
    ∃ u, ((y, u), (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ p.1.2 β := by
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := h β
  rw [← hG] at hy ⊢
  obtain ⟨z, ⟨q, rfl⟩, rfl⟩ := hy
  exact ⟨_, ⟨(q.1.1, ((σ.triv ⟨q.1.1, q.2.1⟩).symm w).1), q.2.1,
    ((σ.triv ⟨q.1.1, q.2.1⟩).symm w).2⟩, Prod.ext rfl (congrArg
      (fun v => (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))))
      ((σ.triv ⟨q.1.1, q.2.1⟩).apply_symm_apply w))⟩

/-- The member of each entry over any point `s` of the extended simplex, vertex or not, is a
bordism bounded in `V`: a `0`-simplex of the embedded bordisms with the intervals at `s`. -/
theorem exists_member_at (p : (((PBordStrFibGamma F E n d).obj m).obj K).obj L) (β : Fin m)
    (s : ExtSimplex L.unop.len) :
    ∃ (r : ℕ) (τ : PBordSimplex r n d (fun i => (K.unop i).len) 0),
      (∀ i j t, (τ.I i).a j t = (p.1.1 i).a j s ∧ (τ.I i).b j t = (p.1.1 i).b j s) ∧
        ∀ y : Total r d 0, y ∈ τ.M ↔
          ((extendZero r y.1, y.2.1, s) : TotalInf d L.unop.len) ∈
            GraphInf.support F E (p.1.2 β) := by
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := h β
  obtain ⟨τ, hτI, hτM⟩ := σ.toFibPBordSimplex.exists_member_at s
  refine ⟨r, τ, fun i j t => by rw [← hI]; exact hτI i j t, fun y => ?_⟩
  have hsupp : GraphInf.support F E σ.graphInf = Total.toInf '' σ.M := σ.image_graphInf
  rw [hτM, ← hG, hsupp]
  exact (Total.toInf_injective.mem_set_image (a := (y.1, y.2.1, s))).symm

/-- Clause (2) of Definition 9.10 asks that `M` be bounded and does not say in which directions.
It cannot be all those of `V × B(I)`, which lies over the extended simplex: over an extended
simplex of positive dimension only the empty family is bounded in them, as the members over all
points are diffeomorphic. -/
theorem support_eq_empty_of_isBounded
    (p : (((PBordStrFibGamma F E n d).obj m).obj K).obj (op ⦋l + 1⦌)) (β : Fin m)
    (h : Bornology.IsBounded
      ((fun y : TotalInf d (l + 1) => y.2.2.1) '' GraphInf.support F E (p.1.2 β))) :
    GraphInf.support F E (p.1.2 β) = ∅ := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := hr β
  have hsupp : GraphInf.support F E (p.1.2 β) = Total.toInf '' σ.M := hG ▸ σ.image_graphInf
  rw [hsupp] at h ⊢
  refine Set.image_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  let c : ℝ := |C| + 1
  let s : ExtSimplex (l + 1) := ⟨Pi.single 0 c + Pi.single 1 (1 - c), by
    simp [Finset.sum_add_distrib]⟩
  obtain ⟨Θ, -, hΘ, -⟩ := σ.exists_trivialization s
  obtain ⟨y, hy, -⟩ := hΘ ⟨x, hx, rfl⟩
  have h0 : ‖s.1 0‖ ≤ C := (norm_le_pi_norm s.1 0).trans (hC _ ⟨_, ⟨_, hy, rfl⟩, rfl⟩)
  have hs : s.1 0 = c := by simp [s]
  rw [hs, Real.norm_eq_abs] at h0
  have := le_abs_self c
  have := le_abs_self C
  linarith

/-- Entries of a framed tuple with a common point are one entry. -/
theorem framed_entry_unique (p : (((PBordFrFibGamma n d).obj m).obj K).obj L) {β β' : Fin m}
    {y : TotalInf d L.unop.len}
    (h : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 β))
    (h' : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 β')) : β = β' :=
  by_contra fun hne => Set.disjoint_left.1 (p.2.2 hne) h h'

/-- Sliding boxes over the unit intervals contain a point. -/
theorem slide_nonempty (k : Fin d → ℕ) (c : ℝ) :
    (slide (fun i => IntSimplex.const (k i) 1 0 1 one_pos) c).Nonempty := by
  refine ⟨((fun _ => 1 + c), (fun _ => 1 / 2), ExtSimplex.vertex 0),
    fun i => ?_, ?_⟩
  · show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  · simp [ExtSimplex.vertex]

/-- Overlapping members form no pair: sliding framed boxes are no pair with themselves, although
each copy alone is a bordism. -/
theorem not_exists_overlapping_pair {k : Fin d → ℕ} (c : ℝ) :
    ¬ ∃ p : (((PBordFrFibGamma d d).obj (2 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋1⦌),
      ∀ β : Fin 2, GraphInf.support (EuclideanSpace ℝ (Fin d))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) (p.1.2 β) =
          Total.toInf '' slide (fun i => IntSimplex.const (k i) 1 0 1 one_pos) c := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx⟩ := slide_nonempty k c
  have hmem : ∀ β : Fin 2, Total.toInf x ∈ GraphInf.support (EuclideanSpace ℝ (Fin d))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) (p.1.2 β) := fun β => by
    rw [hp β]
    exact ⟨x, hx, rfl⟩
  have h : (0 : Fin 2) = 1 := framed_entry_unique p (hmem 0) (hmem 1)
  exact absurd h (by decide)

/-- The maps of pointed sets computed on two parallel sliding framed boxes: the fold has both
boxes in its one entry, so more than either of them, the two Segal maps give one box each, and
the swap puts the second box first. -/
theorem exists_framed_fold_slide {k : Fin d → ℕ} :
    ∃ p : (((PBordFrFibGamma d d).obj (2 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋1⦌),
      let S := GraphInf.support (d := d) (l := 1) (EuclideanSpace ℝ (Fin d))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d)))
      let A := fun c : ℝ => Total.toInf '' slide (fun i => IntSimplex.const (k i) 1 0 1 one_pos) c
      let q := (((PBordFrFibGamma d d).map fold).app _).app _ p
      S (q.1.2 0) = A 0 ∪ A 1 ∧ S (q.1.2 0) ≠ A 0 ∧ S (q.1.2 0) ≠ A 1 ∧
        S (((((PBordFrFibGamma d d).map (SegalGamma.segalMorphism 2 0)).app _).app _ p).1.2 0) =
          A 0 ∧
        S (((((PBordFrFibGamma d d).map (SegalGamma.segalMorphism 2 1)).app _).app _ p).1.2 0) =
          A 1 ∧
        S (((((PBordFrFibGamma d d).map swap).app _).app _ p).1.2 0) = A 1 := by
  obtain ⟨p, h0, h1⟩ := exists_slide_pair (k := k)
  refine ⟨p, ?_⟩
  intro S A q
  have hq : S (q.1.2 0) = A 0 ∪ A 1 := by
    have h : S (q.1.2 0) = S (p.1.2 0 ∪ p.1.2 1) := congrArg S (map_fold p).2
    exact h.trans ((Set.image_union _ _ _).trans (congrArg₂ (· ∪ ·) h0 h1))
  have hd : Disjoint (A 0) (A 1) :=
    (Set.disjoint_image_iff Total.toInf_injective).2 (disjoint_slide _ zero_ne_one)
  have hne : ∀ c, (A c).Nonempty := fun c => (slide_nonempty k c).image _
  refine ⟨hq, fun h => ?_, fun h => ?_, (congrArg S (map_segalMorphism p 0)).trans h0,
    (congrArg S (map_segalMorphism p 1)).trans h1, (congrArg S (map_swap p).1).trans h1⟩
  · obtain ⟨y, hy⟩ := hne 1
    exact Set.disjoint_left.1 hd (h ▸ hq.symm ▸ Or.inr hy) hy
  · obtain ⟨y, hy⟩ := hne 0
    exact Set.disjoint_left.1 hd hy (h ▸ hq.symm ▸ Or.inl hy)

/-- The image of the framed inclusion is exactly the tuples each of whose entries has one bound
over the whole extended simplex. -/
theorem exists_toFib_framed_eq_iff (q : (((PBordFrFibGamma n d).obj m).obj K).obj L) :
    (∃ p, (((PBordFrGamma.toFib n d).app m).app K).app L p = q) ↔
      ∀ β : Fin m, ∃ C : ℝ, ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 β), ∀ i, |y.1 i| ≤ C :=
  exists_toFib_eq_iff q

end CobordismLurie.FibrewiseBoundedSanity
