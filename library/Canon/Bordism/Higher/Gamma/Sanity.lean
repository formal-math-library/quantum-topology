import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Tests for the `Γ`-object of embedded bordisms

The simplices of the value of `HigherBord.PBordGamma n d` at `⟨m⟩` are the `m`-tuples of
pairwise disjoint simplices of the space of bordisms with the same intervals; the value at `⟨0⟩`
is the space of tuples of intervals, with weakly contractible levels, and the value at `⟨1⟩` is
the space of bordisms.  The structure maps of the values act entry by entry: the vertices of a
simplex of tuples are the tuples of the members over the vertices, and the source and the target
of a `1`-morphism of tuples are the parts of the entries over the first and over the last
interval.
The fold map takes unions, the Segal morphisms pick an entry and the swap exchanges the entries.
Examples: two points in the gap between two intervals; the cup with a line beside it.
Non-example: a point taken twice.
-/

namespace HigherBord

namespace PBordGammaSanity

open CategoryTheory Opposite Simplicial HigherCat CartesianMonoidalCategory

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩` of Segal's category, sending both `1` and `2` to `1`. -/
def fold : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 3 => if j = 0 then (0 : Fin 2) else 1
      map_point := rfl }

/-- The swap `⟨2⟩ ⟶ ⟨2⟩` of Segal's category, exchanging `1` and `2`. -/
def swap : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := ![(0 : Fin 3), 2, 1]
      map_point := rfl }

/-! ### The simplices -/

/-- The simplices of the value at `⟨m⟩` are the `m`-tuples of simplices of the space of bordisms
with the same intervals and pairwise disjoint total spaces; in particular the entries of such a
tuple always lie in a common `ℝ^r`. -/
theorem exists_iff (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len)
    (M : Fin m → Set (TotalInf d L.unop.len)) :
    (∃ p : (((PBordGamma n d).obj m).obj K).obj L,
        PBordGamma.intervals p = I ∧ PBordGamma.total p = M) ↔
      (∀ β, ∃ q : ((PBord n d).obj K).obj L, PBord.intervals q = I ∧ PBord.total q = M β) ∧
        Pairwise (Function.onFun Disjoint M) := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨fun β => ?_, hdisj⟩
    obtain ⟨σ, hI, hM⟩ := h β
    exact ⟨⟨(_, _), r, σ, hI, hM⟩, rfl, rfl⟩
  · rintro ⟨h, hdisj⟩
    have hr : ∀ β, ∃ (r : ℕ) (σ : PBordSimplex r n d (fun i => (K.unop i).len) L.unop.len),
        σ.I = I ∧ Total.toInf '' σ.M = M β := by
      intro β
      obtain ⟨q, hqI, hqM⟩ := h β
      obtain ⟨r, σ, hI, hM⟩ := q.2
      exact ⟨r, σ, hI.trans hqI, hM.trans hqM⟩
    choose r σ hσI hσM using hr
    have hτ : ∀ β, ∃ τ : PBordSimplex (Finset.univ.sup r) n d (fun i => (K.unop i).len)
        L.unop.len, τ.I = I ∧ Total.toInf '' τ.M = M β := by
      intro β
      obtain ⟨τ, hτI, hτM⟩ := (σ β).exists_toInf_image_eq (Finset.le_sup (Finset.mem_univ β))
      exact ⟨τ, hτI.trans (hσI β), hτM.trans (hσM β)⟩
    exact ⟨⟨(I, M), ⟨_, hτ⟩, hdisj⟩, rfl, rfl⟩

/-- A tuple is determined by its intervals and the total spaces of its entries. -/
theorem eq_of_total_eq (p q : (((PBordGamma n d).obj m).obj K).obj L)
    (hI : PBordGamma.intervals p = PBordGamma.intervals q)
    (hM : PBordGamma.total p = PBordGamma.total q) : p = q :=
  PBordGamma.ext hI hM

/-- The entries of a tuple are pairwise disjoint. -/
theorem disjoint_total (p : (((PBordGamma n d).obj m).obj K).obj L) {β β' : Fin m}
    (h : β ≠ β') : Disjoint (PBordGamma.total p β) (PBordGamma.total p β') :=
  p.2.2 h

/-- The value at `⟨0⟩` consists of the empty tuples: it has exactly one simplex for each choice
of intervals. -/
theorem existsUnique_zero (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃! p : (((PBordGamma n d).obj (0 : ℕ)).obj K).obj L, PBordGamma.intervals p = I :=
  ⟨⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, rfl,
    fun _ hq => PBordGamma.ext hq (funext fun β => β.elim0)⟩

/-- The value at `⟨1⟩` is the space of bordisms: a `1`-tuple is its only entry. -/
theorem exists_iso_one (n d : ℕ) :
    ∃ φ : (PBordGamma n d).obj (1 : ℕ) ≅ PBord n d,
      ∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordGamma n d).obj (1 : ℕ)).obj K).obj L),
        PBord.intervals ((φ.hom.app K).app L p) = PBordGamma.intervals p ∧
          PBord.total ((φ.hom.app K).app L p) = PBordGamma.total p 0 := by
  refine ⟨NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => Equiv.toIso
        { toFun := fun p => ⟨(p.1.1, p.1.2 0), by
            obtain ⟨⟨r, h⟩, -⟩ := p.2
            obtain ⟨σ, hI, hM⟩ := h 0
            exact ⟨r, σ, hI, hM⟩⟩
          invFun := fun q => ⟨(q.1.1, fun _ => q.1.2), by
            obtain ⟨r, σ, hI, hM⟩ := q.2
            exact ⟨⟨r, fun _ => ⟨σ, hI, hM⟩⟩, fun β β' h => absurd (Subsingleton.elim β β') h⟩⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun β => by
            rw [Subsingleton.elim β 0]))
          right_inv := fun q => rfl })
      (fun f => by
        ext p : 3
        rfl))
    (fun g => by
      ext L p : 4
      rfl), fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The value at `⟨0⟩` is the space of tuples of intervals: the empty tuple carries its
intervals only. -/
theorem exists_iso_zero (n d : ℕ) :
    ∃ φ : (PBordGamma n d).obj (0 : ℕ) ≅ IntN d,
      ∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordGamma n d).obj (0 : ℕ)).obj K).obj L),
        (φ.hom.app K).app L p = PBordGamma.intervals p := by
  refine ⟨NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => Equiv.toIso
        { toFun := fun p => p.1.1
          invFun := fun I => ⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun β => β.elim0))
          right_inv := fun I => rfl })
      (fun f => by
        ext p : 3
        rfl))
    (fun g => by
      ext L p : 4
      rfl), fun _ _ _ => rfl⟩

/-- Every level of the value at `⟨0⟩` is weakly contractible. -/
theorem isWeakEquivalence_toUnit_zero (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((PBordGamma n d).obj (0 : ℕ)).obj K)) := by
  obtain ⟨φ, -⟩ := exists_iso_zero n d
  have h : toUnit (((PBordGamma n d).obj (0 : ℕ)).obj K) =
      φ.hom.app K ≫ toUnit ((IntN d).obj K) := toUnit_unique _ _
  rw [h]
  exact (isWeakEquivalence_of_isIso (φ.hom.app K)).comp (IntN.isWeakEquivalence_toUnit d K)

/-- The structure maps of each value act entry by entry as those of the space of bordisms: a
simplicial structure map selects the intervals named by the map and keeps the part of every
entry over the box that the selected intervals span. -/
theorem obj_map_app {K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    (∀ i, PBordGamma.intervals ((((PBordGamma n d).obj m).map g).app L p) i =
        (PBordGamma.intervals p i).reindex (g.unop i).toOrderHom) ∧
      ∀ β, PBordGamma.total ((((PBordGamma n d).obj m).map g).app L p) β =
        {x | x ∈ PBordGamma.total p β ∧
          x.2 ∈ boxFamily (PBordGamma.intervals ((((PBordGamma n d).obj m).map g).app L p))} :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- A spatial structure map of a value pulls every entry back: the member of the new entry over
a point `s` of the extended simplex is the member of the old entry over the image of `s`, with
the intervals there. -/
theorem obj_obj_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    (∀ i, PBordGamma.intervals ((((PBordGamma n d).obj m).obj K).map f p) i =
        (PBordGamma.intervals p i).spatial f.unop.toOrderHom) ∧
      ∀ β, PBordGamma.total ((((PBordGamma n d).obj m).obj K).map f p) β =
        {x | (x.1, x.2.1, ExtSimplex.map f.unop.toOrderHom x.2.2) ∈ PBordGamma.total p β} :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The `j`-th vertex of an `l`-simplex of tuples is the tuple of the members of its entries
over the `j`-th vertex of the extended simplex. -/
theorem map_const {l : ℕ} (p : (((PBordGamma n d).obj m).obj K).obj (op ⦋l⦌)) (j : Fin (l + 1))
    (β : Fin m) :
    PBordGamma.total ((((PBordGamma n d).obj m).obj K).map
        (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op p) β =
      {y | (y.1, y.2.1, ExtSimplex.vertex j) ∈ PBordGamma.total p β} := by
  ext y
  change (y.1, y.2.1, ExtSimplex.map _ y.2.2) ∈ PBordGamma.total p β ↔ _
  rw [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rfl

/-- The source of a `1`-morphism of tuples in one box direction, its face named by `δ 1`,
consists of the parts of the entries before the right end of the first interval. -/
theorem total_source (p : (((PBordGamma n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L) (β : Fin m) :
    PBordGamma.total ((((PBordGamma n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p) β =
      {x | x ∈ PBordGamma.total p β ∧ x.2.1 0 < (PBordGamma.intervals p 0).b 0 x.2.2} := by
  ext x
  constructor
  · rintro ⟨hx, hbox⟩
    exact ⟨hx, (hbox 0).2⟩
  · rintro ⟨hx, hb⟩
    refine ⟨hx, fun i => ?_⟩
    obtain ⟨r, hr⟩ := p.2.1
    obtain ⟨σ, hI, hM⟩ := hr β
    have hx' : x ∈ Total.toInf '' σ.M := hM ▸ hx
    obtain ⟨y, hy, rfl⟩ := hx'
    rw [Fin.fin_one_eq_zero i]
    exact ⟨hI ▸ (σ.subset_box y hy 0).1, hb⟩

/-- The target of a `1`-morphism of tuples in one box direction, its face named by `δ 0`,
consists of the parts of the entries beyond the left end of the last interval. -/
theorem total_target (p : (((PBordGamma n 1).obj m).obj (op fun _ => ⦋1⦌)).obj L) (β : Fin m) :
    PBordGamma.total ((((PBordGamma n 1).obj m).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app L p) β =
      {x | x ∈ PBordGamma.total p β ∧ (PBordGamma.intervals p 0).a 1 x.2.2 < x.2.1 0} := by
  ext x
  constructor
  · rintro ⟨hx, hbox⟩
    exact ⟨hx, (hbox 0).1⟩
  · rintro ⟨hx, ha⟩
    refine ⟨hx, fun i => ?_⟩
    obtain ⟨r, hr⟩ := p.2.1
    obtain ⟨σ, hI, hM⟩ := hr β
    have hx' : x ∈ Total.toInf '' σ.M := hM ▸ hx
    obtain ⟨y, hy, rfl⟩ := hx'
    rw [Fin.fin_one_eq_zero i]
    exact ⟨ha, hI ▸ (σ.subset_box y hy 0).2⟩

/-! ### The maps -/

/-- Every map of pointed sets keeps the intervals. -/
theorem intervals_map {m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    PBordGamma.intervals ((((PBordGamma n d).map f).app K).app L p) = PBordGamma.intervals p :=
  rfl

/-- The fold map takes the union of the two entries of a pair and keeps the intervals: it is
the disjoint union of bordisms. -/
theorem map_fold (p : (((PBordGamma n d).obj (2 : ℕ)).obj K).obj L) :
    PBordGamma.intervals ((((PBordGamma n d).map fold).app K).app L p) =
        PBordGamma.intervals p ∧
      PBordGamma.total ((((PBordGamma n d).map fold).app K).app L p) 0 =
        PBordGamma.total p 0 ∪ PBordGamma.total p 1 := by
  refine ⟨rfl, ?_⟩
  ext x
  change x ∈ ⋃ β : Fin 2, ⋃ (_ : fold.hom.toFun β.succ = (0 : Fin 1).succ), p.1.2 β ↔ _
  simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two, Set.mem_union]
  exact or_congr (and_iff_right rfl) (and_iff_right rfl)

/-- The Segal morphism `γ_β` picks the entry `β` of a tuple. -/
theorem map_segalMorphism (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) :
    PBordGamma.total ((((PBordGamma n d).map (SegalGamma.segalMorphism m β)).app K).app L p) 0 =
      PBordGamma.total p β := by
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

/-- The Segal map `∏ γ_β`, from the value at `⟨m + 1⟩` to the `(m + 1)`-st power of the value at
`⟨1⟩`, is injective on simplices: it is a level-wise inclusion. -/
theorem injective_map_segalMorphism :
    Function.Injective fun (p : (((PBordGamma n d).obj (m + 1 : ℕ)).obj K).obj L)
        (β : Fin (m + 1)) =>
      (((PBordGamma n d).map (SegalGamma.segalMorphism (m + 1) β)).app K).app L p := by
  intro p q h
  refine PBordGamma.ext ?_ (funext fun β => ?_)
  · exact congrArg (fun x : (((PBordGamma n d).obj (1 : ℕ)).obj K).obj L =>
      PBordGamma.intervals x) (congrFun h 0)
  · have hβ := congrArg (fun x => PBordGamma.total x 0) (congrFun h β)
    simp only [map_segalMorphism] at hβ
    exact hβ

/-- The swap exchanges the two entries of a pair. -/
theorem map_swap (p : (((PBordGamma n d).obj (2 : ℕ)).obj K).obj L) :
    PBordGamma.total ((((PBordGamma n d).map swap).app K).app L p) 0 = PBordGamma.total p 1 ∧
      PBordGamma.total ((((PBordGamma n d).map swap).app K).app L p) 1 =
        PBordGamma.total p 0 := by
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

/-! ### Examples -/

/-- Two points in the gap between the intervals `[0, 1/4] ≤ [3/4, 1]`, at the levels `3/8` and
`5/8`, form a pair of disjoint `0`-dimensional bordisms, and the fold map sends the pair to the
bordism that consists of the two points. -/
theorem exists_two_points :
    ∃ p : (((PBordGamma 0 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      PBordGamma.total p 0 = {x | x.1 = 0 ∧ x.2.1 0 = 3 / 8} ∧
      PBordGamma.total p 1 = {x | x.1 = 0 ∧ x.2.1 0 = 5 / 8} ∧
      PBordGamma.total ((((PBordGamma 0 1).map fold).app _).app _ p) 0 =
        {x | x.1 = 0 ∧ (x.2.1 0 = 3 / 8 ∨ x.2.1 0 = 5 / 8)} := by
  obtain ⟨σ₀, hI₀, hM₀⟩ := PBordSimplex.exists_gapPoint (3 / 8) (by norm_num) (by norm_num)
  obtain ⟨σ₁, hI₁, hM₁⟩ := PBordSimplex.exists_gapPoint (5 / 8) (by norm_num) (by norm_num)
  have h₀ : Total.toInf '' σ₀.M = {x : TotalInf 1 0 | x.1 = 0 ∧ x.2.1 0 = 3 / 8} := by
    rw [Total.toInf_image_zero, hM₀]
    rfl
  have h₁ : Total.toInf '' σ₁.M = {x : TotalInf 1 0 | x.1 = 0 ∧ x.2.1 0 = 5 / 8} := by
    rw [Total.toInf_image_zero, hM₁]
    rfl
  have h01 : Disjoint {x : TotalInf 1 0 | x.1 = 0 ∧ x.2.1 0 = 3 / 8}
      {x : TotalInf 1 0 | x.1 = 0 ∧ x.2.1 0 = 5 / 8} :=
    Set.disjoint_left.2 fun x hx hx' => by
      have h := hx.2.symm.trans hx'.2
      norm_num at h
  have hex : ∀ β : Fin 2, ∃ σ : PBordSimplex 0 0 1 (fun _ => 1) 0,
      σ.I = (fun _ => cupIntervals) ∧ Total.toInf '' σ.M =
        (![{x | x.1 = 0 ∧ x.2.1 0 = 3 / 8}, {x | x.1 = 0 ∧ x.2.1 0 = 5 / 8}] :
          Fin 2 → Set (TotalInf 1 0)) β := by
    intro β
    fin_cases β
    · exact ⟨σ₀, hI₀, h₀⟩
    · exact ⟨σ₁, hI₁, h₁⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      (![{x | x.1 = 0 ∧ x.2.1 0 = 3 / 8}, {x | x.1 = 0 ∧ x.2.1 0 = 5 / 8}] :
        Fin 2 → Set (TotalInf 1 0))) := by
    intro β β' h
    fin_cases β <;> fin_cases β'
    · exact absurd rfl h
    · exact h01
    · exact h01.symm
    · exact absurd rfl h
  refine ⟨⟨(fun _ => cupIntervals, ![{x | x.1 = 0 ∧ x.2.1 0 = 3 / 8},
      {x | x.1 = 0 ∧ x.2.1 0 = 5 / 8}]), ⟨0, hex⟩, hdisj⟩, rfl, rfl, (map_fold _).2.trans ?_⟩
  ext x
  exact ⟨fun h => h.elim (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, Or.inr h.2⟩,
    fun h => h.2.elim (fun h' => Or.inl ⟨h.1, h'⟩) fun h' => Or.inr ⟨h.1, h'⟩⟩

/-- The cup and a vertical line beside it, in the plane spanned by the first coordinate of
`ℝ^∞` and the box direction, form a pair of disjoint `1`-dimensional bordisms. -/
theorem exists_cup_pair :
    ∃ p : (((PBordGamma 1 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      PBordGamma.total p 0 =
        {x | (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} ∧
      PBordGamma.total p 1 =
        {x | (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} := by
  have himg : ∀ M : Set (Total 1 1 0), Total.toInf '' M =
      {x : TotalInf 1 0 | ((fun _ => x.1 0, x.2) : Total 1 1 0) ∈ M ∧ ∀ i ≥ 1, x.1 i = 0} := by
    intro M
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ((fun _ => y.toInf.1 0, y.toInf.2) : Total 1 1 0) = y :=
        Prod.ext (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl) rfl
      exact ⟨hy'.symm ▸ hy, fun i hi => dif_neg (not_lt.2 hi)⟩
    · rintro ⟨h1, h3⟩
      refine ⟨(fun _ => x.1 0, x.2), h1, Prod.ext (funext fun i => ?_) rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rfl
      · exact (dif_neg (not_lt.2 hi)).trans (h3 i hi).symm
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_vline 1
  have h₀ : Total.toInf '' PBordSimplex.cup.M = {x : TotalInf 1 0 |
      (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} := himg _
  have h₁ : Total.toInf '' σ.M = {x : TotalInf 1 0 |
      (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} := by
    rw [himg, hM]
    rfl
  have h01 : Disjoint {x : TotalInf 1 0 |
      (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0}
      {x : TotalInf 1 0 | (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} :=
    Set.disjoint_left.2 fun x hx hx' => by
      have h1 := hx.1.1
      have h2 := hx.1.2
      rw [hx'.1.1] at h1
      linarith
  have hex : ∀ β : Fin 2, ∃ τ : PBordSimplex 1 1 1 (fun _ => 1) 0,
      τ.I = (fun _ => cupIntervals) ∧ Total.toInf '' τ.M =
        (![{x | (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0},
          {x | (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0}] :
          Fin 2 → Set (TotalInf 1 0)) β := by
    intro β
    fin_cases β
    · exact ⟨PBordSimplex.cup, rfl, h₀⟩
    · exact ⟨σ, hI, h₁⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      (![{x | (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0},
        {x | (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0}] :
        Fin 2 → Set (TotalInf 1 0))) := by
    intro β β' h
    fin_cases β <;> fin_cases β'
    · exact absurd rfl h
    · exact h01
    · exact h01.symm
    · exact absurd rfl h
  exact ⟨⟨(fun _ => cupIntervals, _), ⟨1, hex⟩, hdisj⟩, rfl, rfl⟩

/-- The `1`-tuple that consists of the point at the origin of `ℝ^∞` is a simplex of the value
at `⟨1⟩` of the `Γ`-object of `n`-dimensional bordisms with no box directions exactly when
`n = 0`. -/
theorem exists_point_iff (n : ℕ) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    (∃ p : (((PBordGamma n 0).obj (1 : ℕ)).obj K).obj (op ⦋0⦌),
      PBordGamma.total p 0 = {x | x.1 = 0}) ↔ n = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨⟨r, h⟩, -⟩ := p.2
    obtain ⟨σ, -, hM⟩ := h 0
    replace hM : Total.toInf '' σ.M = {x | x.1 = 0} := hM.trans hp
    have hS : ({x : TotalInf 0 0 | x.1 = 0}).Subsingleton :=
      fun x hx y hy => Prod.ext (hx.trans hy.symm) (Subsingleton.elim _ _)
    have h1 : σ.M.Subsingleton := Total.toInf_injective.subsingleton_image_iff.1 (hM ▸ hS)
    have hne : (Total.toInf '' σ.M).Nonempty :=
      hM ▸ (⟨(0, 0, ExtSimplex.vertex 0), rfl⟩ : ({x : TotalInf 0 0 | x.1 = 0}).Nonempty)
    obtain ⟨x, hx⟩ := hne.of_image
    have h2 := (σ.submersion x hx).eq_zero_of_subsingleton (h1.image _) ⟨x, hx, rfl⟩
    exact Nat.eq_zero_of_add_eq_zero_right h2
  · rintro rfl
    refine ⟨⟨(fun i => i.elim0, fun _ => Total.toInf '' (PBordSimplex.box fun i => i.elim0).M),
      ⟨0, fun _ => ⟨PBordSimplex.box _, rfl, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim β β') h⟩, ?_⟩
    change Total.toInf '' _ = _
    rw [Total.toInf_image_zero]
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩

/-! ### Non-examples -/

/-- A point taken twice is not a pair: the entries of a tuple are disjoint. -/
theorem not_exists_point_twice (n : ℕ) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ¬ ∃ p : (((PBordGamma n 0).obj (2 : ℕ)).obj K).obj (op ⦋0⦌),
      PBordGamma.total p 0 = {x | x.1 = 0} ∧ PBordGamma.total p 1 = {x | x.1 = 0} := by
  rintro ⟨p, h0, h1⟩
  have hd := disjoint_total p (show (0 : Fin 2) ≠ 1 by decide)
  rw [h0, h1] at hd
  exact Set.disjoint_left.1 hd
    (show ((0, 0, ExtSimplex.vertex 0) : TotalInf 0 0) ∈ {x : TotalInf 0 0 | x.1 = 0} from rfl)
    rfl

end PBordGammaSanity

end HigherBord
