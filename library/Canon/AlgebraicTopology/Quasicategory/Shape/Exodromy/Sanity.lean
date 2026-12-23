import Canon.AlgebraicTopology.Quasicategory.Shape.Exodromy
import Canon.AlgebraicTopology.Quasicategory.SimplicialTools

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  TopologicalSpace Opposite Enriched.FunctorCategory Topology
open Topology.WithUpperSet (toUpperSet ofUpperSet)

namespace ShapeExodromy.Sanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{w} := (Functor.const _).obj PEmpty

/-- A vertex of a simplicial set from any simplex. -/
def vertexOf {A : SSet.{w}} {n : SimplexCategoryᵒᵖ} (a : A.obj n) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a

/-- The map out of a simplicial set with no vertex. -/
def fromIsEmpty {A : SSet.{w}} (hA : IsEmpty (A _⦋0⦌)) (B : SSet.{w}) : A ⟶ B where
  app _ := ↾fun x => (hA.false (vertexOf x)).elim
  naturality _ _ _ := by ext x; exact (hA.false (vertexOf x)).elim

/-- The map out of the empty simplicial set. -/
def fromEmpty (A : SSet.{w}) : emptySSet.{w} ⟶ A :=
  fromIsEmpty ⟨fun x => PEmpty.elim x⟩ A

/-- The map into a simplicial set with subsingleton simplices, given on vertices. -/
def toSubsingleton {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n)) (v : A _⦋0⦌ → B _⦋0⦌) :
    A ⟶ B where
  app n := ↾fun a => B.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (v (vertexOf a))
  naturality _ _ _ := by ext; exact (hB _).elim _ _

/-- Maps into a simplicial set with subsingleton simplices agree. -/
theorem hom_ext_of_subsingleton {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n))
    (f g : A ⟶ B) : f = g := by
  ext n a; exact (hB n).elim _ _

/-- A simplicial set with subsingleton simplices is a Kan complex. -/
theorem kanComplex_of_subsingleton {A : SSet.{w}} (hA : ∀ n, Subsingleton (A.obj n)) :
    KanComplex A :=
  KanComplex.iff.2 fun _ i f _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm
      ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0)),
    fun _ _ => hom_ext_of_subsingleton hA _ _⟩

instance kanComplex_emptySSet : KanComplex emptySSet.{w} :=
  kanComplex_of_subsingleton fun _ => inferInstanceAs (Subsingleton PEmpty)

/-- `Δ[0]` has one simplex in each degree. -/
theorem subsingleton_stdSimplex_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{w}).obj n) := by
  induction n using Opposite.rec with | op n =>
  exact ⟨fun _ _ => yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

instance kanComplex_stdSimplex_zero : KanComplex (Δ[0] : SSet.{w}) :=
  kanComplex_of_subsingleton subsingleton_stdSimplex_zero

/-- `𝟙_ SSet` has one simplex in each degree. -/
theorem subsingleton_unit (n : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{w}).obj n) := by
  induction n using Opposite.rec with | op n =>
  exact ⟨fun _ _ => yonedaEquiv.symm.injective (toUnit_unique _ _)⟩

/-- The vertex of `𝟙_ SSet`. -/
noncomputable def pt : (𝟙_ SSet.{w}) _⦋0⦌ := yonedaEquiv (toUnit Δ[0])

/-- `Map(A, B)` has one simplex in each degree at most if `B` does. -/
theorem subsingleton_eHom {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n)) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) A B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact (hB _).elim _ _⟩

/-- `Map(A, B)` has one simplex in each degree at most if `A` has no vertex. -/
theorem subsingleton_eHom_of_isEmpty {A B : SSet.{w}} (hA : IsEmpty (A _⦋0⦌)) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) A B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact hA.elim (vertexOf a)⟩

/-- Precomposition preserves the homotopy relation. -/
theorem eqvGen_precomp {A B K : SSet.{w}} (f : A ⟶ B) {a b : B ⟶ K}
    (h : Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (f ≫ a) (f ≫ b) := by
  induction h with
  | rel a b r =>
    obtain ⟨H⟩ := r
    exact Relation.EqvGen.rel _ _ ⟨RelativeMorphism.Homotopy.precomp H
      (RelativeMorphism.botEquiv.symm f) (Subcomplex.isInitialBot.hom_ext _ _)⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Weak equivalences compose. -/
theorem isWeakEquivalence_comp {A B C : SSet.{w}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ≫ g) := by
  intro K _
  refine ⟨fun a => ?_, fun h h' hh => ?_⟩
  · obtain ⟨b, hb⟩ := (hf K).1 a
    obtain ⟨c, hc⟩ := (hg K).1 b
    exact ⟨c, by simpa only [Category.assoc] using
      Relation.EqvGen.trans _ _ _ (eqvGen_precomp f hc) hb⟩
  · exact (hg K).2 h h' ((hf K).2 _ _ (by simpa only [Category.assoc] using hh))

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {A B : SSet.{w}} (f : A ⟶ B) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]; exact Relation.EqvGen.refl g
  · simpa only [IsIso.inv_hom_id_assoc] using eqvGen_precomp (inv f) hh

/-- A weak equivalence onto a simplicial set with a vertex has a source with a vertex. -/
theorem nonempty_of_isWeakEquivalence {A B : SSet.{w}} (f : A ⟶ B) (h : IsWeakEquivalence f)
    (b : B _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  by_contra hA
  have hA' : IsEmpty (A _⦋0⦌) := not_nonempty_iff.1 hA
  let g : A ⟶ emptySSet :=
    { app n := ↾fun x ↦ (hA'.false (vertexOf x)).elim
      naturality m _ _ := by ext x; exact (hA'.false (vertexOf x)).elim }
  obtain ⟨k, -⟩ := (h emptySSet).1 g
  exact PEmpty.elim (k.app _ b)

/-- A map between simplicial sets with subsingleton simplices is a weak equivalence if a
vertex of the target forces one of the source. -/
theorem isWeakEquivalence_of_subsingleton {A B : SSet.{w}} (f : A ⟶ B)
    (hA : ∀ n, Subsingleton (A.obj n)) (hB : ∀ n, Subsingleton (B.obj n))
    (h : Nonempty (B _⦋0⦌) → Nonempty (A _⦋0⦌)) : IsWeakEquivalence f := by
  have : IsIso f := ⟨⟨toSubsingleton hA fun b => Classical.choice (h ⟨b⟩),
    hom_ext_of_subsingleton hA _ _, hom_ext_of_subsingleton hB _ _⟩⟩
  exact isWeakEquivalence_of_isIso f

/-- A map to a point is a weak equivalence if some map from its source to a point is. -/
theorem isWeakEquivalence_of_point {A T T' : SSet.{w}} {f : A ⟶ T} (hf : IsWeakEquivalence f)
    (g : A ⟶ T') (hT : ∀ n, Subsingleton (T.obj n)) (hT' : ∀ n, Subsingleton (T'.obj n))
    (t : T _⦋0⦌) (t' : T' _⦋0⦌) : IsWeakEquivalence g := by
  have e : IsWeakEquivalence (stdSimplex.isTerminalObj₀.from T ≫ yonedaEquiv.symm t') :=
    isWeakEquivalence_of_subsingleton _ hT hT' fun _ => ⟨t⟩
  rw [hom_ext_of_subsingleton hT' g (f ≫ _)]
  exact isWeakEquivalence_comp hf e

section Sheaves

variable {X : TopCat.{u}}

/-- `Map(A, G)` has subsingleton simplices if every `Map(A(V), G(V))` does. -/
theorem subsingleton_enrichedHom (A G : X.Presheaf SSet.{u})
    (h : ∀ V n, Subsingleton ((EnrichedCategory.Hom (V := SSet.{u}) (A.obj V) (G.obj V)).obj n))
    (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((enrichedHom SSet.{u} A G).obj n) := by
  induction n using Opposite.rec with | op n =>
  refine ⟨fun a b => yonedaEquiv.symm.injective (end_.hom_ext fun j => ?_)⟩
  exact hom_ext_of_subsingleton (h j) _ _

/-- A vertex of `Map(A, G)` from a natural transformation. -/
noncomputable def vertexOfHom {A G : X.Presheaf SSet.{u}} (τ : A ⟶ G) :
    (enrichedHom SSet.{u} A G) _⦋0⦌ :=
  unitHomEquiv _ (homEquiv SSet.{u} τ)

/-- A natural transformation from a vertex of `Map(A, G)`. -/
noncomputable def homOfVertex {A G : X.Presheaf SSet.{u}} (v : (enrichedHom SSet.{u} A G) _⦋0⦌) :
    A ⟶ G :=
  (homEquiv SSet.{u}).symm ((unitHomEquiv _).symm v)

/-- `W_∅` has no simplices, so `Map(W_∅, G)` is a point. -/
theorem isEmpty_sieveWeight_empty (V : (Opens X)ᵒᵖ) :
    IsEmpty (((TopCat.Presheaf.sieveWeight X ∅).obj V) _⦋0⦌) :=
  ⟨fun x => (Set.mem_empty_iff_false _).1 (nerveEquiv x).2.1⟩

/-- The map `W_∅ ⟶ G`. -/
noncomputable def fromEmptyWeight (G : X.Presheaf SSet.{u}) :
    TopCat.Presheaf.sieveWeight X ∅ ⟶ G where
  app V := fromIsEmpty (isEmpty_sieveWeight_empty V) _
  naturality V _ _ := by ext n x; exact ((isEmpty_sieveWeight_empty V).false (vertexOf x)).elim

/-- `Map(const K, G) ≅ Map(K, G(⊤))`, since `op ⊤` is initial in `(Opens X)ᵒᵖ`: the inverse
restricts along `V ≤ ⊤`. -/
noncomputable def constHomIso (K : SSet.{u}) (G : X.Presheaf SSet.{u}) :
    enrichedHom SSet.{u} ((Functor.const _).obj K : X.Presheaf SSet.{u}) G ≅
      EnrichedCategory.Hom (V := SSet.{u}) K (G.obj (op ⊤)) where
  hom := enrichedHomπ SSet.{u} _ G (op ⊤)
  inv := end_.lift (fun V => eHomWhiskerLeft SSet.{u} K (G.map (homOfLE le_top).op))
    fun i j f => by
      change eHomWhiskerLeft SSet.{u} K _ ≫ eHomWhiskerLeft SSet.{u} K (G.map f) =
        eHomWhiskerLeft SSet.{u} K _ ≫ eHomWhiskerRight SSet.{u} (𝟙 K) (G.obj j)
      rw [eHomWhiskerRight_id, Category.comp_id, ← eHomWhiskerLeft_comp, ← G.map_comp]
      rfl
  hom_inv_id := end_.hom_ext fun j => by
    rw [Category.assoc, Category.id_comp]
    erw [end_.lift_π]
    have := enrichedHom_condition SSet.{u} ((Functor.const _).obj K : X.Presheaf SSet.{u}) G
      (homOfLE (le_top : j.unop ≤ ⊤)).op
    dsimp at this
    rw [eHomWhiskerRight_id, Category.comp_id] at this
    exact this
  inv_hom_id := by
    erw [end_.lift_π]
    rw [show (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op = 𝟙 _ from rfl, G.map_id,
      eHomWhiskerLeft_id]

variable (X) in
/-- The terminal presheaf, constant at the point `Δ[0]`. -/
noncomputable abbrev terminalSheaf : X.Presheaf SSet.{u} := (Functor.const _).obj Δ[0]

/-- The terminal presheaf is a sheaf (every `Map(W, Δ[0])` is a point). -/
theorem isHomotopySheaf_terminalSheaf :
    TopCat.Presheaf.IsHomotopySheaf (terminalSheaf X) := by
  refine ⟨fun _ => kanComplex_stdSimplex_zero, fun U R hR _ _ => ?_⟩
  refine isWeakEquivalence_of_subsingleton _
    (subsingleton_enrichedHom _ _ fun _ => subsingleton_eHom subsingleton_stdSimplex_zero)
    (subsingleton_enrichedHom _ _ fun _ => subsingleton_eHom subsingleton_stdSimplex_zero)
    fun _ => ⟨vertexOfHom
      { app _ := stdSimplex.isTerminalObj₀.from _
        naturality _ _ _ := hom_ext_of_subsingleton subsingleton_stdSimplex_zero _ _ }⟩

variable (X) in
/-- The constant sheaf `π^* Δ⁰` at the point on a space `X`: the terminal presheaf, with unit the
identity; `Map(π^* Δ⁰, G) ≅ Map(Δ⁰, Γ(X, G))` for every presheaf `G`. -/
noncomputable def pointConstantSheaf : TopCat.Presheaf.ConstantSheaf X (Δ[0] : SSet.{u}) where
  sheaf := terminalSheaf X
  isHomotopySheaf := isHomotopySheaf_terminalSheaf
  unit := 𝟙 _
  isUniversal G _ := by
    have e : enrichedHomπ SSet.{u} (terminalSheaf X) G (op ⊤) ≫
        eHomWhiskerRight SSet.{u} (𝟙 _) (G.obj (op ⊤)) = (constHomIso _ G).hom := by
      rw [eHomWhiskerRight_id]; exact Category.comp_id _
    exact e ▸ isWeakEquivalence_of_isIso (constHomIso _ G).hom

/-- The empty presheaf `U ↦ ∅` (not a sheaf: it is empty on `⊥`). -/
noncomputable abbrev emptyPresheaf (X : TopCat.{u}) : X.Presheaf SSet.{u} :=
  (Functor.const _).obj emptySSet

/-- A sheaf has a vertex over `⊥` (descent along the empty sieve). -/
theorem vertex_bot_of_sheaf {X : TopCat.{u}} {A : X.Presheaf SSet.{u}}
    (hA : TopCat.Presheaf.IsHomotopySheaf A) : Nonempty ((A.obj (op ⊥)) _⦋0⦌) := by
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _
    (hA.2 ⊥ ∅ (Set.empty_subset _) isLowerSet_empty (by simp)) (vertexOfHom (fromEmptyWeight A))
  exact ⟨((homOfVertex v).app (op ⊥)).app _
    (nerveEquiv.symm ⟨⊥, Set.mem_Iic.2 le_rfl, le_rfl⟩)⟩

/-- The empty presheaf is not a sheaf. -/
theorem not_isHomotopySheaf_emptyPresheaf {X : TopCat.{u}} :
    ¬ TopCat.Presheaf.IsHomotopySheaf (emptyPresheaf X) := fun h =>
  (vertex_bot_of_sheaf h).elim fun a => PEmpty.elim a

/-- The terminal presheaf `U ↦ Δ⁰` (the presheaf represented by `⊤`) is projectively
cofibrant: a map to `Q` is a vertex of `Q(⊤)`, which lifts along a trivial fibration at `⊤`. -/
theorem isProjectivelyCofibrant_terminalSheaf {X : TopCat.{u}} :
    TopCat.Presheaf.IsProjectivelyCofibrant (terminalSheaf X) := by
  intro P Q p hp a
  have := hp (op ⊤) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (show Mono _ from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to (P.obj (op ⊤)))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (p.app (op ⊤)) (a.app (op ⊤)) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨{ app V := sq.lift ≫ P.map (homOfLE le_top).op
            naturality V W f := ?_ }, ?_⟩
  · change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.assoc, ← P.map_comp]
    rfl
  · refine NatTrans.ext (funext fun V => ?_)
    change (sq.lift ≫ P.map _) ≫ p.app V = a.app V
    rw [Category.assoc, p.naturality, ← Category.assoc, sq.fac_right, ← a.naturality]
    exact Category.id_comp _

end Sheaves

/-- Test: `(ℕ, ≥)` satisfies the ascending chain condition.
Catalogue: ht-def-ascending-chain-condition. -/
theorem wellFoundedGT_natDual : WellFoundedGT ℕᵒᵈ := inferInstance

/-- Non-instance: `(ℕ, ≤)` fails the ascending chain condition (`ℕ` has no maximal element).
Catalogue: ht-def-ascending-chain-condition. -/
theorem not_wellFoundedGT_nat : ¬ WellFoundedGT ℕ := fun h => by
  obtain ⟨m, -, hm⟩ := h.wf.has_min Set.univ ⟨0, trivial⟩
  exact hm (m + 1) trivial (lt_add_one m)

/-- `(ℤ, ≤)` fails the ascending chain condition.
Catalogue: ht-def-ascending-chain-condition. -/
theorem not_wellFoundedGT_int : ¬ WellFoundedGT ℤ := fun h => by
  obtain ⟨m, -, hm⟩ := h.wf.has_min Set.univ ⟨0, trivial⟩
  exact hm (m + 1) trivial (lt_add_one m)

local notation "rk" => IsWellFounded.rank (α := Fin 3) (· > ·)

/-- `succ 0 = 1` for ordinals. -/
theorem succ_zero' : Order.succ (0 : Ordinal.{0}) = 1 := by
  rw [Order.succ_eq_add_one, zero_add]

/-- In the chain `0 < 1 < 2` the top element has rank `0`. -/
theorem rk_two : rk 2 = 0 := by
  have : IsEmpty {b : Fin 3 // b > 2} := ⟨fun b => (by decide : ∀ c : Fin 3, ¬ c > 2) b.1 b.2⟩
  rw [IsWellFounded.rank_eq, ciSup_of_empty, Ordinal.bot_eq_zero]

/-- In the chain `0 < 1 < 2`, `rk 1 = 1`. -/
theorem rk_one : rk 1 = 1 := by
  have h := IsWellFounded.rank_lt_of_rel (r := (· > ·)) (show (2 : Fin 3) > 1 by decide)
  rw [rk_two] at h
  refine le_antisymm ?_ (succ_zero' ▸ Order.succ_le_of_lt h)
  rw [IsWellFounded.rank_eq]
  exact ciSup_le' fun b => le_of_eq (by
    rw [(by decide : ∀ c : Fin 3, c > 1 → c = 2) b.1 b.2, rk_two, succ_zero'])

/-- In the chain `0 < 1 < 2`, `rk 0 = 2`. -/
theorem rk_zero : rk 0 = 2 := by
  have h := IsWellFounded.rank_lt_of_rel (r := (· > ·)) (show (1 : Fin 3) > 0 by decide)
  rw [rk_one] at h
  refine le_antisymm ?_ ?_
  · rw [IsWellFounded.rank_eq]
    refine ciSup_le' fun b => ?_
    rcases (by decide : ∀ c : Fin 3, c > 0 → c = 1 ∨ c = 2) b.1 b.2 with hb | hb
    · exact le_of_eq (by rw [hb, rk_one, Order.succ_eq_add_one, one_add_one_eq_two])
    · exact (le_of_eq (by rw [hb, rk_two, succ_zero'])).trans one_le_two
  · have := Order.succ_le_of_lt h
    rwa [Order.succ_eq_add_one, one_add_one_eq_two] at this

/-- A point stratified at `a` has rank `rk a`. -/
theorem rank_const {A : Type} [PartialOrder A] [WellFoundedGT A] (a : A) :
    AlexandrovStratified.rank (ContinuousMap.const PUnit.{1} (toUpperSet a)) =
      IsWellFounded.rank (α := A) (· > ·) a := by
  unfold AlexandrovStratified.rank
  refine le_antisymm (ciSup_le' fun b => ?_) (le_ciSup (f := fun b : {b : A // ∃ x : PUnit.{1},
    ofUpperSet ((ContinuousMap.const PUnit.{1} (toUpperSet a)) x) = b} =>
      IsWellFounded.rank (α := A) (· > ·) b.1) Ordinal.bddAbove_of_small ⟨a, PUnit.unit, rfl⟩)
  obtain ⟨x, hx⟩ := b.2
  exact le_of_eq (congrArg (IsWellFounded.rank (· > ·)) hx.symm)

/-- For the chain `0 < 1 < 2`, a space lying in the top stratum has rank `rk 2 = 0`.
Catalogue: ht-def-rank-function-on-an-acc-poset-and-rank-of-a-stratified-space. -/
theorem rank_const_two :
    AlexandrovStratified.rank (ContinuousMap.const PUnit.{1} (toUpperSet (2 : Fin 3))) = 0 :=
  (rank_const (2 : Fin 3)).trans rk_two

/-- For the chain `0 < 1 < 2`, a space lying in the bottom stratum has rank `rk 0 = 2`.
Catalogue: ht-def-rank-function-on-an-acc-poset-and-rank-of-a-stratified-space. -/
theorem rank_const_zero :
    AlexandrovStratified.rank (ContinuousMap.const PUnit.{1} (toUpperSet (0 : Fin 3))) = 2 :=
  (rank_const (0 : Fin 3)).trans rk_zero

/-- Degenerate: the empty space has rank `0`.
Catalogue: ht-def-rank-function-on-an-acc-poset-and-rank-of-a-stratified-space. -/
theorem rank_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X]
    (s : C(X, WithUpperSet (Fin 3))) : AlexandrovStratified.rank s = 0 := by
  have : IsEmpty {a : Fin 3 // ∃ x, ofUpperSet (s x) = a} := ⟨fun a => isEmptyElim a.2.choose⟩
  rw [AlexandrovStratified.rank, ciSup_of_empty, Ordinal.bot_eq_zero]

/-- Every ordinal below `rk a` is `rk b` for some `b > a` (the values form a down-set). -/
theorem exists_rank_eq_of_lt {A : Type*} [PartialOrder A] [WellFoundedGT A] {o : Ordinal}
    (a : A) (ho : o < IsWellFounded.rank (α := A) (· > ·) a) :
    ∃ b, a < b ∧ IsWellFounded.rank (α := A) (· > ·) b = o := by
  induction a using WellFoundedGT.induction with
  | _ a IH =>
    rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at ho
    obtain ⟨⟨b, hb⟩, hob⟩ := ho
    obtain rfl | hob := (Order.lt_succ_iff.1 hob).eq_or_lt
    · exact ⟨b, hb, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := IH b hb hob
      exact ⟨c, hb.trans hc, rfl⟩

/-- Characterisation (Lurie's definition): on a poset with the ascending chain condition, Mathlib's
rank `rk a = sup {rk b + 1 | b > a}` used by `AlexandrovStratified.rank` is the least ordinal not
of the form `rk b` with `a < b`.
Catalogue: ht-def-rank-function-on-an-acc-poset-and-rank-of-a-stratified-space. -/
theorem rank_eq_sInf {A : Type*} [PartialOrder A] [WellFoundedGT A] (a : A) :
    IsWellFounded.rank (α := A) (· > ·) a =
      sInf {o | ∀ b, a < b → IsWellFounded.rank (α := A) (· > ·) b ≠ o} := by
  have h : ∀ b, a < b → IsWellFounded.rank (α := A) (· > ·) b ≠
      IsWellFounded.rank (α := A) (· > ·) a := fun b hb =>
    (IsWellFounded.rank_lt_of_rel (r := (· > ·)) hb).ne
  refine le_antisymm (le_csInf ⟨_, h⟩ fun o ho => ?_) (csInf_le' h)
  by_contra! hlt
  obtain ⟨b, hb, rfl⟩ := exists_rank_eq_of_lt a hlt
  exact ho b hb rfl

/-- Characterisation: the cone point of `C(Y)`, `Y ≠ ∅`, is not isolated.
Catalogue: ht-con-open-cone. -/
theorem not_isOpen_apex {Y : Type} [TopologicalSpace Y] (y : Y) :
    ¬ IsOpen ({AlexandrovStratified.OpenCone.apex} : Set (AlexandrovStratified.OpenCone Y)) := by
  rintro ⟨-, h⟩
  obtain ⟨ε, hε, h⟩ := h (Set.mem_singleton _)
  exact absurd (h (y, ⟨ε / 2, half_pos hε⟩) (half_lt_self hε)) fun e => by cases e

/-- Characterisation: in `C(ℕ)` the set `{*} ∪ ⋃ₙ {n} × (0, 1/(n+1))` is not open (its radii
shrink), though it is open in the quotient topology `ℕ × [0, ∞)/ℕ × {0}`.
Catalogue: ht-con-open-cone. -/
theorem not_isOpen_shrinkingNbhd :
    ¬ IsOpen (Set.ofPred fun c : AlexandrovStratified.OpenCone ℕ => c = .apex ∨
      ∃ (n : ℕ) (r : Set.Ioi (0 : ℝ)), (r : ℝ) < 1 / ((n : ℝ) + 1) ∧ c = .mk (n, r)) := by
  rintro ⟨-, h⟩
  obtain ⟨ε, hε, h⟩ := h (Or.inl rfl)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  rcases h (n, ⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩)
      hn with h | ⟨m, r, hr, h⟩
  · cases h
  · injection h with h
    injection h with h1 h2
    subst h1 h2
    exact lt_irrefl _ hr

/-- The open cone on a point is homeomorphic to `[0, ∞)`, by `* ↦ 0` and `(*, r) ↦ r`.
Catalogue: ht-con-open-cone. -/
theorem nonempty_openCone_punit_homeomorph_Ici :
    Nonempty (AlexandrovStratified.OpenCone PUnit.{u + 1} ≃ₜ Set.Ici (0 : ℝ)) := by
  let f : AlexandrovStratified.OpenCone PUnit.{u + 1} → Set.Ici (0 : ℝ) := fun c =>
    c.rec ⟨0, Set.mem_Ici.2 le_rfl⟩ fun p => ⟨p.2, Set.mem_Ici.2 (le_of_lt p.2.2)⟩
  let g : Set.Ici (0 : ℝ) → AlexandrovStratified.OpenCone PUnit.{u + 1} := fun y =>
    if h : 0 < (y : ℝ) then .mk (PUnit.unit, ⟨y, h⟩) else .apex
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro (_ | ⟨⟨⟩, r⟩)
    · simp [f, g]
    · simp only [f, g]
      exact dif_pos (show (0 : ℝ) < r from r.2)
  · rintro ⟨y, hy⟩
    by_cases h : 0 < y
    · simp [f, g, h]
    · simp [f, g, le_antisymm (not_lt.1 h) hy]
  · have hf : Continuous fun p : PUnit.{u + 1} × Set.Ioi (0 : ℝ) =>
        (⟨p.2, Set.mem_Ici.2 (le_of_lt p.2.2)⟩ : Set.Ici (0 : ℝ)) :=
      (continuous_subtype_val.comp continuous_snd).subtype_mk _
    refine continuous_def.2 fun V hV => ⟨hV.preimage hf, fun h => ?_⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV _ h
    refine ⟨ε, hε, fun p hp => hb ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos p.2.2]
    exact hp
  · refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun x hx => ?_
    by_cases h : 0 < (x : ℝ)
    · have hψ : Continuous fun y : Set.Ici (0 : ℝ) => (PUnit.unit, (⟨max y (x / 2),
          lt_max_of_lt_right (half_pos h)⟩ : Set.Ioi (0 : ℝ))) :=
        continuous_const.prodMk ((continuous_subtype_val.max continuous_const).subtype_mk _)
      refine Filter.mem_of_superset ((hψ.isOpen_preimage _ hU.1).inter
        (isOpen_lt continuous_const continuous_subtype_val) |>.mem_nhds ⟨?_, half_lt_self h⟩)
        fun y ⟨hy, hy'⟩ => ?_
      · simpa [g, h, max_eq_left (half_lt_self h).le] using hx
      · have hy'' : (x : ℝ) / 2 < y := hy'
        simpa [g, (half_pos h).trans hy'', max_eq_left hy''.le] using hy
    · have hx0 : (x : ℝ) = 0 := le_antisymm (not_lt.1 h) x.2
      have hapex : AlexandrovStratified.OpenCone.apex ∈ U := by simpa [g, h] using hx
      obtain ⟨ε, hε, hU'⟩ := hU.2 hapex
      refine Filter.mem_of_superset ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show (x : ℝ) < ε by rw [hx0]; exact hε)) fun y hy => ?_
      by_cases hy0 : 0 < (y : ℝ)
      · simpa [g, hy0] using hU' (PUnit.unit, ⟨y, hy0⟩) hy
      · simpa [g, hy0] using hapex

instance : Unique (AlexandrovStratified.OpenCone PEmpty.{u + 1}) where
  default := .apex
  uniq c := by
    cases c with
    | apex => rfl
    | mk p => exact p.1.elim

/-- A space stratified by the one-point poset is conically stratified at every point,
with `Z = X` and `Y = ∅`.
Catalogue: ht-def-conically-stratified-space. -/
theorem isConical_of_unit {X : Type u} [TopologicalSpace X] (s : C(X, WithUpperSet Unit)) :
    AlexandrovStratified.IsConical s := fun x => by
  let : TopologicalSpace PEmpty.{u + 1} := ⊥
  exact ⟨PEmpty, X, ⊥, inferInstance, ⟨PEmpty.elim, continuous_bot⟩,
    Homeomorph.prodUnique X (AlexandrovStratified.OpenCone PEmpty),
    (Homeomorph.prodUnique X _).isOpenEmbedding, ⟨(x, default), rfl⟩,
    fun _ => Subsingleton.elim _ _⟩

/-- Characterisation: an open cone `C(Y)` is conically stratified at its cone point, with `Z` a
point (the link is `Y`, stratified by `B ≅ (B^◁)_{>⊥}`).
Catalogue: ht-def-conically-stratified-space. -/
theorem isConicalAt_apex {B : Type} [PartialOrder B] {Y : Type} [TopologicalSpace Y]
    (t : C(Y, WithUpperSet B)) :
    AlexandrovStratified.IsConicalAt (AlexandrovStratified.OpenCone.strat t) .apex :=
  ⟨Y, PUnit, inferInstance, inferInstance,
    (WithUpperSet.map ⟨fun b : B => (⟨(b : WithBot B), WithBot.bot_lt_coe b⟩ :
      {c : WithBot B // ⊥ < c}), fun _ _ h => WithBot.coe_le_coe.2 h⟩).comp t,
    (Homeomorph.prodComm _ _).trans (Homeomorph.prodUnique (AlexandrovStratified.OpenCone Y) PUnit),
    ((Homeomorph.prodComm _ _).trans (Homeomorph.prodUnique _ _)).isOpenEmbedding,
    ⟨(PUnit.unit, .apex), rfl⟩, fun p => by rcases p with ⟨_, _ | _⟩ <;> rfl⟩

/-- Sierpiński space `Prop` stratified by the poset `False < True` through the identity. -/
def sierpinskiStrat : C(Prop, WithUpperSet Prop) :=
  ⟨toUpperSet, Topology.IsUpperSet.monotone_iff_continuous.1 fun _ _ h => h⟩

/-- Non-instance: Sierpiński space is not conically stratified at its closed point `False`: every
open set around it is all of `Prop`, while `Z × Y × (0, ∞)` over the open stratum is infinite.
Catalogue: ht-def-conically-stratified-space. -/
theorem not_isConicalAt_sierpinski : ¬ AlexandrovStratified.IsConicalAt sierpinskiStrat False := by
  rintro ⟨Y, Z, _, _, t, f, hf, ⟨p₀, hp₀⟩, hs⟩
  obtain ⟨⟨z, _ | ⟨y, r⟩⟩, hc⟩ : True ∈ Set.range f :=
    (show IsUpperSet (Set.range f) from
      Topology.IsUpperSet.isOpen_iff_isUpperSet.1 hf.isOpen_range) (fun h => h.elim) ⟨p₀, hp₀⟩
  · have h1 : f (z, .apex) = False := hs (z, .apex)
    exact (hc.symm.trans h1).mp trivial
  · have e : f (z, .mk (y, ⟨r + 1,
        show (0 : ℝ) < r + 1 from (show (0 : ℝ) < r from r.2).trans (lt_add_one _)⟩)) =
          f (z, .mk (y, r)) :=
      (hs _).trans (hs (z, .mk (y, r))).symm
    have h2 := hf.injective e
    injection h2 with _ h2
    injection h2 with h2
    have h3 : (r : ℝ) + 1 = r := congrArg (fun q : Y × Set.Ioi (0 : ℝ) => (q.2 : ℝ)) h2
    linarith

/-- The comparison `U ↦ Δ⁰` on `X` into `i_{a*}` of `U ↦ Δ⁰` on the stratum `X_a`. -/
noncomputable def terminalStratumComparison {X : TopCat.{u}} {A : Type} [PartialOrder A]
    (s : C(X, WithUpperSet A)) (a : A) :
    terminalSheaf X ⟶ (TopCat.Presheaf.pushforward SSet.{u}
      (TopCat.Presheaf.stratumInclusion s a)).obj (terminalSheaf _) where
  app _ := 𝟙 _

/-- The terminal sheaf `U ↦ Δ⁰` is locally constant (it is `π^* Δ⁰` on `⊤`). -/
theorem isLocallyConstantSheaf_terminal (Y : TopCat.{u}) :
    TopCat.Presheaf.IsLocallyConstantSheaf (terminalSheaf Y) :=
  ⟨isHomotopySheaf_terminalSheaf, fun _ => ⟨⊤, trivial, Δ[0], inferInstance,
    pointConstantSheaf _, terminalSheaf _, 𝟙 _, { app _ := 𝟙 _ },
    fun _ => ⟨isWeakEquivalence_of_isIso (𝟙 _), isWeakEquivalence_of_isIso (𝟙 _)⟩⟩⟩

/-- Characterisation: for every stratification of every space the terminal sheaf is
constructible; its restriction to each stratum `X_a` is `π^* Δ⁰`, as `Map(π^* Δ⁰, H) ≅ H(X_a) ≅
Map(U ↦ Δ⁰, i_{a*} H)`.
Catalogue: ht-def-constructible-sheaf-2. -/
theorem isConstructible_terminal {X : TopCat.{u}} {A : Type} [PartialOrder A]
    (s : C(X, WithUpperSet A)) : TopCat.Presheaf.IsConstructible s (terminalSheaf X) := by
  refine ⟨isHomotopySheaf_terminalSheaf, fun a => ⟨terminalSheaf _,
    isLocallyConstantSheaf_terminal _, terminalSheaf X, 𝟙 _, isProjectivelyCofibrant_terminalSheaf,
    fun _ => MorphismProperty.rlp_of_isIso _ _, terminalStratumComparison s a, fun H _ => ?_⟩⟩
  let i := TopCat.Presheaf.stratumInclusion s a
  let Xa := TopCat.of {x : X // ofUpperSet (s x) = a}
  have h2 : ((λ_ _).inv ≫ homEquiv SSet.{u} (terminalStratumComparison s a) ▷ _ ≫
      enrichedComp SSet.{u} _ _ ((Opens.map i).op ⋙ H)) = 𝟙 _ :=
    enriched_id_comp SSet.{u} _ _
  have h1 : precompEnrichedHom SSet.{u} (terminalSheaf Xa) H (Opens.map i).op ≫
      (constHomIso (X := X) Δ[0] ((Opens.map i).op ⋙ H)).hom =
      (constHomIso (X := Xa) Δ[0] H).hom := by
    dsimp only [constHomIso]; erw [end_.lift_π, Category.comp_id]; rfl
  have e : (precompEnrichedHom SSet.{u} (terminalSheaf Xa) H (Opens.map i).op ≫
      (λ_ _).inv ≫ homEquiv SSet.{u} (terminalStratumComparison s a) ▷ _ ≫
        enrichedComp SSet.{u} _ _ _) =
      ((constHomIso (X := Xa) Δ[0] H) ≪≫
        (constHomIso (X := X) Δ[0] ((Opens.map i).op ⋙ H)).symm).hom := by
    refine (Iso.eq_comp_inv _).2 (Eq.trans ?_ h1)
    exact congrArg (· ≫ _) ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))
  have hw := isWeakEquivalence_of_isIso ((constHomIso (X := Xa) Δ[0] H) ≪≫
    (constHomIso (X := X) Δ[0] ((Opens.map i).op ⋙ H)).symm).hom
  exact (congrArg SSet.IsWeakEquivalence e).mpr hw

/-- Non-instance: the empty presheaf `U ↦ ∅` (not a sheaf) is constructible for no
stratification.
Catalogue: ht-def-constructible-sheaf-2. -/
theorem not_isConstructible_emptyPresheaf {X : TopCat.{u}} {A : Type} [PartialOrder A]
    (s : C(X, WithUpperSet A)) : ¬ TopCat.Presheaf.IsConstructible s (emptyPresheaf X) :=
  fun h => not_isHomotopySheaf_emptyPresheaf h.1

/-- Test, at the terminal sheaf: for the one-point poset, `U ↦ Δ⁰` is `Unit`-constructible and
locally constant, so both sides of the equivalence between constructibility and local constancy
hold.
Catalogue: ht-def-constructible-sheaf-2. -/
theorem isConstructible_iff_isLocallyConstantSheaf_terminal {X : TopCat.{u}}
    (s : C(X, WithUpperSet Unit)) :
    TopCat.Presheaf.IsConstructible s (terminalSheaf X) ↔
      TopCat.Presheaf.IsLocallyConstantSheaf (terminalSheaf X) :=
  iff_of_true (isConstructible_terminal s) (isLocallyConstantSheaf_terminal X)

/-- Test, at the empty presheaf: for the one-point poset, `U ↦ ∅` is neither `Unit`-constructible
nor locally constant, so both sides of the equivalence between constructibility and local
constancy fail.
Catalogue: ht-def-constructible-sheaf-2. -/
theorem isConstructible_iff_isLocallyConstantSheaf_emptyPresheaf {X : TopCat.{u}}
    (s : C(X, WithUpperSet Unit)) :
    TopCat.Presheaf.IsConstructible s (emptyPresheaf X) ↔
      TopCat.Presheaf.IsLocallyConstantSheaf (emptyPresheaf X) :=
  iff_of_false (not_isConstructible_emptyPresheaf s) fun h => not_isHomotopySheaf_emptyPresheaf h.1

section Sing

variable (X : TopCat.{u})

/-- Maps out of a simplicial set with no vertex agree. -/
theorem hom_ext_of_isEmpty {A B : SSet.{u}} (h : IsEmpty (A _⦋0⦌)) (f g : A ⟶ B) : f = g := by
  ext k x; exact (h.false (vertexOf x)).elim

/-- `Sing(∅)` has no simplices. -/
theorem isEmpty_singOver_bot (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((TopCat.singOver X).obj ⊥).left.obj n) :=
  ⟨fun σ => Opens.mem_bot.1 ((TopCat.toSSetObjEquiv _ n σ) (Classical.arbitrary _)).2⟩

/-- Degenerate: `θ(∅, Y)` is a point for every `Y` over `Sing X` (the descent condition for the
empty cover), since `Sing(∅) = ∅`.
Catalogue: ht-con-the-functor-x-n-a-x-shv-x-from-kan-fibrations-over-sing-x. -/
theorem overHom_singOver_bot (Y : Over (TopCat.toSSet.obj X)) (n : SimplexCategoryᵒᵖ) :
    Nonempty (((SSet.overHom.obj (op ((TopCat.singOver X).obj ⊥))).obj Y).obj n) ∧
      Subsingleton (((SSet.overHom.obj (op ((TopCat.singOver X).obj ⊥))).obj Y).obj n) := by
  have h : IsEmpty ((((SSet.stdSimplex ⋙ SSet.overTensorFunctor).obj n.unop).obj
      ((TopCat.singOver X).obj ⊥)).left _⦋0⦌) :=
    ⟨fun p => (isEmpty_singOver_bot X _).false p.2⟩
  exact ⟨⟨Over.homMk (fromIsEmpty h _) (hom_ext_of_isEmpty h _ _)⟩,
    ⟨fun φ ψ => Over.OverMorphism.ext (hom_ext_of_isEmpty h _ _)⟩⟩

/-- Degenerate: `Ψ_X(Y)(∅) = θ(∅, Y)` is a point for every Kan fibration `Y → Sing X`.
Catalogue: ht-con-the-functor-x-n-a-x-shv-x-from-kan-fibrations-over-sing-x. -/
theorem kanFibrationSections_bot (Y : (TopCat.kanFibrationsOver X).FullSubcategory)
    (n : SimplexCategoryᵒᵖ) :
    Nonempty ((((TopCat.kanFibrationSections X).obj Y).obj (op ⊥)).obj n) ∧
      Subsingleton ((((TopCat.kanFibrationSections X).obj Y).obj (op ⊥)).obj n) :=
  overHom_singOver_bot X Y.obj n

/-- Characterisation: `θ(U, -)` sends the final object `Sing(X) → Sing(X)` to a point: every
`θ(U, Sing X)` has exactly one simplex in each degree.
Catalogue: ht-con-the-functor-x-n-a-x-shv-x-from-kan-fibrations-over-sing-x. -/
theorem overHom_singOver_id (U : Opens X) (n : SimplexCategoryᵒᵖ) :
    Nonempty (((SSet.overHom.obj (op ((TopCat.singOver X).obj U))).obj (Over.mk (𝟙 _))).obj n) ∧
      Subsingleton
        (((SSet.overHom.obj (op ((TopCat.singOver X).obj U))).obj (Over.mk (𝟙 _))).obj n) :=
  ⟨⟨Over.mkIdTerminal.from _⟩, ⟨fun _ _ => Over.mkIdTerminal.hom_ext _ _⟩⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The final object `Sing X → Sing X` of `A°_X` (an identity is a Kan fibration). -/
noncomputable def idFibrant : (TopCat.kanFibrationsOver X).FullSubcategory :=
  ⟨Over.mk (𝟙 (TopCat.toSSet.obj X)), show Fibration (𝟙 _) from inferInstance⟩

/-- Characterisation: the identity `Sing X → Sing X` lies in `A°_X`, and `Ψ_X` sends it to the
terminal presheaf: every `Ψ_X(Sing X)(U)` has exactly one simplex in each degree.
Catalogue: ht-con-the-functor-x-n-a-x-shv-x-from-kan-fibrations-over-sing-x. -/
theorem kanFibrationSections_id (U : Opens X) (n : SimplexCategoryᵒᵖ) :
    (∃ Y : (TopCat.kanFibrationsOver X).FullSubcategory, Y.obj = Over.mk (𝟙 _)) ∧
    Nonempty ((((TopCat.kanFibrationSections X).obj (idFibrant X)).obj (op U)).obj n) ∧
      Subsingleton ((((TopCat.kanFibrationSections X).obj (idFibrant X)).obj (op U)).obj n) :=
  ⟨⟨idFibrant X, rfl⟩, overHom_singOver_id X U n⟩

/-- The vertex `(*, x)` of `Δ⁰ × Sing(X)`, `X` as the open `⊤`, from a point `x`. -/
noncomputable def topVertex (x : X) :
    (((SSet.stdSimplex ⋙ SSet.overTensorFunctor).obj ⦋0⦌).obj ((TopCat.singOver X).obj ⊤)).left
      _⦋0⦌ :=
  (yonedaEquiv (𝟙 _), TopCat.toSSetObj₀Equiv.symm (⟨x, trivial⟩ : (⊤ : Opens X)))

/-- Characterisation: on a nonempty space, `θ(X, ∅ → Sing X)` has no vertex (there is no map
`Sing(X) → ∅`).
Catalogue: ht-con-the-functor-x-n-a-x-shv-x-from-kan-fibrations-over-sing-x. -/
theorem isEmpty_overHom_singOver_empty (x : X) :
    IsEmpty (((SSet.overHom.obj (op ((TopCat.singOver X).obj ⊤))).obj
      (Over.mk (fromEmpty (TopCat.toSSet.obj X)))) _⦋0⦌) :=
  ⟨fun φ => PEmpty.elim (φ.left.app _ (topVertex X x))⟩

/-- Characterisation: `ψ(∅)(X) = Map(Sing X, ∅)` has no vertex on a nonempty space, so `ψ` sees
`K`.
Catalogue: ht-con-the-functor-s-shv-x-sending-k-to-u-map-sing-u-k-and-the-loca. -/
theorem isEmpty_singularShapeSheaf_empty (x : X) :
    IsEmpty ((((TopCat.singularShapeSheaf X).obj emptySSet).obj (op ⊤)) _⦋0⦌) :=
  ⟨fun (φ : ((SSet.stdSimplex ⋙ SSet.overTensorFunctor).obj ⦋0⦌).obj
      ((TopCat.singOver X).obj ⊤) ⟶ (Over.star _).obj emptySSet) =>
    PEmpty.elim ((φ.left ≫ (prod.snd : TopCat.toSSet.obj X ⨯ emptySSet ⟶ emptySSet)).app _
      (topVertex X x))⟩

/-- Degenerate: `ψ(K)(∅) = Map(∅, K)` is a point for every `K`.
Catalogue: ht-con-the-functor-s-shv-x-sending-k-to-u-map-sing-u-k-and-the-loca. -/
theorem singularShapeSheaf_bot (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((((TopCat.singularShapeSheaf X).obj K).obj (op ⊥)).obj n) ∧
      Subsingleton ((((TopCat.singularShapeSheaf X).obj K).obj (op ⊥)).obj n) :=
  overHom_singOver_bot X _ n

/-- Characterisation: the unit `K → ψ(K)(X) = Map(Sing X, K)` sends `k ∈ K_n` to the constant map:
its component into `K` is `Δⁿ × Sing X → Δⁿ → K`, the projection followed by `k`.
Catalogue: ht-con-the-functor-s-shv-x-sending-k-to-u-map-sing-u-k-and-the-loca. -/
theorem singularShapeUnit_app_snd (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) (k : K.obj n) :
    (((TopCat.singularShapeUnit X).app K).app n k).left ≫ prod.snd =
      fst _ _ ≫ yonedaEquiv.symm k := by
  change ((Over.forgetAdjStar _).homEquiv _ K _).left ≫ (Over.forgetAdjStar _).counit.app K = _
  exact ((Over.forgetAdjStar _).homEquiv_counit _ _ _).symm.trans
    (((Over.forgetAdjStar _).homEquiv _ K).symm_apply_apply _)

/-- Characterisation: on a nonempty space the unit `K → ψ(K)(X) = Map(Sing X, K)` is injective in
every degree (distinct simplices give distinct constant maps).
Catalogue: ht-con-the-functor-s-shv-x-sending-k-to-u-map-sing-u-k-and-the-loca. -/
theorem singularShapeUnit_injective (x : X) (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (((TopCat.singularShapeUnit X).app K).app n) := by
  intro k k' h
  have e := congrArg (fun φ : ((SSet.stdSimplex ⋙ SSet.overTensorFunctor).obj n.unop).obj
      ((TopCat.singOver X).obj ⊤) ⟶ (Over.star _).obj K =>
    (φ.left ≫ prod.snd).app n (yonedaEquiv (𝟙 _),
    (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (⟨x, trivial⟩ : (⊤ : Opens X))))) h
  simp only [singularShapeUnit_app_snd] at e
  have e' : yonedaEquiv (yonedaEquiv.symm k) = yonedaEquiv (yonedaEquiv.symm k') := e
  simpa only [Equiv.apply_symm_apply] using e'

end Sing

/-- The vertex `Δ⁰ → Sing ℝ` at `0`. -/
noncomputable def zeroVertex : Δ[0] ⟶ TopCat.toSSet.obj (TopCat.of ℝ) :=
  SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.symm (0 : ℝ))

/-- The path `t ↦ t₁` from `0` to `1` in `ℝ`, as a map `Δ[1] ⟶ Sing ℝ`. -/
noncomputable def unitPath : Δ[1] ⟶ TopCat.toSSet.obj (TopCat.of ℝ) :=
  SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ _).symm
    ⟨fun t => t.1 1, (continuous_apply _).comp continuous_subtype_val⟩)

/-- The vertices of `unitPath`. -/
theorem unitPath_vertex (i : Fin 2) :
    TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ unitPath)) =
      (_root_.stdSimplex.vertex (S := ℝ) (Fin.succAbove i 0)).1 1 := by
  change (_root_.stdSimplex.map (Fin.succAbove i) default).1 1 = _
  rw [Subsingleton.elim (default : _root_.stdSimplex ℝ (Fin 1)) (_root_.stdSimplex.vertex 0),
    _root_.stdSimplex.map_vertex]

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The vertex `Δ⁰ → Sing ℝ` at `0` is not a Kan fibration: the path `unitPath` out of `0`
does not lift against `Λ[1, 0] ⊆ Δ[1]`. -/
theorem not_fibration_zeroVertex : ¬ Fibration zeroVertex := by
  intro _
  have sq : CommSq (stdSimplex.isTerminalObj₀.from (Λ[1, 0] : SSet.{0})) Λ[1, 0].ι
      zeroVertex unitPath := ⟨horn.hom_ext _ _ fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    rw [horn.ι_ι_assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (horn.ι 0 _ hj ≫ _) (𝟙 _), Category.id_comp]
    apply SSet.yonedaEquiv.injective
    apply TopCat.toSSetObj₀Equiv.injective
    rw [unitPath_vertex, zeroVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    norm_num [_root_.stdSimplex.vertex, Pi.single_apply, Fin.succAbove]⟩
  have e := congrArg (fun f => TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ f)))
    sq.fac_right
  simp only at e
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ sq.lift) (𝟙 _),
    Category.id_comp, unitPath_vertex, zeroVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    at e
  norm_num [_root_.stdSimplex.vertex, Pi.single_apply, Fin.succAbove] at e

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Non-instance: the vertex `Δ⁰ → Sing ℝ` at `0` is not an object of `A°_ℝ`
(`TopCat.kanFibrationsOver`). Its source is a Kan complex, so membership in `A°_X` is not a
condition on the source alone: the objects of `A°_X` are the Kan fibrations.
Catalogue: ht-con-the-functor-x-n-a-x-shv-x-from-kan-fibrations-over-sing-x. -/
theorem not_exists_kanFibrationsOver_zeroVertex :
    ¬ ∃ Y : (TopCat.kanFibrationsOver (TopCat.of ℝ)).FullSubcategory,
      Y.obj = Over.mk zeroVertex := by
  rintro ⟨⟨_, hY⟩, rfl⟩
  exact not_fibration_zeroVertex hY

/-- The vertex `σ(t)` of `N(A) → Sing(A)` on an edge `a₀ ≤ a₁` is `a_{lastSupportVertex t}`
(by definition), and `lastSupportVertex t = 1` whenever `t₁ > 0`, so `σ(t₀, t₁) = a₁` then.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
theorem lastSupport_of_ne_zero (t : _root_.stdSimplex ℝ (Fin 2)) (ht : t.1 1 ≠ 0) :
    _root_.stdSimplex.lastSupportVertex t = 1 :=
  le_antisymm (Fin.le_last _) (Finset.le_max' (Finset.univ.filter fun i => t.1 i ≠ 0) 1
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩))

/-- On an edge, `lastSupportVertex t = 0` when `t₁ = 0`, so `σ(1, 0) = a₀`.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
theorem lastSupport_of_eq_zero (t : _root_.stdSimplex ℝ (Fin 2)) (ht : t.1 1 = 0) :
    _root_.stdSimplex.lastSupportVertex t = 0 := by
  have hl := (Finset.mem_filter.1 (Finset.max'_mem _ _ :
    _root_.stdSimplex.lastSupportVertex t ∈ Finset.univ.filter fun i => t.1 i ≠ 0)).2
  have key : ∀ i : Fin 2, t.1 i ≠ 0 → i = 0 :=
    Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd ht h⟩
  exact key _ hl

/-- The singular simplex of `a₀ ≤ ⋯ ≤ aₙ` is `t ↦ a_{lastSupportVertex t}`. -/
theorem nerveToSingWithUpperSet_apply {A : Type u} [PartialOrder A] {n : ℕ}
    (a : (nerve A) _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv _ _ ((SSet.nerveToSingWithUpperSet A).app _ a) t =
      toUpperSet (a.obj (_root_.stdSimplex.lastSupportVertex t)) := rfl

/-- The last support vertex of the `i`-th vertex of `|Δⁿ|` is `i`. -/
theorem lastSupportVertex_vertex {n : ℕ} (i : Fin (n + 1)) :
    _root_.stdSimplex.lastSupportVertex (_root_.stdSimplex.vertex (S := ℝ) i) = i := by
  refine le_antisymm (Finset.max'_le _ _ _ fun j hj => ?_) (Finset.le_max' _ _ ?_)
  · by_contra h
    exact (Finset.mem_filter.1 hj).2 (by
      simp only [ne_eq, Ne.symm (ne_of_not_le h), not_false_eq_true, Pi.single_eq_of_ne'])
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true]⟩

/-- `N(A) → Sing(A)` sends `a₀ ≤ ⋯ ≤ aₙ` to a singular simplex whose `i`-th vertex is
`aᵢ`.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
theorem nerveToSingWithUpperSet_vertex {A : Type u} [PartialOrder A] {n : ℕ}
    (a : (nerve A) _⦋n⦌) (i : Fin (n + 1)) :
    TopCat.toSSetObjEquiv _ _ ((SSet.nerveToSingWithUpperSet A).app _ a)
      (_root_.stdSimplex.vertex i) = toUpperSet (a.obj i) := by
  rw [nerveToSingWithUpperSet_apply, lastSupportVertex_vertex]

/-- On an edge `a₀ ≤ a₁`, the singular simplex `σ` of `N(A) → Sing(A)` has `σ(t) = a₁`
whenever `t₁ ≠ 0`.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
theorem nerveToSingWithUpperSet_edge {A : Type u} [PartialOrder A] (a : (nerve A) _⦋1⦌)
    (t : _root_.stdSimplex ℝ (Fin 2)) (ht : t.1 1 ≠ 0) :
    TopCat.toSSetObjEquiv _ _ ((SSet.nerveToSingWithUpperSet A).app _ a) t = toUpperSet (a.obj 1) :=
  congrArg (fun i => toUpperSet (a.obj i)) (lastSupport_of_ne_zero t ht)

/-- Characterisation: `stdSimplex.lastSupportVertex` is `stdSimplex.lastSupport` of
`Canon.AlgebraicTopology.Quasicategory.SimplicialTools`.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
theorem lastSupportVertex_eq_lastSupport (n : ℕ) :
    _root_.stdSimplex.lastSupportVertex (n := n) = _root_.stdSimplex.lastSupport := rfl

/-- Characterisation: for `A : Type`, `N(A) → Sing(A)` is `SSet.nerveToSing A` of
`Canon.AlgebraicTopology.Quasicategory.SimplicialTools`.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
theorem nerveToSingWithUpperSet_eq_nerveToSing (A : Type) [PartialOrder A] :
    SSet.nerveToSingWithUpperSet A = SSet.nerveToSing A := rfl

end ShapeExodromy.Sanity
