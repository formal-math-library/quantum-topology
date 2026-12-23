/-
CoCartesian sections over a square of inert maps that covers a set twice.
-/
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.NerveStrictSquare
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.SpanDiagram.PositionStar
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction

/-!
# Descent from the cospan of a square of inert maps

Let a square of inert maps of pointed sets be such that each point of the first corner survives
one of the two first sides and survives the diagonal if it survives both.  For a symmetric
monoidal `q` coCartesian sections over the square descend to the cospan of its two last sides: the
square is completed by the members lost by the upper right side and both are then determined by
the values on a partition (Lurie, *Higher algebra*, 2.1.1.14).

## Main results

* `FieldTheoryResults.DefectTriple.MemberSquare.isStablyExtendable_corner`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace FieldTheoryResults.DefectTriple.MemberSquare

attribute [local instance 2000] Preorder.smallCategory

/-- The square with one more column. -/
abbrev Grid : SSet.{u} := Δ[2] ⊗ Δ[1]

/-- The position of a vertex of a simplex of the grid. -/
abbrev position {d : SimplexCategoryᵒᵖ} (x : Grid.{u}.obj d) (l : Fin (d.unop.len + 1)) :
    Fin 3 × Fin 2 :=
  (stdSimplex.asOrderHom x.1 l, stdSimplex.asOrderHom x.2 l)

theorem position_mono {d : SimplexCategoryᵒᵖ} (x : Grid.{u}.obj d) {a b : Fin (d.unop.len + 1)}
    (h : a ≤ b) : position x a ≤ position x b :=
  ⟨(stdSimplex.asOrderHom x.1).monotone h, (stdSimplex.asOrderHom x.2).monotone h⟩

theorem grid_ext {d : SimplexCategoryᵒᵖ} {x y : Grid.{u}.obj d}
    (h : ∀ l, position x l = position y l) : x = y :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => congrArg Prod.fst (h l))
    (SSet.stdSimplex.ext _ _ fun l => congrArg Prod.snd (h l))

/-- The chains at positions in a set. -/
def region (s : Set (Fin 3 × Fin 2)) : Grid.{u}.Subcomplex where
  obj _ := {x | ∀ l, position x l ∈ s}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

/-! ### Stars in the grid -/

section Star

variable {n : ℕ} (c : Fin 3 × Fin 2) (e : Fin n → Fin 3 × Fin 2) (hle : ∀ i, c ≤ e i)

/-- The position of a vertex of the star. -/
def starPosition (x : WidePushoutShape (ULift.{u} (Fin n))) : Fin 3 × Fin 2 :=
  x.elim c fun i => e i.down

include hle in
theorem starPosition_mono {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d)
    {a b : Fin (d.unop.len + 1)} (h : a ≤ b) :
    starPosition c e (Star.vertexAt x a) ≤ starPosition c e (Star.vertexAt x b) := by
  have f : Star.vertexAt x a ⟶ Star.vertexAt x b := (x : ComposableArrows _ _).map (homOfLE h)
  revert f
  rcases Star.vertexAt x a with _ | i
  · intro _
    rcases Star.vertexAt x b with _ | j
    exacts [le_rfl, hle j.down]
  · intro f
    rw [Star.eq_some_of_hom f]

/-- A star, in the grid. -/
def starTo : Star.{u} n ⟶ Grid where
  app _ := ↾fun x =>
    (stdSimplex.objMk ⟨fun l => (starPosition c e (Star.vertexAt x l)).1,
        fun _ _ h => (starPosition_mono c e hle x h).1⟩,
      stdSimplex.objMk ⟨fun l => (starPosition c e (Star.vertexAt x l)).2,
        fun _ _ h => (starPosition_mono c e hle x h).2⟩)
  naturality _ _ _ := rfl

variable {c e hle}

theorem position_starTo {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d)
    (l : Fin (d.unop.len + 1)) :
    position ((starTo c e hle).app d x) l = starPosition c e (Star.vertexAt x l) :=
  rfl

variable {X : SSet.{u}} {q : X ⟶ NFin.{u}} {v : Grid.{u} ⟶ NFin.{u}}

/-- A star is added to a region that it meets in some of its vertices. -/
theorem extends_region {s t : Set (Fin 3 × Fin 2)} (hanti : ∀ i j, e i ≤ e j → i = j)
    (hne : ∀ i, e i ≠ c) (hst : s ⊆ t) (hct : c ∈ t) (het : ∀ i, e i ∈ t)
    (hchain : ∀ a ∈ t, a ∉ s → ∀ b ∈ t, a ≤ b ∨ b ≤ a → b = c ∨ ∃ i, e i = b)
    {J : Type} (o : J → WidePushoutShape (ULift.{u} (Fin n)))
    (ho : ∀ x, starPosition c e x ∈ s ↔ ∃ j, o j = x)
    (hanti' : ∀ j k, (o j ⟶ o k) → o j = o k)
    (h : IsStablyExtendable q (Star.points fun j => nerveEquiv.symm (o j)) Set.univ
      (starTo c e hle ≫ v)) :
    Extends q v (region s) (region t) := by
  have hpos : Function.Injective (starPosition.{u} c e) := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd hij.symm (hne j.down)
    · exact absurd hij (hne i.down)
    · exact congrArg some (ULift.ext _ _ (hanti _ _ hij.le))
  have hmem : ∀ x, starPosition.{u} c e x ∈ t := by
    rintro (_ | i)
    exacts [hct, het i.down]
  refine Extends.image (starTo c e hle) (P := region s) (Q' := ⊤)
    (P' := Star.points fun j => nerveEquiv.symm (o j)) ?_ ?_ ?_ ?_ (extends_iff_isStablyExtendable.2 h)
  · refine le_antisymm (fun d x hx => ?_) (sup_le (fun d x hx l => hst (hx l)) ?_)
    · by_cases hs : x ∈ (region s).obj d
      · exact Or.inl hs
      obtain ⟨l₀, hl₀⟩ : ∃ l, position x l ∉ s := by
        by_contra h'
        exact hs fun l => not_not.1 fun hl => h' ⟨l, hl⟩
      have hrange : ∀ l, position x l = c ∨ ∃ i, e i = position x l := fun l =>
        hchain _ (hx l₀) hl₀ _ (hx l) ((le_total l₀ l).imp (position_mono x) (position_mono x))
      by_cases hc : ∀ l, position x l = c
      · exact Or.inr ⟨(SSet.const (Star.centre n) : Star.{u} n ⟶ _).app d
          ((Star.{u} n).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (Star.centre n)),
          trivial, grid_ext fun l => (hc l).symm⟩
      push Not at hc
      obtain ⟨l₁, hl₁⟩ := hc
      obtain ⟨i, hi⟩ := (hrange l₁).resolve_left hl₁
      have hall : ∀ l, position x l = c ∨ position x l = e i := fun l => by
        refine (hrange l).imp id fun ⟨j, hj⟩ => ?_
        rw [← hj]
        rcases le_total l l₁ with hl | hl
        · rw [hanti j i (hj ▸ hi ▸ position_mono x hl)]
        · rw [hanti i j (hj ▸ hi ▸ position_mono x hl)]
      let τ : Fin (d.unop.len + 1) →o Fin 2 :=
        ⟨fun l => if position x l = c then 0 else 1, fun a b hab => by
          dsimp only
          by_cases hb : position x b = c
          · rw [if_pos hb, if_pos]
            refine (hall a).resolve_right fun ha => hne i ?_
            exact le_antisymm (ha ▸ hb ▸ position_mono x hab) (hle i)
          · rw [if_neg hb]
            exact Fin.le_last _⟩
      refine Or.inr ⟨Star.rayFunctor i τ, trivial, grid_ext fun l => ?_⟩
      refine (position_starTo _ l).trans ?_
      change starPosition c e (if τ l = 0 then none else some ⟨i⟩) = position x l
      by_cases hl : position x l = c
      · rw [if_pos (show τ l = 0 from if_pos hl)]
        exact hl.symm
      · rw [if_neg (show ¬ τ l = 0 from (if_neg hl).trans_ne Fin.zero_lt_one.ne')]
        exact ((hall l).resolve_left hl).symm
    · rintro d _ ⟨y, -, rfl⟩ l
      exact (position_starTo y l) ▸ hmem _
  · rintro d y ⟨-, hy⟩
    obtain ⟨j, hj⟩ := (ho (Star.vertexAt y 0)).1 (hy 0)
    refine le_iSup (fun j => Subcomplex.ofSimplex (X := Star.{u} n) (n := 0)
      (nerveEquiv.symm (o j))) j d
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩)
    refine Star.simplex_ext fun l => ?_
    obtain ⟨k, hk⟩ := (ho (Star.vertexAt y l)).1 (hy l)
    have f : Star.vertexAt y 0 ⟶ Star.vertexAt y l :=
      (y : ComposableArrows _ _).map (homOfLE (Fin.zero_le l))
    rw [← hj, ← hk] at f
    exact (hanti' j k f).trans hk
  · refine iSup_le fun j => (Subcomplex.ofSimplex_le_iff _ _).2 fun l => ?_
    exact (ho (o j)).2 ⟨j, rfl⟩
  · intro d x y _ _ hxy _
    refine Star.simplex_ext fun l => hpos ?_
    exact (position_starTo x l).symm.trans ((congrArg (position · l) hxy).trans
      (position_starTo y l))

variable {s t : Set (Fin 3 × Fin 2)} (hanti : ∀ i j, e i ≤ e j → i = j) (hne : ∀ i, e i ≠ c)
  (hst : s ⊆ t) (hct : c ∈ t) (het : ∀ i, e i ∈ t)
  (hchain : ∀ a ∈ t, a ∉ s → ∀ b ∈ t, a ≤ b ∨ b ≤ a → b = c ∨ ∃ i, e i = b)

include hle hanti hne hst hct het hchain

/-- A star is added from its centre. -/
theorem extends_region_of_centre (hq : IsCoCartesianFibration q) (hs : ∀ i, e i ∉ s)
    (hcs : c ∈ s) : Extends q v (region s) (region t) :=
  extends_region (hle := hle) hanti hne hst hct het hchain (fun _ : Unit => none)
    (by
      rintro (_ | i)
      · exact iff_of_true hcs ⟨(), rfl⟩
      · exact iff_of_false (hs i.down) fun ⟨_, h⟩ => nomatch h)
    (fun _ _ _ => rfl) (Star.isStablyExtendable_centre hq _)

/-- A star with a partition at the centre is added from its leaves. -/
theorem extends_region_of_leaves [IsSymmetricMonoidal q] (hs : ∀ i, e i ∈ s) (hcs : c ∉ s)
    {m : FinPtd.{u}} (hm : v.app (op ⦋0⦌) ((starTo.{u} c e hle).app _ (Star.centre n)) =
      nerveEquiv.symm m)
    {k : Fin n → FinPtd.{u}} (α : ∀ i, m ⟶ k i)
    (hα : ∀ i, FinPtd.IsInert (α i)) (hpart : ∀ z, ∃! i, α i z ≠ none)
    (hα' : ∀ i, v.app (op ⦋1⦌) ((starTo.{u} c e hle).app _ (Star.rayEdge i).edge) =
      ComposableArrows.mk₁ (α i)) : Extends q v (region s) (region t) := by
  refine extends_region (hle := hle) hanti hne hst hct het hchain (fun i : Fin n => some ⟨i⟩)
    ?_ ?_ ?_
  · rintro (_ | i)
    · exact iff_of_false hcs fun ⟨_, h⟩ => nomatch h
    · exact iff_of_true (hs i.down) ⟨i.down, rfl⟩
  · exact fun _ _ f => (Star.eq_some_of_hom f).symm
  · have hend : ∀ i, v.app (op ⦋0⦌) ((starTo c e hle).app _ (Star.leaf i)) =
        nerveEquiv.symm (k i) := fun i => by
      rw [← (Star.rayEdge i).tgt_eq, δ_naturality_apply, δ_naturality_apply, hα' i]
      exact ComposableArrows.ext₀ rfl
    obtain ⟨F, hF, hE⟩ := IsSymmetricMonoidal.exists_partition (p := q) inferInstance
      (m := m.card) (k := fun i => (k i).card) (α := α) hα hpart
      (fun i => (Star.rayEdge i).map (starTo c e hle ≫ v)) hm hend hα'
    exact Star.isStablyExtendable_leaves IsSymmetricMonoidal.isCoCartesianFibration F hF hE

end Star

/-! ### The first corner -/

/-- A product of two simplices deforms onto its first corner. -/
theorem leftAnodyne_firstCorner (m k : ℕ) :
    leftAnodyne (SSet.const (X := (Δ[0] : SSet.{u})) (Y := (Δ[m] : SSet.{u}) ⊗ Δ[k])
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
  have := mono_of_point (SSet.const (X := (Δ[0] : SSet.{u})) (Y := (Δ[m] : SSet.{u}) ⊗ Δ[k])
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _)
    (lift (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ pullToZero m)
      (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ pullToZero k))
    (fst _ _) ?_ ?_ ?_
  · ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      exact (asOrderHom_pullToZero _ _ l).trans (if_pos rfl)
  · ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      exact (asOrderHom_pullToZero _ _ l).trans (if_neg (by decide : ¬ ((1 : Fin 2) = 0)))
  · ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      exact ((asOrderHom_pullToZero _ _ l).trans (ite_self _)).symm

/-! ### Squares of a nerve -/

/-- Maps to a nerve that agree on edges are equal. -/
theorem nerve_ext_of_edges {K : SSet.{u}} {C : Type u} [Category.{0} C] {f g : K ⟶ nerve C}
    (h : ∀ e : K _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  induction d using Opposite.rec with | _ d => ?_
  induction d using SimplexCategory.rec with | _ n => ?_
  have he : ∀ {i j : Fin (n + 1)} (hij : i ≤ j),
      (nerve C).map (SimplexCategory.mkOfLe i j hij).op (f.app _ x) =
        (nerve C).map (SimplexCategory.mkOfLe i j hij).op (g.app _ x) := fun {i j} hij =>
    (NatTrans.naturality_apply f _ x).symm.trans ((h _).trans (NatTrans.naturality_apply g _ x))
  refine CategoryTheory.Functor.ext
    (fun i => Functor.congr_obj (he (le_refl i)) 0) fun i j φ => ?_
  exact Functor.congr_hom (he (leOfHom φ)) (homOfLE (Fin.zero_le (1 : Fin 2)))

/-- The edge between comparable corners. -/
abbrev sideEdge {a b : Fin 2 × Fin 2} (h : a ≤ b) :
    Edge (unitSquareVertex.{u} a.1 a.2) (unitSquareVertex b.1 b.2) :=
  unitSquareEdge a.1 a.2 b.1 b.2 h.1 h.2

/-- A square of a nerve is given by a commutative square. -/
theorem exists_squareNerveMap_eq {C : Type u} [Category.{0} C]
    (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) ⟶ nerve C) :
    ∃ Φ : Fin 2 × Fin 2 ⥤ C, CoherentNerve.squareNerveMap Φ = v := by
  let Φ : Fin 2 × Fin 2 ⥤ C :=
    { obj := fun a => nerveEquiv (v.app _ (unitSquareVertex a.1 a.2))
      map := fun {a b} f => nerve.homEquiv ((sideEdge (leOfHom f)).map v)
      map_id := fun a => by
        refine Eq.trans (congrArg nerve.homEquiv (Edge.ext ?_)) (nerve.homEquiv_id _)
        refine Eq.trans ?_ (σ_naturality_apply v 0 _)
        refine congrArg (v.app _) (Prod.ext ?_ ?_) <;>
          exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
      map_comp := fun {a b c} f g => (nerve.homEquiv_comp (Edge.CompStruct.map (Edge.CompStruct.mk
        (stdSimplex.triangle a.1 b.1 c.1 (leOfHom f).1 (leOfHom g).1,
          stdSimplex.triangle a.2 b.2 c.2 (leOfHom f).2 (leOfHom g).2)
        (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
        (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
        (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))) v)).symm }
  refine ⟨Φ, nerve_ext_of_edges fun e => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ : ∃ a b, ∃ hab : a ≤ b, (sideEdge.{u} (a := a) (b := b) hab).edge = e :=
    ⟨(stdSimplex.asOrderHom e.1 0, stdSimplex.asOrderHom e.2 0),
      (stdSimplex.asOrderHom e.1 1, stdSimplex.asOrderHom e.2 1),
      ⟨(stdSimplex.asOrderHom e.1).monotone (Fin.zero_le _),
        (stdSimplex.asOrderHom e.2).monotone (Fin.zero_le _)⟩,
      Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)⟩
  refine (CoherentNerve.squareNerveMap_edge Φ a.1 a.2 b.1 b.2 hab.1 hab.2).trans ?_
  exact (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-! ### The square -/

/-- The chains of the square that avoid the first corner. -/
def corner : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, CoherentNerve.squareVertices x l ≠ (0, 0)}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

/-- The square is the left part of the grid. -/
def leftPart : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) ⟶ Grid :=
  lift (fst _ _ ≫ SSet.stdSimplex.map (SimplexCategory.mkHom
    ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_le_castSucc_iff.2 h⟩)) (snd _ _)

theorem position_leftPart {d : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d) (l : Fin (d.unop.len + 1)) :
    position (leftPart.app d x) l =
      ((stdSimplex.asOrderHom x.1 l).castSucc, stdSimplex.asOrderHom x.2 l) :=
  rfl

theorem mono_leftPart : Mono leftPart.{u} := by
  have : ∀ d, Mono (leftPart.{u}.app d) := fun d => (mono_iff_injective _).2 fun x y h =>
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => Fin.castSucc_injective _
        (congrArg Prod.fst (congrArg (position · l) h)))
      (congrArg Prod.snd h :)
  exact NatTrans.mono_of_mono_app _

/-- The image of the cospan in the grid. -/
theorem range_corner_leftPart :
    Subcomplex.range (corner.{u}.ι ≫ leftPart) =
      region {p | p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 0)} := by
  have key : ∀ p : Fin 2 × Fin 2, p ≠ (0, 0) ↔ ((p.1.castSucc, p.2) : Fin 3 × Fin 2) = (0, 1) ∨
      (p.1.castSucc, p.2) = (1, 1) ∨ (p.1.castSucc, p.2) = (1, 0) := by decide
  refine le_antisymm ?_ fun d x hx => ?_
  · rintro d _ ⟨x, rfl⟩ l
    exact (key _).1 (x.2 l)
  · have hlt : ∀ l, stdSimplex.asOrderHom x.1 l ≠ Fin.last 2 := fun l h => by
      rcases hx l with e | e | e <;> exact absurd (h.symm.trans (congrArg Prod.fst e)) (by decide)
    let y : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d :=
      (stdSimplex.objMk ⟨fun l => (stdSimplex.asOrderHom x.1 l).castPred (hlt l),
        fun a b h => Fin.castPred_le_castPred_iff.2
          ((stdSimplex.asOrderHom x.1).monotone h)⟩, x.2)
    have hy : leftPart.app d y = x := grid_ext fun l =>
      Prod.ext (Fin.castSucc_castPred _ (hlt l)) rfl
    refine ⟨⟨y, fun l => (key _).2 ?_⟩, hy⟩
    exact (position_leftPart y l).symm.trans (congrArg (position · l) hy) ▸ hx l

/-- A functor on the grid. -/
def gridMap (Φ : Fin 3 × Fin 2 ⥤ FinPtd.{u}) : Grid.{u} ⟶ NFin.{u} where
  app _ := ↾fun x => (show Monotone (position x) from fun _ _ => position_mono x).functor ⋙ Φ
  naturality _ _ _ := rfl

/-- The value at the end of a ray. -/
theorem gridMap_rayEdge (Φ : Fin 3 × Fin 2 ⥤ FinPtd.{u}) {n : ℕ} (c : Fin 3 × Fin 2)
    (e : Fin n → Fin 3 × Fin 2) (hle : ∀ i, c ≤ e i) (i : Fin n) :
    (gridMap Φ).app (op ⦋1⦌) ((starTo c e hle).app _ (Star.rayEdge i).edge) =
      ComposableArrows.mk₁ (Φ.map (homOfLE (hle i))) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The value at the centre. -/
theorem gridMap_centre (Φ : Fin 3 × Fin 2 ⥤ FinPtd.{u}) {n : ℕ} (c : Fin 3 × Fin 2)
    (e : Fin n → Fin 3 × Fin 2) (hle : ∀ i, c ≤ e i) :
    (gridMap Φ).app (op ⦋0⦌) ((starTo c e hle).app _ (Star.centre n)) =
      nerveEquiv.symm (Φ.obj c) :=
  ComposableArrows.ext₀ rfl

/-- The members that a map loses. -/
def lost {a b : FinPtd.{u}} (h : a ⟶ b) : Finset (Fin a.card) :=
  {z | h z = none}

/-- The map onto the lost members. -/
def toLost {a b : FinPtd.{u}} (h : a ⟶ b) : a ⟶ FinPtd.of.{u} (lost h).card :=
  fun z => if hz : z ∈ lost h then some (((lost h).orderIsoOfFin rfl).symm ⟨z, hz⟩) else none

theorem toLost_ne_none_iff {a b : FinPtd.{u}} (h : a ⟶ b) (z : Fin a.card) :
    toLost h z ≠ none ↔ h z = none := by
  have hmem : z ∈ lost h ↔ h z = none := by simp [lost]
  unfold toLost
  split <;> simp_all

theorem isInert_toLost {a b : FinPtd.{u}} (h : a ⟶ b) : FinPtd.IsInert (toLost h) := by
  intro l
  refine ⟨(lost h).orderEmbOfFin rfl l, ?_, fun z hz => ?_⟩
  · refine (dif_pos (Finset.orderEmbOfFin_mem _ _ _)).trans (congrArg some ?_)
    rw [OrderIso.symm_apply_eq]
    rfl
  · have hm : z ∈ lost h := by
      by_contra hm
      exact absurd ((dif_neg hm).symm.trans hz) nofun
    have := Option.some_inj.1 ((dif_pos hm).symm.trans hz)
    rw [OrderIso.symm_apply_eq] at this
    exact congrArg Subtype.val this

/-- The map to no members. -/
abbrev toNone (a : FinPtd.{u}) : a ⟶ FinPtd.of.{u} 0 := fun _ => none

theorem comp_toNone {a b : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ FinPtd.of.{u} 0) :
    f ≫ g = toNone a :=
  funext fun _ => @Subsingleton.elim (Option (Fin 0)) _ _ _

variable (Φ : Fin 2 × Fin 2 ⥤ FinPtd.{u})

/-- The side from the first corner to the right. -/
abbrev top : Φ.obj (0, 0) ⟶ Φ.obj (1, 0) :=
  Φ.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))

/-- The side from the first corner down. -/
abbrev down : Φ.obj (0, 0) ⟶ Φ.obj (0, 1) :=
  Φ.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))

/-- The side from the upper right corner down. -/
abbrev rightSide : Φ.obj (1, 0) ⟶ Φ.obj (1, 1) :=
  Φ.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))

/-- The side into the last corner from the left. -/
abbrev lastSide : Φ.obj (0, 1) ⟶ Φ.obj (1, 1) :=
  Φ.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))

/-- The diagonal. -/
abbrev diagonal : Φ.obj (0, 0) ⟶ Φ.obj (1, 1) :=
  Φ.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))

/-- The square with the members lost on its upper right side. -/
def completedChain : ComposableArrows (ComposableArrows FinPtd.{u} 1) 2 :=
  ComposableArrows.mk₂
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ (down Φ))
      (G := ComposableArrows.mk₁ (rightSide Φ))
      (top Φ) (lastSide Φ)
      ((Φ.map_comp _ _).symm.trans
        ((congrArg Φ.map (Subsingleton.elim _ _)).trans (Φ.map_comp _ _))))
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ (rightSide Φ))
      (G := ComposableArrows.mk₁ (toNone (FinPtd.of.{u} (lost (rightSide Φ)).card)))
      (toLost (rightSide Φ)) (toNone _)
      ((comp_toNone _ _).trans (comp_toNone _ _).symm))

/-- The completed square. -/
def completed : Fin 3 × Fin 2 ⥤ FinPtd.{u} where
  obj p := ((completedChain Φ).obj p.1).obj p.2
  map {a b} h := ((completedChain Φ).map (homOfLE (leOfHom h).1)).app a.2 ≫
    ((completedChain Φ).obj b.1).map (homOfLE (leOfHom h).2)
  map_id _ := by
    rw [(congrArg (completedChain Φ).map (Subsingleton.elim _ (𝟙 _))).trans
      ((completedChain Φ).map_id _), NatTrans.id_app, Category.id_comp]
    exact (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans (CategoryTheory.Functor.map_id _ _)
  map_comp {a b c} f g := by
    rw [(congrArg (completedChain Φ).map (Subsingleton.elim _
      (homOfLE (leOfHom f).1 ≫ homOfLE (leOfHom g).1))).trans ((completedChain Φ).map_comp _ _),
      NatTrans.comp_app, (congrArg ((completedChain Φ).obj c.1).map (Subsingleton.elim _
      (homOfLE (leOfHom f).2 ≫ homOfLE (leOfHom g).2))).trans (CategoryTheory.Functor.map_comp _ _ _),
      Category.assoc, Category.assoc, NatTrans.naturality_assoc]

/-- The left part of the completed square is the square. -/
theorem leftPart_gridMap_completed :
    leftPart ≫ gridMap (completed Φ) = CoherentNerve.squareNerveMap Φ := by
  let incl : Fin 2 × Fin 2 → Fin 3 × Fin 2 := fun p => (p.1.castSucc, p.2)
  have hincl : Monotone incl := fun _ _ h => ⟨Fin.castSucc_le_castSucc_iff.2 h.1, h.2⟩
  have e : leftPart ≫ gridMap (completed Φ) =
      CoherentNerve.squareNerveMap (hincl.functor ⋙ completed Φ) := rfl
  have hobj : ∀ p, (hincl.functor ⋙ completed Φ).obj p = Φ.obj p := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  rw [e]
  refine congrArg CoherentNerve.squareNerveMap (CoherentNerve.functor_ext_square hobj ?_ ?_ ?_ ?_)
  · intro h
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.comp_id _
  · intro h
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.id_comp _
  · intro h
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.id_comp _
  · intro h
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.comp_id _

variable {X : SSet.{u}} {q : X ⟶ NFin.{u}} [IsSymmetricMonoidal q]

variable {Φ}

/-- **CoCartesian sections over a square of inert maps that covers a set twice descend to the
cospan.** -/
theorem isStablyExtendable_corner (hf : FinPtd.IsInert (top Φ))
    (hg : FinPtd.IsInert (down Φ)) (hh : FinPtd.IsInert (rightSide Φ))
    (hcover : ∀ z, top Φ z ≠ none ∨ down Φ z ≠ none)
    (hdiag : ∀ z, diagonal Φ z ≠ none ↔
      top Φ z ≠ none ∧ down Φ z ≠ none) :
    IsStablyExtendable q corner Set.univ (CoherentNerve.squareNerveMap Φ) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let v := gridMap (completed Φ)
  let α := toLost (rightSide Φ)
  have hmap : ∀ {a b : Fin 3 × Fin 2} (h : a ≤ b), (completed Φ).map (homOfLE h) =
      ((completedChain Φ).map (homOfLE h.1)).app a.2 ≫
        ((completedChain Φ).obj b.1).map (homOfLE h.2) :=
    fun _ => rfl
  have hsplit : ∀ z, (top Φ ≫ α) z ≠ none ↔ down Φ z = none := by
    intro z
    have hd := hdiag z
    rw [show diagonal Φ = top Φ ≫ rightSide Φ from Φ.map_comp _ _] at hd
    change (top Φ z).bind α ≠ none ↔ _
    change (top Φ z).bind (rightSide Φ) ≠ none ↔ _ at hd
    have hc := hcover z
    cases hfz : top Φ z with
    | none =>
      rw [hfz] at hc
      exact iff_of_false (by simp) (hc.resolve_left (by simp))
    | some w =>
      rw [hfz, Option.bind_some] at hd
      rw [Option.bind_some, toLost_ne_none_iff]
      exact ⟨fun hw => by_contra fun hgz => hd.2 ⟨by simp, hgz⟩ hw,
        fun hgz => by_contra fun hw => (hd.1 hw).2 hgz⟩
  -- the first corner
  have h₀ : Extends q v (region {p | p = (0, 0)}) ⊤ := by
    have := mono_of_point (SSet.const (X := (Δ[0] : SSet.{u})) (Y := Grid.{u})
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))
    refine (congrArg (fun P => Extends q v P ⊤) ?_).mp
      ((descends_iff_extends hq).1 (descends_of_leftAnodyne hq (leftAnodyne_firstCorner 2 1) v))
    refine le_antisymm (fun d x hx l => ?_) fun d x hx => ?_
    · obtain ⟨y, rfl⟩ := hx
      rfl
    · exact ⟨(stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) |> (Δ[0] : SSet.{u}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op, grid_ext fun l => (hx l).symm⟩
  have hY₀ : Extends q v (region {p | p = (0, 0)})
      (region {p | p = (0, 0) ∨ p = (2, 0) ∨ p = (0, 1)}) :=
    extends_region_of_centre (c := (0, 0)) (e := ![(2, 0), (0, 1)]) (hle := by decide) (by decide)
      (by decide) (fun _ h => Or.inl h) (Or.inl rfl) (by simp [Fin.forall_fin_two])
      (by simp only [Set.mem_ofPred_eq]; decide) hq (by simp [Fin.forall_fin_two]) rfl
  have hY₁ : Extends q v (region {p | p = (2, 0) ∨ p = (0, 1)})
      (region {p | p = (0, 0) ∨ p = (2, 0) ∨ p = (0, 1)}) := by
    refine extends_region_of_leaves (c := (0, 0)) (e := ![(2, 0), (0, 1)]) (hle := by decide)
      (by decide) (by decide) (fun _ h => Or.inr h) (Or.inl rfl) (by simp [Fin.forall_fin_two])
      (by simp only [Set.mem_ofPred_eq]; decide) (by simp [Fin.forall_fin_two]) (by simp)
      (gridMap_centre _ _ _ _)
      (fun i => (completed Φ).map (homOfLE ((by decide : ∀ i, ((0, 0) : Fin 3 × Fin 2) ≤
        ![((2, 0) : Fin 3 × Fin 2), (0, 1)] i) i))) ?_ ?_ (fun i => gridMap_rayEdge _ _ _ _ i)
    · intro i
      fin_cases i
      · rw [hmap]
        exact (congrArg FinPtd.IsInert (Category.comp_id _)).mpr (hf.comp (isInert_toLost _))
      · rw [hmap]
        exact (congrArg FinPtd.IsInert (Category.id_comp _)).mpr hg
    · intro z
      have h0 : (completed Φ).map (homOfLE (show ((0, 0) : Fin 3 × Fin 2) ≤ (2, 0) by decide)) =
          top Φ ≫ α := (hmap _).trans (Category.comp_id _)
      have h1 : (completed Φ).map (homOfLE (show ((0, 0) : Fin 3 × Fin 2) ≤ (0, 1) by decide)) =
          down Φ := (hmap _).trans (Category.id_comp _)
      by_cases hz : down Φ z = none
      · refine ⟨0, ne_of_eq_of_ne (congrFun h0 z) ((hsplit z).2 hz), fun i hi => ?_⟩
        fin_cases i
        exacts [rfl, absurd ((congrFun h1 z).trans hz) hi]
      · refine ⟨1, ne_of_eq_of_ne (congrFun h1 z) hz, fun i hi => ?_⟩
        fin_cases i
        exacts [absurd ((hsplit z).1 (ne_of_eq_of_ne (congrFun h0 z).symm hi)) hz, rfl]
  have hK₁ : Extends q v (region {p | p = (2, 0) ∨ p = (0, 1)})
      (region {p | p = (2, 0) ∨ p = (0, 1) ∨ p = (1, 1)}) :=
    extends_region_of_centre (c := (0, 1)) (e := ![(1, 1)]) (hle := by decide) (by decide)
      (by decide) (fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) (Or.inr (Or.inl rfl))
      (by simp) (by simp only [Set.mem_ofPred_eq]; decide) hq (by simp) (Or.inr rfl)
  have hK₂ : Extends q v (region {p | p = (2, 0) ∨ p = (0, 1) ∨ p = (1, 1)})
      (region {p | p = (2, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 0)}) := by
    refine extends_region_of_leaves (c := (1, 0)) (e := ![(2, 0), (1, 1)]) (hle := by decide)
      (by decide) (by decide) (fun _ h => h.imp id fun h => h.imp id fun h => Or.inl h)
      (Or.inr (Or.inr (Or.inr rfl))) (by simp [Fin.forall_fin_two])
      (by simp only [Set.mem_ofPred_eq]; decide) (by simp [Fin.forall_fin_two]) (by simp)
      (gridMap_centre _ _ _ _)
      (fun i => (completed Φ).map (homOfLE ((by decide : ∀ i, ((1, 0) : Fin 3 × Fin 2) ≤
        ![((2, 0) : Fin 3 × Fin 2), (1, 1)] i) i))) ?_ ?_ (fun i => gridMap_rayEdge _ _ _ _ i)
    · intro i
      fin_cases i
      · rw [hmap]
        exact (congrArg FinPtd.IsInert (Category.comp_id _)).mpr (isInert_toLost _)
      · rw [hmap]
        exact (congrArg FinPtd.IsInert (Category.id_comp _)).mpr hh
    · intro z
      have h0 : (completed Φ).map (homOfLE (show ((1, 0) : Fin 3 × Fin 2) ≤ (2, 0) by decide)) =
          α := (hmap _).trans (Category.comp_id _)
      have h1 : (completed Φ).map (homOfLE (show ((1, 0) : Fin 3 × Fin 2) ≤ (1, 1) by decide)) =
          rightSide Φ := (hmap _).trans (Category.id_comp _)
      by_cases hz : rightSide Φ z = none
      · refine ⟨0, ne_of_eq_of_ne (congrFun h0 z) ((toLost_ne_none_iff _ z).2 hz), fun i hi => ?_⟩
        fin_cases i
        exacts [rfl, absurd ((congrFun h1 z).trans hz) hi]
      · refine ⟨1, ne_of_eq_of_ne (congrFun h1 z) hz, fun i hi => ?_⟩
        fin_cases i
        exacts [absurd ((toLost_ne_none_iff _ z).1 (ne_of_eq_of_ne (congrFun h0 z).symm hi)) hz,
          rfl]
  have hC : Extends q v (region {p | p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 0)})
      (region {p | p = (2, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 0)}) :=
    extends_region_of_centre (c := (1, 0)) (e := ![(2, 0)]) (hle := by decide) (by decide)
      (by decide) (fun _ h => Or.inr h) (Or.inr (Or.inr (Or.inr rfl)))
      (by simp) (by simp only [Set.mem_ofPred_eq]; decide) hq (by simp) (Or.inr (Or.inr rfl))
  have hleaves := hY₁.trans (hY₀.cancel hq h₀ fun _ _ _ => trivial)
  have hcorner := hC.trans ((hK₁.trans hK₂).cancel hq hleaves fun _ _ _ => trivial)
  -- back in the square
  have := mono_leftPart.{u}
  have : Mono (SSet.const (X := (Δ[0] : SSet.{u})) (Y := (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) ≫ leftPart) := mono_of_point _
  have hv := leftPart_gridMap_completed Φ
  have hsq : Descends q v leftPart := by
    refine Descends.of_comp_right
      (descends_of_leftAnodyne hq (leftAnodyne_firstCorner 1 1) (leftPart ≫ v)) ?_
    exact (congrArg (Descends q v) (SSet.const_comp _ _)).mpr
      (descends_of_leftAnodyne hq (leftAnodyne_firstCorner 2 1) v)
  have : Mono (corner.{u}.ι ≫ leftPart) := mono_comp _ _
  have h := hsq.of_comp_left ((descends_iff_extends hq).2
    (range_corner_leftPart.{u}.symm ▸ hcorner))
  rw [show leftPart ≫ v = CoherentNerve.squareNerveMap Φ from hv] at h
  exact (Subfunctor.range_ι corner.{u}) ▸
    extends_iff_isStablyExtendable.1 ((descends_iff_extends hq).1 h)

end FieldTheoryResults.DefectTriple.MemberSquare

end
