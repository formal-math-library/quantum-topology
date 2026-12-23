import Canon.Bridge.Proofs.InfinityCat.Directions.Cells
import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal
import Mathlib.CategoryTheory.Sites.Sieves

/-!
# Sections over unions of boxes

A box in a multi-simplex is the sieve of the maps whose values lie between two bounds in every
direction; it is empty or represented by a multi-simplex.  For an `E_n`-monoidal quasicategory
the sections over a union of boxes are the values at its unit cells, and so are those over the
quotient of two such unions at the cells of the first outside the second.

## Main results

* `Canon.EnMonoidalQuasicategory.hasCellSections_betweenAny`
* `Canon.EnMonoidalQuasicategory.hasCellSections_quotient`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k : MultiSimplex n}

/-- The diagram of sets of the maps in a sieve. -/
abbrev sieveSet (S : Sieve k) : (MultiSimplex n)ᵒᵖ ⥤ Type u :=
  S.functor ⋙ uliftFunctor.{u, 0}

/-- The inclusion of diagrams of sets of a smaller sieve. -/
abbrev sieveIncl {S T : Sieve k} (h : S ≤ T) : sieveSet.{u} S ⟶ sieveSet T :=
  Functor.whiskerRight (Sieve.natTransOfLe h) _

/-- The unit cells in a sieve. -/
abbrev CellsIn (S : Sieve k) : Type :=
  {c : Cell k // S (cellMap c)}

/-- A unit cell as an element of the diagram of sets of a sieve. -/
abbrev cellElement (S : Sieve k) (c : CellsIn S) : (sieveSet.{u} S).obj (op (one n)) :=
  ULift.up ⟨cellMap c.1, c.2⟩

theorem sieveSet_injective {S T : Sieve k} (h : S ≤ T) (a : (MultiSimplex n)ᵒᵖ) :
    Function.Injective ((sieveIncl.{u} h).app a) := fun _ _ e ↦
  ULift.ext _ _ (Subtype.ext (congrArg (fun x : (sieveSet.{u} T).obj a ↦ x.down.1) e :))

/-- Two sieves glue to their union along their intersection. -/
theorem isGlue_sup (S T : Sieve k) :
    IsGlue (sieveIncl.{u} (inf_le_left : S ⊓ T ≤ S)) (sieveIncl inf_le_right)
      (sieveIncl (le_sup_left : S ≤ S ⊔ T)) (sieveIncl le_sup_right) where
  w := rfl
  inj_i := sieveSet_injective _
  inj_q := sieveSet_injective _
  surj a w := by
    obtain ⟨⟨f, hf | hf⟩⟩ := w
    · exact .inl ⟨ULift.up ⟨f, hf⟩, rfl⟩
    · exact .inr ⟨ULift.up ⟨f, hf⟩, rfl⟩
  meet a x y e := by
    obtain ⟨⟨f, hf⟩⟩ := x
    obtain ⟨⟨g, hg⟩⟩ := y
    obtain rfl : f = g := congrArg (fun x : (sieveSet.{u} (S ⊔ T)).obj a ↦ x.down.1) e
    exact ⟨ULift.up ⟨f, hf, hg⟩, rfl⟩
  eq a x x' e := .inl (sieveSet_injective _ a e)

/-- The bounds of a box in every direction. -/
abbrev Bounds (n : ℕ) : Type := (Fin n → ℕ) × (Fin n → ℕ)

/-- The maps with values between the bounds. -/
def between (k : MultiSimplex n) (b : Bounds n) : Sieve k where
  arrows _ f := ∀ i v, b.1 i ≤ ((f i).toOrderHom v : ℕ) ∧ ((f i).toOrderHom v : ℕ) ≤ b.2 i
  downward_closed {_ _ _} hf g i v := hf i ((g i).toOrderHom v)

/-- The maps in one of the boxes of a list. -/
def betweenAny (k : MultiSimplex n) (L : List (Bounds n)) : Sieve k where
  arrows _ f := ∃ b ∈ L, between k b f
  downward_closed {_ _ _} hf g :=
    let ⟨b, hb, hf⟩ := hf
    ⟨b, hb, (between k b).downward_closed hf g⟩

/-- The bounds of the intersection of two boxes. -/
def meetBounds (b b' : Bounds n) : Bounds n :=
  (fun i ↦ max (b.1 i) (b'.1 i), fun i ↦ min (b.2 i) (b'.2 i))

theorem betweenAny_cons (b : Bounds n) (L : List (Bounds n)) :
    betweenAny k (b :: L) = between k b ⊔ betweenAny k L := by
  refine Sieve.ext fun Y f ↦ ?_
  simp [betweenAny, Sieve.union_apply]

theorem between_inf_betweenAny (b : Bounds n) (L : List (Bounds n)) :
    between k b ⊓ betweenAny k L = betweenAny k (L.map (meetBounds b)) := by
  refine Sieve.ext fun Y f ↦ ⟨?_, ?_⟩
  · rintro ⟨hb, b', hb', h⟩
    exact ⟨_, List.mem_map.2 ⟨b', hb', rfl⟩, fun i v ↦
      ⟨max_le (hb i v).1 (h i v).1, le_min (hb i v).2 (h i v).2⟩⟩
  · rintro ⟨_, hm, h⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hm
    exact ⟨fun i v ↦ ⟨(le_max_left _ _).trans (h i v).1, (h i v).2.trans (min_le_left _ _)⟩,
      b', hb', fun i v ↦
        ⟨(le_max_right _ _).trans (h i v).1, (h i v).2.trans (min_le_right _ _)⟩⟩

end MultiSimplex

open MultiSimplex

namespace EnMonoidalQuasicategory

variable {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) {k : MultiSimplex n}

/-- The sections over a representable diagram are the values at its unit cells. -/
theorem hasCellSections_cells (k : MultiSimplex n) :
    HasCellSections C.diagram (reprAt.{u} (op k))
      fun c : Cell k ↦ ULift.up (cellMap c).op :=
  hasCellSections_reprAt C.isQuasicategory _ (C.segal k)

/-- The sections over a box are the values at its unit cells. -/
theorem hasCellSections_between (b : Bounds n) :
    HasCellSections C.diagram (sieveSet.{u} (between k b)) (cellElement (between k b)) := by
  by_cases hb : ∀ i, b.1 i ≤ min (b.2 i) (k i).len
  swap
  · refine hasCellSections_of_isEmpty (fun a ↦ ⟨fun x ↦ hb fun i ↦ ?_⟩) _
    have h := x.down.2 i 0
    exact le_min (h.1.trans h.2) (h.1.trans (Nat.le_of_lt_succ ((x.down.1 i).toOrderHom 0).2))
  let hi : Fin n → ℕ := fun i ↦ min (b.2 i) (k i).len
  let k' : MultiSimplex n := fun i ↦ ⦋hi i - b.1 i⦌
  let incl : k' ⟶ k := fun i ↦ SimplexCategory.subinterval (b.1 i) _
    ((Nat.add_sub_cancel' (hb i)).le.trans (min_le_right _ _))
  have hincl : ∀ i (v : Fin (hi i - b.1 i + 1)),
      ((incl i).toOrderHom v : ℕ) = v + b.1 i := fun i v ↦ rfl
  have hmem : between k b incl := fun i v ↦ by
    have hv := v.2
    have := hb i
    rw [show ((incl i).toOrderHom v : ℕ) = v + b.1 i from rfl]
    simp only [k', SimplexCategory.len_mk, hi] at hv
    omega
  let fwd : reprAt.{u} (op k') ⟶ sieveSet (between k b) :=
    { app := fun a ↦ TypeCat.ofHom (X := (reprAt.{u} (op k')).obj a)
        (Y := (sieveSet.{u} (between k b)).obj a) fun g ↦
          ULift.up ⟨g.down.unop ≫ incl, (between k b).downward_closed hmem _⟩
      naturality := fun a a' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine ULift.ext _ _ (Subtype.ext ?_)
        show (g.unop ≫ x.down.unop) ≫ incl = g.unop ≫ x.down.unop ≫ incl
        exact Category.assoc _ _ _ }
  have hbij : ∀ a, Function.Bijective (fwd.app a) := by
    refine fun a ↦ ⟨fun x y e ↦ ?_, fun x ↦ ?_⟩
    · refine ULift.ext _ _ (Quiver.Hom.unop_inj ?_)
      have e' : x.down.unop ≫ incl = y.down.unop ≫ incl :=
        congrArg (fun z : (sieveSet.{u} (between k b)).obj a ↦ z.down.1) e
      funext i
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_))
      have := congrArg (fun z : a.unop ⟶ k ↦ ((z i).toOrderHom v : ℕ)) e'
      exact Nat.add_right_cancel this
    · obtain ⟨⟨f, hf⟩⟩ := x
      let g : a.unop ⟶ k' := fun i ↦ SimplexCategory.Hom.mk
        ⟨fun v ↦ ⟨((f i).toOrderHom v : ℕ) - b.1 i, by
          have := hf i v
          have := ((f i).toOrderHom v).2
          show _ < hi i - b.1 i + 1
          simp only [hi]
          omega⟩, fun v w h ↦ Nat.sub_le_sub_right ((f i).toOrderHom.monotone h) _⟩
      refine ⟨ULift.up g.op, ULift.ext _ _ (Subtype.ext ?_)⟩
      show g ≫ incl = f
      funext i
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_))
      exact Nat.sub_add_cancel (hf i v).1
  have : IsIso fwd := by
    have : ∀ a, IsIso (fwd.app a) := fun a ↦ (isIso_iff_bijective _).2 (hbij a)
    exact NatIso.isIso_of_isIso_app _
  have hcell : ∀ c : Cell k', between k b (cellMap c ≫ incl) := fun c ↦
    (between k b).downward_closed hmem _
  let shift : Cell k' → CellsIn (between k b) := fun c ↦
    ⟨fun i ↦ ⟨b.1 i + (c i : ℕ), by
      have := (c i).2
      have := hb i
      simp only [k', SimplexCategory.len_mk, hi] at *
      omega⟩, by
      refine Eq.mp (congrArg (fun f : one n ⟶ k ↦ between k b f) ?_) (hcell c)
      funext i
      exact SimplexCategory.mkOfSucc_subinterval_eq _ _ _ _⟩
  have hshift : Function.Bijective shift := by
    refine ⟨fun c c' e ↦ funext fun i ↦ Fin.ext ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · exact Nat.add_left_cancel (congrArg (fun z : CellsIn (between k b) ↦ (z.1 i : ℕ)) e)
    · refine ⟨fun i ↦ ⟨(c i : ℕ) - b.1 i, ?_⟩, Subtype.ext (funext fun i ↦ Fin.ext ?_)⟩
      · have h₀ : b.1 i ≤ (c i : ℕ) ∧ _ := hc i 0
        have h₁ : b.1 i ≤ (c i : ℕ) + 1 ∧ (c i : ℕ) + 1 ≤ b.2 i := hc i 1
        have := (c i).2
        show _ < hi i - b.1 i
        simp only [hi]
        omega
      · have h₀ : b.1 i ≤ (c i : ℕ) := (hc i 0).1
        exact Nat.add_sub_cancel' h₀
  refine (((C.hasCellSections_cells k').of_iso C.isQuasicategory (asIso fwd)
    (y := fun c ↦ ULift.up ⟨cellMap c ≫ incl, hcell c⟩) fun c ↦ rfl).reindex
      (Equiv.ofBijective shift hshift).symm fun c ↦ ?_)
  obtain ⟨c, rfl⟩ := (Equiv.ofBijective shift hshift).surjective c
  rw [Equiv.symm_apply_apply]
  refine ULift.ext _ _ (Subtype.ext (funext fun i ↦ ?_))
  exact SimplexCategory.mkOfSucc_subinterval_eq _ _ _ _

/-- The sections over a union are the values at its cells if this holds for the two parts and
their intersection. -/
theorem hasCellSections_sup {S T : Sieve k}
    (hST : HasCellSections C.diagram (sieveSet.{u} (S ⊓ T)) (cellElement (S ⊓ T)))
    (hS : HasCellSections C.diagram (sieveSet.{u} S) (cellElement S))
    (hT : HasCellSections C.diagram (sieveSet.{u} T) (cellElement T)) :
    HasCellSections C.diagram (sieveSet.{u} (S ⊔ T)) (cellElement (S ⊔ T)) := by
  classical
  let R : Type := {c : Cell k // S (cellMap c) ∧ ¬T (cellMap c)}
  let f : CellsIn (S ⊓ T) ⊕ R → CellsIn S :=
    Sum.elim (fun c ↦ ⟨c.1, c.2.1⟩) fun c ↦ ⟨c.1, c.2.1⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩) (⟨d, hd⟩ | ⟨d, hd⟩) e <;>
        obtain rfl : c = d := congrArg Subtype.val e
      · rfl
      · exact absurd hc.2 hd.2
      · exact absurd hd.2 hc.2
      · rfl
    · by_cases h : T (cellMap c)
      · exact ⟨.inl ⟨c, hc, h⟩, rfl⟩
      · exact ⟨.inr ⟨c, hc, h⟩, rfl⟩
  let g : CellsIn T ⊕ R → CellsIn (S ⊔ T) :=
    Sum.elim (fun c ↦ ⟨c.1, Or.inr c.2⟩) fun c ↦ ⟨c.1, Or.inl c.2.1⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩) (⟨d, hd⟩ | ⟨d, hd⟩) e <;>
        obtain rfl : c = d := congrArg Subtype.val e
      · rfl
      · exact absurd hc hd.2
      · exact absurd hd hc.2
      · rfl
    · by_cases h : T (cellMap c)
      · exact ⟨.inl ⟨c, h⟩, rfl⟩
      · exact ⟨.inr ⟨c, hc.resolve_right h, h⟩, rfl⟩
  have h := (isGlue_sup.{u} S T).hasCellSections C.isQuasicategory hST
    (x := fun c : R ↦ cellElement S ⟨c.1, c.2.1⟩)
    (hS.reindex (Equiv.ofBijective f hf) fun c ↦ by rcases c with c | c <;> rfl) hT
  refine h.reindex (Equiv.ofBijective g hg).symm fun c ↦ ?_
  obtain ⟨c | c, rfl⟩ := (Equiv.ofBijective g hg).surjective c <;>
    rw [Equiv.symm_apply_apply] <;> rfl

/-- The sections over a union of boxes are the values at its unit cells. -/
theorem hasCellSections_betweenAny (k : MultiSimplex n) (L : List (Bounds n)) :
    HasCellSections C.diagram (sieveSet.{u} (betweenAny k L)) (cellElement (betweenAny k L)) := by
  suffices h : ∀ m (L : List (Bounds n)), L.length = m →
      HasCellSections C.diagram (sieveSet.{u} (betweenAny k L)) (cellElement (betweenAny k L)) from
    h _ L rfl
  intro m
  induction m with
  | zero =>
    intro L hL
    obtain rfl : L = [] := List.length_eq_zero_iff.1 hL
    exact hasCellSections_of_isEmpty (fun a ↦ ⟨fun x ↦ by simpa [betweenAny] using x.down.2⟩) _
  | succ m ih =>
    rintro (_ | ⟨b, L⟩) hL
    · simp at hL
    · rw [betweenAny_cons]
      refine C.hasCellSections_sup ?_ (C.hasCellSections_between b) (ih L (by simpa using hL))
      rw [between_inf_betweenAny]
      exact ih _ (by simpa using hL)

end EnMonoidalQuasicategory

namespace MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} (S T : Sieve k)

open Classical in
/-- A map in the larger sieve, as an element of the quotient by the smaller one. -/
noncomputable def collapse {a : (MultiSimplex n)} (f : a ⟶ k) (hf : S f) :
    Option {f : a ⟶ k // S f ∧ ¬T f} :=
  if h : T f then none else some ⟨f, hf, h⟩

theorem collapse_eq_none {a : MultiSimplex n} {f : a ⟶ k} (hf : S f) (h : T f) :
    collapse S T f hf = none :=
  dif_pos h

theorem collapse_eq_some {a : MultiSimplex n} {f : a ⟶ k} (hf : S f) (h : ¬T f) :
    collapse S T f hf = some ⟨f, hf, h⟩ :=
  dif_neg h

/-- The quotient of the diagram of sets of a sieve by a smaller one. -/
noncomputable def quotientSet : (MultiSimplex n)ᵒᵖ ⥤ Type u where
  obj a := ULift (Option {f : a.unop ⟶ k // S f ∧ ¬T f})
  map g := ↾fun z ↦ ULift.up (z.down.bind fun f ↦
    collapse S T (g.unop ≫ f.1) (S.downward_closed f.2.1 _))
  map_id a := ConcreteCategory.hom_ext _ _ fun z ↦ by
    obtain ⟨_ | ⟨f, hf⟩⟩ := z
    · rfl
    · refine ULift.ext _ _ ?_
      show collapse S T (𝟙 _ ≫ f) (S.downward_closed hf.1 _) = some ⟨f, hf⟩
      rw [collapse_eq_some S T _ (by rw [Category.id_comp]; exact hf.2)]
      simp only [Category.id_comp]
  map_comp g g' := ConcreteCategory.hom_ext _ _ fun z ↦ by
    obtain ⟨_ | ⟨f, hf⟩⟩ := z
    · rfl
    · refine ULift.ext _ _ ?_
      show collapse S T ((g ≫ g').unop ≫ f) (S.downward_closed hf.1 _) =
        (collapse S T (g.unop ≫ f) (S.downward_closed hf.1 _)).bind _
      by_cases h : T (g.unop ≫ f)
      · rw [collapse_eq_none S T _ h, collapse_eq_none S T _ (by
          rw [unop_comp, Category.assoc]; exact T.downward_closed h _)]
        rfl
      · rw [collapse_eq_some S T _ h]
        show _ = collapse S T (g'.unop ≫ g.unop ≫ f)
          (S.downward_closed (S.downward_closed hf.1 _) _)
        congr 1

/-- The projection to the quotient. -/
noncomputable def quotientMap : sieveSet.{u} S ⟶ quotientSet.{u} S T where
  app a := ↾fun x ↦ ULift.up (collapse S T x.down.1 x.down.2)
  naturality a a' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain ⟨⟨f, hf⟩⟩ := x
    refine ULift.ext _ _ ?_
    show collapse S T (g.unop ≫ f) (S.downward_closed hf _) = (collapse S T f hf).bind _
    by_cases h : T f
    · rw [collapse_eq_none S T _ h, collapse_eq_none S T _ (T.downward_closed h _)]
      rfl
    · rw [collapse_eq_some S T _ h]
      rfl

/-- The one-point diagram of sets. -/
abbrev pointSet (n : ℕ) : (MultiSimplex n)ᵒᵖ ⥤ Type u :=
  (Functor.const _).obj PUnit.{u + 1}

/-- The base point of the quotient. -/
noncomputable def basePoint : pointSet.{u} n ⟶ quotientSet.{u} S T where
  app a := ↾fun _ ↦ ULift.up none

variable {S T}

/-- The quotient is glued from the larger sieve and a point. -/
theorem isGlue_quotient (hTS : T ≤ S) :
    IsGlue (sieveIncl.{u} hTS) { app := fun a ↦ ↾fun _ ↦ PUnit.unit } (quotientMap S T)
      (basePoint S T) where
  w := by
    refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact ULift.ext _ _ (collapse_eq_none S T (hTS _ x.down.2) x.down.2)
  inj_i := sieveSet_injective _
  inj_q a _ _ _ := rfl
  surj a w := by
    obtain ⟨_ | ⟨f, hf⟩⟩ := w
    · exact .inr ⟨PUnit.unit, rfl⟩
    · exact .inl ⟨ULift.up ⟨f, hf.1⟩, ULift.ext _ _ (collapse_eq_some S T hf.1 hf.2)⟩
  meet a x y e := by
    obtain ⟨⟨f, hf⟩⟩ := x
    by_cases h : T f
    · exact ⟨ULift.up ⟨f, h⟩, rfl⟩
    · have e' : collapse S T f hf = none := congrArg ULift.down e
      rw [collapse_eq_some S T hf h] at e'
      exact absurd e' (Option.some_ne_none _)
  eq a x x' e := by
    obtain ⟨⟨f, hf⟩⟩ := x
    obtain ⟨⟨f', hf'⟩⟩ := x'
    have e' : collapse S T f hf = collapse S T f' hf' := congrArg ULift.down e
    by_cases h : T f <;> by_cases h' : T f'
    · exact .inr ⟨ULift.up ⟨f, h⟩, ULift.up ⟨f', h'⟩, rfl, rfl, rfl⟩
    · rw [collapse_eq_none S T _ h, collapse_eq_some S T _ h'] at e'
      exact absurd e'.symm (Option.some_ne_none _)
    · rw [collapse_eq_none S T _ h', collapse_eq_some S T _ h] at e'
      exact absurd e' (Option.some_ne_none _)
    · rw [collapse_eq_some S T _ h, collapse_eq_some S T _ h', Option.some_inj] at e'
      exact .inl (ULift.ext _ _ (Subtype.ext (congrArg Subtype.val e' :)))

/-- The unit cells of a sieve outside a smaller one. -/
abbrev CellsOutside (S T : Sieve k) : Type :=
  {c : Cell k // S (cellMap c) ∧ ¬T (cellMap c)}

/-- A unit cell outside the smaller sieve as an element of the quotient. -/
noncomputable abbrev quotientCell (c : CellsOutside S T) :
    (quotientSet.{u} S T).obj (op (one n)) :=
  ULift.up (some ⟨cellMap c.1, c.2⟩)

end MultiSimplex

namespace EnMonoidalQuasicategory

variable {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) {k : MultiSimplex n}

/-- The sections over the quotient of two unions of boxes are the values at the cells of the
first outside the second. -/
theorem hasCellSections_quotient (hn : 0 < n) {S T : Sieve k} (hTS : T ≤ S)
    (hS : ∃ L, S = betweenAny k L) (hT : ∃ L, T = betweenAny k L) :
    HasCellSections C.diagram (quotientSet.{u} S T) (quotientCell (S := S) (T := T)) := by
  classical
  let z : MultiSimplex n := fun _ ↦ ⦋0⦌
  have : IsEmpty (Cell z) := ⟨fun c ↦ (c ⟨0, hn⟩).elim0⟩
  let e : reprAt.{u} (op z) ≅ pointSet n := NatIso.ofComponents fun a ↦ Equiv.toIso
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ULift.up (Quiver.Hom.op fun i ↦ SimplexCategory.const _ _ 0)
      left_inv := fun x ↦ ULift.ext _ _ (Quiver.Hom.unop_inj
        (funext fun i ↦ SimplexCategory.isTerminalZero.hom_ext _ _))
      right_inv := fun _ ↦ rfl }
  have hQ : HasCellSections C.diagram (pointSet.{u} n) fun _ : Cell z ↦ PUnit.unit :=
    (C.hasCellSections_cells z).of_iso C.isQuasicategory e fun c ↦ rfl
  obtain ⟨LS, rfl⟩ := hS
  obtain ⟨LT, rfl⟩ := hT
  let f : CellsIn (betweenAny k LT) ⊕ CellsOutside (betweenAny k LS) (betweenAny k LT) →
      CellsIn (betweenAny k LS) :=
    Sum.elim (fun c ↦ ⟨c.1, hTS _ c.2⟩) fun c ↦ ⟨c.1, c.2.1⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩) (⟨d, hd⟩ | ⟨d, hd⟩) h <;>
        obtain rfl : c = d := congrArg Subtype.val h
      · rfl
      · exact absurd hc hd.2
      · exact absurd hd hc.2
      · rfl
    · by_cases h : betweenAny k LT (cellMap c)
      · exact ⟨.inl ⟨c, h⟩, rfl⟩
      · exact ⟨.inr ⟨c, hc, h⟩, rfl⟩
  have h := (isGlue_quotient.{u} hTS).hasCellSections C.isQuasicategory
    (C.hasCellSections_betweenAny k LT)
    (x := fun c : CellsOutside (betweenAny k LS) (betweenAny k LT) ↦ cellElement _ ⟨c.1, c.2.1⟩)
    ((C.hasCellSections_betweenAny k LS).reindex (Equiv.ofBijective f hf)
      fun c ↦ by rcases c with c | c <;> rfl) hQ
  refine h.reindex (Equiv.emptySum _ _).symm fun c ↦ ?_
  exact ULift.ext _ _ (collapse_eq_some _ _ c.2.1 c.2.2)

end EnMonoidalQuasicategory

end Canon
