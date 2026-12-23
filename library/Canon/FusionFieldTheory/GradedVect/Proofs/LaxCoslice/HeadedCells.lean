/-
Extensions of shifted cells with a given first column.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Restrict
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Undercategory
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Shifted cells with a given first column

In an injectively fibrant diagram `M` the shifted cells whose first column is a given point form
an injectively fibrant diagram. A map `P ⟶ onLevels shiftLevels ⋙ M` with this first column is
the same as a map to `M` from the free headed diagram on `P`: at an index whose first multi-index
is `[m]` it is one point, for the families that stay at the head, and one copy of
`P [m - j]` for each of the cuts `j ≤ m`.

## Main definitions

* `FusionFieldTheory.Codiagonal.Headed.free`: the free headed diagram.

## Main results

* `FusionFieldTheory.Codiagonal.exists_headed_extension`: extension along trivial cofibrations.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.Local (Index)

noncomputable section

namespace FusionFieldTheory.Codiagonal.Headed

variable {d₀ d d' e : Index 2}

/-- The first component of an operator out of shifted cells. -/
abbrev zeroPart (k : (onLevels shiftLevels).obj d₀ ⟶ d) :
    d.2.unop 0 ⟶ shiftUp.obj (d₀.2.unop 0) :=
  k.2.unop 0

/-- An operator which avoids the adjoined vertex. -/
def NoHead (k : (onLevels shiftLevels).obj d₀ ⟶ d) : Prop :=
  ∀ i, (zeroPart k).toOrderHom i ≠ 0

/-- An operator with the adjoined vertex collapsed onto the first one. -/
def dropHead (k : (onLevels shiftLevels).obj d₀ ⟶ d) : d₀ ⟶ d :=
  (k.1, Quiver.Hom.op fun
    | 0 => zeroPart k ≫ SimplexCategory.σ 0
    | 1 => k.2.unop 1)

/-- Precomposing with a shifted operator does not change whether the head is avoided. -/
theorem noHead_map_comp {d₁ : Index 2} (ψ : d₁ ⟶ d₀) (k : (onLevels shiftLevels).obj d₀ ⟶ d) :
    NoHead ((onLevels shiftLevels).map ψ ≫ k) ↔ NoHead k := by
  refine forall_congr' fun i ↦ not_congr ?_
  change (shiftUp.map (ψ.2.unop 0)).toOrderHom ((zeroPart k).toOrderHom i) = 0 ↔ _
  generalize (zeroPart k).toOrderHom i = p
  induction p using Fin.cases with
  | zero => exact iff_of_true rfl rfl
  | succ p => exact iff_of_false (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)

/-- The first degeneracy sends a successor back to its predecessor. -/
theorem σ_zero_succ {a : SimplexCategory} (p : Fin (a.len + 1)) :
    (SimplexCategory.σ (n := a.len) 0).toOrderHom p.succ = p :=
  Fin.predAbove_zero_succ

/-- Off the adjoined vertex the first degeneracy commutes with the shift. -/
theorem shift_σ {a b c : SimplexCategory} (g : c ⟶ shiftUp.obj a) (θ : a ⟶ b)
    (h : ∀ q, g.toOrderHom q ≠ 0) :
    (g ≫ shiftUp.map θ) ≫ SimplexCategory.σ (n := b.len) 0 =
      (g ≫ SimplexCategory.σ (n := a.len) 0) ≫ θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
  obtain ⟨p, hp⟩ := Fin.exists_succ_eq.2 (h q)
  change (SimplexCategory.σ (n := b.len) 0).toOrderHom
      ((shiftUp.map θ).toOrderHom (g.toOrderHom q)) =
    θ.toOrderHom ((SimplexCategory.σ (n := a.len) 0).toOrderHom (g.toOrderHom q))
  rw [← hp]
  exact (σ_zero_succ _).trans (congrArg θ.toOrderHom (σ_zero_succ p)).symm

/-- Off the head, collapsing commutes with a shifted operator in front. -/
theorem dropHead_map_comp {d₁ : Index 2} (ψ : d₁ ⟶ d₀) (k : (onLevels shiftLevels).obj d₀ ⟶ d)
    (h : NoHead k) : dropHead ((onLevels shiftLevels).map ψ ≫ k) = ψ ≫ dropHead k := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · exact shift_σ (zeroPart k) (ψ.2.unop 0) h
  · rfl

variable (P : Index 2 ⥤ SSet.{0})

/-- The partial families of elements of `P` under an index. -/
abbrev Fam (e : Index 2) (l : SimplexCategoryᵒᵖ) : Type :=
  ∀ d : Index 2, (e ⟶ d) → Option ((P.obj d).obj l)

variable {P} {l l' : SimplexCategoryᵒᵖ}

open Classical in
/-- The family of an element pushed along an operator out of its shift. -/
def rep (h : (onLevels shiftLevels).obj d₀ ⟶ e) (x : (P.obj d₀).obj l) : Fam P e l :=
  fun _ φ ↦ if NoHead (h ≫ φ) then some ((P.map (dropHead (h ≫ φ))).app l x) else none

/-- A shifted operator in front of a pushed element acts on the element. -/
theorem rep_map_comp {d₁ : Index 2} (ψ : d₁ ⟶ d₀) (h : (onLevels shiftLevels).obj d₀ ⟶ e)
    (x : (P.obj d₁).obj l) :
    rep ((onLevels shiftLevels).map ψ ≫ h) x = rep h ((P.map ψ).app l x) := by
  classical
  funext d φ
  rw [rep, rep, Category.assoc]
  by_cases hk : NoHead (h ≫ φ)
  · rw [if_pos ((noHead_map_comp ψ _).2 hk), if_pos hk, dropHead_map_comp ψ _ hk]
    refine congrArg some ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_comp ψ _) l) x
  · rw [if_neg (fun hk' ↦ hk ((noHead_map_comp ψ _).1 hk')), if_neg hk]

/-- Pushing a family along an operator composes the operators. -/
theorem rep_push (h : (onLevels shiftLevels).obj d₀ ⟶ e) {e' : Index 2} (θ : e ⟶ e')
    (x : (P.obj d₀).obj l) :
    (fun d φ ↦ rep h x d (θ ≫ φ)) = rep (h ≫ θ) x := by
  funext d φ
  exact (congrArg (fun k ↦ @ite _ (NoHead k) (Classical.propDecidable _)
    (some ((P.map (dropHead k)).app l x)) none) (Category.assoc h θ φ)).symm

/-- Pushed elements are natural in the simplicial degree. -/
theorem rep_map (h : (onLevels shiftLevels).obj d₀ ⟶ e) (a : l ⟶ l') (x : (P.obj d₀).obj l) :
    (fun d φ ↦ (rep h x d φ).map ((P.obj d).map a)) = rep h ((P.obj d₀).map a x) := by
  funext d φ
  simp only [rep]
  split_ifs with hk
  · exact congrArg some
      (ConcreteCategory.congr_hom ((P.map (dropHead (h ≫ φ))).naturality a) x).symm
  · rfl

/-- The families which come from one element, and the empty one. -/
abbrev Elem (P : Index 2 ⥤ SSet.{0}) (e : Index 2) (l : SimplexCategoryᵒᵖ) : Type :=
  {F : Fam P e l //
    (F = fun _ _ ↦ none) ∨ ∃ d₀ : Index 2, ∃ h x, F = rep (d₀ := d₀) h x}

/-- The free headed diagram on `P`. -/
def free (P : Index 2 ⥤ SSet.{0}) : Index 2 ⥤ SSet.{0} where
  obj e :=
    { obj := Elem P e
      map := fun {l l'} a ↦ ↾fun F ↦ ⟨fun d φ ↦ (F.1 d φ).map ((P.obj d).map a), by
        rcases F.2 with hF | ⟨d₀, h, x, hF⟩
        · exact Or.inl (by rw [hF]; rfl)
        · exact Or.inr ⟨d₀, h, (P.obj d₀).map a x, by rw [hF, rep_map]⟩⟩
      map_id := fun l ↦ ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext (funext fun d ↦
        funext fun φ ↦ by cases h : F.1 d φ <;> simp [h])
      map_comp := fun a b ↦ ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext (funext fun d ↦
        funext fun φ ↦ by cases h : F.1 d φ <;> simp [h]) }
  map {e e'} θ :=
    { app := fun l ↦ ↾fun F ↦ ⟨fun d φ ↦ F.1 d (θ ≫ φ), by
        rcases F.2 with hF | ⟨d₀, h, x, hF⟩
        · exact Or.inl (by rw [hF])
        · exact Or.inr ⟨d₀, h ≫ θ, x, by rw [hF, rep_push]⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id e := by
    refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
    exact Subtype.ext (funext fun d ↦ funext fun φ ↦ congrArg (F.1 d) (Category.id_comp φ))
  map_comp θ θ' := by
    refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
    exact Subtype.ext (funext fun d ↦ funext fun φ ↦ congrArg (F.1 d) (Category.assoc θ θ' φ))

/-- The empty family. -/
def head (P : Index 2 ⥤ SSet.{0}) (e : Index 2) (l : SimplexCategoryᵒᵖ) :
    ((free P).obj e).obj l :=
  ⟨fun _ _ ↦ none, Or.inl rfl⟩

/-- The element of the free diagram of an operator and an element. -/
def element (h : (onLevels shiftLevels).obj d₀ ⟶ e) (x : (P.obj d₀).obj l) :
    ((free P).obj e).obj l :=
  ⟨rep h x, Or.inr ⟨d₀, h, x, rfl⟩⟩

/-- A point of the free diagram is the head or comes from an element. -/
theorem eq_head_or_element (F : ((free P).obj e).obj l) :
    F = head P e l ∨ ∃ d₀ : Index 2, ∃ h x, F = element (d₀ := d₀) h x := by
  rcases F.2 with hF | ⟨d₀, h, x, hF⟩
  · exact Or.inl (Subtype.ext hF)
  · exact Or.inr ⟨d₀, h, x, Subtype.ext hF⟩

/-- The free diagram acts on elements by composing the operators. -/
theorem map_element {e' : Index 2} (θ : e ⟶ e') (h : (onLevels shiftLevels).obj d₀ ⟶ e)
    (x : (P.obj d₀).obj l) :
    ((free P).map θ).app l (element h x) = element (h ≫ θ) x :=
  Subtype.ext (rep_push h θ x)

/-- An element along a shifted operator is the moved element. -/
theorem element_map_comp {d₁ : Index 2} (ψ : d₁ ⟶ d₀)
    (h : (onLevels shiftLevels).obj d₀ ⟶ e) (x : (P.obj d₁).obj l) :
    element ((onLevels shiftLevels).map ψ ≫ h) x = element h ((P.map ψ).app l x) :=
  Subtype.ext (rep_map_comp ψ h x)

/-- Simplicial operators act on elements inside. -/
theorem obj_map_element (h : (onLevels shiftLevels).obj d₀ ⟶ e) (a : l ⟶ l')
    (x : (P.obj d₀).obj l) :
    ((free P).obj e).map a (element h x) = element h ((P.obj d₀).map a x) :=
  Subtype.ext (rep_map h a x)

/-! ### Cuts -/

variable (e : Index 2)

/-- The index of the vertices from `j` on. -/
abbrev cutObj (j : Fin ((e.2.unop 0).len + 1)) : Index 2 :=
  (e.1, op (pairIndex ⦋(e.2.unop 0).len - j.1⦌ (e.2.unop 1)))

/-- The vertices below `j` go to the head, the others keep their order. -/
def cutHom (j : Fin ((e.2.unop 0).len + 1)) : (onLevels shiftLevels).obj (cutObj e j) ⟶ e :=
  (𝟙 e.1, Quiver.Hom.op fun
    | 0 => SimplexCategory.Hom.mk
      ⟨fun i ↦ (⟨i.1 + 1 - j.1, by
          have := i.isLt
          change i.1 < (e.2.unop 0).len + 1 at this
          omega⟩ : Fin ((e.2.unop 0).len - j.1 + 2)),
        fun a b h ↦ Fin.le_def.2 (by
          have := Fin.le_def.1 h
          dsimp only
          omega)⟩
    | 1 => 𝟙 (e.2.unop 1))

/-- The vertices from `j` on. -/
def upper (j : Fin ((e.2.unop 0).len + 1)) : e ⟶ cutObj e j :=
  (𝟙 e.1, Quiver.Hom.op fun
    | 0 => SimplexCategory.Hom.mk
      ⟨fun i ↦ (⟨i.1 + j.1, by
          have := i.isLt
          have := j.isLt
          change i.1 < (e.2.unop 0).len - j.1 + 1 at *
          omega⟩ : Fin ((e.2.unop 0).len + 1)),
        fun a b h ↦ Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 h) _)⟩
    | 1 => 𝟙 (e.2.unop 1))

/-- The cut at `j` avoids the head on the vertices from `k` on exactly when `j ≤ k`. -/
theorem noHead_cutHom_upper {j k : Fin ((e.2.unop 0).len + 1)} :
    NoHead (cutHom e j ≫ upper e k) ↔ j ≤ k := by
  constructor
  · intro h
    have h₀ := Fin.val_ne_iff.2 (h 0)
    change ((0 : ℕ) + k.1) + 1 - j.1 ≠ 0 at h₀
    exact Fin.le_def.2 (by omega)
  · intro h i hi
    have h₀ : (i.1 + k.1) + 1 - j.1 = 0 := congrArg Fin.val hi
    have := Fin.le_def.1 h
    omega

/-- On its own vertices the cut at `j` collapses to the identity. -/
theorem dropHead_cutHom_upper (j : Fin ((e.2.unop 0).len + 1)) :
    dropHead (cutHom e j ≫ upper e j) = 𝟙 (cutObj e j) := by
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    have hq : (zeroPart (cutHom e j ≫ upper e j)).toOrderHom q = q.succ :=
      Fin.ext (by change q.1 + j.1 + 1 - j.1 = q.1 + 1; omega)
    exact (congrArg (SimplexCategory.σ (n := (e.2.unop 0).len - j.1) 0).toOrderHom hq).trans
      (σ_zero_succ _)
  · exact Category.id_comp (𝟙 (e.2.unop 1))

variable {e}

/-- An operator that does not stay at the head factors through one of the cuts. -/
theorem exists_cut (h : (onLevels shiftLevels).obj d₀ ⟶ e)
    (hh : ∃ i, (zeroPart h).toOrderHom i ≠ 0) :
    ∃ j, ∃ ψ : d₀ ⟶ cutObj e j, (onLevels shiftLevels).map ψ ≫ cutHom e j = h := by
  classical
  let S := Finset.univ.filter fun i ↦ (zeroPart h).toOrderHom i ≠ 0
  have hS : S.Nonempty := hh.imp fun i hi ↦ by simp [S, hi]
  let j := S.min' hS
  have hj : (zeroPart h).toOrderHom j ≠ 0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hlt : ∀ i < j, (zeroPart h).toOrderHom i = 0 := fun i hi ↦ by_contra fun hne ↦
    absurd (S.min'_le i (by simp [S, hne])) (not_le.2 hi)
  refine ⟨j, dropHead (h ≫ upper e j), Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))⟩
  · exact (Category.comp_id _).trans (Category.comp_id _)
  fin_cases i
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    change (shiftUp.map (zeroPart (h ≫ upper e j) ≫ SimplexCategory.σ 0)).toOrderHom
      ((zeroPart (cutHom e j)).toOrderHom i) = (zeroPart h).toOrderHom i
    by_cases hi : i < j
    · have h₀ : (zeroPart (cutHom e j)).toOrderHom i = 0 :=
        Fin.ext (by change i.1 + 1 - j.1 = 0; omega)
      rw [h₀, hlt i hi]
      rfl
    · have hle : j.1 ≤ i.1 := Fin.le_def.1 (not_lt.1 hi)
      let q : Fin ((e.2.unop 0).len - j.1 + 1) := ⟨i.1 - j.1, by
        have := i.isLt
        change i.1 < (e.2.unop 0).len + 1 at this
        omega⟩
      have h₀ : (zeroPart (cutHom e j)).toOrderHom i = q.succ :=
        Fin.ext (by change i.1 + 1 - j.1 = i.1 - j.1 + 1; omega)
      have hi₀ : (zeroPart h).toOrderHom i ≠ 0 := fun h0 ↦
        hj (le_antisymm (h0 ▸ (zeroPart h).toOrderHom.monotone (not_lt.1 hi)) (Fin.zero_le _))
      obtain ⟨p, hp⟩ := Fin.exists_succ_eq.2 hi₀
      have hq : (zeroPart (h ≫ upper e j)).toOrderHom q = p.succ :=
        (congrArg (zeroPart h).toOrderHom
          (Fin.ext (by change i.1 - j.1 + j.1 = i.1; omega))).trans hp.symm
      rw [h₀, ← hp]
      exact congrArg Fin.succ
        ((congrArg (SimplexCategory.σ (n := (d₀.2.unop 0).len) 0).toOrderHom hq).trans
          (σ_zero_succ _))
  · exact (Category.id_comp (𝟙 (e.2.unop 1) ≫ h.2.unop 1)).trans
      (Category.id_comp (h.2.unop 1))

/-- An element along an operator which stays at the head is the head. -/
theorem element_eq_head (h : (onLevels shiftLevels).obj d₀ ⟶ e)
    (hh : ∀ i, (zeroPart h).toOrderHom i = 0) (x : (P.obj d₀).obj l) :
    element h x = head P e l := by
  classical
  refine Subtype.ext (funext fun d ↦ funext fun φ ↦ if_neg fun hk ↦ hk 0 ?_)
  exact hh _

/-- A point of the free diagram is the head or lies on one of the cuts. -/
theorem eq_head_or_cut (F : ((free P).obj e).obj l) :
    F = head P e l ∨ ∃ j y, F = element (cutHom e j) y := by
  rcases eq_head_or_element F with hF | ⟨d₀, h, x, rfl⟩
  · exact Or.inl hF
  by_cases hh : ∃ i, (zeroPart h).toOrderHom i ≠ 0
  · obtain ⟨j, ψ, hψ⟩ := exists_cut h hh
    exact Or.inr ⟨j, (P.map ψ).app l x, by rw [← element_map_comp, hψ]⟩
  · exact Or.inl (element_eq_head h (by simpa using hh) x)

/-- No point on a cut is the head. -/
theorem element_cut_ne_head (j : Fin ((e.2.unop 0).len + 1)) (y : (P.obj (cutObj e j)).obj l) :
    element (cutHom e j) y ≠ head P e l := fun h ↦ by
  classical
  have h' := congrFun (congrFun (congrArg Subtype.val h) _) (upper e j)
  exact Option.some_ne_none _ ((if_pos ((noHead_cutHom_upper e).2 le_rfl)).symm.trans h')

/-- A point on a cut determines the cut and the element. -/
theorem element_cut_injective {j k : Fin ((e.2.unop 0).len + 1)}
    {y : (P.obj (cutObj e j)).obj l} {y' : (P.obj (cutObj e k)).obj l}
    (h : element (cutHom e j) y = element (cutHom e k) y') :
    (⟨j, y⟩ : Σ j, (P.obj (cutObj e j)).obj l) = ⟨k, y'⟩ := by
  classical
  have hjk : ∀ {j k : Fin ((e.2.unop 0).len + 1)} {y : (P.obj (cutObj e j)).obj l}
      {y' : (P.obj (cutObj e k)).obj l},
      element (cutHom e j) y = element (cutHom e k) y' → j ≤ k := fun {j k y y'} h ↦ by
    by_contra hlt
    have h' := congrFun (congrFun (congrArg Subtype.val h) _) (upper e k)
    change rep _ y _ _ = rep _ y' _ _ at h'
    rw [rep, rep, if_neg (fun h ↦ hlt ((noHead_cutHom_upper e).1 h)),
      if_pos ((noHead_cutHom_upper e).2 le_rfl)] at h'
    exact Option.some_ne_none _ h'.symm
  obtain rfl : j = k := le_antisymm (hjk h) (hjk h.symm)
  have h' := congrFun (congrFun (congrArg Subtype.val h) _) (upper e j)
  change rep _ y _ _ = rep _ y' _ _ at h'
  rw [rep, rep, if_pos ((noHead_cutHom_upper e).2 le_rfl),
    if_pos ((noHead_cutHom_upper e).2 le_rfl), dropHead_cutHom_upper] at h'
  simpa using h'

open Classical in
/-- A function on the free diagram, given at the head and on each cut. -/
def elim {α : Sort*} (a : α) (f : ∀ j, (P.obj (cutObj e j)).obj l → α)
    (F : ((free P).obj e).obj l) : α :=
  if h : ∃ j y, F = element (cutHom e j) y then f h.choose h.choose_spec.choose else a

/-- A function given on the pieces takes its given value at the head. -/
theorem elim_head {α : Sort*} (a : α) (f : ∀ j, (P.obj (cutObj e j)).obj l → α) :
    elim a f (head P e l) = a :=
  dif_neg fun ⟨j, y, h⟩ ↦ element_cut_ne_head j y h.symm

/-- A function given on the pieces takes its given value on each cut. -/
theorem elim_cut {α : Sort*} (a : α) (f : ∀ j, (P.obj (cutObj e j)).obj l → α)
    (j : Fin ((e.2.unop 0).len + 1)) (y : (P.obj (cutObj e j)).obj l) :
    elim a f (element (cutHom e j) y) = f j y := by
  have h : ∃ k z, element (cutHom e j) y = element (cutHom e k) z := ⟨j, y, rfl⟩
  refine (dif_pos h).trans ?_
  exact congrArg (fun s : Σ j, (P.obj (cutObj e j)).obj l ↦ f s.1 s.2)
    (element_cut_injective h.choose_spec.choose_spec).symm

/-! ### Trivial cofibrations -/

variable {Q : Index 2 ⥤ SSet.{0}} (i : P ⟶ Q)

/-- Pushed elements are natural in the diagram. -/
theorem map_rep (h : (onLevels shiftLevels).obj d₀ ⟶ e) (x : (P.obj d₀).obj l) :
    (fun d φ ↦ (rep h x d φ).map ((i.app d).app l)) = rep h ((i.app d₀).app l x) := by
  funext d φ
  simp only [rep]
  split_ifs with hk
  · exact congrArg some (ConcreteCategory.congr_hom
      (NatTrans.congr_app (i.naturality (dropHead (h ≫ φ))) l) x)
  · rfl

/-- The free headed diagram on a map. -/
def freeMap : free P ⟶ free Q where
  app e :=
    { app := fun l ↦ ↾fun F ↦ ⟨fun d φ ↦ (F.1 d φ).map ((i.app d).app l), by
        rcases F.2 with hF | ⟨d₀, h, x, hF⟩
        · exact Or.inl (by rw [hF]; rfl)
        · exact Or.inr ⟨d₀, h, (i.app d₀).app l x, by rw [hF, map_rep]⟩⟩
      naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext (funext fun d ↦
        funext fun φ ↦ by
          change Option.map _ (Option.map _ (F.1 d φ)) = Option.map _ (Option.map _ (F.1 d φ))
          rw [Option.map_map, Option.map_map]
          exact congrArg (Option.map · (F.1 d φ)) (funext fun x ↦
            ConcreteCategory.congr_hom ((i.app d).naturality a) x)) }
  naturality _ _ _ := rfl

/-- The map of free diagrams keeps the head. -/
theorem freeMap_head (e : Index 2) (l : SimplexCategoryᵒᵖ) :
    ((freeMap i).app e).app l (head P e l) = head Q e l :=
  rfl

/-- The map of free diagrams acts on elements inside. -/
theorem freeMap_element (h : (onLevels shiftLevels).obj d₀ ⟶ e) (x : (P.obj d₀).obj l) :
    ((freeMap i).app e).app l (element h x) = element h ((i.app d₀).app l x) :=
  Subtype.ext (map_rep i h x)

/-- The free headed diagram keeps monomorphisms. -/
instance mono_freeMap [Mono i] : Mono (freeMap i) := by
  have : ∀ e, Mono ((freeMap i).app e) := fun e ↦ by
    have : ∀ l, Mono (((freeMap i).app e).app l) := fun l ↦ (mono_iff_injective _).2
      fun F F' h ↦ Subtype.ext (funext fun d ↦ funext fun φ ↦
        Option.map_injective ((mono_iff_injective ((i.app d).app l)).1 inferInstance)
          (congrFun (congrFun (congrArg Subtype.val h) d) φ))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- A map out of the free diagram times `K`, given at the head and on the cuts. -/
def glue {K Z : SSet.{0}} (a : K ⟶ Z) (f : ∀ j, P.obj (cutObj e j) ⊗ K ⟶ Z) :
    (free P).obj e ⊗ K ⟶ Z where
  app l := ↾fun p ↦ elim (a.app l p.2) (fun j y ↦ (f j).app l (y, p.2)) p.1
  naturality l l' b := ConcreteCategory.hom_ext _ _ fun ⟨F, k⟩ ↦ by
    rcases eq_head_or_cut F with rfl | ⟨j, y, rfl⟩
    · change elim (a.app l' (K.map b k)) (fun j y ↦ (f j).app l' (y, K.map b k)) (head P e l') =
        Z.map b (elim (a.app l k) (fun j y ↦ (f j).app l (y, k)) (head P e l))
      rw [elim_head, elim_head]
      exact ConcreteCategory.congr_hom (a.naturality b) k
    · exact ((congrArg (elim (a.app l' (K.map b k))
        fun j (y : (P.obj (cutObj e j)).obj l') ↦ (f j).app l' (y, K.map b k))
          (obj_map_element (cutHom e j) b y)).trans (elim_cut _ _ j _)).trans
        ((congrArg (fun t ↦ (ConcreteCategory.hom t) (y, k)) ((f j).naturality b)).trans
          (congrArg (Z.map b) (elim_cut (a.app l k)
            (fun j (y : (P.obj (cutObj e j)).obj l) ↦ (f j).app l (y, k)) j y)).symm)

/-- A glued map has its given value at the head. -/
theorem glue_head {K Z : SSet.{0}} (a : K ⟶ Z) (f : ∀ j, P.obj (cutObj e j) ⊗ K ⟶ Z)
    (k : K.obj l) : (glue a f).app l (head P e l, k) = a.app l k :=
  elim_head (a.app l k) fun j (y : (P.obj (cutObj e j)).obj l) ↦ (f j).app l (y, k)

/-- A glued map has its given value on each cut. -/
theorem glue_cut {K Z : SSet.{0}} (a : K ⟶ Z) (f : ∀ j, P.obj (cutObj e j) ⊗ K ⟶ Z)
    (j : Fin ((e.2.unop 0).len + 1)) (y : (P.obj (cutObj e j)).obj l) (k : K.obj l) :
    (glue a f).app l (element (cutHom e j) y, k) = (f j).app l (y, k) :=
  elim_cut (a.app l k) (fun j (y : (P.obj (cutObj e j)).obj l) ↦ (f j).app l (y, k)) j y

variable (P e) in
/-- The head as a map. -/
def headHom : 𝟙_ SSet.{0} ⟶ (free P).obj e where
  app l := ↾fun _ ↦ head P e l
  naturality _ _ _ := rfl

variable (P) in
/-- A cut as a map. -/
def cutIncl (j : Fin ((e.2.unop 0).len + 1)) : P.obj (cutObj e j) ⟶ (free P).obj e where
  app _ := ↾fun y ↦ element (cutHom e j) y
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun y ↦ (obj_map_element _ a y).symm

/-- Maps out of the free diagram are homotopic when they are at the head and on the cuts. -/
theorem mk_eq_of_cuts {Z : SSet.{0}} [SSet.KanComplex Z] {f g : (free P).obj e ⟶ Z}
    (h₀ : HomotopyClass.mk (headHom P e ≫ f) = HomotopyClass.mk (headHom P e ≫ g))
    (h₁ : ∀ j, HomotopyClass.mk (cutIncl P j ≫ f) = HomotopyClass.mk (cutIncl P j ≫ g)) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  obtain ⟨H₀⟩ := HigherCat.nonempty_homotopy_of_mk_eq h₀
  have H := fun j ↦ (HigherCat.nonempty_homotopy_of_mk_eq (h₁ j)).some
  refine HomotopyClass.mk_eq_of_homotopy
    { h := glue ((λ_ Δ[1]).inv ≫ H₀.h) fun j ↦ (H j).h
      h₀ := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
      h₁ := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  all_goals rcases eq_head_or_cut F with rfl | ⟨j, y, rfl⟩
  · refine (glue_head ((λ_ Δ[1]).inv ≫ H₀.h) (fun j ↦ (H j).h) _).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app H₀.h₀ l) PUnit.unit
  · refine (glue_cut ((λ_ Δ[1]).inv ≫ H₀.h) (fun j ↦ (H j).h) j y _).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (H j).h₀ l) y
  · refine (glue_head ((λ_ Δ[1]).inv ≫ H₀.h) (fun j ↦ (H j).h) _).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app H₀.h₁ l) PUnit.unit
  · refine (glue_cut ((λ_ Δ[1]).inv ≫ H₀.h) (fun j ↦ (H j).h) j y _).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (H j).h₁ l) y

/-- The free headed diagram keeps levelwise weak equivalences. -/
theorem isLevelwiseWeakEquivalence_freeMap (hi : Canon.IsLevelwiseWeakEquivalence i) :
    Canon.IsLevelwiseWeakEquivalence (freeMap i) := fun e ↦ by
  refine (Bridge.isWeakEquivalence_iff _).2 fun Z hZ ↦ ?_
  have := hZ
  have hw := fun j : Fin ((e.2.unop 0).len + 1) ↦
    (Bridge.isWeakEquivalence_iff _).1 (hi (cutObj e j)) Z
  have hsq : ∀ j : Fin ((e.2.unop 0).len + 1),
      cutIncl P j ≫ (freeMap i).app e = i.app (cutObj e j) ≫ cutIncl Q j := fun j ↦
    NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ freeMap_element i _ y)
  refine ⟨fun a b h ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective b
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at h
    refine mk_eq_of_cuts ?_ fun j ↦ (hw j).1 ?_
    · exact HomotopyClass.mk_comp_congr_right (headHom P e) h
    · rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, ← Category.assoc, ← hsq,
        Category.assoc, ← Category.assoc (i.app _), ← hsq, Category.assoc]
      exact HomotopyClass.mk_comp_congr_right (cutIncl P j) h
  · obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective a
    choose c hc using fun j ↦ (hw j).2 (HomotopyClass.mk (cutIncl P j ≫ f))
    choose g hg using fun j ↦ HomotopyClass.mk_surjective (c j)
    refine ⟨HomotopyClass.mk ((ρ_ ((free Q).obj e)).inv ≫
      glue (headHom P e ≫ f) fun j ↦ fst _ _ ≫ g j), ?_⟩
    rw [HomotopyClass.precomp_mk]
    refine mk_eq_of_cuts (congrArg HomotopyClass.mk ?_) fun j ↦ ?_
    · exact NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        elim_head ((headHom P e ≫ f).app l PUnit.unit) fun j (y : (Q.obj (cutObj e j)).obj l) ↦
          (g j).app l y)
    · refine Eq.trans (congrArg HomotopyClass.mk ?_)
        ((HomotopyClass.precomp_mk _ _).symm.trans ((congrArg _ (hg j)).trans (hc j)))
      refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
      exact (congrArg (elim ((headHom P e ≫ f).app l PUnit.unit)
        fun j (y : (Q.obj (cutObj e j)).obj l) ↦ (g j).app l y)
          (freeMap_element i (cutHom e j) y)).trans (elim_cut _ _ j _)

/-! ### The transpose -/

/-- The first column moved to the bottom vertex. -/
def collapse (e : Index 2) : (onLevels colLevels).obj e ⟶ e :=
  (𝟙 e.1, Quiver.Hom.op fun
    | 0 => SimplexCategory.const (e.2.unop 0) ⦋0⦌ 0
    | 1 => 𝟙 (e.2.unop 1))

/-- The operator which forgets all but the new first vertex. -/
abbrev headMap (d : Index 2) :
    (onLevels shiftLevels).obj d ⟶ (onLevels colLevels).obj d :=
  (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftHead)).app d

variable {M : Index 2 ⥤ SSet.{0}}
  (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)

/-- The value at the head. -/
def headValue (e : Index 2) : 𝟙_ SSet.{0} ⟶ M.obj e :=
  z.app e ≫ M.map (collapse e)

/-- On a first column the value at the head is the given point. -/
theorem headValue_colLevels (d : Index 2) :
    headValue z ((onLevels colLevels).obj d) = z.app d := by
  let χ : d ⟶ (onLevels colLevels).obj d :=
    (𝟙 d.1, Quiver.Hom.op fun
      | 0 => SimplexCategory.const ⦋0⦌ (d.2.unop 0) 0
      | 1 => 𝟙 (d.2.unop 1))
  have hχ : (onLevels colLevels).map χ ≫ collapse ((onLevels colLevels).obj d) = 𝟙 _ := by
    refine Prod.ext (Category.id_comp (𝟙 d.1)) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · exact Category.id_comp (𝟙 (d.2.unop 1))
  refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans (z.naturality χ))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (z.app d ≫ ·) ((M.map_comp _ _).symm.trans ((congrArg M.map hχ).trans
    (M.map_id _)))).trans (Category.comp_id _)

/-- A map with the given first column has the head value along operators staying at the head. -/
theorem comp_map_eq_headValue {P : Index 2 ⥤ SSet.{0}} (u : P ⟶ onLevels shiftLevels ⋙ M)
    (hu : ∀ d, u.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)
    (h : (onLevels shiftLevels).obj d₀ ⟶ e) (hh : ∀ i, (zeroPart h).toOrderHom i = 0) :
    u.app d₀ ≫ M.map h = toUnit _ ≫ headValue z e := by
  let h' : (onLevels colLevels).obj d₀ ⟶ e :=
    (h.1, Quiver.Hom.op fun
      | 0 => SimplexCategory.const (e.2.unop 0) ⦋0⦌ 0
      | 1 => h.2.unop 1)
  have e₁ : headMap d₀ ≫ h' = h := by
    refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ (hh i).symm))
    · exact Category.comp_id (h.2.unop 1)
  let χ : d₀ ⟶ e :=
    (h.1, Quiver.Hom.op fun
      | 0 => SimplexCategory.const (e.2.unop 0) (d₀.2.unop 0) 0
      | 1 => h.2.unop 1)
  have e₂ : (onLevels colLevels).map χ ≫ collapse e = h' := by
    refine Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · exact Category.id_comp (h.2.unop 1)
  rw [← e₁, M.map_comp, ← Category.assoc, hu, Category.assoc, ← e₂, M.map_comp]
  refine congrArg (toUnit _ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M.map (collapse e)) ?_)
  exact (z.naturality χ).symm.trans (Category.id_comp _)

variable (u : P ⟶ onLevels shiftLevels ⋙ M)
  (hu : ∀ d, u.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)

/-- The values of the transpose. -/
def value (e : Index 2) (l : SimplexCategoryᵒᵖ) (F : ((free P).obj e).obj l) : (M.obj e).obj l :=
  elim ((headValue z e).app l PUnit.unit)
    (fun j y ↦ (M.map (cutHom e j)).app l ((u.app (cutObj e j)).app l y)) F

/-- The transpose has the head value at the head. -/
theorem value_head (e : Index 2) (l : SimplexCategoryᵒᵖ) :
    value z u e l (head P e l) = (headValue z e).app l PUnit.unit :=
  elim_head _ _

include hu in
/-- The transpose sends an element along an operator to its image. -/
theorem value_element (h : (onLevels shiftLevels).obj d₀ ⟶ e) (x : (P.obj d₀).obj l) :
    value z u e l (element h x) = (u.app d₀ ≫ M.map h).app l x := by
  by_cases hh : ∃ i, (zeroPart h).toOrderHom i ≠ 0
  · obtain ⟨j, ψ, rfl⟩ := exists_cut h hh
    rw [value, element_map_comp, elim_cut, M.map_comp, ← Category.assoc]
    exact congrArg ((M.map (cutHom e j)).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality ψ) l) x)
  · have hh' : ∀ i, (zeroPart h).toOrderHom i = 0 := by simpa using hh
    rw [element_eq_head h hh', value_head, comp_map_eq_headValue z u hu h hh']
    rfl

/-- The head values form a natural family. -/
theorem headValue_map {e e' : Index 2} (θ : e ⟶ e') (l : SimplexCategoryᵒᵖ) :
    (M.map θ).app l ((headValue z e).app l PUnit.unit) =
      (headValue z e').app l PUnit.unit := by
  have h : (onLevels colLevels).map θ ≫ collapse e' = collapse e ≫ θ := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · exact (Category.id_comp (θ.2.unop 1)).trans (Category.comp_id (θ.2.unop 1)).symm
  have h' : headValue z e ≫ M.map θ = headValue z e' := by
    rw [headValue, headValue, Category.assoc, ← M.map_comp, ← h, M.map_comp, ← Category.assoc]
    exact congrArg (· ≫ M.map (collapse e')) ((z.naturality θ).symm.trans (Category.id_comp _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' l) PUnit.unit

/-- The transpose of a map with the given first column. -/
def transpose : free P ⟶ M where
  app e :=
    { app := fun l ↦ ↾value z u e l
      naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun F ↦ by
        rcases eq_head_or_element F with rfl | ⟨d, h, x, rfl⟩
        · change value z u e l' (head P e l') = (M.obj e).map a (value z u e l (head P e l))
          rw [value_head, value_head]
          exact ConcreteCategory.congr_hom ((headValue z e).naturality a) PUnit.unit
        · change value z u e l' (((free P).obj e).map a (element h x)) =
            (M.obj e).map a (value z u e l (element h x))
          rw [obj_map_element, value_element z u hu, value_element z u hu]
          exact ConcreteCategory.congr_hom ((u.app d ≫ M.map h).naturality a) x }
  naturality e e' θ := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun F ↦ by
    rcases eq_head_or_element F with rfl | ⟨d, h, x, rfl⟩
    · change value z u e' l (head P e' l) = (M.map θ).app l (value z u e l (head P e l))
      rw [value_head, value_head, headValue_map z]
    · change value z u e' l (((free P).map θ).app l (element h x)) =
        (M.map θ).app l (value z u e l (element h x))
      rw [map_element, value_element z u hu, value_element z u hu, M.map_comp]
      rfl)

variable (Q)

/-- The tautological element, as a map to the shifted free diagram. -/
def unit : Q ⟶ onLevels shiftLevels ⋙ free Q where
  app d :=
    { app := fun l ↦ ↾fun x ↦ element (𝟙 _) x
      naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (obj_map_element _ a x).symm }
  naturality d d' θ := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    change element (𝟙 _) ((Q.map θ).app l x) =
      ((free Q).map ((onLevels shiftLevels).map θ)).app l (element (𝟙 _) x)
    rw [map_element, Category.id_comp, ← element_map_comp, Category.comp_id])

end FusionFieldTheory.Codiagonal.Headed

namespace FusionFieldTheory.Codiagonal

open Headed

/-- **The shifted cells with a given first column are injectively fibrant.** Over an injectively
fibrant diagram a map with that first column extends along every monomorphism which is a
levelwise weak equivalence, with the same first column. -/
theorem exists_headed_extension {M : Index 2 ⥤ SSet.{0}} (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    {P Q : Index 2 ⥤ SSet.{0}} (i : P ⟶ Q) [Mono i]
    (hi : Canon.IsLevelwiseWeakEquivalence i) (u : P ⟶ onLevels shiftLevels ⋙ M)
    (hu : ∀ d, u.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d) :
    ∃ w : Q ⟶ onLevels shiftLevels ⋙ M,
      i ≫ w = u ∧ ∀ d, w.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d := by
  obtain ⟨W, hW⟩ := hM (freeMap i) inferInstance (isLevelwiseWeakEquivalence_freeMap i hi)
    (transpose z u hu)
  refine ⟨unit Q ≫ Functor.whiskerLeft (onLevels shiftLevels) W, ?_, fun d ↦ ?_⟩
  · refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    change (W.app _).app l (element (𝟙 _) ((i.app d).app l x)) = (u.app d).app l x
    rw [← freeMap_element]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hW _) l) _).trans ?_
    refine (value_element z u hu _ x).trans ?_
    rw [M.map_id]
    rfl
  · refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (W.naturality (headMap d)) l)
      (element (𝟙 _) x)).symm.trans ?_
    change (W.app _).app l (((free Q).map (headMap d)).app l (element (𝟙 _) x)) =
      (z.app d).app l PUnit.unit
    rw [map_element, element_eq_head _ (fun _ ↦ rfl), ← freeMap_head i]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hW _) l) _).trans ?_
    exact (value_head z u _ l).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (headValue_colLevels z d) l) PUnit.unit)

end FusionFieldTheory.Codiagonal
