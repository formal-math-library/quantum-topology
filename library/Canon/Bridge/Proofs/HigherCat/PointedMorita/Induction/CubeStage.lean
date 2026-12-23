import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.JoinStage
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.StageIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.OuterStable

/-!
# The reached stages are the cubes

A stage reached from the empty boundary by fixing `r` first directions at `[1]` is, up to
isomorphism, the stage of the cube in those directions: the unit multi-simplex with its `2 r` ends.

## Main results

* `HigherCat.Bridge.BoundaryStage.IsReached.exists_cubeIso`
* `HigherCat.Bridge.BoundaryStage.nonempty_cubeStage_iso_joinStage`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex)

namespace HigherCat.Bridge.BoundaryStage

/-- The vertices of transports are unchanged. -/
theorem eqToHom_app_apply {C : Type*} [Category C] {N : ℕ} {G H : C ⥤ MultiSimplex N}
    (e : G = H) (v : C) (j : Fin N) (x : Fin ((G.obj v j).len + 1)) :
    (((eqToHom e).app v j).toOrderHom x : ℕ) = x := by
  subst e
  rfl

/-- Natural maps of multi-simplices with the same values are equal. -/
theorem natTrans_ext_apply {C : Type*} [Category C] {N : ℕ} {G H : C ⥤ MultiSimplex N}
    {α β : G ⟶ H} (h : ∀ v j x, ((α.app v j).toOrderHom x : ℕ) = (β.app v j).toOrderHom x) :
    α = β :=
  NatTrans.ext (funext fun v => funext fun j => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x => Fin.ext (h v j x))))

/-- A commuting square of transports read backwards. -/
theorem eqToHom_square_symm {D : Type*} [Category D] {A B A' B' : D} {f : A ⟶ B} {g : A' ⟶ B'}
    {p : A = A'} {q : B = B'} (h : f ≫ eqToHom q = eqToHom p ≫ g) :
    g ≫ eqToHom q.symm = eqToHom p.symm ≫ f := by
  subst p q
  simpa using h.symm

variable {n : ℕ} {r m : ℕ}

/-- Maps of stages compose. -/
def Hom.comp {σ τ υ : BoundaryStage n m} (e : Hom σ τ) (e' : Hom τ υ) : Hom σ υ where
  index := e.index ≫ e'.index
  onFacet i := e'.onFacet (e.onFacet i)
  facetIndex i := e.facetIndex i ≫ e'.facetIndex (e.onFacet i)
  comm i := by rw [← Category.assoc, e.comm, Category.assoc, e'.comm, Category.assoc]

/-- A map of stages gives one of the next stages. -/
def Hom.step {σ τ : BoundaryStage n (m + 1)} (e : Hom σ τ) : Hom σ.step τ.step where
  index := Functor.whiskerLeft (consAt (m + 1) ⦋1⦌) e.index
  onFacet := Sum.map e.onFacet id
  facetIndex
    | .inl i => Functor.whiskerLeft (consAt (m + 1) ⦋1⦌) (e.facetIndex i)
    | .inr _ => Functor.whiskerLeft (consAt (m + 1) ⦋0⦌) e.index
  comm
    | .inl i => NatTrans.ext (funext fun v =>
        congrArg (fun t => t.app ((consAt (m + 1) ⦋1⦌).obj v)) (e.comm i))
    | .inr _ => NatTrans.ext (funext fun _ => e.index.naturality _)

/-- Isomorphisms of stages compose. -/
def Iso.trans {σ τ υ : BoundaryStage n m} (e : Iso σ τ) (e' : Iso τ υ) : Iso σ υ where
  hom := e.hom.comp e'.hom
  inv := e'.inv.comp e.inv
  hom_inv_id := by
    show (e.hom.index ≫ e'.hom.index) ≫ (e'.inv.index ≫ e.inv.index) = _
    rw [Category.assoc, ← Category.assoc e'.hom.index, e'.hom_inv_id, Category.id_comp,
      e.hom_inv_id]
  inv_hom_id := by
    show (e'.inv.index ≫ e.inv.index) ≫ (e.hom.index ≫ e'.hom.index) = _
    rw [Category.assoc, ← Category.assoc e.inv.index, e.inv_hom_id, Category.id_comp,
      e'.inv_hom_id]

/-- An isomorphism of stages gives one of the next stages. -/
def Iso.step {σ τ : BoundaryStage n (m + 1)} (e : Iso σ τ) : Iso σ.step τ.step where
  hom := e.hom.step
  inv := e.inv.step
  hom_inv_id := NatTrans.ext (funext fun v =>
    congrArg (fun t => t.app ((consAt (m + 1) ⦋1⦌).obj v)) e.hom_inv_id)
  inv_hom_id := NatTrans.ext (funext fun v =>
    congrArg (fun t => t.app ((consAt (m + 1) ⦋1⦌).obj v)) e.inv_hom_id)

/-- An entry of the cube with the direction `t` collapsed: the first `r` constant, the others
free. -/
def cubeEntry (h : r + m = n) (t : ℕ) (j : Fin (n + 1)) : MultiSimplex (m + 1) ⥤ SimplexCategory :=
  if (j : ℕ) < r then (Functor.const _).obj (if (j : ℕ) = t then ⦋0⦌ else ⦋1⦌)
  else Pi.eval (fun _ : Fin (m + 1) => SimplexCategory) ⟨j - r, by omega⟩

variable (h : r + m = n)

theorem cubeEntry_of_lt {t : ℕ} {j : Fin (n + 1)} (hj : (j : ℕ) < r) :
    cubeEntry h t j = (Functor.const _).obj (if (j : ℕ) = t then ⦋0⦌ else ⦋1⦌) :=
  if_pos hj

theorem cubeEntry_of_le {t : ℕ} {j : Fin (n + 1)} (hj : r ≤ (j : ℕ)) :
    cubeEntry h t j = Pi.eval (fun _ : Fin (m + 1) => SimplexCategory) ⟨j - r, by omega⟩ :=
  if_neg (not_lt.2 hj)

/-- The entry of the collapsed direction is `[0]`. -/
theorem cubeEntry_self {t : Fin r} {j : Fin (n + 1)} (hj : (j : ℕ) = t) :
    cubeEntry h (t : ℕ) j = (Functor.const _).obj ⦋0⦌ := by
  rw [cubeEntry_of_lt h (by omega), if_pos hj]

/-- The entry of a direction of the cube is `[1]`. -/
theorem cubeEntry_top {t : Fin r} {j : Fin (n + 1)} (hj : (j : ℕ) = t) :
    cubeEntry h r j = (Functor.const _).obj ⦋1⦌ := by
  rw [cubeEntry_of_lt h (by omega), if_neg (by omega)]

/-- The other entries do not see the collapsed direction. -/
theorem cubeEntry_eq {t : Fin r} {j : Fin (n + 1)} (hj : (j : ℕ) ≠ t) :
    cubeEntry h (t : ℕ) j = cubeEntry h r j := by
  by_cases hj' : (j : ℕ) < r
  · rw [cubeEntry_of_lt h hj', cubeEntry_of_lt h hj', if_neg hj, if_neg hj'.ne]
  · rw [cubeEntry_of_le h (not_lt.1 hj'), cubeEntry_of_le h (not_lt.1 hj')]

/-- The multi-simplices of the cube with a direction collapsed. -/
abbrev cubeFunctor (t : ℕ) : MultiSimplex (m + 1) ⥤ MultiSimplex (n + 1) :=
  Functor.pi' (cubeEntry h t)

/-- An end of the cube in one entry. -/
def cubeEndEntry (t : Fin r × Fin 2) (j : Fin (n + 1)) :
    cubeEntry h (t.1 : ℕ) j ⟶ cubeEntry h r j :=
    if hj : (j : ℕ) = t.1 then eqToHom (cubeEntry_self h hj) ≫
      (Functor.const _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t.2) ≫ eqToHom (cubeEntry_top h hj).symm
    else eqToHom (cubeEntry_eq h hj)

/-- An end of the cube. -/
def cubeEnd (t : Fin r × Fin 2) : cubeFunctor h (t.1 : ℕ) ⟶ cubeFunctor h r :=
  NatTrans.pi' (cubeEndEntry h t)

/-- The values of an end of the cube. -/
theorem cubeEnd_apply (t : Fin r × Fin 2) (v : MultiSimplex (m + 1)) (j : Fin (n + 1))
    (x : Fin (((cubeFunctor h (t.1 : ℕ)).obj v j).len + 1)) :
    (((cubeEnd h t).app v j).toOrderHom x : ℕ) = if (j : ℕ) = t.1 then (t.2 : ℕ) else x := by
  have key : ∀ {G H : MultiSimplex (m + 1) ⥤ SimplexCategory} (e : G = H)
      (y : Fin ((G.obj v).len + 1)),
      (((eqToHom e).app v).toOrderHom y : ℕ) = y := by
    rintro G H rfl y
    rfl
  by_cases hj : (j : ℕ) = t.1
  · rw [if_pos hj]
    show (((cubeEndEntry h t j).app v).toOrderHom x : ℕ) = _
    rw [cubeEndEntry, dif_pos hj]
    exact key (cubeEntry_top h hj).symm _
  · rw [if_neg hj]
    show (((cubeEndEntry h t j).app v).toOrderHom x : ℕ) = _
    rw [cubeEndEntry, dif_neg hj]
    exact key _ x

/-- The stage of the cube in the first `r` directions. -/
def cubeStage : BoundaryStage n m where
  index := cubeFunctor h r
  Facet := Fin r × Fin 2
  facetIndex t := cubeFunctor h (t.1 : ℕ)
  facet := cubeEnd h
  separates {w v v'} a f f' hff i := by
    have key : ∀ (G H : MultiSimplex (m + 1) ⥤ SimplexCategory), G = H →
        ∀ {z : SimplexCategory} (b : z ⟶ G.obj v), b ≫ G.map f = b ≫ G.map f' →
          ∃ x, (H.map f).toOrderHom x = (H.map f').toOrderHom x := by
      rintro G H rfl z b h
      exact ⟨b.toOrderHom 0, congrArg (fun t => t.toOrderHom 0) h⟩
    let j : Fin n := ⟨r + i, by omega⟩
    refine key (cubeEntry h r j.castSucc)
      (Pi.eval (fun _ => SimplexCategory) i.castSucc) ?_ (a j) (congrFun hff j)
    rw [cubeEntry_of_le h (Nat.le_add_right r i)]
    exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left r i))

/-- The empty boundary is the cube in no direction. -/
theorem nonempty_start_iso_cubeStage :
    Nonempty (Iso (start n) (cubeStage (Nat.zero_add n))) := by
  have e : (start n).index = (cubeStage (Nat.zero_add n)).index := Functor.pi_ext _ _ fun j =>
    ((cubeEntry_of_le (Nat.zero_add n) (t := 0) (Nat.zero_le j)).trans
      (congrArg (Pi.eval (fun _ => SimplexCategory)) (Fin.ext (Nat.sub_zero j)))).symm
  exact ⟨⟨⟨eqToHom e, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩,
    ⟨eqToHom e.symm, fun i => i.1.elim0, fun i => i.1.elim0, fun i => i.1.elim0⟩,
    (eqToHom_trans e e.symm).trans (eqToHom_refl _ _),
    (eqToHom_trans e.symm e).trans (eqToHom_refl _ _)⟩⟩

/-- Fixing the next direction of the cube gives the cube in one more direction. -/
theorem cubeEntry_step (h : r + (m + 1) = n) {a : SimplexCategory} {t t' : ℕ}
    (ha : a = if r = t' then ⦋0⦌ else ⦋1⦌) (ht : ∀ j < r, (j = t ↔ j = t')) (j : Fin (n + 1)) :
    consAt (m + 1) a ⋙ cubeEntry h t j =
      cubeEntry (r := r + 1) ((Nat.succ_add_eq_add_succ r m).trans h) t' j := by
  rcases Nat.lt_trichotomy (j : ℕ) r with hj | hj | hj
  · rw [cubeEntry_of_lt h hj, cubeEntry_of_lt _ (by omega)]
    exact congrArg (Functor.const _).obj (if_congr (ht _ hj) rfl rfl)
  · rw [cubeEntry_of_le h hj.ge, cubeEntry_of_lt _ (by omega)]
    rw [if_congr (Iff.of_eq (congrArg (· = t') hj)) rfl rfl, ← ha]
    have e : (⟨(j : ℕ) - r, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp [hj])
    rw [e]
    rfl
  · rw [cubeEntry_of_le h hj.le, cubeEntry_of_le _ hj]
    have e : (⟨(j : ℕ) - r, by omega⟩ : Fin (m + 2)) =
        Fin.succ ⟨(j : ℕ) - (r + 1), by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [e]
    rfl

/-- The next stage of the cube is the cube in one more direction. -/
theorem nonempty_step_cubeStage_iso (h : r + (m + 1) = n) :
    Nonempty (Iso (cubeStage h).step
      (cubeStage (r := r + 1) ((Nat.succ_add_eq_add_succ r m).trans h))) := by
  let h' : r + 1 + m = n := (Nat.succ_add_eq_add_succ r m).trans h
  have e : consAt (m + 1) ⦋1⦌ ⋙ cubeFunctor h r = cubeFunctor h' (r + 1) :=
    Functor.pi_ext _ _ (cubeEntry_step h (if_neg (Nat.ne_of_lt (Nat.lt_succ_self r))).symm
      fun j hj => by omega)
  have el : ∀ t : Fin r, consAt (m + 1) ⦋1⦌ ⋙ cubeFunctor h (t : ℕ) =
      cubeFunctor h' ((t.castSucc : Fin (r + 1)) : ℕ) := fun t =>
    Functor.pi_ext _ _ (cubeEntry_step h (if_neg (by simp; omega)).symm fun j _ => by simp)
  have er : consAt (m + 1) ⦋0⦌ ⋙ cubeFunctor h r =
      cubeFunctor h' ((Fin.last r : Fin (r + 1)) : ℕ) :=
    Functor.pi_ext _ _ (cubeEntry_step h (if_pos (by simp)).symm fun j hj => by simp)
  have hinl : ∀ (t : Fin r) (b : Fin 2),
      (cubeStage h).step.facet (.inl (t, b)) ≫ eqToHom e =
        eqToHom (el t) ≫ (cubeStage h').facet (t.castSucc, b) := fun t b => by
    refine natTrans_ext_apply fun v j x => ?_
    refine ((eqToHom_app_apply e v j _).trans (cubeEnd_apply h (t, b) _ j x)).trans
      (Eq.trans ?_ (cubeEnd_apply h' _ v j _).symm)
    exact congrArg (fun y => if (j : ℕ) = t then (b : ℕ) else y) (eqToHom_app_apply _ v j x).symm
  have hinr : ∀ b : Fin 2, (cubeStage h).step.facet (.inr b) ≫ eqToHom e =
      eqToHom er ≫ (cubeStage h').facet (Fin.last r, b) := fun b => by
    refine natTrans_ext_apply fun v j x => ?_
    refine (eqToHom_app_apply e v j _).trans (Eq.trans ?_ (cubeEnd_apply h' _ v j _).symm)
    show _ = if (j : ℕ) = r then (b : ℕ) else _
    have key : ∀ (G : MultiSimplex (m + 2) ⥤ SimplexCategory) (i : Fin (m + 2))
        (_ : G = Pi.eval (fun _ => SimplexCategory) i) (y : _),
        (((G.map ((consAtMap (m + 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ b)).app v))).toOrderHom y : ℕ) =
          if (i : ℕ) = 0 then (b : ℕ) else y := by
      rintro G i rfl y
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rcases Nat.lt_or_ge (j : ℕ) r with hj | hj
    · rw [if_neg hj.ne]
      refine Eq.trans ?_ (eqToHom_app_apply _ v j x).symm
      have key' : ∀ (G : MultiSimplex (m + 2) ⥤ SimplexCategory) (c : SimplexCategory)
          (_ : G = (Functor.const _).obj c) (y : _),
          (((G.map ((consAtMap (m + 1)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ b)).app v))).toOrderHom y : ℕ) =
            y := by
        rintro G c rfl y
        rfl
      exact key' _ _ (cubeEntry_of_lt h hj) x
    · refine (key _ _ (cubeEntry_of_le h hj) x).trans ?_
      rcases hj.eq_or_lt with hj' | hj'
      · rw [if_pos (by simp [← hj']), if_pos hj'.symm]
      · rw [if_neg (by simp; omega), if_neg hj'.ne']
        exact (eqToHom_app_apply _ v j x).symm
  let back : Fin (r + 1) × Fin 2 → (Fin r × Fin 2) ⊕ Fin 2 := fun t =>
    Fin.lastCases (.inr t.2) (fun s => .inl (s, t.2)) t.1
  refine ⟨⟨⟨eqToHom e,
      Sum.elim (fun t => (t.1.castSucc, t.2)) fun b => (Fin.last r, b),
      Sum.rec (fun t => eqToHom (el t.1)) fun _ => eqToHom er,
      Sum.rec (fun t => hinl t.1 t.2) hinr⟩,
    ⟨eqToHom e.symm, back, fun t => eqToHom ?_, fun t => ?_⟩,
    (eqToHom_trans e e.symm).trans (eqToHom_refl _ _),
    (eqToHom_trans e.symm e).trans (eqToHom_refl _ _)⟩⟩
  · obtain ⟨t, b⟩ := t
    induction t using Fin.lastCases with
    | last => simp only [back, Fin.lastCases_last]; exact er.symm
    | cast t => simp only [back, Fin.lastCases_castSucc]; exact (el t).symm
  · obtain ⟨t, b⟩ := t
    have key : ∀ (z : (cubeStage h).step.Facet) (t : (cubeStage h').Facet)
        (p : (cubeStage h').facetIndex t = (cubeStage h).step.facetIndex z),
        (cubeStage h).step.facet z ≫ eqToHom e = eqToHom p.symm ≫ (cubeStage h').facet t →
          ∀ z' (hz : z' = z), (cubeStage h').facet t ≫ eqToHom e.symm =
            eqToHom (p.trans (congrArg _ hz.symm)) ≫ (cubeStage h).step.facet z' := by
      rintro z t p hp _ rfl
      exact eqToHom_square_symm hp
    induction t using Fin.lastCases with
    | last =>
      exact key (.inr b) (Fin.last r, b) er.symm (hinr b) _
        (Fin.lastCases_last (motive := fun _ => _))
    | cast t =>
      exact key (.inl (t, b)) (t.castSucc, b) (el t).symm (hinl t b) _
        (Fin.lastCases_castSucc (motive := fun _ => _) t)

/-- A reached stage is a cube. -/
theorem IsReached.exists_cubeIso {σ : BoundaryStage n m} (hσ : σ.IsReached) :
    ∃ (r : ℕ) (h : r + m = n), Nonempty (Iso σ (cubeStage h)) := by
  induction hσ with
  | start => exact ⟨0, _, nonempty_start_iso_cubeStage⟩
  | @step m σ hσ ih =>
    obtain ⟨r, h, ⟨e⟩⟩ := ih
    obtain ⟨e'⟩ := nonempty_step_cubeStage_iso h
    exact ⟨r + 1, _, ⟨e.step.trans e'⟩⟩

/-- The cube is the stage of the unit multi-simplex and its ends. -/
theorem nonempty_cubeStage_iso_joinStage :
    Nonempty (Iso (cubeStage (n := r + m) rfl)
      (joinStage m (MultiSimplex.one r) cubeFacet cubeFacetMap)) := by
  have entry : ∀ (t : ℕ) (c : MultiSimplex r),
      (∀ i : Fin r, c i = if (i : ℕ) = t then ⦋0⦌ else ⦋1⦌) →
      cubeFunctor (n := r + m) rfl t =
        Prod.sectR c (MultiSimplex (m + 1)) ⋙ MultiSimplex.joinIndex r (m + 1) := fun t c hc =>
    Functor.pi_ext _ _ fun j => by
      rw [Functor.pi'_eval, Functor.assoc]
      refine Fin.addCases (m := r) (n := m + 1) (motive := fun j : Fin (r + (m + 1)) =>
        cubeEntry (n := r + m) rfl t j = Prod.sectR c _ ⋙ (MultiSimplex.joinIndex r (m + 1) ⋙
          Pi.eval (fun _ => SimplexCategory) j)) (fun i => ?_) (fun i => ?_) j
      · rw [MultiSimplex.joinIndex_eval_castAdd, cubeEntry_of_lt _ i.isLt]
        exact congrArg (Functor.const _).obj (hc i).symm
      · rw [MultiSimplex.joinIndex_eval_natAdd, cubeEntry_of_le _ (Nat.le_add_right r i)]
        exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left r i))
  have e := entry r (MultiSimplex.one r) fun i => (if_neg i.isLt.ne).symm
  have ef := fun t : Fin r × Fin 2 => entry t.1 (cubeFacet t) fun i => by
    simp only [cubeFacet, Fin.ext_iff]
  have hf : ∀ t : Fin r × Fin 2, (cubeStage (n := r + m) rfl).facet t ≫ eqToHom e =
      eqToHom (ef t) ≫ (joinStage m _ cubeFacet cubeFacetMap).facet t := fun t => by
    refine natTrans_ext_apply fun v j x => ?_
    refine ((eqToHom_app_apply e v j _).trans (cubeEnd_apply _ t v j x)).trans ?_
    revert j
    refine Fin.addCases (m := r) (n := m + 1) (fun i x => ?_) (fun i x => ?_)
    · refine Eq.trans ?_ (MultiSimplex.joinIndex_map_left (cubeFacetMap t) (𝟙 v) i _).symm
      show (if (i : ℕ) = t.1 then (t.2 : ℕ) else x) = _
      by_cases hi : i = t.1
      · rw [if_pos (congrArg Fin.val hi)]
        simp [cubeFacetMap, hi]
      · rw [if_neg (fun hc => hi (Fin.ext hc))]
        simp only [cubeFacetMap, hi, if_false]
        refine (eqToHom_app_apply (ef t) v _ x).symm.trans (min_eq_left ?_).symm
        exact Nat.le_of_lt_succ ((Fin.isLt _).trans_eq (by
          refine congrArg (fun d => d.len + 1) ((MultiSimplex.joinIndex_left _ _ i).trans ?_)
          exact if_neg hi))
    · refine Eq.trans ?_ (MultiSimplex.joinIndex_map_right (cubeFacetMap t) (𝟙 v) i _).symm
      rw [if_neg (by simp; omega)]
      exact (eqToHom_app_apply (ef t) v _ x).symm
  refine ⟨⟨⟨eqToHom e, id, fun t => eqToHom (ef t), hf⟩,
    ⟨eqToHom e.symm, id, fun t => eqToHom (ef t).symm, fun t => ?_⟩,
    (eqToHom_trans e e.symm).trans (eqToHom_refl _ _),
    (eqToHom_trans e.symm e).trans (eqToHom_refl _ _)⟩⟩
  exact eqToHom_square_symm (hf t)

end HigherCat.Bridge.BoundaryStage
