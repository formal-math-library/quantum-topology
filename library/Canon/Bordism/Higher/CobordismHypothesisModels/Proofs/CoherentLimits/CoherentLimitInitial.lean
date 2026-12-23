import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentLimits.CoherentLimit
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Limits of coherent diagrams over a category with an initial object

When `o` is initial in `P`, the value at `o` of a family in the limit of a coherent functor on
`P` determines it up to a homotopy, natural in the index: prefix every chain by the arrow out of
`o`.  So the limit is homotopy equivalent to the value at `o`.

## Main results

* `CobordismGeneral.CoherentLimits.CoherentFunctor.extend`, `CoherentFunctor.evalInitial`.
* `CobordismGeneral.CoherentLimits.CoherentFunctor.isWeakEquivalence_evalInitial`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits HigherCat

universe u w w'

namespace CobordismGeneral.CoherentLimits

variable {m m' : ℕ}

/-- The successor, as a monotone map. -/
def succHom (m : ℕ) : Fin (m + 1) →o Fin (m + 2) :=
  ⟨Fin.succ, (Fin.strictMono_succ).monotone⟩

/-- A monotone map extended by a new first element, sent to the new first element. -/
def extendHom (θ : Fin (m' + 1) →o Fin (m + 1)) : Fin (m' + 2) →o Fin (m + 2) where
  toFun := Fin.cases 0 fun i => (θ i).succ
  monotone' a b h := by
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ b => simpa using θ.monotone (Fin.succ_le_succ_iff.1 h)

/-- The extended map sends the new first element to the new first element. -/
@[simp]
theorem extendHom_zero (θ : Fin (m' + 1) →o Fin (m + 1)) : extendHom θ 0 = 0 :=
  rfl

/-- On the other elements the extended map is the given one. -/
@[simp]
theorem extendHom_succ (θ : Fin (m' + 1) →o Fin (m + 1)) (i : Fin (m' + 1)) :
    extendHom θ i.succ = (θ i).succ :=
  rfl

/-- A path to the last element from a new first element, as a path from a first element. -/
def ConePaths.shift (x : ConePaths (Fin.last m)) : Paths (0 : Fin (m + 2)) (Fin.last (m + 1)) :=
  ⟨insert 0 (Fin.succ '' x.1), Set.mem_insert _ _,
    Set.mem_insert_of_mem _ ⟨Fin.last m, x.2.1, rfl⟩, fun _ _ => ⟨Fin.zero_le _, Fin.le_last _⟩⟩

/-- A path to the last element, moved up by one, passing through the new first element or
not. -/
def ConePaths.prepend (x : ConePaths (Fin.last m)) (t : Fin 2) : ConePaths (Fin.last (m + 1)) :=
  ⟨Fin.succ '' x.1 ∪ {l | l = 0 ∧ t = 1}, Or.inl ⟨Fin.last m, x.2.1, rfl⟩,
    fun l _ => Fin.le_last l⟩

/-- Shifting a composite with an image is the composite with the extended image. -/
theorem ConePaths.shift_comp_map (θ : Fin (m' + 1) →o Fin (m + 1))
    (x : ConePaths (Fin.last m')) (p : Paths (θ (Fin.last m')) (Fin.last m)) :
    ((x.map θ).comp p).shift = ((x.shift).map (extendHom θ)).comp (p.map (succHom m)) := by
  apply Paths.ext
  change insert 0 (Fin.succ '' (θ '' x.1 ∪ p.1)) =
    extendHom θ '' insert 0 (Fin.succ '' x.1) ∪ Fin.succ '' p.1
  simp [Set.image_union, Set.image_insert_eq, Set.image_image, Set.insert_union]

/-- Prepending commutes with images and composites. -/
theorem ConePaths.prepend_comp_map (θ : Fin (m' + 1) →o Fin (m + 1))
    (x : ConePaths (Fin.last m')) (p : Paths (θ (Fin.last m')) (Fin.last m)) (t : Fin 2) :
    ((x.map θ).comp p).prepend t =
      (((x.prepend t).map (extendHom θ)).comp (p.map (succHom m))) := by
  apply ConePaths.ext
  change Fin.succ '' (θ '' x.1 ∪ p.1) ∪ {l | l = 0 ∧ t = 1} =
    extendHom θ '' (Fin.succ '' x.1 ∪ {l | l = 0 ∧ t = 1}) ∪ Fin.succ '' p.1
  ext l
  fin_cases t <;> simp [Set.image_union, eq_comm, or_assoc]

/-- Without the new first element, prepending is the image under the successor. -/
theorem ConePaths.prepend_zero (x : ConePaths (Fin.last m)) :
    x.prepend 0 = (x.map (succHom m)).comp (Paths.refl (Fin.last (m + 1))) := by
  apply ConePaths.ext
  change Fin.succ '' x.1 ∪ {l | l = 0 ∧ (0 : Fin 2) = 1} = Fin.succ '' x.1 ∪ {Fin.last (m + 1)}
  have : Fin.last (m + 1) ∈ Fin.succ '' x.1 := ⟨Fin.last m, x.2.1, rfl⟩
  simp [this]

/-- With the new first element, prepending is the shifted path. -/
theorem ConePaths.prepend_one (x : ConePaths (Fin.last m)) :
    x.prepend 1 =
      ((ConePaths.refl (0 : Fin 1)).map ⟨fun _ => (0 : Fin (m + 2)), fun _ _ _ => le_rfl⟩).comp
        x.shift := by
  apply ConePaths.ext
  change Fin.succ '' x.1 ∪ {l | l = 0 ∧ (1 : Fin 2) = 1} =
    ((fun _ : Fin 1 => (0 : Fin (m + 2))) '' {0}) ∪ insert 0 (Fin.succ '' x.1)
  ext l
  simp

/-- A monotone operation on elements gives a map of simplicial sets of chains. -/
def chainsHom {A B : Type u} [Preorder A] [Preorder B] (f : A → B) (hf : Monotone f) :
    chains A ⟶ chains B where
  app q := ↾fun (x : Fin (q.unop.len + 1) →o A) =>
    (⟨fun l => f (x l), fun _ _ h => hf (x.monotone h)⟩ : Fin (q.unop.len + 1) →o B)
  naturality _ _ _ := rfl

/-- Shifting, on chains. -/
def shiftHom (m : ℕ) :
    chains (ConePaths (Fin.last m)) ⟶ chains (Paths (0 : Fin (m + 2)) (Fin.last (m + 1))) :=
  chainsHom ConePaths.shift fun _ _ h => Set.insert_subset_insert (Set.image_mono h)

/-- Prepending, on chains, with the new element present at the times of an element of `Δ[1]`. -/
def prependHom (m : ℕ) :
    chains (ConePaths (Fin.last m)) ⊗ (Δ[1] : SSet.{u}) ⟶
      chains (ConePaths (Fin.last (m + 1))) where
  app q := ↾fun (xt : (Fin (q.unop.len + 1) →o ConePaths (Fin.last m)) × (Δ[1] : SSet.{u}).obj q) =>
    ⟨fun l => (xt.1 l).prepend ((SSet.stdSimplex.objEquiv xt.2).toOrderHom l), fun a b h => by
      refine Set.union_subset_union (Set.image_mono (xt.1.monotone h)) ?_
      rintro l ⟨hl, ht⟩
      refine ⟨hl, le_antisymm (Fin.le_last _) ?_⟩
      exact ht ▸ (SSet.stdSimplex.objEquiv xt.2).toOrderHom.monotone h⟩
  naturality _ _ _ := rfl

namespace CoherentFunctor

variable {P : Type} [Category.{0} P] {I : Type w} [Category.{w'} I] (D : CoherentFunctor P I)
  {o : P} (hI : IsInitial o)

/-- A chain prefixed by the arrow out of the initial object. -/
def prefixed (c : ComposableArrows P m) : ComposableArrows P (m + 1) :=
  c.precomp (hI.to c.left)

/-- A monotone map restricts prefixed chains through its extension. -/
theorem prefixed_restrict (θ : Fin (m' + 1) →o Fin (m + 1)) (c : ComposableArrows P m) :
    prefixed hI (θ.monotone.functor ⋙ c) = (extendHom θ).monotone.functor ⋙ prefixed hI c := by
  refine ComposableArrows.ext (fun i => ?_) (fun i hi => ?_)
  · induction i using Fin.cases <;> rfl
  · obtain _ | i := i
    · exact hI.hom_ext _ _
    · change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl
      erw [Category.id_comp, Category.comp_id]
      rfl

/-- The first vertex of a prefixed chain is the initial object. -/
theorem const_prefixed (c : ComposableArrows P m) :
    (OrderHom.monotone (⟨fun _ => (0 : Fin (m + 2)), fun _ _ _ => le_rfl⟩ :
      Fin 1 →o Fin (m + 2))).functor ⋙ prefixed hI c = ComposableArrows.mk₀ o :=
  ComposableArrows.ext₀ rfl

/-- The prefix of the chain at the initial object is degenerate. -/
theorem prefixed_mk₀ :
    prefixed hI (ComposableArrows.mk₀ o) =
      (OrderHom.monotone (⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩ :
        Fin 2 →o Fin 1)).functor ⋙ ComposableArrows.mk₀ o :=
  ComposableArrows.ext₁ rfl rfl (hI.hom_ext _ _)

/-- Values of a compatible family on equal chains. -/
theorem family_congr {d : I} {K : SSet.{u}} (φ : D.Family d K) {c c' : ComposableArrows P m}
    (h : c' = c) (q : SimplexCategoryᵒᵖ) (x : Fin (q.unop.len + 1) →o ConePaths (Fin.last m))
    (u : K.obj q) : HEq ((φ m c').app q (x, u)) ((φ m c).app q (x, u)) := by
  subst h
  rfl

/-- The value of a family at the initial object. -/
def evalInitial : D.lim ⟶ D.obj o where
  app d :=
    { app := fun Δ => ↾fun φ => (φ.1 0 (ComposableArrows.mk₀ o)).app Δ
        ⟨constChain (ConePaths.refl (0 : Fin 1)), SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)⟩
      naturality := fun Δ Δ' f => by
        ext φ
        exact NatTrans.naturality_apply (φ.1 0 (ComposableArrows.mk₀ o)) f
          ⟨constChain (ConePaths.refl (0 : Fin 1)), SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)⟩ }
  naturality _ _ _ := rfl

/-- The family of a map to the value at the initial object. -/
def extendFamily {d : I} {K : SSet.{u}} (g : K ⟶ (D.obj o).obj d) : D.Family d K :=
  fun m c => (shiftHom m ⊗ₘ g) ≫ D.act (prefixed hI c) 0 (Fin.last (m + 1)) d

/-- The family of a map to the value at the initial object is compatible. -/
theorem isCompatible_extendFamily {d : I} {K : SSet.{u}} (g : K ⟶ (D.obj o).obj d) :
    D.IsCompatible (D.extendFamily hI g) := by
  intro m' m θ c q x p u
  change (D.act (prefixed hI c) 0 (Fin.last (m + 1)) d).app q
      (⟨fun l => ConePaths.shift (((x l).map θ).comp (p l)), _⟩, g.app q u) =
    (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
      (p, (D.act (prefixed hI (θ.monotone.functor ⋙ c)) 0 (Fin.last (m' + 1)) d).app q
        (⟨fun l => (x l).shift, _⟩, g.app q u))
  have e : HEq ((D.act (prefixed hI (θ.monotone.functor ⋙ c)) 0 (Fin.last (m' + 1)) d).app q
        (⟨fun l => (x l).shift, fun _ _ h => Set.insert_subset_insert
          (Set.image_mono (x.monotone h))⟩, g.app q u))
      ((D.act (prefixed hI c) (extendHom θ 0) (extendHom θ (Fin.last (m' + 1))) d).app q
        (mapChain (extendHom θ) ⟨fun l => (x l).shift, fun _ _ h => Set.insert_subset_insert
          (Set.image_mono (x.monotone h))⟩, g.app q u)) :=
    (D.act_congr (prefixed_restrict hI θ c) _ _ d q _ HEq.rfl).trans
      (heq_of_eq (D.act_map (extendHom θ) (prefixed hI c) _ _ d q _ _))
  rw [eq_of_heq e]
  refine Eq.trans ?_ (D.act_map (succHom m) (prefixed hI c) (θ (Fin.last m')) (Fin.last m) d q p
    _).symm
  refine Eq.trans ?_ (D.act_comp (prefixed hI c) _ _ _ d q _ _ _).symm
  congr 1
  refine Prod.ext (OrderHom.ext _ _ (funext fun l => ?_)) rfl
  exact ConePaths.shift_comp_map θ (x l) (p l)

/-- The natural section of the value at the initial object. -/
def extend : D.obj o ⟶ D.lim where
  app d :=
    { app := fun Δ => ↾fun a =>
        ⟨D.extendFamily hI (SSet.yonedaEquiv.symm a), D.isCompatible_extendFamily hI _⟩
      naturality := fun Δ Δ' f => by
        ext a
        refine Subtype.ext (funext fun m => funext fun c => ?_)
        change (shiftHom m ⊗ₘ SSet.yonedaEquiv.symm (((D.obj o).obj d).map f a)) ≫ _ =
          _ ◁ SSet.stdSimplex.map f.unop ≫ (shiftHom m ⊗ₘ SSet.yonedaEquiv.symm a) ≫ _
        erw [← SSet.yonedaEquiv_symm_naturality_left]
        rfl }
  naturality d d' f := by
    ext Δ a
    refine Subtype.ext (funext fun m => funext fun c => ?_)
    change (shiftHom m ⊗ₘ SSet.yonedaEquiv.symm (((D.obj o).map f).app Δ a)) ≫ _ =
      ((shiftHom m ⊗ₘ SSet.yonedaEquiv.symm a) ≫ _) ≫ _
    rw [← SSet.yonedaEquiv_symm_comp]
    exact ((congrArg ((shiftHom m ⊗ₘ SSet.yonedaEquiv.symm a) ≫ ·)
      (D.act_natural (prefixed hI c) 0 (Fin.last (m + 1)) f)).trans (Category.assoc _ _ _).symm)

/-- The value at the initial object of the family of an element is that element. -/
theorem extend_evalInitial : D.extend hI ≫ D.evalInitial = 𝟙 (D.obj o) := by
  ext d Δ a
  change (D.act (prefixed hI (ComposableArrows.mk₀ o)) 0 (Fin.last 1) d).app Δ
    (⟨fun _ => (ConePaths.refl (0 : Fin 1)).shift, fun _ _ _ => le_rfl⟩,
      (SSet.yonedaEquiv.symm a).app Δ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop))) = a
  have ha : (SSet.yonedaEquiv.symm a).app Δ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)) = a :=
    SSet.yonedaEquiv.apply_symm_apply a
  rw [ha]
  apply eq_of_heq
  refine (D.act_congr (prefixed_mk₀ hI) _ _ d Δ _ HEq.rfl).trans ?_
  refine (heq_of_eq (D.act_map _ (ComposableArrows.mk₀ o) _ _ d Δ _ _)).trans (heq_of_eq ?_)
  refine Eq.trans ?_ (D.act_refl (ComposableArrows.mk₀ o) (0 : Fin 1) d Δ a)
  congr 1
  refine Prod.ext (OrderHom.ext _ _ (funext fun l => Paths.ext ?_)) rfl
  exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, Set.mem_insert _ _, rfl⟩,
    fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- The family that runs from a family to the extension of its value at the initial object, at
the times given by a map to the interval. -/
def homotopyFamily {d : I} {K : SSet.{u}} (φ : D.Family d K) (κ : K ⟶ Δ[1]) : D.Family d K :=
  fun m c => lift (_ ◁ κ ≫ prependHom m) (snd _ _) ≫ φ (m + 1) (prefixed hI c)

/-- The homotopy family of a compatible family is compatible. -/
theorem isCompatible_homotopyFamily {d : I} {K : SSet.{u}} {φ : D.Family d K}
    (hφ : D.IsCompatible φ) (κ : K ⟶ Δ[1]) : D.IsCompatible (D.homotopyFamily hI φ κ) := by
  intro m' m θ c q x p u
  have step := hφ (m' + 1) (m + 1) (extendHom θ) (prefixed hI c) q
    ((prependHom m').app q (x, κ.app q u)) (mapChain (succHom m) p) u
  refine Eq.trans ?_ ((step.trans ?_))
  · change (φ (m + 1) (prefixed hI c)).app q
      ((prependHom m).app q (coneCompChain (coneMapChain θ x) p, κ.app q u), u) = _
    congr 1
    refine Prod.ext (OrderHom.ext _ _ (funext fun l => ?_)) rfl
    exact ConePaths.prepend_comp_map θ (x l) (p l) _
  · refine Eq.trans ?_ (D.act_map (succHom m) (prefixed hI c) (θ (Fin.last m')) (Fin.last m) d q p
      _).symm
    congr 1
    refine Prod.ext rfl (eq_of_heq ?_)
    exact (D.family_congr φ (prefixed_restrict hI θ c).symm q _ u).trans HEq.rfl

/-- The homotopy on the value of the limit at an object of the index. -/
def homotopy (d : I) : D.lim.obj d ⊗ Δ[1] ⟶ D.lim.obj d where
  app Δ := ↾fun φt =>
    ⟨D.homotopyFamily hI φt.1.1 (SSet.yonedaEquiv.symm φt.2),
      D.isCompatible_homotopyFamily hI φt.1.2 _⟩
  naturality Δ Δ' f := by
    ext ⟨φ, t⟩
    refine Subtype.ext (funext fun m => funext fun c => ?_)
    change lift (_ ◁ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f t) ≫ prependHom m) (snd _ _) ≫
        (_ ◁ SSet.stdSimplex.map f.unop ≫ φ.1 (m + 1) (prefixed hI c)) =
      _ ◁ SSet.stdSimplex.map f.unop ≫
        lift (_ ◁ SSet.yonedaEquiv.symm t ≫ prependHom m) (snd _ _) ≫
          φ.1 (m + 1) (prefixed hI c)
    erw [← SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- At time zero the homotopy is the identity. -/
theorem ι₀_homotopy (d : I) : SSet.ι₀ ≫ D.homotopy hI d = 𝟙 _ := by
  refine NatTrans.ext (funext fun Δ => ?_)
  ext φ
  refine Subtype.ext (funext fun m => funext fun c => ?_)
  refine NatTrans.ext (funext fun q => ?_)
  ext ⟨(x : Fin (q.unop.len + 1) →o ConePaths (Fin.last m)), u⟩
  have step := φ.2 m (m + 1) (succHom m) (prefixed hI c) q x
    (constChain (Paths.refl (Fin.last (m + 1)))) u
  refine Eq.trans ?_ (step.trans ?_)
  · change (φ.1 (m + 1) (prefixed hI c)).app q (⟨fun l => (x l).prepend 0, _⟩, u) = _
    congr 1
    refine Prod.ext (OrderHom.ext _ _ (funext fun l => ?_)) rfl
    exact ConePaths.prepend_zero (x l)
  · exact D.act_refl (prefixed hI c) (Fin.last (m + 1)) d q _

/-- At time one the homotopy is the extension of the value at the initial object. -/
theorem ι₁_homotopy (d : I) :
    SSet.ι₁ ≫ D.homotopy hI d = D.evalInitial.app d ≫ (D.extend hI).app d := by
  refine NatTrans.ext (funext fun Δ => ?_)
  ext φ
  refine Subtype.ext (funext fun m => funext fun c => ?_)
  refine NatTrans.ext (funext fun q => ?_)
  ext ⟨(x : Fin (q.unop.len + 1) →o ConePaths (Fin.last m)), u⟩
  have step := φ.2 0 (m + 1) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ (prefixed hI c) q
    (constChain (ConePaths.refl (0 : Fin 1))) ((shiftHom m).app q x) u
  refine Eq.trans ?_ (step.trans ?_)
  · change (φ.1 (m + 1) (prefixed hI c)).app q (⟨fun l => (x l).prepend 1, _⟩, u) = _
    congr 1
    refine Prod.ext (OrderHom.ext _ _ (funext fun l => ?_)) rfl
    exact ConePaths.prepend_one (x l)
  · change _ = (D.act (prefixed hI c) 0 (Fin.last (m + 1)) d).app q ((shiftHom m).app q x,
      (SSet.yonedaEquiv.symm ((φ.1 0 (ComposableArrows.mk₀ o)).app Δ
        (constChain (ConePaths.refl (0 : Fin 1)),
          SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)))).app q u)
    congr 1
    refine Prod.ext rfl (eq_of_heq ((D.family_congr φ.1 (const_prefixed hI c) q _ u).trans
      (heq_of_eq ?_)))
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ.1 0 (ComposableArrows.mk₀ o))
      (SSet.stdSimplex.objEquiv u).op
      ⟨constChain (ConePaths.refl (0 : Fin 1)), SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)⟩)
    congr 1
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.objEquiv.injective
    exact (Category.comp_id _).symm

/-- The value at the initial object is a weak homotopy equivalence at every object of the
index. -/
theorem isWeakEquivalence_evalInitial (hI : IsInitial o) (d : I) :
    IsWeakEquivalence ((D.evalInitial (o := o)).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ ((D.extend hI).app d) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := D.homotopy hI d
        h₀ := D.ι₀_homotopy hI d
        h₁ := D.ι₁_homotopy hI d
        rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rw [← NatTrans.comp_app, D.extend_evalInitial hI]
    rfl

end CoherentFunctor

end CobordismGeneral.CoherentLimits
