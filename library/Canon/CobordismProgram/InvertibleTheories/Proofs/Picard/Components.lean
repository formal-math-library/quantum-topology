import Canon.HigherCat.LoopGamma
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.PiComponents

/-!
# The maximal Picard subgroupoid as a union of components

In a symmetric monoidal `(∞, n)`-category a point over `⟨k⟩` is determined up to paths by its
`k` components over `⟨1⟩`. Hence the invertible objects are closed under products, a cell over
`⟨k⟩` whose components are invertible is invertible, and the maximal Picard subgroupoid is at
every level the union of the path components whose Segal components consist of invertible
objects and morphisms.

## Main statements

* `CobordismProgram.isInvertibleObj_objMap_of_segalMorphism`,
  `CobordismProgram.isInvertible_map_of_segalMorphism`: invertibility is read on components.
* `CobordismProgram.mem_range_inclusion_of_segalMorphism`: so is membership in the subgroupoid.
* `CobordismProgram.isComponentInclusion_picard`: it is a union of components.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace TensorCat

universe u

namespace CobordismProgram

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Functoriality of `C` on the points of a level. -/
theorem app_map_comp {a b c : SegalGamma} (f : a ⟶ b) (g : b ⟶ c)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (z : ((C.obj a).obj K) _⦋0⦌) :
    ((C.map g).app K).app (op ⦋0⦌) (((C.map f).app K).app (op ⦋0⦌) z) =
      ((C.map (f ≫ g)).app K).app (op ⦋0⦌) z := by
  rw [C.map_comp]
  rfl

/-- The value of a morphism given by its values off the base point. -/
theorem ofFun_apply_succ {a b : ℕ} (g : Fin a → Fin (b + 1)) (i : Fin a) :
    (SegalGamma.ofFun g).hom.toFun i.succ = g i :=
  rfl

/-- The value of a Segal morphism. -/
theorem segalMorphism_apply (a : ℕ) (β : Fin a) (x : Fin (a + 1)) :
    (SegalGamma.segalMorphism a β).hom.toFun x =
      if (x : ℕ) = β.val + 1 then (1 : Fin 2) else 0 :=
  rfl

/-- The value of the morphism that folds two points to one. -/
theorem foldMorphism_apply (x : Fin 3) :
    (foldMorphism.hom.toFun x : Fin 2) = if x = 0 then (0 : Fin 2) else 1 :=
  rfl

variable (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- The levels of a symmetric monoidal `(∞, n)`-category are Kan complexes. -/
theorem kanComplex_obj (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((C.obj m).obj K) :=
  (hC.2 m).2.1 K.unop

include hC in
/-- Points over `⟨k⟩` with components in the same path components lie in one path component. -/
theorem π₀_mk_eq_of_segalMorphism (k : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ)
    {a b : ((C.obj k).obj K) _⦋0⦌}
    (h : ∀ β, SSet.π₀.mk (((C.map (SegalGamma.segalMorphism k β)).app K).app (op ⦋0⦌) a) =
      SSet.π₀.mk (((C.map (SegalGamma.segalMorphism k β)).app K).app (op ⦋0⦌) b)) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  refine (hC.1.2 k K).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_forall_pi_π fun β => ?_
  simp only [← NatTrans.comp_app_apply, Limits.Pi.lift_π]
  exact h β

include hC in
/-- Every tuple of points over `⟨1⟩` is, up to paths, the tuple of components of a point over
`⟨k⟩`. -/
theorem exists_segalMorphism_lift (k : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (x : Fin k → ((C.obj (1 : ℕ)).obj K) _⦋0⦌) :
    ∃ a : ((C.obj k).obj K) _⦋0⦌, ∀ β,
      SSet.π₀.mk (((C.map (SegalGamma.segalMorphism k β)).app K).app (op ⦋0⦌) a) =
        SSet.π₀.mk (x β) := by
  let L : Δ[0] ⟶ ∏ᶜ fun _ : Fin k => (C.obj (1 : ℕ)).obj K :=
    Limits.Pi.lift fun β => SSet.const (x β)
  obtain ⟨c, hc⟩ := (hC.1.2 k K).bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv L))
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨a, fun β => ?_⟩
  have h := congrArg (SSet.mapπ₀ (Limits.Pi.π (fun _ : Fin k => (C.obj (1 : ℕ)).obj K) β)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp,
    Limits.Pi.lift_π, SSet.yonedaEquiv_const, ← NatTrans.comp_app_apply,
    Limits.Pi.lift_π] at h
  exact h

include hC in
/-- An object over `⟨k⟩` whose components are invertible has invertible images under all maps
to `⟨1⟩`: invertible objects are closed under the monoidal product and contain the units. -/
theorem isInvertibleObj_objMap_of_segalMorphism {k : ℕ} {t : (C.obj k).Obj}
    (ht : ∀ β, IsInvertibleObj C (objMap (C.map (SegalGamma.segalMorphism k β)) t))
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) : IsInvertibleObj C (objMap (C.map φ) t) := by
  have hobj : ∀ {a b : (C.obj (1 : ℕ)).Obj}, IsEquivalentObj (C.obj (1 : ℕ)) a b →
      SSet.π₀.mk a = SSet.π₀.mk b :=
    fun {a b} h => (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) a b).1 h
  choose y p e hp₀ hp₁ hp₂ using ht
  obtain ⟨q, hq⟩ := exists_segalMorphism_lift hC (k + k) (op (zeroIndex n))
    (Fin.append (fun β => objMap (C.map (SegalGamma.segalMorphism k β)) t) y)
  obtain ⟨e₀, -⟩ := exists_segalMorphism_lift hC 0 (op (zeroIndex n)) fun β => β.elim0
  -- the first half, the pairs and the second half of a tuple of length `2k`
  let fst' : @Quiver.Hom SegalGamma _ (k + k : ℕ) (k : ℕ) :=
    SegalGamma.ofFun (Fin.append (fun β => β.succ) fun _ => 0)
  let pair : @Quiver.Hom SegalGamma _ (k + k : ℕ) (k : ℕ) :=
    SegalGamma.ofFun (Fin.append (fun β => β.succ) fun β => β.succ)
  let two : @Quiver.Hom SegalGamma _ (k + k : ℕ) (2 : ℕ) :=
    SegalGamma.ofFun (Fin.append
      (fun β => if φ.hom.toFun β.succ = (1 : Fin 2) then (1 : Fin 3) else 0)
      fun β => if φ.hom.toFun β.succ = (1 : Fin 2) then (2 : Fin 3) else 0)
  let sel : Fin k → @Quiver.Hom SegalGamma _ (k + k : ℕ) (2 : ℕ) := fun γ =>
    SegalGamma.ofFun (Fin.append (fun β => if β = γ then (1 : Fin 3) else 0)
      fun β => if β = γ then (2 : Fin 3) else 0)
  have ext₁ : ∀ {f g : @Quiver.Hom SegalGamma _ (k + k : ℕ) (1 : ℕ)},
      (∀ β, f.hom.toFun (Fin.castAdd k β).succ = g.hom.toFun (Fin.castAdd k β).succ) →
      (∀ β, f.hom.toFun (Fin.natAdd k β).succ = g.hom.toFun (Fin.natAdd k β).succ) → f = g :=
    fun {f g} h₁ h₂ => SegalGamma.hom_ext fun j => Fin.cases
      (f.hom.map_point.trans g.hom.map_point.symm) (fun i => Fin.addCases h₁ h₂ i) j
  have hbit : ∀ x : Fin 2, x = if x = 1 then 1 else 0 := by decide
  -- the components of the images of `q`
  have hfst : SSet.π₀.mk (objMap (C.map fst') q) = SSet.π₀.mk t := by
    refine π₀_mk_eq_of_segalMorphism hC k _ fun γ => ?_
    have e₁ : fst' ≫ SegalGamma.segalMorphism k γ =
        SegalGamma.segalMorphism (k + k) (Fin.castAdd k γ) := by
      refine ext₁ (fun β => ?_) (fun β => ?_) <;>
        simp only [SegalGamma.comp_toFun, ofFun_apply_succ, segalMorphism_apply, fst',
          Fin.append_left, Fin.append_right, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd]
      exact (if_neg (by simp)).trans (if_neg (by omega)).symm
    rw [objMap, app_map_comp, e₁]
    exact (hq _).trans (congrArg SSet.π₀.mk (Fin.append_left _ _ γ))
  have hsel : ∀ γ, SSet.π₀.mk (objMap (C.map (sel γ)) q) = SSet.π₀.mk (p γ) := by
    intro γ
    refine π₀_mk_eq_of_segalMorphism hC 2 _ fun b => ?_
    fin_cases b
    · have e₁ : sel γ ≫ SegalGamma.segalMorphism 2 0 =
          SegalGamma.segalMorphism (k + k) (Fin.castAdd k γ) := by
        refine ext₁ (fun β => ?_) (fun β => ?_) <;>
          simp only [SegalGamma.comp_toFun, ofFun_apply_succ, segalMorphism_apply, sel,
            Fin.append_left, Fin.append_right, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd] <;>
          rcases eq_or_ne β γ with h | h
        · subst h
          rw [if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg h, if_neg (by simp), if_neg (fun hh => h (Fin.ext (by omega)))]
        · subst h
          rw [if_pos rfl, if_neg (by decide), if_neg (by omega)]
        · rw [if_neg h, if_neg (by simp), if_neg (by omega)]
      rw [objMap, app_map_comp, show (sel γ ≫ SegalGamma.segalMorphism 2 ⟨0, by omega⟩) = _ from e₁]
      exact ((hq _).trans (congrArg SSet.π₀.mk (Fin.append_left _ _ γ))).trans (hobj (hp₀ γ)).symm
    · have e₁ : sel γ ≫ SegalGamma.segalMorphism 2 1 =
          SegalGamma.segalMorphism (k + k) (Fin.natAdd k γ) := by
        refine ext₁ (fun β => ?_) (fun β => ?_) <;>
          simp only [SegalGamma.comp_toFun, ofFun_apply_succ, segalMorphism_apply, sel,
            Fin.append_left, Fin.append_right, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd] <;>
          rcases eq_or_ne β γ with h | h
        · subst h
          rw [if_pos rfl, if_neg (by decide), if_neg (by omega)]
        · rw [if_neg h, if_neg (by simp), if_neg (by omega)]
        · subst h
          rw [if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg h, if_neg (by simp), if_neg (fun hh => h (Fin.ext (by omega)))]
      rw [objMap, app_map_comp, show (sel γ ≫ SegalGamma.segalMorphism 2 ⟨1, by omega⟩) = _ from e₁]
      exact ((hq _).trans (congrArg SSet.π₀.mk (Fin.append_right _ _ γ))).trans (hobj (hp₁ γ)).symm
  have hpair : SSet.π₀.mk (objMap (C.map pair) q) =
      SSet.π₀.mk (objMap (C.map (SegalGamma.unitHom k)) e₀) := by
    refine π₀_mk_eq_of_segalMorphism hC k _ fun γ => ?_
    have e₁ : pair ≫ SegalGamma.segalMorphism k γ = sel γ ≫ foldMorphism := by
      refine ext₁ (fun β => ?_) (fun β => ?_) <;>
        simp only [SegalGamma.comp_toFun, ofFun_apply_succ, segalMorphism_apply, foldMorphism_apply,
          pair, sel, Fin.append_left, Fin.append_right, Fin.val_succ] <;>
        rcases eq_or_ne β γ with h | h
      · subst h
        simp
      · simp [h, Fin.val_inj]
      · subst h
        simp
      · simp [h, Fin.val_inj]
    rw [objMap, objMap, app_map_comp, app_map_comp, e₁, ← app_map_comp]
    refine (SSet.mapπ₀_mk ((C.map foldMorphism).app _) _).symm.trans ?_
    refine (congrArg (SSet.mapπ₀ _) (hsel γ)).trans ?_
    rw [SSet.mapπ₀_mk]
    refine (hobj (hp₂ γ)).trans ?_
    have h₀ : SSet.π₀.mk (e γ) = SSet.π₀.mk e₀ :=
      π₀_mk_eq_of_segalMorphism hC 0 _ fun β => β.elim0
    refine ((SSet.mapπ₀_mk ((C.map unitMorphism).app _) _).symm.trans
      (congrArg (SSet.mapπ₀ _) h₀)).trans ((SSet.mapπ₀_mk _ _).trans ?_)
    rw [SegalGamma.hom_zero_ext (SegalGamma.unitHom k ≫ SegalGamma.segalMorphism k γ) unitMorphism]
  -- the pair of `φ` of the first and of the second half
  refine ⟨objMap (C.map (two ≫ SegalGamma.segalMorphism 2 1)) q, objMap (C.map two) q, e₀,
    ?_, ?_, ?_⟩ <;> rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _)]
  · have e₁ : two ≫ SegalGamma.segalMorphism 2 0 = fst' ≫ φ := by
      refine ext₁ (fun β => ?_) (fun β => ?_) <;>
        simp only [SegalGamma.comp_toFun, ofFun_apply_succ, segalMorphism_apply, two, fst',
          Fin.append_left, Fin.append_right]
      · by_cases h : φ.hom.toFun β.succ = (1 : Fin 2)
        · simp only [h, ↓reduceIte]
          rfl
        · simp only [h, ↓reduceIte]
          exact ((hbit _).trans (if_neg h)).symm
      · refine Eq.trans ?_ φ.hom.map_point.symm
        split_ifs with h₁ h₂
        · simp at h₂
        · rfl
        · simp at *
        · rfl
    rw [objMap, objMap, app_map_comp, e₁, ← app_map_comp]
    exact (SSet.mapπ₀_mk ((C.map φ).app _) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) hfst).trans (SSet.mapπ₀_mk _ _))
  · rw [objMap, objMap, app_map_comp]
  · have e₁ : two ≫ foldMorphism = pair ≫ φ := by
      refine ext₁ (fun β => ?_) (fun β => ?_) <;>
        simp only [SegalGamma.comp_toFun, ofFun_apply_succ, foldMorphism_apply, two, pair,
          Fin.append_left, Fin.append_right] <;>
        by_cases h : φ.hom.toFun β.succ = (1 : Fin 2)
      all_goals first
        | (simp only [h, ↓reduceIte]; rfl)
        | (simp only [h, ↓reduceIte]; exact ((hbit _).trans (if_neg h)).symm)
    rw [objMap, objMap, app_map_comp, e₁, ← app_map_comp]
    refine (SSet.mapπ₀_mk ((C.map φ).app _) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) hpair).trans ((SSet.mapπ₀_mk _ _).trans ?_))
    rw [objMap, app_map_comp, SegalGamma.hom_zero_ext (SegalGamma.unitHom k ≫ φ) unitMorphism]

include hC in
/-- The simplicial space of `j`-morphisms over any `⟨k⟩` is a complete Segal space. -/
theorem isCompleteSegalSpace_cellLine (k : SegalGamma) {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    IsCompleteSegalSpace ((C.obj k).cellLine j) := by
  have h := (hC.2 k).2.2 ⟨j - 1, by omega⟩ (fun _ => ⦋1⦌)
  have e : Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor j n =
      sliceFunctor (⟨j - 1, by omega⟩ : Fin n) (zeroAfter ⟨j - 1, by omega⟩ fun _ => ⦋1⦌) := by
    refine Functor.pi_ext _ _ fun i => ?_
    simp only [cellIndexFunctor, sliceFunctor, Functor.assoc, Functor.pi'_eval]
    simp only [zeroAfter, Fin.ext_iff, Fin.lt_def]
    split_ifs <;> first | rfl | omega
  change IsCompleteSegalSpace ((Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor j n).op ⋙ C.obj k)
  rw [e]
  exact h

include hC in
/-- A `j`-morphism over `⟨k⟩` with invertible components is invertible. -/
theorem isInvertible_of_segalMorphism {k j : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    {s : (((C.obj k).cellLine j) _⦋1⦌) _⦋0⦌}
    (hs : ∀ β, IsInvertible ((C.obj (1 : ℕ)).cellLine j)
      (((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌) s)) :
    IsInvertible ((C.obj k).cellLine j) s := by
  -- in a complete Segal space an invertible arrow is, up to a path, an identity
  have hid : ∀ β, ∃ z : (((C.obj (1 : ℕ)).cellLine j) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk ((((C.obj (1 : ℕ)).cellLine j).σ 0).app (op ⦋0⦌) z) = SSet.π₀.mk
        (((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌) s) := by
    intro β
    let X := (C.obj (1 : ℕ)).cellLine j
    have hmem : ((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌) s ∈
        (invSpace X).obj (op ⦋0⦌) := fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.const_eq_id]
      exact (congrArg (IsInvertible X) ((X _⦋1⦌).map_id_apply (op ⦋0⦌) _)).mpr (hs β)
    obtain ⟨c, hc⟩ := ((isCompleteSegalSpace_cellLine hC _ hj hjn).2).bijective_mapπ₀.2
      (SSet.π₀.mk ⟨_, hmem⟩)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨z, ?_⟩
    have h := congrArg (SSet.mapπ₀ (invSpace X).ι) hc
    exact (SSet.mapπ₀_mk _ _).symm.trans (h.trans (SSet.mapπ₀_mk _ _))
  choose z hz using hid
  obtain ⟨x, hx⟩ := exists_segalMorphism_lift hC k _ z
  have key : SSet.π₀.mk ((((C.obj k).cellLine j).σ 0).app (op ⦋0⦌) x) = SSet.π₀.mk s := by
    refine π₀_mk_eq_of_segalMorphism hC k _ fun β => ?_
    refine (congrArg SSet.π₀.mk ?_).trans ((SSet.mapπ₀_mk
      (((C.obj (1 : ℕ)).cellLine j).σ 0) _).symm.trans ((congrArg (SSet.mapπ₀ _) (hx β)).trans
        ((SSet.mapπ₀_mk _ _).trans (hz β))))
    exact congrArg (fun t : ((C.obj k).cellLine j) _⦋0⦌ ⟶ ((C.obj (1 : ℕ)).cellLine j) _⦋1⦌ =>
        t.app (op ⦋0⦌) x)
      ((Picard.cellLineMap j (C.map (SegalGamma.segalMorphism k β))).naturality
        (SimplexCategory.σ (0 : Fin 1)).op)
  exact (isInvertible_congr_of_π₀_mk_eq (fun _ => kanComplex_obj hC _ _) key).1
    (HigherCat.isInvertible_degenerate ((C.obj k).cellLine j) x)

include hC in
/-- A `j`-morphism over `⟨k⟩` with invertible components has invertible images. -/
theorem isInvertible_map_of_segalMorphism {k j : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    {s : (((C.obj k).cellLine j) _⦋1⦌) _⦋0⦌}
    (hs : ∀ β, IsInvertible ((C.obj (1 : ℕ)).cellLine j)
      (((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌) s))
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) :
    IsInvertible ((C.obj (1 : ℕ)).cellLine j) (((C.map φ).app _).app (op ⦋0⦌) s) :=
  (isInvertible_of_segalMorphism hC hj hjn hs).map
    (Picard.cellLineMap j (C.map φ))

/-- A point is kept when all its cut-out objects and morphisms are invertible. -/
theorem mem_range_inclusion_iff_part (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ)
    (z : ((C.obj k).obj m) _⦋0⦌) :
    z ∈ Set.range ((((picardSubgroupoid.inclusion C).app k).app m).app (op ⦋0⦌)) ↔
      ∀ φ : @Quiver.Hom SegalGamma _ k (1 : ℕ),
        (∀ g : zeroIndex n ⟶ m.unop, IsInvertibleObj C
          (((C.map φ).app (op (zeroIndex n))).app (op ⦋0⦌)
            (((C.obj k).map g.op).app (op ⦋0⦌) z))) ∧
          ∀ j, 0 < j → j ≤ n → ∀ g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ m.unop,
            IsInvertible ((C.obj (1 : ℕ)).cellLine j)
              (((C.map φ).app _).app (op ⦋0⦌) (((C.obj k).map g.op).app (op ⦋0⦌) z)) := by
  rw [Picard.mem_range_inclusion_iff]
  constructor
  · intro h φ
    refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
    · rw [← Picard.part_eq_app_map]
      exact (h φ (𝟙 _)).1 g
    · rw [← Picard.part_eq_app_map]
      exact (h φ (𝟙 _)).2 j hj hjn g
  · intro h φ v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
    · rw [Picard.part_eq_app_map]
      exact (h φ).1 g
    · rw [Picard.part_eq_app_map]
      exact (h φ).2 j hj hjn g

include hC in
/-- A point over `⟨k⟩` is kept as soon as all cut-out objects and morphisms of its components
are invertible. -/
theorem mem_range_inclusion_of_segalMorphism {k : ℕ} (m : (Fin n → SimplexCategory)ᵒᵖ)
    (z : ((C.obj k).obj m) _⦋0⦌)
    (hobj : ∀ β, ∀ g : zeroIndex n ⟶ m.unop, IsInvertibleObj C
      (((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌)
        (((C.obj k).map g.op).app (op ⦋0⦌) z)))
    (hmor : ∀ β j, 0 < j → j ≤ n → ∀ g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ m.unop,
      IsInvertible ((C.obj (1 : ℕ)).cellLine j)
        (((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌)
          (((C.obj k).map g.op).app (op ⦋0⦌) z))) :
    z ∈ Set.range ((((picardSubgroupoid.inclusion C).app k).app m).app (op ⦋0⦌)) :=
  (mem_range_inclusion_iff_part _ m z).2 fun φ =>
    ⟨fun g => isInvertibleObj_objMap_of_segalMorphism hC (fun β => hobj β g) φ,
      fun j hj hjn g =>
        isInvertible_map_of_segalMorphism hC hj hjn (fun β => hmor β j hj hjn g) φ⟩

include hC in
/-- At every level the maximal Picard subgroupoid is a union of path components. -/
theorem isComponentInclusion_picard (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((picardSubgroupoid.inclusion C).app k).app m) where
  injective _ := Subtype.val_injective
  mem_range := by
    intro a s v hv
    refine (Picard.mem_range_inclusion_iff_forall_vertex C k m s).2 fun w => ?_
    have hπ : SSet.π₀.mk (((C.obj k).obj m).map v.op s) =
        SSet.π₀.mk (((C.obj k).obj m).map w.op s) := by
      rw [SimplexCategory.eq_const_of_zero v, SimplexCategory.eq_const_of_zero w]
      exact π₀_mk_vertex_eq s _ _
    rw [mem_range_inclusion_iff_part] at hv ⊢
    have push : ∀ {i : Fin n → SimplexCategory} (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ))
        (g : i ⟶ m.unop),
        SSet.π₀.mk (((C.map φ).app (op i)).app (op ⦋0⦌) (((C.obj k).map g.op).app (op ⦋0⦌)
          (((C.obj k).obj m).map v.op s))) =
        SSet.π₀.mk (((C.map φ).app (op i)).app (op ⦋0⦌) (((C.obj k).map g.op).app (op ⦋0⦌)
          (((C.obj k).obj m).map w.op s))) := fun φ g => by
      have h := congrArg (SSet.mapπ₀ ((C.obj k).map g.op ≫ (C.map φ).app _)) hπ
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
      exact h
    exact fun φ => ⟨fun g => (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _) (push φ g)).1
        ((hv φ).1 g),
      fun j hj hjn g => (isInvertible_cellLine_congr_of_π₀_mk_eq (hC.2 _) j (push φ g)).1
        ((hv φ).2 j hj hjn g)⟩

end CobordismProgram
