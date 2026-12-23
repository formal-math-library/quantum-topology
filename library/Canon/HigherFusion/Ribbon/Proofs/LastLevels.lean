import Canon.TangleGeneral.Higher.Proofs.Pairs.Products
import Canon.TangleGeneral.Local.Proofs.Diagonal
import Canon.TangleGeneral.Local.Proofs.Grid
import Canon.TangleGeneral.Local.Proofs.LastSimplex

/-!
# Locality level by level in a last direction

The restrictions of a diagram in `N + 1` directions to the values of the last index form a
simplicial diagram in `N` directions.  A map whose restrictions are all local is local: it is
filtered by the degrees of the last index, as the diagonal of a simplicial diagram is.  So what
is known for configurations in two directions holds when their colours vary with a third one.

## Main definitions

* `HigherFusion.lastLevels`: the simplicial diagram of the restrictions.

## Main results

* `HigherFusion.isLocal_of_lastLevels`: **locality level by level.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open TangleGeneral.Local Canon.MultiSimplicialSpace

noncomputable section

namespace HigherFusion

variable {N : ℕ}

/-- A map of simplices in the last place of multi-indices. -/
def lastPlaceMap {v w : SimplexCategory} (g : v ⟶ w) :
    snocFunctor (N := N) v ⟶ snocFunctor w where
  app a := Fin.lastCases
    (motive := fun j => (snocFunctor v).obj a j ⟶ (snocFunctor w).obj a j)
    (eqToHom (snocFunctor_obj_last v a) ≫ g ≫ eqToHom (snocFunctor_obj_last w a).symm)
    fun j => eqToHom ((snocFunctor_obj_castSucc v a j).trans
      (snocFunctor_obj_castSucc w a j).symm)
  naturality a b f := by
    funext j
    change (snocFunctor v).map f j ≫ _ = _ ≫ (snocFunctor w).map f j
    induction j using Fin.lastCases <;>
      simp [snocFunctor_map_last, snocFunctor_map_castSucc]

/-- Maps in the last place compose. -/
theorem lastPlaceMap_comp {u v w : SimplexCategory} (f : u ⟶ v) (g : v ⟶ w) :
    lastPlaceMap (N := N) (f ≫ g) = lastPlaceMap f ≫ lastPlaceMap g := by
  refine NatTrans.ext (funext fun a => funext fun j => ?_)
  change (lastPlaceMap (f ≫ g)).app a j = (lastPlaceMap f).app a j ≫ (lastPlaceMap g).app a j
  induction j using Fin.lastCases <;> simp [lastPlaceMap]

/-- The identity in the last place. -/
theorem lastPlaceMap_id (v : SimplexCategory) :
    lastPlaceMap (N := N) (𝟙 v) = 𝟙 (snocFunctor v) := by
  refine NatTrans.ext (funext fun a => funext fun j => ?_)
  change (lastPlaceMap (𝟙 v)).app a j = 𝟙 _
  induction j using Fin.lastCases <;> simp [lastPlaceMap]

/-- A map to the last place followed by a map in it. -/
theorem snocMap_lastPlaceMap {v w : SimplexCategory} (K : Fin (N + 1) → SimplexCategory)
    (f : K (Fin.last N) ⟶ v) (g : v ⟶ w) :
    snocMap K f ≫ (lastPlaceMap g).app ((initFunctor N).obj K) = snocMap K (f ≫ g) := by
  funext j
  change snocMap K f j ≫ (lastPlaceMap g).app _ j = _
  induction j using Fin.lastCases with
  | last => simp [lastPlaceMap, snocMap_last]
  | cast j =>
    simp only [lastPlaceMap, snocMap_castSucc, Fin.lastCases_castSucc]
    exact eqToHom_trans _ _

/-- **The restrictions to the values of the last index**, as a simplicial diagram. -/
def lastLevels : Diagram (N + 1) ⥤ SimplexCategoryᵒᵖ ⥤ Diagram N where
  obj B :=
    { obj := fun a => (snocFunctor a.unop).op ⋙ B
      map := fun g => Functor.whiskerRight (NatTrans.op (lastPlaceMap g.unop)) B
      map_id := fun a => by
        ext d : 2
        change B.map ((lastPlaceMap (𝟙 a.unop)).app d.unop).op = _
        rw [lastPlaceMap_id]
        exact B.map_id _
      map_comp := fun f g => by
        ext d : 2
        change B.map ((lastPlaceMap (g.unop ≫ f.unop)).app d.unop).op = B.map _ ≫ B.map _
        rw [lastPlaceMap_comp, ← B.map_comp]
        rfl }
  map β :=
    { app := fun a => Functor.whiskerLeft (snocFunctor a.unop).op β
      naturality := fun a b g => by
        ext d : 2
        exact β.naturality _ }

/-- A multi-index is its beginning followed by its last place. -/
instance isIso_snocMap_id (K : Fin (N + 1) → SimplexCategory) :
    IsIso (snocMap K (𝟙 (K (Fin.last N)))) :=
  (isIso_pi_iff _).2 fun j => by
    induction j using Fin.lastCases with
    | last =>
      rw [snocMap_last, Category.id_comp]
      exact (eqToIso (snocFunctor_obj_last _ _).symm).isIso_hom
    | cast j =>
      rw [snocMap_castSucc]
      exact (eqToIso (snocFunctor_obj_castSucc _ _ _).symm).isIso_hom

namespace LastLevels

variable {A B : Diagram (N + 1)} (β : A ⟶ B)

variable (B) in
/-- A simplex of a restriction moved by a map into its last index. -/
abbrev attach {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {v : SimplexCategory} (θ : K.unop (Fin.last N) ⟶ v)
    (x : (B.obj (op ((snocFunctor v).obj ((initFunctor N).obj K.unop)))).obj l) :
    (B.obj K).obj l :=
  (B.map (snocMap K.unop θ).op).app l x

/-- The simplices in the image or from last indices of degree below `n`. -/
def skel (n : ℕ) : Sub B :=
  Sub.ofMem (fun {K l} z => (Sub.range β).Mem z ∨
      ∃ (m : ℕ) (_ : m < n) (θ : K.unop (Fin.last N) ⟶ ⦋m⦌)
        (x : (B.obj (op ((snocFunctor ⦋m⦌).obj ((initFunctor N).obj K.unop)))).obj l),
          attach B θ x = z)
    (fun {K l l'} f z h => h.imp ((Sub.range β).mem_map f) fun ⟨m, hm, θ, x, hx⟩ =>
      ⟨m, hm, θ, (B.obj _).map f x,
        (NatTrans.naturality_apply (B.map (snocMap K.unop θ).op) f x).trans
          (congrArg ((B.obj K).map f) hx)⟩)
    fun {K K'} u {l} z h => h.imp ((Sub.range β).mem_app u) fun ⟨m, hm, θ, x, hx⟩ =>
      ⟨m, hm, u.unop (Fin.last N) ≫ θ,
        (B.map ((snocFunctor ⦋m⦌).map ((initFunctor N).map u.unop)).op).app l x, by
        rw [← hx, attach, attach, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
          ← B.map_comp, ← B.map_comp, ← op_comp, ← comp_snocMap, op_comp, Quiver.Hom.op_unop]⟩

/-- The filtration increases. -/
theorem skel_le {n n' : ℕ} (h : n ≤ n') : skel β n ≤ skel β n' :=
  fun _ _ _ hz => hz.imp id fun ⟨m, hm, hy⟩ => ⟨m, hm.trans_le h, hy⟩

/-- The filtration begins with the image. -/
theorem skel_zero : skel β 0 = Sub.range β :=
  Sub.ext fun _ => ⟨fun h => h.resolve_right fun ⟨_, hm, _⟩ => Nat.not_lt_zero _ hm, Or.inl⟩

/-- The filtration exhausts the diagram. -/
theorem iUnion_skel : Sub.iUnion (skel β) = Sub.full B :=
  Sub.ext fun {K l} z => ⟨fun _ => trivial, fun _ => by
    obtain ⟨y, rfl⟩ := ((isIso_iff_bijective _).1
      (inferInstance : IsIso ((B.map (snocMap K.unop (𝟙 _)).op).app l))).2 z
    exact ⟨_, Or.inr ⟨(K.unop (Fin.last N)).len, Nat.lt_succ_self _, 𝟙 _, y, rfl⟩⟩⟩

/-- Moving a simplex is moving its restriction to the last index of the multi-index. -/
theorem attach_eq {n : ℕ} {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (θ : K.unop (Fin.last N) ⟶ ⦋n⦌)
    (y : (B.obj (op ((snocFunctor ⦋n⦌).obj ((initFunctor N).obj K.unop)))).obj l) :
    attach B θ y = attach B (𝟙 _) (DiagonalFiltration.act (lastLevels.obj B)
      (d := op ((initFunctor N).obj K.unop)) θ y) := by
  change (B.map (snocMap K.unop θ).op).app l y =
    (B.map (snocMap K.unop (𝟙 _)).op).app l
      ((B.map ((lastPlaceMap θ).app ((initFunctor N).obj K.unop)).op).app l y)
  rw [← NatTrans.comp_app_apply, ← B.map_comp, ← op_comp, snocMap_lastPlaceMap, Category.id_comp]

/-- Moving in two steps is moving along the composite. -/
theorem attach_act {n m : ℕ} {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (θ : K.unop (Fin.last N) ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋m⦌)
    (x : (B.obj (op ((snocFunctor ⦋m⦌).obj ((initFunctor N).obj K.unop)))).obj l) :
    attach B θ (DiagonalFiltration.act (lastLevels.obj B)
        (d := op ((initFunctor N).obj K.unop)) g x) = attach B (θ ≫ g) x := by
  exact (attach_eq θ _).trans ((congrArg (attach B (𝟙 _))
    (DiagonalFiltration.act_comp (lastLevels.obj B)
      (d := op ((initFunctor N).obj K.unop)) θ g x).symm).trans (attach_eq (θ ≫ g) x).symm)

/-- A moved simplex is in the previous stage exactly when its first factor is in the image or
collapsed or its last place is not surjective. -/
theorem mem_skel_attach (n : ℕ) {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (θ : K.unop (Fin.last N) ⟶ ⦋n⦌)
    (y : (B.obj (op ((snocFunctor ⦋n⦌).obj ((initFunctor N).obj K.unop)))).obj l) :
    (skel β n).Mem (attach B θ y) ↔
      (DiagonalFiltration.part (lastLevels.map β) n n).Mem
          (K := op ((initFunctor N).obj K.unop)) y ∨
        ¬ Function.Surjective θ.toOrderHom := by
  let Z := lastLevels.obj B
  let α := lastLevels.map β
  let d : (Fin N → SimplexCategory)ᵒᵖ := op ((initFunctor N).obj K.unop)
  let ψ := (B.map (snocMap K.unop (𝟙 _)).op).app l
  have hψ : Function.Injective ψ := ((isIso_iff_bijective ψ).1 inferInstance).1
  constructor
  · intro hz
    by_cases hθ : Function.Surjective θ.toOrderHom
    swap
    · exact Or.inr hθ
    refine Or.inl ?_
    obtain ⟨c, hc, -⟩ := DiagonalFiltration.exists_section hθ 0
    have hret : DiagonalFiltration.act Z c (DiagonalFiltration.act Z (d := d) θ y) = y := by
      refine (DiagonalFiltration.act_comp Z c θ y).symm.trans ?_
      rw [hc]
      exact DiagonalFiltration.act_id Z y
    rcases hz with ⟨w, hw⟩ | ⟨m, hm, θ', y', hy'⟩
    · refine Or.inl (hret ▸ DiagonalFiltration.mem_imageSub_act α c ?_)
      obtain ⟨w, rfl⟩ := ((isIso_iff_bijective _).1
        (inferInstance : IsIso ((A.map (snocMap K.unop (𝟙 _)).op).app l))).2 w
      refine ⟨w, hψ ?_⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (β.naturality (snocMap K.unop (𝟙 _)).op) l) w).symm.trans (hw.trans (attach_eq θ y))
    · refine Or.inr ?_
      have e : DiagonalFiltration.act Z (d := d) θ y = DiagonalFiltration.act Z θ' y' :=
        hψ ((attach_eq θ y).symm.trans (hy'.symm.trans (attach_eq θ' y')))
      rw [← hret, e]
      exact DiagonalFiltration.act_comp Z c θ' y' ▸ DiagonalFiltration.collapsed_of_lt hm _ _
  · rintro ((⟨w, rfl⟩ | h) | h)
    · refine Or.inl ⟨(A.map (snocMap K.unop θ).op).app l w, ?_⟩
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (β.naturality (snocMap K.unop θ).op) l) w
    · obtain ⟨m, hm, g, x, rfl⟩ := DiagonalFiltration.exists_act_of_collapsed h
      exact Or.inr ⟨m, hm, θ ≫ g, x, (attach_act θ g x).symm⟩
    · cases n with
      | zero => exact (h fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      | succ n =>
        obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ h
        exact Or.inr ⟨n, n.lt_succ_self, θ', _, attach_act θ' (SimplexCategory.δ i) y⟩

section TimesLast

variable {M M' : Diagram N} {v : SimplexCategory}

/-- Each restriction of a product with a simplex in the last direction is a product with the
maps into the simplex. -/
def timesLastLevel (M : Diagram N) (v a : SimplexCategory) :
    M ⋙ tensorRight ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (a ⟶ v))) ⟶
      (snocFunctor a).op ⋙ (timesLast v).obj M where
  app d :=
    { app := fun l => ↾fun z => ((M.map (initSnoc a d.unop).op).app l z.1,
        ULift.up (eqToHom (snocFunctor_obj_last a d.unop) ≫ z.2.down))
      naturality := fun l l' f => by
        ext z : 3
        exact Prod.ext (NatTrans.naturality_apply (M.map (initSnoc a d.unop).op) f z.1 :) rfl }
  naturality d d' u := by
    ext l z : 4
    refine Prod.ext ?_ (ULift.ext _ _ ?_)
    · change (M.map (initSnoc a d'.unop).op).app l ((M.map u).app l z.1) =
        (M.map ((initFunctor N).map ((snocFunctor a).map u.unop)).op).app l
          ((M.map (initSnoc a d.unop).op).app l z.1)
      rw [← Quiver.Hom.op_unop u]
      simp only [← NatTrans.comp_app_apply, ← M.map_comp, ← op_comp]
      rw [initSnoc_naturality, Quiver.Hom.op_unop]
    · change eqToHom (snocFunctor_obj_last a d'.unop) ≫ z.2.down =
        (snocFunctor a).map u.unop (Fin.last N) ≫ eqToHom (snocFunctor_obj_last a d.unop) ≫
          z.2.down
      simp [snocFunctor_map_last]

/-- Each restriction of such a product is the product with the maps into the simplex. -/
theorem isIso_timesLastLevel (M : Diagram N) (v a : SimplexCategory) :
    IsIso (timesLastLevel M v a) :=
  isIso_of_bijective _ fun d l => by
    have : IsIso (initSnoc a d.unop) := (isIso_pi_iff _).2 fun j => by
      exact (eqToIso (snocFunctor_obj_castSucc a d.unop j)).isIso_hom
    have h : Function.Bijective ((M.map (initSnoc a d.unop).op).app l) :=
      (isIso_iff_bijective _).1 inferInstance
    let e := eqToIso (snocFunctor_obj_last a d.unop)
    exact h.prodMap (Equiv.bijective
      { toFun := fun g : ULift.{0} (a ⟶ v) => ULift.up.{0} (e.hom ≫ g.down)
        invFun := fun g => ULift.up.{0} (e.inv ≫ g.down)
        left_inv := fun g => ULift.ext _ _ (e.inv_hom_id_assoc g.down)
        right_inv := fun g => ULift.ext _ _ (e.hom_inv_id_assoc g.down) })

/-- The restrictions of a local map times a simplex in the last direction are local. -/
theorem isLocal_lastLevels_timesLast (f : M ⟶ M') (hf : IsLocal f) (a : SimplexCategoryᵒᵖ) :
    IsLocal ((lastLevels.map ((timesLast v).map f)).app a) :=
  IsLocal.of_square
    (show Functor.whiskerRight f (tensorRight _) ≫ timesLastLevel M' v a.unop =
        timesLastLevel M v a.unop ≫ (lastLevels.map ((timesLast v).map f)).app a from
      NatTrans.ext (funext fun d => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => by
        have h : M.map (initSnoc a.unop d.unop).op ≫ f.app _ =
            f.app _ ≫ M'.map (initSnoc a.unop d.unop).op := f.naturality _
        refine Prod.ext ?_ rfl
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h l) z.1).symm))
    (@isLocal_of_isIso _ _ _ _ (isIso_timesLastLevel M v a.unop))
    (@isLocal_of_isIso _ _ _ _ (isIso_timesLastLevel M' v a.unop)) (hf.whiskerRight_tensor _)

/-- In a product with a simplex the stage below its degree is the union of the products with the
subdiagram and with the boundary. -/
theorem mem_skel_timesLast (S : Sub M) (n : ℕ) {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : (M.obj (op ((initFunctor N).obj K.unop))).obj l)
    (θ : K.unop (Fin.last N) ⟶ ⦋n⦌) :
    (skel ((timesLast ⦋n⦌).map S.ι) n).Mem (K := K) (y, ULift.up θ) ↔
      S.Mem y ∨ ¬ Function.Surjective θ.toOrderHom := by
  constructor
  · rintro (⟨w, hw⟩ | ⟨m, hm, θ', ⟨y', ⟨g⟩⟩, hy⟩)
    · have h : w.1.1 = y := congrArg Prod.fst hw
      exact Or.inl (h ▸ w.1.2)
    · refine Or.inr fun hs => ?_
      have hg : snocMap K.unop θ' (Fin.last N) ≫ g = θ := congrArg (fun p => p.2.down) hy
      rw [snocMap_last] at hg
      let q : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌ := eqToHom (snocFunctor_obj_last _ _).symm ≫ g
      have hg' : θ' ≫ q = θ := (Category.assoc _ _ _).symm.trans hg
      have hq : Function.Surjective q.toOrderHom := fun i => by
        obtain ⟨p, hp⟩ := hs i
        exact ⟨θ'.toOrderHom p,
          (congrArg (fun f : K.unop (Fin.last N) ⟶ ⦋n⦌ => f.toOrderHom p) hg').trans hp⟩
      have := Fintype.card_le_of_surjective _ hq
      simp at this
      omega
  · rintro (h | h)
    · exact Or.inl ⟨(⟨y, h⟩, ULift.up θ), rfl⟩
    · cases n with
      | zero => exact (h fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      | succ n =>
        obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ h
        refine Or.inr ⟨n, n.lt_succ_self, θ',
          ((M.map (initSnoc ⦋n⦌ ((initFunctor N).obj K.unop)).op).app l y,
            ULift.up (eqToHom (snocFunctor_obj_last ⦋n⦌ _) ≫ SimplexCategory.δ i)),
              Prod.ext ?_ (ULift.ext _ _ ?_)⟩
        · change (M.map ((initFunctor N).map (snocMap K.unop θ')).op).app l
            ((M.map (initSnoc ⦋n⦌ ((initFunctor N).obj K.unop)).op).app l y) = y
          rw [← NatTrans.comp_app_apply, ← M.map_comp, ← op_comp]
          have h : (initFunctor N).map (snocMap K.unop θ') ≫
              initSnoc ⦋n⦌ ((initFunctor N).obj K.unop) = 𝟙 _ := funext fun j => by
            change snocMap K.unop θ' j.castSucc ≫ eqToHom _ = 𝟙 _
            erw [snocMap_castSucc]
            exact eqToHom_trans _ _
          rw [h, op_id, M.map_id]
          rfl
        · change snocMap K.unop θ' (Fin.last N) ≫ eqToHom _ ≫ SimplexCategory.δ i = θ' ≫ _
          rw [snocMap_last]
          simp

end TimesLast

/-- The stages include locally in one another, for monomorphisms local level by level. -/
theorem isLocal_homOfLE_skel (n : ℕ) : ∀ {A B : Diagram (N + 1)} (β : A ⟶ B) [Mono β],
    (∀ a, IsLocal ((lastLevels.map β).app a)) →
      IsLocal (Sub.homOfLE (skel_le β (Nat.zero_le n))) := by
  induction n with
  | zero =>
    intro A B β _ _
    have : IsIso (Sub.homOfLE (skel_le β (Nat.zero_le 0))) :=
      ⟨Sub.homOfLE (skel_le β le_rfl), rfl, rfl⟩
    exact isLocal_of_isIso _
  | succ n ihn =>
    intro A B β _ hβ
    have ih := ihn β hβ
    have hm : ∀ a, Mono ((lastLevels.map β).app a) := fun a =>
      mono_of_injective _ fun d l => injective_app_of_mono β ((snocFunctor a.unop).op.obj d) l
    let S := DiagonalFiltration.part (lastLevels.map β) n n
    let γ := (timesLast ⦋n⦌).map S.ι
    have hS : IsLocal S.ι := DiagonalFiltration.isLocal_part _ hβ n n le_rfl
    have hγ : IsLocal (skel γ n).ι := by
      have h₀ : IsLocal (skel γ 0).ι := by
        rw [skel_zero]
        exact Sub.isLocal_ι_range γ hS.timesLast
      exact IsLocal.of_comp_left (ihn γ (isLocal_lastLevels_timesLast S.ι hS)) h₀
    have hstep : IsLocal (Sub.homOfLE (skel_le β n.le_succ)) := by
      refine Sub.isLocal_of_attach ((timesLastCounit ⦋n⦌).app B) (skel_le β n.le_succ)
        (fun z => Or.inr ⟨n, n.lt_succ_self, z.2.down, z.1, rfl⟩) ?_ ?_ ?_
      · rintro K l z (hz | ⟨m, hm, θ, x, rfl⟩)
        · exact Or.inl (Or.inl hz)
        · rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hm' | rfl
          · exact Or.inl (Or.inr ⟨m, hm', θ, x, rfl⟩)
          · exact Or.inr ⟨(x, ULift.up θ), rfl⟩
      · rintro K l ⟨y, ⟨θ⟩⟩ ⟨y', ⟨θ'⟩⟩ hz - e
        obtain ⟨hy, hs⟩ := not_or.1 (mt (mem_skel_attach β n θ y).2 hz)
        have hψ := ((isIso_iff_bijective _).1
          (inferInstance : IsIso ((B.map (snocMap K.unop (𝟙 _)).op).app l))).1
        obtain ⟨h₁, h₂⟩ := DiagonalFiltration.eq_of_act_eq (lastLevels.map β) (of_not_not hs) hy
          (hψ ((attach_eq θ y).symm.trans (e.trans (attach_eq θ' y'))))
        exact Prod.ext h₁ (ULift.ext _ _ h₂)
      · have e : Sub.preimage ((timesLastCounit ⦋n⦌).app B) (skel β n) = skel γ n :=
          Sub.ext fun {K l} z => (mem_skel_attach β n z.2.down z.1).trans
            (mem_skel_timesLast S n z.1 z.2.down).symm
        exact e ▸ hγ
    have := ih.comp hstep
    rwa [Sub.homOfLE_comp] at this

/-- A monomorphism local level by level is local. -/
theorem isLocal_of_mono [Mono β] (h : ∀ a, IsLocal ((lastLevels.map β).app a)) : IsLocal β := by
  have hstep : ∀ n : ℕ, IsLocal (Sub.homOfLE (skel_le β n.le_succ)) := fun n =>
    (isLocal_homOfLE_skel n β h).of_comp_left (by
      rw [Sub.homOfLE_comp]
      exact isLocal_homOfLE_skel (n + 1) β h)
  have hzero : IsLocal (skel β 0).ι := by
    refine Sub.isLocal_ι_of_le (show skel β 0 ≤ Sub.iUnion (skel β) from fun _ _ _ hz => ⟨0, hz⟩)
      (Sub.isLocal_of_chain _ (fun n : ℕ => skel_le β n.le_succ) hstep) ?_
    rw [iUnion_skel]
    exact have := Sub.isIso_ι_full B; isLocal_of_isIso _
  rw [skel_zero] at hzero
  have := Sub.isIso_lift_range β
  rw [← Sub.lift_ι β (Sub.range β) fun y => ⟨y, rfl⟩]
  exact (isLocal_of_isIso _).comp hzero

end LastLevels

open DiagonalCylinder in
/-- **Locality level by level.** A map of diagrams in `N + 1` directions all of whose restrictions
to values of the last index are local is local. -/
theorem isLocal_of_lastLevels {A B : Diagram (N + 1)} (β : A ⟶ B)
    (h : ∀ a, IsLocal ((lastLevels.map β).app a)) : IsLocal β := by
  let α := (Functor.const SimplexCategoryᵒᵖ).map β
  let o : SimplexCategoryᵒᵖ := op ⦋0⦌
  let inr := (pushout.inr (startMap _) α).app o
  have hinr : ∀ a, IsLocal ((lastLevels.map inr).app a) := fun a =>
    (isLocal_start _).of_isPushout (((isPushout_app α o).map
      ((Functor.whiskeringLeft _ _ SSet.{0}).obj (snocFunctor a.unop).op)).flip)
  have hir : inr ≫ (retract α).app o = 𝟙 B := by
    rw [← NatTrans.comp_app, retract, pushout.inr_desc]
    rfl
  have hsr : (source α).app o ≫ (retract α).app o = β := by
    rw [← NatTrans.comp_app, source_retract]
    rfl
  have hretr : ∀ a, IsLocal ((lastLevels.map ((retract α).app o)).app a) := fun a =>
    (hinr a).of_comp_left (by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hir]
      exact isLocal_of_levelwise fun d =>
        (Canon.IsWeakEquivalence.of_isIso (𝟙 (B.obj ((snocFunctor a.unop).op.obj d))) :))
  have hsource : ∀ a, IsLocal ((lastLevels.map ((source α).app o)).app a) := fun a =>
    (hretr a).of_comp_right (by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hsr]
      exact h a)
  have hR : IsLocal ((retract α).app o) :=
    (LastLevels.isLocal_of_mono inr hinr).of_comp_left (by
      rw [hir]
      exact isLocal_of_levelwise fun d =>
        (Canon.IsWeakEquivalence.of_isIso (𝟙 (B.obj d)) :))
  rw [← hsr]
  exact (LastLevels.isLocal_of_mono _ hsource).comp hR

end HigherFusion

end
