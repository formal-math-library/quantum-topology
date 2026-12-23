import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Cellular
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Retarget
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineBar
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction

/-!
# The simplices of the two-sided bar construction are final in its index

The bar construction `[a] ↦ [a + 2] ⟶ [2]` is final in the category of cellular maps into `[2]`
with the end points of the long edge: under each such map it has an initial object, the part of
the source over the middle vertex with the two end points added.

## Main results

* `InfinityCat.barSimplices`
* `InfinityCat.isWeakEquivalence_nerve_barSimplices`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open Canon (MultiSimplex)

namespace InfinityCat

/-- The two-sided bar construction as a functor into the bar index of the long edge. -/
def barSimplices : MultiSimplex 1 ⥤ MultiSimplex.BarIndex MultiSimplex.longEdge where
  obj a := ⟨⟨Over.mk (show ((fun _ => ⦋(a 0).len + 2⦌) : MultiSimplex 1) ⟶ MultiSimplex.two from
      fun _ => DeltaN.barCell (a 0))⟩,
    fun _ => DeltaN.isCellularMap_barCell (a 0), funext fun _ =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y => match y with
        | 0 => rfl
        | 1 => DeltaN.barCellFun_last (a 0).len))⟩
  map {a b} f := ObjectProperty.homMk ⟨Over.homMk
      (show ((fun _ => ⦋(a 0).len + 2⦌) : MultiSimplex 1) ⟶ (fun _ => ⦋(b 0).len + 2⦌) from
        fun _ => DeltaN.barMap (f 0))
      (funext fun _ => DeltaN.barMap_comp_barCell (f 0)),
    fun _ => ⟨rfl, DeltaN.barFun_last (f 0).toOrderHom⟩⟩
  map_id a := ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext (funext fun _ => DeltaN.barMap_id (a 0))))
  map_comp f g := ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext (funext fun _ => DeltaN.barMap_comp (f 0) (g 0))))

/-- The index where a monotone step sequence reaches a value. -/
theorem exists_first_ge {L v : ℕ} (χ : ℕ → ℕ) (hm : Monotone χ) (h₀ : χ 0 = 0)
    (hL : v ≤ χ L) (hs : ∀ t < L, χ (t + 1) ≤ χ t + 1) (hv : 0 < v) :
    ∃ p, 0 < p ∧ p ≤ L ∧ χ p = v ∧ ∀ t, t < p ↔ χ t < v := by
  classical
  have h : ∃ t, v ≤ χ t := ⟨L, hL⟩
  obtain ⟨p, hp⟩ : ∃ p, Nat.find h = p := ⟨_, rfl⟩
  have hspec : v ≤ χ p := hp ▸ Nat.find_spec h
  have hle : p ≤ L := hp ▸ Nat.find_le hL
  have hmin : ∀ t < p, χ t < v := fun t ht => Nat.not_le.1 (Nat.find_min h (hp ▸ ht))
  have hpos : 0 < p := Nat.pos_of_ne_zero fun e => by rw [e, h₀] at hspec; omega
  refine ⟨p, hpos, hle, ?_, fun t => ⟨hmin t, fun ht => ?_⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h₁ := hmin q (by omega)
    have h₂ := hs q (by omega)
    omega
  · by_contra hc
    have := hm (Nat.not_lt.1 hc)
    omega

/-- The bar construction is final in the bar index. -/
theorem isWeakEquivalence_nerve_barSimplices
    (l : (MultiSimplex.BarIndex MultiSimplex.longEdge)ᵒᵖ) :
    Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l barSimplices.op))) := by
  let X := l.unop
  let x := X.obj.obj.hom
  have hx : MultiSimplex.IsActive x := MultiSimplex.isActive_barIndex (k := MultiSimplex.two) X
  let L := (X.obj.obj.left 0).len
  let χ : ℕ → ℕ := fun t => if h : t ≤ L then
    ((x 0).toOrderHom ⟨t, Nat.lt_succ_of_le h⟩ : ℕ) else 2
  have hχ : ∀ (t : Fin (L + 1)), ((x 0).toOrderHom t : ℕ) = χ t :=
    fun t => by simp only [χ]; rw [dif_pos (Nat.le_of_lt_succ t.2)]
  have h2 : ∀ t : Fin (L + 1), ((x 0).toOrderHom t : ℕ) ≤ 2 :=
    fun t => Nat.le_of_lt_succ ((x 0).toOrderHom t).2
  have hmono : Monotone χ := fun a b hab => by
    by_cases hb : b ≤ L
    · simp only [χ, dif_pos hb, dif_pos (hab.trans hb)]
      exact (x 0).toOrderHom.monotone (Fin.mk_le_mk.2 hab)
    · simp only [χ, dif_neg hb]
      by_cases ha : a ≤ L
      · rw [dif_pos ha]; exact h2 _
      · rw [dif_neg ha]
  have h₀ : χ 0 = 0 := (hχ 0).symm.trans (congrArg Fin.val (hx 0).1)
  have hL : χ L = 2 := (hχ (Fin.last L)).symm.trans (congrArg Fin.val (hx 0).2)
  have hs : ∀ t < L, χ (t + 1) ≤ χ t + 1 := fun t ht => by
    have := X.property.1 0 ⟨t, ht⟩
    rw [← hχ ⟨t + 1, by omega⟩, ← hχ ⟨t, by omega⟩]
    exact this
  obtain ⟨p, hp₀, hpL, hp, hplt⟩ := exists_first_ge χ hmono h₀ (v := 1) (by omega) hs one_pos
  obtain ⟨r, -, hrL, hr, hrlt⟩ := exists_first_ge χ hmono h₀ (v := 2) hL.ge hs two_pos
  have hpr : p < r := (hrlt p).2 (by omega)
  let A : MultiSimplex 1 := fun _ => ⦋r - 1 - p⦌
  let vfun : Fin (r - 1 - p + 3) →o Fin (L + 1) :=
    { toFun := fun t => if (t : ℕ) = 0 then 0 else
        if h : (t : ℕ) ≤ r - 1 - p + 1 then ⟨p + (t - 1), by omega⟩ else Fin.last L
      monotone' := fun s t hst => by
        have := Fin.le_def.1 hst
        dsimp only
        split_ifs <;> simp only [Fin.le_def, Fin.val_last, Fin.val_zero] <;> omega }
  have hval : ∀ t : Fin (r - 1 - p + 3), (vfun t : ℕ) = if (t : ℕ) = 0 then 0 else
      if (t : ℕ) ≤ r - 1 - p + 1 then p + ((t : ℕ) - 1) else L := fun t => by
    show ((if (t : ℕ) = 0 then (0 : Fin (L + 1)) else
      if h : (t : ℕ) ≤ r - 1 - p + 1 then ⟨p + ((t : ℕ) - 1), by omega⟩ else Fin.last L :
        Fin (L + 1)) : ℕ) = _
    split_ifs <;> rfl
  have hmid : ∀ t : Fin (r - 1 - p + 1), (vfun t.castSucc.succ : ℕ) = p + t := fun t => by
    rw [hval, Fin.val_succ, Fin.val_castSucc, if_neg (by omega), if_pos (by omega)]
    omega
  have hlast : vfun (Fin.last _).succ = Fin.last L := Fin.ext (by
    rw [hval, Fin.val_succ, Fin.val_last, if_neg (by omega), if_neg (by omega)]
    rfl)
  let v : ((barSimplices.obj A).obj.obj.left) ⟶ X.obj.obj.left := fun i => SimplexCategory.Hom.mk
    ⟨fun t => ⟨vfun t, (vfun t).2.trans_eq (by obtain rfl := Subsingleton.elim i 0; rfl)⟩,
      fun _ _ h => Fin.mk_le_mk.2 (vfun.monotone h)⟩
  have hva : MultiSimplex.IsActive v := fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨Fin.ext rfl, Fin.ext ((congrArg Fin.val hlast).trans rfl)⟩
  have hvx : v ≫ x = (barSimplices.obj A).obj.obj.hom := funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext ?_))
    show ((x 0).toOrderHom ((v 0).toOrderHom t) : ℕ) = (DeltaN.barCellFun _ t : ℕ)
    refine (hχ _).trans ?_
    show χ (vfun t : ℕ) = _
    induction t using Fin.cases with
    | zero => exact h₀
    | succ t =>
      induction t using Fin.lastCases with
      | last =>
        refine (congrArg χ (congrArg Fin.val hlast)).trans ?_
        exact hL.trans (congrArg Fin.val (DeltaN.barCellFun_last _)).symm
      | cast t =>
        refine (congrArg χ (hmid t)).trans ?_
        refine Eq.trans ?_ (congrArg Fin.val (DeltaN.barCellFun_mid _ t)).symm
        show _ = (1 : ℕ)
        have h₁ := hplt (p + t)
        have h₂ := hrlt (p + t)
        have := t.2
        have : (A 0).len = r - 1 - p := rfl
        omega
  let q : barSimplices.obj A ⟶ X := ObjectProperty.homMk ⟨Over.homMk v hvx, hva⟩
  let S₀ : StructuredArrow l barSimplices.op := StructuredArrow.mk (Y := op A) q.op
  have hu : ∀ S : StructuredArrow l barSimplices.op, ∃! w : S₀ ⟶ S, True := fun S => by
    let γ := S.right.unop
    let c := (γ 0).len
    let f : (barSimplices.obj γ).obj.obj.left ⟶ X.obj.obj.left := S.hom.unop.hom.1.left
    have hf : MultiSimplex.IsActive f := S.hom.unop.hom.2
    have hfx : f ≫ x = (barSimplices.obj γ).obj.obj.hom := Over.w S.hom.unop.hom.1
    have hb : ∀ t : Fin (c + 1), p ≤ ((f 0).toOrderHom t.castSucc.succ : ℕ) ∧
        ((f 0).toOrderHom t.castSucc.succ : ℕ) < r := fun t => by
      have h := congrArg (fun g : (barSimplices.obj γ).obj.obj.left ⟶ MultiSimplex.two =>
        ((g 0).toOrderHom t.castSucc.succ : ℕ)) hfx
      have h' : χ ((f 0).toOrderHom t.castSucc.succ : ℕ) = 1 :=
        ((hχ _).symm.trans h).trans (congrArg Fin.val (DeltaN.barCellFun_mid c t))
      have h₁ := hplt ((f 0).toOrderHom t.castSucc.succ : ℕ)
      have h₂ := hrlt ((f 0).toOrderHom t.castSucc.succ : ℕ)
      omega
    let w : γ ⟶ A := fun i => SimplexCategory.Hom.mk
      ⟨fun t => ⟨((f 0).toOrderHom (Fin.castSucc (n := c + 1)
          ⟨t, t.2.trans_eq (by obtain rfl := Subsingleton.elim i 0; rfl)⟩).succ : ℕ) - p, by
            have := hb ⟨t, t.2.trans_eq (by obtain rfl := Subsingleton.elim i 0; rfl)⟩
            show _ < r - 1 - p + 1
            omega⟩,
        fun s t h => Fin.mk_le_mk.2 (Nat.sub_le_sub_right
          ((f 0).toOrderHom.monotone (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2
            (Fin.mk_le_mk.2 h)))) p)⟩
    have hwv : ∀ t : Fin (c + 3),
        (vfun (DeltaN.barFun (w 0).toOrderHom t) : ℕ) = (f 0).toOrderHom t := fun t => by
      induction t using Fin.cases with
      | zero => exact (congrArg Fin.val (hf 0).1).symm
      | succ t =>
        induction t using Fin.lastCases with
        | last =>
          rw [DeltaN.barFun_last, hlast]
          exact (congrArg Fin.val (hf 0).2).symm
        | cast t =>
          rw [DeltaN.barFun_mid, hmid]
          show p + (((f 0).toOrderHom t.castSucc.succ : ℕ) - p) = _
          have := (hb t).1
          omega
    refine ⟨StructuredArrow.homMk w.op ?_, trivial, fun u _ => ?_⟩
    · refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
        (Over.OverMorphism.ext (funext fun i => ?_))))
      obtain rfl := Subsingleton.elim i 0
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext (hwv t)))
    · refine StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (funext fun i => ?_))
      obtain rfl := Subsingleton.elim i 0
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext ?_))
      let u' : γ ⟶ A := u.right.unop
      have hu' : (barSimplices.map u').hom.1.left ≫ v = f :=
        congrArg (fun g => g.unop.hom.1.left) (StructuredArrow.w u)
      have h := congrArg (fun g : (barSimplices.obj γ).obj.obj.left ⟶ X.obj.obj.left =>
        ((g 0).toOrderHom t.castSucc.succ : ℕ)) hu'
      replace h : (vfun (DeltaN.barFun (u' 0).toOrderHom t.castSucc.succ) : ℕ) =
          (f 0).toOrderHom t.castSucc.succ := h
      rw [DeltaN.barFun_mid, hmid] at h
      show ((u' 0).toOrderHom t : ℕ) = ((f 0).toOrderHom t.castSucc.succ : ℕ) - p
      omega
  choose w hw hw' using hu
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj S₀) S₀
    { app := fun S => w S
      naturality := fun S S' f =>
        (Category.id_comp (w S')).trans (hw' S' (w S ≫ f) trivial).symm }
    (𝟙 _)

end InfinityCat
