/-
The flip of circles commutes with every cobordism up to a sign.
-/
import Canon.Lemmas.BarNatan.FlipNeck

/-!
# Naturality of the flip

The flips of the loops are involutions of a smoothing without boundary points in `Cob3l 0`, they
commute, and for a cobordism `C` and sets `S`, `T` of loops of its two ends that are unions of
components, `C` followed by the flip of `T` is the flip of `S` followed by `C`, up to the sign
`BarNatan.flipSign C S T` (`BarNatan.homMk_comp_flipSet`).  Everything follows from `S`, `T`
and `4Tu`, with no division by two.
-/

open CategoryTheory Finset

namespace BarNatan

open Cobordism

variable {O O' O'' : Smoothing 0}

/-- The **flip** of the loop `l`: the product cobordism minus a disk below and a punctured
torus above on `l`. -/
noncomputable def flipLoop (O : Smoothing 0) (l : O.Loop) : Cob3l.of O ⟶ Cob3l.of O :=
  𝟙 _ - Cob3l.homMk (flipCut O l)

/-- The action of the flip at a port: on the source, or minus the action on the target. -/
noncomputable def psi : O.Loop ⊕ O'.Loop → (Cob3l.of O ⟶ Cob3l.of O') →
    (Cob3l.of O ⟶ Cob3l.of O')
  | Sum.inl l, h => flipLoop O l ≫ h
  | Sum.inr l, h => -(h ≫ flipLoop O' l)

/-- The action of the flips at a list of ports, the last one first. -/
noncomputable def psiList (ps : List (O.Loop ⊕ O'.Loop)) (h : Cob3l.of O ⟶ Cob3l.of O') :
    Cob3l.of O ⟶ Cob3l.of O' :=
  ps.foldr psi h

/-- The action at a port respects negation. -/
theorem psi_neg (x : O.Loop ⊕ O'.Loop) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psi x (-h) = -psi x h := by
  rcases x with l | l <;> simp [psi]

/-- The action at a port respects sums. -/
theorem psi_add (x : O.Loop ⊕ O'.Loop) (h h' : Cob3l.of O ⟶ Cob3l.of O') :
    psi x (h + h') = psi x h + psi x h' := by
  rcases x with l | l <;> simp [psi, add_comm]

/-- The action at a port respects integral multiples. -/
theorem psi_zsmul (x : O.Loop ⊕ O'.Loop) (n : ℤ) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psi x (n • h) = n • psi x h := by
  rcases x with l | l <;> simp [psi]

/-- The action at a list of ports respects integral multiples. -/
theorem psiList_zsmul (ps : List (O.Loop ⊕ O'.Loop)) (n : ℤ) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psiList ps (n • h) = n • psiList ps h := by
  induction ps with
  | nil => rfl
  | cons x ps ih => exact (congrArg (psi x) ih).trans (psi_zsmul x n _)

/-- The action at a concatenation is the action at the one list after that at the other. -/
theorem psiList_append (ps ps' : List (O.Loop ⊕ O'.Loop)) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psiList (ps ++ ps') h = psiList ps (psiList ps' h) :=
  List.foldr_append

section Surf

variable {L : Type} [DecidableEq L] (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)

/-- The flip at a port of a cobordism cuts the port off towards the handle. -/
theorem psi_surf (x : O.Loop ⊕ O'.Loop) : psi x (Cob3l.homMk (surf f γ cl)) =
    Cob3l.homMk (surf f γ cl) - Cob3l.homMk (cut f γ cl x 0 1) := by
  rcases x with l | l
  · change flipLoop O l ≫ _ = _
    rw [flipLoop, Preadditive.sub_comp, Category.id_comp, Cob3l.homMk_comp, flipCut_comp_surf]
  · change -(_ ≫ flipLoop O' l) = _
    rw [flipLoop, Preadditive.comp_sub, Category.comp_id, Cob3l.homMk_comp, surf_comp_flipCut,
      neg_sub, sub_eq_sub_iff_add_eq_add, add_comm]
    exact homMk_neck f γ cl (Sum.inr l)

/-- The flip at a port of a cobordism cuts the port off into a handle, with the opposite
sign. -/
theorem psi_surf' (x : O.Loop ⊕ O'.Loop) : psi x (Cob3l.homMk (surf f γ cl)) =
    -Cob3l.homMk (surf f γ cl) + Cob3l.homMk (cut f γ cl x 1 0) := by
  rw [psi_surf, eq_neg_add_iff_add_eq, ← add_sub_assoc, ← homMk_neck f γ cl x]
  abel

/-- A closed torus doubles a cobordism. -/
theorem homMk_surf_torus : Cob3l.homMk (surf f γ (cl + {1})) =
    Cob3l.homMk (surf f γ cl) + Cob3l.homMk (surf f γ cl) := by
  rw [← Cob3l.homMk_addClosed_one]
  congr 1
  exact ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (add_comm cl {1})

/-- Cutting off the only port of a component doubles the cobordism when it leaves the port on
the same surface and closes a torus up. -/
theorem homMk_cut_alone (x : O.Loop ⊕ O'.Loop) (hx : ∀ y, f y = f x → y = x) (a b : ℕ)
    (ha : γ (f x) = a) (hb : γ (f x) + b = 1) :
    Cob3l.homMk (cut f γ cl x a b) =
      Cob3l.homMk (surf f γ cl) + Cob3l.homMk (surf f γ cl) := by
  rw [← homMk_surf_torus]
  congr 1
  refine surf_ext (fun y z => ?_) (fun y => ?_) ?_
  · by_cases hy : y = x <;> by_cases hz : z = x <;> simp only [cutAt, hy, hz, if_true, if_false]
    · exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun h => absurd (hx z h.symm) hz⟩
    · exact ⟨fun h => absurd h (Option.some_ne_none _), fun h => absurd (hx y h) hy⟩
    · exact Option.some_inj
  · by_cases hy : y = x
    · simp [cutAt, hy, ha]
    · simp only [cutAt, hy, if_false, cutGenus_some]
      rw [if_neg fun h => hy (hx y h), add_zero]
  · rw [cutClosed, if_pos hx, hb]

/-- A flip below is a flip above when the two loops are the ends of a cylinder. -/
theorem flipLoop_comp_of_cylinder {l : O.Loop} {t : O'.Loop}
    (hcyl : ∀ y, f y = f (Sum.inl l) ↔ y = Sum.inl l ∨ y = Sum.inr t)
    (hγ : γ (f (Sum.inl l)) = 0) :
    flipLoop O l ≫ Cob3l.homMk (surf f γ cl) = Cob3l.homMk (surf f γ cl) ≫ flipLoop O' t := by
  have ht : f (Sum.inr t) = f (Sum.inl l) := (hcyl _).2 (Or.inr rfl)
  rw [flipLoop, flipLoop, Preadditive.sub_comp, Category.id_comp, Cob3l.homMk_comp,
    flipCut_comp_surf, Preadditive.comp_sub, Category.comp_id, Cob3l.homMk_comp,
    surf_comp_flipCut]
  congr 2
  refine surf_ext (fun y z => ?_) (fun y => ?_) ?_
  · have hl : ∀ w, w ≠ Sum.inl l → w ≠ Sum.inr t → f w ≠ f (Sum.inl l) := fun w h1 h2 h =>
      ((hcyl w).1 h).elim h1 h2
    have hy₀ := hl y
    have hz₀ := hl z
    have hy₁ : y ≠ Sum.inl l → y ≠ Sum.inr t → f y ≠ f (Sum.inr t) := ht.symm ▸ hl y
    have hz₁ : z ≠ Sum.inl l → z ≠ Sum.inr t → f z ≠ f (Sum.inr t) := ht.symm ▸ hl z
    by_cases hy : y = Sum.inl l <;> by_cases hy' : y = Sum.inr t <;>
      by_cases hz : z = Sum.inl l <;> by_cases hz' : z = Sum.inr t <;>
      simp_all [cutAt, eq_comm]
  · by_cases hy : y = Sum.inl l
    · subst hy
      simp [cutAt, hγ, ht]
    · by_cases hy' : y = Sum.inr t
      · subst hy'
        simp [cutAt, hγ, ht]
      · simp only [cutAt, hy, hy', if_false, cutGenus_some, ht]
        rw [if_neg fun h => ((hcyl y).1 h).elim hy hy']
        simp
  · rw [cutClosed, if_neg fun h => Sum.inr_ne_inl (h (Sum.inr t) ht), cutClosed,
      if_neg fun h => Sum.inl_ne_inr (h (Sum.inl l) ht.symm)]

end Surf

/-- The flips of two loops commute. -/
theorem flipLoop_comm (O : Smoothing 0) (l m : O.Loop) :
    flipLoop O l ≫ flipLoop O m = flipLoop O m ≫ flipLoop O l := by
  rcases eq_or_ne l m with rfl | hlm
  · rfl
  have key : (flipCut O l).comp (flipCut O m) = (flipCut O m).comp (flipCut O l) := by
    conv_lhs => rw [show flipCut O m = surf (flipLabel O m) _ _ from rfl, flipCut_comp_surf]
    conv_rhs => rw [show flipCut O l = surf (flipLabel O l) _ _ from rfl, flipCut_comp_surf]
    refine surf_ext (fun y z => ?_) (fun y => ?_) ?_
    · rcases y with y | y <;> rcases z with z | z <;>
        by_cases hy : y = l <;> by_cases hy' : y = m <;>
        by_cases hz : z = l <;> by_cases hz' : z = m <;>
        simp_all [cutAt, flipLabel, eq_comm]
    · rcases y with y | y <;> by_cases hy : y = l <;> by_cases hy' : y = m <;>
        simp_all [cutAt, flipLabel, cutGenus, eq_comm]
    · rw [cutClosed, if_neg fun h => Sum.inr_ne_inl (h (Sum.inr l) (if_neg hlm)), cutClosed,
        if_neg fun h => Sum.inr_ne_inl (h (Sum.inr m) (if_neg hlm.symm))]
  simp only [flipLoop, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Cob3l.homMk_comp, key]
  abel

/-- The actions at two ports commute. -/
theorem psi_comm (x y : O.Loop ⊕ O'.Loop) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psi x (psi y h) = psi y (psi x h) := by
  rcases x with l | l <;> rcases y with m | m <;> simp only [psi, Preadditive.comp_neg,
    Preadditive.neg_comp, neg_neg, Category.assoc]
  · rw [← Category.assoc, flipLoop_comm, Category.assoc]
  · rw [flipLoop_comm]

/-- The action at a list of ports does not depend on its order. -/
theorem psiList_perm {ps ps' : List (O.Loop ⊕ O'.Loop)} (hp : ps.Perm ps')
    (h : Cob3l.of O ⟶ Cob3l.of O') : psiList ps h = psiList ps' h :=
  haveI : LeftCommutative (psi (O := O) (O' := O')) := ⟨psi_comm⟩
  hp.foldr_eq h

/-- A component with one, two or three ports of genus `0`. -/
theorem psiList_small {L : Type} [DecidableEq L] (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ)
    (cl : Multiset ℕ) (q : L) (ps : List (O.Loop ⊕ O'.Loop)) (hnd : ps.Nodup)
    (hps : ∀ x, x ∈ ps ↔ f x = q) (h0 : ps ≠ []) (h3 : ps.length ≤ 3) (hγ : γ q = 0) :
    psiList ps (Cob3l.homMk (surf f γ cl)) = -Cob3l.homMk (surf f γ cl) := by
  rcases ps with _ | ⟨z, _ | ⟨y, _ | ⟨x, _ | ⟨w, tl⟩⟩⟩⟩
  · exact absurd rfl h0
  · have fz : f z = q := (hps z).1 List.mem_cons_self
    simp only [psiList, List.foldr_cons, List.foldr_nil]
    rw [psi_surf, homMk_cut_alone f γ cl z (fun y hy => List.mem_singleton.1
      ((hps y).2 (hy.trans fz))) 0 1 (by rw [fz, hγ]) (by rw [fz, hγ])]
    abel
  · have fz : f z = q := (hps z).1 (by simp)
    have fy : f y = q := (hps y).1 (by simp)
    have hzy : z ≠ y := fun h => by simp [h] at hnd
    have hm : ∀ u, f u = q → u = z ∨ u = y := fun u hu => by simpa using (hps u).2 hu
    simp only [psiList, List.foldr_cons, List.foldr_nil]
    rw [psi_surf f γ cl y, sub_eq_add_neg, psi_add, psi_neg, psi_surf' f γ cl z]
    conv_lhs => arg 2; arg 1; rw [cut, psi_surf']
    rw [homMk_cut_alone (cutAt f y) _ _ z ?_ 1 0 ?_ ?_]
    · have hE : Cobordism.cut f γ cl z 1 0 = Cobordism.cut f γ cl y 0 1 := by
        refine surf_ext (fun u v => ?_) (fun u => ?_) ?_
        · by_cases hu : u = z <;> by_cases hu' : u = y <;>
            by_cases hv : v = z <;> by_cases hv' : v = y <;>
            simp only [cutAt, hu, hu', hv, hv', hzy, hzy.symm, if_true, if_false, fz, fy,
              Option.some_inj, reduceCtorEq, iff_self, false_iff, iff_false] <;>
            intro h <;> first
              | exact ((hm v h.symm).elim hv hv')
              | exact ((hm u h).elim hu hu')
        · by_cases hu : u = z
          · simp [cutAt, hu, hzy, fz, fy, hγ]
          · by_cases hu' : u = y
            · simp [cutAt, hu', hzy.symm, fz, fy, hγ]
            · simp only [cutAt, hu, hu', if_false, cutGenus_some, fy, fz]
              have hfu : f u ≠ q := fun h => (hm u h).elim hu hu'
              simp [hfu]
        · rw [cutClosed, if_neg fun h => hzy.symm (h y (fy.trans fz.symm)), cutClosed,
            if_neg fun h => hzy (h z (fz.trans fy.symm))]
      rw [hE, Cobordism.cut]
      abel
    · intro u hu
      by_cases hu' : u = y
      · simp [cutAt, hu', hzy] at hu
      · simp only [cutAt, hu', hzy, if_false, Option.some_inj] at hu
        exact (hm u (hu.trans fz)).resolve_right hu'
    · simp [cutAt, hzy, fz, fy, hγ]
    · simp [cutAt, hzy, fz, fy, hγ]
  · have fz : f z = q := (hps z).1 (by simp)
    have fy : f y = q := (hps y).1 (by simp)
    have fx : f x = q := (hps x).1 (by simp)
    obtain ⟨⟨hzy, hzx⟩, hyx⟩ : (z ≠ y ∧ z ≠ x) ∧ y ≠ x := by
      simpa [List.nodup_cons] using hnd
    have hm : ∀ u, f u = f x ↔ u = x ∨ u = y ∨ u = z := fun u => by
      rw [fx, ← hps u]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => h.elim (fun h => Or.inr (Or.inr h))
          fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl,
        fun h => h.elim (fun h => Or.inr (Or.inr h))
          fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl⟩
    have hclx : cl + cutClosed f γ x 0 = cl := by
      rw [cutClosed, if_neg fun h => hyx (h y (fy.trans fx.symm)), add_zero]
    have hcly : cl + cutClosed f γ y 0 = cl := by
      rw [cutClosed, if_neg fun h => hyx.symm (h x (fx.trans fy.symm)), add_zero]
    have hnc : ∀ (u v : O.Loop ⊕ O'.Loop) a b, v ≠ u → f u = f x → f v = f x →
        cutClosed (cutAt f u) (cutGenus γ (f u) a b) v 1 = 0 := by
      intro u v a b hvu hu hv
      refine if_neg fun h => ?_
      have : ∀ w, w = x ∨ w = y ∨ w = z → w ≠ u → w = v := fun w hw hwu =>
        h w (by simp [cutAt, hwu, hvu, (hm w).2 hw, hv])
      rcases (hm u).1 hu with rfl | rfl | rfl
      · exact hzy ((this z (by simp) hzx).trans (this y (by simp) hyx).symm)
      · exact hzx ((this z (by simp) hzy).trans (this x (by simp) hyx.symm).symm)
      · exact hyx ((this y (by simp) hzy.symm).trans (this x (by simp) hzx.symm).symm)
    simp only [psiList, List.foldr_cons, List.foldr_nil]
    rw [psi_surf' f γ cl x, psi_add, psi_neg, psi_surf' f γ cl y]
    conv_lhs => arg 2; arg 2; rw [cut, hclx, psi_surf, ← Cobordism.cut.eq_1 f γ cl x 1 0 |>.trans
      (congrArg (surf _ _) hclx)]
    rw [neg_add, neg_neg, psi_add, psi_add, sub_eq_add_neg, psi_add, psi_neg, psi_neg,
      psi_surf' f γ cl z]
    set T := Cob3l.homMk (Cobordism.cut f γ cl x 1 0) with hT
    set Tb := Cob3l.homMk (Cobordism.cut f γ cl y 1 0) with hTb
    set P := Cob3l.homMk (Cobordism.cut (cutAt f x) (cutGenus γ (f x) 1 0) cl y 0 1) with hP
    have hQ : Cobordism.cut (cutAt f x) (cutGenus γ (f x) 1 0) cl z 0 1 =
        Cobordism.cut (cutAt f y) (cutGenus γ (f y) 1 0) cl z 0 1 := by
      refine surf_ext (fun u v => ?_) (fun u => ?_) ?_
      · have cls : ∀ w, w = x ∨ w = y ∨ w = z ∨ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ f w ≠ q := fun w => by
          by_cases h : f w = q
          · rcases (hm w).1 (h.trans fx.symm) with e | e | e
            exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e))]
          · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, h⟩)) <;> rintro rfl <;>
              exact h (by assumption)
        rcases cls u with rfl | rfl | rfl | ⟨hu, hu', hu'', huq⟩ <;>
          rcases cls v with rfl | rfl | rfl | ⟨hv, hv', hv'', hvq⟩ <;>
          simp [cutAt, *, hzx.symm, hzy.symm, hyx.symm] <;>
          exact Ne.symm hvq
      · by_cases hu : u = x
        · simp [cutAt, hu, fx, fy, fz, hzx, hzy, hzx.symm, hyx.symm, hγ]
        · by_cases hu' : u = y
          · simp [cutAt, hu', fx, fy, fz, hzx, hzy, hyx, hzy.symm, hγ]
          · by_cases hu'' : u = z
            · simp [cutAt, hu'']
            · have : f u ≠ q := fun h => by
                rcases (hm u).1 (h.trans fx.symm) with e | e | e
                · exact hu e
                · exact hu' e
                · exact hu'' e
              simp [cutAt, hu, hu', hu'', fx, fy, fz, hzx, hzy, this]
      · rw [hnc x z 1 0 hzx rfl (fz.trans fx.symm),
          hnc y z 1 0 hzy (fy.trans fx.symm) (fz.trans fx.symm)]
    have eT : psi z T = T - Cob3l.homMk
        (Cobordism.cut (cutAt f x) (cutGenus γ (f x) 1 0) cl z 0 1) := by
      rw [hT, Cobordism.cut, hclx, psi_surf]
    have eTb : psi z Tb = Tb - Cob3l.homMk
        (Cobordism.cut (cutAt f y) (cutGenus γ (f y) 1 0) cl z 0 1) := by
      rw [hTb, Cobordism.cut, hcly, psi_surf]
    have eP : psi z P = P := by
      rw [hP, Cobordism.cut, psi_surf', homMk_cut_alone _ _ _ z ?_ 1 0 ?_ ?_]
      · abel
      · intro u hu
        by_cases hu' : u = y
        · simp [cutAt, hu', hzy] at hu
        · by_cases hux : u = x
          · simp [cutAt, hux, hzy, hzx, hyx.symm] at hu
          · simp only [cutAt, hu', hux, hzy, hzx, if_false, Option.some_inj] at hu
            rcases (hm u).1 (hu.trans (fz.trans fx.symm)) with e | e | e
            · exact absurd e hux
            · exact absurd e hu'
            · exact e
      · simp [cutAt, hzy, hzx, hyx, fx, fy, fz, hγ]
      · simp [cutAt, hzy, hzx, hyx, fx, fy, fz, hγ]
    rw [eT, eTb, eP, hQ]
    have h1 := homMk_neck f γ cl z
    have h2 := homMk_neck f γ cl y
    have h4 := homMk_pants f γ cl x y z hyx hzx hzy hm (by rw [fx, hγ])
    rw [← hT, ← hP] at h4
    rw [← hTb] at h2
    linear_combination (norm := abel) h1 - h2 - h4
  · simp only [List.length_cons] at h3
    omega

/-- An old port of a cobordism from `O` with two further loops. -/
def neckPort (O O' : Smoothing 0) : O.Loop ⊕ O'.Loop → (O.addLoops 2).Loop ⊕ O'.Loop :=
  Sum.map (O.oldLoop 2) id

/-- Different ports give different old ports. -/
theorem neckPort_injective : Function.Injective (neckPort O O') :=
  Function.Injective.sumMap (fun _ _ h => Sum.inl.inj h) Function.injective_id

/-- Every port is an old port or one of the two further loops. -/
theorem exists_neckPort_or_new (u : (O.addLoops 2).Loop ⊕ O'.Loop) :
    (∃ v, u = neckPort O O' v) ∨ ∃ j, u = Sum.inl (O.newLoop j) := by
  rcases u with m | u
  · rcases O.addLoops_cases m with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨Sum.inl v, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · exact Or.inl ⟨Sum.inr u, rfl⟩

/-- An old port is none of the further loops. -/
theorem neckPort_ne_new (v : O.Loop ⊕ O'.Loop) (j : Fin 2) :
    neckPort O O' v ≠ Sum.inl (O.newLoop j) := by
  rcases v with v | v
  · exact fun h => O.oldLoop_ne_newLoop v j (Sum.inl.inj h)
  · exact Sum.inr_ne_inl

/-- The annulus on two further loops, beside the product cobordism. -/
noncomputable def neckHom (O : Smoothing 0) : Cob3l.of O ⟶ Cob3l.of (O.addLoops 2) :=
  Cob3l.homMk (capSurf O fun _ : Fin 2 => ())

/-- The annulus passes the action at an old port. -/
theorem neckHom_psi (x : O.Loop ⊕ O'.Loop) (h : Cob3l.of (O.addLoops 2) ⟶ Cob3l.of O') :
    neckHom O ≫ psi (neckPort O O' x) h = psi x (neckHom O ≫ h) := by
  rcases x with l | l
  · change neckHom O ≫ flipLoop _ (O.oldLoop 2 l) ≫ h = flipLoop O l ≫ neckHom O ≫ h
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine (flipLoop_comp_of_cylinder _ _ _ ?_ rfl).symm
    rintro (y | y)
    · simp [capSurfLabel]
    · rcases O.addLoops_cases y with ⟨y, rfl⟩ | ⟨j, rfl⟩
      · simp [capSurfLabel, O.oldLoop_injective.eq_iff]
      · simp [capSurfLabel, (O.oldLoop_ne_newLoop l j).symm]
  · change neckHom O ≫ (-(h ≫ flipLoop O' l)) = -((neckHom O ≫ h) ≫ flipLoop O' l)
    rw [Preadditive.comp_neg, Category.assoc]

/-- If the annulus below `D` is `C` and `D` satisfies the sign rule at the old ports `ps` and
the two new loops, so does `C` at `ps`. -/
theorem psiList_of_neck {C : Cob3l.of O ⟶ Cob3l.of O'}
    {D : Cob3l.of (O.addLoops 2) ⟶ Cob3l.of O'} (hC : neckHom O ≫ D = C)
    (ps : List (O.Loop ⊕ O'.Loop)) (c : ℤ)
    (hD : psiList (Sum.inl (O.newLoop 0) :: Sum.inl (O.newLoop 1) :: ps.map (neckPort O O')) D =
      c • D) : psiList ps C = -(c • C) := by
  have hN : neckHom O ≫ flipLoop _ (O.newLoop (n := 2) 0) ≫ flipLoop _ (O.newLoop 1) =
      -neckHom O := by
    have h2 := psiList_small (capSurfLabel O fun _ : Fin 2 => ()) (fun _ => 0) 0
      (Sum.inr ()) [Sum.inr (O.newLoop 1), Sum.inr (O.newLoop 0)]
      (by simp [O.newLoop_injective.eq_iff])
      ?_ (by simp) (by simp) rfl
    · simp only [psiList, List.foldr_cons, List.foldr_nil, psi, Preadditive.neg_comp,
        neg_neg, Category.assoc] at h2
      exact h2
    · rintro (y | y)
      · simp [capSurfLabel]
      · rcases O.addLoops_cases y with ⟨y, rfl⟩ | ⟨j, rfl⟩
        · simp [capSurfLabel, O.oldLoop_ne_newLoop]
        · fin_cases j <;> simp [capSurfLabel]
  have hlift : ∀ qs : List (O.Loop ⊕ O'.Loop),
      neckHom O ≫ psiList (qs.map (neckPort O O')) D = psiList qs C := by
    intro qs
    induction qs with
    | nil => exact hC
    | cons x qs ih => exact (neckHom_psi x _).trans (congrArg (psi x) ih)
  have h := congrArg (neckHom O ≫ ·) hD
  simp only [psiList, List.foldr_cons, psi] at h
  rw [← Category.assoc (flipLoop _ _), ← Category.assoc (neckHom O), hN, Preadditive.neg_comp,
    Preadditive.comp_zsmul, hC, ← psiList, hlift] at h
  exact neg_eq_iff_eq_neg.1 h

/-- **The sign rule at one component**: the flips at all ports of a component of genus `g`
multiply a cobordism by `(-1) ^ (1 + g)`. -/
theorem psiList_component (n : ℕ) : ∀ {O O' : Smoothing 0} {L : Type} [DecidableEq L]
    (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ) (q : L)
    (ps : List (O.Loop ⊕ O'.Loop)), ps.Nodup → (∀ x, x ∈ ps ↔ f x = q) → ps ≠ [] →
    3 * γ q + ps.length ≤ n →
    psiList ps (Cob3l.homMk (surf f γ cl)) =
      (-1 : ℤ) ^ (1 + γ q) • Cob3l.homMk (surf f γ cl) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro O O' L _ f γ cl q ps hnd hps h0 hn
    by_cases hsmall : γ q = 0 ∧ ps.length ≤ 3
    · rw [psiList_small f γ cl q ps hnd hps h0 hsmall.2 hsmall.1, hsmall.1]
      simp
    have hq : ∃ x, f x = q := by
      rcases ps with _ | ⟨x, ps⟩
      · exact absurd rfl h0
      · exact ⟨x, (hps x).1 List.mem_cons_self⟩
    obtain ⟨x₀, hx₀⟩ := hq
    rcases Nat.eq_zero_or_pos (γ q) with hg | hg
    · -- split off two ports
      rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact absurd rfl h0
      · simp [hg] at hsmall
      have hlen : 2 ≤ rest.length := by
        by_contra hlt
        exact hsmall ⟨hg, by simp only [List.length_cons]; omega⟩
      let old : O.Loop ⊕ O'.Loop → Option L := fun u => if u = a ∨ u = b then none else some (f u)
      let F : (O.addLoops 2).Loop ⊕ O'.Loop → Option L :=
        Sum.elim (fun m => Sum.elim (fun u => old (Sum.inl u)) ![none, some q] (O.splitLoop m))
          fun u => old (Sum.inr u)
      let Γ : Option L → ℕ := fun c => c.elim 0 γ
      have hF : ∀ u, F (neckPort O O' u) = old u := by rintro (u | u) <;> rfl
      have fa : f a = q := (hps a).1 (by simp)
      have fb : f b = q := (hps b).1 (by simp)
      have hold : ∀ u, (old u).getD q = f u := by
        intro u
        simp only [old]
        split_ifs with h
        · rcases h with rfl | rfl <;> simp [fa, fb]
        · rfl
      have himg : ∀ u, ∃ v, (F u).getD q = f v := by
        rintro (m | u)
        · rcases O.addLoops_cases m with ⟨u, rfl⟩ | ⟨j, rfl⟩
          · exact ⟨Sum.inl u, hold _⟩
          · exact ⟨a, by fin_cases j <;> simp [F, fa]⟩
        · exact ⟨Sum.inr u, hold _⟩
      have hCD : neckHom O ≫ Cob3l.homMk (surf F Γ cl) = Cob3l.homMk (surf f γ cl) := by
        rw [neckHom, Cob3l.homMk_comp, capSurf_comp_surf (fun _ : Fin 2 => ()) (fun _ => ⟨0, rfl⟩)
          F Γ cl (fun c => c.getD q) (fun _ => q) γ ?_ ?_ ?_]
        · congr 1
          refine surf_ext (fun u v => ?_) (fun u => ?_) ?_
          · rcases u with u | u <;> rcases v with v | v <;>
              exact Iff.of_eq (congrArg₂ Eq (hold _) (hold _))
          · rcases u with u | u <;> exact congrArg γ (hold _)
          · rw [filter_eq_empty_iff.2 fun c hc hall => ?_]
            · simp
            · obtain ⟨j, -, rfl⟩ := mem_image.1 hc
              rcases a with a | a
              · exact hall.1 a ((hold (Sum.inl a)).trans fa)
              · exact hall.2 a ((hold (Sum.inr a)).trans fa)
        · intro j
          fin_cases j <;> simp [F]
        · intro u u' h
          have h0' : F (Sum.inl (O.newLoop (n := 2) 0)) = none := rfl
          have h1' : F (Sum.inl (O.newLoop (n := 2) 1)) = some q := rfl
          revert h
          generalize F u = p
          generalize F u' = p'
          intro h
          rcases p with _ | c <;> rcases p' with _ | c' <;>
            simp only [Option.getD_none, Option.getD_some] at h
          · exact Or.inl rfl
          · exact Or.inr ⟨0, 1, rfl, h0', h1'.trans (congrArg some h)⟩
          · exact Or.inr ⟨1, 0, rfl, h1'.trans (congrArg some h.symm), h0'⟩
          · exact Or.inl (congrArg some h)
        · intro u
          by_cases huq : (F u).getD q = q
          · have hset : (univ.image F).filter (fun c => c.getD q = (F u).getD q) =
                {none, some q} := by
              ext c
              simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton, huq]
              constructor
              · rintro ⟨-, hc⟩
                rcases c with _ | c
                · exact Or.inl rfl
                · exact Or.inr (congrArg some hc)
              · rintro (rfl | rfl)
                · exact ⟨⟨Sum.inl (O.newLoop 0), rfl⟩, rfl⟩
                · exact ⟨⟨Sum.inl (O.newLoop 1), rfl⟩, rfl⟩
            rw [hset, sum_pair (by simp)]
            simp [huq, Γ, hg]
          · have hset : (univ.image F).filter (fun c => c.getD q = (F u).getD q) = {F u} := by
              ext c
              simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
              constructor
              · rintro ⟨-, hc⟩
                revert huq hc
                generalize F u = p
                intro huq hc
                rcases p with _ | p
                · exact absurd rfl huq
                · rcases c with _ | c
                  · exact absurd hc.symm huq
                  · exact congrArg some hc
              · rintro rfl
                exact ⟨⟨u, rfl⟩, rfl⟩
            rw [hset, sum_singleton]
            rcases hu : F u with _ | c
            · simp [hu] at huq
            · simp [hu] at huq
              simp [Γ, Ne.symm huq]
      have hmem : ∀ u, F u = none ↔
          u ∈ [Sum.inl (O.newLoop 0), neckPort O O' a, neckPort O O' b] := by
        intro u
        rcases exists_neckPort_or_new u with ⟨v, rfl⟩ | ⟨j, rfl⟩
        · rw [hF]
          simp [old, neckPort_injective.eq_iff, neckPort_ne_new, or_iff_not_imp_left]
        · fin_cases j <;>
            simp [F, O.newLoop_injective.eq_iff,
              fun v j => (neckPort_ne_new (O := O) (O' := O') v j).symm]
      have hmem' : ∀ u, F u = some q ↔
          u ∈ Sum.inl (O.newLoop 1) :: rest.map (neckPort O O') := by
        intro u
        rcases exists_neckPort_or_new u with ⟨v, rfl⟩ | ⟨j, rfl⟩
        · rw [hF]
          have hv := hps v
          simp only [List.mem_cons] at hv
          simp only [List.mem_cons, neckPort_ne_new, false_or,
            List.mem_map_of_injective neckPort_injective, old]
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          split_ifs with h
          · simp only [false_iff]
            rintro hr
            rcases h with rfl | rfl
            · exact hnd.1.2 hr
            · exact hnd.2.1 hr
          · rw [Option.some_inj, ← hv]
            exact ⟨fun h' => (h'.resolve_left fun e => h (Or.inl e)).resolve_left
              fun e => h (Or.inr e), fun h' => Or.inr (Or.inr h')⟩
        · fin_cases j <;> simp [F, O.newLoop_injective.eq_iff, neckPort_ne_new]
      have hperm : (Sum.inl (O.newLoop 0) :: Sum.inl (O.newLoop 1) ::
          (a :: b :: rest).map (neckPort O O')).Perm
          ([Sum.inl (O.newLoop 0), neckPort O O' a, neckPort O O' b] ++
            (Sum.inl (O.newLoop 1) :: rest.map (neckPort O O'))) := by
        simp only [List.map_cons, List.cons_append, List.nil_append]
        refine List.Perm.cons _ ?_
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      have hnd₂ : (Sum.inl (O.newLoop 1) :: rest.map (neckPort O O')).Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun h => ?_, hnd.2.2.map neckPort_injective⟩
        obtain ⟨v, -, hv⟩ := List.mem_map.1 h
        exact neckPort_ne_new v 1 hv
      have hnd₁ : [Sum.inl (O.newLoop 0), neckPort O O' a, neckPort O O' b].Nodup := by
        simp [neckPort_injective.eq_iff, hnd.1.1, (neckPort_ne_new _ _).symm]
      have e₂ := ih (n - 1) (by omega) F Γ cl (some q)
        (Sum.inl (O.newLoop 1) :: rest.map (neckPort O O')) hnd₂ (fun u => (hmem' u).symm)
        (by simp) (by simp [Γ, hg] at hn ⊢; omega)
      have e₁ := ih 3 (by simp at hn; omega) F Γ cl none
        [Sum.inl (O.newLoop 0), neckPort O O' a, neckPort O O' b] hnd₁ (fun u => (hmem u).symm)
        (by simp) (by simp [Γ])
      rw [psiList_of_neck hCD _ 1 ?_]
      · rw [hg]
        simp
      · rw [psiList_perm hperm, psiList_append, e₂, psiList_zsmul, e₁, smul_smul]
        simp [Γ, hg]
    · -- cut a handle
      let F : (O.addLoops 2).Loop ⊕ O'.Loop → L :=
        Sum.elim (fun m => Sum.elim (fun u => f (Sum.inl u)) (fun _ => q) (O.splitLoop m))
          fun u => f (Sum.inr u)
      let Γ : L → ℕ := Function.update γ q (γ q - 1)
      have hF : ∀ u, F (neckPort O O' u) = f u := by rintro (u | u) <;> rfl
      have hCD : neckHom O ≫ Cob3l.homMk (surf F Γ cl) = Cob3l.homMk (surf f γ cl) := by
        rw [neckHom, Cob3l.homMk_comp, capSurf_comp_surf (fun _ : Fin 2 => ()) (fun _ => ⟨0, rfl⟩)
          F Γ cl id (fun _ => q) γ (fun _ => rfl) (fun u u' h => Or.inl h) ?_]
        · congr 1
          refine surf_ext (fun u v => ?_) (fun u => ?_) ?_
          · rcases u with u | u <;> rcases v with v | v <;> rfl
          · rcases u with u | u <;> rfl
          · rw [filter_eq_empty_iff.2 fun c hc hall => ?_]
            · simp
            · obtain ⟨j, -, rfl⟩ := mem_image.1 hc
              rcases x₀ with x | x
              · exact hall.1 x hx₀
              · exact hall.2 x hx₀
        · intro u
          have hset : (univ.image F).filter (fun c => id c = id (F u)) = {F u} := by
            ext c
            simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton, id_eq]
            exact ⟨And.right, fun h => ⟨⟨u, h.symm⟩, h⟩⟩
          rw [hset, sum_singleton]
          by_cases hu : F u = q
          · simp [hu, Γ, Nat.cast_sub hg]
            ring
          · simp [Γ, hu, Ne.symm hu]
      have hnd' : (Sum.inl (O.newLoop 0) :: Sum.inl (O.newLoop 1) ::
          ps.map (neckPort O O')).Nodup := by
        refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd.map neckPort_injective⟩⟩
        · simp [O.newLoop_injective.eq_iff, neckPort_ne_new]
        · simp [neckPort_ne_new]
      have e := ih (n - 1) (by omega) F Γ cl q
        (Sum.inl (O.newLoop 0) :: Sum.inl (O.newLoop 1) :: ps.map (neckPort O O')) hnd' ?_
        (by simp) (by simp [Γ]; omega)
      · rw [psiList_of_neck hCD ps _ e]
        have : Γ q = γ q - 1 := Function.update_self ..
        rw [this, ← neg_smul]
        congr 1
        obtain ⟨g, hg'⟩ := Nat.exists_eq_add_of_le hg
        rw [hg', show 1 + (1 + g - 1) = 1 + g by omega, pow_add, pow_add, pow_add]
        ring
      · intro u
        rcases exists_neckPort_or_new u with ⟨v, rfl⟩ | ⟨j, rfl⟩
        · rw [hF, ← hps v]
          simp [neckPort_ne_new, List.mem_map_of_injective neckPort_injective]
        · fin_cases j <;> simp [F]

/-- **The sign rule at a closed component**: a closed component of genus `g` may be given the
sign `(-1) ^ (1 + g)`. -/
theorem homMk_surf_closed {L : Type} [DecidableEq L] (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ)
    (cl : Multiset ℕ) (g : ℕ) :
    Cob3l.homMk (surf f γ (g ::ₘ cl)) =
      (-1 : ℤ) ^ (1 + g) • Cob3l.homMk (surf f γ (g ::ₘ cl)) := by
  rcases g with _ | g
  · rw [show Cob3l.homMk (surf f γ (0 ::ₘ cl)) = 0 from
      Cob3l.homMk_addClosed_zero (surf f γ cl), smul_zero]
  let F : (O.addLoops 2).Loop ⊕ O'.Loop → Option L :=
    Sum.elim (fun m => Sum.elim (fun u => some (f (Sum.inl u))) (fun _ => none) (O.splitLoop m))
      fun u => some (f (Sum.inr u))
  let Γ : Option L → ℕ := fun c => c.elim g γ
  let δ : Option L → ℕ := fun c => c.elim (g + 1) γ
  have hCD : neckHom O ≫ Cob3l.homMk (surf F Γ cl) =
      Cob3l.homMk (surf f γ ((g + 1) ::ₘ cl)) := by
    rw [neckHom, Cob3l.homMk_comp, capSurf_comp_surf (fun _ : Fin 2 => ()) (fun _ => ⟨0, rfl⟩)
      F Γ cl id (fun _ => none) δ (fun _ => rfl) (fun u u' h => Or.inl h) ?_]
    · congr 1
      refine surf_ext (fun u v => ?_) (fun u => ?_) ?_
      · rcases u with u | u <;> rcases v with v | v <;> exact Option.some_inj
      · rcases u with u | u <;> rfl
      · have hnone : (univ.image fun _ : Fin 2 => (none : Option L)) = {none} := by
          ext; simp [eq_comm]
        rw [hnone, filter_singleton, if_pos ⟨fun x => Option.some_ne_none _,
          fun x => Option.some_ne_none _⟩]
        simp only [δ, singleton_val, Multiset.map_singleton, Option.elim_none]
        rw [add_comm, Multiset.singleton_add]
    · intro u
      have hset : (univ.image F).filter (fun c => id c = id (F u)) = {F u} := by
        ext c
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton, id_eq]
        exact ⟨And.right, fun h => ⟨⟨u, h.symm⟩, h⟩⟩
      rw [hset, sum_singleton]
      rcases hu : F u with _ | c
      · simp [Γ, δ]
        ring
      · simp [Γ, δ]
  have hnd : [(Sum.inl (O.newLoop 0) : (O.addLoops 2).Loop ⊕ O'.Loop),
      Sum.inl (O.newLoop 1)].Nodup := by
    simp [O.newLoop_injective.eq_iff]
  have hmem : ∀ u, u ∈ [(Sum.inl (O.newLoop 0) : (O.addLoops 2).Loop ⊕ O'.Loop),
      Sum.inl (O.newLoop 1)] ↔ F u = none := by
    intro u
    rcases exists_neckPort_or_new u with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · rcases v with v | v <;> simp [F, neckPort, O.oldLoop_ne_newLoop]
    · fin_cases j <;> simp [F]
  have e := psiList_component _ F Γ cl none _ hnd hmem (by simp) le_rfl
  have h := psiList_of_neck hCD [] ((-1) ^ (1 + g)) e
  refine (show _ = -((-1 : ℤ) ^ (1 + g) • Cob3l.homMk (surf f γ ((g + 1) ::ₘ cl))) from h).trans ?_
  rw [← neg_smul, show 1 + (g + 1) = (1 + g) + 1 by omega, pow_succ (-1 : ℤ) (1 + g),
    mul_neg_one]

/-- The flip of a loop is an involution. -/
theorem flipLoop_flipLoop (O : Smoothing 0) (l : O.Loop) :
    flipLoop O l ≫ flipLoop O l = 𝟙 (Cob3l.of O) := by
  have h := psiList_small (Sum.elim id id : O.Loop ⊕ O.Loop → O.Loop) (fun _ => 0) 0 l
    [Sum.inl l, Sum.inr l] (by simp) ?_ (by simp) (by simp) rfl
  · rw [← id_eq_surf, show Cob3l.homMk (Cobordism.id O) = 𝟙 (Cob3l.of O) from rfl] at h
    simp only [psiList, List.foldr_cons, List.foldr_nil, psi, Category.id_comp,
      Preadditive.comp_neg] at h
    exact neg_inj.1 h
  · rintro (y | y) <;> simp

/-- The action of the flips at a set of ports. -/
noncomputable def psiSet (P : Finset (O.Loop ⊕ O'.Loop)) (h : Cob3l.of O ⟶ Cob3l.of O') :
    Cob3l.of O ⟶ Cob3l.of O' :=
  psiList P.toList h

/-- The flips at the ports of two disjoint sets are those at the one after those at the other. -/
theorem psiSet_union {P P' : Finset (O.Loop ⊕ O'.Loop)} (hd : Disjoint P P')
    (h : Cob3l.of O ⟶ Cob3l.of O') : psiSet (P ∪ P') h = psiSet P (psiSet P' h) := by
  unfold psiSet
  rw [← psiList_append]
  refine psiList_perm ((List.perm_ext_iff_of_nodup (nodup_toList _) ?_).2 fun x => by simp) h
  rw [List.nodup_append]
  refine ⟨nodup_toList _, nodup_toList _, fun x hx y hy => ?_⟩
  rintro rfl
  exact disjoint_left.1 hd (mem_toList.1 hx) (mem_toList.1 hy)

/-- One more port is one more flip. -/
theorem psiSet_insert {x : O.Loop ⊕ O'.Loop} {P : Finset (O.Loop ⊕ O'.Loop)} (hx : x ∉ P)
    (h : Cob3l.of O ⟶ Cob3l.of O') : psiSet (insert x P) h = psi x (psiSet P h) := by
  rw [Finset.insert_eq, psiSet_union (by simpa using hx)]
  simp [psiSet, psiList]

/-- The **flip** of a set of loops: the product of their flips. -/
noncomputable def flipSet (O : Smoothing 0) (S : Finset O.Loop) : Cob3l.of O ⟶ Cob3l.of O :=
  S.toList.foldr (fun l h => flipLoop O l ≫ h) (𝟙 _)

/-- The flip of no loop is the identity. -/
@[simp] theorem flipSet_empty (O : Smoothing 0) : flipSet O ∅ = 𝟙 (Cob3l.of O) := by
  simp [flipSet]

/-- One more loop is one more flip. -/
theorem flipSet_insert {S : Finset O.Loop} {l : O.Loop} (hl : l ∉ S) :
    flipSet O (insert l S) = flipLoop O l ≫ flipSet O S :=
  haveI : LeftCommutative (fun m (h : Cob3l.of O ⟶ Cob3l.of O) => flipLoop O m ≫ h) :=
    ⟨fun a b h => by rw [← Category.assoc, flipLoop_comm, Category.assoc]⟩
  (Finset.toList_insert hl).foldr_eq _

/-- A flip commutes with the flip of a set of loops. -/
theorem flipLoop_comp_flipSet (l : O.Loop) (S : Finset O.Loop) :
    flipLoop O l ≫ flipSet O S = flipSet O S ≫ flipLoop O l := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [flipSet_insert hm, ← Category.assoc, flipLoop_comm, Category.assoc, ih, Category.assoc]

/-- The flip of a set of loops is an involution. -/
theorem flipSet_flipSet (O : Smoothing 0) (S : Finset O.Loop) :
    flipSet O S ≫ flipSet O S = 𝟙 (Cob3l.of O) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert l S hl ih =>
    calc flipSet O (insert l S) ≫ flipSet O (insert l S)
        = flipLoop O l ≫ (flipSet O S ≫ flipSet O S) ≫ flipLoop O l := by
          rw [flipSet_insert hl]
          nth_rewrite 2 [flipLoop_comp_flipSet]
          simp only [Category.assoc]
      _ = 𝟙 _ := by rw [ih, Category.id_comp, flipLoop_flipLoop]

/-- The flips of two sets of loops compose to that of the symmetric difference. -/
theorem flipSet_comp_flipSet (O : Smoothing 0) (S T : Finset O.Loop) :
    flipSet O S ≫ flipSet O T = flipSet O (symmDiff S T) := by
  induction S using Finset.induction_on with
  | empty => simp [show symmDiff (∅ : Finset O.Loop) T = T from bot_symmDiff T]
  | insert l S hl ih =>
    rw [flipSet_insert hl, Category.assoc, ih]
    by_cases hT : l ∈ symmDiff S T
    · rw [← Finset.insert_erase hT, flipSet_insert (Finset.notMem_erase _ _), ← Category.assoc,
        flipLoop_flipLoop, Category.id_comp]
      congr 1
      ext x
      simp only [mem_symmDiff, mem_erase, mem_insert] at hT ⊢
      by_cases hx : x = l
      · subst hx
        tauto
      · tauto
    · rw [← flipSet_insert hT]
      congr 1
      ext x
      simp only [mem_symmDiff, mem_insert] at hT ⊢
      by_cases hx : x = l
      · subst hx
        tauto
      · tauto

/-- The flips at ports on the source precede the cobordism. -/
theorem psiSet_inl (S : Finset O.Loop) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psiSet (S.map .inl) h = flipSet O S ≫ h := by
  induction S using Finset.induction_on with
  | empty => simp [psiSet, psiList]
  | insert l S hl ih =>
    rw [Finset.map_insert, psiSet_insert (by simpa using hl), ih, flipSet_insert hl,
      Category.assoc]
    rfl

/-- The flips at ports on the target follow the cobordism, with a sign each. -/
theorem psiSet_inr (T : Finset O'.Loop) (h : Cob3l.of O ⟶ Cob3l.of O') :
    psiSet (T.map .inr) h = (-1 : ℤ) ^ T.card • (h ≫ flipSet O' T) := by
  induction T using Finset.induction_on with
  | empty => simp [psiSet, psiList]
  | insert l T hl ih =>
    rw [Finset.map_insert, psiSet_insert (by simpa using hl), ih, psi_zsmul,
      card_insert_of_notMem hl, pow_succ, mul_smul, neg_one_smul, flipSet_insert hl,
          flipLoop_comp_flipSet, ← Category.assoc]
    rfl

/-- The sign rule at several components. -/
theorem psiSet_components {L : Type} [DecidableEq L] (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ)
    (cl : Multiset ℕ) (Q : Finset L) (hQ : Q ⊆ univ.image f) :
    psiSet (univ.filter fun x => f x ∈ Q) (Cob3l.homMk (surf f γ cl)) =
      (∏ q ∈ Q, (-1 : ℤ) ^ (1 + γ q)) • Cob3l.homMk (surf f γ cl) := by
  induction Q using Finset.induction_on with
  | empty => simp [psiSet, psiList]
  | insert q Q hq ih =>
    obtain ⟨x, -, hx⟩ := mem_image.1 (hQ (mem_insert_self q Q))
    rw [show (univ.filter fun y => f y ∈ insert q Q) =
        (univ.filter fun y => f y = q) ∪ univ.filter fun y => f y ∈ Q by ext; simp,
      psiSet_union (disjoint_left.2 fun y => by simp +contextual [hq]),
      ih ((subset_insert q Q).trans hQ)]
    unfold psiSet
    rw [psiList_zsmul, psiList_component _ f γ cl q _ (nodup_toList _) (by simp)
      (fun h => absurd (h ▸ mem_toList.2 (by simpa using hx) : x ∈ []) List.not_mem_nil) le_rfl,
      smul_smul, prod_insert hq, mul_comm]

/-- **Naturality of the flip**: flipping the loops at both ends of some components of a
cobordism multiplies it by a sign, `-1` for each target loop and `(-1) ^ (1 + g)` for each
component of genus `g`. -/
theorem homMk_comp_flipSet {L : Type} [DecidableEq L] (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ)
    (cl : Multiset ℕ) (Q : Finset L) (hQ : Q ⊆ univ.image f) (S : Finset O.Loop)
    (T : Finset O'.Loop) (hS : ∀ l, l ∈ S ↔ f (Sum.inl l) ∈ Q)
    (hT : ∀ l, l ∈ T ↔ f (Sum.inr l) ∈ Q) :
    Cob3l.homMk (surf f γ cl) ≫ flipSet O' T =
      ((-1 : ℤ) ^ T.card * ∏ q ∈ Q, (-1 : ℤ) ^ (1 + γ q)) •
        (flipSet O S ≫ Cob3l.homMk (surf f γ cl)) := by
  have h := psiSet_components f γ cl Q hQ
  rw [show (univ.filter fun x => f x ∈ Q) = S.map .inl ∪ T.map .inr by
      ext (l | l) <;> simp [hS, hT],
    psiSet_union (disjoint_left.2 fun y => by rcases y with y | y <;> simp), psiSet_inr,
    psiSet_inl, Preadditive.comp_zsmul] at h
  have e := congrArg (fun g => (-1 : ℤ) ^ T.card • (flipSet O S ≫ g)) h
  simpa [Preadditive.comp_zsmul, smul_smul, ← Category.assoc, flipSet_flipSet, ← mul_pow]
    using e


end BarNatan
