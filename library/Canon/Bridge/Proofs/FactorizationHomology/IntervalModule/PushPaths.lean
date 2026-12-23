/-
The morphisms from a surface with three discs and the paths between their composites with
attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PushMoves

/-!
# Paths of attachments of three discs

* `splitFirstHom`, `splitSecondHom`, `attachFirstHom`: the morphisms to a surface with two discs.
* `mulBesideHom`, `attachBesideHom`: the morphisms to a surface with one disc.
* Their composites with attachments push by `PushData`; `PushData.pushClass` is the one class of
  paths between two pushes.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap Mfld2Op Surface

variable {S : Surface.{u} false}

/-- The components of the multiplication of the first two of three discs beside a surface. -/
def splitFirstComponent (S : Surface.{u} false) :
    ∀ i : Fin 4, (withThreeDisks S).2 i ⟶ (withTwoDisks S).2 (![0, 1, 1, 2] i)
  | 0 => 𝟙 S
  | 1 => planeProd negExp IncreasingMap.id
  | 2 => planeProd exp IncreasingMap.id
  | 3 => 𝟙 _

theorem splitFirstComponent_ne (S : Surface.{u} false) (i i' : Fin 4) (h : i < i')
    (x : (Surface.forget false).obj ((withThreeDisks S).2 i))
    (x' : (Surface.forget false).obj ((withThreeDisks S).2 i')) :
    (⟨![0, 1, 1, 2] i, (Surface.forget false).map (splitFirstComponent S i) x⟩ :
      Σ j, (Surface.forget false).obj ((withTwoDisks S).2 j)) ≠
        ⟨![0, 1, 1, 2] i', (Surface.forget false).map (splitFirstComponent S i') x'⟩ := by
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd h (by decide)
    | exact Fam.sigma_mk_ne (forget_map_planeProd_ne
        (fun a b => ((negExp_neg a).trans (exp_pos b)).ne) x x')
    | exact Fam.sigma_mk_ne_of_fst (by simp) _ _

/-- The multiplication of the first two of three discs beside a surface. -/
def splitFirstHom (S : Surface.{u} false) : withThreeDisks S ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![0, 1, 1, 2] (splitFirstComponent S)
    (fun _ => Surface.injective_forget_false_map _) (splitFirstComponent_ne S)

/-- The components of the multiplication of the last two of three discs beside a surface. -/
def splitSecondComponent (S : Surface.{u} false) :
    ∀ i : Fin 4, (withThreeDisks S).2 i ⟶ (withTwoDisks S).2 (![0, 1, 2, 2] i)
  | 0 => 𝟙 S
  | 1 => 𝟙 _
  | 2 => planeProd negExp IncreasingMap.id
  | 3 => planeProd exp IncreasingMap.id

theorem splitSecondComponent_ne (S : Surface.{u} false) (i i' : Fin 4) (h : i < i')
    (x : (Surface.forget false).obj ((withThreeDisks S).2 i))
    (x' : (Surface.forget false).obj ((withThreeDisks S).2 i')) :
    (⟨![0, 1, 2, 2] i, (Surface.forget false).map (splitSecondComponent S i) x⟩ :
      Σ j, (Surface.forget false).obj ((withTwoDisks S).2 j)) ≠
        ⟨![0, 1, 2, 2] i', (Surface.forget false).map (splitSecondComponent S i') x'⟩ := by
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd h (by decide)
    | exact Fam.sigma_mk_ne (forget_map_planeProd_ne
        (fun a b => ((negExp_neg a).trans (exp_pos b)).ne) x x')
    | exact Fam.sigma_mk_ne_of_fst (by simp) _ _

/-- The multiplication of the last two of three discs beside a surface. -/
def splitSecondHom (S : Surface.{u} false) : withThreeDisks S ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![0, 1, 2, 2] (splitSecondComponent S)
    (fun _ => Surface.injective_forget_false_map _) (splitSecondComponent_ne S)

/-- The components of the multiplication of three discs beside a surface at a time. -/
def mulBesideComponent (S : Surface.{u} false) (t : I) :
    ∀ i : Fin 4, (withThreeDisks S).2 i ⟶ (withDisk S).2 (![0, 1, 1, 1] i)
  | 0 => 𝟙 S
  | 1 => planeProd (assocMap t 0) IncreasingMap.id
  | 2 => planeProd (assocMap t 1) IncreasingMap.id
  | 3 => planeProd (assocMap t 2) IncreasingMap.id

theorem mulBesideComponent_ne (S : Surface.{u} false) (t : I) (i i' : Fin 4) (h : i < i')
    (x : (Surface.forget false).obj ((withThreeDisks S).2 i))
    (x' : (Surface.forget false).obj ((withThreeDisks S).2 i')) :
    (⟨![0, 1, 1, 1] i, (Surface.forget false).map (mulBesideComponent S t i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk S).2 j)) ≠
        ⟨![0, 1, 1, 1] i', (Surface.forget false).map (mulBesideComponent S t i') x'⟩ := by
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd h (by decide)
    | exact Fam.sigma_mk_ne (forget_map_planeProd_ne
        (fun a b => (assocMap_lt t (by decide) a b).ne) x x')
    | exact Fam.sigma_mk_ne_of_fst (by simp) _ _

/-- The multiplication of three discs beside a surface at a time. -/
def mulBesideHom (S : Surface.{u} false) (t : I) : withThreeDisks S ⟶ withDisk S :=
  Fam.Hom.ofIndexed ![0, 1, 1, 1] (mulBesideComponent S t)
    (fun _ => Surface.injective_forget_false_map _) (mulBesideComponent_ne S t)

theorem continuous_mulBesideHom (S : Surface.{u} false) : Continuous (mulBesideHom S) := by
  refine Fam.Hom.continuous_ofIndexed (X := withThreeDisks S) (Y := withDisk S) ![0, 1, 1, 1]
    (fun t => mulBesideComponent S t) _ _ fun i => ?_
  fin_cases i
  · exact continuous_const
  all_goals exact Surface.continuous_planeProd _ _ (continuous_assocMap _) continuous_snd

variable (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)

/-- The components of the attachment of the first of three discs. -/
def attachFirstComponent :
    ∀ i : Fin 4, (withThreeDisks S).2 i ⟶ (withTwoDisks S).2 (![0, 0, 1, 2] i)
  | 0 => Surface.push c hc squeeze fixesNonpos_squeeze
  | 1 => planeProd beyond IncreasingMap.id ≫ c
  | 2 => 𝟙 _
  | 3 => 𝟙 _

theorem attachFirstComponent_ne (i i' : Fin 4) (h : i < i')
    (x : (Surface.forget false).obj ((withThreeDisks S).2 i))
    (x' : (Surface.forget false).obj ((withThreeDisks S).2 i')) :
    (⟨![0, 0, 1, 2] i, (Surface.forget false).map (attachFirstComponent c hc i) x⟩ :
      Σ j, (Surface.forget false).obj ((withTwoDisks S).2 j)) ≠
        ⟨![0, 0, 1, 2] i', (Surface.forget false).map (attachFirstComponent c hc i') x'⟩ := by
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd h (by decide)
    | exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc fixesNonpos_squeeze
        (fun a b => (squeeze_lt_beyond a b).ne) x x')
    | exact Fam.sigma_mk_ne_of_fst (by simp) _ _

/-- The attachment of the first of three discs. -/
def attachFirstHom : withThreeDisks S ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![0, 0, 1, 2] (attachFirstComponent c hc)
    (fun _ => Surface.injective_forget_false_map _) (attachFirstComponent_ne c hc)

/-- The components of the attachment of two discs beside a third. -/
def attachBesideComponent (d : PushData 2) :
    ∀ i : Fin 4, (withThreeDisks S).2 i ⟶ (withDisk S).2 (![0, 0, 0, 1] i)
  | 0 => Surface.push c hc d.base d.fixes
  | 1 => planeProd (d.disc 0) IncreasingMap.id ≫ c
  | 2 => planeProd (d.disc 1) IncreasingMap.id ≫ c
  | 3 => 𝟙 _

theorem attachBesideComponent_ne (d : PushData 2) (i i' : Fin 4) (h : i < i')
    (x : (Surface.forget false).obj ((withThreeDisks S).2 i))
    (x' : (Surface.forget false).obj ((withThreeDisks S).2 i')) :
    (⟨![0, 0, 0, 1] i, (Surface.forget false).map (attachBesideComponent c hc d i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk S).2 j)) ≠
        ⟨![0, 0, 0, 1] i', (Surface.forget false).map (attachBesideComponent c hc d i') x'⟩ := by
  have hb : ∀ j, ∀ a b, d.base a ≠ d.disc j b := fun j a b => (d.base_lt j a b).ne
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd h (by decide)
    | exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc d.fixes (hb _) x x')
    | exact Fam.sigma_mk_ne (Surface.forget_map_planeProd_comp_ne c
        (fun a b => (d.disc_zero_lt_one a b).ne) x x')
    | exact Fam.sigma_mk_ne_of_fst (by simp) _ _

/-- The attachment of two discs beside a third. -/
def attachBesideHom (d : PushData 2) : withThreeDisks S ⟶ withDisk S :=
  Fam.Hom.ofIndexed ![0, 0, 0, 1] (attachBesideComponent c hc d)
    (fun _ => Surface.injective_forget_false_map _) (attachBesideComponent_ne c hc d)

theorem continuous_attachBesideHom : Continuous (attachBesideHom c hc) := by
  refine Fam.Hom.continuous_ofIndexed (X := withThreeDisks S) (Y := withDisk S) ![0, 0, 0, 1]
    (fun d : PushData 2 => attachBesideComponent c hc d) _ _ fun i => ?_
  fin_cases i
  · exact Surface.continuous_push c hc (fun d : PushData 2 => d.base) (fun d => d.fixes)
      (PushData.continuous_base_apply continuous_id)
  · exact (Surface.continuous_comp false _ _ _).comp ((Surface.continuous_planeProd _ _
      (PushData.continuous_disc_apply continuous_id 0) continuous_snd).prodMk continuous_const)
  · exact (Surface.continuous_comp false _ _ _).comp ((Surface.continuous_planeProd _ _
      (PushData.continuous_disc_apply continuous_id 1) continuous_snd).prodMk continuous_const)
  · exact continuous_const

/-- The morphism of a push with two discs. -/
def pushHomTwo (d : PushData 2) : withTwoDisks S ⟶ single S :=
  pushHom₃ c hc d.base d.fixes (d.disc 0) (d.disc 1) (d.base_lt 0) d.disc_zero_lt_one

theorem splitFirstHom_comp_pushHomTwo (d : PushData 2) :
    splitFirstHom S ≫ pushHomTwo c hc d = pushHom₄ c hc d.splitFirst :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withThreeDisks S) (single S) i))
    (show splitFirstComponent S i ≫
        pushComponent₃ c hc d.base d.fixes (d.disc 0) (d.disc 1) (![0, 1, 1, 2] i) =
      pushComponent₄ c hc d.splitFirst i by
      fin_cases i
      · exact Category.id_comp _
      · exact (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).symm
      · exact Category.id_comp _))

theorem splitSecondHom_comp_pushHomTwo (d : PushData 2) :
    splitSecondHom S ≫ pushHomTwo c hc d = pushHom₄ c hc d.splitSecond :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withThreeDisks S) (single S) i))
    (show splitSecondComponent S i ≫
        pushComponent₃ c hc d.base d.fixes (d.disc 0) (d.disc 1) (![0, 1, 2, 2] i) =
      pushComponent₄ c hc d.splitSecond i by
      fin_cases i
      · exact Category.id_comp _
      · exact Category.id_comp _
      · exact (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).symm))

theorem attachFirstHom_comp_pushHomTwo (d : PushData 2) :
    attachFirstHom c hc ≫ pushHomTwo c hc d = pushHom₄ c hc d.pushFirst :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withThreeDisks S) (single S) i))
    (show attachFirstComponent c hc i ≫
        pushComponent₃ c hc d.base d.fixes (d.disc 0) (d.disc 1) (![0, 0, 1, 2] i) =
      pushComponent₄ c hc d.pushFirst i by
      fin_cases i
      · exact Surface.push_comp c hc squeeze d.base fixesNonpos_squeeze d.fixes
      · exact (Category.assoc _ _ _).trans ((congrArg (planeProd beyond IncreasingMap.id ≫ ·)
          (Surface.comp_push c hc d.base d.fixes)).trans (Category.assoc _ _ _).symm)
      · exact Category.id_comp _
      · exact Category.id_comp _))

theorem mulBesideHom_comp_attachHom (t : I) :
    mulBesideHom S t ≫ attachHom c hc = pushHom₄ c hc (PushData.besidePlanes t) :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withThreeDisks S) (single S) i))
    (show mulBesideComponent S t i ≫
        pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond (![0, 1, 1, 1] i) =
      pushComponent₄ c hc (PushData.besidePlanes t) i by
      fin_cases i
      · exact Category.id_comp _
      all_goals exact (Category.assoc _ _ _).symm))

theorem attachBesideHom_comp_attachHom (d : PushData 2) :
    attachBesideHom c hc d ≫ attachHom c hc = pushHom₄ c hc d.attachAfter :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withThreeDisks S) (single S) i))
    (show attachBesideComponent c hc d i ≫
        pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond (![0, 0, 0, 1] i) =
      pushComponent₄ c hc d.attachAfter i by
      fin_cases i
      · exact Surface.push_comp c hc d.base squeeze d.fixes fixesNonpos_squeeze
      · exact (Category.assoc _ _ _).trans
          ((congrArg (planeProd (d.disc 0) IncreasingMap.id ≫ ·)
            (Surface.comp_push c hc squeeze fixesNonpos_squeeze)).trans
              (Category.assoc _ _ _).symm)
      · exact (Category.assoc _ _ _).trans
          ((congrArg (planeProd (d.disc 1) IncreasingMap.id ≫ ·)
            (Surface.comp_push c hc squeeze fixesNonpos_squeeze)).trans
              (Category.assoc _ _ _).symm)
      · exact Category.id_comp _))

/-! ### Classes of paths between pushes -/

variable {n : ℕ} {X Y : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)}
  {F : PushData n → (X ⟶ Y)} (hF : Continuous F) {f g h : X ⟶ Y} {d d' d'' : PushData n}

/-- The class of the straight path between two pushes. -/
def pushClass (hf : f = F d) (hg : g = F d') : Path.Homotopic.Quotient f g :=
  (Path.Homotopic.Quotient.mk ((PushData.segment d d').map hF)).cast hf hg

theorem mk_eq_pushClass (hf : f = F d) (hg : g = F d') (p : Path f g) (φ : Path d d')
    (hp : ∀ t, p t = F (φ t)) : Path.Homotopic.Quotient.mk p = pushClass hF hf hg := by
  subst hf hg
  obtain rfl : p = φ.map hF := Path.ext (funext hp)
  exact (Path.Homotopic.Quotient.eq.2
    ((PushData.homotopic φ (PushData.segment d d')).map ⟨_, hF⟩)).trans rfl

theorem pushClass_trans (hf : f = F d) (hg : g = F d') (hh : h = F d'') :
    (pushClass hF hf hg).trans (pushClass hF hg hh) = pushClass hF hf hh := by
  subst hf hg hh
  refine Eq.trans ?_ (mk_eq_pushClass hF rfl rfl
    (((PushData.segment d d').trans (PushData.segment d' d'')).map hF) _ fun _ => rfl)
  rw [Path.map_trans]
  exact (Path.Homotopic.Quotient.mk_trans _ _).symm

end FactorizationHomology.Bridge

end
