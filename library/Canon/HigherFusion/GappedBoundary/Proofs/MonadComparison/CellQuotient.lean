import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellSection

/-!
# Quotients of elements over module steps

Let a presheaf over the cells of the walking right module have the product property and let a
congruence identify some elements over the module's steps. Elements over a cell whose steps are
congruent form classes with the product property again, and over the cells of the monad nothing
is identified. So a section over the monad's cells exists once whiskering by the module followed
by the action is bijective up to the congruence.

## Main definitions

* `HigherFusion.CellElements.IsStepCongruence`, `quotient`, `quotientMap`, `quotientπ`

## Main results

* `HigherFusion.CellElements.isProductOverSteps_quotientπ`
* `HigherFusion.exists_section_monadCells₂_of_congruence`
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace HigherFusion

open Canon (MultiSimplex)

namespace CellElements

variable {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} {p : D ⟶ rightModuleCells₂}

/-- An equivalence of the elements over steps, proper only over the steps into the module and
closed under their composites with steps of the monad, with idle steps and along rows. -/
structure IsStepCongruence (p : D ⟶ rightModuleCells₂)
    (R : D.obj (op (biIndex 1 1)) → D.obj (op (biIndex 1 1)) → Prop) : Prop where
  /-- It is an equivalence relation. -/
  equivalence : Equivalence R
  /-- Related elements lie over one cell. -/
  app_eq : ∀ {x y}, R x y → p.app _ x = p.app _ y
  /-- Related elements differ only over steps into the module. -/
  eq_or : ∀ {x y}, R x y →
    x = y ∨ (gridOf (p.app _ x)).obj 0 = 1 ∧ (gridOf (p.app _ x)).obj 1 = 2
  /-- Composing with a module step after. -/
  vcomp_left : ∀ {x x' y n m q}, Shaped p x 2 n m → Shaped p y 2 m q → R x x' →
    R (vcomp x y) (vcomp x' y)
  /-- Composing with a module step before. -/
  vcomp_right : ∀ {x y y' n m q}, Shaped p x 2 n m → Shaped p y 2 m q → R y y' →
    R (vcomp x y) (vcomp x y')
  /-- Composing with a step of the monad along segments. -/
  hcomp_monad : ∀ {g x x' n m n' m'}, Shaped p g 1 n m → Shaped p x 2 n' m' → R x x' →
    R (hcomp g x) (hcomp g x')
  /-- Composing with an idle step of the module along segments. -/
  hcomp_idle : ∀ {x x' z n m}, Shaped p x 2 n m → (gridOf (p.app _ z)).obj 0 = 2 → R x x' →
    R (hcomp x z) (hcomp x' z)

/-- An element over a step from `1` has a shape. -/
theorem exists_shaped {x : D.obj (op (biIndex 1 1))} {o : Fin 3}
    (h₀ : (gridOf (p.app _ x)).obj 0 = 1) (h₁ : (gridOf (p.app _ x)).obj 1 = o) :
    ∃ n m, Shaped p x o n m := by
  refine ⟨stepLen (gridOf (p.app _ x)) 0 - (if o = 2 then 1 else 0),
    stepLen (gridOf (p.app _ x)) 1 - (if o = 2 then 1 else 0), shaped_mk h₀ h₁ ?_ ?_⟩ <;>
  · split_ifs with ho
    · have := stepLen_pos h₀ (h₁.trans ho) 0
      have := stepLen_pos h₀ (h₁.trans ho) 1
      omega
    · omega

/-- The image of a face. -/
theorem app_face {a b : ℕ} {y y' : D.obj (op (biIndex a b))} (e : p.app _ y = p.app _ y')
    (i j : Fin (a + 1)) (hij : i ≤ j) (r s : Fin (b + 1)) (hrs : r ≤ s) :
    p.app _ (face y i j hij r s hrs) = p.app _ (face y' i j hij r s hrs) :=
  (ConcreteCategory.congr_hom (p.naturality _) y).trans
    ((congrArg (rightModuleCells₂.map _) e).trans
      (ConcreteCategory.congr_hom (p.naturality _) y').symm)

variable (hp : IsProductOverSteps p)

include hp

/-- Elements over one cell have the same faces over an identity segment. -/
theorem face_segment_self_eq {a b : ℕ} {y y' : D.obj (op (biIndex a b))}
    (e : p.app _ y = p.app _ y') (i : Fin (a + 1)) (r s : Fin (b + 1)) (hrs : r ≤ s) :
    face y i i le_rfl r s hrs = face y' i i le_rfl r s hrs := by
  let g : biIndex 0 1 ⟶ biIndex a b :=
    biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) (SimplexCategory.mkOfLe r s hrs)
  let ι : biIndex 1 1 ⟶ biIndex 0 1 :=
    biHom (K := biIndex 0 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)
  have hf : cellFaceAt (K := biIndex a b) i i le_rfl r s hrs = ι ≫ g := funext fun k => by
    fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _
  have hg : D.map g.op y = D.map g.op y' := eq_of_app_eq hp
    ((ConcreteCategory.congr_hom (p.naturality g.op) y).trans
      ((congrArg (rightModuleCells₂.map _) e).trans
        (ConcreteCategory.congr_hom (p.naturality g.op) y').symm)) fun k _ => k.elim0
  change D.map (cellFaceAt (K := biIndex a b) i i le_rfl r s hrs).op y =
    D.map (cellFaceAt (K := biIndex a b) i i le_rfl r s hrs).op y'
  rw [hf, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hg]

/-- Elements over one cell have the same faces over an identity of rows. -/
theorem face_row_self_eq {a b : ℕ} {y y' : D.obj (op (biIndex a b))}
    (e : p.app _ y = p.app _ y') (i j : Fin (a + 1)) (hij : i ≤ j) (r : Fin (b + 1)) :
    face y i j hij r r le_rfl = face y' i j hij r r le_rfl := by
  let g : biIndex 1 0 ⟶ biIndex a b :=
    biHom (K := biIndex a b) (SimplexCategory.mkOfLe i j hij) (SimplexCategory.const ⦋0⦌ ⦋b⦌ r)
  let ι : biIndex 1 1 ⟶ biIndex 1 0 :=
    biHom (K := biIndex 1 0) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  have hf : cellFaceAt (K := biIndex a b) i j hij r r le_rfl = ι ≫ g := funext fun k => by
    fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _
  have hg : D.map g.op y = D.map g.op y' := eq_of_app_eq hp
    ((ConcreteCategory.congr_hom (p.naturality g.op) y).trans
      ((congrArg (rightModuleCells₂.map _) e).trans
        (ConcreteCategory.congr_hom (p.naturality g.op) y').symm)) fun _ k => k.elim0
  change D.map (cellFaceAt (K := biIndex a b) i j hij r r le_rfl).op y =
    D.map (cellFaceAt (K := biIndex a b) i j hij r r le_rfl).op y'
  rw [hf, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hg]

variable {R : D.obj (op (biIndex 1 1)) → D.obj (op (biIndex 1 1)) → Prop}

/-- The steps of two elements are related. -/
def StepsRelated (p : D ⟶ rightModuleCells₂)
    (R : D.obj (op (biIndex 1 1)) → D.obj (op (biIndex 1 1)) → Prop) (K : (MultiSimplex 2)ᵒᵖ)
    (y y' : D.obj K) : Prop :=
  p.app K y = p.app K y' ∧
    ∀ i r, R (D.map (stepAt (K := K.unop) i r).op y) (D.map (stepAt (K := K.unop) i r).op y')

variable (hR : IsStepCongruence p R)

include hR

/-- **All faces of elements with related steps are related.** -/
theorem StepsRelated.face {a b : ℕ} {y y' : D.obj (op (biIndex a b))}
    (h : StepsRelated p R (op (biIndex a b)) y y') (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    R (CellElements.face y i j hij r s hrs) (CellElements.face y' i j hij r s hrs) := by
  obtain ⟨e, hs⟩ := h
  let F := fun y i j hij r s hrs => CellElements.face (D := D) (a := a) (b := b) y i j hij r s hrs
  have app := app_face e
  have hrefl : ∀ {x x' : D.obj (op (biIndex 1 1))}, x = x' → R x x' := by
    rintro x _ rfl
    exact hR.equivalence.refl x
  have obj : ∀ i j hij r s hrs,
      (gridOf (p.app _ (F y i j hij r s hrs))).obj 0 = (gridOf (p.app _ y)).obj i ∧
        (gridOf (p.app _ (F y i j hij r s hrs))).obj 1 = (gridOf (p.app _ y)).obj j :=
    fun i j hij r s hrs => ⟨face_obj_zero p y i j hij r s hrs, face_obj_one p y i j hij r s hrs⟩
  have step : ∀ (i : Fin a) (r : Fin b) (hi : i.castSucc ≤ i.succ) (hr : r.castSucc ≤ r.succ),
      R (F y _ _ hi _ _ hr) (F y' _ _ hi _ _ hr) := fun i r hi hr => by
    have hf : cellFaceAt (K := biIndex a b) i.castSucc i.succ hi r.castSucc r.succ hr =
        stepAt (K := biIndex a b) i r := funext fun k => by
      fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _
    change R (D.map _ y) (D.map _ y')
    rw [hf]
    exact hs i r
  have along : ∀ i j hij (r : Fin b) hr,
      R (F y i j hij r.castSucc r.succ hr) (F y' i j hij r.castSucc r.succ hr) := by
    intro i j hij r hr
    induction j using Fin.induction with
    | zero =>
      obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le _)
      exact hrefl (face_segment_self_eq hp e 0 _ _ hr)
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact hrefl (face_segment_self_eq hp e _ _ _ hr)
      have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
      have hj := Fin.castSucc_le_succ j
      change R (CellElements.face y _ _ _ _ _ _) (CellElements.face y' _ _ _ _ _ _)
      rw [← hcomp_face hp y i j.castSucc j.succ hi hj, ← hcomp_face hp y' i j.castSucc j.succ hi hj]
      have hx := ih hi
      have hz := step j r hj hr
      rcases hR.eq_or hx with ex | ⟨h₀, h₁⟩
      · rcases hR.eq_or hz with ez | ⟨g₀, g₁⟩
        · exact hrefl (congrArg₂ hcomp ex ez)
        · have hm : (gridOf (p.app _ y)).obj j.castSucc = 1 :=
            ((obj _ _ hj _ _ hr).1).symm.trans g₀
          have hi₁ : (gridOf (p.app _ y)).obj i = 1 := by
            have hle := (gridOf (p.app _ y)).obj_monotone hi
            have hne := gridOf_obj_ne_zero (p.app _ y) i
            rw [hm] at hle
            revert hle hne
            generalize (gridOf (p.app _ y)).obj i = o
            revert o
            decide
          obtain ⟨n, m, hg⟩ := exists_shaped (p := p) ((obj _ _ hi _ _ hr).1.trans hi₁)
            ((obj _ _ hi _ _ hr).2.trans hm)
          obtain ⟨n', m', hz'⟩ := exists_shaped (p := p) g₀ g₁
          change R (hcomp (F y _ _ hi _ _ hr) (F y _ _ hj _ _ hr))
            (hcomp (F y' _ _ hi _ _ hr) (F y' _ _ hj _ _ hr))
          rw [← ex]
          exact hR.hcomp_monad hg hz' hz
      · have hm : (gridOf (p.app _ y)).obj j.castSucc = 2 :=
          ((obj _ _ hi _ _ hr).2).symm.trans h₁
        obtain ⟨n, m, hx'⟩ := exists_shaped (p := p) h₀ h₁
        have ez : F y _ _ hj _ _ hr = F y' _ _ hj _ _ hr := (hR.eq_or hz).resolve_right fun g =>
          absurd (g.1.symm.trans ((obj _ _ hj _ _ hr).1.trans hm)) (by decide)
        change R (hcomp (F y _ _ hi _ _ hr) (F y _ _ hj _ _ hr))
          (hcomp (F y' _ _ hi _ _ hr) (F y' _ _ hj _ _ hr))
        rw [← ez]
        exact hR.hcomp_idle hx' ((obj _ _ hj _ _ hr).1.trans hm) hx
  induction s using Fin.induction with
  | zero =>
    obtain rfl : r = 0 := le_antisymm hrs (Fin.zero_le _)
    exact hrefl (face_row_self_eq hp e i j hij 0)
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact hrefl (face_row_self_eq hp e i j hij _)
    have hr : r ≤ s.castSucc := Fin.le_castSucc_iff.2 hlt
    have hs' := Fin.castSucc_le_succ s
    rw [← vcomp_face hp y i j hij r s.castSucc s.succ hr hs',
      ← vcomp_face hp y' i j hij r s.castSucc s.succ hr hs']
    have hx := ih hr
    have hz := along i j hij s hs'
    by_cases ho : (gridOf (p.app _ y)).obj i = 1 ∧ (gridOf (p.app _ y)).obj j = 2
    · obtain ⟨n, m, hx'⟩ := exists_shaped (p := p) ((obj _ _ hij _ _ hr).1.trans ho.1)
        ((obj _ _ hij _ _ hr).2.trans ho.2)
      obtain ⟨m', q, hz'⟩ := exists_shaped (p := p) ((obj _ _ hij _ _ hs').1.trans ho.1)
        ((obj _ _ hij _ _ hs').2.trans ho.2)
      obtain rfl : m = m' := by
        have e₁ := (face_len_one p y i j hij r s.castSucc hr).symm.trans hx'.len_one
        have e₂ := (face_len_zero p y i j hij s.castSucc s.succ hs').symm.trans hz'.len_zero
        omega
      have hx'' : Shaped p (F y' i j hij r s.castSucc hr) 2 n m := by
        unfold Shaped
        rw [← app i j hij r s.castSucc hr]
        exact hx'
      exact hR.equivalence.trans (hR.vcomp_left hx' hz' hx) (hR.vcomp_right hx'' hz' hz)
    · have ex := (hR.eq_or hx).resolve_right fun g =>
        ho ⟨(obj _ _ hij _ _ hr).1.symm.trans g.1, (obj _ _ hij _ _ hr).2.symm.trans g.2⟩
      have ez := (hR.eq_or hz).resolve_right fun g =>
        ho ⟨(obj _ _ hij _ _ hs').1.symm.trans g.1, (obj _ _ hij _ _ hs').2.symm.trans g.2⟩
      exact hrefl (congrArg₂ vcomp ex ez)

/-- Elements with related steps keep them related under restriction. -/
theorem StepsRelated.map {K K' : (MultiSimplex 2)ᵒᵖ} (f : K ⟶ K') {y y' : D.obj K}
    (h : StepsRelated p R K y y') : StepsRelated p R K' (D.map f y) (D.map f y') := by
  obtain ⟨K⟩ := K
  obtain ⟨k, l, rfl⟩ : ∃ k l, K = biIndex k l := ⟨(K 0).len, (K 1).len, funext fun i => by
    fin_cases i <;> rfl⟩
  refine ⟨(ConcreteCategory.congr_hom (p.naturality f) y).trans
    ((congrArg (rightModuleCells₂.map f) h.1).trans
    (ConcreteCategory.congr_hom (p.naturality f) y').symm), fun i r => ?_⟩
  have hf := h.face hp hR ((f.unop 0).toOrderHom i.castSucc) ((f.unop 0).toOrderHom i.succ)
    ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ i))
    ((f.unop 1).toOrderHom r.castSucc) ((f.unop 1).toOrderHom r.succ)
    ((f.unop 1).toOrderHom.monotone (Fin.castSucc_le_succ r))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  refine Eq.mp (congrArg (fun g => R (D.map (Quiver.Hom.op g) y) (D.map (Quiver.Hom.op g) y'))
    (funext fun m => ?_)) hf
  fin_cases m <;> exact SimplexCategory.Hom.ext_one_left _ _

omit hp in
/-- Having related steps is an equivalence. -/
theorem equivalence_stepsRelated (K : (MultiSimplex 2)ᵒᵖ) :
    Equivalence (StepsRelated p R K) :=
  ⟨fun _ => ⟨rfl, fun _ _ => hR.equivalence.refl _⟩,
    fun h => ⟨h.1.symm, fun i r => hR.equivalence.symm (h.2 i r)⟩,
    fun h g => ⟨h.1.trans g.1, fun i r => hR.equivalence.trans (h.2 i r) (g.2 i r)⟩⟩

/-- **The classes of elements with related steps.** -/
def quotient : (MultiSimplex 2)ᵒᵖ ⥤ Type where
  obj K := Quot (StepsRelated p R K)
  map f := ↾Quot.map (D.map f) fun _ _ h => h.map hp hR f
  map_id K := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk _) (D.map_id_apply K y)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk _) (D.map_comp_apply f g y)

/-- The class of an element. -/
def quotientMap : D ⟶ quotient hp hR where
  app K := ↾Quot.mk (StepsRelated p R K)
  naturality _ _ _ := rfl

/-- The cell of a class. -/
def quotientπ : quotient hp hR ⟶ rightModuleCells₂ where
  app K := ↾Quot.lift (p.app K) fun _ _ h => h.1
  naturality K K' f := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    exact ConcreteCategory.congr_hom (p.naturality f) y

/-- Classes agree exactly for related steps. -/
theorem quotientMap_eq_iff {K : (MultiSimplex 2)ᵒᵖ} {y y' : D.obj K} :
    (quotientMap hp hR).app K y = (quotientMap hp hR).app K y' ↔ StepsRelated p R K y y' :=
  (equivalence_stepsRelated hR K).quot_mk_eq_iff y y'

/-- Over a step the classes are those of the congruence. -/
theorem quotientMap_step_eq_iff {x x' : D.obj (op (biIndex 1 1))} :
    (quotientMap hp hR).app _ x = (quotientMap hp hR).app _ x' ↔ R x x' := by
  have h : ∀ (i r : Fin 1) (y : D.obj (op (biIndex 1 1))),
      D.map (stepAt (K := biIndex 1 1) i r).op y = y := fun i r y => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [show stepAt (K := biIndex 1 1) (0 : Fin 1) (0 : Fin 1) = 𝟙 _ from funext fun k => by
      fin_cases k <;> exact SimplexCategory.Hom.ext_one_left _ _, op_id]
    exact D.map_id_apply _ y
  rw [quotientMap_eq_iff]
  exact ⟨fun e => Eq.mp (congrArg₂ R (h 0 0 x) (h 0 0 x')) (e.2 (0 : Fin 1) (0 : Fin 1)),
    fun e => ⟨hR.app_eq e, fun i r => Eq.mpr (congrArg₂ R (h i r x) (h i r x')) e⟩⟩

/-- **The classes have the product property.** -/
theorem isProductOverSteps_quotientπ : IsProductOverSteps (quotientπ hp hR) := by
  intro K w x hx
  choose y hy using fun i r => Quot.exists_rep (x i r)
  obtain ⟨Y, ⟨hY, hY'⟩, -⟩ := hp K w y fun i r => by
    rw [← hx i r, ← hy i r]
    rfl
  refine ⟨(quotientMap hp hR).app (op K) Y, ⟨hY, fun i r => ?_⟩, ?_⟩
  · exact (congrArg ((quotientMap hp hR).app _) (hY' i r)).trans (hy i r)
  · rintro Z ⟨hZ, hZ'⟩
    obtain ⟨Z, rfl⟩ := Quot.exists_rep Z
    refine (quotientMap_eq_iff hp hR).2 ⟨hZ.trans hY.symm, fun i r => ?_⟩
    refine (quotientMap_step_eq_iff hp hR).1 ?_
    exact (hZ' i r).trans ((hy i r).symm.trans
      (congrArg ((quotientMap hp hR).app _) (hY' i r).symm))

/-- Over a cell with all objects `1` nothing is identified. -/
theorem eq_of_stepsRelated_monad {K : (MultiSimplex 2)ᵒᵖ} {y y' : D.obj K}
    (h : StepsRelated p R K y y') (ho : ∀ i, (p.app K y).1.obj i = 1) : y = y' := by
  obtain ⟨K⟩ := K
  obtain ⟨k, l, rfl⟩ : ∃ k l, K = biIndex k l := ⟨(K 0).len, (K 1).len, funext fun i => by
    fin_cases i <;> rfl⟩
  refine eq_of_app_eq hp h.1 fun i r => (hR.eq_or (h.2 i r)).resolve_right fun g => ?_
  have := (congrArg (fun v => (gridOf v).obj 1)
    (ConcreteCategory.congr_hom (p.naturality (stepAt (K := biIndex k l) i r).op) y)).symm.trans g.2
  exact absurd ((ho _).symm.trans this) (by decide)

end CellElements

open CellElements

variable {D : (MultiSimplex 2)ᵒᵖ ⥤ Type}

/-- **A section from bijectivity up to a congruence.** With the product property and a congruence
on the elements over module steps, an element over the action step after which whiskering is
bijective up to the congruence gives a section over the monad's cells. -/
theorem exists_section_monadCells₂_of_congruence (p : D ⟶ rightModuleCells₂)
    (hp : IsProductOverSteps p) {R : D.obj (op (biIndex 1 1)) → D.obj (op (biIndex 1 1)) → Prop}
    (hR : IsStepCongruence p R) (a : D.obj (op (biIndex 1 1))) (ha : HasShape (p.app _ a) 2 1 0)
    (hbij : ∀ (n : ℕ) (d : D.obj (op (biIndex 1 1))), HasShape (p.app _ d) 2 n 0 →
      ∃! c : D.obj (op (biIndex 1 1)),
        HasShape (p.app _ c) 1 n 1 ∧ ∃ d', IsWhiskerComp a c d' ∧ R d' d) :
    ∃ s : monadCells₂ ⟶ D, s ≫ p = monadCells₂Incl := by
  let q := quotientMap hp hR
  let π := quotientπ hp hR
  have hq := isProductOverSteps_quotientπ hp hR
  have nat : ∀ {K K'} (f : K ⟶ K') (y : D.obj K),
      q.app K' (D.map f y) = (quotient hp hR).map f (q.app K y) := fun _ _ => rfl
  have push : ∀ {c d}, IsWhiskerComp a c d →
      IsWhiskerComp (q.app _ a) (q.app _ c) (q.app _ d) := by
    rintro c d ⟨x, y, h₁, ⟨z, hz⟩, h₃, h₄, h₅⟩
    refine ⟨q.app _ x, q.app _ y, ?_, ⟨q.app _ z, ?_⟩, ?_, ?_, ?_⟩
    · exact (nat _ x).symm.trans (congrArg _ h₁)
    · exact (nat _ z).symm.trans ((congrArg _ hz).trans (nat _ x))
    · exact (nat _ y).symm.trans ((congrArg _ h₃).trans (nat _ x))
    · exact (nat _ y).symm.trans (congrArg _ h₄)
    · exact (nat _ y).symm.trans (congrArg _ h₅)
  obtain ⟨s, hs⟩ := exists_section_monadCells₂ π hq (q.app _ a) ha (by
    intro n e he
    obtain ⟨d, rfl⟩ := Quot.exists_rep e
    obtain ⟨c, ⟨hc, d', hd', hR'⟩, hu⟩ := hbij n d he
    refine ⟨q.app _ c, ⟨hc, ?_⟩, ?_⟩
    · exact Eq.mp (congrArg (IsWhiskerComp _ _) ((quotientMap_step_eq_iff hp hR).2 hR')) (push hd')
    · rintro c₁ ⟨hc₁, hw⟩
      obtain ⟨c₁, rfl⟩ := Quot.exists_rep c₁
      have hd₁ := (isWhiskerComp_iff hp (a := a) (c := c₁) ha hc₁).2 rfl
      refine congrArg (q.app _) (hu c₁ ⟨hc₁, _, hd₁, (quotientMap_step_eq_iff hp hR).1 ?_⟩)
      exact ((isWhiskerComp_iff hq (p := π) (a := q.app _ a) (c := q.app _ c₁) ha hc₁).1
        (push hd₁)).trans ((isWhiskerComp_iff hq (p := π) (a := q.app _ a) (c := q.app _ c₁)
          ha hc₁).1 hw).symm)
  choose t ht using fun K w => Quot.exists_rep (s.app K w)
  have hobj : ∀ K w, p.app K (t K w) = monadCells₂Incl.app K w := fun K w =>
    (congrArg (π.app K) (ht K w)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hs K) w)
  refine ⟨{ app := fun K => ↾t K, naturality := fun K K' f => ?_ },
    NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ (hobj K))⟩
  refine ConcreteCategory.hom_ext _ _ fun w => ?_
  refine eq_of_stepsRelated_monad hp hR ((quotientMap_eq_iff hp hR).1 ?_) fun i => ?_
  · exact (ht K' _).trans ((ConcreteCategory.congr_hom (s.naturality f) w).trans
      ((congrArg _ (ht K w)).symm.trans (nat f _).symm))
  · refine (congrArg (fun v => v.1.obj i) (hobj K' (monadCells₂.map f w))).trans ?_
    exact (monadCells₂.map f w).2 i

end HigherFusion
