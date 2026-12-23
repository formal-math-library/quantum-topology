import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CocycleTarget
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.CategoryTheory.EqToHom

/-!
# Loops of a Picard groupoid given on Segal's category

A special functor from Segal's category to groupoids whose components at `⟨1⟩` are the integers,
additively, is a Picard groupoid.  Its automorphisms at the unit form an abelian group, and a
loop at any object is moved there by adding an object of opposite degree.  The translation is
independent of the choices and takes the fold of a pair of loops to the sum.

## Main definitions

* `CobordismGeneral.GradedPicard`: the data.
* `CobordismGeneral.GradedPicard.Loops`: the automorphisms of the unit, written additively.
* `CobordismGeneral.GradedPicard.translate`: the translation of loops to the unit.

## Main results

* `CobordismGeneral.GradedPicard.translate_fold`: translation is additive under the fold.
-/

open CategoryTheory HigherCat

namespace CobordismGeneral

/-- A special functor from Segal's category to groupoids with a degree that identifies the
components at `⟨1⟩` with the integers and is additive. -/
structure GradedPicard where
  /-- The functor. -/
  toFunctor : SegalGamma ⥤ Grpd.{0, 0}
  /-- The degree of an object. -/
  deg : toFunctor.obj (1 : ℕ) → ℤ
  /-- The Segal functors are equivalences. -/
  isEquivalence_segal : ∀ m : ℕ, (Functor.pi' fun β : Fin m =>
    (toFunctor.map (SegalGamma.segalMorphism m β) :
      toFunctor.obj m ⥤ toFunctor.obj (1 : ℕ))).IsEquivalence
  /-- Two objects are joined exactly when their degrees agree. -/
  deg_eq_iff : ∀ x y, Nonempty (x ⟶ y) ↔ deg x = deg y
  /-- Every integer is a degree. -/
  deg_surjective : Function.Surjective deg
  /-- The degree of a fold is the sum of the degrees. -/
  deg_fold : ∀ z : toFunctor.obj (2 : ℕ),
    deg ((toFunctor.map SegalGamma.fold).obj z) =
      deg ((toFunctor.map (SegalGamma.segalMorphism 2 0)).obj z) +
        deg ((toFunctor.map (SegalGamma.segalMorphism 2 1)).obj z)

namespace GradedPicard

open GammaHom

variable (P : GradedPicard) {m k l : ℕ}

/-- The groupoid over `⟨m⟩`. -/
abbrev Carrier (m : ℕ) : Type := P.toFunctor.obj m

/-- The functor of a map of Segal's category. -/
abbrev push (f : GammaHom m k) : P.Carrier m ⥤ P.Carrier k := P.toFunctor.map f

/-- The entry of a given index. -/
abbrev entry (β : Fin m) : P.Carrier m ⥤ P.Carrier 1 := P.push (SegalGamma.segalMorphism m β)

/-- Composites act as composites on objects. -/
theorem push_obj_push (f : GammaHom m k) (g : GammaHom k l) {c : GammaHom m l} (h : f ≫ g = c)
    (u : P.Carrier m) : (P.push g).obj ((P.push f).obj u) = (P.push c).obj u := by
  subst h
  exact (congrArg (fun F : P.Carrier m ⥤ P.Carrier l => F.obj u)
    (P.toFunctor.map_comp f g)).symm

/-- Composites act as composites on morphisms. -/
theorem push_map_push (f : GammaHom m k) (g : GammaHom k l) {c : GammaHom m l} (h : f ≫ g = c)
    {u v : P.Carrier m} (e : u ⟶ v) :
    (P.push g).map ((P.push f).map e) = eqToHom (P.push_obj_push f g h u) ≫ (P.push c).map e ≫
      eqToHom (P.push_obj_push f g h v).symm := by
  subst h
  exact Functor.congr_hom (P.toFunctor.map_comp f g).symm e

/-- The identity keeps objects. -/
theorem push_obj_id (u : P.Carrier m) : (P.push (𝟙 _)).obj u = u :=
  congrArg (fun F : P.Carrier m ⥤ P.Carrier m => F.obj u) (P.toFunctor.map_id m)

/-- The identity keeps morphisms. -/
theorem push_map_id {u v : P.Carrier m} (e : u ⟶ v) :
    (P.push (𝟙 _)).map e = eqToHom (P.push_obj_id u) ≫ e ≫ eqToHom (P.push_obj_id v).symm :=
  Functor.congr_hom (P.toFunctor.map_id m) e

/-- Morphisms with the same entries are equal. -/
theorem hom_ext {u v : P.Carrier m} {e e' : u ⟶ v}
    (h : ∀ β, (P.entry β).map e = (P.entry β).map e') : e = e' := by
  have := P.isEquivalence_segal m
  exact (Functor.pi' fun β => P.entry β).map_injective (funext h)

/-- A morphism with prescribed entries. -/
theorem exists_hom {u v : P.Carrier m} (g : ∀ β, (P.entry β).obj u ⟶ (P.entry β).obj v) :
    ∃ e : u ⟶ v, ∀ β, (P.entry β).map e = g β := by
  have := P.isEquivalence_segal m
  obtain ⟨e, he⟩ := (Functor.pi' fun β => P.entry β).map_surjective
    (X := u) (Y := v) g
  exact ⟨e, fun β => congrFun he β⟩

/-- An object with entries of prescribed degrees. -/
theorem exists_deg_eq (a : Fin m → ℤ) :
    ∃ z : P.Carrier m, ∀ β, P.deg ((P.entry β).obj z) = a β := by
  have := P.isEquivalence_segal m
  choose x hx using P.deg_surjective
  let F : P.Carrier m ⥤ (Fin m → P.Carrier 1) := Functor.pi' fun β => P.entry β
  exact ⟨F.objPreimage fun β => x (a β), fun β => ((P.deg_eq_iff _ _).1
    ⟨(F.objObjPreimageIso fun β => x (a β)).hom β⟩).trans (hx (a β))⟩

/-- Objects with the same degrees are joined. -/
theorem nonempty_hom {u v : P.Carrier m}
    (h : ∀ β, P.deg ((P.entry β).obj u) = P.deg ((P.entry β).obj v)) : Nonempty (u ⟶ v) :=
  ⟨(P.exists_hom fun β => ((P.deg_eq_iff _ _).2 (h β)).some).choose⟩

/-- Morphisms over `⟨2⟩` with the same two entries are equal. -/
theorem hom_ext_two {u v : P.Carrier 2} {e e' : u ⟶ v}
    (h0 : (P.entry 0).map e = (P.entry 0).map e') (h1 : (P.entry 1).map e = (P.entry 1).map e') :
    e = e' :=
  P.hom_ext (Fin.cases h0 (Fin.cases h1 fun i => i.elim0))

/-- A morphism over `⟨2⟩` with two prescribed entries. -/
theorem exists_hom_two {u v : P.Carrier 2} (g₀ : (P.entry 0).obj u ⟶ (P.entry 0).obj v)
    (g₁ : (P.entry 1).obj u ⟶ (P.entry 1).obj v) :
    ∃ e : u ⟶ v, (P.entry 0).map e = g₀ ∧ (P.entry 1).map e = g₁ := by
  obtain ⟨e, he⟩ := P.exists_hom (u := u) (v := v)
    (Fin.cases g₀ (Fin.cases g₁ fun i => i.elim0))
  exact ⟨e, he 0, he 1⟩

/-- An object over `⟨2⟩` with two prescribed degrees. -/
theorem exists_deg_eq_two (a b : ℤ) :
    ∃ z : P.Carrier 2, P.deg ((P.entry 0).obj z) = a ∧ P.deg ((P.entry 1).obj z) = b := by
  obtain ⟨z, hz⟩ := P.exists_deg_eq (m := 2) ![a, b]
  exact ⟨z, hz 0, hz 1⟩

/-- A loop pushed through `⟨0⟩` is trivial. -/
theorem push_map_eq_id {f : GammaHom m 0} {g : GammaHom 0 k} {c : GammaHom m k} (h : f ≫ g = c)
    {u : P.Carrier m} (e : u ⟶ u) : (P.push c).map e = 𝟙 _ := by
  have h' := P.push_map_push f g h e
  rw [P.hom_ext (e := (P.push f).map e) (e' := 𝟙 _) (fun β => Fin.elim0 β)] at h'
  simpa [eqToHom_comp_iff, comp_eqToHom_iff] using h'.symm

/-- The unit over `⟨0⟩`. -/
noncomputable def zeroObj : P.Carrier 0 := (P.exists_deg_eq (m := 0) fun β => β.elim0).choose

/-- The unit. -/
noncomputable def unit : P.Carrier 1 := (P.push SegalGamma.fromZero).obj P.zeroObj

/-- The pair of units. -/
noncomputable def unitPair : P.Carrier 2 := (P.push (SegalGamma.ofFun ![])).obj P.zeroObj

/-- A map to `⟨1⟩` takes the pair of units to the unit. -/
theorem push_unitPair (g : GammaHom 2 1) : (P.push g).obj P.unitPair = P.unit :=
  P.push_obj_push _ _ (ext_succ fun i => i.elim0) _

/-- Either inclusion takes the unit to the pair of units. -/
theorem push_unit (f : GammaHom 1 2) : (P.push f).obj P.unit = P.unitPair :=
  P.push_obj_push _ _ (ext_succ fun i => i.elim0) _

/-- The unit has degree zero. -/
theorem deg_unit : P.deg P.unit = 0 := by
  have h := P.deg_fold P.unitPair
  rw [show (P.toFunctor.map SegalGamma.fold).obj P.unitPair = P.unit from P.push_unitPair _,
    show (P.toFunctor.map (SegalGamma.segalMorphism 2 0)).obj P.unitPair = P.unit from
      P.push_unitPair _,
    show (P.toFunctor.map (SegalGamma.segalMorphism 2 1)).obj P.unitPair = P.unit from
      P.push_unitPair _] at h
  omega

/-- A loop at the unit put into a given one of two entries. -/
noncomputable def insertLoop (f : GammaHom 1 2) (l : P.unit ⟶ P.unit) :
    P.unitPair ⟶ P.unitPair :=
  eqToHom (P.push_unit f).symm ≫ (P.push f).map l ≫ eqToHom (P.push_unit f)

/-- An inserted loop seen through a map that keeps its entry. -/
theorem push_map_insertLoop_of_id {f : GammaHom 1 2} {g : GammaHom 2 1} (h : f ≫ g = 𝟙 _)
    (l : P.unit ⟶ P.unit) :
    (P.push g).map (P.insertLoop f l) =
      eqToHom (P.push_unitPair g) ≫ l ≫ eqToHom (P.push_unitPair g).symm := by
  simp [insertLoop, Functor.map_comp, eqToHom_map, P.push_map_push f g h, P.push_map_id]

/-- An inserted loop seen through a map that forgets its entry. -/
theorem push_map_insertLoop_of_collapse {f : GammaHom 1 2} {g : GammaHom 2 1}
    (h : (SegalGamma.ofFun ![0] : GammaHom 1 0) ≫ SegalGamma.fromZero = f ≫ g)
    (l : P.unit ⟶ P.unit) : (P.push g).map (P.insertLoop f l) = 𝟙 _ := by
  simp [insertLoop, Functor.map_comp, eqToHom_map, P.push_map_push f g rfl,
    P.push_map_eq_id h l]

/-- The automorphisms of the unit commute. -/
theorem unit_comp_comm (l l' : P.unit ⟶ P.unit) : l ≫ l' = l' ≫ l := by
  have h : P.insertLoop (SegalGamma.ofFun ![1]) l ≫ P.insertLoop (SegalGamma.ofFun ![2]) l' =
      P.insertLoop (SegalGamma.ofFun ![2]) l' ≫ P.insertLoop (SegalGamma.ofFun ![1]) l := by
    refine P.hom_ext fun β => ?_
    fin_cases β
    · simp [P.push_map_insertLoop_of_collapse (f := SegalGamma.ofFun ![2])
        (g := SegalGamma.segalMorphism 2 0) (SegalGamma.hom_ext (by decide))]
    · simp [P.push_map_insertLoop_of_collapse (f := SegalGamma.ofFun ![1])
        (g := SegalGamma.segalMorphism 2 1) (SegalGamma.hom_ext (by decide))]
  have h' := congrArg (P.push SegalGamma.fold).map h
  simp [eqToHom_comp_iff,
    P.push_map_insertLoop_of_id (f := SegalGamma.ofFun ![1]) (g := SegalGamma.fold)
      (SegalGamma.hom_ext (by decide)),
    P.push_map_insertLoop_of_id (f := SegalGamma.ofFun ![2]) (g := SegalGamma.fold)
      (SegalGamma.hom_ext (by decide))] at h'
  simpa only [← Category.assoc, cancel_mono] using h'

/-- The loops at the unit. -/
def Loops : Type := P.unit ⟶ P.unit

/-- The loops at the unit form an abelian group under composition. -/
noncomputable instance : AddCommGroup P.Loops :=
  letI : Add P.Loops := ⟨fun a b => ((a : P.unit ⟶ P.unit) ≫ (b : P.unit ⟶ P.unit) :)⟩
  letI : Zero P.Loops := ⟨(𝟙 P.unit : P.unit ⟶ P.unit)⟩
  letI : Neg P.Loops := ⟨fun a => (Groupoid.inv (a : P.unit ⟶ P.unit) :)⟩
  { AddGroup.ofLeftAxioms (G := P.Loops) (fun _ _ _ => Category.assoc _ _ _)
      (fun _ => Category.id_comp _) (fun _ => Groupoid.inv_comp _) with
    add_comm := fun a b => P.unit_comp_comm a b }

/-- A loop carried to the unit along any morphism is the same. -/
theorem conj_congr {u : P.Carrier 1} (b b' : u ⟶ P.unit) (l : u ⟶ u) :
    Groupoid.inv b ≫ l ≫ b = Groupoid.inv b' ≫ l ≫ b' := by
  have h := P.unit_comp_comm (Groupoid.inv b ≫ b') (Groupoid.inv b' ≫ l ≫ b')
  have h' := congrArg (fun v => v ≫ Groupoid.inv b' ≫ b) h
  simpa using h'

/-- The loop `ℓ` at the unit is the translate of the loop `e` at `x`. -/
def IsTranslate (x : P.Carrier 1) (e : x ⟶ x) (ℓ : P.Loops) : Prop :=
  ∀ (z : P.Carrier 2) (a : x ⟶ (P.entry 0).obj z)
    (b : (P.push SegalGamma.fold).obj z ⟶ P.unit) (f : z ⟶ z),
    (P.entry 0).map f = Groupoid.inv a ≫ e ≫ a → (P.entry 1).map f = 𝟙 _ →
      ℓ = Groupoid.inv b ≫ (P.push SegalGamma.fold).map f ≫ b

/-- Every loop has a translate. -/
theorem exists_isTranslate (x : P.Carrier 1) (e : x ⟶ x) : ∃ ℓ, P.IsTranslate x e ℓ := by
  obtain ⟨z₁, h0, h1⟩ := P.exists_deg_eq_two (P.deg x) (-P.deg x)
  obtain ⟨a₁⟩ := (P.deg_eq_iff _ _).2 h0.symm
  obtain ⟨b₁⟩ : Nonempty ((P.push SegalGamma.fold).obj z₁ ⟶ P.unit) :=
    (P.deg_eq_iff _ _).2 (by
      refine (P.deg_fold z₁).trans ?_
      rw [h0, h1, P.deg_unit, add_neg_cancel])
  obtain ⟨f₁, hf₁, hf₁'⟩ := P.exists_hom_two (u := z₁) (v := z₁)
    (Groupoid.inv a₁ ≫ e ≫ a₁) (𝟙 _)
  refine ⟨Groupoid.inv b₁ ≫ (P.push SegalGamma.fold).map f₁ ≫ b₁, fun z a b f hf0 hf1 => ?_⟩
  have hd0 : P.deg ((P.entry 0).obj z) = P.deg x := ((P.deg_eq_iff _ _).1 ⟨a⟩).symm
  have hd : P.deg ((P.entry 1).obj z₁) = P.deg ((P.entry 1).obj z) := by
    have hb := ((P.deg_eq_iff _ _).1 ⟨b⟩)
    rw [show P.deg ((P.push SegalGamma.fold).obj z) = _ from P.deg_fold z, P.deg_unit] at hb
    rw [h1]
    change P.deg ((P.entry 0).obj z) + P.deg ((P.entry 1).obj z) = 0 at hb
    omega
  obtain ⟨w, hw, -⟩ := P.exists_hom_two (u := z₁) (v := z) (Groupoid.inv a₁ ≫ a)
    ((P.deg_eq_iff _ _).2 hd).some
  have hfw : f₁ ≫ w = w ≫ f := P.hom_ext_two (by simp [hw, hf₁, hf0]) (by simp [hf₁', hf1])
  have key : (P.push SegalGamma.fold).map f₁ =
      (P.push SegalGamma.fold).map w ≫ (P.push SegalGamma.fold).map f ≫
        Groupoid.inv ((P.push SegalGamma.fold).map w) := by
    rw [← Category.assoc, ← Functor.map_comp, ← hfw, Functor.map_comp, Category.assoc,
      Groupoid.comp_inv, Category.comp_id]
  rw [key, P.conj_congr b₁ ((P.push SegalGamma.fold).map w ≫ b)]
  simp
  rfl

/-- The translation of a loop to the unit. -/
noncomputable def translate (x : P.Carrier 1) (e : x ⟶ x) : P.Loops :=
  (P.exists_isTranslate x e).choose

/-- The translate may be computed at any pair of objects of opposite degrees. -/
theorem translate_eq {x : P.Carrier 1} {e : x ⟶ x} (z : P.Carrier 2)
    (a : x ⟶ (P.entry 0).obj z) (b : (P.push SegalGamma.fold).obj z ⟶ P.unit) (f : z ⟶ z)
    (h0 : (P.entry 0).map f = Groupoid.inv a ≫ e ≫ a) (h1 : (P.entry 1).map f = 𝟙 _) :
    P.translate x e = Groupoid.inv b ≫ (P.push SegalGamma.fold).map f ≫ b :=
  (P.exists_isTranslate x e).choose_spec z a b f h0 h1

/-- A configuration to compute a translate. -/
theorem exists_frame (x : P.Carrier 1) :
    ∃ z : P.Carrier 2, Nonempty (x ⟶ (P.entry 0).obj z) ∧
      Nonempty ((P.push SegalGamma.fold).obj z ⟶ P.unit) := by
  obtain ⟨z, h0, h1⟩ := P.exists_deg_eq_two (P.deg x) (-P.deg x)
  obtain ⟨a⟩ := (P.deg_eq_iff x ((P.entry 0).obj z)).2 h0.symm
  obtain ⟨b⟩ := (P.deg_eq_iff ((P.push SegalGamma.fold).obj z) P.unit).2 (by
    refine (P.deg_fold z).trans ?_
    rw [P.deg_unit]
    change P.deg ((P.entry 0).obj z) + P.deg ((P.entry 1).obj z) = 0
    omega)
  exact ⟨z, ⟨a⟩, ⟨b⟩⟩

/-- Translation takes composites to sums. -/
theorem translate_comp {x : P.Carrier 1} (e e' : x ⟶ x) :
    P.translate x (e ≫ e') = P.translate x e + P.translate x e' := by
  obtain ⟨z, ⟨a⟩, ⟨b⟩⟩ := P.exists_frame x
  obtain ⟨f, h0, h1⟩ := P.exists_hom_two (u := z) (v := z) (Groupoid.inv a ≫ e ≫ a) (𝟙 _)
  obtain ⟨f', h0', h1'⟩ := P.exists_hom_two (u := z) (v := z) (Groupoid.inv a ≫ e' ≫ a) (𝟙 _)
  rw [P.translate_eq z a b f h0 h1, P.translate_eq z a b f' h0' h1',
    P.translate_eq (e := e ≫ e') z a b (f ≫ f') (by simp [h0, h0']) (by simp [h1, h1'])]
  show _ = (Groupoid.inv b ≫ (P.push SegalGamma.fold).map f ≫ b) ≫
    (Groupoid.inv b ≫ (P.push SegalGamma.fold).map f' ≫ b)
  simp

/-- Translation does not see conjugation. -/
theorem translate_conj {x y : P.Carrier 1} (t : x ⟶ y) (e : x ⟶ x) :
    P.translate y (Groupoid.inv t ≫ e ≫ t) = P.translate x e := by
  obtain ⟨z, ⟨a⟩, ⟨b⟩⟩ := P.exists_frame y
  obtain ⟨f, h0, h1⟩ := P.exists_hom_two (u := z) (v := z)
    (Groupoid.inv a ≫ (Groupoid.inv t ≫ e ≫ t) ≫ a) (𝟙 _)
  rw [P.translate_eq z a b f h0 h1,
    P.translate_eq (e := e) z (t ≫ a) b f (h0.trans (by simp)) h1]

/-- Translation does not see a transport along an equality. -/
theorem translate_eqToHom_conj {x y : P.Carrier 1} (h : y = x) (e : x ⟶ x) :
    P.translate y (eqToHom h ≫ e ≫ eqToHom h.symm) = P.translate x e := by
  subst h
  simp

/-- A loop at the unit is its own translate. -/
theorem translate_unit (e : P.unit ⟶ P.unit) : P.translate P.unit e = e := by
  have hf : (SegalGamma.ofFun ![1] : GammaHom 1 2) ≫ SegalGamma.fold = 𝟙 _ :=
    SegalGamma.hom_ext (by decide)
  rw [P.translate_eq P.unitPair (eqToHom (P.push_unitPair _).symm)
    (eqToHom (P.push_unitPair _)) (P.insertLoop (SegalGamma.ofFun ![1]) e)]
  · simp [P.push_map_insertLoop_of_id hf]
    rfl
  · rw [show (P.entry 0).map (P.insertLoop (SegalGamma.ofFun ![1]) e) = _ from
      P.push_map_insertLoop_of_id (SegalGamma.hom_ext (by decide)) e]
    simp
  · exact P.push_map_insertLoop_of_collapse (SegalGamma.hom_ext (by decide)) e

/-- The union of three entries of degrees with sum zero is joined to the unit. -/
theorem nonempty_hom_unit_of_sum (w : P.Carrier 3)
    (h : P.deg ((P.entry 0).obj w) + P.deg ((P.entry 1).obj w) + P.deg ((P.entry 2).obj w) = 0) :
    Nonempty ((P.push (SegalGamma.ofFun ![1, 1, 1])).obj w ⟶ P.unit) := by
  have hcl : (joinLeft : GammaHom 3 2) ≫ SegalGamma.fold = SegalGamma.ofFun ![1, 1, 1] :=
    SegalGamma.hom_ext (by decide)
  have hl0 : (joinLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      keepLeft ≫ SegalGamma.fold := SegalGamma.hom_ext (by decide)
  have hl1 : (joinLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 3 2 := SegalGamma.hom_ext (by decide)
  have hk0 : (keepLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 3 0 := SegalGamma.hom_ext (by decide)
  have hk1 : (keepLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 3 1 := SegalGamma.hom_ext (by decide)
  refine (P.deg_eq_iff _ _).2 ?_
  rw [P.deg_unit, ← P.push_obj_push _ _ hcl, show P.deg ((P.push SegalGamma.fold).obj _) = _ from
    P.deg_fold _]
  show P.deg ((P.push _).obj _) + P.deg ((P.push _).obj _) = _
  rw [P.push_obj_push _ _ hl1, P.push_obj_push _ _ hl0, ← P.push_obj_push _ _ rfl,
    show P.deg ((P.push SegalGamma.fold).obj _) = _ from P.deg_fold _]
  show P.deg ((P.push _).obj _) + P.deg ((P.push _).obj _) + P.deg ((P.entry 2).obj w) = _
  rw [P.push_obj_push _ _ hk0, P.push_obj_push _ _ hk1]
  exact h

/-- The translate of the fold of a loop that is trivial in the second entry. -/
theorem translate_fold_fst {z : P.Carrier 2} (f : z ⟶ z) (h : (P.entry 1).map f = 𝟙 _) :
    P.translate _ ((P.push SegalGamma.fold).map f) = P.translate _ ((P.entry 0).map f) := by
  set a := P.deg ((P.entry 0).obj z)
  set b := P.deg ((P.entry 1).obj z)
  obtain ⟨w, hw⟩ := P.exists_deg_eq ![a, b, -(a + b)]
  have hl0 : (keepLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 3 0 := SegalGamma.hom_ext (by decide)
  have hl1 : (keepLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 3 1 := SegalGamma.hom_ext (by decide)
  have hw0 : P.deg ((P.entry 0).obj w) = a := hw 0
  have hw1 : P.deg ((P.entry 1).obj w) = b := hw 1
  have hw2 : P.deg ((P.entry 2).obj w) = -(a + b) := hw 2
  have hk0 : P.deg ((P.entry 0).obj ((P.push keepLeft).obj w)) = a := by
    rw [P.push_obj_push _ _ hl0]; exact hw0
  have hk1 : P.deg ((P.entry 1).obj ((P.push keepLeft).obj w)) = b := by
    rw [P.push_obj_push _ _ hl1]; exact hw1
  obtain ⟨t⟩ := P.nonempty_hom (u := (P.push keepLeft).obj w) (v := z)
    (Fin.cases hk0 fun β => by obtain rfl := Fin.fin_one_eq_zero β; exact hk1)
  obtain ⟨e, he⟩ := P.exists_hom (u := w) (v := w)
    (Fin.cases (eqToHom (P.push_obj_push _ _ hl0 w).symm ≫ (P.entry 0).map t ≫
      (P.entry 0).map f ≫ Groupoid.inv ((P.entry 0).map t) ≫
        eqToHom (P.push_obj_push _ _ hl0 w)) fun _ => 𝟙 _)
  have he0 := he 0
  have he1 : (P.entry 1).map e = 𝟙 _ := he 1
  have he2 : (P.entry 2).map e = 𝟙 _ := he 2
  have hle : (P.push keepLeft).map e = t ≫ f ≫ Groupoid.inv t := by
    refine P.hom_ext_two ?_ ?_
    · change (P.push _).map _ = (P.push _).map _
      rw [P.push_map_push _ _ hl0]
      simp [show (P.push (SegalGamma.segalMorphism 3 0)).map e = _ from he0]
    · change (P.push _).map _ = (P.push _).map _
      rw [P.push_map_push _ _ hl1]
      simp [he1, h]
  have hL : P.translate _ ((P.push SegalGamma.fold).map f) =
      P.translate _ ((P.push SegalGamma.fold).map ((P.push keepLeft).map e)) := by
    rw [hle, ← P.translate_conj (Groupoid.inv ((P.push SegalGamma.fold).map t))]
    simp
  have hF : P.translate _ ((P.entry 0).map f) = P.translate _ ((P.entry 0).map e) := by
    rw [show (P.entry 0).map e = _ from he0,
      ← P.translate_conj (Groupoid.inv ((P.entry 0).map t) ≫
        eqToHom (P.push_obj_push _ _ hl0 w))]
    simp
  let c : GammaHom 3 1 := SegalGamma.ofFun ![1, 1, 1]
  have hcl : (joinLeft : GammaHom 3 2) ≫ SegalGamma.fold = c := SegalGamma.hom_ext (by decide)
  have hcr : (joinRight : GammaHom 3 2) ≫ SegalGamma.fold = c := SegalGamma.hom_ext (by decide)
  have hjl0 : (joinLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      keepLeft ≫ SegalGamma.fold := SegalGamma.hom_ext (by decide)
  have hjl1 : (joinLeft : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 3 2 := SegalGamma.hom_ext (by decide)
  have hjr0 : (joinRight : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 3 0 := SegalGamma.hom_ext (by decide)
  have hjr1 : (joinRight : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      keepRight ≫ SegalGamma.fold := SegalGamma.hom_ext (by decide)
  have hr0 : (keepRight : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 3 1 := SegalGamma.hom_ext (by decide)
  have hr1 : (keepRight : GammaHom 3 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 3 2 := SegalGamma.hom_ext (by decide)
  have hre : (P.push keepRight).map e = 𝟙 _ := by
    refine P.hom_ext_two ?_ ?_
    · change (P.push _).map _ = (P.push _).map _
      rw [P.push_map_push _ _ hr0]
      simp [he1]
    · change (P.push _).map _ = (P.push _).map _
      rw [P.push_map_push _ _ hr1]
      simp [he2]
  obtain ⟨bc⟩ := P.nonempty_hom_unit_of_sum w (by rw [hw0, hw1, hw2]; omega)
  rw [hL, hF, P.translate_eq ((P.push joinLeft).obj w)
      (eqToHom ((P.push_obj_push _ _ rfl w).trans (P.push_obj_push _ _ hjl0 w).symm))
      (eqToHom (P.push_obj_push _ _ hcl w) ≫ bc) ((P.push joinLeft).map e),
    P.translate_eq ((P.push joinRight).obj w) (eqToHom (P.push_obj_push _ _ hjr0 w).symm)
      (eqToHom (P.push_obj_push _ _ hcr w) ≫ bc) ((P.push joinRight).map e)]
  · simp [P.push_map_push _ _ hcl, P.push_map_push _ _ hcr]
    rfl
  · simp [P.push_map_push _ _ hjr0]
  · rw [show (P.entry 1).map ((P.push joinRight).map e) = _ from P.push_map_push _ _ hjr1 e]
    have h' := P.push_map_push keepRight SegalGamma.fold rfl e
    rw [hre] at h'
    rw [CategoryTheory.Functor.map_id] at h'
    simp [eqToHom_comp_iff, comp_eqToHom_iff] at h' ⊢
    simpa [eqToHom_comp_iff, comp_eqToHom_iff] using h'.symm
  · simp [P.push_map_push _ _ hjl0, P.push_map_push _ _ (rfl : keepLeft ≫ SegalGamma.fold = _)]
  · simp [P.push_map_push _ _ hjl1, he2]

/-- Translation takes the fold of a pair of loops to the sum. -/
theorem translate_fold {z : P.Carrier 2} (f : z ⟶ z) :
    P.translate _ ((P.push SegalGamma.fold).map f) =
      P.translate _ ((P.entry 0).map f) + P.translate _ ((P.entry 1).map f) := by
  obtain ⟨f₁, h00, h01⟩ := P.exists_hom_two (u := z) (v := z) ((P.entry 0).map f) (𝟙 _)
  obtain ⟨f₂, h10, h11⟩ := P.exists_hom_two (u := z) (v := z) (𝟙 _) ((P.entry 1).map f)
  have hsplit : f = f₁ ≫ f₂ := P.hom_ext_two (by simp [h00, h10]) (by simp [h01, h11])
  have hs : (exchange : GammaHom 2 2) ≫ SegalGamma.fold = SegalGamma.fold :=
    SegalGamma.hom_ext (by decide)
  have hs0 : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 2 1 := SegalGamma.hom_ext (by decide)
  have hs1 : (exchange : GammaHom 2 2) ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 2 0 := SegalGamma.hom_ext (by decide)
  have h₂ := P.translate_fold_fst ((P.push exchange).map f₂) (by
    simp [P.push_map_push _ _ hs1, h10])
  rw [P.push_map_push _ _ hs, P.translate_eqToHom_conj, P.push_map_push _ _ hs0,
    P.translate_eqToHom_conj] at h₂
  rw [hsplit, Functor.map_comp, Functor.map_comp, Functor.map_comp, P.translate_comp,
    P.translate_comp, P.translate_comp, P.translate_fold_fst f₁ h01, h₂]
  have hid : ∀ x : P.Carrier 1, P.translate x (𝟙 x) = 0 := fun x => by
    simpa using P.translate_comp (𝟙 x) (𝟙 x)
  rw [h10, h01, hid, hid, add_zero, zero_add]

end GradedPicard

end CobordismGeneral
