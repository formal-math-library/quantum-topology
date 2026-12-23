import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.CategoryTheory.StableSystem
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Functors out of the colimit of a sequence of categories

Functors `H n` on the categories `C n` to `k`-modules, with natural maps
`τ n : H n ⟶ F n ⋙ H (n + 1)`, give a functor on stable systems: it sends a system `A` to the
colimit of the modules `H n (A n)` along the maps induced by `τ n` and the transition isomorphisms,
realised as germs of eventually compatible sequences of elements. Gradings and natural maps that
commute with the `τ n` descend with it.

## Main definitions

* `CategoryTheory.StableSystemCat.descend`: the functor.
* `CategoryTheory.StableSystemCat.descendGrading`: the grading it inherits.
* `CategoryTheory.StableSystemCat.descendMap`: the natural map it inherits.
-/

noncomputable section

universe t w v u

namespace CategoryTheory.StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

section Object

variable (A : StableSystem F)

/-- The transition map `H n (A n) → H (n + 1) (A (n + 1))` from the start of the system on. -/
def transition (n : ℕ) (h : A.start ≤ n) :
    (H n).obj (A.obj n) ⟶ (H (n + 1)).obj (A.obj (n + 1)) :=
  (τ n).app (A.obj n) ≫ (H (n + 1)).map (A.iso n h).hom

/-- The sequences of elements compatible with the transition maps from some index on. -/
def compatibleSequences : Submodule k (∀ n, (H n).obj (A.obj n)) where
  carrier := {x | ∃ m, ∀ n, m ≤ n → ∀ h, (transition H τ A n h).hom (x n) = x (n + 1)}
  zero_mem' := ⟨0, fun n _ h => map_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨m', hy⟩
    refine ⟨max m m', fun n hn h => ?_⟩
    simp only [Pi.add_apply, map_add, hx n ((le_max_left _ _).trans hn) h,
      hy n ((le_max_right _ _).trans hn) h]
  smul_mem' := by
    rintro c x ⟨m, hx⟩
    exact ⟨m, fun n hn h => by simp only [Pi.smul_apply, map_smul, hx n hn h]⟩

/-- The compatible sequences lying in given submodules from some index on. -/
def eventuallyIn (S : ∀ n, Submodule k ((H n).obj (A.obj n))) :
    Submodule k (compatibleSequences H τ A) where
  carrier := {x | ∃ m, ∀ n, m ≤ n → x.1 n ∈ S n}
  zero_mem' := ⟨0, fun n _ => zero_mem _⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨m', hy⟩
    exact ⟨max m m', fun n hn => add_mem (hx n ((le_max_left _ _).trans hn))
      (hy n ((le_max_right _ _).trans hn))⟩
  smul_mem' := by
    rintro c x ⟨m, hx⟩
    exact ⟨m, fun n hn => Submodule.smul_mem _ c (hx n hn)⟩

/-- The sequences that vanish from some index on. -/
def eventuallyNull : Submodule k (compatibleSequences H τ A) :=
  eventuallyIn H τ A fun _ => ⊥

/-- The germs of compatible sequences of elements. -/
abbrev Germ : Type t :=
  compatibleSequences H τ A ⧸ eventuallyNull H τ A

/-- The germs which have representatives in given submodules from some index on. -/
def germsIn (S : ∀ n, Submodule k ((H n).obj (A.obj n))) :
    Submodule k (Germ H τ A) :=
  (eventuallyIn H τ A S).map (eventuallyNull H τ A).mkQ

variable {H τ A}

theorem germ_eq_zero_iff {x : compatibleSequences H τ A} :
    (Submodule.Quotient.mk x : Germ H τ A) = 0 ↔ ∃ m, ∀ n, m ≤ n → x.1 n = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem germ_eq_iff {x y : compatibleSequences H τ A} :
    (Submodule.Quotient.mk x : Germ H τ A) = Submodule.Quotient.mk y ↔
      ∃ m, ∀ n, m ≤ n → x.1 n = y.1 n := by
  rw [Submodule.Quotient.eq]
  refine exists_congr fun m => forall₂_congr fun n _ => ?_
  change x.1 n - y.1 n = 0 ↔ _
  exact sub_eq_zero

theorem mk_mem_germsIn_iff {S : ∀ n, Submodule k ((H n).obj (A.obj n))}
    {x : compatibleSequences H τ A} :
    (Submodule.Quotient.mk x : Germ H τ A) ∈ germsIn H τ A S ↔ ∃ m, ∀ n, m ≤ n → x.1 n ∈ S n := by
  refine ⟨fun hx => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  obtain ⟨y, ⟨m, hy⟩, hxy⟩ := hx
  obtain ⟨m', hm'⟩ := germ_eq_iff.1 hxy
  exact ⟨max m m', fun n hn =>
    hm' n ((le_max_right _ _).trans hn) ▸ hy n ((le_max_left _ _).trans hn)⟩

variable (H τ A)

/-- The element `x` of level `m` carried along the transition maps. -/
def spread (m : ℕ) (x : (H m).obj (A.obj m)) :
    ∀ n, (H n).obj (A.obj n)
  | 0 => if h : m = 0 then h ▸ x else 0
  | n + 1 =>
    if h : m = n + 1 then h ▸ x
    else if h' : A.start ≤ n then (transition H τ A n h').hom (spread m x n) else 0

theorem spread_self : ∀ (m : ℕ) (x : (H m).obj (A.obj m)), spread H τ A m x m = x
  | 0, x => by rw [spread, dif_pos rfl]
  | m + 1, x => by rw [spread, dif_pos rfl]

theorem spread_succ {m : ℕ} (x : (H m).obj (A.obj m)) {n : ℕ} (hn : m ≤ n) (h : A.start ≤ n) :
    spread H τ A m x (n + 1) = (transition H τ A n h).hom (spread H τ A m x n) := by
  rw [spread, dif_neg (by omega), dif_pos h]

theorem spread_mem (m : ℕ) (x : (H m).obj (A.obj m)) :
    spread H τ A m x ∈ compatibleSequences H τ A :=
  ⟨m, fun _ hn h => (spread_succ H τ A x hn h).symm⟩

/-- The germ of an element of a level after the start. -/
def spreadGerm {m : ℕ} (hm : A.start ≤ m) : (H m).obj (A.obj m) →ₗ[k] Germ H τ A where
  toFun x := Submodule.Quotient.mk ⟨spread H τ A m x, spread_mem H τ A m x⟩
  map_add' x y := germ_eq_iff.2 ⟨m, fun n hn => by
    change spread H τ A m (x + y) n = spread H τ A m x n + spread H τ A m y n
    induction n, hn using Nat.le_induction with
    | base => rw [spread_self, spread_self, spread_self]
    | succ n hn ih =>
      rw [spread_succ H τ A _ hn (hm.trans hn), spread_succ H τ A _ hn (hm.trans hn),
        spread_succ H τ A _ hn (hm.trans hn), ih, map_add]⟩
  map_smul' c x := germ_eq_iff.2 ⟨m, fun n hn => by
    change spread H τ A m (c • x) n = c • spread H τ A m x n
    induction n, hn using Nat.le_induction with
    | base => rw [spread_self, spread_self]
    | succ n hn ih =>
      rw [spread_succ H τ A _ hn (hm.trans hn), spread_succ H τ A _ hn (hm.trans hn), ih,
        map_smul]⟩

theorem exists_spreadGerm_eq (x : Germ H τ A) :
    ∃ (m : ℕ) (hm : A.start ≤ m) (y : (H m).obj (A.obj m)), spreadGerm H τ A hm y = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨m₀, hx⟩ := x.2
  refine ⟨max m₀ A.start, le_max_right _ _, x.1 _, germ_eq_iff.2 ⟨max m₀ A.start, fun n hn => ?_⟩⟩
  change spread H τ A _ _ n = x.1 n
  induction n, hn using Nat.le_induction with
  | base => rw [spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A _ hn ((le_max_right _ _).trans hn), ih]
    exact hx n ((le_max_left _ _).trans hn) _

end Object

variable {H τ}

theorem transition_naturality {A B : StableSystem F}
    (f : StableSystem.compatibleFamilies R A B) {m : ℕ} (hf : A.CompatibleFrom B m f.1)
    {n : ℕ} (hn : m ≤ n) (hA : A.start ≤ n) (hB : B.start ≤ n) :
    (H n).map (f.1 n) ≫ transition H τ B n hB =
      transition H τ A n hA ≫ (H (n + 1)).map (f.1 (n + 1)) := by
  rw [transition, transition, ← Category.assoc, (τ n).naturality, Category.assoc, Category.assoc,
    Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp, hf n hn hA hB]

/-- A compatible family of maps acts on compatible sequences. -/
def familyAct {A B : StableSystem F} (f : StableSystem.compatibleFamilies R A B) :
    compatibleSequences H τ A →ₗ[k] compatibleSequences H τ B where
  toFun x := ⟨fun n => ((H n).map (f.1 n)).hom (x.1 n), by
    obtain ⟨m, hf⟩ := f.2
    obtain ⟨m', hx⟩ := x.2
    refine ⟨max (max m m') (A.start), fun n hn hB => ?_⟩
    have hA : A.start ≤ n := (le_max_right _ _).trans hn
    change (transition H τ B n hB).hom (((H n).map (f.1 n)).hom (x.1 n)) =
      ((H (n + 1)).map (f.1 (n + 1))).hom (x.1 (n + 1))
    rw [← hx n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hA]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (transition_naturality f hf
      (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hA hB)) (x.1 n)⟩
  map_add' x y := Subtype.ext (funext fun n => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul _ c _)

theorem familyAct_apply {A B : StableSystem F} (f : StableSystem.compatibleFamilies R A B)
    (x : compatibleSequences H τ A) (n : ℕ) :
    (familyAct f x).1 n = ((H n).map (f.1 n)).hom (x.1 n) :=
  rfl

/-- The map of germs given by a compatible family. -/
def familyGerm {A B : StableSystem F} (f : StableSystem.compatibleFamilies R A B) :
    Germ H τ A →ₗ[k] Germ H τ B :=
  Submodule.mapQ _ _ (familyAct f) fun x hx => by
    obtain ⟨m, hm⟩ := hx
    refine ⟨m, fun n hn => ?_⟩
    change ((H n).map (f.1 n)).hom (x.1 n) = 0
    rw [show x.1 n = 0 from hm n hn, map_zero]

theorem familyGerm_congr {A B : StableSystem F}
    (f g : StableSystem.compatibleFamilies R A B)
    (h : StableSystem.Hom.mk f = StableSystem.Hom.mk g) :
    familyGerm (H := H) (τ := τ) f = familyGerm g := by
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1 h
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact germ_eq_iff.2 ⟨m, fun n hn => by rw [familyAct_apply, familyAct_apply, hm n hn]⟩

variable (H τ)

variable {H τ} in
theorem iSupIndep_germsIn (A : StableSystem F) {ι : Type*} (g : ∀ n, (H n).Grading ι) :
    iSupIndep fun i => germsIn H τ A fun n => (g n).part (A.obj n) i := by
  rintro i
  rw [Submodule.disjoint_def]
  rintro z hz hz'
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, hx⟩ := mk_mem_germsIn_iff.1 hz
  obtain ⟨m', hx'⟩ := mk_mem_germsIn_iff.1
    (show (Submodule.Quotient.mk x : Germ H τ A) ∈ germsIn H τ A fun n =>
        ⨆ (j) (_ : j ≠ i), (g n).part (A.obj n) j from
      (iSup₂_le fun j hj => Submodule.map_mono fun y (hy : ∃ l, ∀ n, l ≤ n →
          y.1 n ∈ (g n).part (A.obj n) j) => hy.imp fun l hl n hn =>
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hl n hn))) hz')
  exact germ_eq_zero_iff.2 ⟨max m m', fun n hn => Submodule.disjoint_def.1
    ((g n).independent (A.obj n) i) _ (hx n ((le_max_left _ _).trans hn))
    (hx' n ((le_max_right _ _).trans hn))⟩

theorem iSup_germsIn_eq_top (A : StableSystem F) {ι : Type*} (g : ∀ n, (H n).Grading ι)
    (hg : ∀ n (X : C n) (i : ι) (x : (H n).obj X),
      x ∈ (g n).part X i → ((τ n).app X).hom x ∈ (g (n + 1)).part ((F n).obj X) i) :
    ⨆ i, germsIn H τ A (fun n => (g n).part (A.obj n) i) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨m, hm, y, rfl⟩ := exists_spreadGerm_eq H τ A z
  have hle : ∀ i, ((g m).part (A.obj m) i).map (spreadGerm H τ A hm) ≤
      germsIn H τ A fun n => (g n).part (A.obj n) i := by
    rintro i _ ⟨y, hy, rfl⟩
    refine mk_mem_germsIn_iff.2 ⟨m, fun n hn => ?_⟩
    change spread H τ A m y n ∈ (g n).part (A.obj n) i
    induction n, hn using Nat.le_induction with
    | base => rwa [spread_self]
    | succ n hn ih =>
      rw [spread_succ H τ A _ hn (hm.trans hn)]
      exact (g (n + 1)).map_mem _ (hg n _ i _ ih)
  refine iSup_mono hle ?_
  rw [← Submodule.map_iSup, (g m).iSup_eq_top]
  exact ⟨y, trivial, rfl⟩

/-- The map of germs induced by a map of stable systems. -/
def descendMorphism {A B : StableSystem F} (f : StableSystem.Hom R A B) :
    Germ H τ A →ₗ[k] Germ H τ B :=
  Quotient.liftOn f familyGerm fun a b h => familyGerm_congr a b (Quotient.sound h)

theorem descendMorphism_mk {A B : StableSystem F}
    (f : StableSystem.compatibleFamilies R A B) :
    descendMorphism H τ (StableSystem.Hom.mk f) = familyGerm f :=
  rfl

/-- The functor on stable systems given by functors `H n` to `k`-modules and natural maps
`τ n : H n ⟶ F n ⋙ H (n + 1)`: a system goes to the colimit of the `H n (A n)` along the maps
`τ n` followed by the transition isomorphisms.

See more: standard textbooks -/
def descend : StableSystemCat R F ⥤ ModuleCat.{t} k where
  obj A := ModuleCat.of k (Germ H τ A)
  map f := ModuleCat.ofHom (descendMorphism H τ f)
  map_id A := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact germ_eq_iff.2 ⟨0, fun n _ =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((H n).map_id _)) (x.1 n)⟩
  map_comp {A B D} f g := by
    obtain ⟨f, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) f
    obtain ⟨g, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) g
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact germ_eq_iff.2 ⟨0, fun n _ =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((H n).map_comp (f.1 n) (g.1 n))) (x.1 n)⟩

variable {ι : Type*} (g : ∀ n, (H n).Grading ι)
  (hg : ∀ n (X : C n) (i : ι) (x : (H n).obj X),
    x ∈ (g n).part X i → ((τ n).app X).hom x ∈ (g (n + 1)).part ((F n).obj X) i)

/-- The grading of `descend H τ` by gradings of the functors `H n` which the `τ n` preserve: the
germs with representatives of degree `i` from some index on.

See more: standard textbooks -/
def descendGrading : (descend (R := R) H τ).Grading ι where
  part A i := germsIn H τ A fun n => (g n).part (A.obj n) i
  independent A := iSupIndep_germsIn A g
  iSup_eq_top A := iSup_germsIn_eq_top H τ A g hg
  map_mem {A B} f {i z} hz := by
    obtain ⟨f, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) f
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, hx⟩ := mk_mem_germsIn_iff.1 hz
    exact mk_mem_germsIn_iff.2 ⟨m, fun n hn => (g n).map_mem _ (hx n hn)⟩

variable {H τ}
variable {H' : ∀ n, C n ⥤ ModuleCat.{t} k} {τ' : ∀ n, H' n ⟶ F n ⋙ H' (n + 1)}
  (η : ∀ n, H n ⟶ H' n)
  (hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))

include hη in
theorem transition_comm {A : StableSystem F} (n : ℕ) (h : A.start ≤ n) :
    (η n).app (A.obj n) ≫ transition H' τ' A n h =
      transition H τ A n h ≫ (η (n + 1)).app (A.obj (n + 1)) := by
  rw [transition, transition, ← Category.assoc, ← NatTrans.comp_app, hη n,
    NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, Category.assoc,
    NatTrans.naturality]

/-- The natural map of the descended functors given by natural maps of the level functors which
commute with the `τ n`.

See more: standard textbooks -/
def descendMap : descend (R := R) H τ ⟶ descend (R := R) H' τ' where
  app A := ModuleCat.ofHom <| Submodule.mapQ _ _
    (LinearMap.codRestrict _
      (LinearMap.pi fun n => ((η n).app (A.obj n)).hom ∘ₗ LinearMap.proj n ∘ₗ
        (compatibleSequences H τ A).subtype)
      fun x => by
        obtain ⟨m, hx⟩ := x.2
        refine ⟨m, fun n hn h => ?_⟩
        simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
          Submodule.coe_subtype, LinearMap.proj_apply]
        rw [← hx n hn h]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (transition_comm (η := η) hη n h)) (x.1 n))
    fun x hx => by
      obtain ⟨m, hm⟩ := hx
      refine ⟨m, fun n hn => ?_⟩
      change ((η n).app _).hom (x.1 n) = 0
      rw [show x.1 n = 0 from hm n hn, map_zero]
  naturality A B f := by
    obtain ⟨f, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) f
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact germ_eq_iff.2 ⟨0, fun n _ =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((η n).naturality (f.1 n))) (x.1 n)⟩

end CategoryTheory.StableSystemCat

end
