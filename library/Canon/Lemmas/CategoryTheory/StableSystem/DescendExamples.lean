/-
Gradings and natural maps on colimits along endomorphisms.
-/
import Canon.Lemmas.CategoryTheory.StableSystem.Localisation
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.Prod

/-!
# Gradings and natural maps on computed colimits

Along an endomorphism that respects a grading a germ has degree `i` when a power of the
endomorphism takes its element there, as for pairs of elements multiplied by `s` and by `t`.
Descended natural maps compose, and the endomorphism itself becomes invertible.

## Main results

* `CategoryTheory.StableSystemCat.endGerm_mem_endGrading_iff`: the degree of a germ.
* `CategoryTheory.StableSystemCat.descendMap_id`, `CategoryTheory.StableSystemCat.descendMap_comp`.
* `CategoryTheory.StableSystemCat.isIso_descendSelf`: the endomorphism becomes invertible.
* `CategoryTheory.StableSystemCat.endGerm_mem_true_iff`: pairs multiplied by `s` and by `t`.
-/

noncomputable section

universe t w v u

namespace CategoryTheory.StableSystemCat

section Grading

variable {R : Type w} [CommRing R] {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D]
  {k : Type t} [CommRing k] (H : D ⥤ ModuleCat.{t} k) (T : H ⟶ H) (X : D)
  {ι : Type*} (g : H.Grading ι) (hg : ∀ (X : D) (i : ι) (x : H.obj X),
    x ∈ g.part X i → (T.app X).hom x ∈ g.part X i)

variable (R) in
/-- The grading of the colimit along an endomorphism that respects the grading. -/
abbrev endGrading : (descend (R := R) (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
    (fun _ => H) (fun _ => T)).Grading ι :=
  descendGrading (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) (fun _ => g)
    fun _ => hg

/-- A germ has degree `i` when a power of the endomorphism takes its element there. -/
theorem endGerm_mem_endGrading_iff {n : ℕ} {x : H.obj X} {i : ι} :
    endGerm H T X n x ∈ (endGrading R H T g hg).part (constantSystem X) i ↔
      ∃ j, ((T.app X).hom ^ j) x ∈ g.part X i := by
  have key : ∀ m, spread (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T)
      (constantSystem X) n x (n + m) ∈ g.part X i ↔ ((T.app X).hom ^ m) x ∈ g.part X i := fun m =>
    iff_of_eq (congrArg (· ∈ g.part X i) (spread_constantSystem H T X n x m))
  refine mk_mem_germsIn_iff.trans ⟨fun ⟨m, hm⟩ => ⟨m, ?_⟩, fun ⟨j, hj⟩ => ⟨n + j, fun l hl => ?_⟩⟩
  · exact (key m).1 (hm (n + m) (Nat.le_add_left m n))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
    have h : ∀ i, ((T.app X).hom ^ (j + i)) x ∈ g.part X _ := fun i => by
      induction i with
      | zero => exact hj
      | succ i ih =>
        rw [← add_assoc, pow_succ']
        exact hg X _ _ ih
    rw [add_assoc]
    exact (key (j + i)).2 (h i)

end Grading

section Maps

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {k : Type t} [CommRing k]
  {H H' H'' : ∀ n, C n ⥤ ModuleCat.{t} k} {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)}
  {τ' : ∀ n, H' n ⟶ F n ⋙ H' (n + 1)} {τ'' : ∀ n, H'' n ⟶ F n ⋙ H'' (n + 1)}

/-- The identities descend to the identity. -/
theorem descendMap_id :
    descendMap (R := R) (τ := τ) (τ' := τ) (fun n => 𝟙 (H n)) (fun n => by
      rw [Category.id_comp, Functor.whiskerLeft_id', Category.comp_id]) = 𝟙 (descend H τ) := by
  refine NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)))
  rfl

/-- Composites descend to composites. -/
theorem descendMap_comp (η : ∀ n, H n ⟶ H' n)
    (hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    (θ : ∀ n, H' n ⟶ H'' n)
    (hθ : ∀ n, θ n ≫ τ'' n = τ' n ≫ Functor.whiskerLeft (F n) (θ (n + 1))) :
    descendMap (R := R) (fun n => η n ≫ θ n) (fun n => by
      rw [Category.assoc, hθ, ← Category.assoc, hη, Category.assoc, Functor.whiskerLeft_comp]) =
      descendMap η hη ≫ descendMap θ hθ := by
  refine NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)))
  rfl

/-- A descended natural map is read at any level. -/
theorem descendMap_app_spreadGerm (η : ∀ n, H n ⟶ H' n)
    (hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1))) (A : StableSystem F)
    {m : ℕ} (hm : A.start ≤ m) (x : (H m).obj (A.obj m)) :
    ((descendMap (R := R) η hη).app A).hom (spreadGerm H τ A hm x) =
      spreadGerm H' τ' A hm (((η m).app _).hom x) := by
  refine germ_eq_iff.2 ⟨m, fun n hn => ?_⟩
  change ((η n).app _).hom (spread H τ A m x n) = spread H' τ' A m _ n
  induction n, hn using Nat.le_induction with
  | base => rw [spread_self, spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A x hn (hm.trans hn), spread_succ H' τ' A _ hn (hm.trans hn), ← ih]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (transition_comm (η := η) hη n (hm.trans hn))) _).symm

end Maps

section Invertible

variable {R : Type w} [CommRing R] {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D]
  {k : Type t} [CommRing k] (H : D ⥤ ModuleCat.{t} k) (T : H ⟶ H)

variable (R) in
/-- The endomorphism itself, on the colimits along it. -/
abbrev descendSelf : descend (R := R) (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
    (fun _ => H) (fun _ => T) ⟶ descend (fun _ => H) (fun _ => T) :=
  descendMap (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (H := fun _ => H) (H' := fun _ => H)
    (τ := fun _ => T) (τ' := fun _ => T) (fun _ => T) fun _ => NatTrans.ext (funext fun _ => rfl)

variable (A : StableSystem (C := fun _ : ℕ => D) (fun _ => 𝟭 D))

/-- The transition isomorphisms of a system carry elements one level further. -/
theorem spread_iso {m : ℕ} (hm : A.start ≤ m) (x : H.obj (A.obj m)) {n : ℕ} (hn : m ≤ n) :
    spread (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A (m + 1)
        ((H.map (A.iso m hm).hom).hom x) (n + 1) =
      (H.map (A.iso n (hm.trans hn)).hom).hom
        (spread (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A m x n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine (spread_self (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A
      (m + 1) _).trans (congrArg _ ?_)
    exact (spread_self (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A m
      x).symm
  | succ n hn ih =>
    refine (spread_succ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A _
      (Nat.succ_le_succ hn) ((hm.trans hn).trans n.le_succ)).trans ?_
    refine (congrArg _ ih).trans ?_
    refine Eq.trans ?_ (congrArg _ (spread_succ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
      (fun _ => H) (fun _ => T) A x hn (hm.trans hn)).symm)
    exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (T.naturality (A.iso n (hm.trans hn)).hom)) _)

/-- The endomorphism of an element, one level later, has the germ of the element. -/
theorem spreadGerm_iso {m : ℕ} (hm : A.start ≤ m) (x : H.obj (A.obj m)) :
    spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A
        (hm.trans m.le_succ) ((H.map (A.iso m hm).hom).hom ((T.app (A.obj m)).hom x)) =
      spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A hm x := by
  refine germ_eq_iff.2 ⟨m + 1, fun l hl => ?_⟩
  change spread (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A (m + 1) _ l =
    spread (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A m x l
  induction l, hl using Nat.le_induction with
  | base =>
    refine (spread_self (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A
      (m + 1) _).trans ?_
    refine Eq.trans ?_ (spread_succ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H)
      (fun _ => T) A x le_rfl hm).symm
    exact congrArg (fun y => (H.map (A.iso m hm).hom).hom ((T.app (A.obj m)).hom y)) (spread_self
      (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A m x).symm
  | succ l hl ih =>
    refine (spread_succ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A _ hl
      (hm.trans (m.le_succ.trans hl))).trans ?_
    exact (congrArg _ ih).trans (spread_succ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
      (fun _ => H) (fun _ => T) A x (m.le_succ.trans hl) (hm.trans (m.le_succ.trans hl))).symm

variable (R) in
/-- The endomorphism is read at any level. -/
theorem descendSelf_app_spreadGerm {m : ℕ} (hm : A.start ≤ m) (x : H.obj (A.obj m)) :
    ((descendSelf R H T).app A).hom
        (spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A hm x) =
      spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A hm
        ((T.app (A.obj m)).hom x) :=
  descendMap_app_spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (H := fun _ => H)
    (H' := fun _ => H) (τ := fun _ => T) (τ' := fun _ => T) (fun _ => T) _ A hm x

/-- On the colimits along it the endomorphism is invertible. -/
theorem isIso_descendSelf : IsIso (descendSelf R H T) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun A => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero ((descendSelf R H T).app A).hom).2 fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨m, hm, x, rfl⟩ := exists_spreadGerm_eq (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
      (fun _ => H) (fun _ => T) A z
    obtain ⟨l, hl⟩ := germ_eq_zero_iff.1 ((descendSelf_app_spreadGerm R H T A hm x).symm.trans hz)
    refine (spreadGerm_iso H T A hm x).symm.trans (germ_eq_zero_iff.2 ⟨max l m + 1, fun n hn => ?_⟩)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine (spread_iso H T A hm _ (by omega : m ≤ n)).trans ?_
    exact (congrArg _ (hl n (by omega))).trans (map_zero _)
  · obtain ⟨m, hm, x, rfl⟩ := exists_spreadGerm_eq (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
      (fun _ => H) (fun _ => T) A z
    refine ⟨spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) A
      (hm.trans m.le_succ) ((H.map (A.iso m hm).hom).hom x), ?_⟩
    refine (descendSelf_app_spreadGerm R H T A _ _).trans (Eq.trans ?_ (spreadGerm_iso H T A hm x))
    exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (T.naturality (A.iso m hm).hom)) x)

end Invertible

section Pairs

variable {k : Type t} [CommRing k]

/-- The functor that sends a module to its pairs of elements. -/
def pairs : ModuleCat.{t} k ⥤ ModuleCat.{t} k where
  obj M := ModuleCat.of k (M × M)
  map f := ModuleCat.ofHom (f.hom.prodMap f.hom)

/-- Multiplication by `s` of the first element and by `t` of the second. -/
def mulPair (s t : k) : pairs (k := k) ⟶ pairs where
  app M := ModuleCat.ofHom ((LinearMap.lsmul k M s).prodMap (LinearMap.lsmul k M t))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Prod.ext (map_smul f.hom s x.1).symm (map_smul f.hom t x.2).symm)

/-- Pairs graded by their two elements: degree `true` means that the second is zero, degree
`false` that the first is. -/
def pairsGrading : (pairs (k := k)).Grading Bool where
  part M i := bif i then Submodule.prod ⊤ ⊥ else Submodule.prod ⊥ ⊤
  independent M := (iSupIndep_pair (i := true) (j := false) (by decide) (by decide)).2 <|
    Submodule.disjoint_def.2 fun _ hx hy => Prod.ext hy.1 hx.2
  iSup_eq_top M := by
    rw [iSup_bool_eq]
    exact eq_top_iff.2 fun x _ => Submodule.mem_sup.2
      ⟨(x.1, 0), ⟨trivial, rfl⟩, (0, x.2), ⟨rfl, trivial⟩,
        Prod.ext (add_zero x.1) (zero_add x.2)⟩
  map_mem {M N} f i x hx := by
    cases i
    exacts [⟨(congrArg f.hom hx.1).trans (map_zero _), trivial⟩,
      ⟨trivial, (congrArg f.hom hx.2).trans (map_zero _)⟩]

variable (s t : k) (M : ModuleCat.{t} k)

/-- The powers of the multiplication of pairs. -/
theorem mulPair_pow_apply (j : ℕ) (x y : M) :
    (((mulPair s t).app M).hom ^ j) (x, y) = (s ^ j • x, t ^ j • y) := by
  induction j with
  | zero =>
    rw [pow_zero s, pow_zero t, one_smul, one_smul]
    rfl
  | succ j ih =>
    refine (congrArg (· (x, y)) (pow_succ' ((mulPair s t).app M).hom j)).trans ?_
    refine (congrArg ((mulPair s t).app M).hom ih).trans (Prod.ext ?_ ?_)
    exacts [by rw [pow_succ' s, ← smul_smul]; rfl, by rw [pow_succ' t, ← smul_smul]; rfl]

/-- The multiplication of pairs keeps their degree. -/
theorem mulPair_mem (M : ModuleCat.{t} k) (i : Bool) (x : (pairs (k := k)).obj M)
    (hx : x ∈ (pairsGrading (k := k)).part M i) :
    ((mulPair s t).app M).hom x ∈ (pairsGrading (k := k)).part M i := by
  cases i
  exacts [⟨(congrArg (s • ·) hx.1).trans (smul_zero _), trivial⟩,
    ⟨trivial, (congrArg (t • ·) hx.2).trans (smul_zero _)⟩]

/-- The germ of a pair has degree `true` when a power of `t` kills its second element. -/
theorem endGerm_mem_true_iff {n : ℕ} {x y : M} :
    endGerm pairs (mulPair s t) M n (x, y) ∈
        (endGrading k pairs (mulPair s t) pairsGrading (mulPair_mem s t)).part
          (constantSystem M) true ↔ ∃ j, t ^ j • y = 0 :=
  (endGerm_mem_endGrading_iff (R := k) pairs (mulPair s t) M pairsGrading (mulPair_mem s t)).trans
    (exists_congr fun j => (iff_of_eq (congrArg (· ∈ (pairsGrading (k := k)).part M true)
      (mulPair_pow_apply s t M j x y))).trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)

end Pairs

end CategoryTheory.StableSystemCat

end
