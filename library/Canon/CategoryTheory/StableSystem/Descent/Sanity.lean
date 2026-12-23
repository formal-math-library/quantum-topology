import Canon.CategoryTheory.StableSystem.Descent
import Canon.Lemmas.CategoryTheory.StableSystem.DescendExamples
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests of functors out of the colimit of a sequence of categories

The value of the descended functor has the universal property of the colimit.  Along invertible maps
it is that of any level past the start, along multiplication by `a` it is the localisation at the
powers of `a`, and for the polynomials of degree less than `n` it is the module of all polynomials,
graded by degree, with the derivative as the map given by the derivatives.  The inherited grading is
the only one for which the maps from the levels keep degrees.  The descended maps respect identities
and composites.
-/

noncomputable section

universe t w v u

open CategoryTheory Polynomial

namespace CategoryTheory.StableSystemCat.DescentTests

section General

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)}

variable (R H τ) in
/-- The map from a level past the start to the value of the descended functor. -/
def ofLevel (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m) :
    (H m).obj (A.obj m) →ₗ[k] (descend (R := R) H τ).obj A :=
  spreadGerm H τ A hm

/-- Every element of the value comes from a level. -/
theorem exists_ofLevel_eq (A : StableSystem F) (z : (descend (R := R) H τ).obj A) :
    ∃ (m : ℕ) (hm : A.start ≤ m) (x : (H m).obj (A.obj m)), ofLevel R H τ A hm x = z :=
  exists_spreadGerm_eq H τ A z

/-- An element of a level and its image at the next one, under `τ` and the transition isomorphism,
give the same element of the value. -/
theorem ofLevel_succ (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m) (x : (H m).obj (A.obj m)) :
    ofLevel R H τ A (hm.trans m.le_succ) (((H (m + 1)).map (A.iso m hm).hom).hom
      (((τ m).app (A.obj m)).hom x)) = ofLevel R H τ A hm x := by
  refine germ_eq_iff.2 ⟨m + 1, fun n hn => ?_⟩
  change spread H τ A (m + 1) _ n = spread H τ A m x n
  induction n, hn using Nat.le_induction with
  | base =>
    refine (spread_self H τ A (m + 1) _).trans ?_
    refine .trans ?_ (spread_succ H τ A x le_rfl hm).symm
    rw [spread_self]
    rfl
  | succ n hn ih =>
    rw [spread_succ H τ A _ hn (by omega), spread_succ H τ A x (by omega) (by omega), ih]

/-- An element of a level is zero in the value exactly when it becomes zero at a later level. -/
theorem ofLevel_eq_zero_iff (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m)
    (x : (H m).obj (A.obj m)) :
    ofLevel R H τ A hm x = 0 ↔ ∃ n ≥ m, spread H τ A m x n = 0 := by
  refine germ_eq_zero_iff.trans ⟨fun ⟨l, hl⟩ => ⟨max l m, le_max_right _ _, hl _ (le_max_left _ _)⟩,
    fun ⟨n, hn, h0⟩ => ⟨n, fun l hl => ?_⟩⟩
  induction l, hl using Nat.le_induction with
  | base => exact h0
  | succ l hl ih =>
    refine (spread_succ H τ A x (hn.trans hl) (hm.trans (hn.trans hl))).trans ?_
    exact (congrArg _ ih).trans (map_zero _)

/-- When the maps `τ n` are invertible the value is that of any level past the start. -/
theorem bijective_ofLevel [∀ n, IsIso (τ n)] (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m) :
    Function.Bijective (ofLevel R H τ A hm) := by
  have key : ∀ n h, Function.Bijective (transition H τ A n h).hom := fun n h => by
    have : IsIso (transition H τ A n h) := by unfold transition; infer_instance
    exact (asIso (transition H τ A n h)).toLinearEquiv.bijective
  refine ⟨(injective_iff_map_eq_zero (spreadGerm H τ A hm)).2 fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨n, hn, h0⟩ := (ofLevel_eq_zero_iff (R := R) A hm x).1 hx
    induction n, hn using Nat.le_induction with
    | base => exact (spread_self H τ A m x).symm.trans h0
    | succ n hn ih =>
      refine ih ((key n (hm.trans hn)).1 ?_)
      exact ((spread_succ H τ A x hn _).symm.trans h0).trans (map_zero _).symm
  · obtain ⟨l, hl, y, rfl⟩ := exists_spreadGerm_eq H τ A z
    have hup : ∀ n, ∀ hn : l ≤ n, ∃ y', spreadGerm H τ A (hl.trans hn) y' =
        spreadGerm H τ A hl y := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact ⟨y, rfl⟩
      | succ n hn ih =>
        obtain ⟨y', hy'⟩ := ih
        exact ⟨_, (ofLevel_succ (R := R) A (hl.trans hn) y').trans hy'⟩
    obtain ⟨y₁, hy₁⟩ := hup (max l m) (le_max_left _ _)
    rw [← hy₁]
    have hdown : ∀ n, ∀ hn : m ≤ n, ∀ y' : (H n).obj (A.obj n),
        ∃ x, spreadGerm H τ A hm x = spreadGerm H τ A (hm.trans hn) y' := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun y' => ⟨y', rfl⟩
      | succ n hn ih =>
        intro y'
        obtain ⟨y'', rfl⟩ := (key n (hm.trans hn)).2 y'
        obtain ⟨x, hx⟩ := ih y''
        exact ⟨x, hx.trans (ofLevel_succ (R := R) A (hm.trans hn) y'').symm⟩
    exact hdown _ (le_max_right _ _) y₁

/-- The universal property of the colimit: a family of maps out of the levels past the start which
commutes with the maps between the levels factors uniquely through the value. -/
theorem existsUnique_lift (A : StableSystem F) (M : ModuleCat.{t} k)
    (φ : ∀ n, A.start ≤ n → ((H n).obj (A.obj n) →ₗ[k] M))
    (hφ : ∀ n h x, φ (n + 1) (h.trans n.le_succ) (((H (n + 1)).map (A.iso n h).hom).hom
      (((τ n).app (A.obj n)).hom x)) = φ n h x) :
    ∃! ψ : (descend (R := R) H τ).obj A →ₗ[k] M,
      ∀ n h x, ψ (ofLevel R H τ A h x) = φ n h x := by
  have hs : ∀ m hm x n (hn : m ≤ n), φ n (le_trans hm hn) (spread H τ A m x n) = φ m hm x := by
    intro m hm x n hn
    induction n, hn using Nat.le_induction with
    | base => rw [spread_self]
    | succ n hn ih =>
      refine (congrArg (φ (n + 1) _) (spread_succ H τ A x hn (hm.trans hn))).trans ?_
      exact (hφ n _ _).trans ih
  have hwd : ∀ m hm x l hl y, (spreadGerm H τ A hm x : Germ H τ A) = spreadGerm H τ A hl y →
      φ m hm x = φ l hl y := by
    intro m hm x l hl y h
    obtain ⟨j, hj⟩ := germ_eq_iff.1 h
    have e := hj (max j (max m l)) (le_max_left _ _)
    exact (hs m hm x _ (by omega)).symm.trans
      ((congrArg (φ _ (by omega)) e).trans (hs l hl y _ (by omega)))
  choose m hm y hy using exists_spreadGerm_eq H τ A
  have hψ : ∀ n h x, φ (m (spreadGerm H τ A h x)) (hm _) (y (spreadGerm H τ A h x)) = φ n h x :=
    fun n h x => hwd _ _ _ _ _ _ (hy _)
  refine ⟨{ toFun := fun z => φ (m z) (hm z) (y z)
            map_add' := fun z z' => ?_
            map_smul' := fun c z => ?_ }, hψ, fun ψ h => LinearMap.ext fun z => ?_⟩
  · obtain ⟨j, hj, hj'⟩ : ∃ j, m z ≤ j ∧ m z' ≤ j := ⟨_, le_max_left _ _, le_max_right _ _⟩
    have h1 := hψ j (le_trans (hm z) hj)
      (spread H τ A (m z) (y z) j + spread H τ A (m z') (y z') j)
    have key : ∀ w l (hw : m w ≤ l), spreadGerm H τ A (le_trans (hm w) hw)
        (spread H τ A (m w) (y w) l) = w := by
      intro w l hw
      induction l, hw using Nat.le_induction with
      | base => rw [spread_self]; exact hy w
      | succ l hw ih =>
        refine (congrArg _ (spread_succ H τ A (y w) hw (le_trans (hm w) hw))).trans ?_
        exact (ofLevel_succ (R := R) A _ _).trans ih
    rw [map_add, key z _ hj, key z' _ hj', map_add, hs _ (hm z) _ _ hj, hs _ (hm z') _ _ hj'] at h1
    exact h1
  · have h1 := hψ (m z) (hm z) (c • y z)
    rw [map_smul, hy z, map_smul] at h1
    exact h1
  · exact (congrArg ψ (hy z).symm).trans (h _ _ _)

/-- The map of a family is read at a level from which the family is compatible. -/
theorem map_ofLevel {A B : StableSystem F} (f : StableSystem.compatibleFamilies R A B)
    {m : ℕ} (hf : A.CompatibleFrom B m f.1) (hA : A.start ≤ m) (hB : B.start ≤ m)
    (x : (H m).obj (A.obj m)) :
    ((descend (R := R) H τ).map (StableSystem.Hom.mk f)).hom (ofLevel R H τ A hA x) =
      ofLevel R H τ B hB (((H m).map (f.1 m)).hom x) := by
  refine germ_eq_iff.2 ⟨m, fun n hn => ?_⟩
  change ((H n).map (f.1 n)).hom (spread H τ A m x n) = spread H τ B m _ n
  induction n, hn using Nat.le_induction with
  | base => rw [spread_self, spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A x hn (hA.trans hn), spread_succ H τ B _ hn (hB.trans hn), ← ih]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (transition_naturality f hf hn (hA.trans hn) (hB.trans hn))) _).symm

variable {ι : Type*} {g : ∀ n, (H n).Grading ι}
  {hg : ∀ n (X : C n) (i : ι) (x : (H n).obj X),
    x ∈ (g n).part X i → ((τ n).app X).hom x ∈ (g (n + 1)).part ((F n).obj X) i}

/-- The elements of degree `i` of the value are those given by elements of degree `i` of levels. -/
theorem mem_descendGrading_iff (A : StableSystem F) {i : ι} {z : (descend (R := R) H τ).obj A} :
    z ∈ (descendGrading (R := R) H τ g hg).part A i ↔
      ∃ (m : ℕ) (hm : A.start ≤ m) (x : (H m).obj (A.obj m)),
        x ∈ (g m).part (A.obj m) i ∧ ofLevel R H τ A hm x = z := by
  have up : ∀ {m : ℕ} (hm : A.start ≤ m) {x : (H m).obj (A.obj m)}, x ∈ (g m).part (A.obj m) i →
      ∀ n, m ≤ n → spread H τ A m x n ∈ (g n).part (A.obj n) i := by
    intro m hm x hx n hn
    induction n, hn using Nat.le_induction with
    | base => rwa [spread_self]
    | succ n hn ih =>
      rw [spread_succ H τ A x hn (hm.trans hn)]
      exact (g (n + 1)).map_mem _ (hg n _ i _ ih)
  constructor
  · intro hz
    obtain ⟨m, hm, y, rfl⟩ := exists_spreadGerm_eq H τ A z
    obtain ⟨l, hl⟩ := mk_mem_germsIn_iff.1 hz
    refine ⟨max l m, hm.trans (le_max_right _ _), spread H τ A m y (max l m),
      hl _ (le_max_left _ _), germ_eq_iff.2 ⟨max l m, fun n hn => ?_⟩⟩
    change spread H τ A (max l m) _ n = spread H τ A m y n
    induction n, hn using Nat.le_induction with
    | base => rw [spread_self]
    | succ n hn ih =>
      rw [spread_succ H τ A _ hn (by omega), spread_succ H τ A y (by omega) (by omega), ih]
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact mk_mem_germsIn_iff.2 ⟨m, up hm hx⟩

/-- A grading of the descended functor for which the maps from the levels keep degrees is the
inherited one. -/
theorem eq_descendGrading (G : (descend (R := R) H τ).Grading ι)
    (hG : ∀ (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m) (i : ι) (x : (H m).obj (A.obj m)),
      x ∈ (g m).part (A.obj m) i → ofLevel R H τ A hm x ∈ G.part A i)
    (A : StableSystem F) (i : ι) :
    G.part A i = (descendGrading (R := R) H τ g hg).part A i := by
  let D := descendGrading (R := R) H τ g hg
  have hle : ∀ j, D.part A j ≤ G.part A j := fun j z hz => by
    obtain ⟨m, hm, x, hx, rfl⟩ := (mem_descendGrading_iff (R := R) A).1 hz
    exact hG A hm j x hx
  refine le_antisymm (fun z hz => ?_) (hle i)
  have htop : z ∈ D.part A i ⊔ ⨆ (j) (_ : j ≠ i), D.part A j :=
    ((iSup_split_single (D.part A) i).symm.trans (D.iSup_eq_top A)).ge trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 htop
  have hb' : b ∈ G.part A i := (Submodule.add_mem_iff_right _ (hle i ha)).1 hz
  have h0 : b = 0 := Submodule.disjoint_def.1 (G.independent A i) b hb'
    (iSup₂_mono (fun j _ => hle j) hb)
  rwa [h0, add_zero]

variable {H' : ∀ n, C n ⥤ ModuleCat.{t} k} {τ' : ∀ n, H' n ⟶ F n ⋙ H' (n + 1)}
  {η : ∀ n, H n ⟶ H' n}
  {hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1))}

/-- The descended natural map is read at a level. -/
theorem descendMap_ofLevel (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m)
    (x : (H m).obj (A.obj m)) :
    ((descendMap (R := R) η hη).app A).hom (ofLevel R H τ A hm x) =
      ofLevel R H' τ' A hm (((η m).app _).hom x) :=
  descendMap_app_spreadGerm η hη A hm x

/-- The identities of the level functors give the identity. -/
theorem descendMap_id :
    descendMap (R := R) (fun n => 𝟙 (H n)) (fun n => show 𝟙 (H n) ≫ τ n = _ by simp) =
      𝟙 (descend (R := R) H τ) :=
  StableSystemCat.descendMap_id

/-- Composites of natural maps give composites. -/
theorem descendMap_comp {H'' : ∀ n, C n ⥤ ModuleCat.{t} k} {τ'' : ∀ n, H'' n ⟶ F n ⋙ H'' (n + 1)}
    {θ : ∀ n, H' n ⟶ H'' n}
    (hθ : ∀ n, θ n ≫ τ'' n = τ' n ≫ Functor.whiskerLeft (F n) (θ (n + 1))) :
    descendMap (R := R) (fun n => η n ≫ θ n)
        (fun n => show (η n ≫ θ n) ≫ τ'' n = _ by
          rw [Category.assoc, hθ, ← Category.assoc, hη, Category.assoc, Functor.whiskerLeft_comp]) =
      descendMap (R := R) η hη ≫ descendMap (R := R) θ hθ :=
  StableSystemCat.descendMap_comp η hη θ hθ

end General

section Examples

variable (k : Type t) [CommRing k]

/-- The identity functor of the `k`-modules at every level. -/
abbrev identities : ∀ _ : ℕ, ModuleCat.{t} k ⥤ ModuleCat.{t} k := fun _ => 𝟭 _

/-- The constant system on a module. -/
def constantSystem (M : ModuleCat.{t} k) :
    StableSystem (C := fun _ : ℕ => ModuleCat.{t} k) (identities k) :=
  ⟨fun _ => M, 0, fun _ _ => Iso.refl M⟩

/-- The identity maps between the levels. -/
def identityMaps (n : ℕ) : identities k n ⟶ identities k n ⋙ identities k (n + 1) := 𝟙 (𝟭 _)

/-- Along identities the value on a constant system is the module. -/
theorem bijective_constant (M : ModuleCat.{t} k) :
    Function.Bijective (ofLevel k (identities k) (identityMaps k) (constantSystem k M) (m := 0)
      le_rfl) :=
  have (n : ℕ) : IsIso (identityMaps k n) := inferInstanceAs (IsIso (𝟙 (𝟭 (ModuleCat.{t} k))))
  bijective_ofLevel (R := k) (H := identities k) (τ := identityMaps k) _ le_rfl

theorem spread_constant (M : ModuleCat.{t} k) {m n : ℕ} (x : M) (hn : m ≤ n) :
    spread (identities k) (identityMaps k) (constantSystem k M) m x n = x := by
  induction n, hn using Nat.le_induction with
  | base => exact spread_self (identities k) (identityMaps k) (constantSystem k M) m x
  | succ n hn ih =>
    exact (spread_succ (identities k) (identityMaps k) (constantSystem k M) x hn n.zero_le).trans
      (congrArg _ ih)

/-- Along identities an element of the module has the same degrees in the value. -/
theorem ofLevel_mem_constant_iff {ι : Type*} (g : (𝟭 (ModuleCat.{t} k)).Grading ι)
    (M : ModuleCat.{t} k) (i : ι) (x : M) :
    ofLevel k (identities k) (identityMaps k) (constantSystem k M) (m := 0) le_rfl x ∈
      (descendGrading (R := k) (identities k) (identityMaps k) (fun _ => g)
        fun _ _ _ _ h => h).part (constantSystem k M) i ↔ x ∈ g.part M i := by
  refine (mem_descendGrading_iff (R := k) (constantSystem k M)).trans
    ⟨?_, fun h => ⟨0, le_rfl, x, h, rfl⟩⟩
  rintro ⟨m, hm, y, hy, h⟩
  obtain ⟨l, hl⟩ := germ_eq_iff.1 h
  have hyx : y = x := (spread_constant k M y (le_max_right l m)).symm.trans
    ((hl _ (le_max_left l m)).trans (spread_constant k M x (Nat.zero_le _)))
  exact hyx ▸ hy

/-- Along identities different natural maps give different maps. -/
theorem injective_descendMap_constant :
    Function.Injective fun η : 𝟭 (ModuleCat.{t} k) ⟶ 𝟭 _ =>
      descendMap (R := k) (H := identities k) (H' := identities k) (F := identities k)
        (τ := identityMaps k) (τ' := identityMaps k) (fun _ => η) fun _ => rfl := by
  intro η θ h
  ext M x
  refine (bijective_constant k M).1 ?_
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h
    (constantSystem k M))) (ofLevel k (identities k) (identityMaps k) (constantSystem k M) (m := 0)
      le_rfl x)
  exact (descendMap_ofLevel (R := k) (η := fun _ => η) (hη := fun _ => rfl) (constantSystem k M)
    le_rfl x).symm.trans (h'.trans (descendMap_ofLevel (R := k) (η := fun _ => θ)
      (hη := fun _ => rfl) (constantSystem k M) le_rfl x))

/-- Multiplication by `a` on all modules. -/
def scaling (a : k) (n : ℕ) : identities k n ⟶ identities k n ⋙ identities k (n + 1) where
  app M := ModuleCat.ofHom (LinearMap.lsmul k M a)
  naturality M N f := by
    ext x
    exact (map_smul f.hom a x).symm

/-- Along multiplication by `a` the value is the localisation at the powers of `a`. -/
theorem isLocalizedModule_ofLevel (a : k) (M : ModuleCat.{t} k) :
    IsLocalizedModule (Submonoid.powers a)
      (ofLevel k (C := fun _ : ℕ => ModuleCat.{t} k) (identities k) (scaling k a)
        (constantSystem k M) (m := 0) le_rfl) :=
  isLocalizedModule_fraction a M

/-- For the integers along multiplication by two, the element `1` of the level one is a half: it
does not come from the level zero. -/
theorem ofLevel_ne_half (x : ℤ) :
    ofLevel ℤ (C := fun _ : ℕ => ModuleCat.{0} ℤ) (identities ℤ) (scaling ℤ 2)
        (constantSystem ℤ (ModuleCat.of ℤ ℤ)) (m := 0) le_rfl x ≠
      ofLevel ℤ (C := fun _ : ℕ => ModuleCat.{0} ℤ) (identities ℤ) (scaling ℤ 2)
        (constantSystem ℤ (ModuleCat.of ℤ ℤ)) (m := 1) zero_le_one (1 : ℤ) :=
  fraction_zero_ne_half x

/-- The polynomials of degree less than `n` at level `n`, whatever the system. -/
abbrev polynomialLevels (n : ℕ) : ModuleCat.{t} k ⥤ ModuleCat.{t} k :=
  (Functor.const _).obj (ModuleCat.of k (degreeLT k n))

/-- Their inclusions into each other. -/
def polynomialInclusion (n : ℕ) :
    polynomialLevels k n ⟶ identities k n ⋙ polynomialLevels k (n + 1) where
  app _ := ModuleCat.ofHom (Submodule.inclusion (degreeLT_mono n.le_succ))
  naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

variable (A : StableSystem (C := fun _ : ℕ => ModuleCat.{t} k) (identities k))

/-- The inclusions of the polynomials of degree less than `n` give all polynomials. -/
theorem exists_polynomialEquiv :
    ∃ e : (descend (R := k) (polynomialLevels k) (polynomialInclusion k)).obj A ≃ₗ[k] k[X],
      ∀ n h (p : degreeLT k n),
        e (ofLevel k (polynomialLevels k) (polynomialInclusion k) A h p) = p := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_lift (R := k) (H := polynomialLevels k)
    (τ := polynomialInclusion k) A (ModuleCat.of k k[X]) (fun n _ => (degreeLT k n).subtype)
    fun n _ p => Submodule.coe_inclusion (degreeLT_mono n.le_succ) p
  refine ⟨LinearEquiv.ofBijective ψ ⟨(injective_iff_map_eq_zero ψ).2 fun z hz => ?_, fun p => ?_⟩,
    hψ⟩
  · obtain ⟨n, h, p, rfl⟩ := exists_ofLevel_eq (R := k) (H := polynomialLevels k)
      (τ := polynomialInclusion k) A z
    have hp : (p : degreeLT k n) = 0 := Subtype.ext ((hψ n h p).symm.trans hz)
    exact (congrArg _ hp).trans (map_zero _)
  · have h : p ∈ degreeLT k (max (p.natDegree + 1) A.start) := mem_degreeLT.2
      (degree_le_natDegree.trans_lt
        (Nat.cast_lt.2 ((Nat.lt_succ_self _).trans_le (le_max_left _ _))))
    exact ⟨_, hψ _ (le_max_right _ _) ⟨p, h⟩⟩

/-- The polynomials with at most a term of degree `i` in each level. -/
def polynomialGrading (n : ℕ) : (polynomialLevels k n).Grading ℕ where
  part _ i := (LinearMap.range (monomial (R := k) i)).comap (degreeLT k n).subtype
  independent _ := by
    refine fun i => Submodule.disjoint_def.2 ?_
    rintro ⟨_, hp⟩ ⟨c, rfl⟩ h
    have hle : (⨆ (j) (_ : j ≠ i), (LinearMap.range (monomial (R := k) j)).comap
        (degreeLT k n).subtype) ≤ LinearMap.ker (lcoeff k i ∘ₗ (degreeLT k n).subtype) := by
      refine iSup₂_le fun j hj => ?_
      rintro ⟨_, hq⟩ ⟨d, rfl⟩
      exact coeff_monomial_of_ne _ hj.symm
    have hc : (monomial i c : k[X]).coeff i = 0 := hle h
    rw [coeff_monomial_same] at hc
    exact Subtype.ext ((congrArg (monomial i) hc).trans (map_zero _))
  iSup_eq_top _ := by
    refine eq_top_iff.2 fun (p : degreeLT k n) _ => ?_
    suffices h : (p : k[X]) ∈ (⨆ i, (LinearMap.range (monomial (R := k) i)).comap
        (degreeLT k n).subtype).map (degreeLT k n).subtype by
      obtain ⟨q, hq, hqp⟩ := h
      exact Subtype.ext hqp ▸ hq
    rw [← sum_monomial_eq (p : k[X])]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : monomial i ((p : k[X]).coeff i) ∈ degreeLT k n := mem_degreeLT.2
      ((degree_monomial_le i _).trans_lt
        ((le_degree_of_mem_supp i hi).trans_lt (mem_degreeLT.1 p.2)))
    exact ⟨⟨_, hi'⟩, Submodule.mem_iSup_of_mem i ⟨_, rfl⟩, rfl⟩
  map_mem _ _ _ hx := hx

/-- The value for the polynomials of degree less than `n`, as the module of all polynomials. -/
def polynomialEquiv :
    (descend (R := k) (polynomialLevels k) (polynomialInclusion k)).obj A ≃ₗ[k] k[X] :=
  (exists_polynomialEquiv k A).choose

theorem polynomialEquiv_ofLevel {n : ℕ} (h : A.start ≤ n) (p : degreeLT k n) :
    polynomialEquiv k A (ofLevel k (polynomialLevels k) (polynomialInclusion k) A h p) = p :=
  (exists_polynomialEquiv k A).choose_spec n h p

theorem polynomialInclusion_mem (n : ℕ) (M : ModuleCat.{t} k) (i : ℕ) (p : degreeLT k n)
    (hp : p ∈ (polynomialGrading k n).part M i) :
    ((polynomialInclusion k n).app M).hom p ∈ (polynomialGrading k (n + 1)).part M i := by
  obtain ⟨c, hc⟩ := hp
  exact ⟨c, hc.trans (Submodule.coe_inclusion (degreeLT_mono n.le_succ) p).symm⟩

/-- In the value of the polynomials the part of degree `i` consists of the monomials `c X ^ i`. -/
theorem mem_part_polynomials_iff {i : ℕ}
    {z : (descend (R := k) (polynomialLevels k) (polynomialInclusion k)).obj A} :
    z ∈ (descendGrading (R := k) (polynomialLevels k) (polynomialInclusion k)
      (polynomialGrading k) (polynomialInclusion_mem k)).part A i ↔
        ∃ c, polynomialEquiv k A z = monomial i c := by
  refine (mem_descendGrading_iff (R := k) A).trans ⟨?_, ?_⟩
  · rintro ⟨n, h, p, ⟨c, hc⟩, rfl⟩
    exact ⟨c, (polynomialEquiv_ofLevel k A h p).trans hc.symm⟩
  · rintro ⟨c, hc⟩
    have hp : monomial i c ∈ degreeLT k (max (i + 1) A.start) := mem_degreeLT.2
      ((degree_monomial_le i c).trans_lt
        (Nat.cast_lt.2 (i.lt_succ_self.trans_le (le_max_left _ _))))
    exact ⟨_, le_max_right _ _, ⟨_, hp⟩, ⟨c, rfl⟩, (polynomialEquiv k A).injective
      ((polynomialEquiv_ofLevel k A (le_max_right _ _) ⟨_, hp⟩).trans hc.symm)⟩

/-- The polynomial `1 + X` has no degree. -/
theorem one_add_X_notMem_part [Nontrivial k] (i : ℕ) :
    (polynomialEquiv k A).symm (1 + X) ∉ (descendGrading (R := k) (polynomialLevels k)
      (polynomialInclusion k) (polynomialGrading k) (polynomialInclusion_mem k)).part A i := by
  rw [mem_part_polynomials_iff, LinearEquiv.apply_symm_apply]
  rintro ⟨c, hc⟩
  have h (j : ℕ) := congrArg (coeff · j) hc
  rcases eq_or_ne i 0 with rfl | hi
  · simpa [coeff_monomial, coeff_one] using h 1
  · simpa [coeff_monomial, hi] using h 0

/-- The derivative on the polynomials of degree less than `n`. -/
def derivativeLT (n : ℕ) : degreeLT k n →ₗ[k] degreeLT k n :=
  derivative.restrict fun _ hp =>
    mem_degreeLT.2 (degree_derivative_le.trans_lt (mem_degreeLT.1 hp))

/-- The derivative at each level. -/
def polynomialDerivative (n : ℕ) : polynomialLevels k n ⟶ polynomialLevels k n where
  app _ := ModuleCat.ofHom (derivativeLT k n)
  naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

theorem polynomialDerivative_comm (n : ℕ) :
    polynomialDerivative k n ≫ polynomialInclusion k n = polynomialInclusion k n ≫
      Functor.whiskerLeft (identities k n) (polynomialDerivative k (n + 1)) := by
  refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun p => Subtype.ext ?_))
  have h (q : degreeLT k n) :
      (degreeLT k (n + 1)).subtype (Submodule.inclusion (degreeLT_mono n.le_succ) q) = q :=
    Submodule.coe_inclusion (degreeLT_mono n.le_succ) q
  exact (h (derivativeLT k n p)).trans (congrArg derivative (h p).symm)

/-- The derivatives at the levels give the derivative of all polynomials. -/
theorem polynomialEquiv_derivative
    (z : (descend (R := k) (polynomialLevels k) (polynomialInclusion k)).obj A) :
    polynomialEquiv k A (((descendMap (R := k) (polynomialDerivative k)
      (polynomialDerivative_comm k)).app A).hom z) = derivative (polynomialEquiv k A z) := by
  obtain ⟨n, h, p, rfl⟩ := exists_ofLevel_eq (R := k) (H := polynomialLevels k)
    (τ := polynomialInclusion k) A z
  refine (congrArg _ (descendMap_ofLevel (R := k) (hη := polynomialDerivative_comm k) A h p)).trans
    ?_
  exact (polynomialEquiv_ofLevel k A h (derivativeLT k n p)).trans
    (congrArg derivative (polynomialEquiv_ofLevel k A h p).symm)

end Examples

end CategoryTheory.StableSystemCat.DescentTests

end
