import Canon.CategoryTheory.Monoidal.Tannakian.Gentle
import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalTruncations
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Left-completeness of derived categories of modules

If cohomology takes countable products of complexes of modules to products, the standard
t-structure on the derived category is left-complete: the homotopy limit of a tower whose
transition maps are surjective in cohomology has the limits as its cohomology.

## Main results

* `ComplementaryLemmas.LeftComplete.isLeftComplete`
-/

universe w u

open CategoryTheory Limits Pretriangulated DerivedCategory Triangulated

namespace ComplementaryLemmas.LeftComplete

variable {R : Type u} [Ring R]

/-- The elements of a product of modules are the families of elements. -/
theorem existsUnique_of_isLimit {M : ℕ → ModuleCat.{u} R} {c : Fan M} (hc : IsLimit c)
    (y : ∀ n, M n) : ∃! x : c.pt, ∀ n, (c.proj n).hom x = y n := by
  refine ⟨(Fan.IsLimit.lift hc fun n => ModuleCat.ofHom
    (LinearMap.toSpanSingleton R (M n) (y n))).hom (1 : R), fun n => ?_, fun x hx => ?_⟩
  · have h := Fan.IsLimit.fac hc (fun n => ModuleCat.ofHom
      (LinearMap.toSpanSingleton R (M n) (y n))) n
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)).trans (one_smul R _)
  · have h : ModuleCat.ofHom (LinearMap.toSpanSingleton R c.pt x) =
        Fan.IsLimit.lift hc fun n => ModuleCat.ofHom (LinearMap.toSpanSingleton R (M n) (y n)) := by
      refine Fan.IsLimit.hom_ext hc _ _ fun n => ?_
      rw [Fan.IsLimit.fac]
      ext
      simp [hx]
    exact (one_smul R x).symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R))

/-- A compatible sequence through a given element of a tower of surjections. -/
theorem exists_compatible {M : ℕ → Type*} (p : ∀ n, M (n + 1) → M n)
    (hp : ∀ n, Function.Surjective (p n)) (n : ℕ) (x : M n) :
    ∃ m : ∀ k, M k, m n = x ∧ ∀ k, p k (m (k + 1)) = m k := by
  induction n generalizing M with
  | zero =>
    exact ⟨fun k => Nat.rec x (fun k m => (hp k m).choose) k, rfl, fun k => (hp k _).choose_spec⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih (M := fun k => M (k + 1)) (fun k => p (k + 1))
      (fun k => hp (k + 1)) x
    exact ⟨fun k => Nat.casesOn k (p 0 (m 0)) m, hm, fun k => by cases k; exacts [rfl, h _]⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable (R) in
/-- Cohomology of complexes of modules. -/
noncomputable abbrev coh (i : ℤ) : DerivedCategory (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  homologyFunctor _ i

/-- Truncation keeps the cohomology in high degrees. -/
theorem isIso_map_truncGEπ (X : DerivedCategory (ModuleCat.{u} R)) {n i : ℤ} (hi : n ≤ i) :
    IsIso ((coh R i).map ((TStructure.t.truncGEπ n).app X)) :=
  TStructure.t.isIso_map_truncGEπ _ X fun N hN => by
    have : N.IsLE (n - 1) := hN
    exact isZero_of_isLE N (n - 1) i (by omega)

/-- A map whose truncation is an isomorphism is one in high degrees. -/
theorem isIso_map_of_truncGE {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y) {n i : ℤ}
    (hi : n ≤ i) (h : IsIso ((TStructure.t.truncGE n).map f)) : IsIso ((coh R i).map f) := by
  have h₁ := isIso_map_truncGEπ X hi
  have h₂ := isIso_map_truncGEπ Y hi
  have h₃ := congrArg (coh R i).map ((TStructure.t.truncGEπ n).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have : IsIso ((coh R i).map f ≫ (coh R i).map ((TStructure.t.truncGEπ n).app Y)) := by
    refine h₃ ▸ ?_
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((coh R i).map ((TStructure.t.truncGEπ n).app Y))

/-- A map that is an isomorphism in cohomology in degrees at least `n` has an isomorphism as
truncation. -/
theorem isIso_truncGE_map {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y) {n : ℤ}
    (h : ∀ i, n ≤ i → IsIso ((coh R i).map f)) : IsIso ((TStructure.t.truncGE n).map f) := by
  refine (isIso_iff _ _).2 fun i => ?_
  rcases lt_or_ge i n with hi | hi
  · have h₁ : ((TStructure.t.truncGE n).obj X).IsGE n := TStructure.t.isGE_truncGE_obj X n n
    have h₂ : ((TStructure.t.truncGE n).obj Y).IsGE n := TStructure.t.isGE_truncGE_obj Y n n
    exact ⟨0, (isZero_of_isGE _ n i hi).eq_of_src _ _, (isZero_of_isGE _ n i hi).eq_of_src _ _⟩
  · have h₁ := isIso_map_truncGEπ X hi
    have h₂ := isIso_map_truncGEπ Y hi
    have h₃ := congrArg (coh R i).map ((TStructure.t.truncGEπ n).naturality f)
    rw [Functor.map_comp, Functor.map_comp, Functor.id_map] at h₃
    have := h i hi
    have : IsIso ((coh R i).map ((TStructure.t.truncGEπ n).app X) ≫
        (coh R i).map ((TStructure.t.truncGE n).map f)) := by
      refine h₃ ▸ ?_
      infer_instance
    exact IsIso.of_isIso_comp_left ((coh R i).map ((TStructure.t.truncGEπ n).app X)) _

variable [∀ i, PreservesLimitsOfShape (Discrete ℕ) (coh R i)]
  {Y : ℕ → DerivedCategory (ModuleCat.{u} R)} {P : Fan Y} (hP : IsLimit P)

include hP in
/-- The cohomology of a product of complexes is the product of their cohomologies. -/
theorem existsUnique_homology (i : ℤ) (y : ∀ n, (coh R i).obj (Y n)) :
    ∃! x : (coh R i).obj P.pt, ∀ n, ((coh R i).map (P.proj n)).hom x = y n :=
  existsUnique_of_isLimit (isLimitFanMkObjOfIsLimit (coh R i) _ P.proj hP) y

variable (p : ∀ n, Y (n + 1) ⟶ Y n)

/-- The endomorphism `(yₙ) ↦ (yₙ - p yₙ₊₁)` of a product. -/
noncomputable abbrev oneSubShift : P.pt ⟶ P.pt :=
  Fan.IsLimit.lift hP fun n => P.proj n - P.proj (n + 1) ≫ p n

omit [∀ i, PreservesLimitsOfShape (Discrete ℕ) (coh R i)] in
theorem map_oneSubShift (i : ℤ) (x : (coh R i).obj P.pt) (n : ℕ) :
    ((coh R i).map (P.proj n)).hom (((coh R i).map (oneSubShift hP p)).hom x) =
      ((coh R i).map (P.proj n)).hom x -
        ((coh R i).map (p n)).hom (((coh R i).map (P.proj (n + 1))).hom x) := by
  have h := congrArg (fun f => ((coh R i).map f).hom x)
    (Fan.IsLimit.fac hP (fun n => P.proj n - P.proj (n + 1) ≫ p n) n)
  rwa [Functor.map_comp, Functor.map_sub, Functor.map_comp] at h

/-- If the transition maps are surjective in cohomology, so is `1 - shift`. -/
theorem surjective_oneSubShift (i : ℤ)
    (hp : ∀ n, Function.Surjective ((coh R i).map (p n)).hom) :
    Function.Surjective ((coh R i).map (oneSubShift hP p)).hom := by
  intro t
  let t' n := ((coh R i).map (P.proj n)).hom t
  let m (n : ℕ) : (coh R i).obj (Y n) := Nat.rec 0 (fun n m => (hp n (m - t' n)).choose) n
  obtain ⟨x, hx, -⟩ := existsUnique_homology hP i m
  refine ⟨x, (existsUnique_homology hP i t').unique (fun n => ?_) fun n => rfl⟩
  rw [map_oneSubShift, hx, hx, show ((coh R i).map (p n)).hom (m (n + 1)) = m n - t' n
    from (hp n _).choose_spec, sub_sub_cancel]

variable {L : DerivedCategory (ModuleCat.{u} R)} {ℓ : L ⟶ P.pt} {δ : P.pt ⟶ L⟦(1 : ℤ)⟧}
  (hT : Triangle.mk ℓ (oneSubShift hP p) δ ∈ distTriang _)

include hT in
/-- The homotopy limit of a tower with surjections in cohomology that are bijective from a step on
has the cohomology of the later steps. -/
theorem isIso_map_proj (i : ℤ)
    (hs : ∀ j n, Function.Surjective ((coh R j).map (p n)).hom) (n : ℕ)
    (hi : ∀ m, n ≤ m → Function.Injective ((coh R i).map (p m)).hom) :
    IsIso ((coh R i).map (ℓ ≫ P.proj n)) := by
  have hepi : Epi ((coh R (i - 1)).map (oneSubShift hP p)) :=
    (ModuleCat.epi_iff_surjective _).2 (surjective_oneSubShift hP p _ (hs _))
  have hmono : Mono ((coh R i).map ℓ) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i).2
      ((HomologySequence.epi_homologyMap_mor₂_iff _ hT (i - 1) i).1 hepi)
  have hex := (ShortComplex.moduleCat_exact_iff _).1 (HomologySequence.exact₂ _ hT i)
  have hinj := (ModuleCat.mono_iff_injective _).1 hmono
  have hker (x : (coh R i).obj P.pt) : ((coh R i).map (oneSubShift hP p)).hom x = 0 ↔
      ∀ k, ((coh R i).map (p k)).hom (((coh R i).map (P.proj (k + 1))).hom x) =
        ((coh R i).map (P.proj k)).hom x := by
    refine ⟨fun h k => ?_, fun h => (existsUnique_homology hP i 0).unique (fun k => ?_)
      fun k => map_zero _⟩
    · have := map_oneSubShift hP p i x k
      rw [h, map_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    · rw [map_oneSubShift, h, sub_self]
      rfl
  have hcomp (a : (coh R i).obj L) : ((coh R i).map (ℓ ≫ P.proj n)).hom a =
      ((coh R i).map (P.proj n)).hom (((coh R i).map ℓ).hom a) := by
    rw [Functor.map_comp]
    rfl
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero ((coh R i).map (ℓ ≫ P.proj n)).hom).2 fun a ha => ?_
    have h := (hker (((coh R i).map ℓ).hom a)).1 (by
      have h0 : (coh R i).map ℓ ≫ (coh R i).map (oneSubShift hP p) = 0 := by
        rw [← Functor.map_comp]
        exact (congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans (Functor.map_zero _ _ _)
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) a)
    rw [hcomp] at ha
    refine hinj (((existsUnique_homology hP i 0).unique (fun k => ?_) fun k => map_zero _).trans
      (map_zero _).symm)
    rcases le_total n k with hk | hk
    · induction k, hk using Nat.le_induction with
      | base => exact ha
      | succ k hk ih => exact hi k hk (((h k).trans ih).trans (map_zero _).symm)
    · exact Nat.decreasingInduction (motive := fun k _ => ((coh R i).map (P.proj k)).hom _ = 0)
        (fun k _ hk => by rw [← h k, hk, map_zero]) ha hk
  · obtain ⟨m, hm, h⟩ := exists_compatible (M := fun k => (coh R i).obj (Y k))
      (fun k => ((coh R i).map (p k)).hom) (hs i) n y
    obtain ⟨x, hx, -⟩ := existsUnique_homology hP i m
    obtain ⟨a, ha⟩ := hex x ((hker x).2 fun k => by rw [hx, hx, h])
    exact ⟨a, (hcomp a).trans ((congrArg _ ha).trans ((hx n).trans hm))⟩

/-- The cohomology of the homotopy limit of a tower of truncations. -/
theorem isIso_map_comp_proj (hY : ∀ n : ℕ, TStructure.t.ge (-(n : ℤ)) (Y n))
    (hp : ∀ n : ℕ, IsIso ((TStructure.t.truncGE (-(n : ℤ))).map (p n)))
    (hT : Triangle.mk ℓ (oneSubShift hP p) δ ∈ distTriang _) (n : ℕ) (i : ℤ) (hi : -(n : ℤ) ≤ i) :
    IsIso ((coh R i).map (ℓ ≫ P.proj n)) := by
  have hb (j : ℤ) (m : ℕ) (hj : -(m : ℤ) ≤ j) : Function.Bijective ((coh R j).map (p m)).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 (isIso_map_of_truncGE _ hj (hp m))
  refine isIso_map_proj hP p hT i (fun j m => ?_) n fun m hm => (hb i m (by omega)).1
  rcases lt_or_ge j (-(m : ℤ)) with hj | hj
  · have : (Y m).IsGE (-(m : ℤ)) := ⟨hY m⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_of_isGE (Y m) _ j hj)
    exact fun y => ⟨0, Subsingleton.elim _ _⟩
  · exact (hb j m hj).2

/-- Every complex is the homotopy limit of its truncations. -/
theorem exists_distinguished (X : DerivedCategory (ModuleCat.{u} R))
    {P : Fan fun n : ℕ => (TStructure.t.truncGE (-(n : ℤ))).obj X} (hP : IsLimit P) :
    ∃ δ : P.pt ⟶ X⟦(1 : ℤ)⟧,
      Triangle.mk (Fan.IsLimit.lift hP fun n => (TStructure.t.truncGEπ (-(n : ℤ))).app X)
        (oneSubShift hP fun n => (TStructure.t.natTransTruncGEOfLE (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
          (by omega)).app X) δ ∈ distTriang _ := by
  let p (n : ℕ) := (TStructure.t.natTransTruncGEOfLE (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
    (by omega)).app X
  have hπ (n : ℕ) : (TStructure.t.truncGEπ (-((n + 1 : ℕ) : ℤ))).app X ≫ p n =
    (TStructure.t.truncGEπ (-(n : ℤ))).app X := TStructure.t.π_natTransTruncGEOfLE_app _ _ _ X
  have hp (n : ℕ) : IsIso ((TStructure.t.truncGE (-(n : ℤ))).map (p n)) := by
    refine isIso_truncGE_map _ fun i hi => ?_
    have h₁ := isIso_map_truncGEπ X (show -((n + 1 : ℕ) : ℤ) ≤ i by omega)
    have : IsIso ((coh R i).map ((TStructure.t.truncGEπ (-((n + 1 : ℕ) : ℤ))).app X) ≫
        (coh R i).map (p n)) := by
      rw [← Functor.map_comp, hπ]
      exact isIso_map_truncGEπ X hi
    exact IsIso.of_isIso_comp_left
      ((coh R i).map ((TStructure.t.truncGEπ (-((n + 1 : ℕ) : ℤ))).app X)) _
  obtain ⟨L, ℓ, δ, hT⟩ := distinguished_cocone_triangle₁ (oneSubShift hP p)
  let s := Fan.IsLimit.lift hP fun n => (TStructure.t.truncGEπ (-(n : ℤ))).app X
  have hs (n : ℕ) : s ≫ P.proj n = (TStructure.t.truncGEπ (-(n : ℤ))).app X :=
    Fan.IsLimit.fac hP _ n
  have hs₀ : s ≫ oneSubShift hP p = 0 := Fan.IsLimit.hom_ext hP _ _ fun n => by
    rw [Category.assoc, Fan.IsLimit.fac, Preadditive.comp_sub, ← Category.assoc, hs, hs, hπ,
      sub_self, zero_comp]
  obtain ⟨g, hg⟩ : ∃ g : X ⟶ L, s = g ≫ ℓ := Triangle.coyoneda_exact₂ _ hT s hs₀
  have : IsIso g := by
    refine (isIso_iff _ _).2 fun i => ?_
    have h₁ := isIso_map_comp_proj hP p (fun n => (TStructure.t.isGE_truncGE_obj X _ _).ge) hp hT
      i.natAbs i (by omega)
    have : IsIso ((coh R i).map g ≫ (coh R i).map (ℓ ≫ P.proj i.natAbs)) := by
      rw [← Functor.map_comp, ← Category.assoc, ← hg, hs]
      exact isIso_map_truncGEπ X (by omega)
    exact IsIso.of_isIso_comp_right _ ((coh R i).map (ℓ ≫ P.proj i.natAbs))
  let e : X ≅ L := asIso g
  refine ⟨δ ≫ (shiftFunctor _ (1 : ℤ)).map e.inv, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans hg
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : (δ ≫ (shiftFunctor _ (1 : ℤ)).map e.inv) ≫ (shiftFunctor _ (1 : ℤ)).map e.hom = δ := by
      rw [Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    exact h.trans (Category.id_comp _).symm

/-- **The standard t-structure is left-complete** on the derived category of modules, if cohomology
preserves countable products. -/
theorem isLeftComplete [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} R))] :
    (TStructure.t (C := ModuleCat.{u} R)).IsLeftComplete :=
  ⟨fun X => ⟨_, productIsProduct _, exists_distinguished X (productIsProduct _)⟩,
    fun _ p hY hp _ hP _ _ _ hT n => isIso_truncGE_map _ fun i hi =>
      isIso_map_comp_proj hP p hY hp hT n i hi⟩

end ComplementaryLemmas.LeftComplete
