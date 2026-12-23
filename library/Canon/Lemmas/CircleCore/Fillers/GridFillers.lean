/-
Grids of cells with given faces.
-/
import Canon.Lemmas.CircleCore.Fillers.Chains
import Canon.Lemmas.CircleCore.Fillers.Grids
import Canon.Lemmas.CircleCore.Fillers.Parts
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Grids of cells with given faces

Let `R` be an injectively fibrant diagram of multiple Segal spaces over Segal's category. Then cells
of its grids can be chosen with given faces in one direction and given walls in the others.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toFaces_grids_second`,
  `AdditionalLemmas.CircleCore.rlp_toFaces_grids_parts`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- Faces of an object that come from another category of indices. -/
theorem rlp_toFaces_map {J J' : Type*} [Category.{0} J] [Category.{0} J'] {D : Type*} [Category D]
    {Z : J ⥤ D ⥤ SSet.{u}} (Φ : J' ⥤ J) {c₀ : J'} {ι : Type} {c : ι → J'} (s : ∀ j, c₀ ⟶ c j)
    (h : (monomorphisms (D ⥤ SSet.{u})).rlp (toFaces (Φ ⋙ Z) s)) :
    (monomorphisms (D ⥤ SSet.{u})).rlp (toFaces Z fun j => Φ.map (s j)) := by
  intro A B i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := h i hi
  let v : B ⟶ faces (Φ ⋙ Z) s :=
    faces.lift (fun j => b ≫ faces.proj Z _ j) fun {j j' d} t t' e => by
      rw [Category.assoc, Category.assoc]
      exact congrArg (b ≫ ·) (faces.condition (Z := Z) (s := fun j => Φ.map (s j)) (Φ.map t)
        (Φ.map t') (by rw [← Φ.map_comp, e, Φ.map_comp]))
  have sq' : CommSq a i (toFaces (Φ ⋙ Z) s) v := ⟨faces.hom_ext fun j =>
    congrArg (· ≫ faces.proj Z (fun j => Φ.map (s j)) j) sq.w⟩
  exact ⟨⟨⟨sq'.lift, sq'.fac_left, faces.hom_ext fun j =>
    congrArg (· ≫ faces.proj (Φ ⋙ Z) s j) sq'.fac_right⟩⟩⟩

/-- Injectively fibrant diagrams of diagrams pull back along equivalences. -/
theorem isInjectivelyFibrant_uncurry_comp {J J' : Type*} [Category.{0} J] [Category.{0} J']
    {D : Type*} [Category* D] {Z : J ⥤ D ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z)) (e : J' ≌ J) :
    IsInjectivelyFibrant (Functor.uncurry.obj (e.functor ⋙ Z)) :=
  isInjectivelyFibrant_of_iso (isInjectivelyFibrant_comp hZ (e.prod .refl))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The indices of grids with the second direction in front. -/
def secondFront : SimplexCategoryᵒᵖ × SegalGamma × SimplexCategoryᵒᵖ ≌
    SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
  (Prod.braiding _ _).trans (prod.associativity _ _ _)

/-- The indices of grids with the first direction in front. -/
def firstFront : SimplexCategoryᵒᵖ × SegalGamma × SimplexCategoryᵒᵖ ≌
    SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ where
  functor :=
    { obj x := (x.2.1, x.1, x.2.2)
      map f := f.2.1 ×ₘ f.1 ×ₘ f.2.2 }
  inverse :=
    { obj x := (x.2.1, x.1, x.2.2)
      map f := f.2.1 ×ₘ f.1 ×ₘ f.2.2 }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

theorem grids_map_second (m : SegalGamma) (a : SimplexCategoryᵒᵖ) {b b' : SimplexCategoryᵒᵖ}
    (φ : b ⟶ b') : (grids R).map (𝟙 m ×ₘ 𝟙 a ×ₘ φ) = ((R.obj m).curry.obj a).curry.map φ := by
  have h : (curryMap (R.map (𝟙 m))).app a ≫ (R.obj m).curry.map (𝟙 a) = 𝟙 _ := by
    rw [R.map_id, curryMap_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  change (curryMap ((curryMap (R.map (𝟙 m))).app a ≫ (R.obj m).curry.map (𝟙 a))).app b ≫ _ = _
  rw [h, curryMap_id]
  exact Category.id_comp _

theorem grids_map_first (m : SegalGamma) {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a')
    (b : SimplexCategoryᵒᵖ) :
    (grids R).map (𝟙 m ×ₘ φ ×ₘ 𝟙 b) = (curryMap ((R.obj m).curry.map φ)).app b := by
  have h : (curryMap (R.map (𝟙 m))).app a ≫ (R.obj m).curry.map φ = (R.obj m).curry.map φ := by
    rw [R.map_id, curryMap_id]
    exact Category.id_comp _
  change (curryMap ((curryMap (R.map (𝟙 m))).app a ≫ (R.obj m).curry.map φ)).app b ≫
    ((R.obj m).curry.obj a').curry.map (𝟙 b) = _
  rw [h, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

theorem isSegalSpace_second (hS : ∀ m, IsNUpleSegal (R.obj m))
    (e : (SegalGamma × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ) :
    IsSegalSpace ((alongFirst (secondFront.functor ⋙ grids R)).flip.obj e) := by
  let F : SimplexCategory ⥤ (Fin (n + 2) → SimplexCategory) :=
    (Prod.sectL _ e.2.unop ⋙ consFunctor n) ⋙ Prod.sectR e.1.2.unop _ ⋙ consFunctor (n + 1)
  have hF : sliceFunctor 1 (F.obj ⦋0⦌) = F :=
    Functor.pi_ext _ _ (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have h := hS e.1.1 1 (F.obj ⦋0⦌)
  rw [slice, hF] at h
  let I : F.op ⋙ R.obj e.1.1 ≅ (alongFirst (secondFront.functor ⋙ grids R)).flip.obj e :=
    NatIso.ofComponents (fun b => Iso.refl ((R.obj e.1.1).obj (op (F.obj b.unop)))) fun φ =>
      (Category.comp_id _).trans (Eq.trans
        (congrArg (fun t => t.app e.2) (grids_map_second (R := R) e.1.1 e.1.2 φ).symm)
          (Category.id_comp _).symm)
  exact h.of_iso I

theorem isSegalSpace_first (hS : ∀ m, IsNUpleSegal (R.obj m))
    (e : (SegalGamma × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ) :
    IsSegalSpace ((alongFirst (firstFront.functor ⋙ grids R)).flip.obj e) := by
  let F : SimplexCategory ⥤ (Fin (n + 2) → SimplexCategory) :=
    Prod.sectL _ ((consFunctor n).obj (e.1.2.unop, e.2.unop)) ⋙ consFunctor (n + 1)
  have hF : sliceFunctor 0 (F.obj ⦋0⦌) = F := Functor.pi_ext _ _ (Fin.cases rfl fun _ => rfl)
  have h := hS e.1.1 0 (F.obj ⦋0⦌)
  rw [slice, hF] at h
  let I : F.op ⋙ R.obj e.1.1 ≅ (alongFirst (firstFront.functor ⋙ grids R)).flip.obj e :=
    NatIso.ofComponents (fun b => Iso.refl ((R.obj e.1.1).obj (op (F.obj b.unop)))) fun φ =>
      (Category.comp_id _).trans (Eq.trans
        (congrArg (fun t => t.app e.2) (grids_map_first (R := R) e.1.1 φ e.1.2).symm)
          (Category.id_comp _).symm)
  exact h.of_iso I

section Second

variable {m : SegalGamma} {a b : SimplexCategoryᵒᵖ} {ι : Type} {e : ι → SimplexCategoryᵒᵖ}
  {t : ∀ j, b ⟶ e j} {N : ℕ} {v : ι → Fin (N + 2)}

/-- Cells with given faces `t` in the second direction and given walls in the others. -/
theorem rlp_toFaces_secondFront (h : (monomorphisms _).rlp
      (toFaces (alongFirst (secondFront.functor ⋙ grids R)) t))
    {κ : Type} {q : κ → SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (r : ∀ k, (m, a, b) ⟶ q k) (W : ∀ {x}, ((m, a) ⟶ x) → Prop)
    (hr : ∀ {x} (f : (m, a, b) ⟶ x), (∃ k, ∃ t : q k ⟶ x, r k ≫ t = f) ↔
      (∃ j, ∃ g : e j ⟶ x.2.2, t j ≫ g = f.2.2) ∨ W (f.1 ×ₘ f.2.1)) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) r) := by
  let r' (k : κ) : (b, m, a) ⟶ ((q k).2.2, (q k).1, (q k).2.1) :=
    (r k).2.2 ×ₘ (r k).1 ×ₘ (r k).2.1
  have key : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (secondFront.functor ⋙ grids R) r') := by
    refine rlp_toFaces_walls h r' W fun {x} f => ?_
    refine Iff.trans ⟨?_, ?_⟩ (hr (x := (x.2.1, x.2.2, x.1)) (f.2.1 ×ₘ f.2.2 ×ₘ f.1))
    · rintro ⟨k, t, rfl⟩
      exact ⟨k, t.2.1 ×ₘ t.2.2 ×ₘ t.1, rfl⟩
    · rintro ⟨k, t, h⟩
      exact ⟨k, t.2.2 ×ₘ t.1 ×ₘ t.2.1, Prod.ext (congrArg (fun g => g.2.2) h)
        (Prod.ext (congrArg (fun g => g.1) h) (congrArg (fun g => g.2.1) h))⟩
  exact rlp_toFaces_map secondFront.functor r' key

/-- **Cells with given faces in the second direction** and given walls in the first one. -/
theorem rlp_toFaces_grids_second (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hS : ∀ m, IsNUpleSegal (R.obj m)) (h₀ : ∃ j, v j = 0) (h₁ : ∃ j, v j = Fin.last _)
    {p : Fin (N + 2)} (hp : ∀ j, v j ≠ p) {κ : Type}
    {q : κ → SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (r : ∀ k, (m, a, op ⦋N + 1⦌) ⟶ q k) (W : ∀ {x}, ((m, a) ⟶ x) → Prop)
    (hr : ∀ {x} (f : (m, a, op ⦋N + 1⦌) ⟶ x), (∃ k, ∃ t : q k ⟶ x, r k ≫ t = f) ↔
      (∃ j, ∃ t : op ⦋N⦌ ⟶ x.2.2, opposite v j ≫ t = f.2.2) ∨ W (f.1 ×ₘ f.2.1)) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) r) :=
  rlp_toFaces_secondFront (rlp_toFaces_opposite (isInjectivelyFibrant_alongFirst
    (isInjectivelyFibrant_uncurry_comp (isInjectivelyFibrant_grids hR) secondFront))
      (isSegalSpace_second hS) h₀ h₁ hp) r W hr

/-- Cells with given faces `t` in the first direction and given walls in the others. -/
theorem rlp_toFaces_firstFront (h : (monomorphisms _).rlp
      (toFaces (alongFirst (firstFront.functor ⋙ grids R)) t))
    {κ : Type} {q : κ → SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (r : ∀ k, (m, b, a) ⟶ q k) (W : ∀ {x}, ((m, a) ⟶ x) → Prop)
    (hr : ∀ {x} (f : (m, b, a) ⟶ x), (∃ k, ∃ t : q k ⟶ x, r k ≫ t = f) ↔
      (∃ j, ∃ g : e j ⟶ x.2.1, t j ≫ g = f.2.1) ∨ W (f.1 ×ₘ f.2.2)) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) r) := by
  let r' (k : κ) : (b, m, a) ⟶ ((q k).2.1, (q k).1, (q k).2.2) :=
    (r k).2.1 ×ₘ (r k).1 ×ₘ (r k).2.2
  have key : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (firstFront.functor ⋙ grids R) r') := by
    refine rlp_toFaces_walls h r' W fun {x} f => ?_
    refine Iff.trans ⟨?_, ?_⟩ (hr (x := (x.2.1, x.1, x.2.2)) (f.2.1 ×ₘ f.1 ×ₘ f.2.2))
    · rintro ⟨k, t, rfl⟩
      exact ⟨k, t.2.1 ×ₘ t.1 ×ₘ t.2.2, rfl⟩
    · rintro ⟨k, t, h⟩
      exact ⟨k, t.2.1 ×ₘ t.1 ×ₘ t.2.2, Prod.ext (congrArg (fun g => g.2.1) h)
        (Prod.ext (congrArg (fun g => g.1) h) (congrArg (fun g => g.2.2) h))⟩
  exact rlp_toFaces_map firstFront.functor r' key

end Second

theorem grids_map_label {m m' : SegalGamma} (γ : m ⟶ m') (a b : SimplexCategoryᵒᵖ) :
    (grids R).map (γ ×ₘ 𝟙 a ×ₘ 𝟙 b) = (curryMap ((curryMap (R.map γ)).app a)).app b := by
  have h : (curryMap (R.map γ)).app a ≫ (R.obj m').curry.map (𝟙 a) =
      (curryMap (R.map γ)).app a := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  change (curryMap ((curryMap (R.map γ)).app a ≫ (R.obj m').curry.map (𝟙 a))).app b ≫
    ((R.obj m').curry.obj a).curry.map (𝟙 b) = _
  rw [h, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- **Cells over a finite pointed set with given parts** and given walls. -/
theorem rlp_toFaces_grids_parts {m : SegalGamma} {a b : SimplexCategoryᵒᵖ} {ι : Type}
    {k : ι → SegalGamma} {φ : ∀ i, m ⟶ k i} (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (hφ : ∀ i, Function.Surjective (φ i).hom.toFun)
    (hφ' : ∀ i j x, i ≠ j → (φ i).hom.toFun x = 0 ∨ (φ j).hom.toFun x = 0)
    (h : ∀ K, IsWeakEquivalence (Pi.lift fun i => (R.map (φ i)).app K)) {κ : Type}
    {q : κ → SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (r : ∀ k, (m, a, b) ⟶ q k) (W : ∀ {x}, ((a, b) ⟶ x) → Prop)
    (hr : ∀ {x} (f : (m, a, b) ⟶ x), (∃ k, ∃ t : q k ⟶ x, r k ≫ t = f) ↔
      (∃ i, ∃ t : k i ⟶ x.1, φ i ≫ t = f.1) ∨ W f.2) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) r) := by
  have key := rlp_toFaces_parts (isInjectivelyFibrant_alongFirst (isInjectivelyFibrant_grids hR))
    (fun e L => h₀ (op ((consFunctor (n + 1)).obj
      (e.1.1.unop, (consFunctor n).obj (e.1.2.unop, e.2.unop)))) L) hφ hφ' fun e => ?_
  · exact rlp_toFaces_walls key r W hr
  · have h' : (fun i => ((alongFirst (grids R)).map (φ i)).app e) = fun i => (R.map (φ i)).app
        (op ((consFunctor (n + 1)).obj (e.1.1.unop, (consFunctor n).obj (e.1.2.unop, e.2.unop)))) :=
      funext fun i => congrArg (fun t => t.app e.2) (grids_map_label (R := R) (φ i) e.1.1 e.1.2)
    rw [h']
    exact h _

end AdditionalLemmas.CircleCore

end
