import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Simplicial abelian groups with coefficients in the cells of a simplex

For a set `T` of vertices of `Δⁿ` and a simplicial abelian group `N`, the operators into `[n]` that
hit every vertex in `T` are the cells of `Δⁿ` outside the faces opposite those vertices; the
combinations of them with coefficients in `N` form the tensor product, dimension by dimension, of
`N` with the quotient of `ℤ[Δⁿ]` by those faces. For `T` everything this is the suspension of `N`;
for `T` everything but `0` it is an object without homotopy between two suspensions.

## Main definitions and results

* `DerivedGeometry.simplexCells N n T`, with `simplexCells.desc`.
* `DerivedGeometry.simplexCells.face`, `DerivedGeometry.simplexCells.quotient`: the exact sequence.
* `DerivedGeometry.simplexCells.collapse`: the cells of the point.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {n n' : ℕ}

/-- An operator into `[n]` hits every vertex in `T`. -/
def CoversVertices (T : Set (Fin (n + 1))) {d : SimplexCategory} (θ : d ⟶ ⦋n⦌) : Prop :=
  T ⊆ Set.range θ.toOrderHom

theorem CoversVertices.of_comp {T : Set (Fin (n + 1))} {d d' : SimplexCategory} {g : d' ⟶ d}
    {θ : d ⟶ ⦋n⦌} (h : CoversVertices T (g ≫ θ)) : CoversVertices T θ :=
  h.trans (fun _ ⟨i, hi⟩ => ⟨g.toOrderHom i, hi⟩)

namespace simplexCells

variable (N : SimplicialObject AddCommGrpCat.{u}) (T : Set (Fin (n + 1)))

/-- The combinations of cells in one dimension. -/
abbrev Carrier (d : SimplexCategoryᵒᵖ) : Type u :=
  {θ : d.unop ⟶ ⦋n⦌ // CoversVertices T θ} →₀ N.obj d

variable {N T}

open Classical in
/-- A multiple of a cell, zero if the cell lies in one of the faces. -/
def cell {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌) : N.obj d →+ Carrier N T d :=
  if h : CoversVertices T θ then
    Finsupp.singleAddHom (⟨θ, h⟩ : {θ : d.unop ⟶ ⦋n⦌ // CoversVertices T θ})
  else 0

theorem cell_of_covers {d : SimplexCategoryᵒᵖ} {θ : d.unop ⟶ ⦋n⦌} (h : CoversVertices T θ)
    (z : N.obj d) : cell (T := T) θ z = Finsupp.single ⟨θ, h⟩ z := by
  rw [cell, dif_pos h, Finsupp.singleAddHom_apply]

theorem cell_of_not {d : SimplexCategoryᵒᵖ} {θ : d.unop ⟶ ⦋n⦌} (h : ¬CoversVertices T θ) :
    (cell θ : N.obj d →+ Carrier N T d) = 0 := by
  rw [cell, dif_neg h]

theorem carrier_hom_ext {d : SimplexCategoryᵒᵖ} {M : Type*} [AddCommGroup M]
    {f g : Carrier N T d →+ M} (h : ∀ θ, CoversVertices T θ → ∀ z, f (cell θ z) = g (cell θ z)) :
    f = g :=
  Finsupp.addHom_ext fun θ z => by simpa [cell_of_covers θ.2] using h θ.1 θ.2 z

/-- An additive map out of the combinations, given on every operator. -/
def carrierLift {d : SimplexCategoryᵒᵖ} {M : Type*} [AddCommGroup M]
    (F : (d.unop ⟶ ⦋n⦌) → N.obj d →+ M) : Carrier N T d →+ M :=
  Finsupp.liftAddHom fun θ => F θ.1

theorem carrierLift_cell {d : SimplexCategoryᵒᵖ} {M : Type*} [AddCommGroup M]
    (F : (d.unop ⟶ ⦋n⦌) → N.obj d →+ M) (hF : ∀ θ, ¬CoversVertices T θ → F θ = 0)
    (θ : d.unop ⟶ ⦋n⦌) (z : N.obj d) : carrierLift (T := T) F (cell θ z) = F θ z := by
  by_cases h : CoversVertices T θ
  · rw [cell_of_covers h]
    exact Finsupp.liftAddHom_apply_single (fun θ : {θ // CoversVertices T θ} => F θ.1) _ z
  · rw [cell_of_not h, hF θ h, AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply]

theorem cell_comp_eq_zero {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) {θ : d.unop ⟶ ⦋n⦌}
    (h : ¬CoversVertices T θ) :
    ((cell (g.unop ≫ θ)).comp (N.map g).hom : N.obj d →+ Carrier N T e) = 0 := by
  rw [cell_of_not fun h' => h h'.of_comp, AddMonoidHom.zero_comp]

end simplexCells

open simplexCells

variable (N : SimplicialObject AddCommGrpCat.{u})

/-- The tensor product of `N` with the cells of `Δⁿ` outside the faces opposite the vertices in
`T`, dimension by dimension. -/
def simplexCells (n : ℕ) (T : Set (Fin (n + 1))) : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (Carrier N T d)
  map g := AddCommGrpCat.ofHom (carrierLift fun θ => (cell (g.unop ≫ θ)).comp (N.map g).hom)
  map_id d := by
    refine AddCommGrpCat.hom_ext (carrier_hom_ext fun θ _ z => ?_)
    refine (carrierLift_cell _ (fun _ h => cell_comp_eq_zero _ h) θ z).trans ?_
    rw [AddMonoidHom.comp_apply, N.map_id]
    exact congrArg (fun θ => cell θ z) (Category.id_comp θ)
  map_comp {d d' d''} g g' := by
    refine AddCommGrpCat.hom_ext (carrier_hom_ext fun θ _ z => ?_)
    refine (carrierLift_cell _ (fun _ h => cell_comp_eq_zero _ h) θ z).trans ?_
    change _ = carrierLift (fun θ => (cell (g'.unop ≫ θ)).comp (N.map g').hom)
      (carrierLift (fun θ => (cell (g.unop ≫ θ)).comp (N.map g).hom) (cell θ z))
    rw [carrierLift_cell _ (fun _ h => cell_comp_eq_zero g h), AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, carrierLift_cell _ (fun _ h => cell_comp_eq_zero g' h),
      AddMonoidHom.comp_apply, N.map_comp]
    exact congrArg (fun θ => cell θ _) (Category.assoc _ _ θ)

namespace simplexCells

variable {N} {T : Set (Fin (n + 1))} {B : SimplicialObject AddCommGrpCat.{u}}

theorem map_cell {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) (θ : d.unop ⟶ ⦋n⦌) (z : N.obj d) :
    (simplexCells N n T).map g (cell θ z) = cell (g.unop ≫ θ) (N.map g z) :=
  carrierLift_cell _ (fun _ h => cell_comp_eq_zero g h) θ z

/-- The map out of the combinations of cells given on every operator, vanishing on the faces. -/
def desc (F : ∀ d : SimplexCategoryᵒᵖ, (d.unop ⟶ ⦋n⦌) → N.obj d →+ B.obj d)
    (hF : ∀ d θ, ¬CoversVertices T θ → F d θ = 0)
    (hnat : ∀ d e (g : d ⟶ e) θ z, B.map g (F d θ z) = F e (g.unop ≫ θ) (N.map g z)) :
    simplexCells N n T ⟶ B where
  app d := AddCommGrpCat.ofHom (carrierLift (F d))
  naturality d e g := by
    refine AddCommGrpCat.hom_ext (carrier_hom_ext fun θ _ z => ?_)
    refine (congrArg (carrierLift (T := T) (F e)) (map_cell g θ z)).trans ?_
    rw [carrierLift_cell _ (hF e)]
    exact ((congrArg (B.map g) (carrierLift_cell _ (hF d) θ z)).trans (hnat d e g θ z)).symm

theorem desc_cell (F : ∀ d : SimplexCategoryᵒᵖ, (d.unop ⟶ ⦋n⦌) → N.obj d →+ B.obj d)
    (hF : ∀ d θ, ¬CoversVertices T θ → F d θ = 0)
    (hnat : ∀ d e (g : d ⟶ e) θ z, B.map g (F d θ z) = F e (g.unop ≫ θ) (N.map g z))
    {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌) (z : N.obj d) :
    (desc (T := T) F hF hnat).app d (cell θ z) = F d θ z :=
  carrierLift_cell _ (hF d) θ z

theorem hom_ext {f g : simplexCells N n T ⟶ B}
    (h : ∀ d θ, CoversVertices T θ → ∀ z : N.obj d, f.app d (cell θ z) = g.app d (cell θ z)) :
    f = g :=
  NatTrans.ext (funext fun d => AddCommGrpCat.hom_ext (carrier_hom_ext (h d)))

variable (N)

/-- A cell surjects onto `[n]` exactly when its image under the face `0` misses only `0`. -/
theorem coversVertices_comp_δ {d : SimplexCategory} (θ : d ⟶ ⦋n⦌)
    (h : CoversVertices ({0}ᶜ : Set (Fin (n + 2))) (θ ≫ SimplexCategory.δ 0)) :
    CoversVertices Set.univ θ := fun l _ => by
  obtain ⟨i, hi⟩ := h (show l.succ ∈ ({0}ᶜ : Set (Fin (n + 2))) from Fin.succ_ne_zero l)
  exact ⟨i, Fin.succ_injective _ hi⟩

/-- The face `0`, as cells outside the faces opposite the vertices other than `0`. -/
def face (n : ℕ) : simplexCells N n Set.univ ⟶ simplexCells N (n + 1) {0}ᶜ :=
  desc (fun _ θ => cell (θ ≫ SimplexCategory.δ 0))
    (fun _ θ h => cell_of_not fun h' => h (coversVertices_comp_δ θ h'))
    (fun _ _ g θ z => (map_cell g _ z).trans (congrArg (fun θ => cell θ _)
      (Category.assoc g.unop θ _).symm))

/-- The quotient by the face `0`. -/
def quotient (n : ℕ) : simplexCells N (n + 1) {0}ᶜ ⟶ simplexCells N (n + 1) Set.univ :=
  desc (fun _ θ => cell θ)
    (fun _ _ h => cell_of_not fun h' => h ((Set.subset_univ _).trans h'))
    (fun _ _ g θ z => map_cell g θ z)

variable {N}

theorem face_cell {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌) (z : N.obj d) :
    (face N n).app d (cell θ z) = cell (θ ≫ SimplexCategory.δ 0) z :=
  desc_cell _ _ _ θ z

theorem quotient_cell {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n + 1⦌) (z : N.obj d) :
    (quotient N n).app d (cell θ z) = cell θ z :=
  desc_cell _ _ _ θ z

theorem quotient_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((quotient N n).app d) := by
  intro x
  change Carrier N Set.univ d at x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | single θ z => exact ⟨cell θ.1 z, (quotient_cell _ z).trans (cell_of_covers θ.2 z)⟩

open Classical in
/-- The retraction of the face `0`, in one dimension. -/
private def retraction (d : SimplexCategoryᵒᵖ) :
    Carrier N ({0}ᶜ : Set (Fin (n + 2))) d →+ Carrier N (Set.univ : Set (Fin (n + 1))) d :=
  carrierLift fun θ =>
    if 0 ∈ Set.range θ.toOrderHom then 0 else cell (θ ≫ SimplexCategory.σ 0)

theorem not_mem_range_comp_δ {d : SimplexCategory} (θ : d ⟶ ⦋n⦌) :
    0 ∉ Set.range (θ ≫ SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom :=
  fun ⟨i, hi⟩ => Fin.succ_ne_zero (θ.toOrderHom i) hi

private theorem retraction_face {d : SimplexCategoryᵒᵖ}
    (x : Carrier N (Set.univ : Set (Fin (n + 1))) d) :
    retraction d ((face N n).app d x) = x := by
  refine DFunLike.congr_fun (carrier_hom_ext
    (f := (retraction d).comp ((face N n).app d).hom) (g := AddMonoidHom.id _)
    fun θ hθ z => ?_) x
  have h : CoversVertices ({0}ᶜ : Set (Fin (n + 2))) (θ ≫ SimplexCategory.δ 0) := fun l hl => by
    obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 hl
    obtain ⟨i, hi⟩ := hθ (Set.mem_univ l')
    exact ⟨i, congrArg Fin.succ hi⟩
  refine (congrArg (retraction d) (face_cell θ z)).trans ?_
  rw [cell_of_covers h]
  refine (Finsupp.liftAddHom_apply_single _ _ z).trans ?_
  dsimp only
  rw [if_neg (not_mem_range_comp_δ θ)]
  refine congrArg (fun θ => cell θ z) ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (θ ≫ ·) SimplexCategory.δ_comp_σ_self).trans (Category.comp_id θ)

theorem face_injective (d : SimplexCategoryᵒᵖ) : Function.Injective ((face N n).app d) :=
  fun x y h => (retraction_face x).symm.trans ((congrArg (retraction d) h).trans (retraction_face y))

open Classical in
theorem quotient_eq_zero_iff (d : SimplexCategoryᵒᵖ) (x : (simplexCells N (n + 1) {0}ᶜ).obj d) :
    (quotient N n).app d x = 0 ↔ ∃ a, (face N n).app d a = x := by
  let q : Carrier N ({0}ᶜ : Set (Fin (n + 2))) d →+ Carrier N (Set.univ : Set (Fin (n + 2))) d :=
    ((quotient N n).app d).hom
  let ι : Carrier N (Set.univ : Set (Fin (n + 1))) d →+ Carrier N ({0}ᶜ : Set (Fin (n + 2))) d :=
    ((face N n).app d).hom
  constructor
  · intro hx
    refine ⟨retraction d x, ?_⟩
    let s : Carrier N (Set.univ : Set (Fin (n + 2))) d →+
        Carrier N ({0}ᶜ : Set (Fin (n + 2))) d :=
      carrierLift fun θ => cell θ
    have key : ι.comp (retraction d) + s.comp q =
        AddMonoidHom.id _ := carrier_hom_ext fun θ hθ z => by
      change ι (retraction d (cell θ z)) + s (q (cell θ z)) = cell θ z
      rw [show q (cell θ z) = cell θ z from quotient_cell θ z]
      conv_lhs => arg 1; rw [cell_of_covers hθ]
      rw [show retraction d (Finsupp.single ⟨θ, hθ⟩ z) = _ from
        Finsupp.liftAddHom_apply_single _ _ z]
      dsimp only
      by_cases h0 : 0 ∈ Set.range θ.toOrderHom
      · have hu : CoversVertices Set.univ θ := fun l _ => by
          by_cases hl : l = 0
          · exact hl ▸ h0
          · exact hθ hl
        rw [if_pos h0, AddMonoidHom.zero_apply, map_zero, zero_add, cell_of_covers hu]
        exact Finsupp.liftAddHom_apply_single _ _ z
      · rw [if_neg h0, cell_of_not (fun hu => h0 (hu (Set.mem_univ _))), AddMonoidHom.zero_apply,
          map_zero, add_zero, show ι (cell (θ ≫ SimplexCategory.σ 0) z) = _ from face_cell _ z]
        refine congrArg (fun θ => cell θ z) ?_
        ext i : 3
        refine Fin.succAbove_predAbove (p := (0 : Fin (n + 1))) (i := θ.toOrderHom i) ?_
        exact fun h => h0 ⟨i, h⟩
    have h : ι (retraction d x) + s (q x) = x := DFunLike.congr_fun key x
    rwa [show q x = 0 from hx, map_zero, add_zero] at h
  · rintro ⟨a, rfl⟩
    have key : q.comp ι = 0 := carrier_hom_ext fun θ _ z => by
      refine (congrArg q (face_cell θ z)).trans ((quotient_cell _ z).trans ?_)
      rw [cell_of_not fun h => not_mem_range_comp_δ θ (h (Set.mem_univ _))]
      rfl
    exact DFunLike.congr_fun key a

variable (N)

/-- The cells of the point, with coefficients in `N`, are `N`. -/
def collapse : simplexCells N 0 Set.univ ⟶ N :=
  desc (fun _ _ => AddMonoidHom.id _)
    (fun _ _ h => absurd (fun _ _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) h)
    (fun _ _ _ _ _ => rfl)

theorem isMooreEquivalence_collapse : IsMooreEquivalence (collapse N) := by
  refine IsMooreEquivalence.of_bijective fun d => ?_
  let θ₀ : d.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  refine Function.bijective_iff_has_inverse.2 ⟨cell θ₀, fun x => ?_, fun z => ?_⟩
  · refine DFunLike.congr_fun (carrier_hom_ext (f := (cell θ₀).comp ((collapse N).app d).hom)
      (g := AddMonoidHom.id _) fun θ _ z => ?_) x
    refine (congrArg (cell θ₀) (desc_cell _ _ _ θ z)).trans (congrArg (fun θ => cell θ z) ?_)
    exact Limits.IsTerminal.hom_ext SimplexCategory.isTerminalZero _ _
  · exact desc_cell _ _ _ θ₀ z

end simplexCells

end DerivedGeometry

end
