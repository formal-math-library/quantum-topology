import Canon.AlgebraicGeometry.Modules.KaehlerSheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# The dual and the determinant of a sheaf of modules

The dual `M^∨` of a sheaf of modules on a scheme, as the sheaf of compatible families of linear
functionals on its sections, and the determinant of a vector bundle of rank `r`, as its `r`-th
exterior power.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.functionals M U`: the functionals on `M` over `U`.
* `AlgebraicGeometry.Scheme.Modules.dual M`, `AlgebraicGeometry.Scheme.Modules.det M r`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Restriction of sections to a smaller open. -/
abbrev sectionRes (M : X.Modules) {U V : X.Opens} (h : V ≤ U) : Γ(M, U) →+ Γ(M, V) :=
  (M.presheaf.map (homOfLE h).op).hom

/-- Restriction of functions to a smaller open. -/
abbrev resRing {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem sectionRes_sectionRes (M : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(M,
    U)) :
    sectionRes M h' (sectionRes M h x) = sectionRes M (h'.trans h) x := by
  rw [sectionRes, sectionRes, sectionRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem resRing_resRing {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(X, U)) :
    resRing h' (resRing h x) = resRing (h'.trans h) x := by
  rw [resRing, resRing, resRing, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem sectionRes_smul (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) (x : Γ(M, U)) :
    sectionRes M h (r • x) = resRing h r • sectionRes M h x :=
  M.map_smul (homOfLE h) r x

/-- The linear functionals on `M` over `U`: compatible families of `Γ(X, V)`-linear maps
`Γ(M, V) → Γ(X, V)` for the opens `V ⊆ U`. -/
def functionals (M : X.Modules) (U : X.Opens) :
    AddSubgroup (∀ V : {V : X.Opens // V ≤ U}, Γ(M, V.1) →ₗ[Γ(X, V.1)] Γ(X, V.1)) where
  carrier := {φ | ∀ (V W : X.Opens) (hV : V ≤ U) (h : W ≤ V) (m : Γ(M, V)),
    resRing h (φ ⟨V, hV⟩ m) = φ ⟨W, h.trans hV⟩ (sectionRes M h m)}
  add_mem' {φ ψ} hφ hψ V W hV h m := by simp [hφ V W hV h m, hψ V W hV h m]
  zero_mem' V W hV h m := by simp
  neg_mem' {φ} hφ V W hV h m := by simp [hφ V W hV h m]

/-- A function on `U` times a functional. -/
instance functionalsSMul (M : X.Modules) (U : X.Opens) : SMul Γ(X, U) (functionals M U) where
  smul r φ := ⟨fun V => resRing V.2 r • φ.1 V, fun V W hV h m => by
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, φ.2 V W hV h m, resRing_resRing]⟩

theorem functionals_smul_apply {M : X.Modules} {U : X.Opens} (r : Γ(X, U)) (φ : functionals M U)
    (V : {V : X.Opens // V ≤ U}) (m : Γ(M, V.1)) : (r • φ).1 V m = resRing V.2 r * φ.1 V m :=
  rfl

instance functionalsModule (M : X.Modules) (U : X.Opens) :
    Module Γ(X, U) (functionals M U) where
  one_smul φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [functionals_smul_apply]
  mul_smul r s φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [functionals_smul_apply, mul_assoc]
  smul_zero r := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [functionals_smul_apply]
  smul_add r φ ψ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [functionals_smul_apply, mul_add]
  add_smul r s φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [functionals_smul_apply, add_mul]
  zero_smul φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [functionals_smul_apply]

/-- Restriction of functionals to a smaller open. -/
def restrictFunctionals {M : X.Modules} {U U' : X.Opens} (h : U' ≤ U) :
    functionals M U →+ functionals M U' where
  toFun φ := ⟨fun V => φ.1 ⟨V.1, V.2.trans h⟩, fun V W hV hW m => φ.2 V W (hV.trans h) hW m⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of functionals on `M`, as a presheaf of abelian groups. -/
def functionalsAb (M : X.Modules) : TopCat.Presheaf Ab.{u} X where
  obj U := AddCommGrpCat.of (functionals M U.unop)
  map i := AddCommGrpCat.ofHom (restrictFunctionals i.unop.le)

/-- The presheaf of functionals on `M`, as a presheaf of modules. -/
def functionalsPresheaf (M : X.Modules) : X.PresheafOfModules :=
  letI (U : (Opens X)ᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((functionalsAb M).obj U) :=
    inferInstanceAs (Module Γ(X, U.unop) (functionals M U.unop))
  _root_.PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (functionalsAb M)
    fun U U' i r φ => Subtype.ext <| funext fun V => LinearMap.ext fun m => by
      change resRing (V.2.trans i.unop.le) r * φ.1 ⟨V.1, _⟩ m =
        resRing V.2 (X.presheaf.map i r) * φ.1 ⟨V.1, _⟩ m
      congr 1
      exact ConcreteCategory.congr_hom (X.presheaf.map_comp i (homOfLE V.2).op) r

theorem isSheaf_functionalsAb (M : X.Modules) : TopCat.Presheaf.IsSheaf (functionalsAb M) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let O : TopCat.Sheaf CommRingCat.{u} X := ⟨X.presheaf, X.IsSheaf⟩
  have cover : ∀ V : X.Opens, V ≤ iSup U → V ≤ ⨆ i, V ⊓ U i := fun V hV x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hx)
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  have local_eq : ∀ (V : X.Opens), V ≤ iSup U → ∀ x y : Γ(X, V),
      (∀ i, resRing (inf_le_left : V ⊓ U i ≤ V) x = resRing inf_le_left y) → x = y :=
    fun V hV x y h => O.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun i => homOfLE inf_le_left)
      (cover V hV) x y h
  have hs' : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (m : Γ(M, W)),
      (s i).1 ⟨W, hi⟩ m = (s j).1 ⟨W, hj⟩ m := fun i j W hi hj m =>
    LinearMap.congr_fun (congrFun (congrArg Subtype.val (hs i j)) ⟨W, le_inf hi hj⟩) m
  have glue : ∀ (V : {V : X.Opens // V ≤ iSup U}) (m : Γ(M, V.1)), ∃ g : Γ(X, V.1),
      ∀ i, resRing inf_le_left g = (s i).1 ⟨V.1 ⊓ U i, inf_le_right⟩ (sectionRes M inf_le_left m)
          := by
    intro V m
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun i => V.1 ⊓ U i) V.1
      (fun i => homOfLE inf_le_left) (cover _ V.2)
      (fun i => (s i).1 ⟨V.1 ⊓ U i, inf_le_right⟩ (sectionRes M inf_le_left m)) (by
        intro i j
        refine ((s i).2 (V.1 ⊓ U i) _ inf_le_right inf_le_left _).trans ?_
        refine Eq.trans ?_ ((s j).2 (V.1 ⊓ U j) _ inf_le_right inf_le_right _).symm
        rw [sectionRes_sectionRes, sectionRes_sectionRes]
        exact hs' i j _ _ _ _)
    exact ⟨g, hg⟩
  choose g hg using glue
  have hlin : ∀ (V : {V : X.Opens // V ≤ iSup U}), ∀ r : Γ(X, V.1), ∀ m m' : Γ(M, V.1),
      g V (r • m + m') = r * g V m + g V m' := fun V r m m' => by
    refine local_eq _ V.2 _ _ fun i => ?_
    rw [hg, map_add (resRing _), map_mul, hg, hg, map_add, sectionRes_smul, LinearMap.map_add,
      LinearMap.map_smul, smul_eq_mul]
  have hg0 : ∀ V, g V 0 = 0 := fun V => by simpa using hlin V 1 0 0
  refine ⟨⟨fun V =>
      { toFun := g V
        map_add' := fun m m' => by simpa using hlin V 1 m m'
        map_smul' := fun r m => by simpa [hg0] using hlin V r m 0 },
      fun V W hV h m => ?_⟩, fun i => ?_, fun t ht => ?_⟩
  · refine local_eq W (h.trans hV) _ _ fun i => ?_
    change resRing inf_le_left (resRing h (g ⟨V, hV⟩ m)) = resRing inf_le_left (g ⟨W, _⟩
        (sectionRes M h m))
    rw [hg ⟨W, _⟩ (sectionRes M h m) i, sectionRes_sectionRes,
      ← resRing_resRing (inf_le_left : V ⊓ U i ≤ V) (inf_le_inf_right (U i) h) (g ⟨V, hV⟩ m)
        |>.trans (resRing_resRing h inf_le_left _).symm, hg ⟨V, hV⟩ m i,
      (s i).2 (V ⊓ U i) (W ⊓ U i) inf_le_right (inf_le_inf_right _ h), sectionRes_sectionRes]
  · refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    show g ⟨V.1, V.2.trans (le_iSup U i)⟩ m = (s i).1 V m
    refine local_eq V.1 (V.2.trans (le_iSup U i)) _ _ fun j => ?_
    rw [hg ⟨V.1, _⟩ m j, (s i).2 V.1 (V.1 ⊓ U j) V.2 inf_le_left m]
    exact hs' _ _ _ _ _ _
  · refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    refine local_eq V.1 V.2 _ _ fun i => ?_
    show resRing inf_le_left (t.1 V m) = resRing inf_le_left (g V m)
    rw [t.2 V.1 (V.1 ⊓ U i) V.2 inf_le_left m, hg V m i, ← ht i]
    rfl

/-- The dual `M^∨` of a sheaf of modules: over an open `U`, the `O_X`-linear maps from `M|_U` to
`O_U`.

See more: standard notion (dual of a sheaf of modules) -/
def dual (M : X.Modules) : X.Modules where
  val := functionalsPresheaf M
  isSheaf := isSheaf_functionalsAb M

/-- The determinant of a vector bundle of rank `r`: its `r`-th exterior power.

See more: standard notion (determinant of a vector bundle) -/
def det (M : X.Modules) (r : ℕ) : X.Modules :=
  exteriorPower M r

end AlgebraicGeometry.Scheme.Modules

end
