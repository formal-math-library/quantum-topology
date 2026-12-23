import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Pi
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The Čech system of a module on a product over an open of the second factor

For opens `pos S` of the first factor indexed by finite sets of indices, monotonically on the
non-empty ones, and an open `V` of the second one, a module gives the system of the sums of its
values on `pos S × V`, modules over the functions on `V`, with the zero module at the empty set.  These are
the systems whose alternating Čech complexes compute the pushforward along the second projection.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.cechSystem`: the system, exact at every set.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)
  (V : Q)

variable (X Y) in
/-- The functions on `V` as functions on `U × V`. -/
abbrev sndRing (U : P) : Y.ring V →+* (X.prod Y).ring (U, V) :=
  (Algebra.TensorProduct.includeRight : Y.ring V →ₐ[ℂ] X.ring U ⊗[ℂ] Y.ring V).toRingHom

/-- The value at `U × V` as a module over the functions on `V`. -/
abbrev sndValue (U : P) : (X.prod Y).Modules ⥤ ModuleCat.{0} (Y.ring V) :=
  totFunctor (X := X.prod Y) (U, V) ⋙ ModuleCat.restrictScalars (sndRing X Y V U)

/-- The value of the system of a module at a set. -/
abbrev cechValue (M : (X.prod Y).Modules) (S : Finset ι) : ModuleCat.{0} (Y.ring V) :=
  ModuleCat.of (Y.ring V) (∀ _ : PLift S.Nonempty, ↑((sndValue (X := X) V (pos S)).obj M))

variable {pos V} in
/-- The component of a value of the system at a non-empty set. -/
def valueAt {M : (X.prod Y).Modules} {S : Finset ι} (x : cechValue (X := X) pos V M S)
    (hS : S.Nonempty) : Tot M (pos S, V) :=
  x ⟨hS⟩

variable {pos V} in
theorem valueAt_ext {M : (X.prod Y).Modules} {S : Finset ι} {x y : cechValue (X := X) pos V M S}
    (h : ∀ hS, valueAt x hS = valueAt y hS) : x = y :=
  funext fun hS => h hS.down

include hpos in
theorem pair_le {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T) :
    ((pos S, V) : P × Q) ≤ (pos T, V) :=
  ⟨hpos hS h, le_rfl⟩

/-- The transition maps of the system. -/
def cechTrans (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T) :
    cechValue (X := X) pos V M S ⟶ cechValue (X := X) pos V M T :=
  ModuleCat.ofHom (LinearMap.pi fun hT =>
    open scoped Classical in
    if hS : S.Nonempty then
      { toFun := fun x => totRes M (pair_le pos hpos V hS h) (valueAt x hS)
        map_add' := fun x y => map_add _ _ _
        map_smul' := fun r x => by
          show totRes M (pair_le pos hpos V hS h)
              (sndRing X Y V (pos S) r • valueAt x hS) =
            sndRing X Y V (pos T) r •
              totRes M (pair_le pos hpos V hS h) (valueAt x hS)
          rw [LinearMap.map_smulₛₗ]
          congr 1
          show Algebra.TensorProduct.map (X.res (hpos hS h)) (Y.res le_rfl) (1 ⊗ₜ[ℂ] r) =
            1 ⊗ₜ[ℂ] r
          rw [Algebra.TensorProduct.map_tmul, map_one, Y.res_self] }
    else 0)

theorem cechTrans_apply (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty)
    (hT : T.Nonempty) (x : cechValue (X := X) pos V M S) :
    valueAt (cechTrans pos hpos V M h x) hT =
      totRes M (pair_le pos hpos V hS h) (valueAt x hS) := by
  simp [cechTrans, valueAt, hS]
  rfl

theorem cechTrans_apply_of_empty (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T)
    (hS : ¬S.Nonempty) (hT : T.Nonempty) (x : cechValue (X := X) pos V M S) :
    valueAt (cechTrans pos hpos V M h x) hT = 0 := by
  simp [cechTrans, valueAt, hS]
  rfl

/-- The system of a module. -/
def cechSystemObj (M : (X.prod Y).Modules) : Finset ι ⥤ ModuleCat.{0} (Y.ring V) where
  obj := cechValue (X := X) pos V M
  map h := cechTrans pos hpos V M (leOfHom h)
  map_id S := ModuleCat.hom_ext <| LinearMap.ext fun x => valueAt_ext fun hS =>
    (cechTrans_apply pos hpos V M _ hS hS x).trans (totRes_self _)
  map_comp {S T W} h h' := ModuleCat.hom_ext <| LinearMap.ext fun x => valueAt_ext fun hW => by
    show valueAt (cechTrans pos hpos V M _ x) hW =
      valueAt (cechTrans pos hpos V M (leOfHom h') (cechTrans pos hpos V M (leOfHom h) x)) hW
    by_cases hT : T.Nonempty
    · rw [cechTrans_apply pos hpos V M (leOfHom h') hT hW]
      by_cases hS : S.Nonempty
      · rw [cechTrans_apply pos hpos V M _ hS hW, cechTrans_apply pos hpos V M _ hS hT,
          totRes_trans]
      · rw [cechTrans_apply_of_empty pos hpos V M _ hS hW,
          cechTrans_apply_of_empty pos hpos V M _ hS hT, map_zero]
    · have hS : ¬S.Nonempty := fun hS => hT (hS.mono (leOfHom h))
      rw [cechTrans_apply_of_empty pos hpos V M _ hS hW,
        cechTrans_apply_of_empty pos hpos V M _ hT hW]

/-- The map of the values induced by a map of modules. -/
def cechMap {M N : (X.prod Y).Modules} (φ : M ⟶ N) (S : Finset ι) :
    cechValue (X := X) pos V M S ⟶ cechValue (X := X) pos V N S :=
  ModuleCat.ofHom (LinearMap.pi fun h =>
    ((sndValue (X := X) V (pos S)).map φ).hom ∘ₗ LinearMap.proj h)

theorem valueAt_cechMap {M N : (X.prod Y).Modules} (φ : M ⟶ N) {S : Finset ι} (hS : S.Nonempty)
    (x : cechValue (X := X) pos V M S) :
    valueAt (cechMap pos V φ S x) hS = totMap (pos S, V) φ (valueAt x hS) :=
  rfl

/-- **The Čech system**, functorial in the module. -/
def cechSystem : (X.prod Y).Modules ⥤ Finset ι ⥤ ModuleCat.{0} (Y.ring V) where
  obj := cechSystemObj pos hpos V
  map {M N} φ :=
    { app := cechMap pos V φ
      naturality := fun S T h =>
        ModuleCat.hom_ext <| LinearMap.ext fun x => valueAt_ext fun hT => by
        show valueAt (cechMap pos V φ T (cechTrans pos hpos V M (leOfHom h) x)) hT =
          valueAt (cechTrans pos hpos V N (leOfHom h) (cechMap pos V φ S x)) hT
        rw [valueAt_cechMap]
        by_cases hS : S.Nonempty
        · erw [cechTrans_apply pos hpos V M _ hS hT, cechTrans_apply pos hpos V N _ hS hT,
            valueAt_cechMap]
          exact totRes_totMap _ φ _
        · erw [cechTrans_apply_of_empty pos hpos V M _ hS hT,
            cechTrans_apply_of_empty pos hpos V N _ hS hT, map_zero] }
  map_id M := NatTrans.ext <| funext fun S => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    funext fun h => DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom ((sndValue (X := X) V (pos S)).map_id M)) (x h)
  map_comp φ ψ := NatTrans.ext <| funext fun S => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    funext fun h => DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom ((sndValue (X := X) V (pos S)).map_comp φ ψ)) (x h)

instance : (cechSystem (X := X) (Y := Y) pos hpos V).Additive where
  map_add {_ _ φ ψ} := NatTrans.ext <| funext fun S => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    funext fun h => DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom ((sndValue (X := X) V (pos S)).map_add (f := φ) (g := ψ))) (x h)

/-- The system is exact at every set. -/
theorem exact_map_cechSystem_app (S : Finset ι) (E : ShortComplex (X.prod Y).Modules)
    (h : E.Exact) :
    (E.map (cechSystem (X := X) (Y := Y) pos hpos V ⋙
      (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  have hex (hS : PLift S.Nonempty) := (ShortComplex.moduleCat_exact_iff _).1
    (exact_map_totFunctor (pos S, V) E h) (y hS) (congrFun hy hS)
  choose x hx using hex
  exact ⟨x, funext hx⟩

instance (S : Finset ι) : PreservesFiniteLimits (cechSystem (X := X) (Y := Y) pos hpos V ⋙
    (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S) :=
  by
    have := ((Functor.exact_tfae (cechSystem (X := X) (Y := Y) pos hpos V ⋙
      (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S)).out 1 3).mp
        (exact_map_cechSystem_app pos hpos V S)
    exact this.1

instance (S : Finset ι) : PreservesFiniteColimits (cechSystem (X := X) (Y := Y) pos hpos V ⋙
    (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S) :=
  by
    have := ((Functor.exact_tfae (cechSystem (X := X) (Y := Y) pos hpos V ⋙
      (evaluation (Finset ι) (ModuleCat.{0} (Y.ring V))).obj S)).out 1 3).mp
        (exact_map_cechSystem_app pos hpos V S)
    exact this.2

end AlgebraicGeometry.GradedRingDiagram
