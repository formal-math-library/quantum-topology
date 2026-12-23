import Canon.AlgebraicTopology.Quasicategory.Operad.Localization
import Canon.AlgebraicTopology.Quasicategory.Operad.Localization.Sanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Localization

/-- `max : Δ¹ × Δ¹ ⟶ Δ¹`, vertexwise supremum of the two monotone maps to `Fin 2`. -/
def maxMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (stdSimplex.objEquiv x.1).toOrderHom i ⊔ (stdSimplex.objEquiv x.2).toOrderHom i,
      fun _ _ h => sup_le_sup ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

theorem maxMap_const_zero {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ maxMap = f := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (f.app (op ⦋d⦌) y) i ⊔ (0 : Fin 2) = (f.app (op ⦋d⦌) y) i
  generalize (f.app _ y) i = a
  revert a; decide

theorem maxMap_const_one {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ maxMap =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (f.app _ y) i ⊔ 1 = 1
  generalize (f.app _ y) i = a
  revert a; decide

theorem maxMap_one_const {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) f ≫ maxMap =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change 1 ⊔ (f.app _ y) i = 1
  generalize (f.app _ y) i = a
  revert a; decide

/-- Degenerate edges are equivalences. -/
theorem isEquivalenceEdge_degenerate {X : SSet.{u}} (x : X _⦋0⦌) :
    IsEquivalenceEdge (X.map (SimplexCategory.σ 0).op x) := by
  unfold IsEquivalenceEdge
  have key : ∀ {A B : Arrow (Truncated.HomotopyCategory ((truncation 2).obj X))},
      A = B → IsIso B.hom → IsIso A.hom := by
    rintro _ _ rfl h; exact h
  refine key (Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' (X.map (SimplexCategory.σ 0).op x)).toTruncated
    (Truncated.Edge.id (X := (truncation 2).obj X) x) rfl) ?_
  dsimp only [Arrow.mk_hom]
  have h1 := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) x
  erw [h1]
  exact IsIso.id _

/-- The image of the unique edge of `Δ⁰` under any `Δ⁰ ⟶ Y` is an equivalence. -/
theorem isEquivalenceEdge_app_of_point {Y : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ Y)
    (e : (Δ[0] : SSet.{u}) _⦋1⦌) : IsEquivalenceEdge (g.app _ e) := by
  have he : e = (Δ[0] : SSet.{u}).map (SimplexCategory.σ 0).op (stdSimplex.obj₀Equiv.symm 0) :=
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  rw [he]
  rw [NatTrans.naturality_apply]
  exact isEquivalenceEdge_degenerate _

/-- The total space `N(Fin∗) × Δ¹`. -/
abbrev total : SSet.{u} := finPointedNerve.{u} ⊗ Δ[1]

/-- The projection `p : N(Fin∗) × Δ¹ ⟶ N(Fin∗)`; every fibre is `Δ¹`. -/
abbrev proj : total.{u} ⟶ finPointedNerve.{u} := fst _ _

/-- The `Δ¹`-coordinate of the fibre over `X`. -/
abbrev coord (X : finPointedNerve.{u} _⦋0⦌) : fiber proj X ⟶ Δ[1] :=
  pullback.fst _ _ ≫ snd _ _

theorem comp_base {Y : SSet.{u}} (X : finPointedNerve.{u} _⦋0⦌) (g : Y ⟶ fiber proj X) :
    g ≫ pullback.fst _ _ ≫ fst _ _ = const X := by
  rw [pullback.condition, comp_const, comp_const]

/-- Maps into the fibre over `X` agree once their `Δ¹`-coordinates do. -/
theorem fiber_ext {Y : SSet.{u}} {X : finPointedNerve.{u} _⦋0⦌} (g h : Y ⟶ fiber proj X)
    (hs : g ≫ coord X = h ≫ coord X) : g = h := by
  refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, Category.assoc, comp_base, comp_base]
  · simpa only [Category.assoc] using hs

/-- The terminal object `(X, 1)` of the fibre `C_X ≅ Δ¹`. -/
def topVertex (X : finPointedNerve.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ fiber proj X :=
  pullback.lift (lift (const X) (const (stdSimplex.obj₀Equiv.symm 1))) (𝟙 _)
    (by rw [lift_fst, Category.id_comp])

theorem topVertex_coord (X : finPointedNerve.{u} _⦋0⦌) :
    topVertex X ≫ coord X = const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [topVertex, coord, pullback.lift_fst_assoc, lift_snd]

/-- The reflection `L_X : C_X ⟶ C_X` onto the terminal object `1`. -/
def reflector (X : finPointedNerve.{u} _⦋0⦌) : fiber proj X ⟶ fiber proj X :=
  stdSimplex.isTerminalObj₀.from _ ≫ topVertex X

/-- The unit `α : id → L_X`, `(c, t) ↦ max(c, t)` in the `Δ¹`-coordinate. -/
def unitHtpy (X : finPointedNerve.{u} _⦋0⦌) : fiber proj X ⊗ Δ[1] ⟶ fiber proj X :=
  pullback.lift (lift (fst _ _ ≫ pullback.fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ coord X) (snd _ _) ≫
      maxMap)) (fst _ _ ≫ pullback.snd _ _)
    (by simp only [lift_fst, Category.assoc, pullback.condition])

theorem unitHtpy_coord (X : finPointedNerve.{u} _⦋0⦌) :
    unitHtpy X ≫ coord X = lift (fst _ _ ≫ coord X) (snd _ _) ≫ maxMap :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

theorem unitHtpy_const (X : finPointedNerve.{u} _⦋0⦌) (c : (fiber proj X) _⦋0⦌) :
    lift (const ((reflector X).app _ c)) (𝟙 Δ[1]) ≫ unitHtpy X =
      stdSimplex.isTerminalObj₀.from _ ≫ topVertex X := by
  refine fiber_ext _ _ ?_
  rw [Category.assoc, Category.assoc, unitHtpy_coord, topVertex_coord, comp_lift_assoc,
    lift_fst_assoc, lift_snd, ← const_comp c (reflector X), Category.assoc, reflector,
    Category.assoc, topVertex_coord, comp_const, comp_const, maxMap_one_const,
    comp_const]

/-- The reflection of every fibre `C_X ≅ Δ¹` of `N(Fin∗) × Δ¹ ⟶ N(Fin∗)` onto its terminal
object `1`: `L_X` is constant at `1` and `α_c : c → 1` is `max(c, -)`. A localization that is
not an equivalence (HTT Proposition 5.2.7.4; Lurie, Higher Algebra, Definition 2.2.1.6).
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
def terminalReflection :
    FibrewiseLocalization (𝟙 finPointedNerve.{u}) (proj.{u}) where
  functor X _ := reflector X
  unit X _ := unitHtpy X
  unit_zero X _ := by
    refine fiber_ext _ _ ?_
    simp only [Category.assoc, unitHtpy_coord, comp_lift_assoc, lift_fst_assoc, Category.id_comp,
      lift_snd, maxMap_const_zero]
  unit_one X _ := by
    refine fiber_ext _ _ ?_
    simp only [Category.assoc, unitHtpy_coord, comp_lift_assoc, lift_fst_assoc, Category.id_comp,
      lift_snd, maxMap_const_one, reflector, topVertex_coord, comp_const]
  isEquivalence_functor_unit X _ c := by
    rw [reflector, NatTrans.comp_app, types_comp_apply]
    exact isEquivalenceEdge_app_of_point _ _
  isEquivalence_unit_functor X _ c := by
    rw [unitHtpy_const, yonedaEquiv_comp]
    exact isEquivalenceEdge_app_of_point _ _

/-- The initial object `(X, 0)` of the fibre `C_X ≅ Δ¹`. -/
def bottomVertex (X : finPointedNerve.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ fiber proj X :=
  pullback.lift (lift (const X) (const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _)
    (by rw [lift_fst, Category.id_comp])

theorem bottomVertex_coord (X : finPointedNerve.{u} _⦋0⦌) :
    bottomVertex X ≫ coord X = const (stdSimplex.obj₀Equiv.symm 0) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- Non-degeneracy: `L_X` is not the identity of `C_X` (it moves `(X, 0)` to `(X, 1)`). -/
theorem reflector_ne_id (X : finPointedNerve.{u} _⦋0⦌) : reflector X ≠ 𝟙 _ := by
  intro h
  have h1 : bottomVertex X ≫ reflector X ≫ coord X = const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [reflector, Category.assoc, topVertex_coord, comp_const, comp_const]
  rw [h, Category.id_comp, bottomVertex_coord] at h1
  have h2 := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    stdSimplex.obj₀Equiv (φ.app _ (stdSimplex.obj₀Equiv.symm 0))) h1
  change (0 : Fin 2) = 1 at h2
  exact absurd h2 (by decide)

/-- The localization `terminalReflection` is not the identity localization. -/
theorem terminalReflection_functor_ne_id (X : finPointedNerve.{u} _⦋0⦌)
    (hX : NatTrans.app (𝟙 finPointedNerve.{u}) _ X = finStarVertex 1) :
    terminalReflection.functor X hX ≠ 𝟙 _ :=
  reflector_ne_id X

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Localization
