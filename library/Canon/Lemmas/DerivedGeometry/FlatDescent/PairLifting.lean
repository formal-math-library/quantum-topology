import Canon.Lemmas.DerivedGeometry.FlatDescent.SimplicialComplexLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Lifting pairs of maps against a quasi-isomorphism

Let `Φ : C ⟶ C'` be a chain map of fillable complexes of simplicial abelian groups that induces
isomorphisms on the homology of vertices, `ι : B' ⟶ B` a monomorphism and `U ⊆ B` simplicial
subset along which maps lift against Kan fibrations.  The pairs of maps `B ⟶ C'` and `B' ⟶ C`
that agree along `ι` extend from `U`, and those that vanish on `U` form an acyclic complex.

## Main results

* `DerivedGeometry.exists_pair_extension`;
* `DerivedGeometry.exists_pair_primitive`.
-/

universe u

open CategoryTheory Simplicial SSet HomotopicalAlgebra MorphismProperty Opposite
open SSet.modelCategoryQuillen

namespace DerivedGeometry

/-- Maps into a simplicial abelian group that fills spheres extend along monomorphisms. -/
theorem exists_extension_setOf {A : SimplicialObject AddCommGrpCat.{u}}
    (hA : ∀ (n : ℕ) (x : Fin (n + 2) → A _⦋n⦌), IsSphere x → ∃ y, ∀ j, A.δ j y = x j)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (g : K ⟶ setOf A) :
    ∃ g' : L ⟶ setOf A, i ≫ g' = g := by
  let B : SimplicialObject AddCommGrpCat.{u} :=
    (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  have h := rlp_monomorphisms_addCommGrp (A := A) (0 : A ⟶ B) hA (fun _ => ⟨0, rfl⟩)
    (fun _ _ _ => ⟨0, fun _ => map_zero _, rfl⟩) i (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq g i (Functor.whiskerRight (0 : A ⟶ B) (forget AddCommGrpCat.{u}))
      { app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl } := ⟨rfl⟩
  exact ⟨sq.lift, sq.fac_left⟩

variable {A : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u}} {B : SSet.{u}}

/-- Maps given on two simplicial subsets that agree on the intersection glue. -/
theorem exists_extension_sup (hA : ∀ (n : ℕ) (x : Fin (n + 2) → A.obj (op ⦋n⦌)),
      IsSphere (A := A) x → ∃ y, ∀ j, SimplicialObject.δ A j y = x j)
    {B' : SSet.{u}} (ι : B' ⟶ B) [Mono ι] (U : B.Subcomplex)
    (a : (U : SSet.{u}) ⟶ setOf A) (g : B' ⟶ setOf A)
    (h : ∀ d (x : B'.obj d) (hx : ι.app d x ∈ U.obj d), a.app d ⟨_, hx⟩ = g.app d x) :
    ∃ H : B ⟶ setOf A, U.ι ≫ H = a ∧ ι ≫ H = g := by
  classical
  have hι : ∀ d, Function.Injective (ι.app d) := fun d => (mono_iff_injective _).1 inferInstance
  let V : B.Subcomplex := U ⊔ Subcomplex.range ι
  let val : ∀ d, V.obj d → A.obj d := fun d x =>
    if hx : x.1 ∈ U.obj d then a.app d ⟨_, hx⟩
    else if hx' : ∃ y, ι.app d y = x.1 then g.app d hx'.choose else 0
  have hU : ∀ d (x : V.obj d) (hx : x.1 ∈ U.obj d), val d x = a.app d ⟨_, hx⟩ := fun _ _ hx =>
    dif_pos hx
  have hB : ∀ d (x : V.obj d) (y : B'.obj d), ι.app d y = x.1 → val d x = g.app d y := by
    intro d x y hy
    by_cases hx : x.1 ∈ U.obj d
    · refine (hU d x hx).trans ((congrArg (a.app d) (Subtype.ext hy.symm)).trans
        (h d y (hy.symm ▸ hx)))
    · refine (dif_neg hx).trans ((dif_pos ⟨y, hy⟩).trans (congrArg (g.app d) (hι d ?_)))
      exact (Exists.choose_spec (⟨y, hy⟩ : ∃ y, ι.app d y = x.1)).trans hy.symm
  let φ : (V : SSet.{u}) ⟶ setOf A :=
    { app := fun d => ↾(val d)
      naturality := fun d d' θ => by
        ext ⟨x, hx⟩
        rcases hx with hx | ⟨y, hy⟩
        · refine (hU d' _ (show B.map θ x ∈ U.obj d' from U.map θ hx)).trans (Eq.trans ?_
            (congrArg (A.map θ) (hU d ⟨x, Or.inl hx⟩ hx)).symm)
          exact NatTrans.naturality_apply a θ ⟨x, hx⟩
        · refine (hB d' _ (B'.map θ y) ((NatTrans.naturality_apply ι θ y).trans
            (congrArg (B.map θ) hy))).trans (Eq.trans ?_
              (congrArg (A.map θ) (hB d ⟨x, Or.inr ⟨y, hy⟩⟩ y hy)).symm)
          exact NatTrans.naturality_apply g θ y }
  obtain ⟨H, hH⟩ := exists_extension_setOf hA V.ι φ
  refine ⟨H, ?_, ?_⟩
  · ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨x.1, Or.inl x.2⟩).trans
      (hU d _ x.2)
  · ext d y
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨_, Or.inr ⟨y, rfl⟩⟩).trans
      (hB d _ y rfl)

/-- The zero map into a simplicial abelian group. -/
noncomputable def zeroMap (B : SSet.{u}) (A : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u}) :
    B ⟶ setOf A where
  app d := ↾fun _ => (0 : A.obj d)
  naturality _ _ θ := by
    ext
    exact (map_zero (A.map θ).hom).symm

/-- The sum of two maps into a simplicial abelian group. -/
noncomputable def addMap (g g' : B ⟶ setOf A) : B ⟶ setOf A where
  app d := ↾fun x => HAdd.hAdd (α := A.obj d) (β := A.obj d) (g.app d x) (g'.app d x)
  naturality d d' θ := by
    ext x
    exact ((congrArg₂ (fun (p q : A.obj d') => p + q) (NatTrans.naturality_apply g θ x :)
      (NatTrans.naturality_apply g' θ x :)).trans (map_add (A.map θ).hom _ _).symm :)

variable {C C' : SimplicialComplexes.{u}} {Φ : C ⟶ C'} {B' : SSet.{u}} (ι : B' ⟶ B) [Mono ι]
  (U : B.Subcomplex)

/-- Compatible pairs on a simplicial subset extend. -/
theorem exists_pair_extension (hC : IsFillable C) (hC' : IsFillable C') (e : ℤ)
    (a : (U : SSet.{u}) ⟶ setOf (C'.X e)) (f : (U.preimage ι : SSet.{u}) ⟶ setOf (C.X e))
    (h : ∀ d (x : B'.obj d) (hx : ι.app d x ∈ U.obj d),
      a.app d ⟨_, hx⟩ = (Φ.f e).app d (f.app d ⟨x, hx⟩)) :
    ∃ (H : B ⟶ setOf (C'.X e)) (f' : B' ⟶ setOf (C.X e)), U.ι ≫ H = a ∧
      (U.preimage ι).ι ≫ f' = f ∧
        ∀ d x, H.app d (ι.app d x) = (Φ.f e).app d (f'.app d x) := by
  obtain ⟨f', hf'⟩ := exists_extension_setOf (hC.sphere e) (U.preimage ι).ι f
  obtain ⟨H, hH, hH'⟩ := exists_extension_sup (hC'.sphere e) ι U a
    (f' ≫ Functor.whiskerRight (Φ.f e) (forget AddCommGrpCat.{u})) fun d x hx => by
      rw [h d x hx, ← hf']
      rfl
  exact ⟨H, f', hH, hf', fun d x => ConcreteCategory.congr_hom (NatTrans.congr_app hH' d) x⟩

/-- Compatible pairs of cycles that vanish on a simplicial subset along which maps lift against
fibrations are the differentials of such pairs. -/
theorem exists_pair_primitive (hC : IsFillable C) (hC' : IsFillable C')
    (hΦ : IsQuasiIsoAtVertices Φ)
    (hU : ∀ {K M : SSet.{u}} (p : K ⟶ M) [Fibration p] (g : (U : SSet.{u}) ⟶ K) (τ : B ⟶ M),
      g ≫ p = U.ι ≫ τ → ∃ φ : B ⟶ K, U.ι ≫ φ = g ∧ φ ≫ p = τ)
    {e e' : ℤ} (he : e' + 1 = e) (H : B ⟶ setOf (C'.X e')) (f : B' ⟶ setOf (C.X e'))
    (hH : ∀ d x e'', (C'.d e' e'').app d (H.app d x) = 0)
    (hf : ∀ d x e'', (C.d e' e'').app d (f.app d x) = 0)
    (hHU : ∀ d (x : U.obj d), H.app d x.1 = (0 : (C'.X e').obj d))
    (hfU : ∀ d x, ι.app d x ∈ U.obj d → f.app d x = (0 : (C.X e').obj d))
    (h : ∀ d x, H.app d (ι.app d x) = (Φ.f e').app d (f.app d x)) :
    ∃ (H' : B ⟶ setOf (C'.X e)) (f' : B' ⟶ setOf (C.X e)),
      (∀ d x, (C'.d e e').app d (H'.app d x) = H.app d x) ∧
      (∀ d x, (C.d e e').app d (f'.app d x) = f.app d x) ∧
      (∀ d (x : U.obj d), H'.app d x.1 = (0 : (C'.X e).obj d)) ∧
      (∀ d x, ι.app d x ∈ U.obj d → f'.app d x = (0 : (C.X e).obj d)) ∧
      ∀ d x, H'.app d (ι.app d x) = (Φ.f e).app d (f'.app d x) := by
  have := hC'.fibration_d he
  let τ : B ⟶ setOf (cyclesObj C' e') :=
    { app := fun d => ↾fun x => ⟨H.app d x, by
        simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
        exact hH d x⟩
      naturality := fun d d' θ => by
        ext x
        exact Subtype.ext (NatTrans.naturality_apply H θ x :) }
  obtain ⟨H₀, hH₀U, hH₀⟩ := hU (Functor.whiskerRight (toCycles C' e e') (forget AddCommGrpCat.{u}))
    (zeroMap _ _) τ (by
      ext d x
      exact Subtype.ext ((map_zero ((C'.d e e').app d).hom).trans (hHU d x).symm))
  have hH₀U' : ∀ d (x : U.obj d), H₀.app d x.1 = (0 : (C'.X e).obj d) := fun d x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hH₀U d) x
  have hdH₀ : ∀ d x, (C'.d e e').app d (H₀.app d x) = H.app d x := fun d x =>
    (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) x) :)
  obtain ⟨f', u, hf'S, huS, hdf', hu⟩ := exists_relative_primitive hC hC' hΦ (rfl : e + 1 = e + 1)
    he (U.preimage ι) f (ι ≫ H₀) hf (fun d x => ((hdH₀ d _).trans (h d x)).symm)
    (zeroMap _ _) (zeroMap _ _) (fun d x => (map_zero _).trans (hfU d x.1 x.2).symm)
    (fun d x => by
      refine Eq.trans ?_ (hH₀U' d ⟨_, x.2⟩).symm
      exact ((congrArg₂ (· - ·) (map_zero ((Φ.f e).app d).hom)
        (map_zero ((C'.d (e + 1) e).app d).hom))).trans (sub_zero 0))
  obtain ⟨v, hvU, hv⟩ := exists_extension_sup (hC'.sphere (e + 1)) ι U (zeroMap _ _) u fun d x hx =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app huS d) ⟨x, hx⟩).symm
  refine ⟨addMap H₀ (v ≫ Functor.whiskerRight (C'.d (e + 1) e) (forget AddCommGrpCat.{u})),
    f', fun d x => ?_, hdf', fun d x => ?_, fun d x hx => ?_, fun d x => ?_⟩
  · exact ((map_add ((C'.d e e').app d).hom _ _).trans
      ((congrArg₂ (fun (p q : (C'.X e').obj d) => p + q) (hdH₀ d x) (d_app_d_app C' (e + 1) e e' (v.app d x))).trans
        (add_zero _)) :)
  · have hv0 : v.app d x.1 = (0 : (C'.X (e + 1)).obj d) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hvU d) x
    exact ((congrArg₂ (fun (p q : (C'.X e).obj d) => p + q) (hH₀U' d x) ((congrArg ((C'.d (e + 1) e).app d) hv0).trans
      (map_zero _))).trans (add_zero _) :)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hf'S d) ⟨x, hx⟩
  · have hvι : v.app d (ι.app d x) = u.app d x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hv d) x
    exact ((congrArg₂ (fun (p q : (C'.X e).obj d) => p + q) (rfl : H₀.app d (ι.app d x) = _)
      (congrArg ((C'.d (e + 1) e).app d) hvι)).trans (sub_eq_iff_eq_add.1 (hu d x)).symm :)

end DerivedGeometry
