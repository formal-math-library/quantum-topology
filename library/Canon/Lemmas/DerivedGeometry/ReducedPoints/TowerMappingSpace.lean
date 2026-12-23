import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulResolution
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# The mapping spaces out of a tower

For a tower of dg algebras under `A` the maps out of the stages whose restrictions to `A` lie in
a given simplicial subset of the maps out of `A` form a sequence. If vertices lift to a late stage
and spheres with a filler out of `A` fill at a later stage, its colimit maps to that simplicial
subset by a trivial fibration.

## Main definitions and results

* `DerivedGeometry.mapsPrecomp`: composition with a map of dg algebras.
* `CommDGAlgCat.towerMaps`, `CommDGAlgCat.towerMapsCocone`: the sequence and its map down.
* `CommDGAlgCat.rlp_boundary_towerMaps`: the trivial fibration.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory HomotopicalAlgebra DerivedGeometry

namespace SSet

/-- The map from the colimit of a sequence over `Y` is a trivial fibration if every sphere in a
stage with a filler in `Y` fills at a later stage over it. -/
theorem rlp_boundary_desc_of_eventual {F : ℕ ⥤ SSet.{u}} (r : Cocone F) {c : Cocone F}
    (hc : IsColimit c)
    (h : ∀ (n j : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ F.obj j) (b : Δ[n] ⟶ r.pt),
      a ≫ r.ι.app j = ∂Δ[n].ι ≫ b → ∃ (j' : ℕ) (g : j ⟶ j') (l : Δ[n] ⟶ F.obj j'),
        ∂Δ[n].ι ≫ l = a ≫ F.map g ∧ l ≫ r.ι.app j' = b) :
    SSet.modelCategoryQuillen.I.rlp (hc.desc r) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {top bottom} sq => ?_⟩
  have : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op (∂Δ[n] : SSet.{u}))) :=
    preservesFilteredColimitsOfSize_shrink _
  obtain ⟨j, (a : _ ⟶ F.obj j), (ha : a ≫ c.ι.app j = top)⟩ :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (coyoneda.obj (op (∂Δ[n] : SSet.{u}))) hc) top
  obtain ⟨j', g, l, hl, hlr⟩ := h n j a bottom (by
    rw [← sq.w, ← ha, Category.assoc, hc.fac])
  exact ⟨⟨{
    l := l ≫ c.ι.app j'
    fac_left := by rw [reassoc_of% hl, c.w, ha]
    fac_right := by rw [Category.assoc, hc.fac, hlr] }⟩⟩

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y W : CommDGAlgCat.{u} k} (S : CommDGAlgCat.{u} k)

/-- Composition with a map of dg algebras, on mapping spaces. -/
noncomputable def mapsPrecomp (f : X ⟶ Y) :
    (mapsUnderForms Y S : SSet.{u}) ⟶ (mapsUnderForms X S : SSet.{u}) where
  app d := ↾fun φ => (mapsUnderFormsEquiv X S d).symm (f ≫ mapsUnderFormsEquiv Y S d φ)
  naturality d d' g := by
    ext φ
    apply (mapsUnderFormsEquiv X S d').injective
    show mapsUnderFormsEquiv X S d' ((mapsUnderFormsEquiv X S d').symm
        (f ≫ mapsUnderFormsEquiv Y S d' ((mapsUnderForms Y S : SSet.{u}).map g φ))) =
      mapsUnderFormsEquiv X S d' ((mapsUnderForms X S : SSet.{u}).map g
        ((mapsUnderFormsEquiv X S d).symm (f ≫ mapsUnderFormsEquiv Y S d φ)))
    rw [Equiv.apply_symm_apply, mapsUnderFormsEquiv_map, mapsUnderFormsEquiv_map,
      Equiv.apply_symm_apply, Category.assoc]

/-- Composition with a map, on the underlying maps. -/
theorem mapsUnderFormsEquiv_mapsPrecomp (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (φ : (mapsUnderForms Y S : SSet.{u}).obj d) :
    mapsUnderFormsEquiv X S d ((mapsPrecomp S f).app d φ) = f ≫ mapsUnderFormsEquiv Y S d φ :=
  Equiv.apply_symm_apply _ _

theorem mapsPrecomp_id : mapsPrecomp S (𝟙 X) = 𝟙 _ := by
  ext d φ
  exact (congrArg _ (Category.id_comp _)).trans ((mapsUnderFormsEquiv X S d).symm_apply_apply φ)

theorem mapsPrecomp_comp (f : X ⟶ Y) (g : Y ⟶ W) :
    mapsPrecomp S (f ≫ g) = mapsPrecomp S g ≫ mapsPrecomp S f := by
  ext d φ
  apply (mapsUnderFormsEquiv X S d).injective
  refine (mapsUnderFormsEquiv_mapsPrecomp S (f ≫ g) d φ).trans ?_
  show _ = mapsUnderFormsEquiv X S d ((mapsPrecomp S f).app d ((mapsPrecomp S g).app d φ))
  rw [mapsUnderFormsEquiv_mapsPrecomp, mapsUnderFormsEquiv_mapsPrecomp, Category.assoc]

/-- Composition with a composite, on simplices. -/
theorem mapsPrecomp_comp_apply (f : X ⟶ Y) (g : Y ⟶ W) {h : X ⟶ W} (e : f ≫ g = h)
    (d : SimplexCategoryᵒᵖ) (φ : (mapsUnderForms W S : SSet.{u}).obj d) :
    (mapsPrecomp S f).app d ((mapsPrecomp S g).app d φ) = (mapsPrecomp S h).app d φ := by
  subst e
  rw [mapsPrecomp_comp]
  rfl

end DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A S : CommDGAlgCat.{u} k} {E : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k}
  (base : (Functor.const ℕᵒᵖ).obj A ⟶ E) (C : (mapsUnderForms A S : SSet.{u}).Subcomplex)

/-- The maps out of the stages of a tower that restrict on `A` to a simplicial subset. -/
noncomputable def towerMaps : ℕ ⥤ SSet.{u} where
  obj j := (C.preimage (mapsPrecomp S (base.app (op j))) : SSet.{u})
  map {j j'} g := SSet.Subcomplex.lift
    ((C.preimage _).ι ≫ mapsPrecomp S (E.map g.op)) (by
      rintro d _ ⟨φ, rfl⟩
      show (mapsPrecomp S (base.app (op j'))).app d ((mapsPrecomp S (E.map g.op)).app d φ.1) ∈ C.obj d
      have e : base.app (op j') ≫ E.map g.op = base.app (op j) :=
        (base.naturality g.op).symm.trans (Category.id_comp _)
      have h : (mapsPrecomp S (base.app (op j))).app d φ.1 ∈ C.obj d := φ.2
      rw [mapsPrecomp_comp_apply S _ _ e]
      exact h)
  map_id j := by
    ext d φ
    refine Subtype.ext ?_
    show (mapsPrecomp S (E.map (𝟙 (op j)))).app d φ.1 = φ.1
    rw [E.map_id, mapsPrecomp_id]
    rfl
  map_comp {i j l} g h := by
    ext d φ
    refine Subtype.ext ?_
    show (mapsPrecomp S (E.map (h.op ≫ g.op))).app d φ.1 = _
    rw [E.map_comp, mapsPrecomp_comp]
    rfl

/-- Restriction to `A`, on all stages. -/
noncomputable def towerMapsCocone : Cocone (towerMaps base C) where
  pt := C
  ι :=
    { app := fun j => SSet.Subcomplex.lift
        ((C.preimage _).ι ≫ mapsPrecomp S (base.app (op j))) (by
          rintro d _ ⟨φ, rfl⟩
          exact φ.2)
      naturality := fun j j' g => by
        ext d φ
        refine Subtype.ext ?_
        show (mapsPrecomp S (base.app (op j'))).app d ((mapsPrecomp S (E.map g.op)).app d φ.1) =
          (mapsPrecomp S (base.app (op j))).app d φ.1
        have e : base.app (op j') ≫ E.map g.op = base.app (op j) :=
          (base.naturality g.op).symm.trans (Category.id_comp _)
        exact mapsPrecomp_comp_apply S _ _ e d φ.1 }

variable {base C}

/-- A boundary with a filler out of `A` fills at a later stage. -/
theorem rlp_boundary_towerMaps
    (hv : ∀ (t : A ⟶ (tensorForms S).obj (op ⦋0⦌)),
      (mapsUnderFormsEquiv A S _).symm t ∈ C.obj (op ⦋0⦌) → ∀ j, ∃ j', j ≤ j' ∧
        ∃ u : E.obj (op j') ⟶ (tensorForms S).obj (op ⦋0⦌), base.app (op j') ≫ u = t)
    (hs : ∀ {p j : ℕ} (s : Fin (p + 2) → (E.obj (op j) ⟶ (tensorForms S).obj (op ⦋p⦌))),
      IsMapSphere s → ∀ t : A ⟶ (tensorForms S).obj (op ⦋p + 1⦌),
      (mapsUnderFormsEquiv A S _).symm t ∈ C.obj (op ⦋p + 1⦌) →
      (∀ i, base.app (op j) ≫ s i = t ≫ (tensorForms S).map (SimplexCategory.δ i).op) →
      ∃ j', ∃ h : j ≤ j', ∃ u : E.obj (op j') ⟶ (tensorForms S).obj (op ⦋p + 1⦌),
        base.app (op j') ≫ u = t ∧
          ∀ i, u ≫ (tensorForms S).map (SimplexCategory.δ i).op = towerMap E h ≫ s i)
    {c : Cocone (towerMaps base C)} (hc : IsColimit c) :
    SSet.modelCategoryQuillen.I.rlp (hc.desc (towerMapsCocone base C)) := by
  refine SSet.rlp_boundary_desc_of_eventual _ hc fun n j a b hab => ?_
  have hb := (SSet.yonedaEquiv b).2
  rw [← (mapsUnderFormsEquiv A S _).symm_apply_apply (SSet.yonedaEquiv b).1] at hb
  have mem : ∀ {j' : ℕ} {d} (u : E.obj (op j') ⟶ (tensorForms S).obj d),
      (mapsUnderFormsEquiv A S d).symm (base.app (op j') ≫ u) ∈ C.obj d →
      (mapsUnderFormsEquiv (E.obj (op j')) S d).symm u ∈
        (C.preimage (mapsPrecomp S (base.app (op j')))).obj d := fun {j' d} u hu => by
    show (mapsUnderFormsEquiv A S d).symm
      (base.app (op j') ≫ mapsUnderFormsEquiv _ S d ((mapsUnderFormsEquiv _ S d).symm u)) ∈ C.obj d
    rwa [Equiv.apply_symm_apply]
  cases n with
  | zero =>
    obtain ⟨j', h, u, hu⟩ := hv _ hb j
    refine ⟨j', homOfLE h, SSet.yonedaEquiv.symm ⟨_, mem u (hu.symm ▸ hb)⟩,
      SSet.boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
    refine Subtype.ext ((mapsUnderFormsEquiv A S _).injective ?_)
    refine (mapsUnderFormsEquiv_mapsPrecomp S _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ u)).trans hu
  | succ p =>
    let s (i : Fin (p + 2)) : E.obj (op j) ⟶ (tensorForms S).obj (op ⦋p⦌) :=
      mapsUnderFormsEquiv _ S _ (SSet.yonedaEquiv (SSet.boundary.ι i ≫ a)).1
    obtain ⟨j', h, u, hu, hus⟩ := hs (j := j) s (fun N r hr => by
      cases p with
      | zero => trivial
      | succ m =>
        intro i i' hii
        have e : SSet.stdSimplex.δ i ≫ SSet.boundary.ι i'.succ ≫ a =
            SSet.stdSimplex.δ i' ≫ SSet.boundary.ι i.castSucc ≫ a := by
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          rw [← cancel_mono (SSet.boundary (m + 2)).ι, Category.assoc, Category.assoc,
            SSet.boundary.ι_ι, SSet.boundary.ι_ι]
          exact SSet.stdSimplex.δ_comp_δ hii
        have e' := congrArg (fun q : Δ[m] ⟶ (towerMaps base C).obj j =>
          mapsUnderFormsEquiv (E.obj (op j)) S (op ⦋m⦌) (SSet.yonedaEquiv q).1) e
        simp only [SSet.stdSimplex.yonedaEquiv_δ_comp] at e'
        refine Subtype.ext ?_
        exact congrArg (fun q : E.obj (op j) ⟶ (tensorForms S).obj (op ⦋m⦌) => q.hom.toAlgHom r)
          ((mapsUnderFormsEquiv_map (SimplexCategory.δ i).op _).symm.trans
            (e'.trans (mapsUnderFormsEquiv_map (SimplexCategory.δ i').op _))))
      _ hb (fun i => by
        have e := congrArg
          (fun q : (∂Δ[p + 1] : SSet.{u}) ⟶ (towerMapsCocone base C).pt =>
            mapsUnderFormsEquiv A S (op ⦋p⦌)
              (SSet.yonedaEquiv (SSet.boundary.ι i ≫ q)).1) hab
        simp only [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp] at e
        rw [SSet.yonedaEquiv_comp] at e
        refine (mapsUnderFormsEquiv_mapsPrecomp S (base.app (op j)) _ _).symm.trans (e.trans ?_)
        exact mapsUnderFormsEquiv_map _ _)
    refine ⟨j', homOfLE h, SSet.yonedaEquiv.symm ⟨_, mem u (hu.symm ▸ hb)⟩,
      SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective ?_⟩
    · rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      refine Subtype.ext ((mapsUnderFormsEquiv (E.obj (op j')) S _).injective ?_)
      refine (mapsUnderFormsEquiv_map _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact (hus i).trans (mapsUnderFormsEquiv_mapsPrecomp S (E.map (homOfLE h).op) _ _).symm
    · rw [SSet.yonedaEquiv_comp]
      refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
      refine Subtype.ext ((mapsUnderFormsEquiv A S _).injective ?_)
      refine (mapsUnderFormsEquiv_mapsPrecomp S _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ u)).trans hu

end CommDGAlgCat
