/-
Orbifold theories are built from limits over triangulations and from bent bordisms.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.DefectTQFT.Orbifold.DecorationUnique
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Zigzag

/-!
# Orbifold theories from bent bordisms

The orbifold of a defect theory `Z` is built in two steps.  The state space of a closed manifold is
the limit of the values of `Z` on its decorated triangulations.  A bordism `W` from `X` to `Y` is
bent to one from the empty manifold to `Y ⊔ X̄`; its decorated triangulations give one vector of the
state space of `Y ⊔ X̄`, and the map of `W` is the image of this vector under the isomorphism of
`Hom(k, T(Y) ⊗ T(X̄))` with `Hom(T(X), T(Y))`.  All theories that satisfy
`DefectTQFT.IsOrbifoldTheory` are of this kind.

## Main results

* `DefectTQFT.IsOrbifoldTheory.exists_limit_and_vector`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CategoryTheory.Functor.Monoidal

attribute [local instance] mapExactPairing

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries the map `X ⟶ Y` of an element of `Y ⊗ X'`, where `X'` is the dual of
`X`, to the map of its image. -/
theorem map_tensorRightHomEquiv_symm {X X' Y : C} [ExactPairing X X'] (f : 𝟙_ C ⟶ Y ⊗ X') :
    F.map ((λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X X' Y).symm f) =
      (λ_ (F.obj X)).inv ≫ (tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj X') (F.obj Y)).symm
        (ε F ≫ F.map f ≫ δ F Y X') := by
  have h1 : (tensorRightHomEquiv (𝟙_ C) X X' Y).symm f =
      f ▷ X ≫ (α_ _ _ _).hom ≫ Y ◁ ε_ X X' ≫ (ρ_ _).hom := rfl
  have h2 : (tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj X') (F.obj Y)).symm
        (ε F ≫ F.map f ≫ δ F Y X') =
      (ε F ≫ F.map f ≫ δ F Y X') ▷ F.obj X ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ (μ F X' X ≫ F.map (ε_ X X') ≫ η F) ≫ (ρ_ _).hom := rfl
  rw [h1, h2]
  simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, map_rightUnitor,
    map_leftUnitor_inv, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    μ_δ_assoc]

end CategoryTheory.Functor.Monoidal

namespace DefectTQFT

universe u w

-- `ReflQuiver.toQuiver`, which is imported, would otherwise give the morphisms of the bordism
-- category their quiver
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] {A : OrbifoldDatum Z}
  {T : BordismB.TQFT m (ModuleCat.{w} k)}

attribute [local instance] Functor.Monoidal.mapExactPairing

/-- **An orbifold theory consists of limits over triangulations and acts by bent bordisms.**  The
state spaces of an `A`-orbifold `T` of `Z` have maps `ι σ` to the values of `Z` on the decorated
triangulations `σ` such that

* the state space of `X` is the limit of the values of `Z` on the decorated triangulations of `X`
  along the decorated cylinders;
* the pairing of the state spaces of `X̄` and `X` by the bent cylinder over `X` is the value of `Z`
  on every decorated triangulation of this cylinder;
* a bordism `W` from `X` to `Y`, bent to one from the empty manifold to `Y ⊔ X̄`, has exactly one
  vector `v` in the state space of `Y ⊔ X̄`, and the map of `W` is the image of `v` under the
  isomorphism of `Hom(k, T(Y) ⊗ T(X̄))` with `Hom(T(X), T(Y))` that this pairing gives. -/
theorem IsOrbifoldTheory.exists_limit_and_vector (h : IsOrbifoldTheory A T)
    (Δ : A.toOrbifoldLabels.Decoration) :
    ∃ ι : ∀ {X : BordismB.ClosedOrientedManifold m} (σ : OrderedTriangulation X),
        T.obj X ⟶ Z.obj (Δ.obj σ),
      (∀ {X : BordismB.ClosedOrientedManifold m} {V : ModuleCat.{w} k}
        (f : ∀ σ : OrderedTriangulation X, V ⟶ Z.obj (Δ.obj σ)),
        (∀ {σ σ' : OrderedTriangulation X} {C : BordismB X X} (c : BordismTriangulation C σ σ'),
          BordismB.Hom.mk C = 𝟙 X → f σ ≫ Z.map (Δ.bordism c).toHom = f σ') ↔
          ∃! g : V ⟶ T.obj X, ∀ σ, g ≫ ι σ = f σ) ∧
      (∀ {X : BordismB.ClosedOrientedManifold m} {σ : OrderedTriangulation (X.reverse ⊗ X)}
        {σ₀ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
        (t : BordismTriangulation (BordismB.cylinder X).bendOut σ σ₀),
        ∃ h₀ : Δ.obj σ₀ = 𝟙_ (DefectObj D), ε_ (T.obj X) (T.obj X.reverse) =
          μ T.toFunctor X.reverse X ≫ ι σ ≫ Z.map ((Δ.bordism t).toHom ≫ eqToHom h₀) ≫ η Z) ∧
      ∀ {X Y : BordismB.ClosedOrientedManifold m} (W : BordismB X Y),
        ∃ v : 𝟙_ (ModuleCat.{w} k) ⟶ T.obj (Y ⊗ X.reverse),
          (∀ v', v' = v ↔ ∀ {σ₀ σ} (t : BordismTriangulation W.bendIn σ₀ σ),
            ∃ h₀ : 𝟙_ (DefectObj D) = Δ.obj σ₀,
              v' ≫ ι σ = ε Z ≫ Z.map (eqToHom h₀ ≫ (Δ.bordism t).toHom)) ∧
          T.map (BordismB.Hom.mk W) = (λ_ (T.obj X)).inv ≫
            (tensorRightHomEquiv (𝟙_ _) (T.obj X) (T.obj X.reverse) (T.obj Y)).symm
              (v ≫ δ T.toFunctor Y X.reverse) := by
  obtain ⟨Δ₀, ι, hι, hcyl, hmap, hunit, -⟩ := h
  obtain rfl := Subsingleton.elim Δ₀ Δ
  have hid (X : BordismB.ClosedOrientedManifold m) :
      ∃ C : BordismB X X, BordismB.Hom.mk C = 𝟙 X := BordismB.Hom.exists_rep _
  have hmono {X : BordismB.ClosedOrientedManifold m} (σ : OrderedTriangulation X) :
      Mono (ι σ) := by
    obtain ⟨C, hC⟩ := hid X
    obtain ⟨c, -⟩ := exists_bordismTriangulation C σ σ
    exact (ModuleCat.mono_iff_injective _).2 (hι C c hC).1
  refine ⟨@ι, fun {X V} f => ⟨fun hf => ?_, fun ⟨g, hg, _⟩ {σ σ' C} c hC => ?_⟩, ?_, ?_⟩
  · obtain ⟨σ₀⟩ := nonempty_orderedTriangulation X
    obtain ⟨C, hC⟩ := hid X
    obtain ⟨c, -⟩ := exists_bordismTriangulation C σ₀ σ₀
    obtain ⟨hinj, hr⟩ := hι C c hC
    have hmem (v) : (f σ₀).hom v ∈ LinearMap.range (ι σ₀).hom := by
      rw [hr, ← hf c hC]
      exact LinearMap.mem_range_self _ _
    let e := LinearEquiv.ofInjective (ι σ₀).hom hinj
    let g : V ⟶ T.obj X := ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ (f σ₀).hom.codRestrict _ hmem)
    have hg : g ≫ ι σ₀ = f σ₀ := by
      ext v
      exact congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨g, fun σ => ?_, fun g' hg' => ?_⟩
    · obtain ⟨c', -⟩ := exists_bordismTriangulation C σ₀ σ
      show g ≫ ι σ = f σ
      rw [← hcyl C c' hC, ← hf c' hC, reassoc_of% hg]
    · have := hmono σ₀
      rw [← cancel_mono (ι σ₀), hg, hg']
  · rw [← hg, ← hg, Category.assoc, hcyl C c hC]
  · intro X σ σ₀ t
    obtain ⟨h₀, e₀⟩ := hunit σ₀
    have e₁ : η T.toFunctor = ι σ₀ ≫ Z.map (eqToHom h₀.symm) ≫ η Z := by
      rw [← cancel_epi (ε T.toFunctor), Functor.Monoidal.ε_η]
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (e₀ =≫ _)).symm
      rw [Category.assoc, ← Z.map_comp_assoc, eqToHom_trans, eqToHom_refl, Z.map_id,
        Category.id_comp, Functor.Monoidal.ε_η]
    refine ⟨h₀.symm, (congrArg (fun f => μ T.toFunctor X.reverse X ≫
      T.map (BordismB.Hom.mk (BordismB.cylinder X).bendOut) ≫ f) e₁).trans ?_⟩
    rw [reassoc_of% (hmap t), Functor.map_comp, Category.assoc]
  · intro X Y W
    have e : ∀ {σ₀ σ} (t : BordismTriangulation W.bendIn σ₀ σ),
        ∃ h₀ : 𝟙_ (DefectObj D) = Δ₀.obj σ₀,
          (ε T.toFunctor ≫ T.map (BordismB.Hom.mk W.bendIn)) ≫ ι σ =
            ε Z ≫ Z.map (eqToHom h₀ ≫ (Δ₀.bordism t).toHom) := fun {σ₀ σ} t => by
      obtain ⟨h₀, e₀⟩ := hunit σ₀
      refine ⟨h₀, ?_⟩
      rw [Category.assoc, hmap t, reassoc_of% e₀, Functor.map_comp]
    refine ⟨ε T.toFunctor ≫ T.map (BordismB.Hom.mk W.bendIn), fun v => ⟨?_, fun hv => ?_⟩, ?_⟩
    · rintro rfl σ₀ σ t
      exact e t
    · obtain ⟨σ₀⟩ := nonempty_orderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))
      obtain ⟨σ⟩ := nonempty_orderedTriangulation (Y ⊗ X.reverse)
      obtain ⟨t, -⟩ := exists_bordismTriangulation W.bendIn σ₀ σ
      obtain ⟨_, hv⟩ := hv t
      obtain ⟨_, e⟩ := e t
      have := hmono σ
      rw [← cancel_mono (ι σ), hv, e]
    · have z : BordismB.Hom.mk W = (λ_ X).inv ≫
          (tensorRightHomEquiv (𝟙_ _) X X.reverse Y).symm (BordismB.Hom.mk W.bendIn) :=
        (Iso.eq_inv_comp _).2 (BordismB.Hom.mk_bendIn_comp W).symm
      rw [z, Functor.Monoidal.map_tensorRightHomEquiv_symm T.toFunctor, Category.assoc]

end DefectTQFT

end
