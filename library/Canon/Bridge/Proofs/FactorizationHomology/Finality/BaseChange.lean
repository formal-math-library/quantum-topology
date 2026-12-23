import Canon.Bridge.Proofs.FactorizationHomology.Finality.OverSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoveringHomotopy

/-!
# Maps of base changes read on the vertices

Let `φ` be a map over `T` between two maps to `T` along which base change preserves right anodyne
maps, as it does along `apex F` for cocones in a quasicategory.  If `φ` is a weak equivalence on
the fibres over the vertices of `T`, then its base change along every map to `T` is a weak
equivalence: the last vertex of a simplex is right anodyne.

## Main definitions

* `SSet.baseChange.PreservesRightAnodyne`, `SSet.baseChange.mapAlong`

## Main results

* `SSet.baseChange.isWeakEquivalence_mapAlong`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- The last vertex of a simplex. -/
noncomputable def lastPoint (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

/-- Moving a simplex to its last vertex. -/
noncomputable def pushLast (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i ↦ if stdSimplex.asOrderHom x.2 i = 0 then stdSimplex.asOrderHom x.1 i
        else Fin.last n
      monotone' := fun a b hab ↦ by
        have h₂ := (stdSimplex.asOrderHom x.2).monotone hab
        by_cases hb : stdSimplex.asOrderHom x.2 b = 0
        · have ha : stdSimplex.asOrderHom x.2 a = 0 := le_antisymm (hb ▸ h₂) (Fin.zero_le _)
          simp only [ha, hb, if_true]
          exact (stdSimplex.asOrderHom x.1).monotone hab
        · simp only [hb, if_false]
          exact Fin.le_last _ })
  naturality _ _ _ := rfl

/-- The last vertex of a simplex is right anodyne. -/
theorem rightAnodyne_lastPoint (n : ℕ) : rightAnodyne (lastPoint.{u} n) := by
  have : Mono (lastPoint.{u} n) := stdSimplex.isTerminalObj₀.mono_from _
  rw [← Subfunctor.toRange_ι (lastPoint.{u} n)]
  refine (rightAnodyne.cancel_left_of_respectsIso _ _).2
    (rightAnodyne_of_deformation _ (pushLast n) ?_ ?_)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      stdSimplex.objEquiv.injective ?_
    ext i : 3
    change (if stdSimplex.asOrderHom ((ι₀ : (Δ[n] : SSet.{u}) ⟶ _).app m p).2 i = 0
      then stdSimplex.asOrderHom p i else Fin.last n) = _
    exact if_pos rfl
  · rintro m ⟨p, e⟩ h
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
      stdSimplex.objEquiv.injective ?_⟩
    ext i : 3
    change Fin.last n = if stdSimplex.asOrderHom e i = 0 then stdSimplex.asOrderHom p i else _
    split_ifs with he
    · rcases h with ⟨-, he'⟩ | ⟨⟨y, rfl⟩, -⟩
      · exfalso
        refine he' (Set.eq_univ_of_forall fun j ↦ ?_)
        fin_cases j
        · exact Or.inl ⟨i, he⟩
        · exact Or.inr rfl
      · rfl
    · rfl

namespace baseChange

variable {T W W' K : SSet.{u}}

/-- Base change along the map carries right anodyne maps to right anodyne maps. -/
def PreservesRightAnodyne (ω : W ⟶ T) : Prop :=
  ∀ ⦃B B' : SSet.{u}⦄ (i : B ⟶ B') (π : B ⟶ T) (π' : B' ⟶ T) (h : i ≫ π' = π),
    rightAnodyne i → rightAnodyne (map ω i h)

/-- Base change along the cone points of cocones in a quasicategory preserves right anodyne
maps. -/
theorem preservesRightAnodyne_apex {X Y : SSet.{u}} [Quasicategory X] (F : Y ⟶ X) :
    PreservesRightAnodyne (coconeSpace_o.apex F) :=
  fun _ _ _ _ _ h hi ↦ coconeSpace_o.rightAnodyne_baseChange_map hi h

/-- The map of base changes given by a map over the base. -/
noncomputable def mapAlong {ω : W ⟶ T} {ω' : W' ⟶ T} (φ : W ⟶ W') (hφ : φ ≫ ω' = ω) (π : K ⟶ T) :
    (complex ω π : SSet.{u}) ⟶ (complex ω' π : SSet.{u}) :=
  Subcomplex.lift ((complex ω π).ι ≫ K ◁ φ) (by
    rintro m - ⟨z, rfl⟩
    exact z.2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hφ m) z.1.2).symm)

/-- A map over `T` which is a weak equivalence on the fibres over vertices gives weak equivalences
of base changes. -/
theorem isWeakEquivalence_mapAlong {ω : W ⟶ T} {ω' : W' ⟶ T} (φ : W ⟶ W') (hφ : φ ≫ ω' = ω)
    (hω : PreservesRightAnodyne ω) (hω' : PreservesRightAnodyne ω')
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, Canon.IsWeakEquivalence (mapAlong φ hφ t)) (π : K ⟶ T) :
    Canon.IsWeakEquivalence (mapAlong φ hφ π) := by
  refine .of_overSimplex _ ((complex ω' π).ι ≫ fst _ _) fun {n} k ↦ ?_
  let σ : (Δ[n] : SSet.{u}) ⟶ T := yonedaEquiv.symm k ≫ π
  -- over the simplex the map is its base change along the simplex
  let back : ∀ {V : SSet.{u}} (χ : V ⟶ T) (π₁ : (complex χ π : SSet.{u}) ⟶ K)
      (_ : π₁ = (complex χ π).ι ≫ fst _ _),
      (overSimplex π₁ k : SSet.{u}) ⟶ (complex χ σ : SSet.{u}) := fun {V} χ π₁ e ↦
    Subcomplex.lift (lift ((overSimplex π₁ k).ι ≫ fst _ _)
      ((overSimplex π₁ k).ι ≫ snd _ _ ≫ (complex χ π).ι ≫ snd _ _)) (by
      rintro m - ⟨⟨⟨p, ⟨⟨a, v⟩, hv⟩⟩, hz⟩, rfl⟩
      subst e
      change π.app m ((yonedaEquiv.symm k).app m p) = χ.app m v
      exact (congrArg (π.app m) hz).trans hv)
  have hback : ∀ {V : SSet.{u}} (χ : V ⟶ T) (π₁ : (complex χ π : SSet.{u}) ⟶ K)
      (e : π₁ = (complex χ π).ι ≫ fst _ _), IsIso (back χ π₁ e) := fun {V} χ π₁ e ↦ by
    subst e
    have : ∀ m, IsIso ((back χ _ rfl).app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun a b hab ↦ by
        obtain ⟨⟨p, ⟨⟨c, v⟩, hv⟩⟩, hz⟩ := a
        obtain ⟨⟨p', ⟨⟨c', v'⟩, hv'⟩⟩, hz'⟩ := b
        obtain ⟨rfl, rfl⟩ : p = p' ∧ v = v' := Prod.ext_iff.1 (congrArg Subtype.val hab :)
        obtain rfl : c = c' := hz.symm.trans hz'
        rfl, fun ⟨⟨p, v⟩, hz⟩ ↦
        ⟨⟨(p, ⟨((yonedaEquiv.symm k).app m p, v), hz⟩), rfl⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have := hback ω' ((complex ω' π).ι ≫ fst _ _) rfl
  have := hback ω (mapAlong φ hφ π ≫ (complex ω' π).ι ≫ fst _ _) rfl
  let bω := back ω (mapAlong φ hφ π ≫ (complex ω' π).ι ≫ fst _ _) rfl
  let bω' := back ω' ((complex ω' π).ι ≫ fst _ _) rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso bω')).1 ?_
  change Canon.IsWeakEquivalence (bω ≫ mapAlong φ hφ σ)
  refine (Canon.IsWeakEquivalence.of_isIso bω).comp ?_
  -- the last vertex
  have hv := rightAnodyne_lastPoint.{u} n
  have hlast : ∀ {V : SSet.{u}} (χ : V ⟶ T), PreservesRightAnodyne χ → Canon.IsWeakEquivalence
      (map χ (π := lastPoint n ≫ σ) (π' := σ) (lastPoint n) rfl) := fun χ hχ ↦
    .of_anodyne (anodyneExtensions_of_rightAnodyne (hχ _ _ _ _ hv))
  refine (Canon.IsWeakEquivalence.comp_iff_right (hlast ω hω)).1 ?_
  change Canon.IsWeakEquivalence (mapAlong φ hφ (lastPoint n ≫ σ) ≫
    map ω' (π := lastPoint n ≫ σ) (π' := σ) (lastPoint n) rfl)
  exact (h _).comp (hlast ω' hω')

end baseChange

end SSet
