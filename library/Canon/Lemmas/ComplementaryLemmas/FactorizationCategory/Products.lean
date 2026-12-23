import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.AssociatedValue

/-!
# Products and units in a lax factorization category

The product of an object of `C_S` and an object of `C_T`, for disjoint `S` and `T`, and the unit of
`C_S` are ends of coCartesian edges of the total infinity-category.

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.nonempty_iso_ext`: products of two objects.
* `ComplementaryLemmas.LaxFactorizationCategory.IsUnitObject.nonempty_iso`: units.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial InfinityCat

namespace ComplementaryLemmas.LaxFactorizationCategory

variable {P : Type u} {V : PresentableBase.{w, u}} {C : LaxFactorizationCategory P V}

/-- A functor associated to a morphism of families takes an object to the end of any coCartesian
edge over the morphism that starts there. -/
theorem nonempty_iso_of_edge {A B : PointFamily P} {f : A ⟶ B}
    {F : (fibre C.proj A.pt : SSet.{u}) ⟶ fibre C.proj B.pt}
    (hF : IsAssociatedFunctor C.proj (PointFamily.edge f) F) {x : (fibre C.proj A.pt : SSet.{u}) _⦋0⦌}
    {y : (fibre C.proj B.pt : SSet.{u}) _⦋0⦌} {e : Edge x.1 y.1} (he : IsCoCartesianEdge C.proj e.edge)
    (hf : C.proj.app _ e.edge = (PointFamily.edge f).edge) :
    Nonempty (hoObj (F.app _ x) ≅ hoObj y) :=
  hF.nonempty_hoObj_iso C.isCoCartesianFibration_proj x he hf e.src_eq e.tgt_eq

/-- All objects over the family without members are isomorphic. -/
theorem nonempty_iso_nil (x y : (fibre C.proj (PointFamily.nil P).pt : SSet.{u}) _⦋0⦌) :
    Nonempty (hoObj x ≅ hoObj y) := by
  choose F hF using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration
    C.isCoCartesianFibration_proj (PointFamily.edge ((PointFamily.nil P).member i))
  obtain ⟨_, -, G, hG, -⟩ := C.isEquivalence_members (PointFamily.nil P) hF
  have h : (SSet.const x : Δ[0] ⟶ _) ≫ Limits.Pi.lift F = SSet.const y ≫ Limits.Pi.lift F :=
    Limits.Pi.hom_ext _ _ fun i => Fin.elim0 i
  have h' : (Limits.Pi.lift F).app _ x = (Limits.Pi.lift F).app _ y := by
    rw [const_comp, const_comp] at h
    exact (yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h).trans (yonedaEquiv_const _))
  obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hG x
  obtain ⟨e'⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hG y
  exact ⟨e ≪≫ eqToIso (congrArg (fun v => hoObj (G.app _ v)) h') ≪≫ e'.symm⟩

/-- **The unit of `C_S`** is the end of any coCartesian edge over the morphism from the family without
members to `S`. -/
theorem IsUnitObject.nonempty_iso {S : Finset P} {x y : (C.obj S).obj _⦋0⦌} (hx : C.IsUnitObject x)
    {n : (fibre C.proj (PointFamily.nil P).pt : SSet.{u}) _⦋0⦌} {e : Edge n.1 y.1}
    (he : IsCoCartesianEdge C.proj e.edge)
    (hf : C.proj.app _ e.edge = (PointFamily.edge (PointFamily.create S)).edge) :
    Nonempty (hoObj x ≅ hoObj y) := by
  obtain ⟨F, z, hF, rfl⟩ := hx
  obtain ⟨i⟩ := nonempty_iso_nil z n
  obtain ⟨j⟩ := nonempty_iso_of_edge hF he hf
  exact ⟨(hoFunctor.map F).toFunctor.mapIso i ≪≫ j⟩

/-- A functor of two variables preserves isomorphisms. -/
theorem _root_.ComplementaryLemmas.nonempty_iso_pair {X Y Z : SSet.{u}} (M : X ⊗ Y ⟶ Z) {x x' : X _⦋0⦌}
    {y y' : Y _⦋0⦌} (e : hoObj x ≅ hoObj x') (e' : hoObj y ≅ hoObj y') :
    Nonempty (hoObj (M.app _ (x, y)) ≅ hoObj (M.app _ (x', y'))) := by
  have h (b : Y _⦋0⦌) (a : X _⦋0⦌) : (lift (𝟙 X) (SSet.const b) ≫ M).app _ a = M.app _ (a, b) :=
    congrArg (fun v => M.app _ (a, v)) (const_app_zero _ _)
  have h' (a : X _⦋0⦌) (b : Y _⦋0⦌) : (lift (SSet.const a) (𝟙 Y) ≫ M).app _ b = M.app _ (a, b) :=
    congrArg (fun v => M.app _ (v, b)) (const_app_zero _ _)
  exact ⟨eqToIso (congrArg hoObj (h y x).symm) ≪≫
    (hoFunctor.map (lift (𝟙 X) (SSet.const y) ≫ M)).toFunctor.mapIso e ≪≫
      eqToIso (congrArg hoObj ((h y x').trans (h' x' y).symm)) ≪≫
        (hoFunctor.map (lift (SSet.const x') (𝟙 Y) ≫ M)).toFunctor.mapIso e' ≪≫
          eqToIso (congrArg hoObj (h' x' y'))⟩

variable [DecidableEq P]

/-- **The product of two objects.**  Let `x` be an object over the family `S, T` with the members `x₀`
and `x₁`.  The product of `x₀` and `x₁` is the end of any coCartesian edge from `x` over the morphism
that joins `S` and `T`. -/
theorem nonempty_iso_ext {S T : Finset P} (h : Disjoint S T)
    {x : (fibre C.proj (PointFamily.pair S T).pt : SSet.{u}) _⦋0⦌} {x₀ : (C.obj S).obj _⦋0⦌}
    {x₁ : (C.obj T).obj _⦋0⦌} {y : (C.obj (S ∪ T)).obj _⦋0⦌}
    {e₀ : Edge x.1 x₀.1} (h₀ : IsCoCartesianEdge C.proj e₀.edge) (hf₀ : C.proj.app _ e₀.edge =
      (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2))).edge)
    {e₁ : Edge x.1 x₁.1} (h₁ : IsCoCartesianEdge C.proj e₁.edge) (hf₁ : C.proj.app _ e₁.edge =
      (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2))).edge)
    {e : Edge x.1 y.1} (he : IsCoCartesianEdge C.proj e.edge)
    (hf : C.proj.app _ e.edge = (PointFamily.edge (PointFamily.union h)).edge) :
    Nonempty (hoObj ((C.ext S T h).app _ (x₀, x₁)) ≅ hoObj y) := by
  have hC := C.isCoCartesianFibration_proj
  have : Quasicategory (C.obj (S ∪ T)).obj := (C.obj (S ∪ T)).property
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2)))
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2)))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge (PointFamily.union h))
  have hM : C.IsExternalProduct h (C.ext S T h) := (C.exists_isExternalProduct h).choose_spec
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hM F G H hF hG hH) x
  obtain ⟨i₀⟩ := nonempty_iso_of_edge hF h₀ hf₀
  obtain ⟨i₁⟩ := nonempty_iso_of_edge hG h₁ hf₁
  obtain ⟨j⟩ := nonempty_iso_of_edge hH he hf
  obtain ⟨k⟩ := nonempty_iso_pair (C.ext S T h) i₀ i₁
  exact ⟨k.symm ≪≫ i ≪≫ j⟩

end ComplementaryLemmas.LaxFactorizationCategory
