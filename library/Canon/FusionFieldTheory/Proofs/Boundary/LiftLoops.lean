/-
Paths along an equivalence onto a union of components, and such maps of homotopy fibres.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.EmbeddingFibre

/-!
# Loops along an equivalence onto a union of components

A map of Kan complexes that is a weak homotopy equivalence followed by a component inclusion
identifies the classes of paths between two points with those between their images. Two such maps
of a source and of a target induce another one on homotopy fibres.

## Main results

* `FusionFieldTheory.bijective_mapπ₀_map_of_componentInclusion`: classes of paths.
* `FusionFieldTheory.exists_path_map_eq`, `FusionFieldTheory.pathArrow_eq_of_map_eq`: paths lift,
  uniquely up to homotopy relative to the ends.
* `FusionFieldTheory.exists_hoFiber_componentInclusion`: the maps of homotopy fibres.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow.DualLink

namespace FusionFieldTheory

variable {X A B : SSet.{0}}

/-- A component inclusion identifies the spaces of paths between two points with those between
their images. -/
theorem isIso_mapSpace_map_of_componentInclusion {i : A ⟶ B} (hi : IsComponentInclusion i)
    (x y : A _⦋0⦌) : IsIso (mapSpace.map (constSpaceMap i) x y) := by
  unfold mapSpace.map
  refine hi.isIso_hoPullback_map (IsComponentInclusion.of_isIso (𝟙 Δ[0])) (hi.tensorHom hi) _ _
    (fun t => ⟨t, rfl⟩) ?_
  rintro b ⟨⟨a, a'⟩, h⟩
  exact ⟨a, congrArg Prod.fst h⟩

/-- **A weak homotopy equivalence onto a union of components identifies the classes of paths
between two points with those between their images.** -/
theorem bijective_mapπ₀_map_of_componentInclusion [SSet.KanComplex X] [SSet.KanComplex B]
    {φ : X ⟶ A} {i : A ⟶ B} (hφ : IsWeakEquivalence φ) (hi : IsComponentInclusion i)
    (x y : X _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (constSpaceMap (φ ≫ i)) x y)) := by
  have := hi.kanComplex
  have h₁ := mapSpace.bijective_mapπ₀_map (constSpaceMap φ) (fun _ => ‹SSet.KanComplex X›)
    (fun _ => ‹SSet.KanComplex A›) (fun _ => hφ) x y
  have := isIso_mapSpace_map_of_componentInclusion hi (φ.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) y)
  have h₂ := (isWeakEquivalence_of_isIso
    (mapSpace.map (constSpaceMap i) (φ.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) y))).bijective_mapπ₀
  have e : mapSpace.map (constSpaceMap (φ ≫ i)) x y = mapSpace.map (constSpaceMap φ) x y ≫
      mapSpace.map (constSpaceMap i) (φ.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) y) := by
    unfold mapSpace.map
    refine Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm
    congr 1
  refine (congrArg Function.Bijective (funext fun c => ?_)).mpr (h₂.comp h₁)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  exact (SSet.mapπ₀_mk _ _).trans ((congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) c)) e).trans
    ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _).symm)))

/-- **A path between images is homotopic relative to its ends to the image of a path.** -/
theorem exists_path_map_eq [SSet.KanComplex X] [SSet.KanComplex B] {φ : X ⟶ A} {i : A ⟶ B}
    (hφ : IsWeakEquivalence φ) (hi : IsComponentInclusion i) {x y : X _⦋0⦌} (P : Δ[1] ⟶ B)
    (h₀ : intervalVertex 0 ≫ P = SSet.const ((φ ≫ i).app (op ⦋0⦌) x))
    (h₁ : intervalVertex 1 ≫ P = SSet.const ((φ ≫ i).app (op ⦋0⦌) y)) :
    ∃ Q : Δ[1] ⟶ X, intervalVertex 0 ≫ Q = SSet.const x ∧ intervalVertex 1 ≫ Q = SSet.const y ∧
      pathArrow (Q ≫ φ ≫ i) = pathArrow P := by
  have hB : IsSegalSpace (constSimplicialSpace B) := isSegalSpace_const _
  obtain ⟨c, hc⟩ := HoPoint.exists_arrow_eq (hZ := hB) (pathArrow P)
    (p := ⟨(φ ≫ i).app (op ⦋0⦌) x⟩) (q := ⟨(φ ≫ i).app (op ⦋0⦌) y⟩)
    ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))
  obtain ⟨d, hd⟩ := (bijective_mapπ₀_map_of_componentInclusion hφ hi x y).2 c
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := exists_pathArrow_eq (K := X) ⟨x, y, d⟩
  refine ⟨Q, hQ₀, hQ₁, ?_⟩
  rw [← pathArrow_map, hQ, ← hc]
  exact congrArg (fun a => (⟨(φ ≫ i).app (op ⦋0⦌) x, (φ ≫ i).app (op ⦋0⦌) y, a⟩ :
    HoArrow (constSimplicialSpace B))) hd

/-- **Paths with homotopic images are homotopic relative to their ends.** -/
theorem pathArrow_eq_of_map_eq [SSet.KanComplex X] [SSet.KanComplex B] {φ : X ⟶ A} {i : A ⟶ B}
    (hφ : IsWeakEquivalence φ) (hi : IsComponentInclusion i) {Q Q' : Δ[1] ⟶ X}
    (h₀ : intervalVertex 0 ≫ Q = intervalVertex 0 ≫ Q')
    (h₁ : intervalVertex 1 ≫ Q = intervalVertex 1 ≫ Q')
    (h : pathArrow (Q ≫ φ ≫ i) = pathArrow (Q' ≫ φ ≫ i)) : pathArrow Q = pathArrow Q' := by
  have hX : IsSegalSpace (constSimplicialSpace X) := isSegalSpace_const _
  have hB : IsSegalSpace (constSimplicialSpace B) := isSegalSpace_const _
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hX) (pathArrow Q)
    (p := ⟨pathEnd Q 0⟩) (q := ⟨pathEnd Q 1⟩) rfl rfl
  obtain ⟨u', hu'⟩ := HoPoint.exists_arrow_eq (hZ := hX) (pathArrow Q')
    (p := ⟨pathEnd Q 0⟩) (q := ⟨pathEnd Q 1⟩) (congrArg SSet.yonedaEquiv h₀.symm)
    (congrArg SSet.yonedaEquiv h₁.symm)
  rw [← pathArrow_map, ← pathArrow_map, ← hu, ← hu', ← HoPoint.arrow_map (hZ' := hB),
    ← HoPoint.arrow_map (hZ' := hB)] at h
  rw [← hu, ← hu', (bijective_mapπ₀_map_of_componentInclusion hφ hi _ _).1
    (HoPoint.arrow_injective h)]

/-- **Maps of homotopy fibres.** Weak homotopy equivalences onto unions of components of a source
and of a target induce one of homotopy fibres. -/
theorem exists_hoFiber_componentInclusion {X Y X' Y' A B : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {φ : X ⟶ A} {i : A ⟶ X'} {ψ : Y ⟶ B} {j : B ⟶ Y'} (hφ : IsWeakEquivalence φ)
    (hi : IsComponentInclusion i) (hψ : IsWeakEquivalence ψ) (hj : IsComponentInclusion j)
    {α : X ⟶ X'} {γ : Y ⟶ Y'} (hα : φ ≫ i = α) (hγ : ψ ≫ j = γ) (e : f ≫ γ = α ≫ f')
    (y : Y _⦋0⦌) :
    ∃ (K : SSet.{0}) (Φ : hoFiber f y ⟶ K) (ι : K ⟶ hoFiber f' (γ.app (op ⦋0⦌) y)),
      IsWeakEquivalence Φ ∧ IsComponentInclusion ι ∧ Φ ≫ ι = hoFiber.map α γ e y := by
  subst hα hγ
  have := hi.kanComplex
  have := hj.kanComplex
  have := hj.mono
  obtain ⟨k, hk⟩ := hj.exists_lift (i ≫ f') (fun a => by
    obtain ⟨c, hc⟩ := hφ.bijective_mapπ₀.2 (SSet.π₀.mk a)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    have h := congrArg (SSet.mapπ₀ (i ≫ f')) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine (hj.mem_range_of_π₀_eq h).1 ⟨ψ.app (op ⦋0⦌) (f.app (op ⦋0⦌) x), ?_⟩
    exact congrArg (fun t : X ⟶ Y' => t.app (op ⦋0⦌) x) e)
  have e' : f ≫ ψ = φ ≫ k := (cancel_mono j).1 (by
    rw [Category.assoc, e, Category.assoc, Category.assoc, hk])
  refine ⟨_, hoFiber.map φ ψ e' y, hoFiber.map i j hk (ψ.app (op ⦋0⦌) y),
    isWeakEquivalence_hoFiber_map hφ hψ e' y,
    hi.hoPullback_map (IsComponentInclusion.of_isIso _) hj _ _, ?_⟩
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  unfold hoFiber.map
  congr 1

end FusionFieldTheory
