import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConnected
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareLoops

/-!
# Components of rigidified fibre products over a split extension

Let `φ` be a map of fibre products by paths along a homotopy over maps `a`, `b` and `c`, and `m`
be `φ` rigidified along a trivial fibration `T` over animated algebras. If `a`, `b` and `c` satisfy
the conditions over the corners of the square of `T ⊕ N` and the ends of the rigidified target
have one component each over `T ⊕ N[1]`, then `m` is bijective on components over `T ⊕ N[1]`.

## Main results

* `DerivedGeometry.bijective_mapπ₀_rigidified_squareZeroShift`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations ι₀ ι₁)

noncomputable section

namespace HigherCat

/-- A point whose image lies in the component of that of a point of the other factor is the first
leg of a point of the homotopy fibre product. -/
theorem exists_hoPullback_fst_eq {A B W : SSet.{u}} [SSet.KanComplex W] (e : A ⟶ W) (t : B ⟶ W)
    {v : A _⦋0⦌} {w : B _⦋0⦌} (h : SSet.π₀.mk (e.app _ v) = SSet.π₀.mk (t.app _ w)) :
    ∃ p : (hoPullback e t) _⦋0⦌, (hoPullback.fst e t).app _ p = v := by
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq W h
  obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨ε⟩
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const v) (SSet.const w) p
    (by rw [h₀, SSet.const_comp]) (by rw [h₁, SSet.const_comp])), ?_⟩
  rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]

end HigherCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {W V V' X U P : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Components over `T ⊕ N[1]`.** -/
theorem bijective_mapπ₀_rigidified_squareZeroShift (T : Type u) [CommRing T] [Algebra k T]
    (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
    [IsCentralScalar T N] [IsScalarTower k T N]
    (hW : leftFibrations W.hom) (hV : leftFibrations V.hom) (hV' : leftFibrations V'.hom)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp P.hom)
    {z : W ⟶ V} {c : V ⟶ V'} {f : X ⟶ V'} {g : U ⟶ V'} {a : W ⟶ X} {b : W ⟶ U}
    (w : a ≫ f = b ≫ g) {e : X ⟶ W} (hae : a ≫ e = 𝟙 W) {π : P ⟶ W}
    {φ : pathFibreProduct z z ⟶ pathFibreProduct f g}
    (hφ₁ : φ ≫ pathFibreProduct.fst f g = pathFibreProduct.fst z z ≫ a)
    (hφ₂ : φ ≫ pathFibreProduct.snd f g = pathFibreProduct.snd z z ≫ b)
    {H : W.left ⊗ Δ[1] ⟶ V'.left}
    {L : (pathFibreProduct z z).left ⊗ Δ[1] ⟶ SSet.VerticalPath V'.hom}
    (h₀ : ι₀ ≫ H = (z ≫ c).left) (h₁ : ι₁ ≫ H = (a ≫ f).left)
    (hH : H ≫ V'.hom = CartesianMonoidalCategory.fst _ _ ≫ W.hom)
    (hL₀ : L ≫ SSet.VerticalPath.source V'.hom = (pathFibreProduct.fst z z).left ▷ Δ[1] ≫ H)
    (hL₁ : L ≫ SSet.VerticalPath.target V'.hom = (pathFibreProduct.snd z z).left ▷ Δ[1] ≫ H)
    (hι₀ : (ι₀ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev V'.hom =
      pathFibreProduct.homotopy z z ≫ c.left)
    (hι₁ : (ι₁ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev V'.hom =
      φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g)
    {m : pathFibreProduct (pathFibreProduct.fst z z) π ⟶
      pathFibreProduct (pathFibreProduct.fst f g ≫ e) π}
    (hm₁ : m ≫ pathFibreProduct.fst _ π = pathFibreProduct.fst _ π ≫ φ)
    (hm₂ : m ≫ pathFibreProduct.snd _ π = pathFibreProduct.snd _ π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ pathFibreProduct.homotopy _ π = pathFibreProduct.homotopy _ π)
    (hc : SquareCorners (splitSquareZero k T N (0 : ℕ)) c (π ≫ z))
    (ha : SquareCorners (splitSquareZero k T N (0 : ℕ)) a π)
    (hb : SquareCorners (splitSquareZero k T N (0 : ℕ)) b π)
    (hz : ∀ v, Function.Injective (SSet.mapπ₀ (overFibreMap z v)))
    (hR : (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst (pathFibreProduct.fst f g ≫ e) π) ≫ pathFibreProduct.fst f g)
        (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))).Subsingleton ∧
      (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst (pathFibreProduct.fst f g ≫ e) π) ≫ pathFibreProduct.snd f g)
        (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))).Subsingleton) :
    Function.Bijective
      (SSet.mapπ₀ (overFibreMap m (resolvedPoint (squareZeroShift k T N (1 : ℕ))))) := by
  let S := splitSquareZero k T N (0 : ℕ)
  have hPl : leftFibrations P.hom := by
    rintro _ _ _ ⟨⟩
    exact hP _ (MorphismProperty.monomorphisms.infer_property _)
  have hbase : ∀ i : ℤ, i < 0 → S.base.obj.deg i = ⊥ :=
    splitSquareZero_base_connective T N (Int.natCast_nonneg 0)
  have hsh : ∀ i : ℤ, i < 0 → (squareZeroShift k T N (1 : ℕ)).obj.deg i = ⊥ :=
    squareZeroShift_connective k T N (Int.natCast_nonneg 1)
  have hzz := pathFibreProduct.leftFibrations_hom z z hW hW hV
  have hfg := pathFibreProduct.leftFibrations_hom f g hX hU hV'
  have hm0 := pathFibreProduct.leftFibrations_hom (pathFibreProduct.fst z z) π hzz hPl hW
  have hm1 := pathFibreProduct.leftFibrations_hom (pathFibreProduct.fst f g ≫ e) π hfg hPl hW
  refine ((isWeakEquivalence_fibre_resolvedPoint_iff hm0 hm1 m hbase hsh
    (splitBaseMap k T N (0 : ℕ)) (splitBaseMap_bijective k T N _).2 fun q hq _ => ⟨0, ?_⟩).1
      ?_).bijective_mapπ₀
  · rw [(splitBaseMap_bijective k T N _).1 (hq.trans (map_zero _).symm)]
    exact ⟨map_zero _, map_zero _⟩
  let s := resolvedPoint S.base
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono hP (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to P.left) (SSet.const s)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let t : Δ[0] ⟶ algebraFibre P S.base := pullback.lift l (𝟙 _) (by rw [hl, Category.id_comp])
  let x : Δ[0] ⟶ algebraFibre W S.base := t ≫ overFibreMap π s
  have hπ : ∀ v, (overFibreMap π s).app _ v ∈ HigherCat.component x := fun v ↦ by
    have := SSet.subsingleton_π₀_fibre_of_rlp hP s
    change SSet.π₀.mk _ = _
    rw [SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    exact congrArg _ (Subsingleton.elim _ _)
  have hid : overFibreMap (𝟙 W) s = 𝟙 _ :=
    pullback.hom_ext (by simp [overFibreMap, pullback.map])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- the ends of the points that matter lie in the components of the images of `x`
  let δ : W ⟶ pathFibreProduct f g := pathFibreProduct.lift (𝟙 W) (𝟙 W) rfl ≫ φ
  have hδ₁ : δ ≫ pathFibreProduct.fst f g = a := by
    rw [Category.assoc, hφ₁, ← Category.assoc]
    exact (congrArg (· ≫ a) (Over.OverMorphism.ext
      (pathFibreProduct.lift_projections _ _ _).1)).trans (Category.id_comp a)
  have hδ₂ : δ ≫ pathFibreProduct.snd f g = b := by
    rw [Category.assoc, hφ₂, ← Category.assoc]
    exact (congrArg (· ≫ b) (Over.OverMorphism.ext
      (pathFibreProduct.lift_projections _ _ _).2.1)).trans (Category.id_comp b)
  let v₀ := SSet.yonedaEquiv (x ≫ overFibreMap δ s)
  let p := pathFibreProduct.fst (pathFibreProduct.fst f g ≫ e) π
  have rng : ∀ {Y : Over (animatedAlgebras k : SSet.{u + 1})} (i : pathFibreProduct f g ⟶ Y),
      leftFibrations Y.hom →
      (Set.range (SSet.mapπ₀
        (overFibreMap (p ≫ i) (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))).Subsingleton →
      ∀ v v', (overFibreMap (pathFibreProduct.fst f g ≫ e) s).app _ v ∈ HigherCat.component x →
        (overFibreMap (pathFibreProduct.fst f g ≫ e) s).app _ v' ∈ HigherCat.component x →
          SSet.π₀.mk ((overFibreMap i s).app _ v) = SSet.π₀.mk ((overFibreMap i s).app _ v') :=
    fun {Y} i hY hr v v' hv hv' ↦ by
      have hr' := subsingleton_range_mapπ₀_algebraFibre_of_bijective hY hm1 (p ≫ i) hbase hsh
        (splitBaseMap k T N (0 : ℕ)) (splitBaseMap_bijective k T N _) hr
      have := InfinityCat.kanComplex_fibre_of_leftFibration hm1 s
      have lift : ∀ v, (overFibreMap (pathFibreProduct.fst f g ≫ e) s).app _ v ∈
          HigherCat.component x → ∃ u, (overFibreMap p s).app _ u = v := fun v hv ↦ by
        obtain ⟨u, hu⟩ := HigherCat.exists_hoPullback_fst_eq
          (overFibreMap (pathFibreProduct.fst f g ≫ e) s) (overFibreMap π s)
          (w := SSet.yonedaEquiv t) (hv.trans (by rw [← SSet.yonedaEquiv_comp]))
        have hinv : inv (pathFibreProduct.toFibreMaps (pathFibreProduct.fst f g ≫ e) π s) ≫
            overFibreMap p s = HigherCat.hoPullback.fst _ _ :=
          (IsIso.inv_comp_eq _).2 (pathFibreProduct.toFibreMaps_components _ _).1.symm
        exact ⟨(inv (pathFibreProduct.toFibreMaps _ π s)).app _ u,
          (congrArg (fun m => m.app (op ⦋0⦌) u) hinv).trans hu⟩
      obtain ⟨u, rfl⟩ := lift v hv
      obtain ⟨u', rfl⟩ := lift v' hv'
      have h' := hr' ⟨SSet.π₀.mk u, rfl⟩ ⟨SSet.π₀.mk u', rfl⟩
      rw [pathFibreProduct.overFibreMap_comp_eq, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
      exact h'
  have hv₀ : (overFibreMap (pathFibreProduct.fst f g ≫ e) s).app _ v₀ ∈
      HigherCat.component x := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc,
      ← pathFibreProduct.overFibreMap_comp_eq, ← Category.assoc δ, hδ₁, hae, hid, Category.comp_id]
    rfl
  refine pathFibreProduct.isWeakEquivalence_overFibreMap_rigidified hW hV hV' hX hU hPl w hφ₁ hφ₂
    ?_ h₀ h₁ hH hL₀ hL₁ hι₀ hι₁ hm₁ hm₂ hm₃ x ?_ ?_ ?_ hπ ?_ fun v hv ↦ ⟨?_, ?_⟩
  · rw [← Category.assoc, hφ₁, Category.assoc, hae, Category.comp_id]
  · have h := isWeakEquivalence_pathsMap_squareBase S hV hV' hP hc t
    rw [pathFibreProduct.overFibreMap_comp_eq, ← Category.assoc] at h
    exact h
  · exact isWeakEquivalence_pathsMap_squareBase S hW hX hP ha t
  · exact isWeakEquivalence_pathsMap_squareBase S hW hU hP hb t
  · intro v hv
    refine hz s ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]
    exact hv
  · refine (rng _ hX hR.1 v v₀ hv hv₀).trans (congrArg SSet.π₀.mk ?_)
    rw [← SSet.yonedaEquiv_comp, Category.assoc,
      ← pathFibreProduct.overFibreMap_comp_eq, hδ₁]
  · refine (rng _ hU hR.2 v v₀ hv hv₀).trans (congrArg SSet.π₀.mk ?_)
    rw [← SSet.yonedaEquiv_comp, Category.assoc,
      ← pathFibreProduct.overFibreMap_comp_eq, hδ₂]

end DerivedGeometry

end
