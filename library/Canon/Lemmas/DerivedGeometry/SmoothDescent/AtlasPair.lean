import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial

/-!
# The pairs of an affine and the covering affines

When dg algebras model animated algebras, two affines smooth over a prestack map by smooth maps
to a third one, their fibre product.  If the second runs over a covering family, the maps from
the first together see every prime.

## Main results

* `DerivedGeometry.Prestack.exists_smoothPoints_edge`: smooth maps of smooth affines.
* `DerivedGeometry.Prestack.exists_smooth_pair`: the pairs.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- A smooth map between affines smooth over a prestack is one of their category. -/
theorem exists_smoothPoints_edge {y z : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y.1 z.1)
    (he : animatedAlgebras.IsSmooth (Y.proj.app _ (e.map (dgPoints.point Y)).edge)) :
    ∃ e' : SSet.Edge y z, e'.edge.1 = e.edge := by
  have hmem : e.edge ∈ (smoothPoints Y).obj (op ⦋1⦌) := fun θ => by
    have hθ : θ = 𝟙 _ ∨ θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 ∨
        θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 := by
      have h₀ : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
      rcases Fin.exists_fin_two.1 ⟨_, (rfl : θ.toOrderHom 0 = _)⟩ with a | a <;>
        rcases Fin.exists_fin_two.1 ⟨_, (rfl : θ.toOrderHom 1 = _)⟩ with b | b <;>
          rw [a, b] at h₀
      · exact .inr (.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> assumption))))
      · exact .inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> assumption)))
      · exact absurd h₀ (by decide)
      · exact .inr (.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> assumption))))
    rcases hθ with rfl | rfl | rfl
    · rw [op_id, Functor.map_id_apply]
      exact ⟨e.src_eq.symm ▸ isSmoothPoint_of_mem_smoothPoints y,
        e.tgt_eq.symm ▸ isSmoothPoint_of_mem_smoothPoints z, he⟩
    · rw [op_comp, Functor.map_comp_apply]
      have h := z.2 (SimplexCategory.σ 0)
      rwa [← e.tgt_eq] at h
    · rw [op_comp, Functor.map_comp_apply]
      have h := y.2 (SimplexCategory.σ 0)
      rwa [← e.src_eq] at h
  exact ⟨SSet.Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩

/-- The initial point of the fibre product of two smooth points is smooth, and so is its map from
the first of them. -/
theorem isSmoothPoint_and_isSmooth_of_isStronglyInitial [Quasicategory Y.points]
    {a y : Y.points _⦋0⦌} (ha : IsSmoothPoint Y a) (hy : IsSmoothPoint Y y)
    {c : (pointFibreProduct (altSlice.forget (SSet.const a : Δ[0] ⟶ Y.points)) y :
      SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    IsSmoothPoint Y ((altSlice.forget (SSet.const a : Δ[0] ⟶ Y.points)).app _ c.1.1) ∧
      animatedAlgebras.IsSmooth (Y.proj.app _ (slicePointEdge c.1.1).edge) := by
  let fa := altSlice.forget (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  let fy := altSlice.forget (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  let F := pointFibreProduct fa y
  constructor
  · obtain ⟨v, hv, hvs⟩ := exists_smooth_fibreProduct
      (altSlice.leftFibrations_forget (SSet.const a : Δ[0] ⟶ Y.points))
      (HomInitial.isStronglyInitial_identity a)
      ((congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const a)).mpr ha)
      (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y.points))
      (HomInitial.isStronglyInitial_identity y)
      ((congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const y)).mpr hy)
    let i := (isPullback_fibreProduct fa fy).isoPullback
    obtain ⟨e⟩ := hv.nonempty_edge (i.hom.app _ c)
    have h : (Limits.pullback.fst fa fy ≫ fa).app _ (i.hom.app _ c) = fa.app _ c.1.1 :=
      congrArg (fa.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (isPullback_fibreProduct fa fy).isoPullback_hom_fst (op ⦋0⦌)) c)
    exact (congrArg (IsSmoothPoint Y) h).mp (hvs.of_isInvertibleEdge _
      ((hv.isInvertibleEdge ((isStronglyInitial_app_iff_of_isIso i.hom c).2 hc) e).map
        (Limits.pullback.fst fa fy ≫ fa)))
  · obtain ⟨d, hd, hds⟩ := hy.4 a
    obtain ⟨g⟩ := (isStronglyInitial_swap hd).nonempty_edge c
    obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (g.map (F.ι ≫ fst _ _))
    have hi := (((isStronglyInitial_swap hd).isInvertibleEdge hc g).map (F.ι ≫ fst _ _)).map fa
    have hs := animatedAlgebras.IsSmooth.comp (t.map Y.proj) hds
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hi.map Y.proj))
    exact hs

/-- Jointly surjective points see every prime of a point along their fibre products. -/
theorem seenPrimes_slicePointEdge_of_isJointlySurjective [Quasicategory Y.points] {ι : Type (u + 1)}
    {a : ι → Y.points _⦋0⦌} {y : Y.points _⦋0⦌}
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj a)
    {c : ∀ i, (pointFibreProduct (altSlice.forget (SSet.const (a i) : Δ[0] ⟶ Y.points)) y :
      SSet.{u + 1}) _⦋0⦌} (hc : ∀ i, IsStronglyInitial (c i))
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj y)) :
    ∃ i, p ∈ seenPrimes (animatedAlgebras.piZero k) ((slicePointEdge (c i).1.2).map Y.proj) := by
  obtain ⟨i, w, e, g, hp⟩ := hsurj y p
  obtain ⟨sy, hsy, hey⟩ := exists_slicePointEdge_eq e
  obtain ⟨sa, hsa, -⟩ := exists_slicePointEdge_eq g
  let F := pointFibreProduct (altSlice.forget (SSet.const (a i) : Δ[0] ⟶ Y.points)) y
  let v : (F : SSet.{u + 1}) _⦋0⦌ := ⟨(sa, sy), hsa.trans hsy.symm⟩
  obtain ⟨h⟩ := (hc i).nonempty_edge v
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (h.map (F.ι ≫ snd _ _))
  refine ⟨i, seenPrimes_subset_of_comp (animatedAlgebras.piZero k) (t.map Y.proj) ?_⟩
  exact (seenPrimes_congr (animatedAlgebras.piZero k) (e.map Y.proj)
    ((slicePointEdge sy).map Y.proj) (congrArg (Y.proj.app _) hey.symm)).subset hp

/-- **Every affine smooth over the prestack is paired with the covering ones.**  An affine `y`
and each affine `u i` of a covering family map smoothly to an affine `z i` smooth over the
prestack, and the maps from `y` together see every prime. -/
theorem exists_smooth_pair (hT : InfinityCat.IsEquivalence (toAnimated k)) {ι : Type (u + 1)}
    (u : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun i => (dgPoints.point Y).app _ (u i).1) :
    ∃ (z : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (e : ∀ i, SSet.Edge y (z i))
      (_ : ∀ i, SSet.Edge (u i) (z i)),
      ∀ p, ∃ i, p ∈ seenPrimes (animatedAlgebras.piZero k)
        ((((e i).map (smoothPoints Y).ι).map (dgPoints.point Y)).map Y.proj) := by
  let F := dgPoints.point Y
  have hE : InfinityCat.IsEquivalence F := isEquivalence_dgPoints_fst hT Y
  have := pointSlice.quasicategory_base Y
  have hu := fun i => isSmoothPoint_of_mem_smoothPoints (u i)
  choose c hc hcs using fun i => (hu i).4 (F.app _ y.1)
  have hw := fun i => isSmoothPoint_and_isSmooth_of_isStronglyInitial (hu i)
    (isSmoothPoint_of_mem_smoothPoints y) (hc i)
  choose z₀ j hj using fun i => hE.exists_edge_to_app
    ((altSlice.forget (SSet.const (F.app _ (u i).1) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)).app _
      (c i).1.1)
  let z : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := fun i =>
    ⟨z₀ i, mem_smoothPoints_of_isSmoothPoint ((hw i).1.of_isInvertibleEdge (j i) (hj i))⟩
  let f := fun i => ((slicePointEdge (c i).1.2).ofEq rfl (c i).2.symm : SSet.Edge (F.app _ y.1) _)
  choose e s using fun i => hE.exists_edge_lift (f i) (j i)
  choose e' s' using fun i => hE.exists_edge_lift (slicePointEdge (c i).1.1) (j i)
  have hjs := fun i => animatedAlgebras.isSmooth_of_isInvertibleEdge _ ((hj i).map Y.proj)
  have he := fun i => animatedAlgebras.IsSmooth.comp ((s i).some.map Y.proj) (hcs i) (hjs i)
  have he' := fun i => animatedAlgebras.IsSmooth.comp ((s' i).some.map Y.proj) (hw i).2 (hjs i)
  choose E hE₁ using fun i => exists_smoothPoints_edge (y := y) (z := z i) (e i) (he i)
  choose E' _ using fun i => exists_smoothPoints_edge (y := u i) (z := z i) (e' i) (he' i)
  refine ⟨z, E, E', fun p => ?_⟩
  obtain ⟨i, h₁⟩ := seenPrimes_slicePointEdge_of_isJointlySurjective hsurj hc p
  refine ⟨i, ?_⟩
  rw [seenPrimes_congr (animatedAlgebras.piZero k)
    ((((E i).map (smoothPoints Y).ι).map F).map Y.proj) (((e i).map F).map Y.proj)
    (congrArg (fun t => Y.proj.app _ (F.app _ t)) (hE₁ i))]
  exact range_comap_pointMap_subset (animatedAlgebras.piZero k) (𝟙 _) ((s i).some.map Y.proj)
    ((hj i).map _) ((seenPrimes_congr (animatedAlgebras.piZero k)
      ((slicePointEdge (c i).1.2).map Y.proj) ((f i).map Y.proj) rfl).subset h₁)

end DerivedGeometry.Prestack

end
