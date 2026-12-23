import Canon.DerivedGeometry.CotangentComplex
import Canon.Lemmas.DerivedGeometry.Cotangent.ModuleCofibres
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.FinalOverInvertible
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.RectangleOver
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Cofibre sequences along a map of algebras and relative cofibre sequences

A coCartesian map of pairs and the maps from its ends to zero modules bound a pushout square of
pairs, and a pushout of modules over one algebra is a pushout of pairs.  So the cofibre sequences
along a map of algebras are the relative cofibre sequences over it (Lurie, *Higher algebra*,
Definition 7.3.3.1).

## Main results

* `DerivedGeometry.Cotangent.isInitialExtension_of_isPushoutSquare`: pushouts of modules.
* `DerivedGeometry.Cotangent.exists_isRelativeCofiberSequence`,
  `DerivedGeometry.Cotangent.isCofibreSequenceAlong_of_isRelativeCofiberSequence`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

noncomputable section

namespace InfinityCat

/-- Being a zero object of a fibre, for the fibre as a pullback and as a subcomplex. -/
theorem exists_isZeroVertex_pullback_iff {X S : SSet.{u}} {q : X ⟶ S} {s : S _⦋0⦌}
    {v : (fibre q s : SSet.{u}) _⦋0⦌} {x : X _⦋0⦌} (hx : v.1 = x) :
    (∃ z : (pullback q (SSet.const (X := Δ[0]) (q.app _ x)) : SSet.{u}) _⦋0⦌,
      (pullback.fst q (SSet.const (X := Δ[0]) (q.app _ x))).app _ z = x ∧ IsZeroVertex _ z) ↔
    IsZeroVertex (fibre q s : SSet.{u}) v := by
  obtain ⟨y, hy⟩ := v
  obtain rfl : y = x := hx
  obtain rfl : q.app _ y = s := (vertex_mem_fibre_iff q s y).1 hy
  let e := (isPullback_fibre_point q (q.app _ y)).isoPullback
  have he : ∀ w, (pullback.fst q (SSet.const (q.app _ y))).app _ (e.hom.app (op ⦋0⦌) w) = w.1 :=
    fun w => congrArg (fun φ => φ.app _ w) (isPullback_fibre_point q _).isoPullback_hom_fst
  refine ⟨?_, fun h => ⟨_, he _, isZeroVertex_app_iso e h⟩⟩
  rintro ⟨z, hz, h⟩
  refine (congrArg (IsZeroVertex _) (Subtype.ext ?_)).mp (isZeroVertex_app_iso e.symm h)
  rw [← he]
  exact (congrArg _ (congrArg (fun φ => φ.app _ z) e.inv_hom_id)).trans hz

end InfinityCat

namespace DerivedGeometry.Cotangent

open InfinityCat

variable {k : Type u} [CommRing k]

/-- A zero module over an animated algebra is initial and final over the projection to algebras. -/
theorem isInitialOver_and_isFinalOver_of_isZeroVertex {B : (animatedAlgebras k) _⦋0⦌}
    {Z : (modulesOver B : SSet.{u + 1}) _⦋0⦌}
    (hZ : IsZeroVertex (modulesOver B : SSet.{u + 1}) Z) :
    IsInitialOver (animatedModules.toAlgebra k) Z.1 ∧
      IsFinalOver (animatedModules.toAlgebra k) Z.1 := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have := quasicategory_of_innerFibration (animatedModules.toAlgebra k)
  have := quasicategory_modulesOver B
  have key : ∀ {V W : (modulesOver B : SSet.{u + 1}) _⦋0⦌}, IsZeroVertex _ V → IsZeroVertex _ W →
      ∃ e : Edge V.1 W.1, IsInvertibleEdge e := fun {V W} hV hW => by
    obtain ⟨e⟩ := (isStronglyInitial_of_isHomInitial hV.1).nonempty_edge W
    exact ⟨e.map (fibre (animatedModules.toAlgebra k) B).ι,
      ((isStronglyInitial_of_isHomInitial hV.1).isInvertibleEdge
        (isStronglyInitial_of_isHomInitial hW.1) e).map _⟩
  obtain ⟨e, he⟩ := key (isZeroVertex_zeroObject B) hZ
  obtain ⟨e', he'⟩ := key hZ (isZeroVertex_zeroObject B)
  exact ⟨(isInitialOver_zeroSection B).of_invertible_edge e he,
    (isFinalOver_zeroSection B).of_invertible_edge e' he'⟩

/-- **A pushout of modules over an animated algebra is a pushout of pairs.** -/
theorem isInitialExtension_of_isPushoutSquare {B : (animatedAlgebras k) _⦋0⦌}
    {R : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver B : SSet.{u + 1})}
    (hR : IsPushoutSquare ((unitSquareTriangle 0 1).map R) ((unitSquareTriangle 1 0).map R)) :
    IsInitialExtension squareSpan.ι (R ≫ (fibre (animatedModules.toAlgebra k) B).ι) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have := quasicategory_of_innerFibration (animatedModules.toAlgebra k)
  have := quasicategory_modulesOver B
  let i := (fibre (animatedModules.toAlgebra k) B).ι
  have hB := isInitialExtension_const_span B
  obtain ⟨z, hz, hs, hp⟩ := exists_pushoutSquare_over_algebras (squareSpan.ι ≫ R ≫ i) hB
    (by rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const])
  let S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver B : SSet.{u + 1}) :=
    Subcomplex.lift z (range_le_fibre _ _ _ hp)
  have hS : S ≫ i = z := Subcomplex.lift_ι _ _
  obtain ⟨H, H₀, H₁, -, hH⟩ := IsInitialExtension.exists_invertible_family
    ((isPushoutSquare_iff_isInitialExtension S).1 (isPushoutSquare_fibre S (hS.symm ▸ hz) hB))
    ((isPushoutSquare_iff_isInitialExtension R).1 hR)
    (by rw [← cancel_mono i, Category.assoc, hS, hs, Category.assoc])
  have h := isPushoutSquare_of_components (H ≫ i) (fun b => by
    obtain ⟨J⟩ := hH b
    exact ⟨(J.map i).ofEq ((SSet.yonedaEquiv_comp (lift (SSet.const b) (𝟙 _) ≫ H) i).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))⟩) (by
    rw [reassoc_of% H₀, hS, isPushoutSquare_iff_isInitialExtension]
    exact hz)
  rwa [reassoc_of% H₁, isPushoutSquare_iff_isInitialExtension] at h

/-- **A coCartesian map of pairs and the maps from its ends to zero modules** bound a pushout
square of pairs, whose horizontal sides are coCartesian. -/
theorem exists_pushoutSquare_of_isCoCartesianEdge {g : (animatedAlgebras k) _⦋1⦌}
    {c a m : (animatedModules k) _⦋1⦌} (hc : IsCoCartesianEdge (animatedModules.toAlgebra k) c)
    (hcg : (animatedModules.toAlgebra k).app _ c = g)
    (ha : (animatedModules.toAlgebra k).app _ a =
      (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 1 g))
    (hm : (animatedModules.toAlgebra k).app _ m =
      (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 0 g))
    (hca : (animatedModules k).δ 1 c = (animatedModules k).δ 1 a)
    (hcm : (animatedModules k).δ 0 c = (animatedModules k).δ 1 m)
    (h₀ : IsInitialOver (animatedModules.toAlgebra k) ((animatedModules k).δ 0 a))
    (h₁ : IsInitialOver (animatedModules.toAlgebra k) ((animatedModules k).δ 0 m))
    (h₂ : IsFinalOver (animatedModules.toAlgebra k) ((animatedModules k).δ 0 m)) :
    ∃ l : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k, IsInitialExtension squareSpan.ι l ∧
      l ≫ animatedModules.toAlgebra k = fst _ _ ≫ SSet.yonedaEquiv.symm g ∧
      l.app _ (unitSquareEdge 0 0 1 0).edge = c ∧ l.app _ (unitSquareEdge 0 0 0 1).edge = a ∧
      l.app _ (unitSquareEdge 1 0 1 1).edge = m ∧
      ∀ i : Fin 2, IsCoCartesianEdge (animatedModules.toAlgebra k)
        (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l)) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have := quasicategory_of_innerFibration (animatedModules.toAlgebra k)
  let gA : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.yonedaEquiv.symm g
  obtain ⟨l, hl, hlc, hla, hlm⟩ := exists_square_of_isFinalOver (p := animatedModules.toAlgebra k)
    (f := gA) (c := c) (a := a) (m := m) (hcg.trans (Equiv.apply_symm_apply _ _).symm)
    (ha.trans (by rw [SSet.yonedaEquiv_symm_app_vertex_zero]))
    (hm.trans (by rw [SSet.yonedaEquiv_symm_app_vertex_one])) hca hcm h₂
  have hrow : ∀ i : Fin 2, IsCoCartesianEdge (animatedModules.toAlgebra k)
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l)) := fun i => by
    rw [yonedaEquiv_row]
    fin_cases i
    · exact hlc.symm ▸ hc
    · refine isCoCartesianEdge_of_isInitialOver ?_ ?_
      · rw [← hla] at h₀
        exact (congrArg (IsInitialOver _) (((unitSquareEdge 0 0 0 1).map l).tgt_eq.trans
          ((unitSquareEdge 0 1 1 1).map l).src_eq.symm)).mp h₀
      · rw [← hlm] at h₁
        exact (congrArg (IsInitialOver _) (((unitSquareEdge 1 0 1 1).map l).tgt_eq.trans
          ((unitSquareEdge 0 1 1 1).map l).tgt_eq.symm)).mp h₁
  refine ⟨l, isInitialExtension_of_isCoCartesianEdge_sides (p := animatedModules.toAlgebra k) l ?_
    hrow, hl, hlc, hla, hlm, hrow⟩
  have h := isInitialExtension_squareSpan_swap (isInitialExtension_firstColumn_span gA)
  rwa [lift_snd_assoc, ← hl] at h

/-- A map of modules over `B` lies over the degenerate edge at `B`. -/
theorem toAlgebra_edge {B : (animatedAlgebras k) _⦋0⦌}
    {M N : (modulesOver B : SSet.{u + 1}) _⦋0⦌} (e : Edge M N) :
    (animatedModules.toAlgebra k).app _ e.edge.1 = (animatedAlgebras k).σ 0 B := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2
  exact hφ.symm.trans (congrArg (fun ψ => (animatedAlgebras k).map ψ B)
    (Subsingleton.elim (α := (op ⦋0⦌) ⟶ (op ⦋1⦌)) φ.op _))

/-- **A cofibre sequence along a map `g` of algebras is a relative cofibre sequence** over the map
of algebras under its first map. -/
theorem exists_isRelativeCofiberSequence {g : (animatedAlgebras k) _⦋1⦌}
    {p₁ p₂ : (animatedModules k) _⦋1⦌} (h : animatedModules.IsCofibreSequenceAlong g p₁ p₂) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k,
      IsRelativeCofiberSequence (animatedModules.toAlgebra k) z ∧
      z ≫ animatedModules.toAlgebra k =
        fst _ _ ≫ SSet.yonedaEquiv.symm ((animatedModules.toAlgebra k).app _ p₁) ∧
      z.app _ (unitSquareEdge 0 0 1 0).edge = p₁ ∧
      z.app _ (unitSquareEdge 1 0 1 1).edge = p₂ := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have := quasicategory_of_innerFibration (animatedModules.toAlgebra k)
  obtain ⟨τ, hτg, hc, rfl, M, L', Z, L'', v, w, z, z', d, τ₁, τ₂, hv, rfl, hZ, hpush⟩ := h
  have hcg : (animatedModules.toAlgebra k).app _ ((animatedModules k).δ 2 τ) = g :=
    ((SSet.δ_naturality_apply _ _ _).trans (congrArg _ hτg)).trans
      (SSet.δ_comp_σ_succ_apply (i := 1) g)
  let A := (animatedAlgebras k).δ 1 g
  let B := (animatedAlgebras k).δ 0 g
  -- the square of modules over the second algebra
  obtain ⟨R, hR₁, hR₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨hRv, -, hRz, hRw⟩ := app_unitSquareEdge hR₁ hR₂
  let s := R ≫ (fibre (animatedModules.toAlgebra k) B).ι
  have hs : IsInitialExtension squareSpan.ι s := isInitialExtension_of_isPushoutSquare
    ((NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map R)
      (τ₂ := (unitSquareTriangle 1 0).map R) hR₁ hR₂).2.2.2 hpush)
  have hsB : s ≫ animatedModules.toAlgebra k = SSet.const B := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  -- the faces of the triangle of algebras
  have hsτ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ s =
      stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm τ :=
    SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_row, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← hv]
      exact congrArg Subtype.val hRv)
  have hb₀ : stdSimplex.δ 0 ▷ Δ[1] ≫ fst _ _ ≫ SSet.yonedaEquiv.symm τ ≫
      animatedModules.toAlgebra k = SSet.const B :=
    (whiskerRight_fst_assoc _ _ _).trans (by
      rw [← reassoc_of% hsτ, hsB, SSet.comp_const, SSet.comp_const])
  have hδ : ∀ i : Fin 3, stdSimplex.δ i ≫ SSet.yonedaEquiv.symm τ ≫ animatedModules.toAlgebra k =
      SSet.yonedaEquiv.symm
        ((animatedModules.toAlgebra k).app _ ((animatedModules k).δ i τ)) := fun i =>
    SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact (SSet.δ_naturality_apply _ _ _).symm)
  have hb : ∀ i : Fin 3, stdSimplex.δ i ▷ Δ[1] ≫ fst _ _ ≫ SSet.yonedaEquiv.symm τ ≫
      animatedModules.toAlgebra k = fst _ _ ≫ SSet.yonedaEquiv.symm
        ((animatedModules.toAlgebra k).app _ ((animatedModules k).δ i τ)) := fun i =>
    (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (hδ i))
  -- the square from the first algebra to the second
  have hA : (animatedModules.toAlgebra k).app (op ⦋0⦌) ((zeroSection k).app _ A) = A :=
    congrArg (fun φ => φ.app _ A) (zeroSection_toAlgebra k)
  obtain ⟨a, ha⟩ := (isFinalOver_zeroSection A).exists_edge_over
    (y := (animatedModules k).δ 1 ((animatedModules k).δ 2 τ))
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hcg).trans hA.symm))
  have hz0 : (animatedModules k).δ 0 z.edge.1 = Z.1 := congrArg Subtype.val z.tgt_eq
  have hz1 : (animatedModules k).δ 1 z.edge.1 = M.1 := congrArg Subtype.val z.src_eq
  have hM : M.1 = (animatedModules k).δ 0 ((animatedModules k).δ 2 τ) :=
    (congrArg Subtype.val v.src_eq).symm.trans ((congrArg _ hv).trans
      (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).symm)
  obtain ⟨hZ₁, hZ₂⟩ := isInitialOver_and_isFinalOver_of_isZeroVertex hZ
  obtain ⟨l, hli, hl, hlc, hla, hlz, -⟩ := exists_pushoutSquare_of_isCoCartesianEdge
    (a := a.edge) (m := z.edge.1) hc hcg (ha.trans (congrArg _ hA)) (toAlgebra_edge z)
    a.src_eq.symm (hM.symm.trans hz1.symm) (a.tgt_eq.symm ▸ isInitialOver_zeroSection A)
    (hz0.symm ▸ hZ₁) (hz0.symm ▸ hZ₂)
  -- the rectangle
  obtain ⟨D, hD₂, hD₀, hDτ, hDb⟩ := exists_rectangle_over_of_row (p := animatedModules.toAlgebra k)
    (z := l) (r := s) (t := SSet.yonedaEquiv.symm τ)
    (b := fst _ _ ≫ SSet.yonedaEquiv.symm τ ≫ animatedModules.toAlgebra k)
    (SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_column, yonedaEquiv_column, hlz]
      exact (congrArg Subtype.val hRz).symm))
    (SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_row, hlc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]))
    hsτ
    (hl.trans ((hb 2).trans
      (congrArg (fun x => fst _ _ ≫ SSet.yonedaEquiv.symm x) hcg)).symm) (hsB.trans hb₀.symm)
    (by rw [lift_fst_assoc, Category.id_comp])
  let q := stdSimplex.δ 1 ▷ Δ[1] ≫ D
  have hq : q ≫ animatedModules.toAlgebra k = fst _ _ ≫ SSet.yonedaEquiv.symm
      ((animatedModules.toAlgebra k).app _ ((animatedModules k).δ 1 τ)) := by
    rw [Category.assoc, hDb]
    exact hb 1
  have hcol : q.app _ (unitSquareEdge 0 0 0 1).edge = a.edge := by
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app _ (unitSquareEdge 0 0 0 1).edge) hD₂).trans hla)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      rfl)
  have hcorner : q.app _ (SSet.squareVertex 0 1) = (zeroSection k).app _ A :=
    ((unitSquareEdge 0 0 0 1).map q).tgt_eq.symm.trans ((congrArg _ hcol).trans a.tgt_eq)
  refine ⟨q, ⟨⟨_, hq⟩, (exists_isZeroVertex_pullback_iff hcorner.symm).2
    (isZeroVertex_zeroObject A), (isPushoutSquareMap_iff _).2 (isPushoutSquare_outer ?_ ?_)⟩,
    hq, ?_, ?_⟩
  · rw [hD₂, isPushoutSquare_iff_isInitialExtension]
    exact hli
  · rw [hD₀, isPushoutSquare_iff_isInitialExtension]
    exact hs
  · refine Eq.trans ?_ ((congrArg (fun φ => SSet.yonedaEquiv (stdSimplex.δ 1 ≫ φ)) hDτ).trans
      ((yonedaEquiv_δ_comp _ _).trans (congrArg ((animatedModules k).δ 1)
        (Equiv.apply_symm_apply _ _))))
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app _ (unitSquareEdge 1 0 1 1).edge) hD₀).trans
      (congrArg Subtype.val hRw))
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      rfl)

/-- **A relative cofibre sequence over a map `g` of algebras is a cofibre sequence along `g`.** -/
theorem isCofibreSequenceAlong_of_isRelativeCofiberSequence {g : (animatedAlgebras k) _⦋1⦌}
    {q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k}
    (h : IsRelativeCofiberSequence (animatedModules.toAlgebra k) q)
    (hq : q ≫ animatedModules.toAlgebra k = fst _ _ ≫ SSet.yonedaEquiv.symm g) :
    animatedModules.IsCofibreSequenceAlong g (q.app _ (unitSquareEdge 0 0 1 0).edge)
      (q.app _ (unitSquareEdge 1 0 1 1).edge) := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have := quasicategory_of_innerFibration (animatedModules.toAlgebra k)
  let gA : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.yonedaEquiv.symm g
  let A := (animatedAlgebras k).δ 1 g
  let B := (animatedAlgebras k).δ 0 g
  have hgB : stdSimplex.δ 0 ▷ Δ[1] ≫ fst _ _ ≫ stdSimplex.σ 1 ≫ gA = SSet.const B :=
    (whiskerRight_δ_zero_fst_σ_one gA).trans
      (congrArg SSet.const (SSet.yonedaEquiv_symm_app_vertex_one g))
  have hqA : ∀ j : Fin 2,
      (animatedModules.toAlgebra k).app _ (q.app _ (unitSquareVertex 0 j)) = A := fun j =>
    (congrArg (fun φ => φ.app _ (unitSquareVertex 0 j)) hq).trans
      (SSet.yonedaEquiv_symm_app_vertex_zero g)
  -- the base change of the first module
  obtain ⟨c, hc, hcg, hcq⟩ := exists_baseChange g (hqA 0)
  have hB : (animatedModules.toAlgebra k).app (op ⦋0⦌) ((zeroSection k).app _ B) = B :=
    congrArg (fun φ => φ.app _ B) (zeroSection_toAlgebra k)
  obtain ⟨m, hm⟩ := (isFinalOver_zeroSection B).exists_edge_over (y := (animatedModules k).δ 0 c)
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hcg).trans hB.symm))
  have hZ : IsZeroVertex (modulesOver A : SSet.{u + 1})
      ⟨q.app _ (unitSquareVertex 0 1), (vertex_mem_fibre_iff _ _ _).2 (hqA 1)⟩ :=
    (exists_isZeroVertex_pullback_iff rfl).1 h.2.1
  obtain ⟨l, hli, hl, hlc, hla, hlm, hrow⟩ := exists_pushoutSquare_of_isCoCartesianEdge
    (a := q.app _ (unitSquareEdge 0 0 0 1).edge) (m := m.edge) hc hcg (by
      refine (congrArg (fun φ => φ.app _ (unitSquareEdge 0 0 0 1).edge) hq).trans ?_
      refine (congrArg (gA.app _) (show (unitSquareEdge 0 0 0 1).edge.1 = (Δ[1] : SSet.{u + 1}).σ 0
        (stdSimplex.obj₀Equiv.symm 0) from
          SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)).trans ?_
      rw [σ_naturality_apply, SSet.yonedaEquiv_symm_app_vertex_zero])
    (hm.trans (congrArg _ hB)) (hcq.trans ((unitSquareEdge 0 0 0 1).map q).src_eq.symm)
    m.src_eq.symm
    ((congrArg (IsInitialOver _) ((unitSquareEdge 0 0 0 1).map q).tgt_eq).mpr
      (isInitialOver_and_isFinalOver_of_isZeroVertex hZ).1)
    (m.tgt_eq.symm ▸ isInitialOver_zeroSection B) (m.tgt_eq.symm ▸ isFinalOver_zeroSection B)
  -- the rectangle
  obtain ⟨D, hD₂, hD₁, hDb⟩ := exists_rectangle_of_isCoCartesianEdge
    (p := animatedModules.toAlgebra k) (l := l) (z := q) (b := fst _ _ ≫ stdSimplex.σ 1 ≫ gA)
    (SSet.yonedaEquiv.injective (by rw [yonedaEquiv_column, yonedaEquiv_column, hla]))
    (hl.trans (whiskerRight_δ_fst_σ_one gA 2 (by decide)).symm)
    (hq.trans (whiskerRight_δ_fst_σ_one gA 1 (by decide)).symm) hrow
  let s := stdSimplex.δ 0 ▷ Δ[1] ≫ D
  have hs : s ≫ animatedModules.toAlgebra k = SSet.const B := by
    rw [Category.assoc, hDb, hgB]
  let R : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver B : SSet.{u + 1}) :=
    Subcomplex.lift s (range_le_fibre _ _ _ hs)
  have hR : IsPushoutSquare ((unitSquareTriangle 0 1).map R) ((unitSquareTriangle 1 0).map R) := by
    refine isPushoutSquare_fibre R ?_ (isInitialExtension_const_span B)
    rw [Subcomplex.lift_ι, ← isPushoutSquare_iff_isInitialExtension]
    refine isPushoutSquare_right ?_ ?_
    · rw [hD₂, isPushoutSquare_iff_isInitialExtension]
      exact hli
    · rw [hD₁, ← isPushoutSquareMap_iff]
      exact h.2.2
  have hzero : IsZeroVertex (modulesOver B : SSet.{u + 1}) (R.app _ (unitSquareVertex 0 1)) := by
    convert isZeroVertex_zeroObject B using 1
    refine Subtype.ext (Eq.trans ?_ (((unitSquareEdge 1 0 1 1).map l).tgt_eq.symm.trans
      ((congrArg _ hlm).trans m.tgt_eq)))
    rw [← hD₂]
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
  -- the triangle
  let row : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hτ : ∀ i : Fin 3, (animatedModules k).δ i (SSet.yonedaEquiv (row ≫ D)) =
      (stdSimplex.δ i ▷ Δ[1] ≫ D).app _ (unitSquareEdge 0 0 1 0).edge := fun i => by
    rw [← yonedaEquiv_row, ← yonedaEquiv_δ_comp]
    rfl
  refine ⟨SSet.yonedaEquiv (row ≫ D), ?_, ?_, ?_, _, _, _, _, (unitSquareEdge 0 0 1 0).map R,
    (unitSquareEdge 1 0 1 1).map R, (unitSquareEdge 0 0 0 1).map R, (unitSquareEdge 0 1 1 1).map R,
    (unitSquareEdge 0 0 1 1).map R, (unitSquareTriangle 0 1).map R,
    (unitSquareTriangle 1 0).map R, (hτ 0).symm, ?_, hzero, hR⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hDb, lift_fst_assoc, Category.id_comp,
      stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
  · rw [hτ, hD₂, hlc]
    exact hc
  · rw [hτ, hD₁]
  · rw [← hD₁]
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

end DerivedGeometry.Cotangent
