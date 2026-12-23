/-
Rational points are dense in a twisted product of reduced closures.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.ProductClosure
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.TwistedClosed
import Canon.Lemmas.ClassicalLanglands.Convolution.TwistedLocus

/-!
# Rational points of `A ×̃ B` are dense

If `A` and `B` are the reduced closures of two sets of `k`-points of `Gr` and `B` is stable under
arcs, then a closed subfunctor that contains the classes of the pairs of `k`-points over the two
sets contains `A ×̃ B`.  So `A ×̃ B` is the reduced closure of these points.

## Main results

* `AlgebraicGeometry.loopPair`: the class of a loop and a point of `Gr`.
* `AlgebraicGeometry.twistedSubfunctor_pointsClosure_le`: the density.
* `AlgebraicGeometry.twistedSubfunctor_pointsClosure_eq`: the reduced closure.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

section Pair

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The point `[g, b]` of the twisted product of a loop `g` and a point `b` of `Gr`: its first
projection is the class of `g` and its product is `g b`. -/
def loopPair {R : CommAlgCat.{u} k} (g : LoopGroup k H R) (b : (loopQuotient k H).obj R) :
    (twistedSquare k H).obj R :=
  (twistedShear k H).inv.app R (loopQuotientPoint k H R g, loopSMul g b)

/-- The first projection of `[g, b]`. -/
theorem twistedFst_loopPair {R : CommAlgCat.{u} k} (g : LoopGroup k H R)
    (b : (loopQuotient k H).obj R) :
    (twistedFst k H).app R (loopPair g b) = loopQuotientPoint k H R g :=
  congrArg Prod.fst ((twistedShear_hom_app (loopPair g b)).symm.trans
    (Iso.inv_hom_id_app_apply (twistedShear k H) R
      ((loopQuotientPoint k H R g, loopSMul g b) :
        (FunctorToTypes.prod (loopQuotient k H) (loopQuotient k H)).obj R)))

/-- The product of `[g, b]`. -/
theorem convolutionMul_loopPair {R : CommAlgCat.{u} k} (g : LoopGroup k H R)
    (b : (loopQuotient k H).obj R) :
    (convolutionMul k H).app R (loopPair g b) = loopSMul g b :=
  congrArg Prod.snd ((twistedShear_hom_app (loopPair g b)).symm.trans
    (Iso.inv_hom_id_app_apply (twistedShear k H) R
      ((loopQuotientPoint k H R g, loopSMul g b) :
        (FunctorToTypes.prod (loopQuotient k H) (loopQuotient k H)).obj R)))

/-- `[g, b]` commutes with base change. -/
theorem map_loopPair {R T : CommAlgCat.{u} k} (φ : R ⟶ T) (g : LoopGroup k H R)
    (b : (loopQuotient k H).obj R) :
    (twistedSquare k H).map φ (loopPair g b) =
      loopPair (loopBaseChange φ g) ((loopQuotient k H).map φ b) := by
  refine twistedSquare_ext ?_ ?_
  · rw [NatTrans.naturality_apply, twistedFst_loopPair, twistedFst_loopPair,
      loopQuotientPoint_baseChange]
  · rw [NatTrans.naturality_apply, convolutionMul_loopPair, convolutionMul_loopPair,
      loopSMul_baseChange]

/-- On the class of a loop, `[g, b]` is the class of the pair. -/
theorem loopPair_point {R : CommAlgCat.{u} k} (g x : LoopGroup k H R) :
    loopPair g (loopQuotientPoint k H R x) = twistedSquarePoint k H R g x :=
  twistedSquare_ext (by rw [twistedFst_loopPair, twistedFst_point])
    (by rw [convolutionMul_loopPair, convolutionMul_point, loopSMul_point])

/-- An arc passes from the loop to the point: `[g a, b] = [g, a b]`. -/
theorem loopPair_mul_arc {R : CommAlgCat.{u} k} (g : LoopGroup k H R) (a : ArcGroup k H R)
    (b : (loopQuotient k H).obj R) :
    loopPair (g * ArcGroup.toLoopGroup k H R a) b =
      loopPair g (loopSMul (ArcGroup.toLoopGroup k H R a) b) := by
  refine twistedSquare_ext ?_ ?_
  · have h : AffineGrassmannian.ofLoop k H R (g * ArcGroup.toLoopGroup k H R a) =
        AffineGrassmannian.ofLoop k H R g :=
      (QuotientGroup.eq.2 (MonoidHom.mem_range.2 ⟨a, (inv_mul_cancel_left g _).symm⟩)).symm
    rw [twistedFst_loopPair, twistedFst_loopPair, loopQuotientPoint, loopQuotientPoint, h]
  · rw [convolutionMul_loopPair, convolutionMul_loopPair, loopSMul_mul]

end Pair

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable {W : Subfunctor (twistedSquare k H)} {t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}

/-- A closed subfunctor that contains `[g, y]` for the rational points `y` of `t` contains `[g, b]`
for the points `b` of the reduced closure. -/
theorem loopPair_mem_of_const (hW : IsClosedSubfunctor W) {T : CommAlgCat.{u} k}
    (g : LoopGroup k H T)
    (h : ∀ y ∈ t, loopPair g ((loopQuotient k H).map (constantHom k T) y) ∈ W.obj T)
    {b : (loopQuotient k H).obj T} (hb : b ∈ (pointsClosure (loopQuotient k H) t).obj T) :
    loopPair g b ∈ W.obj T := by
  obtain ⟨W', hW', hW''⟩ := hW.exists_comap
    (F := FunctorToTypes.prod.{u + 1} ((loopGroupPresheaf k H ⋙ forget GrpCat.{u}) ⋙
      uliftFunctor.{u + 1}) (loopQuotient k H))
    (fun R p => loopPair (p.1.down : LoopGroup k H R) p.2)
    (fun φ p => (map_loopPair φ (p.1.down : LoopGroup k H _) p.2).symm)
  have := mem_prod_of_mem_pointsClosure hW' (ULift.up g)
    (fun y hy => by rw [hW'']; exact h y hy) hb
  rwa [hW''] at this

/-- A closed subfunctor of `Gr ×̃ Gr` that contains the classes of the pairs over two sets of
`k`-points contains the twisted product of their reduced closures, if the second is stable under
arcs. -/
theorem twistedSubfunctor_pointsClosure_le [IsAlgClosed k]
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hsurj : Function.Surjective (loopQuotientPoint k H (CommAlgCat.of k k)))
    (hB : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R),
      y ∈ (pointsClosure (loopQuotient k H) t).obj R →
        loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ (pointsClosure (loopQuotient k H) t).obj R)
    (hW : IsClosedSubfunctor W) (h : twistedLocus k H s t ⊆ W.obj (CommAlgCat.of k k)) :
    twistedSubfunctor (pointsClosure (loopQuotient k H) s) (pointsClosure (loopQuotient k H) t) ≤
      W := by
  set B := pointsClosure (loopQuotient k H) t
  have hBc : IsClosedSubfunctor B := isClosedSubfunctor_pointsClosure t
  -- if one lift of `a` is good then all lifts of all base changes are
  have good : ∀ (T : CommAlgCat.{u} k) (g g' : LoopGroup k H T),
      loopQuotientPoint k H T g = loopQuotientPoint k H T g' →
      (∀ y ∈ t, loopPair g ((loopQuotient k H).map (constantHom k T) y) ∈ W.obj T) →
      ∀ b ∈ B.obj T, loopPair g' b ∈ W.obj T := by
    intro T g g' hgg' hg b hb
    obtain ⟨S, hS, hS'⟩ := exists_cover_of_loopQuotientPoint_eq hgg'
    refine hW.mem_of_locally hS fun U φ hφ => ?_
    obtain ⟨a, ha⟩ := hS' U φ hφ
    have ha' : loopBaseChange φ g' = loopBaseChange φ g * ArcGroup.toLoopGroup k H U a := ha
    rw [map_loopPair, ha', loopPair_mul_arc]
    refine loopPair_mem_of_const hW _ (fun y hy => ?_) (hB U a _ (B.map φ hb))
    have hc : constantHom k T ≫ φ = constantHom k U := CommAlgCat.hom_ext (Subsingleton.elim _ _)
    rw [← hc, Functor.map_comp_apply, ← map_loopPair]
    exact W.map φ (hg y hy)
  let V : Subfunctor (loopQuotient k H) :=
    { obj := fun R => {a | ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T) (g : LoopGroup k H T),
        (loopQuotient k H).map φ a = loopQuotientPoint k H T g →
        ∀ b ∈ B.obj T, loopPair g b ∈ W.obj T}
      map := fun {R S} φ a ha T ψ g hg =>
        ha T (φ ≫ ψ) g (by rw [Functor.map_comp_apply]; exact hg) }
  have hV : IsClosedSubfunctor V := by
    refine isClosedSubfunctor_of_locally (fun R a S hS hloc => ?_) fun R a => ?_
    · intro T φ g hg b hb
      refine hW.mem_of_locally ((affineFppfTopology (CommRingCat.of k)).pullback_stable φ.op hS)
        fun U ψ hψ => ?_
      rw [map_loopPair]
      refine hloc U (φ ≫ ψ) hψ U (𝟙 U) _ ?_ _ (B.map ψ hb)
      rw [Functor.map_id_apply, Functor.map_comp_apply, hg, loopQuotientPoint_baseChange]
    · obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint a
      refine ⟨S, hS, fun T φ hφ => ?_⟩
      obtain ⟨g, hg⟩ := hS' T φ hφ
      choose I hI using fun y : t =>
        hW T (loopPair g ((loopQuotient k H).map (constantHom k T) y.1))
      refine ⟨⨆ y, I y, fun U ψ => ?_⟩
      have hg' : (loopQuotient k H).map ψ ((loopQuotient k H).map φ a) =
          loopQuotientPoint k H U (loopBaseChange ψ g) := by
        rw [hg, loopQuotientPoint_baseChange]
      have hc : constantHom k T ≫ ψ = constantHom k U :=
        CommAlgCat.hom_ext (Subsingleton.elim _ _)
      constructor
      · intro hVa c hc'
        have hle : ⨆ y, I y ≤ RingHom.ker ψ.hom.toRingHom := iSup_le fun y d hd =>
          (hI y U ψ).1 (by
            rw [map_loopPair, ← Functor.map_comp_apply, hc]
            exact hVa U (𝟙 U) (loopBaseChange ψ g) (by rw [Functor.map_id_apply, hg']) _
              ((B.map ((constantHom k U))) (subset_pointsClosure t y.2))) d hd
        exact hle hc'
      · intro hzero U' χ g' hg'' b hb
        rw [hg', loopQuotientPoint_baseChange] at hg''
        refine good U' _ g' hg'' (fun y hy => ?_) b hb
        have hc' : constantHom k T ≫ ψ ≫ χ = constantHom k U' :=
          CommAlgCat.hom_ext (Subsingleton.elim _ _)
        rw [← hc', Functor.map_comp_apply, Functor.map_comp_apply, ← map_loopPair]
        refine W.map χ ?_
        rw [← map_loopPair]
        exact (hI ⟨y, hy⟩ U ψ).2 fun c hc' => hzero c (Submodule.mem_iSup_of_mem _ hc')
  have hsV : s ⊆ V.obj (CommAlgCat.of k k) := by
    intro a ha T φ g hg b hb
    obtain ⟨g₀, rfl⟩ := hsurj a
    rw [loopQuotientPoint_baseChange] at hg
    refine good T _ g hg (fun y hy => ?_) b hb
    obtain ⟨x, rfl⟩ := hsurj y
    have hc : (constantHom k T) = φ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
    rw [hc, ← map_loopPair, loopPair_point]
    exact W.map φ (h ⟨g₀, x, ha, hy, rfl⟩)
  intro R p hp
  obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint ((twistedFst k H).app R p)
  refine hW.mem_of_locally hS fun T φ hφ => ?_
  obtain ⟨g, hg⟩ := hS' T φ hφ
  obtain ⟨h₁, h₂⟩ :=
    (mem_twistedSubfunctor_iff_lift (isClosedSubfunctor_pointsClosure s) hBc
    hB).1 hp
  have hmem := pointsClosure_le hV hsV _ h₁ T φ g hg _ (h₂ T φ g hg)
  convert hmem using 1
  refine twistedSquare_ext ?_ ?_
  · rw [twistedFst_loopPair, NatTrans.naturality_apply, hg]
  · rw [convolutionMul_loopPair, NatTrans.naturality_apply, loopSMul_mul, mul_inv_cancel,
      loopSMul_one]

/-- The twisted product of two reduced closures, the second stable under arcs, is the reduced
closure of the classes of pairs of `k`-points over the two sets. -/
theorem twistedSubfunctor_pointsClosure_eq [IsAlgClosed k]
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hsurj : Function.Surjective (loopQuotientPoint k H (CommAlgCat.of k k)))
    (hB : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R),
      y ∈ (pointsClosure (loopQuotient k H) t).obj R →
        loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ (pointsClosure (loopQuotient k H) t).obj R) :
    twistedSubfunctor (pointsClosure (loopQuotient k H) s) (pointsClosure (loopQuotient k H) t) =
      pointsClosure (twistedSquare k H) (twistedLocus k H s t) := by
  refine le_antisymm (twistedSubfunctor_pointsClosure_le hsurj hB
    (isClosedSubfunctor_pointsClosure _) (subset_pointsClosure _)) ?_
  refine pointsClosure_le (isClosedSubfunctor_twistedSubfunctor
    (isClosedSubfunctor_pointsClosure _) (isClosedSubfunctor_pointsClosure _) hB) ?_
  rintro _ ⟨g, x, hg, hx, rfl⟩
  exact mem_twistedSubfunctor_of_lift (g := g) (twistedFst_point k H (CommAlgCat.of k k) g x)
    (by rw [twistedFst_point]; exact subset_pointsClosure _ hg)
    (by rw [convolutionMul_point, loopSMul_point, inv_mul_cancel_left]
        exact subset_pointsClosure _ hx)

end AlgebraicGeometry
