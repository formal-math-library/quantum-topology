import Canon.DerivedGeometry.CotangentComplex.Proofs.ModuleLimits
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Skeleta
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# Universal pairs under a triangle

For a diagram `U` of presheaves on a triangle, the pairs with a map from `U` to their square-zero
triangle have an initial object.  Such pairs have small limits, and every one receives an edge
from one with values in a small set of spaces: the values of `U` generate a small
product-preserving subdiagram of the pair that the map factors through.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_underObjects_squareZeroTriangle`: the initial object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat CoherentNerve.Subdiagram

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {T T' : SSet.{u + 1}}

/-- A family of triangles of presheaves, as one diagram. -/
def cotangentTriangle (f : T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) :
    (opIndex (PolynomialAlgebraCat k) ⊗ (Δ[2] : SSet.{u + 1})) ⊗ T ⟶
      SSet.infinityCategoryOfSpaces.{u} :=
  (α_ _ _ _).hom ≫ uncurry (uncurry f)

theorem triangleDiagram_comp (j : T' ⟶ T)
    (f : T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) :
    cotangentTriangle (j ≫ f) = _ ◁ j ≫ cotangentTriangle f := by
  ext n ⟨⟨a, b⟩, t⟩
  rw [cotangentTriangle, cotangentTriangle, uncurry_natural_left, uncurry_natural_left]
  rfl

theorem triangleDiagram_injective
    {f f' : T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)}
    (h : cotangentTriangle f = cotangentTriangle f') : f = f' :=
  uncurry_injective (uncurry_injective ((cancel_epi (α_ _ _ _).hom).1 h))

/-- A diagram, as a family of triangles of presheaves. -/
def ofTriangleDiagram
    (H : (opIndex (PolynomialAlgebraCat k) ⊗ (Δ[2] : SSet.{u + 1})) ⊗ T ⟶
      SSet.infinityCategoryOfSpaces.{u}) :
    T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  curry (curry ((α_ _ _ _).inv ≫ H))

theorem triangleDiagram_ofTriangleDiagram
    (H : (opIndex (PolynomialAlgebraCat k) ⊗ (Δ[2] : SSet.{u + 1})) ⊗ T ⟶
      SSet.infinityCategoryOfSpaces.{u}) : cotangentTriangle (ofTriangleDiagram H) = H := by
  rw [cotangentTriangle, ofTriangleDiagram, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]

/-- The diagram of a constant family is constant. -/
theorem triangleDiagram_const
    (U : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌) :
    cotangentTriangle (SSet.const U : T ⟶ _) = fst _ _ ≫
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        cotangentTriangle (SSet.yonedaEquiv.symm U) := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T) U, ← SSet.yonedaEquiv_symm_zero,
    triangleDiagram_comp, ← Category.assoc]
  congr 1

/-- The triangle of a family of pairs is the diagram of the pairs along the homotopy. -/
theorem triangleDiagram_squareZeroTriangle (m : T ⟶ animatedModules k) :
    cotangentTriangle (m ≫ squareZeroTriangle k) =
      squareZeroHomotopy k ▷ T ≫ uncurry (m ≫ animatedModules.ι k) := by
  rw [triangleDiagram_comp, cotangentTriangle, squareZeroTriangle, uncurry_curry, uncurry_curry,
    Iso.hom_inv_id_assoc, MonoidalClosed.uncurry_eq]
  ext n ⟨j, t⟩
  rfl

/-- **The pairs with a map from a triangle to their square-zero triangle have an initial
object.** -/
theorem exists_isStronglyInitial_underObjects_squareZeroTriangle
    (U : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌) :
    ∃ v : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial v := by
  have hS : HasSmallFillers.{u} SSet.infinityCategoryOfSpaces.{u} :=
    hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _)
  have hΔ : ∀ n, Small.{u} ((Δ[2] : SSet.{u + 1}).obj n) := fun n => inferInstance
  have hC : HasSmallFillers.{u} ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) :=
    (hS.functors (small_opIndex _)).functors hΔ
  have hD : HasSmallFillers.{u} (animatedModules k) :=
    (hS.functors (small_opIndex _)).fullSubcomplex _
  let J := opIndex (PolynomialAlgebraCat k) ⊗ (Δ[2] : SSet.{u + 1})
  let g : J ⟶ opIndex (PolynomialModuleCat k) := squareZeroHomotopy k
  have hJ : ∀ n, Small.{u} (J.obj n) := fun n => by
    have := small_opIndex (PolynomialAlgebraCat k) n
    have := hΔ n
    exact small_of_injective (β := (opIndex (PolynomialAlgebraCat k)).obj n ×
      (Δ[2] : SSet.{u + 1}).obj n) (f := fun x => (x.1, x.2))
      fun x y h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let U₀ : J ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      cotangentTriangle (SSet.yonedaEquiv.symm U)
  let P : ULift.{u} (PolynomialModuleCat k × PolynomialModuleCat k) →
      ProductShape (PolynomialModuleCat k) := fun t =>
    ⟨_, _, _, PolynomialModuleCat.inl t.down.1 t.down.2, PolynomialModuleCat.inr t.down.1 t.down.2⟩
  let pt : PUnit.{u + 1} → PolynomialModuleCat k := fun _ => ⟨⟨0⟩, 0⟩
  obtain ⟨V, hV, hbound⟩ := exists_bounded_transformations g P pt hJ U₀
  -- the small set of pairs
  let M : Set ((animatedModules k) _⦋0⦌) := {t | ∀ a, objAt (SSet.homOfVertex t.1) a ∈ V}
  have : Small.{u} M := by
    have := small_diagrams (small_opIndex (PolynomialModuleCat k)) V
    refine small_of_injective (β := {p : opIndex (PolynomialModuleCat k) ⟶
      SimplicialNerve InfinityCat.Kan.{u} // ∀ a, objAt p a ∈ V})
      (f := fun t => ⟨SSet.homOfVertex t.1.1, t.2⟩) fun t t' h => ?_
    refine Subtype.ext (Subtype.ext ?_)
    rw [← SSet.diagramVertex_homOfVertex_eq t.1.1, ← SSet.diagramVertex_homOfVertex_eq t'.1.1]
    exact congrArg SSet.diagramVertex (congrArg Subtype.val h)
  obtain ⟨S, hSmall, hrep⟩ := exists_small_underObjects_representatives hC (squareZeroTriangle k) U M
  have := underObjects.quasicategory (squareZeroTriangle k) U
  refine exists_isStronglyInitial_of_weaklyInitial hC hD animatedModules.hasSmallLimits
    preservesSmallLimits_squareZeroTriangle S fun x => ?_
  -- the diagram of `x`
  let fx : Δ[0] ⟶ underObjects (squareZeroTriangle k) U := SSet.yonedaEquiv.symm x
  let d : (animatedModules k) _⦋0⦌ := (underObjects.base _ _).app _ x
  have hfd : fx ≫ underObjects.base _ _ = SSet.yonedaEquiv.symm d := by
    rw [SSet.yonedaEquiv.eq_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let H : J ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    J ◁ lift (SSet.const o) (𝟙 Δ[1]) ≫ cotangentTriangle (underObjects.homotopy fx)
  have hH : ∀ i : Fin 2, lift (𝟙 J) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
      lift (𝟙 J) (SSet.const o) ≫ cotangentTriangle
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ underObjects.homotopy fx) := by
    intro i
    rw [triangleDiagram_comp]
    simp only [H, ← Category.assoc]
    congr 1
  have H₀ : ι₀ ≫ H = U₀ := by
    refine (hH 0).trans ?_
    rw [show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      underObjects.homotopy fx = SSet.const U from (underObjects.homotopy_ends fx).1,
      ← SSet.yonedaEquiv_symm_zero]
  let p := SSet.homOfVertex d.1
  have H₁ : ι₁ ≫ H = g ≫ p := by
    refine (hH 1).trans ?_
    rw [show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      underObjects.homotopy fx = (fx ≫ underObjects.base _ _) ≫ squareZeroTriangle k from
        (underObjects.homotopy_ends fx).2, hfd, triangleDiagram_squareZeroTriangle,
      show SSet.yonedaEquiv.symm d ≫ animatedModules.ι k = SSet.yonedaEquiv.symm d.1 from
        SSet.yonedaEquiv_symm_comp _ _]
    ext n a
    exact congrArg (fun z => (uncurry (SSet.yonedaEquiv.symm d.1)).app n (g.app n a, z))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have hd := (InfinityCat.vertex_mem_fullSubcomplex_iff d.1).1 d.2
  obtain ⟨p', H', Q, R, hV', hP', hpt', -, -, Q₀, Q₁, -, R₁, R₀', R₁'⟩ :=
    hbound p H H₀ H₁ (fun t => hd.2 _ _) fun _ => hd.1
  let t : (animatedModules k) _⦋0⦌ :=
    ⟨SSet.diagramVertex (X := SSet.infinityCategoryOfSpaces.{u}) p',
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
        ((congrArg (IsProductPreservingModule k) (SSet.homOfVertex_diagramVertex_eq
          (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr
            ⟨hpt' PUnit.unit, fun A B => hP' ⟨(A, B)⟩⟩)⟩
  have ht : t ∈ M := fun a => (congrArg (fun q => objAt q a ∈ V)
    (SSet.homOfVertex_diagramVertex_eq (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr (hV' a)
  -- the edge of pairs
  have hQ : ∀ (i : Fin 2) (q : opIndex (PolynomialModuleCat k) ⟶
      SSet.infinityCategoryOfSpaces.{u}),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Q = q →
        (curry Q).app _ (stdSimplex.obj₀Equiv.symm i) = SSet.diagramVertex q := by
    intro i q hq
    refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_zero _).trans
      (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm))
    refine (SSet.const_comp _ _).symm.trans ((curry_natural_left _ _).symm.trans ?_)
    rw [← hq]
    refine congrArg curry ?_
    ext n ⟨b, z⟩
    rfl
  have hpd : SSet.diagramVertex p = d.1 := SSet.diagramVertex_homOfVertex_eq d.1
  obtain ⟨a, ha⟩ : ∃ a : Δ[1] ⟶ animatedModules k, a ≫ animatedModules.ι k = curry Q := by
    refine (SSet.isFullInclusion_infinityCat_fullSubcomplex _ :
      IsFullInclusion (animatedModules.ι k)).exists_lift (curry Q) fun v => ?_
    obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    exacts [⟨t, (hQ 0 p' Q₀).symm⟩, ⟨d, hpd.symm.trans (hQ 1 p Q₁).symm⟩]
  have ha' : ∀ (i : Fin 2) (z : (animatedModules k) _⦋0⦌),
      (curry Q).app _ (stdSimplex.obj₀Equiv.symm i) = z.1 →
      a.app _ (stdSimplex.obj₀Equiv.symm i) = z := fun i z hz =>
    Subtype.ext ((congrArg (fun φ : Δ[1] ⟶ _ => φ.app _ (stdSimplex.obj₀Equiv.symm i)) ha).trans hz)
  -- the edge under the triangle
  let ρ : J ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (J ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
  let G : Δ[1] ⊗ Δ[1] ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
    ofTriangleDiagram (ρ ≫ R)
  have G₀ : ι₀ ≫ G = SSet.const U := by
    refine triangleDiagram_injective ?_
    rw [triangleDiagram_comp, triangleDiagram_ofTriangleDiagram, triangleDiagram_const]
    refine Eq.trans ?_ R₀'
    ext n ⟨j, s⟩
    rfl
  have G₁ : ι₁ ≫ G = a ≫ squareZeroTriangle k := by
    refine triangleDiagram_injective ?_
    rw [triangleDiagram_comp, triangleDiagram_ofTriangleDiagram,
      triangleDiagram_squareZeroTriangle, ha]
    refine (Eq.trans ?_ R₁').trans
      (congrArg (squareZeroHomotopy k ▷ Δ[1] ≫ ·) (uncurry_curry Q).symm)
    ext n ⟨j, s⟩
    rfl
  let f : Δ[1] ⟶ underObjects (squareZeroTriangle k) U := underObjects.mk a G G₀ G₁
  have hf : SSet.stdSimplex.δ 0 ≫ f = fx := by
    rw [stdSimplex.δ_zero_eq_const]
    refine underObjects.hom_ext ?_ (triangleDiagram_injective ?_)
    · rw [Category.assoc, underObjects.mk_base, hfd, const_comp, ha' 1 d ((hQ 1 p Q₁).trans hpd),
        SSet.yonedaEquiv_symm_zero]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, triangleDiagram_comp,
        triangleDiagram_ofTriangleDiagram]
      have e : cotangentTriangle (underObjects.homotopy fx) =
          J ◁ snd _ _ ≫ H := by
        simp only [H, ← Category.assoc]
        conv_lhs => rw [← Category.id_comp (cotangentTriangle _)]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) <;> ext n ⟨j, z, s⟩ <;> rfl
      rw [e, ← R₁]
      ext n ⟨j, z, s⟩
      rfl
  let y : (underObjects (squareZeroTriangle k) U) _⦋0⦌ :=
    SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f)
  obtain ⟨t', e, he⟩ := underObjects.exists_ofEdge_eq y
  have hy : t' ∈ M := by
    have h₁ : (underObjects.base _ _).app _ y = t := by
      change (underObjects.base _ _).app _ (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f)) = t
      rw [← SSet.yonedaEquiv_comp, Category.assoc, underObjects.mk_base,
        stdSimplex.δ_one_eq_const, const_comp, SSet.yonedaEquiv_const]
      exact ha' 0 t (hQ 0 p' Q₀)
    have h₂ : (underObjects.base _ _).app _ (underObjects.ofEdge e) = t' := by
      rw [underObjects.ofEdge, ← SSet.yonedaEquiv_comp, underObjects.mk_base]
      exact SSet.yonedaEquiv_const _
    rw [← h₂, he, h₁]
    exact ht
  obtain ⟨s, hs, ⟨b⟩⟩ := hrep t' hy e
  have b' : Edge s y := he ▸ b
  let c : Edge y x := Edge.mk (SSet.yonedaEquiv f)
    ((δ_yonedaEquiv_eq_app f 1).trans (by
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f)
      rw [stdSimplex.δ_one_eq_const, const_comp, SSet.yonedaEquiv_const]
      rfl))
    ((δ_yonedaEquiv_eq_app f 0).trans (by
      have := congrArg SSet.yonedaEquiv hf
      rw [stdSimplex.δ_zero_eq_const, const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at this
      exact this))
  exact ⟨s, hs, nonempty_edge_trans b' c⟩

end DerivedGeometry

end
