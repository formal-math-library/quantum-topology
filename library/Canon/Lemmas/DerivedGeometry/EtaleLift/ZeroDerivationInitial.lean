import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.IdentityArrows
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroDerivationHomotopy

/-!
# The zero derivation of an unramified coCartesian map is initial

When `f : A ⟶ B` is coCartesian for `π₀` and unramified on `π₀`, the zero derivation is strongly
initial under the triangle `A ⟶ B ⟶ B`: given a family on the boundary of a simplex, the homotopy
from the zero derivation gives arrows from the constant triangle at `B`, which extend as the
identity arrow of the zero module is initial over the source, and the homotopy extends after them.

## Main results

* `DerivedGeometry.Cotangent.isStronglyInitial_zeroVertex`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T : SSet.{u + 1}}

/-- The order of the factors of a family of triangles of arrows, seen from their product. -/
def arrowReorder (T : SSet.{u + 1}) : (Δ[2] : SSet.{u + 1}) ⊗ (Δ[1] ⊗ T) ⟶
    (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- The order of the factors of a family of arrows, seen from the triangles of arrows. -/
def rowReorder (T : SSet.{u + 1}) : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ T) ⟶
    (Δ[2] : SSet.{u + 1}) ⊗ (Δ[1] ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

theorem rowReorder_arrowReorder (T : SSet.{u + 1}) : rowReorder T ≫ arrowReorder T = 𝟙 _ :=
  rfl

/-- The family of arrows of a family of triangles of arrows. -/
def arrowsOfRows (L : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ T) ⟶ algebraPresheaves k) :
    T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
      ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) :=
  curry (curry (arrowReorder T ≫ L))

theorem arrowsOfRows_evalAt
    (L : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ T) ⟶ algebraPresheaves k) (i : Fin 2) :
    arrowsOfRows L ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) =
      curry (HomInitial.endMap i _ ≫ L) := by
  rw [InfinityCat.comp_evalAt, arrowsOfRows, uncurry_curry, ← curry_natural_left]
  rfl

theorem comp_arrowsOfRows {T' : SSet.{u + 1}} (i : T' ⟶ T)
    (L : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ T) ⟶ algebraPresheaves k) :
    i ≫ arrowsOfRows L =
      arrowsOfRows ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[2] : SSet.{u + 1}) ◁ i) ≫ L) := by
  rw [arrowsOfRows, ← curry_natural_left, ← curry_natural_left]
  rfl

theorem arrowsOfRows_injective : Function.Injective (arrowsOfRows (k := k) (T := T)) :=
  fun L L' h => by
    have h' := rowReorder T ≫= curry_injective (curry_injective h)
    rwa [← Category.assoc, ← Category.assoc, rowReorder_arrowReorder, Category.id_comp,
      Category.id_comp] at h'

theorem exists_arrowsOfRows (a : T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
    ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))) : ∃ L, arrowsOfRows L = a :=
  ⟨rowReorder T ≫ uncurry (uncurry a), by
    rw [arrowsOfRows, show arrowReorder T ≫ rowReorder T ≫ uncurry (uncurry a) =
      uncurry (uncurry a) from rfl, curry_uncurry, curry_uncurry]⟩

/-- The constant triangle at the target is the triangle of its zero module. -/
theorem squareZeroTriangle_zeroSection (B : (animatedAlgebras k) _⦋0⦌) :
    (SSet.const ((zeroSection k).app _ B) : T ⟶ animatedModules k) ≫ squareZeroTriangle k =
      curry (SSet.const ((animatedAlgebras.ι k).app _ B)) := by
  rw [← SSet.const_comp B, Category.assoc, zeroSection_squareZeroTriangle, ← Category.assoc,
    SSet.const_comp, ← curry_natural_left, whiskerLeft_snd, SSet.comp_const]

/-- The constant family of constant triangles. -/
theorem curry_const (b : (algebraPresheaves k) _⦋0⦌) :
    (curry (SSet.const b) : T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) =
      SSet.const (SSet.diagramVertex (SSet.const b)) := by
  refine uncurry_injective ?_
  rw [uncurry_curry, uncurry_const, SSet.homOfVertex_diagramVertex_eq, SSet.comp_const]

/-- A homotopy of diagrams from the zero derivation, given on the boundary with an extension of
its bottom row, extends. -/
theorem exists_prismExtension {n : ℕ} (D : (Δ[n + 1] : SSet.{u + 1}).Subcomplex)
    {e : (D : SSet.{u + 1}) ⟶ trianglesUnder f}
    (K : (Δ[1] : SSet.{u + 1}) ⊗ (prism ⊗ (D : SSet.{u + 1})) ⟶ algebraPresheaves k)
    (L : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ Δ[n + 1]) ⟶ algebraPresheaves k)
    (hK₀ : HomInitial.endMap 0 _ ≫ K = fst _ _ ≫ cornerMap ≫ mapHom f)
    (hK₁ : HomInitial.endMap 1 _ ≫ K = prismFamily e)
    (hKtop : (Δ[1] : SSet.{u + 1}) ◁ (row 0 ▷ (D : SSet.{u + 1})) ≫ K =
      snd _ _ ≫ fst _ _ ≫ topTriangle f)
    (hLK : (Δ[1] : SSet.{u + 1}) ◁ ((Δ[2] : SSet.{u + 1}) ◁ D.ι) ≫ L =
      (Δ[1] : SSet.{u + 1}) ◁ (row 1 ▷ (D : SSet.{u + 1})) ≫ K)
    (hL₀ : HomInitial.endMap 0 _ ≫ L = SSet.const ((animatedAlgebras.ι k).app _ (targetAlgebra f))) :
    ∃ H : prism ⊗ Δ[n + 1] ⟶ algebraPresheaves k,
      row 0 ▷ (Δ[n + 1] : SSet.{u + 1}) ≫ H = fst _ _ ≫ topTriangle f ∧
      row 1 ▷ (Δ[n + 1] : SSet.{u + 1}) ≫ H = HomInitial.endMap 1 _ ≫ L ∧
      prism ◁ D.ι ≫ H = prismFamily e := by
  have : SSet.Quasicategory (algebraPresheaves k) := inferInstance
  let Z : SSet.{u + 1} := (Δ[2] : SSet.{u + 1}) ⊗ Δ[n + 1]
  let S : Z.Subcomplex := (⊤ : (Δ[2] : SSet.{u + 1}).Subcomplex).prod D
  let φ : (S : SSet.{u + 1}) ⟶ (Δ[2] : SSet.{u + 1}) ⊗ (D : SSet.{u + 1}) :=
    { app := fun d => ↾fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
      naturality := fun _ _ _ => rfl }
  let R : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ (D : SSet.{u + 1})) ⟶
      prism ⊗ (D : SSet.{u + 1}) :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  let Y : SSet.{u + 1} := (ihom (Δ[1] : SSet.{u + 1})).obj (algebraPresheaves k)
  let g₀ : Z ⟶ Y := curry (snd _ _ ≫ fst _ _ ≫ topTriangle f)
  let g₁ : Z ⟶ Y := curry L
  obtain ⟨gl, hgl₀, hgl₁, hglS⟩ := HomInitial.exists_glue_ends S
    ((Δ[1] : SSet.{u + 1}) ◁ φ ≫ R ≫ curry K) g₀ g₁
    (by
      refine uncurry_injective ?_
      simp only [g₀, ← Category.assoc, uncurry_natural_left, uncurry_curry]
      rw [show (Δ[1] : SSet.{u + 1}) ◁ ((HomInitial.endMap 0 _ ≫ (Δ[1] : SSet.{u + 1}) ◁ φ) ≫ R) =
        (Δ[1] : SSet.{u + 1}) ◁ φ ≫ (Δ[1] : SSet.{u + 1}) ◁ (row 0 ▷ (D : SSet.{u + 1})) from rfl,
        Category.assoc, hKtop]
      rfl)
    (by
      refine uncurry_injective ?_
      simp only [g₁, ← Category.assoc, uncurry_natural_left, uncurry_curry]
      rw [show (Δ[1] : SSet.{u + 1}) ◁ ((HomInitial.endMap 1 _ ≫ (Δ[1] : SSet.{u + 1}) ◁ φ) ≫ R) =
        (Δ[1] : SSet.{u + 1}) ◁ φ ≫ (Δ[1] : SSet.{u + 1}) ◁ (row 1 ▷ (D : SSet.{u + 1})) from rfl,
        Category.assoc, ← hLK]
      rfl)
  have he₀ : cylinderEnd S 0 ≫ gl = g₀ := by
    ext d x
    exact hgl₀ d _ rfl
  have he₁ : cylinderEnd S 1 ≫ gl = g₁ := by
    ext d x
    exact hgl₁ d _ rfl
  have heS : cylinderSide S ≫ gl = (Δ[1] : SSet.{u + 1}) ◁ φ ≫ R ≫ curry K := by
    ext d ⟨t, x⟩
    exact hglS d ((cylinderSide S).app d (t, x)) x.2
  let g : (Δ[1] : SSet.{u + 1}) ⊗ (cylinderSub S : SSet.{u + 1}) ⟶ algebraPresheaves k := uncurry gl
  have hg₀ : (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd S 0 ≫ g = snd _ _ ≫ fst _ _ ≫ topTriangle f := by
    rw [← uncurry_natural_left, he₀, uncurry_curry]
  have hg₁ : (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd S 1 ≫ g = L := by
    rw [← uncurry_natural_left, he₁, uncurry_curry]
  have hgS : (Δ[1] : SSet.{u + 1}) ◁ cylinderSide S ≫ g =
      (Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ φ ≫ R) ≫ K := by
    rw [← uncurry_natural_left, heS, ← Category.assoc, uncurry_natural_left, uncurry_curry]
  let R' : (Δ[1] : SSet.{u + 1}) ⊗ Z ⟶ prism :=
    lift (snd _ _ ≫ fst _ _) (fst _ _)
  have hgw : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g =
      (cylinderSub S).ι ≫ R' ≫ cornerMap ≫ mapHom f := by
    refine cylinderSub_hom_ext S ?_ ?_ ?_
    · refine (congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ ·) hg₀).trans ?_
      rw [topTriangle, ← row_zero_cornerMap]
      rfl
    · refine (congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ ·) hg₁).trans
        (hL₀.trans ?_)
      rw [← const_one_mapHom, show cylinderEnd S 1 ≫ (cylinderSub S).ι ≫ R' ≫ cornerMap ≫ mapHom f =
        (fst _ _ ≫ row 1) ≫ cornerMap ≫ mapHom f from rfl, Category.assoc,
        reassoc_of% row_one_cornerMap, ← Category.assoc, SSet.comp_const]
    · refine (congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hgS).trans
        ((congrArg (((Δ[1] : SSet.{u + 1}) ◁ φ ≫ R) ≫ ·) hK₀).trans ?_)
      rfl
  obtain ⟨l, hl, -⟩ := HomInitial.exists_extension_zero (cylinderSub S) (mem_cylinderSub_zero S) g
    (R' ≫ cornerMap ≫ mapHom f) hgw fun m c _ hc => by
    obtain ⟨r, z⟩ := c
    have hr : r ∉ (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex).obj (op ⦋m + 1⦌) := fun h =>
      hc ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    have hr₀ : SSet.stdSimplex.asOrderHom r 0 = 0 := by
      have hr' : Function.Surjective (SSet.stdSimplex.asOrderHom r) := by
        by_contra h
        exact hr h
      obtain ⟨i, hi⟩ := hr' 0
      exact le_antisymm (((SSet.stdSimplex.asOrderHom r).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _)
    let z₀ : Z _⦋0⦌ := Z.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op z
    have hvert : (⟨((Δ[1] : SSet.{u + 1}) ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (r, z),
        mem_cylinderSub_zero S _⟩ : (cylinderSub S : SSet.{u + 1}) _⦋0⦌) =
          (cylinderEnd S 0).app _ z₀ :=
      Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => hr₀) rfl)
    refine ⟨(fst _ _ ≫ topTriangle f).app _ z₀, ?_⟩
    rw [hvert, ← SSet.const_comp, ← Category.id_comp (𝟙 (Δ[1] : SSet.{u + 1})),
      ← lift_whiskerLeft_assoc, hg₀, lift_snd_assoc, SSet.const_comp, SSet.yonedaEquiv_const_one]
  let P : prism ⊗ (Δ[n + 1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Z :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))
  refine ⟨P ≫ HomInitial.endMap 1 _ ≫ l, ?_, ?_, ?_⟩
  · rw [show row 0 ▷ (Δ[n + 1] : SSet.{u + 1}) ≫ P ≫ HomInitial.endMap 1 _ ≫ l =
      HomInitial.endMap 1 Z ≫ (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd S 0 ≫
        (Δ[1] : SSet.{u + 1}) ◁ (cylinderSub S).ι ≫ l from rfl, hl, hg₀]
    rfl
  · rw [show row 1 ▷ (Δ[n + 1] : SSet.{u + 1}) ≫ P ≫ HomInitial.endMap 1 _ ≫ l =
      HomInitial.endMap 1 Z ≫ (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd S 1 ≫
        (Δ[1] : SSet.{u + 1}) ◁ (cylinderSub S).ι ≫ l from rfl, hl, hg₁]
  · let ψ : (Δ[2] : SSet.{u + 1}) ⊗ (D : SSet.{u + 1}) ⟶ (S : SSet.{u + 1}) :=
      { app := fun d => ↾fun x => ⟨(x.1, x.2.1), ⟨trivial, x.2.2⟩⟩
        naturality := fun _ _ _ => rfl }
    rw [show prism ◁ D.ι ≫ P ≫ HomInitial.endMap 1 _ ≫ l =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ ψ) ≫
        HomInitial.endMap 1 _ ≫ (Δ[1] : SSet.{u + 1}) ◁ cylinderSide S ≫
          (Δ[1] : SSet.{u + 1}) ◁ (cylinderSub S).ι ≫ l from rfl, hl, hgS, ← hK₁]
    rfl

/-- **The zero derivation is initial.** -/
theorem isStronglyInitial_zeroVertex
    (hcc : IsCoCartesianEdge (animatedAlgebras.piZero k)
      (SSet.yonedaEquiv (SSet.homOfVertex f)))
    (hu : (animatedAlgebras.piZeroMap
      (SSet.yonedaEquiv (SSet.homOfVertex f))).FormallyUnramified) :
    IsStronglyInitial (SSet.yonedaEquiv (zeroVertex f)) := by
  intro n σ hσ
  let D : (Δ[n + 1] : SSet.{u + 1}).Subcomplex := ∂Δ[n + 1]
  let b := (animatedAlgebras.ι k).app _ (targetAlgebra f)
  let v₀ : (Δ[0] : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) := SSet.const (boundaryVertex n 0)
  have hv₀ : v₀ ≫ σ = zeroVertex f := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, ← hσ]
    congr 1
  obtain ⟨K, hK₀, hK₁, hKtop, hKside⟩ := exists_zeroHomotopy hcc hu σ v₀ hv₀
  let L := (Δ[1] : SSet.{u + 1}) ◁ (row 1 ▷ (D : SSet.{u + 1})) ≫ K
  have hL : ∀ i, HomInitial.endMap i _ ≫ L =
      row 1 ▷ (D : SSet.{u + 1}) ≫ HomInitial.endMap i _ ≫ K := fun i => rfl
  have hL₀ : HomInitial.endMap 0 _ ≫ L = SSet.const b := by
    rw [hL, hK₀, whiskerRight_fst_assoc, reassoc_of% row_one_cornerMap, const_one_mapHom,
      SSet.comp_const]
  let a := arrowsOfRows L
  have ha₁ : pairOf σ ≫ squareZeroTriangle k =
      a ≫ arrowTarget ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) := by
    refine Eq.trans ?_ (arrowsOfRows_evalAt L 1).symm
    rw [hL, hK₁, row_one_prismFamily, curry_uncurry]
  let σ' : (D : SSet.{u + 1}) ⟶ triangleArrows k := pullback.lift (pairOf σ) a ha₁
  let τ : (Δ[n + 1] : SSet.{u + 1}) ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
    SSet.const (SSet.diagramVertex (SSet.const b))
  have hσ'τ : σ' ≫ arrowsBase k = D.ι ≫ τ := by
    rw [SSet.comp_const, pullback.lift_snd_assoc]
    refine (arrowsOfRows_evalAt L 0).trans ?_
    rw [hL₀, curry_const]
  let m₀ : (animatedModules k) _⦋0⦌ := (zeroSection k).app _ (targetAlgebra f)
  have hσ' : σ'.app _ (boundaryVertex n 0) = (identityArrows k).app _ m₀ := by
    have h : v₀ ≫ σ' = SSet.const m₀ ≫ identityArrows k := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, identityArrows_fst, Category.comp_id,
          ← Category.assoc, hv₀]
        exact pairOf_zeroVertex f
      · rw [Category.assoc, pullback.lift_snd, comp_arrowsOfRows, Category.assoc, identityArrows,
          pullback.lift_snd, ← Category.assoc (SSet.const m₀), squareZeroTriangle_zeroSection,
          constantArrows,
          ← curry_natural_left, whiskerLeft_snd, arrowsOfRows,
          show (Δ[1] : SSet.{u + 1}) ◁ ((Δ[2] : SSet.{u + 1}) ◁ v₀) ≫ L =
            (Δ[1] : SSet.{u + 1}) ◁ (row 1 ▷ (Δ[0] : SSet.{u + 1}) ≫ prism ◁ v₀) ≫ K from rfl,
          hKside, SSet.comp_const]
        rfl
    rw [SSet.const_comp, SSet.const_comp] at h
    exact ((const_app_vertex _ _).symm.trans (congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⟶ _ =>
      φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) h)).trans (const_app_vertex _ _)
  obtain ⟨l, hl, hlτ⟩ := isInitialOver_identityArrows (targetAlgebra f) n σ' τ hσ'τ hσ'
  let M : (Δ[n + 1] : SSet.{u + 1}) ⟶ animatedModules k := l ≫ pullback.fst _ _
  obtain ⟨L', hL'⟩ := exists_arrowsOfRows (l ≫ pullback.snd _ _)
  have hM : D.ι ≫ M = pairOf σ := by rw [reassoc_of% hl, pullback.lift_fst]
  have hL'D : (Δ[1] : SSet.{u + 1}) ◁ ((Δ[2] : SSet.{u + 1}) ◁ D.ι) ≫ L' = L := by
    refine arrowsOfRows_injective ?_
    rw [← comp_arrowsOfRows, hL', reassoc_of% hl, pullback.lift_snd]
  have hL'₁ : HomInitial.endMap 1 _ ≫ L' = uncurry (M ≫ squareZeroTriangle k) := by
    refine curry_injective ?_
    rw [curry_uncurry, ← arrowsOfRows_evalAt, hL', Category.assoc, Category.assoc,
      pullback.condition]
    rfl
  have hL'₀ : HomInitial.endMap 0 _ ≫ L' = SSet.const b := by
    refine curry_injective ?_
    rw [← arrowsOfRows_evalAt, hL', Category.assoc, curry_const]
    exact hlτ
  obtain ⟨H', h₀', h₁', hD'⟩ := exists_prismExtension D K L' hK₀ hK₁ hKtop hL'D hL'₀
  have h₁'' : row 1 ▷ (Δ[n + 1] : SSet.{u + 1}) ≫ H' = uncurry (M ≫ squareZeroTriangle k) :=
    h₁'.trans hL'₁
  refine ⟨ofPrism M H' h₀' h₁'', trianglesUnder_ext ?_ ?_⟩
  · rw [pairOf, Category.assoc]
    exact (congrArg (D.ι ≫ ·) (pairOf_ofPrism M H' h₀' h₁'')).trans hM
  · rw [prismFamily_comp, prismFamily_ofPrism]
    exact hD'

end DerivedGeometry.Cotangent
