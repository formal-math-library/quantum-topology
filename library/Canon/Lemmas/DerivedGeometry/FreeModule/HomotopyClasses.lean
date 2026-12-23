import Canon.Lemmas.DerivedGeometry.FreeModuleMaps

/-!
# Maps out of free modules, up to homotopy

The free module of rank `m` over an animated algebra `B` is the restriction of `B` along the functor
that adjoins coordinates.  That functor is left adjoint to the one that takes an algebra to its pair
with a free module of rank `m`, so a map from the free module to an animated module `M` is a map
from `B` to the values of `M` at these pairs.  They are the products of the values at the algebras
and the space of `m`-tuples of `M`.  So up to homotopy maps are pairs of a map of algebras and a
tuple, the value of the map at the standard basis.

## Main definitions and results

* `DerivedGeometry.PolynomialModuleCat.basisCounit`: the standard basis.
* `DerivedGeometry.exists_edge_of_free`: every map of algebras and every tuple come from a map.
* `DerivedGeometry.homotopyHom_eq_of_free`: maps with the same pair are homotopic.
-/

universe u

open CategoryTheory MvPolynomial MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- Whether classes of edges compose does not depend on the names of their ends. -/
theorem homotopyHom_comp_congr {X : SSet.{u}} {x y z x' y' z' : X _⦋0⦌} {a : SSet.Edge x y}
    {b : SSet.Edge y z} {c : SSet.Edge x z} {a' : SSet.Edge x' y'} {b' : SSet.Edge y' z'}
    {c' : SSet.Edge x' z'} (h : homotopyHom a ≫ homotopyHom b = homotopyHom c)
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hc : c.edge = c'.edge) :
    homotopyHom a' ≫ homotopyHom b' = homotopyHom c' := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (X.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (X.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : z = z' := b.tgt_eq.symm.trans ((congrArg (X.δ 0) hb).trans b'.tgt_eq)
  obtain rfl : a = a' := SSet.Edge.ext ha
  obtain rfl : b = b' := SSet.Edge.ext hb
  obtain rfl : c = c' := SSet.Edge.ext hc
  exact h

/-- Whether classes of edges agree does not depend on the names of their ends. -/
theorem homotopyHom_eq_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {a b : SSet.Edge x y}
    {a' b' : SSet.Edge x' y'} (h : homotopyHom a = homotopyHom b) (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) : homotopyHom a' = homotopyHom b' := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (X.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (X.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : a = a' := SSet.Edge.ext ha
  obtain rfl : b = b' := SSet.Edge.ext hb
  exact h

end InfinityCat

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

open MapEdge (cls component mapVertex precompHom)

variable {C D : Type} [Category.{u} C] [Category.{u} D]

/-- Maps to a constant diagram with equal components at an object that maps to all others are
equal. -/
theorem cls_eq_of_component_const {z : C} (ι : (Functor.const C).obj z ⟶ 𝟭 C)
    {B : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {M : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}} {d : D}
    {a a' : opIndex C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}} {a₀ : ι₀ ≫ a = B}
    {a₁ : ι₁ ≫ a = opIndexMap ((Functor.const C).obj d) ≫ M} {a'₀ : ι₀ ≫ a' = B}
    {a'₁ : ι₁ ≫ a' = opIndexMap ((Functor.const C).obj d) ≫ M}
    (h : homotopyHom (component a a₀ a₁ (opVertex z)) =
      homotopyHom (component a' a'₀ a'₁ (opVertex z))) :
    cls a a₀ a₁ = cls a' a'₀ a'₁ := by
  let Q := opIndexMap ((Functor.const C).obj d) ≫ M
  have hfix : restrictionClass Q ι = 𝟙 _ := by
    rw [restrictionClass_whiskerRight]
    exact (congrArg (restrictionClass M) (NatTrans.ext (funext fun _ => rfl) :
      Functor.whiskerRight ι ((Functor.const C).obj d) = 𝟙 _)).trans (restrictionClass_id M _)
  have hred : ∀ θ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
      (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u}))
      (mapVertex B) ⟶ Truncated.HomotopyCategory.mk (mapVertex Q),
      θ = restrictionClass B ι ≫ precompHom (opIndexMap ((Functor.const C).obj z)) θ := fun θ => by
    rw [restrictionClass_natural θ ι, hfix, precompHom_opIndexMap_id]
    exact (Category.comp_id _).symm
  refine ((hred _).trans (congrArg (_ ≫ ·) ?_)).trans (hred _).symm
  have hz : opIndexMap ((Functor.const C).obj z) = SSet.const (opVertex z) :=
    (nerveMap_const (J := AsSmall.{u + 1} Cᵒᵖ) (AsSmall.up.obj (op z))).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  rw [hz]
  exact MapEdge.precompHom_const_congr _ a a' a₀ a₁ a'₀ a'₁ h

/-- A functor to spaces maps to the constant functor at a value with any given component at an
object that maps to all others. -/
theorem exists_component_const_eq {z : C} (ι : (Functor.const C).obj z ⟶ 𝟭 C)
    (hι : ι.app z = 𝟙 z) (B : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})
    (M : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}) (d : D)
    (v : SSet.Edge (B.app _ (opVertex z))
      ((opIndexMap ((Functor.const C).obj d) ≫ M).app _ (opVertex z))) :
    ∃ (ω : opIndex C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) (ω₀ : ι₀ ≫ ω = B)
      (ω₁ : ι₁ ≫ ω = opIndexMap ((Functor.const C).obj d) ≫ M),
      homotopyHom (component ω ω₀ ω₁ (opVertex z)) = homotopyHom v := by
  have r₀ : ι₀ ≫ nerveHomotopy (indexTransformation ι) ≫ B = B :=
    ι₀_nerveHomotopy_comp B (indexTransformation ι)
  have r₁ : ι₁ ≫ nerveHomotopy (indexTransformation ι) ≫ B =
      SSet.const (B.app _ (opVertex z)) :=
    (ι₁_nerveHomotopy_comp B (indexTransformation ι)).trans (opIndexMap_const_comp z B)
  have hM : SSet.const ((opIndexMap ((Functor.const C).obj d) ≫ M).app _ (opVertex z)) =
      opIndexMap ((Functor.const C).obj d) ≫ M := by
    rw [opIndexMap_const_comp, SSet.const_app_vertex]
  obtain ⟨ω, ω₀, ω₁, hω⟩ := MapEdge.exists_cls_eq (cls _ r₀ r₁ ≫
    cls (constantTransformation (opIndex C) v) (ι₀_constantTransformation _ v)
      ((ι₁_constantTransformation _ v).trans hM))
  refine ⟨ω, ω₀, ω₁, ?_⟩
  have hid : (SSet.Edge.id (opVertex z : (opIndex C) _⦋0⦌)).edge = opEdge (𝟙 z) :=
    nerve.σ₀_mk₀_eq ((AsSmall.up (C := Cᵒᵖ)).obj (op z))
  have h := homotopyHom_comp_congr (a' := SSet.Edge.id (B.app _ (opVertex z))) (b' := v)
    (c' := component ω ω₀ ω₁ (opVertex z))
    (MapEdge.homotopyHom_component_of_cls_comp hω.symm (opVertex z))
    ((component_indexTransformation ι B r₀ r₁ z).trans
      ((congrArg (fun g => B.app _ (opEdge g)) hι).trans ((congrArg (B.app _) hid.symm).trans
        (congrArg SSet.Edge.edge (SSet.Edge.map_id (opVertex z : (opIndex C) _⦋0⦌) B)))))
    ((congrArg SSet.yonedaEquiv ((lift_snd_assoc _ _ _).trans (Category.id_comp _))).trans
      (SSet.yonedaEquiv.apply_symm_apply v.edge)) rfl
  exact h.symm.trans ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.id_comp _))

/-- The transpose of a transformation into the right adjoint of `c`. -/
theorem whiskerLeft_unit_comp_transpose {j : C ⥤ D} {c : D ⥤ C} (η : 𝟭 D ⟶ c ⋙ j) (ε : j ⋙ c ⟶ 𝟭 C)
    (triangle : Functor.whiskerLeft j η ≫ Functor.whiskerRight ε j = 𝟙 j) {r : C ⥤ D} (α : r ⟶ j) :
    Functor.whiskerLeft r η ≫ Functor.whiskerRight (Functor.whiskerRight α c ≫ ε) j = α := by
  refine Eq.trans ?_ ((congrArg (α ≫ ·) triangle).trans (Category.comp_id α))
  ext X
  have h := η.naturality (α.app X)
  simp only [Functor.id_map, Functor.comp_map] at h
  simp [reassoc_of% h]

/-- If `c` is left adjoint to `j`, a map out of a restriction along `c` is a map into a restriction
along `j`; its restrictions along functors that map to `j` are composites of the latter. -/
theorem restrictionClass_comp_precompHom_transpose {j : C ⥤ D} {c : D ⥤ C} (η : 𝟭 D ⟶ c ⋙ j)
    (ε : j ⋙ c ⟶ 𝟭 C) (triangle : Functor.whiskerLeft j η ≫ Functor.whiskerRight ε j = 𝟙 j)
    {r : C ⥤ D} (α : r ⟶ j) {B : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {M : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (ψ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex C) SSet.infinityCategoryOfSpaces.{u})) (mapVertex B) ⟶
          Truncated.HomotopyCategory.mk (mapVertex (opIndexMap j ≫ M))) :
    restrictionClass (F := r ⋙ c) (G := 𝟭 C) B (Functor.whiskerRight α c ≫ ε) ≫
        precompHom (f := opIndexMap c ≫ B) (g := M) (opIndexMap r)
          (precompHom (opIndexMap c) ψ ≫ restrictionClass (F := 𝟭 D) (G := c ⋙ j) M η) =
      ψ ≫ restrictionClass (F := r) (G := j) M α := by
  let ρ : r ⋙ c ⟶ 𝟭 C := Functor.whiskerRight α c ≫ ε
  have h₁ := (MapEdge.precompHom_comp (opIndexMap r) (precompHom (opIndexMap c) ψ)
    (restrictionClass (F := 𝟭 D) (G := c ⋙ j) M η)).trans
      (congrArg₂ (· ≫ ·) (MapEdge.precompHom_precompHom (opIndexMap r) (opIndexMap c) ψ)
        (precompHom_restrictionClass M r η))
  have h₂ := (restrictionClass_natural ψ ρ).trans
    (congrArg₂ (· ≫ ·) (precompHom_opIndexMap_id ψ) (restrictionClass_whiskerRight M ρ j))
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) ?_))))
  exact (restrictionClass_comp M _ _).symm.trans (congrArg (restrictionClass M)
    (whiskerLeft_unit_comp_transpose η ε triangle α))

variable {k : Type u} [CommRing k]

namespace PolynomialModuleCat

variable (k) (m : ℕ)

/-- The second triangle identity of the coordinates. -/
theorem coordinate_triangle_withRank :
    Functor.whiskerLeft (withRank k m) (coordinateUnit k m) ≫
        Functor.whiskerRight (coordinateCounit k m) (withRank k m) = 𝟙 (withRank k m) := by
  refine NatTrans.ext (funext fun R => hom_ext (AlgHom.ext fun p => ?_) (Matrix.ext fun i l => ?_))
  · exact counitHom_rename R p
  · change ((Matrix.of fun i l => coordinate i l : Matrix (Fin m) (Fin m)
        (coordinateAlgebra m ((withRank k m).obj R)).Ring).map (counitHom k m R) *
          (1 : Matrix (Fin m) (Fin m) R.Ring)) i l = (1 : Matrix (Fin m) (Fin m) R.Ring) i l
    rw [Matrix.mul_one, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    exact counitHom_coordinate R i l

/-- The algebra with the coordinates of no basis vector is the algebra. -/
def zeroCounit : zeroModule k ⋙ coordinates k m ⟶ 𝟭 (PolynomialAlgebraCat k) :=
  Functor.whiskerRight (zeroInclusion k m) (coordinates k m) ≫ coordinateCounit k m

/-- With no basis vector there are no further variables. -/
theorem zeroCounit_eq :
    zeroCounit k m = eqToHom (animatedModules.zeroModule_comp_coordinates m) := by
  refine NatTrans.ext (funext fun R => ?_)
  rw [eqToHom_app]
  refine Eq.trans ?_ (animatedModules.eqToHom_eq_rename (congrArg (fun F => F.obj R)
    (animatedModules.zeroModule_comp_coordinates (k := k) m))).symm
  refine coordinateHom_ext (P := (zeroModule k).obj R) (f := (counitHom k m R).comp
    (coordinateHom (m := m) ((zeroInclusion k m).app R))) (fun x => ?_) fun i => i.elim0
  rw [AlgHom.comp_apply, coordinateHom_rename, counitHom_rename]
  have h : ∀ {a b c : ℕ} (g : Fin b → Fin c) (f : Fin a → Fin b) (y : Fin a),
      rename g (rename f (X y : MvPolynomial (Fin a) k)) = X (g (f y)) := fun g f y => by
    rw [rename_X, rename_X]
  exact (h (Fin.cast _) (Fin.castAdd _) x).symm

/-- With no basis vector the counit is an isomorphism. -/
instance : IsIso (zeroCounit k m) := by
  rw [zeroCounit_eq]
  infer_instance

/-- The coordinates of the standard basis. -/
def basisCounit : (Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m) ⋙ coordinates k m ⟶
    𝟭 (PolynomialAlgebraCat k) :=
  Functor.whiskerRight (basisInclusion k m) (coordinates k m) ≫ coordinateCounit k m

end PolynomialModuleCat

open PolynomialModuleCat

/-- **Maps out of a restriction along the coordinates**, up to homotopy: they are the pairs of a
map of algebras and a map to the constant functor at the tuples. -/
theorem bijective_precompHom_zeroModule_basisPair (m : ℕ)
    (B : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u})
    {M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hM : IsProductPreservingModule k M) :
    Function.Bijective fun φ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sHom (opIndex (PolynomialModuleCat k)) SSet.infinityCategoryOfSpaces.{u}))
          (mapVertex (opIndexMap (coordinates k m) ≫ B)) ⟶
        Truncated.HomotopyCategory.mk (mapVertex M) =>
      (restrictionClass B (zeroCounit k m) ≫
          precompHom (f := opIndexMap (coordinates k m) ≫ B) (g := M) (opIndexMap (zeroModule k)) φ,
        restrictionClass B (basisCounit k m) ≫
          precompHom (f := opIndexMap (coordinates k m) ≫ B) (g := M)
            (opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m))) φ) := by
  have key := fun ψ {r} (α : r ⟶ withRank k m) =>
    restrictionClass_comp_precompHom_transpose (coordinateUnit k m) (coordinateCounit k m)
      (coordinate_triangle_withRank k m) α (B := B) (M := M) ψ
  have hbij := animatedModules.bijective_components_withRank M hM
    (ι₀_nerveHomotopy_comp M (indexTransformation (zeroInclusion k m)))
    (ι₁_nerveHomotopy_comp M (indexTransformation (zeroInclusion k m)))
    (ι₀_nerveHomotopy_comp M (indexTransformation (basisInclusion k m)))
    (ι₁_nerveHomotopy_comp M (indexTransformation (basisInclusion k m)))
  refine ⟨fun φ φ' h => ?_, fun ⟨g, θ⟩ => ?_⟩
  · obtain ⟨ψ, rfl⟩ := exists_eq_precompHom_comp_unit (coordinateUnit k m) (coordinateCounit k m)
      (coordinate_triangle k m) φ
    obtain ⟨ψ', rfl⟩ := exists_eq_precompHom_comp_unit (coordinateUnit k m) (coordinateCounit k m)
      (coordinate_triangle k m) φ'
    obtain rfl : ψ = ψ' := by
      refine SpacesProduct.cls_jointly_injective _ _ _ _ _ _ hbij ?_ ?_
      · exact (key ψ (zeroInclusion k m)).symm.trans
          ((congrArg Prod.fst h).trans (key ψ' (zeroInclusion k m)))
      · exact (key ψ (basisInclusion k m)).symm.trans
          ((congrArg Prod.snd h).trans (key ψ' (basisInclusion k m)))
    rfl
  · obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq (f := B) (g := opIndexMap (zeroModule k) ≫ M) g
    obtain ⟨b, b₀, b₁, hb⟩ := MapEdge.exists_cls_eq (f := B)
      (g := opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)) ≫ M) θ
    obtain ⟨σ, σ₀, σ₁, hσ, hσ'⟩ := exists_cls_comp_eq_pair _ _ _ _ a₀ a₁ b₀ b₁ hbij
    refine ⟨precompHom (f := B) (g := opIndexMap (withRank k m) ≫ M) (opIndexMap (coordinates k m))
      (cls σ σ₀ σ₁) ≫ restrictionClass (F := 𝟭 _) (G := coordinates k m ⋙ withRank k m) M
        (coordinateUnit k m), Prod.ext ?_ ?_⟩
    · exact (key _ (zeroInclusion k m)).trans (hσ.trans ha)
    · exact (key _ (basisInclusion k m)).trans (hσ'.trans hb)

open SSet.Truncated (mapHomotopyCategory)

/-- The value at the tuples of a map out of a free module is its value at the standard basis. -/
theorem homotopyHom_component_basis_iff (m : ℕ)
    {B : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    {e₀ : SSet.Edge x (B.app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))}
    {β : SSet.Edge (B.app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _
        (mapVertex (opIndexMap (coordinates k m) ≫ B)))}
    (hβ : β.edge = B.app _ (opEdge ((basisCounit k m).app ⟨0⟩)))
    {e : SSet.Edge x ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
      (opVertex (basisPair k m))).app _ (mapVertex (opIndexMap (coordinates k m) ≫ B)))}
    (he : homotopyHom e₀ ≫ homotopyHom β = homotopyHom e)
    {a : opIndex (PolynomialModuleCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {a₀ : ι₀ ≫ a = opIndexMap (coordinates k m) ≫ B} {a₁ : ι₁ ≫ a = M}
    {θ : opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {θ₀ : ι₀ ≫ θ = B}
    {θ₁ : ι₁ ≫ θ =
      opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)) ≫ M}
    (hθ : restrictionClass B (basisCounit k m) ≫
        precompHom (f := opIndexMap (coordinates k m) ≫ B) (g := M)
          (opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)))
            (cls a a₀ a₁) = cls θ θ₀ θ₁)
    {w : SSet.Edge x ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
      (opVertex (basisPair k m))).app _ (mapVertex M))}
    {w' : SSet.Edge x ((opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj
      (basisPair k m)) ≫ M).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))}
    (hw : w.edge = w'.edge) :
    homotopyHom e ≫ homotopyHom ((MapEdge.mapEdge a a₀ a₁).map
        (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m)))) =
      homotopyHom w ↔
    homotopyHom e₀ ≫ homotopyHom (component θ θ₀ θ₁ (opVertex (⟨0⟩ : PolynomialAlgebraCat k))) =
      homotopyHom w' := by
  let o : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ := opVertex (⟨0⟩ : PolynomialAlgebraCat k)
  let E := (Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)
  let ev := SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))
  have hx : ev.app _ (mapVertex M) = (opIndexMap E ≫ M).app _ o :=
    w.tgt_eq.symm.trans ((congrArg _ hw).trans w'.tgt_eq)
  let y : SSet.Edge (ev.app _ (mapVertex (opIndexMap (coordinates k m) ≫ B)))
    ((opIndexMap E ≫ M).app _ o) := ((MapEdge.mapEdge a a₀ a₁).map ev).ofEq rfl hx
  have hy : homotopyHom β ≫ homotopyHom y = homotopyHom (component θ θ₀ θ₁ o) := by
    refine homotopyHom_comp_congr (MapEdge.homotopyHom_component_of_cls_comp
      ((congrArg (restrictionClass B (basisCounit k m) ≫ ·)
        (MapEdge.precompHom_cls (opIndexMap E) a a₀ a₁).symm).trans hθ) o) ?_ ?_ rfl
    · exact (component_indexTransformation (basisCounit k m) B _ _
        (⟨0⟩ : PolynomialAlgebraCat k)).trans hβ.symm
    · refine (MapEdge.component_precomp_edge a a₀ a₁ (opIndexMap E) _ _ o).trans ?_
      refine (congrArg (fun v => (component a a₀ a₁ v).edge) (opIndexMap_opVertex E _)).trans ?_
      exact (evalAt_app_mapEdge a a₀ a₁ (opVertex (basisPair k m))).symm
  have key : homotopyHom e ≫ homotopyHom y = homotopyHom e₀ ≫ homotopyHom (component θ θ₀ θ₁ o) :=
    (congrArg (· ≫ _) he.symm).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hy))
  exact ⟨fun h => key.symm.trans (homotopyHom_comp_congr h rfl rfl hw),
    fun h => homotopyHom_comp_congr (key.trans h) rfl rfl hw.symm⟩

/-- The value at the tuples, as the value of the restriction to a constant functor. -/
theorem evalAt_app_mapVertex_basisPair (m : ℕ)
    (M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _ (mapVertex M) =
      (opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)) ≫ M).app _
        (opVertex (⟨0⟩ : PolynomialAlgebraCat k)) := by
  rw [mapVertex_eq_of_homOfVertex_eq (homOfVertex_diagramVertex_eq M), evalAt_app_diagramVertex]
  exact congrArg (M.app _) (opIndexMap_opVertex ((Functor.const (PolynomialAlgebraCat k)).obj
    (basisPair k m)) (⟨0⟩ : PolynomialAlgebraCat k)).symm

/-- Restriction along a map takes the vertex of a map to that of the restricted map. -/
theorem pre_app_mapVertex {K L Y : SSet.{u}} (p : L ⟶ K) (f : K ⟶ Y) :
    ((MonoidalClosed.pre p).app Y).app _ (mapVertex f) = mapVertex (p ≫ f) :=
  (TwoCells.pre_app_funSimplex p _).trans
    (congrArg TwoCells.funSimplex (whiskerRight_fst_assoc p Δ[0] f))

section maps

variable {m : ℕ} {B : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
  {M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
  {v y : (sHom (opIndex (PolynomialModuleCat k)) SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
  (hv : mapVertex (opIndexMap (coordinates k m) ≫ B) = v) (hy : mapVertex M = y)
  (hM : IsProductPreservingModule k M) {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
  {e₀ : SSet.Edge x (B.app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))}
  {β : SSet.Edge (B.app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
    ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _ v)}
  (hβ : β.edge = B.app _ (opEdge ((basisCounit k m).app ⟨0⟩)))
  {e : SSet.Edge x
    ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _ v)}
  (he : homotopyHom e₀ ≫ homotopyHom β = homotopyHom e)

include hv hy hM hβ he in
/-- Maps out of a free module with equal maps of algebras and equal values at the standard basis
are homotopic. -/
theorem homotopyHom_eq_of_free [IsIso (homotopyHom e₀)] {φ φ' : SSet.Edge v y}
    (h₁ : homotopyHom (φ.map ((MonoidalClosed.pre (opIndexMap (zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u})) =
      homotopyHom (φ'.map ((MonoidalClosed.pre (opIndexMap (zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u})))
    (h₂ : homotopyHom e ≫ homotopyHom (φ.map
        (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m)))) =
      homotopyHom e ≫ homotopyHom (φ'.map
        (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))))) :
    homotopyHom φ = homotopyHom φ' := by
  subst hv hy
  have hmap : ∀ {Y : SSet.{u + 1}} (F : sHom (opIndex (PolynomialModuleCat k))
      SSet.infinityCategoryOfSpaces.{u} ⟶ Y) {ψ ψ' : SSet.Edge
        (mapVertex (opIndexMap (coordinates k m) ≫ B)) (mapVertex M)},
      homotopyHom ψ = homotopyHom ψ' → homotopyHom (ψ.map F) = homotopyHom (ψ'.map F) :=
    fun F _ _ h => congrArg (mapHomotopyCategory ((truncation 2).map F)).map h
  obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq (homotopyHom φ)
  obtain ⟨a', a'₀, a'₁, ha'⟩ := MapEdge.exists_cls_eq (homotopyHom φ')
  have k₁ : precompHom (opIndexMap (zeroModule k)) (cls a a₀ a₁) =
      precompHom (opIndexMap (zeroModule k)) (cls a' a'₀ a'₁) := by
    rw [MapEdge.precompHom_cls, MapEdge.precompHom_cls]
    exact homotopyHom_eq_congr ((hmap _ ha).trans (h₁.trans (hmap _ ha').symm))
      (TwoCells.pre_app_funSimplex _ a) (TwoCells.pre_app_funSimplex _ a')
  refine ha.symm.trans (Eq.trans ((bijective_precompHom_zeroModule_basisPair m B hM).1
    (Prod.ext (congrArg (_ ≫ ·) k₁) ?_)) ha')
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := MapEdge.exists_cls_eq (restrictionClass B (basisCounit k m) ≫
    precompHom (f := opIndexMap (coordinates k m) ≫ B) (g := M)
      (opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m))) (cls a a₀ a₁))
  obtain ⟨θ', θ'₀, θ'₁, hθ'⟩ := MapEdge.exists_cls_eq (restrictionClass B (basisCounit k m) ≫
    precompHom (f := opIndexMap (coordinates k m) ≫ B) (g := M)
      (opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m))) (cls a' a'₀ a'₁))
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (homotopyHom e ≫
    homotopyHom ((MapEdge.mapEdge a a₀ a₁).map
      (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m)))))
  let w' := w.ofEq rfl (evalAt_app_mapVertex_basisPair m M)
  refine hθ.symm.trans (Eq.trans (cls_eq_of_component_const (initialMap k) ?_) hθ')
  refine (cancel_epi (homotopyHom e₀)).1 (Eq.trans
    ((homotopyHom_component_basis_iff m hβ he hθ.symm (w := w) (w' := w') rfl).1 hw.symm)
    ((homotopyHom_component_basis_iff m hβ he hθ'.symm (w := w) (w' := w') rfl).1 ?_).symm)
  exact (congrArg (_ ≫ ·) (hmap _ ha')).trans (h₂.symm.trans
    ((congrArg (_ ≫ ·) (hmap _ ha)).symm.trans hw.symm))

include hv hy hM hβ he in
/-- Maps out of a free module are given by maps of algebras and the values at the standard
basis. -/
theorem exists_edge_of_free [IsIso (homotopyHom e₀)]
    (γ : SSet.Edge
      (((MonoidalClosed.pre (opIndexMap (zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u}).app _ v)
      (((MonoidalClosed.pre (opIndexMap (zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u}).app _ y))
    (w : SSet.Edge x ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
      (opVertex (basisPair k m))).app _ y)) :
    ∃ φ : SSet.Edge v y,
      homotopyHom (φ.map ((MonoidalClosed.pre (opIndexMap (zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u})) = homotopyHom γ ∧
      homotopyHom e ≫ homotopyHom (φ.map (SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
        (opVertex (basisPair k m)))) = homotopyHom w := by
  subst hv hy
  let w' := w.ofEq rfl (evalAt_app_mapVertex_basisPair m M)
  let γ' := γ.ofEq (pre_app_mapVertex _ _) (pre_app_mapVertex _ _)
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (inv (homotopyHom e₀) ≫ homotopyHom w')
  obtain ⟨ω, ω₀, ω₁, hω⟩ := exists_component_const_eq (initialMap k)
    (MvPolynomial.algHom_ext fun i => i.elim0) B M (basisPair k m) v
  obtain ⟨φ, hφ⟩ := (bijective_precompHom_zeroModule_basisPair m B hM).2
    (restrictionClass B (zeroCounit k m) ≫ homotopyHom γ', cls ω ω₀ ω₁)
  obtain ⟨a, a₀, a₁, rfl⟩ := MapEdge.exists_cls_eq φ
  refine ⟨MapEdge.mapEdge a a₀ a₁, ?_, ?_⟩
  · have : IsIso (restrictionClass B (zeroCounit k m)) :=
      inferInstanceAs (IsIso ((indexRestrictions B).map (zeroCounit k m).op))
    have h := (cancel_epi (restrictionClass B (zeroCounit k m))).1 (congrArg Prod.fst hφ)
    exact homotopyHom_eq_congr
      ((MapEdge.precompHom_cls (opIndexMap (zeroModule k)) a a₀ a₁).symm.trans h)
      (TwoCells.pre_app_funSimplex _ a).symm rfl
  · refine (homotopyHom_component_basis_iff m hβ he (congrArg Prod.snd hφ) (w := w) (w' := w')
      rfl).2 ((congrArg (_ ≫ ·) (hω.trans hv)).trans ?_)
    rw [IsIso.hom_inv_id_assoc]

end maps

end DerivedGeometry
