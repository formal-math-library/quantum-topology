import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Fibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.LevelMaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowZero
import Canon.Lemmas.HigherCat.DeltaPowerMap

/-!
# The algebras of the rows

When the rows have a `Γ`-object of composite algebras, the algebras of every row with composite
underlying algebras are exactly the images of the composite algebras of the row at `(0, …, 0)`,
and the maps between powers keep them.

## Main results

* `HigherCat.Bridge.rowAlgMap`: the map between the algebras of a row induced by a map of `Γ`.
* `HigherCat.Bridge.exists_rowAlg_degenerate`, `HigherCat.Bridge.exists_compositeAlg_of_rowAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- A commutative square gives one of simplices of maps. -/
theorem ihom_map_app_of_comm (O : SSet.{u}) {A A' B B' : SSet.{u}} {φ : A ⟶ A'} {ι' : A' ⟶ B'}
    {ι : A ⟶ B} {ψ : B ⟶ B'} (w : φ ≫ ι' = ι ≫ ψ) {Δ : SimplexCategoryᵒᵖ}
    (a : ((ihom O).obj A).obj Δ) :
    ((ihom O).map ι').app Δ (((ihom O).map φ).app Δ a) =
      ((ihom O).map ψ).app Δ (((ihom O).map ι).app Δ a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (((ihom O).map_comp φ ι').symm.trans ((congrArg _ w).trans ((ihom O).map_comp ι ψ))) Δ) a

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- The maps over the base into the powers of a row. -/
noncomputable abbrev rowHom (n : ℕ) (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    ((ihom (NDelta.over.{u} I)).obj (deltaPower (π.app (op l)) n k : SSet.{u})).Subcomplex :=
  overHom (NDelta.overProj.{u} I) (deltaPower.proj (π.app (op l)) n k)

/-- Maps into a power among those into its ambient simplicial set. -/
noncomputable abbrev rowIncl (n : ℕ) (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    (ihom (NDelta.over.{u} I)).obj (deltaPower (π.app (op l)) n k : SSet.{u}) ⟶
      (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l) :=
  (ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι

/-- The degeneracy from the row at `(0, …, 0)`, on ambient simplicial sets. -/
noncomputable abbrev rowDegeneracy (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ)
    (k : SegalGamma) (l : Fin m → SimplexCategory) :
    rowBase 𝒱 n k (zeroIndex m) ⟶ rowBase 𝒱 n k l :=
  (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n

variable (k : SegalGamma) (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)

/-- Maps into a power inject among those into its ambient simplicial set. -/
theorem rowIncl_injective (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((rowIncl π n k I l).app Δ) :=
  (mono_iff_injective _).1 inferInstance

/-- The algebras of a row lie over the base. -/
theorem rowAlg_le_rowHom : rowAlg π n k I l ≤ rowHom π n k I l :=
  inf_le_left.trans inf_le_left

variable {π k I l}

/-- A simplex of maps over the base is one of algebras of a row if its vertices are. -/
theorem mem_rowAlg_of_vertices {Δ : SimplexCategoryᵒᵖ}
    {x : ((ihom (NDelta.over.{u} I)).obj (deltaPower (π.app (op l)) n k : SSet.{u})).obj Δ}
    (hx : x ∈ (rowHom π n k I l).obj Δ)
    (h : ∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom (NDelta.over.{u} I)).obj
      (deltaPower (π.app (op l)) n k : SSet.{u})).map v.op x ∈
        (rowAlg π n k I l).obj (op ⦋0⦌)) :
    x ∈ (rowAlg π n k I l).obj Δ := by
  refine ⟨⟨hx, fun v => ?_⟩, fun v => ?_⟩
  · have e := (h v).1.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at e
  · have e := (h v).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at e

/-- A map of ambient simplicial sets which keeps the levels of algebras keeps their chains. -/
theorem exists_rowAlg_of_image_le {k' : SegalGamma} {l' : Fin m → SimplexCategory}
    {φ : rowBase 𝒱 n k l ⟶ rowBase 𝒱 n k' l'} (u : Fin (n + 1) → SimplexCategory)
    (hφ : (rowLevel π n k u l).image (((algAmbient n).map φ).app (op u)) ≤ rowLevel π n k' u l')
    {Δ : SimplexCategoryᵒᵖ} (s : (core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).obj
      (rowAlg π n k ((initFunctor n).obj u) l : SSet.{u})) : SSet.{u}).obj Δ)
    (v : (SSet.stdSimplex.{u}.obj (u (Fin.last n))) _⦋0⦌) :
    ∃ y : (core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).obj
        (rowAlg π n k' ((initFunctor n).obj u) l' : SSet.{u})) : SSet.{u}).obj Δ,
      (rowIncl π n k' _ l').app Δ ((evalAt v _).app Δ y.1).1 =
        ((ihom (NDelta.over.{u} ((initFunctor n).obj u))).map φ).app Δ
          ((rowIncl π n k _ l).app Δ ((evalAt v _).app Δ s.1).1) := by
  let K := SSet.stdSimplex.{u}.obj (u (Fin.last n))
  let ι := fun (k : SegalGamma) (l : Fin m → SimplexCategory) =>
    (rowAlg π n k ((initFunctor n).obj u) l).ι ≫ rowIncl π n k ((initFunctor n).obj u) l
  obtain ⟨z, ⟨y, rfl⟩, hy⟩ := hφ Δ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
  refine ⟨y, ?_⟩
  have e : ((ihom K).map (ι k' l')).app Δ y.1 = ((ihom K).map
      (ι k l ≫ (ihom (NDelta.over.{u} ((initFunctor n).obj u))).map φ)).app Δ s.1 := by
    rw [(ihom K).map_comp, (ihom K).map_comp, (ihom K).map_comp]
    exact hy
  have e' := congrArg ((evalAt v _).app Δ) e
  rw [evalAt_app_map, evalAt_app_map] at e'
  exact e'

/-- A vertex of the algebras of a row goes to one under a map of ambient simplicial sets which
keeps the levels. -/
theorem exists_rowAlg_vertex {k' : SegalGamma} {l' : Fin m → SimplexCategory}
    (φ : rowBase 𝒱 n k l ⟶ rowBase 𝒱 n k' l')
    (hφ : ∀ u : Fin (n + 1) → SimplexCategory,
      (rowLevel π n k u l).image (((algAmbient n).map φ).app (op u)) ≤ rowLevel π n k' u l')
    (a : (rowAlg π n k I l : SSet.{u}) _⦋0⦌) :
    ∃ b : (rowAlg π n k' I l' : SSet.{u}) _⦋0⦌, (rowIncl π n k' I l').app _ b.1 =
      ((ihom (NDelta.over.{u} I)).map φ).app _ ((rowIncl π n k I l).app _ a.1) := by
  obtain ⟨u, rfl⟩ : ∃ u : Fin (n + 1) → SimplexCategory, (initFunctor n).obj u = I :=
    ⟨Fin.snoc I ⦋0⦌,
      funext fun i => Fin.snoc_castSucc (α := fun _ => SimplexCategory) ⦋0⦌ I i⟩
  let v : (SSet.stdSimplex.{u}.obj (u (Fin.last n))) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  obtain ⟨y, hy⟩ := exists_rowAlg_of_image_le u (hφ u)
    ⟨(constMaps _ _).app _ a, vertex_mem_core _ _⟩ v
  rw [show (evalAt v _).app _ ((constMaps _ _).app _ a) = a from
    ConcreteCategory.congr_hom (NatTrans.congr_app (constMaps_evalAt v _) _) a] at hy
  exact ⟨_, hy⟩

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y)
include hY

/-- The maps between powers send algebras of a row to algebras of the row. -/
theorem map_mem_rowAlg {k' : SegalGamma} (f : k ⟶ k') {Δ : SimplexCategoryᵒᵖ}
    (x : (rowAlg π n k I l : SSet.{u}).obj Δ) :
    ((ihom (NDelta.over.{u} I)).map (deltaPowerMap (π.app (op l)) n f)).app Δ x.1 ∈
      (rowAlg π n k' I l).obj Δ := by
  have vertex : ∀ a : (rowAlg π n k I l : SSet.{u}) _⦋0⦌,
      ((ihom (NDelta.over.{u} I)).map (deltaPowerMap (π.app (op l)) n f)).app _ a.1 ∈
        (rowAlg π n k' I l).obj (op ⦋0⦌) := fun a => by
    obtain ⟨b, hb⟩ := exists_rowAlg_vertex
      ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (𝒱.obj (op l)) ▷ NDelta.{u} n)
      (fun u => hY.image_rowLevel_gamma_le u l f) a
    convert b.2 using 1
    apply rowIncl_injective
    rw [hb]
    exact ihom_map_app_of_comm _ (deltaPowerMap_ι (π.app (op l)) n f) a.1
  refine mem_rowAlg_of_vertices (range_overHomMap_le _ _ (deltaPowerMap_proj _ n f) _
    ⟨⟨x.1, rowAlg_le_rowHom π k I l _ x.2⟩, rfl⟩) fun v => ?_
  rw [← NatTrans.naturality_apply]
  exact vertex ⟨_, (rowAlg π n k I l).map v.op x.2⟩

/-- The map between the algebras of a row induced by a map of `Γ`. -/
noncomputable def rowAlgMap (l : Fin m → SimplexCategory) (I : Fin n → SimplexCategory)
    {k k' : SegalGamma} (f : k ⟶ k') :
    (rowAlg π n k I l : SSet.{u}) ⟶ (rowAlg π n k' I l : SSet.{u}) :=
  Subcomplex.lift ((rowAlg π n k I l).ι ≫
    (ihom (NDelta.over.{u} I)).map (deltaPowerMap (π.app (op l)) n f)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact map_mem_rowAlg hY f x)

omit hY in
/-- The composite algebras of the row at `(0, …, 0)` are algebras of that row. -/
theorem compositeAlg_le_rowAlg_zero :
    compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I ≤
      rowAlg π n k I (zeroIndex m) := by
  intro Δ x hx
  refine ⟨hx.1, fun v => ⟨_, Subfunctor.map _ v.op hx, ?_⟩⟩
  rw [show toZero (zeroIndex m) = 𝟙 _ from
      funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _,
    op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- The image of a composite algebra of the row at `(0, …, 0)` is an algebra of the row. -/
theorem exists_rowAlg_degenerate
    (c : (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I : SSet.{u}) _⦋0⦌) :
    ∃ b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌, (rowIncl π n k I l).app _ b.1 =
      ((ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n k l)).app _
        ((rowIncl π n k I (zeroIndex m)).app _ c.1) :=
  exists_rowAlg_vertex (rowDegeneracy 𝒱 n k l)
    (fun u => hY.image_rowLevel_row_le u (toZero l) k)
    ⟨c.1, compositeAlg_le_rowAlg_zero _ c.2⟩

omit hY in
/-- Every algebra of a row is the image of a composite algebra of the row at `(0, …, 0)`. -/
theorem exists_compositeAlg_of_rowAlg (b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌) :
    ∃ c : (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I : SSet.{u}) _⦋0⦌,
      (rowIncl π n k I l).app _ b.1 = ((ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n k l)).app _
        ((rowIncl π n k I (zeroIndex m)).app _ c.1) := by
  have h := b.2.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  obtain ⟨c, hc, e⟩ := h
  rw [(ihom (NDelta.over.{u} I)).map_comp] at e
  exact ⟨⟨c, hc⟩, e.symm⟩

end HigherCat.Bridge
