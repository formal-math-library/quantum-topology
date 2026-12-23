/-
The algebras of the rows among all maps, and the maps which keep them.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.UpleSpaces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PowerMaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowAlgebras

/-!
# The algebras of the rows among all maps

If the degeneracies from the row at `(0, …, 0)` keep coCartesian edges, the images of its
composite algebras are algebras of every row.  The algebras of a row then are the maps over the
base, into the part of the ambient simplicial set lying over the base of the powers, all of whose
vertices are such images.  So maps between the ambient simplicial sets keep them as soon as
they respect the base and send images of composite algebras to such images.

## Main definitions and results

* `HigherCat.Bridge.rowImage`, `HigherCat.Bridge.powerEq`
* `HigherCat.Bridge.degenerate_mem_rowImage`
* `HigherCat.Bridge.image_rowImage_le`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- A simplex of maps lies in a simplicial subset which is full in a larger one containing it
if its vertices do. -/
theorem mem_range_ihom_map_ι {O B : SSet.{u}} (P E : B.Subcomplex)
    (hPE : ∀ Δ (b : B.obj Δ), b ∈ E.obj Δ →
      (∀ v : ⦋0⦌ ⟶ Δ.unop, B.map v.op b ∈ P.obj _) → b ∈ P.obj Δ)
    {Δ : SimplexCategoryᵒᵖ} (z : ((ihom O).obj B).obj Δ)
    (hE : z ∈ (Subcomplex.range ((ihom O).map E.ι)).obj Δ)
    (hv : ∀ v : ⦋0⦌ ⟶ Δ.unop,
      ((ihom O).obj B).map v.op z ∈ (Subcomplex.range ((ihom O).map P.ι)).obj _) :
    z ∈ (Subcomplex.range ((ihom O).map P.ι)).obj Δ := by
  induction Δ using Opposite.rec with | op d => ?_
  obtain ⟨w, rfl⟩ := hE
  let g : SSet.stdSimplex.{u}.obj d ⟶ (ihom O).obj (E : SSet.{u}) := SSet.yonedaEquiv.symm w
  have hg : g ≫ (ihom O).map E.ι = SSet.yonedaEquiv.symm (((ihom O).map E.ι).app _ w) :=
    SSet.yonedaEquiv_symm_comp _ _
  have hle : Subcomplex.range (MonoidalClosed.uncurry g ≫ E.ι) ≤ P := by
    rintro Δ' _ ⟨b, rfl⟩
    refine hPE Δ' _ ((MonoidalClosed.uncurry g).app _ b).2 fun v => ?_
    rw [← NatTrans.naturality_apply]
    obtain ⟨o, t⟩ := (O ⊗ SSet.stdSimplex.{u}.obj d).map v.op b
    obtain ⟨p, hp⟩ := hv (SSet.stdSimplex.objEquiv t)
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    let s : Δ[0] ⟶ SSet.stdSimplex.{u}.obj d :=
      SSet.stdSimplex.{u}.map (SSet.stdSimplex.objEquiv t)
    have hs : s.app _ pt = t := SSet.stdSimplex.objEquiv.injective
      (show 𝟙 _ ≫ SSet.stdSimplex.objEquiv t = _ from Category.id_comp _)
    have he : O ◁ s ≫ MonoidalClosed.uncurry g ≫ E.ι =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm p) ≫ P.ι := by
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
        ← MonoidalClosed.uncurry_natural_left, hg]
      refine congrArg MonoidalClosed.uncurry ?_
      rw [SSet.yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans (Eq.trans
        (by rw [SSet.yonedaEquiv_map]; rfl) ((SSet.yonedaEquiv.apply_symm_apply _).trans hp).symm))
    rw [← hs]
    show (O ◁ s ≫ MonoidalClosed.uncurry g ≫ E.ι).app (op ⦋0⦌) (o, pt) ∈ _
    rw [he]
    exact ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm p)).app _ (o, pt)).2
  let f : SSet.stdSimplex.{u}.obj d ⟶ (ihom O).obj (P : SSet.{u}) :=
    MonoidalClosed.curry (Subcomplex.lift _ hle)
  refine ⟨SSet.yonedaEquiv f, ?_⟩
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv.eq_symm_apply, ← hg]
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans ?_
  rw [Subcomplex.lift_ι, MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]

/-- Composition with a map which sends a simplicial subset into one keeps the simplices of maps
with values in these. -/
theorem image_range_ihom_map_le {O B B' : SSet.{u}} {E : B.Subcomplex} {E' : B'.Subcomplex}
    (ψ : B ⟶ B') (h : E.image ψ ≤ E') :
    (Subcomplex.range ((ihom O).map E.ι)).image ((ihom O).map ψ) ≤
      Subcomplex.range ((ihom O).map E'.ι) := by
  have h' : Subcomplex.range (E.ι ≫ ψ) ≤ E' := (Subcomplex.image_eq_range _ _).symm.le.trans h
  rw [← Subcomplex.range_comp, ← CategoryTheory.Functor.map_comp,
    ← Subcomplex.lift_ι (E.ι ≫ ψ) h', CategoryTheory.Functor.map_comp, Subcomplex.range_comp]
  exact Subcomplex.image_le_range _ _

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- The part of the simplicial set containing a power of a row over the base of the powers. -/
noncomputable abbrev powerEq (n : ℕ) (k : SegalGamma) (l : Fin m → SimplexCategory) :
    (rowBase 𝒱 n k l).Subcomplex :=
  eqLocus (fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op k))).map
      (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}))
    (snd _ _ ≫ MonoidalClosed.curry (InfinityCat.gammaBase.{u} n k))

/-- The algebras of a row among all maps. -/
noncomputable abbrev rowImage (n : ℕ) (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    ((ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l)).Subcomplex :=
  (rowAlg π n k I l).image (rowIncl π n k I l)

variable {π} {k : SegalGamma} {I : Fin n → SimplexCategory} {l : Fin m → SimplexCategory}

/-- The degeneracy from the row at `(0, …, 0)` lies over the base. -/
theorem map_toZero_comp_app (l : Fin m → SimplexCategory) :
    𝒱.map (toZero l).op ≫ π.app (op l) = π.app (op (zeroIndex m)) :=
  (π.naturality _).trans (Category.comp_id _)

/-- The algebras of a row lie in the powers, over the base. -/
theorem rowImage_le :
    rowImage π n k I l ≤ Subcomplex.range (rowIncl π n k I l) ⊓
      (Subcomplex.range ((ihom (NDelta.over.{u} I)).map (powerEq π n k l).ι) ⊓
        fibre ((ihom (NDelta.over.{u} I)).map (snd _ (NDelta.{u} n)))
          (homVertexEquiv _ _ (NDelta.overProj.{u} I))) := by
  refine le_inf (Subcomplex.image_le_range _ _) (le_inf ?_ ?_)
  · refine (Subcomplex.image_le_range _ _).trans ?_
    have hle : deltaPower (π.app (op l)) n k ≤ powerEq π n k l := fun _ _ h => h.1
    show Subcomplex.range ((ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι) ≤ _
    rw [show (deltaPower (π.app (op l)) n k).ι = Subcomplex.homOfLE hle ≫ (powerEq π n k l).ι
      from rfl, CategoryTheory.Functor.map_comp, Subcomplex.range_comp]
    exact Subcomplex.image_le_range _ _
  · rintro Δ _ ⟨x, hx, rfl⟩
    have h := rowAlg_le_rowHom π k I l _ hx
    rw [rowHom, overHom, deltaPower.proj, CategoryTheory.Functor.map_comp] at h
    exact h

/-- Maps over the part over the base of the powers, all of whose vertices are algebras, are
algebras. -/
theorem mem_rowImage_of_vertices {Δ : SimplexCategoryᵒᵖ}
    {y : ((ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l)).obj Δ}
    (hE : y ∈ (Subcomplex.range
      ((ihom (NDelta.over.{u} I)).map (powerEq π n k l).ι)).obj Δ)
    (hb : y ∈ (fibre ((ihom (NDelta.over.{u} I)).map (snd _ (NDelta.{u} n)))
      (homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj Δ)
    (hv : ∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l)).map v.op y ∈
      (rowImage π n k I l).obj (op ⦋0⦌)) : y ∈ (rowImage π n k I l).obj Δ := by
  obtain ⟨x, rfl⟩ := mem_range_ihom_map_ι (deltaPower (π.app (op l)) n k) (powerEq π n k l)
    (fun Δ' b hb' hb'' => ⟨hb', fun v => by
      have h := (vertex_mem_fullSubcomplex_iff _).1 (hb'' v).2
      rwa [NatTrans.naturality_apply] at h⟩) y hE fun v => (rowImage_le _ (hv v)).1
  refine ⟨x, mem_rowAlg_of_vertices ?_ fun v => ?_, rfl⟩
  · show ((ihom (NDelta.over.{u} I)).map ((deltaPower (π.app (op l)) n k).ι ≫ snd _ _)).app Δ x ∈
      (Subcomplex.ofSimplex _).obj Δ
    rw [CategoryTheory.Functor.map_comp]
    exact hb
  · obtain ⟨a, ha, e⟩ := hv v
    exact rowIncl_injective π k I l _
      (e.trans (NatTrans.naturality_apply (rowIncl π n k I l) v.op x).symm) ▸ ha

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hπ hdeg

/-- The image of a composite algebra of the row at `(0, …, 0)` is an algebra of every row. -/
theorem degenerate_mem_rowImage
    (c : (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I : SSet.{u}) _⦋0⦌) :
    ((ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n k l)).app _
        ((rowIncl π n k I (zeroIndex m)).app _ c.1) ∈ (rowImage π n k I l).obj (op ⦋0⦌) := by
  let push := deltaPowerPush (map_toZero_comp_app (π := π) l) (hdeg l) n k
  let x := ((ihom (NDelta.over.{u} I)).map push).app _ c.1
  have hM := ((vertex_mem_fullSubcomplex_iff _).1 c.2.2).2.2.1
  have hx : IsDeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (π.app (op l)) n k)
      ((homVertexEquiv _ _).symm x) := by
    rw [homVertexEquiv_symm_ihom_map]
    exact isDeltaAlg_comp_deltaPowerPush _ _ (hπ _).1 (hπ _).1 n k hM
  have hι : rowIncl π n k I (zeroIndex m) ≫
      (ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n k l) =
        (ihom (NDelta.over.{u} I)).map push ≫ rowIncl π n k I l := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← deltaPowerPush_ι (map_toZero_comp_app (π := π) l) (hdeg l) n k]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) c.1
  refine ⟨x, ⟨⟨?_, (vertex_mem_fullSubcomplex_iff _).2 hx⟩,
    (vertex_mem_fullSubcomplex_iff _).2 ⟨c.1, c.2, ?_⟩⟩, e.symm⟩
  · exact (vertex_mem_fibre_iff _ _ _).2 ((Equiv.symm_apply_eq _).1
      ((homVertexEquiv_symm_ihom_map _ _).trans hx.1))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ihom (NDelta.over.{u} I)).map_comp _ _) (op ⦋0⦌)) c.1).trans e

/-- A map between the simplicial sets of all maps keeps the algebras of the rows if it keeps
the maps over the base and sends images of composite algebras to such images. -/
theorem image_rowImage_le {k' : SegalGamma} {I' : Fin n → SimplexCategory}
    {l' : Fin m → SimplexCategory}
    (φ : (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l) ⟶
      (ihom (NDelta.over.{u} I')).obj (rowBase 𝒱 n k' l'))
    (hE : (Subcomplex.range ((ihom (NDelta.over.{u} I)).map (powerEq π n k l).ι)).image φ ≤
      Subcomplex.range ((ihom (NDelta.over.{u} I')).map (powerEq π n k' l').ι))
    (hb : (fibre ((ihom (NDelta.over.{u} I)).map (snd _ (NDelta.{u} n)))
        (homVertexEquiv _ _ (NDelta.overProj.{u} I))).image φ ≤
      fibre ((ihom (NDelta.over.{u} I')).map (snd _ (NDelta.{u} n)))
        (homVertexEquiv _ _ (NDelta.overProj.{u} I')))
    (hc : ∀ c : (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I :
        SSet.{u}) _⦋0⦌,
      ∃ c' : (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k') I' :
          SSet.{u}) _⦋0⦌,
        φ.app _ (((ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n k l)).app _
            ((rowIncl π n k I (zeroIndex m)).app _ c.1)) =
          ((ihom (NDelta.over.{u} I')).map (rowDegeneracy 𝒱 n k' l')).app _
            ((rowIncl π n k' I' (zeroIndex m)).app _ c'.1)) :
    (rowImage π n k I l).image φ ≤ rowImage π n k' I' l' := by
  rintro Δ _ ⟨y, hy, rfl⟩
  have h := rowImage_le _ hy
  refine mem_rowImage_of_vertices (hE _ ⟨y, h.2.1, rfl⟩) (hb _ ⟨y, h.2.2, rfl⟩) fun v => ?_
  rw [← NatTrans.naturality_apply]
  obtain ⟨a, ha, e⟩ := Subfunctor.map _ v.op hy
  obtain ⟨c, hc₁⟩ := exists_compositeAlg_of_rowAlg ⟨a, ha⟩
  obtain ⟨c', hc'⟩ := hc c
  rw [← e, hc₁, hc']
  exact degenerate_mem_rowImage hπ hdeg c'

end HigherCat.Bridge
