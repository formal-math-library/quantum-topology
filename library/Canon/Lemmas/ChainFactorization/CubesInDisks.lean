/-
The unions of cubes with rectilinear embeddings among those with all framed embeddings.
-/
import Canon.Lemmas.ChainFactorization.RestrictionEquivalence
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.FullPartEquivalence
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Cubes with rectilinear embeddings and disks with all framed embeddings

On every space of morphisms between families of unions of cubes the rectilinear morphisms are a
weak deformation retract of all framed morphisms.  So the families of unions of cubes with
rectilinear morphisms are equivalent to the full part of `FrOp n` on the same families, and to every
larger full part whose vertices are equivalent to families of unions of cubes.  Symmetric monoidal
functors on the full part therefore are the same as algebras over the little cubes.

## Main results

* `RefinedNotions.isEquivalence_homOfLE_cubeFamilies`: the equivalence.
* `RefinedNotions.isEquivalence_restriction_cubeFamilies`: its restriction of symmetric monoidal
  functors is an equivalence.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SSet SimplicialCategory InfinityCat
  FactorizationHomology

noncomputable section

namespace RefinedNotions

variable {n : ℕ}

/-- The space of rectilinear morphisms is a Kan complex. -/
theorem kanComplex_rectFam_sHom (a b : RectFam.{w} n) : KanComplex (sHom a b) :=
  inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))

/-- The space of framed morphisms of families is a Kan complex. -/
theorem kanComplex_frFam_sHom (X Y : FrFam.{w} n) : KanComplex (sHom X Y) :=
  inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))

/-- The rectilinear morphisms are a homotopy retract of all framed morphisms. -/
theorem exists_retraction_rectFam (a b : RectFam.{w} n) :
    ∃ (ψ : sHom a.1 b.1 ⟶ sHom a b) (K : sHom a.1 b.1 ⊗ Δ[1] ⟶ sHom a.1 b.1),
      RectFam.functor.map a b ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧
        ι₁ ≫ K = ψ ≫ RectFam.functor.map a b := by
  have : KanComplex (sHom a b) := kanComplex_rectFam_sHom a b
  have : KanComplex (sHom (RectFam.functor.obj a) (RectFam.functor.obj b)) :=
    kanComplex_frFam_sHom a.1 b.1
  obtain ⟨g, H, hg, hH⟩ := RectFam.exists_deformation a b
  have := RectFam.mono_homMap a b
  have hmono : Mono (RectFam.functor.map a b) :=
    inferInstanceAs (Mono (TopCat.toSSet.map (RectFam.homMap a b)))
  let r : TopCat.of (a.1 ⟶ b.1) ⟶ TopCat.of (a ⟶ b) :=
    TopCat.ofHom ⟨fun f => ⟨g f, hg f⟩, g.continuous.subtype_mk _⟩
  let K : TopCat.Homotopy (𝟙 (TopCat.of (a.1 ⟶ b.1))) (r ≫ RectFam.homMap a b) :=
    ⟨H.toContinuousMap, H.map_zero_left, H.map_one_left⟩
  let L : TopCat.Homotopy (𝟙 (TopCat.of (a ⟶ b))) (RectFam.homMap a b ≫ r) :=
    ⟨⟨fun q => ⟨H (q.1, q.2.1), hH q.1 q.2.1 q.2.2⟩, Continuous.subtype_mk
      (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩,
      fun f => Subtype.ext (H.map_zero_left f.1), fun f => Subtype.ext (H.map_one_left f.1)⟩
  refine exists_retraction_of_deformation (RectFam.functor.map a b) (TopCat.toSSet.map r)
    L.toSSet.h K.toSSet.h ?_ ?_ ?_ ?_
  · exact L.toSSet.h₀.trans (TopCat.toSSet.map_id _)
  · exact L.toSSet.h₁.trans (TopCat.toSSet.map_comp _ _)
  · exact K.toSSet.h₀.trans (TopCat.toSSet.map_id _)
  · exact K.toSSet.h₁.trans (TopCat.toSSet.map_comp _ _)

/-- The full part on vertices that contain the families of unions of cubes contains all rectilinear
simplices. -/
theorem cubeFamilies_le_fullSubcomplex {S : Set ((FrOp.{w} n) _⦋0⦌)}
    (hS : ∀ x ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌), x ∈ S) :
    cubeFamilies.{w} n ≤ InfinityCat.fullSubcomplex (FrOp.{w} n) S := fun _ _ hx v =>
  hS _ ((cubeFamilies n).map v.op hx)

/-- The values of the inclusion are the families of unions of cubes. -/
theorem values_rectFam_functor : FurtherNotions.values (RectFam.functor.{w} (n := n)) =
    (cubeFamilies.{w} n).obj (op ⦋0⦌) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    have h := RectFam.nerveMap_app_mem (op ⦋0⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app _ (nerveEquiv.symm a))
    exact Eq.mp (congrArg (· ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌))
      (FurtherNotions.mapOfEnriched_app_vertex RectFam.functor
        ((CoherentNerve.ofNerve (RectFam.{w} n)).app _ (nerveEquiv.symm a)))) h
  · intro hx
    obtain ⟨T, rfl⟩ := RectFam.exists_nerveMap_app_eq (op ⦋0⦌) x hx
    exact ⟨_, (FurtherNotions.mapOfEnriched_app_vertex RectFam.functor T).symm⟩

/-- **Rectilinear morphisms are enough.**  The inclusion of the families of unions of cubes, with
rectilinear morphisms, in a full part of `FrOp n` that contains them is an equivalence if every
vertex of the full part is equivalent to a family of unions of cubes. -/
theorem isEquivalence_homOfLE_cubeFamilies {S : Set ((FrOp.{w} n) _⦋0⦌)}
    (hS : ∀ x ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌), x ∈ S)
    (hS' : ∀ x ∈ S, ∃ y ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌), ∃ e : Edge y x, IsInvertibleEdge e) :
    IsEquivalence (Subcomplex.homOfLE (cubeFamilies_le_fullSubcomplex hS)) := by
  have := kanComplex_rectFam_sHom.{w} (n := n)
  have := kanComplex_frFam_sHom.{w} (n := n)
  have h₁ := isEquivalence_lift_mapOfEnriched (RectFam.functor.{w} (n := n))
    exists_retraction_rectFam
  have hle : InfinityCat.fullSubcomplex (FrOp.{w} n) (FurtherNotions.values RectFam.functor) ≤
      InfinityCat.fullSubcomplex (FrOp.{w} n) S := fun _ _ hx v =>
    hS _ (values_rectFam_functor.{w} ▸ hx v)
  have : Quasicategory (FrOp.{w} n) := CoherentNerve.quasicategory_simplicialNerve
  have h₂ := isEquivalence_homOfLE_fullSubcomplex hle (by
    rw [values_rectFam_functor]
    exact hS')
  have h₃ : IsEquivalence (RectFam.toCubeFamilies.{w} (n := n)) :=
    have := RectFam.isIso_toCubeFamilies.{w} (n := n)
    isEquivalence_of_isIso _
  refine h₃.of_comp_left ?_
  convert h₁.comp h₂ using 1
  refine (cancel_mono (InfinityCat.fullSubcomplex (FrOp.{w} n) S).ι).1 ?_
  rfl

/-- **Algebras over disks are algebras over cubes.**  Restriction of symmetric monoidal functors from
a full part of `FrOp n`, whose vertices are equivalent to families of unions of cubes, to these
families with rectilinear morphisms is an equivalence. -/
theorem isEquivalence_restriction_cubeFamilies {S : Set ((FrOp.{w} n) _⦋0⦌)}
    (hS : ∀ x ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌), x ∈ S)
    (hS' : ∀ x ∈ S, ∃ y ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌), ∃ e : Edge y x, IsInvertibleEdge e)
    {V : SSet.{w}} {q : V ⟶ NFin.{w}} [InnerFibration q]
    {R : (FunTensor ((InfinityCat.fullSubcomplex (FrOp.{w} n) S).ι ≫ FrOp.proj n) q : SSet.{w}) ⟶
      (FunTensor (cubeFamilies.proj.{w} n) q : SSet.{w})}
    (hR : R ≫ (FunTensor (cubeFamilies.proj.{w} n) q).ι =
      (FunTensor ((InfinityCat.fullSubcomplex (FrOp.{w} n) S).ι ≫ FrOp.proj n) q).ι ≫
        (MonoidalClosed.pre (Subcomplex.homOfLE (cubeFamilies_le_fullSubcomplex hS))).app V) :
    IsEquivalence R := by
  have h := isEquivalence_homOfLE_cubeFamilies hS hS'
  have := h.2.1
  have : InnerFibration ((InfinityCat.fullSubcomplex (FrOp.{w} n) S).ι ≫ FrOp.proj n) :=
    innerFibration_of_quasicategory_nerve _
  exact isEquivalence_restriction (isCoCartesianFibration_cubeFamilies n) h rfl hR

end RefinedNotions
