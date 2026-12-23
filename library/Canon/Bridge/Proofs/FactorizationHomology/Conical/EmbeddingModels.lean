/-
The disks in a cover model the spaces of embeddings into a model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskAxioms
import Canon.Bridge.Proofs.FactorizationHomology.Conical.ModelsOver
import Canon.Bridge.Proofs.InfinityCat.RightFibrationCover
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexTransport

/-!
# The disks in a cover model the embeddings into a model

Let `M` be a singular manifold, `a` a model over it and `𝒰` a family of open subsets of the image
of `a` with a member around each finite set of its points.  Embeddings into
`a` are embeddings into `M` with image in that of `a`, and those factoring through the model of an
open subset are those with image in it.  So for a singular manifold shrinking around finitely
many centres the disks in the members model the space of embeddings into `a`, if the spaces of
embeddings are Kan complexes.

## Main definitions

* `Topology.Model.postMap`: composition with the embedding of a model.
* `Topology.Model.diskModels`: the models of the disks in the members.

## Main results

* `Topology.Model.isWeakEquivalence_snd_diskModels`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Topology TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open FactorizationHomology FactorizationHomology.Conical
open SSet.coneSlice (point factorPart upPart homSpace)
open HomologyTheories (objectVertex orderArrow)
open SSet.modelCategoryQuillen

noncomputable section

namespace SSet.mappingSimplex

universe u

/-- A family that models a subcomplex models it as a simplicial set. -/
theorem isWeakEquivalence_snd_of_toUnion {T K : SSet.{u}} {F : T _⦋0⦌ → K.Subcomplex}
    {L : K.Subcomplex} {hL : ∀ t, F t ≤ L}
    (h : Canon.IsWeakEquivalence (toUnion F L hL)) :
    Canon.IsWeakEquivalence ((mappingSimplex fun t => (F t).preimage L.ι).ι ≫ snd T (L : SSet)) := by
  let e : (mappingSimplex (fun t => (F t).preimage L.ι) : SSet.{u}) ⟶
      (mappingSimplex F : SSet.{u}) :=
    Subcomplex.lift ((mappingSimplex fun t => (F t).preimage L.ι).ι ≫ T ◁ L.ι) (by
      rintro m - ⟨p, rfl⟩
      exact p.2)
  have : IsIso e := ⟨Subcomplex.lift
    (CartesianMonoidalCategory.lift ((mappingSimplex F).ι ≫ fst _ _) (toUnion F L hL)) (by
      rintro m - ⟨p, rfl⟩
      exact p.2), rfl, rfl⟩
  exact ((Canon.IsWeakEquivalence.of_isIso e).comp h :)

/-- Isomorphic indices model alike. -/
theorem isWeakEquivalence_snd_of_iso {T T' K : SSet.{u}} (e : T' ≅ T)
    {F : T _⦋0⦌ → K.Subcomplex} {F' : T' _⦋0⦌ → K.Subcomplex}
    (hF : ∀ t, F' t = F (e.hom.app _ t))
    (h : Canon.IsWeakEquivalence ((mappingSimplex F).ι ≫ snd T K)) :
    Canon.IsWeakEquivalence ((mappingSimplex F').ι ≫ snd T' K) := by
  have : IsIso (⊤ : K.Subcomplex).ι := ⟨Subcomplex.lift (𝟙 _) le_top, rfl, rfl⟩
  have h₀ : Canon.IsWeakEquivalence (toUnion F ⊤ fun _ => le_top) :=
    (Canon.IsWeakEquivalence.of_isIso (⊤ : K.Subcomplex).ι).comp_iff_left.1 h
  exact ((isWeakEquivalence_toUnion_of_iso e hF h₀ fun _ => le_top).comp
    (Canon.IsWeakEquivalence.of_isIso (⊤ : K.Subcomplex).ι) :)

end SSet.mappingSimplex

namespace SSet.coneSlice

universe w

/-- The maps factoring through an arrow form a Kan complex if those to its source do. -/
theorem kanComplex_upPart_factorPart {C : Type w} [Category.{0} C] [SimplicialCategory C] {B : C}
    (D : Arrow B) (A : C) [SSet.KanComplex (SimplicialCategory.sHom A D.obj)] :
    SSet.KanComplex (upPart.{1} (factorPart D A) : SSet.{1}) := by
  let c : SSet.uliftFunctor.{1, 0}.obj (SimplicialCategory.sHom A D.obj) ⟶
      (upPart.{1} (factorPart D A) : SSet.{1}) :=
    { app := fun L => ↾fun φ =>
        ⟨ULift.up (CoherentNerve.sComp φ.down (CoherentNerve.constSimplex D.hom L)), φ.down, rfl⟩
      naturality := fun L L' u => ConcreteCategory.hom_ext _ _ fun φ =>
        Subtype.ext (ULift.ext _ _ (((CoherentNerve.sComp_map u φ.down _).trans
          (congrArg (CoherentNerve.sComp _) (CoherentNerve.map_constSimplex _ u))).symm)) }
  have : ∀ L, IsIso (c.app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun φ ψ h => ULift.ext _ _ (D.injective A L (congrArg (fun w => w.1.down) h)),
      fun σ => ⟨ULift.up σ.2.choose, Subtype.ext (ULift.ext _ _ σ.2.choose_spec)⟩⟩
  have : IsIso c := NatIso.isIso_of_isIso_app _
  have := SSet.kanComplex_uliftFunctor.{1} (SimplicialCategory.sHom A D.obj)
  exact HomotopicalAlgebra.isFibrant_of_fibration (asIso c).inv

end SSet.coneSlice

namespace Topology.Model

variable {M : SnglrInfty} (a : Model M) (D : ConicallySmoothStratifiedSpace)

/-- Composition with the embedding of a model, into the embeddings with image in its image. -/
def postMap : embeddingSpace D a.src.space ⟶ (imageIn D a.image : SSet.{0}) where
  app _ := ↾fun σ => ⟨⟨fun z => a.toFun (σ.1 z),
    (IsOpenEmbeddingFamily.comp (a.hom.2.pullback (A := fun _ => (0 : Fin 0 → ℝ))
      contDiff_const) σ.2 :)⟩, fun z => ⟨σ.1 z, rfl⟩⟩
  naturality _ _ _ := rfl

theorem bijective_postMap (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((a.postMap D).app n) := by
  refine ⟨fun σ τ h => Subtype.ext (funext fun z => a.isOpenEmbedding_toFun.injective ?_),
    fun τ => ?_⟩
  · exact (congrArg (fun w : (imageIn D a.image : SSet.{0}).obj n => w.1.1 z) h :)
  choose k hk using τ.2
  exact ⟨⟨k, (a.hom.2.pullback (A := fun _ => (0 : Fin 0 → ℝ)) contDiff_const).of_comp τ.1.2 hk⟩,
    Subtype.ext (Subtype.ext (funext hk))⟩

instance isIso_postMap : IsIso (a.postMap D) := by
  have : ∀ n, IsIso ((a.postMap D).app n) := fun n =>
    (isIso_iff_bijective _).2 (a.bijective_postMap D n)
  exact NatIso.isIso_of_isIso_app _

/-- The embeddings with image in that of a model form a Kan complex. -/
theorem kanComplex_imageIn [SSet.KanComplex (embeddingSpace D a.src.space)] :
    SSet.KanComplex (imageIn D a.image : SSet.{0}) :=
  HomotopicalAlgebra.isFibrant_of_fibration (asIso (a.postMap D)).inv

variable {a} {b : Model M} (h : b ≤ a)

/-- Composition with the embedding of a smaller model lands in its image. -/
theorem postMap_sComp {A : SnglrInfty} {L : SimplexCategoryᵒᵖ}
    (φ : (SimplicialCategory.sHom A b.src).obj L) :
    ((a.postMap A.space).app L (CoherentNerve.sComp φ
      (CoherentNerve.constSimplex (lift h) L))).1 = ((b.postMap A.space).app L φ).1 := by
  refine Subtype.ext (funext fun z => ?_)
  have e := congrArg (fun u => u.1 ((0 : Fin 0 → ℝ), φ.1 z)) (lift_hom h)
  exact (congrArg (fun t => a.hom.1 ((0 : Fin 0 → ℝ), (lift h).1 (t, φ.1 z)))
    (Subsingleton.elim _ _)).trans e

/-- The embeddings into a model factor through a smaller one exactly if their images in the
manifold lie in its image. -/
theorem mem_factorPart_iff {A : SnglrInfty} {L : SimplexCategoryᵒᵖ}
    (σ : (SimplicialCategory.sHom A a.src).obj L) :
    (∃ φ, CoherentNerve.sComp φ (CoherentNerve.constSimplex (lift h) L) = σ) ↔
      ((a.postMap A.space).app L σ).1 ∈ (imageIn A.space b.image).obj L := by
  constructor
  · rintro ⟨φ, rfl⟩
    rw [postMap_sComp h]
    exact ((b.postMap A.space).app L φ).2
  · intro hσ
    obtain ⟨φ, hφ⟩ := (b.bijective_postMap A.space L).2 ⟨_, hσ⟩
    exact ⟨φ, (a.bijective_postMap A.space L).1 (Subtype.ext ((postMap_sComp h φ).trans
      (congrArg Subtype.val hφ)))⟩

/-- The models of the disks in the members of a family of open subsets. -/
def diskModels (𝒰 : Set (Opens M.space.carrier)) : Set (Model M) :=
  ofOpens '' {d | d ∈ M.space.diskOpens ∧ ∃ U ∈ 𝒰, d ≤ U}

theorem diskModels_le {𝒰 : Set (Opens M.space.carrier)} (hle : ∀ U ∈ 𝒰, U ≤ a.image) :
    ∀ c ∈ diskModels 𝒰, c ≤ a := by
  rintro _ ⟨d, ⟨-, U, hU, hd⟩, rfl⟩
  exact ofOpens_le.2 (hd.trans (hle U hU))

/-- The chains of the models of disks are those of the disks. -/
def diskModelsIso (𝒰 : Set (Opens M.space.carrier)) :
    CategoryTheory.nerve (diskModels 𝒰) ≅ SSet.uliftFunctor.{1, 0}.obj (CategoryTheory.nerve
      ({d | d ∈ M.space.diskOpens ∧ ∃ U ∈ 𝒰, d ≤ U} : Set (Opens M.space.carrier))) :=
  let 𝒮 : Set (Opens M.space.carrier) := {d | d ∈ M.space.diskOpens ∧ ∃ U ∈ 𝒰, d ≤ U}
  have himage : ∀ c : diskModels 𝒰, c.1.image ∈ 𝒮 := fun c => by
    obtain ⟨d, hd, e⟩ := c.2
    rw [← e, image_ofOpens]
    exact hd
  have hof : ∀ c : diskModels 𝒰, ofOpens c.1.image = c.1 := fun c => by
    obtain ⟨d, -, e⟩ := c.2
    rw [← e, image_ofOpens]
  NatIso.ofComponents (fun m => Equiv.toIso
    { toFun := fun x => (ULift.up (Monotone.functor
          (f := fun i => (⟨(x.obj i).1.image, himage (x.obj i)⟩ : 𝒮))
          fun i j hij => (leOfHom (x.map (homOfLE hij)) : x.obj i ≤ x.obj j)) :
        ULift.{1} (ComposableArrows 𝒮 m.unop.len))
      invFun := fun x => Monotone.functor (f := fun i =>
          (⟨ofOpens (x.down.obj i).1, mem_image_of_mem _ (x.down.obj i).2⟩ : diskModels 𝒰))
        fun i j hij => ofOpens_le.2
          (le_of_le_of_eq (leOfHom (x.down.map (homOfLE hij))) (image_ofOpens _).symm)
      left_inv := fun x => CategoryTheory.Functor.ext (fun i => Subtype.ext (hof (x.obj i)))
        fun _ _ _ => Subsingleton.elim _ _
      right_inv := fun x => ULift.ext _ _ (CategoryTheory.Functor.ext
        (fun i => Subtype.ext (image_ofOpens _)) fun _ _ _ => Subsingleton.elim _ _) })
    fun _ => rfl

variable [∀ X Y : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace X Y)]

/-- The disks inside the members model the embeddings with image in that of a model. -/
theorem models_imageIn_diskOpens {C : Set D.carrier} {s : ℝ × D.carrier → D.carrier}
    (hs : IsShrinking D C s) (a : Model M) (𝒰 : Set (Opens M.space.carrier))
    (hle : ∀ U ∈ 𝒰, U ≤ a.image)
    (hcov : ∀ P : Set M.space.carrier, P.Finite → P ⊆ a.image → ∃ U ∈ 𝒰, P ⊆ (U : Set _)) :
    Models (imageIn D) {d | d ∈ M.space.diskOpens ∧ ∃ U ∈ 𝒰, d ≤ U} (imageIn D a.image) := by
  have hKan : ∀ V : Opens M.space.carrier, SSet.KanComplex (imageIn D V : SSet.{0}) := fun V =>
    image_ofOpens V ▸ (ofOpens V).kanComplex_imageIn D
  have := hKan a.image
  refine models_imageIn hs (fun V _ => hKan V) ?_
    fun V ⟨_, U, hU, hV⟩ => hV.trans (hle U hU)
  exact (isModelledByCovers_centresIn hs.finite).models_disks_cover
    (isDiskClass_diskOpens M.space) (F := fun r => M.space.rankPart r) M.space.rankPart_zero
    (exists_isDiskStep M.space) (fun _ => M.space.exists_le_rankPart)
    (fun _ => M.space.exists_finite_subset_rankPart) 𝒰 hle hcov

/-- **The disks in a cover model the embeddings into a model**, from a space shrinking around
finitely many centres. -/
theorem isWeakEquivalence_snd_diskModels (a : Model M) (𝒰 : Set (Opens M.space.carrier))
    (hle : ∀ U ∈ 𝒰, U ≤ a.image)
    (hcov : ∀ P : Set M.space.carrier, P.Finite → P ⊆ a.image → ∃ U ∈ 𝒰, P ⊆ (U : Set _))
    (z : (SimplicialNerve SnglrInfty) _⦋0⦌) {C : Set (point z).space.carrier}
    {s : ℝ × (point z).space.carrier → (point z).space.carrier}
    (hs : IsShrinking (point z).space C s) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t => upPart.{1} (factorPart
        (orderArrow (diagram M) a (SSet.partIncl (diskModels 𝒰))
          (fun c : diskModels 𝒰 => diskModels_le hle c.1 c.2)
          (fun c => sComp_lift_injective (diskModels_le hle c.1 c.2)) t) (point z))).ι ≫
      snd (CategoryTheory.nerve (diskModels 𝒰))
        (homSpace z (objectVertex ((diagram M).obj a)))) := by
  obtain ⟨_, hw⟩ := models_imageIn_diskOpens (point z).space hs a 𝒰 hle hcov
  have h₁ := SSet.mappingSimplex.isWeakEquivalence_snd_ulift.{1} _
    (SSet.mappingSimplex.isWeakEquivalence_snd_of_toUnion hw)
  have h₂ := SSet.mappingSimplex.isWeakEquivalence_snd_of_iso (diskModelsIso 𝒰)
    (F' := fun t => SSet.Subcomplex.uliftPart.{1}
      ((imageIn (point z).space (t.obj 0).1.image).preimage
        (imageIn (point z).space a.image).ι)) (fun _ => rfl) h₁
  let e : homSpace z (objectVertex ((diagram M).obj a)) ≅
      SSet.uliftFunctor.{1, 0}.obj (imageIn (point z).space a.image : SSet.{0}) :=
    SSet.uliftFunctor.{1, 0}.mapIso (asIso (a.postMap (point z).space) :)
  have h₃ := (SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ e).2 h₂
  have he : ∀ t : (CategoryTheory.nerve (diskModels 𝒰)) _⦋0⦌,
      (SSet.Subcomplex.uliftPart.{1} ((imageIn (point z).space (t.obj 0).1.image).preimage
        (imageIn (point z).space a.image).ι)).preimage e.hom =
      upPart.{1} (factorPart (orderArrow (diagram M) a (SSet.partIncl (diskModels 𝒰))
          (fun c : diskModels 𝒰 => diskModels_le hle c.1 c.2)
          (fun c => sComp_lift_injective (diskModels_le hle c.1 c.2)) t) (point z)) := fun t =>
    Subfunctor.ext (funext fun L => Set.ext fun σ =>
      ⟨fun hσ => (mem_factorPart_iff (diskModels_le hle _ (t.obj 0).2) σ.down).2 hσ,
        fun hσ => (mem_factorPart_iff (diskModels_le hle _ (t.obj 0).2) σ.down).1 hσ⟩)
  rw [funext he] at h₃
  exact h₃

end Topology.Model

end
