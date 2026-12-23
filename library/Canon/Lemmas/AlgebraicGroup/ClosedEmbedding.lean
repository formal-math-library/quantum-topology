/-
Closed embeddings of affine group schemes, read on points and on any coordinate rings.
-/
import Canon.Lemmas.AlgebraicGroup.Additive
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Closed embeddings of affine group schemes

A morphism `f : H ⟶ G` of affine schemes over a commutative ring `k`, that is of corepresentable
functors on commutative `k`-algebras, induces a map of coordinate rings `O(G) → O(H)`, its
comorphism. This file relates the comorphism to the action of `f` on points.

* `homEquiv_symm_app`: the algebra map classifying `f h` is the one classifying `h`, composed
  with the comorphism.
* `comorphism_eq_of_corepresentableBy`, `surjective_comorphism_iff`, `injective_comorphism_iff`:
  the comorphism may be computed in any coordinate rings.
* `comorphism_id`, `comorphism_comp`: the comorphism is contravariantly functorial.
* `IsClosedEmbedding.injective_app`: a closed embedding is injective on points.
* `IsClosedEmbedding.exists_app_eq`: a closed embedding is a closed subfunctor; a point of the
  target that comes from the source over a larger algebra comes from the source.
* `IsClosedEmbedding.comp`, `isClosedEmbedding_id`: closed embeddings compose.
-/

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

section Scheme

variable {H G : CommAlgCat.{u} k ⥤ Type u} [H.IsCorepresentable] [G.IsCorepresentable]

/-- The algebra map classifying the image of a point `h` under a morphism `f` of affine schemes
is the algebra map classifying `h`, composed with the comorphism of `f`. -/
theorem homEquiv_symm_app (f : H ⟶ G) {S : CommAlgCat.{u} k} (h : H.obj S) :
    G.corepresentableBy.homEquiv.symm (f.app S h) =
      comorphism f ≫ H.corepresentableBy.homEquiv.symm h := by
  apply G.corepresentableBy.homEquiv.injective
  rw [Equiv.apply_symm_apply, G.corepresentableBy.homEquiv_comp, comorphism,
    Equiv.apply_symm_apply, ← NatTrans.naturality_apply]
  congr 1
  exact (H.corepresentableBy.homEquiv.apply_symm_apply h).symm.trans
    (H.corepresentableBy.homEquiv_eq _)

/-- The comorphism of a morphism `f` of affine schemes in terms of any coordinate rings `A` of
the source and `B` of the target: it is the algebra map `B → A` classifying the image under `f`
of the universal point over `A`, up to the comparison isomorphisms. -/
theorem comorphism_eq_of_corepresentableBy (f : H ⟶ G) {A B : CommAlgCat.{u} k}
    (eH : H.CorepresentableBy A) (eG : G.CorepresentableBy B) :
    comorphism f = eG.isoCoreprX.inv ≫ eG.homEquiv.symm (f.app A (eH.homEquiv (𝟙 A))) ≫
      eH.isoCoreprX.hom := by
  have h1 : H.coreprx = H.map eH.isoCoreprX.hom (eH.homEquiv (𝟙 A)) := by
    rw [← eH.homEquiv_eq]
    exact (Equiv.apply_symm_apply _ _).symm
  rw [comorphism, Functor.CorepresentableBy.homEquiv_symm_eq_isoCoreprX_inv_comp eG, h1,
    NatTrans.naturality_apply, eG.homEquiv_symm_comp]

/-- The comorphism of `f` is surjective if and only if the algebra map between any coordinate
rings that classifies the image of the universal point is. -/
theorem surjective_comorphism_iff (f : H ⟶ G) {A B : CommAlgCat.{u} k}
    (eH : H.CorepresentableBy A) (eG : G.CorepresentableBy B) :
    Function.Surjective (comorphism f).hom ↔
      Function.Surjective (eG.homEquiv.symm (f.app A (eH.homEquiv (𝟙 A)))).hom := by
  rw [comorphism_eq_of_corepresentableBy f eH eG]
  have hB : Function.Bijective eG.isoCoreprX.inv.hom :=
    ConcreteCategory.bijective_of_isIso eG.isoCoreprX.inv
  have hA : Function.Bijective eH.isoCoreprX.hom.hom :=
    ConcreteCategory.bijective_of_isIso eH.isoCoreprX.hom
  exact (Function.Surjective.of_comp_iff _ hB.surjective).trans
    (Function.Surjective.of_comp_iff' hA _)

/-- The comorphism of `f` is injective if and only if the algebra map between any coordinate
rings that classifies the image of the universal point is. -/
theorem injective_comorphism_iff (f : H ⟶ G) {A B : CommAlgCat.{u} k}
    (eH : H.CorepresentableBy A) (eG : G.CorepresentableBy B) :
    Function.Injective (comorphism f).hom ↔
      Function.Injective (eG.homEquiv.symm (f.app A (eH.homEquiv (𝟙 A)))).hom := by
  rw [comorphism_eq_of_corepresentableBy f eH eG]
  have hB : Function.Bijective eG.isoCoreprX.inv.hom :=
    ConcreteCategory.bijective_of_isIso eG.isoCoreprX.inv
  have hA : Function.Bijective eH.isoCoreprX.hom.hom :=
    ConcreteCategory.bijective_of_isIso eH.isoCoreprX.hom
  exact (Function.Injective.of_comp_iff' _ hB).trans
    (Function.Injective.of_comp_iff hA.injective _)

/-- The comorphism of the identity is the identity. -/
theorem comorphism_id : comorphism (𝟙 G) = 𝟙 (ringOfFunctions G) :=
  G.corepresentableBy.homEquiv.symm_apply_apply _

/-- The comorphism of a composite is the composite of the comorphisms, in the other order. -/
theorem comorphism_comp {K : CommAlgCat.{u} k ⥤ Type u} [K.IsCorepresentable] (f : H ⟶ G)
    (g : G ⟶ K) : comorphism (f ≫ g) = comorphism g ≫ comorphism f :=
  homEquiv_symm_app g (f.app _ H.coreprx)

/-- A morphism of affine schemes with surjective comorphism is injective on points. -/
theorem injective_app_of_surjective_comorphism (f : H ⟶ G)
    (hf : Function.Surjective (comorphism f).hom) (S : CommAlgCat.{u} k) :
    Function.Injective (f.app S) := by
  intro h₁ h₂ e
  have key : comorphism f ≫ H.corepresentableBy.homEquiv.symm h₁ =
      comorphism f ≫ H.corepresentableBy.homEquiv.symm h₂ := by
    rw [← homEquiv_symm_app, ← homEquiv_symm_app, e]
  apply H.corepresentableBy.homEquiv.symm.injective
  refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun c : G.coreprX ⟶ S => c.hom x) key

/-- A morphism `f` of affine schemes with surjective comorphism is a closed subfunctor: a point
`g` of the target over `S` whose image over a larger algebra `S'` comes from the source already
comes from the source over `S`. -/
theorem exists_app_eq_of_surjective_comorphism (f : H ⟶ G)
    (hf : Function.Surjective (comorphism f).hom) {S S' : CommAlgCat.{u} k} (φ : S ⟶ S')
    (hφ : Function.Injective φ.hom) (g : G.obj S) (h' : H.obj S')
    (e : f.app S' h' = G.map φ g) : ∃ h : H.obj S, f.app S h = g := by
  have key : comorphism f ≫ H.corepresentableBy.homEquiv.symm h' =
      G.corepresentableBy.homEquiv.symm g ≫ φ := by
    rw [← homEquiv_symm_app, e, G.corepresentableBy.homEquiv_symm_comp]
  have hker : RingHom.ker (comorphism f).hom.toRingHom ≤
      RingHom.ker (G.corepresentableBy.homEquiv.symm g).hom.toRingHom := by
    intro x hx
    have hx' : (comorphism f).hom x = 0 := hx
    have h2 := congrArg (fun c : G.coreprX ⟶ S' => c.hom x) key
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at h2
    rw [hx', map_zero] at h2
    change (G.corepresentableBy.homEquiv.symm g).hom x = 0
    exact hφ (h2.symm.trans (map_zero _).symm)
  have hb : H.corepresentableBy.homEquiv.symm (H.corepresentableBy.homEquiv (CommAlgCat.ofHom
      (AlgHom.liftOfSurjective (comorphism f).hom hf _ hker))) = CommAlgCat.ofHom
      (AlgHom.liftOfSurjective (comorphism f).hom hf _ hker) := Equiv.symm_apply_apply _ _
  refine ⟨H.corepresentableBy.homEquiv (CommAlgCat.ofHom
    (AlgHom.liftOfSurjective (comorphism f).hom hf _ hker)), ?_⟩
  apply G.corepresentableBy.homEquiv.symm.injective
  rw [homEquiv_symm_app, hb]
  exact CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp _ hf _ hker)

end Scheme

section Group

variable {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Whether a morphism `f` of affine group schemes is a closed embedding can be read off on any
coordinate rings `A` of the source and `B` of the target: it is when the algebra map `B → A`
classifying the image of the universal point over `A` is surjective. -/
theorem isClosedEmbedding_iff_surjective (f : H ⟶ G) {A B : CommAlgCat.{u} k}
    (eH : (H ⋙ forget GrpCat).CorepresentableBy A)
    (eG : (G ⋙ forget GrpCat).CorepresentableBy B) :
    IsClosedEmbedding f ↔
      Function.Surjective (eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A)))).hom :=
  surjective_comorphism_iff (Functor.whiskerRight f (forget GrpCat)) eH eG

/-- A closed embedding of affine group schemes is injective on points. -/
theorem IsClosedEmbedding.injective_app {f : H ⟶ G} (hf : IsClosedEmbedding f)
    (S : CommAlgCat.{u} k) : Function.Injective (f.app S).hom :=
  injective_app_of_surjective_comorphism (Functor.whiskerRight f (forget GrpCat)) hf S

/-- A closed embedding of affine group schemes is a closed subfunctor: a point `g` of the target
over `S` whose image over a larger algebra `S'` comes from the source already comes from the
source over `S`. -/
theorem IsClosedEmbedding.exists_app_eq {f : H ⟶ G} (hf : IsClosedEmbedding f)
    {S S' : CommAlgCat.{u} k} (φ : S ⟶ S') (hφ : Function.Injective φ.hom) (g : G.obj S)
    (h' : H.obj S') (e : (f.app S').hom h' = (G.map φ).hom g) :
    ∃ h : H.obj S, (f.app S).hom h = g :=
  exists_app_eq_of_surjective_comorphism (Functor.whiskerRight f (forget GrpCat)) hf φ hφ g h' e

/-- The identity of an affine group scheme is a closed embedding. -/
theorem isClosedEmbedding_id (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  change Function.Surjective (comorphism (𝟙 (G ⋙ forget GrpCat))).hom
  rw [comorphism_id]
  exact Function.surjective_id

/-- A composite of closed embeddings of affine group schemes is a closed embedding. -/
theorem IsClosedEmbedding.comp {K : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(K ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} {g : G ⟶ K} (hf : IsClosedEmbedding f)
    (hg : IsClosedEmbedding g) : IsClosedEmbedding (f ≫ g) := by
  change Function.Surjective (comorphism (Functor.whiskerRight f (forget GrpCat) ≫
    Functor.whiskerRight g (forget GrpCat))).hom
  rw [comorphism_comp]
  have hf' : Function.Surjective (comorphism (Functor.whiskerRight f (forget GrpCat))).hom := hf
  have hg' : Function.Surjective (comorphism (Functor.whiskerRight g (forget GrpCat))).hom := hg
  intro y
  obtain ⟨x, rfl⟩ := hf' y
  obtain ⟨w, rfl⟩ := hg' x
  exact ⟨w, rfl⟩

end Group

end AlgebraicGeometry.AffineGroupScheme
