import Canon.Lemmas.FactorizationHomology.Particles.Functor
import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Decays of particles

A particle of one kind may decay into particles of another kind inside its body. Then every
configuration of particles of the first kind gives one of the second kind, naturally in the surface.

## Main definitions and results

* `FactorizationHomology.ParticleKind.Decay`: decays.
* `FactorizationHomology.ParticleKind.Decay.isNatural_hom`: they act on the configurations on
  families of surfaces.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool}

/-- A *decay* of the particles of one kind into finitely many of another kind, with disjoint bodies
inside the body of the given particle. -/
structure Decay (K L : ParticleKind s) (ι : Type) where
  /-- The products of the decay. -/
  part (a : ι) (M : Surface.{0} s) : C(K.space M, L.space M)
  part_act (a : ι) {M N : Surface.{0} s} (f : M ⟶ N) (x : K.space M) :
    part a N (K.act f x) = L.act f (part a M x)
  body_part_subset (a : ι) {M : Surface.{0} s} (x : K.space M) : L.body (part a M x) ⊆ K.body x
  disjoint {a b : ι} (h : a ≠ b) {M : Surface.{0} s} (x : K.space M) :
    Disjoint (L.body (part a M x)) (L.body (part b M x))

namespace Decay

variable {K L : ParticleKind s} {ι : Type} (D : Decay K L ι)

/-- A product of the decay of a simplex of particles. -/
def partSimplex (a : ι) (M : Surface.{0} s) {d : SimplexCategoryᵒᵖ} (σ : K.Simplex M d) :
    L.Simplex M d :=
  (TopCat.toSSet.map (TopCat.ofHom (D.part a M))).app d σ

/-- When a particle is carried to another one, so are the products of its decay. -/
theorem carriesSimplex (a : ι) {X Y : Families s} {d : SimplexCategoryᵒᵖ}
    {F : (sHom X Y).obj d} {i : Fin X.1} {j : Fin Y.1} {σ : K.Simplex (X.2 i) d}
    {τ : K.Simplex (Y.2 j) d} (h : K.CarriesSimplex F i j σ τ) :
    L.CarriesSimplex F i j (D.partSimplex a _ σ) (D.partSimplex a _ τ) := fun p =>
  let ⟨f, hf, e⟩ := h p
  ⟨f, hf, (D.part_act a f _).symm.trans (congrArg _ e)⟩

variable [Finite ι]

/-- The decay of the particles of a configuration. -/
def config (M : Surface.{0} s) : K.config M ⟶ L.config M where
  app d := ↾fun S => ⟨⋃ a, D.partSimplex a M '' S.1, Set.finite_iUnion fun _ => S.2.1.image _, by
    rintro τ hτ τ' hτ' hne p
    obtain ⟨a, σ, hσ, rfl⟩ := Set.mem_iUnion.1 hτ
    obtain ⟨b, σ', hσ', rfl⟩ := Set.mem_iUnion.1 hτ'
    by_cases h : σ = σ'
    · subst h
      exact D.disjoint (fun e => hne (congrArg (D.partSimplex · M σ) e)) _
    · exact (S.2.2 hσ hσ' h p).mono (D.body_part_subset a _) (D.body_part_subset b _)⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun S => Subtype.ext <| by
    have h (a : ι) : D.partSimplex a M '' ((TopCat.toSSet.obj (K.space M)).map θ '' S.1) =
        (TopCat.toSSet.obj (L.space M)).map θ '' (D.partSimplex a M '' S.1) :=
      (Set.image_image _ _ _).trans (Set.image_image ((TopCat.toSSet.obj (L.space M)).map θ)
        (D.partSimplex a M) S.1).symm
    exact (Set.iUnion_congr h).trans Set.image_iUnion.symm

/-- Decay commutes with the moves of configurations. -/
theorem config_images {X Y : Families s} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d)
    {α : Fin X.1 → Option (Fin Y.1)} (hα : index F = α) (j : Fin Y.1)
    (x : ∀ i : {i : Fin X.1 // α i = some j}, (K.config (X.2 i.1)).obj d) :
    L.images F hα j (fun i => (D.config (X.2 i.1)).app d (x i)) =
      (D.config (Y.2 j)).app d (K.images F hα j x) := by
  refine Subtype.ext (Set.ext fun τ => ⟨?_, fun hτ => ?_⟩)
  · rintro ⟨i, ρ, hρ, h⟩
    obtain ⟨a, σ, hσ, e⟩ := Set.mem_iUnion.1 hρ
    subst e
    obtain ⟨τ', h'⟩ := K.exists_carriesSimplex F h.index_eq σ
    exact Set.mem_iUnion.2 ⟨a, τ', ⟨i, σ, hσ, h'⟩, (D.carriesSimplex a h').unique h⟩
  · obtain ⟨a, ρ, ⟨i, σ, hσ, h⟩, e⟩ := Set.mem_iUnion.1 hτ
    subst e
    exact ⟨i, _, Set.mem_iUnion.2 ⟨a, σ, hσ, rfl⟩, D.carriesSimplex a h⟩

/-- The decay of the configurations on the members of a family. -/
def hom (X : Families s) : K.ofFamilies.obj X ⟶ L.ofFamilies.obj X :=
  ObjectProperty.homMk (CatFamily.homMk (K.configFam X) (L.configFam X) some fun j =>
    piSSetProj (X := fun i : {i : Fin X.1 // some i = some j} => K.config (X.2 i.1)) ⟨j, rfl⟩ ≫
      D.config (X.2 j))

/-- Decays are natural. -/
theorem isNatural_hom : CoherentNerve.IsNatural (F₀ := K.ofFamilies) (F₁ := L.ofFamilies) D.hom :=
  fun X Y _ F => CatFamily.mapObj_ext (X := K.configFam X) (Y := L.configFam Y)
    (funext fun i => (Option.bind_fun_some (index F i)).symm) fun j _ φ _ =>
      D.config_images ((sHom X Y).map φ F) (index_map F φ) j _

end Decay

end FactorizationHomology.ParticleKind

end
