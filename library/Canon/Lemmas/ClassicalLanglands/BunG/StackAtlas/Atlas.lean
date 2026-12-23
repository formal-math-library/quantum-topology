/-
An algebraic stack from a jointly surjective family of smooth morphisms.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Coproduct

/-!
# Atlases given by families

A stack for the étale topology with representable diagonal is algebraic as soon as a family of
objects gives smooth morphisms from schemes that are jointly surjective, and its dimension is read
off from the members of the family.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} {ι : Type u}

/-- The Zariski topology over a base is coarser than the étale topology. -/
theorem zariskiTopology_over_le_etaleTopology_over (B : Scheme.{u}) :
    Scheme.zariskiTopology.over B ≤ Scheme.etaleTopology.over B := fun _ R hR =>
  (GrothendieckTopology.mem_over_iff _ R).2
    (Scheme.zariskiTopology_le_etaleTopology _ ((GrothendieckTopology.mem_over_iff _ R).1 hR))

section

variable (hp : p.IsStackInGroupoids (Scheme.etaleTopology.over B)) {x : ι → 𝒳}
  (hsurj : ∀ (t : 𝒳) (s : (p.obj t).left), ∃ (i : ι) (c : 𝒳) (_ : c ⟶ x i) (g : c ⟶ t),
    s ∈ Set.range (p.map g).left)

include hp hsurj

/-- A jointly surjective family of smooth morphisms from schemes is one smooth surjection from
their disjoint union. -/
theorem exists_smoothAtlas (hx : ∀ i, p.IsSchematicAt @Smooth (x i)) :
    ∃ (a : 𝒳) (m : ∀ i, x i ⟶ a), IsDisjointCover (fun i => (p.map (m i)).left) ∧
      p.IsSchematicAt (@Smooth ⊓ @Surjective) a := by
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hJ := zariskiTopology_over_le_etaleTopology_over B
  obtain ⟨a, m, hm⟩ := exists_isDisjointCover hp hJ x
  exact ⟨a, m, hm, isSchematicAt_inf_surjective_of_isDisjointCover hp hJ hm hx hsurj⟩

/-- A stack with representable diagonal and a jointly surjective family of smooth morphisms from
schemes is algebraic. -/
theorem isAlgebraicStack_of_family (hΔ : p.HasSchematicDiagonal ⊤)
    (hx : ∀ i, p.IsSchematicAt @Smooth (x i)) : p.IsAlgebraicStack := by
  obtain ⟨a, -, -, ha⟩ := exists_smoothAtlas hp hsurj hx
  exact { hp with hasSchematicDiagonal := hΔ, exists_atlas := ⟨a, ha⟩ }

/-- A jointly surjective family of smooth morphisms from schemes locally of finite type shows that
the stack is locally of finite type. -/
theorem isLocallyOfFiniteType_of_family (hx : ∀ i, p.IsSchematicAt @Smooth (x i))
    (hft : ∀ i, AlgebraicGeometry.LocallyOfFiniteType (p.obj (x i)).hom) :
    p.IsLocallyOfFiniteType := by
  obtain ⟨a, m, hm, ha⟩ := exists_smoothAtlas hp hsurj hx
  refine ⟨a, ha, ?_⟩
  have : IsZariskiLocalAtSource @AlgebraicGeometry.LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.LocallyOfFiniteType)
    (Scheme.Cover.mkOfCovers ι _ (fun i => (p.map (m i)).left) hm.exists_mem hm.isOpenImmersion)]
  intro i
  change AlgebraicGeometry.LocallyOfFiniteType ((p.map (m i)).left ≫ (p.obj a).hom)
  rw [Over.w (p.map (m i))]
  exact hft i

/-- If the members of a jointly surjective family are smooth of relative dimension `r i` over the
stack with sources smooth of relative dimension `n i` over the base and `n i - r i = d`, then the
stack is smooth of dimension `d`. -/
theorem isSmoothOfDimension_of_family {r n : ι → ℕ} {d : ℤ}
    (hx : ∀ i, p.IsSchematicAt (@SmoothOfRelativeDimension (r i)) (x i))
    (hn : ∀ i, SmoothOfRelativeDimension (n i) (p.obj (x i)).hom)
    (hd : ∀ i, (n i : ℤ) - r i = d) : p.IsSmoothOfDimension d := by
  obtain ⟨a, m, hm, ha⟩ := exists_smoothAtlas hp hsurj fun i t => by
    obtain ⟨c, φ, ψ, hc, hψ⟩ := hx i t
    exact ⟨c, φ, ψ, hc, hψ.smooth⟩
  refine ⟨a, ha, fun u => ?_⟩
  obtain ⟨i, v, hv⟩ := hm.exists_mem u
  exact ⟨x i, m i, r i, n i, hm.isOpenImmersion i, ⟨v, hv⟩, hx i, hn i, hd i⟩

end

end CategoryTheory.Functor
