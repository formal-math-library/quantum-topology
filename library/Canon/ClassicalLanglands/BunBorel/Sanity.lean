import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.Bun.Sanity
import Canon.ClassicalLanglands.BorelTorus.Sanity
import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedExists
import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedLift
import Canon.Lemmas.FurtherNotions.BorelBundle.Inclusions
import Canon.Lemmas.FurtherNotions.BorelBundle.Infinitesimal

/-!
# Examples of induced torsors for a Borel subgroup

For `GL₂` with its upper triangular Borel subgroup, the projection onto the diagonal exhibits the
trivial torus bundle as induced by the trivial Borel bundle, constant maps do not, and left
multiplication by the torus is no automorphism in the fibre over a fixed torus bundle.  Over the
dual numbers a map that is equivariant for the torus and not invariant under the unipotent radical
exhibits nothing.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfPoint HopfAlgebra.BorelTorusSanity
open scoped TensorProduct MonObj

namespace HopfAlgebra.BunBorelSanity

section Trivial

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  (π : P.borelGroup ⟶ P.torusGroup) [IsMonHom π]
  [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
  [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom]
  (hT : P.torusInclusion ≫ π = 𝟙 _) (hN : P.radicalInclusion ≫ π = 1)
  {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y)

/-- The map of trivial torsors `(y, b) ↦ (q y, π b)`. -/
def trivialMap : (SchemeTorsor.trivial P.borelGroup Y').tot ⟶
    (SchemeTorsor.trivial P.torusGroup Y).tot :=
  lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ π)

include hT hN in
/-- A retraction of `T ⊆ B` that is trivial on `N` exhibits the trivial `T`-torsor as induced by the
trivial `B`-torsor. -/
theorem inducesTorusTorsor_trivial : BorelTorus.InducesTorusTorsor q
    (SchemeTorsor.trivial P.borelGroup Y') (SchemeTorsor.trivial P.torusGroup Y)
    (trivialMap π q) := by
  have h1 : lift (fst (Y' ⊗ P.borelGroup) P.torusGroup) (snd _ _ ≫ P.torusInclusion) ≫
      lift (fst (Y' ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ π) =
      lift (fst (Y' ⊗ P.borelGroup) P.torusGroup ≫ lift (fst Y' _ ≫ q) (snd Y' _ ≫ π)) (snd _ _) ≫
        lift (fst (Y ⊗ P.torusGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp, hT]
  have h2 : lift (fst (Y' ⊗ P.borelGroup) P.radicalGroup) (snd _ _ ≫ P.radicalInclusion) ≫
      lift (fst (Y' ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ π) =
      fst (Y' ⊗ P.borelGroup) P.radicalGroup ≫ lift (fst Y' _ ≫ q) (snd Y' _ ≫ π) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp, hN]
  exact ⟨lift_fst _ _, h1, h2⟩

/-- The map `(y, b) ↦ (q y, 1)` to the trivial `T`-torsor. -/
def constantMap : (SchemeTorsor.trivial P.borelGroup Y').tot ⟶
    (SchemeTorsor.trivial P.torusGroup Y).tot :=
  lift (fst Y' P.borelGroup ≫ q) 1

/-- If the torus has two different points over `Y'`, the constant map does not induce. -/
theorem not_inducesTorusTorsor_constantMap (t : Y' ⟶ P.torusGroup) (ht : t ≠ 1) :
    ¬ BorelTorus.InducesTorusTorsor q (SchemeTorsor.trivial P.borelGroup Y')
      (SchemeTorsor.trivial P.torusGroup Y) (constantMap q) := by
  intro h
  have h1 : lift (fst (Y' ⊗ P.borelGroup) P.torusGroup) (snd _ _ ≫ P.torusInclusion) ≫
      lift (fst (Y' ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y' P.borelGroup ≫ q) (1 : Y' ⊗ P.borelGroup ⟶ P.torusGroup) =
      lift (fst (Y' ⊗ P.borelGroup) P.torusGroup ≫
          lift (fst Y' _ ≫ q) (1 : Y' ⊗ P.borelGroup ⟶ P.torusGroup)) (snd _ _) ≫
        lift (fst (Y ⊗ P.torusGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) :=
    h.torus_equivariant
  have h2 := lift (lift (𝟙 Y') (1 : Y' ⟶ P.borelGroup)) t ≫= h1 =≫ snd Y P.torusGroup
  simp [MonObj.comp_mul] at h2
  exact ht h2.symm

/-- Left multiplication by `b : Y → B` on the trivial torsor. -/
def leftMul {Y : Over (Spec (CommRingCat.of k))} (b : Y ⟶ P.borelGroup) :
    SchemeTorsor.MapOver (𝟙 Y) (SchemeTorsor.trivial P.borelGroup Y)
      (SchemeTorsor.trivial P.borelGroup Y) :=
  SchemeTorsor.MapOver.ofIso (SchemeTorsor.isoMk
    ({hom := lift (fst Y P.borelGroup) ((fst Y P.borelGroup ≫ b) * snd Y P.borelGroup)
      inv := lift (fst Y P.borelGroup) ((fst Y P.borelGroup ≫ b⁻¹) * snd Y P.borelGroup)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc]
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc] } :
      Y ⊗ P.borelGroup ≅ Y ⊗ P.borelGroup)
    (lift_fst _ _) (by
      show lift (fst (Y ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
          lift (fst Y P.borelGroup) ((fst Y P.borelGroup ≫ b) * snd Y P.borelGroup) =
        lift (fst (Y ⊗ P.borelGroup) P.borelGroup ≫
            lift (fst Y P.borelGroup) ((fst Y P.borelGroup ≫ b) * snd Y P.borelGroup)) (snd _ _) ≫
          lift (fst (Y ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]))

include hT in
/-- Left multiplication by a non-trivial point of the torus does not commute with the map to the
`T`-torsor, so it is no automorphism in the fibre. -/
theorem leftMul_comp_trivialMap_ne (t : Y' ⟶ P.torusGroup) (ht : t ≠ 1) :
    (leftMul (t ≫ P.torusInclusion)).hom ≫ trivialMap π q ≠ trivialMap π q := by
  intro h
  have h1 : lift (fst Y' P.borelGroup)
      ((fst Y' P.borelGroup ≫ t ≫ P.torusInclusion) * snd Y' P.borelGroup) ≫
      lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ π) =
    lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ π) := h
  have h2 := lift (𝟙 Y') (1 : Y' ⟶ P.borelGroup) ≫= h1 =≫ snd Y P.torusGroup
  simp [MonObj.comp_mul, MonObj.mul_comp, MonObj.one_comp, hT] at h2
  exact ht h2

omit [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
  [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom] in
/-- A map that induces the `T`-torsor factors through the inverse image of it. -/
theorem exists_map_to_pullback {E : SchemeTorsor P.borelGroup Y'}
    {F : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ F.tot}
    (hi : BorelTorus.InducesTorusTorsor q E F h) :
    ∃ g : E.tot ⟶ (F.pullback q).tot,
      g ≫ F.pullbackFst q = h ∧ g ≫ (F.pullback q).proj = E.proj :=
  ⟨(F.isPullback_pullbackFst q).lift h E.proj hi.comp_proj, IsPullback.lift_fst _ _ _ _,
    IsPullback.lift_snd _ _ _ _⟩

omit [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
  [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom] in
/-- An object of `Bun_{N,P}` has an inverse image along every map of test schemes. -/
theorem exists_inverseImage {C : Over (Spec (CommRingCat.of k))}
    {F : SchemeTorsor P.torusGroup C} (a : P.BunFixedTorus C F)
    {S : Over (Spec (CommRingCat.of k))} (g : S ⟶ a.bundle.base) :
    ∃ (b : P.BunFixedTorus C F) (f : b ⟶ a) (h : b.bundle.base = S),
      (BorelTorus.BunFixedTorus.toBase).map f = eqToHom h ≫ g := by
  let E := a.bundle.torsor.pullback (C ◁ g)
  let m := SchemeTorsor.MapOver.ofPullback a.bundle.torsor (C ◁ g)
  refine ⟨⟨⟨S, E⟩, m.hom ≫ a.toFixed, ?_, ?_, ?_⟩, ⟨⟨g, m⟩, rfl⟩, rfl, ?_⟩
  rotate_left 3
  · rw [eqToHom_refl]
    exact (Category.id_comp g).symm
  · rw [Category.assoc, a.induces.comp_proj, reassoc_of% m.isPullback.w, whiskerLeft_fst]
  · have h := lift (fst E.tot P.torusGroup ≫ m.hom) (snd E.tot P.torusGroup) ≫=
      a.induces.torus_equivariant
    rw [reassoc_of% m.act_hom]
    simp only [E, comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc,
      Category.assoc] at h ⊢
    exact h
  · have h := lift (fst E.tot P.radicalGroup ≫ m.hom) (snd E.tot P.radicalGroup) ≫=
      a.induces.radical_invariant
    rw [reassoc_of% m.act_hom]
    simp only [E, comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc,
      Category.assoc] at h ⊢
    exact h

/-- A map that induces the `G`-torsor factors through the inverse image of it. -/
theorem exists_map_to_pullback_group {E : SchemeTorsor P.borelGroup Y'}
    {F : SchemeTorsor P.ambientGroup Y} {h : E.tot ⟶ F.tot}
    (hi : BorelTorus.InducesGroupTorsor q E F h) :
    ∃ g : E.tot ⟶ (F.pullback q).tot,
      g ≫ F.pullbackFst q = h ∧ g ≫ (F.pullback q).proj = E.proj :=
  ⟨(F.isPullback_pullbackFst q).lift h E.proj hi.comp_proj, IsPullback.lift_fst _ _ _ _,
    IsPullback.lift_snd _ _ _ _⟩

omit [IsAlgClosed k] [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
  [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom] in
/-- An equivariant map out of a torsor is determined by its composite with any map to the torsor
that lies over the base from a flat surjective source. -/
theorem equivariant_hom_ext {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y Z : Over S}
    (F : SchemeTorsor G Y) (act : Z ⊗ G ⟶ Z) {W : Over S} (π : W ⟶ Y) [Flat π.left]
    [Surjective π.left] (h : W ⟶ F.tot) (hh : h ≫ F.proj = π) {f f' : F.tot ⟶ Z}
    (hf : F.act ≫ f = lift (fst F.tot G ≫ f) (snd F.tot G) ≫ act)
    (hf' : F.act ≫ f' = lift (fst F.tot G ≫ f') (snd F.tot G) ≫ act)
    (e : h ≫ f = h ≫ f') : f = f' := by
  let p₁ := Limits.pullback.fst F.proj π
  let p₂ := Limits.pullback.snd F.proj π
  have hfl : Flat p₁.left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback F.proj π).flip.map (Over.forget S)) ‹Flat π.left›
  have hsu : Surjective p₁.left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback F.proj π).flip.map (Over.forget S)) ‹Surjective π.left›
  have : Epi p₁.left := Flat.epi_of_flat_of_surjective _
  have : Epi p₁ := (Over.forget S).epi_of_epi_map this
  let l := F.isPullback.lift p₁ (p₂ ≫ h) (by rw [Category.assoc, hh, Limits.pullback.condition])
  have h1 : l ≫ F.act = p₁ := F.isPullback.lift_fst _ _ _
  have h2 : l ≫ fst F.tot G = p₂ ≫ h := F.isPullback.lift_snd _ _ _
  rw [← cancel_epi p₁, ← h1, Category.assoc, Category.assoc, hf, hf', comp_lift_assoc,
    comp_lift_assoc, reassoc_of% h2, reassoc_of% h2, e]

end Trivial

section Spec

universe u

variable {k : Type u} [Field k] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- A map of algebras as a morphism of schemes over `k`. -/
abbrev specMap [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) :
    (Spec (.of B)).asOver (Spec (.of k)) ⟶ (Spec (.of A)).asOver (Spec (.of k)) :=
  (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver _

instance isMonHom_specMap [Bialgebra k A] [Bialgebra k B] (f : A →ₐc[k] B) :
    IsMonHom (specMap (f : A →ₐ[k] B)) :=
  ((bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom f).op).isMonHom_hom

theorem specMap_comp_specMap [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B)
    (g : B →ₐ[k] C) : specMap g ≫ specMap f = specMap (g.comp f) :=
  Over.OverMorphism.ext (Spec.map_comp _ _).symm

theorem specMap_id [Algebra k A] : specMap (AlgHom.id k A) = 𝟙 _ :=
  Over.OverMorphism.ext (Spec.map_id _)

/-- An affine scheme of finite type over a field is locally of finite presentation. -/
instance locallyOfFinitePresentation_spec [Algebra k A] [Algebra.FiniteType k A] :
    LocallyOfFinitePresentation ((Spec (.of A)).asOver (Spec (.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

theorem specMap_convOne [Bialgebra k A] [Algebra k B] :
    specMap (1 : WithConv (A →ₐ[k] B)).ofConv = 1 :=
  map_one (AlgebraicGeometry.Spec.mapMulEquiv (R := k) (S := A) (T := B))

variable [IsAlgClosed k] [HopfAlgebra k A] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The morphism `B → T` of a map of bialgebras. -/
def borelMap (P : BorelTorus k A X) (f : AddMonoidAlgebra k X →ₐc[k] A ⧸ P.borel) :
    P.borelGroup ⟶ P.torusGroup :=
  specMap (f : AddMonoidAlgebra k X →ₐ[k] A ⧸ P.borel)

instance isMonHom_borelMap (P : BorelTorus k A X) (f : AddMonoidAlgebra k X →ₐc[k] A ⧸ P.borel) :
    IsMonHom (borelMap P f) :=
  isMonHom_specMap f

/-- The trivial `G`-torsor is induced by the trivial `B`-torsor. -/
theorem inducesGroupTorsor_trivial {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : BorelTorus k H X}
    [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
    [Flat P.ambientGroup.hom] [LocallyOfFinitePresentation P.ambientGroup.hom]
    {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y) :
    BorelTorus.InducesGroupTorsor q (SchemeTorsor.trivial P.borelGroup Y')
      (SchemeTorsor.trivial P.ambientGroup Y)
      (lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ P.borelInclusion)) := by
  have : IsMonHom P.borelInclusion := isMonHom_specMap (k := k) (A := H) (B := H ⧸ P.borel)
    (Bialgebra.Quotient.mkBialgHom P.borel)
  refine ⟨lift_fst _ _, ?_⟩
  show lift (fst (Y' ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
      lift (fst Y' P.borelGroup ≫ q) (snd Y' P.borelGroup ≫ P.borelInclusion) =
    lift (fst (Y' ⊗ P.borelGroup) P.borelGroup ≫
        lift (fst Y' _ ≫ q) (snd Y' _ ≫ P.borelInclusion)) (snd _ _ ≫ P.borelInclusion) ≫
      lift (fst (Y ⊗ P.ambientGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp]

/-- The map `(y, b) ↦ (q y, 1)` of trivial torsors lies over `q` and is not equivariant, so it does not
exhibit the induced torsor, as soon as `B` has a point that is not the unit of `G`. -/
theorem not_inducesGroupTorsor_constantMap {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : BorelTorus k H X}
    [Flat P.borelGroup.hom] [LocallyOfFinitePresentation P.borelGroup.hom]
    [Flat P.ambientGroup.hom] [LocallyOfFinitePresentation P.ambientGroup.hom]
    {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y) (b : Y' ⟶ P.borelGroup)
    (hb : b ≫ P.borelInclusion ≠ 1) :
    ¬ BorelTorus.InducesGroupTorsor q (SchemeTorsor.trivial P.borelGroup Y')
      (SchemeTorsor.trivial P.ambientGroup Y) (lift (fst Y' P.borelGroup ≫ q) 1) := by
  intro h
  have h1 : lift (fst (Y' ⊗ P.borelGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y' P.borelGroup ≫ q) (1 : Y' ⊗ P.borelGroup ⟶ P.ambientGroup) =
      lift (fst (Y' ⊗ P.borelGroup) P.borelGroup ≫
          lift (fst Y' _ ≫ q) (1 : Y' ⊗ P.borelGroup ⟶ P.ambientGroup))
          (snd _ _ ≫ P.borelInclusion) ≫
        lift (fst (Y ⊗ P.ambientGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) :=
    h.equivariant
  have h2 := lift (lift (𝟙 Y') (1 : Y' ⟶ P.borelGroup)) b ≫= h1 =≫ snd Y P.ambientGroup
  simp [MonObj.comp_mul] at h2
  exact hb h2.symm

end Spec

open AddMonoidAlgebra (single lift_single comul_single)

variable (k : Type) [Field k] [IsAlgClosed k]

instance : (upper k).IsHopfIdeal k := inferInstanceAs ((glTwo k).borel.IsHopfIdeal k)

abbrev inv01 (i : Fin 2) : G k := 1 ⊗ₜ[k] (GLTwo.x (1 - i) (1 - i) * GLTwo.dinv : GLTwo k)

theorem diag_mul_inv (i : Fin 2) :
    ((1 : k) ⊗ₜ[k] GLTwo.x i i : G k) * inv01 k i - 1 ∈ upper k := by
  have key : (GLTwo.x i i * (GLTwo.x (1 - i) (1 - i) * GLTwo.dinv) - 1 : GLTwo k) ∈
      Ideal.span {(GLTwo.x 1 0 : GLTwo k)} := by
    refine Ideal.mem_span_singleton'.mpr ⟨GLTwo.x 0 1 * GLTwo.dinv, ?_⟩
    have h := GLTwo.det_mul_dinv (k := k)
    fin_cases i <;> simp <;> linear_combination -h
  have := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k) key
  rw [map_sub, map_one, Algebra.TensorProduct.includeRight_apply] at this
  rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem isUnit_diag (i : Fin 2) :
    IsUnit (Ideal.Quotient.mk (upper k) ((1 : k) ⊗ₜ[k] GLTwo.x i i)) := by
  refine ⟨⟨_, Ideal.Quotient.mk (upper k) (inv01 k i), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, ← map_one (Ideal.Quotient.mk (upper k))]
    exact Ideal.Quotient.eq.mpr (diag_mul_inv k i)
  · rw [← map_mul, ← map_one (Ideal.Quotient.mk (upper k)), mul_comm]
    exact Ideal.Quotient.eq.mpr (diag_mul_inv k i)

def diagUnit (i : Fin 2) : (G k ⧸ upper k)ˣ := (isUnit_diag k i).unit

theorem commute_diagUnit (a b : ℤ) :
    diagUnit k 0 ^ a * diagUnit k 1 ^ b = diagUnit k 1 ^ b * diagUnit k 0 ^ a := by
  have h : Commute (diagUnit k 0) (diagUnit k 1) := Units.ext (by
    simp only [Units.val_mul, diagUnit, IsUnit.unit_spec, ← map_mul, mul_comm])
  exact (h.zpow_zpow a b).eq

def diagChar : Multiplicative (ℤ × ℤ) →* G k ⧸ upper k :=
  (Units.coeHom _).comp
    { toFun := fun p => diagUnit k 0 ^ p.toAdd.1 * diagUnit k 1 ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p q => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_assoc, ← mul_assoc (diagUnit k 0 ^ q.toAdd.1),
          commute_diagUnit, mul_assoc, mul_assoc] }

abbrev diagCoord (i : Fin 2) : G k ⧸ upper k := Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] GLTwo.x i i)

theorem offDiag_eq_zero : (Ideal.Quotient.mk (upper k) ((1 : k) ⊗ₜ[k] GLTwo.x 1 0)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))

def projAlg : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] G k ⧸ upper k :=
  AddMonoidAlgebra.lift k _ _ (diagChar k)

theorem projAlg_e (i : Fin 2) : projAlg k (single (e i) 1) = diagCoord k i := by
  fin_cases i <;> simp [projAlg, lift_single, diagChar, e, diagUnit]

theorem ext_e {A : Type} [Semiring A] [Algebra k A] {f g : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] A}
    (h : ∀ i, f (single (e i) 1) = g (single (e i) 1)) : f = g := by
  have key : ((AddMonoidAlgebra.lift k A _).symm f).toHomUnits =
      ((AddMonoidAlgebra.lift k A _).symm g).toHomUnits := by
    have h0 := h 0
    have h1 := h 1
    refine MonoidHom.ext fun p => ?_
    have hp : p = Multiplicative.ofAdd (e 0) ^ p.toAdd.1 * Multiplicative.ofAdd (e 1) ^ p.toAdd.2 := by
      apply Multiplicative.toAdd.injective
      simp [e]
    rw [hp, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
    congr 2
    · exact Units.ext (by simpa [MonoidHom.toHomUnits] using h0)
    · exact Units.ext (by simpa [MonoidHom.toHomUnits] using h1)
  apply (AddMonoidAlgebra.lift k A _).symm.injective
  ext p
  exact congrArg Units.val (DFunLike.congr_fun key p)

def projection : AddMonoidAlgebra k (ℤ × ℤ) →ₐc[k] G k ⧸ upper k :=
  BialgHom.ofAlgHom (projAlg k)
    (ext_e k fun i => by
      simp [projAlg_e, GLTwo.counit_x])
    (by
      refine ext_e k fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      rw [projAlg_e, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single, diagCoord,
        Bialgebra.Quotient.comul_mk, GLTwo.comul_one_tmul_x]
      fin_cases i <;> simp [Fin.sum_univ_two, offDiag_eq_zero, projAlg_e])

/-- The projection `B → T` of upper triangular matrices onto their diagonal. -/
abbrev projHom : (glTwo k).borelGroup ⟶ (glTwo k).torusGroup :=
  borelMap (glTwo k) (projection k)

theorem torusInclusion_projHom : (glTwo k).torusInclusion ≫ projHom k = 𝟙 _ := by
  have h : (Ideal.Quotient.liftₐ (upper k) (diagAlgHom k) (glTwo k).borel_le_ker_torus).comp
      (projection k : _ →ₐ[k] G k ⧸ upper k) = AlgHom.id k _ := ext_e k fun i => by
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    refine (congrArg _ (projAlg_e k i)).trans ?_
    refine (Ideal.Quotient.lift_mk (upper k) (diagAlgHom k).toRingHom _).trans ?_
    refine (diagAlgHom_x k i i).trans ?_
    simp [diagEntry]
  refine (specMap_comp_specMap _ _).trans ?_
  exact (congrArg specMap h).trans specMap_id

theorem radicalInclusion_projHom : (glTwo k).radicalInclusion ≫ projHom k = 1 := by
  have h : (Ideal.Quotient.factorₐ k (glTwo k).isUnipotentRadical.1.1).comp
      (projection k : _ →ₐ[k] G k ⧸ upper k) =
      (1 : WithConv (AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] G k ⧸ (glTwo k).radical)).ofConv :=
    ext_e k fun i => by
      refine (congrArg _ (projAlg_e k i)).trans ?_
      rw [AlgHom.convOne_def]
      show Ideal.Quotient.mk (upperUnipotent k) ((1 : k) ⊗ₜ[k] GLTwo.x i i) = _
      have hm : ((1 : k) ⊗ₜ[k] (GLTwo.x i i - 1 : GLTwo k) : G k) ∈ upperUnipotent k :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by fin_cases i <;> simp))
      rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def] at hm
      rw [Ideal.Quotient.eq.mpr hm, map_one]
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single,
        CommSemiring.counit_apply, map_one]
      rfl
  refine (specMap_comp_specMap _ _).trans ?_
  exact (congrArg specMap h).trans specMap_convOne

/-- The trivial bundle is an object of `Bun_{N,P}` of `GL₂` for the trivial `T`-torsor. -/
def trivialFixedTorus (C S : Over (Spec (CommRingCat.of k))) :
    (glTwo k).BunFixedTorus C (SchemeTorsor.trivial (glTwo k).torusGroup C) where
  bundle := ⟨S, SchemeTorsor.trivial (glTwo k).borelGroup (C ⊗ S)⟩
  toFixed := trivialMap (projHom k) (fst C S)
  induces := @inducesTorusTorsor_trivial _ _ _ _ _ _ _ _ _ _ _ (projHom k)
    (isMonHom_borelMap (glTwo k) (projection k)) _ _ _ _ (torusInclusion_projHom k) (radicalInclusion_projHom k) _ _ (fst C S)

/-- A point of the torus of `GL₂` different from its inverse. -/
theorem exists_torusPoint_ne_inv :
    ∃ t : (Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)) ⟶ (glTwo k).torusGroup,
      t ≠ t⁻¹ ∧ t ≠ 1 := by
  obtain ⟨c, hc0, hc⟩ := MatrixTwo.exists_ne_zero_sq_ne_one k
  let s : Multiplicative (ℤ × ℤ) →* k :=
    (Units.coeHom k).comp
      { toFun := fun p => Units.mk0 c hc0 ^ p.toAdd.1
        map_one' := by simp
        map_mul' := fun p q => by simp [zpow_add] }
  let f : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] k := AddMonoidAlgebra.lift k k _ s
  have hf : f (single ((1 : ℤ), (0 : ℤ)) 1) = c := by simp [f, s]
  have hne : WithConv.toConv f * WithConv.toConv f ≠ 1 := fun h => by
    have := congrArg (fun g : WithConv (AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] k) =>
      g.ofConv (single ((1 : ℤ), (0 : ℤ)) 1)) h
    simp [AlgHom.convMul_apply, AlgHom.convOne_def, hf] at this
    exact hc (by rw [sq, this])
  refine ⟨AlgebraicGeometry.Spec.mapMulEquiv (WithConv.toConv f), fun h => hne ?_, fun h => hne ?_⟩
  · apply AlgebraicGeometry.Spec.mapMulEquiv.injective
    rw [map_mul, map_one]
    conv_lhs => arg 2; rw [h]
    exact mul_inv_cancel _
  · apply AlgebraicGeometry.Spec.mapMulEquiv.injective
    rw [map_mul, map_one, h, mul_one]

/-- The trivial bundles of `GL₂` give the induced torsor through the projection. -/
theorem inducesTorusTorsor_glTwo {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y) :
    BorelTorus.InducesTorusTorsor q (SchemeTorsor.trivial (glTwo k).borelGroup Y')
      (SchemeTorsor.trivial (glTwo k).torusGroup Y) (trivialMap (projHom k) q) :=
  @inducesTorusTorsor_trivial _ _ _ _ _ _ _ _ _ _ _ (projHom k)
    (isMonHom_borelMap (glTwo k) (projection k)) _ _ _ _ (torusInclusion_projHom k)
    (radicalInclusion_projHom k) _ _ q

/-- For `GL₂` over a point the constant map is not equivariant for the torus. -/
theorem not_inducesTorusTorsor_glTwo :
    ¬ BorelTorus.InducesTorusTorsor (𝟙 ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))))
      (SchemeTorsor.trivial (glTwo k).borelGroup _) (SchemeTorsor.trivial (glTwo k).torusGroup _)
      (constantMap (P := glTwo k) (𝟙 _)) := by
  obtain ⟨t, -, ht⟩ := exists_torusPoint_ne_inv k
  exact not_inducesTorusTorsor_constantMap _ t ht

/-- **Equivariance for the torus does not suffice.**  Over the dual numbers a map from the trivial
bundle of the upper triangular matrices to the trivial bundle of the diagonal torus lies over the
base and is equivariant for the torus, but exhibits nothing, as it is not invariant under the
unipotent radical. -/
theorem exists_torusEquivariant_not_inducesTorusTorsor :
    let Y := (Spec (.of (DualNumber k))).asOver (Spec (.of k))
    let E := SchemeTorsor.trivial (glTwo k).borelGroup Y
    let F := SchemeTorsor.trivial (glTwo k).torusGroup Y
    ∃ h : E.tot ⟶ F.tot, h ≫ F.proj = E.proj ≫ 𝟙 Y ∧
      lift (fst _ _) (snd _ _ ≫ (glTwo k).torusInclusion) ≫ E.act ≫ h =
        lift (fst _ _ ≫ h) (snd _ _) ≫ F.act ∧
      ¬ BorelTorus.InducesTorusTorsor (𝟙 Y) E F h :=
  have : IsMonHom (projHom k) := isMonHom_borelMap (glTwo k) (projection k)
  FurtherNotions.BorelBundle.exists_torus_equivariant_not_inducesTorusTorsor (projHom k)
    (torusInclusion_projHom k) (radicalInclusion_projHom k)
    (FurtherNotions.BorelBundle.radicalInclusion_glTwo_ne_one k)

/-- The inclusion exhibits the trivial `GL₂`-bundle as induced by the trivial bundle for the upper
triangular matrices. -/
theorem inducesGroupTorsor_glTwo {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y) :
    BorelTorus.InducesGroupTorsor q (SchemeTorsor.trivial (glTwo k).borelGroup Y')
      (SchemeTorsor.trivial (glTwo k).ambientGroup Y)
      (lift (fst Y' (glTwo k).borelGroup ≫ q)
        (snd Y' (glTwo k).borelGroup ≫ (glTwo k).borelInclusion)) :=
  inducesGroupTorsor_trivial q

/-- For `GL₂` over a point the constant map lies over the identity of the point and is not equivariant. -/
theorem not_inducesGroupTorsor_glTwo :
    ¬ BorelTorus.InducesGroupTorsor (𝟙 ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))))
      (SchemeTorsor.trivial (glTwo k).borelGroup _) (SchemeTorsor.trivial (glTwo k).ambientGroup _)
      (lift (fst _ (glTwo k).borelGroup ≫ 𝟙 _) 1) := by
  obtain ⟨t, -, ht⟩ := exists_torusPoint_ne_inv k
  have : IsMonHom (glTwo k).borelInclusion :=
    isMonHom_specMap (k := k) (A := G k) (B := G k ⧸ (glTwo k).borel)
      (Bialgebra.Quotient.mkBialgHom (glTwo k).borel)
  have : IsMonHom (projHom k) := isMonHom_borelMap (glTwo k) (projection k)
  have : IsClosedImmersion (glTwo k).borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Mono (glTwo k).borelInclusion := Over.mono_of_mono_left _
  refine not_inducesGroupTorsor_constantMap _ (t ≫ (glTwo k).torusInclusion) fun h => ht ?_
  have h1 : t ≫ (glTwo k).torusInclusion = 1 :=
    (cancel_mono (glTwo k).borelInclusion).1 (h.trans (MonObj.one_comp _).symm)
  have h2 := congrArg (· ≫ projHom k) h1
  simpa [torusInclusion_projHom] using h2

/-- The trivial bundle with both induced trivial bundles. -/
def trivialInduced (C S : Over (Spec (CommRingCat.of k))) : (glTwo k).BunInduced C where
  bundle := ⟨S, SchemeTorsor.trivial (glTwo k).borelGroup (C ⊗ S)⟩
  torusTorsor := SchemeTorsor.trivial (glTwo k).torusGroup (C ⊗ S)
  toTorus := trivialMap (projHom k) (𝟙 _)
  inducesTorus := inducesTorusTorsor_glTwo k _
  groupTorsor := SchemeTorsor.trivial (glTwo k).ambientGroup (C ⊗ S)
  toGroup := lift (fst (C ⊗ S) (glTwo k).borelGroup ≫ 𝟙 _)
    (snd (C ⊗ S) (glTwo k).borelGroup ≫ (glTwo k).borelInclusion)
  inducesGroup := inducesGroupTorsor_trivial (P := glTwo k) (𝟙 _)

/-- A map of test schemes gives a map of trivial bundles with their induced bundles. -/
def trivialInducedMap {C S' S : Over (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    trivialInduced k C S' ⟶ trivialInduced k C S where
  bundle := BunSanity.trivialFamilyMap g
  torus := BunSanity.trivialFamilyMap g
  group := BunSanity.trivialFamilyMap g
  torus_base := rfl
  group_base := rfl
  hom_toTorus := by
    show lift (fst (C ⊗ S') (glTwo k).borelGroup ≫ (C ◁ g)) (snd _ _) ≫
        lift (fst (C ⊗ S) _ ≫ 𝟙 _) (snd (C ⊗ S) _ ≫ projHom k) =
      lift (fst (C ⊗ S') _ ≫ 𝟙 _) (snd (C ⊗ S') _ ≫ projHom k) ≫
        lift (fst (C ⊗ S') (glTwo k).torusGroup ≫ (C ◁ g)) (snd _ _)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  hom_toGroup := by
    show lift (fst (C ⊗ S') (glTwo k).borelGroup ≫ (C ◁ g)) (snd _ _) ≫
        lift (fst (C ⊗ S) _ ≫ 𝟙 _) (snd (C ⊗ S) _ ≫ (glTwo k).borelInclusion) =
      lift (fst (C ⊗ S') _ ≫ 𝟙 _) (snd (C ⊗ S') _ ≫ (glTwo k).borelInclusion) ≫
        lift (fst (C ⊗ S') (glTwo k).ambientGroup ≫ (C ◁ g)) (snd _ _)
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The `T`-bundle of the trivial `B`-bundle is trivial, compatibly with base change. -/
theorem toBunTorus_map_trivialInducedMap {C S' S : Over (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    (BorelTorus.BunInduced.toBunTorus).map (trivialInducedMap k (C := C) g) =
      (BunSanity.trivialFamilyMap g :
        (BunSanity.trivialFamily S' : Bun C (glTwo k).torusGroup) ⟶ BunSanity.trivialFamily S) :=
  rfl

/-- The `G`-bundle of the trivial `B`-bundle is trivial, compatibly with base change. -/
theorem toBunGroup_map_trivialInducedMap {C S' S : Over (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    (BorelTorus.BunInduced.toBunGroup).map (trivialInducedMap k (C := C) g) =
      (BunSanity.trivialFamilyMap g :
        (BunSanity.trivialFamily S' : Bun C (glTwo k).ambientGroup) ⟶ BunSanity.trivialFamily S) :=
  rfl

/-- A map of induced bundles is determined by the map of `B`-bundles. -/
theorem hom_ext_of_bundle {H : Type} [CommRing H] [HopfAlgebra k H] {X : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
    {C : Over (Spec (CommRingCat.of k))} {a b : P.BunInduced C}
    (f f' : BorelTorus.BunInduced.Hom a b) (h : f.bundle = f'.bundle) : f = f' := by
  have hfl := a.bundle.torsor.flat
  have hsu := a.bundle.torsor.surjective
  refine BorelTorus.BunInduced.Hom.ext h (Bun.Hom.ext' ?_ ?_) (Bun.Hom.ext' ?_ ?_)
  · rw [f.torus_base, f'.torus_base, h]
  · exact equivariant_hom_ext a.torusTorsor b.torusTorsor.act a.bundle.torsor.proj a.toTorus
      (a.inducesTorus.comp_proj.trans (Category.comp_id _)) f.torus.map.act_hom f'.torus.map.act_hom
      (by rw [← f.hom_toTorus, ← f'.hom_toTorus, h])
  · rw [f.group_base, f'.group_base, h]
  · exact equivariant_hom_ext a.groupTorsor b.groupTorsor.act a.bundle.torsor.proj a.toGroup
      (a.inducesGroup.comp_proj.trans (Category.comp_id _)) f.group.map.act_hom f'.group.map.act_hom
      (by rw [← f.hom_toGroup, ← f'.hom_toGroup, h])

/-- The maps of induced bundles agree after the maps from the `B`-bundle when those do. -/
theorem hom_bundle_determines {H : Type} [CommRing H] [HopfAlgebra k H] {X : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
    {C : Over (Spec (CommRingCat.of k))} {a b : P.BunInduced C}
    (f f' : BorelTorus.BunInduced.Hom a b) (h : f.bundle = f'.bundle) :
    a.toTorus ≫ f.torus.map.hom = a.toTorus ≫ f'.torus.map.hom ∧
      a.toGroup ≫ f.group.map.hom = a.toGroup ≫ f'.group.map.hom := by
  rw [← f.hom_toTorus, ← f'.hom_toTorus, ← f.hom_toGroup, ← f'.hom_toGroup, h]
  exact ⟨rfl, rfl⟩

/-- When the Borel subgroup is its maximal torus, the fibre over a fixed torus bundle is discrete:
an endomorphism over the identity of the test scheme is the identity. -/
theorem fixedTorus_end_eq_id {H : Type} [CommRing H] [HopfAlgebra k H] {X : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
    (π : P.borelGroup ⟶ P.torusGroup) (hπ : π ≫ P.torusInclusion = 𝟙 _) [IsMonHom P.torusInclusion]
    {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
    {a : P.BunFixedTorus C F} (f : a ⟶ a) (hf : f.bundle.base = 𝟙 _) : f = 𝟙 a := by
  have hp : f.bundle.map.hom ≫ a.bundle.torsor.proj = 𝟙 a.bundle.torsor.tot ≫ a.bundle.torsor.proj := by
    rw [f.bundle.map.isPullback.w, hf]
    simp
  let l := a.bundle.torsor.isPullback.lift f.bundle.map.hom (𝟙 _) hp
  let u : a.bundle.torsor.tot ⟶ P.borelGroup := l ≫ snd _ _
  have hl : lift (𝟙 a.bundle.torsor.tot) u = l :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [l, a.bundle.torsor.isPullback.lift_snd]) (by simp [u])
  have hu : lift (𝟙 a.bundle.torsor.tot) u ≫ a.bundle.torsor.act = f.bundle.map.hom := by
    rw [hl]; exact a.bundle.torsor.isPullback.lift_fst _ _ _
  have h1 := lift (𝟙 a.bundle.torsor.tot) (u ≫ π) ≫= a.induces.torus_equivariant
  simp only [comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    Category.id_comp, hπ, Category.comp_id] at h1
  rw [show lift (𝟙 _) u ≫ a.bundle.torsor.act ≫ a.toFixed = a.toFixed from
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.toFixed) hu).trans f.hom_toFixed)] at h1
  have h2 : lift a.toFixed (u ≫ π) = lift a.toFixed 1 :=
    F.isPullback.hom_ext (h1.symm.trans (F.action.act_one_point _).symm) (by simp)
  have h3 : u = 1 := by
    calc u = (u ≫ π) ≫ P.torusInclusion := by rw [Category.assoc, hπ, Category.comp_id]
      _ = (1 : a.bundle.torsor.tot ⟶ P.torusGroup) ≫ P.torusInclusion := by
        rw [show u ≫ π = 1 by simpa using congrArg (· ≫ snd _ _) h2]
      _ = 1 := MonObj.one_comp _
  exact BorelTorus.BunFixedTorus.Hom.ext (Bun.Hom.ext' hf
    (hu.symm.trans (by rw [h3]; exact a.bundle.torsor.action.act_one_point _)))

/-- Left multiplication by a non-trivial point of the torus is no automorphism in `Bun_{N,P}`. -/
theorem fixedTorus_hom_ne_leftMul (C S : Over (Spec (CommRingCat.of k)))
    (t : C ⊗ S ⟶ (glTwo k).torusGroup) (ht : t ≠ 1)
    (f : trivialFixedTorus k C S ⟶ trivialFixedTorus k C S) :
    f.bundle.map.hom ≠ (leftMul (P := glTwo k) (t ≫ (glTwo k).torusInclusion)).hom := fun h =>
  @leftMul_comp_trivialMap_ne _ _ _ _ _ _ _ _ _ _ _ (projHom k)
    (isMonHom_borelMap (glTwo k) (projection k)) _ _ _ _ (torusInclusion_projHom k) _ _ (fst C S)
    t ht ((congrArg (· ≫ trivialMap (projHom k) (fst C S)) h).symm.trans f.hom_toFixed)

open ClassicalLanglands.MultiplicativeGroup in
/-- For the multiplicative group, where `B = T`, the identity exhibits the trivial torus bundle as
induced by the trivial Borel bundle. -/
theorem inducesTorusTorsor_multiplicativeGroup (k : Type) [Field k] [IsAlgClosed k]
    {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y) :
    BorelTorus.InducesTorusTorsor q (SchemeTorsor.trivial (borelTorus k).borelGroup Y')
      (SchemeTorsor.trivial (borelTorus k).torusGroup Y)
      (lift (fst Y' (borelTorus k).borelGroup ≫ q) (snd Y' (borelTorus k).borelGroup ≫
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mkₐ k (borelTorus k).borel).toRingHom)).asOver _)) := by
  let f := Bialgebra.Quotient.mkBialgHom (R := k) (borelTorus k).borel
  have hT : (borelTorus k).torusInclusion ≫ borelMap (borelTorus k) f = 𝟙 _ :=
    (specMap_comp_specMap _ _).trans ((congrArg specMap (AlgHom.ext fun c => rfl)).trans specMap_id)
  have hN : (borelTorus k).radicalInclusion ≫ borelMap (borelTorus k) f = 1 := by
    refine (specMap_comp_specMap _ _).trans ((congrArg specMap ?_).trans specMap_convOne)
    refine AlgHom.ext fun c => ?_
    rw [AlgHom.convOne_def, WithConv.ofConv_toConv]
    refine Ideal.Quotient.eq.mpr ?_
    show Bialgebra.counitAlgHom k _ (c - algebraMap k _ (Bialgebra.counitAlgHom k _ c)) = 0
    simp
  exact @inducesTorusTorsor_trivial _ _ _ _ _ _ _ _ _ _ _ (borelMap (borelTorus k) f)
    (isMonHom_borelMap (borelTorus k) f) _ _ _ _ hT hN _ _ q

open ClassicalLanglands.MultiplicativeGroup in
/-- A map to the trivial torus bundle over `q` induces over no other map of bases. -/
theorem not_inducesTorusTorsor_of_ne (k : Type) [Field k] [IsAlgClosed k]
    {Y Y' : Over (Spec (CommRingCat.of k))} {q q' : Y' ⟶ Y} (hq : q ≠ q') :
    ¬ BorelTorus.InducesTorusTorsor q' (SchemeTorsor.trivial (borelTorus k).borelGroup Y')
      (SchemeTorsor.trivial (borelTorus k).torusGroup Y)
      (lift (fst Y' (borelTorus k).borelGroup ≫ q) (snd Y' (borelTorus k).borelGroup ≫
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mkₐ k (borelTorus k).borel).toRingHom)).asOver _)) := fun h => by
  have h1 : lift (fst Y' (borelTorus k).borelGroup ≫ q) _ ≫ fst Y (borelTorus k).torusGroup =
      fst Y' (borelTorus k).borelGroup ≫ q' := h.comp_proj
  have h2 := lift (𝟙 Y') (1 : Y' ⟶ (borelTorus k).borelGroup) ≫= ((lift_fst _ _).symm.trans h1)
  exact hq (by simpa using h2)

open ClassicalLanglands.MultiplicativeGroup in
/-- A map to the trivial `G`-bundle over `q` induces over no other map of bases. -/
theorem not_inducesGroupTorsor_of_ne (k : Type) [Field k] [IsAlgClosed k]
    {Y Y' : Over (Spec (CommRingCat.of k))} {q q' : Y' ⟶ Y} (hq : q ≠ q') :
    ¬ BorelTorus.InducesGroupTorsor q' (SchemeTorsor.trivial (borelTorus k).borelGroup Y')
      (SchemeTorsor.trivial (borelTorus k).ambientGroup Y)
      (lift (fst Y' (borelTorus k).borelGroup ≫ q)
        (snd Y' (borelTorus k).borelGroup ≫ (borelTorus k).borelInclusion)) := fun h => by
  have h1 : lift (fst Y' (borelTorus k).borelGroup ≫ q) _ ≫ fst Y (borelTorus k).ambientGroup =
      fst Y' (borelTorus k).borelGroup ≫ q' := h.comp_proj
  have h2 := lift (𝟙 Y') (1 : Y' ⟶ (borelTorus k).borelGroup) ≫= ((lift_fst _ _).symm.trans h1)
  exact hq (by simpa using h2)

open ClassicalLanglands.MultiplicativeGroup in
/-- For the multiplicative group over a point the constant map lies over the identity of the point
and is not equivariant. -/
theorem not_inducesGroupTorsor_multiplicativeGroup (k : Type) [Field k] [IsAlgClosed k] :
    ¬ BorelTorus.InducesGroupTorsor (𝟙 ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))))
      (SchemeTorsor.trivial (borelTorus k).borelGroup _)
      (SchemeTorsor.trivial (borelTorus k).ambientGroup _)
      (lift (fst _ (borelTorus k).borelGroup ≫ 𝟙 _) 1) := by
  obtain ⟨c, hc0, hc⟩ := MatrixTwo.exists_ne_zero_sq_ne_one k
  let f : AddMonoidAlgebra k ℤ →ₐ[k] k :=
    AddMonoidAlgebra.lift k k _ ((Units.coeHom k).comp (zpowersHom kˣ (Units.mk0 c hc0)))
  have hf : f (single (1 : ℤ) 1) = c := (lift_single _ _ _).trans (by simp)
  have hi : (borelTorus k).torusInclusion ≫ (borelTorus k).borelInclusion = 𝟙 _ :=
    (specMap_comp_specMap _ _).trans ((congrArg specMap (AlgHom.ext fun c => rfl)).trans specMap_id)
  refine not_inducesGroupTorsor_constantMap _ (specMap f ≫ (borelTorus k).torusInclusion) fun h => hc ?_
  rw [Category.assoc, hi, Category.comp_id] at h
  have h1 := AlgebraicGeometry.Spec.mapMulEquiv.injective
    (a₁ := WithConv.toConv f) (a₂ := 1) (h.trans (map_one _).symm)
  have h2 : f (single (1 : ℤ) 1) = 1 := (congrArg (fun g : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k) =>
    g.ofConv (single (1 : ℤ) 1)) h1).trans (by simp [AlgHom.convOne_def])
  rw [← hf, h2, one_pow]

open ClassicalLanglands.MultiplicativeGroup in
/-- Over every test scheme `S` lies an object of the fibre at the trivial torus bundle of the
multiplicative group. -/
theorem exists_fixedTorus_over (k : Type) [Field k] [IsAlgClosed k]
    (C S : Over (Spec (CommRingCat.of k))) :
    ∃ a : (borelTorus k).BunFixedTorus C (SchemeTorsor.trivial (borelTorus k).torusGroup C),
      BorelTorus.BunFixedTorus.toBase.obj a = S :=
  ⟨{ bundle := ⟨S, SchemeTorsor.trivial (borelTorus k).borelGroup (C ⊗ S)⟩
     toFixed := lift (fst (C ⊗ S) _ ≫ fst C S) (snd (C ⊗ S) _ ≫
       (Spec.map (CommRingCat.ofHom
         (Ideal.Quotient.mkₐ k (borelTorus k).borel).toRingHom)).asOver _)
     induces := inducesTorusTorsor_multiplicativeGroup k (fst C S) }, rfl⟩

open ClassicalLanglands.MultiplicativeGroup in
/-- For the multiplicative group every test scheme is that of the `T`-bundle induced by some
`B`-bundle, so `toBunTorus` is a map over test schemes. -/
theorem exists_toBunTorus_over (k : Type) [Field k] [IsAlgClosed k]
    (C S : Over (Spec (CommRingCat.of k))) :
    ∃ a : (borelTorus k).BunInduced C,
      ((BorelTorus.BunInduced.toBunTorus (P := borelTorus k) (C := C)).obj a).base = S :=
  ⟨{ bundle := ⟨S, SchemeTorsor.trivial (borelTorus k).borelGroup (C ⊗ S)⟩
     torusTorsor := SchemeTorsor.trivial (borelTorus k).torusGroup (C ⊗ S)
     toTorus := lift (fst (C ⊗ S) _ ≫ 𝟙 _) (snd (C ⊗ S) _ ≫
       (Spec.map (CommRingCat.ofHom
         (Ideal.Quotient.mkₐ k (borelTorus k).borel).toRingHom)).asOver _)
     inducesTorus := inducesTorusTorsor_multiplicativeGroup k (𝟙 _)
     groupTorsor := SchemeTorsor.trivial (borelTorus k).ambientGroup (C ⊗ S)
     toGroup := lift (fst (C ⊗ S) _ ≫ 𝟙 _) (snd (C ⊗ S) _ ≫ (borelTorus k).borelInclusion)
     inducesGroup := inducesGroupTorsor_trivial (P := borelTorus k) (𝟙 _) }, rfl⟩

open ClassicalLanglands.MultiplicativeGroup in
/-- For the multiplicative group every test scheme is that of the `G`-bundle induced by some
`B`-bundle, so `toBunGroup` is a map over test schemes. -/
theorem exists_toBunGroup_over (k : Type) [Field k] [IsAlgClosed k]
    (C S : Over (Spec (CommRingCat.of k))) :
    ∃ a : (borelTorus k).BunInduced C,
      ((BorelTorus.BunInduced.toBunGroup (P := borelTorus k) (C := C)).obj a).base = S :=
  ⟨{ bundle := ⟨S, SchemeTorsor.trivial (borelTorus k).borelGroup (C ⊗ S)⟩
     torusTorsor := SchemeTorsor.trivial (borelTorus k).torusGroup (C ⊗ S)
     toTorus := lift (fst (C ⊗ S) _ ≫ 𝟙 _) (snd (C ⊗ S) _ ≫
       (Spec.map (CommRingCat.ofHom
         (Ideal.Quotient.mkₐ k (borelTorus k).borel).toRingHom)).asOver _)
     inducesTorus := inducesTorusTorsor_multiplicativeGroup k (𝟙 _)
     groupTorsor := SchemeTorsor.trivial (borelTorus k).ambientGroup (C ⊗ S)
     toGroup := lift (fst (C ⊗ S) _ ≫ 𝟙 _) (snd (C ⊗ S) _ ≫ (borelTorus k).borelInclusion)
     inducesGroup := inducesGroupTorsor_trivial (P := borelTorus k) (𝟙 _) }, rfl⟩

/-- The trivial bundle on `C × S` lies over `S`. -/
theorem toBase_trivialFixedTorus (k : Type) [Field k] [IsAlgClosed k]
    (C S : Over (Spec (CommRingCat.of k))) :
    (BorelTorus.BunFixedTorus.toBase).obj (trivialFixedTorus k C S) = S :=
  rfl

universe v in
/-- For a reductive group a map of `B`-bundles lifts in one way to the objects with their induced
bundles, so forgetting these is fully faithful. -/
theorem existsUnique_bunInduced_hom {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {H : Type v}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Type v} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
    (hG : IsReductive k H) {C : Over (Spec (CommRingCat.of k))} {a b : P.BunInduced C}
    (φ : a.bundle ⟶ b.bundle) : ∃! f : a ⟶ b, f.bundle = φ := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  exact BorelTorus.existsUnique_bunInduced_lift hinj hr φ

universe v in
/-- **Induced bundles always exist**: for a reductive group forgetting them is an equivalence with
`Bun_B`. -/
theorem isEquivalence_toBorel {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {H : Type v}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Type v} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
    (hG : IsReductive k H) (C : Over (Spec (CommRingCat.of k))) :
    (BorelTorus.BunInduced.toBorel : P.BunInduced C ⥤ _).IsEquivalence :=
  BorelTorus.isEquivalence_toBorel_of_isReductive hG

universe v in
/-- **Maps that exhibit induced torsors are equivariant maps.**  For a reductive group there is a
homomorphism `B → T` that is the identity on `T` and trivial on `N`, and a map from a `B`-torsor to
a `T`-torsor exhibits the induced torsor exactly when it is equivariant along this homomorphism. -/
theorem exists_projection_inducesTorusTorsor_iff {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type v} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : BorelTorus k H X} (hG : IsReductive k H) :
    ∃ π : P.borelGroup ⟶ P.torusGroup, IsMonHom π ∧ P.torusInclusion ≫ π = 𝟙 _ ∧
      P.radicalInclusion ≫ π = 1 ∧ ∀ {Y Y' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y)
        (E : SchemeTorsor P.borelGroup Y') (F : SchemeTorsor P.torusGroup Y) (h : E.tot ⟶ F.tot),
        BorelTorus.InducesTorusTorsor q E F h ↔ h ≫ F.proj = E.proj ≫ q ∧
          E.act ≫ h = lift (fst E.tot _ ≫ h) (snd E.tot _ ≫ π) ≫ F.act := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  exact ⟨BorelTorus.borelProjection r, inferInstance, BorelTorus.torusInclusion_borelProjection hr,
    BorelTorus.radicalInclusion_borelProjection hr,
    fun _ _ _ _ => BorelTorus.inducesTorusTorsor_iff hinj hr⟩

end HopfAlgebra.BunBorelSanity

end
