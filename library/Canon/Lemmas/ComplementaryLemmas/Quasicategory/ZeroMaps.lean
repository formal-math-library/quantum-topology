import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.AbelianGroupLimits
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.PointedPullback
import Canon.Lemmas.SSet.NerveRightKanExtension
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# The zero maps of abelian groups in spaces

An abelian group in spaces has a contractible value at the zero lattice, since it preserves
finite products.  The zero maps from the zero lattice to the others therefore give a map from a
zero object to every abelian group in spaces, naturally in it.

See more: Lurie, *Elliptic cohomology I*, Section 1.2.

## Main definitions

* `ComplementaryLemmas.toAbelianGroups`: families of functors that preserve finite products.
* `ComplementaryLemmas.zeroMaps`: the zero maps.

## Main results

* `ComplementaryLemmas.isHomTerminal_app_zeroLattice`: the value at the zero lattice is contractible.
* `ComplementaryLemmas.preservesFiniteProducts_const_of_isHomTerminal`: constant functors at terminal
  objects preserve finite products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed InfinityCat

noncomputable section

namespace ComplementaryLemmas

section Terminal

variable {C D : SSet.{u}}

/-- A functor that preserves finite products carries final objects to final objects. -/
theorem isHomTerminal_app_of_preservesFiniteProducts {F : C ⟶ D}
    (hF : SSet.PreservesFiniteProducts F) {z : C _⦋0⦌} (hz : IsHomTerminal C z) :
    IsHomTerminal D (F.app _ z) := by
  have hE : IsInitial (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) :=
    SSet.Subcomplex.isInitialBot
  rw [isHomTerminal_iff_isHomInitial_op] at hz ⊢
  obtain ⟨c, hc⟩ := (coconeApex_bijective_of_isInitial hE (hE.to C.op)).2 (opObjEquiv.symm z)
  obtain ⟨c', hc', -, hcol⟩ := hF _ (hE.to C.op) c
    ((isColimitCocone_iff_isHomInitial_of_isInitial hE _ c).2 (hc.symm ▸ hz))
  have := (isColimitCocone_iff_isHomInitial_of_isInitial hE _ c').1 hcol
  rwa [hc', hc] at this

/-- The constant functor at a terminal object preserves finite products. -/
theorem preservesFiniteProducts_const_of_isHomTerminal [Quasicategory C] [Quasicategory D]
    {t : D _⦋0⦌} (ht : IsHomTerminal D t) :
    SSet.PreservesFiniteProducts (SSet.const t : C ⟶ D) := by
  refine preservesFiniteProducts_of_isFinalCone fun K _ _ h x _ _ => ?_
  have ht' : ∀ {Z : SSet.{u}} (z : Z _⦋0⦌), (SSet.const t : Z ⟶ D).app _ z = t := fun z =>
    SSet.const_app_vertex t z
  refine isFinalCone_of_isHomTerminal _ _ (by rwa [ht']) fun l => ?_
  rw [SSet.comp_const, SSet.comp_const, ht']
  exact ht

end Terminal

/-- A family of functors that preserve finite products, as a family of abelian groups in spaces. -/
def toAbelianGroups {T : SSet.{u + 1}}
    (f : T ⟶ (ihom (nerve AbLattice.{u}ᵒᵖ)).obj infinityCategoryOfSpaces.{u})
    (hf : ∀ t : T _⦋0⦌, SSet.PreservesFiniteProducts (homOfVertex (f.app _ t))) :
    T ⟶ abelianGroups.{u} :=
  Subcomplex.lift f (range_le_fullSubcomplex
    (P := {v | SSet.PreservesFiniteProducts (homOfVertex v)}) f hf)

/-- The family of abelian groups is the family of functors. -/
theorem toAbelianGroups_ι {T : SSet.{u + 1}}
    (f : T ⟶ (ihom (nerve AbLattice.{u}ᵒᵖ)).obj infinityCategoryOfSpaces.{u})
    (hf : ∀ t : T _⦋0⦌, SSet.PreservesFiniteProducts (homOfVertex (f.app _ t))) :
    toAbelianGroups f hf ≫ (abelianGroupObjects infinityCategoryOfSpaces.{u}).ι = f :=
  Subcomplex.lift_ι _ _

/-- The zero lattice. -/
def zeroLattice : AbLattice.{u} :=
  ⟨AddCommGrpCat.of PUnit.{u + 1}, 0, ⟨AddEquiv.ofUnique⟩⟩

/-- The maps from the zero lattice in the opposite of the category of lattices. -/
def fromZeroLattice :
    (Functor.const AbLattice.{u}ᵒᵖ).obj (op zeroLattice) ⟶ 𝟭 AbLattice.{u}ᵒᵖ where
  app L := Quiver.Hom.op (ObjectProperty.homMk 0)
  naturality L M f := by
    apply Quiver.Hom.unop_inj
    ext
    rfl

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- **The value of an abelian group in spaces at the zero lattice is contractible.** -/
theorem isHomTerminal_app_zeroLattice {F : nerve AbLattice.{u}ᵒᵖ ⟶ infinityCategoryOfSpaces.{u}}
    (hF : SSet.PreservesFiniteProducts F) :
    IsHomTerminal infinityCategoryOfSpaces.{u} (F.app _ (nerveEquiv.symm (op zeroLattice))) := by
  refine isHomTerminal_app_of_preservesFiniteProducts hF
    ((isHomTerminal_nerve_iff_isTerminal _).2 ⟨IsTerminal.ofUniqueHom
      (fun L => Quiver.Hom.op (ObjectProperty.homMk 0)) fun L f => ?_⟩)
  apply Quiver.Hom.unop_inj
  ext x
  obtain rfl : x = 0 := Subsingleton.elim (α := PUnit.{u + 1}) _ _
  exact f.unop.hom.hom.map_zero

/-- Restriction along the maps from the zero lattice, at both ends. -/
theorem lift_const_fromZeroLattice {E : SSet.{u + 1}} (G : nerve AbLattice.{u}ᵒᵖ ⟶ E) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ nerveHomotopy fromZeroLattice ≫ G =
        SSet.const (G.app _ (nerveEquiv.symm (op zeroLattice))) ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ nerveHomotopy fromZeroLattice ≫ G =
        G := by
  have h₀ := ι₀_nerveHomotopy fromZeroLattice.{u}
  have h₁ := ι₁_nerveHomotopy fromZeroLattice.{u}
  refine ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) h₀).trans ?_),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) h₁).trans (Category.id_comp G))⟩
  exact (congrArg (· ≫ G) (nerveMap_const _)).trans (SSet.const_comp _ _)

section restriction

variable {L K E T : SSet.{u}}

/-- The functors `g(t)` restricted along the maps `θ(-, k)`. -/
def restrictAlong (θ : L ⊗ K ⟶ L) (g : T ⟶ (ihom L).obj E) : T ⊗ K ⟶ (ihom L).obj E :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ θ) (snd L (T ⊗ K) ≫ fst _ _) ≫ uncurry g)

/-- The restricted functors, one by one. -/
theorem homOfVertex_restrictAlong (θ : L ⊗ K ⟶ L) (g : T ⟶ (ihom L).obj E) (t : (T ⊗ K) _⦋0⦌) :
    homOfVertex ((restrictAlong θ g).app _ t) =
      lift (𝟙 L) (SSet.const ((snd T K).app _ t)) ≫ θ ≫
        homOfVertex (g.app _ ((fst T K).app _ t)) := by
  have e : homOfVertex (g.app _ ((fst T K).app _ t)) =
      lift (𝟙 L) (SSet.const ((fst T K).app _ t)) ≫ uncurry g := by
    rw [← SSet.homOfVertex_curry_app, curry_uncurry]
  rw [restrictAlong, homOfVertex_curry_app, e]
  simp only [← Category.assoc]
  congr 1

/-- Where the maps `θ(-, k)` are the identity, nothing changes. -/
theorem ι₁_restrictAlong {θ : L ⊗ Δ[1] ⟶ L} (hθ : ι₁ ≫ θ = 𝟙 L) (g : T ⟶ (ihom L).obj E) :
    ι₁ ≫ restrictAlong θ g = g := by
  rw [restrictAlong, ← curry_natural_left]
  refine (congrArg curry ?_).trans (curry_uncurry g)
  rw [← Category.assoc]
  refine (congrArg (· ≫ uncurry g) ?_).trans (Category.id_comp _)
  have h : L ◁ ι₁ ≫ lift (fst L (T ⊗ Δ[1])) (snd L (T ⊗ Δ[1]) ≫ snd T Δ[1]) = fst L T ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₁_snd, SSet.comp_const, Category.assoc,
      ι₁_snd, SSet.comp_const]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ← Category.assoc, h, Category.assoc, hθ, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₁_fst, Category.comp_id, Category.id_comp]

end restriction

/-- **The zero maps `0 ⟶ M` of the abelian groups in spaces `M`**: at a lattice `Λ` the map of
`M` that belongs to the zero map between `Λ` and the zero lattice.  They start at the constant
functor with the contractible value `M(0)`. -/
def zeroMaps : abelianGroups.{u} ⊗ Δ[1] ⟶ abelianGroups.{u} :=
  toAbelianGroups (restrictAlong (nerveHomotopy fromZeroLattice) (abelianGroupObjects _).ι)
    fun t => by
      have hM := (vertex_mem_fullSubcomplex_iff_pred _ _).1 ((fst abelianGroups.{u} Δ[1]).app _ t).2
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((snd abelianGroups.{u} Δ[1]).app _ t)
      rw [homOfVertex_restrictAlong, ← hi]
      fin_cases i
      · exact Eq.mpr (congrArg _ (lift_const_fromZeroLattice _).1)
          (preservesFiniteProducts_const_of_isHomTerminal (isHomTerminal_app_zeroLattice hM))
      · exact Eq.mpr (congrArg _ (lift_const_fromZeroLattice _).2) hM

/-- The zero maps end at the abelian groups. -/
theorem ι₁_zeroMaps : ι₁ ≫ zeroMaps.{u} = 𝟙 _ := by
  rw [← cancel_mono (abelianGroupObjects infinityCategoryOfSpaces.{u}).ι, Category.assoc, zeroMaps,
    toAbelianGroups_ι, Category.id_comp]
  exact ι₁_restrictAlong (ι₁_nerveHomotopy fromZeroLattice.{u}) _

end ComplementaryLemmas
