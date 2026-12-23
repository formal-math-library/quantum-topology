import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SliceLevels
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# The algebras of the rows as sections

By currying, the algebras of a row among all maps into the powers are the sections of the row over
the product of the pointed finite sets and the shape, all of whose vertices are algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {n m : ℕ}

/-- The product of the pointed finite sets under `⟨k⟩` and a shape. -/
abbrev algDomain (k : SegalGamma) (I : Fin n → SimplexCategory) : SSet.{u} :=
  gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I

/-- The map of these products given by a map of shapes. -/
abbrev algDomainMap (k : SegalGamma) {I I' : Fin n → SimplexCategory} (g : I ⟶ I') :
    algDomain.{u} k I ⟶ algDomain k I' :=
  gammaUnder.{u}.obj (op k) ◁ (show NDelta.over.{u} I ⟶ NDelta.over.{u} I' from
    (NDelta.overFunctor.{u} n).map g)

/-- The pointed finite set over which an algebra of a given shape has its values. -/
abbrev algBase (k : SegalGamma) (I : Fin n → SimplexCategory) : algDomain.{u} k I ⟶ NFin.{u} :=
  gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k

variable (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)
  (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)

/-- Maps into the simplicial set containing a power of a row, as maps to the row. -/
def toRow : (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l) ⟶
    (ihom (algDomain k I)).obj (𝒱.obj (op l)) :=
  MonoidalClosed.curry ((α_ _ _ _).hom ≫
    MonoidalClosed.uncurry ((ihom.ev (NDelta.over.{u} I)).app (rowBase 𝒱 n k l) ≫ fst _ _))

variable {𝒱 k I l} {L : SSet.{u}}

/-- The map to a row that belongs to a map into the power, with all its variables as arguments. -/
theorem uncurry_toRow (x : L ⟶ (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l)) :
    MonoidalClosed.uncurry (x ≫ toRow 𝒱 k I l) =
      (α_ _ _ _).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry x ≫ fst _ _) := by
  rw [MonoidalClosed.uncurry_natural_left, toRow, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq (A := NDelta.over.{u} I) x, Category.assoc,
    MonoidalClosed.uncurry_natural_left]
  simp [MonoidalClosed.uncurry_natural_left]

/-- The map of the maps to the rows given by maps of shapes and of rows. -/
def rowMap (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)
    {I I' : Fin n → SimplexCategory} {l l' : Fin m → SimplexCategory} (g : I ⟶ I') (w : l ⟶ l') :
    (ihom (algDomain k I')).obj (𝒱.obj (op l')) ⟶ (ihom (algDomain k I)).obj (𝒱.obj (op l)) :=
  (ihom (algDomain k I')).map (𝒱.map w.op) ≫ (MonoidalClosed.pre (algDomainMap k g)).app _

/-- A map of shapes changes the argument of a map to a row, and a map of rows its value. -/
theorem uncurry_rowMap {I' : Fin n → SimplexCategory} {l' : Fin m → SimplexCategory} (g : I ⟶ I')
    (w : l ⟶ l') (x : L ⟶ (ihom (algDomain k I')).obj (𝒱.obj (op l'))) :
    MonoidalClosed.uncurry (x ≫ rowMap 𝒱 k g w) =
      algDomainMap k g ▷ L ≫ MonoidalClosed.uncurry x ≫ 𝒱.map w.op := by
  rw [rowMap, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_right]

/-- Identities of shapes and of rows act as the identity on the maps to the rows. -/
theorem rowMap_id : rowMap 𝒱 k (𝟙 I) (𝟙 l) = 𝟙 _ := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [← Category.id_comp (rowMap 𝒱 k (𝟙 I) (𝟙 l)), uncurry_rowMap, op_id, 𝒱.map_id,
    Category.comp_id, algDomainMap]
  refine (congrArg (fun t : NDelta.over.{u} I ⟶ NDelta.over.{u} I =>
    (gammaUnder.{u}.obj (op k) ◁ t) ▷ _ ≫ _)
      (show _ = 𝟙 _ from (NDelta.overFunctor.{u} n).map_id I)).trans ?_
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Composite maps of shapes and of rows act successively on the maps to the rows. -/
theorem rowMap_comp {I' I'' : Fin n → SimplexCategory} {l' l'' : Fin m → SimplexCategory}
    (g : I ⟶ I') (g' : I' ⟶ I'') (w : l ⟶ l') (w' : l' ⟶ l'') :
    rowMap 𝒱 k (g ≫ g') (w ≫ w') = rowMap 𝒱 k g' w' ≫ rowMap 𝒱 k g w := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_rowMap, ← Category.id_comp (rowMap 𝒱 k (g ≫ g') (w ≫ w')), uncurry_rowMap,
    ← Category.id_comp (rowMap 𝒱 k g' w'), uncurry_rowMap, op_comp, 𝒱.map_comp, Category.assoc,
    Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, algDomainMap,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun t : NDelta.over.{u} I ⟶ NDelta.over.{u} I'' =>
    (gammaUnder.{u}.obj (op k) ◁ t) ▷ _ ≫ _) ((NDelta.overFunctor.{u} n).map_comp g g')

/-- Maps of shapes and of rows commute with the passage from the powers to the rows. -/
theorem shapeMap_toRow {I' : Fin n → SimplexCategory} {l' : Fin m → SimplexCategory} (g : I ⟶ I')
    (w : l ⟶ l') : shapeMap 𝒱 k g w ≫ toRow 𝒱 k I l = toRow 𝒱 k I' l' ≫ rowMap 𝒱 k g w := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_toRow, uncurry_rowMap, ← Category.id_comp (toRow 𝒱 k I' l'), uncurry_toRow,
    ← Category.id_comp (shapeMap 𝒱 k g w), ← Category.assoc, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_right]
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
    MonoidalCategory.associator_naturality_middle_assoc]
  refine congrArg ((α_ _ _ _).hom ≫ ·) ((MonoidalClosed.uncurry_natural_left _ _).trans ?_)
  exact congrArg (_ ≫ ·) ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm).trans
    (MonoidalClosed.uncurry_natural_right _ _))

/-- A map into the maps to a power is determined by its map to the row and by its place in the
base of the powers. -/
theorem hom_ext_toRow {x x' : L ⟶ (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l)}
    (h : x ≫ toRow 𝒱 k I l = x' ≫ toRow 𝒱 k I l)
    (h' : x ≫ (ihom _).map (snd _ (NDelta.{u} n)) = x' ≫ (ihom _).map (snd _ (NDelta.{u} n))) :
    x = x' := by
  refine MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine MonoidalClosed.uncurry_injective ((cancel_epi (α_ _ _ _).hom).1 ?_)
    rw [← uncurry_toRow, h, uncurry_toRow]
  · rw [← MonoidalClosed.uncurry_natural_right, h', MonoidalClosed.uncurry_natural_right]

/-- A family of maps to a power is determined by its map to the row and by its place in the base
of the powers. -/
theorem ext_toRow {Δ : SimplexCategoryᵒᵖ}
    {x x' : ((ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l)).obj Δ}
    (h : (toRow 𝒱 k I l).app _ x = (toRow 𝒱 k I l).app _ x')
    (h' : ((ihom _).map (snd _ (NDelta.{u} n))).app _ x =
      ((ihom _).map (snd _ (NDelta.{u} n))).app _ x') : x = x' := by
  induction Δ using Opposite.rec with | op d => ?_
  refine SSet.yonedaEquiv.symm.injective (hom_ext_toRow ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, h, SSet.yonedaEquiv_symm_comp]
  · rw [SSet.yonedaEquiv_symm_comp, h', SSet.yonedaEquiv_symm_comp]

/-- The algebras of a row, as sections of the row. -/
abbrev rowSections (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    ((ihom (algDomain k I)).obj (𝒱.obj (op l))).Subcomplex :=
  fullSections (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (algBase k I)
    (((rowImage π n k I l).image (toRow 𝒱 k I l)).obj (op ⦋0⦌))

variable {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- A map that two maps equalize has its values where they agree. -/
theorem range_le_eqLocus {X Z T : SSet.{u}} {f g : X ⟶ Z} {h : T ⟶ X} (e : h ≫ f = h ≫ g) :
    Subcomplex.range h ≤ eqLocus f g := by
  rintro Δ _ ⟨z, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e Δ) z

/-- A map to the algebras of a row, as a map to the powers. -/
theorem exists_hom_rowImage (g : L ⟶ (rowSections π k I l : SSet.{u})) :
    ∃ x : L ⟶ (rowImage π n k I l : SSet.{u}),
      x ≫ (rowImage π n k I l).ι ≫ toRow 𝒱 k I l = g ≫ (rowSections π k I l).ι := by
  let G := MonoidalClosed.uncurry (g ≫ (rowSections π k I l).ι)
  have hG : G ≫ (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) = fst _ _ ≫ algBase k I :=
    uncurry_sections_comp (π := (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}))
      (g ≫ Subcomplex.homOfLE inf_le_left)
  let H : NDelta.over.{u} I ⊗ L ⟶ rowBase 𝒱 n k l :=
    lift (MonoidalClosed.curry ((α_ _ _ _).inv ≫ G)) (fst _ _ ≫ NDelta.overProj.{u} I)
  have hH : H ≫ fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op k))).map
      (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
        H ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
    have e : (α_ (gammaUnder.{u}.obj (op k)) (NDelta.over.{u} I) L).inv ≫ fst _ _ =
        gammaUnder.{u}.obj (op k) ◁ fst _ _ := rfl
    rw [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, Category.assoc,
      hG, reassoc_of% e, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hHE : Subcomplex.range H ≤ powerEq π n k l := range_le_eqLocus hH
  have hyt : MonoidalClosed.curry H ≫ toRow 𝒱 k I l = g ≫ (rowSections π k I l).ι := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_toRow, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst,
      MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]
  have hyE : Subcomplex.range (MonoidalClosed.curry H) ≤
      Subcomplex.range ((ihom (NDelta.over.{u} I)).map (powerEq π n k l).ι) := by
    rw [← Subcomplex.lift_ι H hHE, MonoidalClosed.curry_natural_right, Subcomplex.range_comp]
    exact Subcomplex.image_le_range _ _
  have hyb : Subcomplex.range (MonoidalClosed.curry H) ≤
      fibre ((ihom (NDelta.over.{u} I)).map (snd _ (NDelta.{u} n)))
        (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
    refine range_le_fibre _ _ _ ?_
    rw [← MonoidalClosed.curry_natural_right, CartesianMonoidalCategory.lift_snd]
    exact Monadicity.curry_fst_eq_const _
  have hy : Subcomplex.range (MonoidalClosed.curry H) ≤ rowImage π n k I l := by
    rintro Δ _ ⟨t, rfl⟩
    refine mem_rowImage_of_vertices (hyE _ ⟨t, rfl⟩) (hyb _ ⟨t, rfl⟩) fun v => ?_
    rw [← NatTrans.naturality_apply]
    generalize L.map v.op t = t₀
    obtain ⟨a, ha, e⟩ := (vertex_mem_fullSubcomplex_iff _).1 (g.app _ t₀).2.2
    refine (congrArg (· ∈ (rowImage π n k I l).obj (op ⦋0⦌)) (ext_toRow ?_ ?_)).mp ha
    · rw [← NatTrans.comp_app_apply, hyt, NatTrans.comp_app_apply]
      exact e
    · exact ((vertex_mem_fibre_iff _ _ _).1 (rowImage_le _ ha).2.2).trans
        ((vertex_mem_fibre_iff _ _ _).1 (hyb _ ⟨t₀, rfl⟩)).symm
  refine ⟨Subcomplex.lift _ hy, ?_⟩
  rw [Subcomplex.lift_ι_assoc, hyt]

/-- The algebras of a row are sections of the row. -/
theorem range_toRow_le :
    Subcomplex.range ((rowImage π n k I l).ι ≫ toRow 𝒱 k I l) ≤ rowSections π k I l := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun a => ⟨_, a.2, rfl⟩)
  let R : SSet.{u} := rowImage π n k I l
  have hE : Subcomplex.range (rowImage π n k I l).ι ≤
      Subcomplex.range ((ihom (NDelta.over.{u} I)).map (powerEq π n k l).ι) := by
    rintro Δ _ ⟨x, rfl⟩
    exact (rowImage_le _ x.2).2.1
  obtain ⟨x, hx⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono
    ((ihom (NDelta.over.{u} I)).map (powerEq π n k l).ι) (rowImage π n k I l).ι hE
  have hb : (rowImage π n k I l).ι ≫ (ihom _).map (snd _ (NDelta.{u} n)) =
      MonoidalClosed.curry (fst _ _ ≫ NDelta.overProj.{u} I) := by
    have h : rowImage π n k I l ≤ fibre ((ihom (NDelta.over.{u} I)).map (snd _ (NDelta.{u} n)))
        (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := fun Δ x hx => (rowImage_le Δ hx).2.2
    rw [Monadicity.curry_fst_eq_const, ← Subcomplex.homOfLE_ι h, Category.assoc, fibre_ι_comp,
      comp_const]
  have hπ : (powerEq π n k l).ι ≫ fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op k))).map
      (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
        (powerEq π n k l).ι ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
    ext Δ z
    exact z.2
  rw [← Monadicity.curry_fst_eq_const]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, uncurry_toRow, MonoidalClosed.uncurry_curry,
    Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  have e : MonoidalClosed.uncurry (rowImage π n k I l).ι ≫ fst _ _ ≫
      (ihom (gammaUnder.{u}.obj (op k))).map (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
        fst _ _ ≫ NDelta.overProj.{u} I ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
    rw [← hx, MonoidalClosed.uncurry_natural_right, Category.assoc, hπ,
      ← reassoc_of% (MonoidalClosed.uncurry_natural_right x (powerEq π n k l).ι), hx,
      ← reassoc_of% (MonoidalClosed.uncurry_natural_right (rowImage π n k I l).ι
        (snd _ (NDelta.{u} n))), hb, MonoidalClosed.uncurry_curry, Category.assoc]
  rw [e, ← Category.assoc (fst _ _), MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  rfl

/-- The algebras of a row as sections of the row. -/
def toSections (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (rowImage π n k I l : SSet.{u}) ⟶ (rowSections π k I l : SSet.{u}) :=
  Subcomplex.lift _ range_toRow_le

/-- The section that belongs to an algebra is the algebra, as a map to the row. -/
theorem toSections_ι :
    toSections π k I l ≫ (rowSections π k I l).ι = (rowImage π n k I l).ι ≫ toRow 𝒱 k I l :=
  Subcomplex.lift_ι _ _

/-- Algebras of a row all lie at the same place in the base of the powers. -/
theorem comp_ι_map_snd (x : L ⟶ (rowImage π n k I l : SSet.{u})) :
    (x ≫ (rowImage π n k I l).ι) ≫ (ihom _).map (snd _ (NDelta.{u} n)) =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
  have h : rowImage π n k I l ≤ fibre ((ihom (NDelta.over.{u} I)).map (snd _ (NDelta.{u} n)))
      (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := fun Δ x hx => (rowImage_le Δ hx).2.2
  rw [← Subcomplex.homOfLE_ι h, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
    comp_const]

/-- The algebras of a row are the sections of the row whose vertices are algebras. -/
theorem isIso_toSections : IsIso (toSections π k I l) := by
  have : Mono (toSections π k I l) :=
    ⟨fun x x' h => (cancel_mono (rowImage π n k I l).ι).1 (hom_ext_toRow (by
      rw [Category.assoc, Category.assoc, ← toSections_ι, reassoc_of% h])
      ((comp_ι_map_snd x).trans (comp_ι_map_snd x').symm))⟩
  obtain ⟨x, hx⟩ := exists_hom_rowImage (𝟙 (rowSections π k I l : SSet.{u}))
  have hxf : x ≫ toSections π k I l = 𝟙 _ := by
    rw [← cancel_mono (rowSections π k I l).ι, Category.assoc, toSections_ι, hx]
  exact ⟨x, (cancel_mono (toSections π k I l)).1 (by
    rw [Category.assoc, hxf, Category.comp_id, Category.id_comp]), hxf⟩

/-- The sections of a row with algebras as vertices, as algebras. -/
def ofSections (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (rowSections π k I l : SSet.{u}) ⟶ (rowImage π n k I l : SSet.{u}) :=
  @inv _ _ _ _ (toSections π k I l) isIso_toSections

/-- An algebra is recovered from its section. -/
theorem toSections_ofSections : toSections π k I l ≫ ofSections π k I l = 𝟙 _ :=
  @IsIso.hom_inv_id _ _ _ _ _ isIso_toSections

/-- A section with algebras as vertices is recovered from its algebra. -/
theorem ofSections_toSections : ofSections π k I l ≫ toSections π k I l = 𝟙 _ :=
  @IsIso.inv_hom_id _ _ _ _ _ isIso_toSections

/-- The algebra that belongs to a section is the section, as a map to the row. -/
theorem ofSections_ι_toRow :
    ofSections π k I l ≫ (rowImage π n k I l).ι ≫ toRow 𝒱 k I l = (rowSections π k I l).ι := by
  rw [← toSections_ι, reassoc_of% (ofSections_toSections (π := π) (k := k) (I := I) (l := l))]

/-- Maps of shapes and of rows keep the algebras. -/
abbrev KeepsAlgebras (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma) : Prop :=
  ∀ {I I' : Fin n → SimplexCategory} {l l' : Fin m → SimplexCategory} (g : I ⟶ I') (w : l ⟶ l'),
    (rowImage π n k I' l').image (shapeMap 𝒱 k g w) ≤ rowImage π n k I l

variable (h : KeepsAlgebras π n k) {I' : Fin n → SimplexCategory} {l' : Fin m → SimplexCategory}

include h in
/-- Maps of shapes and of rows take sections with algebras as vertices to such sections. -/
theorem range_rowMap_le (g : I ⟶ I') (w : l ⟶ l') :
    Subcomplex.range ((rowSections π k I' l').ι ≫ rowMap 𝒱 k g w) ≤ rowSections π k I l := by
  have hr : Subcomplex.range ((rowImage π n k I' l').ι ≫ shapeMap 𝒱 k g w) ≤
      rowImage π n k I l := (Subcomplex.image_eq_range _ _).symm.le.trans (h g w)
  have e : (rowSections π k I' l').ι ≫ rowMap 𝒱 k g w =
      (ofSections π k I' l' ≫ Subcomplex.lift _ hr) ≫ (rowImage π n k I l).ι ≫ toRow 𝒱 k I l := by
    rw [Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc, shapeMap_toRow,
      ← ofSections_ι_toRow, Category.assoc, Category.assoc]
  rw [e, Subcomplex.range_comp]
  exact (Subcomplex.image_le_range _ _).trans range_toRow_le

/-- The map between algebras of the rows given by maps of shapes and of rows. -/
def rowSectionsMap (g : I ⟶ I') (w : l ⟶ l') :
    (rowSections π k I' l' : SSet.{u}) ⟶ (rowSections π k I l : SSet.{u}) :=
  Subcomplex.lift _ (range_rowMap_le h g w)

/-- On the sections with algebras as vertices, maps of shapes and of rows act as on all maps. -/
theorem rowSectionsMap_ι (g : I ⟶ I') (w : l ⟶ l') :
    rowSectionsMap h g w ≫ (rowSections π k I l).ι = (rowSections π k I' l').ι ≫ rowMap 𝒱 k g w :=
  Subcomplex.lift_ι _ _

/-- Composite maps of shapes and of rows act successively on the algebras of the rows. -/
theorem rowSectionsMap_comp {I'' : Fin n → SimplexCategory} {l'' : Fin m → SimplexCategory}
    (g : I ⟶ I') (g' : I' ⟶ I'') (w : l ⟶ l') (w' : l' ⟶ l'') :
    rowSectionsMap h (g ≫ g') (w ≫ w') = rowSectionsMap h g' w' ≫ rowSectionsMap h g w := by
  rw [← cancel_mono (rowSections π k I l).ι, Category.assoc, rowSectionsMap_ι, rowSectionsMap_ι,
    ← Category.assoc, rowSectionsMap_ι, Category.assoc, rowMap_comp]

/-- Identities of shapes and of rows act as the identity on the algebras of the rows. -/
theorem rowSectionsMap_id : rowSectionsMap h (𝟙 I) (𝟙 l) = 𝟙 _ := by
  rw [← cancel_mono (rowSections π k I l).ι, rowSectionsMap_ι, rowMap_id, Category.comp_id,
    Category.id_comp]

end ComparisonTheorems.TCPresentation
