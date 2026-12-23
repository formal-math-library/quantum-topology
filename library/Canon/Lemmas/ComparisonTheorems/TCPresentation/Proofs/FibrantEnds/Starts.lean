import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.SectionStarts

/-!
# The starts of chains of 2-cells between algebras
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory Opposite Published2.DuskinNerve InfinityCat
open HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

section

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} (h : KeepsAlgebras π n k)
  {I : Fin n → SimplexCategory} {l : Fin m → SimplexCategory}

/-- For a fixed shape, a map of rows acts on the values. -/
theorem uncurry_rowMap_id_left {L : SSet.{u}} {l l' : Fin m → SimplexCategory} (w : l ⟶ l')
    (x : L ⟶ (ihom (algDomain k I)).obj (𝒱.obj (op l'))) :
    MonoidalClosed.uncurry (x ≫ rowMap 𝒱 k (𝟙 I) w) = MonoidalClosed.uncurry x ≫ 𝒱.map w.op := by
  refine (uncurry_rowMap (𝟙 I) w x).trans ((congrArg
    (fun t : NDelta.over.{u} I ⟶ NDelta.over.{u} I => (gammaUnder.{u}.obj (op k) ◁ t) ▷ _ ≫ _)
      (show _ = 𝟙 _ from (NDelta.overFunctor.{u} n).map_id I)).trans ?_)
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- For a fixed shape, a map of rows is composition with the map between the rows. -/
theorem rowMap_id_left {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    rowMap 𝒱 k (𝟙 I) w = (ihom (algDomain k I)).map (𝒱.map w.op) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [← Category.id_comp (rowMap 𝒱 k (𝟙 I) w), uncurry_rowMap_id_left,
    ← MonoidalClosed.uncurry_natural_right, Category.id_comp]

/-- For a fixed shape, a map of rows acts on the powers through the values. -/
theorem shapeMap_id_left (I : Fin n → SimplexCategory) {l l' : Fin m → SimplexCategory}
    (w : l ⟶ l') : shapeMap 𝒱 k (𝟙 I) w = (ihom (NDelta.over.{u} I)).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n) :=
  (congrArg (fun t : NDelta.over.{u} I ⟶ NDelta.over.{u} I =>
    _ ≫ (MonoidalClosed.pre t).app _) ((NDelta.overFunctor.{u} n).map_id I)).trans
      ((congrArg (_ ≫ ·) (NatTrans.congr_app (MonoidalClosed.pre_id _) _)).trans
        (Category.comp_id _))

/-- The row at `(0, …, 0)` is a retract of every row. -/
theorem fromZero_toZero (l : Fin m → SimplexCategory) : fromZero l ≫ toZero l = 𝟙 (zeroIndex m) :=
  funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _

/-- The algebras of a row have the algebras of the row at `(0, …, 0)` as starts. -/
theorem rowSectionsMap_toZero_fromZero (l : Fin m → SimplexCategory) :
    rowSectionsMap h (𝟙 I) (toZero l) ≫ rowSectionsMap h (𝟙 I) (fromZero l) = 𝟙 _ := by
  rw [← rowSectionsMap_comp, fromZero_toZero, Category.comp_id, rowSectionsMap_id]

/-- Every algebra of a row comes from the row at `(0, …, 0)`. -/
theorem exists_rowSectionsMap_toZero_eq (x : (rowSections π k I l : SSet.{u}) _⦋0⦌) :
    ∃ c : (rowSections π k I (zeroIndex m) : SSet.{u}) _⦋0⦌,
      (rowSectionsMap h (𝟙 I) (toZero l)).app _ c = x := by
  obtain ⟨_, ⟨b, hb, rfl⟩, hx⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  obtain ⟨c, hc⟩ := exists_compositeAlg_of_rowAlg ⟨b, hb⟩
  refine ⟨(toSections π k I (zeroIndex m)).app _
    ⟨_, c.1, compositeAlg_le_rowAlg_zero _ c.2, rfl⟩, Subtype.ext ?_⟩
  refine Eq.trans ?_ hx
  have e : toSections π k I (zeroIndex m) ≫ rowSectionsMap h (𝟙 I) (toZero l) ≫
      (rowSections π k I l).ι = (rowImage π n k I (zeroIndex m)).ι ≫
        (ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n k l) ≫ toRow 𝒱 k I l := by
    rw [rowSectionsMap_ι, reassoc_of% (toSections_ι (π := π) (k := k) (I := I)), ← shapeMap_toRow,
      shapeMap_id_left]
  refine (congrArg (fun t : (rowImage π n k I (zeroIndex m) : SSet.{u}) ⟶ _ =>
    t.app (op ⦋0⦌) ⟨_, c.1, compositeAlg_le_rowAlg_zero _ c.2, rfl⟩) e).trans ?_
  exact congrArg ((toRow 𝒱 k I l).app _) hc.symm

include h in
/-- Every algebra of a row is constant in the direction of the row. -/
theorem exists_map_toZero_eq {x : ((ihom (algDomain k I)).obj (𝒱.obj (op l))) _⦋0⦌}
    (hx : x ∈ ((rowImage π n k I l).image (toRow 𝒱 k I l)).obj (op ⦋0⦌)) :
    ∃ c : (rowSections π k I (zeroIndex m) : SSet.{u}) _⦋0⦌,
      ((ihom (algDomain k I)).map (𝒱.map (toZero l).op)).app _ c.1 = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc⟩ := exists_rowSectionsMap_toZero_eq h ((toSections π k I l).app _ ⟨a, ha⟩)
  refine ⟨c, ?_⟩
  rw [← rowMap_id_left]
  exact (congrArg (fun t => t.app (op ⦋0⦌) c) (rowSectionsMap_ι h (𝟙 I) (toZero l))).symm.trans
    (congrArg Subtype.val hc)

end

section Rows

variable {B : Type u} [Bicategory.{w, v} B] {n : ℕ}
  {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}} {k : SegalGamma}
  (h : KeepsAlgebras π n k) {I : Fin n → SimplexCategory} {l : Fin 1 → SimplexCategory}

/-- The equivalences of the algebras of a row are trivially fibred over those of the row at
`(0, …, 0)`. -/
theorem rlp_coreMap_start [InnerFibration (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w})] :
    (MorphismProperty.monomorphisms SSet.{max u v w}).rlp
      (coreMap (rowSectionsMap h (𝟙 I) (fromZero l))) := by
  have hr {l l' : Fin 1 → SimplexCategory} (w : l ⟶ l') : rowSectionsMap h (𝟙 I) w ≫
      (rowSections π k I l).ι = (rowSections π k I l').ι ≫ (ihom _).map ((rows B).map w.op) := by
    rw [rowSectionsMap_ι, rowMap_id_left]
  refine rlp_coreMap_of_start (fun x hx => ?_) (hr (fromZero l)) (hr (toZero l))
  obtain ⟨c, hc⟩ := exists_map_toZero_eq h hx
  exact ⟨c.1, hc⟩

end Rows

end ComparisonTheorems.TCPresentation
