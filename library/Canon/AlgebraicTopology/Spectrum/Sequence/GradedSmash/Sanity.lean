import Canon.AlgebraicTopology.Spectrum.Sequence.GradedSmash

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace PointedSSet.Sequence.Sanity

/-- The one-point pointed simplicial set `∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.1.
Catalogue: ht-def-category-of-sequences. -/
noncomputable abbrev point : PointedSSet.{u} := Under.mk (𝟙 (𝟙_ SSet.{u}))

/-- The point `∗` is a zero object of `S∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isZero_point : IsZero point.{u} :=
  ⟨fun Y => ⟨⟨⟨Under.mkIdInitial.to Y⟩, fun _ => Under.mkIdInitial.hom_ext _ _⟩⟩,
    fun _ => ⟨⟨⟨Under.homMk (toUnit _) (toUnit_unique _ _)⟩,
      fun _ => Under.UnderMorphism.ext (toUnit_unique _ _)⟩⟩⟩

/-- A pointed simplicial set whose basepoint `∗ → A` is an isomorphism is a zero object.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isZero_of_isIso_hom (A : PointedSSet.{u}) [IsIso A.hom] : IsZero A :=
  isZero_point.of_iso (Under.isoMk (asIso A.hom).symm (by simp))

/-- The basepoint of a zero object of `S∗` is an isomorphism.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isIso_hom_of_isZero {A : PointedSSet.{u}} (h : IsZero A) : IsIso A.hom := by
  let e := h.iso isZero_point
  have : IsIso e.inv.right := inferInstanceAs (IsIso ((Under.forget _).map e.inv))
  rw [← Under.w e.inv]
  simp only [point, Under.mk_hom, Category.id_comp]
  exact this

/-- If the wedge inclusion `A ⨿ B → A × B` is an epimorphism, `A ∧ B` is a point.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isZero_smash_of_epi (A B : PointedSSet.{u}) (hw : Epi (wedgeInclusion A B)) :
    IsZero (smash.obj (A, B)) := by
  have : IsIso (smash.obj (A, B)).hom := by
    change IsIso (pushout.inr (wedgeInclusion A B) (toUnit _))
    refine ⟨⟨toUnit _, toUnit_unique _ _, ?_⟩⟩
    apply pushout.hom_ext
    · rw [← cancel_epi (wedgeInclusion A B)]
      simp only [comp_toUnit_assoc, Category.comp_id, pushout.condition]
    · simp only [comp_toUnit_assoc, toUnit_unit, Category.id_comp, Category.comp_id]
  exact isZero_of_isIso_hom (smash.obj (A, B))

/-- `∗ ∧ B` is a point.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isZero_smash_left {A : PointedSSet.{u}} (B : PointedSSet.{u}) (hA : IsZero A) :
    IsZero (smash.obj (A, B)) := by
  have := isIso_hom_of_isZero hA
  have hA' : ∀ {Z : SSet.{u}} (f g : Z ⟶ A.right), f = g := fun f g => by
    rw [← cancel_mono (inv A.hom)]; exact toUnit_unique _ _
  have e : coprod.inr ≫ wedgeInclusion A B = lift (toUnit _ ≫ A.hom) (𝟙 _) :=
    coprod.inr_desc _ _
  have : IsIso (coprod.inr ≫ wedgeInclusion A B) := by
    rw [e]
    exact ⟨⟨snd _ _, lift_snd _ _,
      CartesianMonoidalCategory.hom_ext _ _ (hA' _ _) (by simp)⟩⟩
  exact isZero_smash_of_epi A B (epi_of_epi coprod.inr _)

/-- `A ∧ ∗` is a point.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isZero_smash_right (A : PointedSSet.{u}) {B : PointedSSet.{u}} (hB : IsZero B) :
    IsZero (smash.obj (A, B)) := by
  have := isIso_hom_of_isZero hB
  have hB' : ∀ {Z : SSet.{u}} (f g : Z ⟶ B.right), f = g := fun f g => by
    rw [← cancel_mono (inv B.hom)]; exact toUnit_unique _ _
  have e : coprod.inl ≫ wedgeInclusion A B = lift (𝟙 _) (toUnit _ ≫ B.hom) :=
    coprod.inl_desc _ _
  have : IsIso (coprod.inl ≫ wedgeInclusion A B) := by
    rw [e]
    exact ⟨⟨fst _ _, lift_fst _ _,
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (hB' _ _)⟩⟩
  exact isZero_smash_of_epi A B (epi_of_epi coprod.inl _)

/-- A degree `n` of `X ⊗ Y` all of whose summands `Xᵢ ∧ Y_j` (`i + j = n`) are points is a point.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem isZero_gradedSmash_of (X Y : Sequence.{u}) (n : ℕ)
    (h : ∀ i j, i + j = n → IsZero (smash.obj (X i, Y j))) :
    IsZero ((gradedSmash.obj X).obj Y n) := by
  let F := Functor.curry.obj (smash.{u})
  let e : GradedObject.mapBifunctorMapObj F (fun ij : ℕ × ℕ => ij.1 + ij.2) X Y n ≅ point.{u} :=
    { hom := isZero_point.from_ _
      inv := isZero_point.to_ _
      hom_inv_id := by
        apply GradedObject.mapBifunctorMapObj_ext
        intro i j hij
        exact (h i j hij).eq_of_src _ _
      inv_hom_id := isZero_point.eq_of_src _ _ }
  exact isZero_point.of_iso e

/-- The category of sequences is equivalent to the functor category `Discrete ℕ ⥤ PointedSSet`,
the category `Fun(N, S∗)` of the source, `N` the discrete category on `ℕ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.1.
Catalogue: ht-def-category-of-sequences. -/
theorem sequence_equiv_functor_discrete :
    Nonempty (Sequence.{u} ≌ (Discrete ℕ ⥤ PointedSSet.{u})) :=
  ⟨piEquivalenceFunctorDiscrete ℕ PointedSSet.{u}⟩

/-- A map of sequences is exactly a family of pointed maps `Xₙ → Yₙ`, one for every `n ∈ ℕ`,
subject to no compatibility or equivariance condition.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.1.
Catalogue: ht-def-category-of-sequences. -/
theorem sequence_hom_equiv (X Y : Sequence.{u}) :
    Nonempty ((X ⟶ Y) ≃ ∀ n : ℕ, (X n ⟶ Y n)) :=
  ⟨Equiv.refl _⟩

/-- Degenerate case: the sequence of points `(∗, ∗, ∗, …)` is a zero object of `S∗^N`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.1.
Catalogue: ht-def-category-of-sequences. -/
theorem isZero_sequence_of_points : IsZero (fun _ : ℕ => point.{u} : Sequence.{u}) :=
  ⟨fun Y => ⟨⟨fun n => isZero_point.to_ (Y n)⟩,
      fun _ => funext fun _ => isZero_point.eq_of_src _ _⟩,
    fun Y => ⟨⟨fun n => isZero_point.from_ (Y n)⟩,
      fun _ => funext fun _ => isZero_point.eq_of_tgt _ _⟩⟩

/-- If every level of `X` is a point, every level of `X ⊗ Y` is a point (`∗ ∧ Y_q = ∗`).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem gradedSmash_isZero_of_isZero_left (X Y : Sequence.{u}) (hX : ∀ p : ℕ, IsZero (X p))
    (n : ℕ) : IsZero ((gradedSmash.obj X).obj Y n) :=
  isZero_gradedSmash_of X Y n fun i j _ => isZero_smash_left (Y j) (hX i)

/-- If `X` is concentrated in degree `a` and `Y` in degree `b`, then `X ⊗ Y` is a point in every
degree `n ≠ a + b`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem gradedSmash_isZero_of_concentrated (X Y : Sequence.{u}) (a b : ℕ)
    (hX : ∀ p : ℕ, p ≠ a → IsZero (X p)) (hY : ∀ q : ℕ, q ≠ b → IsZero (Y q)) (n : ℕ)
    (hn : n ≠ a + b) : IsZero ((gradedSmash.obj X).obj Y n) :=
  isZero_gradedSmash_of X Y n fun i j hij => by
    by_cases hi : i = a
    · exact isZero_smash_right (X i) (hY j (by omega))
    · exact isZero_smash_left (Y j) (hX i hi)

/-- If `X` is concentrated in degree `a` and `Y` in degree `b`, then `(X ⊗ Y)_{a+b} ≅ X_a ∧ Y_b`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
theorem gradedSmash_concentrated_iso (X Y : Sequence.{u}) (a b : ℕ)
    (hX : ∀ p : ℕ, p ≠ a → IsZero (X p)) (hY : ∀ q : ℕ, q ≠ b → IsZero (Y q)) :
    Nonempty ((gradedSmash.obj X).obj Y (a + b) ≅ smash.obj (X a, Y b)) := by
  have hz : ∀ i j : ℕ, ¬(i = a ∧ j = b) → IsZero (smash.obj (X i, Y j)) := fun i j h => by
    by_cases hi : i = a
    · exact isZero_smash_right (X i) (hY j fun hj => h ⟨hi, hj⟩)
    · exact isZero_smash_left (Y j) (hX i hi)
  let F := Functor.curry.obj (smash.{u})
  let e : GradedObject.mapBifunctorMapObj F (fun ij : ℕ × ℕ => ij.1 + ij.2) X Y (a + b) ≅
      (F.obj (X a)).obj (Y b) :=
    { hom := GradedObject.mapBifunctorMapObjDesc fun i j _ =>
        if h : i = a ∧ j = b then eqToHom (by rw [h.1, h.2]) else (hz i j h).to_ _
      inv := GradedObject.ιMapBifunctorMapObj F (fun ij : ℕ × ℕ => ij.1 + ij.2) X Y a b (a + b)
        rfl
      hom_inv_id := by
        apply GradedObject.mapBifunctorMapObj_ext
        intro i j hij
        rw [GradedObject.ι_mapBifunctorMapObjDesc_assoc]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          simp
        · exact (hz i j h).eq_of_src _ _
      inv_hom_id := by
        rw [GradedObject.ι_mapBifunctorMapObjDesc]
        simp }
  exact ⟨e⟩

end PointedSSet.Sequence.Sanity
