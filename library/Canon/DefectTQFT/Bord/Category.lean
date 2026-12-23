/-
The symmetric monoidal category of decorated defect bordisms.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.Bord.StructureMaps
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of decorated defect bordisms

For defect data `D` the objects `DefectObj D` form a symmetric monoidal category: a morphism is
a bordism up to `DefectBordism.Equivalent`, composition is gluing, the product is disjoint union.

## Main definitions

* `DefectBordism.cylinder`, `DefectBordism.comp`, `DefectBordism.tensor`: identities, gluing and
  disjoint union of bordisms.
* `DefectBordism.toHom`: the morphism that a bordism represents.
* The instances of `Category`, `MonoidalCategory` and `SymmetricCategory` on `DefectObj D`.
-/

noncomputable section

universe u

namespace DefectTQFT

open CategoryTheory MonoidalCategory

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' P Q : DefectObj D}

namespace DefectBordism

theorem isDecorated (W : DefectBordism M N) : W.toPrebordism.IsDecorated :=
  Prebordism.isDecorated_toPrebordism W

theorem hasEnds (W : DefectBordism M N) : W.toPrebordism.HasEnds :=
  (Prebordism.isDecorated_toPrebordism W).toHasEnds

/-- The cylinder `M × [0, 1]`, the bordism from `M` to itself that represents the identity. -/
def cylinder (M : DefectObj D) : DefectBordism M M where
  complex := (Prebordism.cylinder M).complex
  inMap := (Prebordism.cylinder M).inMap
  outMap := (Prebordism.cylinder M).outMap
  injOn_in := (Prebordism.isDecorated_cylinder M).injOn_in
  injOn_out := (Prebordism.isDecorated_cylinder M).injOn_out
  label_in := (Prebordism.isDecorated_cylinder M).label_in
  label_out := (Prebordism.isDecorated_cylinder M).label_out
  disjoint_ends := (Prebordism.isDecorated_cylinder M).disjoint_ends
  isModelled := (Prebordism.isDecorated_cylinder M).isModelled
  cone_in := (Prebordism.isDecorated_cylinder M).cone_in
  cone_out := (Prebordism.isDecorated_cylinder M).cone_out

/-- Gluing of bordisms along their common end. -/
def comp (W : DefectBordism M N) (V : DefectBordism N P) : DefectBordism M P where
  complex := (W.toPrebordism.comp V.toPrebordism).complex
  inMap := (W.toPrebordism.comp V.toPrebordism).inMap
  outMap := (W.toPrebordism.comp V.toPrebordism).outMap
  injOn_in := (W.isDecorated.comp V.isDecorated).injOn_in
  injOn_out := (W.isDecorated.comp V.isDecorated).injOn_out
  label_in := (W.isDecorated.comp V.isDecorated).label_in
  label_out := (W.isDecorated.comp V.isDecorated).label_out
  disjoint_ends := (W.isDecorated.comp V.isDecorated).disjoint_ends
  isModelled := (W.isDecorated.comp V.isDecorated).isModelled
  cone_in := (W.isDecorated.comp V.isDecorated).cone_in
  cone_out := (W.isDecorated.comp V.isDecorated).cone_out

/-- Disjoint union of bordisms. -/
def tensor (W : DefectBordism M N) (V : DefectBordism M' N') :
    DefectBordism (M.tensor M') (N.tensor N') where
  complex := (W.toPrebordism.tensor V.toPrebordism).complex
  inMap := (W.toPrebordism.tensor V.toPrebordism).inMap
  outMap := (W.toPrebordism.tensor V.toPrebordism).outMap
  injOn_in := (W.isDecorated.tensor V.isDecorated).injOn_in
  injOn_out := (W.isDecorated.tensor V.isDecorated).injOn_out
  label_in := (W.isDecorated.tensor V.isDecorated).label_in
  label_out := (W.isDecorated.tensor V.isDecorated).label_out
  disjoint_ends := (W.isDecorated.tensor V.isDecorated).disjoint_ends
  isModelled := (W.isDecorated.tensor V.isDecorated).isModelled
  cone_in := (W.isDecorated.tensor V.isDecorated).cone_in
  cone_out := (W.isDecorated.tensor V.isDecorated).cone_out

/-- The cylinder on `M` as a bordism to `N`, whose complex is that of `M` renamed by `f`. -/
def renumber (f : ℕ → ℕ) (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) : DefectBordism M N where
  complex := (Prebordism.renumber M N f).complex
  inMap := (Prebordism.renumber M N f).inMap
  outMap := (Prebordism.renumber M N f).outMap
  injOn_in := (Prebordism.isDecorated_renumber hf hN).injOn_in
  injOn_out := (Prebordism.isDecorated_renumber hf hN).injOn_out
  label_in := (Prebordism.isDecorated_renumber hf hN).label_in
  label_out := (Prebordism.isDecorated_renumber hf hN).label_out
  disjoint_ends := (Prebordism.isDecorated_renumber hf hN).disjoint_ends
  isModelled := (Prebordism.isDecorated_renumber hf hN).isModelled
  cone_in := (Prebordism.isDecorated_renumber hf hN).cone_in
  cone_out := (Prebordism.isDecorated_renumber hf hN).cone_out

/-- Bordisms with the same ends up to equivalence. -/
@[instance_reducible]
def setoid (M N : DefectObj D) : Setoid (DefectBordism M N) where
  r := Equivalent
  iseqv := ⟨fun W => Prebordism.CollarEquiv.refl W.hasEnds,
    fun h => Prebordism.CollarEquiv.symm h, fun h h' => Prebordism.CollarEquiv.trans h h'⟩

/-- Gluing respects equivalence. -/
theorem comp_congr ⦃W W' : DefectBordism M N⦄ (h : setoid M N W W')
    ⦃V V' : DefectBordism N P⦄ (h' : setoid N P V V') :
    setoid M P (W.comp V) (W'.comp V') :=
  Prebordism.CollarEquiv.comp W.hasEnds W'.hasEnds V.hasEnds V'.hasEnds h h'

/-- Disjoint union respects equivalence. -/
theorem tensor_congr ⦃W W' : DefectBordism M N⦄ (h : setoid M N W W')
    ⦃V V' : DefectBordism M' N'⦄ (h' : setoid M' N' V V') :
    setoid (M.tensor M') (N.tensor N') (W.tensor V) (W'.tensor V') :=
  Prebordism.CollarEquiv.tensor W.hasEnds W'.hasEnds V.hasEnds V'.hasEnds h h'

/-- The cylinder is neutral on the left, on classes. -/
theorem mk_cylinder_comp (f : Quotient (setoid M N)) :
    Quotient.map₂ comp comp_congr (Quotient.mk _ (cylinder M)) f = f :=
  f.inductionOn fun W => Quotient.sound (Prebordism.cylinder_comp_collarEquiv W.hasEnds)

/-- The cylinder is neutral on the right, on classes. -/
theorem comp_mk_cylinder (f : Quotient (setoid M N)) :
    Quotient.map₂ comp comp_congr f (Quotient.mk _ (cylinder N)) = f :=
  f.inductionOn fun W => Quotient.sound (Prebordism.comp_cylinder_collarEquiv W.hasEnds)

/-- Gluing is associative on classes. -/
theorem map₂_comp_assoc (f : Quotient (setoid M N)) (g : Quotient (setoid N P))
    (h : Quotient (setoid P Q)) :
    Quotient.map₂ comp comp_congr (Quotient.map₂ comp comp_congr f g) h =
      Quotient.map₂ comp comp_congr f (Quotient.map₂ comp comp_congr g h) :=
  f.inductionOn fun W => g.inductionOn fun V => h.inductionOn fun U =>
    Quotient.sound (Prebordism.CollarEquiv.of_iso ((W.hasEnds.comp V.hasEnds).comp U.hasEnds)
      (W.hasEnds.comp (V.hasEnds.comp U.hasEnds))
      (Prebordism.isoRelEnds_comp_assoc W.hasEnds V.hasEnds U.hasEnds))

end DefectBordism

namespace DefectObj

/-- The category of decorated defect bordisms: objects are decorated closed manifolds, morphisms
are classes of bordisms under equivalence, composed by gluing, with the cylinder as identity.

The source takes topological manifolds with decorated smooth strata, up to stratified
diffeomorphism. What is proved for defect theories on this category holds for those on that one as
well: in dimension three they give a linear Gray category and one with duals
(`DefectTQFT.DecoratedClosed.isLinearGrayCategory`), and in every dimension they have generalised
orbifolds (`DefectTQFT.ManifoldDefectData.exists_orbifoldTheory`). In dimensions up to three the two
categories are equivalent, as symmetric monoidal categories
(`DefectTQFT.DefectObj.exists_equivalence`), and a theory on one of them is a theory on the other
with the same values (`DefectTQFT.DefectObj.exists_theory`,
`DefectTQFT.DecoratedClosed.exists_theory`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
Convention: bordisms are piecewise linear; equivalence is piecewise linear homeomorphism relative to the ends, hence the same for every triangulation, and stands for stratified diffeomorphism. -/
instance category : Category.{u} (DefectObj D) where
  Hom M N := Quotient (DefectBordism.setoid M N)
  id M := Quotient.mk _ (DefectBordism.cylinder M)
  comp := Quotient.map₂ DefectBordism.comp DefectBordism.comp_congr
  id_comp := DefectBordism.mk_cylinder_comp
  comp_id := DefectBordism.comp_mk_cylinder
  assoc := DefectBordism.map₂_comp_assoc

end DefectObj

/-- The morphism that a bordism represents in the category of decorated defect bordisms: its class
under equivalence, the identity being the class of the cylinder and composition that of gluing. In
dimensions up to three two bordisms represent the same morphism exactly when the bordisms with
smooth strata that they triangulate are related by a stratified diffeomorphism that respects the
ends (`DefectTQFT.DefectBordism.toHom_eq_toHom_iff_equiv`).  In these dimensions every bordism with
smooth strata is triangulated by one, with any given triangulations of its ends
(`DefectTQFT.exists_defectBordism`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
Convention: bordisms are piecewise linear; equivalence is piecewise linear homeomorphism relative to the ends, hence the same for every triangulation, and stands for stratified diffeomorphism. -/
def DefectBordism.toHom (W : DefectBordism M N) : M ⟶ N := Quotient.mk _ W

namespace DefectBordism

theorem exists_toHom_eq (φ : M ⟶ N) : ∃ W : DefectBordism M N, W.toHom = φ :=
  Quotient.exists_rep φ

theorem toHom_eq_toHom_iff {W V : DefectBordism M N} : W.toHom = V.toHom ↔ W.Equivalent V :=
  Quotient.eq

theorem toHom_comp (W : DefectBordism M N) (V : DefectBordism N P) :
    W.toHom ≫ V.toHom = (W.comp V).toHom :=
  rfl

theorem toHom_cylinder (M : DefectObj D) : (cylinder M).toHom = 𝟙 M :=
  rfl

end DefectBordism

namespace DefectObj

/-- Disjoint union of morphisms. -/
def tensorMor (φ : M ⟶ N) (ψ : M' ⟶ N') : M.tensor M' ⟶ N.tensor N' :=
  Quotient.map₂ DefectBordism.tensor DefectBordism.tensor_congr φ ψ

/-- The morphism that renames the vertices of `M` by `f`. -/
def renameHom (f : ℕ → ℕ) (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) : M ⟶ N :=
  Quotient.mk (DefectBordism.setoid M N) (DefectBordism.renumber f hf hN)

theorem renameHom_congr {f g : ℕ → ℕ} {hf : Set.InjOn f M.complex.vertices}
    {hN : N.complex = M.complex.map f} {hg : Set.InjOn g M.complex.vertices}
    {hN' : N.complex = M.complex.map g} (h : Set.EqOn f g M.complex.vertices) :
    renameHom f hf hN = renameHom g hg hN' :=
  Quotient.sound (Prebordism.renumber_collarEquiv_renumber hf hN h)

theorem renameHom_eq_id {f : ℕ → ℕ} {hf : Set.InjOn f M.complex.vertices}
    {hN : M.complex = M.complex.map f} (h : Set.EqOn f id M.complex.vertices) :
    renameHom f hf hN = 𝟙 M :=
  Quotient.sound (Prebordism.renumber_collarEquiv_cylinder h)

theorem injOn_comp {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g N.complex.vertices) :
    Set.InjOn (g ∘ f) M.complex.vertices := by
  rw [hN, StratifiedComplex.vertices_map hf] at hg
  exact hg.comp hf (Set.mapsTo_image _ _)

theorem complex_comp {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g N.complex.vertices)
    (hP : P.complex = N.complex.map g) : P.complex = M.complex.map (g ∘ f) := by
  rw [hN, StratifiedComplex.vertices_map hf] at hg
  rw [hP, hN, StratifiedComplex.map_map hf hg]

theorem renameHom_comp {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g N.complex.vertices)
    (hP : P.complex = N.complex.map g) :
    renameHom f hf hN ≫ renameHom g hg hP =
      renameHom (g ∘ f) (injOn_comp hf hN hg) (complex_comp hf hN hg hP) :=
  Quotient.sound (Prebordism.renumber_comp_renumber_collarEquiv hf hN hg hP
    (injOn_comp hf hN hg) (complex_comp hf hN hg hP) fun _ _ => rfl)

theorem injOn_pairMap {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hg : Set.InjOn g M'.complex.vertices) :
    Set.InjOn (pairMap f g) (M.tensor M').complex.vertices := by
  intro a ha b hb h
  rcases DefectTQFT.mem_vertices_tensor M M' a ha with ⟨a, hva, rfl⟩ | ⟨a, hva, rfl⟩ <;>
    rcases DefectTQFT.mem_vertices_tensor M M' b hb with ⟨b, hvb, rfl⟩ | ⟨b, hvb, rfl⟩ <;>
    simp only [pairMap_two_mul, pairMap_two_mul_add_one] at h
  · rw [hf hva hvb (by omega)]
  · omega
  · omega
  · rw [hg hva hvb (by omega)]

theorem complex_pairMap {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g M'.complex.vertices)
    (hN' : N'.complex = M'.complex.map g) :
    (N.tensor N').complex = (M.tensor M').complex.map (pairMap f g) := by
  show (N.complex.map (2 * ·)).union (N'.complex.map (2 * · + 1)) =
    ((M.complex.map (2 * ·)).union (M'.complex.map (2 * · + 1))).map (pairMap f g)
  rw [StratifiedComplex.map_two_union ((injOn_pairMap hf hg).mono
    StratifiedComplex.vertices_union.ge), hN, hN',
    StratifiedComplex.map_map hf (injOn_two_mul _),
    StratifiedComplex.map_map hg (injOn_two_mul_add_one _)]
  refine congrArg₂ _ (congrArg _ (funext fun a => ?_)) (congrArg _ (funext fun a => ?_)) <;> simp

theorem tensorMor_renameHom {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g M'.complex.vertices)
    (hN' : N'.complex = M'.complex.map g) :
    tensorMor (renameHom f hf hN) (renameHom g hg hN') =
      renameHom (pairMap f g) (injOn_pairMap hf hg) (complex_pairMap hf hN hg hN') :=
  Quotient.sound (Prebordism.renumber_tensor_renumber_collarEquiv hf hN hg hN'
    (injOn_pairMap hf hg) (complex_pairMap hf hN hg hN') (fun v _ => pairMap_two_mul f g v)
    fun v _ => pairMap_two_mul_add_one f g v)

/-- The isomorphism that renames vertices by `f`, with inverse given by a left inverse `g`. -/
def renameIso (f g : ℕ → ℕ) (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g N.complex.vertices)
    (hM : M.complex = N.complex.map g) (hgf : ∀ v ∈ M.complex.vertices, g (f v) = v) : M ≅ N where
  hom := renameHom f hf hN
  inv := renameHom g hg hM
  hom_inv_id := (renameHom_comp hf hN hg hM).trans (renameHom_eq_id hgf)
  inv_hom_id := (renameHom_comp hg hM hf hN).trans (renameHom_eq_id fun w hw => by
    rw [hN, StratifiedComplex.vertices_map hf] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    simp [hgf v hv])

theorem injOn_assocRenameInv (M N P : DefectObj D) :
    Set.InjOn assocRenameInv (M.tensor (N.tensor P)).complex.vertices := by
  intro a ha b hb h
  rw [complex_assoc, StratifiedComplex.vertices_map injective_assocRename.injOn] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, rfl⟩ := hb
  rw [assocRenameInv_assocRename, assocRenameInv_assocRename] at h
  rw [h]

theorem complex_empty_tensor (M : DefectObj D) :
    ((DefectObj.empty D).tensor M).complex = M.complex.map (2 * · + 1) :=
  (congrArg (StratifiedComplex.union · _) (StratifiedComplex.map_empty _)).trans
    StratifiedComplex.empty_union

theorem complex_tensor_empty (M : DefectObj D) :
    (M.tensor (DefectObj.empty D)).complex = M.complex.map (2 * ·) :=
  (congrArg (StratifiedComplex.union _) (StratifiedComplex.map_empty _)).trans
    StratifiedComplex.union_empty

theorem injOn_half_emptyTensor (M : DefectObj D) :
    Set.InjOn (· / 2) ((DefectObj.empty D).tensor M).complex.vertices :=
  StratifiedComplex.injOn_half_left M.complex

theorem complex_half_emptyTensor (M : DefectObj D) :
    M.complex = ((DefectObj.empty D).tensor M).complex.map (· / 2) :=
  (StratifiedComplex.map_half_left M.complex).symm

theorem injOn_half_tensorEmpty (M : DefectObj D) :
    Set.InjOn (· / 2) (M.tensor (DefectObj.empty D)).complex.vertices :=
  StratifiedComplex.injOn_half_right M.complex

theorem complex_half_tensorEmpty (M : DefectObj D) :
    M.complex = (M.tensor (DefectObj.empty D)).complex.map (· / 2) :=
  (StratifiedComplex.map_half_right M.complex).symm

theorem half_inverse_left (M : DefectObj D) :
    ∀ v ∈ ((DefectObj.empty D).tensor M).complex.vertices, 2 * (v / 2) + 1 = v := fun v hv => by
  rw [complex_empty_tensor, StratifiedComplex.vertices_map (injOn_two_mul_add_one _)] at hv
  obtain ⟨a, -, rfl⟩ := hv
  simp only
  omega

theorem half_inverse_right (M : DefectObj D) :
    ∀ v ∈ (M.tensor (DefectObj.empty D)).complex.vertices, 2 * (v / 2) = v := fun v hv => by
  rw [complex_tensor_empty, StratifiedComplex.vertices_map (injOn_two_mul _)] at hv
  obtain ⟨a, -, rfl⟩ := hv
  simp only
  omega

/-- Rebracketing three summands, as an isomorphism. -/
def assocIso (M N P : DefectObj D) : (M.tensor N).tensor P ≅ M.tensor (N.tensor P) :=
  renameIso assocRename assocRenameInv injective_assocRename.injOn (complex_assoc M N P)
    (injOn_assocRenameInv M N P) (complex_assocInv M N P) fun v _ => assocRenameInv_assocRename v

/-- Dropping an empty first summand, as an isomorphism. -/
def emptyTensorIso (M : DefectObj D) : (DefectObj.empty D).tensor M ≅ M :=
  renameIso (· / 2) (2 * · + 1) (injOn_half_emptyTensor M)
    (complex_half_emptyTensor M) (injOn_two_mul_add_one _)
    (complex_empty_tensor M) (half_inverse_left M)

/-- Dropping an empty second summand, as an isomorphism. -/
def tensorEmptyIso (M : DefectObj D) : M.tensor (DefectObj.empty D) ≅ M :=
  renameIso (· / 2) (2 * ·) (injOn_half_tensorEmpty M)
    (complex_half_tensorEmpty M) (injOn_two_mul _)
    (complex_tensor_empty M) (half_inverse_right M)

/-- Exchanging two summands, as an isomorphism. -/
def swapIso (M N : DefectObj D) : M.tensor N ≅ N.tensor M :=
  renameIso swapRename swapRename injective_swapRename.injOn (complex_swap M N)
    injective_swapRename.injOn (complex_swap N M) fun v _ => swapRename_swapRename v

theorem tensorMor_id (M N : DefectObj D) : tensorMor (𝟙 M) (𝟙 N) = 𝟙 (M.tensor N) :=
  Quotient.sound (Prebordism.CollarEquiv.of_iso (Prebordism.hasEnds_cylinder _)
    ((Prebordism.hasEnds_cylinder M).tensor (Prebordism.hasEnds_cylinder N))
    (Prebordism.isoRelEnds_tensor_cylinder M N)).symm

theorem tensorMor_comp {M₁ N₁ P₁ M₂ N₂ P₂ : DefectObj D} (φ₁ : M₁ ⟶ N₁) (φ₂ : M₂ ⟶ N₂)
    (ψ₁ : N₁ ⟶ P₁) (ψ₂ : N₂ ⟶ P₂) :
    tensorMor φ₁ φ₂ ≫ tensorMor ψ₁ ψ₂ = tensorMor (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂) := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ₁
  obtain ⟨W', rfl⟩ := DefectBordism.exists_toHom_eq φ₂
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ₁
  obtain ⟨V', rfl⟩ := DefectBordism.exists_toHom_eq ψ₂
  exact Quotient.sound (Prebordism.CollarEquiv.of_iso
    ((W.hasEnds.tensor W'.hasEnds).comp (V.hasEnds.tensor V'.hasEnds))
    ((W.hasEnds.comp V.hasEnds).tensor (W'.hasEnds.comp V'.hasEnds))
    (Prebordism.isoRelEnds_tensor_comp W.hasEnds V.hasEnds W'.hasEnds V'.hasEnds))

theorem assocIso_naturality {M₁ M₂ M₃ N₁ N₂ N₃ : DefectObj D} (φ₁ : M₁ ⟶ N₁) (φ₂ : M₂ ⟶ N₂)
    (φ₃ : M₃ ⟶ N₃) : tensorMor (tensorMor φ₁ φ₂) φ₃ ≫ (assocIso N₁ N₂ N₃).hom =
      (assocIso M₁ M₂ M₃).hom ≫ tensorMor φ₁ (tensorMor φ₂ φ₃) := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ₁
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq φ₂
  obtain ⟨U, rfl⟩ := DefectBordism.exists_toHom_eq φ₃
  exact Quotient.sound
    (Prebordism.tensor_comp_renumber_assoc_collarEquiv W.hasEnds V.hasEnds U.hasEnds)

theorem emptyTensorIso_naturality (φ : M ⟶ N) :
    tensorMor (𝟙 (DefectObj.empty D)) φ ≫ (emptyTensorIso N).hom =
      (emptyTensorIso M).hom ≫ φ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  exact Quotient.sound (Prebordism.cylinder_tensor_comp_renumber_collarEquiv W.hasEnds)

theorem tensorEmptyIso_naturality (φ : M ⟶ N) :
    tensorMor φ (𝟙 (DefectObj.empty D)) ≫ (tensorEmptyIso N).hom =
      (tensorEmptyIso M).hom ≫ φ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  exact Quotient.sound (Prebordism.tensor_cylinder_comp_renumber_collarEquiv W.hasEnds)

theorem swapIso_naturality (φ : M ⟶ N) (ψ : M' ⟶ N') :
    tensorMor φ ψ ≫ (swapIso N N').hom = (swapIso M M').hom ≫ tensorMor ψ φ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  exact Quotient.sound (Prebordism.tensor_comp_renumber_swap_collarEquiv W.hasEnds V.hasEnds)

theorem id_eq_renameHom (M : DefectObj D) :
    𝟙 M = renameHom id (Set.injOn_id _) (StratifiedComplex.map_id).symm :=
  (renameHom_eq_id fun _ _ => rfl).symm

theorem assocIso_pentagon (A B C E : DefectObj D) :
    tensorMor (assocIso A B C).hom (𝟙 E) ≫ (assocIso A (B.tensor C) E).hom ≫
        tensorMor (𝟙 A) (assocIso B C E).hom =
      (assocIso (A.tensor B) C E).hom ≫ (assocIso A B (C.tensor E)).hom := by
  simp only [assocIso, renameIso, id_eq_renameHom, tensorMor_renameHom, renameHom_comp]
  refine renameHom_congr fun v _ => ?_
  rcases exists_eq_four_mul_or v with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨b, rfl | rfl⟩ : ∃ b, a = 2 * b ∨ a = 2 * b + 1 := ⟨a / 2, by omega⟩ <;> simp
  · simp
  · simp

theorem assocIso_triangle (M N : DefectObj D) :
    (assocIso M (DefectObj.empty D) N).hom ≫ tensorMor (𝟙 M) (emptyTensorIso N).hom =
      tensorMor (tensorEmptyIso M).hom (𝟙 N) := by
  simp only [assocIso, emptyTensorIso, tensorEmptyIso, renameIso, id_eq_renameHom,
    tensorMor_renameHom, renameHom_comp]
  refine renameHom_congr fun v hv => ?_
  rcases DefectTQFT.mem_vertices_tensor _ N v hv with ⟨a, ha, rfl⟩ | ⟨a, -, rfl⟩
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, (half_inverse_right M a ha).symm⟩
    simp
  · simp [Nat.mul_add_div]

theorem swapIso_hexagon (A B C : DefectObj D) :
    (assocIso A B C).hom ≫ (swapIso A (B.tensor C)).hom ≫ (assocIso B C A).hom =
      tensorMor (swapIso A B).hom (𝟙 C) ≫ (assocIso B A C).hom ≫
        tensorMor (𝟙 B) (swapIso A C).hom := by
  simp only [assocIso, swapIso, renameIso, id_eq_renameHom, tensorMor_renameHom, renameHom_comp]
  refine renameHom_congr fun v _ => ?_
  rcases exists_eq_four_mul_or v with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp

theorem swapIso_hexagon_inv (A B C : DefectObj D) :
    (assocIso A B C).inv ≫ (swapIso (A.tensor B) C).hom ≫ (assocIso C A B).inv =
      tensorMor (𝟙 A) (swapIso B C).hom ≫ (assocIso A C B).inv ≫
        tensorMor (swapIso A C).hom (𝟙 B) := by
  simp only [assocIso, swapIso, renameIso, id_eq_renameHom, tensorMor_renameHom, renameHom_comp]
  refine renameHom_congr fun v _ => ?_
  rcases (⟨v / 2, by omega⟩ : ∃ a, v = 2 * a ∨ v = 2 * a + 1) with ⟨a, rfl | rfl⟩
  · simp
  · rcases (⟨a / 2, by omega⟩ : ∃ b, a = 2 * b ∨ a = 2 * b + 1) with ⟨b, rfl | rfl⟩ <;> simp

instance monoidalCategoryStruct : MonoidalCategoryStruct (DefectObj D) where
  tensorObj := tensor
  whiskerLeft M _ _ φ := tensorMor (𝟙 M) φ
  whiskerRight φ N := tensorMor φ (𝟙 N)
  tensorHom φ ψ := tensorMor φ ψ
  tensorUnit := DefectObj.empty D
  associator := assocIso
  leftUnitor := emptyTensorIso
  rightUnitor := tensorEmptyIso

/-- Disjoint union of identities is the identity. -/
theorem id_tensor_id (X Y : DefectObj D) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  tensorMor_id X Y

/-- Whiskering on the left is disjoint union with an identity. -/
theorem id_tensor (X : DefectObj D) {Y Z : DefectObj D} (f : Y ⟶ Z) :
    tensorHom (𝟙 X) f = whiskerLeft X f :=
  rfl

/-- Whiskering on the right is disjoint union with an identity. -/
theorem tensor_id {X Y : DefectObj D} (f : X ⟶ Y) (Z : DefectObj D) :
    tensorHom f (𝟙 Z) = whiskerRight f Z :=
  rfl

/-- Disjoint union respects gluing. -/
theorem tensor_comp_tensor {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : DefectObj D} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  tensorMor_comp f₁ f₂ g₁ g₂

/-- The associator is natural. -/
theorem associator_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : DefectObj D} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) : tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) :=
  assocIso_naturality f₁ f₂ f₃

/-- The left unitor is natural. -/
theorem leftUnitor_natural {X Y : DefectObj D} (f : X ⟶ Y) :
    tensorHom (𝟙 (𝟙_ (DefectObj D))) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f :=
  emptyTensorIso_naturality f

/-- The right unitor is natural. -/
theorem rightUnitor_natural {X Y : DefectObj D} (f : X ⟶ Y) :
    tensorHom f (𝟙 (𝟙_ (DefectObj D))) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f :=
  tensorEmptyIso_naturality f

/-- The pentagon commutes. -/
theorem pentagon_equation (W X Y Z : DefectObj D) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫
        (associator W (tensorObj X Y) Z).hom ≫ tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom :=
  assocIso_pentagon W X Y Z

/-- The triangle commutes. -/
theorem triangle_equation (X Y : DefectObj D) :
    (associator X (𝟙_ (DefectObj D)) Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) :=
  assocIso_triangle X Y

/-- The monoidal category of decorated defect bordisms under disjoint union, the empty manifold
being the unit. In dimensions up to three it is equivalent, as a symmetric monoidal category, to
that of decorated manifolds with smooth strata (`DefectTQFT.DefectObj.exists_equivalence`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
Convention: disjoint union renames the vertices `v` of the first summand to `2 * v` and `w` of the second to `2 * w + 1`; associator and unitors are the cylinders read through the renamings between the bracketings. -/
instance monoidalCategory : MonoidalCategory (DefectObj D) :=
  .ofTensorHom
    (id_tensorHom_id := id_tensor_id)
    (id_tensorHom := id_tensor)
    (tensorHom_id := tensor_id)
    (tensorHom_comp_tensorHom := tensor_comp_tensor)
    (associator_naturality := associator_natural)
    (leftUnitor_naturality := leftUnitor_natural)
    (rightUnitor_naturality := rightUnitor_natural)
    (pentagon := pentagon_equation)
    (triangle := triangle_equation)

/-- The braiding is natural in the second summand. -/
theorem braiding_natural_right (X : DefectObj D) {Y Z : DefectObj D} (f : Y ⟶ Z) :
    X ◁ f ≫ (swapIso _ _ : X ⊗ Z ≅ Z ⊗ X).hom = (swapIso _ _ : X ⊗ Y ≅ Y ⊗ X).hom ≫ f ▷ X :=
  swapIso_naturality (𝟙 X) f

/-- The braiding is natural in the first summand. -/
theorem braiding_natural_left {X Y : DefectObj D} (f : X ⟶ Y) (Z : DefectObj D) :
    f ▷ Z ≫ (swapIso _ _ : Y ⊗ Z ≅ Z ⊗ Y).hom = (swapIso _ _ : X ⊗ Z ≅ Z ⊗ X).hom ≫ Z ◁ f :=
  swapIso_naturality f (𝟙 Z)

/-- The first hexagon commutes. -/
theorem hexagon_equation (A B C : DefectObj D) :
    (α_ A B C).hom ≫ (swapIso _ _ : A ⊗ (B ⊗ C) ≅ (B ⊗ C) ⊗ A).hom ≫ (α_ B C A).hom =
      ((swapIso _ _ : A ⊗ B ≅ B ⊗ A).hom ▷ C) ≫ (α_ B A C).hom ≫
        B ◁ (swapIso _ _ : A ⊗ C ≅ C ⊗ A).hom :=
  swapIso_hexagon A B C

/-- The second hexagon commutes. -/
theorem hexagon_equation_inv (A B C : DefectObj D) :
    (α_ A B C).inv ≫ (swapIso _ _ : (A ⊗ B) ⊗ C ≅ C ⊗ (A ⊗ B)).hom ≫ (α_ C A B).inv =
      A ◁ (swapIso _ _ : B ⊗ C ≅ C ⊗ B).hom ≫ (α_ A C B).inv ≫
        ((swapIso _ _ : A ⊗ C ≅ C ⊗ A).hom ▷ B) :=
  swapIso_hexagon_inv A B C

/-- The braiding is its own inverse. -/
theorem braiding_symmetry (A B : DefectObj D) :
    (swapIso _ _ : A ⊗ B ≅ B ⊗ A).hom ≫ (swapIso _ _ : B ⊗ A ≅ A ⊗ B).hom = 𝟙 (A ⊗ B) :=
  (swapIso A B).hom_inv_id

/-- The symmetric monoidal category of decorated defect bordisms, the braiding being the cylinder
on a disjoint union with its outgoing summands exchanged. In dimensions up to three it is
equivalent, as a symmetric monoidal category, to that of decorated manifolds with smooth strata
(`DefectTQFT.DefectObj.exists_equivalence`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
Convention: the braiding `M ⊗ N ⟶ N ⊗ M` is the cylinder read through the renaming `2 * v ↦ 2 * v + 1`, `2 * w + 1 ↦ 2 * w` of the outgoing vertices. -/
instance symmetricCategory : SymmetricCategory (DefectObj D) where
  braiding := fun _ _ => swapIso _ _
  braiding_naturality_right := braiding_natural_right
  braiding_naturality_left := braiding_natural_left
  hexagon_forward := hexagon_equation
  hexagon_reverse := hexagon_equation_inv
  symmetry := braiding_symmetry

end DefectObj

end DefectTQFT

end
