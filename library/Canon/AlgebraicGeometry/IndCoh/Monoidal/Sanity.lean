import Canon.AlgebraicGeometry.IndCoh.Monoidal
import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild
import Canon.CategoryTheory.Triangulated.Singularity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite ZeroObject

namespace IndCohMonoidalSanity

variable {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]

section Bimodules

/-- `G` as a `(G, N)`-bimodule, the regular left action and the right action restricted
along `ι : N → G`. -/
def restrictRight (G N : Mon 𝒟) (ι : N ⟶ G) : Bimod G N where
  X := G.X
  actLeft := MonObj.mul
  one_actLeft := MonObj.one_mul G.X
  left_assoc := MonObj.mul_assoc G.X
  actRight := G.X ◁ ι.hom ≫ MonObj.mul
  actRight_one := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, MonObj.mul_one]
  right_assoc := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, comp_whiskerRight, Category.assoc,
      ← whisker_exchange_assoc, MonObj.mul_assoc, MonoidalCategory.tensorHom_def]
    monoidal
  middle_assoc := by
    rw [← whisker_exchange_assoc, MonObj.mul_assoc]
    monoidal

/-- The unit law of the action of `N` on `𝟙` through `e : N → 𝟙`. -/
theorem unitThrough_aux_one (N : 𝒟) [MonObj N] (e : N ⟶ 𝟙_ 𝒟) (he : MonObj.one ≫ e = 𝟙 _) :
    MonObj.one ▷ 𝟙_ 𝒟 ≫ (ρ_ N).hom ≫ e = (λ_ (𝟙_ 𝒟)).hom := by
  rw [rightUnitor_naturality_assoc, he, Category.comp_id, unitors_equal]

/-- The associativity law of the action of `N` on `𝟙` through `e : N → 𝟙`. -/
theorem unitThrough_aux_assoc (N : 𝒟) [MonObj N] (e : N ⟶ 𝟙_ 𝒟)
    (he : MonObj.mul ≫ e = (e ⊗ₘ e) ≫ (λ_ _).hom) :
    MonObj.mul ▷ 𝟙_ 𝒟 ≫ (ρ_ N).hom ≫ e =
      (α_ N N (𝟙_ 𝒟)).hom ≫ N ◁ ((ρ_ N).hom ≫ e) ≫ (ρ_ N).hom ≫ e := by
  rw [rightUnitor_naturality_assoc, he, tensorHom_def', ← rightUnitor_naturality e]
  monoidal

/-- The middle associativity of `𝟙` with `N` acting through `e : N → 𝟙`. -/
theorem unitThrough_aux_middle (N : 𝒟) (e : N ⟶ 𝟙_ 𝒟) :
    ((ρ_ N).hom ≫ e) ▷ 𝟙_ 𝒟 ≫ (λ_ (𝟙_ 𝒟)).hom =
      (α_ N (𝟙_ 𝒟) (𝟙_ 𝒟)).hom ≫ N ◁ (λ_ (𝟙_ 𝒟)).hom ≫ (ρ_ N).hom ≫ e := by
  rw [← rightUnitor_naturality e]
  monoidal

/-- `Vect = 𝟙` as an `(N, 𝟙)`-bimodule, `N` acting through the augmentation `ε`. -/
def unitThrough (N : Mon 𝒟) (ε : N ⟶ Mon.trivial 𝒟) : Bimod N (Mon.trivial 𝒟) where
  X := 𝟙_ 𝒟
  actLeft := (ρ_ N.X).hom ≫ ε.hom
  one_actLeft := unitThrough_aux_one N.X ε.hom (IsMonHom.one_hom ε.hom)
  left_assoc := unitThrough_aux_assoc N.X ε.hom (IsMonHom.mul_hom ε.hom)
  actRight := (λ_ (𝟙_ 𝒟)).hom
  actRight_one := by
    change 𝟙_ 𝒟 ◁ 𝟙 (𝟙_ 𝒟) ≫ (λ_ (𝟙_ 𝒟)).hom = (ρ_ (𝟙_ 𝒟)).hom
    monoidal
  right_assoc := by
    change 𝟙_ 𝒟 ◁ (λ_ (𝟙_ 𝒟)).hom ≫ (λ_ (𝟙_ 𝒟)).hom =
      (α_ (𝟙_ 𝒟) (𝟙_ 𝒟) (𝟙_ 𝒟)).inv ≫ (λ_ (𝟙_ 𝒟)).hom ▷ 𝟙_ 𝒟 ≫ (λ_ (𝟙_ 𝒟)).hom
    monoidal
  middle_assoc := unitThrough_aux_middle N.X ε.hom

end Bimodules

section RelativeTensor

variable [HasCoequalizers 𝒟]

omit [MonoidalCategory 𝒟] in
/-- The coequalizer of two equal maps is their target. -/
theorem coequalizer_iso_of_eq {X Y : 𝒟} {f g : X ⟶ Y} (hfg : f = g) :
    Nonempty (coequalizer f g ≅ Y) := by
  subst hfg
  exact ⟨coequalizer.isoTargetOfSelf f⟩

omit [MonoidalCategory 𝒟] in
/-- A split fork presents its target as the coequalizer. -/
theorem coequalizer_iso_of_split {X Y Z : 𝒟} (f g : X ⟶ Y) (π : Y ⟶ Z) (s : Z ⟶ Y)
    (t : Y ⟶ X) (hc : f ≫ π = g ≫ π) (hs : s ≫ π = 𝟙 Z) (hf : t ≫ f = 𝟙 Y)
    (hg : t ≫ g = π ≫ s) : Nonempty (coequalizer f g ≅ Z) := by
  refine ⟨(colimit.isColimit _).coconePointUniqueUpToIso
    (Cofork.IsColimit.mk (Cofork.ofπ π hc) (fun c => s ≫ c.π) ?_ ?_)⟩
  · intro c
    change π ≫ s ≫ c.π = c.π
    rw [← Category.assoc, ← hg, Category.assoc, ← c.condition, ← Category.assoc, hf,
      Category.id_comp]
  · intro c m hm
    rw [← hm]
    change m = s ≫ π ≫ m
    rw [← Category.assoc, hs, Category.id_comp]

/-- Over the trivial algebra (`N = 𝟙`, `ι` its unit, `ε = id`) the relative tensor product is
the plain tensor product `G ⊗ Vect`. -/
theorem tensorOverAugmentation_trivial (G : Mon 𝒟) :
    Nonempty (Mon.tensorOverAugmentation G (Mon.trivial 𝒟) default (𝟙 _) ≅ G.X ⊗ 𝟙_ 𝒟) := by
  unfold Mon.tensorOverAugmentation
  have h : (G.X ◁ (default : Mon.trivial 𝒟 ⟶ G).hom ≫ MonObj.mul) ▷ 𝟙_ 𝒟 =
      (α_ G.X (Mon.trivial 𝒟).X (𝟙_ 𝒟)).hom ≫
        G.X ◁ ((ρ_ (Mon.trivial 𝒟).X).hom ≫ (𝟙 (Mon.trivial 𝒟) : Mon.trivial 𝒟 ⟶ _).hom) := by
    change (G.X ◁ MonObj.one ≫ MonObj.mul) ▷ 𝟙_ 𝒟 =
      (α_ G.X (𝟙_ 𝒟) (𝟙_ 𝒟)).hom ≫ G.X ◁ ((ρ_ (𝟙_ 𝒟)).hom ≫ 𝟙 (𝟙_ 𝒟))
    rw [MonObj.mul_one]
    monoidal
  exact coequalizer_iso_of_eq h

omit [HasCoequalizers 𝒟] in
/-- The first relation of the split fork for `G ⊗_G Vect`. -/
theorem self_aux_hc (G : 𝒟) [MonObj G] (e : G ⟶ 𝟙_ 𝒟)
    (he : MonObj.mul ≫ e = (e ⊗ₘ e) ≫ (λ_ _).hom) :
    (MonObj.mul ▷ 𝟙_ 𝒟) ≫ (ρ_ G).hom ≫ e =
      ((α_ G G (𝟙_ 𝒟)).hom ≫ G ◁ ((ρ_ G).hom ≫ e)) ≫ (ρ_ G).hom ≫ e := by
  rw [rightUnitor_naturality_assoc, he, tensorHom_def']
  monoidal

omit [HasCoequalizers 𝒟] in
/-- The splitting relation of the split fork for `G ⊗_G Vect`. -/
theorem self_aux_hg (G : 𝒟) [MonObj G] (e : G ⟶ 𝟙_ 𝒟) :
    (((λ_ G).inv ≫ MonObj.one ▷ G) ▷ 𝟙_ 𝒟) ≫ (α_ G G (𝟙_ 𝒟)).hom ≫ G ◁ ((ρ_ G).hom ≫ e) =
      ((ρ_ G).hom ≫ e) ≫ MonObj.one ≫ (ρ_ G).inv := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]
  monoidal

omit [HasCoequalizers 𝒟] in
/-- The unit relation of the split fork for `G ⊗_G Vect`. -/
theorem self_aux_hs (G : 𝒟) [MonObj G] (e : G ⟶ 𝟙_ 𝒟) :
    (MonObj.one ≫ (ρ_ G).inv) ≫ (ρ_ G).hom ≫ e = MonObj.one ≫ e := by
  rw [Category.assoc, Iso.inv_hom_id_assoc]

omit [HasCoequalizers 𝒟] in
/-- The section relation of the split fork for `G ⊗_G Vect`. -/
theorem self_aux_hf (G : 𝒟) [MonObj G] :
    (((λ_ G).inv ≫ MonObj.one ▷ G) ▷ 𝟙_ 𝒟) ≫ MonObj.mul ▷ 𝟙_ 𝒟 = 𝟙 _ := by
  rw [← comp_whiskerRight, Category.assoc, MonObj.one_mul, Iso.inv_hom_id, id_whiskerRight]

/-- `G ⊗_G Vect ≅ Vect`: restricted along the identity, for any augmentation `ε`, the relative
tensor product is the unit. Fails if the balancing relation is dropped or uses the wrong maps. -/
theorem tensorOverAugmentation_self (G : Mon 𝒟) (ε : G ⟶ Mon.trivial 𝒟) :
    Nonempty (Mon.tensorOverAugmentation G G (𝟙 G) ε ≅ 𝟙_ 𝒟) := by
  unfold Mon.tensorOverAugmentation
  have h1 : G.X ◁ (𝟙 G : G ⟶ G).hom ≫ MonObj.mul = MonObj.mul (X := G.X) := by
    rw [Mon.id_hom', MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact coequalizer_iso_of_split _ _ ((ρ_ G.X).hom ≫ ε.hom) (MonObj.one ≫ (ρ_ G.X).inv)
    (((λ_ G.X).inv ≫ MonObj.one ▷ G.X) ▷ 𝟙_ 𝒟)
    (by rw [h1]; exact self_aux_hc G.X ε.hom (IsMonHom.mul_hom ε.hom))
    ((self_aux_hs G.X ε.hom).trans (IsMonHom.one_hom ε.hom))
    (by rw [h1]; exact self_aux_hf G.X) (self_aux_hg G.X ε.hom)

/-- Agreement with Mathlib: `G ⊗_N Vect` is `TensorBimod.X` of `G`, as a `(G, N)`-bimodule
restricted along `ι`, and `Vect = 𝟙`, as an `(N, 𝟙)`-bimodule through `ε`. -/
theorem tensorOverAugmentation_eq_tensorBimod (G N : Mon 𝒟) (ι : N ⟶ G)
    (ε : N ⟶ Mon.trivial 𝒟) :
    Mon.tensorOverAugmentation G N ι ε =
      Bimod.TensorBimod.X (restrictRight G N ι) (unitThrough N ε) := rfl

end RelativeTensor

section Diagonal

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

/-- The algebra `IndCoh^!(S)` has underlying object `F(S)`. -/
theorem diagonalMon_X (F : Cᵒᵖ ⥤ 𝒟) [F.LaxMonoidal] (S : C) :
    ((Functor.diagonalMon F).obj (op S)).X = F.obj (op S) := rfl

/-- The product of `IndCoh^!(S)` is `⊠` followed by `Δ_S^!`. -/
theorem diagonalMon_mul (F : Cᵒᵖ ⥤ 𝒟) [F.LaxMonoidal] (S : C) :
    MonObj.mul (X := ((Functor.diagonalMon F).obj (op S)).X) =
      Functor.LaxMonoidal.μ F (op S) (op S) ≫ F.map (lift (𝟙 S) (𝟙 S)).op := rfl

/-- The unit of `IndCoh^!(S)` is `p_S^!` of the unit of `IndCoh^!(pt)`. -/
theorem diagonalMon_one (F : Cᵒᵖ ⥤ 𝒟) [F.LaxMonoidal] (S : C) :
    MonObj.one (X := ((Functor.diagonalMon F).obj (op S)).X) =
      Functor.LaxMonoidal.ε F ≫ F.map (toUnit S).op := rfl

/-- Degenerate case: at the point `S = pt` the unit of `IndCoh^!(pt)` is the unit `ε` of the lax
monoidal structure `⊠`. -/
theorem diagonalMon_one_unit (F : Cᵒᵖ ⥤ 𝒟) [F.LaxMonoidal] :
    MonObj.one (X := ((Functor.diagonalMon F).obj (op (𝟙_ C))).X) =
      Functor.LaxMonoidal.ε F := by
  rw [diagonalMon_one, toUnit_unit, op_id]
  exact (congrArg (Functor.LaxMonoidal.ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)

variable [BraidedCategory C] [BraidedCategory 𝒟]

/-- The commutative algebra `IndCoh^!(Y)` has underlying object `F(Y)`. -/
theorem diagonalCommMon_X (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] (S : C) :
    ((Functor.diagonalCommMon F).obj (op S)).X = F.obj (op S) := rfl

/-- The product of `IndCoh^!(Y)` is `⊠` followed by `Δ_Y^!`. -/
theorem diagonalCommMon_mul (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] (S : C) :
    MonObj.mul (X := ((Functor.diagonalCommMon F).obj (op S)).X) =
      Functor.LaxMonoidal.μ F (op S) (op S) ≫ F.map (lift (𝟙 S) (𝟙 S)).op := rfl

/-- The unit of `IndCoh^!(Y)` is `ω_Y = p_Y^!(k)`. -/
theorem diagonalCommMon_one (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] (S : C) :
    MonObj.one (X := ((Functor.diagonalCommMon F).obj (op S)).X) =
      Functor.LaxMonoidal.ε F ≫ F.map (toUnit S).op := rfl

/-- Degenerate case: at the point `Y = pt` the unit `ω_pt` is the unit `ε` of `⊠`. -/
theorem diagonalCommMon_one_unit (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] :
    MonObj.one (X := ((Functor.diagonalCommMon F).obj (op (𝟙_ C))).X) =
      Functor.LaxMonoidal.ε F := by
  rw [diagonalCommMon_one, toUnit_unit, op_id]
  exact (congrArg (Functor.LaxMonoidal.ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)

/-- Functoriality: for `f : S → Y`, `f^!` is a map of commutative algebras
`IndCoh^!(Y) → IndCoh^!(S)` with underlying map `F(f)`. -/
theorem diagonalCommMon_map_hom (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] {S Y : C} (f : S ⟶ Y) :
    ((Functor.diagonalCommMon F).map f.op).hom.hom = F.map f.op := rfl

/-- Forgetting commutativity gives the lift of §A.6.1 (`Functor.diagonalMon`). -/
theorem diagonalCommMon_forget₂Mon (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] :
    Functor.diagonalCommMon F ⋙ CommMon.forget₂Mon 𝒟 = Functor.diagonalMon F := rfl

end Diagonal

section Duality

/-- The transpose `X → Y'` of `f : X ⊗ Y → 𝟙` pairs back to `f`. -/
theorem transpose_eval {X Y Y' : 𝒟} [ExactPairing Y Y'] (f : X ⊗ Y ⟶ 𝟙_ 𝒟) :
    ((tensorRightHomEquiv X Y Y' (𝟙_ 𝒟) f ≫ (λ_ Y').hom) ▷ Y) ≫ ε_ Y Y' = f := by
  generalize hg : tensorRightHomEquiv X Y Y' (𝟙_ 𝒟) f = g
  have h : (tensorRightHomEquiv X Y Y' (𝟙_ 𝒟)).symm g = f := by
    rw [← hg, Equiv.symm_apply_apply]
  rw [← h]
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- A map `g : X → Y'` pairing to `f` is the transpose of `f`. -/
theorem eq_transpose {X Y Y' : 𝒟} [ExactPairing Y Y'] (f : X ⊗ Y ⟶ 𝟙_ 𝒟) (g : X ⟶ Y')
    (h : (g ▷ Y) ≫ ε_ Y Y' = f) : g = tensorRightHomEquiv X Y Y' (𝟙_ 𝒟) f ≫ (λ_ Y').hom := by
  have h' : (tensorRightHomEquiv X Y Y' (𝟙_ 𝒟)).symm (g ≫ (λ_ Y').inv) = f := by
    rw [← h]
    dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  rw [← h', Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Maps into a dual are determined by their pairings. -/
theorem eq_of_pairing_eq {X Y Y' : 𝒟} [ExactPairing Y Y'] {g g' : X ⟶ Y'}
    (h : (g ▷ Y) ≫ ε_ Y Y' = (g' ▷ Y) ≫ ε_ Y Y') : g = g' := by
  rw [eq_transpose ((g ▷ Y) ≫ ε_ Y Y') g rfl, eq_transpose ((g ▷ Y) ≫ ε_ Y Y') g' h.symm]

/-- `⟨φ · a, b⟩ = ⟨φ, a b⟩` for the right action of `IndCoh^!` on its dual `IndCoh_*`. -/
theorem dualRightAction_transpose (A : Mon 𝒟) (Ad : 𝒟) [ExactPairing A.X Ad] :
    (A.dualRightAction Ad ▷ A.X) ≫ ε_ A.X Ad =
      (α_ Ad A.X A.X).hom ≫ Ad ◁ MonObj.mul ≫ ε_ A.X Ad :=
  transpose_eval _

/-- Unit law of the right action on the dual: `φ · 1 = φ`. -/
theorem dualRightAction_one (A : Mon 𝒟) (Ad : 𝒟) [ExactPairing A.X Ad] :
    Ad ◁ MonObj.one ≫ A.dualRightAction Ad = (ρ_ Ad).hom := by
  apply eq_of_pairing_eq (Y := A.X)
  rw [comp_whiskerRight, Category.assoc, dualRightAction_transpose,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, MonObj.one_mul]
  monoidal

/-- Associativity law of the right action on the dual: `(φ · a) · b = φ · (a b)`. -/
theorem dualRightAction_mul (A : Mon 𝒟) (Ad : 𝒟) [ExactPairing A.X Ad] :
    Ad ◁ MonObj.mul ≫ A.dualRightAction Ad =
      (α_ Ad A.X A.X).inv ≫ A.dualRightAction Ad ▷ A.X ≫ A.dualRightAction Ad := by
  apply eq_of_pairing_eq (Y := A.X)
  rw [comp_whiskerRight, Category.assoc, dualRightAction_transpose,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, MonObj.mul_assoc,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    dualRightAction_transpose, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    dualRightAction_transpose]
  monoidal

variable [BraidedCategory 𝒟]

/-- `⟨a · φ, b⟩ = ⟨φ, a b⟩` for the action of `IndCoh^!` on its dual `IndCoh_*`. -/
theorem dualAction_transpose (A : Mon 𝒟) [IsCommMonObj A.X] (Ad : 𝒟) [ExactPairing A.X Ad] :
    (((β_ A.X Ad).inv ≫ Mon.dualAction A Ad) ▷ A.X) ≫ ε_ A.X Ad =
      (α_ Ad A.X A.X).hom ≫ Ad ◁ MonObj.mul ≫ ε_ A.X Ad := by
  rw [Mon.dualAction, Iso.inv_hom_id_assoc]
  exact dualRightAction_transpose A Ad

/-- The action on the dual is the only map with `⟨a · φ, b⟩ = ⟨φ, a b⟩`. -/
theorem dualAction_unique (A : Mon 𝒟) [IsCommMonObj A.X] (Ad : 𝒟) [ExactPairing A.X Ad]
    (g : Ad ⊗ A.X ⟶ Ad)
    (h : (g ▷ A.X) ≫ ε_ A.X Ad = (α_ Ad A.X A.X).hom ≫ Ad ◁ MonObj.mul ≫ ε_ A.X Ad) :
    (β_ A.X Ad).hom ≫ g = Mon.dualAction A Ad := by
  rw [Mon.dualAction, Mon.dualRightAction, eq_transpose _ g h]

/-- Unit law of the action of `IndCoh^!(S)` on `IndCoh_*(S)`: `1 · φ = φ`. -/
theorem dualAction_one_smul (A : Mon 𝒟) [IsCommMonObj A.X] (Ad : 𝒟) [ExactPairing A.X Ad] :
    MonObj.one ▷ Ad ≫ Mon.dualAction A Ad = (λ_ Ad).hom := by
  rw [Mon.dualAction, BraidedCategory.braiding_naturality_left_assoc, dualRightAction_one,
    braiding_rightUnitor]

/-- Associativity law of the action of `IndCoh^!(S)` on `IndCoh_*(S)`: `(a b) · φ = a · (b · φ)`,
for commutative `A` (false in general: `A = M₂(k)` in `Vect`). -/
theorem dualAction_mul_smul (A : Mon 𝒟) [IsCommMonObj A.X] (Ad : 𝒟) [ExactPairing A.X Ad] :
    MonObj.mul ▷ Ad ≫ Mon.dualAction A Ad =
      (α_ A.X A.X Ad).hom ≫ A.X ◁ Mon.dualAction A Ad ≫ Mon.dualAction A Ad := by
  have hβ : (β_ (A.X ⊗ A.X) Ad).hom ≫ Ad ◁ (β_ A.X A.X).hom ≫ (α_ Ad A.X A.X).inv =
      (α_ A.X A.X Ad).hom ≫ A.X ◁ (β_ A.X Ad).hom ≫ (β_ A.X (Ad ⊗ A.X)).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    monoidal
  rw [Mon.dualAction, BraidedCategory.braiding_naturality_left_assoc,
    ← IsCommMonObj.mul_comm A.X, whiskerLeft_comp_assoc, dualRightAction_mul,
    whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right_assoc,
    reassoc_of% hβ]

/-- The action of `IndCoh^!(S)` on `IndCoh_*(S)` packaged as Mathlib's module object. -/
@[reducible] noncomputable def dualActionModObj (A : Mon 𝒟) [IsCommMonObj A.X] (Ad : 𝒟)
    [ExactPairing A.X Ad] : ModObj A.X Ad where
  smul := Mon.dualAction A Ad
  one_smul := dualAction_one_smul A Ad
  mul_smul := dualAction_mul_smul A Ad

/-- Degenerate case: the trivial algebra `𝟙` acts on a dual of the unit by the left unitor. -/
theorem dualAction_trivial (Ad : 𝒟) [ExactPairing (𝟙_ 𝒟) Ad] :
    Mon.dualAction (Mon.mk (𝟙_ 𝒟)) Ad = (λ_ Ad).hom := by
  have h := dualAction_one_smul (Mon.mk (𝟙_ 𝒟)) Ad
  rwa [show (MonObj.one : 𝟙_ 𝒟 ⟶ 𝟙_ 𝒟) = 𝟙 _ from rfl, id_whiskerRight,
    Category.id_comp] at h

/-- `⟨c(φ), a ⊗ n⟩ = ⟨φ, a · n⟩` for the coaction dual to an action. -/
theorem dualCoaction_transpose {A N Ad Nd : 𝒟} [ExactPairing A Ad] [ExactPairing N Nd]
    (act : A ⊗ N ⟶ N) :
    ((dualCoaction act ≫ (β_ Nd Ad).inv) ▷ (A ⊗ N)) ≫ ε_ (A ⊗ N) (Nd ⊗ Ad) =
      Nd ◁ act ≫ ε_ N Nd := by
  simp only [dualCoaction, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact transpose_eval _

/-- The dual coaction is the only map with `⟨c(φ), a ⊗ n⟩ = ⟨φ, a · n⟩`. -/
theorem dualCoaction_unique {A N Ad Nd : 𝒟} [ExactPairing A Ad] [ExactPairing N Nd]
    (act : A ⊗ N ⟶ N) (c : Nd ⟶ Nd ⊗ Ad)
    (h : (c ▷ (A ⊗ N)) ≫ ε_ (A ⊗ N) (Nd ⊗ Ad) = Nd ◁ act ≫ ε_ N Nd) :
    c ≫ (β_ Nd Ad).hom = dualCoaction act := by
  rw [dualCoaction, eq_transpose _ c h, Category.assoc]

/-- Degenerate case: for `A = 𝟙` with its unit pairing, acting by the left unitor, the dual
coaction is the inverse left unitor of `Nᵈ`. -/
theorem dualCoaction_unit {N Nd : 𝒟} [ExactPairing N Nd] :
    dualCoaction (A := 𝟙_ 𝒟) (Ad := 𝟙_ 𝒟) (λ_ N).hom = (λ_ Nd).inv := by
  rw [← dualCoaction_unique (λ_ N).hom (ρ_ Nd).inv ?_, rightUnitor_inv_braiding]
  rw [ExactPairing.tensor_evaluation,
    show ε_ (𝟙_ 𝒟) (𝟙_ 𝒟) = (ρ_ (𝟙_ 𝒟)).hom from rfl]
  monoidal

end Duality

section Support

variable {A : Type w} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]
  {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ]

/-- `∅ = V(1)` is conical Zariski-closed. -/
theorem isConicalClosed_empty : PrimeSpectrum.IsConicalClosed 𝒜 (∅ : Set (PrimeSpectrum A)) :=
  ⟨{1}, fun a ha => ⟨0, by rw [Set.mem_singleton_iff.mp ha]; exact SetLike.GradedOne.one_mem⟩,
    PrimeSpectrum.zeroLocus_singleton_one.symm⟩

omit [GradedRing 𝒜] in
/-- The zero locus of one homogeneous element is conical Zariski-closed. -/
theorem isConicalClosed_zeroLocus_singleton {i : ℕ} (a : 𝒜 i) :
    PrimeSpectrum.IsConicalClosed 𝒜 (PrimeSpectrum.zeroLocus {(a : A)}) :=
  ⟨{(a : A)}, fun b hb => ⟨i, by rw [Set.mem_singleton_iff.mp hb]; exact a.2⟩, rfl⟩

/-- The zero object has empty coarse support. -/
theorem coarseSupport_zero [HasZeroObject E] (φ : EvenCentralAction 𝒜 E) :
    φ.coarseSupport (0 : E) = ∅ := by
  refine Set.eq_empty_of_subset_empty (Set.iInter_subset_of_subset ∅
    (Set.iInter_subset_of_subset isConicalClosed_empty (Set.iInter_subset_of_subset ?_ subset_rfl)))
  intro i a _ t _ f
  exact (isZero_zero E).eq_of_src _ _

/-- Degenerate case: the zero object has empty `supp End^*`. -/
theorem endSupport_zero [HasZeroObject E] (φ : EvenCentralAction 𝒜 E) :
    φ.endSupport (0 : E) = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  rintro p ⟨n, x, hx⟩
  exact p.2.ne_top ((Ideal.eq_top_iff_one _).mpr
    (hx 1 fun i => (isZero_zero E).eq_of_src _ _))

/-- If a homogeneous `a` acts by zero on `F`, then `a` vanishes on `supp End^*(F)`: the support of
`End^*(F)` lies in `V(a)` (uses the compatibility of the action with the shifts). -/
theorem endSupport_subset_zeroLocus_of_act_eq_zero (φ : EvenCentralAction 𝒜 E) {F : E}
    {i : ℕ} (a : 𝒜 i) (ha : (φ.act i a).app F = 0) :
    φ.endSupport F ⊆ PrimeSpectrum.zeroLocus {(a : A)} := by
  rintro p ⟨n, x, hx⟩
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  apply hx
  intro j
  by_cases hj : j = i
  · subst hj
    have hd : DirectSum.decompose 𝒜 (a : A) j = a :=
      Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 a.2)
    rw [hd, φ.act_shift, ha, Functor.map_zero, zero_comp, comp_zero]
  · have hd : DirectSum.decompose 𝒜 (a : A) j = 0 :=
      Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 a.2 (Ne.symm hj))
    rw [hd, map_zero, NatTrans.app_zero, comp_zero]

/-- A nonzero object on which a homogeneous `a` acts invertibly does not lie in `C_Y` for any `Y`
on which `a` vanishes (it is not in `C_{Y_a}`). -/
theorem not_withSupport_of_isIso (φ : EvenCentralAction 𝒜 E) {F : E} (hF : ¬ IsZero F)
    {i : ℕ} (a : 𝒜 i) [IsIso ((φ.act i a).app F)] {Y : Set (PrimeSpectrum A)}
    (hY : Y ⊆ PrimeSpectrum.zeroLocus {(a : A)}) : ¬ φ.withSupport Y F :=
  fun h => hF ((IsZero.iff_id_eq_zero F).mpr (h i a hY F inferInstance (𝟙 F)))

/-- `C_Y` is closed under isomorphisms. -/
theorem withSupport_of_iso (φ : EvenCentralAction 𝒜 E) {F G : E} (e : F ≅ G)
    {Y : Set (PrimeSpectrum A)} (hG : φ.withSupport Y G) : φ.withSupport Y F := by
  intro i a hY t ht f
  have h := hG i a hY t ht (e.inv ≫ f)
  rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h, comp_zero]

/-- An object of `C_Y`, `Y` conical closed, lies in `(IndCoh(G_{pt/V}) ⊗ IndCoh(Z))_Y`. -/
theorem supportSubcategory_of_withSupport (φ : EvenCentralAction 𝒜 E)
    (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y}) {F : E} (hF : φ.withSupport Y.1 F) :
    φ.supportSubcategory Y F :=
  Set.iInter_subset_of_subset Y.1 (Set.iInter_subset_of_subset Y.2
    (Set.iInter_subset_of_subset hF subset_rfl))

/-- The zero object lies in `(IndCoh(G_{pt/V}) ⊗ IndCoh(Z))_Y` for every `Y`. -/
theorem supportSubcategory_zero [HasZeroObject E] (φ : EvenCentralAction 𝒜 E)
    (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y}) : φ.supportSubcategory Y (0 : E) := by
  change φ.coarseSupport 0 ⊆ Y.1
  rw [coarseSupport_zero]
  exact Set.empty_subset _

/-- `(IndCoh(G_{pt/V}) ⊗ IndCoh(Z))_Y` is closed under isomorphisms. -/
theorem supportSubcategory_isClosedUnderIsomorphisms (φ : EvenCentralAction 𝒜 E)
    (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y}) :
    (φ.supportSubcategory Y).IsClosedUnderIsomorphisms := by
  refine ⟨fun {F G} e hF => ?_⟩
  have h : φ.coarseSupport G = φ.coarseSupport F := by
    ext p
    simp only [EvenCentralAction.coarseSupport, Set.mem_iInter]
    exact ⟨fun hp Y hY hYF => hp Y hY (withSupport_of_iso φ e.symm hYF),
      fun hp Y hY hYG => hp Y hY (withSupport_of_iso φ e hYG)⟩
  change φ.coarseSupport G ⊆ Y.1
  rw [h]
  exact hF

/-- The per-object action `a ↦ (φ.act i a).app F`, a graded map
`A → ⨁ᵢ Ext^{2i}(F, F)` (the library's `EvenExtAction`). -/
noncomputable def toEvenExtAction (φ : EvenCentralAction 𝒜 E) (F : E) : EvenExtAction 𝒜 F where
  toHom i := (NatTrans.appHom F).comp (φ.act i)
  map_one := by
    change (φ.act 0 _).app F = 𝟙 F ≫ _
    rw [φ.act_one, Category.id_comp]
  map_mul i j a b := by
    change (φ.act (i + j) _).app F =
      (φ.act j b).app F ≫ ((φ.act i a).app F)⟦2 * (j : ℤ)⟧' ≫ _
    rw [φ.act_mul, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (φ.act j b).naturality ((φ.act i a).app F)

/-- Agreement with the library: `supp End^*(F)` (`endSupport`) is the singular support
`EvenExtAction.support` of the per-object action `a ↦ (φ.act i a).app F` (uses the compatibility
of the action with the shifts). -/
theorem endSupport_eq_support (φ : EvenCentralAction 𝒜 E) (F : E) :
    φ.endSupport F = (toEvenExtAction φ F).support := by
  have key : ∀ (n : ℤ) (x : ShiftedHom F F n) (i : ℕ) (b : 𝒜 i),
      x ≫ (φ.act i b).app (F⟦n⟧) = 0 ↔
        ShiftedHom.comp x ((toEvenExtAction φ F).toHom i b) rfl = 0 := by
    intro n x i b
    rw [φ.act_shift]
    change x ≫ ((φ.act i b).app F)⟦n⟧' ≫ (shiftFunctorComm E _ n).hom.app F = 0 ↔
      x ≫ ((φ.act i b).app F)⟦n⟧' ≫ (shiftFunctorAdd' E _ n _ rfl).inv.app F = 0
    simp only [← Category.assoc, Preadditive.IsIso.comp_right_eq_zero]
  ext p
  simp only [EvenCentralAction.endSupport, EvenExtAction.support, Set.mem_ofPred_eq, key]

section Pretriangulated

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor T n)] [Pretriangulated T]

/-- On a pretriangulated `T`, an `EvenCentralAction` is the library's
`Pretriangulated.EvenGradedAction` (AG §1.3.1): the same maps `a : Id → [2i]`; `act_shift` at
`m = 1` is its shift condition, and its `act_mul` (the other order of composition) follows by
naturality, `act_shift` at `m = 2n` and `shiftFunctorComm_eq`. -/
noncomputable def toEvenGradedAction (φ : EvenCentralAction 𝒜 T) :
    Pretriangulated.EvenGradedAction T 𝒜 where
  act n := φ.act n
  act_add n a b := map_add (φ.act n) a b
  act_one := by
    ext X
    exact φ.act_one X
  act_mul m n a b := by
    ext X
    have hnat := (φ.act n b).naturality ((φ.act m a).app X)
    rw [Functor.id_map] at hnat
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, φ.act_mul,
      ← Category.assoc, hnat, φ.act_shift,
      shiftFunctorComm_eq T (2 * (m : ℤ)) (2 * (n : ℤ)) (2 * ((m + n : ℕ) : ℤ))
        (by push_cast; ring)]
    simp only [Functor.id_obj, Category.assoc, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Iso.hom_inv_id_app, Category.comp_id]
  act_shift n a X := φ.act_shift n a 1 X

omit [HasZeroObject T] [∀ n : ℤ, Functor.Additive (shiftFunctor T n)] [Pretriangulated T] in
/-- Agreement with the library: on a pretriangulated `T`, `C_Y` (`withSupport`) is the library's
`T_Y`, `EvenGradedAction.supportedOn Y` (the left orthogonal of the `a`-local objects, over
homogeneous `a` vanishing on `Y`), for the action `toEvenGradedAction φ`. -/
theorem withSupport_eq_supportedOn (φ : EvenCentralAction 𝒜 T) (Y : Set (PrimeSpectrum A)) :
    φ.withSupport Y = (toEvenGradedAction φ).supportedOn Y := by
  ext F
  exact ⟨fun h n a hY t f ht => h n a hY t ht f, fun h i a hY t ht f => h i a hY f ht⟩

end Pretriangulated

end Support

section Model

noncomputable section

/-- `ℚ`-vector spaces with the trivial `ℤ`-shift, every shift functor the identity (a
`2`-periodic category whose periodicity isomorphism `Id ≅ [2]` is the identity). -/
def PeriodicVect : Type 1 := ModuleCat.{0} ℚ

noncomputable instance : Category PeriodicVect := inferInstanceAs (Category (ModuleCat.{0} ℚ))

noncomputable instance : Preadditive PeriodicVect :=
  inferInstanceAs (Preadditive (ModuleCat.{0} ℚ))

noncomputable instance : Linear ℚ PeriodicVect := inferInstanceAs (Linear ℚ (ModuleCat.{0} ℚ))

noncomputable instance : HasShift PeriodicVect ℤ :=
  hasShiftMk PeriodicVect ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _ }

/-- `ℚ[v]` graded by degree (`v` in degree `1`, cohomological degree `2`). -/
abbrev polyGrading (i : ℕ) : AddSubgroup (MvPolynomial Unit ℚ) :=
  (MvPolynomial.homogeneousSubmodule Unit ℚ i).toAddSubgroup

noncomputable instance : GradedRing polyGrading :=
  let h := MvPolynomial.gradedAlgebra (σ := Unit) (R := ℚ)
  { one_mem := h.one_mem
    mul_mem := h.mul_mem
    decompose' := h.decompose'
    left_inv := h.left_inv
    right_inv := h.right_inv }

/-- The shift functors of `PeriodicVect` act on maps as the identity. -/
theorem periodicVect_shift_map (n : ℤ) {X Y : PeriodicVect} (f : X ⟶ Y) :
    (shiftFunctor PeriodicVect n).map f = f := rfl

/-- The action of `ℚ[v]` on `PeriodicVect`, `a ↦ a(1) • 1`. -/
noncomputable def periodicAct (i : ℕ) :
    polyGrading i →+ (𝟭 PeriodicVect ⟶ shiftFunctor PeriodicVect (2 * (i : ℤ))) :=
  AddMonoidHom.mk' (fun a => (MvPolynomial.eval (fun _ => (1 : ℚ)) (a : MvPolynomial Unit ℚ)) •
      (𝟙 (𝟭 PeriodicVect) : 𝟭 PeriodicVect ⟶ 𝟭 PeriodicVect))
    (fun a b => by simp only [AddSubgroup.coe_add, map_add, add_smul])

/-- The shift functors of `PeriodicVect` act on objects as the identity. -/
@[simp] theorem periodicVect_shift_obj (n : ℤ) (X : PeriodicVect) :
    (shiftFunctor PeriodicVect n).obj X = X := rfl

/-- A homogeneous `a` acts by `a(1) • 1`. -/
theorem periodicAct_app (i : ℕ) (a : polyGrading i) (X : PeriodicVect) :
    (periodicAct i a).app X =
      MvPolynomial.eval (fun _ => (1 : ℚ)) (a : MvPolynomial Unit ℚ) • 𝟙 X := rfl

/-- The action of `A = ℚ[v]` (`v` in degree `2`) on the `2`-periodic category `PeriodicVect`,
`v` acting by the periodicity isomorphism `Id ≅ [2]`: a homogeneous `a` acts by `a(1) • 1`.
The model is the homotopy category of DG modules over the graded algebra `ℚ[u, u⁻¹]`,
`deg u = 1` (its perfect part is `Ho(Perf ℚ[u, u⁻¹])`): such a module is free on its degree-`0`
part, `u` gives `M ≅ M[1]`, and `v` acts by the central element `u²` of even degree. It is not
`pt ×_{𝔸¹} pt` after inverting `v`: the homotopy category of `k[v, v⁻¹]`-modules, `deg v = 2`,
is `ℤ/2`-graded, `[1]` exchanging parity. `v` acts invertibly in positive degree, so the action
is not the degree-0 one. -/
def periodicAction : EvenCentralAction polyGrading PeriodicVect where
  act := periodicAct
  act_one X := by
    rw [periodicAct_app]
    simp only [Functor.id_obj, Int.cast_ofNat_Int, Int.reduceMul, periodicVect_shift_obj, map_one,
      one_smul, shiftFunctorZero', eqToIso_refl, ShiftMkCore.shiftFunctorZero_eq, Iso.refl_trans,
      Iso.refl_inv, NatTrans.id_app]
  act_mul i j a b X := by
    rw [periodicAct_app, periodicAct_app, periodicAct_app]
    simp only [shiftFunctorAdd', ShiftMkCore.shiftFunctorAdd_eq]
    simp only [Functor.id_obj, Int.natCast_add, periodicVect_shift_obj, map_mul, eqToIso_refl,
      Iso.refl_trans, Iso.refl_inv, NatTrans.id_app, Category.comp_id, Linear.comp_smul]
    rw [mul_comm, mul_smul]
  act_shift i a m X := by
    rw [periodicAct_app, periodicAct_app]
    simp only [periodicVect_shift_obj, Functor.id_obj, Functor.comp_obj, periodicVect_shift_map,
      shiftFunctorComm, ShiftMkCore.shiftFunctorAdd_eq, shiftFunctorAdd', eqToIso_refl,
      Iso.refl_trans, Iso.symm_self_id, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- `v ∈ ℚ[v]`, in degree `1` (cohomological degree `2`). -/
def polyV : polyGrading 1 :=
  ⟨MvPolynomial.X (), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
    (MvPolynomial.isHomogeneous_X ℚ ())⟩

/-- A homogeneous element of `ℚ[v]` vanishing at `v = 1` is zero. -/
theorem polyGrading_eq_zero_of_eval {i : ℕ} (b : polyGrading i)
    (h : MvPolynomial.eval (fun _ => (1 : ℚ)) (b : MvPolynomial Unit ℚ) = 0) :
    (b : MvPolynomial Unit ℚ) = 0 := by
  obtain ⟨b, hb⟩ := b
  have hb' : b.IsHomogeneous i := (MvPolynomial.mem_homogeneousSubmodule i b).mp hb
  have hsupp : ∀ d, b.coeff d ≠ 0 → d = Finsupp.single () i := by
    intro d hd
    have hdeg := hb' hd
    ext
    simpa only [Finsupp.single_eq_same, Finsupp.weight_apply, Pi.one_apply, smul_eq_mul,
      mul_one, implies_true, Finsupp.sum_fintype, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton] using hdeg
  have hmon : b = MvPolynomial.monomial (Finsupp.single () i) (b.coeff (Finsupp.single () i)) := by
    ext d
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hd
    · rw [hd]
    · by_contra hne
      exact hd (hsupp d hne).symm
  change MvPolynomial.eval (fun _ => (1 : ℚ)) b = 0 at h
  change b = 0
  rw [hmon] at h ⊢
  simp only [MvPolynomial.eval_monomial, Finsupp.prod_single_index, one_pow, mul_one] at h
  rw [h, map_zero]

/-- In the model, `v` acts by the periodicity isomorphism `Id ≅ [2]` (here the identity): a
nonzero action in positive degree. -/
theorem periodicAction_act_v (X : PeriodicVect) : (periodicAction.act 1 polyV).app X = 𝟙 X := by
  change (periodicAct 1 polyV).app X = 𝟙 X
  rw [periodicAct_app]
  simp only [Functor.id_obj, Int.cast_ofNat_Int, Int.reduceMul, periodicVect_shift_obj, polyV,
    MvPolynomial.eval_X, one_smul]

/-- In the model every nonzero object has `supp End^*` equal to `Spec ℚ[v]`: `𝟙 X` in degree `0`
is annihilated by no nonzero `a`. -/
theorem periodicAction_endSupport (X : PeriodicVect) (hX : ¬ Limits.IsZero X) :
    periodicAction.endSupport X = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ⟨0, 𝟙 X, fun a ha => ?_⟩
  have hi : ∀ i, (DirectSum.decompose polyGrading a i : MvPolynomial Unit ℚ) = 0 := by
    intro i
    apply polyGrading_eq_zero_of_eval
    by_contra hne
    have h := ha i
    change 𝟙 X ≫ (periodicAct i _).app X = 0 at h
    rw [periodicAct_app, Category.id_comp] at h
    apply hX
    rw [IsZero.iff_id_eq_zero, ← one_smul ℚ (𝟙 X), ← inv_mul_cancel₀ hne, mul_smul, h,
      smul_zero]
  have hd : DirectSum.decompose polyGrading a = 0 := DFinsupp.ext fun i => Subtype.ext (hi i)
  have ha0 : a = 0 :=
    (DirectSum.decompose polyGrading).injective (by rw [hd, DirectSum.decompose_zero])
  rw [ha0]
  exact zero_mem _

/-- In the model no nonzero object lies in `C_{V(v)}`: `v` acts invertibly on it. -/
theorem periodicAction_not_withSupport (X : PeriodicVect) (hX : ¬ Limits.IsZero X) :
    ¬ periodicAction.withSupport (PrimeSpectrum.zeroLocus {(polyV : MvPolynomial Unit ℚ)}) X := by
  have : IsIso ((periodicAction.act 1 polyV).app X) := by
    rw [periodicAction_act_v]
    exact IsIso.id X
  exact not_withSupport_of_isIso periodicAction hX polyV subset_rfl

/-- In the model every nonzero object has coarse support `Spec ℚ[v]`. -/
theorem periodicAction_coarseSupport (X : PeriodicVect) (hX : ¬ Limits.IsZero X) :
    periodicAction.coarseSupport X = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  simp only [EvenCentralAction.coarseSupport, Set.mem_iInter]
  rintro Y ⟨s, hs, rfl⟩ hY
  rw [PrimeSpectrum.mem_zeroLocus]
  intro b hb
  obtain ⟨i, hbi⟩ := hs b hb
  have hzero : MvPolynomial.eval (fun _ => (1 : ℚ)) b = 0 := by
    by_contra hne
    have : IsIso ((periodicAction.act i ⟨b, hbi⟩).app X) := by
      change IsIso ((periodicAct i ⟨b, hbi⟩).app X)
      rw [periodicAct_app]
      exact ⟨⟨(MvPolynomial.eval (fun _ => (1 : ℚ)) b)⁻¹ • 𝟙 X,
        by simp only [Functor.id_obj, periodicVect_shift_obj, Linear.comp_smul, Category.comp_id,
          smul_smul, ne_eq, hne, not_false_eq_true, inv_mul_cancel₀, one_smul],
        by simp only [periodicVect_shift_obj, Functor.id_obj, Linear.comp_smul, Category.comp_id,
          smul_smul, ne_eq, hne, not_false_eq_true, mul_inv_cancel₀, one_smul]⟩⟩
    exact not_withSupport_of_isIso periodicAction hX ⟨b, hbi⟩
      (PrimeSpectrum.zeroLocus_anti_mono (Set.singleton_subset_iff.mpr hb)) hY
  rw [show b = 0 from polyGrading_eq_zero_of_eval ⟨b, hbi⟩ hzero]
  exact zero_mem _

end

end Model

section Counterexample

noncomputable section

/-- One object, with endomorphism ring `ℚ × ℚ`. -/
structure ProdQ : Type where
  /-- the point -/
  pt : Unit

instance : Category ProdQ where
  Hom _ _ := ℚ × ℚ
  id _ := 1
  comp f g := (show ℚ × ℚ from f) * (show ℚ × ℚ from g)
  id_comp f := one_mul (show ℚ × ℚ from f)
  comp_id f := mul_one (show ℚ × ℚ from f)
  assoc f g h := mul_assoc (show ℚ × ℚ from f) (show ℚ × ℚ from g) (show ℚ × ℚ from h)

instance : Preadditive ProdQ where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℚ × ℚ))
  add_comp _ _ _ f f' g :=
    add_mul (show ℚ × ℚ from f) (show ℚ × ℚ from f') (show ℚ × ℚ from g)
  comp_add _ _ _ f g g' :=
    mul_add (show ℚ × ℚ from f) (show ℚ × ℚ from g) (show ℚ × ℚ from g')

noncomputable instance : HasShift ProdQ ℤ :=
  hasShiftMk ProdQ ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _ }

/-- `ℚ[x, y]`, `x` and `y` in degree `1` (cohomological degree `2`). -/
abbrev xyGrading (i : ℕ) : AddSubgroup (MvPolynomial (Fin 2) ℚ) :=
  (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ i).toAddSubgroup

noncomputable instance : GradedRing xyGrading :=
  let h := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  { one_mem := h.one_mem
    mul_mem := h.mul_mem
    decompose' := h.decompose'
    left_inv := h.left_inv
    right_inv := h.right_inv }

/-- `x ↦ (1, 0)`, `y ↦ (0, 1)`. -/
noncomputable def xyChar : MvPolynomial (Fin 2) ℚ →+* ℚ × ℚ :=
  RingHom.prod (MvPolynomial.eval ![1, 0]) (MvPolynomial.eval ![0, 1])

/-- The central element `c`, as a natural transformation `𝟭 ⟶ [2i]` (every shift is
`𝟭`). -/
noncomputable def xyCentral (i : ℕ) (c : ℚ × ℚ) : 𝟭 ProdQ ⟶ shiftFunctor ProdQ (2 * (i : ℤ)) where
  app _ := c
  naturality _ _ f := mul_comm (show ℚ × ℚ from f) c

/-- A homogeneous `a` acts by `xyChar a`. -/
noncomputable def xyAct (i : ℕ) :
    xyGrading i →+ (𝟭 ProdQ ⟶ shiftFunctor ProdQ (2 * (i : ℤ))) :=
  AddMonoidHom.mk' (fun a => xyCentral i (xyChar a)) (fun a b => by
    ext X
    rw [NatTrans.app_add]
    change xyChar (a + b : MvPolynomial (Fin 2) ℚ) = xyChar a + xyChar b
    exact map_add xyChar _ _)

/-- A homogeneous `a` acts by `xyChar a`. -/
theorem xyAct_app (i : ℕ) (a : xyGrading i) (X : ProdQ) :
    (xyAct i a).app X = (xyChar (a : MvPolynomial (Fin 2) ℚ) : ℚ × ℚ) := rfl

/-- The action of `ℚ[x, y]` on `ProdQ` through `xyChar`. -/
noncomputable def xyAction : EvenCentralAction xyGrading ProdQ where
  act := xyAct
  act_one X := by
    rw [xyAct_app]
    simp only [shiftFunctorZero', eqToIso_refl, ShiftMkCore.shiftFunctorZero_eq,
      Iso.refl_trans, Iso.refl_inv, NatTrans.id_app, map_one]
    rfl
  act_mul i j a b X := by
    rw [xyAct_app, xyAct_app, xyAct_app]
    simp only [shiftFunctorAdd', ShiftMkCore.shiftFunctorAdd_eq, eqToIso_refl, Iso.refl_trans,
      Iso.refl_inv, NatTrans.id_app]
    change xyChar (a * b : MvPolynomial (Fin 2) ℚ) = xyChar a * (xyChar b * 1)
    rw [map_mul, mul_one]
  act_shift i a m X := by
    rw [xyAct_app, xyAct_app]
    simp only [shiftFunctorComm, ShiftMkCore.shiftFunctorAdd_eq, shiftFunctorAdd',
      eqToIso_refl, Iso.refl_trans, Iso.symm_self_id, Iso.refl_hom, NatTrans.id_app]
    change xyChar (a : MvPolynomial (Fin 2) ℚ) = xyChar a * 1
    rw [mul_one]

/-- `x` and `y`, homogeneous of degree `1`. -/
def xyGen (k : Fin 2) : xyGrading 1 :=
  ⟨MvPolynomial.X k, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
    (MvPolynomial.isHomogeneous_X ℚ k)⟩

/-- `x + y`, homogeneous of degree `1`. -/
def xySum : xyGrading 1 := xyGen 0 + xyGen 1

/-- The closed point `ker(eval v)`. -/
noncomputable def xyPoint (v : Fin 2 → ℚ) : PrimeSpectrum (MvPolynomial (Fin 2) ℚ) :=
  ⟨RingHom.ker (MvPolynomial.eval v), RingHom.ker_isPrime _⟩

/-- `⋆ ∈ C_{V(x_k)}`: no `a` vanishing on `V(x_k)` acts invertibly, since it vanishes at
a point `v` of `V(x_k)` at which `eval v` is a coordinate of `xyChar`. -/
theorem xyAction_withSupport_zeroLocus_X (k : Fin 2) (v : Fin 2 → ℚ) (hv : v k = 0)
    (hsnd : MvPolynomial.eval v = (fun p => (xyChar p).1) ∨
      MvPolynomial.eval v = (fun p => (xyChar p).2)) :
    xyAction.withSupport
      (PrimeSpectrum.zeroLocus {(MvPolynomial.X k : MvPolynomial (Fin 2) ℚ)}) (⟨()⟩ : ProdQ) := by
  intro i a hY t ht f
  have hp : xyPoint v ∈ PrimeSpectrum.zeroLocus {(a : MvPolynomial (Fin 2) ℚ)} := by
    apply hY
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change MvPolynomial.eval v (MvPolynomial.X k) = 0
    rw [MvPolynomial.eval_X, hv]
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp
  change MvPolynomial.eval v (a : MvPolynomial (Fin 2) ℚ) = 0 at hp
  obtain ⟨g, hg, -⟩ := ht.out
  change xyChar (a : MvPolynomial (Fin 2) ℚ) * g = 1 at hg
  exfalso
  rcases hsnd with h | h
  · have h1 := congrArg Prod.fst hg
    rw [Prod.fst_mul] at h1
    rw [show (xyChar (a : MvPolynomial (Fin 2) ℚ)).1 = 0 from
      (congrFun h _).symm.trans hp] at h1
    simp only [zero_mul, Prod.fst_one, zero_ne_one] at h1
  · have h1 := congrArg Prod.snd hg
    rw [Prod.snd_mul] at h1
    rw [show (xyChar (a : MvPolynomial (Fin 2) ℚ)).2 = 0 from
      (congrFun h _).symm.trans hp] at h1
    simp only [zero_mul, Prod.snd_one, zero_ne_one] at h1

/-- `V(x, y)`. -/
def xyOrigin : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) :=
  PrimeSpectrum.zeroLocus {MvPolynomial.X 0, MvPolynomial.X 1}

/-- `V(x, y)` is conical Zariski-closed. -/
theorem isConicalClosed_xyOrigin : PrimeSpectrum.IsConicalClosed xyGrading xyOrigin := by
  refine ⟨{MvPolynomial.X 0, MvPolynomial.X 1}, ?_, rfl⟩
  rintro a (rfl | rfl)
  · exact ⟨1, (xyGen 0).2⟩
  · exact ⟨1, (xyGen 1).2⟩

/-- Counterexample at the declared generality (a bare preadditive `E` with a `ℤ`-shift): for
`ℚ[x, y]` acting on `ProdQ`, `⋆ ∈ C_{V(x)} ∩ C_{V(y)}`, so `supp_A(⋆) ⊆ V(x, y)` with `V(x, y)`
conical closed, but `⋆ ∉ C_{V(x, y)}` (`x + y` vanishes on `V(x, y)` and acts by `1`). So the
implication `supp_A(F) ⊆ Y → F ∈ C_Y` and `C_{Y₁} ∩ C_{Y₂} = C_{Y₁ ∩ Y₂}` fail here, and
`supp_A(F)` is not in general the least conical closed `Y` with `F ∈ C_Y`. -/
theorem xyAction_coarseSupport_subset_not_withSupport :
    xyAction.coarseSupport (⟨()⟩ : ProdQ) ⊆ xyOrigin ∧
      ¬ xyAction.withSupport xyOrigin (⟨()⟩ : ProdQ) := by
  constructor
  · intro p hp
    have h0 : p ∈ PrimeSpectrum.zeroLocus {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)} :=
      Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hp _) ⟨_, fun a ha => ⟨1, by
        rw [Set.mem_singleton_iff.mp ha]; exact (xyGen 0).2⟩, rfl⟩)
        (xyAction_withSupport_zeroLocus_X 0 ![0, 1] rfl (Or.inr rfl))
    have h1 : p ∈ PrimeSpectrum.zeroLocus {(MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)} :=
      Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hp _) ⟨_, fun a ha => ⟨1, by
        rw [Set.mem_singleton_iff.mp ha]; exact (xyGen 1).2⟩, rfl⟩)
        (xyAction_withSupport_zeroLocus_X 1 ![1, 0] rfl (Or.inl rfl))
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h0 h1
    rw [xyOrigin, PrimeSpectrum.mem_zeroLocus]
    rintro a (rfl | rfl)
    · exact h0
    · exact h1
  · intro h
    have hY : xyOrigin ⊆
        PrimeSpectrum.zeroLocus {((xySum : xyGrading 1) : MvPolynomial (Fin 2) ℚ)} := by
      intro p hp
      rw [xyOrigin, PrimeSpectrum.mem_zeroLocus] at hp
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      exact p.asIdeal.add_mem (hp (Set.mem_insert _ _)) (hp (Set.mem_insert_of_mem _ rfl))
    have hiso : IsIso ((xyAction.act 1 xySum).app (⟨()⟩ : ProdQ)) := by
      have : (xyAction.act 1 xySum).app (⟨()⟩ : ProdQ) = 𝟙 (⟨()⟩ : ProdQ) := by
        change xyChar (MvPolynomial.X 0 + MvPolynomial.X 1) = 1
        simp only [xyChar, map_add, RingHom.prod_apply, MvPolynomial.eval_X]
        ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one, add_zero, zero_add]
      rw [this]
      infer_instance
    have h1 := h 1 xySum hY ⟨()⟩ hiso (𝟙 _)
    have h2 := congrArg Prod.fst h1
    change (1 : ℚ) = 0 at h2
    exact one_ne_zero h2

end

end Counterexample

end IndCohMonoidalSanity

