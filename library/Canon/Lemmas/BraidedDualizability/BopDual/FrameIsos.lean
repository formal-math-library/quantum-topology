/-
Monoidal isomorphisms of generators, used to read off the frames of the two zigzags.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Evaluation
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.BraidedDualizability.Product
import Canon.Lemmas.TensorCat.Dual.ProductSwap

/-!
# Monoidal isomorphisms of generators

* `BraidedDualizability.BrDual.MonoidalNatIso`: a natural isomorphism that is monoidal.
* `BraidedDualizability.BrDual.associatedIso`: an associated pair of triple products gives a
  monoidal isomorphism of the two nested pairs of three monoidal functors.
* `BraidedDualizability.BrDual.rightUnitIso`, `BraidedDualizability.BrDual.leftUnitIso`: a unit
  product gives a monoidal isomorphism of the pair with the unit and the identity.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]

/-- A natural isomorphism of monoidal functors that is monoidal. -/
structure MonoidalNatIso (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] where
  /-- The natural isomorphism. -/
  toIso : F ≅ G
  /-- It is monoidal. -/
  toIso_isMonoidal : NatTrans.IsMonoidal toIso.hom

namespace MonoidalNatIso

variable {F G H : C ⥤ D} {hF : F.LaxMonoidal} {hG : G.LaxMonoidal} {hH : H.LaxMonoidal}

/-- The natural isomorphism of a monoidal natural isomorphism. -/
abbrev iso (e : MonoidalNatIso F G) : F ≅ G :=
  @MonoidalNatIso.toIso _ _ _ _ _ _ F G hF hG e

/-- A monoidal natural isomorphism is monoidal. -/
theorem isMonoidal (e : MonoidalNatIso F G) : NatTrans.IsMonoidal e.iso.hom :=
  @MonoidalNatIso.toIso_isMonoidal _ _ _ _ _ _ F G hF hG e

/-- Monoidal natural isomorphisms compose. -/
def trans (e : MonoidalNatIso F G) (e' : MonoidalNatIso G H) : MonoidalNatIso F H where
  toIso := e.iso ≪≫ e'.iso
  toIso_isMonoidal := by
    have := e.isMonoidal
    have := e'.isMonoidal
    exact NatTrans.IsMonoidal.comp _ _

/-- The inverse of a monoidal natural isomorphism. -/
def symm (e : MonoidalNatIso F G) : MonoidalNatIso G F where
  toIso := e.iso.symm
  toIso_isMonoidal := by
    have := e.isMonoidal
    exact inferInstanceAs (NatTrans.IsMonoidal e.iso.inv)

/-- A monoidal natural isomorphism before which a monoidal functor is put. -/
def whiskerLeft {B : Type*} [Category B] [MonoidalCategory B] (K : B ⥤ C) [K.LaxMonoidal]
    (e : MonoidalNatIso F G) : MonoidalNatIso (K ⋙ F) (K ⋙ G) where
  toIso := Functor.isoWhiskerLeft K e.iso
  toIso_isMonoidal := by
    have := e.isMonoidal
    exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft K e.iso.hom))

/-- A monoidal natural isomorphism after which a monoidal functor is put. -/
def whiskerRight {E : Type*} [Category E] [MonoidalCategory E] (e : MonoidalNatIso F G)
    (K : D ⥤ E) [K.LaxMonoidal] : MonoidalNatIso (F ⋙ K) (G ⋙ K) where
  toIso := Functor.isoWhiskerRight e.iso K
  toIso_isMonoidal := by
    have := e.isMonoidal
    exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight e.iso.hom K))

/-- The associativity of composition, as a monoidal natural isomorphism. -/
def assoc {B E : Type*} [Category B] [MonoidalCategory B] [Category E] [MonoidalCategory E]
    (K : B ⥤ C) (L : C ⥤ D) (M : D ⥤ E) [K.LaxMonoidal] [L.LaxMonoidal] [M.LaxMonoidal] :
    MonoidalNatIso ((K ⋙ L) ⋙ M) (K ⋙ L ⋙ M) :=
  ⟨Functor.associator K L M, inferInstance⟩

/-- The identity functor before a monoidal functor, as a monoidal natural isomorphism. -/
def idComp (F : C ⥤ D) [F.LaxMonoidal] : MonoidalNatIso (𝟭 C ⋙ F) F :=
  ⟨Functor.leftUnitor F, inferInstance⟩

end MonoidalNatIso

end

attribute [local instance] PrTensorLemmas.constUnitMonoidalB TensorCat.prodFstMonoidal
  TensorCat.prodSndMonoidal

section Square

variable {C : Type*} [Category C]

/-- Pasting of a naturality square under a compatibility. -/
private theorem square₀ {X Y Y' Z Z' P Q : C} {m : X ⟶ Y} {p : Y ⟶ Z} {q : Z ⟶ Z'} {i : Z ⟶ P}
    {i' : Z' ⟶ Q} {q' : P ⟶ Q} {m' : X ⟶ Y'} {p' : Y' ⟶ P} (hn : q ≫ i' = i ≫ q')
    (h : m ≫ p ≫ i = m' ≫ p') : ((m ≫ p) ≫ q) ≫ i' = (m' ≫ p') ≫ q' := by
  rw [Category.assoc, hn, ← h]
  simp only [Category.assoc]

/-- Pasting of a naturality square under a compatibility with a change of source. -/
private theorem square {X X' Y Y' Z Z' P Q : C} {m : X ⟶ Y} {p : Y ⟶ Z} {q : Z ⟶ Z'} {i : Z ⟶ P}
    {i' : Z' ⟶ Q} {q' : P ⟶ Q} {t : X ⟶ X'} {m' : X' ⟶ Y'} {p' : Y' ⟶ P}
    (hn : q ≫ i' = i ≫ q') (h : m ≫ p ≫ i = t ≫ m' ≫ p') :
    ((m ≫ p) ≫ q) ≫ i' = t ≫ (m' ≫ p') ≫ q' := by
  rw [Category.assoc, hn, Category.assoc, Category.assoc, reassoc_of% h]

end Square

section Generators

variable {C₁ C₂ C₃ E₁₂ E₂₃ W Z : Type*} [Category C₁] [Category C₂] [Category C₃] [Category E₁₂]
  [Category E₂₃] [Category W] [Category Z] [MonoidalCategory C₁] [MonoidalCategory C₂]
  [MonoidalCategory C₃] [MonoidalCategory E₁₂] [MonoidalCategory E₂₃] [MonoidalCategory W]
  [MonoidalCategory Z]

/-- An associated pair of triple products gives a monoidal isomorphism of the two nested pairs
of three monoidal functors. -/
theorem associatedIso {T₁₂ : C₁ × C₂ ⥤ E₁₂} {T₂₃ : C₂ × C₃ ⥤ E₂₃} {T : C₁ × E₂₃ ⥤ W}
    {T' : E₁₂ × C₃ ⥤ W} [T₁₂.Monoidal] [T₂₃.Monoidal] [T.Monoidal] [T'.Monoidal]
    (h : IsAssociatedProduct T₁₂ T₂₃ T T') (a : Z ⥤ C₁) (b : Z ⥤ C₂) (c : Z ⥤ C₃)
    [a.Monoidal] [b.Monoidal] [c.Monoidal] :
    Nonempty (MonoidalNatIso (a.prod' (b.prod' c ⋙ T₂₃) ⋙ T)
      ((a.prod' b ⋙ T₁₂).prod' c ⋙ T')) := by
  obtain ⟨φ, hnat, hμ, hε⟩ := h
  refine ⟨⟨NatIso.ofComponents (fun z => φ (a.obj z) (b.obj z) (c.obj z))
    (fun f => hnat (a.map f) (b.map f) (c.map f)), ⟨?_, fun z w => ?_⟩⟩⟩
  · have hn := hnat (ε a) (ε b) (ε c)
    have l₁ : (ε (a.prod' (b.prod' c ⋙ T₂₃) ⋙ T)) =
        (ε T ≫ T.map (Prod.mkHom (𝟙 _) (ε T₂₃))) ≫
          T.map (Prod.mkHom (ε a) (T₂₃.map (Prod.mkHom (ε b) (ε c)))) := by
      rw [Category.assoc, ← T.map_comp, Functor.LaxMonoidal.comp_ε]
      refine congrArg (fun m => ε T ≫ T.map m) (Prod.ext ?_ ?_)
      · exact (Functor.prod'_ε_fst _ _).trans (Category.id_comp _).symm
      · refine (Functor.prod'_ε_snd _ _).trans ?_
        exact congrArg (fun m => ε T₂₃ ≫ T₂₃.map m)
          (Prod.ext (Functor.prod'_ε_fst b c) (Functor.prod'_ε_snd b c))
    have l₂ : (ε ((a.prod' b ⋙ T₁₂).prod' c ⋙ T')) =
        (ε T' ≫ T'.map (Prod.mkHom (ε T₁₂) (𝟙 _))) ≫
          T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom (ε a) (ε b))) (ε c)) := by
      rw [Category.assoc, ← T'.map_comp, Functor.LaxMonoidal.comp_ε]
      refine congrArg (fun m => ε T' ≫ T'.map m) (Prod.ext ?_ ?_)
      · refine (Functor.prod'_ε_fst _ _).trans ?_
        exact congrArg (fun m => ε T₁₂ ≫ T₁₂.map m)
          (Prod.ext (Functor.prod'_ε_fst a b) (Functor.prod'_ε_snd a b))
      · exact (Functor.prod'_ε_snd _ _).trans (Category.id_comp _).symm
    rw [l₁, l₂]
    exact square₀ hn hε
  · have hn := hnat (μ a z w) (μ b z w) (μ c z w)
    have h' := hμ (a.obj z) (a.obj w) (b.obj z) (b.obj w) (c.obj z) (c.obj w)
    have l₁ : μ (a.prod' (b.prod' c ⋙ T₂₃) ⋙ T) z w =
        (μ T _ _ ≫ T.map (Prod.mkHom (𝟙 _) (μ T₂₃ _ _))) ≫
          T.map (Prod.mkHom (μ a z w) (T₂₃.map (Prod.mkHom (μ b z w) (μ c z w)))) := by
      rw [Category.assoc, ← T.map_comp, Functor.LaxMonoidal.comp_μ]
      refine congrArg (fun m => μ T _ _ ≫ T.map m) (Prod.ext ?_ ?_)
      · exact (Functor.prod'_μ_fst _ _ _ _).trans (Category.id_comp _).symm
      · refine (Functor.prod'_μ_snd _ _ _ _).trans ?_
        exact congrArg (fun m => μ T₂₃ _ _ ≫ T₂₃.map m)
          (Prod.ext (Functor.prod'_μ_fst b c z w) (Functor.prod'_μ_snd b c z w))
    have l₂ : μ ((a.prod' b ⋙ T₁₂).prod' c ⋙ T') z w =
        (μ T' _ _ ≫ T'.map (Prod.mkHom (μ T₁₂ _ _) (𝟙 _))) ≫
          T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom (μ a z w) (μ b z w))) (μ c z w)) := by
      rw [Category.assoc, ← T'.map_comp, Functor.LaxMonoidal.comp_μ]
      refine congrArg (fun m => μ T' _ _ ≫ T'.map m) (Prod.ext ?_ ?_)
      · refine (Functor.prod'_μ_fst _ _ _ _).trans ?_
        exact congrArg (fun m => μ T₁₂ _ _ ≫ T₁₂.map m)
          (Prod.ext (Functor.prod'_μ_fst a b z w) (Functor.prod'_μ_snd a b z w))
      · exact (Functor.prod'_μ_snd _ _ _ _).trans (Category.id_comp _).symm
    rw [l₁, l₂]
    exact square hn h'

variable {C V : Type*} [Category C] [MonoidalCategory C] [Category V] [MonoidalCategory V]

/-- A right unit product gives a monoidal isomorphism of the pair of the identity and the
unit with the identity. -/
theorem rightUnitIso {U : C × V ⥤ C} [U.Monoidal] (h : IsRightUnitProduct U) :
    Nonempty (MonoidalNatIso ((𝟭 C).prod' ((Functor.const C).obj (𝟙_ V)) ⋙ U) (𝟭 C)) := by
  obtain ⟨ψ, hnat, hμ, hε⟩ := h
  refine ⟨⟨NatIso.ofComponents ψ (fun f => hnat f), ⟨?_, fun c c' => ?_⟩⟩⟩
  · refine Eq.trans ?_ hε
    simp only [Functor.LaxMonoidal.comp_ε, NatIso.ofComponents_hom_app, Category.assoc]
    refine congrArg (ε U ≫ ·) ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (congrArg U.map (Prod.ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _))).trans
      (U.map_id _)
  · refine Eq.trans ?_ ((hμ c c').trans (Category.comp_id _).symm)
    simp only [Functor.LaxMonoidal.comp_μ, NatIso.ofComponents_hom_app, Category.assoc]
    refine congrArg (fun m => μ U _ _ ≫ U.map m ≫ _) (Prod.ext ?_ ?_)
    · exact Functor.prod'_μ_fst _ _ _ _
    · exact Functor.prod'_μ_snd _ _ _ _

/-- A left unit product gives a monoidal isomorphism of the pair of the unit and the
identity with the identity. -/
theorem leftUnitIso {U : V × C ⥤ C} [U.Monoidal] (h : IsLeftUnitProduct U) :
    Nonempty (MonoidalNatIso (((Functor.const C).obj (𝟙_ V)).prod' (𝟭 C) ⋙ U) (𝟭 C)) := by
  obtain ⟨ψ, hnat, hμ, hε⟩ := h
  refine ⟨⟨NatIso.ofComponents ψ (fun f => hnat f), ⟨?_, fun c c' => ?_⟩⟩⟩
  · refine Eq.trans ?_ hε
    simp only [Functor.LaxMonoidal.comp_ε, NatIso.ofComponents_hom_app, Category.assoc]
    refine congrArg (ε U ≫ ·) ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (congrArg U.map (Prod.ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _))).trans
      (U.map_id _)
  · refine Eq.trans ?_ ((hμ c c').trans (Category.comp_id _).symm)
    simp only [Functor.LaxMonoidal.comp_μ, NatIso.ofComponents_hom_app, Category.assoc]
    refine congrArg (fun m => μ U _ _ ≫ U.map m ≫ _) (Prod.ext ?_ ?_)
    · exact Functor.prod'_μ_fst _ _ _ _
    · exact Functor.prod'_μ_snd _ _ _ _

/-- The constant functor at the unit followed by a monoidal functor is the constant functor at
the unit. -/
def constUnitIso (F : C ⥤ V) [F.Monoidal] : MonoidalNatIso
    ((Functor.const Z).obj (𝟙_ C) ⋙ F) ((Functor.const Z).obj (𝟙_ V)) where
  toIso := NatIso.ofComponents (fun _ => (Functor.Monoidal.εIso F).symm) (fun _ => by
    simp)
  toIso_isMonoidal := by
    refine ⟨?_, fun z w => ?_⟩
    · change (ε F ≫ F.map (𝟙 _)) ≫ η F = 𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.Monoidal.ε_η]
    · change (μ F _ _ ≫ F.map (λ_ (𝟙_ C)).hom) ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ V)).hom
      rw [Category.assoc]
      exact PrTensorLemmas.μ_map_leftUnitor_η F

/-- The pair of the two components of a monoidal functor into pairs is that functor. -/
def pairEtaIso (F : Z ⥤ C × V) [F.Monoidal] : MonoidalNatIso
    ((F ⋙ CategoryTheory.Prod.fst C V).prod' (F ⋙ CategoryTheory.Prod.snd C V)) F where
  toIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  toIso_isMonoidal := by
    refine ⟨(Category.comp_id _).trans (Prod.ext ?_ ?_), fun z w => ?_⟩
    · exact (Functor.prod'_ε_fst _ _).trans (Category.id_comp _)
    · exact (Functor.prod'_ε_snd _ _).trans (Category.id_comp _)
    · change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F z w
      rw [id_tensorHom_id, Category.comp_id, Category.id_comp]
      refine Prod.ext ?_ ?_
      · exact (Functor.prod'_μ_fst _ _ _ _).trans (Category.id_comp _)
      · exact (Functor.prod'_μ_snd _ _ _ _).trans (Category.id_comp _)

end Generators

section Swap

universe v₁ u₁

attribute [local instance] TensorCat.monoidalProdSwap

variable {C V : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} V]
  [MonoidalCategory V] {Z : Type*} [Category Z] [MonoidalCategory Z]

/-- A pair followed by the exchange is the exchanged pair. -/
def pairSwapIso (F : Z ⥤ C) [F.Monoidal] (G : Z ⥤ V) [G.Monoidal] : MonoidalNatIso
    (F.prod' G) (G.prod' F ⋙ CategoryTheory.Prod.swap V C) where
  toIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  toIso_isMonoidal := by
    refine ⟨(Category.comp_id _).trans (Prod.ext ?_ ?_), fun z w => ?_⟩
    · exact (Functor.prod'_ε_fst _ _).trans
        ((Category.id_comp _).trans (Functor.prod'_ε_snd G F)).symm
    · exact (Functor.prod'_ε_snd _ _).trans
        ((Category.id_comp _).trans (Functor.prod'_ε_fst G F)).symm
    · change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (G.prod' F ⋙ CategoryTheory.Prod.swap V C) z w
      rw [id_tensorHom_id, Category.comp_id, Category.id_comp]
      refine Prod.ext ?_ ?_
      · exact (Functor.prod'_μ_fst _ _ _ _).trans
          ((Category.id_comp _).trans (Functor.prod'_μ_snd G F z w)).symm
      · exact (Functor.prod'_μ_snd _ _ _ _).trans
          ((Category.id_comp _).trans (Functor.prod'_μ_fst G F z w)).symm

end Swap

variable {k : Type u} [Field k] (A : BrTensCat k)

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal regularPairMonoidal

/-- The regular central algebra restricted to its source is the canonical functor of the
braiding. -/
noncomputable def regularLeftIso :
    MonoidalNatIso (Prod.sectL A.carrier (𝟙_ A.bop.carrier) ⋙ regularPair A)
      (Center.ofBraided A.carrier) where
  toIso := PrTensorLemmas.sectLCompProdCompTensorIso (Center.ofBraided A.carrier)
    (Center.ofBraided A.bop.carrier)
  toIso_isMonoidal := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)

/-- The regular central algebra restricted to its target is the canonical functor of the
reversed braiding. -/
noncomputable def regularRightIso :
    MonoidalNatIso (Prod.sectR (𝟙_ A.carrier) A.bop.carrier ⋙ regularPair A)
      (Center.ofBraided A.bop.carrier) where
  toIso := PrTensorLemmas.sectRCompProdCompTensorIso (Center.ofBraided A.carrier)
    (Center.ofBraided A.bop.carrier)
  toIso_isMonoidal := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)

end BraidedDualizability.BrDual
