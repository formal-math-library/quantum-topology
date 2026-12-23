/-
The symmetric monoidal category of decorated bordisms with smooth strata.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Operations
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of decorated bordisms with smooth strata

For adjacency maps `F` of dimension `n + 1` the decorated closed manifolds of dimension `n` and the
classes of decorated bordisms form a category under gluing, which disjoint union makes symmetric
monoidal.  This is the category of decorated defect bordisms over topological manifolds with smooth
strata, in every dimension.

## Main definitions

* `DefectTQFT.DecoratedBord.toHom`: the morphism that a decorated bordism represents.
* The instances of `Category`, `MonoidalCategory` and `SymmetricCategory` on `DecoratedClosed F`.
-/

noncomputable section

universe u

namespace DefectTQFT

open OrientedStratified CategoryTheory MonoidalCategory

variable {n : ℕ} {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}
  {M N P M' N' : DecoratedClosed F}

namespace DecoratedBord

/-- Decorated bordisms up to equivalence. -/
@[instance_reducible]
def setoid (M N : DecoratedClosed F) : Setoid (DecoratedBord M N) where
  r W V := W.toLabelledBord.Equiv V.toLabelledBord
  iseqv := ⟨fun _ => LabelledBord.equiv_equivalence.refl _, LabelledBord.equiv_equivalence.symm,
    LabelledBord.equiv_equivalence.trans⟩

end DecoratedBord

namespace DecoratedClosed

/-- The category of decorated bordisms with smooth strata: objects are decorated closed manifolds,
morphisms are classes of decorated bordisms, composed by gluing, with the cylinder as identity. -/
instance category : Category (DecoratedClosed F) where
  Hom M N := Quotient (DecoratedBord.setoid M N)
  id M := Quotient.mk _ (.cylinder M)
  comp := Quotient.map₂ DecoratedBord.comp fun _ _ h _ _ h' => LabelledBord.comp_congr h h'
  id_comp f := f.inductionOn fun W => Quotient.sound (LabelledBord.cylinder_comp W.toLabelledBord)
  comp_id f := f.inductionOn fun W => Quotient.sound (LabelledBord.comp_cylinder W.toLabelledBord)
  assoc f g h := f.inductionOn fun W => g.inductionOn fun V => h.inductionOn fun U =>
    Quotient.sound (LabelledBord.comp_assoc W.toLabelledBord V.toLabelledBord U.toLabelledBord)

end DecoratedClosed

/-- The morphism that a decorated bordism represents. -/
def DecoratedBord.toHom (W : DecoratedBord M N) : M ⟶ N := Quotient.mk _ W

namespace DecoratedBord

theorem exists_toHom_eq (f : M ⟶ N) : ∃ W : DecoratedBord M N, W.toHom = f := Quotient.exists_rep f

theorem toHom_eq_toHom_iff {W V : DecoratedBord M N} :
    W.toHom = V.toHom ↔ W.toLabelledBord.Equiv V.toLabelledBord :=
  Quotient.eq

end DecoratedBord

namespace DecoratedClosed

/-- Disjoint union of morphisms. -/
def sumHom (f : M ⟶ N) (g : M' ⟶ N') : M.sum M' ⟶ N.sum N' :=
  Quotient.map₂ DecoratedBord.sum (fun _ _ h _ _ h' => LabelledBord.sum_congr h h') f g

/-- An isomorphism of decorated manifolds. -/
abbrev IsIso (M N : DecoratedClosed F) (e : M.carrier ≃ₜ N.carrier) : Prop :=
  LabelledClosed.IsIso M.toLabelledClosed N.toLabelledClosed e

/-- The morphism given by an isomorphism: the class of its cylinder. -/
def homeoHom (e : M.carrier ≃ₜ N.carrier) (he : IsIso M N e) : M ⟶ N :=
  (DecoratedBord.ofHomeo e he).toHom

theorem homeoHom_comp (e : M.carrier ≃ₜ N.carrier) (he : IsIso M N e) (e' : N.carrier ≃ₜ P.carrier)
    (he' : IsIso N P e') : homeoHom e he ≫ homeoHom e' he' = homeoHom (e.trans e') (he.trans he') :=
  Quotient.sound (LabelledBord.ofHomeo_trans e he e' he')

theorem homeoHom_congr {e e' : M.carrier ≃ₜ N.carrier} {he : IsIso M N e} {he' : IsIso M N e'}
    (h : ∀ x, e x = e' x) : homeoHom e he = homeoHom e' he' :=
  Quotient.sound (LabelledBord.mapOut_ext _ he he' (Homeomorph.ext h))

theorem homeoHom_eq_id {e : M.carrier ≃ₜ M.carrier} {he : IsIso M M e} (h : ∀ x, e x = x) :
    homeoHom e he = 𝟙 M :=
  (homeoHom_congr (he' := LabelledClosed.isIso_refl M.toLabelledClosed) h).trans
    (Quotient.sound (LabelledBord.mapOut_refl (.cylinder M.toLabelledClosed)))

theorem id_eq_homeoHom (M : DecoratedClosed F) :
    𝟙 M = homeoHom _ (LabelledClosed.isIso_refl M.toLabelledClosed) :=
  (homeoHom_eq_id fun _ => rfl).symm

/-- Two homeomorphisms side by side. -/
def sumHomeo (e : M.carrier ≃ₜ N.carrier) (e' : M'.carrier ≃ₜ N'.carrier) :
    (M.sum M').carrier ≃ₜ (N.sum N').carrier :=
  e.sumCongr e'

theorem isIso_sumHomeo {e : M.carrier ≃ₜ N.carrier} (he : IsIso M N e)
    {e' : M'.carrier ≃ₜ N'.carrier} (he' : IsIso M' N' e') :
    IsIso (M.sum M') (N.sum N') (sumHomeo e e') :=
  he.sumCongr he'

theorem sumHom_homeoHom (e : M.carrier ≃ₜ N.carrier) (he : IsIso M N e)
    (e' : M'.carrier ≃ₜ N'.carrier) (he' : IsIso M' N' e') :
    sumHom (homeoHom e he) (homeoHom e' he') = homeoHom (sumHomeo e e') (isIso_sumHomeo he he') :=
  Quotient.sound (LabelledBord.sum_ofHomeo e he e' he')

/-- An isomorphism of manifolds as an isomorphism of the category. -/
def homeoIso (e : M.carrier ≃ₜ N.carrier) (he : IsIso M N e) : M ≅ N where
  hom := homeoHom e he
  inv := homeoHom e.symm he.symm
  hom_inv_id := (homeoHom_comp _ _ _ _).trans (homeoHom_eq_id e.symm_apply_apply)
  inv_hom_id := (homeoHom_comp _ _ _ _).trans (homeoHom_eq_id e.apply_symm_apply)

/-- A square of a bordism and its reparametrisation, with the isomorphisms at its ends. -/
theorem toHom_comp_homeoHom {W : DecoratedBord M N} {W' : DecoratedBord M' N'}
    {e : M.carrier ≃ₜ M'.carrier} {he : IsIso M M' e} {e' : N.carrier ≃ₜ N'.carrier}
    {he' : IsIso N N' e'}
    (h : (W.toLabelledBord.mapOut e' he').Equiv (W'.toLabelledBord.mapIn e he)) :
    W.toHom ≫ homeoHom e' he' = homeoHom e he ≫ W'.toHom :=
  Quotient.sound (LabelledBord.equiv_equivalence.trans (LabelledBord.comp_ofHomeo _ e' he')
    (LabelledBord.equiv_equivalence.trans h
      (LabelledBord.equiv_equivalence.symm (LabelledBord.ofHomeo_comp _ e he))))

instance : IsEmpty (empty F).carrier := inferInstanceAs (IsEmpty PEmpty)

/-- Rebracketing three manifolds, as a homeomorphism. -/
def assocHomeo (M N P : DecoratedClosed F) :
    ((M.sum N).sum P).carrier ≃ₜ (M.sum (N.sum P)).carrier :=
  Homeomorph.sumAssoc M.carrier N.carrier P.carrier

theorem isIso_assocHomeo (M N P : DecoratedClosed F) :
    IsIso ((M.sum N).sum P) (M.sum (N.sum P)) (assocHomeo M N P) :=
  LabelledClosed.isIso_sumAssoc _ _ _

/-- Dropping an empty first summand, as a homeomorphism. -/
def emptySumHomeo (M : DecoratedClosed F) : ((empty F).sum M).carrier ≃ₜ M.carrier :=
  Homeomorph.emptySum M.carrier (empty F).carrier

theorem isIso_emptySumHomeo (M : DecoratedClosed F) :
    IsIso ((empty F).sum M) M (emptySumHomeo M) :=
  LabelledClosed.isIso_emptySum _

/-- Dropping an empty second summand, as a homeomorphism. -/
def sumEmptyHomeo (M : DecoratedClosed F) : (M.sum (empty F)).carrier ≃ₜ M.carrier :=
  Homeomorph.sumEmpty M.carrier (empty F).carrier

theorem isIso_sumEmptyHomeo (M : DecoratedClosed F) :
    IsIso (M.sum (empty F)) M (sumEmptyHomeo M) :=
  LabelledClosed.isIso_sumEmpty _

/-- Exchanging two summands, as a homeomorphism. -/
def swapHomeo (M N : DecoratedClosed F) : (M.sum N).carrier ≃ₜ (N.sum M).carrier :=
  Homeomorph.sumComm M.carrier N.carrier

theorem isIso_swapHomeo (M N : DecoratedClosed F) : IsIso (M.sum N) (N.sum M) (swapHomeo M N) :=
  LabelledClosed.isIso_sumComm _ _

/-- Rebracketing three manifolds. -/
def assocIso (M N P : DecoratedClosed F) : (M.sum N).sum P ≅ M.sum (N.sum P) :=
  homeoIso _ (isIso_assocHomeo M N P)

/-- Dropping an empty first summand. -/
def emptySumIso (M : DecoratedClosed F) : (empty F).sum M ≅ M :=
  homeoIso _ (isIso_emptySumHomeo M)

/-- Dropping an empty second summand. -/
def sumEmptyIso (M : DecoratedClosed F) : M.sum (empty F) ≅ M :=
  homeoIso _ (isIso_sumEmptyHomeo M)

/-- Exchanging two summands. -/
def swapIso (M N : DecoratedClosed F) : M.sum N ≅ N.sum M :=
  homeoIso _ (isIso_swapHomeo M N)

instance monoidalCategoryStruct : MonoidalCategoryStruct (DecoratedClosed F) where
  tensorObj := sum
  whiskerLeft M _ _ f := sumHom (𝟙 M) f
  whiskerRight f N := sumHom f (𝟙 N)
  tensorHom f g := sumHom f g
  tensorUnit := empty F
  associator := assocIso
  leftUnitor := emptySumIso
  rightUnitor := sumEmptyIso

theorem sumHom_id (M N : DecoratedClosed F) : sumHom (𝟙 M) (𝟙 N) = 𝟙 (M.sum N) :=
  Quotient.sound (LabelledBord.sum_cylinder M.toLabelledClosed N.toLabelledClosed)

theorem sumHom_comp {M₁ N₁ P₁ M₂ N₂ P₂ : DecoratedClosed F} (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂)
    (g₁ : N₁ ⟶ P₁) (g₂ : N₂ ⟶ P₂) : sumHom f₁ f₂ ≫ sumHom g₁ g₂ = sumHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  obtain ⟨W, rfl⟩ := DecoratedBord.exists_toHom_eq f₁
  obtain ⟨W', rfl⟩ := DecoratedBord.exists_toHom_eq f₂
  obtain ⟨V, rfl⟩ := DecoratedBord.exists_toHom_eq g₁
  obtain ⟨V', rfl⟩ := DecoratedBord.exists_toHom_eq g₂
  exact Quotient.sound (LabelledBord.sum_comp W.toLabelledBord V.toLabelledBord W'.toLabelledBord
    V'.toLabelledBord)

theorem assocIso_naturality {M₁ M₂ M₃ N₁ N₂ N₃ : DecoratedClosed F} (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂)
    (f₃ : M₃ ⟶ N₃) : sumHom (sumHom f₁ f₂) f₃ ≫ (assocIso N₁ N₂ N₃).hom =
      (assocIso M₁ M₂ M₃).hom ≫ sumHom f₁ (sumHom f₂ f₃) := by
  obtain ⟨W, rfl⟩ := DecoratedBord.exists_toHom_eq f₁
  obtain ⟨V, rfl⟩ := DecoratedBord.exists_toHom_eq f₂
  obtain ⟨U, rfl⟩ := DecoratedBord.exists_toHom_eq f₃
  exact toHom_comp_homeoHom (W := (W.sum V).sum U) (W' := W.sum (V.sum U))
    (LabelledBord.sum_assoc W.toLabelledBord V.toLabelledBord U.toLabelledBord)

theorem emptySumIso_naturality (f : M ⟶ N) :
    sumHom (𝟙 (empty F)) f ≫ (emptySumIso N).hom = (emptySumIso M).hom ≫ f := by
  obtain ⟨W, rfl⟩ := DecoratedBord.exists_toHom_eq f
  exact toHom_comp_homeoHom (W := (DecoratedBord.cylinder (empty F)).sum W)
    (LabelledBord.empty_sum W.toLabelledBord)

theorem sumEmptyIso_naturality (f : M ⟶ N) :
    sumHom f (𝟙 (empty F)) ≫ (sumEmptyIso N).hom = (sumEmptyIso M).hom ≫ f := by
  obtain ⟨W, rfl⟩ := DecoratedBord.exists_toHom_eq f
  exact toHom_comp_homeoHom (W := W.sum (DecoratedBord.cylinder (empty F)))
    (LabelledBord.sum_empty W.toLabelledBord)

theorem swapIso_naturality (f : M ⟶ N) (g : M' ⟶ N') :
    sumHom f g ≫ (swapIso N N').hom = (swapIso M M').hom ≫ sumHom g f := by
  obtain ⟨W, rfl⟩ := DecoratedBord.exists_toHom_eq f
  obtain ⟨V, rfl⟩ := DecoratedBord.exists_toHom_eq g
  exact toHom_comp_homeoHom (W := W.sum V) (W' := V.sum W)
    (LabelledBord.sum_comm W.toLabelledBord V.toLabelledBord)

theorem pentagon (A B C E : DecoratedClosed F) :
    sumHom (assocIso A B C).hom (𝟙 E) ≫ (assocIso A (B.sum C) E).hom ≫
        sumHom (𝟙 A) (assocIso B C E).hom =
      (assocIso (A.sum B) C E).hom ≫ (assocIso A B (C.sum E)).hom := by
  simp only [assocIso, homeoIso, id_eq_homeoHom, sumHom_homeoHom, homeoHom_comp]
  exact homeoHom_congr fun x => by rcases x with ((x | x) | x) | x <;> rfl

theorem triangle (M N : DecoratedClosed F) :
    (assocIso M (empty F) N).hom ≫ sumHom (𝟙 M) (emptySumIso N).hom =
      sumHom (sumEmptyIso M).hom (𝟙 N) := by
  simp only [assocIso, emptySumIso, sumEmptyIso, homeoIso, id_eq_homeoHom, sumHom_homeoHom,
    homeoHom_comp]
  exact homeoHom_congr fun x => by
    rcases x with (x | x) | x
    exacts [rfl, isEmptyElim x, rfl]

theorem hexagon (A B C : DecoratedClosed F) :
    (assocIso A B C).hom ≫ (swapIso A (B.sum C)).hom ≫ (assocIso B C A).hom =
      sumHom (swapIso A B).hom (𝟙 C) ≫ (assocIso B A C).hom ≫ sumHom (𝟙 B) (swapIso A C).hom := by
  simp only [assocIso, swapIso, homeoIso, id_eq_homeoHom, sumHom_homeoHom, homeoHom_comp]
  exact homeoHom_congr fun x => by rcases x with (x | x) | x <;> rfl

theorem hexagon_inv (A B C : DecoratedClosed F) :
    (assocIso A B C).inv ≫ (swapIso (A.sum B) C).hom ≫ (assocIso C A B).inv =
      sumHom (𝟙 A) (swapIso B C).hom ≫ (assocIso A C B).inv ≫ sumHom (swapIso A C).hom (𝟙 B) := by
  simp only [assocIso, swapIso, homeoIso, id_eq_homeoHom, sumHom_homeoHom, homeoHom_comp]
  exact homeoHom_congr fun x => by rcases x with x | x | x <;> rfl

/-- The monoidal category of decorated bordisms with smooth strata under disjoint union, the empty
manifold being the unit. -/
instance monoidalCategory : MonoidalCategory (DecoratedClosed F) :=
  .ofTensorHom
    (id_tensorHom_id := sumHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := sumHom_comp)
    (associator_naturality := assocIso_naturality)
    (leftUnitor_naturality := emptySumIso_naturality)
    (rightUnitor_naturality := sumEmptyIso_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

/-- The symmetric monoidal category of decorated bordisms with smooth strata, the braiding being the
cylinder of the exchange of two summands. -/
instance symmetricCategory : SymmetricCategory (DecoratedClosed F) where
  braiding := swapIso
  braiding_naturality_right M _ _ f := swapIso_naturality (𝟙 M) f
  braiding_naturality_left f N := swapIso_naturality f (𝟙 N)
  hexagon_forward := hexagon
  hexagon_reverse := hexagon_inv
  symmetry M N := (swapIso M N).hom_inv_id

end DecoratedClosed

end DefectTQFT
