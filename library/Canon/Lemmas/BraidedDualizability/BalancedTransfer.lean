/-
Linearity of a functor on one side carried to the other side along balancings.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.TensorCat.Bimodule

/-!
# Transfer of linearity along balancings

Let `M` and `N` be bimodule categories over monoidal categories `E` and `D` and let monoidal
functors `a : P ⥤ E` and `b : P ⥤ D` be balanced on both, by isomorphisms
`a p ⊙ₗ x ≅ x ⊙ᵣ b p`. A functor `F : M ⥤ N` that commutes with the action of the `a p` then
commutes with the action of the `b p`, and conversely, uniquely in a way compatible with the
balancings.

* `BraidedDualizability.Balancing`: the isomorphisms.
* `BraidedDualizability.Balancing.comap`: pulled back along monoidal functors and isomorphisms.
* `BraidedDualizability.Balancing.exists_right`: from the left side to the right side.
* `BraidedDualizability.Balancing.exists_left`: from the right side to the left side.
-/

universe v u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

variable {E D P G : Type u} [Category.{v} E] [MonoidalCategory E] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} P] [MonoidalCategory P] [Category.{v} G] [MonoidalCategory G]
  {M N : Type u} [Category.{v} M] [MonoidalLeftAction E M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory E D M] [Category.{v} N] [MonoidalLeftAction E N]
  [MonoidalRightAction D N] [TensorCat.BimoduleCategory E D N]

open TensorCat (BimoduleCategory)

/-- Isomorphisms `a p ⊙ₗ x ≅ x ⊙ᵣ b p`, natural and compatible with the tensor product and the
unit of `P`. -/
structure Balancing (a : P ⥤ E) [a.Monoidal] (b : P ⥤ D) [b.Monoidal] (M : Type u) [Category.{v} M]
    [MonoidalLeftAction E M] [MonoidalRightAction D M] [BimoduleCategory E D M] where
  /-- The isomorphism. -/
  iso (p : P) (x : M) : a.obj p ⊙ₗ x ≅ x ⊙ᵣ b.obj p
  naturality_left {p p' : P} (f : p ⟶ p') (x : M) :
    a.map f ⊵ₗ x ≫ (iso p' x).hom = (iso p x).hom ≫ x ⊴ᵣ b.map f
  naturality_right (p : P) {x x' : M} (g : x ⟶ x') :
    a.obj p ⊴ₗ g ≫ (iso p x').hom = (iso p x).hom ≫ g ⊵ᵣ b.obj p
  tensor (p q : P) (x : M) :
    (iso (p ⊗ q) x).hom = δ a p q ⊵ₗ x ≫ (αₗ (a.obj p) (a.obj q) x).hom ≫
      a.obj p ⊴ₗ (iso q x).hom ≫ (BimoduleCategory.middleAssocIso (a.obj p) x (b.obj q)).inv ≫
        (iso p x).hom ⊵ᵣ b.obj q ≫ (αᵣ x (b.obj p) (b.obj q)).inv ≫ x ⊴ᵣ μ b p q
  unit (x : M) :
    (iso (𝟙_ P) x).hom = η a ⊵ₗ x ≫ (λₗ x).hom ≫ (ρᵣ x).inv ≫ x ⊴ᵣ ε b

variable {a : P ⥤ E} [a.Monoidal] {b : P ⥤ D} [b.Monoidal]

/-- A balancing commutes with the left action of `e` when at `e ⊙ₗ x` it is the balancing at `x`
carried past `e` by `γ`. -/
def Balancing.CommLeft (s : Balancing a b M) (e : E) (γ : ∀ p, a.obj p ⊗ e ⟶ e ⊗ a.obj p) :
    Prop :=
  ∀ p x, (s.iso p (e ⊙ₗ x)).hom =
    (αₗ (a.obj p) e x).inv ≫ γ p ⊵ₗ x ≫ (αₗ e (a.obj p) x).hom ≫ e ⊴ₗ (s.iso p x).hom ≫
      (BimoduleCategory.middleAssocIso e x (b.obj p)).inv

/-- A balancing commutes with the right action of `d` when at `x ⊙ᵣ d` it is the balancing at `x`
carried past `d` by `γ`. -/
def Balancing.CommRight (s : Balancing a b M) (d : D) (γ : ∀ p, b.obj p ⊗ d ⟶ d ⊗ b.obj p) :
    Prop :=
  ∀ p x, (s.iso p (x ⊙ᵣ d)).hom =
    (BimoduleCategory.middleAssocIso (a.obj p) x d).inv ≫ (s.iso p x).hom ⊵ᵣ d ≫
      (αᵣ x (b.obj p) d).inv ≫ x ⊴ᵣ γ p ≫ (αᵣ x d (b.obj p)).hom

omit [MonoidalRightAction D M] [TensorCat.BimoduleCategory E D M] in
/-- An inverse morphism cancelled inside a left action. -/
theorem actionHomLeft_cancel {e e' : E} {f : e ⟶ e'} {g : e' ⟶ e} (h : f ≫ g = 𝟙 e) (x : M)
    {z : M} (k : e ⊙ₗ x ⟶ z) : f ⊵ₗ x ≫ g ⊵ₗ x ≫ k = k := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h, MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp]

section Comap

variable {P' : Type u} [Category.{v} P'] [MonoidalCategory P'] {S : P' ⥤ P} [S.Monoidal]
  {a' : P' ⥤ E} [a'.Monoidal] {b' : P' ⥤ D} [b'.Monoidal]
  (t : a' ≅ S ⋙ a) [NatTrans.IsMonoidal t.hom] (v : S ⋙ b ≅ b') [NatTrans.IsMonoidal v.hom]

/-- A balancing pulled back along a monoidal functor and carried along monoidal isomorphisms. -/
def Balancing.comap (s : Balancing a b M) : Balancing a' b' M where
  iso d x :=
    { hom := t.hom.app d ⊵ₗ x ≫ (s.iso (S.obj d) x).hom ≫ x ⊴ᵣ v.hom.app d
      inv := x ⊴ᵣ v.inv.app d ≫ (s.iso (S.obj d) x).inv ≫ t.inv.app d ⊵ₗ x
      hom_inv_id := by simp [← MonoidalRightAction.actionHomRight_comp_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft]
      inv_hom_id := by simp [← MonoidalRightAction.actionHomRight_comp,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc] }
  naturality_left {d d'} f x := by
    have h := s.naturality_left (S.map f) x
    have hv := v.hom.naturality f
    simp only [Functor.comp_map, Functor.comp_obj] at hv
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, t.hom.naturality,
      MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.comp_map]
    simp only [Category.assoc, Functor.comp_obj]
    rw [reassoc_of% h, ← MonoidalRightAction.actionHomRight_comp,
      ← MonoidalRightAction.actionHomRight_comp, hv]
  naturality_right d {x x'} g := by
    have h := s.naturality_right (S.obj d) g
    simp only [Category.assoc]
    rw [MonoidalLeftAction.action_exchange_assoc]
    simp only [Functor.comp_obj]
    rw [reassoc_of% h, MonoidalRightAction.action_exchange]
  tensor p q x := by
    have e : (s.iso (S.obj (p ⊗ q)) x).hom = a.map (δ S p q) ⊵ₗ x ≫
        (s.iso (S.obj p ⊗ S.obj q) x).hom ≫ x ⊴ᵣ b.map (μ S p q) := by
      rw [← Category.assoc, s.naturality_left, Category.assoc,
        ← MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp, Functor.Monoidal.δ_μ]
      simp
    have ht : t.hom.app (p ⊗ q) ≫ a.map (δ S p q) ≫ δ a (S.obj p) (S.obj q) =
        δ a' p q ≫ (t.hom.app p ⊗ₘ t.hom.app q) := by
      rw [← cancel_epi (μ a' p q), NatTrans.IsMonoidal.tensor_assoc,
        Functor.Monoidal.μ_δ_assoc]
      simp
    have hv : μ b (S.obj p) (S.obj q) ≫ b.map (μ S p q) ≫ v.hom.app (p ⊗ q) =
        (v.hom.app p ⊗ₘ v.hom.app q) ≫ μ b' p q := by
      rw [← NatTrans.IsMonoidal.tensor]
      simp
    simp only [e, s.tensor, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.actionHomRight_comp, hv, ht, Functor.comp_obj]
    have n := MonoidalLeftAction.actionAssocIso_hom_naturality (t.hom.app p) (t.hom.app q) (𝟙 x)
    have n' := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 x) (v.hom.app p) (v.hom.app q)
    simp only [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHomRight_id,
      Category.comp_id, MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp, Functor.comp_obj] at n n'
    have m₁ := BimoduleCategory.middleAssocIso_hom_naturality (t.hom.app p) (𝟙 x)
      (𝟙 (b'.obj q))
    have m₂ := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (a.obj (S.obj p))) (𝟙 x)
      (v.hom.app q)
    simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
      MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHomLeft,
      MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHomLeft,
      Functor.comp_obj] at m₁ m₂
    have m₁' := ((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) m₁).trans (Iso.inv_hom_id_assoc _ _))))
    have m₂' := ((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) m₂).trans (Iso.inv_hom_id_assoc _ _))))
    have n₂ : ∀ {z : M} (k : _ ⟶ z), (αᵣ x (b.obj (S.obj p)) (b.obj (S.obj q))).inv ≫
        x ⊴ᵣ (v.hom.app p ⊗ₘ v.hom.app q) ≫ k =
      (x ⊴ᵣ v.hom.app p) ⊵ᵣ b.obj (S.obj q) ≫ (x ⊙ᵣ b'.obj p) ⊴ᵣ v.hom.app q ≫
        (αᵣ x (b'.obj p) (b'.obj q)).inv ≫ k := fun k => by
      simp only [← Category.assoc]
      refine congrArg (· ≫ k) ?_
      rw [Iso.eq_comp_inv, Category.assoc, n', Iso.inv_hom_id_assoc]
    simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp,
      Category.assoc]
    rw [reassoc_of% n, n₂, reassoc_of% m₁']
    refine congrArg (fun u => _ ≫ _ ≫ u) ?_
    rw [MonoidalLeftAction.action_exchange_assoc (t.hom.app p),
      MonoidalLeftAction.action_exchange_assoc (t.hom.app p),
      MonoidalLeftAction.action_exchange_assoc (t.hom.app p)]
    simp only [Functor.comp_obj]
    rw [← reassoc_of% m₂', ← MonoidalRightAction.action_exchange_assoc,
      ← MonoidalRightAction.action_exchange_assoc]
  unit x := by
    have e : (s.iso (S.obj (𝟙_ P')) x).hom = a.map (η S) ⊵ₗ x ≫
        (s.iso (𝟙_ P) x).hom ≫ x ⊴ᵣ b.map (ε S) := by
      rw [← Category.assoc, s.naturality_left, Category.assoc,
        ← MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp, Functor.Monoidal.η_ε]
      simp
    have ht : t.hom.app (𝟙_ P') ≫ a.map (η S) ≫ η a = η a' := by
      rw [← cancel_epi (ε a'), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η]
      simp
    have hv : ε b ≫ b.map (ε S) ≫ v.hom.app (𝟙_ P') = ε b' := by
      rw [← NatTrans.IsMonoidal.unit (τ := v.hom)]
      simp
    simp only [e, s.unit, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.actionHomRight_comp, hv, ht, Functor.comp_obj]

/-- A pulled back balancing commutes with what the balancing commutes with. -/
theorem Balancing.CommLeft.comap {s : Balancing a b M} {e : E}
    {γ : ∀ p, a.obj p ⊗ e ⟶ e ⊗ a.obj p} (h : s.CommLeft e γ)
    {γ' : ∀ d, a'.obj d ⊗ e ⟶ e ⊗ a'.obj d}
    (hγ : ∀ d, γ' d ≫ e ◁ t.hom.app d = t.hom.app d ▷ e ≫ γ (S.obj d)) :
    (s.comap t v).CommLeft e γ' := fun d x => by
  dsimp only [Balancing.comap]
  rw [h (S.obj d) x]
  have n := MonoidalLeftAction.actionAssocIso_hom_naturality (t.hom.app d) (𝟙 e) (𝟙 x)
  have n' := MonoidalLeftAction.actionAssocIso_hom_naturality (𝟙 e) (t.hom.app d) (𝟙 x)
  have m₁ := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 e) (𝟙 x) (v.hom.app d)
  simp only [tensorHom_id, id_tensorHom, MonoidalLeftAction.actionHom_id,
    MonoidalLeftAction.id_actionHom, Functor.comp_obj,
    MonoidalRightAction.id_actionHom, MonoidalLeftAction.id_actionHomLeft] at n n' m₁
  have m₁' := ((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) m₁).trans (Iso.inv_hom_id_assoc _ _))))
  have c := hγ d
  simp only [Functor.comp_obj] at c
  have n₁ : t.hom.app d ⊵ₗ (e ⊙ₗ x) ≫ (αₗ (a.obj (S.obj d)) e x).inv =
      (αₗ (a'.obj d) e x).inv ≫ (t.hom.app d ▷ e) ⊵ₗ x := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, n]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% n₁, ← MonoidalLeftAction.comp_actionHomLeft_assoc, ← c,
    MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% n', m₁']

end Comap

variable (sM : Balancing a b M) (sN : Balancing a b N) (F : M ⥤ N)

/-- **From the right side to the left side.** A functor commuting with the right action
compatibly commutes with the left action of the balanced objects: the lineator is natural,
multiplicative, commutes with the middle associators, and past objects `e` of given lineator it
moves by the commutation of `e`. -/
theorem Balancing.exists_left (σ : ∀ x d, F.obj (x ⊙ᵣ d) ≅ F.obj x ⊙ᵣ d)
    (σl : ∀ {x x' : M} (g : x ⟶ x') (d : D),
      F.map (g ⊵ᵣ d) ≫ (σ x' d).hom = (σ x d).hom ≫ F.map g ⊵ᵣ d)
    (σr : ∀ (x : M) {d d' : D} (f : d ⟶ d'),
      F.map (x ⊴ᵣ f) ≫ (σ x d').hom = (σ x d).hom ≫ F.obj x ⊴ᵣ f)
    (σa : ∀ x d d', (σ x (d ⊗ d')).hom ≫ (αᵣ (F.obj x) d d').hom =
      F.map (αᵣ x d d').hom ≫ (σ (x ⊙ᵣ d) d').hom ≫ (σ x d).hom ⊵ᵣ d')
    (γD : ∀ d p, b.obj p ⊗ d ⟶ d ⊗ b.obj p) (hM : ∀ d, sM.CommRight d (γD d))
    (hN : ∀ d, sN.CommRight d (γD d)) :
    ∃ r : ∀ p x, F.obj (a.obj p ⊙ₗ x) ≅ a.obj p ⊙ₗ F.obj x,
      (∀ p x, F.map (sM.iso p x).hom ≫ (σ x (b.obj p)).hom =
        (r p x).hom ≫ (sN.iso p (F.obj x)).hom) ∧
      (∀ {p p' : P} (f : p ⟶ p') (x : M),
        F.map (a.map f ⊵ₗ x) ≫ (r p' x).hom = (r p x).hom ≫ a.map f ⊵ₗ F.obj x) ∧
      (∀ (p : P) {x x' : M} (g : x ⟶ x'),
        F.map (a.obj p ⊴ₗ g) ≫ (r p x').hom = (r p x).hom ≫ a.obj p ⊴ₗ F.map g) ∧
      (∀ p x d, (σ (a.obj p ⊙ₗ x) d).hom ≫ (r p x).hom ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso (a.obj p) (F.obj x) d).hom =
        F.map (BimoduleCategory.middleAssocIso (a.obj p) x d).hom ≫ (r p (x ⊙ᵣ d)).hom ≫
          a.obj p ⊴ₗ (σ x d).hom) ∧
      (∀ p q x, (r (p ⊗ q) x).hom ≫ δ a p q ⊵ₗ F.obj x ≫
          (αₗ (a.obj p) (a.obj q) (F.obj x)).hom =
        F.map (δ a p q ⊵ₗ x ≫ (αₗ (a.obj p) (a.obj q) x).hom) ≫
          (r p (a.obj q ⊙ₗ x)).hom ≫ a.obj p ⊴ₗ (r q x).hom) ∧
      ∀ (e : E) (φ : ∀ x, F.obj (e ⊙ₗ x) ≅ e ⊙ₗ F.obj x),
        (∀ {x x' : M} (g : x ⟶ x'),
          F.map (e ⊴ₗ g) ≫ (φ x').hom = (φ x).hom ≫ e ⊴ₗ F.map g) →
        (∀ x d, (σ (e ⊙ₗ x) d).hom ≫ (φ x).hom ⊵ᵣ d ≫
            (BimoduleCategory.middleAssocIso e (F.obj x) d).hom =
          F.map (BimoduleCategory.middleAssocIso e x d).hom ≫ (φ (x ⊙ᵣ d)).hom ≫
            e ⊴ₗ (σ x d).hom) →
        ∀ γ, sM.CommLeft e γ → sN.CommLeft e γ → ∀ p x,
          (r p (e ⊙ₗ x)).hom ≫ a.obj p ⊴ₗ (φ x).hom ≫ (αₗ (a.obj p) e (F.obj x)).inv ≫
              γ p ⊵ₗ F.obj x ≫ (αₗ e (a.obj p) (F.obj x)).hom =
            F.map ((αₗ (a.obj p) e x).inv ≫ γ p ⊵ₗ x ≫ (αₗ e (a.obj p) x).hom) ≫
              (φ (a.obj p ⊙ₗ x)).hom ≫ e ⊴ₗ (r p x).hom := by
  have σai : ∀ x d d', F.map (αᵣ x d d').inv ≫ (σ x (d ⊗ d')).hom =
      (σ (x ⊙ᵣ d) d').hom ≫ (σ x d).hom ⊵ᵣ d' ≫ (αᵣ (F.obj x) d d').inv := fun x d d' => by
    rw [← cancel_mono (αᵣ (F.obj x) d d').hom]
    simp [σa, ← F.map_comp_assoc]
  let r p x : F.obj (a.obj p ⊙ₗ x) ≅ a.obj p ⊙ₗ F.obj x :=
    F.mapIso (sM.iso p x) ≪≫ σ x (b.obj p) ≪≫ (sN.iso p (F.obj x)).symm
  have comm : ∀ p x, F.map (sM.iso p x).hom ≫ (σ x (b.obj p)).hom =
      (r p x).hom ≫ (sN.iso p (F.obj x)).hom := fun p x => by simp [r]
  have natp : ∀ {p p' : P} (f : p ⟶ p') (x : M),
      F.map (a.map f ⊵ₗ x) ≫ (r p' x).hom = (r p x).hom ≫ a.map f ⊵ₗ F.obj x := fun {p p'} f x => by
    rw [← cancel_mono (sN.iso p' (F.obj x)).hom, Category.assoc, Category.assoc, ← comm,
      sN.naturality_left, ← F.map_comp_assoc, sM.naturality_left, F.map_comp_assoc, σr,
      reassoc_of% (comm p x)]
  have natx : ∀ (p : P) {x x' : M} (g : x ⟶ x'),
      F.map (a.obj p ⊴ₗ g) ≫ (r p x').hom = (r p x).hom ≫ a.obj p ⊴ₗ F.map g := fun p x x' g => by
    rw [← cancel_mono (sN.iso p (F.obj x')).hom, Category.assoc, Category.assoc, ← comm,
      sN.naturality_right, ← F.map_comp_assoc, sM.naturality_right, F.map_comp_assoc, σl,
      reassoc_of% (comm p x)]
  have middle : ∀ p x d, (σ (a.obj p ⊙ₗ x) d).hom ≫ (r p x).hom ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso (a.obj p) (F.obj x) d).hom =
      F.map (BimoduleCategory.middleAssocIso (a.obj p) x d).hom ≫ (r p (x ⊙ᵣ d)).hom ≫
        a.obj p ⊴ₗ (σ x d).hom := fun p x d => by
    rw [← cancel_mono (sN.iso p (F.obj x ⊙ᵣ d)).hom]
    simp only [Category.assoc]
    rw [sN.naturality_right, ← reassoc_of% (comm p (x ⊙ᵣ d)), hM d, hN d]
    simp only [Iso.hom_inv_id_assoc, ← F.map_comp_assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ← comm,
      MonoidalRightAction.comp_actionHomLeft_assoc, F.map_comp_assoc, ← reassoc_of% (σl),
      F.map_comp_assoc, F.map_comp_assoc, ← σa, reassoc_of% (σr), reassoc_of% (σai)]
  have middle' : ∀ p x d, (r p (x ⊙ᵣ d)).hom ≫ a.obj p ⊴ₗ (σ x d).hom ≫
        (BimoduleCategory.middleAssocIso (a.obj p) (F.obj x) d).inv =
      F.map (BimoduleCategory.middleAssocIso (a.obj p) x d).inv ≫
        (σ (a.obj p ⊙ₗ x) d).hom ≫ (r p x).hom ⊵ᵣ d := fun p x d => by
    rw [← cancel_mono (BimoduleCategory.middleAssocIso (a.obj p) (F.obj x) d).hom]
    simp [middle, ← F.map_comp_assoc]
  refine ⟨r, comm, natp, natx, middle, fun p q x => ?_, fun e φ φn φm γ hγM hγN p x => ?_⟩
  · rw [← cancel_mono (a.obj p ⊴ₗ (sN.iso q (F.obj x)).hom ≫
      (BimoduleCategory.middleAssocIso (a.obj p) (F.obj x) (b.obj q)).inv ≫
        (sN.iso p (F.obj x)).hom ⊵ᵣ b.obj q ≫ (αᵣ (F.obj x) (b.obj p) (b.obj q)).inv ≫
          F.obj x ⊴ᵣ μ b p q)]
    simp only [Category.assoc]
    rw [← sN.tensor, ← comm, ← MonoidalLeftAction.actionHomRight_comp_assoc, ← comm,
      MonoidalLeftAction.actionHomRight_comp_assoc, ← reassoc_of% (natx p (sM.iso q x).hom),
      reassoc_of% (middle' p x (b.obj q)), ← MonoidalRightAction.comp_actionHomLeft_assoc, ← comm,
      MonoidalRightAction.comp_actionHomLeft_assoc, ← reassoc_of% (σl), ← reassoc_of% (σai), ← σr,
      sM.tensor]
    simp only [Functor.map_comp, Category.assoc]
  · have φi : (φ (x ⊙ᵣ b.obj p)).hom ≫ e ⊴ₗ (σ x (b.obj p)).hom ≫
          (BimoduleCategory.middleAssocIso e (F.obj x) (b.obj p)).inv =
        F.map (BimoduleCategory.middleAssocIso e x (b.obj p)).inv ≫
          (σ (e ⊙ₗ x) (b.obj p)).hom ≫ (φ x).hom ⊵ᵣ b.obj p := by
      rw [← cancel_mono (BimoduleCategory.middleAssocIso e (F.obj x) (b.obj p)).hom]
      simp [φm, ← F.map_comp_assoc]
    rw [← cancel_mono (e ⊴ₗ (sN.iso p (F.obj x)).hom ≫
      (BimoduleCategory.middleAssocIso e (F.obj x) (b.obj p)).inv)]
    simp only [Category.assoc]
    rw [← hγN p (F.obj x), sN.naturality_right, ← reassoc_of% (comm p (e ⊙ₗ x)), hγM p x,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, ← comm,
      MonoidalLeftAction.actionHomRight_comp_assoc, ← reassoc_of% (φn), φi]
    simp only [Functor.map_comp, Category.assoc]

variable {U : P ⥤ G} [U.Monoidal] {ι : G ⥤ E} [ι.Monoidal]
  (tM : Balancing (U ⋙ ι) b M) (tN : Balancing (U ⋙ ι) b N)

/-- **From the left side to the right side.** A functor commuting with the left action through
`ι` compatibly commutes with the right action of the objects balanced with some `ι (U p)`. -/
theorem Balancing.exists_right (φ : ∀ c x, F.obj (ι.obj c ⊙ₗ x) ≅ ι.obj c ⊙ₗ F.obj x)
    (φl : ∀ {c c' : G} (f : c ⟶ c') (x : M),
      F.map (ι.map f ⊵ₗ x) ≫ (φ c' x).hom = (φ c x).hom ≫ ι.map f ⊵ₗ F.obj x)
    (φr : ∀ (c : G) {x x' : M} (g : x ⟶ x'),
      F.map (ι.obj c ⊴ₗ g) ≫ (φ c x').hom = (φ c x).hom ≫ ι.obj c ⊴ₗ F.map g)
    (φa : ∀ c c' x, (φ (c ⊗ c') x).hom ≫ δ ι c c' ⊵ₗ F.obj x ≫
        (αₗ (ι.obj c) (ι.obj c') (F.obj x)).hom =
      F.map (δ ι c c' ⊵ₗ x ≫ (αₗ (ι.obj c) (ι.obj c') x).hom) ≫
        (φ c (ι.obj c' ⊙ₗ x)).hom ≫ ι.obj c ⊴ₗ (φ c' x).hom)
    (φu : ∀ x, (φ (𝟙_ G) x).hom ≫ η ι ⊵ₗ F.obj x ≫ (λₗ (F.obj x)).hom =
      F.map (η ι ⊵ₗ x ≫ (λₗ x).hom))
    (γ : ∀ c p, U.obj p ⊗ c ⟶ c ⊗ U.obj p)
    (hM : ∀ c, tM.CommLeft (ι.obj c) fun p => μ ι (U.obj p) c ≫ ι.map (γ c p) ≫ δ ι c (U.obj p))
    (hN : ∀ c, tN.CommLeft (ι.obj c) fun p =>
      μ ι (U.obj p) c ≫ ι.map (γ c p) ≫ δ ι c (U.obj p)) :
    ∃ σ : ∀ p x, F.obj (x ⊙ᵣ b.obj p) ≅ F.obj x ⊙ᵣ b.obj p,
      (∀ p x, F.map (tM.iso p x).hom ≫ (σ p x).hom =
        (φ (U.obj p) x).hom ≫ (tN.iso p (F.obj x)).hom) ∧
      (∀ {p p' : P} (f : p ⟶ p') (x : M),
        F.map (x ⊴ᵣ b.map f) ≫ (σ p' x).hom = (σ p x).hom ≫ F.obj x ⊴ᵣ b.map f) ∧
      (∀ (p : P) {x x' : M} (g : x ⟶ x'),
        F.map (g ⊵ᵣ b.obj p) ≫ (σ p x').hom = (σ p x).hom ≫ F.map g ⊵ᵣ b.obj p) ∧
      (∀ c p x, (σ p (ι.obj c ⊙ₗ x)).hom ≫ (φ c x).hom ⊵ᵣ b.obj p ≫
          (BimoduleCategory.middleAssocIso (ι.obj c) (F.obj x) (b.obj p)).hom =
        F.map (BimoduleCategory.middleAssocIso (ι.obj c) x (b.obj p)).hom ≫
          (φ c (x ⊙ᵣ b.obj p)).hom ≫ ι.obj c ⊴ₗ (σ p x).hom) ∧
      (∀ p q x, (σ (p ⊗ q) x).hom ≫ F.obj x ⊴ᵣ δ b p q ≫
          (αᵣ (F.obj x) (b.obj p) (b.obj q)).hom =
        F.map (x ⊴ᵣ δ b p q ≫ (αᵣ x (b.obj p) (b.obj q)).hom) ≫
          (σ q (x ⊙ᵣ b.obj p)).hom ≫ (σ p x).hom ⊵ᵣ b.obj q) ∧
      ∀ x, (σ (𝟙_ P) x).hom ≫ F.obj x ⊴ᵣ η b ≫ (ρᵣ (F.obj x)).hom =
        F.map (x ⊴ᵣ η b ≫ (ρᵣ x).hom) := by
  let σ p x : F.obj (x ⊙ᵣ b.obj p) ≅ F.obj x ⊙ᵣ b.obj p :=
    F.mapIso (tM.iso p x).symm ≪≫ φ (U.obj p) x ≪≫ tN.iso p (F.obj x)
  have comm : ∀ p x, F.map (tM.iso p x).hom ≫ (σ p x).hom =
      (φ (U.obj p) x).hom ≫ (tN.iso p (F.obj x)).hom := fun p x => by
    simp [σ, ← F.map_comp_assoc]
  have natx : ∀ (p : P) {x x' : M} (g : x ⟶ x'),
      F.map (g ⊵ᵣ b.obj p) ≫ (σ p x').hom = (σ p x).hom ≫ F.map g ⊵ᵣ b.obj p := fun p x x' g => by
    rw [← cancel_epi (F.map (tM.iso p x).hom), ← F.map_comp_assoc, ← tM.naturality_right,
      F.map_comp_assoc, comm, reassoc_of% (comm p x), ← tN.naturality_right]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (φr (U.obj p) g)).trans (Category.assoc _ _ _))
  have φa' : ∀ c c' x, (φ c (ι.obj c' ⊙ₗ x)).hom ≫ ι.obj c ⊴ₗ (φ c' x).hom =
      F.map ((αₗ (ι.obj c) (ι.obj c') x).inv ≫ μ ι c c' ⊵ₗ x) ≫ (φ (c ⊗ c') x).hom ≫
        δ ι c c' ⊵ₗ F.obj x ≫ (αₗ (ι.obj c) (ι.obj c') (F.obj x)).hom := fun c c' x => by
    rw [φa, ← F.map_comp_assoc]
    simp [actionHomLeft_cancel (Functor.Monoidal.μ_δ ι c c')]
  have cross : ∀ c p x, (φ (U.obj p) (ι.obj c ⊙ₗ x)).hom ≫ ι.obj (U.obj p) ⊴ₗ (φ c x).hom ≫
        (αₗ (ι.obj (U.obj p)) (ι.obj c) (F.obj x)).inv ≫
          (μ ι (U.obj p) c ≫ ι.map (γ c p) ≫ δ ι c (U.obj p)) ⊵ₗ F.obj x ≫
            (αₗ (ι.obj c) (ι.obj (U.obj p)) (F.obj x)).hom =
      F.map ((αₗ (ι.obj (U.obj p)) (ι.obj c) x).inv ≫
          (μ ι (U.obj p) c ≫ ι.map (γ c p) ≫ δ ι c (U.obj p)) ⊵ₗ x ≫
            (αₗ (ι.obj c) (ι.obj (U.obj p)) x).hom) ≫
        (φ c (ι.obj (U.obj p) ⊙ₗ x)).hom ≫ ι.obj c ⊴ₗ (φ (U.obj p) x).hom := fun c p x => by
    rw [reassoc_of% (φa' (U.obj p) c x)]
    simp only [MonoidalLeftAction.comp_actionHomLeft, Functor.map_comp, Category.assoc,
      Iso.hom_inv_id_assoc, actionHomLeft_cancel (Functor.Monoidal.δ_μ ι (U.obj p) c)]
    rw [← reassoc_of% (φl (γ c p) x), φa c (U.obj p) x]
    simp only [Functor.map_comp, Category.assoc]
  have middle : ∀ c p x, (σ p (ι.obj c ⊙ₗ x)).hom ≫ (φ c x).hom ⊵ᵣ b.obj p ≫
        (BimoduleCategory.middleAssocIso (ι.obj c) (F.obj x) (b.obj p)).hom =
      F.map (BimoduleCategory.middleAssocIso (ι.obj c) x (b.obj p)).hom ≫
        (φ c (x ⊙ᵣ b.obj p)).hom ≫ ι.obj c ⊴ₗ (σ p x).hom := fun c p x => by
    rw [← cancel_epi (F.map (tM.iso p (ι.obj c ⊙ₗ x)).hom), reassoc_of% (comm p (ι.obj c ⊙ₗ x)),
      ← reassoc_of% (tN.naturality_right p (φ c x).hom), hN c p (F.obj x), hM c p x]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      ← F.map_comp_assoc (BimoduleCategory.middleAssocIso (ι.obj c) x (b.obj p)).inv,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [reassoc_of% (φr c (tM.iso p x).hom), ← MonoidalLeftAction.actionHomRight_comp, comm,
      MonoidalLeftAction.actionHomRight_comp]
    have h := congrArg (· ≫ ι.obj c ⊴ₗ (tN.iso p (F.obj x)).hom) (cross c p x)
    simp only [Functor.map_comp, Category.assoc] at h
    exact h
  refine ⟨σ, comm, fun {p p'} f x => ?_, natx, middle, fun p q x => ?_, fun x => ?_⟩
  · rw [← cancel_epi (F.map (tM.iso p x).hom), ← F.map_comp_assoc, ← tM.naturality_left,
      F.map_comp_assoc, comm, reassoc_of% (comm p x), ← tN.naturality_left]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (φl (U.map f) x)).trans (Category.assoc _ _ _))
  · rw [← cancel_epi (F.map (tM.iso (p ⊗ q) x).hom), reassoc_of% (comm (p ⊗ q) x)]
    simp only [tM.tensor, tN.tensor, comp_δ, MonoidalLeftAction.comp_actionHomLeft,
      Functor.map_comp, Category.assoc]
    have e : ∀ {z : N} (k : _ ⟶ z), (φ (U.obj (p ⊗ q)) x).hom ≫
          ι.map (δ U p q) ⊵ₗ F.obj x ≫ δ ι (U.obj p) (U.obj q) ⊵ₗ F.obj x ≫
            (αₗ (ι.obj (U.obj p)) (ι.obj (U.obj q)) (F.obj x)).hom ≫ k =
        F.map (ι.map (δ U p q) ⊵ₗ x) ≫ F.map (δ ι (U.obj p) (U.obj q) ⊵ₗ x) ≫
          F.map (αₗ (ι.obj (U.obj p)) (ι.obj (U.obj q)) x).hom ≫
            (φ (U.obj p) (ι.obj (U.obj q) ⊙ₗ x)).hom ≫
              ι.obj (U.obj p) ⊴ₗ (φ (U.obj q) x).hom ≫ k := fun k => by
      rw [← reassoc_of% (φl (δ U p q) x), reassoc_of% (φa (U.obj p) (U.obj q) x)]
      simp only [Functor.map_comp, Category.assoc]
    refine (e _).trans ?_
    have middle' : ∀ c y, F.map (BimoduleCategory.middleAssocIso (ι.obj c) y (b.obj q)).inv ≫
          (σ q (ι.obj c ⊙ₗ y)).hom ≫ (φ c y).hom ⊵ᵣ b.obj q =
        (φ c (y ⊙ᵣ b.obj q)).hom ≫ ι.obj c ⊴ₗ (σ q y).hom ≫
          (BimoduleCategory.middleAssocIso (ι.obj c) (F.obj y) (b.obj q)).inv := fun c y => by
      rw [← cancel_mono (BimoduleCategory.middleAssocIso (ι.obj c) (F.obj y) (b.obj q)).hom]
      simp [middle, ← F.map_comp_assoc]
    simp only [Functor.comp_obj, Functor.Monoidal.μ_δ, MonoidalRightAction.actionHomRight_id,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id,
      ← MonoidalRightAction.actionHomRight_comp_assoc, ← F.map_comp_assoc (x ⊴ᵣ μ b p q),
      ← MonoidalRightAction.actionHomRight_comp, CategoryTheory.Functor.map_id,
      ← F.map_comp_assoc (αᵣ x (b.obj p) (b.obj q)).inv]
    rw [reassoc_of% (natx q (tM.iso p x).hom), ← MonoidalRightAction.comp_actionHomLeft, comm,
      MonoidalRightAction.comp_actionHomLeft]
    refine congrArg (fun t => _ ≫ _ ≫ _ ≫ t) ?_
    rw [reassoc_of% (middle' (U.obj p) x)]
    erw [reassoc_of% (φr (U.obj p) (tM.iso q x).hom),
      ← MonoidalLeftAction.actionHomRight_comp_assoc, ← comm,
      MonoidalLeftAction.actionHomRight_comp_assoc]
  · rw [← cancel_epi (F.map (tM.iso (𝟙_ P) x).hom), reassoc_of% (comm (𝟙_ P) x), tM.unit, tN.unit]
    simp only [comp_η, MonoidalLeftAction.comp_actionHomLeft, Functor.map_comp, Category.assoc]
    have e : ∀ {z : N} (k : F.obj x ⟶ z), (φ (U.obj (𝟙_ P)) x).hom ≫
          ι.map (η U) ⊵ₗ F.obj x ≫ η ι ⊵ₗ F.obj x ≫ (λₗ (F.obj x)).hom ≫ k =
        F.map (ι.map (η U) ⊵ₗ x) ≫ F.map (η ι ⊵ₗ x) ≫ F.map (λₗ x).hom ≫ k := fun k => by
      rw [← reassoc_of% (φl (η U) x), reassoc_of% (φu x)]
      simp only [Functor.map_comp, Category.assoc]
    refine (e _).trans ?_
    simp only [← F.map_comp, ← MonoidalRightAction.actionHomRight_comp_assoc,
      Functor.Monoidal.ε_η, MonoidalRightAction.actionHomRight_id, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]

end BraidedDualizability
