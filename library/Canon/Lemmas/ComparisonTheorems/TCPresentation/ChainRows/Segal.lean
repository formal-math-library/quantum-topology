/-
The rows of a bicategory satisfy the Segal condition strictly.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherCat.Suspension
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# The strict Segal condition of the rows of a bicategory

A chain of `p + q` composable 2-cells is a chain of `p` and one of `q` 2-cells that meet.  So the
same holds for diagrams of chains.

## Main results

* `ComparisonTheorems.TCPresentation.exists_diagram_of_parts`, `diagram_ext_of_parts`: diagrams of chains
  glue in exactly one way.
* `ComparisonTheorems.TCPresentation.isPullback_chainNerve`: the strict Segal condition.
-/

open CategoryTheory Limits Simplicial SSet Opposite Published2.DuskinNerve HigherCat
open Published.HigherCategory.ChainCategory (hcomp)

universe w v u v' u'

namespace ComparisonTheorems.TCPresentation

section Functors

variable {C : Type u} [Category.{v} C] {p q : ℕ}

/-- The restriction of chains along a map of ordinals. -/
abbrev along {l m : SimplexCategory} (f : m ⟶ l) :
    (Fin (l.len + 1) ⥤ C) ⥤ (Fin (m.len + 1) ⥤ C) :=
  (Functor.whiskeringLeft _ _ _).obj f.toOrderHom.monotone.functor

/-- The inclusion of the front of an ordinal. -/
abbrev front (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.subinterval (n := p + q) 0 p (by omega)

/-- The inclusion of the back of an ordinal. -/
abbrev back (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.subinterval (n := p + q) p q le_rfl

/-- Two chains that meet glue. -/
theorem existsUnique_chain (F : Fin (p + 1) ⥤ C) (G : Fin (q + 1) ⥤ C)
    (h : (along (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).obj F =
      (along (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).obj G) :
    ∃! H : Fin (p + q + 1) ⥤ C, (along (front p q)).obj H = F ∧ (along (back p q)).obj H = G :=
  (isPullback_glue_iff (nerve C) p q).1
    ((isStrictSegal_iff_forall_isPullback (nerve C)).1 inferInstance p q) F G h

/-- The front and the back of an ordinal meet. -/
theorem const_comp_front (p q : ℕ) : SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p) ≫ front p q =
    SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 ≫ back p q :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext (Nat.add_comm p 0)))

/-- Chains that agree on the front and on the back are equal. -/
theorem chain_ext {H H' : Fin (p + q + 1) ⥤ C} (h : (along (front p q)).obj H =
    (along (front p q)).obj H') (h' : (along (back p q)).obj H = (along (back p q)).obj H') :
    H = H' :=
  (existsUnique_chain ((along (front p q)).obj H') ((along (back p q)).obj H')
    (congrArg (fun f => (along f).obj H') (const_comp_front p q))).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- Every element of an ordinal lies in the front or in the back. -/
theorem exists_front_or_back (k : Fin (p + q + 1)) :
    (∃ i, (front p q).toOrderHom i = k) ∨ ∃ j, (back p q).toOrderHom j = k := by
  by_cases h : (k : ℕ) ≤ p
  · exact .inl ⟨(⟨k, by omega⟩ : Fin (p + 1)), Fin.ext (Nat.add_zero _)⟩
  · exact .inr ⟨(⟨k - p, by omega⟩ : Fin (q + 1)), Fin.ext (Nat.sub_add_cancel (by omega))⟩

variable {H H' : Fin (p + q + 1) ⥤ C}

/-- Transformations of chains that agree on the front and on the back are equal. -/
theorem hom_ext_of_parts {α β : H ⟶ H'} (h₁ : (along (front p q)).map α = (along (front p q)).map β)
    (h₂ : (along (back p q)).map α = (along (back p q)).map β) : α = β := by
  ext k
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_front_or_back k
  · exact congrArg (fun θ => θ.app i) h₁
  · exact congrArg (fun θ => θ.app j) h₂

/-- A transformation of chains is invertible if it is so on the front and on the back. -/
theorem isIso_of_parts (α : H ⟶ H') [IsIso ((along (front p q)).map α)]
    [IsIso ((along (back p q)).map α)] : IsIso α := by
  have (k : Fin (p + q + 1)) : IsIso (α.app k) := by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_front_or_back k
    · exact inferInstanceAs (IsIso (((along (front p q)).map α).app i))
    · exact inferInstanceAs (IsIso (((along (back p q)).map α).app j))
  exact NatIso.isIso_of_isIso_app α

/-- Transformations of the front and of the back that agree where they meet glue. -/
theorem exists_hom_of_parts (α₁ : (along (front p q)).obj H ⟶ (along (front p q)).obj H')
    (α₂ : (along (back p q)).obj H ⟶ (along (back p q)).obj H')
    (h : α₁.app (Fin.last p) ≍ α₂.app 0) : ∃ α : H ⟶ H',
      (along (front p q)).map α = α₁ ∧ (along (back p q)).map α = α₂ := by
  have hf : ∀ i : Fin (p + 1), ((front p q).toOrderHom i : ℕ) = i := fun _ => rfl
  have hb : ∀ j : Fin (q + 1), ((back p q).toOrderHom j : ℕ) = j + p := fun _ => rfl
  have meet : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      (front p q).toOrderHom i = (back p q).toOrderHom j → α₁.app i ≍ α₂.app j := fun i j e => by
    have e' := congrArg Fin.val e
    rw [hf, hb] at e'
    obtain rfl : i = Fin.last p := Fin.ext (by simp only [Fin.val_last]; omega)
    obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_last, Fin.val_zero] at *; omega)
    exact h
  have key : ∀ k, ∃ a : H.obj k ⟶ H'.obj k,
      (∀ i, (front p q).toOrderHom i = k → a ≍ α₁.app i) ∧
        ∀ j, (back p q).toOrderHom j = k → a ≍ α₂.app j := fun k => by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_front_or_back k
    · refine ⟨α₁.app i, fun i' e => ?_, fun j e => meet i j e.symm⟩
      have e' := congrArg Fin.val e
      obtain rfl : i' = i := Fin.ext e'
      rfl
    · refine ⟨α₂.app j, fun i e => (meet i j e).symm, fun j' e => ?_⟩
      obtain rfl : j' = j := Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
      rfl
  choose a ha₁ ha₂ using key
  have e₁ : ∀ i, a ((front p q).toOrderHom i) = α₁.app i := fun i => eq_of_heq (ha₁ _ i rfl)
  have e₂ : ∀ j, a ((back p q).toOrderHom j) = α₂.app j := fun j => eq_of_heq (ha₂ _ j rfl)
  have nat₁ : ∀ {k k'} (f : k ⟶ k') (i i'), (front p q).toOrderHom i = k →
      (front p q).toOrderHom i' = k' → H.map f ≫ a k' = a k ≫ H'.map f := by
    rintro _ _ f i i' rfl rfl
    rw [e₁, e₁]
    exact α₁.naturality (homOfLE (show i ≤ i' from f.le))
  have nat₂ : ∀ {k k'} (f : k ⟶ k') (j j'), (back p q).toOrderHom j = k →
      (back p q).toOrderHom j' = k' → H.map f ≫ a k' = a k ≫ H'.map f := by
    rintro _ _ f j j' rfl rfl
    rw [e₂, e₂]
    exact α₂.naturality (homOfLE (show j ≤ j' from Fin.le_def.2 (Nat.le_of_add_le_add_right f.le)))
  refine ⟨ComposableArrows.homMk a fun i hi => ?_, ?_, ?_⟩
  · by_cases hip : i < p
    · exact nat₁ _ (⟨i, by omega⟩ : Fin (p + 1)) (⟨i + 1, by omega⟩ : Fin (p + 1)) rfl rfl
    · exact nat₂ _ (⟨i - p, by omega⟩ : Fin (q + 1)) (⟨i - p + 1, by omega⟩ : Fin (q + 1))
        (Fin.ext (Nat.sub_add_cancel (by omega))) (Fin.ext (by rw [hb]; dsimp only; omega))
  · ext i
    exact e₁ i
  · ext j
    exact e₂ j

end Functors

section Diagrams

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {K : SSet.{u'}} {p q : ℕ}

/-- The restriction of a cast followed by a left unitor of chains. -/
theorem along_map_leftUnitor {l m : SimplexCategory} (f : m ⟶ l) {x y : Chains B l} {F : x ⟶ y}
    {i : x ⟶ x} (h : i ≫ F = 𝟙 x ≫ F) (h' : (along f).obj (i ≫ F) = (along f).obj (𝟙 x ≫ F)) :
    (along f).map (eqToHom h ≫ (λ_ F).hom) = eqToHom h' ≫ (along f).map (λ_ F).hom := by
  rw [← eqToHom_map]
  exact (along f).map_comp _ _

/-- The restriction of a cast followed by a right unitor of chains. -/
theorem along_map_rightUnitor {l m : SimplexCategory} (f : m ⟶ l) {x y : Chains B l} {F : x ⟶ y}
    {i : y ⟶ y} (h : F ≫ i = F ≫ 𝟙 y) (h' : (along f).obj (F ≫ i) = (along f).obj (F ≫ 𝟙 y)) :
    (along f).map (eqToHom h ≫ (ρ_ F).hom) = eqToHom h' ≫ (along f).map (ρ_ F).hom := by
  rw [← eqToHom_map]
  exact (along f).map_comp _ _

/-- Diagrams of chains that meet glue. -/
theorem exists_diagram_of_parts (X : Diagram K (Chains B ⦋p⦌)) (Y : Diagram K (Chains B ⦋q⦌))
    (h : Chains.reindex (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)) X =
      Chains.reindex (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0) Y) :
    ∃ Z : Diagram K (Chains B ⦋p + q⦌), Chains.reindex (front p q) Z = X ∧
      Chains.reindex (back p q) Z = Y := by
  have hmap : ∀ {V W : Diagram K (Chains B ⦋0⦌)}, V = W → ∀ {x y} (e : Edge x y),
      V.map e ≍ W.map e := by
    rintro V _ rfl x y e
    rfl
  have hcomp₀ : ∀ {V W : Diagram K (Chains B ⦋0⦌)}, V = W → ∀ {x y z} {e : Edge x y} {f : Edge y z}
      {g : Edge x z} (t : Edge.CompStruct e f g), (V.comp t).hom.app 0 ≍ (W.comp t).hom.app 0 := by
    rintro V _ rfl x y z e f g t
    rfl
  have h₀ := congrArg Diagram.obj h
  have h₁ := fun (x y : K _⦋0⦌) (e : Edge x y) => hmap h e
  have h₂ := fun (x y z : K _⦋0⦌) (e : Edge x y) (f : Edge y z) (g : Edge x z)
    (t : Edge.CompStruct e f g) => hcomp₀ h t
  clear h
  obtain ⟨obj, map, comp, map_id, comp_idComp, comp_compId, comp_assoc⟩ := X
  obtain ⟨obj', map', comp', map_id', comp_idComp', comp_compId', comp_assoc'⟩ := Y
  obtain rfl : obj = obj' := h₀
  have key := fun (x y : K _⦋0⦌) (e : Edge x y) =>
    (existsUnique_chain (map e) (map' e) (eq_of_heq (h₁ x y e))).exists
  choose M hM hM' using key
  obtain rfl : @map = fun {x y} e => (along (front p q)).obj (M x y e) :=
    funext fun x => funext fun y => funext fun e => (hM x y e).symm
  obtain rfl : @map' = fun {x y} e => (along (back p q)).obj (M x y e) :=
    funext fun x => funext fun y => funext fun e => (hM' x y e).symm
  clear hM hM' h₁
  let c : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (_ : Edge.CompStruct e f g), (along (front p q)).obj (hcomp (M x y e) (M y z f)) ≅
      (along (front p q)).obj (M x z g) := fun t => comp t
  let c' : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (_ : Edge.CompStruct e f g), (along (back p q)).obj (hcomp (M x y e) (M y z f)) ≅
      (along (back p q)).obj (M x z g) := fun t => comp' t
  have key : ∀ (x y z : K _⦋0⦌) (e : Edge x y) (f : Edge y z) (g : Edge x z)
      (t : Edge.CompStruct e f g), ∃ α : hcomp (M x y e) (M y z f) ≅ M x z g,
        (along (front p q)).map α.hom = (c t).hom ∧
          (along (back p q)).map α.hom = (c' t).hom := fun x y z e f g t => by
    obtain ⟨α, h, h'⟩ := exists_hom_of_parts (c t).hom (c' t).hom (h₂ x y z e f g t)
    have : IsIso ((along (front p q)).map α) := h ▸ (c t).isIso_hom
    have : IsIso ((along (back p q)).map α) := h' ▸ (c' t).isIso_hom
    have := isIso_of_parts α
    exact ⟨asIso α, h, h'⟩
  choose N hN hN' using key
  let Z : Diagram K (Chains B ⦋p + q⦌) :=
    { obj := obj
      map := fun e => M _ _ e
      comp := fun t => N _ _ _ _ _ _ t
      map_id := fun x => (existsUnique_chain _ _ (by rfl)).unique
        ⟨map_id x, map_id' x⟩ ⟨rfl, rfl⟩
      comp_idComp := fun e => hom_ext_of_parts
        ((hN _ _ _ _ _ _ _).trans
          ((comp_idComp e).trans (along_map_leftUnitor (front p q) _ _).symm))
        ((hN' _ _ _ _ _ _ _).trans
          ((comp_idComp' e).trans (along_map_leftUnitor (back p q) _ _).symm))
      comp_compId := fun e => hom_ext_of_parts
        ((hN _ _ _ _ _ _ _).trans
          ((comp_compId e).trans (along_map_rightUnitor (front p q) _ _).symm))
        ((hN' _ _ _ _ _ _ _).trans
          ((comp_compId' e).trans (along_map_rightUnitor (back p q) _ _).symm))
      comp_assoc := fun t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ => NatTrans.ext (funext fun k => by
        obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_front_or_back k
        · have n : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
              (t : Edge.CompStruct e f g), (N _ _ _ _ _ _ t).hom.app ((front p q).toOrderHom i) =
                (c t).hom.app i := fun t => congrArg (fun α => α.app i) (hN _ _ _ _ _ _ t)
          exact (congrArg₂ (fun α β => α ▷ (M _ _ _).obj _ ≫ β) (n t₃) (n t₁)).trans
            ((congrArg (fun α => α.app i) (comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)).trans
              (congrArg₂ (fun α β => _ ≫ (M _ _ _).obj _ ◁ α ≫ β) (n t₀) (n t₂)).symm)
        · have n : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
              (t : Edge.CompStruct e f g), (N _ _ _ _ _ _ t).hom.app ((back p q).toOrderHom i) =
                (c' t).hom.app i := fun t => congrArg (fun α => α.app i) (hN' _ _ _ _ _ _ t)
          exact (congrArg₂ (fun α β => α ▷ (M _ _ _).obj _ ≫ β) (n t₃) (n t₁)).trans
            ((congrArg (fun α => α.app i) (comp_assoc' t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)).trans
              (congrArg₂ (fun α β => _ ≫ (M _ _ _).obj _ ◁ α ≫ β) (n t₀) (n t₂)).symm)) }
  exact ⟨Z, Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl)
      (fun t => heq_of_eq (Iso.ext (hN _ _ _ _ _ _ t))),
    Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl)
      (fun t => heq_of_eq (Iso.ext (hN' _ _ _ _ _ _ t)))⟩

/-- Diagrams of chains that agree on the front and on the back are equal. -/
theorem diagram_ext_of_parts {Z Z' : Diagram K (Chains B ⦋p + q⦌)}
    (h : Chains.reindex (front p q) Z = Chains.reindex (front p q) Z')
    (h' : Chains.reindex (back p q) Z = Chains.reindex (back p q) Z') : Z = Z' := by
  have hmap : ∀ {l : ℕ} {V W : Diagram K (Chains B ⦋l⦌)}, V = W → ∀ {x y} (e : Edge x y),
      V.map e ≍ W.map e := by
    rintro l V _ rfl x y e
    rfl
  have hcomp : ∀ {l : ℕ} {V W : Diagram K (Chains B ⦋l⦌)}, V = W → ∀ {x y z} {e : Edge x y}
      {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g), V.comp t ≍ W.comp t := by
    rintro l V _ rfl x y z e f g t
    rfl
  have h₀ := congrArg Diagram.obj h
  obtain ⟨obj, map, comp, _, _, _, _⟩ := Z
  obtain ⟨obj', map', comp', _, _, _, _⟩ := Z'
  obtain rfl : obj = obj' := h₀
  obtain rfl : @map = @map' := by
    ext x y e
    exact chain_ext (eq_of_heq (hmap h e)) (eq_of_heq (hmap h' e))
  refine Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun t => heq_of_eq (Iso.ext
    (hom_ext_of_parts (congrArg Iso.hom (eq_of_heq (hcomp h t)))
      (congrArg Iso.hom (eq_of_heq (hcomp h' t)))))

end Diagrams

/-- The rows of a bicategory satisfy the Segal condition strictly: a diagram of chains of length `p
+ q` is a diagram of chains of length `p` and one of chains of length `q` that meet. -/
theorem isPullback_chainNerve (B : Type u) [Bicategory.{w, v} B] (p q : ℕ) :
    IsPullback ((chainNerve B).map (front p q).op) ((chainNerve B).map (back p q).op)
      ((chainNerve B).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
      ((chainNerve B).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op) := by
  refine isPullback_of_forall_app ?_ (fun _ _ _ => diagram_ext_of_parts)
    fun _ => exists_diagram_of_parts
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, const_comp_front]

end ComparisonTheorems.TCPresentation
