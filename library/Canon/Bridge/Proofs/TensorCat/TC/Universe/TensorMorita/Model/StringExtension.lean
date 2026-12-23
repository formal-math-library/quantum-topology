import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelStringOps

/-!
# Constant strings and strings extended at the front

A level diagram gives the constant string on itself, and a string of length `n` is extended to
one of length `n + 1` by edges from a new first vertex with coherent comparisons, the new identity
edge being the identity. Strings built so have strict identities wherever they are built.

See more: Lack, *Icons*.
-/

universe w

noncomputable section

open CategoryTheory

namespace Canon

variable {k : Type w} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R R' : Type} [Preorder R] [Preorder R']

namespace LevelHom

/-- Identities restrict to identities. -/
theorem id_pullback (L : LevelData k m P) (φ : ColourMap m' m) (f : Q →o P) :
    (LevelHom.id L).pullback φ f = LevelHom.id (L.pullback φ f) :=
  rfl

/-- The restriction of the identity comparison of an identity. -/
theorem pullbackIdIso_refl (L : LevelData k m P) (φ : ColourMap m' m) (f : Q →o P) :
    HEq (pullbackIdIso φ f (Iso.refl (LevelHom.id L))) (Iso.refl (LevelHom.id (L.pullback φ f))) :=
  congr_arg_heq (fun F : LevelHom (L.pullback φ f) (L.pullback φ f) ↦ Iso.refl F)
    (id_pullback L φ f)

/-- Restriction takes the left unit comparison to the left unit comparison. -/
theorem pullbackCompIso_idCompIso {L L' : LevelData k m P} (F : LevelHom L L')
    (φ : ColourMap m' m) (f : Q →o P) :
    HEq (pullbackCompIso φ f (idCompIso F)) (idCompIso (F.pullback φ f)) :=
  heq_of_eq (Iso.ext (hom_ext_cell fun _ _ _ _ _ ↦ rfl))

/-- Restriction takes the left unit comparison of an identity to that of an identity. -/
theorem pullbackCompIso_idCompIso_id (L : LevelData k m P) (φ : ColourMap m' m) (f : Q →o P) :
    HEq (pullbackCompIso φ f (idCompIso (LevelHom.id L)))
      (idCompIso (LevelHom.id (L.pullback φ f))) :=
  (pullbackCompIso_idCompIso (LevelHom.id L) φ f).trans
    (congr_arg_heq idCompIso (id_pullback L φ f))

end LevelHom

namespace LevelString

/-- The string constant at a level diagram, with identity edges. -/
def const (L : LevelData k m P) : LevelString fun _ : R ↦ L where
  map _ := LevelHom.id L
  idIso _ := Iso.refl _
  compIso _ _ := LevelHom.idCompIso _
  assoc _ _ _ _ _ _ _ _ := rfl
  id_comp _ _ _ _ _ _ := Category.comp_id _
  comp_id _ _ _ _ _ _ := Category.comp_id _

/-- Strings with the same vertices, edges and comparisons are equal. -/
theorem eq_of_heq_components {V : R → LevelData k m P} {x y : LevelString V}
    (h : ∀ β γ (e : β ≤ γ), x.map e = y.map e) (hid : ∀ β, HEq (x.idIso β) (y.idIso β))
    (hcomp : ∀ β γ δ (e : β ≤ γ) (e' : γ ≤ δ), HEq (x.compIso e e') (y.compIso e e')) : x = y := by
  obtain ⟨M, I, K, _, _, _⟩ := x
  obtain ⟨M', I', K', _, _, _⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun e ↦ h β γ e
  obtain rfl : I = I' := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @K = @K' :=
    funext fun β ↦ funext fun γ ↦ funext fun δ ↦ funext fun e ↦ funext fun e' ↦
      eq_of_heq (hcomp β γ δ e e')
  rfl

/-- Strings with equal vertices, edges and comparisons are equal. -/
theorem heq_of_components {V V' : R → LevelData k m P} (eV : ∀ β, V β = V' β) {x : LevelString V}
    {y : LevelString V'} (h : ∀ β γ (e : β ≤ γ), HEq (x.map e) (y.map e))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β))
    (hcomp : ∀ β γ δ (e : β ≤ γ) (e' : γ ≤ δ), HEq (x.compIso e e') (y.compIso e e')) :
    HEq x y := by
  obtain rfl : V = V' := funext eV
  exact heq_of_eq (eq_of_heq_components (fun β γ e ↦ eq_of_heq (h β γ e)) hid hcomp)

section Cons

variable {n : ℕ} {W : Fin (n + 2) → LevelData k m P}
  (x : LevelString fun β : Fin (n + 1) ↦ W β.succ) (G : ∀ β : Fin (n + 1),
      LevelHom (W 0) (W β.succ))

/-- The edges of a string extended at the front. -/
def consMap (β γ : Fin (n + 2)) : β ≤ γ → LevelHom (W β) (W γ) :=
  Fin.cases (motive := fun β ↦ ∀ γ, β ≤ γ → LevelHom (W β) (W γ))
    (fun γ ↦ Fin.cases (motive := fun γ ↦ 0 ≤ γ → LevelHom (W 0) (W γ))
      (fun _ ↦ LevelHom.id (W 0)) (fun γ _ ↦ G γ) γ)
    (fun (β : Fin (n + 1)) (γ : Fin (n + 2)) ↦ Fin.cases (motive := fun γ ↦ β.succ ≤ γ →
        LevelHom (W β.succ) (W γ))
      (fun h ↦ absurd h (Fin.succ_pos β).not_ge)
      (fun _ h ↦ x.map (Fin.succ_le_succ_iff.1 h)) γ)
    β γ

variable (e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ)

/-- The comparisons of composites of a string extended at the front. -/
def consCompIso (β γ δ : Fin (n + 2)) : ∀ (h : β ≤ γ) (h' : γ ≤ δ),
    (consMap x G β γ h).comp (consMap x G γ δ h') ≅ consMap x G β δ (h.trans h') :=
  Fin.cases (motive := fun β ↦ ∀ (γ δ : Fin (n + 2)) (h : β ≤ γ) (h' : γ ≤ δ),
      (consMap x G β γ h).comp (consMap x G γ δ h') ≅ consMap x G β δ (h.trans h'))
    (fun γ ↦ Fin.cases (motive := fun γ ↦ ∀ (δ : Fin (n + 2)) (h : 0 ≤ γ) (h' : γ ≤ δ),
        (consMap x G 0 γ h).comp (consMap x G γ δ h') ≅ consMap x G 0 δ (h.trans h'))
      (fun δ _ h' ↦ LevelHom.idCompIso (consMap x G 0 δ h'))
      (fun (γ : Fin (n + 1)) (δ : Fin (n + 2)) ↦ Fin.cases (motive := fun δ ↦
          ∀ (h : 0 ≤ γ.succ) (h' : γ.succ ≤ δ),
          (consMap x G 0 γ.succ h).comp (consMap x G γ.succ δ h') ≅
            consMap x G 0 δ (h.trans h'))
        (fun _ h' ↦ absurd h' (Fin.succ_pos γ).not_ge)
        (fun _ _ h' ↦ e (Fin.succ_le_succ_iff.1 h')) δ) γ)
    (fun (β : Fin (n + 1)) (γ : Fin (n + 2)) ↦ Fin.cases (motive := fun γ ↦
        ∀ (δ : Fin (n + 2)) (h : β.succ ≤ γ) (h' : γ ≤ δ),
        (consMap x G β.succ γ h).comp (consMap x G γ δ h') ≅
          consMap x G β.succ δ (h.trans h'))
      (fun _ h ↦ absurd h (Fin.succ_pos β).not_ge)
      (fun (γ : Fin (n + 1)) (δ : Fin (n + 2)) ↦ Fin.cases (motive := fun δ ↦
          ∀ (h : β.succ ≤ γ.succ) (h' : γ.succ ≤ δ),
          (consMap x G β.succ γ.succ h).comp (consMap x G γ.succ δ h') ≅
            consMap x G β.succ δ (h.trans h'))
        (fun _ h' ↦ absurd h' (Fin.succ_pos γ).not_ge)
        (fun _ h h' ↦ x.compIso (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')) δ) γ)
    β γ δ

/-- The coherence asked of the edges from a new first vertex. -/
structure IsExtension : Prop where
  /-- The comparisons are unital. -/
  comp_id : ∀ (β : Fin (n + 1)) (S : Fin m → Bool) {i j : P} (h : i ≤ j)
    (X : ((W 0).collage S).Cell i j h),
    LevelHom.Icon.cellApp (x.idIso β).hom S h ((((G β).hom S).app i j h).obj X) ≫
        LevelHom.Icon.cellApp (e (le_refl β)).hom S h X =
      𝟙 ((((G β).hom S).app i j h).obj X)
  /-- The comparisons are associative. -/
  assoc : ∀ {β γ δ : Fin (n + 1)} (h : β ≤ γ) (h' : γ ≤ δ) (S : Fin m → Bool) {i j : P}
    (hij : i ≤ j) (X : ((W 0).collage S).Cell i j hij),
    (((x.map h').hom S).app i j hij).map (LevelHom.Icon.cellApp (e h).hom S hij X) ≫
        LevelHom.Icon.cellApp (e h').hom S hij X =
      LevelHom.Icon.cellApp (x.compIso h h').hom S hij ((((G β).hom S).app i j hij).obj X) ≫
        LevelHom.Icon.cellApp (e (h.trans h')).hom S hij X

variable {x G}

/-- A string extended by edges from a new first vertex. -/
def cons (he : IsExtension x G e) : LevelString W where
  map {β γ} h := consMap x G β γ h
  idIso := Fin.cases (motive := fun β ↦ LevelHom.id (W β) ≅ consMap x G β β (le_refl β))
    (Iso.refl _) (fun β ↦ x.idIso β)
  compIso {β γ δ} h h' := consCompIso x G e β γ δ h h'
  assoc {β γ δ ε} h h' h'' S i j hij X := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        dsimp [consCompIso, consMap, LevelHom.idCompIso, LevelHom.id, CollageHom.id]
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          induction ε using Fin.cases with
          | zero => exact absurd h'' (Fin.succ_pos δ).not_ge
          | succ ε =>
            exact he.assoc (Fin.succ_le_succ_iff.1 h') (Fin.succ_le_succ_iff.1 h'') S hij X
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          induction ε using Fin.cases with
          | zero => exact absurd h'' (Fin.succ_pos δ).not_ge
          | succ ε =>
            exact x.assoc (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')
              (Fin.succ_le_succ_iff.1 h'') S hij X
  id_comp {β γ} h S i j hij X := by
    induction β using Fin.cases with
    | zero =>
      refine (congrArg (_ ≫ ·) ?_).trans
        ((Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _))
      rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact x.id_comp (Fin.succ_le_succ_iff.1 h) S hij X
  comp_id {β γ} h S i j hij X := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact Category.comp_id _
      | succ γ => exact he.comp_id γ S hij X
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact x.comp_id (Fin.succ_le_succ_iff.1 h) S hij X

/-- Forgetting the first vertex of an extended string. -/
theorem reindex_succ_cons (he : IsExtension x G e) :
    reindex (Fin.succOrderEmb (n + 1)).toOrderHom (cons e he) = x :=
  eq_of_heq_components (fun _ _ _ ↦ rfl) (fun _ ↦ HEq.rfl) fun _ _ _ _ _ ↦ HEq.rfl

/-- Extended strings with equal vertices, tails, edges and comparisons are equal. -/
theorem cons_heq {W' : Fin (n + 2) → LevelData k m P} (eW : ∀ β, W β = W' β)
    {x' : LevelString fun β : Fin (n + 1) ↦ W' β.succ} (hx : HEq x x')
    {G' : ∀ β : Fin (n + 1), LevelHom (W' 0) (W' β.succ)} (hG : ∀ β, HEq (G β) (G' β))
    {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he : IsExtension x G e} {he' : IsExtension x' G' e'}
    (w : ∀ β γ (h : β ≤ γ), HEq (e h) (e' h)) : HEq (cons e he) (cons e' he') := by
  obtain rfl : W = W' := funext eW
  obtain rfl := eq_of_heq hx
  obtain rfl : G = G' := funext fun β ↦ eq_of_heq (hG β)
  obtain rfl : @e = @e' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ eq_of_heq (w β γ h)
  rfl

/-- A map of indices that keeps the first one and is given on the others. -/
def succMap {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1)) : Fin (n' + 2) →o Fin (n + 2) where
  toFun := Fin.cases 0 fun β ↦ (g β).succ
  monotone' := Fin.cases (fun _ _ ↦ Fin.zero_le _) fun β ↦
    Fin.cases (fun h ↦ absurd h (Fin.succ_pos β).not_ge)
      fun _ h ↦ Fin.succ_le_succ_iff.2 (g.monotone (Fin.succ_le_succ_iff.1 h))

/-- A face of an extended string that keeps the first vertex is an extended string. -/
theorem reindex_succMap_cons {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1)) (he : IsExtension x G e) :
    reindex (succMap g) (cons e he) =
      cons (W := fun β ↦ W (succMap g β)) (x := reindex g x) (G := fun β ↦ G (g β))
        (fun {_ _} h ↦ e (g.monotone h))
        ⟨fun β ↦ he.comp_id (g β), fun h h' ↦ he.assoc (g.monotone h) (g.monotone h')⟩ := by
  refine eq_of_heq_components (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_
  · induction β using Fin.cases with
    | zero => induction γ using Fin.cases <;> rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => rfl
  · induction β using Fin.cases <;> rfl
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => induction δ using Fin.cases <;> rfl
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => rfl

/-- Extended strings restrict to extended strings. -/
theorem cons_pullback (he : IsExtension x G e) (φ : ColourMap m' m) (f : Q →o P) :
    (cons e he).pullback φ f OrderHom.id =
      cons (W := fun β ↦ (W β).pullback φ f) (x := x.pullback φ f OrderHom.id)
        (G := fun β ↦ (G β).pullback φ f)
        (fun {_ _} h ↦ LevelHom.pullbackCompIso φ f (e h))
        ⟨fun β S _ _ h ↦ he.comp_id β (φ.toFun S) (f.monotone h),
          fun h h' S _ _ hij ↦ he.assoc h h' (φ.toFun S) (f.monotone hij)⟩ := by
  refine eq_of_heq_components (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact LevelHom.id_pullback (W 0) φ f
      | succ γ => exact Eq.refl ((G γ).pullback φ f)
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact Eq.refl ((x.map (Fin.succ_le_succ_iff.1 h)).pullback φ f)
  · induction β using Fin.cases with
    | zero => exact LevelHom.pullbackIdIso_refl (W 0) φ f
    | succ β => exact HEq.refl (LevelHom.pullbackIdIso φ f (x.idIso β))
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        induction δ using Fin.cases with
        | zero => exact LevelHom.pullbackCompIso_idCompIso_id (W 0) φ f
        | succ δ => exact LevelHom.pullbackCompIso_idCompIso (G δ) φ f
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          exact HEq.refl (LevelHom.pullbackCompIso φ f (e (Fin.succ_le_succ_iff.1 h')))
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          exact HEq.refl (LevelHom.pullbackCompIso φ f
            (x.compIso (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')))

variable {e} {y : LevelString fun β : Fin (n + 1) ↦ W β.succ}
  {G' : ∀ β : Fin (n + 1), LevelHom (W 0) (W β.succ)}
  {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (y.map h) ≅ G' γ}

/-- Morphisms of extended strings from compatible icons on the new edges. -/
def consHom {he : IsExtension x G e} {he' : IsExtension y G' e'} (η : x ⟶ y)
    (θ : ∀ β, G β ⟶ G' β)
    (w : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ),
      (e h).hom ≫ θ γ = LevelHom.hcomp (θ β) (η.app h) ≫ (e' h).hom) :
    cons e he ⟶ cons e' he' where
  app {β γ} := Fin.cases
    (motive := fun β ↦ ∀ γ (h : β ≤ γ), consMap x G β γ h ⟶ consMap y G' β γ h)
    (fun γ ↦ Fin.cases (motive := fun γ ↦ ∀ h : 0 ≤ γ, consMap x G 0 γ h ⟶ consMap y G' 0 γ h)
      (fun _ ↦ 𝟙 _) (fun γ _ ↦ θ γ) γ)
    (fun (β : Fin (n + 1)) (γ : Fin (n + 2)) ↦ Fin.cases (motive := fun γ ↦ ∀ h : β.succ ≤ γ,
        consMap x G β.succ γ h ⟶ consMap y G' β.succ γ h)
      (fun h ↦ absurd h (Fin.succ_pos β).not_ge)
      (fun _ h ↦ η.app (Fin.succ_le_succ_iff.1 h)) γ)
    β γ
  idIso_comm β := by
    induction β using Fin.cases with
    | zero => exact Category.comp_id _
    | succ β => exact η.idIso_comm β
  compIso_comm {β γ δ} h h' := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        refine LevelHom.hom_ext_cell fun S i j hij X ↦ ?_
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)
        exact (Category.comp_id _).symm
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact w (Fin.succ_le_succ_iff.1 h')
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact η.compIso_comm (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')

end Cons

/-- A constant string is a constant string extended by identities. -/
theorem const_eq_cons {n : ℕ} (L : LevelData k m P) :
    const (R := Fin (n + 2)) L =
      cons (W := fun _ ↦ L) (x := const L) (G := fun _ ↦ LevelHom.id L)
        (fun {_ _} _ ↦ LevelHom.idCompIso (LevelHom.id L))
        ⟨fun _ _ _ _ _ _ ↦ Category.comp_id _, fun _ _ _ _ _ _ _ ↦ rfl⟩ := by
  refine eq_of_heq_components (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_
  · induction β using Fin.cases with
    | zero => induction γ using Fin.cases <;> rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => rfl
  · induction β using Fin.cases <;> rfl
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => induction δ using Fin.cases <;> rfl
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => rfl

end LevelString

end Canon

end
