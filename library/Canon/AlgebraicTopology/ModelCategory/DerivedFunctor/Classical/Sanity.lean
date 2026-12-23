import Canon.AlgebraicTopology.ModelCategory.DerivedFunctor.Classical
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Data.ZMod.Basic

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor

namespace CategoryTheory.Functor.DerivedNatTransSanity

section agreement

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]

/-- Between left derived functors `(LF, μ)` and `(LF', μ')`, Mathlib's induced transformation
`leftDerivedNatTrans` is a derived natural transformation of `α`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem isLeftDerivedNatTrans_leftDerivedNatTrans {LF LF' : D ⥤ H} {F F' : C ⥤ H}
    (μ : L ⋙ LF ⟶ F) (μ' : L ⋙ LF' ⟶ F') [LF.IsLeftDerivedFunctor μ W]
    [LF'.IsLeftDerivedFunctor μ' W] (α : F ⟶ F') :
    IsLeftDerivedNatTrans μ μ' α (leftDerivedNatTrans LF LF' μ μ' W α) where
  comm := leftDerivedNatTrans_fac LF LF' μ μ' W α
  terminal K K' ξ ξ' β h σ σ' hσ hσ' := by
    refine leftDerived_ext LF' μ' W _ _ _ ?_
    calc whiskerLeft L (σ ≫ leftDerivedNatTrans LF LF' μ μ' W α) ≫ μ'
        = whiskerLeft L σ ≫ whiskerLeft L (leftDerivedNatTrans LF LF' μ μ' W α) ≫ μ' := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = ξ ≫ α := by rw [leftDerivedNatTrans_fac, ← Category.assoc, hσ]
      _ = whiskerLeft L β ≫ ξ' := h
      _ = whiskerLeft L (β ≫ σ') ≫ μ' := by rw [whiskerLeft_comp, Category.assoc, hσ']

/-- Between right derived functors `(RF, ν)` and `(RF', ν')`, Mathlib's induced transformation
`rightDerivedNatTrans` is a derived natural transformation of `α`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem isRightDerivedNatTrans_rightDerivedNatTrans {RF RF' : D ⥤ H} {F F' : C ⥤ H}
    (ν : F ⟶ L ⋙ RF) (ν' : F' ⟶ L ⋙ RF') [RF.IsRightDerivedFunctor ν W]
    [RF'.IsRightDerivedFunctor ν' W] (α : F ⟶ F') :
    IsRightDerivedNatTrans ν ν' α (rightDerivedNatTrans RF RF' ν ν' W α) where
  comm := rightDerivedNatTrans_fac RF RF' ν ν' W α
  initial P P' ζ ζ' β h ρ ρ' hρ hρ' := by
    refine rightDerived_ext RF ν W _ _ _ ?_
    calc ν ≫ whiskerLeft L (ρ ≫ β) = ζ ≫ whiskerLeft L β := by
          rw [whiskerLeft_comp, ← Category.assoc, hρ]
      _ = α ≫ ζ' := h
      _ = (α ≫ ν') ≫ whiskerLeft L ρ' := by rw [Category.assoc, hρ']
      _ = ν ≫ whiskerLeft L (rightDerivedNatTrans RF RF' ν ν' W α ≫ ρ') := by
          rw [← rightDerivedNatTrans_fac RF RF' ν ν' W α, whiskerLeft_comp, Category.assoc]

end agreement

section examples

/-- The one-object category over which the examples live. -/
abbrev Pt := Discrete PUnit.{1}

/-- The constant functor `Pt ⥤ Type` with value `X`. -/
abbrev cst (X : Type) : Pt ⥤ Type := (Functor.const Pt).obj X

/-- The natural transformation between constant functors induced by `f`. -/
abbrev cstMap {X Y : Type} (f : X → Y) : cst X ⟶ cst Y :=
  (Functor.const Pt).map (TypeCat.ofHom f)

/-- Terminality is not implied by the square. Take `LF = LF' = Bool`, `F = F' = PUnit` and
`α`, `Lα` the identities. The square commutes, but the two constant maps `PUnit → Bool` are
distinct comparison maps of the same square, so it is not terminal.
Catalogue: ht-def-derived-natural-transformation. -/
theorem not_isLeftDerivedNatTrans_of_not_terminal :
    ¬ IsLeftDerivedNatTrans (L := 𝟭 Pt) (cstMap fun (_ : Bool) => PUnit.unit)
      (cstMap fun (_ : Bool) => PUnit.unit) (𝟙 (cst PUnit)) (𝟙 (cst Bool)) := by
  intro h
  have := h.terminal (cst PUnit) (cst PUnit) (𝟙 _) (𝟙 _) (𝟙 _) rfl
    (cstMap fun _ => true) (cstMap fun _ => false) rfl rfl
  have := ConcreteCategory.congr_hom (NatTrans.congr_app this ⟨⟨⟩⟩) PUnit.unit
  simp at this

/-- The square is not implied by terminality. Take `LF = LF' = PUnit`, `F = F' = Bool`,
`μ = true`, `μ' = false`, and `α`, `Lα` the identities. No comparison square has a nonempty
`K`, so terminality holds vacuously, but `μ' ∘ Lα ≠ α ∘ μ`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem not_isLeftDerivedNatTrans_of_not_comm :
    ¬ IsLeftDerivedNatTrans (L := 𝟭 Pt) (cstMap fun (_ : PUnit) => true)
      (cstMap fun (_ : PUnit) => false) (𝟙 (cst Bool)) (𝟙 (cst PUnit)) := by
  intro h
  have := ConcreteCategory.congr_hom (NatTrans.congr_app h.comm ⟨⟨⟩⟩) PUnit.unit
  simp at this

/-- Initiality is not implied by the square. Take `F = F' = Empty`, `RF = RF' = Bool` and
`α`, `Rα` the identities. The square commutes, but `id` and `not` are distinct comparison maps
`Bool → Bool` of the same square, so it is not initial.
Catalogue: ht-def-derived-natural-transformation. -/
theorem not_isRightDerivedNatTrans_of_not_initial :
    ¬ IsRightDerivedNatTrans (L := 𝟭 Pt) (cstMap fun (e : Empty) => (e.elim : Bool))
      (cstMap fun (e : Empty) => (e.elim : Bool)) (𝟙 (cst Empty)) (𝟙 (cst Bool)) := by
  intro h
  have := h.initial (cst Bool) (cst Bool) (cstMap fun e => e.elim) (cstMap fun e => e.elim)
    (𝟙 _) (by ext _ e; cases e) (𝟙 _) (cstMap not)
    (by ext _ e; cases e) (by ext _ e; cases e)
  have := ConcreteCategory.congr_hom (NatTrans.congr_app this ⟨⟨⟩⟩) true
  simp at this

/-- The square is not implied by initiality. Take `F = F' = Bool`, `α = 𝟙`, `RF = PUnit` with
`ν` the collapse, `RF' = Bool` with `ν' = id`, and `Rα = true`. A comparison map out of `RF`
exists only for constant `ζ`, and for those the initiality equation holds. So the square is
initial, but `Rα ∘ ν = true ≠ id = ν' ∘ α`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem not_isRightDerivedNatTrans_of_not_comm :
    ¬ IsRightDerivedNatTrans (L := 𝟭 Pt) (cstMap fun (_ : Bool) => PUnit.unit)
      (cstMap fun (b : Bool) => b) (𝟙 (cst Bool)) (cstMap fun (_ : PUnit) => true) := by
  intro h
  have := ConcreteCategory.congr_hom (NatTrans.congr_app h.comm ⟨⟨⟩⟩) false
  simp at this

end examples

section mathlibAgreement

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]

/-- Mathlib's `IsLeftDerivedFunctor` is May–Ponto's Definition 16.1.1: `(LF, μ)` is a left
derived functor of `F` iff for every `K : HoM ⥤ H` and `ξ : γ ⋙ K ⟶ F` there is a unique
`σ : K ⟶ LF` with `μ ∘ σγ = ξ`.
Catalogue: ht-def-left-derived-functor-2. -/
theorem isLeftDerivedFunctor_iff_existsUnique {LF : D ⥤ H} {F : C ⥤ H} (μ : L ⋙ LF ⟶ F) :
    LF.IsLeftDerivedFunctor μ W ↔
      ∀ (K : D ⥤ H) (ξ : L ⋙ K ⟶ F), ∃! σ : K ⟶ LF, whiskerLeft L σ ≫ μ = ξ := by
  constructor
  · intro _ K ξ
    exact ⟨leftDerivedLift LF μ W K ξ, leftDerived_fac LF μ W K ξ, fun σ hσ =>
      leftDerived_ext LF μ W K _ _ (hσ.trans (leftDerived_fac LF μ W K ξ).symm)⟩
  · intro h
    rw [isLeftDerivedFunctor_iff_isRightKanExtension]
    exact ⟨⟨Limits.IsTerminal.ofUniqueHom
      (fun Y => CostructuredArrow.homMk (h Y.left Y.hom).choose (h Y.left Y.hom).choose_spec.1)
      (fun Y m => CostructuredArrow.hom_ext _ _
        ((h Y.left Y.hom).unique (CostructuredArrow.w m) (h Y.left Y.hom).choose_spec.1))⟩⟩

/-- Mathlib's `IsRightDerivedFunctor` is May–Ponto's Definition 16.1.2: `(RF, ν)` is a right
derived functor of `F` iff for every `P : HoM ⥤ H` and `ζ : F ⟶ γ ⋙ P` there is a unique
`ρ : RF ⟶ P` with `ργ ∘ ν = ζ`.
Catalogue: ht-def-right-derived-functor. -/
theorem isRightDerivedFunctor_iff_existsUnique {RF : D ⥤ H} {F : C ⥤ H} (ν : F ⟶ L ⋙ RF) :
    RF.IsRightDerivedFunctor ν W ↔
      ∀ (P : D ⥤ H) (ζ : F ⟶ L ⋙ P), ∃! ρ : RF ⟶ P, ν ≫ whiskerLeft L ρ = ζ := by
  constructor
  · intro _ P ζ
    exact ⟨rightDerivedDesc RF ν W P ζ, rightDerived_fac RF ν W P ζ, fun ρ hρ =>
      rightDerived_ext RF ν W P _ _ (hρ.trans (rightDerived_fac RF ν W P ζ).symm)⟩
  · intro h
    rw [isRightDerivedFunctor_iff_isLeftKanExtension]
    exact ⟨⟨Limits.IsInitial.ofUniqueHom
      (fun Y => StructuredArrow.homMk (h Y.right Y.hom).choose (h Y.right Y.hom).choose_spec.1)
      (fun Y m => StructuredArrow.hom_ext _ _
        ((h Y.right Y.hom).unique (StructuredArrow.w m) (h Y.right Y.hom).choose_spec.1))⟩⟩

end mathlibAgreement

namespace PrepWitness

open Limits

section deformation

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  (F : C ⥤ H) (Q : C ⥤ C) (q : Q ⟶ 𝟭 C) (hq : ∀ c, W (q.app c))
  (hQ : W.IsInvertedBy (Q ⋙ F))

/-- The left derived functor `LF = F ∘ Q` out of `HoM`, induced by the replacement `Q`. -/
noncomputable abbrev leftDef : D ⥤ H := Localization.lift (Q ⋙ F) hQ L

/-- The counit `μ : (F ∘ Q) ∘ γ ⟶ F`, given at `c` by `F q_c`. -/
noncomputable abbrev leftDefCounit : L ⋙ leftDef L W F Q hQ ⟶ F :=
  (Localization.fac (Q ⋙ F) hQ L).hom ≫ whiskerRight q F ≫ F.leftUnitor.hom

include hq in
/-- For a replacement `q : Q ⟶ 𝟭` by weak equivalences with `F ∘ Q` inverting `W` and
`F (Q q_c) = F (q_{Qc})`, `(F ∘ Q, F q)` is a left derived functor of `F`. -/
lemma leftDef_isLeftDerived
    (hqq : ∀ c, F.map (Q.map (q.app c)) = F.map (q.app (Q.obj c))) :
    (leftDef L W F Q hQ).IsLeftDerivedFunctor (leftDefCounit L W F Q q hQ) W := by
  have hL : ∀ c, IsIso (L.map (q.app c)) := fun c => Localization.inverts L W _ (hq c)
  set e := Localization.fac (Q ⋙ F) hQ L
  let τ : ∀ (G : D ⥤ H) (_ : L ⋙ G ⟶ F), L ⋙ G ⟶ L ⋙ leftDef L W F Q hQ := fun G ξ =>
    { app := fun c => G.map (CategoryTheory.inv (L.map (q.app c))) ≫ ξ.app (Q.obj c) ≫ e.inv.app c
      naturality := fun c c' f => by
        have h1 := e.inv.naturality f
        have h2 := ξ.naturality (Q.map f)
        have h3 : L.map f ≫ CategoryTheory.inv (L.map (q.app c')) =
            CategoryTheory.inv (L.map (q.app c)) ≫ L.map (Q.map f) := by
          rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, ← L.map_comp,
            ← L.map_comp, q.naturality f]
          rfl
        dsimp at h1 h2 ⊢
        simp only [Category.assoc]
        rw [← h1, ← reassoc_of% h2, ← G.map_comp_assoc, ← G.map_comp_assoc, h3] }
  obtain ⟨σ, hσ⟩ : ∃ σ : ∀ (G : D ⥤ H) (_ : L ⋙ G ⟶ F), G ⟶ leftDef L W F Q hQ,
      ∀ G ξ c, (σ G ξ).app (L.obj c) =
        G.map (CategoryTheory.inv (L.map (q.app c))) ≫ ξ.app (Q.obj c) ≫ e.inv.app c :=
    ⟨fun G ξ => (Localization.whiskeringLeftFunctor' L W H).preimage (τ G ξ), fun G ξ c =>
      congr_app ((Localization.whiskeringLeftFunctor' L W H).map_preimage (τ G ξ)) c⟩
  clear_value τ
  constructor
  constructor
  refine ⟨IsTerminal.ofUniqueHom (fun Y => CostructuredArrow.homMk
    (σ Y.left Y.hom) ?_) ?_⟩
  · ext c
    have h := Y.hom.naturality (q.app c)
    dsimp at h
    change (σ Y.left Y.hom).app (L.obj c) ≫ (e.hom.app c ≫ F.map (q.app c) ≫ 𝟙 _) = _
    rw [hσ, Category.comp_id, Category.assoc, Category.assoc, e.inv_hom_id_app_assoc, ← h,
      Functor.map_inv, IsIso.inv_hom_id_assoc]
  · intro Y m
    suffices h : ∀ σ' : Y.left ⟶ leftDef L W F Q hQ,
        (∀ c, σ'.app (L.obj c) ≫ (e.hom.app c ≫ F.map (q.app c) ≫ 𝟙 _) = Y.hom.app c) →
          σ' = σ Y.left Y.hom from
      CostructuredArrow.hom_ext _ _ (h m.left fun c => congr_app (CostructuredArrow.w m) c)
    intro σ' w'
    refine Localization.natTrans_ext L W fun c => ?_
    rw [hσ, Functor.map_inv, IsIso.eq_inv_comp]
    refine (σ'.naturality (L.map (q.app c))).trans ?_
    rw [← w' (Q.obj c)]
    simp only [Category.assoc, Category.id_comp]
    congr 1
    have h2 := e.hom.naturality (q.app c)
    dsimp at h2
    rw [← hqq, ← reassoc_of% h2, e.hom_inv_id_app]
    exact (Category.comp_id _).symm

end deformation

section rightDeformation

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  (F : C ⥤ H) (R : C ⥤ C) (r : 𝟭 C ⟶ R) (hr : ∀ c, W (r.app c))
  (hR : W.IsInvertedBy (R ⋙ F))

/-- The right derived functor `RF = F ∘ R` out of `HoM`, induced by the replacement `R`. -/
noncomputable abbrev rightDef : D ⥤ H := Localization.lift (R ⋙ F) hR L

/-- The unit `ν : F ⟶ (F ∘ R) ∘ γ`, given at `c` by `F r_c`. -/
noncomputable abbrev rightDefUnit : F ⟶ L ⋙ rightDef L W F R hR :=
  F.leftUnitor.inv ≫ whiskerRight r F ≫ (Localization.fac (R ⋙ F) hR L).inv

include hr in
/-- For a replacement `r : 𝟭 ⟶ R` by weak equivalences with `F ∘ R` inverting `W` and
`F (R r_c) = F (r_{Rc})`, `(F ∘ R, F r)` is a right derived functor of `F`. -/
lemma rightDef_isRightDerived
    (hrr : ∀ c, F.map (R.map (r.app c)) = F.map (r.app (R.obj c))) :
    (rightDef L W F R hR).IsRightDerivedFunctor (rightDefUnit L W F R r hR) W := by
  have hL : ∀ c, IsIso (L.map (r.app c)) := fun c => Localization.inverts L W _ (hr c)
  set e := Localization.fac (R ⋙ F) hR L
  let τ : ∀ (G : D ⥤ H) (_ : F ⟶ L ⋙ G), L ⋙ rightDef L W F R hR ⟶ L ⋙ G := fun G ζ =>
    { app := fun c => e.hom.app c ≫ ζ.app (R.obj c) ≫ G.map (CategoryTheory.inv (L.map (r.app c)))
      naturality := fun c c' f => by
        have h1 := e.hom.naturality f
        have h2 := ζ.naturality (R.map f)
        have h3 : CategoryTheory.inv (L.map (r.app c)) ≫ L.map f =
            L.map (R.map f) ≫ CategoryTheory.inv (L.map (r.app c')) := by
          rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, ← L.map_comp,
            ← L.map_comp, ← r.naturality f]
          rfl
        dsimp at h1 h2 ⊢
        rw [reassoc_of% h1, reassoc_of% h2, ← G.map_comp, Category.assoc, Category.assoc,
          ← G.map_comp, h3] }
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ∀ (G : D ⥤ H) (_ : F ⟶ L ⋙ G), rightDef L W F R hR ⟶ G,
      ∀ G ζ c, (ρ G ζ).app (L.obj c) =
        e.hom.app c ≫ ζ.app (R.obj c) ≫ G.map (CategoryTheory.inv (L.map (r.app c))) :=
    ⟨fun G ζ => (Localization.whiskeringLeftFunctor' L W H).preimage (τ G ζ), fun G ζ c =>
      congr_app ((Localization.whiskeringLeftFunctor' L W H).map_preimage (τ G ζ)) c⟩
  clear_value τ
  constructor
  constructor
  refine ⟨IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk (ρ Y.right Y.hom) ?_) ?_⟩
  · ext c
    have h := Y.hom.naturality (r.app c)
    dsimp at h
    change (𝟙 _ ≫ F.map (r.app c) ≫ e.inv.app c) ≫ (ρ Y.right Y.hom).app (L.obj c) = _
    rw [hρ, Category.id_comp, Category.assoc, e.inv_hom_id_app_assoc, reassoc_of% h,
      Functor.map_inv, IsIso.hom_inv_id, Category.comp_id]
  · intro Y m
    suffices h : ∀ ρ' : rightDef L W F R hR ⟶ Y.right,
        (∀ c, (𝟙 _ ≫ F.map (r.app c) ≫ e.inv.app c) ≫ ρ'.app (L.obj c) = Y.hom.app c) →
          ρ' = ρ Y.right Y.hom from
      StructuredArrow.hom_ext _ _ (h m.right fun c => congr_app (StructuredArrow.w m) c)
    intro ρ' w'
    refine Localization.natTrans_ext L W fun c => ?_
    rw [hρ, Functor.map_inv, ← Category.assoc, IsIso.eq_comp_inv]
    refine (ρ'.naturality (L.map (r.app c))).symm.trans ?_
    rw [← w' (R.obj c)]
    simp only [Category.assoc, Category.id_comp]
    have h2 := e.hom.naturality (r.app c)
    dsimp at h2
    rw [← Category.assoc (e.hom.app c), ← hrr, ← h2, Category.assoc, e.hom_inv_id_app_assoc]

end rightDeformation

section model

/-- Weak equivalences for the cofibrant replacement: identities and `1 ⟶ 2`. -/
def wL : MorphismProperty (Fin 3) := fun i j _ => i = j ∨ (i = 1 ∧ j = 2)

/-- Cofibrant replacement `Q = min (·) 1`. -/
def cofRep : Fin 3 ⥤ Fin 3 :=
  Monotone.functor (f := fun i => min i 1) fun _ _ h => min_le_min_right 1 h

/-- `q : Q ⟶ 𝟭`. -/
def cofRepπ : cofRep ⟶ 𝟭 (Fin 3) where
  app i := homOfLE (min_le_left i 1)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The functor `ℕ → ℤ → ZMod 4` (both maps the canonical casts). -/
def F₀ : ComposableArrows (Type) 2 :=
  ComposableArrows.mk₂ (TypeCat.ofHom fun n : ℕ => (n : ℤ))
    (TypeCat.ofHom fun z : ℤ => (z : ZMod 4))

/-- Doubling. -/
def dbl : F₀ ⟶ F₀ :=
  ComposableArrows.homMk₂ (TypeCat.ofHom fun n : ℕ => 2 * n) (TypeCat.ofHom fun z : ℤ => 2 * z)
    (TypeCat.ofHom fun x : ZMod 4 => 2 * x)
    (by ext (n : ℕ); change 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ); push_cast; rfl)
    (by ext (z : ℤ); change 2 * (z : ZMod 4) = ((2 * z : ℤ) : ZMod 4); push_cast; rfl)

lemma cofRep_mem (i : Fin 3) : wL (cofRepπ.app i) := by
  fin_cases i <;> (change _ ∨ _; decide)

lemma cofRep_inverts : wL.IsInvertedBy (cofRep ⋙ F₀) := by
  intro i j f hf
  have h : cofRep.obj j ≤ cofRep.obj i := by
    rcases hf with rfl | ⟨rfl, rfl⟩
    · exact le_rfl
    · decide
  have : IsIso (cofRep.map f) := ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsIso (F₀.map (cofRep.map f)))

/-- Weak equivalences for the fibrant replacement: identities and `0 ⟶ 1`. -/
def wR : MorphismProperty (Fin 3) := fun i j _ => i = j ∨ (i = 0 ∧ j = 1)

/-- Fibrant replacement `R = max (·) 1`. -/
def fibRep : Fin 3 ⥤ Fin 3 :=
  Monotone.functor (f := fun i => max i 1) fun _ _ h => max_le_max_right 1 h

/-- `r : 𝟭 ⟶ R`. -/
def fibRepι : 𝟭 (Fin 3) ⟶ fibRep where
  app i := homOfLE (le_max_left i 1)
  naturality _ _ _ := Subsingleton.elim _ _

lemma fibRep_mem (i : Fin 3) : wR (fibRepι.app i) := by
  fin_cases i <;> (change _ ∨ _; decide)

lemma fibRep_inverts : wR.IsInvertedBy (fibRep ⋙ F₀) := by
  intro i j f hf
  have h : fibRep.obj j ≤ fibRep.obj i := by
    rcases hf with rfl | ⟨rfl, rfl⟩
    · exact le_rfl
    · decide
  have : IsIso (fibRep.map f) := ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsIso (F₀.map (fibRep.map f)))

/-- The counit `μ` is not an isomorphism: at `2` it is `F₀ (1 ⟶ 2) : ℤ → ZMod 4`. -/
lemma not_isIso_leftDefCounit_two :
    ¬ IsIso ((leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts).app 2) := by
  intro h
  set e := Localization.fac (cofRep ⋙ F₀) cofRep_inverts wL.Q
  have : IsIso (e.hom.app 2 ≫ F₀.map (cofRepπ.app 2) ≫ 𝟙 _) := h
  have h' : IsIso (F₀.map (cofRepπ.app 2) ≫ 𝟙 _) := IsIso.of_isIso_comp_left (e.hom.app 2) _
  rw [Category.comp_id] at h'
  have h4 : (4 : ℤ) = 0 := ((isIso_iff_bijective _).1 h').1
    (show ((4 : ℤ) : ZMod 4) = ((0 : ℤ) : ZMod 4) by decide)
  omega

/-- The unit `ν` is not an isomorphism: at `0` it is `F₀ (0 ⟶ 1) : ℕ → ℤ`. -/
lemma not_isIso_rightDefUnit_zero :
    ¬ IsIso ((rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts).app 0) := by
  intro h
  set e := Localization.fac (fibRep ⋙ F₀) fibRep_inverts wR.Q
  have : IsIso (𝟙 _ ≫ F₀.map (fibRepι.app 0) ≫ e.inv.app 0) := h
  rw [← Category.assoc] at this
  have h' : IsIso (𝟙 _ ≫ F₀.map (fibRepι.app 0)) := IsIso.of_isIso_comp_right _ (e.inv.app 0)
  rw [Category.id_comp] at h'
  obtain ⟨(n : ℕ), hn⟩ := ((isIso_iff_bijective _).1 h').2 (-1 : ℤ)
  have hn' : (n : ℤ) = -1 := hn
  omega

end model

end PrepWitness

open PrepWitness in
/-- `(F₀ ∘ Q, F₀ q)` is a left derived functor of `F₀` for `W = {𝟙, 1 ⟶ 2}`.
Catalogue: ht-def-derived-natural-transformation. -/
instance leftDef_isLeftDerivedFunctor_prepWitness :
    (leftDef wL.Q wL F₀ cofRep cofRep_inverts).IsLeftDerivedFunctor
      (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) wL :=
  leftDef_isLeftDerived _ _ _ _ _ cofRep_mem _ fun _ => congrArg F₀.map (Subsingleton.elim _ _)

open PrepWitness in
/-- `(F₀ ∘ R, F₀ r)` is a right derived functor of `F₀` for `W = {𝟙, 0 ⟶ 1}`.
Catalogue: ht-def-derived-natural-transformation. -/
instance rightDef_isRightDerivedFunctor_prepWitness :
    (rightDef wR.Q wR F₀ fibRep fibRep_inverts).IsRightDerivedFunctor
      (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) wR :=
  rightDef_isRightDerived _ _ _ _ _ fibRep_mem _ fun _ =>
    congrArg F₀.map (Subsingleton.elim _ _)

open PrepWitness in
/-- The derived doubling `L(2·) : L F₀ ⟶ L F₀` on the homotopy category of `0 → 1 ⥲ 2` is a
derived natural transformation of the doubling `F₀ ⟶ F₀`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem isLeftDerivedNatTrans_dbl_prepWitness :
    IsLeftDerivedNatTrans (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts)
      (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) dbl
      (leftDerivedNatTrans _ _ (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts)
        (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) wL dbl) :=
  isLeftDerivedNatTrans_leftDerivedNatTrans wL _ _ dbl

open PrepWitness in
/-- The derived doubling `R(2·) : R F₀ ⟶ R F₀` on the homotopy category of `0 ⥲ 1 → 2` is a
derived natural transformation of the doubling `F₀ ⟶ F₀`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem isRightDerivedNatTrans_dbl_prepWitness :
    IsRightDerivedNatTrans (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts)
      (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) dbl
      (rightDerivedNatTrans _ _ (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts)
        (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) wR dbl) :=
  isRightDerivedNatTrans_rightDerivedNatTrans wR _ _ dbl

open PrepWitness in
/-- The left inhabitant is not degenerate: its counit `μ` fails to be an isomorphism at `2`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem isLeftDerivedNatTrans_dbl_nondegenerate_prepWitness :
    IsLeftDerivedNatTrans (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts)
        (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) dbl
        (leftDerivedNatTrans _ _ (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts)
          (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) wL dbl) ∧
      ¬ IsIso ((leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts).app 2) :=
  ⟨isLeftDerivedNatTrans_dbl_prepWitness, not_isIso_leftDefCounit_two⟩

open PrepWitness in
/-- The right inhabitant is not degenerate: its unit `ν` fails to be an isomorphism at `0`.
Catalogue: ht-def-derived-natural-transformation. -/
theorem isRightDerivedNatTrans_dbl_nondegenerate_prepWitness :
    IsRightDerivedNatTrans (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts)
        (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) dbl
        (rightDerivedNatTrans _ _ (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts)
          (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) wR dbl) ∧
      ¬ IsIso ((rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts).app 0) :=
  ⟨isRightDerivedNatTrans_dbl_prepWitness, not_isIso_rightDefUnit_zero⟩

end CategoryTheory.Functor.DerivedNatTransSanity
