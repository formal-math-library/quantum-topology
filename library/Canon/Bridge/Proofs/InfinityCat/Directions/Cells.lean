import Canon.Bridge.Proofs.InfinityCat.Directions.Evaluation
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Bridge.Proofs.InfinityCat.Directions.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReindex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Finite.Sum

/-!
# Sections which are the values at chosen elements

For chosen elements of a diagram of sets `X` at an object `o`, the sections of `G` over `X` are
their values when evaluation at the elements is a categorical equivalence to the product of copies
of `G o`.  This holds for a corepresented diagram when the corresponding maps out of the value do
so, and it is inherited by diagrams glued from ones where it holds.

## Main results

* `Canon.hasCellSections_reprAt`
* `Canon.IsGlue.isPullback_sections`
* `Canon.IsGlue.hasCellSections`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {X Y Z S T : SSet.{u}}

/-- A map after which a categorical equivalence is one is itself a categorical equivalence, if
the map before is. -/
theorem IsCategoricalEquivalence_o.of_comp_left [Quasicategory X] [Quasicategory Y]
    [Quasicategory Z] {f : X ⟶ Y} {e : Y ⟶ Z} (hf : IsCategoricalEquivalence_o f)
    (hfe : IsCategoricalEquivalence_o (f ≫ e)) : IsCategoricalEquivalence_o e := by
  obtain ⟨r, ⟨η, hη⟩, ε, hε⟩ := hf
  have hr : IsCategoricalEquivalence_o r := isCategoricalEquivalence_of_areEquivalentMaps f
    (AreEquivalentMaps.of_homotopy ε hε) (AreEquivalentMaps.of_homotopy η hη).symm
  exact (hr.comp hfe).congr_areEquivalentMaps
    (by simpa using (AreEquivalentMaps.of_homotopy ε hε).postcomp e)

/-- A categorical equivalence before two maps reflects their equivalence. -/
theorem IsCategoricalEquivalence_o.areEquivalentMaps_of_precomp {W : SSet.{u}} {e : X ⟶ Y}
    (he : IsCategoricalEquivalence_o e) {f g : Y ⟶ W} (H : AreEquivalentMaps (e ≫ f) (e ≫ g)) :
    AreEquivalentMaps f g := by
  obtain ⟨r, -, ε, hε⟩ := he
  have key : ∀ t : Y ⟶ W, AreEquivalentMaps (r ≫ e ≫ t) t := fun t ↦ by
    simpa using (AreEquivalentMaps.of_homotopy ε hε).postcomp t
  exact (key f).symm.trans ((H.precomp r).trans (key g))

/-- Products of quasicategories are quasicategories. -/
theorem quasicategory_piConst (ι : Type) (X : SSet.{u}) [hX : Quasicategory X] :
    Quasicategory (∏ᶜ fun _ : ι ↦ X) :=
  quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct _)) fun _ ↦ hX

variable {κ κ' : Type}

/-- The pairing of the projections of a product over a sum. -/
noncomputable abbrev sumLift (g : κ → (S ⟶ X)) :
    S ⊗ (∏ᶜ fun _ : κ' ↦ X) ⟶ ∏ᶜ fun _ : κ ⊕ κ' ↦ X :=
  Pi.lift (Sum.elim (fun k ↦ fst _ _ ≫ g k) fun k ↦ snd _ _ ≫ Pi.π _ k)

/-- An equivalence with a product gives one of the product with a further product. -/
theorem isCategoricalEquivalence_sumLift [Quasicategory S] [Quasicategory X]
    [Finite κ] [Finite κ'] {g : κ → (S ⟶ X)}
    (hg : IsCategoricalEquivalence_o (Pi.lift g)) :
    IsCategoricalEquivalence_o (sumLift (κ' := κ') g) := by
  have := quasicategory_piConst (κ ⊕ κ') X
  have := quasicategory_piConst κ X
  have := quasicategory_piConst κ' X
  have : Quasicategory (S ⊗ ∏ᶜ fun _ : κ' ↦ X) := quasicategory_tensor
  obtain ⟨r, ⟨η, hη⟩, ε, hε⟩ := hg
  let out : (∏ᶜ fun _ : κ ⊕ κ' ↦ X) ⟶ S ⊗ ∏ᶜ fun _ : κ' ↦ X :=
    lift (Pi.lift (fun k ↦ Pi.π (fun _ : κ ⊕ κ' ↦ X) (.inl k)) ≫ r)
      (Pi.lift fun k ↦ Pi.π (fun _ : κ ⊕ κ' ↦ X) (.inr k))
  refine isCategoricalEquivalence_of_areEquivalentMaps out ?_ (.pi ?_)
  · refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · have h := (AreEquivalentMaps.of_homotopy η hη).symm.precomp
        (fst S (∏ᶜ fun _ : κ' ↦ X))
      rw [Category.comp_id] at h
      simp only [out, sumLift, Category.assoc, CartesianMonoidalCategory.lift_fst,
        Category.id_comp]
      rw [← Category.assoc (Pi.lift _) (Pi.lift _) r]
      refine Eq.mp (congrArg (AreEquivalentMaps · _) ?_) h
      rw [← Category.assoc]
      congr 1
      exact Pi.hom_ext _ _ fun k ↦ by simp
    · simp only [out, sumLift, Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
      refine Eq.mp (congrArg (AreEquivalentMaps · _) ?_) (AreEquivalentMaps.refl (snd _ _))
      exact Pi.hom_ext _ _ fun k ↦ by simp
  · rintro (k | k)
    · have h := (((AreEquivalentMaps.of_homotopy ε hε).precomp
        (Pi.lift fun k ↦ Pi.π (fun _ : κ ⊕ κ' ↦ X) (.inl k))).postcomp (Pi.π _ k))
      simpa [out, sumLift] using h
    · simpa [out, sumLift] using AreEquivalentMaps.refl _

end SSet

namespace Canon

open RelativeNerve

variable {I : Type} [SmallCategory I] {G : I ⥤ SSet.{u}} {X Y : I ⥤ Type u} {o : I}
variable {κ κ' : Type}

/-- The sections are the values at the chosen elements. -/
def HasCellSections (G : I ⥤ SSet.{u}) (X : I ⥤ Type u) (x : κ → X.obj o) : Prop :=
  SSet.IsCategoricalEquivalence_o (Pi.lift fun k ↦ evalAt (G := G) X (x k))

theorem HasCellSections.reindex {x : κ → X.obj o} (h : HasCellSections G X x) (e : κ' ≃ κ)
    {x' : κ' → X.obj o} (hx : ∀ k, x (e k) = x' k) : HasCellSections G X x' := by
  have h' := SSet.IsCategoricalEquivalence_o.lift_reindex h e fun _ ↦ Iso.refl (G.obj o)
  obtain rfl : (fun k ↦ x (e k)) = x' := funext hx
  show SSet.IsCategoricalEquivalence_o _
  simpa using h'

/-- Evaluation of the sections given by simplices pushes them along the arrow. -/
theorem pushSection_evalAt_arrow {c : I} (f : c ⟶ o) :
    pushSection G c ≫ evalAt (reprAt c) (ULift.up f) = G.map f := by
  have h := congrArg (· ≫ evalAt (reprAt o) (idElement o)) (map_pushSection (G := G) f)
  simp only [Category.assoc, pushSection_evalAt, Category.comp_id] at h
  rw [sections_map_evalAt] at h
  refine Eq.trans ?_ h.symm
  exact congrArg (fun t ↦ pushSection G c ≫ evalAt (reprAt c) t)
    (congrArg ULift.up (Category.comp_id f).symm)

/-- A diagram of empty sets has one section. -/
theorem hasCellSections_of_isEmpty (hX : ∀ c, IsEmpty (X.obj c)) (x : κ → X.obj o) :
    HasCellSections G X x := by
  have : IsEmpty κ := ⟨fun k ↦ (hX o).false (x k)⟩
  have hs : ∀ {m : SimplexCategoryᵒᵖ} (_ : (relativeNerve (discrete X)).obj m), False :=
    fun {m} s ↦ (hX _).false ((show Simplex (discrete X) m.unop.len from s).fibre 0)
  let Φ : relativeNerve (discrete X) ⊗ (∏ᶜ fun _ : κ ↦ G.obj o) ⟶ relativeNerve G :=
    { app := fun m ↦ ↾fun z ↦ (hs z.1).elim
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (hs z.1).elim }
  have : IsIso (Pi.lift fun k ↦ evalAt (G := G) X (x k)) :=
    ⟨ofFamily Φ (fun l z ↦ (hs z.1).elim) (fun b e _ ↦ (hs e).elim),
      familyHom_injective (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        (hs z.1).elim), Pi.hom_ext _ _ fun k ↦ isEmptyElim k⟩
  exact SSet.isCategoricalEquivalence_of_isIso _

variable (hG : ∀ c, SSet.Quasicategory (G.obj c))

include hG

theorem quasicategory_sections (X : I ⥤ Type u) : SSet.Quasicategory ((sections G).obj (op X)) :=
  quasicategory_functorSpace hG

/-- The sections over a corepresented diagram are the values at elements if those at the object
are. -/
theorem hasCellSections_reprAt {c : I} (f : κ → (c ⟶ o))
    (h : SSet.IsCategoricalEquivalence_o (Pi.lift fun k ↦ G.map (f k))) :
    HasCellSections G (reprAt c) fun k ↦ ULift.up (f k) := by
  have := hG c
  have := hG o
  have := quasicategory_sections hG (reprAt c)
  have := SSet.quasicategory_piConst κ (G.obj o)
  refine (isCategoricalEquivalence_pushSection hG c).of_comp_left ?_
  refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_) h
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  exact (pushSection_evalAt_arrow (f k)).symm

/-- Isomorphic diagrams of sets have the same sections. -/
theorem HasCellSections.of_iso {x : κ → X.obj o} (h : HasCellSections G X x) (e : X ≅ Y)
    {y : κ → Y.obj o} (hy : ∀ k, e.hom.app o (x k) = y k) : HasCellSections G Y y := by
  have := hG o
  have := quasicategory_sections hG Y
  have := quasicategory_sections hG X
  have := SSet.quasicategory_piConst κ (G.obj o)
  refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_)
    ((SSet.isCategoricalEquivalence_of_isIso ((sections G).map e.hom.op)).comp h)
  obtain rfl : (fun k ↦ e.hom.app o (x k)) = y := funext hy
  exact Pi.hom_ext _ _ fun k ↦ by simp [sections_map_evalAt]

omit hG

/-- The simplex over the same chain from a lift of its first element. -/
def liftSimplex {m : ℕ} (s : Simplex (discrete Y) m) (x : X.obj (s.base.obj 0)) :
    Simplex (discrete X) m where
  base := s.base
  fibre j := X.map (s.base.map (homOfLE (Fin.zero_le j))) x
  compat i j h := by
    show X.map (s.base.map (homOfLE h)) (X.map (s.base.map (homOfLE (Fin.zero_le i))) x) =
      X.map (s.base.map (homOfLE (Fin.zero_le j))) x
    rw [← Functor.map_comp_apply, ← Functor.map_comp]
    rfl

/-- The map of relative nerves given by a map of diagrams of sets. -/
abbrev elementsMap (α : X ⟶ Y) : relativeNerve (discrete X) ⟶ relativeNerve (discrete Y) :=
  mapNat (Functor.whiskerRight α (Functor.const SimplexCategoryᵒᵖ))

theorem elementsMap_liftSimplex {m : SimplexCategoryᵒᵖ} (α : X ⟶ Y)
    (s : Simplex (discrete Y) m.unop.len) {x : X.obj (s.base.obj 0)}
    (h : α.app _ x = s.fibre 0) : (elementsMap α).app m (liftSimplex s x) = s := by
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  show α.app _ (X.map (s.base.map (homOfLE (Fin.zero_le j))) x) = s.fibre j
  rw [NatTrans.naturality_apply α _ x, h]
  exact s.compat 0 j (Fin.zero_le j)

/-- A simplex of a diagram of sets is its chain with its first element. -/
theorem discrete_ext {m : ℕ} {s t : Simplex (discrete X) m} (hb : s.base = t.base)
    (h : s.fibre 0 ≍ t.fibre 0) : s = t := by
  obtain ⟨b, f, hf⟩ := s
  obtain ⟨b', f', hf'⟩ := t
  obtain rfl : b = b' := hb
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  exact ((hf 0 j (Fin.zero_le j)).symm.trans (congrArg (X.map _) (eq_of_heq h))).trans
    (hf' 0 j (Fin.zero_le j))

theorem elementsMap_injective {α : X ⟶ Y} (hα : ∀ c, Function.Injective (α.app c))
    (m : SimplexCategoryᵒᵖ) : Function.Injective ((elementsMap α).app m) := fun s t h ↦ by
  obtain ⟨b, f, hf⟩ := s
  obtain ⟨b', f', hf'⟩ := t
  obtain rfl : b = b' := congrArg Simplex.base h
  refine discrete_ext rfl (heq_of_eq (hα _ ?_))
  exact eq_of_heq (congr_arg_heq (fun s : Simplex (discrete Y) _ ↦ s.fibre 0) h)

/-- A diagram of sets glued from two along a third, which is contained in the first. -/
structure IsGlue {A P Q W : I ⥤ Type u} (i : A ⟶ P) (t : A ⟶ Q) (p : P ⟶ W) (q : Q ⟶ W) :
    Prop where
  w : i ≫ p = t ≫ q
  inj_i : ∀ c, Function.Injective (i.app c)
  inj_q : ∀ c, Function.Injective (q.app c)
  surj : ∀ c (w : W.obj c), (∃ x, p.app c x = w) ∨ ∃ y, q.app c y = w
  meet : ∀ c x y, p.app c x = q.app c y → ∃ a, i.app c a = x
  eq : ∀ c x x', p.app c x = p.app c x' →
    x = x' ∨ ∃ a a', i.app c a = x ∧ i.app c a' = x' ∧ t.app c a = t.app c a'

namespace IsGlue

variable {A P Q W : I ⥤ Type u} {i : A ⟶ P} {t : A ⟶ Q} {p : P ⟶ W} {q : Q ⟶ W}
  (h : IsGlue i t p q)

include h

theorem surj_nerve {m : SimplexCategoryᵒᵖ} (s : (relativeNerve (discrete W)).obj m) :
    (∃ s', (elementsMap p).app m s' = s) ∨ ∃ s', (elementsMap q).app m s' = s := by
  rcases h.surj _ ((show Simplex (discrete W) m.unop.len from s).fibre 0) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact .inl ⟨_, elementsMap_liftSimplex p s hx⟩
  · exact .inr ⟨_, elementsMap_liftSimplex q s hy⟩

theorem meet_nerve {m : SimplexCategoryᵒᵖ} {s₁ : (relativeNerve (discrete P)).obj m}
    {s₂ : (relativeNerve (discrete Q)).obj m}
    (e : (elementsMap p).app m s₁ = (elementsMap q).app m s₂) :
    ∃ a, (elementsMap i).app m a = s₁ ∧ (elementsMap t).app m a = s₂ := by
  obtain ⟨b, f, hf⟩ := s₁
  obtain ⟨b', f', hf'⟩ := s₂
  obtain rfl : b = b' := congrArg Simplex.base e
  have e₀ : p.app (b.obj 0) (f 0) = q.app (b.obj 0) (f' 0) :=
    eq_of_heq (congr_arg_heq (fun s : Simplex (discrete W) m.unop.len ↦ s.fibre 0) e :)
  obtain ⟨a, ha⟩ := h.meet _ _ _ e₀
  refine ⟨liftSimplex ⟨b, f, hf⟩ a, elementsMap_liftSimplex i _ ha, ?_⟩
  refine elementsMap_injective h.inj_q m ?_
  refine Eq.trans ?_ e
  refine Eq.trans ?_ (congrArg ((elementsMap p).app m) (elementsMap_liftSimplex i ⟨b, f, hf⟩ ha))
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.w (b.obj j)) _).symm

theorem eq_nerve {m : SimplexCategoryᵒᵖ} {s₁ s₂ : (relativeNerve (discrete P)).obj m}
    (e : (elementsMap p).app m s₁ = (elementsMap p).app m s₂) :
    s₁ = s₂ ∨ ∃ a a', (elementsMap i).app m a = s₁ ∧ (elementsMap i).app m a' = s₂ ∧
      (elementsMap t).app m a = (elementsMap t).app m a' := by
  obtain ⟨b, f, hf⟩ := s₁
  obtain ⟨b', f', hf'⟩ := s₂
  obtain rfl : b = b' := congrArg Simplex.base e
  have e₀ : p.app (b.obj 0) (f 0) = p.app (b.obj 0) (f' 0) :=
    eq_of_heq (congr_arg_heq (fun s : Simplex (discrete W) m.unop.len ↦ s.fibre 0) e :)
  rcases h.eq _ _ _ e₀ with hs | ⟨a, a', ha, ha', hat⟩
  · exact .inl (discrete_ext rfl (heq_of_eq hs))
  · refine .inr ⟨liftSimplex ⟨b, f, hf⟩ a, liftSimplex ⟨b, f', hf'⟩ a',
      elementsMap_liftSimplex i _ ha, elementsMap_liftSimplex i _ ha', discrete_ext rfl
        (heq_of_eq ?_)⟩
    show t.app _ (A.map _ a) = t.app _ (A.map _ a')
    exact ((NatTrans.naturality_apply t _ a).trans (congrArg (Q.map _) hat)).trans
      (NatTrans.naturality_apply t _ a').symm

/-- Two compatible maps out of the products with the parts glue. -/
theorem exists_desc {T R : SSet.{u}} (f : relativeNerve (discrete P) ⊗ T ⟶ R)
    (g : relativeNerve (discrete Q) ⊗ T ⟶ R)
    (hfg : elementsMap i ▷ T ≫ f = elementsMap t ▷ T ≫ g) :
    ∃ Φ : relativeNerve (discrete W) ⊗ T ⟶ R,
      elementsMap p ▷ T ≫ Φ = f ∧ elementsMap q ▷ T ≫ Φ = g := by
  classical
  have hPQ : ∀ {m} (b : T.obj m) (s₁ : (relativeNerve (discrete P)).obj m)
      (s₂ : (relativeNerve (discrete Q)).obj m),
      (elementsMap p).app m s₁ = (elementsMap q).app m s₂ → f.app m (s₁, b) = g.app m (s₂, b) := by
    intro m b s₁ s₂ e
    obtain ⟨a, rfl, rfl⟩ := h.meet_nerve e
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hfg m)
      ((a, b) : (relativeNerve (discrete A) ⊗ T).obj m)
  have hPP : ∀ {m} (b : T.obj m) (s₁ s₂ : (relativeNerve (discrete P)).obj m),
      (elementsMap p).app m s₁ = (elementsMap p).app m s₂ → f.app m (s₁, b) = f.app m (s₂, b) := by
    intro m b s₁ s₂ e
    rcases h.eq_nerve e with rfl | ⟨a, a', rfl, rfl, hat⟩
    · rfl
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hfg m)
        ((a, b) : (relativeNerve (discrete A) ⊗ T).obj m)).trans (Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app hfg m)
            ((a', b) : (relativeNerve (discrete A) ⊗ T).obj m)).symm)
      exact congrArg (fun r ↦ g.app m (r, b)) hat
  let v : ∀ {m}, (relativeNerve (discrete W) ⊗ T).obj m → R.obj m := fun {m} z ↦
    if hp : ∃ s, (elementsMap p).app m s = z.1 then f.app m (hp.choose, z.2)
    else g.app m (((h.surj_nerve z.1).resolve_left hp).choose, z.2)
  have hf : ∀ {m} (b : T.obj m) (s : (relativeNerve (discrete P)).obj m),
      v ((elementsMap p).app m s, b) = f.app m (s, b) := fun {m} b s ↦ by
    have hp : ∃ r, (elementsMap p).app m r = (elementsMap p).app m s := ⟨s, rfl⟩
    refine (dif_pos hp).trans ?_
    exact hPP b _ s hp.choose_spec
  have hg : ∀ {m} (b : T.obj m) (s : (relativeNerve (discrete Q)).obj m),
      v ((elementsMap q).app m s, b) = g.app m (s, b) := fun {m} b s ↦ by
    by_cases hp : ∃ r, (elementsMap p).app m r = (elementsMap q).app m s
    · exact (dif_pos hp).trans (hPQ b _ s hp.choose_spec)
    · refine (dif_neg hp).trans (congrArg (fun r ↦ g.app m (r, b)) ?_)
      exact elementsMap_injective h.inj_q m
        ((h.surj_nerve ((elementsMap q).app m s)).resolve_left hp).choose_spec
  let Φ : relativeNerve (discrete W) ⊗ T ⟶ R :=
    { app := fun m ↦ ↾v
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        obtain ⟨s, b⟩ := z
        rcases h.surj_nerve s with ⟨s', rfl⟩ | ⟨s', rfl⟩
        · show v ((relativeNerve _).map a _, T.map a b) = R.map a (v (_, b))
          refine ((congrArg (fun r ↦ v (r, T.map a b))
            (NatTrans.naturality_apply (elementsMap p) a s').symm).trans (hf _ _)).trans
              (Eq.trans ?_ (congrArg (R.map a) (hf b s')).symm)
          exact NatTrans.naturality_apply f a
            ((s', b) : (relativeNerve (discrete P) ⊗ T).obj m)
        · show v ((relativeNerve _).map a _, T.map a b) = R.map a (v (_, b))
          refine ((congrArg (fun r ↦ v (r, T.map a b))
            (NatTrans.naturality_apply (elementsMap q) a s').symm).trans (hg _ _)).trans
              (Eq.trans ?_ (congrArg (R.map a) (hg b s')).symm)
          exact NatTrans.naturality_apply g a
            ((s', b) : (relativeNerve (discrete Q) ⊗ T).obj m) }
  refine ⟨Φ, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ?_
    ext ⟨s, b⟩
    exact hf b s
  · refine SSet.hom_ext fun m ↦ ?_
    ext ⟨s, b⟩
    exact hg b s

/-- The sections over glued diagrams form a pullback. -/
theorem isPullback_sections : IsPullback ((sections G).map p.op) ((sections G).map q.op)
    ((sections G).map i.op) ((sections G).map t.op) := by
  refine IsPullback.of_isLimit' ⟨by simp only [← Functor.map_comp, ← op_comp, h.w]⟩
    (PullbackCone.isLimitAux' _ fun c ↦ Classical.indefiniteDescription _ ?_)
  have hc : elementsMap i ▷ c.pt ≫ familyHom c.fst = elementsMap t ▷ c.pt ≫ familyHom c.snd :=
    (familyHom_comp_precomp _ c.fst).symm.trans
      ((congrArg familyHom c.condition).trans (familyHom_comp_precomp _ c.snd))
  obtain ⟨Φ, hp, hq⟩ := h.exists_desc (familyHom c.fst) (familyHom c.snd) hc
  have hb : ∀ l x, (Φ.app l x).base = x.1.base := by
    rintro l ⟨s, b⟩
    rcases h.surj_nerve s with ⟨s', rfl⟩ | ⟨s', rfl⟩
    · exact (congrArg Simplex.base (ConcreteCategory.congr_hom (NatTrans.congr_app hp l)
        ((s', b) : (relativeNerve (discrete P) ⊗ c.pt).obj l))).trans
          (base_familyHom c.fst l _)
    · exact (congrArg Simplex.base (ConcreteCategory.congr_hom (NatTrans.congr_app hq l)
        ((s', b) : (relativeNerve (discrete Q) ⊗ c.pt).obj l))).trans
          (base_familyHom c.snd l _)
  have hc' : ∀ (b : c.pt _⦋0⦌) (e : (relativeNerve (discrete W)) _⦋1⦌), IsCocartesianEdge e →
      IsCocartesianEdge (Φ.app _ (e, c.pt.σ 0 b)) := by
    intro b e _
    rcases h.surj_nerve e with ⟨s', rfl⟩ | ⟨s', rfl⟩
    · exact Eq.mpr (congrArg IsCocartesianEdge (ConcreteCategory.congr_hom
        (NatTrans.congr_app hp _) ((s', c.pt.σ 0 b) :
          (relativeNerve (discrete P) ⊗ c.pt).obj (op ⦋1⦌))))
        (cocartesian_familyHom c.fst b (isCocartesianEdge_discrete s'))
    · exact Eq.mpr (congrArg IsCocartesianEdge (ConcreteCategory.congr_hom
        (NatTrans.congr_app hq _) ((s', c.pt.σ 0 b) :
          (relativeNerve (discrete Q) ⊗ c.pt).obj (op ⦋1⦌))))
        (cocartesian_familyHom c.snd b (isCocartesianEdge_discrete s'))
  refine ⟨ofFamily Φ hb hc', familyHom_injective ?_, familyHom_injective ?_, fun {r} h₁ h₂ ↦ ?_⟩
  · show familyHom (ofFamily Φ hb hc' ≫ precomp _) = _
    rw [familyHom_comp_precomp, familyHom_ofFamily]
    exact hp
  · show familyHom (ofFamily Φ hb hc' ≫ precomp _) = _
    rw [familyHom_comp_precomp, familyHom_ofFamily]
    exact hq
  · refine familyHom_injective ?_
    rw [familyHom_ofFamily]
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨s, b⟩
    rcases h.surj_nerve s with ⟨s', rfl⟩ | ⟨s', rfl⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg familyHom h₁) l)
        ((s', b) : (relativeNerve (discrete P) ⊗ c.pt).obj l)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hp l) _).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg familyHom h₂) l)
        ((s', b) : (relativeNerve (discrete Q) ⊗ c.pt).obj l)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hq l) _).symm

/-- The sections over glued diagrams are the values at the elements of the parts. -/
theorem hasCellSections (hG : ∀ c, SSet.Quasicategory (G.obj c)) {κA κQ : Type}
    [Finite κA] [Finite κQ] [Finite κ]
    {xA : κA → A.obj o} {xQ : κQ → Q.obj o} {x : κ → P.obj o}
    (hA : HasCellSections G A xA)
    (hP : HasCellSections G P (Sum.elim (fun k ↦ i.app o (xA k)) x))
    (hQ : HasCellSections G Q xQ) :
    HasCellSections G W (Sum.elim (fun k ↦ q.app o (xQ k)) fun k ↦ p.app o (x k)) := by
  have := hG o
  have := quasicategory_sections hG A
  have := quasicategory_sections hG P
  have := quasicategory_sections hG Q
  have := quasicategory_sections hG W
  have hT := SSet.quasicategory_piConst κ (G.obj o)
  have := SSet.quasicategory_piConst (κA ⊕ κ) (G.obj o)
  have := SSet.quasicategory_piConst (κQ ⊕ κ) (G.obj o)
  have : SSet.Quasicategory ((sections G).obj (op A) ⊗ ∏ᶜ fun _ : κ ↦ G.obj o) :=
    SSet.quasicategory_tensor
  have : SSet.Quasicategory ((sections G).obj (op Q) ⊗ ∏ᶜ fun _ : κ ↦ G.obj o) :=
    SSet.quasicategory_tensor
  let v : (sections G).obj (op P) ⟶ ∏ᶜ fun _ : κ ↦ G.obj o :=
    Pi.lift fun k ↦ evalAt P (x k)
  have he : SSet.IsCategoricalEquivalence_o (lift ((sections G).map i.op) v) := by
    refine (SSet.isCategoricalEquivalence_sumLift (κ' := κ) hA).of_comp
      (Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_) hP)
    exact Pi.hom_ext _ _ fun k ↦ by rcases k with k | k <;> simp [v, sections_map_evalAt]
  have key := SSet.isCategoricalEquivalence_of_isPullback (h.isPullback_sections (G := G))
    (liftsInvertibleHomotopies_precomp hG _ fun c _ ↦ h.inj_i c) v he
  refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_)
    (key.comp (SSet.isCategoricalEquivalence_sumLift (κ' := κ) hQ))
  exact Pi.hom_ext _ _ fun k ↦ by rcases k with k | k <;> simp [v, sections_map_evalAt]

end IsGlue

end Canon
