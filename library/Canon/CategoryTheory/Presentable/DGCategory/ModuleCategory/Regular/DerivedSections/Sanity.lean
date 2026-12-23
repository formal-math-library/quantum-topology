import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular.DerivedSections
import Canon.Lemmas.ComplementaryLemmas.DerivedSections.ComplexFamily
import Canon.Lemmas.CategoryTheory.Linear.KoszulDG

/-!
Tests of the families of differential graded categories cofibered over `(Δ)` and of their homotopy
categories of sections.

* The morphisms `α·X → Y` of all degrees are the morphisms of a category over `(Δ)`: they can be
  composed, associatively and with units.
* Homotopy of morphisms of sections is an equivalence relation that composition respects, so the
  homotopy category has the homotopy classes as its morphisms.
* The source's example: the complexes over a family of abelian categories. Homotopy of morphisms of
  sections is then the homotopy of that case.
* The constant family on a differential graded category: its push-forwards along identities fix
  the morphisms of every degree.
* The constant family on the Koszul category of `c`, one object with the endomorphisms `a + b ε`,
  `ε` of degree one and `d ε = c`: two scalars agree on the constant section in the homotopy
  category exactly when `c` divides their difference, and homotopies at every `[n]` need not make
  a homotopy.
-/

namespace ComplementaryLemmas.DerivedSectionsSanity

universe w v u

open CategoryTheory ChainDGCategory

section General

variable {R : Type w} [CommRing R] {cfiber : ℕ → Type u} [∀ n, Category.{v} (cfiber n)]
  [∀ n, Preadditive (cfiber n)] [∀ n, Linear R (cfiber n)] [∀ n, ChainDGCategory R (cfiber n)]
  {C : CofiberedOverDelta fun n => ZeroCycleCategory (cfiber n)} (A : C.HomAction)

/-- The push-forward of an identity is an identity. -/
theorem map_id {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) (X : ZeroCycleCategory (cfiber n)) :
    A.map α (X := X) (Y := X) (𝟙 X.obj) = 𝟙 ((C.push α).obj X).obj :=
  (A.map_hom α (𝟙 X)).trans (congrArg InducedWideCategory.Hom.hom ((C.push α).map_id X))

/-- The composite of a morphism `β·X → Y` over `β` and a morphism `α·Y → Z` over `α`, of any
degrees: a morphism `(αβ)·X → Z` over `αβ`. -/
def compOver {l n m : ℕ} (β : Fin (l + 1) ↪o Fin (n + 1)) (α : Fin (n + 1) ↪o Fin (m + 1))
    {X : ZeroCycleCategory (cfiber l)} {Y : ZeroCycleCategory (cfiber n)}
    {Z : ZeroCycleCategory (cfiber m)} (f : ((C.push β).obj X).obj ⟶ Y.obj)
    (g : ((C.push α).obj Y).obj ⟶ Z.obj) : ((C.push (β.trans α)).obj X).obj ⟶ Z.obj :=
  ((C.pushComp β α).hom.app X).hom ≫ A.map α f ≫ g

/-- Morphisms of all degrees over `(Δ)` are composed associatively. -/
theorem compOver_assoc {k l n m : ℕ} (γ : Fin (k + 1) ↪o Fin (l + 1))
    (β : Fin (l + 1) ↪o Fin (n + 1)) (α : Fin (n + 1) ↪o Fin (m + 1))
    {W : ZeroCycleCategory (cfiber k)} {X : ZeroCycleCategory (cfiber l)}
    {Y : ZeroCycleCategory (cfiber n)} {Z : ZeroCycleCategory (cfiber m)}
    (f : ((C.push γ).obj W).obj ⟶ X.obj) (g : ((C.push β).obj X).obj ⟶ Y.obj)
    (h : ((C.push α).obj Y).obj ⟶ Z.obj) :
    compOver A (γ.trans β) α (compOver A γ β f g) h =
      compOver A γ (β.trans α) f (compOver A β α g h) := by
  have hc := congrArg InducedWideCategory.Hom.hom (A.coherent.1 γ β α W)
  change ((C.pushComp (γ.trans β) α).hom.app W).hom ≫
      ((C.push α).map ((C.pushComp γ β).hom.app W)).hom =
    ((C.pushComp γ (β.trans α)).hom.app W).hom ≫
      ((C.pushComp β α).hom.app ((C.push γ).obj W)).hom at hc
  have e₁ : A.map α (X := (C.push (γ.trans β)).obj W) (Y := Y) (compOver A γ β f g) =
      ((C.push α).map ((C.pushComp γ β).hom.app W)).hom ≫ A.map α (A.map β f) ≫ A.map α g := by
    rw [← A.map_hom, ← A.map_comp, ← A.map_comp]
    rfl
  refine (congrArg (fun z => ((C.pushComp (γ.trans β) α).hom.app W).hom ≫ z ≫ h) e₁).trans ?_
  simp only [compOver, Category.assoc]
  rw [reassoc_of% hc]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun z => ((C.pushComp γ (β.trans α)).hom.app W).hom ≫ z)
      ((reassoc_of% (A.map_trans β α f)) (A.map α g ≫ h)).symm)

/-- The identification `id·X ≅ X` is a left unit for this composition. -/
theorem pushId_compOver {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1))
    {X : ZeroCycleCategory (cfiber n)} {Y : ZeroCycleCategory (cfiber m)}
    (f : ((C.push α).obj X).obj ⟶ Y.obj) :
    compOver A (RelEmbedding.refl (· ≤ ·)) α ((C.pushId n).hom.app X).hom f = f := by
  have hc := congrArg InducedWideCategory.Hom.hom (A.coherent.2.1 α X)
  change ((C.pushComp (RelEmbedding.refl (· ≤ ·)) α).hom.app X).hom ≫
      ((C.push α).map ((C.pushId n).hom.app X)).hom = 𝟙 _ at hc
  have e₁ := A.map_hom α ((C.pushId n).hom.app X)
  rw [compOver, e₁, reassoc_of% hc]
  exact Category.id_comp f

/-- The identification `id·Y ≅ Y` is a right unit for this composition. -/
theorem compOver_pushId {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1))
    {X : ZeroCycleCategory (cfiber n)} {Y : ZeroCycleCategory (cfiber m)}
    (f : ((C.push α).obj X).obj ⟶ Y.obj) :
    compOver A α (RelEmbedding.refl (· ≤ ·)) f ((C.pushId m).hom.app Y).hom = f := by
  have hc := congrArg InducedWideCategory.Hom.hom (A.coherent.2.2 α X)
  change ((C.pushComp α (RelEmbedding.refl (· ≤ ·))).hom.app X).hom ≫
      ((C.pushId m).hom.app ((C.push α).obj X)).hom = 𝟙 _ at hc
  rw [compOver, A.map_refl, reassoc_of% hc]
  exact Category.id_comp f

/-- Homotopy of morphisms of sections is an equivalence relation, and composition respects it. -/
theorem congruence_homotopic : Congruence A.Homotopic :=
  { equivalence :=
      { refl _ := ⟨0, fun _ => zero_mem _, fun _ => by rw [Pi.zero_apply, map_zero, sub_self],
          fun _ => by simp only [Pi.zero_apply, map_zero, Limits.zero_comp, Limits.comp_zero]⟩
        symm := fun ⟨h, hh, e, c⟩ => ⟨-h, fun n => neg_mem (hh n),
          fun n => by rw [Pi.neg_apply, map_neg, e, neg_sub],
          fun α => by
            simp only [Pi.neg_apply, map_neg, Preadditive.neg_comp, Preadditive.comp_neg, c]⟩
        trans := fun ⟨h, hh, e, c⟩ ⟨h', hh', e', c'⟩ => ⟨h + h', fun n => add_mem (hh n) (hh' n),
          fun n => by rw [Pi.add_apply, map_add, e, e', sub_add_sub_cancel],
          fun α => by
            simp only [Pi.add_apply, map_add, Preadditive.add_comp, Preadditive.comp_add, c,
              c']⟩ }
    comp_left {r s t} k := fun ⟨h, hh, e, c⟩ =>
      ⟨fun n => (k.app n).hom ≫ h n,
        fun n => zero_add (1 : ℤ) ▸ comp_mem (k.app n).property.1 (hh n),
        fun n => by
          rw [d_comp _ (hh n), (k.app n).property.2, Limits.zero_comp, smul_zero, add_zero, e,
            Preadditive.comp_sub]
          rfl,
        fun {n m} α => by
          have hk := congrArg InducedWideCategory.Hom.hom (k.comm α)
          change ((C.push α).map (k.app n)).hom ≫ (s.str α).hom =
            (r.str α).hom ≫ (k.app m).hom at hk
          rw [A.map_comp, Category.assoc, c, A.map_hom, reassoc_of% hk]⟩
    comp_right {r s t} _ _ k := fun ⟨h, hh, e, c⟩ =>
      ⟨fun n => h n ≫ (k.app n).hom,
        fun n => add_zero (1 : ℤ) ▸ comp_mem (hh n) (k.app n).property.1,
        fun n => by
          rw [d_comp _ (k.app n).property.1, (k.app n).property.2, Limits.comp_zero, zero_add,
            Int.negOnePow_zero, one_smul, e, Preadditive.sub_comp]
          rfl,
        fun {n m} α => by
          have hk := congrArg InducedWideCategory.Hom.hom (k.comm α)
          change ((C.push α).map (k.app n)).hom ≫ (t.str α).hom =
            (s.str α).hom ≫ (k.app m).hom at hk
          rw [A.map_comp, A.map_hom, Category.assoc, hk, reassoc_of% c]⟩ }

/-- The functor from the sections to their homotopy category. -/
abbrev toKsec : C.Section ⥤ A.Ksec := Quotient.functor _

/-- Two morphisms of sections agree in the homotopy category exactly when they are homotopic. -/
theorem toKsec_map_eq_iff {s t : C.Section} (f g : s ⟶ t) :
    (toKsec A).map f = (toKsec A).map g ↔ A.Homotopic f g :=
  have := congruence_homotopic A
  Quotient.functor_map_eq_iff _ f g

end General

section Complexes

open ComplementaryLemmas.DerivedSections

attribute [local instance high] TotalDG.instLinear

variable {fiber : ℕ → Type u} [∀ n, Category.{v} (fiber n)] [∀ n, Abelian (fiber n)]
  (M : AbelianDeltaFamily fiber)

/-- The identifications of the family of complexes are taken termwise, so they are coherent. -/
theorem isCoherent_complexes : M.complexes.IsCoherent := by
  refine ⟨fun {k l n m} γ β α K => ?_, fun {n m} α K => ?_, fun {n m} α K => ?_⟩
  · refine HomologicalComplex.hom_ext _ _ fun i => ?_
    refine Eq.trans ?_ ((M.coherent.1 γ β α (K.X i)).trans ?_)
    · exact congrArg₂ (· ≫ ·) (complexes_pushComp_f M _ _ K i)
        (congrArg (M.push α).map (complexes_pushComp_f M _ _ K i))
    · exact (congrArg₂ (· ≫ ·) (complexes_pushComp_f M _ _ K i)
        (complexes_pushComp_f M _ _ ((M.complexes.push γ).obj K) i)).symm
  · refine HomologicalComplex.hom_ext _ _ fun i => Eq.trans ?_ (M.coherent.2.1 α (K.X i))
    exact congrArg₂ (· ≫ ·) (complexes_pushComp_f M _ _ K i)
      (congrArg (M.push α).map (complexes_pushId_f M K i))
  · refine HomologicalComplex.hom_ext _ _ fun i => Eq.trans ?_ (M.coherent.2.2 α (K.X i))
    exact congrArg₂ (· ≫ ·) (complexes_pushComp_f M _ _ K i)
      (complexes_pushId_f M ((M.complexes.push α).obj K) i)

/-- The identifications of the family of the differential graded categories of complexes are
coherent. -/
theorem isCoherent_complexFamily : (complexFamily M).IsCoherent := by
  refine ⟨fun {k l n m} γ β α X => WideSubcategory.hom_ext _ ?_,
    fun {n m} α X => WideSubcategory.hom_ext _ ?_, fun {n m} α X => WideSubcategory.hom_ext _ ?_⟩
  · exact (congrArg (fun z => (toTotal _).map _ ≫ z) (pushTotal_map_toTotal M α _)).trans
      (((toTotal _).map_comp _ _).symm.trans ((congrArg (toTotal _).map
        ((isCoherent_complexes M).1 γ β α X.obj.of)).trans ((toTotal _).map_comp _ _)))
  · exact (congrArg (fun z => (toTotal _).map _ ≫ z) (pushTotal_map_toTotal M α _)).trans
      (((toTotal _).map_comp _ _).symm.trans (congrArg (toTotal _).map
        ((isCoherent_complexes M).2.1 α X.obj.of)))
  · exact ((toTotal _).map_comp _ _).symm.trans (congrArg (toTotal _).map
      ((isCoherent_complexes M).2.2 α X.obj.of))

/-- The differential graded categories of complexes of a family of abelian categories, as a family
of differential graded categories. -/
noncomputable def complexAction : (complexFamily M).HomAction where
  coherent := isCoherent_complexFamily M
  map α := (pushTotal M α).mapAddHom.toIntLinearMap
  map_hom _ := fun _ => rfl
  map_comp α := fun f g => (pushTotal M α).map_comp f g
  map_mem _ := fun h => TotalDG.functor_map_mem _ h
  map_d _ := fun f => TotalDG.functor_map_d _ f
  map_refl f := pushTotal_refl_map M f
  map_trans β α := fun f => pushTotal_trans_map M β α f

/-- Morphisms between sections of complexes are homotopic exactly when they are joined by homotopies
at every `[n]` that are compatible with the structure morphisms. -/
theorem homotopic_complexAction_iff {s t : M.complexes.Section} (f g : s ⟶ t) :
    (complexAction M).Homotopic ((sectionFunctor M).map f) ((sectionFunctor M).map g) ↔
      ∃ H : ∀ n, Homotopy (f.app n) (g.app n), ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1))
        (i j : ℤ), (M.push α).map ((H n).hom i j) ≫ (t.str α).f j =
          (s.str α).f i ≫ (H m).hom i j :=
  (exists_congr fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun _ => eq_comm).trans (exists_homotopy_iff M f g).symm

/-- On complexes of sections with quasi-isomorphic structure morphisms this is the relation of
homotopy that defines the category `Ktot⁺`. -/
theorem homotopic_ctotPlus_iff {s t : M.CtotPlus} (f g : s ⟶ t) :
    (complexAction M).Homotopic ((sectionFunctor M).map f.hom) ((sectionFunctor M).map g.hom) ↔
      M.homotopic f g :=
  homotopic_complexAction_iff M f.hom g.hom

/-- The functor from `Ktot⁺` to the homotopy category of sections. -/
noncomputable def ofKtotPlus : M.KtotPlus ⥤ (complexAction M).Ksec :=
  CategoryTheory.Quotient.lift _ (M.ctotPlus.ι ⋙ sectionFunctor M ⋙ toKsec _) fun _ _ f g h =>
    CategoryTheory.Quotient.sound _ ((homotopic_ctotPlus_iff M f g).2 h)

/-- `Ktot⁺` is a full subcategory of the homotopy category of sections: the functor is faithful. -/
theorem faithful_ofKtotPlus : (ofKtotPlus M).Faithful := by
  refine ⟨fun {s t} f g h => ?_⟩
  obtain ⟨f, rfl⟩ := (Quotient.functor M.homotopic).map_surjective f
  obtain ⟨g, rfl⟩ := (Quotient.functor M.homotopic).map_surjective g
  exact CategoryTheory.Quotient.sound _
    ((homotopic_ctotPlus_iff M f g).1 ((toKsec_map_eq_iff _ _ _).1 h))

/-- `Ktot⁺` is a full subcategory of the homotopy category of sections: the functor is full. -/
theorem full_ofKtotPlus : (ofKtotPlus M).Full := by
  refine ⟨fun {s t} f => ?_⟩
  obtain ⟨f, rfl⟩ := (M.ctotPlus.ι ⋙ sectionFunctor M ⋙ toKsec (complexAction M)).map_surjective
    (X := s.as) (Y := t.as) f
  exact ⟨(Quotient.functor M.homotopic).map f, rfl⟩

end Complexes

section Constant

variable {R : Type w} [CommRing R] (D : Type u) [Category.{v} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D]

/-- The constant family on a differential graded category `D`: every push-forward is the
identity. -/
def constant : CofiberedOverDelta fun _ => ZeroCycleCategory D where
  push _ := 𝟭 _
  pushComp _ _ := (Functor.leftUnitor _).symm
  pushId _ := Iso.refl _

/-- The identifications of the constant family are identities, so they are coherent. -/
theorem isCoherent_constant : (constant D).IsCoherent :=
  ⟨by intros; rfl, by intros; exact Category.comp_id _, by intros; exact Category.comp_id _⟩

/-- The constant family on `D` as a family of differential graded categories. -/
def constantAction : (constant D).HomAction where
  coherent := isCoherent_constant D
  map _ := LinearMap.id
  map_hom _ := fun _ => rfl
  map_comp _ := fun _ _ => rfl
  map_mem _ := id
  map_d _ := fun _ => rfl
  map_refl f := (Category.comp_id f).trans (Category.id_comp f).symm
  map_trans _ _ := fun f => (Category.comp_id f).trans (Category.id_comp f).symm

variable {D}

/-- Whatever extension of the push-forwards to the morphisms of all degrees makes the constant
family a family of differential graded categories, the push-forward along an identity fixes every
morphism. -/
theorem constant_map_refl (A : (constant D).HomAction) (n : ℕ) {X Y : ZeroCycleCategory D}
    (f : X.obj ⟶ Y.obj) : A.map (n := n) (RelEmbedding.refl (· ≤ ·)) f = f :=
  (Category.comp_id _).symm.trans ((A.map_refl f).trans (Category.id_comp f))

end Constant

section Koszul

variable {R : Type u} [CommRing R] (c : R)

/-- The object of the Koszul category of `c`, as an object of its category of closed morphisms of
degree zero. -/
abbrev point : ZeroCycleCategory (KoszulDG c) := ⟨.star⟩

/-- A scalar as a closed morphism of degree zero of the Koszul category of `c`. -/
def scalar (r : R) : point c ⟶ point c :=
  ⟨((r, 0) : R × R), (KoszulDG.closedDegZero_iff c _).2 rfl⟩

/-- Scalars are composed by their product. -/
theorem scalar_comp (r r' : R) : scalar c r ≫ scalar c r' = scalar c (r * r') :=
  WideSubcategory.hom_ext _ (Prod.ext rfl (by simp [KoszulDG.mul, scalar]))

/-- The scalar `1` is the identity. -/
theorem scalar_one : scalar c 1 = 𝟙 (point c) := rfl

/-- The section of the constant family on the Koszul category of `c` whose structure morphisms
along the injections `[n] → [m]` are the scalars `a n m`. -/
def line (a : ℕ → ℕ → R) (h₀ : ∀ n, a n n = 1)
    (h : ∀ l n m, l ≤ n → n ≤ m → a l m = a l n * a n m) :
    (constant (KoszulDG c)).Section where
  obj _ := point c
  str {n m} _ := scalar c (a n m)
  str_trans {l n m} β α := by
    have hβ : l ≤ n := by simpa using Fintype.card_le_of_embedding β.toEmbedding
    have hα : n ≤ m := by simpa using Fintype.card_le_of_embedding α.toEmbedding
    rw [h l n m hβ hα, ← scalar_comp]
    exact (Category.id_comp _).symm
  str_refl n := by
    rw [h₀]
    rfl

variable {c} {a a' : ℕ → ℕ → R} {h₀ : ∀ n, a n n = 1} {h₀' : ∀ n, a' n n = 1}
  {h : ∀ l n m, l ≤ n → n ≤ m → a l m = a l n * a n m}
  {h' : ∀ l n m, l ≤ n → n ≤ m → a' l m = a' l n * a' n m}

/-- The morphism between two such sections given by the scalars `x n`. -/
def lineHom (x : ℕ → R) (hx : ∀ n m, n ≤ m → x n * a' n m = a n m * x m) :
    line c a h₀ h ⟶ line c a' h₀' h' where
  app n := scalar c (x n)
  comm {n m} α := (scalar_comp c _ _).trans ((congrArg (scalar c) (hx n m (by
    simpa using Fintype.card_le_of_embedding α.toEmbedding))).trans (scalar_comp c _ _).symm)

/-- Two morphisms `x`, `y` between such sections are homotopic exactly when the differences
`x n - y n` are multiples `c * b n` whose factors `b n` form a morphism of sections again. -/
theorem homotopic_lineHom_iff (x y : ℕ → R) (hx : ∀ n m, n ≤ m → x n * a' n m = a n m * x m)
    (hy : ∀ n m, n ≤ m → y n * a' n m = a n m * y m) :
    (constantAction (KoszulDG c)).Homotopic
        (lineHom (h₀ := h₀) (h₀' := h₀') (h := h) (h' := h') x hx) (lineHom y hy) ↔
      ∃ b : ℕ → R, (∀ n, c * b n = x n - y n) ∧ ∀ n m, n ≤ m → b n * a' n m = a n m * b m := by
  constructor
  · rintro ⟨k, hk, e, hc⟩
    refine ⟨fun n => (k n).2, fun n => congrArg Prod.fst (e n), fun n m hnm => ?_⟩
    have := congrArg Prod.snd (hc (Fin.castLEOrderEmb (by omega : n + 1 ≤ m + 1)))
    change (k n).1 * 0 + (k n).2 * a' n m = a n m * (k m).2 + 0 * (k m).1 at this
    rwa [mul_zero, zero_add, zero_mul, add_zero] at this
  · rintro ⟨b, hb, hc⟩
    refine ⟨fun n => ((0, b n) : R × R), fun n => KoszulDG.eps_mem_deg (b n),
      fun n => Prod.ext (hb n) (sub_zero (0 : R)).symm, fun {n m} α => ?_⟩
    have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding α.toEmbedding
    refine Prod.ext ?_ ?_
    · change 0 * a' n m = a n m * 0
      rw [zero_mul, mul_zero]
    · change 0 * 0 + b n * a' n m = a n m * b m + 0 * 0
      rw [mul_zero, zero_add, add_zero, hc n m hnm]

/-- The constant section of the constant family on the Koszul category of `c`. -/
def constantLine (c : R) : (constant (KoszulDG c)).Section :=
  line c (fun _ _ => 1) (fun _ => rfl) fun _ _ _ _ _ => (one_mul 1).symm

/-- Two scalars `x`, `y`, as endomorphisms of the constant section, agree in the homotopy category
exactly when `c` divides `x - y`. -/
theorem scalar_eq_iff (x y : R) :
    (toKsec (constantAction (KoszulDG c))).map
        (lineHom (fun _ => x) fun _ _ _ => (mul_comm _ _) : constantLine c ⟶ constantLine c) =
      (toKsec (constantAction (KoszulDG c))).map
        (lineHom (fun _ => y) fun _ _ _ => (mul_comm _ _)) ↔ c ∣ x - y := by
  rw [toKsec_map_eq_iff]
  refine (homotopic_lineHom_iff _ _ _ _).trans ⟨fun ⟨b, hb, _⟩ => ⟨b 0, (hb 0).symm⟩, ?_⟩
  rintro ⟨b, hb⟩
  exact ⟨fun _ => b, fun _ => hb.symm, fun _ _ _ => mul_comm _ _⟩

/-- A homotopy of morphisms of sections is more than a homotopy at every `[n]`: over `ℤ/4` and for
`c = 2` there are two morphisms of sections that are homotopic at every `[n]` but not homotopic. -/
theorem exists_homotopic_at_each_not_homotopic :
    ∃ (s t : (constant (KoszulDG (2 : ZMod 4))).Section) (f g : s ⟶ t),
      (∀ n, zeroBoundaryRel (KoszulDG (2 : ZMod 4)) (f.app n) (g.app n)) ∧
        ¬ (constantAction (KoszulDG (2 : ZMod 4))).Homotopic f g := by
  have h2 : ∀ k : ℕ, (2 : ZMod 4) * 2 ^ (k + 1) = 0 := fun k => by
    rw [pow_succ', ← mul_assoc, show (2 : ZMod 4) * 2 = 0 from rfl, zero_mul]
  have hx : ∀ n m : ℕ, n ≤ m → (2 : ZMod 4) * 2 ^ (m - n) = (if n = m then 1 else 0) * 2 := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    cases k with
    | zero => simp
    | succ k => rw [if_neg (by omega), zero_mul, Nat.add_sub_cancel_left, h2]
  refine ⟨line _ (fun n m => if n = m then 1 else 0) (fun _ => if_pos rfl) (fun l n m hl hn => ?_),
    line _ (fun n m => 2 ^ (m - n)) (fun n => by simp) (fun l n m hl hn => ?_),
    lineHom (fun _ => 2) hx, lineHom (fun _ => 0) (fun _ _ _ => by simp), fun n => ?_, fun H => ?_⟩
  · split_ifs <;> first | omega | simp
  · rw [← pow_add]
    congr 1
    omega
  · exact (KoszulDG.zeroBoundaryRel_iff _ _ _).2 ⟨1, (mul_one 2).trans (sub_zero 2).symm⟩
  · obtain ⟨b, hb, hc⟩ := (homotopic_lineHom_iff _ _ _ _).1 H
    have h₁ := hb 0
    have h₂ := hc 0 1 (by omega)
    simp only [sub_zero, if_neg (show ¬ (0 : ℕ) = 1 by omega), zero_mul, tsub_zero,
      pow_one] at h₁ h₂
    rw [mul_comm, h₂] at h₁
    exact absurd h₁ (by decide)

end Koszul

end ComplementaryLemmas.DerivedSectionsSanity
