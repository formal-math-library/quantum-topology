import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleConerve

/-!
# Points over Čech conerves

For a prestack in groupoids in which morphisms and cosimplicial points descend along étale
coverings, the points over an augmented Čech conerve are the cosimplicial points over the conerve.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.HasHomDescent`, `HasEffectiveDescent`.
* `DerivedGeometry.ClassicalPrestack.exists_conerveExtension`.
* `DerivedGeometry.ClassicalPrestack.existsUnique_conerveHom`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (P : ClassicalPrestack k)

/-- Morphisms of points descend along faithfully flat maps. -/
def HasHomDescent : Prop :=
  ∀ ⦃a b c d : P.obj⦄ (j : b ⟶ c) (q₀ q₁ : c ⟶ d),
    (P.p.map j).hom.toRingHom.FaithfullyFlat → j ≫ q₀ = j ≫ q₁ →
    (∀ (T : CommAlgCat.{u} k) (g₀ g₁ : P.p.obj c ⟶ T), P.p.map j ≫ g₀ = P.p.map j ≫ g₁ →
      ∃ h : P.p.obj d ⟶ T, P.p.map q₀ ≫ h = g₀ ∧ P.p.map q₁ ≫ h = g₁) →
    ∀ (g : a ⟶ c), g ≫ q₀ = g ≫ q₁ → ∀ w : P.p.obj a ⟶ P.p.obj b, P.p.map g = w ≫ P.p.map j →
      ∃! m : a ⟶ b, P.p.map m = w ∧ m ≫ j = g

/-- Cosimplicial points over the conerve of an étale covering come from points of its base. -/
def HasEffectiveDescent : Prop :=
  ∀ (t : SimplexCategory ⥤ P.obj) (R : CommAlgCat.{u} k) (ε : R ⟶ P.p.obj (t.obj ⦋0⦌)),
    ε.hom.toRingHom.Etale → ε.hom.toRingHom.FaithfullyFlat →
    ε ≫ P.p.map (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) =
      ε ≫ P.p.map (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) →
    (∀ (n : ℕ) (C : CommAlgCat.{u} k) (g : Fin (n + 1) → (P.p.obj (t.obj ⦋0⦌) ⟶ C)),
      (∀ i j, ε ≫ g i = ε ≫ g j) → ∃! h : P.p.obj (t.obj ⦋n⦌) ⟶ C,
        ∀ i, P.p.map (t.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i) →
    ∃ (a : P.obj) (j : a ⟶ t.obj ⦋0⦌) (q : P.p.obj a = R),
      P.p.map j = eqToHom q ≫ ε ∧
        j ≫ t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
          j ≫ t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)

variable {P}

/-- The map from the augmentation to a term. -/
abbrev toTerm (n : SimplexCategory) :
    (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.incl.obj n :=
  WithInitial.starInitial.to _

/-- The maps from the augmentation commute with those of the conerve. -/
theorem toTerm_comp {n m : SimplexCategory} (f : n ⟶ m) :
    toTerm n ≫ WithInitial.incl.map f = toTerm m :=
  WithInitial.starInitial.hom_ext _ _

/-- **Cosimplicial points over a conerve extend to its augmentation.** -/
theorem exists_conerveExtension (he : P.HasEffectiveDescent)
    {F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k} (hF : IsEtaleConerve F)
    (t : SimplexCategory ⥤ P.obj) (ht : t ⋙ P.p = WithInitial.incl ⋙ F) :
    ∃ s : AugmentedSimplexCategory ⥤ P.obj, WithInitial.incl ⋙ s = t ∧ s ⋙ P.p = F := by
  have ho : ∀ n, F.obj (WithInitial.incl.obj n) = P.p.obj (t.obj n) :=
    fun n ↦ (Functor.congr_obj ht n).symm
  have hm : ∀ {n m : SimplexCategory} (f : n ⟶ m), P.p.map (t.map f) =
      eqToHom (ho n).symm ≫ F.map (WithInitial.incl.map f) ≫ eqToHom (ho m) :=
    fun f ↦ Functor.congr_hom ht f
  let ε : F.obj WithInitial.star ⟶ P.p.obj (t.obj ⦋0⦌) :=
    F.map (toTerm ⦋0⦌) ≫ eqToHom (ho ⦋0⦌)
  have hdesc : ∀ (n : ℕ) (C : CommAlgCat.{u} k)
      (g : Fin (n + 1) → (F.obj (WithInitial.incl.obj ⦋0⦌) ⟶ C)),
      (∀ i j, F.map (toTerm ⦋0⦌) ≫ g i = F.map (toTerm ⦋0⦌) ≫ g j) →
      ∃! h : F.obj (WithInitial.incl.obj ⦋n⦌) ⟶ C,
        ∀ i, F.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i :=
    hF.existsUnique_desc
  have hε : ∀ (n : SimplexCategory) (i : Fin (n.len + 1)),
      ε ≫ P.p.map (t.map (SimplexCategory.const ⦋0⦌ n i)) =
        F.map (toTerm n) ≫ eqToHom (ho n) := fun n i ↦ by
    rw [hm, ← toTerm_comp (SimplexCategory.const ⦋0⦌ n i), F.map_comp]
    simp [ε]
  have hbij : Function.Bijective (eqToHom (ho ⦋0⦌)).hom :=
    ConcreteCategory.bijective_of_isIso (eqToHom (ho ⦋0⦌))
  obtain ⟨a, j, q, hj, hv⟩ := he t (F.obj WithInitial.star) ε
    (RingHom.Etale.stableUnderComposition _ _ hF.etale (RingHom.Etale.of_bijective hbij))
    (RingHom.FaithfullyFlat.stableUnderComposition _ _ hF.faithfullyFlat
      (RingHom.FaithfullyFlat.of_bijective hbij))
    ((hε ⦋1⦌ 0).trans (hε ⦋1⦌ 1).symm) fun n C g hg ↦ by
      obtain ⟨h, hh, hu⟩ := hdesc n C (fun i ↦ eqToHom (ho ⦋0⦌) ≫ g i) fun i l ↦ by
        simpa [ε] using hg i l
      refine ⟨eqToHom (ho ⦋n⦌).symm ≫ h, fun i ↦ ?_, fun h' hh' ↦ ?_⟩
      · rw [hm]
        simp [hh i]
      · rw [← hu (eqToHom (ho ⦋n⦌) ≫ h') fun i ↦ by rw [← hh' i, hm]; simp]
        simp
  have hall : ∀ (n : SimplexCategory) (i : Fin (n.len + 1)),
      j ≫ t.map (SimplexCategory.const ⦋0⦌ n i) = j ≫ t.map (SimplexCategory.const ⦋0⦌ n 0) := by
    intro n i
    have h := congrArg (· ≫ t.map (SimplexCategory.mkOfLe (0 : Fin (n.len + 1)) i (Fin.zero_le _)))
      hv
    simp only [Category.assoc, ← t.map_comp] at h
    exact h.symm
  let s : AugmentedSimplexCategory ⥤ P.obj :=
    WithInitial.lift t (fun n ↦ j ≫ t.map (SimplexCategory.const ⦋0⦌ n 0)) fun n m f ↦ by
      rw [Category.assoc, ← t.map_comp]
      exact hall m (f.toOrderHom 0)
  have hs₀ : ∀ n, s.map (toTerm n) = j ≫ t.map (SimplexCategory.const ⦋0⦌ n 0) := fun _ ↦ rfl
  refine ⟨s, rfl, CategoryTheory.Functor.ext (fun x => by
    cases x with
    | star => exact q
    | of n => exact (ho n).symm) ?_⟩
  rintro (n | _) (m | _) f
  · obtain ⟨f, rfl⟩ : ∃ g, WithInitial.incl.map g = f := ⟨WithInitial.down f, rfl⟩
    exact hm f
  · exact (WithInitial.false_of_to_star f).elim
  · obtain rfl : f = toTerm m := WithInitial.starInitial.hom_ext _ _
    show P.p.map (s.map (toTerm m)) = _
    rw [hs₀]
    refine (P.p.map_comp j _).trans ?_
    rw [hj, Category.assoc]
    exact congrArg (eqToHom q ≫ ·) (hε m 0)
  · obtain rfl : f = 𝟙 _ := WithInitial.starInitial.hom_ext _ _
    simp

/-- **Maps of cosimplicial points over a conerve extend uniquely to its augmentation.** -/
theorem existsUnique_conerveHom (hh : P.HasHomDescent)
    {F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k} (hF : IsEtaleConerve F)
    (s s' : AugmentedSimplexCategory ⥤ P.obj) (hs : s ⋙ P.p = F) (hs' : s' ⋙ P.p = F)
    (φ : WithInitial.incl ⋙ s ⟶ WithInitial.incl ⋙ s')
    (hφ : ∀ n, P.p.map (φ.app n) =
      eqToHom (Functor.congr_obj (hs.trans hs'.symm) (WithInitial.incl.obj n))) :
    ∃! ψ : s ⟶ s', (∀ x, P.p.map (ψ.app x) = eqToHom (Functor.congr_obj (hs.trans hs'.symm) x)) ∧
      Functor.whiskerLeft WithInitial.incl ψ = φ := by
  subst hs'
  let v : Fin 2 → ((⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) := SimplexCategory.const ⦋0⦌ ⦋1⦌
  have hv : ∀ i, toTerm ⦋0⦌ ≫ WithInitial.incl.map (v i) = toTerm ⦋1⦌ := fun i ↦ toTerm_comp _
  have hj : s'.map (toTerm ⦋0⦌) ≫ s'.map (WithInitial.incl.map (v 0)) =
      s'.map (toTerm ⦋0⦌) ≫ s'.map (WithInitial.incl.map (v 1)) := by
    rw [← s'.map_comp, ← s'.map_comp, hv, hv]
  have hg : ∀ n (f : (⦋0⦌ : SimplexCategory) ⟶ n),
      (s.map (toTerm ⦋0⦌) ≫ φ.app ⦋0⦌) ≫ s'.map (WithInitial.incl.map f) =
        s.map (toTerm n) ≫ φ.app n := fun n f ↦ by
    rw [← toTerm_comp f, s.map_comp, Category.assoc, Category.assoc]
    exact congrArg (s.map (toTerm ⦋0⦌) ≫ ·) (φ.naturality f).symm
  obtain ⟨m, ⟨hm₁, hm₂⟩, hmu⟩ := hh (s'.map (toTerm ⦋0⦌)) (s'.map (WithInitial.incl.map (v 0)))
    (s'.map (WithInitial.incl.map (v 1))) hF.faithfullyFlat hj
    (fun T g₀ g₁ h ↦ by
      obtain ⟨l, hl, -⟩ := hF.existsUnique_desc 1 T ![g₀, g₁] fun i j ↦ by
        fin_cases i <;> fin_cases j
        exacts [rfl, h, h.symm, rfl]
      exact ⟨l, hl 0, hl 1⟩)
    (s.map (toTerm ⦋0⦌) ≫ φ.app ⦋0⦌) ((hg _ _).trans (hg _ _).symm)
    (eqToHom (Functor.congr_obj hs WithInitial.star)) (by
      rw [P.p.map_comp, hφ, show P.p.map (s.map (toTerm ⦋0⦌)) = _ from
        Functor.congr_hom hs (toTerm ⦋0⦌)]
      simp)
  let ψ : s ⟶ s' :=
    { app := fun x => match x with
        | WithInitial.star => m
        | WithInitial.of n => φ.app n
      naturality := by
        rintro (n | _) (l | _) f
        · exact φ.naturality (WithInitial.down f)
        · exact (WithInitial.false_of_to_star f).elim
        · obtain rfl : f = toTerm l := WithInitial.starInitial.hom_ext _ _
          show s.map (toTerm l) ≫ φ.app l = m ≫ s'.map (toTerm l)
          rw [← hg l (SimplexCategory.const ⦋0⦌ l 0), ← hm₂, Category.assoc, ← s'.map_comp,
            toTerm_comp]
        · obtain rfl : f = 𝟙 _ := WithInitial.starInitial.hom_ext _ _
          simp }
  refine ⟨ψ, ⟨fun x => ?_, rfl⟩, ?_⟩
  · cases x with
    | star => exact hm₁
    | of n => exact hφ n
  rintro ψ' ⟨h₁, h₂⟩
  have hn : ∀ n, ψ'.app (WithInitial.incl.obj n) = φ.app n := fun n ↦ congr_app h₂ n
  refine NatTrans.ext (funext fun x => ?_)
  cases x with
  | star =>
    refine hmu _ ⟨h₁ _, ?_⟩
    rw [← hn]
    exact (ψ'.naturality (toTerm ⦋0⦌)).symm
  | of n => exact hn n

end DerivedGeometry.ClassicalPrestack
