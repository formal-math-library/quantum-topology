import Canon.HigherCat.Truncation
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationHoCat
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerve
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.IsoNerveSegal
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The Segal conditions for the nerve of a category with ordered hom-sets

Chains in an order glue strictly, and by antisymmetry an invertible chain is constant, so that
restricting invertible chains to one entry is an isofibration and an equivalence onto the
invertible morphisms.  So the nerve of a category with ordered hom-sets is a 2-fold Segal space,
and a functor on Segal's category with values in such categories satisfying Segal's condition,
for morphisms and their order, gives a symmetric monoidal one.

## Main results

* `CobordismProgram.HalfDualizableTarget.isNFoldSegal_orderedNerve`
* `CobordismProgram.HalfDualizableTarget.isSymmetricMonoidal_orderedNerve`
* `CobordismProgram.HalfDualizableTarget.isEquivalence_pi_chainMap`
* `CobordismProgram.HalfDualizableTarget.orderedNerveTruncationIso`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismProgram.HalfDualizableTarget

variable {C : OrderedCat} {b : SimplexCategory}

/-! ### Invertible chains -/

section Chains

/-- The entries of a chain. -/
abbrev entries {X Y : ChainCat C b} (f : X ⟶ Y) : Fin (b.len + 1) →o (X.obj ⟶ Y.obj) := f

/-- An invertible chain is constant. -/
theorem entries_eq_of_isIso {X Y : ChainCat C b} (f : X ⟶ Y) [IsIso f]
    (t t' : Fin (b.len + 1)) : entries f t = entries f t' := by
  wlog h : t ≤ t' generalizing t t'
  · exact (this t' t (le_of_not_ge h)).symm
  refine le_antisymm ((entries f).mono h) ?_
  have h₁ : ∀ s, entries f s ≫ entries (inv f) s = 𝟙 _ := fun s =>
    congrArg (fun g => entries g s) (IsIso.hom_inv_id f)
  have h₂ : ∀ s, entries (inv f) s ≫ entries f s = 𝟙 _ := fun s =>
    congrArg (fun g => entries g s) (IsIso.inv_hom_id f)
  calc entries f t' = entries f t ≫ entries (inv f) t ≫ entries f t' := by
        rw [← Category.assoc, h₁, Category.id_comp]
    _ ≤ entries f t ≫ entries (inv f) t' ≫ entries f t' :=
        C.comp_le le_rfl (C.comp_le ((entries (inv f)).mono h) le_rfl)
    _ = entries f t := by rw [h₂, Category.comp_id]

/-- The constant chain of an isomorphism. -/
def constIso {X Y : ChainCat C b} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := OrderHom.const _ e.hom
  inv := OrderHom.const _ e.inv
  hom_inv_id := ChainCat.hom_ext fun _ => e.hom_inv_id
  inv_hom_id := ChainCat.hom_ext fun _ => e.inv_hom_id

/-- A chain which is constant at an isomorphism is invertible. -/
theorem isIso_of_entries {X Y : ChainCat C b} (f : X ⟶ Y) (t : Fin (b.len + 1))
    [IsIso (entries f t)] (h : ∀ t', entries f t' = entries f t) : IsIso f := by
  have e : f = (constIso (asIso (entries f t))).hom := ChainCat.hom_ext h
  exact e ▸ inferInstance

/-- Two functors to chains with the same entries are equal. -/
theorem ChainCat.functor_ext {J : Type*} [Category J] {F G : J ⥤ ChainCat C b}
    (h : ∀ t, F ⋙ ChainCat.eval C b t = G ⋙ ChainCat.eval C b t) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => ChainCat.ext (Functor.congr_obj (h 0) X))
    (fun X Y f => ChainCat.hom_ext fun t => ?_)
  change (ChainCat.eval C b t).map (F.map f) = (ChainCat.eval C b t).map (_ ≫ G.map f ≫ _)
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom (h t) f

end Chains

/-! ### Chains glue -/

section Glue

variable (C) (m n : ℕ)

/-- The restriction of chains to the first half. -/
abbrev restrictLeft : ChainCat C ⦋m + n⦌ ⥤ ChainCat C ⦋m⦌ :=
  ChainCat.restrict C (SimplexCategory.subinterval (n := m + n) 0 m (by omega))

/-- The restriction of chains to the second half. -/
abbrev restrictRight : ChainCat C ⦋m + n⦌ ⥤ ChainCat C ⦋n⦌ :=
  ChainCat.restrict C (SimplexCategory.subinterval (n := m + n) m n le_rfl)

variable {C m n} {J : Type*} [Category J]

/-- Functors to chains of the two halves which agree in between glue. -/
theorem exists_glue (F : J ⥤ ChainCat C ⦋m⦌) (G : J ⥤ ChainCat C ⦋n⦌)
    (h : F ⋙ ChainCat.eval C ⦋m⦌ (Fin.last m) = G ⋙ ChainCat.eval C ⦋n⦌ 0) :
    ∃ H : J ⥤ ChainCat C ⦋m + n⦌, H ⋙ restrictLeft C m n = F ∧ H ⋙ restrictRight C m n = G := by
  have hobj : ∀ X, (F.obj X).obj = (G.obj X).obj := fun X => Functor.congr_obj h X
  have hmap : ∀ {X Y : J} (f : X ⟶ Y), entries (F.map f) (Fin.last m) =
      eqToHom (hobj X) ≫ entries (G.map f) 0 ≫ eqToHom (hobj Y).symm :=
    fun f => Functor.congr_hom h f
  let e : ∀ {X Y : J} (_ : X ⟶ Y), Fin (m + n + 1) → ((F.obj X).obj ⟶ (F.obj Y).obj) :=
    fun {X Y} f t => if ht : t.1 ≤ m then entries (F.map f) ⟨t.1, Nat.lt_succ_of_le ht⟩
      else eqToHom (hobj X) ≫
        entries (G.map f) ⟨t.1 - m, show t.1 - m < n + 1 by omega⟩ ≫ eqToHom (hobj Y).symm
  have mono : ∀ {X Y : J} (f : X ⟶ Y), Monotone (e f) := fun {X Y} f t t' htt => by
    simp only [e]
    have htt' : t.1 ≤ t'.1 := htt
    split_ifs with h₁ h₂ h₂
    · exact (entries (F.map f)).mono htt
    · refine le_trans ((entries (F.map f)).mono (Fin.le_last _)) ?_
      rw [hmap]
      exact C.comp_le le_rfl (C.comp_le ((entries (G.map f)).mono (Fin.zero_le _)) le_rfl)
    · omega
    · exact C.comp_le le_rfl (C.comp_le ((entries (G.map f)).mono
        (show t.1 - m ≤ t'.1 - m by omega)) le_rfl)
  have hid : ∀ (X : J) (t : Fin (m + n + 1)), e (𝟙 X) t = 𝟙 _ := fun X t => by
    have hF : ∀ s, entries (F.map (𝟙 X)) s = 𝟙 _ := fun s =>
      congrArg (fun g => entries g s) (F.map_id X)
    have hG : ∀ s, entries (G.map (𝟙 X)) s = 𝟙 _ := fun s =>
      congrArg (fun g => entries g s) (G.map_id X)
    simp only [e]
    split_ifs
    · exact hF _
    · rw [hG]
      simp
  have hcomp : ∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Fin (m + n + 1)),
      e (f ≫ g) t = e f t ≫ e g t := fun {X Y Z} f g t => by
    have hF : ∀ s, entries (F.map (f ≫ g)) s = entries (F.map f) s ≫ entries (F.map g) s :=
      fun s => congrArg (fun g => entries g s) (F.map_comp f g)
    have hG : ∀ s, entries (G.map (f ≫ g)) s = entries (G.map f) s ≫ entries (G.map g) s :=
      fun s => congrArg (fun g => entries g s) (G.map_comp f g)
    simp only [e]
    split_ifs
    · exact hF _
    · rw [hG]
      simp [Category.assoc]
  let H : J ⥤ ChainCat C ⦋m + n⦌ :=
    { obj := fun X => ⟨(F.obj X).obj⟩
      map := fun f => ⟨e f, mono f⟩
      map_id := fun X => ChainCat.hom_ext (hid X)
      map_comp := fun f g => ChainCat.hom_ext (hcomp f g) }
  refine ⟨H, ChainCat.functor_ext fun (t : Fin (m + 1)) => ?_,
    ChainCat.functor_ext fun (t : Fin (n + 1)) => ?_⟩
  · refine CategoryTheory.Functor.ext (fun X => rfl) fun X Y f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change e f ⟨t.1 + 0, by omega⟩ = entries (F.map f) t
    simp [e, Nat.le_of_lt_succ t.isLt]
  · refine CategoryTheory.Functor.ext hobj fun X Y f => ?_
    change e f ⟨t.1 + m, by omega⟩ = _
    simp only [e]
    split_ifs with ht
    · obtain rfl : t = 0 := Fin.ext (show t.1 = 0 by omega)
      refine Eq.trans ?_ (hmap f)
      exact congrArg (entries (F.map f)) (Fin.ext (by simp))
    · simp only [Nat.add_sub_cancel]
      rfl

/-- The halves of a functor to chains determine it. -/
theorem glue_ext {H H' : J ⥤ ChainCat C ⦋m + n⦌}
    (h₁ : H ⋙ restrictLeft C m n = H' ⋙ restrictLeft C m n)
    (h₂ : H ⋙ restrictRight C m n = H' ⋙ restrictRight C m n) : H = H' := by
  refine ChainCat.functor_ext fun (t : Fin (m + n + 1)) => ?_
  have hn : (⦋n⦌ : SimplexCategory).len = n := rfl
  have hmn : (⦋m + n⦌ : SimplexCategory).len = m + n := rfl
  by_cases ht : t.1 ≤ m
  · have e : t = ⟨t.1 + 0, by omega⟩ := Fin.ext (Nat.add_zero _).symm
    rw [e]
    exact congrArg (fun K => K ⋙ ChainCat.eval C ⦋m⦌ ⟨t.1, Nat.lt_succ_of_le ht⟩) h₁
  · have hlt : t.1 < m + n + 1 := t.isLt
    have e : t = ⟨t.1 - m + m, by omega⟩ := Fin.ext (show t.1 = t.1 - m + m by omega)
    rw [e]
    exact congrArg (fun K => K ⋙ ChainCat.eval C ⦋n⦌ ⟨t.1 - m, by omega⟩) h₂

/-- A chain with invertible halves is invertible. -/
theorem isIso_of_restrict {X Y : ChainCat C ⦋m + n⦌} (f : X ⟶ Y)
    [IsIso ((restrictLeft C m n).map f)] [IsIso ((restrictRight C m n).map f)] : IsIso f := by
  have h₀ : IsIso (entries f ⟨0, by omega⟩) :=
    inferInstanceAs (IsIso ((ChainCat.eval C ⦋m⦌ 0).map ((restrictLeft C m n).map f)))
  have hn : (⦋n⦌ : SimplexCategory).len = n := rfl
  have hmn : (⦋m + n⦌ : SimplexCategory).len = m + n := rfl
  have key : ∀ t : Fin (m + n + 1), entries f t = entries f ⟨0, by omega⟩ := fun t => by
    by_cases ht : t.1 ≤ m
    · exact entries_eq_of_isIso ((restrictLeft C m n).map f) ⟨t.1, Nat.lt_succ_of_le ht⟩ 0
    · have hlt : t.1 < m + n + 1 := t.isLt
      have e₁ : entries f ⟨t.1 - m + m, by omega⟩ = entries f ⟨0 + m, by omega⟩ :=
        entries_eq_of_isIso ((restrictRight C m n).map f) ⟨t.1 - m, by omega⟩ 0
      have e₂ : entries f ⟨m + 0, by omega⟩ = entries f ⟨0 + 0, by omega⟩ :=
        entries_eq_of_isIso ((restrictLeft C m n).map f) (Fin.last m) 0
      simp only [Nat.sub_add_cancel (Nat.le_of_not_le ht), Nat.zero_add, Nat.add_zero] at e₁ e₂
      exact e₁.trans e₂
  exact isIso_of_entries f _ key

end Glue

/-! ### The Segal conditions -/

section Segal

variable (C) (a : ℕ)

/-- The restriction of invertible sequences of chains along a map of simplices. -/
abbrev sequenceRestrict {b b' : SimplexCategory} (θ : b' ⟶ b) :
    Core (Fin (a + 1) ⥤ ChainCat C b) ⥤ Core (Fin (a + 1) ⥤ ChainCat C b') :=
  ((Functor.whiskeringRight (Fin (a + 1)) _ _).obj (ChainCat.restrict C θ)).core

/-- An isomorphism out of an entry of a sequence of chains is the entry of one out of the
sequence. -/
theorem exists_lift_sequenceRestrict (t : Fin (b.len + 1))
    (e : Core (Fin (a + 1) ⥤ ChainCat C b)) (x : Core (Fin (a + 1) ⥤ ChainCat C ⦋0⦌))
    (β : (sequenceRestrict C a (SimplexCategory.const ⦋0⦌ b t)).obj e ⟶ x) :
    ∃ (e' : Core (Fin (a + 1) ⥤ ChainCat C b)) (ε : e ⟶ e')
      (h : (sequenceRestrict C a (SimplexCategory.const ⦋0⦌ b t)).obj e' = x),
      (sequenceRestrict C a (SimplexCategory.const ⦋0⦌ b t)).map ε = β ≫ eqToHom h.symm := by
  let R := ChainCat.restrict C (SimplexCategory.const ⦋0⦌ b t)
  let ι : ∀ j, e.of.obj j ≅ (⟨(x.of.obj j).obj⟩ : ChainCat C b) := fun j =>
    constIso ((ChainCat.eval C ⦋0⦌ 0).mapIso (β.iso.app j))
  let F' := e.of.copyObj (fun j => ⟨(x.of.obj j).obj⟩) ι
  have hι : ∀ j, R.map (ι j).hom = β.iso.hom.app j := fun j => ChainCat.hom_ext fun s => by
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hR : F' ⋙ R = x.of := CategoryTheory.Functor.ext (fun j => rfl) fun j j' f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    have hn : R.map (e.of.map f) ≫ β.iso.hom.app j' = β.iso.hom.app j ≫ x.of.map f :=
      β.iso.hom.naturality f
    change R.map ((ι j).inv ≫ e.of.map f ≫ (ι j').hom) = _
    refine ChainCat.hom_ext fun s => ?_
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hi : entries (β.iso.inv.app j) 0 ≫ entries (β.iso.hom.app j) 0 = 𝟙 _ :=
      congrArg (fun g => entries g 0) (β.iso.inv_hom_id_app j)
    refine (congrArg (entries (β.iso.inv.app j) 0 ≫ ·)
      (congrArg (fun g => entries g 0) hn)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ entries (x.of.map f) 0) hi).trans (Category.id_comp _)
  refine ⟨Core.mk F', ⟨e.of.isoCopyObj _ ι⟩, congrArg Core.mk hR, ?_⟩
  refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
  rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom, eqToHom_app]
  exact (hι j).trans (Category.comp_id _).symm

/-- Invertible sequences of chains glue. -/
theorem isPullback_nerveMap_sequenceRestrict (m n : ℕ) :
    IsPullback
      (nerveMap (sequenceRestrict C a
        (SimplexCategory.subinterval (n := m + n) 0 m (by omega))))
      (nerveMap (sequenceRestrict C a (SimplexCategory.subinterval (n := m + n) m n le_rfl)))
      (nerveMap (sequenceRestrict C a (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))))
      (nerveMap (sequenceRestrict C a (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))) := by
  have w : sequenceRestrict C a (SimplexCategory.subinterval (n := m + n) 0 m (by omega)) ⋙
      sequenceRestrict C a (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) =
      sequenceRestrict C a (SimplexCategory.subinterval (n := m + n) m n le_rfl) ⋙
        sequenceRestrict C a (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) := by
    exact congrArg (sequenceRestrict C a) (const_last_subinterval_eq m n (by omega) le_rfl)
  refine IsPullback.of_forall_isPullback_app (fun k => ?_)
  induction k using Opposite.rec with | _ k
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext A
    exact congrArg (fun S => (show Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋m + n⦌)
      from A) ⋙ S) w
  · rintro A A' ⟨h₁, h₂⟩
    let A₀ : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋m + n⦌) := A
    let A₀' : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋m + n⦌) := A'
    exact comp_core_inclusion_injective (Functor.uncurry_obj_injective (glue_ext
      (H := Functor.uncurry.obj (A₀ ⋙ Core.inclusion _))
      (H' := Functor.uncurry.obj (A₀' ⋙ Core.inclusion _))
      (congrArg (fun S : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋m⦌) =>
        Functor.uncurry.obj (S ⋙ Core.inclusion _)) h₁)
      (congrArg (fun S : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋n⦌) =>
        Functor.uncurry.obj (S ⋙ Core.inclusion _)) h₂)))
  · intro A₁ A₂ h
    let B₁ : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋m⦌) := A₁
    let B₂ : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋n⦌) := A₂
    obtain ⟨H, hH₁, hH₂⟩ := exists_glue (Functor.uncurry.obj (B₁ ⋙ Core.inclusion _))
      (Functor.uncurry.obj (B₂ ⋙ Core.inclusion _))
      (congrArg (fun S : Fin (k.len + 1) ⥤ Core (Fin (a + 1) ⥤ ChainCat C ⦋0⦌) =>
        Functor.uncurry.obj (S ⋙ Core.inclusion _) ⋙ ChainCat.eval C ⦋0⦌ 0) h)
    have e₁ : Functor.curry.obj (H ⋙ restrictLeft C m n) = B₁ ⋙ Core.inclusion _ := by
      rw [hH₁, Functor.curry_obj_uncurry_obj]
    have e₂ : Functor.curry.obj (H ⋙ restrictRight C m n) = B₂ ⋙ Core.inclusion _ := by
      rw [hH₂, Functor.curry_obj_uncurry_obj]
    have hiso : ∀ {i i' : Fin (k.len + 1)} (f : i ⟶ i'),
        IsIso ((Functor.curry.obj H).map f) := fun {i i'} f => by
      have hL : IsIso ((Functor.curry.obj (H ⋙ restrictLeft C m n)).map f) := by
        rw [Functor.congr_hom e₁ f]
        exact IsIso.comp_isIso' inferInstance
          (IsIso.comp_isIso' (Iso.isIso_hom (B₁.map f).iso) inferInstance)
      have hR : IsIso ((Functor.curry.obj (H ⋙ restrictRight C m n)).map f) := by
        rw [Functor.congr_hom e₂ f]
        exact IsIso.comp_isIso' inferInstance
          (IsIso.comp_isIso' (Iso.isIso_hom (B₂.map f).iso) inferInstance)
      have hj : ∀ j, IsIso (((Functor.curry.obj H).map f).app j) := fun j => by
        have : IsIso ((restrictLeft C m n).map (((Functor.curry.obj H).map f).app j)) :=
          inferInstanceAs (IsIso (((Functor.curry.obj (H ⋙ restrictLeft C m n)).map f).app j))
        have : IsIso ((restrictRight C m n).map (((Functor.curry.obj H).map f).app j)) :=
          inferInstanceAs (IsIso (((Functor.curry.obj (H ⋙ restrictRight C m n)).map f).app j))
        exact isIso_of_restrict _
      exact NatIso.isIso_of_isIso_app _
    exact ⟨liftCore (Functor.curry.obj H) hiso, comp_core_inclusion_injective e₁,
      comp_core_inclusion_injective e₂⟩

/-- In the direction of the 2-morphisms the nerve is a Segal space. -/
theorem isSegalSpace_slice_one (k : Fin 2 → SimplexCategory) :
    IsSegalSpace ((orderedNerve.obj C).slice 1 k) := by
  have hK : ∀ b : ℕ, SSet.KanComplex (((orderedNerve.obj C).slice 1 k) _⦋b⦌) :=
    fun b => kanComplex_nerve_of_groupoid (Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋b⦌))
  refine ⟨hK, fun m n => ?_⟩
  have sq : IsPullback _ _ _ _ := isPullback_nerveMap_sequenceRestrict C (k 0).len m n
  have : SSet.KanComplex (nerve (Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋m⦌))) := hK m
  have : SSet.KanComplex (nerve (Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋n⦌))) := hK n
  have : SSet.KanComplex (nerve (Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋0⦌))) := hK 0
  have : Fibration (nerveMap (sequenceRestrict C (k 0).len
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))) :=
    fibration_nerveMap_of_exists_lift _ (exists_lift_sequenceRestrict C _ _)
  exact .of_isWeakEquivalence_lift sq.w (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)

/-- An object of the nerve has only identities over it in the direction of the 2-morphisms. -/
theorem isEquivalence_sequenceRestrict_zero :
    (sequenceRestrict C 0 (SimplexCategory.const b ⦋0⦌ 0)).IsEquivalence where
  faithful :=
    { map_injective := fun {X Y} f g h => Core.hom_ext (NatTrans.ext (funext fun j =>
        ChainCat.hom_ext fun s => by
          obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact congrArg (fun φ : (sequenceRestrict C 0 (SimplexCategory.const b ⦋0⦌ 0)).obj X ⟶
            (sequenceRestrict C 0 (SimplexCategory.const b ⦋0⦌ 0)).obj Y =>
            entries (φ.iso.hom.app j) 0) h)) }
  full :=
    { map_surjective := fun {X Y} g =>
        ⟨⟨NatIso.ofComponents
            (fun j => constIso ((ChainCat.eval C b 0).mapIso (g.iso.app j))) fun {j j'} f => by
              obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
              rw [Subsingleton.elim f (𝟙 j), X.of.map_id, Y.of.map_id, Category.id_comp,
                Category.comp_id]⟩,
          Core.hom_ext (NatTrans.ext (funext fun j => ChainCat.hom_ext fun s =>
            entries_eq_of_isIso (g.iso.hom.app j) 0 s))⟩ }
  essSurj :=
    { mem_essImage := fun Z => ⟨Core.mk (ComposableArrows.mk₀ ⟨(Z.of.obj 0).obj⟩),
        ⟨(Groupoid.isoEquivHom _ _).symm
          ⟨ComposableArrows.isoMk₀ (eqToIso (ChainCat.ext rfl))⟩⟩⟩ }

/-- **The nerve of a category with ordered hom-sets is a 2-fold Segal space.** -/
theorem isNFoldSegal_orderedNerve (C : OrderedCat) : IsNFoldSegal (orderedNerve.obj C) := by
  refine ⟨fun i k => ?_, fun i k l => ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact isSegalSpace_classification (ChainCat C (k 1))
    · exact isSegalSpace_slice_one C k
  · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · have := isEquivalence_sequenceRestrict_zero C (b := l 1)
      exact isWeakEquivalence_nerveMap_of_isEquivalence
        (sequenceRestrict C 0 (SimplexCategory.const (l 1) ⦋0⦌ 0))
    · have e : ((freezeFunctor (1 : Fin 2) k).op ⋙ orderedNerve.obj C).map (toZero l).op =
          𝟙 _ := (orderedNerve.obj C).map_id _
      rw [e]
      exact isWeakEquivalence_id _

end Segal

/-! ### Segal's condition for functors on `Γ` -/

section Gamma

/-- The functors that together are an equivalence of the underlying categories and reflect the
order together are an equivalence of the categories of chains. -/
theorem isEquivalence_pi_chainMap {ι : Type} {A : OrderedCat} {H : ι → OrderedCat}
    (F : ∀ i, A ⟶ H i) (hF : (Functor.pi' fun i => (F i).functor).IsEquivalence)
    (hle : ∀ ⦃X Y : A⦄ (f g : X ⟶ Y),
      (∀ i, (F i).functor.map f ≤ (F i).functor.map g) → f ≤ g) (b : SimplexCategory) :
    (Functor.pi' fun i => ChainCat.map (F i) b).IsEquivalence where
  faithful :=
    { map_injective := fun {X Y} f g h => ChainCat.hom_ext fun t =>
        (Functor.pi' fun i => (F i).functor).map_injective
          (funext fun i => congrArg (fun φ => entries φ t) (congrFun h i)) }
  full :=
    { map_surjective := fun {X Y} g => by
        let T := Functor.pi' fun i => (F i).functor
        let f : Fin (b.len + 1) → (X.obj ⟶ Y.obj) := fun t =>
          T.preimage fun i => entries (g i) t
        have hf : ∀ t i, (F i).functor.map (f t) = entries (g i) t := fun t i =>
          congrFun (T.map_preimage (fun i => entries (g i) t)) i
        refine ⟨⟨f, fun t t' ht => hle _ _ fun i => ?_⟩,
          funext fun i => ChainCat.hom_ext fun t => hf t i⟩
        rw [hf, hf]
        exact (entries (g i)).mono ht }
  essSurj :=
    { mem_essImage := fun Z =>
        let T := Functor.pi' fun i => (F i).functor
        ⟨⟨T.inv.obj fun i => (Z i).obj⟩,
          ⟨Pi.isoMk fun i => constIso
            ((Pi.eval _ i).mapIso (T.asEquivalence.counitIso.app fun i => (Z i).obj))⟩⟩ }

/-- **Segal's condition gives a symmetric monoidal 2-fold Segal space.** -/
theorem isSymmetricMonoidal_orderedNerve (G : SegalGamma ⥤ OrderedCat)
    (hG : ∀ (m : ℕ) (b : SimplexCategory), (Functor.pi' fun β : Fin m =>
      ChainCat.map (G.map (SegalGamma.segalMorphism m β)) b).IsEquivalence) :
    IsSymmetricMonoidal (G ⋙ orderedNerve) :=
  ⟨fun m => isNFoldSegal_orderedNerve (G.obj m), fun m k =>
    isWeakEquivalence_pi_lift_nerveMap _
      (isEquivalence_pi_core_whiskeringRight (Fin ((k.unop 0).len + 1)) _ (hG m (k.unop 1)))⟩

end Gamma

/-! ### Forgetting the 2-morphisms -/

/-- The truncation of the nerve is the classification diagram of the underlying category. -/
def orderedNerveTruncationIso :
    orderedNerve ⋙ NUpleSimplicialSpace.truncation 1 1 ≅
      chainDiagram ⋙ (evaluation SimplexCategoryᵒᵖ Cat).obj (op ⦋0⦌) ⋙ isoNerveFunctor ⋙
        NUpleSimplicialSpace.ofSimplicial :=
  NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => Iso.refl _

end CobordismProgram.HalfDualizableTarget
