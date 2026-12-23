import Canon.AlgebraicTopology.HomotopyColimit.Basic.Resolution
import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.HT.Witnesses.AlgebraicTopology.HomotopyColimit.Basic
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Order.Fin.Basic

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HomotopyColimitSanity

theorem resolution_nonempty (I : Type u) [SmallCategory I] : Nonempty (Resolution I) :=
  ⟨⟨_, 𝟙 _, fun i j ↦ by
    have : CategoryOn.homSSetMap (𝟙 ((SimplicialObject.const _).obj
      (CategoryOn.mk ‹SmallCategory I›))) i j = 𝟙 _ := rfl
    rw [this]; exact isWeakEquivalence_id _⟩⟩

theorem not_resolution_fin_two_isEmpty_hom :
    ¬ ∃ R : Resolution (Fin 2),
      ∀ k, IsEmpty (@Quiver.Hom ((R.cat.obj k).Obj) _
        (show (R.cat.obj k).Obj from (0 : Fin 2)) (show (R.cat.obj k).Obj from (1 : Fin 2))) := by
  rintro ⟨R, hR⟩
  obtain ⟨g, -⟩ := (R.isWeakEquivalence 0 1 emptySSet).1
    { app := fun k ↦ ↾(fun f ↦ (hR k).elim f)
      naturality := fun k _ _ ↦ by ext f; exact (hR k).elim f }
  exact (g.app (op ⦋0⦌) (show ULift (PLift ((0 : Fin 2) ≤ 1)) from ⟨⟨by decide⟩⟩)).elim

def pointDiagram {S : Type u} (I : SimplicialObject (CategoryOn.{u} S)) :
    SSet.SimplicialDiagram I :=
  ⟨I ⋙ CategoryOn.toCat, 𝟙 _, fun _ _ j f ↦ ⟨⟨j, f⟩, ⟨rfl, Category.comp_id f⟩, by
    rintro ⟨e', g⟩ ⟨h, hg⟩
    subst h
    simp only [eqToHom_refl, Category.comp_id] at hg
    subst hg
    rfl⟩⟩

theorem simplicialDiagram_point {S : Type u} (I : SimplicialObject (CategoryOn.{u} S)) :
    Nonempty (SSet.SimplicialDiagram I) :=
  ⟨pointDiagram I⟩

theorem simplicialReplacement_point {S : Type u} (I : SimplicialObject (CategoryOn.{u} S))
    (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((pointDiagram I).simplicialReplacement.obj (op ⦋n⦌)).obj k =
      ComposableArrows (I.obj k).Objᵒᵖ n :=
  rfl

def pointCat : SimplicialObject (CategoryOn.{0} PUnit.{1}) :=
  (SimplicialObject.const _).obj (CategoryOn.mk (Preorder.smallCategory PUnit))

theorem elements_ne_walkingArrow (X : SSet.SimplicialDiagram pointCat) :
    X.elements ≠ (SimplicialObject.const _).obj (Cat.of (Fin 2)) := by
  obtain ⟨E, π, h⟩ := X
  rintro rfl
  obtain ⟨p, -, hp⟩ := h (op ⦋0⦌) (show Fin 2 from 0) (j := PUnit.unit) (𝟙 _)
  have h0 := hp ⟨show Fin 2 from 0, 𝟙 _⟩ ⟨rfl, Subsingleton.elim (α := ULift (PLift _)) _ _⟩
  have h1 := hp ⟨show Fin 2 from 1, show ((0 : Fin 2) ⟶ 1) from homOfLE (by decide)⟩
    ⟨rfl, Subsingleton.elim (α := ULift (PLift _)) _ _⟩
  exact absurd (congrArg Sigma.fst (h0.trans h1.symm)) (show (0 : Fin 2) ≠ 1 by decide)

theorem hocolim_subsingleton_of_isEmpty {S : Type u} {I : SimplicialObject (CategoryOn.{u} S)}
    (X : SSet.SimplicialDiagram I) (h : ∀ k, IsEmpty (X.elements.obj k)) (Y : SSet.{u}) :
    Subsingleton (X.hocolim ⟶ Y) :=
  ⟨fun _ _ ↦ coend.hom_ext fun _ ↦ by
    ext k x
    exact (h k).elim (x.1.obj 0).unop⟩

theorem hocolim_pointDiagram_const (C : Type u) [SmallCategory C] :
    (pointDiagram ((SimplicialObject.const _).obj (CategoryOn.mk ‹SmallCategory C›))).hocolim =
      SSet.realizationV (SSet.horizontallyConstant (nerve Cᵒᵖ)) :=
  rfl

end HomotopyColimitSanity

universe uDK

namespace HomotopyColimitBasicModels

open TypeCat

open scoped FreeCat

theorem dwyerKanCounit_eq_freeAdjunction_counit (s t : Fin 3)
    (p : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ s t) :
    dwyerKanCounit.map p = (GraphOn.freeAdjunction.counit.app fin3Cat).map p := by
  have key : ∀ p : @Quiver.Path (FreeCat.Vert (FreeCat.forget fin3Cat)) _ s t,
      dwyerKanCounit.map (s := s) (t := t) p =
        (GraphOn.freeAdjunction.counit.app fin3Cat).map (s := s) (t := t) p := by
    intro p
    induction p with
    | nil => rfl
    | cons q e ih =>
      change dwyerKanCounit.map q ≫ _ = _
      rw [ih q]
      rfl
  exact key p

namespace NormalFormσ

open SimplexCategoryGenRel

theorem standardσ_injective {m b : ℕ} {L L' : List ℕ} (hL : IsAdmissible m L)
    (hL' : IsAdmissible m L') (h : L.length = b) (h' : L'.length = b)
    (e : toSimplexCategory.map (standardσ L (m₁ := m + b) (m₂ := m) (by omega)) =
      toSimplexCategory.map (standardσ L' (m₁ := m + b) (m₂ := m) (by omega))) : L = L' := by
  have ev : ∀ j, j < m + b + 1 → simplicialEvalσ L j = simplicialEvalσ L' j := fun j hj => by
    rw [← simplicialEvalσ_of_isAdmissible L (m + b) m hL (by omega) j hj,
      ← simplicialEvalσ_of_isAdmissible L' (m + b) m hL' (by omega) j hj, e]
  refine hL.sortedLT.eq_of_mem_iff hL'.sortedLT fun j => ?_
  rw [mem_isAdmissible_iff L hL, mem_isAdmissible_iff L' hL', h, h']
  constructor
  · rintro ⟨hj, hv⟩
    exact ⟨hj, (ev j (by omega)).symm.trans (hv.trans (ev (j + 1) (by omega)))⟩
  · rintro ⟨hj, hv⟩
    exact ⟨hj, (ev j (by omega)).trans (hv.trans (ev (j + 1) (by omega)).symm)⟩

end NormalFormσ

namespace NormalFormδ

open SimplexCategoryGenRel

def standardδ (L : List ℕ) {m₁ m₂ : ℕ} (h : m₁ + L.length = m₂) : mk m₁ ⟶ mk m₂ :=
  match L with
  | .nil => eqToHom (by simp at h; rw [h])
  | .cons a t => δ (Fin.ofNat (m₁ + 2) a) ≫ standardδ t (m₁ := m₁ + 1) (by simp at h; omega)

def evalδ (L : List ℕ) (j : ℕ) : ℕ :=
  L.foldl (fun k a => if a ≤ k then k + 1 else k) j

theorem evalδ_cons (a : ℕ) (L : List ℕ) (j : ℕ) :
    evalδ (a :: L) j = evalδ L (if a ≤ j then j + 1 else j) := rfl

theorem standardδ_eval (L : List ℕ) : ∀ {m₁ m₂ : ℕ} (h : m₁ + L.length = m₂)
    (_ : ∀ i (hi : i < L.length), L[i] < m₁ + i + 2) (j : ℕ) (hj : j < m₁ + 1),
    ((toSimplexCategory.map (standardδ L h)).toOrderHom ⟨j, hj⟩ : ℕ) = evalδ L j := by
  induction L with
  | nil =>
    intro m₁ m₂ h _ j hj
    simp at h; subst h
    rfl
  | cons a t ih =>
    intro m₁ m₂ h hL j hj
    have ha : a < m₁ + 2 := hL 0 (by simp)
    rw [standardδ, Functor.map_comp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, evalδ_cons]
    have key : ((toSimplexCategory.map (δ (Fin.ofNat (m₁ + 2) a))).toOrderHom ⟨j, hj⟩ : ℕ) =
        if a ≤ j then j + 1 else j := by
      rw [toSimplexCategory_map_δ]
      change ((Fin.ofNat (m₁ + 2) a).succAbove ⟨j, hj⟩ : ℕ) = _
      have hv : ((Fin.ofNat (m₁ + 2) a : Fin (m₁ + 2)) : ℕ) = a := by
        simp [Nat.mod_eq_of_lt ha]
      have ha' : a % (m₁ + 1 + 1) = a := Nat.mod_eq_of_lt ha
      rw [Fin.succAbove]
      split_ifs with h1 h2 h2
      · have h1' : j < a := by
          have := Fin.lt_def.mp h1; simpa [Fin.val_castSucc, Fin.val_ofNat, ha'] using this
        omega
      · rfl
      · simp
      · have h1' : ¬ j < a := by
          have := mt Fin.lt_def.mpr h1; simpa [Fin.val_castSucc, Fin.val_ofNat, ha'] using this
        omega
    have hb : (if a ≤ j then j + 1 else j) < m₁ + 1 + 1 := by split_ifs <;> omega
    have := ih (m₁ := m₁ + 1) (m₂ := m₂) (by simp at h; omega)
      (fun i hi => by
        have h2 : t[i] < m₁ + (i + 1) + 2 := hL (i + 1) (by simp; omega)
        omega) _ hb
    have e : (toSimplexCategory.map (δ (Fin.ofNat (m₁ + 2) a))).toOrderHom ⟨j, hj⟩ =
        ⟨_, hb⟩ := Fin.ext key
    rw [e]
    exact this

theorem evalδ_of_lt (L : List ℕ) (k : ℕ) (hk : ∀ b ∈ L, k < b) : evalδ L k = k := by
  induction L with
  | nil => rfl
  | cons b t ih =>
    rw [evalδ_cons, if_neg (by have := hk b (by simp); omega)]
    exact ih fun c hc => hk c (by simp [hc])

theorem evalδ_strictMono (L : List ℕ) : StrictMono (evalδ L) := by
  induction L with
  | nil => exact strictMono_id
  | cons b t ih =>
    intro x y hxy
    rw [evalδ_cons, evalδ_cons]
    apply ih
    split_ifs <;> omega

theorem mem_iff_forall_ne (L : List ℕ) (hL : L.Pairwise (· < ·)) (x : ℕ) :
    x ∈ L ↔ ∀ j, evalδ L j ≠ x := by
  induction L generalizing x with
  | nil => simp only [List.not_mem_nil, false_iff, not_forall, not_not]; exact ⟨x, rfl⟩
  | cons a t ih =>
    have hat : ∀ b ∈ t, a < b := (List.pairwise_cons.1 hL).1
    have ht := (List.pairwise_cons.1 hL).2
    simp only [List.mem_cons, evalδ_cons]
    constructor
    · rintro (rfl | hx) j
      · split_ifs with h
        · intro e
          have := (evalδ_strictMono t) (show x < j + 1 by omega)
          rw [e, evalδ_of_lt t x hat] at this
          omega
        · intro e
          have h1 := (evalδ_strictMono t) (show j < x by omega)
          rw [e, evalδ_of_lt t x hat] at h1
          omega
      · exact (ih ht x).1 hx _
    · intro hx
      by_contra hne
      push Not at hne
      obtain ⟨j, hj⟩ := not_forall_not.1 (mt (ih ht x).2 hne.2)
      by_cases hja : j < a
      · exact hx j (by rw [if_neg (by omega)]; exact hj)
      · by_cases hja' : j = a
        · subst hja'
          exact hne.1 (by rw [← hj, evalδ_of_lt t j hat])
        · exact hx (j - 1) (by rw [if_pos (by omega), Nat.sub_add_cancel (by omega)]; exact hj)

theorem evalδ_high (L : List ℕ) : ∀ (m₁ : ℕ), (∀ i (hi : i < L.length), L[i] < m₁ + i + 2) →
    ∀ j, m₁ + 1 ≤ j → evalδ L j = j + L.length := by
  induction L with
  | nil => intro _ _ j _; rfl
  | cons a t ih =>
    intro m₁ hL j hj
    have ha : a < m₁ + 2 := hL 0 (by simp)
    rw [evalδ_cons, if_pos (by omega), ih (m₁ + 1) (fun i hi => by
      have h2 : t[i] < m₁ + (i + 1) + 2 := hL (i + 1) (by simp; omega)
      omega) (j + 1) (by omega)]
    simp; omega

theorem standardδ_injective {m₁ b : ℕ} {L L' : List ℕ} (hL : L.Pairwise (· < ·))
    (hL' : L'.Pairwise (· < ·)) (h : L.length = b) (h' : L'.length = b)
    (rL : ∀ i (hi : i < L.length), L[i] < m₁ + i + 2)
    (rL' : ∀ i (hi : i < L'.length), L'[i] < m₁ + i + 2)
    (e : toSimplexCategory.map (standardδ L (m₁ := m₁) (m₂ := m₁ + b) (by omega)) =
      toSimplexCategory.map (standardδ L' (m₁ := m₁) (m₂ := m₁ + b) (by omega))) : L = L' := by
  have ev : ∀ j, evalδ L j = evalδ L' j := fun j => by
    by_cases hj : j < m₁ + 1
    · rw [← standardδ_eval L (m₂ := m₁ + b) (by omega) rL j hj,
        ← standardδ_eval L' (m₂ := m₁ + b) (by omega) rL' j hj, e]
    · rw [evalδ_high L m₁ rL j (by omega), evalδ_high L' m₁ rL' j (by omega), h, h']
  refine hL.eq_of_mem_iff hL' fun x => ?_
  rw [mem_iff_forall_ne L hL, mem_iff_forall_ne L' hL']
  simp only [ev]

def InRange (m : ℕ) (L : List ℕ) : Prop :=
  match L with
  | [] => True
  | a :: t => a < m + 2 ∧ InRange (m + 1) t

theorem InRange.getElem (L : List ℕ) : ∀ (m : ℕ), InRange m L →
    ∀ i (hi : i < L.length), L[i] < m + i + 2 := by
  induction L with
  | nil => intro m _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a t ih =>
    intro m h i hi
    obtain ⟨ha, ht⟩ := h
    cases i with
    | zero => simpa using ha
    | succ i =>
      have := ih (m + 1) ht i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      omega

theorem ofNat_eq_mk (m a : ℕ) (ha : a < m + 2) : (Fin.ofNat (m + 2) a : Fin (m + 2)) = ⟨a, ha⟩ :=
  Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt ha])

theorem standardδ_congr {L L' : List ℕ} (e : L = L') {m₁ m₂ : ℕ} (h : m₁ + L.length = m₂) :
    standardδ L h = standardδ L' (e ▸ h) := by
  subst e
  rfl

theorem le_or_mem_of_mem_insert (L : List ℕ) : ∀ (i x : ℕ), x ∈ simplicialInsert i L →
    i ≤ x ∨ x ∈ L := by
  induction L with
  | nil =>
    intro i x hx
    simp only [simplicialInsert, List.mem_singleton] at hx
    exact Or.inl hx.ge
  | cons a t ih =>
    intro i x hx
    simp only [simplicialInsert] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inl le_rfl
      · exact Or.inr hx'
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih (i + 1) x hx' with h1 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem pairwise_insert (L : List ℕ) : ∀ i, L.Pairwise (· < ·) →
    (simplicialInsert i L).Pairwise (· < ·) := by
  induction L with
  | nil => intro i _; simp [simplicialInsert]
  | cons a t ih =>
    intro i hL
    have hat := (List.pairwise_cons.1 hL).1
    have ht := (List.pairwise_cons.1 hL).2
    simp only [simplicialInsert]
    split_ifs with h
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, hL⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact h
      · exact lt_trans h (hat x hx')
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih (i + 1) ht⟩
      rcases le_or_mem_of_mem_insert t (i + 1) x hx with h1 | h1
      · omega
      · exact hat x h1

theorem inRange_insert (L : List ℕ) : ∀ m i, i < m + 2 → InRange (m + 1) L →
    InRange m (simplicialInsert i L) := by
  induction L with
  | nil => intro m i hi _; exact ⟨hi, trivial⟩
  | cons a t ih =>
    intro m i hi hL
    obtain ⟨ha, ht⟩ := hL
    simp only [simplicialInsert]
    split_ifs with h
    · exact ⟨hi, ha, ht⟩
    · exact ⟨by omega, ih (m + 1) (i + 1) (by omega) ht⟩

theorem δ_comp_standardδ (L : List ℕ) : ∀ (m m₂ i : ℕ) (hi : i < m + 2)
    (h : m + 1 + L.length = m₂),
    δ (⟨i, hi⟩ : Fin (m + 2)) ≫ standardδ L (m₁ := m + 1) h =
      standardδ (simplicialInsert i L) (m₁ := m) (m₂ := m₂)
        (by rw [simplicialInsert_length]; omega) := by
  induction L with
  | nil =>
    intro m m₂ i hi h
    exact (congrArg (fun j => δ j ≫ standardδ [] (m₁ := m + 1) h) (ofNat_eq_mk m i hi)).symm
  | cons a t ih =>
    intro m m₂ i hi h
    have h' : m + 2 + t.length = m₂ := by simp at h; omega
    by_cases hia : i < a
    · have e : simplicialInsert i (a :: t) = i :: a :: t := by simp [simplicialInsert, hia]
      rw [standardδ_congr e]
      exact (congrArg (fun j => δ j ≫ standardδ (a :: t) (m₁ := m + 1) h)
        (ofNat_eq_mk m i hi)).symm
    · have e : simplicialInsert i (a :: t) = a :: simplicialInsert (i + 1) t := by
        simp [simplicialInsert, hia]
      rw [standardδ_congr e]
      have h1 : standardδ (a :: t) (m₁ := m + 1) h =
          δ (⟨a, by omega⟩ : Fin (m + 3)) ≫ standardδ t (m₁ := m + 2) h' :=
        congrArg (fun j => δ j ≫ standardδ t (m₁ := m + 2) h') (ofNat_eq_mk (m + 1) a (by omega))
      have h2 : standardδ (a :: simplicialInsert (i + 1) t) (m₁ := m) (m₂ := m₂) (e ▸ (by
            rw [simplicialInsert_length]; omega)) =
          δ (⟨a, by omega⟩ : Fin (m + 2)) ≫ standardδ (simplicialInsert (i + 1) t) (m₁ := m + 1)
            (by rw [simplicialInsert_length]; omega) :=
        congrArg (fun j => δ j ≫ standardδ (simplicialInsert (i + 1) t) (m₁ := m + 1)
          (by rw [simplicialInsert_length]; omega)) (ofNat_eq_mk m a (by omega))
      have h3 := ih (m + 1) m₂ (i + 1) (by omega) h'
      have h4 : δ (⟨i, hi⟩ : Fin (m + 2)) ≫ δ (⟨a, by omega⟩ : Fin (m + 3)) =
          δ (⟨a, by omega⟩ : Fin (m + 2)) ≫ δ (⟨i + 1, by omega⟩ : Fin (m + 3)) :=
        (δ_comp_δ_nat a i (by omega) hi (by omega)).symm
      refine h1 ▸ ?_
      refine Eq.trans ?_ h2.symm
      refine Eq.trans ?_ (congrArg (fun w => δ (⟨a, by omega⟩ : Fin (m + 2)) ≫ w) h3)
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (fun w => w ≫ standardδ t (m₁ := m + 2) h') h4)).trans (Category.assoc _ _ _)

theorem exists_normal_form_P_δ {x y : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_δ f) :
    ∃ (L : List ℕ) (h : x.len + L.length = y.len),
      L.Pairwise (· < ·) ∧ InRange x.len L ∧ f = standardδ L h := by
  have hf' : faces.multiplicativeClosure' f := by
    rw [← MorphismProperty.multiplicativeClosure_eq_multiplicativeClosure']
    exact hf
  clear hf
  induction hf' with
  | of f hf =>
    obtain ⟨i⟩ := hf
    refine ⟨[i.val], rfl, List.pairwise_singleton _ _, ⟨i.isLt, trivial⟩, ?_⟩
    exact ((Category.comp_id _).symm.trans
      (congrArg (fun j => δ j ≫ 𝟙 _) (ofNat_eq_mk _ i.val i.isLt).symm))
  | id x => exact ⟨[], rfl, List.Pairwise.nil, trivial, rfl⟩
  | of_comp f g hf hg ih =>
    obtain ⟨i⟩ := hf
    obtain ⟨L, h, hp, hr, rfl⟩ := ih
    refine ⟨simplicialInsert i.val L, ?_, pairwise_insert L _ hp,
      inRange_insert L _ _ i.isLt hr, ?_⟩
    · have h0 : ∀ k, (SimplexCategoryGenRel.mk k).len = k := fun _ => rfl
      rw [simplicialInsert_length]
      simp only [h0] at h ⊢
      omega
    · exact δ_comp_standardδ L _ _ i.val i.isLt h

end NormalFormδ

namespace GenRel

open SimplexCategoryGenRel

theorem epi_mono_unique {A B C : SimplexCategory} {e e' : A ⟶ B} {i i' : B ⟶ C} [Epi e] [Epi e']
    [Mono i] [Mono i'] (h : e ≫ i = e' ≫ i') : e = e' ∧ i = i' := by
  have := strongEpi_of_epi e
  have sq : CommSq e' e i' i := ⟨h.symm⟩
  have hd1 : e ≫ sq.lift = e' := sq.fac_left
  have hd2 : sq.lift ≫ i' = i := sq.fac_right
  have : Mono sq.lift := mono_of_mono_fac hd2
  have hid := SimplexCategory.eq_id_of_mono sq.lift
  rw [hid] at hd1 hd2
  exact ⟨by simpa using hd1, by simpa using hd2.symm⟩

theorem normalForm {a c : ℕ} (f : mk a ⟶ mk c) :
    ∃ (m : ℕ) (Ls Ld : List ℕ) (hσ : m + Ls.length = a) (hδ : m + Ld.length = c),
      IsAdmissible m Ls ∧ Ld.Pairwise (· < ·) ∧ NormalFormδ.InRange m Ld ∧
      Epi (toSimplexCategory.map (standardσ Ls hσ)) ∧
      Mono (toSimplexCategory.map (NormalFormδ.standardδ Ld hδ)) ∧
      f = standardσ Ls hσ ≫ NormalFormδ.standardδ Ld hδ := by
  obtain ⟨z, e, i, he, hi, rfl⟩ := exists_P_σ_P_δ_factorization f
  have hE : Epi (toSimplexCategory.map e) := by
    have := isSplitEpi_toSimplexCategory_map_of_P_σ he
    infer_instance
  have hM : Mono (toSimplexCategory.map i) := by
    have := isSplitMono_toSimplexCategory_map_of_P_δ hi
    infer_instance
  obtain ⟨Ls, m, b, h₁, h₂, h, hLs, rfl⟩ := exists_normal_form_P_σ e he
  subst h₁
  obtain rfl : a = m + b := congrArg SimplexCategoryGenRel.len h₂
  obtain ⟨Ld, hδ, hp, hr, rfl⟩ := NormalFormδ.exists_normal_form_P_δ i hi
  exact ⟨m, Ls, Ld, by omega, hδ, hLs, hp, hr, hE, hM, rfl⟩

theorem map_injective {a c : ℕ} (f g : mk a ⟶ mk c)
    (h : toSimplexCategory.map f = toSimplexCategory.map g) : f = g := by
  obtain ⟨m, Ls, Ld, hσ, hδ, hLs, hp, hr, hE, hM, rfl⟩ := normalForm f
  obtain ⟨m', Ls', Ld', hσ', hδ', hLs', hp', hr', hE', hM', rfl⟩ := normalForm g
  rw [Functor.map_comp, Functor.map_comp] at h
  obtain rfl : m = m' := by
    have h1 := SimplexCategory.image_eq (e := toSimplexCategory.map (standardσ Ls hσ))
      (i := toSimplexCategory.map (NormalFormδ.standardδ Ld hδ)) rfl
    have h2 := SimplexCategory.image_eq (e := toSimplexCategory.map (standardσ Ls' hσ'))
      (i := toSimplexCategory.map (NormalFormδ.standardδ Ld' hδ')) h.symm
    exact congrArg SimplexCategory.len (h1.symm.trans h2)
  obtain ⟨e1, e2⟩ := epi_mono_unique h
  subst hσ
  subst hδ
  have hl : Ls'.length = Ls.length := by omega
  have hd : Ld'.length = Ld.length := by omega
  obtain rfl := NormalFormσ.standardσ_injective hLs hLs' rfl hl e1
  obtain rfl := NormalFormδ.standardδ_injective hp hp' rfl hd (hr.getElem _ _) (hr'.getElem _ _) e2
  rfl

def liftable : MorphismProperty SimplexCategory := fun x y f =>
  ∃ g : mk x.len ⟶ mk y.len, toSimplexCategory.map g = f

scoped instance liftable_isMultiplicative : liftable.IsMultiplicative where
  id_mem x := ⟨𝟙 _, toSimplexCategory.map_id _⟩
  comp_mem f g hf hg := by
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' ≫ g', toSimplexCategory.map_comp _ _⟩

theorem map_surjective {x y : SimplexCategory} (f : x ⟶ y) :
    ∃ g : mk x.len ⟶ mk y.len, toSimplexCategory.map g = f := by
  have h := SimplexCategory.morphismProperty_eq_top liftable (fun i => ⟨δ i, rfl⟩)
    (fun i => ⟨σ i, rfl⟩)
  have : liftable f := by rw [h]; trivial
  exact this

noncomputable def lift {x y : SimplexCategory} (f : x ⟶ y) : mk x.len ⟶ mk y.len :=
  (map_surjective f).choose

theorem map_lift {x y : SimplexCategory} (f : x ⟶ y) : toSimplexCategory.map (lift f) = f :=
  (map_surjective f).choose_spec

theorem lift_eq {x y : SimplexCategory} (f : x ⟶ y) (g : mk x.len ⟶ mk y.len)
    (h : toSimplexCategory.map g = f) : lift f = g :=
  map_injective _ _ ((map_lift f).trans h.symm)

variable {D : Type*} [Category D] (Φ : SimplexCategoryGenRel ⥤ D)

noncomputable def descend : SimplexCategory ⥤ D where
  obj x := Φ.obj (mk x.len)
  map f := Φ.map (lift f)
  map_id x := by
    rw [lift_eq (𝟙 x) (𝟙 _) (toSimplexCategory.map_id _)]
    exact Φ.map_id _
  map_comp f g := by
    rw [lift_eq (f ≫ g) (lift f ≫ lift g) (by rw [Functor.map_comp, map_lift, map_lift]; rfl)]
    exact Φ.map_comp _ _

theorem descend_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (descend Φ).map (SimplexCategory.δ i) = Φ.map (δ i) :=
  congrArg Φ.map (lift_eq (SimplexCategory.δ i) (δ i) rfl)

theorem descend_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (descend Φ).map (SimplexCategory.σ i) = Φ.map (σ i) :=
  congrArg Φ.map (lift_eq (SimplexCategory.σ i) (σ i) rfl)

end GenRel

namespace ComonadRes

variable {C : Type*} [Category C] (G : Comonad C) (A : C)

theorem face_zero (n : ℕ) : G.barFace A n 0 = G.ε.app (G.barObj A n) := by
  cases n <;> rfl

theorem face_succ (n : ℕ) (j : Fin (n + 1)) :
    G.barFace A (n + 1) j.succ = G.map (G.barFace A n j) := by
  obtain ⟨j, hj⟩ := j
  rfl

theorem degen_zero (n : ℕ) : G.barDegeneracy A n 0 = G.δ.app (G.barObj A n) := by
  cases n <;> rfl

theorem degen_succ (n : ℕ) (j : Fin (n + 1)) :
    G.barDegeneracy A (n + 1) j.succ = G.map (G.barDegeneracy A n j) := by
  obtain ⟨j, hj⟩ := j
  rfl

theorem degen_zero_face_zero (n : ℕ) :
    G.barDegeneracy A n 0 ≫ G.barFace A (n + 1) 0 = 𝟙 _ := by
  rw [degen_zero, face_zero]
  exact G.left_counit _

theorem degen_zero_face_one (n : ℕ) :
    G.barDegeneracy A n 0 ≫ G.barFace A (n + 1) 1 = 𝟙 _ := by
  rw [degen_zero, show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, face_succ,
    face_zero]
  exact G.right_counit _

theorem face_face : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
    G.barFace A (n + 1) j.succ ≫ G.barFace A n i =
      G.barFace A (n + 1) i.castSucc ≫ G.barFace A n j :=
  fun n i j h => by
    induction n with
    | zero =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [face_succ, Fin.castSucc_zero, face_zero, face_zero]
      exact G.ε.naturality _
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, face_zero, face_zero, face_succ]
        exact G.ε.naturality _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
        | succ j =>
          change G.map (G.barFace A (n + 1) j.succ) ≫ G.map (G.barFace A n i) =
            G.map (G.barFace A (n + 1) i.castSucc) ≫ G.map (G.barFace A n j)
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
            ih i j (Fin.succ_le_succ_iff.mp h)]

theorem degen_face_self : ∀ (n : ℕ) (i : Fin (n + 1)),
    G.barDegeneracy A n i ≫ G.barFace A (n + 1) i.castSucc = 𝟙 _ :=
  fun n i => by
    induction n with
    | zero =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact degen_zero_face_zero G A 0
    | succ n ih =>
      cases i using Fin.cases with
      | zero => exact degen_zero_face_zero G A _
      | succ i =>
        change G.map (G.barDegeneracy A n i) ≫ G.map (G.barFace A (n + 1) i.castSucc) = _
        rw [← CategoryTheory.Functor.map_comp, ih i, CategoryTheory.Functor.map_id]
        rfl

theorem degen_face_succ : ∀ (n : ℕ) (i : Fin (n + 1)),
    G.barDegeneracy A n i ≫ G.barFace A (n + 1) i.succ = 𝟙 _ :=
  fun n i => by
    induction n with
    | zero =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact degen_zero_face_one G A 0
    | succ n ih =>
      cases i using Fin.cases with
      | zero => exact degen_zero_face_one G A _
      | succ i =>
        change G.map (G.barDegeneracy A n i) ≫ G.map (G.barFace A (n + 1) i.succ) = _
        rw [← CategoryTheory.Functor.map_comp, ih i, CategoryTheory.Functor.map_id]
        rfl

theorem degen_face_of_le : ∀ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)), i ≤ j.castSucc →
    G.barDegeneracy A (n + 1) j.succ ≫ G.barFace A (n + 2) i.castSucc =
      G.barFace A (n + 1) i ≫ G.barDegeneracy A n j :=
  fun n i j h => by
    induction n with
    | zero =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : i = 0 := Fin.le_zero_iff.mp h
      rw [Fin.castSucc_zero, face_zero, face_zero]
      exact G.ε.naturality _
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, face_zero, face_zero]
        exact G.ε.naturality _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
        | succ j =>
          change G.map (G.barDegeneracy A (n + 1) j.succ) ≫ G.map (G.barFace A (n + 2) i.castSucc) =
            G.map (G.barFace A (n + 1) i) ≫ G.map (G.barDegeneracy A n j)
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
            ih i j (Fin.succ_le_succ_iff.mp h)]

theorem degen_face_of_gt : ∀ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)), j.castSucc < i →
    G.barDegeneracy A (n + 1) j.castSucc ≫ G.barFace A (n + 2) i.succ =
      G.barFace A (n + 1) i ≫ G.barDegeneracy A n j :=
  fun n i j h => by
    induction n with
    | zero =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨i, rfl⟩ : ∃ i' : Fin 1, i = i'.succ :=
        ⟨i.pred (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) h)),
          (Fin.succ_pred _ _).symm⟩
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      change G.δ.app _ ≫ G.map (G.map (G.barFace A 0 0)) = G.map (G.barFace A 0 0) ≫ G.δ.app _
      exact (G.δ.naturality _).symm
    | succ n ih =>
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.succ :=
        ⟨i.pred (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) h)),
          (Fin.succ_pred _ _).symm⟩
      cases j using Fin.cases with
      | zero =>
        change G.δ.app _ ≫ G.map (G.map (G.barFace A (n + 1) i)) =
          G.map (G.barFace A (n + 1) i) ≫ G.δ.app _
        exact (G.δ.naturality _).symm
      | succ j =>
        change G.map (G.barDegeneracy A (n + 1) j.castSucc) ≫ G.map (G.barFace A (n + 2) i.succ) =
          G.map (G.barFace A (n + 1) i) ≫ G.map (G.barDegeneracy A n j)
        have h' := h
        rw [← Fin.succ_castSucc] at h'
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          ih i j (Fin.succ_lt_succ_iff.mp h')]

theorem degen_degen : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
    G.barDegeneracy A n j ≫ G.barDegeneracy A (n + 1) i.castSucc =
      G.barDegeneracy A n i ≫ G.barDegeneracy A (n + 1) j.succ :=
  fun n i j h => by
    induction n with
    | zero =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      change G.δ.app A ≫ G.δ.app (G.obj A) = G.δ.app A ≫ G.map (G.δ.app A)
      exact (G.coassoc A).symm
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          change G.δ.app _ ≫ G.δ.app _ = G.δ.app _ ≫ G.map (G.δ.app _)
          exact (G.coassoc _).symm
        | succ j =>
          change G.map (G.barDegeneracy A n j) ≫ G.δ.app _ =
            G.δ.app _ ≫ G.map (G.map (G.barDegeneracy A n j))
          exact G.δ.naturality _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
        | succ j =>
          change G.map (G.barDegeneracy A n j) ≫ G.map (G.barDegeneracy A (n + 1) i.castSucc) =
            G.map (G.barDegeneracy A n i) ≫ G.map (G.barDegeneracy A (n + 1) j.succ)
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
            ih i j (Fin.succ_le_succ_iff.mp h)]

def genRelFunctor : SimplexCategoryGenRel ⥤ Cᵒᵖ :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj n := Opposite.op (G.barObj A (FreeSimplexQuiver.len n + 1))
        map f := match f with
          | FreeSimplexQuiver.Hom.δ i => (G.barFace A _ i).op
          | FreeSimplexQuiver.Hom.σ i => (G.barDegeneracy A _ i).op })
    (fun _ _ _ _ h ↦ match h with
      | .δ_comp_δ H => by
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (face_face G A _ _ _ H)
      | .δ_comp_σ_of_le H => by
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (degen_face_of_le G A _ _ _ H)
      | .δ_comp_σ_self => by
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (degen_face_self G A _ _)
      | .δ_comp_σ_succ => by
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (degen_face_succ G A _ _)
      | .δ_comp_σ_of_gt H => by
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (degen_face_of_gt G A _ _ _ H)
      | .σ_comp_σ H => by
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (degen_degen G A _ _ _ H))

theorem genRelFunctor_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (genRelFunctor G A).map (SimplexCategoryGenRel.δ i) = (G.barFace A (n + 1) i).op :=
  Category.id_comp _

theorem genRelFunctor_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (genRelFunctor G A).map (SimplexCategoryGenRel.σ i) = (G.barDegeneracy A n i).op :=
  Category.id_comp _

noncomputable def simplicial : SimplicialObject C :=
  (GenRel.descend (genRelFunctor G A)).leftOp

theorem simplicial_obj (k : ℕ) : (simplicial G A).obj (Opposite.op ⦋k⦌) = G.barObj A (k + 1) :=
  rfl

theorem simplicial_δ {n : ℕ} (i : Fin (n + 2)) :
    (simplicial G A).δ i = G.barFace A (n + 1) i := by
  change ((GenRel.descend (genRelFunctor G A)).map (SimplexCategory.δ i)).unop = _
  rw [GenRel.descend_map_δ, genRelFunctor_map_δ]
  rfl

theorem simplicial_σ {n : ℕ} (i : Fin (n + 1)) :
    (simplicial G A).σ i = G.barDegeneracy A n i := by
  change ((GenRel.descend (genRelFunctor G A)).map (SimplexCategory.σ i)).unop = _
  rw [GenRel.descend_map_σ, genRelFunctor_map_σ]
  rfl

def augTo (n : ℕ) : G.barObj A (n + 1) ⟶ A :=
  match n with
  | 0 => G.barFace A 0 0
  | n + 1 => G.barFace A (n + 1) 0 ≫ augTo n

theorem face_augTo (n : ℕ) : ∀ i : Fin (n + 2),
    G.barFace A (n + 1) i ≫ augTo G A n = augTo G A (n + 1) := by
  induction n with
  | zero =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact face_face G A 0 0 0 le_rfl
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      calc G.barFace A (n + 2) j.succ ≫ augTo G A (n + 1)
          = (G.barFace A (n + 2) j.succ ≫ G.barFace A (n + 1) 0) ≫ augTo G A n :=
            (Category.assoc _ _ _).symm
        _ = (G.barFace A (n + 2) 0 ≫ G.barFace A (n + 1) j) ≫ augTo G A n :=
            congrArg (· ≫ augTo G A n) (face_face G A (n + 1) 0 j (Fin.zero_le _))
        _ = G.barFace A (n + 2) 0 ≫ (G.barFace A (n + 1) j ≫ augTo G A n) := Category.assoc _ _ _
        _ = augTo G A (n + 2) := congrArg (G.barFace A (n + 2) 0 ≫ ·) (ih j)

theorem degen_zero_augTo (n : ℕ) :
    G.barDegeneracy A n 0 ≫ augTo G A (n + 1) = augTo G A n :=
  calc G.barDegeneracy A n 0 ≫ augTo G A (n + 1)
      = (G.barDegeneracy A n 0 ≫ G.barFace A (n + 1) 0) ≫ augTo G A n :=
        (Category.assoc _ _ _).symm
    _ = 𝟙 _ ≫ augTo G A n := congrArg (· ≫ augTo G A n) (degen_zero_face_zero G A n)
    _ = augTo G A n := Category.id_comp _

theorem degen_augTo (n : ℕ) : ∀ i : Fin (n + 1),
    G.barDegeneracy A n i ≫ augTo G A (n + 1) = augTo G A n := by
  induction n with
  | zero =>
    intro i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact degen_zero_augTo G A 0
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact degen_zero_augTo G A (n + 1)
    | succ j =>
      calc G.barDegeneracy A (n + 1) j.succ ≫ augTo G A (n + 2)
          = (G.barDegeneracy A (n + 1) j.succ ≫ G.barFace A (n + 2) 0) ≫ augTo G A (n + 1) :=
            (Category.assoc _ _ _).symm
        _ = (G.barFace A (n + 1) 0 ≫ G.barDegeneracy A n j) ≫ augTo G A (n + 1) :=
            congrArg (· ≫ augTo G A (n + 1)) (degen_face_of_le G A n 0 j (Fin.zero_le _))
        _ = G.barFace A (n + 1) 0 ≫ (G.barDegeneracy A n j ≫ augTo G A (n + 1)) :=
            Category.assoc _ _ _
        _ = augTo G A (n + 1) := congrArg (G.barFace A (n + 1) 0 ≫ ·) (ih j)

def augProp : MorphismProperty SimplexCategory := fun x y f =>
  (simplicial G A).map f.op ≫ augTo G A x.len = augTo G A y.len

scoped instance augProp_isMultiplicative : (augProp G A).IsMultiplicative where
  id_mem x :=
    (congrArg (· ≫ augTo G A x.len) ((simplicial G A).map_id (Opposite.op x))).trans
      (Category.id_comp _)
  comp_mem f g hf hg :=
    (congrArg (· ≫ augTo G A _) ((simplicial G A).map_comp g.op f.op)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((simplicial G A).map g.op ≫ ·) hf).trans hg))

theorem aug_natural {x y : SimplexCategory} (f : x ⟶ y) : augProp G A f := by
  have h := SimplexCategory.morphismProperty_eq_top (augProp G A)
    (fun {n} i => (congrArg (· ≫ augTo G A n) (simplicial_δ G A i)).trans (face_augTo G A n i))
    (fun {n} i => (congrArg (· ≫ augTo G A (n + 1)) (simplicial_σ G A i)).trans
      (degen_augTo G A n i))
  rw [h]
  trivial

noncomputable def augmented : SimplicialObject.Augmented C where
  left := simplicial G A
  right := A
  hom :=
    { app k := augTo G A k.unop.len
      naturality _ _ θ := (aug_natural G A θ.unop).trans (Category.comp_id _).symm }

noncomputable def barResolution : G.BarResolution A where
  toAugmented := augmented G A
  iso n := Iso.refl (G.barObj A (n + 1))
  isoRight := Iso.refl A
  δ_eq n i := by
    change (simplicial G A).δ i = 𝟙 _ ≫ G.barFace A (n + 1) i ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact simplicial_δ G A i
  σ_eq n i := by
    change (simplicial G A).σ i = 𝟙 _ ≫ G.barDegeneracy A n i ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact simplicial_σ G A i
  hom_eq := by
    change augTo G A 0 = 𝟙 _ ≫ G.barFace A 0 0 ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

end ComonadRes

open scoped FreeCat

namespace WeakEq

open SSet

variable {X Y Z : SSet.{uDK}}

noncomputable def postcomp {a b : X ⟶ Y} (H : SSet.Homotopy a b) (k : Y ⟶ Z) :
    SSet.Homotopy (a ≫ k) (b ≫ k) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm k)
    (φψ := Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)

noncomputable def precomp {a b : Y ⟶ Z} (H : SSet.Homotopy a b) (g : X ⟶ Y) :
    SSet.Homotopy (g ≫ a) (g ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm g)
    (φψ := Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)

theorem eqvGen_postcomp {a b : X ⟶ Y} (k : Y ⟶ Z)
    (h : Relation.EqvGen (fun a b : X ⟶ Y ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : X ⟶ Z ↦ Nonempty (SSet.Homotopy a b)) (a ≫ k) (b ≫ k) := by
  induction h with
  | rel a b H => exact .rel _ _ (H.map (postcomp · k))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem eqvGen_precomp {a b : Y ⟶ Z} (g : X ⟶ Y)
    (h : Relation.EqvGen (fun a b : Y ⟶ Z ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : X ⟶ Z ↦ Nonempty (SSet.Homotopy a b)) (g ≫ a) (g ≫ b) := by
  induction h with
  | rel a b H => exact .rel _ _ (H.map (precomp · g))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem isWeakEquivalence_of_section {f : X ⟶ Y} {g : Y ⟶ X} (hgf : g ≫ f = 𝟙 Y)
    (H : Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X))) : SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun u ↦ ⟨g ≫ u, ?_⟩, fun h h' hh ↦ ?_⟩
  · have e : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (SSet.Homotopy a b))
        ((f ≫ g) ≫ u) (𝟙 X ≫ u) := .rel _ _ (H.map (postcomp · u))
    rw [Category.assoc, Category.id_comp] at e
    exact e
  · have e := eqvGen_precomp g hh
    rw [← Category.assoc, ← Category.assoc, hgf, Category.id_comp, Category.id_comp] at e
    exact e

end WeakEq

open Simplicial Opposite MonoidalCategory

namespace CombHomotopy

variable {X Y : SSet.{uDK}} {f g : X ⟶ Y}

noncomputable def e (n : ℕ) : Fin (n + 2) ≃ (Δ[1] _⦋n⦌ : Type uDK) :=
  Equiv.ofBijective _ SSet.stdSimplex.objMk₁_bijective

def clamp {n : ℕ} (p : Fin (n + 2)) : Fin (n + 1) :=
  if h : p = Fin.last _ then Fin.last n else p.castPred h

def val (H : SimplicialObject.Homotopy f g) (n : ℕ) (p : Fin (n + 2)) (x : X _⦋n⦌) : Y _⦋n⦌ :=
  Y.δ p (H.h (clamp p) x)

theorem e_symm (n : ℕ) (p : Fin (n + 2)) : (e.{uDK} n).symm (SSet.stdSimplex.objMk₁ p) = p :=
  (e n).symm_apply_apply p

theorem clamp_castSucc {n : ℕ} (c : Fin (n + 1)) : clamp c.castSucc = c := by
  simp [clamp, Fin.castSucc_ne_last]

theorem clamp_last (n : ℕ) : clamp (Fin.last (n + 1)) = Fin.last n := by
  simp [clamp]

theorem val_last (H : SimplicialObject.Homotopy f g) (n : ℕ) (x : X _⦋n⦌) :
    val H n (Fin.last _) x = f.app _ x := by
  rw [val, clamp_last]
  exact ConcreteCategory.congr_hom (H.h_last_comp_δ_last n) x

theorem val_castSucc (H : SimplicialObject.Homotopy f g) (n : ℕ) (c : Fin (n + 1))
    (x : X _⦋n⦌) : val H n c.castSucc x = Y.δ c.castSucc (H.h c x) := by
  rw [val, clamp_castSucc]

theorem val_zero (H : SimplicialObject.Homotopy f g) (n : ℕ) (x : X _⦋n⦌) :
    val H n 0 x = g.app _ x := by
  have := val_castSucc H n 0 x
  rw [Fin.castSucc_zero] at this
  rw [this]
  exact ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero n) x

theorem ap {A B B' C : Type uDK} {φ : A ⟶ B} {ψ : B ⟶ C} {φ' : A ⟶ B'} {ψ' : B' ⟶ C}
    (h : φ ≫ ψ = φ' ≫ ψ') (a : A) : ψ (φ a) = ψ' (φ' a) :=
  ConcreteCategory.congr_hom h a

theorem val_δ (H : SimplicialObject.Homotopy f g) (n : ℕ) (i : Fin (n + 2)) (p : Fin (n + 3))
    (x : X _⦋n + 1⦌) :
    val H n ((e n).symm (Δ[1].δ i (SSet.stdSimplex.objMk₁ p))) (X.δ i x) =
      Y.δ i (val H (n + 1) p x) := by
  rcases le_or_gt p i.castSucc with hp | hp
  · rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ hp, e_symm]
    obtain ⟨c, rfl⟩ : ∃ c : Fin (n + 2), p = c.castSucc :=
      ⟨p.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt hp (Fin.castSucc_lt_last i))),
        (Fin.castSucc_castPred _ _).symm⟩
    simp only [Fin.castPred_castSucc]
    rw [val_castSucc H (n + 1) c x]
    rcases (Fin.castSucc_le_castSucc_iff.mp hp).lt_or_eq with hc | rfl
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), c = j.castSucc :=
        ⟨c.castPred (Fin.ne_last_of_lt hc), (Fin.castSucc_castPred _ _).symm⟩
      rw [val_castSucc H n j (X.δ i x), ← ap (H.h_castSucc_comp_δ_succ_of_lt i j hc) x]
      exact ap (Y.δ_comp_δ hc.le) _
    · cases c using Fin.lastCases with
      | last =>
        have e1 : Y.δ (Fin.last (n + 1)).succ (H.h (Fin.last (n + 1)) x) = f.app _ x := by
          rw [Fin.succ_last]
          exact ConcreteCategory.congr_hom (H.h_last_comp_δ_last (n + 1)) x
        rw [val_last, ap Y.δ_comp_δ_self, e1]
        exact ap (SimplicialObject.δ_naturality f _) x
      | cast j =>
        rw [val_castSucc H n j, ← ap (H.h_succ_comp_δ_castSucc_of_lt j.castSucc j le_rfl) x,
          ap Y.δ_comp_δ_self, ap Y.δ_comp_δ_self, ap (H.h_succ_comp_δ_castSucc_succ j)]
  · rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ hp, e_symm]
    cases p using Fin.lastCases with
    | last =>
      simp only [Fin.pred_last]
      rw [val_last, val_last]
      exact ap (SimplicialObject.δ_naturality f _) x
    | cast c =>
      have hc : i < c := Fin.castSucc_lt_castSucc_iff.mp hp
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), c = j.succ :=
        ⟨c.pred (Fin.ne_zero_of_lt hc), (Fin.succ_pred _ _).symm⟩
      have hij : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hc
      simp only [Fin.pred_castSucc_succ]
      rw [val_castSucc, val_castSucc, ← ap (H.h_succ_comp_δ_castSucc_of_lt i j hij) x,
        ← ap (Y.δ_comp_δ hij), Fin.succ_castSucc]

theorem val_σ (H : SimplicialObject.Homotopy f g) (n : ℕ) (i : Fin (n + 1)) (p : Fin (n + 2))
    (x : X _⦋n⦌) :
    val H (n + 1) ((e (n + 1)).symm (Δ[1].σ i (SSet.stdSimplex.objMk₁ p))) (X.σ i x) =
      Y.σ i (val H n p x) := by
  rcases le_or_gt p i.castSucc with hp | hp
  · rw [SSet.stdSimplex.σ_objMk₁_of_le _ _ hp, e_symm]
    obtain ⟨c, rfl⟩ : ∃ c : Fin (n + 1), p = c.castSucc :=
      ⟨p.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt hp (Fin.castSucc_lt_last i))),
        (Fin.castSucc_castPred _ _).symm⟩
    have hc : c ≤ i := Fin.castSucc_le_castSucc_iff.mp hp
    rw [val_castSucc, val_castSucc, ← ap (H.h_comp_σ_succ_of_lt i c hc) x]
    exact ap (Y.δ_comp_σ_of_le hp) _
  · rw [SSet.stdSimplex.σ_objMk₁_of_lt _ _ hp, e_symm]
    cases p using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, val_last, val_last]
      exact ap (SimplicialObject.σ_naturality f _) x
    | cast c =>
      have hc : i < c := Fin.castSucc_lt_castSucc_iff.mp hp
      rw [Fin.succ_castSucc, val_castSucc, val_castSucc,
        ← ap (H.h_comp_σ_castSucc_of_le i c hc.le) x, ← Fin.succ_castSucc]
      exact ap (Y.δ_comp_σ_of_gt hp) _

noncomputable def app (H : SimplicialObject.Homotopy f g) (k : SimplexCategoryᵒᵖ) :
    (X ⊗ Δ[1]).obj k ⟶ Y.obj k :=
  ↾fun z ↦ val H k.unop.len ((e _).symm z.2) z.1

def natProp (H : SimplicialObject.Homotopy f g) : MorphismProperty SimplexCategory :=
  fun a b θ ↦ (X ⊗ Δ[1]).map θ.op ≫ app H (op a) = app H (op b) ≫ Y.map θ.op

scoped instance (H : SimplicialObject.Homotopy f g) : (natProp H).IsMultiplicative where
  id_mem a := by
    change (X ⊗ Δ[1]).map (𝟙 (op a)) ≫ _ = _ ≫ Y.map (𝟙 (op a))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  comp_mem {a b c} θ θ' h h' := by
    change (X ⊗ Δ[1]).map (θ'.op ≫ θ.op) ≫ _ = _ ≫ Y.map (θ'.op ≫ θ.op)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, h, ← Category.assoc, h',
      Category.assoc]

noncomputable def toHomotopy (H : SimplicialObject.Homotopy f g) : SSet.Homotopy f g where
  h :=
    { app := app H
      naturality a b θ := by
        have := SimplexCategory.morphismProperty_eq_top (natProp H)
          (fun {n} i ↦ by
            ext ⟨x, α⟩
            obtain ⟨p, rfl⟩ := SSet.stdSimplex.objMk₁_surjective α
            dsimp [app]
            rw [e_symm]
            exact val_δ H n i p x)
          (fun {n} i ↦ by
            ext ⟨x, α⟩
            obtain ⟨p, rfl⟩ := SSet.stdSimplex.objMk₁_surjective α
            dsimp [app]
            rw [e_symm]
            exact val_σ H n i p x)
        have h := congrArg (fun W ↦ W θ.unop) this
        simp only [MorphismProperty.top_apply, eq_iff_iff, iff_true] at h
        exact h }
  h₀ := by
    ext ⟨⟨m⟩⟩ x
    have : (SSet.ι₀.app _ x).2 = SSet.stdSimplex.objMk₁.{uDK} (Fin.last (m + 1)) := by
      ext k : 1
      exact (SSet.stdSimplex.objMk₁_of_castSucc_lt.{uDK} _ _ (Fin.castSucc_lt_last k)).symm
    change val H m ((e m).symm (SSet.ι₀.app _ x).2) x = _
    rw [this, e_symm, val_last]
    rfl
  h₁ := by
    ext ⟨⟨m⟩⟩ x
    have : (SSet.ι₁.app _ x).2 = SSet.stdSimplex.objMk₁.{uDK} (0 : Fin (m + 2)) := by
      ext k : 1
      exact (SSet.stdSimplex.objMk₁_of_le_castSucc.{uDK} _ _ (Fin.zero_le _)).symm
    change val H m ((e m).symm (SSet.ι₁.app _ x).2) x = _
    rw [this, e_symm, val_zero]
    rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp at hx

end CombHomotopy

theorem isWeakEquivalence_of_extraDegeneracy {X : SimplicialObject.Augmented (Type uDK)}
    (ed : X.ExtraDegeneracy) : SSet.IsWeakEquivalence X.hom :=
  WeakEq.isWeakEquivalence_of_section ed.section_comp_hom
    ⟨CombHomotopy.toHomotopy ed.homotopy⟩

def augHom {I : Type uDK} [SmallCategory I] (cat : SimplicialObject (CategoryOn.{uDK} I))
    (π : cat ⟶ (SimplicialObject.const _).obj (CategoryOn.mk ‹SmallCategory I›)) (i j : I) :
    SimplicialObject.Augmented (Type uDK) where
  left := CategoryOn.homSSet cat i j
  right := (i ⟶ j)
  hom := CategoryOn.homSSetMap π i j

def resolutionOfExtraDegeneracy {I : Type uDK} [SmallCategory I]
    (cat : SimplicialObject (CategoryOn.{uDK} I))
    (π : cat ⟶ (SimplicialObject.const _).obj (CategoryOn.mk ‹SmallCategory I›))
    (ed : ∀ i j : I, (augHom cat π i j).ExtraDegeneracy) : Resolution I where
  cat := cat
  π := π
  isWeakEquivalence i j := isWeakEquivalence_of_extraDegeneracy (ed i j)

namespace Pullback

variable {I : Type uDK} [SmallCategory I] (R : Resolution I) (X : I ⥤ SSet.{uDK})

def pi (k : SimplexCategoryᵒᵖ) {i j : (R.cat.obj k).Obj} (f : i ⟶ j) :
    @Quiver.Hom I _ i j :=
  (R.π.app k).map f

theorem pi_id (k : SimplexCategoryᵒᵖ) (i : (R.cat.obj k).Obj) :
    pi R k (𝟙 i) = 𝟙 (show I from i) :=
  (R.π.app k).map_id i

theorem pi_comp (k : SimplexCategoryᵒᵖ) {i j l : (R.cat.obj k).Obj} (f : i ⟶ j) (g : j ⟶ l) :
    pi R k (f ≫ g) = pi R k f ≫ pi R k g :=
  (R.π.app k).map_comp f g

def lev (k : SimplexCategoryᵒᵖ) : (R.cat.obj k).Obj ⥤ Type uDK where
  obj i := (X.obj i).obj k
  map {i j} f := (X.map (pi R k f)).app k
  map_id i := by
    rw [pi_id]
    exact (congrArg (fun φ ↦ NatTrans.app φ k) (X.map_id (show I from i))).trans rfl
  map_comp {i j l} f g := by
    rw [pi_comp]
    exact (congrArg (fun φ ↦ NatTrans.app φ k) (X.map_comp (pi R k f) (pi R k g))).trans rfl

theorem π_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {i j : I}
    (f : @Quiver.Hom (R.cat.obj k).Obj _ i j) :
    pi R k' ((R.cat.map θ).map f) = pi R k f := by
  have h := R.π.naturality θ
  exact congrArg (fun F : CategoryOn.Hom _ _ ↦ F.map f) h

def levMap {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    (lev R X k).Elements ⥤ (lev R X k').Elements where
  obj e := ⟨e.1, (X.obj e.1).map θ e.2⟩
  map {e e'} p := ⟨(R.cat.map θ).map p.1, by
    change (X.map (pi R k' ((R.cat.map θ).map p.1))).app k'
      ((X.obj e.1).map θ e.2) = (X.obj e'.1).map θ e'.2
    refine (congrArg (fun g ↦ (X.map g).app k' ((X.obj e.1).map θ e.2)) (π_map R θ p.1)).trans ?_
    refine (ConcreteCategory.congr_hom ((X.map (pi R k p.1)).naturality θ) e.2).trans ?_
    exact congrArg (ConcreteCategory.hom ((X.obj e'.1).map θ)) p.2⟩
  map_id e := by
    apply CategoryOfElements.ext
    exact (R.cat.map θ).map_id e.1
  map_comp p q := by
    apply CategoryOfElements.ext
    exact (R.cat.map θ).map_comp p.1 q.1

theorem eqToHom_val {C : Type*} [Category C] {F : C ⥤ Type uDK} {x y : F.Elements} (h : x = y) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

theorem lev_map_eqToHom (k : SimplexCategoryᵒᵖ) (i : (R.cat.obj k).Obj) (h : i = i)
    (x : (lev R X k).obj i) : (lev R X k).map (eqToHom h) x = x := by
  rw [eqToHom_refl]
  exact ConcreteCategory.congr_hom ((lev R X k).map_id i) x

theorem elem_sigma_eq {C : Type*} [Category C] {F : C ⥤ Type uDK} (e : F.Elements) {j : C}
    {y : F.obj j} (g : e.1 ⟶ j) (hg : F.map g e.2 = y) :
    (⟨⟨j, y⟩, ⟨g, hg⟩⟩ : Σ e' : F.Elements, e ⟶ e') = ⟨⟨j, F.map g e.2⟩, ⟨g, rfl⟩⟩ := by
  subst hg
  rfl

theorem eqToHom_sandwich {C : Type*} [Category C] {a b : C} (f : a ⟶ b) (h : a = a)
    (h' : b = b) : f = eqToHom h ≫ f ≫ eqToHom h' := by
  simp

def elements : SimplicialObject Cat.{uDK, uDK} where
  obj k := Cat.of (lev R X k).Elements
  map θ := (levMap R X θ).toCatHom
  map_id k := by
    refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun e ↦ ?_) (fun e e' p ↦ ?_))
    · refine Functor.Elements.ext _ _ rfl ?_
      refine (lev_map_eqToHom R X k e.1 _ _).trans ?_
      exact ConcreteCategory.congr_hom ((X.obj e.1).map_id k) e.2
    · apply CategoryOfElements.ext
      erw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, eqToHom_val, eqToHom_val]
      have h1 : (R.cat.map (𝟙 k)).map p.1 = p.1 := by
        rw [R.cat.map_id]
        rfl
      exact h1.trans (eqToHom_sandwich _ _ _)
  map_comp {k₁ k₂ k₃} θ θ' := by
    refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun e ↦ ?_) (fun e e' p ↦ ?_))
    · refine Functor.Elements.ext _ _ rfl ?_
      refine (lev_map_eqToHom R X k₃ e.1 _ _).trans ?_
      exact ConcreteCategory.congr_hom ((X.obj e.1).map_comp θ θ') e.2
    · apply CategoryOfElements.ext
      erw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, eqToHom_val, eqToHom_val]
      have h1 : (R.cat.map (θ ≫ θ')).map p.1 = (R.cat.map θ').map ((R.cat.map θ).map p.1) := by
        rw [R.cat.map_comp]
        rfl
      exact h1.trans (eqToHom_sandwich _ _ _)

def pullback : SSet.SimplicialDiagram R.cat where
  elements := elements R X
  proj :=
    { app k := (CategoryOfElements.π (lev R X k)).toCatHom
      naturality _ _ _ := rfl }
  lift_unique k e j f := by
    refine ⟨⟨⟨j, (lev R X k).map f e.2⟩, ⟨f, rfl⟩⟩, ⟨rfl, Category.comp_id _⟩, ?_⟩
    intro q ⟨h, hf⟩
    obtain ⟨⟨j', y⟩, ⟨g, hg⟩⟩ := q
    refine (elem_sigma_eq (F := lev R X k) e g hg).trans ?_
    change j' = j at h
    subst h
    change g ≫ eqToHom rfl = f at hf
    rw [eqToHom_refl, Category.comp_id] at hf
    subst hf
    rfl

end Pullback

namespace BarExtra

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} {adj : L ⊣ R} {X : D}

def aug (B : adj.BarResolution X) : SimplicialObject.Augmented D where
  left := B.toAugmented.left
  right := X
  hom := B.toAugmented.hom ≫ (SimplicialObject.const D).map B.isoRight.hom

theorem barFace_succ (k : ℕ) (i : Fin (k + 1)) :
    adj.toComonad.barFace X (k + 1) i.succ = adj.toComonad.map (adj.toComonad.barFace X k i) := by
  obtain ⟨i, hi⟩ := i
  rfl

theorem barDegeneracy_succ (k : ℕ) (i : Fin (k + 1)) :
    adj.toComonad.barDegeneracy X (k + 1) i.succ =
      adj.toComonad.map (adj.toComonad.barDegeneracy X k i) := by
  obtain ⟨i, hi⟩ := i
  rfl

theorem barFace_zero (k : ℕ) :
    adj.toComonad.barFace X k 0 = adj.toComonad.ε.app (adj.toComonad.barObj X k) := by
  cases k <;> rfl

theorem barDegeneracy_zero (k : ℕ) :
    adj.toComonad.barDegeneracy X k 0 = adj.toComonad.δ.app (adj.toComonad.barObj X k) := by
  cases k <;> rfl

def ηb (k : ℕ) : R.obj (adj.toComonad.barObj X k) ⟶ R.obj (adj.toComonad.barObj X (k + 1)) :=
  adj.unit.app (R.obj (adj.toComonad.barObj X k))

theorem triF (k : ℕ) : ηb (adj := adj) (X := X) k ≫ R.map (adj.toComonad.barFace X k 0) = 𝟙 _ := by
  cases k <;> exact adj.right_triangle_components _

theorem natF (k : ℕ) (i : Fin (k + 1)) :
    ηb (adj := adj) (k + 1) ≫ R.map (adj.toComonad.barFace X (k + 1) i.succ) =
      R.map (adj.toComonad.barFace X k i) ≫ ηb k := by
  rw [barFace_succ]; exact (adj.unit.naturality (R.map _)).symm

theorem natD (k : ℕ) (i : Fin (k + 1)) :
    ηb (adj := adj) (k + 1) ≫ R.map (adj.toComonad.barDegeneracy X (k + 1) i.succ) =
      R.map (adj.toComonad.barDegeneracy X k i) ≫ ηb (k + 2) := by
  rw [barDegeneracy_succ]; exact (adj.unit.naturality (R.map _)).symm

variable (B : adj.BarResolution X)

theorem hom_eq_D : B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom =
    (B.iso 0).hom ≫ adj.toComonad.barFace X 0 0 :=
  (Iso.eq_comp_inv _).1 (B.hom_eq.trans (Category.assoc _ _ _).symm)

theorem hom_eq' : R.map (B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom) =
    R.map (B.iso 0).hom ≫ R.map (adj.toComonad.barFace X 0 0) :=
  (congrArg R.map (hom_eq_D B)).trans (R.map_comp _ _)

theorem natF0 : ηb (adj := adj) (X := X) (0 + 1) ≫ R.map (adj.toComonad.barFace X (0 + 1) 1) =
    R.map (adj.toComonad.barFace X 0 0) ≫ ηb 0 :=
  natF 0 0

def s' : R.obj (adj.toComonad.barObj X 0) ⟶ R.obj (B.toAugmented.left _⦋0⦌) :=
  ηb 0 ≫ R.map (B.iso 0).inv

def s (n : ℕ) : R.obj (B.toAugmented.left _⦋n⦌) ⟶ R.obj (B.toAugmented.left _⦋n + 1⦌) :=
  R.map (B.iso n).hom ≫ ηb (n + 1) ≫ R.map (B.iso (n + 1)).inv

theorem s'_comp : s' B ≫ R.map (B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom) = 𝟙 _ := by
  rw [hom_eq']
  erw [Category.assoc, Iso.map_inv_hom_id_assoc]
  exact triF (adj := adj) 0

theorem s0_δ1' : s B 0 ≫ R.map (B.toAugmented.left.δ 1) =
    (R.map (B.iso 0).hom ≫ R.map (adj.toComonad.barFace X 0 0)) ≫ s' B := by
  rw [B.δ_eq]
  simp only [s, s', Category.assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% (natF0 (adj := adj))]

theorem s0_δ1 : s B 0 ≫ R.map (B.toAugmented.left.δ 1) =
    R.map (B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom) ≫ s' B :=
  (s0_δ1' B).trans (congrArg (· ≫ s' B) (hom_eq' B).symm)

theorem s_δ0 (n : ℕ) : s B n ≫ R.map (B.toAugmented.left.δ 0) = 𝟙 _ := by
  rw [B.δ_eq]
  simp only [s, Category.assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% (triF (adj := adj)), Iso.map_hom_inv_id]

theorem s_δ (n : ℕ) (i : Fin (n + 2)) : s B (n + 1) ≫ R.map (B.toAugmented.left.δ i.succ) =
    R.map (B.toAugmented.left.δ i) ≫ s B n := by
  rw [B.δ_eq, B.δ_eq]
  simp only [s, Category.assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% (natF (adj := adj))]

theorem s_σ (n : ℕ) (i : Fin (n + 1)) : s B n ≫ R.map (B.toAugmented.left.σ i.succ) =
    R.map (B.toAugmented.left.σ i) ≫ s B (n + 1) := by
  rw [B.σ_eq, B.σ_eq]
  simp only [s, Category.assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% (natD (adj := adj))]

def extraDegeneracy :
    (((SimplicialObject.Augmented.whiskering _ _).obj R).obj (aug B)).ExtraDegeneracy where
  s' := s' B
  s := s B
  s'_comp_ε := (congrArg (s' B ≫ ·) (Category.comp_id _)).trans (s'_comp B)
  s₀_comp_δ₁ := (s0_δ1 B).trans (congrArg (· ≫ s' B) (Category.comp_id _).symm)
  s_comp_δ₀ := s_δ0 B
  s_comp_δ := s_δ B
  s_comp_σ := s_σ B

end BarExtra

def resolutionOfFreeBar {I : Type uDK} [SmallCategory I]
    (B : GraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory I›)) : Resolution I :=
  resolutionOfExtraDegeneracy B.toAugmented.left (BarExtra.aug B).hom fun i j =>
    (BarExtra.extraDegeneracy B).map (Pi.eval _ (i, j))

noncomputable def resolutionOfPointedFreeBar {I : Type uDK} [SmallCategory I]
    (B : PointedGraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory I›)) : Resolution I :=
  resolutionOfExtraDegeneracy B.toAugmented.left (BarExtra.aug B).hom fun i j =>
    (BarExtra.extraDegeneracy B).map (Under.forget _ ⋙ Pi.eval _ (i, j))

theorem resolutionOfFreeBar_π_zero {I : Type uDK} [SmallCategory I]
    (B : GraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory I›)) :
    (resolutionOfFreeBar B).π.app (Opposite.op ⦋0⦌) =
      (B.iso 0).hom ≫ GraphOn.freeAdjunction.counit.app (CategoryOn.mk ‹SmallCategory I›) :=
  BarExtra.hom_eq_D B

theorem resolutionOfFreeBar_first {I : Type uDK} [SmallCategory I]
    (B : GraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory I›)) (i j : I) :
    ∃ g : CategoryOn.homSSet ((SimplicialObject.const _).obj (CategoryOn.mk ‹SmallCategory I›))
        i j ⟶ CategoryOn.homSSet (resolutionOfFreeBar B).cat i j,
      g ≫ CategoryOn.homSSetMap (resolutionOfFreeBar B).π i j = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (CategoryOn.homSSetMap (resolutionOfFreeBar B).π i j ≫ g) (𝟙 _)) :=
  let ed : (augHom (resolutionOfFreeBar B).cat (resolutionOfFreeBar B).π i j).ExtraDegeneracy :=
    (BarExtra.extraDegeneracy B).map (Pi.eval _ (i, j))
  ⟨ed.section_, ed.section_comp_hom, ⟨CombHomotopy.toHomotopy ed.homotopy⟩⟩

section DKSep

open scoped FreeCat

def wD (i : Fin 3) : FreeCat.Vert (FreeCat.forget fin3Cat) := i

def path012D : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ (0 : Fin 3) (2 : Fin 3) :=
  (Quiver.Hom.toPath (V := FreeCat.Vert (FreeCat.forget fin3Cat)) (a := wD 0) (b := wD 1)
    (⟨⟨by decide⟩⟩ : FreeCat.forget fin3Cat (0, 1))).cons
    (show wD 1 ⟶ wD 2 from (⟨⟨by decide⟩⟩ : FreeCat.forget fin3Cat (1, 2)))

def path02D : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ (0 : Fin 3) (2 : Fin 3) :=
  Quiver.Hom.toPath (V := FreeCat.Vert (FreeCat.forget fin3Cat)) (a := wD 0) (b := wD 2)
    (⟨⟨by decide⟩⟩ : FreeCat.forget fin3Cat (0, 2))

attribute [local instance] Preorder.smallCategory in
theorem resolutionOfFreeBar_sep (B : GraphOn.FreeBarResolution fin3Cat) :
    ¬ Function.Injective
      (((resolutionOfFreeBar (I := Fin 3) B).π.app (Opposite.op ⦋0⦌)).map (s := 0) (t := 2)) := by
  intro h
  have key : ∀ p : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _
      (0 : Fin 3) (2 : Fin 3), (B.iso 0).hom.map ((B.iso 0).inv.map p) = p := fun p =>
    congrArg (fun F => CategoryOn.Hom.map (s := 0) (t := 2) F p) (B.iso 0).inv_hom_id
  have e := h (a₁ := (B.iso 0).inv.map path012D) (a₂ := (B.iso 0).inv.map path02D)
    (Subsingleton.elim (α := ULift (PLift ((0 : Fin 3) ≤ 2))) _ _)
  have e' := (key _).symm.trans ((congrArg (B.iso 0).hom.map e).trans (key _))
  exact absurd (congrArg (Quiver.Path.length (V := FreeCat.Vert (FreeCat.forget fin3Cat))) e' :
    2 = 1) (by decide)

end DKSep

namespace Pullback

variable {I : Type uDK} [SmallCategory I] (R : Resolution I) (X : I ⥤ SSet.{uDK})

def srepZeroEquiv (k : ℕ) :
    ((pullback R X).simplicialReplacement.obj (Opposite.op ⦋0⦌)).obj (Opposite.op ⦋k⦌) ≃
      Σ i : I, (X.obj i).obj (Opposite.op ⦋k⦌) where
  toFun F := (F.obj 0).unop
  invFun e := ComposableArrows.mk₀ (Opposite.op e)
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := rfl

def srepOne (k : ℕ) {i j : (R.cat.obj (op ⦋k⦌)).Obj} (f : i ⟶ j) (x : (X.obj i).obj (op ⦋k⦌)) :
    ((pullback R X).simplicialReplacement.obj (op ⦋1⦌)).obj (op ⦋k⦌) :=
  ComposableArrows.mk₁ (Quiver.Hom.op
    (⟨f, rfl⟩ : @Quiver.Hom (lev R X (op ⦋k⦌)).Elements _ ⟨i, x⟩
      ⟨j, (lev R X (op ⦋k⦌)).map f x⟩))

theorem srepOne_faces (k : ℕ) {i j : (R.cat.obj (op ⦋k⦌)).Obj} (f : i ⟶ j)
    (x : (X.obj i).obj (op ⦋k⦌)) :
    srepZeroEquiv R X k (((pullback R X).simplicialReplacement.map
        (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋k⦌) (srepOne R X k f x)) = ⟨i, x⟩ ∧
    srepZeroEquiv R X k (((pullback R X).simplicialReplacement.map
        (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋k⦌) (srepOne R X k f x)) =
      ⟨j, (X.map (pi R (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩ :=
  ⟨rfl, rfl⟩

theorem srepOne_eq_mk₁ (k : ℕ) {i j : (R.cat.obj (op ⦋k⦌)).Obj} (f : i ⟶ j)
    (x : (X.obj i).obj (op ⦋k⦌)) (y : (X.obj j).obj (op ⦋k⦌))
    (hf : (lev R X (op ⦋k⦌)).map f x = y) :
    srepOne R X k f x = ComposableArrows.mk₁ (Quiver.Hom.op
      (⟨f, hf⟩ : @Quiver.Hom (lev R X (op ⦋k⦌)).Elements _ ⟨i, x⟩ ⟨j, y⟩)) := by
  subst hf
  rfl

def srepOneEquiv (k : ℕ) :
    ((pullback R X).simplicialReplacement.obj (op ⦋1⦌)).obj (op ⦋k⦌) ≃
      Σ i j : (R.cat.obj (op ⦋k⦌)).Obj, (i ⟶ j) × (X.obj i).obj (op ⦋k⦌) where
  toFun F := ⟨(F.obj 1).unop.1, (F.obj 0).unop.1, (F.map' 0 1).unop.1, (F.obj 1).unop.2⟩
  invFun p := srepOne R X k p.2.2.1 p.2.2.2
  left_inv F := by
    obtain ⟨⟨j, y⟩, ⟨i, x⟩, ⟨⟨g, hg⟩⟩, rfl⟩ := ComposableArrows.mk₁_surjective F
    exact srepOne_eq_mk₁ R X k g x y hg
  right_inv _ := rfl

theorem srepZeroEquiv_natural (k k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
    (F : ((pullback R X).simplicialReplacement.obj (op ⦋0⦌)).obj (op ⦋k⦌)) :
    srepZeroEquiv R X k' (((pullback R X).simplicialReplacement.obj (op ⦋0⦌)).map θ.op F) =
      ⟨(srepZeroEquiv R X k F).1, (X.obj (srepZeroEquiv R X k F).1).map θ.op
        (srepZeroEquiv R X k F).2⟩ :=
  rfl

theorem srepOne_natural (k k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) {i j : (R.cat.obj (op ⦋k⦌)).Obj}
    (f : i ⟶ j) (x : (X.obj i).obj (op ⦋k⦌)) :
    ((pullback R X).simplicialReplacement.obj (op ⦋1⦌)).map θ.op (srepOne R X k f x) =
      srepOne R X k' (i := i) (j := j) ((R.cat.map θ.op).map f) ((X.obj i).map θ.op x) :=
  (srepOneEquiv R X k').injective rfl

theorem srep_degen (k : ℕ) (i : (R.cat.obj (op ⦋k⦌)).Obj) (x : (X.obj i).obj (op ⦋k⦌)) :
    srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
        (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋k⦌) ((srepZeroEquiv R X k).symm ⟨i, x⟩)) =
      ⟨i, i, 𝟙 i, x⟩ :=
  rfl

def srepTwo (k : ℕ) {i j l : (R.cat.obj (op ⦋k⦌)).Obj} (f : i ⟶ j) (g : j ⟶ l)
    (x : (X.obj i).obj (op ⦋k⦌)) :
    ((pullback R X).simplicialReplacement.obj (op ⦋2⦌)).obj (op ⦋k⦌) :=
  ComposableArrows.mk₂
    (Quiver.Hom.op (⟨g, rfl⟩ : @Quiver.Hom (lev R X (op ⦋k⦌)).Elements _
      ⟨j, (lev R X (op ⦋k⦌)).map f x⟩
      ⟨l, (lev R X (op ⦋k⦌)).map g ((lev R X (op ⦋k⦌)).map f x)⟩))
    (Quiver.Hom.op (⟨f, rfl⟩ : @Quiver.Hom (lev R X (op ⦋k⦌)).Elements _ ⟨i, x⟩
      ⟨j, (lev R X (op ⦋k⦌)).map f x⟩))

theorem srepTwo_faces (k : ℕ) {i j l : (R.cat.obj (op ⦋k⦌)).Obj} (f : i ⟶ j) (g : j ⟶ l)
    (x : (X.obj i).obj (op ⦋k⦌)) :
    srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
        (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋k⦌) (srepTwo R X k f g x)) =
      ⟨i, j, f, x⟩ ∧
    srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
        (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋k⦌) (srepTwo R X k f g x)) =
      ⟨i, l, f ≫ g, x⟩ ∧
    srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
        (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋k⦌) (srepTwo R X k f g x)) =
      ⟨j, l, g, (X.map (pi R (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem srep_first (k : ℕ) :
    Function.Bijective (srepZeroEquiv R X k) ∧
    Function.Bijective (fun p : Σ i j : (R.cat.obj (op ⦋k⦌)).Obj,
        (i ⟶ j) × (X.obj i).obj (op ⦋k⦌) => srepOne R X k p.2.2.1 p.2.2.2) ∧
    (∀ (i j : (R.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (x : (X.obj i).obj (op ⦋k⦌)),
      srepZeroEquiv R X k (((pullback R X).simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋k⦌) (srepOne R X k f x)) = ⟨i, x⟩ ∧
      srepZeroEquiv R X k (((pullback R X).simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋k⦌) (srepOne R X k f x)) =
        ⟨j, (X.map (pi R (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩) ∧
    (∀ (i j l : (R.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (g : j ⟶ l)
      (x : (X.obj i).obj (op ⦋k⦌)),
      srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋k⦌) (srepTwo R X k f g x)) =
        ⟨i, j, f, x⟩ ∧
      srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋k⦌) (srepTwo R X k f g x)) =
        ⟨i, l, f ≫ g, x⟩ ∧
      srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
          (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋k⦌) (srepTwo R X k f g x)) =
        ⟨j, l, g, (X.map (pi R (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩) ∧
    (∀ (i : (R.cat.obj (op ⦋k⦌)).Obj) (x : (X.obj i).obj (op ⦋k⦌)),
      srepOneEquiv R X k (((pullback R X).simplicialReplacement.map
          (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋k⦌)
          ((srepZeroEquiv R X k).symm ⟨i, x⟩)) = ⟨i, i, 𝟙 i, x⟩) ∧
    (∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
      (F : ((pullback R X).simplicialReplacement.obj (op ⦋0⦌)).obj (op ⦋k⦌)),
      srepZeroEquiv R X k' (((pullback R X).simplicialReplacement.obj (op ⦋0⦌)).map θ.op F) =
        ⟨(srepZeroEquiv R X k F).1, (X.obj (srepZeroEquiv R X k F).1).map θ.op
          (srepZeroEquiv R X k F).2⟩) ∧
    ∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (i j : (R.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j)
      (x : (X.obj i).obj (op ⦋k⦌)),
      ((pullback R X).simplicialReplacement.obj (op ⦋1⦌)).map θ.op (srepOne R X k f x) =
        srepOne R X k' (i := i) (j := j) ((R.cat.map θ.op).map f) ((X.obj i).map θ.op x) :=
  ⟨(srepZeroEquiv R X k).bijective, (srepOneEquiv R X k).symm.bijective,
    fun _ _ f x => srepOne_faces R X k f x, fun _ _ _ f g x => srepTwo_faces R X k f g x,
    fun i x => srep_degen R X k i x, srepZeroEquiv_natural R X k,
    fun k' θ _ _ f x => srepOne_natural R X k k' θ f x⟩

end Pullback

noncomputable def dwyerKanBar : GraphOn.FreeBarResolution fin3Cat :=
  ComonadRes.barResolution GraphOn.freeAdjunction.toComonad fin3Cat

noncomputable def dwyerKanResolution : CategoryTheory.Resolution (Fin 3) :=
  resolutionOfFreeBar (I := Fin 3) dwyerKanBar

theorem dwyerKanResolution_obj : ∀ k : ℕ, dwyerKanResolution.cat.obj (op ⦋k⦌) =
    GraphOn.freeAdjunction.toComonad.barObj fin3Cat (k + 1) :=
  fun _ => rfl

theorem dwyerKanResolution_δ : ∀ (k : ℕ) (i : Fin (k + 2)), dwyerKanResolution.cat.δ i =
    GraphOn.freeAdjunction.toComonad.barFace fin3Cat (k + 1) i :=
  fun _ i => ComonadRes.simplicial_δ _ _ i

theorem dwyerKanResolution_σ : ∀ (k : ℕ) (i : Fin (k + 1)), dwyerKanResolution.cat.σ i =
    GraphOn.freeAdjunction.toComonad.barDegeneracy fin3Cat k i :=
  fun _ i => ComonadRes.simplicial_σ _ _ i

theorem dwyerKanResolution_π_zero : dwyerKanResolution.π.app (op ⦋0⦌) =
    GraphOn.freeAdjunction.counit.app fin3Cat :=
  (resolutionOfFreeBar_π_zero dwyerKanBar).trans (Category.id_comp _)

theorem dwyerKanResolution_π_zero_eq_counit : ∀ (s t : Fin 3)
    (p : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ s t),
    (dwyerKanResolution.π.app (op ⦋0⦌)).map p = dwyerKanCounit.map p :=
  fun s t p => (congrArg (fun F : CategoryOn.Hom _ _ => F.map p) dwyerKanResolution_π_zero).trans
    (dwyerKanCounit_eq_freeAdjunction_counit s t p).symm

theorem dwyerKanResolution_first : ∀ i j : Fin 3,
    SSet.IsWeakEquivalence (CategoryOn.homSSetMap dwyerKanResolution.π i j) ∧
    ∃ g : CategoryOn.homSSet ((SimplicialObject.const _).obj fin3Cat) i j ⟶
        CategoryOn.homSSet dwyerKanResolution.cat i j,
      g ≫ CategoryOn.homSSetMap dwyerKanResolution.π i j = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (CategoryOn.homSSetMap dwyerKanResolution.π i j ≫ g) (𝟙 _)) :=
  fun i j => ⟨dwyerKanResolution.isWeakEquivalence i j, resolutionOfFreeBar_first dwyerKanBar i j⟩

theorem dwyerKanResolution_sep_not_injective :
    ¬ Function.Injective ((dwyerKanResolution.π.app (op ⦋0⦌)).map (s := 0) (t := 2)) :=
  resolutionOfFreeBar_sep dwyerKanBar

theorem dwyerKanResolution_sep_infinite :
    Infinite (@Quiver.Hom (dwyerKanResolution.cat.obj (op ⦋0⦌)).Obj _ (0 : Fin 3) (0 : Fin 3)) ∧
      Subsingleton (@Quiver.Hom fin3Cat.Obj _ (0 : Fin 3) (0 : Fin 3)) :=
  dwyerKanCounit_sep_infinite

def edge012 : @Quiver.Hom (GraphOn.freeAdjunction.toComonad.barObj fin3Cat 2).Obj _
    (0 : Fin 3) (2 : Fin 3) :=
  @Quiver.Hom.toPath _
    (CategoryOn.forget.obj (GraphOn.free.obj (CategoryOn.forget.obj fin3Cat))).quiver 0 2 path012

theorem dwyerKanResolution_sep_faces :
    (dwyerKanResolution.cat.δ (0 : Fin 2)).map edge012 ≠
      (dwyerKanResolution.cat.δ (1 : Fin 2)).map edge012 := by
  have h0 : (dwyerKanResolution.cat.δ (0 : Fin 2)).map edge012 =
      (GraphOn.freeAdjunction.toComonad.barFace fin3Cat 1 0).map edge012 :=
    congrArg (fun F : CategoryOn.Hom _ _ => F.map edge012) (dwyerKanResolution_δ 0 0)
  have h1 : (dwyerKanResolution.cat.δ (1 : Fin 2)).map edge012 =
      (GraphOn.freeAdjunction.toComonad.barFace fin3Cat 1 1).map edge012 :=
    congrArg (fun F : CategoryOn.Hom _ _ => F.map edge012) (dwyerKanResolution_δ 0 1)
  intro h
  have h' := h0.symm.trans (h.trans h1)
  exact absurd (congrArg (@Quiver.Path.length _ (CategoryOn.forget.obj fin3Cat).quiver 0 2) h' :
    2 = 1) (by decide)

def homFromOne : Fin 3 ⥤ SSet.{0} :=
  coyoneda.obj (op (1 : Fin 3)) ⋙ Functor.const SimplexCategoryᵒᵖ

noncomputable def dwyerKanDiagram : SSet.SimplicialDiagram dwyerKanResolution.cat :=
  Pullback.pullback dwyerKanResolution homFromOne

theorem dwyerKanDiagram_first : ∀ k : ℕ,
    Function.Bijective (Pullback.srepZeroEquiv dwyerKanResolution homFromOne k) ∧
    Function.Bijective (fun p : Σ i j : (dwyerKanResolution.cat.obj (op ⦋k⦌)).Obj,
        (i ⟶ j) × (homFromOne.obj i).obj (op ⦋k⦌) => Pullback.srepOne dwyerKanResolution homFromOne
            k p.2.2.1 p.2.2.2) ∧
    (∀ (i j : (dwyerKanResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (x : (homFromOne.obj i).obj (op
        ⦋k⦌)),
      Pullback.srepZeroEquiv dwyerKanResolution homFromOne k
          ((dwyerKanDiagram.simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋k⦌) (Pullback.srepOne dwyerKanResolution
              homFromOne k f x)) = ⟨i, x⟩ ∧
      Pullback.srepZeroEquiv dwyerKanResolution homFromOne k
          ((dwyerKanDiagram.simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋k⦌) (Pullback.srepOne dwyerKanResolution
              homFromOne k f x)) =
        ⟨j, (homFromOne.map (Pullback.pi dwyerKanResolution (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩) ∧
    (∀ (i j l : (dwyerKanResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (g : j ⟶ l)
      (x : (homFromOne.obj i).obj (op ⦋k⦌)),
      Pullback.srepOneEquiv dwyerKanResolution homFromOne k
          ((dwyerKanDiagram.simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo dwyerKanResolution
              homFromOne k f g x)) =
        ⟨i, j, f, x⟩ ∧
      Pullback.srepOneEquiv dwyerKanResolution homFromOne k
          ((dwyerKanDiagram.simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo dwyerKanResolution
              homFromOne k f g x)) =
        ⟨i, l, f ≫ g, x⟩ ∧
      Pullback.srepOneEquiv dwyerKanResolution homFromOne k
          ((dwyerKanDiagram.simplicialReplacement.map
          (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo dwyerKanResolution
              homFromOne k f g x)) =
        ⟨j, l, g, (homFromOne.map (Pullback.pi dwyerKanResolution (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩) ∧
    (∀ (i : (dwyerKanResolution.cat.obj (op ⦋k⦌)).Obj) (x : (homFromOne.obj i).obj (op ⦋k⦌)),
      Pullback.srepOneEquiv dwyerKanResolution homFromOne k
          ((dwyerKanDiagram.simplicialReplacement.map
          (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋k⦌)
          ((Pullback.srepZeroEquiv dwyerKanResolution homFromOne k).symm ⟨i, x⟩)) = ⟨i, i, 𝟙 i, x⟩)
              ∧
    (∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
      (F : (dwyerKanDiagram.simplicialReplacement.obj (op ⦋0⦌)).obj (op ⦋k⦌)),
      Pullback.srepZeroEquiv dwyerKanResolution homFromOne k'
          ((dwyerKanDiagram.simplicialReplacement.obj (op ⦋0⦌)).map θ.op F) =
        ⟨(Pullback.srepZeroEquiv dwyerKanResolution homFromOne k F).1, (homFromOne.obj
            (Pullback.srepZeroEquiv dwyerKanResolution homFromOne k F).1).map θ.op
          (Pullback.srepZeroEquiv dwyerKanResolution homFromOne k F).2⟩) ∧
    ∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (i j : (dwyerKanResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j)
      (x : (homFromOne.obj i).obj (op ⦋k⦌)),
      (dwyerKanDiagram.simplicialReplacement.obj (op ⦋1⦌)).map θ.op (Pullback.srepOne
          dwyerKanResolution homFromOne k f x) =
        Pullback.srepOne dwyerKanResolution homFromOne k' (i := i) (j := j)
            ((dwyerKanResolution.cat.map θ.op).map f) ((homFromOne.obj i).map θ.op x) :=
  fun k => Pullback.srep_first dwyerKanResolution homFromOne k

theorem dwyerKanDiagram_sep_fibres :
    (∀ e : dwyerKanDiagram.elements.obj (op ⦋0⦌),
      (dwyerKanDiagram.proj.app (op ⦋0⦌)).toFunctor.obj e ≠ (0 : Fin 3)) ∧
    ∃ e : dwyerKanDiagram.elements.obj (op ⦋0⦌),
      (dwyerKanDiagram.proj.app (op ⦋0⦌)).toFunctor.obj e = (1 : Fin 3) := by
  refine ⟨fun e h => ?_, ⟨⟨(1 : Fin 3), (⟨⟨le_rfl⟩⟩ : ULift (PLift ((1 : Fin 3) ≤ 1)))⟩, rfl⟩⟩
  obtain ⟨i, x⟩ := e
  change i = (0 : Fin 3) at h
  subst h
  exact absurd (show ULift (PLift ((1 : Fin 3) ≤ 0)) from x).down.down (by decide)

theorem dwyerKanDiagram_sep_pointDiagram :
    (∃ e : (HomotopyColimitSanity.pointDiagram dwyerKanResolution.cat).elements.obj (op ⦋0⦌),
      ((HomotopyColimitSanity.pointDiagram dwyerKanResolution.cat).proj.app
        (op ⦋0⦌)).toFunctor.obj e = (0 : Fin 3)) ∧
    ¬ ∃ e : dwyerKanDiagram.elements.obj (op ⦋0⦌),
      (dwyerKanDiagram.proj.app (op ⦋0⦌)).toFunctor.obj e = (0 : Fin 3) :=
  ⟨⟨(0 : Fin 3), rfl⟩, fun ⟨e, h⟩ => dwyerKanDiagram_sep_fibres.1 e h⟩

noncomputable def dwyerKanReducedBar : PointedGraphOn.FreeBarResolution fin3Cat :=
  ComonadRes.barResolution PointedGraphOn.freeAdjunction.toComonad fin3Cat

noncomputable def dwyerKanReducedResolution : CategoryTheory.Resolution (Fin 3) :=
  resolutionOfPointedFreeBar (I := Fin 3) dwyerKanReducedBar

noncomputable def dwyerKanReducedCounit :
    CategoryOn.Hom (PointedGraphOn.free.obj (PointedGraphOn.forget.obj fin3Cat)) fin3Cat :=
  PointedGraphOn.freeAdjunction.counit.app fin3Cat

theorem dwyerKanReducedResolution_obj : ∀ k : ℕ, dwyerKanReducedResolution.cat.obj (op ⦋k⦌) =
    PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat (k + 1) :=
  fun _ => rfl

theorem dwyerKanReducedResolution_δ : ∀ (k : ℕ) (i : Fin (k + 2)),
    dwyerKanReducedResolution.cat.δ i =
      PointedGraphOn.freeAdjunction.toComonad.barFace fin3Cat (k + 1) i :=
  fun _ i => ComonadRes.simplicial_δ _ _ i

theorem dwyerKanReducedResolution_σ : ∀ (k : ℕ) (i : Fin (k + 1)),
    dwyerKanReducedResolution.cat.σ i =
      PointedGraphOn.freeAdjunction.toComonad.barDegeneracy fin3Cat k i :=
  fun _ i => ComonadRes.simplicial_σ _ _ i

theorem dwyerKanReducedResolution_π_zero :
    dwyerKanReducedResolution.π.app (op ⦋0⦌) = dwyerKanReducedCounit :=
  (BarExtra.hom_eq_D dwyerKanReducedBar).trans (Category.id_comp _)

theorem dwyerKanReducedResolution_first : ∀ i j : Fin 3,
    SSet.IsWeakEquivalence (CategoryOn.homSSetMap dwyerKanReducedResolution.π i j) ∧
    ∃ g : CategoryOn.homSSet ((SimplicialObject.const _).obj fin3Cat) i j ⟶
        CategoryOn.homSSet dwyerKanReducedResolution.cat i j,
      g ≫ CategoryOn.homSSetMap dwyerKanReducedResolution.π i j = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (CategoryOn.homSSetMap dwyerKanReducedResolution.π i j ≫ g)
        (𝟙 _)) :=
  fun i j =>
    let ed : (augHom dwyerKanReducedResolution.cat dwyerKanReducedResolution.π
        i j).ExtraDegeneracy :=
      (BarExtra.extraDegeneracy dwyerKanReducedBar).map (Under.forget _ ⋙ Pi.eval _ (i, j))
    ⟨dwyerKanReducedResolution.isWeakEquivalence i j, ed.section_, ed.section_comp_hom,
      ⟨CombHomotopy.toHomotopy ed.homotopy⟩⟩

theorem dwyerKanReducedResolution_sep_not_injective :
    ¬ Function.Injective
      ((dwyerKanReducedResolution.π.app (op ⦋0⦌)).map (s := (0 : Fin 3)) (t := (2 : Fin 3))) :=
  fun h => reducedPath012_ne
    (@h reducedPath012 reducedPath02 (Subsingleton.elim (α := ULift (PLift ((0 : Fin 3) ≤ 2))) _ _))

theorem reducedPath_le {s t : Fin 3} (p : @Quiver.Path _ reducedQuiver s t) : s ≤ t := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans e.1.down.down

theorem reducedPath_zero_eq_nil (p : @Quiver.Path _ reducedQuiver (0 : Fin 3) 0) :
    p = @Quiver.Path.nil _ reducedQuiver 0 := by
  cases p with
  | nil => rfl
  | @cons b _ q e =>
    have hb : b = 0 := le_antisymm e.1.down.down (reducedPath_le q)
    subst hb
    exact absurd ⟨rfl, Subsingleton.elim (α := ULift (PLift ((0 : Fin 3) ≤ 0))) _ _⟩ e.2

theorem dwyerKanReducedResolution_sep_reduced :
    Subsingleton
      (@Quiver.Hom (dwyerKanReducedResolution.cat.obj (op ⦋0⦌)).Obj _ (0 : Fin 3) (0 : Fin 3)) :=
  ⟨fun p q => (reducedPath_zero_eq_nil p).trans (reducedPath_zero_eq_nil q).symm⟩

theorem barFace_one_reducedEdge012 :
    (PointedGraphOn.freeAdjunction.toComonad.barFace fin3Cat 1 1).map reducedEdge012 =
      @Quiver.Hom.toPath _ reducedQuiver 0 2
        ⟨dwyerKanReducedCounit.map (s := (0 : Fin 3)) (t := (2 : Fin 3)) reducedPath012,
          fun h => absurd h.1 (by decide)⟩ :=
  (Category.id_comp _).trans (dif_neg (fun h => absurd h.1 (by decide)))

theorem dwyerKanReducedResolution_sep_faces :
    (dwyerKanReducedResolution.cat.δ (0 : Fin 2)).map reducedEdge012 ≠
      (dwyerKanReducedResolution.cat.δ (1 : Fin 2)).map reducedEdge012 := by
  have h0 : (dwyerKanReducedResolution.cat.δ (0 : Fin 2)).map reducedEdge012 =
      (PointedGraphOn.freeAdjunction.toComonad.barFace fin3Cat 1 0).map reducedEdge012 :=
    congrArg (fun F : CategoryOn.Hom _ _ => F.map reducedEdge012)
      (dwyerKanReducedResolution_δ 0 0)
  have h1 : (dwyerKanReducedResolution.cat.δ (1 : Fin 2)).map reducedEdge012 =
      (PointedGraphOn.freeAdjunction.toComonad.barFace fin3Cat 1 1).map reducedEdge012 :=
    congrArg (fun F : CategoryOn.Hom _ _ => F.map reducedEdge012)
      (dwyerKanReducedResolution_δ 0 1)
  intro h
  have h' := h0.symm.trans ((h.trans h1).trans barFace_one_reducedEdge012)
  exact absurd (congrArg (@Quiver.Path.length _ reducedQuiver 0 2) h' : 2 = 1) (by decide)

theorem dwyerKanReducedCounit_first :
    (∀ (s t : Fin 3) (e : PointedGraphOn.nonBase (PointedGraphOn.forget.obj fin3Cat) (s, t)),
      dwyerKanReducedCounit.map (s := s) (t := t) (@Quiver.Hom.toPath _ reducedQuiver s t e) =
        e.1) ∧
    ∀ (P : PointedGraphOn (Fin 3)) (ψ : P ⟶ PointedGraphOn.forget.obj fin3Cat),
      ∃! Φ : PointedGraphOn.free.obj P ⟶ fin3Cat,
        PointedGraphOn.freeAdjunction.unit.app P ≫ PointedGraphOn.forget.map Φ = ψ :=
  ⟨fun _ _ _ => Category.id_comp _, fun P ψ =>
    ⟨(PointedGraphOn.freeAdjunction.homEquiv P fin3Cat).symm ψ,
      (PointedGraphOn.freeAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _),
      fun _ hΦ => (Equiv.eq_symm_apply _).2
        ((PointedGraphOn.freeAdjunction.homEquiv_unit _ _ _).trans hΦ)⟩⟩

theorem dwyerKanReducedCounit_sep_not_injective :
    reducedPath012 ≠ reducedPath02 ∧
      dwyerKanReducedCounit.map (s := (0 : Fin 3)) (t := (2 : Fin 3)) reducedPath012 =
        dwyerKanReducedCounit.map (s := (0 : Fin 3)) (t := (2 : Fin 3)) reducedPath02 :=
  ⟨reducedPath012_ne, Subsingleton.elim (α := ULift (PLift ((0 : Fin 3) ≤ 2))) _ _⟩

noncomputable def dwyerKanReducedDiagram :
    SSet.SimplicialDiagram dwyerKanReducedResolution.cat :=
  Pullback.pullback dwyerKanReducedResolution homFromOne

theorem dwyerKanReducedDiagram_first : ∀ k : ℕ,
    Function.Bijective (Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k) ∧
    Function.Bijective (fun p : Σ i j : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj,
        (i ⟶ j) × (homFromOne.obj i).obj (op ⦋k⦌) => Pullback.srepOne dwyerKanReducedResolution
            homFromOne k p.2.2.1 p.2.2.2) ∧
    (∀ (i j : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (x : (homFromOne.obj
        i).obj (op ⦋k⦌)),
      Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k
          ((dwyerKanReducedDiagram.simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋k⦌) (Pullback.srepOne
              dwyerKanReducedResolution homFromOne k f x)) = ⟨i, x⟩ ∧
      Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k
          ((dwyerKanReducedDiagram.simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋k⦌) (Pullback.srepOne
              dwyerKanReducedResolution homFromOne k f x)) =
        ⟨j, (homFromOne.map (Pullback.pi dwyerKanReducedResolution (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩) ∧
    (∀ (i j l : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (g : j ⟶ l)
      (x : (homFromOne.obj i).obj (op ⦋k⦌)),
      Pullback.srepOneEquiv dwyerKanReducedResolution homFromOne k
          ((dwyerKanReducedDiagram.simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo
              dwyerKanReducedResolution homFromOne k f g x)) =
        ⟨i, j, f, x⟩ ∧
      Pullback.srepOneEquiv dwyerKanReducedResolution homFromOne k
          ((dwyerKanReducedDiagram.simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo
              dwyerKanReducedResolution homFromOne k f g x)) =
        ⟨i, l, f ≫ g, x⟩ ∧
      Pullback.srepOneEquiv dwyerKanReducedResolution homFromOne k
          ((dwyerKanReducedDiagram.simplicialReplacement.map
          (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo
              dwyerKanReducedResolution homFromOne k f g x)) =
        ⟨j, l, g, (homFromOne.map (Pullback.pi dwyerKanReducedResolution (op ⦋k⦌) f)).app (op ⦋k⦌)
            x⟩) ∧
    (∀ (i : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (x : (homFromOne.obj i).obj (op ⦋k⦌)),
      Pullback.srepOneEquiv dwyerKanReducedResolution homFromOne k
          ((dwyerKanReducedDiagram.simplicialReplacement.map
          (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋k⦌)
          ((Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k).symm ⟨i, x⟩)) = ⟨i, i, 𝟙
              i, x⟩) ∧
    (∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
      (F : (dwyerKanReducedDiagram.simplicialReplacement.obj (op ⦋0⦌)).obj (op ⦋k⦌)),
      Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k'
          ((dwyerKanReducedDiagram.simplicialReplacement.obj (op ⦋0⦌)).map θ.op F) =
        ⟨(Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k F).1, (homFromOne.obj
            (Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k F).1).map θ.op
          (Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne k F).2⟩) ∧
    ∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (i j : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j)
      (x : (homFromOne.obj i).obj (op ⦋k⦌)),
      (dwyerKanReducedDiagram.simplicialReplacement.obj (op ⦋1⦌)).map θ.op (Pullback.srepOne
          dwyerKanReducedResolution homFromOne k f x) =
        Pullback.srepOne dwyerKanReducedResolution homFromOne k' (i := i) (j := j)
            ((dwyerKanReducedResolution.cat.map θ.op).map f) ((homFromOne.obj i).map θ.op x) :=
  fun k => Pullback.srep_first dwyerKanReducedResolution homFromOne k

theorem dwyerKanReducedDiagram_sep_fibres :
    (∀ e : dwyerKanReducedDiagram.elements.obj (op ⦋0⦌),
      (dwyerKanReducedDiagram.proj.app (op ⦋0⦌)).toFunctor.obj e ≠ (0 : Fin 3)) ∧
    ∃ e : dwyerKanReducedDiagram.elements.obj (op ⦋0⦌),
      (dwyerKanReducedDiagram.proj.app (op ⦋0⦌)).toFunctor.obj e = (1 : Fin 3) := by
  refine ⟨fun e h => ?_, ⟨⟨(1 : Fin 3), (⟨⟨le_rfl⟩⟩ : ULift (PLift ((1 : Fin 3) ≤ 1)))⟩, rfl⟩⟩
  obtain ⟨i, x⟩ := e
  change i = (0 : Fin 3) at h
  subst h
  exact absurd (show ULift (PLift ((1 : Fin 3) ≤ 0)) from x).down.down (by decide)

theorem dwyerKanReducedDiagram_sep_pointDiagram :
    (∃ e : (HomotopyColimitSanity.pointDiagram dwyerKanReducedResolution.cat).elements.obj
        (op ⦋0⦌),
      ((HomotopyColimitSanity.pointDiagram dwyerKanReducedResolution.cat).proj.app
        (op ⦋0⦌)).toFunctor.obj e = (0 : Fin 3)) ∧
    ¬ ∃ e : dwyerKanReducedDiagram.elements.obj (op ⦋0⦌),
      (dwyerKanReducedDiagram.proj.app (op ⦋0⦌)).toFunctor.obj e = (0 : Fin 3) :=
  ⟨⟨(0 : Fin 3), rfl⟩, fun ⟨e, h⟩ => dwyerKanReducedDiagram_sep_fibres.1 e h⟩

theorem dwyerKanFace0_eq_δ : dwyerKanFace0 = dwyerKanReducedResolution.cat.δ (0 : Fin 2) :=
  (dwyerKanReducedResolution_δ 0 0).symm

theorem dwyerKanFace0_sep_faces :
    dwyerKanFace0 ≠ dwyerKanReducedResolution.cat.δ (1 : Fin 2) ∧
      reducedPath012 ≠ reducedPath02 :=
  ⟨fun h => dwyerKanReducedResolution_sep_faces
    (congrArg (fun F : CategoryOn.Hom _ _ => F.map reducedEdge012)
      (dwyerKanFace0_eq_δ.symm.trans h)), reducedPath012_ne⟩

noncomputable def reducedDiagramEdge :
    (dwyerKanReducedDiagram.simplicialReplacement.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  Pullback.srepOne dwyerKanReducedResolution homFromOne 0 (i := (1 : Fin 3)) (j := (2 : Fin 3))
    (@Quiver.Hom.toPath _ reducedQuiver 1 2 r12) (⟨⟨le_rfl⟩⟩ : ULift (PLift ((1 : Fin 3) ≤ 1)))

theorem dwyerKanReducedDiagram_sep_edge :
    (dwyerKanReducedDiagram.simplicialReplacement.map (SimplexCategory.δ (0 : Fin 2)).op).app
        (op ⦋0⦌) reducedDiagramEdge ≠
      (dwyerKanReducedDiagram.simplicialReplacement.map (SimplexCategory.δ (1 : Fin 2)).op).app
        (op ⦋0⦌) reducedDiagramEdge := fun h => by
  have hf := Pullback.srepOne_faces dwyerKanReducedResolution homFromOne 0
    (i := (1 : Fin 3)) (j := (2 : Fin 3)) (@Quiver.Hom.toPath _ reducedQuiver 1 2 r12)
    (⟨⟨le_rfl⟩⟩ : ULift (PLift ((1 : Fin 3) ≤ 1)))
  have e : (1 : Fin 3) = 2 := (congrArg Sigma.fst hf.1).symm.trans
    ((congrArg (fun x => (Pullback.srepZeroEquiv dwyerKanReducedResolution homFromOne 0 x).1)
      h).trans (congrArg Sigma.fst hf.2))
  exact absurd e (by decide)

def simplexInclusion : Fin 3 ⥤ SimplexCategory where
  obj i := ⦋(i : ℕ)⦌
  map f := SimplexCategory.Hom.mk
    ⟨Fin.castLE (Nat.succ_le_succ (leOfHom f)), fun _ _ hab => hab⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def deltaDiagram : Fin 3 ⥤ SSet.{0} :=
  simplexInclusion ⋙ SSet.stdSimplex

noncomputable def dwyerKanDeltaDiagram :
    SSet.SimplicialDiagram dwyerKanReducedResolution.cat :=
  Pullback.pullback dwyerKanReducedResolution deltaDiagram

theorem dwyerKanDeltaDiagram_first : ∀ k : ℕ,
    Function.Bijective (Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k) ∧
    Function.Bijective (fun p : Σ i j : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj,
        (i ⟶ j) × (deltaDiagram.obj i).obj (op ⦋k⦌) => Pullback.srepOne dwyerKanReducedResolution
            deltaDiagram k p.2.2.1 p.2.2.2) ∧
    (∀ (i j : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (x : (deltaDiagram.obj
        i).obj (op ⦋k⦌)),
      Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k
          ((dwyerKanDeltaDiagram.simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋k⦌) (Pullback.srepOne
              dwyerKanReducedResolution deltaDiagram k f x)) = ⟨i, x⟩ ∧
      Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k
          ((dwyerKanDeltaDiagram.simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋k⦌) (Pullback.srepOne
              dwyerKanReducedResolution deltaDiagram k f x)) =
        ⟨j, (deltaDiagram.map (Pullback.pi dwyerKanReducedResolution (op ⦋k⦌) f)).app (op ⦋k⦌) x⟩) ∧
    (∀ (i j l : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j) (g : j ⟶ l)
      (x : (deltaDiagram.obj i).obj (op ⦋k⦌)),
      Pullback.srepOneEquiv dwyerKanReducedResolution deltaDiagram k
          ((dwyerKanDeltaDiagram.simplicialReplacement.map
          (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo
              dwyerKanReducedResolution deltaDiagram k f g x)) =
        ⟨i, j, f, x⟩ ∧
      Pullback.srepOneEquiv dwyerKanReducedResolution deltaDiagram k
          ((dwyerKanDeltaDiagram.simplicialReplacement.map
          (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo
              dwyerKanReducedResolution deltaDiagram k f g x)) =
        ⟨i, l, f ≫ g, x⟩ ∧
      Pullback.srepOneEquiv dwyerKanReducedResolution deltaDiagram k
          ((dwyerKanDeltaDiagram.simplicialReplacement.map
          (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋k⦌) (Pullback.srepTwo
              dwyerKanReducedResolution deltaDiagram k f g x)) =
        ⟨j, l, g, (deltaDiagram.map (Pullback.pi dwyerKanReducedResolution (op ⦋k⦌) f)).app (op ⦋k⦌)
            x⟩) ∧
    (∀ (i : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (x : (deltaDiagram.obj i).obj (op
        ⦋k⦌)),
      Pullback.srepOneEquiv dwyerKanReducedResolution deltaDiagram k
          ((dwyerKanDeltaDiagram.simplicialReplacement.map
          (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋k⦌)
          ((Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k).symm ⟨i, x⟩)) = ⟨i, i,
              𝟙 i, x⟩) ∧
    (∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
      (F : (dwyerKanDeltaDiagram.simplicialReplacement.obj (op ⦋0⦌)).obj (op ⦋k⦌)),
      Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k'
          ((dwyerKanDeltaDiagram.simplicialReplacement.obj (op ⦋0⦌)).map θ.op F) =
        ⟨(Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k F).1, (deltaDiagram.obj
            (Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k F).1).map θ.op
          (Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram k F).2⟩) ∧
    ∀ (k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (i j : (dwyerKanReducedResolution.cat.obj (op ⦋k⦌)).Obj) (f : i ⟶ j)
      (x : (deltaDiagram.obj i).obj (op ⦋k⦌)),
      (dwyerKanDeltaDiagram.simplicialReplacement.obj (op ⦋1⦌)).map θ.op (Pullback.srepOne
          dwyerKanReducedResolution deltaDiagram k f x) =
        Pullback.srepOne dwyerKanReducedResolution deltaDiagram k' (i := i) (j := j)
            ((dwyerKanReducedResolution.cat.map θ.op).map f) ((deltaDiagram.obj i).map θ.op x) :=
  fun k => Pullback.srep_first dwyerKanReducedResolution deltaDiagram k

def deltaVertex (a : Fin 3) : dwyerKanDeltaDiagram.elements.obj (op ⦋0⦌) :=
  ⟨(2 : Fin 3), SSet.stdSimplex.obj₀Equiv.symm a⟩

theorem dwyerKanDeltaDiagram_sep_pointDiagram :
    (∀ e e' : (HomotopyColimitSanity.pointDiagram dwyerKanReducedResolution.cat).elements.obj
        (op ⦋0⦌),
      ((HomotopyColimitSanity.pointDiagram dwyerKanReducedResolution.cat).proj.app
        (op ⦋0⦌)).toFunctor.obj e =
      ((HomotopyColimitSanity.pointDiagram dwyerKanReducedResolution.cat).proj.app
        (op ⦋0⦌)).toFunctor.obj e' → e = e') ∧
    Function.Injective deltaVertex ∧
    ∀ a : Fin 3, (dwyerKanDeltaDiagram.proj.app (op ⦋0⦌)).toFunctor.obj (deltaVertex a) =
      (2 : Fin 3) :=
  ⟨fun _ _ h => h, fun _ _ h =>
    SSet.stdSimplex.obj₀Equiv.symm.injective (eq_of_heq (Sigma.mk.inj h).2), fun _ => rfl⟩

noncomputable def deltaDiagramEdge :
    (dwyerKanDeltaDiagram.simplicialReplacement.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  Pullback.srepOne dwyerKanReducedResolution deltaDiagram 0 (i := (1 : Fin 3)) (j := (2 : Fin 3))
    (@Quiver.Hom.toPath _ reducedQuiver 1 2 r12) (SSet.stdSimplex.obj₀Equiv.symm 1)

theorem dwyerKanDeltaDiagram_sep_edge :
    (dwyerKanDeltaDiagram.simplicialReplacement.map (SimplexCategory.δ (0 : Fin 2)).op).app
        (op ⦋0⦌) deltaDiagramEdge ≠
      (dwyerKanDeltaDiagram.simplicialReplacement.map (SimplexCategory.δ (1 : Fin 2)).op).app
        (op ⦋0⦌) deltaDiagramEdge ∧
    Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram 0
      ((dwyerKanDeltaDiagram.simplicialReplacement.map (SimplexCategory.δ (1 : Fin 2)).op).app
        (op ⦋0⦌) deltaDiagramEdge) = deltaVertex 1 := by
  have hf := Pullback.srepOne_faces dwyerKanReducedResolution deltaDiagram 0
    (i := (1 : Fin 3)) (j := (2 : Fin 3)) (@Quiver.Hom.toPath _ reducedQuiver 1 2 r12)
    (SSet.stdSimplex.obj₀Equiv.symm 1)
  refine ⟨fun h => ?_, hf.2.trans ?_⟩
  · have e : (1 : Fin 3) = 2 := (congrArg Sigma.fst hf.1).symm.trans
      ((congrArg (fun x => (Pullback.srepZeroEquiv dwyerKanReducedResolution deltaDiagram 0
        x).1) h).trans (congrArg Sigma.fst hf.2))
    exact absurd e (by decide)
  · refine Sigma.ext rfl (heq_of_eq ?_)
    exact SSet.stdSimplex.obj₀Equiv.injective rfl

end HomotopyColimitBasicModels
