import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidNerve
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Isofibrations and their nerves

A functor is an isofibration when isomorphisms out of the image of an object lift to isomorphisms
out of that object. Isofibrations pass to categories of chains and to cores, and an isofibration of
groupoids gives a Kan fibration of nerves.
-/

universe w

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open BraidedDualizability.BrTensModel.Universe
open SSet.modelCategoryQuillen

namespace Canon

variable {A B : Type w} [Category.{w} A] [Category.{w} B] {F : A ⥤ B}

/-- Isomorphisms out of the image of an object lift to isomorphisms out of the object. -/
def IsIsofibration (F : A ⥤ B) : Prop :=
  ∀ (x : A) (y : B) (e : F.obj x ≅ y), ∃ (x' : A) (e' : x ≅ x') (h : F.obj x' = y),
    F.map e'.hom ≫ eqToHom h = e.hom

namespace IsIsofibration

/-- An isofibration gives one of cores. -/
theorem core (hF : IsIsofibration F) : IsIsofibration F.core := by
  intro x y e
  obtain ⟨x', e', h, he⟩ := hF x.of y.of e.hom.iso
  obtain rfl : y = ⟨F.obj x'⟩ := by cases y; exact congrArg Core.mk h.symm
  refine ⟨⟨x'⟩, Core.isoMk (x := x) e', rfl, ?_⟩
  refine Eq.trans (Category.comp_id _) (Core.hom_ext ?_)
  exact ((Category.comp_id _).symm.trans he)

/-- An isofibration gives one of categories of chains. -/
theorem chains (hF : IsIsofibration F) (n : ℕ) : IsIsofibration (F.mapComposableArrows n) := by
  intro x y e
  choose x' e' h he using fun i ↦ hF (x.obj i) (y.obj i) (e.app i)
  refine ⟨x.copyObj x' e', x.isoCopyObj x' e', ?_, ?_⟩
  · refine CategoryTheory.Functor.ext h fun a b f ↦ ?_
    change F.map ((e' a).inv ≫ x.map f ≫ (e' b).hom) = _
    have hn : F.map (x.map f) ≫ e.hom.app b = e.hom.app a ≫ y.map f := e.hom.naturality f
    have ha : e.hom.app a = F.map (e' a).hom ≫ eqToHom (h a) := (he a).symm
    have hb : e.hom.app b = F.map (e' b).hom ≫ eqToHom (h b) := (he b).symm
    rw [ha, hb] at hn
    have key : ∀ {P Q P' Q' Y Y' : B} (α : P ≅ P') (β : Q ≅ Q') (m : P ⟶ Q) (g : Y ⟶ Y')
        (hP : P' = Y) (hQ : Q' = Y'),
        m ≫ β.hom ≫ eqToHom hQ = (α.hom ≫ eqToHom hP) ≫ g →
          α.inv ≫ m ≫ β.hom = eqToHom hP ≫ g ≫ eqToHom hQ.symm := by
      rintro P Q P' Q' _ _ α β m g rfl rfl hm
      simp only [eqToHom_refl, Category.comp_id] at hm ⊢
      rw [hm, Iso.inv_hom_id_assoc, Category.id_comp]
    refine Eq.trans ?_ (key (F.mapIso (e' a)) (F.mapIso (e' b)) _ _ (h a) (h b) hn)
    simp
  · refine NatTrans.ext (funext fun i ↦ ?_)
    simp [eqToHom_app]
    exact he i

end IsIsofibration

namespace GroupoidNerve

variable {C : Type w} [Category.{w} C] [IsGroupoid C] {n : ℕ}

/-- In a groupoid a simplex of dimension at least two is known by the faces of a horn. -/
theorem ext_of_horn (i : Fin (n + 3)) {σ τ : ComposableArrows C (n + 2)}
    (h : ∀ k ≠ i, (nerve C).δ k σ = (nerve C).δ k τ) : σ = τ := by
  have hf : ∀ {a b : Fin (n + 3)} (hab : a ≤ b) (k : Fin (n + 3)), k ≠ i → k ≠ a → k ≠ b →
      ∃ (p : σ.obj a = τ.obj a) (q : σ.obj b = τ.obj b),
        σ.map (homOfLE hab) = eqToHom p ≫ τ.map (homOfLE hab) ≫ eqToHom q.symm := by
    intro a b hab k hk hka hkb
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hka.symm
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hkb.symm
    have hab' : a' ≤ b' := (Fin.succAboveOrderEmb k).le_iff_le.1 hab
    have e : (show ComposableArrows C (n + 1) from (nerve C).δ k σ) = (nerve C).δ k τ := h k hk
    exact ⟨Functor.congr_obj e a', Functor.congr_obj e b',
      Functor.congr_hom e (homOfLE hab')⟩
  have ho : ∀ a, σ.obj a = τ.obj a := fun a ↦ by
    obtain ⟨k, hk, hka⟩ := Fin.exists_ne_and_ne_of_two_lt i a (by omega)
    exact (hf (le_refl a) k hk hka hka).choose
  have hi : ∀ {a b : Fin (n + 3)} (hab : a ≤ b), a = i ∨ b = i →
      σ.map (homOfLE hab) = eqToHom (ho a) ≫ τ.map (homOfLE hab) ≫ eqToHom (ho b).symm := by
    intro a b hab hi
    obtain ⟨k, hk, hk'⟩ := Fin.exists_ne_and_ne_of_two_lt i (if a = i then b else a) (by omega)
    have : k ≠ a ∧ k ≠ b := by
      split_ifs at hk' with ha
      · exact ⟨fun e ↦ hk (e.trans ha), hk'⟩
      · exact ⟨hk', fun e ↦ hk (e.trans (hi.resolve_left ha))⟩
    exact (hf hab k hk this.1 this.2).choose_spec.choose_spec
  refine CategoryTheory.Functor.ext ho fun a b f ↦ ?_
  obtain ⟨⟨hab⟩⟩ := f
  have comp : ∀ (ρ : ComposableArrows C (n + 2)) {a b c : Fin (n + 3)} (h : a ≤ b) (h' : b ≤ c),
      ρ.map (homOfLE (h.trans h')) = ρ.map (homOfLE h) ≫ ρ.map (homOfLE h') :=
    fun ρ _ _ _ h h' ↦ by rw [← ρ.map_comp, homOfLE_comp]
  change σ.map (homOfLE hab) = eqToHom (ho a) ≫ τ.map (homOfLE hab) ≫ eqToHom (ho b).symm
  rcases le_total i a with hia | hai
  · rw [← cancel_epi (σ.map (homOfLE hia)), ← comp σ hia hab,
      hi (hia.trans hab) (Or.inl rfl), hi hia (Or.inl rfl), comp τ hia hab]
    simp
  rcases le_total b i with hbi | hib
  · rw [← cancel_mono (σ.map (homOfLE hbi)), ← comp σ hab hbi,
      hi (hab.trans hbi) (Or.inr rfl), hi hbi (Or.inr rfl), comp τ hab hbi]
    simp
  · rw [comp σ hai hib, hi hai (Or.inr rfl), hi hib (Or.inl rfl), comp τ hai hib]
    simp

end GroupoidNerve

/-- An isofibration of groupoids gives a Kan fibration of nerves. -/
theorem IsIsofibration.fibration_nerveMap [IsGroupoid A] [IsGroupoid B] (hF : IsIsofibration F) :
    Fibration (nerveMap F) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  suffices ∃ σ : ComposableArrows A (n + 1), (∀ k (hk : k ≠ i),
      SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm σ = SSet.horn.ι i k hk ≫ u) ∧
        σ ⋙ F = SSet.yonedaEquiv v by
    obtain ⟨σ, hσ, hσ'⟩ := this
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm σ, fac_left := SSet.horn.hom_ext' fun k hk ↦ ?_,
               fac_right := SSet.yonedaEquiv.injective hσ' }⟩⟩
    rw [SSet.horn.ι_ι_assoc, hσ k hk]
  have hv : ∀ k (hk : k ≠ i), (nerve B).δ k (SSet.yonedaEquiv v) =
      (nerveMap F).app _ (SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ u)) := fun k hk ↦ by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι_assoc i k hk, ← sq.w,
      ← SSet.yonedaEquiv_comp, Category.assoc]
  cases n with
  | zero =>
    obtain ⟨k, hk⟩ := exists_ne i
    let x : ComposableArrows A 0 := SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ u)
    let β : ComposableArrows B 1 := SSet.yonedaEquiv v
    have hx : β.obj (k.succAbove 0) = F.obj (x.obj 0) :=
      congrArg (fun t : ComposableArrows B 0 ↦ t.obj 0) (hv k hk)
    have key : ∀ σ : ComposableArrows A 1, σ.obj (k.succAbove 0) = x.obj 0 →
        ∀ j (hj : j ≠ i), SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm σ =
          SSet.horn.ι i j hj ≫ u := fun σ h j hj ↦ by
      obtain rfl : j = k := by omega
      exact SSet.yonedaEquiv.injective ((SSet.stdSimplex.yonedaEquiv_δ_comp _ j).trans
        ((congrArg ((nerve A).δ j) (Equiv.apply_symm_apply _ _)).trans (ComposableArrows.ext₀ h)))
    let b : β.obj 0 ⟶ β.obj 1 := β.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    have hb : IsIso b := IsGroupoid.all_isIso b
    have two : ∀ c : Fin (0 + 2), c = 0 ∨ c = 1 :=
      (Fin.forall_fin_two (p := fun c ↦ c = 0 ∨ c = 1)).2 ⟨.inl rfl, .inr rfl⟩
    obtain rfl | rfl := two i
    · obtain rfl : k = 1 := (two k).resolve_left hk
      obtain ⟨x', e', h, he⟩ := hF (x.obj 0) (β.obj 1) (eqToIso hx.symm ≪≫ @asIso _ _ _ _ b hb)
      refine ⟨ComposableArrows.mk₁ e'.hom, key _ rfl, ComposableArrows.ext₁ hx.symm h ?_⟩
      have key₁ : ∀ {P Q X Y : B} (g : P ⟶ Q) (f : X ⟶ Y) (hP : P = X) (hQ : Q = Y),
          g ≫ eqToHom hQ = eqToHom hP ≫ f → g = eqToHom hP ≫ f ≫ eqToHom hQ.symm := by
        rintro P Q _ _ g f rfl rfl hg
        simpa using hg
      exact key₁ (F.map e'.hom) b hx.symm h he
    · obtain rfl : k = 0 := (two k).resolve_right hk
      obtain ⟨x', e', h, he⟩ := hF (x.obj 0) (β.obj 0)
        (eqToIso hx.symm ≪≫ (@asIso _ _ _ _ b hb).symm)
      refine ⟨ComposableArrows.mk₁ e'.inv, key _ rfl, ComposableArrows.ext₁ h hx.symm ?_⟩
      have key₂ : ∀ {P Q X Y : B} (g : P ≅ Q) (f : X ≅ Y) (hP : P = Y) (hQ : Q = X),
          g.hom ≫ eqToHom hQ = eqToHom hP ≫ f.inv →
            g.inv = eqToHom hQ ≫ f.hom ≫ eqToHom hP.symm := by
        rintro P Q _ _ g f rfl rfl hg
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg ⊢
        rw [← cancel_epi g.hom, Iso.hom_inv_id, hg, Iso.inv_hom_id]
      exact key₂ (F.mapIso e') (@asIso _ _ _ _ b hb) hx.symm h he
  | succ n =>
    have : SSet.KanComplex (nerve A) := kanComplex_nerve A
    obtain ⟨φ, hφ⟩ := (SSet.horn.IsCompatible.of_hom u).exists_lift_of_kanComplex
    refine ⟨SSet.yonedaEquiv φ, fun k hk ↦ by rw [Equiv.symm_apply_apply]; exact hφ k hk,
      GroupoidNerve.ext_of_horn i fun k hk ↦ ?_⟩
    refine Eq.trans ?_ (hv k hk).symm
    rw [← hφ k hk, SSet.stdSimplex.yonedaEquiv_δ_comp]
    rfl

/-- Isomorphisms out of the images of an object under a family of functors lift together. -/
def IsJointIsofibration {J : Type} {B : J → Type w} [∀ j, Category.{w} (B j)]
    (F : ∀ j, A ⥤ B j) : Prop :=
  ∀ (x : A) (y : ∀ j, B j) (e : ∀ j, (F j).obj x ≅ y j), ∃ (x' : A) (e' : x ≅ x'),
    ∀ j, ∃ h : (F j).obj x' = y j, (F j).map e'.hom ≫ eqToHom h = (e j).hom

namespace IsJointIsofibration

variable {J : Type} {B : J → Type w} [∀ j, Category.{w} (B j)] {F : ∀ j, A ⥤ B j}

/-- An isofibration into a product. -/
theorem pi' (hF : IsJointIsofibration F) : IsIsofibration (Functor.pi' F) := by
  intro x y e
  obtain ⟨x', e', he⟩ := hF x y fun j ↦ (Pi.eval B j).mapIso e
  refine ⟨x', e', funext fun j ↦ (he j).choose, ?_⟩
  funext j
  have key : ∀ {s t : ∀ j, B j} (h : s = t), (eqToHom h) j = eqToHom (congrFun h j) := by
    rintro s _ rfl; rfl
  refine Eq.trans ?_ (he j).choose_spec
  exact congrArg ((F j).map e'.hom ≫ ·) (key _)

/-- A joint isofibration gives one of cores. -/
theorem core (hF : IsJointIsofibration F) : IsJointIsofibration fun j ↦ (F j).core := by
  intro x y e
  obtain ⟨x', e', he⟩ := hF x.of (fun j ↦ (y j).of) fun j ↦ (e j).hom.iso
  refine ⟨⟨x'⟩, Core.isoMk (x := x) e', fun j ↦ ⟨congrArg Core.mk (he j).choose, ?_⟩⟩
  refine Core.hom_ext (Eq.trans ?_ (he j).choose_spec)
  have key : ∀ {s t : Core (B j)} (h : s = t), (eqToHom h).iso.hom =
      eqToHom (congrArg Core.of h) := by rintro s _ rfl; rfl
  exact congrArg ((F j).map e'.hom ≫ ·) (key _)

/-- A joint isofibration gives one of categories of chains. -/
theorem chains (hF : IsJointIsofibration F) (n : ℕ) :
    IsJointIsofibration fun j ↦ (F j).mapComposableArrows n := by
  intro x y e
  choose x' e' he using fun i ↦ hF (x.obj i) (fun j ↦ (y j).obj i) fun j ↦ (e j).app i
  refine ⟨x.copyObj x' e', x.isoCopyObj x' e', fun j ↦ ⟨?_, ?_⟩⟩
  · refine CategoryTheory.Functor.ext (fun i ↦ (he i j).choose) fun a b f ↦ ?_
    change (F j).map ((e' a).inv ≫ x.map f ≫ (e' b).hom) = _
    have hn : (F j).map (x.map f) ≫ (e j).hom.app b = (e j).hom.app a ≫ (y j).map f :=
      (e j).hom.naturality f
    have ha : (e j).hom.app a = (F j).map (e' a).hom ≫ eqToHom (he a j).choose :=
      (he a j).choose_spec.symm
    have hb : (e j).hom.app b = (F j).map (e' b).hom ≫ eqToHom (he b j).choose :=
      (he b j).choose_spec.symm
    rw [ha, hb] at hn
    have key : ∀ {P Q P' Q' Y Y' : B j} (α : P ≅ P') (β : Q ≅ Q') (m : P ⟶ Q) (g : Y ⟶ Y')
        (hP : P' = Y) (hQ : Q' = Y'),
        m ≫ β.hom ≫ eqToHom hQ = (α.hom ≫ eqToHom hP) ≫ g →
          α.inv ≫ m ≫ β.hom = eqToHom hP ≫ g ≫ eqToHom hQ.symm := by
      rintro P Q P' Q' _ _ α β m g rfl rfl hm
      simp only [eqToHom_refl, Category.comp_id] at hm ⊢
      rw [hm, Iso.inv_hom_id_assoc, Category.id_comp]
    refine Eq.trans ?_ (key ((F j).mapIso (e' a)) ((F j).mapIso (e' b)) _ _ _ _ hn)
    simp
  · refine NatTrans.ext (funext fun i ↦ ?_)
    simp [eqToHom_app]
    exact (he i j).choose_spec

end IsJointIsofibration

/-- The nerve of a product of categories is the product of the nerves. -/
theorem isIso_nervePi {J : Type} (B : J → Type w) [∀ j, Category.{w} (B j)] :
    IsIso (Limits.Pi.lift fun j ↦
      (nerveMap (Pi.eval B j) : nerve (∀ j, B j) ⟶ nerve (B j))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  let θ : nerve (∀ j, B j) ⟶ ∏ᶜ fun j ↦ nerve (B j) :=
    Limits.Pi.lift fun j ↦ nerveMap (Pi.eval B j)
  let π := fun j ↦ (Limits.Pi.π (fun j ↦ nerve (B j)) j).app l
  have hπ : ∀ (s : ComposableArrows (∀ j, B j) l.unop.len) j,
      π j (θ.app l s) = (s ⋙ Pi.eval _ j : ComposableArrows (B j) l.unop.len) := fun s j ↦
    ConcreteCategory.congr_hom (congrArg (fun u ↦ NatTrans.app u l)
      (Limits.Pi.lift_π (fun j ↦ nerveMap (Pi.eval B j)) j)) s
  have hinj : ∀ p q, (∀ j, π j p = π j q) → p = q := fun p q h ↦ by
    refine ((isIso_iff_bijective _).1 (inferInstance :
      IsIso (Limits.piObjIso (fun j ↦ nerve (B j)) l).hom)).1 ?_
    refine Limits.Concrete.limit_ext (Discrete.functor fun j ↦ (nerve (B j)).obj l) _ _ fun c ↦ ?_
    obtain ⟨j⟩ := c
    have e := Limits.piObjIso_hom_comp_π (fun j ↦ nerve (B j)) l j
    exact ((ConcreteCategory.congr_hom e p).trans (h j)).trans
      (ConcreteCategory.congr_hom e q).symm
  refine ⟨fun s t h ↦ Functor.pi_ext _ _ fun j ↦ ?_,
    fun t ↦ ⟨Functor.pi' fun j ↦ (π j t : ComposableArrows (B j) l.unop.len),
      hinj _ _ fun j ↦ (hπ _ j).trans (Functor.pi'_eval _ j)⟩⟩
  exact (hπ s j).symm.trans ((congrArg (π j) h).trans (hπ t j))

/-- A joint isofibration of groupoids gives a Kan fibration into the product of nerves. -/
theorem IsJointIsofibration.fibration_lift {J : Type} {B : J → Type w} [∀ j, Category.{w} (B j)]
    [IsGroupoid A] [∀ j, IsGroupoid (B j)] {F : ∀ j, A ⥤ B j} (hF : IsJointIsofibration F) :
    Fibration (Limits.Pi.lift fun j ↦ (nerveMap (F j) : nerve A ⟶ nerve (B j))) := by
  have : IsGroupoid (∀ j, B j) := ⟨fun f ↦ by
    have := fun j ↦ IsGroupoid.all_isIso (f j)
    exact ⟨fun j ↦ inv (f j), funext fun j ↦ IsIso.hom_inv_id _,
      funext fun j ↦ IsIso.inv_hom_id _⟩⟩
  have := hF.pi'.fibration_nerveMap
  have := isIso_nervePi B
  have e : (nerveMap (Functor.pi' F) ≫ Limits.Pi.lift fun j ↦
      (nerveMap (Pi.eval B j) : nerve (∀ j, B j) ⟶ nerve (B j))) =
        Limits.Pi.lift fun j ↦ (nerveMap (F j) : nerve A ⟶ nerve (B j)) :=
    Limits.Pi.hom_ext _ _ fun j ↦ by
      rw [Category.assoc, Limits.Pi.lift_π, Limits.Pi.lift_π]
      exact congrArg nerveMap (Functor.pi'_eval F j)
  rw [← e]
  infer_instance

end Canon
