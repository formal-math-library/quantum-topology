import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Data.ZMod.Basic


universe w

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet SimplicialCategory

noncomputable section

namespace CanonicalStructureWidening


def isTerminal_ihom {T : SSet.{0}} (hT : IsTerminal T) (K : SSet.{0}) :
    IsTerminal ((ihom K).obj T) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hT.from _)) fun _ _ => uncurry_injective (hT.hom_ext _ _)

lemma hom_subsingleton {T : SSet.{0}} (hT : IsTerminal T) (a b : hoFunctor.obj T) :
    Subsingleton (a ⟶ b) := by
  have (n : (SimplexCategory.Truncated 2)ᵒᵖ) : Unique (((truncation 2).obj T).obj n) :=
    { default := yonedaEquiv (X := T) (n := n.unop.obj) (hT.from _)
      uniq := fun _ => (yonedaEquiv (X := T) (n := n.unop.obj)).symm.injective (hT.hom_ext _ _) }
  have hhom : ∀ (a b : ((truncation 2).obj T).HomotopyCategory) (f g : a ⟶ b), f = g :=
    fun _ _ f g => Subsingleton.elim f g
  exact ⟨hhom a b⟩

lemma obj_subsingleton {T : SSet.{0}} (hT : IsTerminal T) : Subsingleton (hoFunctor.obj T) := by
  have (n : (SimplexCategory.Truncated 2)ᵒᵖ) : Unique (((truncation 2).obj T).obj n) :=
    { default := yonedaEquiv (X := T) (n := n.unop.obj) (hT.from _)
      uniq := fun _ => (yonedaEquiv (X := T) (n := n.unop.obj)).symm.injective (hT.hom_ext _ _) }
  have h : Subsingleton ((truncation 2).obj T).HomotopyCategory := inferInstance
  exact h

def isTerminalPi {ι : Type} {T : SSet.{0}} (hT : IsTerminal T) : IsTerminal (∏ᶜ fun _ : ι => T) :=
  IsTerminal.ofUniqueHom (fun Y => Pi.lift fun _ => hT.from Y)
    fun _ _ => Pi.hom_ext _ _ fun _ => hT.hom_ext _ _

lemma isEquivalence_of_isTerminal {T T' : SSet.{0}} (hT : IsTerminal T) (hT' : IsTerminal T')
    (f : T ⟶ T') (A : SSet.{0}) : (hoEHomMap A f).IsEquivalence := by
  have h₁ := isTerminal_ihom hT A
  have h₂ := isTerminal_ihom hT' A
  have : Subsingleton (hoFunctor.obj (sHom A T)) := obj_subsingleton h₁
  have : Subsingleton (hoFunctor.obj (sHom A T')) := obj_subsingleton h₂
  let x : hoFunctor.obj (sHom A T) := (hoFunctor.obj.equiv _).symm (homEquiv' A T (hT.from A))
  exact
    { faithful := ⟨fun _ => (hom_subsingleton h₁ _ _).elim _ _⟩
      full := ⟨fun {a b} _ => ⟨eqToHom (Subsingleton.elim a b), (hom_subsingleton h₂ _ _).elim _ _⟩⟩
      essSurj := ⟨fun y => ⟨x, ⟨eqToIso (Subsingleton.elim _ y)⟩⟩⟩ }

theorem quasicategory_stdSimplex_zero : (Δ[0] : SSet.{0}).Quasicategory :=
  ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

def pointSymmMonQCat : SymmMonQCat.{0} :=
  ⟨(Functor.const _).obj Δ[0], ⟨fun _ => quasicategory_stdSimplex_zero, fun _ A =>
    isEquivalence_of_isTerminal stdSimplex.isTerminalObj₀ (isTerminalPi stdSimplex.isTerminalObj₀)
      _ A⟩⟩

lemma preservesSmallColimits_id (X : SSet.{0}) : PreservesSmallColimits.{w} (𝟙 X) := by
  intro K _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

lemma preservesSmallColimits_of_isTerminal {T : SSet.{0}} (hT : IsTerminal T) (f : T ⟶ T) :
    PreservesSmallColimits.{w} f := by
  rw [hT.hom_ext f (𝟙 T)]
  exact preservesSmallColimits_id T

lemma nonempty_iso_of_isTerminal {K T : SSet.{0}} (hT : IsTerminal T)
    (a b : hoFunctor.obj ((ihom K).obj T)) : Nonempty (a ≅ b) :=
  have := obj_subsingleton (isTerminal_ihom hT K)
  ⟨eqToIso (Subsingleton.elim a b)⟩


abbrev Set₁ : Type 1 := ULiftHom.{1} Type

def fn {m n : AsSmall.{1} FinBasedSet.Skel} (f : m ⟶ n) :
    Option (Fin (ULift.down m)) → Option (Fin (ULift.down n)) :=
  (AsSmall.down.map f).hom.hom.toFun

lemma fn_none {m n : AsSmall.{1} FinBasedSet.Skel} (f : m ⟶ n) : fn f none = none :=
  (AsSmall.down.map f).hom.hom.map_point

def gamma (A : Type) [AddCommMonoid A] : AsSmall.{1} FinBasedSet.Skel ⥤ Set₁ where
  obj n := ULiftHom.objUp (Fin (ULift.down n) → A)
  map {m n} f := ULift.up (TypeCat.ofHom
    fun (v : Fin (ULift.down m) → A) (j : Fin (ULift.down n)) =>
      ∑ i, if fn f (some i) = some j then v i else 0)
  map_id n := by
    apply ULift.ext; apply ConcreteCategory.hom_ext; intro v; funext j
    change (∑ i, if some i = some j then v i else 0) = v j
    rw [Finset.sum_eq_single j (fun b _ hb => by simp only [Option.some.injEq, hb, ↓reduceIte])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]
  map_comp {l m n} f g := by
    apply ULift.ext; apply ConcreteCategory.hom_ext; intro v; funext k
    change (∑ i, if fn g (fn f (some i)) = some k then v i else 0) =
      ∑ j, if fn g (some j) = some k then (∑ i, if fn f (some i) = some j then v i else 0) else 0
    rw [Finset.sum_congr rfl fun j _ => (by split_ifs <;> simp only [Finset.sum_const_zero] :
      (if fn g (some j) = some k then (∑ i, if fn f (some i) = some j then v i else 0) else 0) =
        ∑ i, if fn g (some j) = some k then (if fn f (some i) = some j then v i else 0) else 0),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h : fn f (some i) with _ | j₀
    · simp only [fn_none, reduceCtorEq, ↓reduceIte, ite_self, Finset.sum_const_zero]
    · rw [Finset.sum_eq_single j₀
        (fun j _ hj => by simp only [Option.some.injEq, Ne.symm hj, ↓reduceIte, ite_self])
        (by simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, ite_eq_right_iff,
          IsEmpty.forall_iff])]
      simp only [↓reduceIte]

lemma gamma_map_apply {A : Type} [AddCommMonoid A] {m n : AsSmall.{1} FinBasedSet.Skel}
    (f : m ⟶ n) (v : Fin (ULift.down m) → A) (j : Fin (ULift.down n)) :
    ((gamma A).map f).down v j = ∑ i, if fn f (some i) = some j then v i else 0 := rfl

def discreteZ2Gamma : FinBasedSet.Skel ⥤ Cat.{0, 0} :=
  AsSmall.up ⋙ gamma (ZMod 2) ⋙ ULiftHom.down ⋙ typeToCat

lemma fn_rho (n : ℕ) (i j : Fin n) :
    fn (AsSmall.up.map (FinBasedSet.rho n i)) (some j) = if j = i then some (0 : Fin 1) else none :=
  rfl

lemma discreteZ2Gamma_rho (n : ℕ) (i : Fin n) (v : Fin n → ZMod 2) (j : Fin 1) :
    ((gamma (ZMod 2)).map (AsSmall.up.map (FinBasedSet.rho n i))).down v j = v i := by
  erw [gamma_map_apply]
  refine (Finset.sum_eq_single i (fun k _ hk => if_neg fun h => ?_)
    (fun h => absurd (Finset.mem_univ i) h)).trans (if_pos ((fn_rho n i i).trans ?_))
  · have h' := (fn_rho n i k).symm.trans h
    rw [if_neg hk] at h'
    exact Option.some_ne_none _ h'.symm
  · rw [if_pos rfl]
    exact congrArg some (Subsingleton.elim _ _)

lemma discreteZ2Gamma_map_obj (n : ℕ) (i : Fin n)
    (a : discreteZ2Gamma.obj (show FinBasedSet.Skel from n)) :
    ((discreteZ2Gamma.map (FinBasedSet.rho n i)).toFunctor.obj a).as (0 : Fin 1) = a.as i :=
  discreteZ2Gamma_rho n i a.as 0

lemma discreteZ2Gamma_hom_subsingleton (n : FinBasedSet.Skel) (a b : discreteZ2Gamma.obj n) :
    Subsingleton (a ⟶ b) :=
  Discrete.instSubsingletonDiscreteHom _ _

def isLimitDiscreteZ2Fan (n : ℕ) :
    IsLimit (Fan.mk (discreteZ2Gamma.obj (show FinBasedSet.Skel from n))
      fun i : Fin n => discreteZ2Gamma.map (FinBasedSet.rho n i)) :=
  have := discreteZ2Gamma_hom_subsingleton
  Fan.IsLimit.mk _
    (fun s => Functor.toCatHom (C := s.pt) (D := discreteZ2Gamma.obj (show FinBasedSet.Skel from n))
      { obj x := ⟨fun i => ((s.proj i).toFunctor.obj x).as (0 : Fin 1)⟩
        map f := Discrete.eqToHom (funext fun i =>
          congrFun (Discrete.eq_of_hom ((s.proj i).toFunctor.map f)) (0 : Fin 1))
        map_id _ := (discreteZ2Gamma_hom_subsingleton _ _ _).elim _ _
        map_comp _ _ := (discreteZ2Gamma_hom_subsingleton _ _ _).elim _ _ })
    (fun s i => Cat.Hom.ext (CategoryTheory.Functor.ext (fun x => Discrete.ext (funext fun j =>
      (discreteZ2Gamma_rho n i _ j).trans (congrArg ((s.proj i).toFunctor.obj x).as
        (Subsingleton.elim (0 : Fin 1) j))))
      (fun _ _ _ => (discreteZ2Gamma_hom_subsingleton _ _ _).elim _ _)))
    (fun _ m hm => Cat.Hom.ext (CategoryTheory.Functor.ext (fun x => Discrete.ext (funext fun i =>
      (discreteZ2Gamma_map_obj n i (m.toFunctor.obj x)).symm.trans
        (congrFun (congrArg Discrete.as
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor (hm i)) x)) (0 : Fin 1))))
      (fun _ _ _ => (discreteZ2Gamma_hom_subsingleton _ _ _).elim _ _)))

abbrev nerveZ2Gamma : FinBasedSet.Skel ⥤ SSet.{0} := discreteZ2Gamma ⋙ nerveFunctor

lemma isIso_nerveZ2Gamma_segal (n : ℕ) :
    IsIso (Pi.lift fun i : Fin n => nerveZ2Gamma.map (FinBasedSet.rho n i)) := by
  have : PreservesLimitsOfSize.{0, 0} nerveFunctor.{0, 0} :=
    nerveAdjunction.rightAdjoint_preservesLimits
  have hl := (isLimitMapConeFanMkEquiv nerveFunctor _ _).1
    (isLimitOfPreserves nerveFunctor (isLimitDiscreteZ2Fan n))
  have h : (Pi.lift fun i : Fin n => nerveZ2Gamma.map (FinBasedSet.rho n i)) =
      (hl.conePointUniqueUpToIso (limit.isLimit _)).hom :=
    Pi.hom_ext _ _ fun i => (Pi.lift_π _ _).trans
      (IsLimit.conePointUniqueUpToIso_hom_comp hl (limit.isLimit _) ⟨i⟩).symm
  rw [h]
  infer_instance

lemma hoEHomMap_isEquivalence_of_isIso (A : SSet.{0}) {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    (hoEHomMap A f).IsEquivalence :=
  have : IsIso (eHomWhiskerLeft SSet A f) := inferInstanceAs (IsIso ((ihom A).map f))
  (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

def nerveZ2SymmMonQCat : SymmMonQCat.{0} :=
  ⟨nerveZ2Gamma, ⟨fun n => (inferInstance : (nerve (discreteZ2Gamma.obj n)).Quasicategory),
    fun n A => have := isIso_nerveZ2Gamma_segal n; hoEHomMap_isEquivalence_of_isIso A _⟩⟩

def nerveZ2Collapse : nerveZ2SymmMonQCat ⟶ pointSymmMonQCat :=
  ObjectProperty.homMk
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }


def canonicalStructureNerveZ2 :
    SymmMonQCat.CanonicalStructure nerveZ2SymmMonQCat
      (X := nerveZ2SymmMonQCat.obj.obj (show FinBasedSet.Skel from (1 : ℕ))) (𝟙 _)
      (stdSimplex.isTerminalObj₀.from _) :=
  have hT : IsTerminal (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀
  { e_equiv := fun A => hoEHomMap_isEquivalence_of_isIso A _
    tensor := pointSymmMonQCat
    underlying := 𝟙 _
    underlying_equiv := isEquivalence_of_isTerminal hT hT _
    pairing := hT.from _
    pairing_segal := nonempty_iso_of_isTerminal (isTerminalPi hT) _ _
    tensor_left _ := preservesSmallColimits_of_isTerminal hT _
    tensor_right _ := preservesSmallColimits_of_isTerminal hT _
    source := nerveZ2SymmMonQCat
    weq := 𝟙 _
    weq_equiv := fun n A => by
      have : IsIso ((𝟙 nerveZ2SymmMonQCat : nerveZ2SymmMonQCat ⟶ _).hom.app n) :=
        inferInstanceAs (IsIso (𝟙 _))
      exact hoEHomMap_isEquivalence_of_isIso A _
    freeMap := nerveZ2Collapse
    free_comm := nonempty_iso_of_isTerminal hT _ _ }

theorem nonempty_canonicalStructure_nerveZ2 :
    Nonempty (SymmMonQCat.CanonicalStructure nerveZ2SymmMonQCat
      (X := nerveZ2SymmMonQCat.obj.obj (show FinBasedSet.Skel from (1 : ℕ))) (𝟙 _)
      (stdSimplex.isTerminalObj₀.from _)) :=
  ⟨canonicalStructureNerveZ2⟩


abbrev emptySSet : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

lemma isEmpty_emptySSet (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.obj n) :=
  ⟨fun x => by simpa using x.2⟩

def isTerminalIhomEmpty (Y : SSet.{0}) : IsTerminal ((ihom emptySSet).obj Y) :=
  IsTerminal.ofUniqueHom (fun _ => curry (fst _ _ ≫ Subcomplex.isInitialBot.to Y))
    fun T _ => uncurry_injective (by
      ext n x
      exact ((isEmpty_emptySSet n).false ((fst emptySSet T).app n x)).elim)

theorem nonempty_of_trivialFibration {H : SSet.{0}} (h : trivialFibrations (toUnit H)) :
    Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H)
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

theorem exists_edge_of_homSpace {X : SSet.{0}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := SSet.yonedaEquiv.symm h
  have hm : const (SSet.yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

theorem not_isCocomplete_nerve {D : Type} [SmallCategory D]
    (hD : ∀ a : D, ∃ b : D, IsEmpty (a ⟶ b)) : ¬ IsCocomplete.{w} (nerve D) := fun h => by
  let p : emptySSet ⟶ nerve D := Subcomplex.isInitialBot.to _
  obtain ⟨c, hc⟩ := h emptySSet
    (fun n => ⟨⟨PEmpty, ⟨@Equiv.equivPEmpty _ (isEmpty_emptySSet n)⟩⟩⟩) p
  obtain ⟨b, hb⟩ := hD (nerveEquiv (coconeApex c))
  let w : (coconeSpace p) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift ((isTerminalIhomEmpty _).from Δ[0])
      (SSet.yonedaEquiv.symm (nerveEquiv.symm b))
      (CartesianMonoidalCategory.hom_ext _ _ ((isTerminalIhomEmpty _).hom_ext _ _)
        ((isTerminalIhomEmpty _).hom_ext _ _)))
  have hw : coconeApex w = nerveEquiv.symm b := by
    rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨h₀⟩ := nonempty_of_trivialFibration (hc w)
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_homSpace h₀
  let e' : (nerve D) _⦋1⦌ := (pullback.snd _ _ : coconeSpace p ⟶ nerve D).app _ e
  have h₁ : (nerve D).δ 1 e' = coconeApex c := by
    rw [← he₁, coconeApex, δ_naturality_apply]
  have h₂ : (nerve D).δ 0 e' = nerveEquiv.symm b := by
    rw [← hw, ← he₀, coconeApex, δ_naturality_apply]
  have f : nerveEquiv ((nerve D).δ 1 e') ⟶ nerveEquiv ((nerve D).δ 0 e') :=
    e'.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  rw [h₁, h₂, Equiv.apply_symm_apply] at f
  exact hb.false f

theorem not_isPresentable_nerveZ2_one :
    ¬ SSet.IsPresentable.{w} (nerveZ2SymmMonQCat.obj.obj (show FinBasedSet.Skel from (1 : ℕ))) :=
  fun h => not_isCocomplete_nerve (D := discreteZ2Gamma.obj (show FinBasedSet.Skel from (1 : ℕ)))
    (fun a => ⟨⟨fun i => a.as i + 1⟩, ⟨fun f => by
      have := congrFun (Discrete.eq_of_hom f) (0 : Fin 1)
      simp at this⟩⟩) h.2.1

end CanonicalStructureWidening
