import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaParts
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.Tactic.Abel

/-!
# The cocycle groupoids of an abelian group

For an abelian group `Q` the one-object Picard groupoid with automorphisms `Q` has a thickened
form that is a strict functor on Segal's category.  Over `⟨m⟩` its objects are the symmetric
two-cocycles on the pairs of disjoint parts of `m` letters, written as functions of the maps to
`⟨2⟩`, and a morphism is a function of the maps to `⟨1⟩` whose defect is the difference of the
cocycles.  Maps of Segal's category act by composition, so functors into it may be only coherently
additive on objects and still be strictly natural.

## Main definitions

* `CobordismGeneral.defect ψ`: the failure of a function of parts to be additive.
* `CobordismGeneral.CocyclePoint Q m`: the groupoid over `⟨m⟩`.
* `CobordismGeneral.cocycleGamma Q`: the functor on Segal's category.

## Main results

* `CobordismGeneral.IsTwoCocycle.existsUnique_defect_eq`: a cocycle is a defect, uniquely with
  given values on the letters.
* `CobordismGeneral.CocyclePoint.isEquivalence_segal`: the Segal functors are equivalences.
-/

open CategoryTheory HigherCat

namespace CobordismGeneral

namespace GammaHom

/-- The exchange of the two elements of `⟨2⟩`. -/
abbrev exchange : GammaHom 2 2 := SegalGamma.ofFun ![2, 1]

/-- The map keeping the first two of three elements. -/
abbrev keepLeft : GammaHom 3 2 := SegalGamma.ofFun ![1, 2, 0]

/-- The map keeping the last two of three elements. -/
abbrev keepRight : GammaHom 3 2 := SegalGamma.ofFun ![0, 1, 2]

/-- The map joining the first two of three elements. -/
abbrev joinLeft : GammaHom 3 2 := SegalGamma.ofFun ![1, 1, 2]

/-- The map joining the last two of three elements. -/
abbrev joinRight : GammaHom 3 2 := SegalGamma.ofFun ![1, 2, 2]

variable {m : ℕ}

/-- The map to `⟨3⟩` with three given parts as preimages, the earlier where they overlap. -/
def ofThreeParts (S T R : Finset (Fin m)) : GammaHom m 3 :=
  SegalGamma.ofFun fun i => if i ∈ S then 1 else if i ∈ T then 2 else if i ∈ R then 3 else 0

/-- Every map to `⟨2⟩` is given by two disjoint parts. -/
theorem exists_ofParts (g : GammaHom m 2) : ∃ S T, Disjoint S T ∧ g = ofParts S T :=
  ⟨Finset.univ.filter fun i : Fin m => g.hom.toFun i.succ = 1,
    Finset.univ.filter fun i : Fin m => g.hom.toFun i.succ = 2,
    Finset.disjoint_filter.2 fun i _ h h' => absurd (h.symm.trans h') (by decide),
    ext_succ fun i => by
      show g.hom.toFun i.succ = if i ∈ _ then (1 : Fin 3) else if i ∈ _ then 2 else 0
      generalize hv : g.hom.toFun i.succ = v
      fin_cases v <;> simp [hv]⟩

/-- Exchanging two disjoint parts. -/
theorem ofParts_comp_exchange {S T : Finset (Fin m)} (h : Disjoint S T) :
    ofParts S T ≫ exchange = ofParts T S :=
  ext_succ fun i => by
    show exchange.hom.toFun (if i ∈ S then (1 : Fin 3) else if i ∈ T then 2 else 0) =
      if i ∈ T then (1 : Fin 3) else if i ∈ S then 2 else 0
    split_ifs with hS hT <;> first | rfl | exact absurd hT (Finset.disjoint_left.1 h hS)

/-- The first two parts of three. -/
theorem ofThreeParts_comp_keepLeft (S T R : Finset (Fin m)) :
    ofThreeParts S T R ≫ keepLeft = ofParts S T :=
  ext_succ fun i => by
    show keepLeft.hom.toFun (if i ∈ S then (1 : Fin 4) else if i ∈ T then 2 else
      if i ∈ R then 3 else 0) = if i ∈ S then (1 : Fin 3) else if i ∈ T then 2 else 0
    split_ifs <;> rfl

/-- The last two parts of three. -/
theorem ofThreeParts_comp_keepRight {S T R : Finset (Fin m)} (h : Disjoint S (T ∪ R)) :
    ofThreeParts S T R ≫ keepRight = ofParts T R :=
  ext_succ fun i => by
    show keepRight.hom.toFun (if i ∈ S then (1 : Fin 4) else if i ∈ T then 2 else
      if i ∈ R then 3 else 0) = if i ∈ T then (1 : Fin 3) else if i ∈ R then 2 else 0
    by_cases hS : i ∈ S
    · obtain ⟨hT, hR⟩ : i ∉ T ∧ i ∉ R := by simpa using Finset.disjoint_left.1 h hS
      simp [hS, hT, hR]
      rfl
    · by_cases hT : i ∈ T <;> by_cases hR : i ∈ R <;> simp [hS, hT, hR] <;> rfl

/-- The union of the first two parts of three, and the third. -/
theorem ofThreeParts_comp_joinLeft (S T R : Finset (Fin m)) :
    ofThreeParts S T R ≫ joinLeft = ofParts (S ∪ T) R :=
  ext_succ fun i => by
    show joinLeft.hom.toFun (if i ∈ S then (1 : Fin 4) else if i ∈ T then 2 else
      if i ∈ R then 3 else 0) = if i ∈ S ∪ T then (1 : Fin 3) else if i ∈ R then 2 else 0
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hR : i ∈ R <;>
      simp [hS, hT, hR] <;> rfl

/-- The first part of three, and the union of the last two. -/
theorem ofThreeParts_comp_joinRight (S T R : Finset (Fin m)) :
    ofThreeParts S T R ≫ joinRight = ofParts S (T ∪ R) :=
  ext_succ fun i => by
    show joinRight.hom.toFun (if i ∈ S then (1 : Fin 4) else if i ∈ T then 2 else
      if i ∈ R then 3 else 0) = if i ∈ S then (1 : Fin 3) else if i ∈ T ∪ R then 2 else 0
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hR : i ∈ R <;>
      simp [hS, hT, hR] <;> rfl

end GammaHom

open GammaHom

variable {Q : Type} [AddCommGroup Q] {m k : ℕ}

/-- The failure of a function of parts to be additive on a pair of disjoint parts. -/
def defect (ψ : GammaHom m 1 → Q) (g : GammaHom m 2) : Q :=
  ψ (g ≫ SegalGamma.fold) - ψ (g ≫ SegalGamma.segalMorphism 2 0) -
    ψ (g ≫ SegalGamma.segalMorphism 2 1)

/-- The defect is additive in the function. -/
theorem defect_add (ψ χ : GammaHom m 1 → Q) (g : GammaHom m 2) :
    defect (ψ + χ) g = defect ψ g + defect χ g := by
  simp only [defect, Pi.add_apply]
  abel

/-- A symmetric two-cocycle on the pairs of disjoint parts. -/
structure IsTwoCocycle (θ : GammaHom m 2 → Q) : Prop where
  /-- The value does not depend on the order of the two parts. -/
  symm : ∀ g, θ (g ≫ exchange) = θ g
  /-- The cocycle equation on three disjoint parts. -/
  assoc : ∀ h : GammaHom m 3,
    θ (h ≫ keepLeft) + θ (h ≫ joinLeft) = θ (h ≫ keepRight) + θ (h ≫ joinRight)

/-- The zero function is a cocycle. -/
theorem IsTwoCocycle.zero : IsTwoCocycle (0 : GammaHom m 2 → Q) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The difference of two cocycles is a cocycle. -/
theorem IsTwoCocycle.sub {θ θ' : GammaHom m 2 → Q} (h : IsTwoCocycle θ) (h' : IsTwoCocycle θ') :
    IsTwoCocycle (θ - θ') :=
  ⟨fun g => by simp [h.symm g, h'.symm g], fun w => by
    simp only [Pi.sub_apply, sub_add_sub_comm, h.assoc w, h'.assoc w]⟩

/-- An additive function of parts that vanishes on every letter of a set vanishes on its
parts. -/
theorem eq_zero_of_defect_eq_zero {ψ : GammaHom m 1 → Q} (hψ : ∀ g, defect ψ g = 0)
    (h1 : ∀ i, ψ (SegalGamma.segalMorphism m i) = 0) (s : GammaHom m 1) : ψ s = 0 := by
  have hadd : ∀ S T, Disjoint S T → ψ (ofPart (S ∪ T)) = ψ (ofPart S) + ψ (ofPart T) := by
    intro S T h
    have h' := hψ (ofParts S T)
    rw [defect, ofParts_comp_fold, ofParts_comp_fst, ofParts_comp_snd h, sub_sub,
      sub_eq_zero] at h'
    exact h'
  obtain ⟨S, rfl⟩ := exists_ofPart s
  induction S using Finset.induction with
  | empty => simpa using hadd ∅ ∅ (Finset.disjoint_empty_left _)
  | insert i S hi ih =>
    rw [Finset.insert_eq, hadd _ _ (Finset.disjoint_singleton_left.2 hi), ih,
      ← segalMorphism_eq_ofPart, h1, add_zero]

/-- A symmetric two-cocycle is the defect on the parts of a set of a function of parts with
given values on its letters. -/
theorem IsTwoCocycle.exists_part_defect_eq {θ : GammaHom m 2 → Q}
    (hθ : IsTwoCocycle θ) (a : Fin m → Q) (U : Finset (Fin m)) :
    ∃ ψ : Finset (Fin m) → Q, (∀ i ∈ U, ψ {i} = a i) ∧ ψ ∅ = -θ (ofParts ∅ ∅) ∧
      ∀ S T, S ∪ T ⊆ U → Disjoint S T → ψ (S ∪ T) = ψ S + ψ T + θ (ofParts S T) := by
  have hsymm : ∀ S T, Disjoint S T → θ (ofParts S T) = θ (ofParts T S) := fun S T h => by
    rw [← hθ.symm (ofParts S T), ofParts_comp_exchange h]
  have hassoc : ∀ S T R, Disjoint S (T ∪ R) →
      θ (ofParts S T) + θ (ofParts (S ∪ T) R) = θ (ofParts T R) + θ (ofParts S (T ∪ R)) := by
    intro S T R h
    simpa only [ofThreeParts_comp_keepLeft, ofThreeParts_comp_keepRight h,
      ofThreeParts_comp_joinLeft, ofThreeParts_comp_joinRight] using
        hθ.assoc (ofThreeParts S T R)
  induction U using Finset.induction with
  | empty =>
    refine ⟨fun _ => -θ (ofParts ∅ ∅), by simp, rfl, fun S T h _ => ?_⟩
    obtain ⟨rfl, rfl⟩ : S = ∅ ∧ T = ∅ := Finset.union_eq_empty.1 (Finset.subset_empty.1 h)
    simp
  | insert j U hj ih =>
    obtain ⟨ψ, h1, h0, h2⟩ := ih
    refine ⟨fun S => if j ∈ S then ψ (S.erase j) + a j + θ (ofParts (S.erase j) {j}) else ψ S,
      fun i hi => ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · have h := hassoc ∅ ∅ {i} (Finset.disjoint_empty_left _)
        simp only [Finset.empty_union] at h
        simp only [if_pos (Finset.mem_singleton_self i), Finset.erase_singleton, h0]
        refine sub_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h.symm))
        abel
      · have : j ∉ ({i} : Finset _) := fun e => hj (Finset.mem_singleton.1 e ▸ hi')
        simp only [if_neg this, h1 i hi']
    · simp [h0]
    intro S T hST hd
    dsimp only
    have hsub : ∀ V, V ⊆ insert j U → j ∉ V → V ⊆ U := fun V h h' x hx =>
      (Finset.mem_insert.1 (h hx)).resolve_left fun e => h' (e ▸ hx)
    have case : ∀ S T, S ∪ T ⊆ insert j U → Disjoint S T → j ∈ T →
        ψ ((S ∪ T).erase j) + a j + θ (ofParts ((S ∪ T).erase j) {j}) =
          ψ S + (ψ (T.erase j) + a j + θ (ofParts (T.erase j) {j})) + θ (ofParts S T) := by
      intro S T hST hd hjT
      have hjS : j ∉ S := Finset.disjoint_right.1 hd hjT
      have e : (S ∪ T).erase j = S ∪ T.erase j := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjS]
      have eT : T.erase j ∪ {j} = T := by
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hjT]
      have hU : S ∪ T.erase j ⊆ U := by
        rw [← e]
        exact hsub _ ((Finset.erase_subset _ _).trans hST) (Finset.notMem_erase _ _)
      have h := hassoc S (T.erase j) {j} (by rw [eT]; exact hd)
      rw [eT] at h
      rw [e, h2 _ _ hU (hd.mono_right (Finset.erase_subset _ _))]
      refine sub_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h))
      abel
    by_cases hjT : j ∈ T
    · rw [if_pos (Finset.mem_union_right S hjT), if_pos hjT,
        if_neg (Finset.disjoint_right.1 hd hjT)]
      exact case S T hST hd hjT
    · by_cases hjS : j ∈ S
      · rw [if_pos (Finset.mem_union_left T hjS), if_pos hjS, if_neg hjT, Finset.union_comm,
          case T S (Finset.union_comm S T ▸ hST) hd.symm hjS, hsymm T S hd.symm]
        abel
      · rw [if_neg (by simp [hjS, hjT]), if_neg hjS, if_neg hjT]
        exact h2 S T (hsub _ hST (by simp [hjS, hjT])) hd

/-- A symmetric two-cocycle is the defect of exactly one function of parts with given values on
the letters. -/
theorem IsTwoCocycle.existsUnique_defect_eq {θ : GammaHom m 2 → Q} (hθ : IsTwoCocycle θ)
    (a : Fin m → Q) :
    ∃! ψ : GammaHom m 1 → Q,
      (∀ g, defect ψ g = θ g) ∧ ∀ i, ψ (SegalGamma.segalMorphism m i) = a i := by
  classical
  obtain ⟨ψ, h1, -, h2⟩ := hθ.exists_part_defect_eq a Finset.univ
  have hpart : ∀ S : Finset (Fin m),
      ({i | (ofPart S).hom.toFun i.succ = 1} : Finset (Fin m)) = S := fun S => by
    ext i
    show i ∈ Finset.univ.filter (fun i => (if i ∈ S then (1 : Fin 2) else 0) = 1) ↔ i ∈ S
    by_cases hi : i ∈ S <;> simp [hi]
  refine ⟨fun s => ψ {i | s.hom.toFun i.succ = 1}, ⟨fun g => ?_, fun i => ?_⟩, ?_⟩
  · obtain ⟨S, T, hd, rfl⟩ := exists_ofParts g
    simp only [defect, ofParts_comp_fold, ofParts_comp_fst, ofParts_comp_snd hd, hpart,
      h2 S T (Finset.subset_univ _) hd]
    abel
  · simp only [segalMorphism_eq_ofPart, hpart]
    exact h1 i (Finset.mem_univ i)
  · intro χ hχ
    funext s
    refine sub_eq_zero.1 (eq_zero_of_defect_eq_zero
      (ψ := fun s => χ s - ψ {i | s.hom.toFun i.succ = 1}) (fun g => ?_) (fun i => ?_) s)
    · obtain ⟨S, T, hd, rfl⟩ := exists_ofParts g
      have h := hχ.1 (ofParts S T)
      simp only [defect, ofParts_comp_fold, ofParts_comp_fst, ofParts_comp_snd hd] at h ⊢
      simp only [hpart, h2 S T (Finset.subset_univ _) hd]
      refine Eq.trans ?_ (sub_eq_zero.2 h)
      abel
    · rw [hχ.2 i, segalMorphism_eq_ofPart, hpart, h1 i (Finset.mem_univ i), sub_self]

/-- The objects of the cocycle groupoid over `⟨m⟩`. -/
@[ext]
structure CocyclePoint (Q : Type) [AddCommGroup Q] (m : ℕ) where
  /-- The value on a pair of disjoint parts. -/
  toFun : GammaHom m 2 → Q
  /-- It is a symmetric two-cocycle. -/
  isCocycle : IsTwoCocycle toFun

namespace CocyclePoint

/-- A morphism between two cocycles: a function whose defect is their difference. -/
@[ext]
structure Hom (φ φ' : CocyclePoint Q m) where
  /-- The value on a part. -/
  val : GammaHom m 1 → Q
  /-- The defect is the difference of the cocycles. -/
  eq_add_defect : ∀ g, φ'.toFun g = φ.toFun g + defect val g

instance : Groupoid (CocyclePoint Q m) where
  Hom := Hom
  id φ := ⟨0, fun g => by simp [defect]⟩
  comp e e' := ⟨e.val + e'.val, fun g => by
    rw [defect_add, e'.eq_add_defect, e.eq_add_defect, add_assoc]⟩
  id_comp e := Hom.ext (zero_add e.val)
  comp_id e := Hom.ext (add_zero e.val)
  assoc e e' e'' := Hom.ext (add_assoc e.val e'.val e''.val)
  inv e := ⟨-e.val, fun g => by
    rw [e.eq_add_defect g]
    simp only [defect, Pi.neg_apply]
    abel⟩
  inv_comp e := Hom.ext (neg_add_cancel e.val)
  comp_inv e := Hom.ext (add_neg_cancel e.val)

/-- Morphisms are determined by their values. -/
theorem hom_ext {φ φ' : CocyclePoint Q m} {e e' : φ ⟶ φ'} (h : Hom.val e = Hom.val e') :
    e = e' :=
  Hom.ext h

/-- A transport along equalities of objects does not change the values. -/
theorem val_conj {u v u' v' : CocyclePoint Q m} (h : u = u') (h' : v' = v) (e : u' ⟶ v') :
    Hom.val (eqToHom h ≫ e ≫ eqToHom h') = Hom.val e := by
  subst h h'
  simp

/-- The zero cocycle. -/
def origin (Q : Type) [AddCommGroup Q] (m : ℕ) : CocyclePoint Q m := ⟨0, IsTwoCocycle.zero⟩

/-- A map of Segal's category acts by composition. -/
def push (f : GammaHom m k) : CocyclePoint Q m ⥤ CocyclePoint Q k where
  obj φ := ⟨fun g => φ.toFun (f ≫ g), ⟨fun g => by
      rw [← Category.assoc]
      exact φ.isCocycle.symm (f ≫ g),
    fun h => by
      simp only [← Category.assoc]
      exact φ.isCocycle.assoc (f ≫ h)⟩⟩
  map e := ⟨fun s => Hom.val e (f ≫ s), fun g => by
    simp only [defect, ← Category.assoc]
    exact Hom.eq_add_defect e (f ≫ g)⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The values of a pushed morphism. -/
theorem val_push (f : GammaHom m k) {φ φ' : CocyclePoint Q m} (e : φ ⟶ φ') (s : GammaHom k 1) :
    Hom.val ((push f).map e) s = Hom.val e (f ≫ s) :=
  rfl

/-- The identity acts as the identity functor. -/
theorem push_id : push (m := m) (k := m) (𝟙 _) = 𝟭 (CocyclePoint Q m) :=
  CategoryTheory.Functor.ext
    (fun φ => CocyclePoint.ext (funext fun g => congrArg φ.toFun (Category.id_comp g)))
    fun _ _ e => hom_ext <| Eq.trans (funext fun s => congrArg (Hom.val e) (Category.id_comp s))
      (val_conj _ _ _).symm

/-- A composite acts as the composite of the functors. -/
theorem push_comp {l : ℕ} (f : GammaHom m k) (g : GammaHom k l) :
    push (Q := Q) (f ≫ g) = push f ⋙ push g :=
  CategoryTheory.Functor.ext
    (fun φ => CocyclePoint.ext (funext fun h => congrArg φ.toFun (Category.assoc f g h)))
    fun _ _ e => hom_ext <| by
      refine Eq.trans ?_ (val_conj _ _ ((push g).map ((push f).map e))).symm
      exact funext fun s => congrArg (Hom.val e) (Category.assoc f g s)

/-- The Segal functor of the cocycle groupoids. -/
abbrev segal (Q : Type) [AddCommGroup Q] (m : ℕ) : CocyclePoint Q m ⥤ (Fin m → CocyclePoint Q 1) :=
  Functor.pi' fun β : Fin m => push (SegalGamma.segalMorphism m β)

/-- Any two cocycles are joined by exactly one morphism with given values on the letters. -/
theorem existsUnique_hom (φ φ' : CocyclePoint Q m) (a : Fin m → Q) :
    ∃! e : φ ⟶ φ', ∀ i, Hom.val e (SegalGamma.segalMorphism m i) = a i := by
  obtain ⟨ψ, hψ, huniq⟩ := (φ'.isCocycle.sub φ.isCocycle).existsUnique_defect_eq a
  exact ⟨⟨ψ, fun g => by rw [hψ.1 g, Pi.sub_apply, add_sub_cancel]⟩, hψ.2, fun e he =>
    hom_ext (huniq _ ⟨fun g => by rw [Pi.sub_apply, Hom.eq_add_defect e g, add_sub_cancel_left],
      he⟩)⟩

/-- The Segal functors are equivalences. -/
theorem isEquivalence_segal (m : ℕ) : (segal Q m).IsEquivalence := by
  have hval : ∀ {φ φ' : CocyclePoint Q m} (e : φ ⟶ φ') (i : Fin m),
      Hom.val ((segal Q m).map e i) (SegalGamma.segalMorphism 1 0) =
        Hom.val e (SegalGamma.segalMorphism m i) := fun e i => by
    refine (val_push _ _ _).trans (congrArg _ ?_)
    exact ext_succ fun j => by
      show (SegalGamma.segalMorphism 1 0).hom.toFun
        ((SegalGamma.segalMorphism m i).hom.toFun j.succ) =
          (SegalGamma.segalMorphism m i).hom.toFun j.succ
      generalize (SegalGamma.segalMorphism m i).hom.toFun j.succ = v
      fin_cases v <;> rfl
  refine { faithful := ⟨fun {φ φ'} e e' h => ?_⟩, full := ⟨fun {φ φ'} u => ?_⟩,
           essSurj := ⟨fun Y => ?_⟩ }
  · refine (existsUnique_hom φ φ' fun i => Hom.val e (SegalGamma.segalMorphism m i)).unique
      (fun i => rfl) fun i => ?_
    rw [← hval e' i, ← hval e i, h]
  · obtain ⟨e, he, -⟩ := existsUnique_hom φ φ' fun i => Hom.val (u i) (SegalGamma.segalMorphism 1 0)
    refine ⟨e, funext fun i => ?_⟩
    refine (existsUnique_hom _ _ fun _ => Hom.val (u i) (SegalGamma.segalMorphism 1 0)).unique
      (fun j => ?_) fun j => ?_
    · obtain rfl := Fin.fin_one_eq_zero j
      exact (hval e i).trans (he i)
    · obtain rfl := Fin.fin_one_eq_zero j
      rfl
  · exact ⟨origin Q m, ⟨Pi.isoMk fun i => (Groupoid.isoEquivHom _ _).symm
      (existsUnique_hom _ (Y i) 0).exists.choose⟩⟩

end CocyclePoint

/-- The cocycle groupoids as a functor on Segal's category. -/
def cocycleGamma (Q : Type) [AddCommGroup Q] : SegalGamma ⥤ Grpd.{0, 0} where
  obj m := Grpd.of (CocyclePoint Q m)
  map f := CocyclePoint.push f
  map_id _ := CocyclePoint.push_id
  map_comp f g := CocyclePoint.push_comp f g

end CobordismGeneral
