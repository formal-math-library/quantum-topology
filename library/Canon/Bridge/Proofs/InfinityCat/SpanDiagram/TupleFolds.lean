import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations

/-!
# Functors of tuples act by multilinear morphisms

Let a functor of tuples have equivalences from its values to the products of presentable
infinity-categories read at the entries, send maps of single entries to functors that preserve
small colimits and the fold of two equal entries to a functor that preserves them separately.
Then it sends every map of tuples to a morphism of families that is multilinear: every fold is
made of binary ones, and every map is, at each target, pullbacks followed by a fold.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2.

## Main results

* `InfinityCat.PointedTuple.exists_multilinear_fold`: the fold of any number of equal entries.
* `InfinityCat.PointedTuple.exists_isMultilinear`: all maps of tuples.
-/

universe v t w u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.PointedTuple

variable {C : Type t} [Category.{v} C]

/-- Maps between constant tuples that are the identity on entries agree if they do on positions. -/
private theorem constant_hom_ext {n m : ℕ} {Y : C}
    {f g : (constant n).obj (op Y) ⟶ (constant m).obj (op Y)} (h : f.index = g.index)
    (hf : ∀ i j hij, f.map i j hij = 𝟙 Y) (hg : ∀ i j hij, g.map i j hij = 𝟙 Y) : f = g :=
  Hom.ext' h fun i j hij hij' => (hf i j hij).trans (hg i j hij').symm

/-- A composite of maps that are the identity on entries is one. -/
private theorem comp_map_eq_id {n m l : ℕ} {Y : C}
    {f : (constant n).obj (op Y) ⟶ (constant m).obj (op Y)}
    {g : (constant m).obj (op Y) ⟶ (constant l).obj (op Y)}
    (hf : ∀ i j h, f.map i j h = 𝟙 Y) (hg : ∀ i j h, g.map i j h = 𝟙 Y) (i j)
    (h : (f ≫ g).index i = some j) : (f ≫ g).map i j h = 𝟙 Y := by
  obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h
  rw [comp_map f g ha ha' h, hf, hg]
  exact Category.id_comp _

/-- The inert maps of constant tuples are the identity on entries. -/
private theorem inert_map_eq_id {n : ℕ} {Y : C} (i : Fin n) (i' j)
    (h : (inert ((constant n).obj (op Y)) i).index i' = some j) :
    (inert ((constant n).obj (op Y)) i).map i' j h = 𝟙 Y :=
  rfl

variable (F : PointedTuple C ⥤ SSet.{u}) (V : C → PresentableObj.{w, u})
  (ev : ∀ Y : C, F.obj ((constant 1).obj (op Y)) ⟶ (V Y).carrier)
  (hψ : ∀ X : PointedTuple C,
    IsEquivalence (piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)))
  (htwo : ∀ Y : C, ∃ T : piSSet (fun _ : Fin 2 => (V Y).carrier) ⟶ (V Y).carrier,
    PreservesColimitsSeparately.{w} T ∧
      AreNaturallyEquivalent (F.map (fold 2 Y) ≫ ev Y)
        ((piSSetLift fun i : Fin 2 => F.map (((constant 2).obj (op Y)).inert i) ≫ ev Y) ≫ T))

include hψ htwo in
/-- **A fold of equal entries is multilinear if the binary one is.** -/
theorem exists_multilinear_fold (Y : C) : ∀ n : ℕ,
    ∃ T : piSSet (fun _ : Fin n => (V Y).carrier) ⟶ (V Y).carrier,
      PreservesColimitsSeparately.{w} T ∧
        AreNaturallyEquivalent (F.map (fold n Y) ≫ ev Y)
          ((piSSetLift fun i : Fin n => F.map (((constant n).obj (op Y)).inert i) ≫ ev Y) ≫ T) := by
  intro n
  induction n with
  | zero =>
    obtain ⟨h₁, -, G, hG, -⟩ := id (hψ ((constant 0).obj (op Y)))
    refine ⟨G ≫ F.map (fold 0 Y) ≫ ev Y, fun i => i.elim0, ?_⟩
    have h := hG.comp_right (F.map (fold 0 Y) ≫ ev Y)
    rw [Category.id_comp, Category.assoc] at h
    exact h
  | succ n ih =>
    obtain ⟨T, hT, hT'⟩ := ih
    obtain ⟨T₂, hT₂, hT₂'⟩ := htwo Y
    let part : Fin (n + 1) → Fin 2 := fun i => if i = Fin.last n then 1 else 0
    let kept : Fin (n + 1) → Option (Fin n) :=
      fun i => if h : (i : ℕ) < n then some ⟨i, h⟩ else none
    let merge : (constant (n + 1)).obj (op Y) ⟶ (constant 2).obj (op Y) :=
      ⟨fun i => some (part i), fun _ _ _ => 𝟙 Y⟩
    let keep : (constant (n + 1)).obj (op Y) ⟶ (constant n).obj (op Y) :=
      ⟨kept, fun _ _ _ => 𝟙 Y⟩
    let init : piSSet (fun _ : Fin (n + 1) => (V Y).carrier) ⟶
        piSSet fun _ : Fin n => (V Y).carrier :=
      piSSetLift fun q => piSSetProj q.castSucc
    have e₂ : merge ≫ fold 2 Y = fold (n + 1) Y :=
      constant_hom_ext rfl (comp_map_eq_id (fun _ _ _ => rfl) fun _ _ _ => rfl) fun _ _ _ => rfl
    have e₁ : merge ≫ inert _ (1 : Fin 2) = inert _ (Fin.last n) := by
      refine constant_hom_ext (funext fun (i : Fin (n + 1)) => ?_)
        (comp_map_eq_id (fun _ _ _ => rfl) (inert_map_eq_id _)) (inert_map_eq_id _)
      change (if part i = 1 then some (0 : Fin 1) else none) =
        if i = Fin.last n then some (0 : Fin 1) else none
      by_cases hi : i = Fin.last n <;> simp [part, hi]
    have e₀ : merge ≫ inert _ (0 : Fin 2) = keep ≫ fold n Y := by
      refine constant_hom_ext (funext fun (i : Fin (n + 1)) => ?_)
        (comp_map_eq_id (fun _ _ _ => rfl) (inert_map_eq_id _))
        (comp_map_eq_id (fun _ _ _ => rfl) fun _ _ _ => rfl)
      change (if part i = 0 then some (0 : Fin 1) else none) =
        (kept i).bind fun _ => some (0 : Fin 1)
      by_cases hi : i = Fin.last n
      · simp [part, kept, hi]
      · have hlt : (i : ℕ) < n := Fin.lt_last_iff_ne_last.2 hi
        simp [part, kept, hi, hlt]
    have eq : ∀ q : Fin n, keep ≫ inert _ q = inert _ q.castSucc := fun q => by
      refine constant_hom_ext (funext fun (i : Fin (n + 1)) => ?_)
        (comp_map_eq_id (fun _ _ _ => rfl) (inert_map_eq_id _)) (inert_map_eq_id _)
      change ((kept i).bind fun a => if a = q then some (0 : Fin 1) else none) =
        if i = q.castSucc then some (0 : Fin 1) else none
      by_cases hlt : (i : ℕ) < n
      · simp [kept, hlt, Fin.ext_iff]
      · have hq : i ≠ q.castSucc := fun e => hlt (by rw [e]; exact q.2)
        simp [kept, hlt, hq]
    let r : Fin 2 → (piSSet (fun _ : Fin (n + 1) => (V Y).carrier) ⟶ (V Y).carrier) :=
      ![init ≫ T, piSSetProj (Fin.last n)]
    refine ⟨piSSetLift r ≫ T₂, ?_, ?_⟩
    · refine preservesColimitsSeparately_lift_comp r hT₂
        (fun i => if i = Fin.last n then (1 : Fin 2) else 0) (fun i x => ?_) fun i x p hp => ?_
      · by_cases hi : i = Fin.last n
        · subst hi
          simp only [if_pos]
          exact (congrArg SSet.PreservesSmallColimits.{w} (piSSetInsert_proj_self _ x)).mpr
            (PresentableObj.preservesSmallColimits_id _)
        · obtain ⟨q, rfl⟩ : ∃ q : Fin n, q.castSucc = i :=
            ⟨i.castPred hi, Fin.castSucc_castPred i hi⟩
          simp only [if_neg hi]
          exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ T) (piSSetInsert_comp_reindex Fin.castSucc
              (Fin.castSucc_injective n) q x)))).mpr (hT _ _)
      · by_cases hi : i = Fin.last n
        · subst hi
          rw [if_pos rfl] at hp
          obtain rfl : p = 0 := by omega
          exact ⟨_, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T)
            (piSSetInsert_comp_reindex_of_ne Fin.castSucc _ (fun q => q.castSucc_ne_last) x)).trans
              (SSet.const_comp _ _))⟩
        · rw [if_neg hi] at hp
          obtain rfl : p = 1 := by omega
          exact ⟨_, piSSetInsert_proj_of_ne i x (Ne.symm hi)⟩
    · have h := hT₂'.comp_left (F.map merge)
      rw [← F.map_comp_assoc, e₂] at h
      refine h.trans ?_
      rw [← Category.assoc, ← Category.assoc]
      refine AreNaturallyEquivalent.comp_right ?_ T₂
      rw [show (F.map merge ≫ piSSetLift fun i : Fin 2 =>
          F.map (((constant 2).obj (op Y)).inert i) ≫ ev Y) =
          piSSetLift fun i => F.map (merge ≫ inert _ i) ≫ ev Y from
        piSSet_hom_ext fun _ => (Category.assoc _ _ _).trans (F.map_comp_assoc _ _ _).symm]
      rw [show ((piSSetLift fun i : Fin (n + 1) =>
          F.map (((constant (n + 1)).obj (op Y)).inert i) ≫ ev Y) ≫ piSSetLift r) =
          piSSetLift fun l => (piSSetLift fun i : Fin (n + 1) =>
            F.map (((constant (n + 1)).obj (op Y)).inert i) ≫ ev Y) ≫ r l from rfl]
      refine AreNaturallyEquivalent.piSSet_lift fun l => ?_
      fin_cases l
      · have h₀ := hT'.comp_left (F.map keep)
        rw [← F.map_comp_assoc, ← e₀] at h₀
        have e : (F.map keep ≫ piSSetLift fun i : Fin n =>
            F.map (((constant n).obj (op Y)).inert i) ≫ ev Y) =
            (piSSetLift fun i : Fin (n + 1) =>
              F.map (((constant (n + 1)).obj (op Y)).inert i) ≫ ev Y) ≫ init :=
          piSSet_hom_ext fun q => (Category.assoc _ _ _).trans
            ((F.map_comp_assoc _ _ _).symm.trans (congrArg (fun φ => F.map φ ≫ ev Y) (eq q)))
        rw [← Category.assoc, e, Category.assoc] at h₀
        exact h₀
      · change AreNaturallyEquivalent (F.map (merge ≫ inert _ (1 : Fin 2)) ≫ ev Y)
          (F.map (((constant (n + 1)).obj (op Y)).inert (Fin.last n)) ≫ ev Y)
        rw [e₁]
        exact areNaturallyEquivalent_refl _

include hψ htwo in
/-- **Every map of tuples is multilinear**, if pullbacks preserve small colimits and the binary
fold preserves them separately. -/
theorem exists_isMultilinear
    (hpull : ∀ {Y' Y : C} (h : Y' ⟶ Y), ∃ P : (V Y).carrier ⟶ (V Y').carrier,
      SSet.PreservesSmallColimits.{w} P ∧
        AreNaturallyEquivalent (F.map ((constant 1).map h.op) ≫ ev Y') (ev Y ≫ P))
    {X Y : PointedTuple C} (f : X ⟶ Y) :
    ∃ o : PresentableFamily.toCatFamily.{w, u} ⟨X.index.card, fun i => V (X.obj i)⟩ ⟶
        PresentableFamily.toCatFamily ⟨Y.index.card, fun j => V (Y.obj j)⟩,
      PresentableFamily.IsMultilinear.{w} o ∧ CatFamily.index o = f.index ∧
        AreNaturallyEquivalent
          (F.map f ≫ piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j))
          ((piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)) ≫ CatFamily.productHom o) := by
  classical
  let d := fun j => Fintype.card {i : Fin X.index.card // f.index i = some j}
  let e : ∀ j, Fin (d j) ≃ {i : Fin X.index.card // f.index i = some j} :=
    fun j => (Fintype.equivFin _).symm
  choose T hT hT' using fun j => exists_multilinear_fold F V ev hψ htwo (Y.obj j) (d j)
  choose P hP hP' using fun j (i : {i : Fin X.index.card // f.index i = some j}) =>
    hpull (f.map i.1 j i.2)
  let r : ∀ j, piSSet (fun i : {i // f.index i = some j} => (V (X.obj i.1)).carrier) ⟶
      (V (Y.obj j)).carrier := fun j =>
    (piSSetLift fun l => piSSetProj (X := fun i : {i // f.index i = some j} =>
      (V (X.obj i.1)).carrier) (e j l) ≫ P j (e j l)) ≫ T j
  have hr : ∀ j, PreservesColimitsSeparately.{w} (r j) := fun j => by
    refine preservesColimitsSeparately_lift_comp _ (hT j) (e j).symm (fun i x => ?_)
      fun i x p hp => ?_
    · have key : ∀ i', i' = i → SSet.PreservesSmallColimits.{w}
          (piSSetInsert i x ≫ piSSetProj i' ≫ P j i') := by
        rintro _ rfl
        rw [← Category.assoc, piSSetInsert_proj_self, Category.id_comp]
        exact hP j _
      exact key _ ((e j).apply_symm_apply i)
    · have hne : e j p ≠ i := fun h => hp (((e j).symm_apply_apply p).symm.trans
        (congrArg (e j).symm h))
      exact ⟨_, by rw [← Category.assoc, piSSetInsert_proj_of_ne i x hne, SSet.const_comp]⟩
  let A := PresentableFamily.toCatFamily.{w, u} ⟨X.index.card, fun i => V (X.obj i)⟩
  let B := PresentableFamily.toCatFamily.{w, u} ⟨Y.index.card, fun j => V (Y.obj j)⟩
  let o : A ⟶ B := CatFamily.homMk A B f.index r
  have ho : ∀ j, CatFamily.operation o j = r j :=
    CatFamily.operation_homMk (X := A) (Y := B) f.index r
  refine ⟨o, fun j => ?_, rfl, ?_⟩
  · rw [ho j]
    exact hr j
  have hl : (F.map f ≫ piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j)) =
      piSSetLift fun j => F.map (f ≫ Y.inert j) ≫ ev (Y.obj j) :=
    piSSet_hom_ext fun j => by
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj, F.map_comp_assoc]
  have hp : CatFamily.productHom o =
      piSSetLift fun j => (piSSetLift fun i : {i // f.index i = some j} => piSSetProj i.1) ≫ r j :=
    congrArg piSSetLift (funext fun j => congrArg (_ ≫ ·) (ho j))
  rw [hl, hp]
  refine AreNaturallyEquivalent.piSSet_lift
    (g := fun j => (piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)) ≫
      (piSSetLift fun i : {i // f.index i = some j} => piSSetProj i.1) ≫ r j) fun j => ?_
  let g : X ⟶ (constant (d j)).obj (op (Y.obj j)) :=
    ⟨fun i => if h : f.index i = some j then some ((e j).symm ⟨i, h⟩) else none,
      fun i l h => f.map i j (Classical.byContradiction fun hn => by simp [hn] at h)⟩
  have hg : g ≫ fold (d j) (Y.obj j) = f ≫ Y.inert j := by
    refine Hom.ext' (funext fun i => ?_) fun i l hl hr => ?_
    · rw [comp_index, comp_index]
      by_cases h : f.index i = some j
      · simp [g, fold, inert, h]
        rfl
      · rcases hfi : f.index i with _ | a
        · simp [g, hfi]
        · have ha : a ≠ j := fun e => h (hfi.trans (congrArg some e))
          simp [g, inert, hfi, ha]
    · obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 hr
      obtain rfl : a = j := Classical.byContradiction fun hn => by simp [inert, hn] at ha'
      have hi : g.index i = some ((e a).symm ⟨i, ha⟩) := dif_pos ha
      rw [comp_map g (fold (d a) (Y.obj a)) hi (congrArg some (Fin.fin_one_eq_zero l).symm) hl,
        comp_map f (Y.inert a) ha ha' hr]
      rfl
  have hq : ∀ l, g ≫ inert _ l = X.inert (e j l).1 ≫
      (constant 1).map (f.map (e j l).1 j (e j l).2).op := fun l => by
    refine (inert_natural g (i := (e j l).1) ?_ fun i' hi' => ?_).symm
    · exact (dif_pos (e j l).2).trans (congrArg some ((e j).symm_apply_apply l))
    · by_cases h : f.index i' = some j
      · exact congrArg Subtype.val ((e j).symm.injective ((Option.some.inj
          ((dif_pos h).symm.trans hi')).trans ((e j).symm_apply_apply l).symm) :
            (⟨i', h⟩ : {i // f.index i = some j}) = e j l)
      · exact absurd ((dif_neg h).symm.trans hi') (by simp)
  have h := (hT' j).comp_left (F.map g)
  rw [← F.map_comp_assoc, hg] at h
  refine h.trans ?_
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine AreNaturallyEquivalent.comp_right ?_ (T j)
  rw [show (F.map g ≫ piSSetLift fun l : Fin (d j) =>
      F.map (((constant (d j)).obj (op (Y.obj j))).inert l) ≫ ev (Y.obj j)) =
      piSSetLift fun l => F.map (g ≫ inert _ l) ≫ ev (Y.obj j) from
    piSSet_hom_ext fun _ => (Category.assoc _ _ _).trans (F.map_comp_assoc _ _ _).symm]
  refine AreNaturallyEquivalent.piSSet_lift
    (g := fun l => F.map (X.inert (e j l).1) ≫ ev (X.obj (e j l).1) ≫ P j (e j l)) fun l => ?_
  exact (congrArg (AreNaturallyEquivalent · _) ((congrArg (fun φ => F.map φ ≫ ev (Y.obj j))
    (hq l)).trans (F.map_comp_assoc _ _ _))).mpr ((hP' j (e j l)).comp_left _)

end InfinityCat.PointedTuple

end
