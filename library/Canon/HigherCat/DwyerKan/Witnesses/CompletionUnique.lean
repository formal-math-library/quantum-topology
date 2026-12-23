import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.KanReplacement

/-!
# Completions of levelwise replacements are unique up to levelwise equivalence

A space `X` that need not be a fold Segal space is completed after a replacement: a map
`j : X ⟶ P` that is a weak homotopy equivalence at every level, followed by a completion
`c : P ⟶ Y`. Neither choice matters. Under a functorial replacement `N : 𝟭 ⟶ W` by diagrams of
Kan complexes every such composite `j ≫ c` becomes a completion of the one space `W.obj X`; two
of them identify the same objects of `X`, every map between their targets under `X` is a weak
homotopy equivalence at every level, and all of them are such when some replacement of `X` is
already complete.

## Main statements

* `HigherCat.exists_kanReplacement_functor`
* `HigherCat.IsCompletion.map_kanReplacement`
* `HigherCat.IsCompletion.isEquivalentObj_comp_iff`
* `HigherCat.IsCompletion.isWeakEquivalence_app_of_comp_eq`
* `HigherCat.IsCompletion.isWeakEquivalence_comp_app_of_isCompleteNFoldSegal`
-/

universe u

open CategoryTheory Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Diagrams of spaces have a functorial replacement by diagrams of Kan complexes: a functor with
a natural map from the identity whose components are weak homotopy equivalences at every
level. -/
theorem exists_kanReplacement_functor (n : ℕ) :
    ∃ (W : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n)
      (N : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ W),
      (∀ X K, SSet.KanComplex ((W.obj X).obj K)) ∧ ∀ X K, IsWeakEquivalence ((N.app X).app K) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  refine ⟨(Functor.whiskeringRight _ _ _).obj R,
    { app := fun X => (Functor.rightUnitor X).inv ≫ Functor.whiskerLeft X η
      naturality := ?_ }, fun X K => hR _, fun X K => ?_⟩
  · intro X Y f
    ext K : 2
    simpa using η.naturality (f.app K)
  · simpa using hη (X.obj K)

variable {W : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n}
  {N : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ W}

/-- A natural map from the identity whose components are weak homotopy equivalences at every
level carries such maps to such maps. -/
theorem isWeakEquivalence_map_app_iff (hN : ∀ X K, IsWeakEquivalence ((N.app X).app K))
    {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((W.map f).app K) ↔ IsWeakEquivalence (f.app K) := by
  have e : f.app K ≫ (N.app Y).app K = (N.app X).app K ≫ (W.map f).app K :=
    NatTrans.congr_app (N.naturality f) K
  exact ⟨fun h => IsWeakEquivalence.of_comp_right (hN Y K) (e ▸ (hN X K).comp h),
    fun h => IsWeakEquivalence.of_comp_left (hN X K) (e ▸ h.comp (hN Y K))⟩

/-- A square whose sides are weak homotopy equivalences at every level, from a completion to a
map of diagrams of Kan complexes, makes that map a completion. -/
theorem IsCompletion.of_levelwise_square : ∀ {n : ℕ} {P Y P' Y' : NUpleSimplicialSpace.{u} n}
    {c : P ⟶ Y} {c' : P' ⟶ Y'} {a : P ⟶ P'} {b : Y ⟶ Y'}, IsCompletion c → c ≫ b = a ≫ c' →
      (∀ K, IsWeakEquivalence (a.app K)) → (∀ K, IsWeakEquivalence (b.app K)) →
      (∀ K, SSet.KanComplex (P'.obj K)) → (∀ K, SSet.KanComplex (Y'.obj K)) → IsCompletion c'
  | 0, P, Y, P', Y', c, c', a, b, hc, w, ha, hb, _, kY' =>
    (isCompletion_zero_iff c').2 ⟨kY' _, IsWeakEquivalence.of_comp_left (ha _)
      ((congrArg IsWeakEquivalence (NatTrans.congr_app w (op (zeroIndex 0)))).mp
        (((isCompletion_zero_iff c).1 hc).2.comp (hb _)))⟩
  | n + 1, P, Y, P', Y', c, c', a, b, ⟨hP, hY, hc⟩, w, ha, hb, kP', kY' => by
    have hP' := (isNFoldSegal_iff_of_levelwise a hP.kanComplex_level kP' ha).1 hP
    have hY' := (isCompleteNFoldSegal_iff_of_levelwise b (fun _ => hY.2.1 _) kY' hb).1 hY
    exact ⟨hP', hY', (isDwyerKanEquivalence_iff_of_levelwise w hP hY.1 hP' hY'.1 ha hb
      hP.kanComplex_level (fun _ => hY.2.1 _) kP' kY').1 hc⟩

/-- A weak homotopy equivalence at every level of diagrams of Kan complexes followed by a
completion is a completion. -/
theorem IsCompletion.levelwise_comp {A B Y : NUpleSimplicialSpace.{u} n} {f : A ⟶ B} {c : B ⟶ Y}
    (hc : IsCompletion c) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsCompletion (f ≫ c) :=
  ⟨(isNFoldSegal_iff_of_levelwise f kA kB hf).2 hc.1, hc.2.1,
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence f kA kB hf).comp_of_isNFoldSegal
      hc.2.2 hc.2.1.1⟩

variable {X P Y : NUpleSimplicialSpace.{u} n} {j : X ⟶ P} {c : P ⟶ Y}

/-- Whatever the replacement of `X` and whatever its completion, the composite becomes, under a
functorial replacement, a completion of the one space `W.obj X`. -/
theorem IsCompletion.map_kanReplacement (hc : IsCompletion c)
    (hj : ∀ K, IsWeakEquivalence (j.app K)) (hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K))
    (hN : ∀ X K, IsWeakEquivalence ((N.app X).app K)) : IsCompletion (W.map (j ≫ c)) := by
  rw [W.map_comp]
  exact (hc.of_levelwise_square (N.naturality c) (hN P) (hN Y) (hW P) (hW Y)).levelwise_comp
    (hW X) (hW P) fun K => (isWeakEquivalence_map_app_iff hN j K).2 (hj K)

variable {P' Y' : NUpleSimplicialSpace.{u} n} {j' : X ⟶ P'} {c' : P' ⟶ Y'}

/-- Two objects of `X` have equivalent images in a completion of a replacement exactly when
they have equivalent images in the functorial replacement. -/
theorem IsCompletion.isEquivalentObj_comp_iff_kanReplacement (hc : IsCompletion c)
    (hj : ∀ K, IsWeakEquivalence (j.app K)) (hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K))
    (hN : ∀ X K, IsWeakEquivalence ((N.app X).app K)) (x x' : X.Obj) :
    IsEquivalentObj Y (objMap (j ≫ c) x) (objMap (j ≫ c) x') ↔
      IsEquivalentObj (W.obj X) (objMap (N.app X) x) (objMap (N.app X) x') := by
  obtain ⟨hX, hY, hG⟩ := hc.map_kanReplacement hj hW hN
  have hb := isDwyerKanEquivalence_of_forall_isWeakEquivalence (N.app Y) (fun _ => hc.2.1.2.1 _)
    (hW Y) (hN Y)
  have e : ∀ z, objMap (N.app Y) (objMap (j ≫ c) z) =
      objMap (W.map (j ≫ c)) (objMap (N.app X) z) := fun z =>
    congrArg (fun t : X ⟶ W.obj Y => objMap t z) (N.naturality (j ≫ c))
  constructor
  · intro h
    refine hG.isEquivalentObj_of_map_of_isNFoldSegal hX hY.1 ?_
    rw [← e, ← e]
    exact IsEquivalentObj.map (N.app Y) h
  · intro h
    refine hb.isEquivalentObj_of_map_of_isNFoldSegal hc.2.1.1 hY.1 ?_
    rw [e, e]
    exact IsEquivalentObj.map (W.map (j ≫ c)) h

/-- Two completions of replacements of `X` identify the same objects of `X`. -/
theorem IsCompletion.isEquivalentObj_comp_iff (hc : IsCompletion c) (hc' : IsCompletion c')
    (hj : ∀ K, IsWeakEquivalence (j.app K)) (hj' : ∀ K, IsWeakEquivalence (j'.app K))
    (x x' : X.Obj) :
    IsEquivalentObj Y (objMap (j ≫ c) x) (objMap (j ≫ c) x') ↔
      IsEquivalentObj Y' (objMap (j' ≫ c') x) (objMap (j' ≫ c') x') := by
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{u} n
  exact (hc.isEquivalentObj_comp_iff_kanReplacement hj hW hN x x').trans
    (hc'.isEquivalentObj_comp_iff_kanReplacement hj' hW hN x x').symm

/-- A map between two completions of replacements of `X` that commutes with the maps from `X` is
a weak homotopy equivalence at every level. -/
theorem IsCompletion.isWeakEquivalence_app_of_comp_eq (hc : IsCompletion c)
    (hc' : IsCompletion c') (hj : ∀ K, IsWeakEquivalence (j.app K))
    (hj' : ∀ K, IsWeakEquivalence (j'.app K)) {h : Y ⟶ Y'} (w : (j ≫ c) ≫ h = j' ≫ c')
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (h.app K) := by
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{u} n
  obtain ⟨hX, hY, hG⟩ := hc.map_kanReplacement hj hW hN
  obtain ⟨-, hY', hG'⟩ := hc'.map_kanReplacement hj' hW hN
  rw [← w, W.map_comp] at hG'
  exact (isWeakEquivalence_map_app_iff hN h K).1
    ((IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal hG hG' hX hY
      hY').isWeakEquivalence_app_of_isCompleteNFoldSegal hY hY' K)

/-- When a replacement of `X` is complete, every completion of a replacement of `X` receives
`X` by a weak homotopy equivalence at every level. -/
theorem IsCompletion.isWeakEquivalence_comp_app_of_isCompleteNFoldSegal (hc : IsCompletion c)
    (hj : ∀ K, IsWeakEquivalence (j.app K)) {i : X ⟶ P'}
    (hi : ∀ K, IsWeakEquivalence (i.app K)) (hP' : IsCompleteNFoldSegal P')
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((j ≫ c).app K) := by
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{u} n
  obtain ⟨-, hY, hG⟩ := hc.map_kanReplacement hj hW hN
  have hX : IsCompleteNFoldSegal (W.obj X) :=
    (isCompleteNFoldSegal_iff_of_levelwise (W.map i) (hW X) (hW P')
      fun K => (isWeakEquivalence_map_app_iff hN i K).2 (hi K)).2
      ((isCompleteNFoldSegal_iff_of_levelwise (N.app P') (fun _ => hP'.2.1 _) (hW P')
        (hN P')).1 hP')
  exact (isWeakEquivalence_map_app_iff hN (j ≫ c) K).1
    (hG.isWeakEquivalence_app_of_isCompleteNFoldSegal hX hY K)

end HigherCat
