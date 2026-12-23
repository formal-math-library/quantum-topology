/-
Merged states read as standard closed composites.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.NormalForms
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Reduced

/-!
# Merged states

A merged state has a list of colours, one for each of its pairs, in any order.  The pairs of the
older colours pass those of the newest, which then form a component in front of the rest, so by
recursion the value is the standard closed composite of the numbers of pairs of the colours.  On
bouquets this is the isomorphism of the bouquet.  A cell between merged states is merged when it
is, read in this way, a composite of a class of cells between standard closed composites.

## Main definitions

* `Push.newestCount`, `Push.olders`, `Push.handleCounts`: the colours of a list counted.
* `Push.splitLoops`: the pairs of the newest colour passed by the others.
* `Push.mergedIso`: the value of a merged state.
* `Push.IsMergedCell`: the cells which are composites of a class between standard composites.

## Main results

* `Push.IsMergedCell.comp`, `Push.IsMergedCell.composite_bouquet`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The pairs of single colours. -/
abbrev loopsOf (l : List (Fin q)) : List (Fin q × Fin q) :=
  l.map fun c => (c, c)

/-- How often the newest colour occurs. -/
def newestCount : List (Fin (q + 1)) → ℕ
  | [] => 0
  | c :: l => Fin.cases (newestCount l + 1) (fun _ => newestCount l) c

/-- The older colours of a list. -/
def olders : List (Fin (q + 1)) → List (Fin q)
  | [] => []
  | c :: l => Fin.cases (olders l) (fun c => c :: olders l) c

/-- The numbers of occurrences of the colours, the newest first. -/
def handleCounts : (q : ℕ) → List (Fin q) → List ℕ
  | 0, _ => []
  | q + 1, l => newestCount l :: handleCounts q (olders l)

/-- A pair passes the pairs of the newest colour. -/
def passLoops (c : Fin (q + 1)) : (g : ℕ) →
    (Forest.pairAct D.mul (D.unit ≫ D.comul) c c ≫ pairsRun D (loops q g) ≅
      pairsRun D (loops q g) ≫ Forest.pairAct D.mul (D.unit ≫ D.comul) c c)
  | 0 => ρ_ _ ≪≫ (λ_ _).symm
  | g + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso ((ColourMap.pair D c c).pairNat 0 0) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (passLoops c g) ≪≫ (α_ _ _ _).symm

/-- The pairs of the newest colour put in before the others. -/
def splitLoops : (l : List (Fin (q + 1))) →
    (pairsRun D (loopsOf l) ≅ pairsRun D (loops q (newestCount l)) ≫
      pairsRun D ((loopsOf (olders l)).map fun x => (x.1.succ, x.2.succ)))
  | [] => (λ_ _).symm
  | c :: l =>
    Fin.cases (motive := fun c => pairsRun D (loopsOf (c :: l)) ≅
        pairsRun D (loops q (newestCount (c :: l))) ≫
          pairsRun D ((loopsOf (olders (c :: l))).map fun x => (x.1.succ, x.2.succ)))
      (whiskerLeftIso _ (splitLoops l) ≪≫ (α_ _ _ _).symm)
      (fun c => whiskerLeftIso _ (splitLoops l) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (passLoops D c.succ _) _ ≪≫ α_ _ _ _) c

variable (h : D.RigidityLaw)

/-- A merged state with its newest colour as a component in front of the rest. -/
def splitState (l : List (Fin (q + 1))) :
    (⟨q + 1, PUnit.unit, loopsOf l⟩ : State.{u} []).value D ≅
      (⟨q + 1, PUnit.unit, loops q (newestCount l) ++
        (loopsOf (olders l)).map fun x => (x.1.succ, x.2.succ)⟩ : State.{u} []).value D :=
  whiskerLeftIso _ (whiskerRightIso (splitLoops D l ≪≫ (pairsRunAppend D _ _).symm) _)

/-- The value of a merged state is the standard closed composite of its counts. -/
def mergedIso : (q : ℕ) → (l : List (Fin q)) →
    ((⟨q, PUnit.unit, loopsOf l⟩ : State.{u} []).value D ≅
      StandardHandle.closed D (handleCounts q l))
  | 0, [] => λ_ _ ≪≫ λ_ _
  | 0, c :: _ => c.elim0
  | q + 1, l => splitState D l ≪≫
      componentState D h (newestCount l) ⟨q, PUnit.unit, loopsOf (olders l)⟩ ≪≫
        whiskerLeftIso _ (mergedIso q (olders l))

/-- A cell between merged states which is a composite of a class of cells between standard closed
composites. -/
def IsMergedCell
    (S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop)
    (m m' : State.{u} []) (w : m.value D ⟶ m'.value D) : Prop :=
  ∃ (l : List (Fin m.count)) (l' : List (Fin m'.count)) (hl : m.pairs = loopsOf l)
    (hl' : m'.pairs = loopsOf l'),
    IsComposite D S₀ ((mergedIso D h _ l).inv ≫
      eqToHom (congrArg (fun ps => (⟨m.count, PUnit.unit, ps⟩ : State.{u} []).value D) hl.symm) ≫
      w ≫ eqToHom (congrArg (fun ps => (⟨m'.count, PUnit.unit, ps⟩ : State.{u} []).value D) hl') ≫
        (mergedIso D h _ l').hom)

/-- The pairs determine the colours. -/
theorem loopsOf_injective {l l' : List (Fin q)} (e : loopsOf l = loopsOf l') : l = l' :=
  List.map_injective_iff.2 (fun _ _ e => congrArg Prod.fst e) e

/-- A merged state has a list of colours. -/
theorem State.IsMerged.exists_colours {m : State.{u} []} (hm : m.IsMerged) :
    ∃ l : List (Fin m.count), m.pairs = loopsOf l :=
  ⟨m.pairs.map Prod.fst, by
    change _ = List.map _ (List.map _ _)
    rw [List.map_map]
    refine (List.map_id' m.pairs).symm.trans (List.map_congr_left fun p hp => ?_)
    exact Prod.ext rfl (hm p hp).symm⟩

variable {D h} {S₀ : ∀ hs hs' : List ℕ,
  (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop}

/-- Between given colours a merged cell is a composite read through their isomorphisms. -/
theorem isMergedCell_iff {r : ℕ} {l : List (Fin q)} {l' : List (Fin r)}
    {w : (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} []).value D ⟶
      (⟨r, PUnit.unit, loopsOf l'⟩ : State.{u} []).value D} :
    IsMergedCell D h S₀ _ _ w ↔
      IsComposite D S₀ ((mergedIso D h q l).inv ≫ w ≫ (mergedIso D h r l').hom) := by
  constructor
  · rintro ⟨k, k', hk, hk', hw⟩
    obtain rfl := loopsOf_injective hk
    obtain rfl := loopsOf_injective hk'
    simpa using hw
  · exact fun hw => ⟨l, l', rfl, rfl, by simpa using hw⟩

/-- Merged cells compose. -/
theorem IsMergedCell.comp {r s t : State.{u} []} {y : r.value D ⟶ s.value D}
    {z : s.value D ⟶ t.value D} (hy : IsMergedCell D h S₀ r s y)
    (hz : IsMergedCell D h S₀ s t z) : IsMergedCell D h S₀ r t (y ≫ z) := by
  obtain ⟨l, l₁, hl, hl₁, ey⟩ := hy
  obtain ⟨l₂, l', hl₂, hl', ez⟩ := hz
  obtain rfl := loopsOf_injective (hl₁.symm.trans hl₂)
  exact ⟨l, l', hl, hl', by simpa using ey.comp ez⟩

/-- Identities of merged states are merged cells. -/
theorem isMergedCell_id {m : State.{u} []} (hm : m.IsMerged) : IsMergedCell D h S₀ m m (𝟙 _) := by
  obtain ⟨l, hl⟩ := hm.exists_colours
  exact ⟨l, l, hl, hl, by simpa using IsComposite.id (D := D) (S₀ := S₀) _⟩

variable (D)

/-- A pair in front of pairs regrouped, with none of the newest colour. -/
theorem splitStep_older (c : Fin q) {xs zs : List (Fin (q + 1) × Fin (q + 1))} :
    ∀ (n : ℕ), n = 0 → ∀ (σ : pairsRun D xs ≅ pairsRun D (loops q n) ≫ pairsRun D zs)
      (e : xs = loops q n ++ zs)
      (e' : (c.succ, c.succ) :: xs = loops q n ++ (c.succ, c.succ) :: zs),
      σ ≪≫ (pairsRunAppend D _ _).symm = eqToIso (congrArg (pairsRun D) e) →
        (whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) c.succ c.succ) σ ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso (passLoops D c.succ n) _ ≪≫ α_ _ _ _) ≪≫
          (pairsRunAppend D (loops q n) ((c.succ, c.succ) :: zs)).symm =
          eqToIso (congrArg (pairsRun D) e') := by
  rintro n rfl σ e e' ih
  obtain rfl : xs = zs := e
  have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {a : B} (P Z : a ⟶ a) (σ : Z ≅ 𝟙 a ≫ Z),
      σ ≪≫ (λ_ Z).symm.symm = Iso.refl Z →
        (whiskerLeftIso P σ ≪≫ (α_ P (𝟙 a) Z).symm ≪≫
            whiskerRightIso (ρ_ P ≪≫ (λ_ P).symm) Z ≪≫ α_ (𝟙 a) P Z) ≪≫
          (λ_ (P ≫ Z)).symm.symm = Iso.refl _ := by
    intro B _ a P Z σ hσ
    obtain rfl : σ = (λ_ Z).symm := by
      ext
      have h := congrArg Iso.hom hσ
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.symm_inv] at h
      rw [Iso.symm_hom, ← Category.comp_id σ.hom, ← (λ_ Z).hom_inv_id, reassoc_of% h]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom, Iso.symm_inv]
    bicategory
  exact key _ _ σ ih

/-- Without the newest colour nothing passes. -/
theorem splitLoops_older : ∀ (l : List (Fin q))
    (e : loopsOf (l.map Fin.succ) = loops q (newestCount (l.map Fin.succ)) ++
      (loopsOf (olders (l.map Fin.succ))).map fun x => (x.1.succ, x.2.succ)),
    newestCount (l.map Fin.succ) = 0 → olders (l.map Fin.succ) = l →
      splitLoops D (l.map Fin.succ) ≪≫ (pairsRunAppend D _ _).symm =
        eqToIso (congrArg (pairsRun D) e)
  | [], _, _, _ => Iso.self_symm_id _
  | c :: l, e, hn, ho => by
    have hn' : newestCount (l.map Fin.succ) = 0 := hn
    have ho' : olders (l.map Fin.succ) = l := (List.cons.inj ho).2
    have e' : loopsOf (l.map Fin.succ) = loops q (newestCount (l.map Fin.succ)) ++
        (loopsOf (olders (l.map Fin.succ))).map fun x => (x.1.succ, x.2.succ) := by
      simp [hn', ho', Function.comp_def]
    exact splitStep_older D c _ hn' (splitLoops D (l.map Fin.succ)) e' e
      (splitLoops_older l e' hn' ho')

/-- The colours of a list sorted by the newest. -/
theorem counts_sorted : ∀ (g : ℕ) (l : List (Fin q)),
    newestCount (List.replicate g 0 ++ l.map Fin.succ) = g ∧
      olders (List.replicate g 0 ++ l.map Fin.succ) = l
  | 0, [] => ⟨rfl, rfl⟩
  | 0, c :: l => ⟨(counts_sorted 0 l).1, congrArg (c :: ·) (counts_sorted 0 l).2⟩
  | g + 1, l => ⟨congrArg (· + 1) (counts_sorted g l).1, (counts_sorted g l).2⟩

/-- The pairs of a sorted list are only regrouped. -/
theorem splitLoops_sorted : ∀ (g : ℕ) (l : List (Fin q))
    (e : loopsOf (List.replicate g 0 ++ l.map Fin.succ) =
      loops q (newestCount (List.replicate g 0 ++ l.map Fin.succ)) ++
        (loopsOf (olders (List.replicate g 0 ++ l.map Fin.succ))).map
          fun x => (x.1.succ, x.2.succ)),
    splitLoops D (List.replicate g 0 ++ l.map Fin.succ) ≪≫ (pairsRunAppend D _ _).symm =
      eqToIso (congrArg (pairsRun D) e)
  | 0, l, e => splitLoops_older D l e (counts_sorted 0 l).1 (counts_sorted 0 l).2
  | g + 1, l, e => by
    have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {a : B} {A X Y Z W : a ⟶ a}
        (σ : X ≅ Y ≫ Z) (ap : W ≅ Y ≫ Z) (e : X = W) (e' : A ≫ X = A ≫ W),
        σ ≪≫ ap.symm = eqToIso e →
          (whiskerLeftIso A σ ≪≫ (α_ A Y Z).symm) ≪≫
            (whiskerLeftIso A ap ≪≫ (α_ A Y Z).symm).symm = eqToIso e' := by
      intro B _ a A X Y Z W σ ap e e' he
      subst e
      ext
      have h := congrArg Iso.hom he
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom] at h
      simp [← Bicategory.whiskerLeft_comp, h]
    exact key _ _ _ _ (splitLoops_sorted g l (List.cons.inj e).2)

/-- The colours of the pairs of a bouquet. -/
def bouquetColours : (hs : List ℕ) → List (Fin hs.length)
  | [] => []
  | g :: hs => List.replicate g 0 ++ (bouquetColours hs).map Fin.succ

/-- The pairs of a bouquet are loops. -/
theorem bouquetPairs_eq : ∀ hs : List ℕ, bouquetPairs hs = loopsOf (bouquetColours hs)
  | [] => rfl
  | g :: hs => by
    simp [bouquetPairs, bouquetColours, bouquetPairs_eq hs, List.map_map, Function.comp_def]

/-- The counts of a bouquet. -/
theorem handleCounts_bouquet : ∀ hs : List ℕ, handleCounts _ (bouquetColours hs) = hs
  | [] => rfl
  | g :: hs => by
    change newestCount _ :: handleCounts hs.length (olders _) = _
    rw [bouquetColours, (counts_sorted g _).1, (counts_sorted g _).2, handleCounts_bouquet hs]

variable (h)

/-- The pairs of a sorted list of colours. -/
theorem loopsOf_sorted (g : ℕ) (l : List (Fin q)) :
    loops q g ++ (loopsOf l).map (fun x => (x.1.succ, x.2.succ)) =
      loopsOf (List.replicate g 0 ++ l.map Fin.succ) := by
  simp [Function.comp_def]

/-- The counts of a sorted list. -/
theorem handleCounts_sorted (g : ℕ) (l : List (Fin q)) :
    handleCounts (q + 1) (List.replicate g 0 ++ l.map Fin.succ) = g :: handleCounts q l :=
  congrArg₂ List.cons (counts_sorted g l).1 (congrArg (handleCounts q) (counts_sorted g l).2)

/-- **On sorted colours the newest is a component in front of the rest.** -/
theorem mergedIso_sorted (g : ℕ) (l : List (Fin q)) :
    eqToHom (congrArg (fun ps => (⟨q + 1, PUnit.unit, ps⟩ : State.{u} []).value D)
        (loopsOf_sorted g l)) ≫ (mergedIso D h _ (List.replicate g 0 ++ l.map Fin.succ)).hom =
      ((componentState D h g ⟨q, PUnit.unit, loopsOf l⟩).hom ≫
          MappingClass.surface D g ◁ (mergedIso D h q l).hom) ≫
        eqToHom (congrArg (StandardHandle.closed D) (handleCounts_sorted g l).symm) := by
  have key : ∀ {n : ℕ} (hn : g = n) {o : List (Fin q)} (ho : l = o),
      eqToHom (congrArg (fun ps => (⟨q + 1, PUnit.unit, ps⟩ : State.{u} []).value D)
          (show loops q g ++ (loopsOf l).map (fun x => (x.1.succ, x.2.succ)) =
            loops q n ++ (loopsOf o).map fun x => (x.1.succ, x.2.succ) by rw [hn, ho])) ≫
          (componentState D h n ⟨q, PUnit.unit, loopsOf o⟩).hom ≫
            MappingClass.surface D n ◁ (mergedIso D h q o).hom =
        ((componentState D h g ⟨q, PUnit.unit, loopsOf l⟩).hom ≫
            MappingClass.surface D g ◁ (mergedIso D h q l).hom) ≫
          eqToHom (congrArg (StandardHandle.closed D)
            (show g :: handleCounts q l = n :: handleCounts q o by rw [hn, ho])) := by
    rintro n rfl o rfl
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hc := counts_sorted g l
  have e : loopsOf (List.replicate g 0 ++ l.map Fin.succ) =
      loops q (newestCount (List.replicate g 0 ++ l.map Fin.succ)) ++
        (loopsOf (olders (List.replicate g 0 ++ l.map Fin.succ))).map
          fun x => (x.1.succ, x.2.succ) := by
    simp [hc.1, hc.2, Function.comp_def]
  have hs₁ : splitState.{w, v, u₁, u} D (List.replicate g 0 ++ l.map Fin.succ) =
      eqToIso (congrArg (fun ps => (⟨q + 1, PUnit.unit, ps⟩ : State.{u} []).value D) e) := by
    change whiskerLeftIso _ (whiskerRightIso
      (splitLoops D _ ≪≫ (pairsRunAppend D _ _).symm) _) = _
    have key' : ∀ {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B} (X : a ⟶ b) {P Q : b ⟶ c}
        (Y : c ⟶ d) (σ : P ≅ Q) (e : P = Q), σ = eqToIso e →
        whiskerLeftIso X (whiskerRightIso σ Y) =
          eqToIso (congrArg (fun P => X ≫ P ≫ Y) e) := by
      rintro B _ a b c d X P Q Y σ rfl rfl
      ext
      simp
    exact key' _ _ _ _ (splitLoops_sorted D g l e)
  refine Eq.trans ?_ (key hc.1.symm hc.2.symm)
  have glue : ∀ {X Y Z V : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit} (a : X = Y)
      (b : Y = Z) (c : X = Z) (s : Y ≅ Z) (r : Z ≅ V), s = eqToIso b →
      eqToHom a ≫ (s ≪≫ r).hom = eqToHom c ≫ r.hom := by
    rintro X Y Z V rfl rfl _ s r rfl
    simp
  exact glue _ _ _ _ _ hs₁

/-- **On a bouquet the value of the merged state is that of the bouquet.** -/
theorem mergedIso_bouquet : ∀ hs : List ℕ,
    eqToHom (congrArg (fun ps => (⟨hs.length, PUnit.unit, ps⟩ : State.{u} []).value D)
        (bouquetPairs_eq hs)) ≫ (mergedIso D h _ (bouquetColours hs)).hom =
      (bouquetIso D h hs).hom ≫
        eqToHom (congrArg (StandardHandle.closed D) (handleCounts_bouquet hs).symm)
  | [] => (Category.id_comp _).trans (Category.comp_id _).symm
  | g :: hs => by
    have key : ∀ {q : ℕ} {ps ps' : List (Fin q × Fin q)} {cs cs' : List ℕ} (hp : ps = ps')
        (hc : cs = cs') (B : (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
          StandardHandle.closed D cs)
        (M : (⟨q, PUnit.unit, ps'⟩ : State.{u} []).value D ⟶ StandardHandle.closed D cs'),
        eqToHom (congrArg (fun ps => (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D) hp) ≫ M =
          B ≫ eqToHom (congrArg (StandardHandle.closed D) hc) →
        eqToHom (congrArg (fun ps => (⟨q + 1, PUnit.unit, ps⟩ : State.{u} []).value D)
            (congrArg (fun ps => loops q g ++ ps.map fun x => (x.1.succ, x.2.succ)) hp)) ≫
            (componentState D h g ⟨q, PUnit.unit, ps'⟩).hom ≫ MappingClass.surface D g ◁ M =
          ((componentState D h g ⟨q, PUnit.unit, ps⟩).hom ≫ MappingClass.surface D g ◁ B) ≫
            eqToHom (congrArg (StandardHandle.closed D) (congrArg (g :: ·) hc)) := by
      rintro q ps ps' cs cs' rfl rfl B M hM
      obtain rfl : M = B :=
        ((Category.id_comp M).symm.trans hM).trans (Category.comp_id B)
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    have glue : ∀ {X Y Z V V' V'' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        (a : X = Y) (b : Y = Z) (c : V = V') (d : V' = V'') (M : Z ⟶ V'') (R : Y ⟶ V')
        (B : X ⟶ V), eqToHom b ≫ M = R ≫ eqToHom d → eqToHom a ≫ R = B ≫ eqToHom c →
        eqToHom (a.trans b) ≫ M = B ≫ eqToHom (c.trans d) := by
      rintro X Y Z V V' V'' rfl rfl rfl rfl M R B hM hR
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hM hR ⊢
      exact hM.trans hR
    exact glue _ _ _ _ _ _ _ (mergedIso_sorted D h g (bouquetColours hs))
      (key (bouquetPairs_eq hs) (handleCounts_bouquet hs).symm (bouquetIso D h hs).hom
        (mergedIso D h _ _).hom (mergedIso_bouquet hs))

variable {D h}

/-- A merged cell between bouquets is a composite of the class. -/
theorem IsMergedCell.composite_bouquet {hs hs' : List ℕ}
    {z : (bouquet.{u} hs).value D ⟶ (bouquet hs').value D}
    (hz : IsMergedCell D h S₀ _ _ z) :
    IsComposite D S₀ ((bouquetIso D h hs).inv ≫ z ≫ (bouquetIso D h hs').hom) := by
  obtain ⟨l, l', hl, hl', hw⟩ := hz
  obtain rfl := loopsOf_injective (hl.symm.trans (bouquetPairs_eq hs))
  obtain rfl := loopsOf_injective (hl'.symm.trans (bouquetPairs_eq hs'))
  have key : ∀ {a a' b b' : List ℕ} (ea : a = b) (eb : a' = b')
      {x : StandardHandle.closed D a ⟶ StandardHandle.closed D a'}
      {y : StandardHandle.closed D b ⟶ StandardHandle.closed D b'},
      IsComposite D S₀ x → y = eqToHom (congrArg _ ea.symm) ≫ x ≫ eqToHom (congrArg _ eb) →
        IsComposite D S₀ y := by
    rintro a a' b b' rfl rfl x y hx rfl
    simpa using hx
  refine key (handleCounts_bouquet hs) (handleCounts_bouquet hs') hw ?_
  have fin : ∀ {X X' Y Y' A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B') (M : X' ≅ A) (P : Y' ≅ B)
      (β : X ≅ A') (γ : Y ≅ B') (z : X ⟶ Y),
      eqToHom hX ≫ M.hom = β.hom ≫ eqToHom hA.symm → eqToHom hY ≫ P.hom = γ.hom ≫ eqToHom hB.symm →
        β.inv ≫ z ≫ γ.hom =
          eqToHom hA.symm ≫ (M.inv ≫ eqToHom hX.symm ≫ z ≫ eqToHom hY ≫ P.hom) ≫ eqToHom hB := by
    intro X X' Y Y' A A' B B' hX hY hA hB M P β γ z e e'
    subst hX hY hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e' ⊢
    rw [Iso.ext e, Iso.ext e']
  exact fin _ _ (congrArg _ (handleCounts_bouquet hs))
    (congrArg _ (handleCounts_bouquet hs')) _ _ _ _ z
    (mergedIso_bouquet D h hs) (mergedIso_bouquet D h hs')

end BordismPresentation.Push
