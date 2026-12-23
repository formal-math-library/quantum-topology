/-
Maps on the steps over a chain from maps on the chains that miss a place.
-/
import Canon.Lemmas.InfinityCat.KanExtension.Missing
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StairTransport

/-!
# Extension down the stairs

A map that is given on the chains over the faces of a chain in the base extends to all steps over
the chain: from the stairs of level last it extends one place down at a time, coreflection of a
stair to a lower place making each inclusion inner anodyne, until the stairs at their levels are
reached.

## Main results

* `FieldTheoryResults.DefectTriple.exists_stairMap`, `FieldTheoryResults.DefectTriple.exists_stepMap`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D J B : Type u} [Category.{0} D] [Category.{0} J] [Category.{0} B] {V : SSet.{u}}
  {q : V ⟶ nerve D} {P : J ⥤ B} {τ : J ⥤ D} {ι : Type w} {A : ι → J → Prop} {n : ℕ}
  {σ : ComposableArrows B n}

namespace Stair

/-- The stairs reached after the places from `m` on. -/
def InStage (m : ℕ) (s : Stair P σ) : Prop :=
  m ≤ (s.step.level : ℕ) ∧ ((s.place : ℕ) < m ∨ s.place = s.step.level)

/-- The stairs of stage `m` and those of place `m` above them. -/
def InStep (m : ℕ) (s : Stair P σ) : Prop :=
  m ≤ (s.step.level : ℕ) ∧ ((s.place : ℕ) ≤ m ∨ s.place = s.step.level)

/-- The classes on which stage `m` is given. -/
def givenClass (A : ι → J → Prop) (m : ℕ) : Option (Fin (n + 1)) ⊕ ι → Stair P σ → Prop
  | .inl none => fun s => (s.place : ℕ) < m
  | .inl (some j) => fun s => if (j : ℕ) < m then s.place ≠ j else s.step.level ≠ j
  | .inr a => fun s => A a s.step.obj

/-- The classes on which the step to stage `m` is given. -/
def stepClass (A : ι → J → Prop) (m : ℕ) : Option (Fin (n + 1)) ⊕ ι → Stair P σ → Prop
  | .inl none => fun s => (s.place : ℕ) ≤ m
  | .inl (some j) => fun s =>
      if (j : ℕ) < m then s.place ≠ j else m < (j : ℕ) ∧ s.step.level ≠ j
  | .inr a => fun s => A a s.step.obj

/-- Coreflection of a stair to a lower place. -/
theorem exists_coreflection {m : ℕ} (s : Stair P σ) (h : ¬ (s.place : ℕ) ≤ m) :
    ∃ (t : Stair P σ) (f : t ⟶ s), IsCoreflection (fun r : Stair P σ => (r.place : ℕ) ≤ m) f ∧
      t.step = s.step ∧ (t.place : ℕ) = m := by
  have hs : (s.place : ℕ) ≤ (s.step.level : ℕ) := s.property
  let i : Fin (n + 1) := ⟨m, by omega⟩
  let t : Stair P σ :=
    ⟨(s.step, i), show i ≤ s.step.level from Fin.le_def.2 (by change m ≤ _; omega)⟩
  have hi : i ≤ s.place := Fin.le_def.2 (by change m ≤ _; omega)
  refine ⟨t, ObjectProperty.homMk (𝟙 s.step, homOfLE hi), ⟨le_refl m, fun z hz g => ?_⟩, rfl, rfl⟩
  refine ⟨ObjectProperty.homMk (g.hom.1, homOfLE (Fin.le_def.2 hz : z.place ≤ i)),
    ObjectProperty.hom_ext _ (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _)),
    fun k hk => ?_⟩
  refine ObjectProperty.hom_ext _ (Prod.ext ?_ (Subsingleton.elim _ _))
  exact (Category.comp_id _).symm.trans (congrArg (fun φ => φ.hom.1) hk)

theorem place_eq_of_iso {s t : Stair P σ} (e : s ≅ t) : s.place = t.place :=
  le_antisymm (leOfHom e.hom.hom.2) (leOfHom e.inv.hom.2)

theorem level_eq_of_iso {s t : Stair P σ} (e : s ≅ t) : s.step.level = t.step.level :=
  le_antisymm (Step.level_le e.hom.hom.1) (Step.level_le e.inv.hom.1)

end Stair

open Stair

/-- A class of a fillable datum is stable under isomorphisms of stairs. -/
theorem IsFillable.mem_of_iso {R fA F Q} (hd : IsFillable q P τ A R fA F Q) (a : ι)
    {s t : Stair P σ}
    (e : s ≅ t) (h : A a s.step.obj) : A a t.step.obj := by
  let φ : t.step.obj ≅ s.step.obj := (toStep P σ ⋙ Step.toJ P σ).mapIso e.symm
  exact hd.mem_of_cartesian a φ.hom (P.map φ.hom) h

variable [P.IsFibered]

/-- **The stairs.**  A map on `T` extends to the stairs of every stage. -/
theorem exists_stairMap (hq : IsCoCartesianFibration q) {m : ℕ} {σ : ComposableArrows B (m + 1)}
    {R fA F Q} (hd : IsFillable q P τ A R fA F Q) {T : (nerve J).Subcomplex}
    (G : (T : SSet.{u}) ⟶ V) (hGq : G ≫ q = T.ι ≫ nerveMap τ) (hAT : chainsInSome A ≤ T)
    (hGA : Subcomplex.homOfLE hAT ≫ G = fA)
    (hGF : ∀ S d (x : (nerve (P.Fiber S)).obj d)
      (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ T.obj d),
      G.app d ⟨_, hx⟩ = (F S).app d x)
    (hT : ContainsMissing (P := P) T σ) (k : ℕ) (hk : k ≤ m + 1) :
    ∃ H : (chainsIn (InStage (P := P) (σ := σ) k) : SSet.{u}) ⟶ V,
      H ≫ q = (chainsIn _).ι ≫ nerveMap (Stair.pullback P σ ⋙ τ) ∧
      ∀ d (x : (nerve (Stair P σ)).obj d) (hx : x ∈ (chainsIn _).obj d)
        (hx' : (nerveMap (Stair.pullback P σ)).app d x ∈ T.obj d) (c : Option (Fin (m + 2)) ⊕ ι),
        (∀ i, givenClass A k c ((x : ComposableArrows _ d.unop.len).obj i)) →
        H.app d ⟨x, hx⟩ = G.app d ⟨_, hx'⟩ := by
  induction hl : m + 1 - k generalizing k with
  | zero =>
    obtain rfl : k = m + 1 := by omega
    obtain ⟨H, hHq, hH⟩ := exists_endMap hq σ hd G hGq hAT hGA hGF hT
    have hle : chainsIn (InStage (m + 1)) ≤
        chainsIn (fun s : Stair P σ => s.step.level = Fin.last _) := fun d x ⟨_, hx⟩ =>
      ⟨(), fun i => Fin.ext (le_antisymm (Fin.le_last _) (hx i).1)⟩
    refine ⟨Subcomplex.homOfLE hle ≫ H, ?_, fun d x hx hx' c hc => hH d x _ hx' ?_⟩
    · rw [Category.assoc, hHq]; rfl
    match c with
    | .inl none => exact Or.inl ⟨Fin.last _, fun i => Fin.ne_of_lt (hc i)⟩
    | .inl (some j) =>
      by_cases hj : (j : ℕ) < m + 1
      · exact Or.inl ⟨j, fun i => by simpa [givenClass, hj] using hc i⟩
      · have hj' : j = Fin.last _ := Fin.ext (le_antisymm (Fin.le_last _) (not_lt.1 hj))
        have h0 := hc 0
        change (if (j : ℕ) < m + 1 then _ else _) at h0
        rw [if_neg hj, hj'] at h0
        exact absurd (Fin.ext (le_antisymm (Fin.le_last _) (hx.choose_spec 0).1)) h0
    | .inr a => exact Or.inr ⟨a, hc⟩
  | succ l ih =>
    have : InnerFibration q := hq.1
    obtain ⟨H, hHq, hH⟩ := ih (k + 1) (by omega) (by omega)
    -- the map on the given classes
    let cls : Option (Option (Fin (m + 2)) ⊕ ι) → Stair P σ → Prop := fun o s =>
      InStep k s ∧ o.elim (k < (s.step.level : ℕ)) fun c => stepClass A k c s
    let R₁ : (nerve (Stair P σ)).Subcomplex := chainsIn (cls none)
    let R₂ := chainsInSome fun c => cls (some c)
    have h₁ : R₁ ≤ chainsIn (InStage (k + 1)) := fun d x ⟨_, hx⟩ => ⟨(), fun i => by
      obtain ⟨⟨-, h⟩, h'⟩ := hx i
      exact ⟨h', h.imp (fun h => Nat.lt_succ_of_le h) id⟩⟩
    have h₂ : ∀ d x, x ∈ R₂.obj d → (nerveMap (Stair.pullback P σ)).app d x ∈ T.obj d := by
      rintro d x ⟨c, hx⟩
      have hθ := congrArg ((x : ComposableArrows _ d.unop.len) ⋙ ·) (Stair.pullback_comp P σ)
      rcases c with (_ | j) | a
      · exact hT d _ ((x : ComposableArrows _ d.unop.len) ⋙ Stair.toPlace P σ) hθ
          (Fin.last _) fun i =>
            Fin.ne_of_lt (Fin.lt_def.2 (lt_of_le_of_lt (hx i).2 (by omega : k < m + 1)))
      · refine hT d _ ((x : ComposableArrows _ d.unop.len) ⋙ Stair.toPlace P σ) hθ j
          fun i => ?_
        obtain ⟨⟨-, h⟩, hc⟩ := hx i
        change (if (j : ℕ) < k then _ else _) at hc
        split at hc
        · exact hc
        · rcases h with h | h
          · exact Fin.ne_of_lt (Fin.lt_def.2 (lt_of_le_of_lt h hc.1))
          · exact fun e => hc.2 (h.symm.trans e)
      · exact hAT d ⟨a, fun i => mem_class_pullback q τ hd _ (hx i).2⟩
    let f₁ : (R₁ : SSet.{u}) ⟶ V := Subcomplex.homOfLE h₁ ≫ H
    let f₂ : (R₂ : SSet.{u}) ⟶ V :=
      Subcomplex.lift (R₂.ι ≫ nerveMap (Stair.pullback P σ))
        (by rintro d _ ⟨x, rfl⟩; exact h₂ d x.1 x.2) ≫ G
    obtain ⟨f, hf₁, hf₂, hfq⟩ := exists_glue_pair R₁ R₂ f₁ f₂ q
      (nerveMap (Stair.pullback P σ ⋙ τ))
      (by simp only [f₁]; rw [Category.assoc, hHq]; rfl)
      (by simp only [f₂]; rw [Category.assoc, hGq]; rfl)
      (fun d x hx₁ hx₂ => by
        obtain ⟨c, hc⟩ := hx₂
        refine Eq.symm ?_
        change H.app d ⟨x, _⟩ = G.app d ⟨_, h₂ d x ⟨c, hc⟩⟩
        rcases c with (_ | j) | a
        · exact hH d x _ _ (.inl none) fun i => Nat.lt_succ_of_le (hc i).2
        · refine hH d x _ _ (.inl (some j)) fun i => ?_
          have h := (hc i).2
          change (if (j : ℕ) < k then _ else _) at h
          change if (j : ℕ) < k + 1 then _ else _
          split at h
          · rwa [if_pos (by omega)]
          · rw [if_neg (by omega)]
            exact h.2
        · exact hH d x _ _ (.inr a) fun i => (hc i).2)
    have hle : chainsInSome cls ≤ R₁ ⊔ R₂ := by
      rintro d x ⟨_ | c, hx⟩
      exacts [Or.inl ⟨(), hx⟩, Or.inr ⟨c, hx⟩]
    -- coreflect to place `k`
    obtain ⟨hcM, E, hEf, hEq⟩ := exists_extension_of_coreflections
      (fun s : Stair P σ => (s.place : ℕ) ≤ k) (InStep k) cls
      (fun g h => (Fin.le_def.1 (Stair.place_le g)).trans h)
      (fun e he => by
        obtain ⟨t, g, hg, hstep, hplace⟩ := Stair.exists_coreflection e he
        refine ⟨t, g, hg, fun h => ⟨hstep ▸ h.1, Or.inl hplace.le⟩, fun c ⟨hM, hc⟩ =>
          ⟨⟨hstep ▸ hM.1, Or.inl hplace.le⟩, ?_⟩⟩
        rcases c with _ | ((_ | j) | a)
        · exact hstep ▸ hc
        · exact hplace.le
        · change (if (j : ℕ) < k then t.place ≠ j else _)
          change (if (j : ℕ) < k then e.place ≠ j else _) at hc
          split
          · exact fun e' => by rw [e'] at hplace; omega
          · rw [if_neg (by assumption)] at hc
            exact hstep ▸ hc
        · change A a t.step.obj
          rw [hstep]
          exact hc)
      (fun e h => by
        simp only [InStep] at h ⊢
        rwa [← place_eq_of_iso e, ← level_eq_of_iso e])
      (fun c {s t} e ⟨hM, hc⟩ => by
        refine ⟨by simp only [InStep] at hM ⊢; rwa [← place_eq_of_iso e, ← level_eq_of_iso e], ?_⟩
        rcases c with _ | ((_ | j) | a)
        · change k < (t.step.level : ℕ); rwa [← level_eq_of_iso e]
        · change (t.place : ℕ) ≤ k; rwa [← place_eq_of_iso e]
        · change if (j : ℕ) < k then t.place ≠ j else k < (j : ℕ) ∧ t.step.level ≠ j
          rwa [← place_eq_of_iso e, ← level_eq_of_iso e]
        · exact hd.mem_of_iso a e hc)
      (fun _ _ h => h.1) ⟨some (.inl none), fun e hM hZ => ⟨hM, hZ⟩⟩
      ⟨none, fun e hM hZ => ⟨hM, by
        have h := hM.2.resolve_left hZ
        change k < (e.step.level : ℕ)
        rw [← h]; omega⟩⟩
      (Subcomplex.homOfLE hle ≫ f) (nerveMap (Stair.pullback P σ ⋙ τ))
      (by rw [Category.assoc, hfq]; rfl)
    have hWM : chainsIn (InStage k) ≤ chainsIn (InStep (P := P) (σ := σ) k) := fun d x ⟨_, hx⟩ =>
      ⟨(), fun i => ⟨(hx i).1, (hx i).2.imp le_of_lt id⟩⟩
    refine ⟨Subcomplex.homOfLE hWM ≫ E, by rw [Category.assoc, hEq]; rfl,
      fun d x hx hx' c hc => ?_⟩
    have hM : ∀ i, InStep k ((x : ComposableArrows _ d.unop.len).obj i) :=
      fun i => (hWM d hx).choose_spec i
    have hval : ∀ (o : Option (Option (Fin (m + 2)) ⊕ ι))
        (ho : ∀ i, cls o ((x : ComposableArrows _ d.unop.len).obj i)),
        (Subcomplex.homOfLE hWM ≫ E).app d ⟨x, hx⟩ = f.app d ⟨x, hle d ⟨o, ho⟩⟩ := fun o ho =>
      congrArg (fun φ => φ.app d ⟨x, o, ho⟩) hEf
    have hsome : ∀ c', (∀ i, stepClass A k c' ((x : ComposableArrows _ d.unop.len).obj i)) →
        (Subcomplex.homOfLE hWM ≫ E).app d ⟨x, hx⟩ = G.app d ⟨_, hx'⟩ := fun c' h' =>
      (hval (some c') fun i => ⟨hM i, h' i⟩).trans
        (congrArg (fun φ => φ.app d ⟨x, c', fun i => ⟨hM i, h' i⟩⟩) hf₂)
    match c with
    | .inl none => exact hsome (.inl none) fun i => le_of_lt (hc i)
    | .inr a => exact hsome (.inr a) hc
    | .inl (some j) =>
      by_cases hjk : (j : ℕ) = k
      · have hc' : ∀ i, ((x : ComposableArrows _ d.unop.len).obj i).step.level ≠ j := fun i => by
          simpa [givenClass, hjk] using hc i
        have ho : ∀ i, cls none ((x : ComposableArrows _ d.unop.len).obj i) := fun i =>
          ⟨hM i, lt_of_le_of_ne (hM i).1 fun e => hc' i (Fin.ext (e.symm.trans hjk.symm))⟩
        refine (hval none ho).trans ((congrArg (fun φ => φ.app d ⟨x, (), ho⟩) hf₁).trans ?_)
        refine hH d x _ hx' (.inl (some j)) fun i => ?_
        change if (j : ℕ) < k + 1 then _ else _
        rw [if_pos (by omega)]
        rcases (hx.choose_spec i).2 with h | h
        · exact fun e => by rw [e] at h; omega
        · exact fun e => hc' i (h.symm.trans e)
      · refine hsome (.inl (some j)) fun i => ?_
        have h := hc i
        change (if (j : ℕ) < k then _ else _) at h
        change if (j : ℕ) < k then _ else _
        split at h
        · rwa [if_pos (by assumption)]
        · rw [if_neg (by assumption)]
          exact ⟨by omega, h⟩

/-- **The steps over a chain.**  A map on `T` extends to the steps over the chain, agreeing with it
on the chains that miss a place or lie in `A`. -/
theorem exists_stepMap (hq : IsCoCartesianFibration q) {m : ℕ} (σ : ComposableArrows B (m + 1))
    {R fA F Q} (hd : IsFillable q P τ A R fA F Q) {T : (nerve J).Subcomplex}
    (G : (T : SSet.{u}) ⟶ V) (hGq : G ≫ q = T.ι ≫ nerveMap τ) (hAT : chainsInSome A ≤ T)
    (hGA : Subcomplex.homOfLE hAT ≫ G = fA)
    (hGF : ∀ S d (x : (nerve (P.Fiber S)).obj d)
      (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ T.obj d),
      G.app d ⟨_, hx⟩ = (F S).app d x)
    (hT : ContainsMissing (P := P) T σ) :
    ∃ H : nerve (Step P σ) ⟶ V, H ≫ q = nerveMap (Step.toJ P σ ⋙ τ) ∧
      ∀ d (x : (nerve (Step P σ)).obj d) (hx' : (nerveMap (Step.toJ P σ)).app d x ∈ T.obj d),
        ((∃ j, ∀ i, ((x : ComposableArrows _ d.unop.len).obj i).level ≠ j) ∨
          ∃ a, ∀ i, A a ((x : ComposableArrows _ d.unop.len).obj i).obj) →
        H.app d x = G.app d ⟨_, hx'⟩ := by
  obtain ⟨H, hHq, hH⟩ := exists_stairMap hq hd G hGq hAT hGA hGF hT 0 (by omega)
  let δ : nerve (Step P σ) ⟶ (chainsIn (InStage (P := P) (σ := σ) 0) : SSet.{u}) :=
    Subcomplex.lift (nerveMap (Stair.diagonal P σ))
      (by rintro d _ ⟨x, rfl⟩; exact ⟨(), fun _ => ⟨Nat.zero_le _, Or.inr rfl⟩⟩)
  refine ⟨δ ≫ H, ?_, fun d x hx' h => ?_⟩
  · rw [Category.assoc, hHq, ← Stair.diagonal_comp_pullback P σ]
    rfl
  · have e : (nerveMap (Stair.pullback P σ)).app d ((nerveMap (Stair.diagonal P σ)).app d x) =
        (nerveMap (Step.toJ P σ)).app d x :=
      congrArg ((x : ComposableArrows _ d.unop.len) ⋙ ·) (Stair.diagonal_comp_pullback P σ)
    refine Eq.trans ?_ (congrArg (G.app d) (Subtype.ext e :
      (⟨_, (e.symm ▸ hx' :)⟩ : (T : SSet.{u}).obj d) = ⟨_, hx'⟩))
    rcases h with ⟨j, hj⟩ | ⟨a, ha⟩
    · exact hH d _ _ _ (.inl (some j)) fun i => by
        simp only [givenClass, Nat.not_lt_zero, ↓reduceIte]
        exact hj i
    · exact hH d _ _ _ (.inr a) ha

end FieldTheoryResults.DefectTriple

end
