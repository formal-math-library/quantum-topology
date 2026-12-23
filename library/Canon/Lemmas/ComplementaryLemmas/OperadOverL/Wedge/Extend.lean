import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Cell

/-!
# Functions of several points of the wedge of the powers of a spectrum

A function of `k` points `(c; x₁, …, xₙ) + w` that is compatible with the structure maps extends to
all points of the wedge `⋁ C(n) ⋉ X^(n) / Σₙ`.

## Main statements

* `ComplementaryLemmas.Wedge.exists_extension`: the extension.
-/

universe u

open CategoryTheory CoordinateFree
open ComplementaryLemmas.LevelPoint (IsShift)
open ComplementaryLemmas.Sphere
open ComplementaryLemmas.FunctionSpectrum (mem_piLevel mem_piLevel_orthogonal)
open CoordinateFree.IndexingSet (piLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : OperadOverL.{u, u} U}
  {X : Spectrum.{u, u} (allLevels U)} {k : ℕ}

/-- The sum of the levels but one. -/
abbrev rest (V : Fin k → allLevels U) (j : Fin k) :
    allLevels (PiLp 2 fun _ : Fin k => U) :=
  piLevel (Function.update V j zeroLevel)

theorem orthogonal_rest (V : Fin k → allLevels U) (j : Fin k) (a : U) :
    summand j a ∈ (rest V j).1ᗮ := by
  refine mem_piLevel_orthogonal.2 fun i => ?_
  obtain rfl | h := eq_or_ne i j
  · rw [Function.update_self]
    exact orthogonal_zeroLevel _
  · rw [summand_of_ne h]
    exact zero_mem _

theorem addLevel_rest (V : Fin k → allLevels U) (j : Fin k) (W : allLevels U) :
    addLevel (rest V j) (summand j) W = piLevel (Function.update V j W) := by
  refine Subtype.ext (le_antisymm (sup_le ?_ ?_) fun y hy => ?_)
  · refine FunctionSpectrum.piLevel_mono fun i => ?_
    obtain rfl | h := eq_or_ne i j
    · rw [Function.update_self]
      exact bot_le
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  · rintro _ ⟨a, ha, rfl⟩
    refine mem_piLevel.2 fun i => ?_
    obtain rfl | h := eq_or_ne i j
    · rw [Function.update_self]
      exact (summand_same i a).symm ▸ ha
    · exact (summand_of_ne h a).symm ▸ zero_mem _
  · have h : y = toLp 2 (Function.update y j 0) + summand j (y j) := PiLp.ext fun i => by
      obtain rfl | h := eq_or_ne i j
      · simp [summand_same]
      · simp [summand_of_ne h, h]
    rw [h]
    refine add_mem (Submodule.mem_sup_left (mem_piLevel.2 fun i => ?_))
      (Submodule.mem_sup_right ⟨y j, ?_, rfl⟩)
    · obtain rfl | h := eq_or_ne i j
      · simp
      · simpa [h] using mem_piLevel.1 hy i
    · simpa using mem_piLevel.1 hy j

theorem addLevel_zero {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : allLevels E)
    (i : U →ₗᵢ[ℝ] E) : addLevel L i zeroLevel = L :=
  Subtype.ext ((congrArg (L.1 ⊔ ·) (Submodule.map_bot i.toLinearMap)).trans (sup_bot_eq _))

/-- A family of points `(c; x₁, …, xₙ) + w` of one level. -/
def IsChart {P : Type*} [TopologicalSpace P] (W : allLevels U) (γ : P → Cell C X) : Prop :=
  ∃ χ : Chart C X, χ.level = W ∧ ∃ f : C(P, OnePoint χ.Bundle), ∀ p, γ p = χ.cell (f p)

variable {Z : Spectrum.{u, u} (allLevels (PiLp 2 fun _ : Fin k => U))}

/-- The function `F` of points `γᵢ = (c; x₁, …, xₙ) + w`, for `i ∉ s`, and of points `rᵢ` of the
wedge, for `i ∈ s`, is based in each variable, compatible with the structure maps and continuous. -/
structure IsPartial (s : Finset (Fin k))
    (F : (Fin k → Cell C X) → (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Z.obj) : Prop where
  base : ∀ γ r i, (i ∈ s → (r i).2 = (wedge C X).obj.base _) → (i ∉ s → (γ i).IsBase) →
    (F γ r).2 = Z.obj.base _
  shift : ∀ γ γ' r r' e, (∀ i ∈ s, IsShift (r i) (e i) (r' i)) →
    (∀ i ∉ s, (γ i).Shift (e i) (γ' i)) → IsShift (F γ r) (toLp 2 e) (F γ' r')
  cont : ∀ (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (V : Fin k → allLevels U) (γ : P → Fin k → Cell C X)
    (r : P → Fin k → LevelPoint (wedge C X).obj), (∀ i ∈ s, IsCont (V i) fun p => r p i) →
      (∀ i ∉ s, IsChart (V i) fun p => γ p i) → IsCont (piLevel V) fun p => F (γ p) (r p)

theorem IsChart.comp {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {W : allLevels U}
    {γ : P → Cell C X} (h : IsChart W γ) (f : C(Q, P)) : IsChart W fun q => γ (f q) := by
  obtain ⟨χ, hχ, g, hg⟩ := h
  exact ⟨χ, hχ, g.comp f, fun q => hg (f q)⟩

theorem IsCont.comp {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Prespectrum.{u, u} (allLevels E)}
    {W : allLevels E} {z : P → LevelPoint Y} (h : IsCont W z) (f : C(Q, P)) :
    IsCont W fun q => z (f q) := by
  obtain ⟨ζ, hζ⟩ := h
  exact ⟨ζ.comp f, fun q => hζ (f q)⟩

theorem isChart_const {P : Type*} [TopologicalSpace P] (g : Cell C X) :
    IsChart (P := P) g.level fun _ => g :=
  ⟨Chart.const g, rfl, .const _ (Chart.constPoint g), fun _ => rfl⟩

theorem isCont_const {P : Type*} [TopologicalSpace P] {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Y : Prespectrum.{u, u} (allLevels E)} (x : LevelPoint Y) :
    IsCont (P := P) x.1 fun _ => x :=
  ⟨.const _ x.2, fun _ => rfl⟩

namespace IsPartial

variable {s : Finset (Fin k)}
  {F : (Fin k → Cell C X) → (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Z.obj}
  (hF : IsPartial s F) {j : Fin k} (hj : j ∉ s)

include hF hj

/-- A change of one variable. -/
theorem shift_update {γ γ' : Fin k → Cell C X} {r r' : Fin k → LevelPoint (wedge C X).obj}
    {e : Fin k → U} (hr : ∀ i ∈ s, IsShift (r i) (e i) (r' i))
    (hγ : ∀ i ∉ s, i ≠ j → (γ i).Shift (e i) (γ' i)) {a : U} {g g' : Cell C X} (h : g.Shift a g') :
    IsShift (F (Function.update γ j g) r) (toLp 2 (Function.update e j a))
      (F (Function.update γ' j g') r') := by
  refine hF.shift _ _ _ _ _ (fun i hi => ?_) fun i hi => ?_
  · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    exact hr i hi
  · obtain rfl | hij := eq_or_ne i j
    · simpa using h
    · simpa [hij] using hγ i hi hij

/-- As a function of one variable `F` is a map out of the wedge. -/
theorem exists_map {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (V : Fin k → allLevels U) (γ : P → Fin k → Cell C X)
    (r : P → Fin k → LevelPoint (wedge C X).obj) (hr : ∀ i ∈ s, IsCont (V i) fun p => r p i)
    (hγ : ∀ i ∉ s, i ≠ j → IsChart (V i) fun p => γ p i) :
    ∃ f : wedge C X ⟶ slice (orthogonal_rest V j) (families Z P), ∀ p g,
      F (Function.update (γ p) j g) (r p) = ⟨addLevel (rest V j) (summand j) g.level,
        (sliceMap _ (evalAt Z p)).hom.map _ (f.hom.map g.level g.point)⟩ := by
  refine exists_hom (orthogonal_rest V j) Z (fun p g => F (Function.update (γ p) j g) (r p))
    (fun p g hg => hF.base _ _ j (fun h => absurd h hj) fun _ => by rwa [Function.update_self])
    (fun p g e g' h => ?_) fun χ => ?_
  · have := hF.shift_update hj (γ := γ p) (γ' := γ p) (r := r p) (r' := r p) (e := 0)
      (fun i _ => IsShift.refl _) (fun i _ _ => Cell.Shift.refl _) h
    exact this
  · rw [addLevel_rest]
    refine hF.cont (P × OnePoint χ.Bundle) _ (fun q => Function.update (γ q.1) j (χ.cell q.2))
      (fun q => r q.1) (fun i hi => ?_) fun i hi => ?_
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      exact (hr i hi).comp .fst
    · obtain rfl | hij := eq_or_ne i j
      · simp only [Function.update_self]
        exact ⟨χ, rfl, .snd, fun _ => rfl⟩
      · simp only [Function.update_of_ne hij]
        exact (hγ i hi hij).comp .fst

/-- The function extends to all points of the wedge in one more variable. -/
theorem exists_insert :
    ∃ F' : (Fin k → Cell C X) → (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Z.obj,
      IsPartial (insert j s) F' ∧ ∀ γ r, r j = ⟨(γ j).level, (γ j).point⟩ → F' γ r = F γ r := by
  have hone γ r : ∃ (L : allLevels (PiLp 2 fun _ : Fin k => U)) (hL : ∀ a, summand j a ∈ L.1ᗮ)
      (f : wedge C X ⟶ slice hL Z), ∀ g, F (Function.update γ j g) r =
        ⟨addLevel L (summand j) g.level, f.hom.map g.level g.point⟩ := by
    obtain ⟨f, hf⟩ := hF.exists_map hj (P := PUnit)
      (fun i => if i ∈ s then (r i).1 else (γ i).level) (fun _ => γ) (fun _ => r)
      (fun i hi => by simpa only [if_pos hi] using isCont_const (r i))
      fun i hi _ => by simpa only [if_neg hi] using isChart_const (γ i)
    exact ⟨_, _, f ≫ sliceMap _ (evalAt Z PUnit.unit), hf PUnit.unit⟩
  have hex γ r : ∃ z : LevelPoint Z.obj, ∀ (L : allLevels (PiLp 2 fun _ : Fin k => U))
      (hL : ∀ a, summand j a ∈ L.1ᗮ) (f : wedge C X ⟶ slice hL Z),
      (∀ g, F (Function.update γ j g) r =
        ⟨addLevel L (summand j) g.level, f.hom.map g.level g.point⟩) →
      z = ⟨addLevel L (summand j) (r j).1, f.hom.map (r j).1 (r j).2⟩ := by
    obtain ⟨L, hL, f, hf⟩ := hone γ r
    refine ⟨⟨addLevel L (summand j) (r j).1, f.hom.map (r j).1 (r j).2⟩, fun L' hL' f' hf' => ?_⟩
    obtain rfl : L = L' := (addLevel_zero L (summand j)).symm.trans
      ((congrArg Sigma.fst ((hf (Cell.zero C X zeroLevel)).symm.trans (hf' _))).trans
        (addLevel_zero L' (summand j)))
    obtain rfl : f = f' := hom_ext_cell fun g =>
      sigma_mk_injective (β := Z.obj.space) ((hf g).symm.trans (hf' g))
    rfl
  choose F' hF' using hex
  refine ⟨F', { base := ?_, shift := ?_, cont := ?_ }, fun γ r h => ?_⟩
  · intro γ r i hr hγ
    obtain ⟨L, hL, f, hf⟩ := hone γ r
    rw [hF' γ r L hL f hf]
    obtain rfl | hij := eq_or_ne i j
    · rw [hr (Finset.mem_insert_self i s)]
      exact f.hom.map_base _
    · have h : f = ObjectProperty.homMk (Prespectrum.constHom _ _) := hom_ext_cell fun g => by
        have := hF.base (Function.update γ j g) r i (fun hi => hr (Finset.mem_insert_of_mem hi))
          fun hi => by
            rw [Function.update_of_ne hij]
            exact hγ fun h => (Finset.mem_insert.1 h).elim hij hi
        rw [hf] at this
        exact this
      rw [h]
      rfl
  · intro γ γ' r r' e hr hγ
    obtain ⟨L, hL, f, hf⟩ := hone γ r
    obtain ⟨L', hL', f', hf'⟩ := hone γ' r'
    rw [hF' γ r L hL f hf, hF' γ' r' L' hL' f' hf']
    have hs {a : U} {g g' : Cell C X} (h : g.Shift a g') :=
      hF.shift_update hj (γ := γ) (γ' := γ') (r := r) (r' := r') (e := e)
        (fun i hi => hr i (Finset.mem_insert_of_mem hi))
        (fun i hi hij => hγ i fun h => (Finset.mem_insert.1 h).elim hij hi) h
    obtain ⟨hle, hmem, -⟩ := hs (Cell.Shift.refl (Cell.zero C X zeroLevel))
    rw [hf, hf'] at hle hmem
    have e₀ := congrArg Subtype.val (addLevel_zero L (summand j))
    have e₁ := congrArg Subtype.val (addLevel_zero L' (summand j))
    replace hle : L.1 ≤ L'.1 := e₀.symm.trans_le (hle.trans_eq e₁)
    let b : ↥(L'.1 ⊓ L.1ᗮ) := ⟨toLp 2 (Function.update e j 0), e₀ ▸ e₁ ▸ hmem⟩
    have hff : f' = f ≫ sliceShift hL Z hL' hle b := hom_ext_cell fun g => by
      have := hs (Cell.Shift.refl g)
      rw [hf, hf'] at this
      obtain ⟨_, _, h⟩ := this
      exact h.symm
    obtain ⟨hV, ha, hx⟩ := hr j (Finset.mem_insert_self j s)
    have h₁ : IsShift (X := Z.obj) ⟨addLevel L (summand j) (r j).1, f.hom.map (r j).1 (r j).2⟩ b
        ⟨addLevel L' (summand j) (r j).1, f'.hom.map (r j).1 (r j).2⟩ :=
      ⟨addLevel_mono hle _ le_rfl, shift_mem hL' b _, by rw [hff]; rfl⟩
    have h₂ : IsShift (X := Z.obj) ⟨addLevel L' (summand j) (r j).1, f'.hom.map (r j).1 (r j).2⟩
        (summand j (e j)) ⟨addLevel L' (summand j) (r' j).1, f'.hom.map (r' j).1 (r' j).2⟩ :=
      ⟨addLevel_mono le_rfl _ hV, (mem_complement hL' _ _ _).2 ⟨e j, ha, rfl⟩, by
        rw [← hx]
        exact (f'.hom.map_structureMap _ _ hV ((r j).2, OnePoint.some ⟨e j, ha⟩)).symm⟩
    have h₃ : toLp 2 e = b + summand j (e j) := PiLp.ext fun i => by
      obtain rfl | h := eq_or_ne i j
      · simp [b, summand_same]
      · simp [b, summand_of_ne h, h]
    rw [h₃]
    exact h₁.trans h₂
  · intro P _ _ _ V γ r hr hγ
    obtain ⟨f, hf⟩ := hF.exists_map hj V γ r (fun i hi => hr i (Finset.mem_insert_of_mem hi))
      fun i hi hij => hγ i fun h => (Finset.mem_insert.1 h).elim hij hi
    obtain ⟨ρ, hρ⟩ : ∃ ρ : C(P, (wedge C X).obj.space (V j)), ∀ p, r p j = ⟨V j, ρ p⟩ :=
      hr j (Finset.mem_insert_self j s)
    have e := addLevel_rest V j (V j)
    rw [Function.update_eq_self] at e
    rw [← e]
    let g : C(P, C(P, Z.obj.space (addLevel (rest V j) (summand j) (V j)))) :=
      (f.hom.map (V j)).comp ρ
    refine ⟨⟨fun p => g p p, continuous_eval.comp (g.continuous.prodMk continuous_id)⟩, fun p => ?_⟩
    refine (hF' (γ p) (r p) _ _ (f ≫ sliceMap _ (evalAt Z p)) (hf p)).trans ?_
    rw [hρ p]
    rfl
  · obtain ⟨L, hL, f, hf⟩ := hone γ r
    have := hf (γ j)
    rw [Function.update_eq_self] at this
    rw [hF' γ r L hL f hf, this, h]

end IsPartial

/-- A function of `k` points `(c; x₁, …, xₙ) + w` extends to all points of the wedge. -/
theorem exists_extension (φ : (Fin k → Cell C X) → LevelPoint Z.obj)
    (base : ∀ γ i, (γ i).IsBase → (φ γ).2 = Z.obj.base _)
    (shift : ∀ γ γ' e, (∀ i, (γ i).Shift (e i) (γ' i)) → IsShift (φ γ) (toLp 2 e) (φ γ'))
    (cont : ∀ (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (V : Fin k → allLevels U) (γ : P → Fin k → Cell C X), (∀ i, IsChart (V i) fun p => γ p i) →
        IsCont (piLevel V) fun p => φ (γ p)) :
    ∃ F : (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Z.obj,
      (∀ r i, (r i).2 = (wedge C X).obj.base _ → (F r).2 = Z.obj.base _) ∧
      (∀ r r' e, (∀ i, IsShift (r i) (e i) (r' i)) → IsShift (F r) (toLp 2 e) (F r')) ∧
      (∀ (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P] (V : Fin k → allLevels U)
        (r : P → Fin k → LevelPoint (wedge C X).obj), (∀ i, IsCont (V i) fun p => r p i) →
          IsCont (piLevel V) fun p => F (r p)) ∧
      ∀ γ, F (fun i => ⟨(γ i).level, (γ i).point⟩) = φ γ := by
  have key (s : Finset (Fin k)) :
      ∃ F : (Fin k → Cell C X) → (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Z.obj,
        IsPartial s F ∧ ∀ γ, F γ (fun i => ⟨(γ i).level, (γ i).point⟩) = φ γ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun γ _ => φ γ,
        ⟨fun γ _ i _ h => base γ i (h (Finset.notMem_empty i)),
          fun γ γ' _ _ e _ h => shift γ γ' e fun i => h i (Finset.notMem_empty i),
          fun P _ _ _ V γ _ _ h => cont P V γ fun i => h i (Finset.notMem_empty i)⟩, fun _ => rfl⟩
    | insert j s hj ih =>
      obtain ⟨F, hF, h⟩ := ih
      obtain ⟨F', hF', h'⟩ := hF.exists_insert hj
      exact ⟨F', hF', fun γ => (h' γ _ rfl).trans (h γ)⟩
  obtain ⟨F, hF, h⟩ := key Finset.univ
  have hu {i : Fin k} {p : Prop} (hi : i ∉ Finset.univ) : p := absurd (Finset.mem_univ i) hi
  refine ⟨F fun _ => Cell.zero C X zeroLevel, fun r i hi => hF.base _ r i (fun _ => hi) hu,
    fun r r' e he => hF.shift _ _ r r' e (fun i _ => he i) fun _ => hu,
    fun P _ _ _ V r hr => hF.cont P V _ r (fun i _ => hr i) fun _ => hu, fun γ => ?_⟩
  have hs γ γ' r : IsShift (F γ r) (toLp 2 0) (F γ' r) :=
    hF.shift γ γ' r r 0 (fun i _ => IsShift.refl _) fun _ => hu
  refine Eq.trans ?_ (h γ)
  exact (hs γ _ _).eq (hs γ γ _) (Subtype.ext (le_antisymm (hs _ γ _).1 (hs γ _ _).1))

end ComplementaryLemmas.Wedge
