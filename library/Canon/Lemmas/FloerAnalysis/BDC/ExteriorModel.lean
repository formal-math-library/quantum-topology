/-
The exterior model of the vertices of the reduced cube of resolutions.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Khovanov.MergeSplit
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Exterior modules on the circles of the resolutions

Let each state of a diagram carry a space over the field with two elements with commuting
square-zero operators, one for each circle, the marked one acting by zero, and a generator whose
products by sets of unmarked circles form a basis.  Let the map of an edge commute with the
operators of corresponding circles, send generator to generator at a merge, and send it to the
sum of the two new circles times the generator at a split.  Then these spaces with these maps are
the vertices and edges of Khovanov's reduced cube.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Propositions 6.1
and 6.2.

## Main results

* `FloerAnalysis.Exterior.map_monomial_eq_sum`: one edge.
* `FloerAnalysis.Exterior.exists_vertexEquiv`: the whole cube, in the form that
  `FloerAnalysis.KhovanovPage.exists_spectralSequence` asks for.
-/

namespace FloerAnalysis.Exterior

open KhovanovB KhovanovB.CubeCommutes Diagram

section Monomial

variable {A : Type*} [DecidableEq A] {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- A product of operators applied to an element. -/
def monomial (a : A → Module.End (ZMod 2) M) (hc : ∀ i j, Commute (a i) (a j)) (θ : M)
    (S : Finset A) : M :=
  S.noncommProd a (fun i _ j _ _ => hc i j) θ

variable {a : A → Module.End (ZMod 2) M} {hc : ∀ i j, Commute (a i) (a j)} {θ : M}

omit [DecidableEq A] in
/-- The empty product. -/
theorem monomial_empty : monomial a hc θ ∅ = θ :=
  LinearMap.congr_fun (Finset.noncommProd_empty a _) θ

/-- One more factor. -/
theorem monomial_insert {i : A} {S : Finset A} (hi : i ∉ S) :
    monomial a hc θ (insert i S) = a i (monomial a hc θ S) :=
  LinearMap.congr_fun (Finset.noncommProd_insert_of_notMem S i a _ hi) θ

/-- A factor applied to a product that contains it gives zero. -/
theorem apply_monomial_of_mem (hsq : ∀ i, a i * a i = 0) {i : A} {S : Finset A} (hi : i ∈ S) :
    a i (monomial a hc θ S) = 0 := by
  rw [← Finset.insert_erase hi, monomial_insert (Finset.notMem_erase i S)]
  exact LinearMap.congr_fun (hsq i) _

/-- A factor applied to a product. -/
theorem apply_monomial (hsq : ∀ i, a i * a i = 0) (i : A) (S : Finset A) :
    a i (monomial a hc θ S) = if i ∈ S then 0 else monomial a hc θ (insert i S) := by
  split_ifs with h
  · exact apply_monomial_of_mem hsq h
  · exact (monomial_insert h).symm

/-- A product with a factor that is zero vanishes. -/
theorem monomial_eq_zero {i : A} (h0 : a i = 0) {S : Finset A} (hi : i ∈ S) :
    monomial a hc θ S = 0 := by
  rw [← Finset.insert_erase hi, monomial_insert (Finset.notMem_erase i S), h0]
  rfl

end Monomial

section Edge

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
  {f : X → A} {g : X → B} {p q : X} (hf : Function.Surjective f) (hg : Function.Surjective g)
  (h : MergeOrSplit f g p q)
  {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
  {a : A → Module.End (ZMod 2) M} {b : B → Module.End (ZMod 2) N}
  {ha : ∀ i j, Commute (a i) (a j)} {hb : ∀ i j, Commute (b i) (b j)}
  {θ : M} {θ' : N} (hsq : ∀ i, b i * b i = 0) {F : M →ₗ[ZMod 2] N}
  (hF : ∀ z v, F (a (f z) v) = b (g z) (F v))

/-- The set of circles labelled `x`. -/
abbrev marks {A : Type*} [Fintype A] (ℓ : A → Bool) : Finset A :=
  Finset.univ.filter fun i => ℓ i = true

omit [Fintype X] [Fintype A] [Fintype B] in
include hsq hF hf in
/-- Where two circles become one, a product goes to the product of the images, or to zero. -/
theorem map_monomial_merge {φ : A → B} (hφ : ∀ z, φ (f z) = g z) (hθ : F θ = θ') (S : Finset A) :
    F (monomial a ha θ S) =
      if Set.InjOn φ S then monomial b hb θ' (S.image φ) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [monomial_empty, hθ]
  | @insert i S hi ih =>
    obtain ⟨z, rfl⟩ := hf i
    rw [monomial_insert hi, hF, ih, ← hφ z]
    have hinj : Set.InjOn φ ↑(insert (f z) S) ↔
        Set.InjOn φ ↑S ∧ φ (f z) ∉ S.image φ := by
      rw [Finset.coe_insert, Set.injOn_insert (Finset.mem_coe.not.2 hi), ← Finset.coe_image,
        Finset.mem_coe]
    by_cases h1 : Set.InjOn φ ↑S
    · rw [if_pos h1, apply_monomial hsq]
      by_cases h2 : φ (f z) ∈ S.image φ
      · rw [if_pos h2, if_neg fun h => (hinj.1 h).2 h2]
      · rw [if_neg h2, if_pos (hinj.2 ⟨h1, h2⟩), Finset.image_insert]
    · rw [if_neg h1, map_zero, if_neg fun h => h1 (hinj.1 h).1]

omit [Fintype X] [Fintype A] [Fintype B] in
include hF in
/-- Where one circle becomes two, a product goes to the sum of the two new circles times the
product of the lifts. -/
theorem map_monomial_split {σ : A → B} (hσ : Function.Injective σ)
    (hσf : ∀ i, ∃ z, f z = i ∧ g z = σ i)
    (hθ : F θ = b (g p) θ' + b (g q) θ') (S : Finset A) :
    F (monomial a ha θ S) =
      b (g p) (monomial b hb θ' (S.image σ)) + b (g q) (monomial b hb θ' (S.image σ)) := by
  induction S using Finset.induction_on with
  | empty => simp [monomial_empty, hθ]
  | @insert i S hi ih =>
    obtain ⟨z, rfl, hz⟩ := hσf i
    rw [monomial_insert hi, hF, ih, hz, Finset.image_insert,
      monomial_insert (by simpa [hσ.eq_iff] using hi), map_add]
    exact congrArg₂ _ (LinearMap.congr_fun (hb _ _).eq _) (LinearMap.congr_fun (hb _ _).eq _)

variable (hθm : f p ≠ f q → F θ = θ') (hθs : f p = f q → F θ = b (g p) θ' + b (g q) θ')

include hf hg h hsq hF hθm hθs in
/-- **One edge.**  A product of circles goes to the combination of products given by the
incidence numbers of Khovanov's multiplication and comultiplication. -/
theorem map_monomial_eq_sum (ℓ : A → Bool) :
    F (monomial a ha θ (marks ℓ)) = ∑ ℓ' : B → Bool,
      ((edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' : ℤ) : ZMod 2) •
        monomial b hb θ' (marks ℓ') := by
  classical
  by_cases hpq : f p = f q
  · have hR := h.split hpq
    let σ : A → B := fun i => if i = f p then g p else g (Function.surjInv hf i)
    have hsec := Function.surjInv_eq hf
    have hσf : ∀ i, ∃ z, f z = i ∧ g z = σ i := fun i => by
      by_cases hi : i = f p
      · exact ⟨p, hi.symm, by simp [σ, hi]⟩
      · exact ⟨_, hsec i, by simp [σ, hi]⟩
    have hσinj : Function.Injective σ := fun i j hij => by
      obtain ⟨z, rfl, hz⟩ := hσf i
      obtain ⟨w, rfl, hw⟩ := hσf j
      exact hR.of_fine_eq (hz.trans (hij.trans hw.symm))
    have hoff : ∀ z, f z ≠ f p → g z = σ (f z) := fun z hz => by
      have hw : f (Function.surjInv hf (f z)) = f z := hsec _
      simp only [σ, if_neg hz]
      rcases (hR.2.2 _ z).1 hw with h1 | ⟨-, h1⟩
      · exact h1.symm
      · exact absurd (hR.coarse_eq_iff z |>.2 h1) hz
    have himage : ∀ z, g z ∈ (marks ℓ).image σ ↔ g z ≠ g q ∧ ℓ (f z) = true := fun z => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, hiz⟩
        obtain ⟨w, rfl, hw⟩ := hσf i
        have hfz : f w = f z := hR.of_fine_eq (hw.trans hiz)
        refine ⟨fun hq => ?_, hfz ▸ (Finset.mem_filter.1 hi).2⟩
        have hzp : f w = f p := hfz.trans (((hR.coarse_eq_iff z).2 (Or.inr hq)))
        exact hR.1 ((if_pos hzp).symm.trans (hiz.trans hq))
      · rintro ⟨hne, hz⟩
        refine ⟨f z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, ?_⟩
        by_cases hzp : f z = f p
        · rw [show σ (f z) = g p from if_pos hzp]
          exact ((hR.coarse_eq_iff z).1 hzp).resolve_right hne |>.symm
        · exact (hoff z hzp).symm
    rw [map_monomial_split (hb := hb) hF hσinj hσf (hθs hpq), apply_monomial hsq,
      apply_monomial hsq,
      if_neg fun hh => (himage q).1 hh |>.1 rfl]
    let P : B → Bool := fun C => decide (C ∈ insert (g p) ((marks ℓ).image σ))
    let Q : B → Bool := fun C => decide (C ∈ insert (g q) ((marks ℓ).image σ))
    have hPz : ∀ z, P (g z) = decide (g z = g p ∨ (g z ≠ g q ∧ ℓ (f z) = true)) := fun z => by
      simp only [P, Finset.mem_insert, himage]
    have hQz : ∀ z, Q (g z) = decide (g z = g q ∨ (g z ≠ g q ∧ ℓ (f z) = true)) := fun z => by
      simp only [Q, Finset.mem_insert, himage]
    have hPm : marks P = insert (g p) ((marks ℓ).image σ) := by ext; simp [P]
    have hQm : marks Q = insert (g q) ((marks ℓ).image σ) := by ext; simp [Q]
    have hPQ : P ≠ Q := fun hh => by
      have := congrFun hh (g q)
      rw [hPz, hQz] at this
      simp [hR.1.symm] at this
    -- the target of an entry
    have key : ∀ ℓ' : B → Bool,
        edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' =
          if (ℓ' = Q ∨ ℓ (f p) = false ∧ ℓ' = P) then 1 else 0 := fun ℓ' => by
      have ext' : ∀ T : B → Bool, (∀ z, g z ≠ g p → g z ≠ g q → T (g z) = ℓ (f z)) →
          (ℓ' = T ↔ (∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)) ∧
            ℓ' (g p) = T (g p) ∧ ℓ' (g q) = T (g q)) := fun T hT => by
        constructor
        · rintro rfl
          refine ⟨fun z h1 _ => hT z (fun e => h1 (hR.of_fine_eq e))
            (fun e => h1 ((hR.coarse_eq_iff z).2 (Or.inr e))), rfl, rfl⟩
        · rintro ⟨h1, h2, h3⟩
          funext C
          obtain ⟨z, rfl⟩ := hg C
          by_cases hp' : g z = g p
          · rw [hp', h2]
          by_cases hq' : g z = g q
          · rw [hq', h3]
          have hne : f z ≠ f p := fun e => by
            rcases (hR.coarse_eq_iff z).1 e with e | e
            exacts [hp' e, hq' e]
          rw [hT z hp' hq', h1 z hne (hpq ▸ hne)]
      have hT1 := ext' P fun z h1 h2 => by rw [hPz]; simp [h1, h2]
      have hT2 := ext' Q fun z h1 h2 => by rw [hQz]; simp [h2]
      rw [hPz, hPz] at hT1
      rw [hQz, hQz] at hT2
      simp only [hR.1, hR.1.symm, ne_eq, not_true, not_false_iff, true_and, false_and, true_or,
        false_or, or_false, decide_true, decide_false] at hT1 hT2
      rw [edgeCoeff, if_pos hpq]
      by_cases hcond : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)
      · rw [if_pos hcond]
        simp only [hT1, hT2, eq_true (show ∀ z, ¬f z = f p → ¬f z = f q → ℓ' (g z) = ℓ (f z) from
          hcond), true_and]
        cases ℓ (f p) <;> cases ℓ' (g p) <;> cases ℓ' (g q) <;>
          simp [CubeCommutes.comulCoeff]
      · rw [if_neg hcond, if_neg fun e => hcond (e.elim (fun e => (hT2.1 e).1)
          fun e => (hT1.1 e.2).1)]
    simp only [key]
    rw [← hPm, ← hQm]
    have hp_mem : g p ∈ (marks ℓ).image σ ↔ ℓ (f p) = true :=
      (himage p).trans (and_iff_right hR.1)
    cases hlp : ℓ (f p)
    · rw [if_neg (by simp [hp_mem, hlp]), Finset.sum_eq_add P Q hPQ]
      · simp
      · intro c _ hcne
        simp [hcne.1, hcne.2]
      · simp
      · simp
    · rw [if_pos (hp_mem.2 hlp), zero_add, Finset.sum_eq_single Q]
      · simp
      · intro c _ hcne
        simp [hcne]
      · simp
  · have hR := h.merge hpq
    let φ : A → B := fun i => g (Function.surjInv hf i)
    have hφ : ∀ z, φ (f z) = g z := fun z => hR.of_fine_eq (Function.surjInv_eq hf (f z))
    rw [map_monomial_merge hf hsq hF hφ (hθm hpq)]
    let P : B → Bool := fun C => decide (C ∈ (marks ℓ).image φ)
    have hPm : marks P = (marks ℓ).image φ := by ext; simp [P]
    have hPz : ∀ z, P (g z) = decide (∃ w, ℓ (f w) = true ∧ g w = g z) := fun z => by
      refine decide_eq_decide.2 ⟨fun hz => ?_, ?_⟩
      · obtain ⟨i, hi, hiz⟩ := Finset.mem_image.1 hz
        obtain ⟨w, rfl⟩ := hf i
        exact ⟨w, (Finset.mem_filter.1 hi).2, (hφ w).symm.trans hiz⟩
      · rintro ⟨w, hw, hwz⟩
        exact Finset.mem_image.2 ⟨f w, by simp [hw], (hφ w).trans hwz⟩
    have hoff : ∀ z, f z ≠ f p → f z ≠ f q → P (g z) = ℓ (f z) := fun z h1 h2 => by
      rw [hPz, Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨w, hw, hwz⟩ => ?_, fun hz => ⟨z, hz, rfl⟩⟩
      rcases (hR.2.2 z w).1 hwz.symm with e | ⟨e, -⟩
      · rw [e, hw]
      · exact absurd e (not_or.2 ⟨h1, h2⟩)
    have hon : P (g p) = (ℓ (f p) || ℓ (f q)) := by
      rw [hPz, Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨fun ⟨w, hw, hwz⟩ => ?_, ?_⟩
      · rcases (hR.coarse_eq_iff w).1 hwz with e | e
        · exact Or.inl (by rw [← e, hw])
        · exact Or.inr (by rw [← e, hw])
      · rintro (e | e)
        · exact ⟨p, e, rfl⟩
        · exact ⟨q, e, hR.2.1.symm⟩
    have hinj : Set.InjOn φ ↑(marks ℓ) ↔ ¬(ℓ (f p) = true ∧ ℓ (f q) = true) := by
      constructor
      · rintro hh ⟨e₁, e₂⟩
        exact hR.1 (hh (by simp [e₁]) (by simp [e₂]) (by rw [hφ, hφ, hR.2.1]))
      · intro hh i hi j hj hij
        obtain ⟨z, rfl⟩ := hf i
        obtain ⟨w, rfl⟩ := hf j
        rw [hφ, hφ] at hij
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        rcases (hR.2.2 z w).1 hij with e | ⟨e₁, e₂⟩
        · exact e
        · rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
          · exact e₁.trans e₂.symm
          · exact absurd ⟨by rwa [← e₁], by rwa [← e₂]⟩ hh
          · exact absurd ⟨by rwa [← e₂], by rwa [← e₁]⟩ hh
          · exact e₁.trans e₂.symm
    have key : ∀ ℓ' : B → Bool,
        edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' =
          if (ℓ' = P ∧ ¬(ℓ (f p) = true ∧ ℓ (f q) = true)) then 1 else 0 := fun ℓ' => by
      have ext' : ℓ' = P ↔ (∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)) ∧
          ℓ' (g p) = (ℓ (f p) || ℓ (f q)) := by
        refine ⟨fun e => e ▸ ⟨hoff, hon⟩, fun ⟨h1, h2⟩ => funext fun C => ?_⟩
        obtain ⟨z, rfl⟩ := hg C
        by_cases hz : g z = g p
        · rw [hz, h2, hon]
        · have hne := not_or.1 ((hR.coarse_eq_iff z).not.1 hz)
          rw [h1 z hne.1 hne.2, hoff z hne.1 hne.2]
      rw [edgeCoeff, if_neg hpq]
      by_cases hcond : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)
      · rw [if_pos hcond]
        simp only [ext', eq_true hcond, true_and]
        cases ℓ (f p) <;> cases ℓ (f q) <;> cases ℓ' (g p) <;>
          simp [CubeCommutes.mulCoeff]
      · rw [if_neg hcond, if_neg fun e => hcond (ext'.1 e.1).1]
    simp only [key]
    rw [Finset.sum_eq_single P]
    · by_cases hh : Set.InjOn φ ↑(marks ℓ)
      · rw [if_pos hh, if_pos ⟨rfl, hinj.1 hh⟩, hPm, Int.cast_one, one_smul]
      · rw [if_neg hh, if_neg fun e => hh (hinj.2 e.2), Int.cast_zero, zero_smul]
    · intro c _ hcne
      simp [hcne]
    · simp

end Edge

section Cube

variable {D : PD}

/-- Along an edge of a planar cube the incidence numbers are those of the two maps of circles. -/
theorem edgeIncidence_eq_edgeCoeff (hD : D.IsPlanar) {s : D.State} {c : D.Crossing}
    (hc : s c = false) (ℓ : D.Circle s → Bool)
    (ℓ' : D.Circle (Function.update s c true) → Bool) :
    edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c ⟨s, ℓ⟩
        ⟨Function.update s c true, ℓ'⟩ =
      edgeCoeff (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, 0))
        (D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' := by
  have hcond := forall_edge_label_iff (⟨s, ℓ⟩ : EnhancedState D)
    ⟨Function.update s c true, ℓ'⟩ (D.dartCircle s (c, 0)) (D.dartCircle s (c, 2))
  simp only [edgeIncidence, edgeCoeff, PD.circleOf_edgeOf, hc, true_and, hcond]
  have hl : ∀ l : Fin D.loops, D.loopCircle s l ≠ D.dartCircle s (c, 0) ∧
      D.loopCircle s l ≠ D.dartCircle s (c, 2) := fun l =>
    ⟨(D.dartCircle_ne_loopCircle s _ l).symm, (D.dartCircle_ne_loopCircle s _ l).symm⟩
  simp only [(hl _).1, (hl _).2, ne_eq, not_false_iff, forall_const]
  rcases isMergeSplit_of_isPlanar hD s c hc with ⟨h1, h2, -⟩ | ⟨h2, h1, -⟩
  · simp only [PD.circleOf_edgeOf] at h1 h2
    simp only [h1, h2, not_false_iff, true_and, if_true, if_false, mulCoeff_eq_cube]
  · simp only [PD.circleOf_edgeOf] at h1 h2
    simp only [h1, h2, not_true, not_false_iff, and_self, if_true, if_false, comulCoeff_eq_cube]

/-- The labellings of the circles of a state that give the marked circle the unit. -/
abbrev ReducedLabel (D : PD) (p : D.Edge) (s : D.State) : Type :=
  {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false}

/-- They are the reduced enhanced states of that state. -/
noncomputable def labelEquiv (D : PD) (p : D.Edge) (s : D.State) :
    ReducedLabel D p s ≃ {x : ReducedState D p // x.1.state = s} :=
  Equiv.ofBijective (fun ℓ => ⟨⟨⟨s, ℓ.1⟩, ℓ.2⟩, rfl⟩) ⟨fun ℓ ℓ' e => Subtype.ext (by
    simpa using congrArg (fun x => x.1.1) e), fun x => by
    obtain ⟨⟨⟨s', ℓ⟩, hℓ⟩, hs⟩ := x
    change s' = s at hs
    subst hs
    exact ⟨⟨ℓ, hℓ⟩, rfl⟩⟩

variable {p : D.Edge} {M : D.State → Type*} [∀ s, AddCommGroup (M s)]
  [∀ s, Module (ZMod 2) (M s)] (a : ∀ s, D.Circle s → Module.End (ZMod 2) (M s))
  (hcomm : ∀ s i j, Commute (a s i) (a s j)) (θ : ∀ s, M s)
  (F : ∀ (s : D.State) (c : D.Crossing), s c = false →
    M s →ₗ[ZMod 2] M (Function.update s c true))

/-- **The exterior cube is Khovanov's reduced cube.** -/
theorem exists_vertexEquiv (hD : D.IsPlanar) (hsq : ∀ s i, a s i * a s i = 0)
    (hmarked : ∀ s, a s (D.circleOf s p) = 0)
    (hbasis : ∀ s, Function.Bijective (Finsupp.linearCombination (ZMod 2)
      fun ℓ : ReducedLabel D p s => monomial (a s) (hcomm s) (θ s) (marks ℓ.1)))
    (hF : ∀ s c hc (z : D.Edge) (v : M s),
      F s c hc (a s (D.circleOf s z) v) =
        a (Function.update s c true) (D.circleOf _ z) (F s c hc v))
    (hθmerge : ∀ s c hc, D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) →
      F s c hc (θ s) = θ (Function.update s c true))
    (hθsplit : ∀ s c hc, D.dartCircle s (c, 0) = D.dartCircle s (c, 2) →
      F s c hc (θ s) =
        a (Function.update s c true) (D.dartCircle _ (c, 0)) (θ _) +
          a (Function.update s c true) (D.dartCircle _ (c, 2)) (θ _)) :
    ∃ Ψ : ∀ s, M s ≃ₗ[ZMod 2] ({x : ReducedState D p // x.1.state = s} → ZMod 2),
      ∀ s c (hc : s c = false) (v : M s)
        (y : {y : ReducedState D p // y.1.state = Function.update s c true}),
        Ψ (Function.update s c true) (F s c hc v) y =
          ∑ x : {x : ReducedState D p // x.1.state = s}, Ψ s v x *
            ((edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x.1.1 y.1.1 : ℤ) :
              ZMod 2) := by
  classical
  let L : ∀ s, (ReducedLabel D p s →₀ ZMod 2) ≃ₗ[ZMod 2] M s := fun s =>
    LinearEquiv.ofBijective _ (hbasis s)
  let Ψ : ∀ s, M s ≃ₗ[ZMod 2] ({x : ReducedState D p // x.1.state = s} → ZMod 2) := fun s =>
    (L s).symm.trans ((Finsupp.domLCongr (labelEquiv D p s)).trans
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _))
  have hΨ : ∀ s (ℓ : ReducedLabel D p s) x,
      Ψ s (monomial (a s) (hcomm s) (θ s) (marks ℓ.1)) x =
        if labelEquiv D p s ℓ = x then 1 else 0 := fun s ℓ x => by
    have : (L s).symm (monomial (a s) (hcomm s) (θ s) (marks ℓ.1)) = Finsupp.single ℓ 1 :=
      (L s).symm_apply_eq.2 (by simp [L])
    simp [Ψ, this, Finsupp.single_apply]
  refine ⟨Ψ, fun s c hc v y => ?_⟩
  obtain ⟨u, rfl⟩ := (L s).surjective v
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, Pi.add_apply, hu, hu', add_mul, Finset.sum_add_distrib]
  | single ℓ r =>
    have hL : L s (Finsupp.single ℓ r) = r • monomial (a s) (hcomm s) (θ s) (marks ℓ.1) := by
      simp [L]
    rw [hL]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hΨ, mul_assoc, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    rw [map_monomial_eq_sum (hb := hcomm _) (D.circleOf_surjective s) (D.circleOf_surjective _)
      (isMergeSplit_of_isPlanar hD s c hc) (hsq _) (hF s c hc) (hθmerge s c hc) (hθsplit s c hc),
      map_sum, Finset.sum_apply]
    obtain ⟨ℓy, rfl⟩ := (labelEquiv D p _).surjective y
    rw [Finset.sum_eq_single ℓy.1]
    · rw [map_smul, Pi.smul_apply, hΨ, if_pos rfl, smul_eq_mul, mul_one]
      exact congrArg _ (edgeIncidence_eq_edgeCoeff hD hc ℓ.1 ℓy.1).symm
    · intro ℓ' _ hne
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      cases hp' : ℓ' (D.circleOf (Function.update s c true) p)
      · rw [hΨ _ ⟨ℓ', hp'⟩, if_neg fun e =>
          hne (congrArg Subtype.val ((labelEquiv D p _).injective e))]
      · rw [monomial_eq_zero (hmarked _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩), map_zero,
          Pi.zero_apply]
    · simp

end Cube

end FloerAnalysis.Exterior
