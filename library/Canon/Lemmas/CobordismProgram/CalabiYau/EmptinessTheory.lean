import Canon.CobordismProgram.Noncompact
import Canon.Lemmas.Bordism.Higher.LabelPart
import Canon.Lemmas.CobordismProgram.MonotoneSquare

/-!
# The theory on the noncompact part that records where the bordisms are empty

In the 2-category of the unit and the object `Z` with the 2-morphisms going upwards a truth value
is attached to every object, 1-morphism and 2-morphism.  Recording, for every pair of cuts in
each of the two directions, whether the surface between them is empty gives a map from the
noncompact part to this target: an object that is not empty goes to `Z`, and a 2-morphism has
the value of its source because every component reaches the source.

## Main definitions

* `CobordismProgram.emptinessTrans F E`: the map of `Γ`-objects.

## Main results

* `CobordismProgram.emptySquare_val`: its values.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat Topology

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {m m' l l' : ℕ} {k k' : Fin 2 → ℕ}

/-- Some entry in `S` has a point between the cuts `i`, `j` of the first and `u`, `v` of the
second direction. -/
def Occurs (p : StableStrTuple F E 2 2 m k l) (S : Set (Fin m)) (i j : Fin (k 0 + 1))
    (u v : Fin (k 1 + 1)) : Prop :=
  ∃ β ∈ S, ∃ z ∈ p.1.2 β,
    ((p.1.1 0).a i z.1.1.2.2 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < (p.1.1 0).b j z.1.1.2.2) ∧
      (p.1.1 1).a u z.1.1.2.2 < z.1.1.2.1 1 ∧ z.1.1.2.1 1 < (p.1.1 1).b v z.1.1.2.2

/-- What occurs in a union occurs in one of the two sets. -/
theorem occurs_union (p : StableStrTuple F E 2 2 m k l) (S T : Set (Fin m)) (i j u v) :
    Occurs p (S ∪ T) i j u v ↔ Occurs p S i j u v ∨ Occurs p T i j u v := by
  constructor
  · rintro ⟨β, hβ | hβ, h⟩
    · exact Or.inl ⟨β, hβ, h⟩
    · exact Or.inr ⟨β, hβ, h⟩
  · rintro (⟨β, hβ, h⟩ | ⟨β, hβ, h⟩)
    · exact ⟨β, Or.inl hβ, h⟩
    · exact ⟨β, Or.inr hβ, h⟩

/-- A cut in the first direction covers the cell between two cuts by two cells. -/
theorem occurs_split_fst (p : StableStrTuple F E 2 2 m k l) (S : Set (Fin m))
    {a b c : Fin (k 0 + 1)} (hab : a ≤ b) (hbc : b ≤ c) (u v : Fin (k 1 + 1)) :
    Occurs p S a c u v ↔ Occurs p S a b u v ∨ Occurs p S b c u v := by
  constructor
  · rintro ⟨β, hβ, z, hz, ⟨h1, h2⟩, h⟩
    by_cases hb : z.1.1.2.1 0 < (p.1.1 0).b b z.1.1.2.2
    · exact Or.inl ⟨β, hβ, z, hz, ⟨h1, hb⟩, h⟩
    · exact Or.inr ⟨β, hβ, z, hz,
        ⟨((p.1.1 0).lt b _).trans_le (not_lt.1 hb), h2⟩, h⟩
  · rintro (⟨β, hβ, z, hz, ⟨h1, h2⟩, h⟩ | ⟨β, hβ, z, hz, ⟨h1, h2⟩, h⟩)
    · exact ⟨β, hβ, z, hz, ⟨h1, h2.trans_le ((p.1.1 0).b_mono b c hbc _)⟩, h⟩
    · exact ⟨β, hβ, z, hz, ⟨((p.1.1 0).a_mono a b hab _).trans_lt h1, h2⟩, h⟩

/-- A cut in the second direction covers the cell between two cuts by two cells. -/
theorem occurs_split_snd (p : StableStrTuple F E 2 2 m k l) (S : Set (Fin m))
    (i j : Fin (k 0 + 1)) {u v w : Fin (k 1 + 1)} (huv : u ≤ v) (hvw : v ≤ w) :
    Occurs p S i j u w ↔ Occurs p S i j u v ∨ Occurs p S i j v w := by
  constructor
  · rintro ⟨β, hβ, z, hz, h, h1, h2⟩
    by_cases hb : z.1.1.2.1 1 < (p.1.1 1).b v z.1.1.2.2
    · exact Or.inl ⟨β, hβ, z, hz, h, h1, hb⟩
    · exact Or.inr ⟨β, hβ, z, hz, h,
        ((p.1.1 1).lt v _).trans_le (not_lt.1 hb), h2⟩
  · rintro (⟨β, hβ, z, hz, h, h1, h2⟩ | ⟨β, hβ, z, hz, h, h1, h2⟩)
    · exact ⟨β, hβ, z, hz, h, h1, h2.trans_le ((p.1.1 1).b_mono v w hvw _)⟩
    · exact ⟨β, hβ, z, hz, h, ((p.1.1 1).a_mono u v huv _).trans_lt h1, h2⟩

/-- The selection of two cuts in each direction. -/
def selectPairs {i j : Fin (k 0 + 1)} (hij : i ≤ j) {u v : Fin (k 1 + 1)} (huv : u ≤ v) :
    ∀ x : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) x + 1) →o Fin (k x + 1)
  | ⟨0, _⟩ => ⟨![i, j], Fin.monotone_iff_le_succ.2 fun t => by fin_cases t; exact hij⟩
  | ⟨1, _⟩ => ⟨![u, v], Fin.monotone_iff_le_succ.2 fun t => by fin_cases t; exact huv⟩

/-- In the noncompact part a surface between two cuts is empty when it is empty at the lower
one. -/
theorem occurs_lower (p : StableNcTuple F E m k l) (S : Set (Fin m)) {i j : Fin (k 0 + 1)}
    (hij : i ≤ j) {u v : Fin (k 1 + 1)} (huv : u ≤ v) :
    Occurs p.1 S i j u v ↔ Occurs p.1 S i j u u := by
  refine ⟨?_, fun h => (occurs_split_snd p.1 S i j le_rfl huv).2 (Or.inl h)⟩
  rintro ⟨β, hβ, z, hz, h0, h1⟩
  obtain ⟨⟨r, hr⟩, -⟩ := p.1.2
  obtain ⟨σ, hI, hG⟩ := hr β
  let g := selectPairs hij huv
  let lo : ∀ x, Fin (k x + 1) := Fin.cons i (Fin.cons u fun t => t.elim0)
  let hi : ∀ x, Fin (k x + 1) := Fin.cons j (Fin.cons v fun t => t.elim0)
  let s := z.1.1.2.2
  have hzc : ((z.1.1.1, z.1.1.2.1) : (ℕ → ℝ) × (Fin 2 → ℝ)) ∈
      cellFibre p.1.1.1 (p.1.1.2 β) s lo hi :=
    ⟨⟨z, hz, rfl⟩, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩
  obtain ⟨q, hq, hq'⟩ := p.2 β s lo hi (Fin.forall_fin_two.2 ⟨hij, huv⟩) _ hzc
  have hqc := connectedComponentIn_subset _ _ hq
  obtain ⟨⟨w, hw, hwq⟩, hqbox⟩ := hqc
  have hw2 : w.1.1.2 = (q.2, s) := congrArg Prod.snd hwq
  have e1 : w.1.1.2.1 = q.2 := congrArg Prod.fst hw2
  have e2 : w.1.1.2.2 = s := (congrArg Prod.snd hw2 :)
  rcases hq'.lt_or_eq with hlt | heq
  · refine ⟨β, hβ, w, hw, ?_, ?_⟩ <;> rw [e1, e2]
    · exact hqbox 0
    · exact ⟨(hqbox 1).1, hlt⟩
  rw [← hG] at hw
  obtain ⟨y, rfl⟩ := hw
  have hy : y.1.1 ∈ (σ.toPBordSimplex.reindex g).M := by
    refine ⟨y.2.1, ?_⟩
    show y.1.1.2 ∈ boxFamily fun x => (σ.I x).reindex (g x)
    rw [hI]
    have : y.1.1.2 = (q.2, s) := hw2
    rw [this]
    exact Fin.forall_fin_two.2 ⟨hqbox 0, hqbox 1⟩
  have e1' : y.1.1.2.1 = q.2 := e1
  have e2' : y.1.1.2.2 = s := e2
  have hnhds := (σ.toPBordSimplex.reindex g).image_upperCoords_mem_nhds 1 (0 : Fin 2) hy
    (by
      show (σ.I 1).a u y.1.1.2.2 ≤ y.1.1.2.1 1
      rw [hI, e1', e2']
      exact (hqbox 1).1.le)
    (by
      show y.1.1.2.1 1 ≤ (σ.I 1).b u y.1.1.2.2
      rw [hI, e1', e2']
      exact hq')
  have hcont : Continuous fun ε : ℝ => upperCoords (1 : Fin 2)
      ((fun x => y.1.1.2.1 x - ε, y.1.1.2.2) : (Fin 2 → ℝ) × ExtSimplex l) :=
    (continuous_upperCoords 1).comp ((continuous_pi fun x => continuous_const.sub
      continuous_id).prodMk
      continuous_const)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), upperCoords (1 : Fin 2)
      ((fun x => y.1.1.2.1 x - ε, y.1.1.2.2) : (Fin 2 → ℝ) × ExtSimplex l) ∈
        (fun x : HigherBord.Total r 2 l => upperCoords 1 x.2) '' (σ.toPBordSimplex.reindex g).M :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hnhds)
  obtain ⟨ε, hε, hεpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi 0)).exists
  obtain ⟨x', ⟨hx', hx'box⟩, hx'q⟩ := hε
  have t1 : x'.2.1 1 = y.1.1.2.1 1 - ε := congrFun (congrArg Prod.fst hx'q) ⟨1, le_rfl⟩
  have t2 : x'.2.2 = y.1.1.2.2 := (congrArg Prod.snd hx'q :)
  have hmem : _ ∈ σ.graphInf := ⟨⟨(x', 0), hx', Submodule.zero_mem _⟩, rfl⟩
  rw [hG] at hmem
  refine ⟨β, hβ, _, hmem, ?_, ?_⟩
  · show (p.1.1.1 0).a i x'.2.2 < x'.2.1 0 ∧ x'.2.1 0 < (p.1.1.1 0).b j x'.2.2
    rw [← hI]
    exact hx'box 0
  · show (p.1.1.1 1).a u x'.2.2 < x'.2.1 1 ∧ x'.2.1 1 < (p.1.1.1 1).b u x'.2.2
    rw [← hI]
    refine ⟨(hx'box 1).1, ?_⟩
    rw [t1, t2, hI, e1', e2', heq]
    exact sub_lt_self _ hεpos

/-- Over one cut in the first direction a surface is empty over all heights or over none. -/
theorem occurs_single (p : StableStrTuple F E 2 2 m k l) (S : Set (Fin m)) (i : Fin (k 0 + 1))
    (u u' : Fin (k 1 + 1)) (h : Occurs p S i i u u) : Occurs p S i i u' u' := by
  obtain ⟨β, hβ, z, hz, h0, h1⟩ := h
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hG] at hz
  obtain ⟨y, rfl⟩ := hz
  let g : ∀ x : Fin 2, Fin ((![0, k 1] : Fin 2 → ℕ) x + 1) →o Fin (k x + 1) :=
    Fin.cons (OrderHom.const _ i) (Fin.cons OrderHom.id fun t => t.elim0)
  let σ' := σ.toPBordSimplex.reindex g
  have hy : y.1.1 ∈ σ'.M := by
    refine ⟨y.2.1, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · show (σ.I 0).a i _ < _ ∧ _ < (σ.I 0).b i _
      rw [hI]
      exact h0
    · exact σ.subset_box _ y.2.1 1
  rcases σ'.eq_empty_or_image_upperCoords_eq 0 (fun x hx => ⟨0, (hx.2 0).1.le, (hx.2 0).2.le⟩)
      (fun _ _ i' hi' => absurd hi' (Fin.not_lt_zero _)) with he | he
  · exact absurd hy (he ▸ Set.notMem_empty _)
  let s := y.1.1.2.2
  let t : Fin 2 → ℝ := ![((σ.I 0).a i s + (σ.I 0).b i s) / 2, ((σ.I 1).a u' s + (σ.I 1).b u' s) / 2]
  have ht : ((t, s) : (Fin 2 → ℝ) × ExtSimplex l) ∈ boxFamily σ'.I := by
    have hlt0 := (σ.I 0).lt i s
    have hlt1 := (σ.I 1).lt u' s
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (σ.I 0).a i s < t 0 ∧ t 0 < (σ.I 0).b i s
      constructor <;> simp [t] <;> linarith
    · show (σ.I 1).a 0 s < t 1 ∧ t 1 < (σ.I 1).b (Fin.last (k 1)) s
      have ha := (σ.I 1).a_mono 0 u' (Fin.zero_le _) s
      have hb := (σ.I 1).b_mono u' _ (Fin.le_last _) s
      constructor <;> simp [t] <;> linarith
  obtain ⟨x, ⟨hx, hxbox⟩, hxe⟩ := he ▸ Set.mem_image_of_mem (upperCoords 0) ht
  have t0 : ∀ c, x.2.1 c = t c := fun c => congrFun (congrArg Prod.fst hxe) ⟨c, Fin.zero_le _⟩
  have ts : x.2.2 = s := (congrArg Prod.snd hxe :)
  have hmem : _ ∈ σ.graphInf := ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  rw [hG] at hmem
  refine ⟨β, hβ, _, hmem, ?_, ?_⟩
  · show (p.1.1 0).a i x.2.2 < x.2.1 0 ∧ x.2.1 0 < (p.1.1 0).b i x.2.2
    rw [← hI]
    exact hxbox 0
  · show (p.1.1 1).a u' x.2.2 < x.2.1 1 ∧ x.2.1 1 < (p.1.1 1).b u' x.2.2
    have hlt1 := (σ.I 1).lt u' s
    rw [← hI, t0, ts]
    constructor <;> simp [t] <;> linarith

/-- Occurring does not depend on the parameter. -/
theorem occurs_spatial (p : StableNcTuple F E m k l) (S : Set (Fin m))
    (f : Fin (l' + 1) → Fin (l + 1)) {i j : Fin (k 0 + 1)} (hij : i ≤ j) {u v : Fin (k 1 + 1)}
    (huv : u ≤ v) : Occurs (p.1.spatial f) S i j u v ↔ Occurs p.1 S i j u v := by
  rw [occurs_lower p S hij huv,
    occurs_lower (⟨p.1.spatial f, p.2.spatial f⟩ : StableNcTuple F E m k l') S hij huv]
  refine exists_congr fun β => and_congr_right' ?_
  have h := p.1.hasLabel_spatial_iff (U := Set.univ) isClopen_univ hij u β f
  simpa [HasLabel] using h

/-- Occurring in selected intervals is occurring in these intervals. -/
theorem occurs_reindex (p : StableStrTuple F E 2 2 m k l)
    (g : ∀ x : Fin 2, Fin (k' x + 1) →o Fin (k x + 1)) (S : Set (Fin m)) (i j : Fin (k' 0 + 1))
    (u v : Fin (k' 1 + 1)) :
    Occurs (p.reindex g) S i j u v ↔ Occurs p S (g 0 i) (g 0 j) (g 1 u) (g 1 v) := by
  constructor
  · rintro ⟨β, hβ, z, hz, h⟩
    exact ⟨β, hβ, z, hz.1, h⟩
  · rintro ⟨β, hβ, z, hz, ⟨h0, h0'⟩, h1, h1'⟩
    refine ⟨β, hβ, z, ⟨hz, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, ⟨h0, h0'⟩, h1, h1'⟩
    · exact ⟨((p.1.1 0).a_mono _ _ ((g 0).monotone (Fin.zero_le i)) _).trans_lt h0,
        h0'.trans_le ((p.1.1 0).b_mono _ _ ((g 0).monotone (Fin.le_last j)) _)⟩
    · exact ⟨((p.1.1 1).a_mono _ _ ((g 1).monotone (Fin.zero_le u)) _).trans_lt h1,
        h1'.trans_le ((p.1.1 1).b_mono _ _ ((g 1).monotone (Fin.le_last v)) _)⟩

/-- Occurring in a union is occurring in some of the entries that go to it. -/
theorem occurs_gamma (p : StableStrTuple F E 2 2 m k l) (f : Fin (m + 1) → Fin (m' + 1))
    (S : Set (Fin m')) (i j : Fin (k 0 + 1)) (u v : Fin (k 1 + 1)) :
    Occurs (p.gamma f) S i j u v ↔
      ∃ β, (∃ β' ∈ S, f β.succ = β'.succ) ∧ Occurs p {β} i j u v := by
  constructor
  · rintro ⟨β', hβ', z, hz, h⟩
    obtain ⟨β, hf, hz⟩ := Set.mem_iUnion₂.1 hz
    exact ⟨β, ⟨β', hβ', hf⟩, β, rfl, z, hz, h⟩
  · rintro ⟨β, ⟨β', hβ', hf⟩, _, rfl, z, hz, h⟩
    exact ⟨β', hβ', z, Set.mem_iUnion₂.2 ⟨_, hf, hz⟩, h⟩

open Classical in
/-- The diagram of truth values of the cells that are empty. -/
def emptySquare (p : StableNcTuple F E m k l) (S : Set (Fin m)) :
    monotoneSquares true (k 0) (k 1) :=
  ⟨{ val := fun a b u v => decide (¬ Occurs p.1 S (a ⊓ b) (a ⊔ b) (u ⊓ v) (u ⊔ v))
     symm₁ := fun a b u v => by rw [inf_comm a b, sup_comm a b]
     symm₂ := fun a b u v => by rw [inf_comm u v, sup_comm u v]
     and₁ := fun a b c u v hab hbc => by
      simp only [inf_eq_left.2 hab, inf_eq_left.2 hbc, inf_eq_left.2 (hab.trans hbc),
        sup_eq_right.2 hab, sup_eq_right.2 hbc, sup_eq_right.2 (hab.trans hbc),
        ← Bool.decide_and, ← not_or, ← occurs_split_fst p.1 S hab hbc]
     and₂ := fun a b u v w huv hvw => by
      simp only [inf_eq_left.2 huv, inf_eq_left.2 hvw, inf_eq_left.2 (huv.trans hvw),
        sup_eq_right.2 huv, sup_eq_right.2 hvw, sup_eq_right.2 (huv.trans hvw),
        ← Bool.decide_and, ← not_or, ← occurs_split_snd p.1 S _ _ huv hvw]
     glob := fun a u v => by
      simp only [inf_idem, sup_idem]
      rw [decide_eq_decide, not_iff_not, occurs_lower p S le_rfl inf_le_sup]
      exact ⟨occurs_single p.1 S a _ _, occurs_single p.1 S a _ _⟩ },
    fun a b u v huv => by
      simp only [cond_true, inf_idem, sup_idem, inf_eq_left.2 huv, sup_eq_right.2 huv]
      rw [decide_eq_decide, not_iff_not]
      exact occurs_lower p S inf_le_sup huv⟩

open Classical in
/-- The values of the diagram. -/
theorem emptySquare_val (p : StableNcTuple F E m k l) (S : Set (Fin m)) {a b : Fin (k 0 + 1)}
    (hab : a ≤ b) {u v : Fin (k 1 + 1)} (huv : u ≤ v) :
    (emptySquare p S).1.val a b u v = decide (¬ Occurs p.1 S a b u v) := by
  show decide _ = _
  simp only [inf_eq_left.2 hab, sup_eq_right.2 hab, inf_eq_left.2 huv, sup_eq_right.2 huv]

/-- Two diagrams with the same values on ordered indices are equal. -/
theorem monotoneSquare_ext {up : Bool} {i j : ℕ} {s t : monotoneSquares up i j}
    (h : ∀ a b, a ≤ b → ∀ u v, u ≤ v → s.1.val a b u v = t.1.val a b u v) : s = t := by
  refine Subtype.ext (ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u =>
    funext fun v => ?_))
  rcases le_total a b with hab | hab <;> rcases le_total u v with huv | huv
  · exact h a b hab u v huv
  · rw [s.1.symm₂, t.1.symm₂]
    exact h a b hab v u huv
  · rw [s.1.symm₁, t.1.symm₁]
    exact h b a hab u v huv
  · rw [s.1.symm₁, s.1.symm₂, t.1.symm₁, t.1.symm₂]
    exact h b a hab v u huv

/-- The entries between two places of a chain. -/
def placesBetween (P Q : Fin (m + 1)) : Set (Fin m) := {β | P < β.succ ∧ β.succ ≤ Q}

open Classical in
/-- The chain of the truth values of the unions of consecutive entries. -/
def emptyChain (p : StableNcTuple F E m k l) : MonoidChain (monotoneSquares true (k 0) (k 1)) m :=
  ⟨fun P Q => emptySquare p (placesBetween P Q),
    fun P Q h => monotoneSquare_ext fun a b hab u v huv => by
      rw [emptySquare_val p _ hab huv]
      refine decide_eq_true ?_
      rintro ⟨β, hβ, -⟩
      exact absurd (hβ.1.trans_le hβ.2) (not_lt.2 h),
    fun P Q R hPQ hQR => monotoneSquare_ext fun a b hab u v huv => by
      show ((emptySquare p _).1.val a b u v && (emptySquare p _).1.val a b u v) = _
      rw [emptySquare_val p _ hab huv, emptySquare_val p _ hab huv, emptySquare_val p _ hab huv,
        ← Bool.decide_and]
      rw [decide_eq_decide, ← not_or, not_iff_not, ← occurs_union]
      refine iff_of_eq (congrArg (fun S => Occurs p.1 S a b u v) ?_)
      ext β
      constructor
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans hQR⟩
        · exact ⟨hPQ.trans_lt h.1, h.2⟩
      · intro h
        by_cases hQ : β.succ ≤ Q
        · exact Or.inl ⟨h.1, hQ⟩
        · exact Or.inr ⟨not_le.1 hQ, h.2⟩⟩

open Classical in
/-- An entry of a product of diagrams is `true` exactly when all entries are. -/
theorem prod_val {ι : Type} (s : Finset ι) {i j : ℕ} (f : ι → monotoneSquares true i j) (a b u v) :
    (∏ x ∈ s, f x).1.val a b u v = decide (∀ x ∈ s, (f x).1.val a b u v = true) := by
  induction s using Finset.induction_on with
  | empty => simp [ZeroLineSquare.one_val]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Submonoid.coe_mul, ZeroLineSquare.mul_val, ih]
    simp [Bool.decide_and]

open Classical in
/-- The truth values of unions of entries are the products of those of the entries. -/
theorem emptyChain_gamma (p : StableNcTuple F E m k l) (f : Fin (m + 1) → Fin (m' + 1)) :
    emptyChain (⟨p.1.gamma f, p.2.gamma f⟩ : StableNcTuple F E m' k l) =
      MonoidChain.push f (emptyChain p) := by
  refine Subtype.ext (funext fun P => funext fun Q => monotoneSquare_ext fun a b hab u v huv => ?_)
  refine Eq.trans (emptySquare_val _ _ hab huv) ?_
  rw [MonoidChain.push_apply, prod_val, decide_eq_decide, occurs_gamma]
  have hone : ∀ β : Fin m, placesBetween β.castSucc β.succ = {β} := fun β => Set.ext fun γ => by
    simp [placesBetween, Fin.castSucc_lt_succ_iff, le_antisymm_iff, and_comm]
  have hval : ∀ β : Fin m, ((emptyChain p).1 β.castSucc β.succ).1.val a b u v = true ↔
      ¬ Occurs p.1 {β} a b u v := fun β => by
    show (emptySquare p _).1.val a b u v = true ↔ _
    rw [emptySquare_val p _ hab huv, hone, decide_eq_true_iff]
  constructor
  · intro h β _
    by_cases hc : P < f β.succ ∧ f β.succ ≤ Q
    · rw [if_pos hc]
      refine (hval β).2 fun ho => h ⟨β, ?_, ho⟩
      obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hc.1)
      exact ⟨β', show P < β'.succ ∧ β'.succ ≤ Q by rw [hβ']; exact hc, hβ'.symm⟩
    · rw [if_neg hc]
      rfl
  · rintro h ⟨β, ⟨β', hβ', hf⟩, ho⟩
    have := h β (Finset.mem_univ _)
    rw [if_pos (show P < f β.succ ∧ f β.succ ≤ Q by rw [hf]; exact hβ')] at this
    exact (hval β).1 this ho

variable (F E) in
/-- Recording where the surfaces are empty, as a map of `Γ`-objects. -/
def emptinessTrans : PBordStrNcGamma F E ⟶ monotoneSquareGamma true where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableNcTuple F E m (fun i => (K.unop i).len) L.unop.len =>
            emptyChain p
          naturality := fun L L' e => by
            ext p
            refine Subtype.ext (funext fun P => funext fun Q => monotoneSquare_ext
              fun a b hab u v huv => ?_)
            refine Eq.trans (emptySquare_val _ _ hab huv)
              (Eq.trans ?_ (emptySquare_val p _ hab huv).symm)
            rw [decide_eq_decide, not_iff_not]
            exact occurs_spatial p _ e.unop.toOrderHom hab huv }
      naturality := fun K K' g => by
        ext L p
        refine Subtype.ext (funext fun P => funext fun Q => monotoneSquare_ext
          fun a b hab u v huv => ?_)
        refine Eq.trans (emptySquare_val _ _ hab huv) (Eq.trans ?_
          (emptySquare_val p _ ((g.unop 0).toOrderHom.monotone hab)
            ((g.unop 1).toOrderHom.monotone huv)).symm)
        rw [decide_eq_decide, not_iff_not]
        exact occurs_reindex p.1 (fun i => (g.unop i).toOrderHom) _ a b u v }
  naturality m m' f := by
    ext K L p
    exact emptyChain_gamma p f.hom.toFun

end CobordismProgram
