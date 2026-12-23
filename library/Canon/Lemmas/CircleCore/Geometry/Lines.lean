import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.Higher.IntervalPair

/-!
# Lines that avoid a bordism

A bordism is cut along lines, the cuts in the first direction. Where it avoids all lines, these can
be moved, as long as no line meets the bordism or changes sides.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Avoids`: the points of a bordism lie between lines.
* `AdditionalLemmas.CircleCore.exists_withLines`: the bordism with other lines.
-/

open HigherBord Bundle Set

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {X F : Type} {E : X → Type} {r n d a a' l l' : ℕ}

/-- The points `z` lie between lines: after those with `side j = 0` and before those with
`side j = 1`. -/
def Avoids (J : IntSimplex a l) (side : Fin (a + 1) →o Fin 2) (G : Set (GraphInf F E (d + 1) l)) :
    Prop :=
  ∀ z ∈ G, ∀ j, (side j = 0 → J.b j z.1.1.2.2 < z.1.1.2.1 0) ∧
    (side j = 1 → z.1.1.2.1 0 < J.a j z.1.1.2.2)

namespace Avoids

variable {J J' : IntSimplex a l} {side : Fin (a + 1) →o Fin 2} {G G' : Set (GraphInf F E (d + 1) l)}

theorem mono (h : Avoids J side G) (hG : G' ⊆ G) : Avoids J side G' := fun z hz => h z (hG hz)

theorem spatial (h : Avoids J side G) (f : Fin (l' + 1) → Fin (l + 1)) :
    Avoids (J.spatial f) side (GraphInf.map f ⁻¹' G) := fun _ hz => h _ hz

theorem reindex (h : Avoids J side G) (g : Fin (a' + 1) →o Fin (a + 1)) :
    Avoids (J.reindex g) (side.comp g) G := fun z hz j => h z hz (g j)

/-- Lines that move between two positions avoid the bordism on the way. -/
theorem conv (h : Avoids J side G) (h' : Avoids J' side G) (c : Fin (l + 1) → ℝ) :
    Avoids (IntSimplex.conv c J J') side G := fun z hz j => by
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c z.1.1.2.2)
  have h1 := Real.smoothTransition.le_one (ExtSimplex.affine c z.1.1.2.2)
  set w := Real.smoothTransition (ExtSimplex.affine c z.1.1.2.2)
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have e := (h z hz j).1 hj
    have e' := (h' z hz j).1 hj
    change (1 - w) * J.b j _ + w * J'.b j _ < _
    rcases h0.eq_or_lt with hw | hw
    · simpa [← hw] using e
    · nlinarith
  · have e := (h z hz j).2 hj
    have e' := (h' z hz j).2 hj
    change _ < (1 - w) * J.a j _ + w * J'.a j _
    rcases h0.eq_or_lt with hw | hw
    · simpa [← hw] using e
    · nlinarith

/-- The sides of the lines are determined by a point. -/
theorem side_eq {side' : Fin (a + 1) →o Fin 2} (h : Avoids J side G) (h' : Avoids J side' G')
    {z} (hz : z ∈ G) (hz' : z ∈ G') : side = side' := by
  refine OrderHom.ext _ _ (funext fun j => ?_)
  have e := h z hz j
  have e' := h' z hz' j
  have hab := J.lt j z.1.1.2.2
  generalize side j = i, side' j = i' at e e'
  fin_cases i <;> fin_cases i'
  · rfl
  · exact absurd ((e.1 rfl).trans (e'.2 rfl)) hab.not_gt
  · exact absurd ((e'.1 rfl).trans (e.2 rfl)) hab.not_gt
  · rfl

/-- A point of the bordism lies between two lines if these are on different sides. -/
theorem lt_and_lt_iff (h : Avoids J side G) {z} (hz : z ∈ G) (i j : Fin (a + 1)) :
    J.a i z.1.1.2.2 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < J.b j z.1.1.2.2 ↔ side i = 0 ∧ side j = 1 := by
  have e := h z hz i
  have e' := h z hz j
  constructor
  · rintro ⟨h₁, h₂⟩
    generalize side i = s at e ⊢
    generalize side j = s' at e' ⊢
    fin_cases s <;> fin_cases s'
    · exact absurd (e'.1 rfl) h₂.not_gt
    · exact ⟨rfl, rfl⟩
    · exact absurd (e.2 rfl) h₁.not_gt
    · exact absurd (e.2 rfl) h₁.not_gt
  · rintro ⟨h₁, h₂⟩
    exact ⟨(J.lt _ _).trans (e.1 h₁), (e'.2 h₂).trans (J.lt _ _)⟩

end Avoids

variable {k k' : Fin (d + 1) → ℕ}

/-- Cuts with other lines. -/
def withLines (I : ∀ i, IntSimplex (k i) l) (J : IntSimplex (k 0) l) :
    ∀ i, IntSimplex (k i) l :=
  Fin.cases J fun i => I i.succ

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The end points of the lines of a structured simplex that avoids them. -/
theorem avoids_iff {J : IntSimplex a l} {side : Fin (a + 1) →o Fin 2}
    {σ : StrSimplex F E r n (d + 1) k l} : Avoids J side σ.graphInf ↔ ∀ x ∈ σ.M, ∀ j,
      (side j = 0 → J.b j x.2.2 < x.2.1 0) ∧ (side j = 1 → x.2.1 0 < J.a j x.2.2) := by
  refine ⟨fun h x hx => h _ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, ?_⟩
  rintro h _ ⟨q, rfl⟩
  exact h q.1.1 q.2.1

/-- **Lines can be moved** where the bordism avoids them. -/
theorem exists_withLines (σ : StrSimplex F E r n (d + 1) k l) {J : IntSimplex (k 0) l}
    {side : Fin (k 0 + 1) →o Fin 2} (h : Avoids (σ.I 0) side σ.graphInf)
    (h' : Avoids J side σ.graphInf) :
    ∃ τ : StrSimplex F E r n (d + 1) k l, τ.I = withLines σ.I J ∧ τ.graphInf = σ.graphInf := by
  rw [avoids_iff] at h h'
  have hs (x) (hx : x ∈ σ.M) : side 0 = 0 ∧ side (Fin.last _) = 1 := by
    have hb := σ.subset_box x hx 0
    have e := h x hx 0
    have e' := h x hx (Fin.last _)
    generalize side 0 = i at e ⊢
    generalize side (Fin.last _) = i' at e' ⊢
    fin_cases i <;> fin_cases i'
    · exact absurd (e'.1 rfl) hb.2.not_gt
    · exact ⟨rfl, rfl⟩
    · exact absurd (e.2 rfl) hb.1.not_gt
    · exact absurd (e.2 rfl) hb.1.not_gt
  have hcl (x) (hx : x ∈ closure σ.M) (hbox : x.2 ∈ boxFamily (withLines σ.I J)) : x ∈ σ.M := by
    refine σ.isClosed x hx (Fin.cases ?_ fun i => hbox i.succ)
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
    obtain ⟨h0, h1⟩ := hs y hy
    have hx0 : x ∈ {x : Total r (d + 1) l | (σ.I 0).b 0 x.2.2 ≤ x.2.1 0} :=
      closure_minimal (fun z hz => ((h z hz 0).1 h0).le) (isClosed_le
        (((σ.I 0).continuous_b 0).comp (continuous_snd.comp continuous_snd))
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))) hx
    have hx1 : x ∈ {x : Total r (d + 1) l | x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2} :=
      closure_minimal (fun z hz => ((h z hz _).2 h1).le) (isClosed_le
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))
        (((σ.I 0).continuous_a _).comp (continuous_snd.comp continuous_snd))) hx
    exact ⟨((σ.I 0).lt 0 _).trans_le hx0, hx1.trans_lt ((σ.I 0).lt _ _)⟩
  refine ⟨{ σ with
    I := withLines σ.I J
    subset_box := fun x hx => Fin.cases ⟨?_, ?_⟩ fun i => σ.subset_box x hx i.succ
    isClosed := hcl
    proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded σ.isBounded hcl hK hKc
    cut_submersive := Fin.cases (fun j x hx h0 h1 => ?_) fun i j x hx h0 h1 =>
      σ.cut_submersive i.succ j x hx h0 h1 }, rfl, rfl⟩
  · exact (J.lt 0 _).trans ((h' x hx 0).1 (hs x hx).1)
  · exact ((h' x hx _).2 (hs x hx).2).trans (J.lt _ _)
  · have e := h' x hx j
    generalize side j = i at e
    fin_cases i
    · exact absurd (e.1 rfl) (not_lt.2 h1)
    · exact absurd (e.2 rfl) (not_lt.2 h0)

end AdditionalLemmas.CircleCore

end
