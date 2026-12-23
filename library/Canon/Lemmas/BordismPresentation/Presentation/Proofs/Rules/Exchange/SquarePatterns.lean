/-
Squares over every pattern of components from squares on leading components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOver
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover

/-!
# The seven patterns

Finitely many points in different components of a surface lie in the leading components of a
standard one, in a given order.  Two unordered pairs of components, up to their order, have one
of seven patterns: two loops at one or at two components, a loop and an edge which meet or do
not, two edges side by side, in a chain or apart.  So squares over these patterns on leading
components give squares over every two pairs.

## Main definitions

* `BordismPresentation.StandardPiece.InPlace`: the points of the component at a place.
* `BordismPresentation.StandardPiece.HasLeadingSquares`: squares over a pattern of places.

## Main results

* `BordismPresentation.StandardPiece.exists_inPlace`: given components made leading.
* `BordismPresentation.StandardPiece.hasSquareOver_of_patterns`: the reduction.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u

namespace BordismPresentation.StandardPiece

open Generation Surgery

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))

/-- The point `z` of a standard value lies in the component with `k` components before it. -/
def InPlace : ℕ → ∀ hs : List ℕ, (closedValue φ₀ hs).carrier → Prop
  | _, [], _ => False
  | 0, a :: hs, z => ∃ w, glueL (componentValue φ₀ a) (closedValue φ₀ hs) w = z
  | k + 1, a :: hs, z => ∃ y, InPlace k hs y ∧
      glueR (componentValue φ₀ a) (closedValue φ₀ hs) y = z

variable {φ₀}

/-- Points at one place lie in one component. -/
theorem InPlace.mem_connectedComponent
    (hconn : ∀ a, PreconnectedSpace (componentValue φ₀ a).carrier) :
    ∀ {k : ℕ} {hs : List ℕ} {z z' : (closedValue φ₀ hs).carrier},
      InPlace φ₀ k hs z → InPlace φ₀ k hs z' → z' ∈ connectedComponent z
  | k, [], _, _, h, _ => by cases k <;> exact h.elim
  | 0, a :: hs, _, _, ⟨w, e⟩, ⟨w', e'⟩ => by
    subst e e'
    have := hconn a
    exact (isPreconnected_range
      (isGluing_glueL_glueR (componentValue φ₀ a) (closedValue φ₀ hs)).continuous_left
        ).subset_connectedComponent ⟨w, rfl⟩ ⟨w', rfl⟩
  | k + 1, a :: hs, _, _, ⟨y, hy, e⟩, ⟨y', hy', e'⟩ => by
    subst e e'
    exact (isGluing_glueL_glueR _ _).continuous_right.image_connectedComponent_subset y
      ⟨y', InPlace.mem_connectedComponent hconn hy hy', rfl⟩

/-- **Given components made leading.** -/
theorem exists_inPlace (hconn : ∀ a, PreconnectedSpace (componentValue φ₀ a).carrier) :
    ∀ {n : ℕ} (hs₀ : List ℕ) (pts : Fin n → (closedValue φ₀ hs₀).carrier),
      (∀ i j, pts j ∈ connectedComponent (pts i) → i = j) →
      ∃ (hs : List ℕ) (q : CollarDiffeo (closedValue φ₀ hs) (closedValue φ₀ hs₀)),
        n ≤ hs.length ∧ ∀ i : Fin n, ∃ z, InPlace φ₀ i hs z ∧ q z = pts i
  | 0, hs₀, _, _ => ⟨hs₀, CollarDiffeo.refl _, Nat.zero_le _, fun i => i.elim0⟩
  | n + 1, hs₀, pts, hd => by
    obtain ⟨a, rest, q, w, hw⟩ := exists_first φ₀ hs₀ (pts 0)
    have hs : ∀ i : Fin n, ∃ y, q (glueR (componentValue φ₀ a) (closedValue φ₀ rest) y) =
        pts i.succ := fun i => by
      obtain ⟨z, hz⟩ : ∃ z, q z = pts i.succ := ⟨q.symm (pts i.succ), q.apply_symm_apply _⟩
      rcases glue_cases (componentValue φ₀ a) (closedValue φ₀ rest) z with ⟨v, rfl⟩ | ⟨y, rfl⟩
      · refine absurd (hd 0 i.succ ?_) (Fin.succ_ne_zero i).symm
        rw [← hz, ← hw]
        have := hconn a
        exact (isPreconnected_range (q.toDiffeomorph.continuous.comp
          (isGluing_glueL_glueR (componentValue φ₀ a) (closedValue φ₀ rest)).continuous_left)
          ).subset_connectedComponent ⟨w, rfl⟩ ⟨v, rfl⟩
      · exact ⟨y, hz⟩
    choose y hy using hs
    obtain ⟨hs', r, hl, hr⟩ := exists_inPlace hconn rest y fun i j h =>
      Fin.succ_injective _ (hd i.succ j.succ (by
        rw [← hy i, ← hy j]
        exact (q.toDiffeomorph.continuous.comp
          (isGluing_glueL_glueR (componentValue φ₀ a) (closedValue φ₀ rest)).continuous_right
            ).image_connectedComponent_subset (y i) ⟨y j, h, rfl⟩))
    refine ⟨a :: hs', (glueDiffeo (CollarDiffeo.refl (componentValue φ₀ a)) r).trans q,
      Nat.succ_le_succ hl, fun i => ?_⟩
    induction i using Fin.cases with
    | zero =>
      refine ⟨_, ⟨w, rfl⟩, ?_⟩
      exact (CollarDiffeo.trans_apply _ _ _).trans
        ((congrArg (fun z => q z) (glueDiffeo_glueL _ r w)).trans hw)
    | succ i =>
      obtain ⟨z, hz, hzy⟩ := hr i
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      exact (CollarDiffeo.trans_apply _ _ _).trans ((congrArg (fun z => q z)
        ((glueDiffeo_glueR _ r z).trans (congrArg _ hzy))).trans (hy i))

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  (S : StandardPieces D Z)

variable (φ₀) in
/-- Squares over the pairs `π` and `κ` of places, on all standard surfaces with `n` components or
more. -/
def HasLeadingSquares (n : ℕ) (π κ : Bool → ℕ) : Prop :=
  ∀ (hs : List ℕ), n ≤ hs.length → ∀ P Q : Bool → (closedValue φ₀ hs).carrier,
    (∀ i, InPlace φ₀ (π i) hs (P i)) → (∀ i, InPlace φ₀ (κ i) hs (Q i)) →
      HasSquareOver S (fun i => surfaceEquiv (closedValue φ₀ hs) (P i))
        fun i => surfaceEquiv (closedValue φ₀ hs) (Q i)

variable {S} (hconn : ∀ a, PreconnectedSpace (componentValue φ₀ a).carrier)
  (hcover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ)
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ hs).carrier),
    L.orientation.Preserves (standardSurface φ₀ hs).orientation f)
  {K : ClosedOrientedManifold 2} {p q : Bool → K.carrier}

include hconn hcover

/-- A pattern realised by representatives in different components. -/
theorem hasSquareOver_of_pattern {n : ℕ} {π κ : Bool → Fin n}
    (h : HasLeadingSquares φ₀ S n (fun i => π i) fun i => κ i) (r : Fin n → K.carrier)
    (hr : ∀ i j, r j ∈ connectedComponent (r i) → i = j)
    (hp : ∀ i, p i ∈ connectedComponent (r (π i))) (hq : ∀ i, q i ∈ connectedComponent (r (κ i))) :
    HasSquareOver S p q := by
  obtain ⟨hs₀, e, he⟩ := hcover K
  let e₀ : K.carrier → (closedValue φ₀ hs₀).carrier :=
    fun z => (surfaceEquiv (closedValue φ₀ hs₀)).symm (e z)
  have hinj : ∀ z z', e₀ z' ∈ connectedComponent (e₀ z) → z' ∈ connectedComponent z :=
    fun z z' h' => by
      have h'' := (e.symm.continuous.comp (surfaceEquiv (closedValue φ₀ hs₀)).continuous
        ).image_connectedComponent_subset (e₀ z) ⟨e₀ z', h', rfl⟩
      simpa [e₀] using h''
  obtain ⟨hs, t, hl, ht⟩ := exists_inPlace hconn hs₀ (fun i => e₀ (r i))
    fun i j h' => hr i j (hinj _ _ h')
  choose P hP hPr using ht
  have hT : (standardSurface φ₀ hs).orientation.Preserves (standardSurface φ₀ hs₀).orientation
      (surfaceDiffeo t) := preserves_surfaceDiffeo t
  let f := e.trans (surfaceDiffeo t).symm
  have hf : K.orientation.Preserves (standardSurface φ₀ hs).orientation f :=
    preserves_trans he (preserves_symm _ hT)
  refine HasSquareOver.of_diffeomorph f hf ?_
  have key : ∀ (x : K.carrier) (i : Fin n), x ∈ connectedComponent (r i) →
      f x ∈ connectedComponent (surfaceEquiv (closedValue φ₀ hs) (P i)) := fun x i hx => by
    have hri : f (r i) = surfaceEquiv (closedValue φ₀ hs) (P i) := by
      apply (surfaceDiffeo t).injective
      show surfaceDiffeo t ((surfaceDiffeo t).symm (e (r i))) = _
      rw [Diffeomorph.apply_symm_apply]
      simp [surfaceDiffeo, hPr i, e₀]
    exact hri ▸ f.continuous.image_connectedComponent_subset (r i) ⟨x, hx, rfl⟩
  refine (h hs hl (fun i => P (π i)) (fun i => P (κ i)) (fun i => hP _) fun i => hP _).congr
    (fun z => exists_congr fun i => ?_) fun z => exists_congr fun i => ?_
  · rw [connectedComponent_eq (key _ _ (hp i))]
  · rw [connectedComponent_eq (key _ _ (hq i))]

omit hconn hcover in
/-- A pair may be turned over. -/
theorem hasSquareOver_flip (h : HasSquareOver S (fun i => p (!i)) q) : HasSquareOver S p q :=
  h.congr (fun z => ⟨fun ⟨i, hi⟩ => ⟨!i, hi⟩, fun ⟨i, hi⟩ => ⟨!i, by simpa using hi⟩⟩)
    fun _ => Iff.rfl

/-- **The reduction**: the seven patterns give squares over all pairs. -/
theorem hasSquareOver_of_patterns
    (h₁ : HasLeadingSquares φ₀ S 1 (fun _ => 0) fun _ => 0)
    (h₂ : HasLeadingSquares φ₀ S 2 (fun _ => 0) fun _ => 1)
    (h₃ : HasLeadingSquares φ₀ S 2 (fun _ => 0) fun i => if i then 1 else 0)
    (h₄ : HasLeadingSquares φ₀ S 3 (fun _ => 0) fun i => if i then 2 else 1)
    (h₅ : HasLeadingSquares φ₀ S 2 (fun i => if i then 1 else 0) fun i => if i then 1 else 0)
    (h₆ : HasLeadingSquares φ₀ S 3 (fun i => if i then 1 else 0) fun i => if i then 2 else 1)
    (h₇ : HasLeadingSquares φ₀ S 4 (fun i => if i then 1 else 0) fun i => if i then 3 else 2)
    (p q : Bool → K.carrier) : HasSquareOver S p q := by
  classical
  have loop : ∀ p q : Bool → K.carrier, p true ∈ connectedComponent (p false) →
      HasSquareOver S p q := fun p q hp => by
    have hp' : ∀ i, p i ∈ connectedComponent (p false) := by
      rintro (_ | _)
      exacts [mem_connectedComponent, hp]
    by_cases hq : q true ∈ connectedComponent (q false)
    · have hq' : ∀ i, q i ∈ connectedComponent (q false) := by
        rintro (_ | _)
        exacts [mem_connectedComponent, hq]
      by_cases hpq : q false ∈ connectedComponent (p false)
      · exact hasSquareOver_of_pattern hconn hcover (π := fun _ => (0 : Fin 1))
          (κ := fun _ => 0) h₁ ![p false] (fun i j _ => Subsingleton.elim i j) hp'
          fun i => connectedComponent_eq hpq ▸ hq' i
      · exact hasSquareOver_of_pattern hconn hcover (π := fun _ => (0 : Fin 2))
          (κ := fun _ => 1) h₂ ![p false, q false] (by
            intro i j h
            fin_cases i <;> fin_cases j <;>
              simp_all [connectedComponent_eq_iff_mem.symm, eq_comm]) hp' hq'
    · have meet : ∀ q : Bool → K.carrier, q false ∈ connectedComponent (p false) →
          q true ∉ connectedComponent (q false) → HasSquareOver S p q := fun q h0 hq => by
        refine hasSquareOver_of_pattern hconn hcover (π := fun _ => (0 : Fin 2))
          (κ := fun i => if i then 1 else 0) (fun hs hl P Q hP hQ => h₃ hs hl P Q hP ?_)
          ![p false, q true] ?_ hp' ?_
        · exact fun | false => hQ false | true => hQ true
        · intro i j h
          fin_cases i <;> fin_cases j <;>
            simp_all [connectedComponent_eq_iff_mem.symm, eq_comm]
        · rintro (_ | _) <;> simp [h0, mem_connectedComponent]
      by_cases h0 : q false ∈ connectedComponent (p false)
      · exact meet q h0 hq
      by_cases h1 : q true ∈ connectedComponent (p false)
      · refine (hasSquareOver_flip (p := q) (q := p) ?_).symm
        exact (meet (fun i => q (!i)) h1 fun h => hq (by
          simp only [Bool.not_false, Bool.not_true] at h
          exact connectedComponent_eq h ▸ mem_connectedComponent)).symm
      refine hasSquareOver_of_pattern hconn hcover (π := fun _ => (0 : Fin 3))
        (κ := fun i => if i then 2 else 1) (fun hs hl P Q hP hQ => h₄ hs hl P Q hP ?_)
        ![p false, q false, q true] ?_ hp' ?_
      · exact fun | false => hQ false | true => hQ true
      · intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [connectedComponent_eq_iff_mem.symm, eq_comm]
      · rintro (_ | _) <;> simp [mem_connectedComponent]
  by_cases hp : p true ∈ connectedComponent (p false)
  · exact loop p q hp
  by_cases hq : q true ∈ connectedComponent (q false)
  · exact (loop q p hq).symm
  have swapped : ∀ {f : Bool → K.carrier}, f true ∉ connectedComponent (f false) →
      f (!true) ∉ connectedComponent (f (!false)) := fun {f} hf h =>
    hf (connectedComponent_eq h ▸ mem_connectedComponent)
  have chain : ∀ p q : Bool → K.carrier, p true ∉ connectedComponent (p false) →
      q true ∉ connectedComponent (q false) → q false ∈ connectedComponent (p true) →
      q true ∉ connectedComponent (p false) → HasSquareOver S p q := fun p q hp hq h hn => by
    refine hasSquareOver_of_pattern hconn hcover (π := fun i => if i then 1 else (0 : Fin 3))
      (κ := fun i => if i then 2 else 1) (fun hs hl P Q hP hQ => h₆ hs hl P Q ?_ ?_)
      ![p false, p true, q true] ?_ ?_ ?_
    · exact fun | false => hP false | true => hP true
    · exact fun | false => hQ false | true => hQ true
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp_all [connectedComponent_eq_iff_mem.symm, eq_comm]
    · rintro (_ | _) <;> simp [mem_connectedComponent]
    · rintro (_ | _) <;> simp [h, mem_connectedComponent]
  have parallel : ∀ q : Bool → K.carrier, q false ∈ connectedComponent (p false) →
      q true ∈ connectedComponent (p true) → HasSquareOver S p q := fun q h0 h1 => by
    refine hasSquareOver_of_pattern hconn hcover (π := fun i => if i then 1 else (0 : Fin 2))
      (κ := fun i => if i then 1 else 0) (fun hs hl P Q hP hQ => h₅ hs hl P Q ?_ ?_)
      ![p false, p true] ?_ ?_ ?_
    · exact fun | false => hP false | true => hP true
    · exact fun | false => hQ false | true => hQ true
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp_all [connectedComponent_eq_iff_mem.symm, eq_comm]
    · rintro (_ | _) <;> simp [mem_connectedComponent]
    · rintro (_ | _) <;> simp [h0, h1]
  by_cases a : q false ∈ connectedComponent (p true)
  · by_cases b : q true ∈ connectedComponent (p false)
    · exact (hasSquareOver_flip (parallel (fun i => q (!i)) b a).symm).symm
    · exact chain p q hp hq a b
  by_cases b : q true ∈ connectedComponent (p true)
  · by_cases c : q false ∈ connectedComponent (p false)
    · exact parallel q c b
    · exact (hasSquareOver_flip (chain p (fun i => q (!i)) hp (swapped hq) b c).symm).symm
  by_cases c : q false ∈ connectedComponent (p false)
  · exact hasSquareOver_flip (chain (fun i => p (!i)) q (swapped hp) hq c b)
  by_cases d : q true ∈ connectedComponent (p false)
  · exact hasSquareOver_flip (hasSquareOver_flip
      (chain (fun i => p (!i)) (fun i => q (!i)) (swapped hp) (swapped hq) d a).symm).symm
  refine hasSquareOver_of_pattern hconn hcover (π := fun i => if i then 1 else (0 : Fin 4))
    (κ := fun i => if i then 3 else 2) (fun hs hl P Q hP hQ => h₇ hs hl P Q ?_ ?_)
    ![p false, p true, q false, q true] ?_ ?_ ?_
  · exact fun | false => hP false | true => hP true
  · exact fun | false => hQ false | true => hQ true
  · intro i j h'
    fin_cases i <;> fin_cases j <;> simp_all [connectedComponent_eq_iff_mem.symm, eq_comm]
  · rintro (_ | _) <;> simp [mem_connectedComponent]
  · rintro (_ | _) <;> simp [mem_connectedComponent]

end BordismPresentation.StandardPiece
