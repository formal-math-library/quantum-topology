import Canon.CobordismGeneral.Values.Proofs.Exchange.FibreComplete
import Canon.CobordismGeneral.Values.Proofs.Exchange.Words.Line
import Canon.CobordismGeneral.Values.Proofs.Exchange.WordsOfChain

/-!
# Points over all chains of words, from two edges

Two edges of the line of the first direction, back and forth between two objects, extend to
simplices reading every alternating word, each word being the face of the next at either end.
Their faces at the cuts of chains are points of the fibres over all chains, natural in the chains.

## Main results

* `CobordismGeneral.Exchange.exists_windows`: simplices reading the alternating words.
* `CobordismGeneral.Exchange.exists_wordPoints_of_edges`: word points with the given edges.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow

noncomputable section

namespace CobordismGeneral.Exchange

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The points of the line at a level. -/
abbrev linePoint (X : NUpleSimplicialSpace.{0} 3) (n : ℕ) : Type :=
  ((line X).obj (op ⦋n⦌)) _⦋0⦌

/-- An operator of the line on points. -/
abbrev lineAt {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (z : linePoint X n) : linePoint X k :=
  ((line X).map θ.op).app _ z

/-- Operators of the line compose. -/
theorem lineAt_comp {n k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (η : ⦋k⦌ ⟶ ⦋n⦌) (z : linePoint X n) :
    lineAt θ (lineAt η z) = lineAt (θ ≫ η) z := by
  change _ = ((line X).map (η.op ≫ θ.op)).app _ z
  rw [(line X).map_comp]
  rfl

/-- The identity operator of the line. -/
theorem lineAt_id {n : ℕ} (z : linePoint X n) : lineAt (𝟙 ⦋n⦌) z = z := by
  change ((line X).map (𝟙 _)).app _ z = z
  rw [(line X).map_id]
  rfl

/-- **Windows.** Two edges back and forth between two objects extend to simplices of every
length, each word having the shorter ones as its outer faces. -/
theorem exists_windows (hF : Canon.IsInjectivelyFibrant X)
    (hS : IsNUpleSegal X) (v : Bool → linePoint X 0)
    (e : Bool → linePoint X 1) (h₁ : ∀ s, lineAt (SimplexCategory.δ 1) (e s) = v s)
    (h₀ : ∀ s, lineAt (SimplexCategory.δ 0) (e s) = v (!s)) :
    ∃ σ : ∀ n, Bool → linePoint X n, σ 0 = v ∧ σ 1 = e ∧
      ∀ n s, lineAt (SimplexCategory.δ (Fin.last (n + 1))) (σ (n + 1) s) = σ n s ∧
        lineAt (SimplexCategory.δ 0) (σ (n + 1) s) = σ n (!s) := by
  let P (n : ℕ) (p : (Bool → linePoint X n) × (Bool → linePoint X (n + 1))) : Prop :=
    ∀ s, lineAt (SimplexCategory.δ (Fin.last (n + 1))) (p.2 s) = p.1 s ∧
      lineAt (SimplexCategory.δ 0) (p.2 s) = p.1 (!s)
  have step : ∀ n (p : {p // P n p}) (s : Bool), ∃ ρ : linePoint X (n + 2),
      lineAt (SimplexCategory.δ (Fin.last (n + 2))) ρ = p.1.2 s ∧
        lineAt (SimplexCategory.δ 0) ρ = p.1.2 (!s) := fun n p s =>
    exists_outer_faces hF hS _ _ ((p.2 s).2.trans (p.2 (!s)).1.symm)
  choose ρ hρ₁ hρ₀ using step
  let seq : ∀ n, {p // P n p} := fun n =>
    n.rec ⟨(v, e), fun s => ⟨h₁ s, h₀ s⟩⟩
      fun n p => ⟨(p.1.2, ρ n p), fun s => ⟨hρ₁ n p s, hρ₀ n p s⟩⟩
  exact ⟨fun n => (seq n).1.1, rfl, rfl, fun n => (seq n).2⟩

section Faces

variable {σ : ∀ n, Bool → linePoint X n}
  (hσ : ∀ n s, lineAt (SimplexCategory.δ (Fin.last (n + 1))) (σ (n + 1) s) = σ n s ∧
    lineAt (SimplexCategory.δ 0) (σ (n + 1) s) = σ n (!s))

include hσ

/-- A consecutive part of a window is a window. -/
theorem window_part (n : ℕ) {k : ℕ} (s : Bool) (a : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌)
    (h : ∀ i : Fin (k + 1), (θ.toOrderHom i : ℕ) = a + i) :
    lineAt θ (σ n s) = σ k (s ^^ a.bodd) := by
  induction n generalizing k s a with
  | zero =>
    have hk : a + k = 0 := by
      have h' : (θ.toOrderHom (Fin.last k) : ℕ) < 0 + 1 := (θ.toOrderHom (Fin.last k)).isLt
      have := h (Fin.last k)
      simp at *
      omega
    obtain rfl : k = 0 := by omega
    obtain rfl : a = 0 := by omega
    rw [Subsingleton.elim θ (𝟙 _), lineAt_id]
    simp
  | succ n ih =>
    have hk : a + k ≤ n + 1 := by
      have h' : (θ.toOrderHom (Fin.last k) : ℕ) < n + 1 + 1 := (θ.toOrderHom (Fin.last k)).isLt
      have := h (Fin.last k)
      simp at *
      omega
    by_cases hk' : a + k ≤ n
    · let θ' : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
        ⟨fun i : Fin (k + 1) => (⟨a + (i : ℕ), by omega⟩ : Fin (n + 1)),
          fun i j hij => Fin.mk_le_mk.2 (Nat.add_le_add_left hij a)⟩
      have e : θ = θ' ≫ SimplexCategory.δ (Fin.last (n + 1)) := by
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
        change (θ.toOrderHom i : ℕ) = ((Fin.last (n + 1)).succAbove (θ'.toOrderHom i)).val
        rw [h i, Fin.succAbove_last]
        rfl
      rw [e, ← lineAt_comp, (hσ n s).1]
      exact ih s a θ' fun _ => rfl
    · by_cases ha : a = 0
      · subst ha
        obtain rfl : k = n + 1 := by omega
        have e : θ = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i => Fin.ext ((h i).trans (Nat.zero_add _))))
        rw [e, lineAt_id]
        simp
      · let θ' : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
          ⟨fun i : Fin (k + 1) => (⟨a - 1 + (i : ℕ), by omega⟩ : Fin (n + 1)),
            fun i j hij => Fin.mk_le_mk.2 (Nat.add_le_add_left hij (a - 1))⟩
        have e : θ = θ' ≫ SimplexCategory.δ 0 := by
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
          change (θ.toOrderHom i : ℕ) = ((0 : Fin (n + 2)).succAbove (θ'.toOrderHom i)).val
          rw [h i, Fin.succAbove_zero, Fin.val_succ]
          change a + (i : ℕ) = a - 1 + (i : ℕ) + 1
          omega
        rw [e, ← lineAt_comp, (hσ n s).2, ih (!s) (a - 1) θ' fun _ => rfl]
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        simp [Nat.bodd_succ]

end Faces

/-- The place of a cut of a chain in the word of the chain. -/
abbrev cutPlace {k : ℕ} (p : ComposableArrows WordEnd k) (i : Fin (k + 1)) : ℕ :=
  (p.map (homOfLE (Fin.zero_le i))).1

/-- The places of two cuts differ by the word between them. -/
theorem cutPlace_add {k : ℕ} (p : ComposableArrows WordEnd k) {i j : Fin (k + 1)} (h : i ≤ j) :
    cutPlace p i + (p.map (homOfLE h)).1 = cutPlace p j :=
  (congrArg Subtype.val
    ((p.map_comp (homOfLE (Fin.zero_le i)) (homOfLE h)).symm.trans
      (congrArg p.map (Subsingleton.elim _ _))) :)

/-- The cuts as places in the word. -/
def cutMap {k : ℕ} (p : ComposableArrows WordEnd k) : ⦋k⦌ ⟶ ⦋cutPlace p (Fin.last k)⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin (k + 1) => (⟨cutPlace p i, by
      have := cutPlace_add p (Fin.le_last i)
      omega⟩ : Fin (cutPlace p (Fin.last k) + 1)),
    fun i j h => Fin.mk_le_mk.2 (by
      have := cutPlace_add p h
      omega)⟩

/-- The end at a cut is known from the first end and the place. -/
theorem obj_eq_xor {k : ℕ} (p : ComposableArrows WordEnd k) (i : Fin (k + 1)) :
    (p.obj i).val = ((p.obj 0).val ^^ (cutPlace p i).bodd) :=
  (p.map (homOfLE (Fin.zero_le i))).2

/-- A chain read in the windows: the face at its cuts of the word of the chain. -/
def windowFace (σ : ∀ n, Bool → linePoint X n) {k : ℕ} (p : ComposableArrows WordEnd k) :
    linePoint X k :=
  lineAt (cutMap p) (σ _ (p.obj 0).val)

/-- The vertices of a chain read in the windows are the ends of its words. -/
theorem windowFace_vertex {σ : ∀ n, Bool → linePoint X n}
    (hσ : ∀ n s, lineAt (SimplexCategory.δ (Fin.last (n + 1))) (σ (n + 1) s) = σ n s ∧
      lineAt (SimplexCategory.δ 0) (σ (n + 1) s) = σ n (!s))
    {k : ℕ} (p : ComposableArrows WordEnd k) (i : Fin (k + 1)) :
    lineAt (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) (windowFace σ p) = σ 0 (p.obj i).val := by
  rw [windowFace, lineAt_comp, SimplexCategory.const_comp, obj_eq_xor p i]
  refine window_part hσ _ (k := 0) (p.obj 0).val (cutPlace p i) _ fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- Reading in the windows is natural in the chain. -/
theorem windowFace_map {σ : ∀ n, Bool → linePoint X n}
    (hσ : ∀ n s, lineAt (SimplexCategory.δ (Fin.last (n + 1))) (σ (n + 1) s) = σ n s ∧
      lineAt (SimplexCategory.δ 0) (σ (n + 1) s) = σ n (!s))
    {k m : ℕ} (p : ComposableArrows WordEnd k) (θ : ⦋m⦌ ⟶ ⦋k⦌) :
    lineAt θ (windowFace σ p) = windowFace σ ((nerve WordEnd).map θ.op p) := by
  let q : ComposableArrows WordEnd m := (nerve WordEnd).map θ.op p
  let o : Fin (m + 1) → Fin (k + 1) := fun i => θ.toOrderHom i
  have hq : ∀ i : Fin (m + 1), cutPlace p (o 0) + cutPlace q i = cutPlace p (o i) := fun i =>
    cutPlace_add p (θ.toOrderHom.monotone (Fin.zero_le i))
  have hle : cutPlace p (o 0) + cutPlace q (Fin.last m) ≤ cutPlace p (Fin.last k) := by
    have := hq (Fin.last m)
    have := cutPlace_add p (Fin.le_last (o (Fin.last m)))
    omega
  let part : ⦋cutPlace q (Fin.last m)⦌ ⟶ ⦋cutPlace p (Fin.last k)⦌ :=
    SimplexCategory.subinterval (cutPlace p (o 0)) (cutPlace q (Fin.last m)) hle
  have e : θ ≫ cutMap p = cutMap q ≫ part :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext
      ((hq i).symm.trans (Nat.add_comm _ _))))
  unfold windowFace
  rw [lineAt_comp, e, ← lineAt_comp,
    window_part hσ _ _ (cutPlace p (o 0)) part fun i => Nat.add_comm _ _]
  exact congrArg (fun t => lineAt (cutMap q) (σ _ t)) (obj_eq_xor p _).symm

/-- A point of a level with the objects of a sequence as vertices has them in the sense of the
fibre over it. -/
theorem hasVertices_of_vertices {c : ChainShape (Objects (tripleCells X))}
    (z : linePoint X c.len)
    (h : ∀ i : Fin (c.len + 1), lineAt (SimplexCategory.const ⦋0⦌ ⦋c.len⦌ i) z = c.mark i) :
    HasVertices (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) c z := by
  refine Eq.trans ?_ (mapPoint_pointRows (chainPoint c)).symm
  exact funext h

/-- The image of a strict point of the line along a map of sequences. -/
theorem mapPoint_strictPoint {c d : ChainShape (Objects (tripleCells X))} (f : c ⟶ d)
    (z : linePoint X c.len) (hz : HasVertices (W := tripleCells X) (p := op ⦋0⦌)
      (q := op ⦋0⦌) c z)
    (z' : linePoint X d.len)
    (hz' : HasVertices (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) d z')
    (e : lineAt (ChainShape.Hom.index f) z = z') :
    mapPoint ((chainFibre (tripleCells X)).map f)
        (strictPoint (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) z hz) =
      strictPoint (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) z' hz' := by
  subst e
  exact strictPoint_map (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) z hz f

/-- **Word points from edges.** Two edges back and forth between two objects give points over all
chains of words, those over single letters being the edges. -/
theorem exists_wordPoints_of_edges (hF : Canon.IsInjectivelyFibrant X)
    (hS : IsNUpleSegal X)
    (mark : Bool → Objects (tripleCells X)) (e : Bool → linePoint X 1)
    (he : ∀ s, HasVertices (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌)
      (edgeShape (mark s) (mark (!s))) (e s)) :
    ∃ T : WordPoints (tripleCells X) mark, ∀ (s : Bool) (h : IsAlternating s (!s) 1),
      mapPoint ((chainFibre (tripleCells X)).map (WordPoints.oneShape 1 h))
          (T.point (oneWord 1 h)) = strictPoint (e s) (he s) := by
  have hv : ∀ s (i : Fin 2), lineAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (e s) =
      (edgeShape (mark s) (mark (!s))).mark i := fun s =>
    congrFun ((he s).trans (mapPoint_pointRows _))
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_windows hF hS mark e
    (fun s => by rw [SimplexCategory.δ_one_eq_const]; exact hv s 0)
    (fun s => by rw [SimplexCategory.δ_zero_eq_const]; exact hv s 1)
  have hvert : ∀ {k : ℕ} (p : ComposableArrows WordEnd k),
      HasVertices (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) (wordShape mark p)
        (windowFace σ p) :=
    fun {k} p => hasVertices_of_vertices (c := wordShape mark p) _ fun i =>
      (windowFace_vertex hσ p i).trans (congrFun hσ0 _)
  refine ⟨⟨fun p => strictPoint (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌)
    (windowFace σ p) (hvert p), fun p θ => ?_⟩, fun s h => ?_⟩
  · exact mapPoint_strictPoint (wordRestrict mark p θ) _ _ _ _ (windowFace_map hσ p θ)
  · refine mapPoint_strictPoint (WordPoints.oneShape 1 h) _ (hvert _) _ (he s) ?_
    change lineAt (𝟙 ⦋1⦌) (lineAt (cutMap (oneWord 1 h)) (σ 1 s)) = _
    rw [lineAt_id, ← congrFun hσ1 s]
    refine (congrArg (fun t => lineAt t _) ?_).trans (lineAt_id _)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => match i with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl))

end CobordismGeneral.Exchange
