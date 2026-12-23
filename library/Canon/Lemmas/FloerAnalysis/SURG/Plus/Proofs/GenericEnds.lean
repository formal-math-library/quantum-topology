/-
Generic paths and families of an admissible quadruple with all weighted ends.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.DiscEnds
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TriangleData

/-!
# Generic choices with all ends

For an admissible quadruple with one basepoint, whose weighted inputs hold for generic paths and
families, there are generic sets of paths of the pairs such that for any paths in them families can
be chosen, in further sets that every generic set meets, for which the discs of the pairs with the
first family, both kinds of triangles at it and the rectangles of some family have their ends at
each truncation.  So conditions on counts, which are of this kind, can be met together with the
ends, and diagrams with a common pair can use one path.

## Main results

* `FloerAnalysis.Surgery.Plus.exists_generic_families`: the generic sets.
* `FloerAnalysis.Surgery.Plus.exists_generic_ends`: the choice.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Surgery.Plus

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M)

/-- Every generic set of families at paths in `O` meets the families with the property `Q`. -/
def MeetsGeneric (O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ)
      (SymmetricProductSpace M.Surface M.d))) (i j l : Fin 4) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (Q : M.PathOn → M.PathOn → M.PathOn → M.FamilyOn → Prop) : Prop :=
  ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
    (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ L, P L ∧ Q J₁ J₂ J₃ L

/-- Every generic set of families meets the families with no condition. -/
theorem meetsGeneric_true {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))) :
    MeetsGeneric Δ O i j l hij hjl hil fun _ _ _ _ => True := by
  intro J₁ _ J₂ _ J₃ _ _ _ _ P hP
  obtain ⟨⟨L, hL⟩, G, -, hG, hGP⟩ := hP 1 le_rfl
  obtain ⟨L', -, hL'⟩ := mem_closure_iff.1 (hG ⟨L, hL⟩) univ isOpen_univ trivial
  exact ⟨L'.1, hGP L' hL', trivial⟩

/-- A condition met by every generic set is met together with any generic condition at some fixed
paths, so diagrams with a common triple can use one family. -/
theorem MeetsGeneric.and_generic
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    {i j l : Fin 4} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    {Q : M.PathOn → M.PathOn → M.PathOn → M.FamilyOn → Prop}
    (h : MeetsGeneric Δ O i j l hij hjl hil Q) {Ja Jb Jc : M.PathOn} {F : M.FamilyOn → Prop}
    (hF : HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric Ja Jb Jc F) :
    MeetsGeneric Δ O i j l hij hjl hil fun J₁ J₂ J₃ L =>
      Q J₁ J₂ J₃ L ∧ (J₁ = Ja → J₂ = Jb → J₃ = Jc → F L) := by
  intro J₁ a₁ J₂ a₂ J₃ a₃ p₁ p₂ p₃ P hP
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  by_cases he : J₁ = Ja ∧ J₂ = Jb ∧ J₃ = Jc
  · obtain ⟨L, hL, hQ⟩ := h J₁ a₁ J₂ a₂ J₃ a₃ p₁ p₂ p₃ _ (holdsForGenericTriangleFamily_forall
      (hJ₀ i j).1 (hJ₀ j l).1 p₁ p₂ p₃ (P := fun b : Bool => cond b P F)
      (Bool.forall_bool.2 ⟨by obtain ⟨rfl, rfl, rfl⟩ := he; exact hF, hP⟩))
    exact ⟨L, hL true, hQ, fun _ _ _ => hL false⟩
  · obtain ⟨L, hL, hQ⟩ := h J₁ a₁ J₂ a₂ J₃ a₃ p₁ p₂ p₃ P hP
    exact ⟨L, hL, hQ, fun e₁ e₂ e₃ => absurd ⟨e₁, e₂, e₃⟩ he⟩

/-- **Generic families with all ends at prescribed paths** of an admissible quadruple with one
basepoint: for paths in some generic sets of the pairs there are generic sets of families of the
triples such that any families in them have all ends, so diagrams with a common triple can use one
family. -/
theorem exists_generic_families [Fact (1 ≤ (3 : ℝ≥0∞))] (I : MinusParity.SystemInputs)
    (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hfacts : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => PlusFacts M J L) (m₀ : Fin M.k) :
    ∃ S : ∀ i j : Fin 4, i < j → M.PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (S i j h)) ∧
      ∀ J : Fin 4 → Fin 4 → M.PathOn,
        (∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j)) →
      ∃ F : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn → Prop,
      (∀ i j l, i < j → j < l → HoldsForGenericTriangleFamily (range ∘ M.curve i)
        (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l)
        (J i l) (F i j l)) ∧
      (∀ i j l L, i < j → j < l → F i j l L → ∃ τ, IsTriangleFamily (range ∘ M.curve i)
        (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l)
        (J i l) τ L) ∧
      (∀ N j, 0 < j → Weighted.DiscEnds (Weighted.truncValue N) (M.curve 0) (M.curve j)
        (fun _ => M.w m₀) (J 0 j)) ∧
      ∀ L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn,
        (∀ i j l, i < j → j < l → F i j l (L i j l)) →
      (∀ i j l, i < j → j < l → ∀ N, Weighted.TriangleEnds (Weighted.truncValue N) (M.curve i)
        (M.curve j) (M.curve l) (fun _ => M.w m₀) (J i j) (J j l) (J i l) (L i j l)) ∧
      ∀ N, ∃ Jr, Weighted.RectangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1)
          (M.curve 2) (M.curve 3) (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2)
          (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr ∧
        ∀ x y u v (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr
          x y u v),
          ∀ q ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding q t.1.1 k → 0 ≤ k := by
  classical
  obtain ⟨S, hS, hT⟩ := hfacts
  let C : ∀ i j : Fin 4, i < j → M.PathOn → Fin 2 → Prop :=
    fun i j h P => ![S i j P, Δ.IsGoodPath 3 i j h.ne P]
  refine ⟨fun i j h P => ∀ k, C i j h P k,
    fun i j h => (Δ.pairData i j h.ne).holdsForGenericPath_forall fun k => ?_, fun J hJ => ?_⟩
  · fin_cases k
    exacts [hS i j h,
      Δ.holdsForGenericPath_isGoodPath (by norm_num) ENNReal.ofNat_ne_top h.ne (hadm.pair h.ne)]
  obtain ⟨F, hF, hQ⟩ := hT J fun i j h => (hJ i j h).2 0
  refine ⟨fun i j l L => F i j l L ∧ ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ L,
    fun i j l hij hjl τ hτ => ⟨(hF i j l hij hjl τ hτ).1, (hF i j l hij hjl τ hτ).2.imp
      fun G hG => ⟨hG.1, hG.2.1, fun L hL => ⟨hG.2.2 L hL, τ, L.2⟩⟩⟩,
    fun _ _ _ _ _ _ hL => hL.2, fun N j hj => ?_, fun L hL => ?_⟩
  swap
  · obtain ⟨htri, hrec⟩ := hQ L L (fun i j l a b => (hL i j l a b).1)
      (fun i j l a b => (hL i j l a b).1) m₀
    exact ⟨fun i j l a b N => htri i j l a b N, hrec⟩
  refine ((hJ 0 j hj).2 1).weightedDiscEnds I hk hadm
    (fun _ => Weighted.mem_offCurves_of_notMem (fun c hc => M.w_notMem m₀ 0 (mem_iUnion.2 ⟨c, hc⟩))
      fun c hc => M.w_notMem m₀ j (mem_iUnion.2 ⟨c, hc⟩)) m₀ (i₀ := (0 : Fin 1)) rfl (N := N)
    fun e he => ?_
  rw [Weighted.weight, Fin.prod_univ_one, Weighted.truncValue, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow _ (Nat.succ_le_of_lt he)

/-- **Families with all ends at prescribed paths** of an admissible quadruple with one basepoint:
for paths in some generic sets of the pairs there are families, on the triples `(0, 1, 2)`,
`(0, 2, 3)` and `(1, 2, 3)` with the properties `Q₁`, `Q₂` and `Q₃` that every generic set meets. -/
theorem exists_generic_ends [Fact (1 ≤ (3 : ℝ≥0∞))] (I : MinusParity.SystemInputs) (hk : M.k = 1)
    (hadm : M.IsAdmissible)
    (hfacts : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => PlusFacts M J L) (m₀ : Fin M.k) :
    ∃ S : ∀ i j : Fin 4, i < j → M.PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (S i j h)) ∧
      ∀ (O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)))
        (J : Fin 4 → Fin 4 → M.PathOn),
        (∀ i j (h : i < j), J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j)) →
      ∀ {Q₁ Q₂ Q₃ : M.PathOn → M.PathOn → M.PathOn → M.FamilyOn → Prop},
      MeetsGeneric Δ O 0 1 2 (by decide) (by decide) (by decide) Q₁ →
      MeetsGeneric Δ O 0 2 3 (by decide) (by decide) (by decide) Q₂ →
      MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) Q₃ →
      ∃ L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn,
      (∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
        (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ
        (L i j l)) ∧
      (Q₁ (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) ∧ Q₂ (J 0 2) (J 2 3) (J 0 3) (L 0 2 3) ∧
        Q₃ (J 1 2) (J 2 3) (J 1 3) (L 1 2 3)) ∧
      (∀ N j, 0 < j → Weighted.DiscEnds (Weighted.truncValue N) (M.curve 0) (M.curve j)
        (fun _ => M.w m₀) (J 0 j)) ∧
      (∀ N, Weighted.TriangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1) (M.curve 2)
        (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 0 2) (L 0 1 2)) ∧
      (∀ N, Weighted.TriangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 2) (M.curve 3)
        (fun _ => M.w m₀) (J 0 2) (J 2 3) (J 0 3) (L 0 2 3)) ∧
      ∀ N, ∃ Jr, Weighted.RectangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1)
          (M.curve 2) (M.curve 3) (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2)
          (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr ∧
        ∀ x y u v (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr
          x y u v),
          ∀ q ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding q t.1.1 k → 0 ≤ k := by
  classical
  obtain ⟨S, hS, hT⟩ := exists_generic_families Δ I hk hadm hfacts m₀
  refine ⟨S, hS, fun O J hJ Q₁ Q₂ Q₃ h₁ h₂ h₃ => ?_⟩
  have hJp : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) := fun i j h => (hJ i j h).2.1
  obtain ⟨F, hF, hFfam, hd, hQ⟩ := hT J fun i j h => (hJ i j h).2
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ hJp (ι := Unit) (fun _ => F) fun _ => hF
  obtain ⟨L₁, hL₁, hQ₁⟩ := h₁ _ (hJ 0 1 (by decide)).1 _ (hJ 1 2 (by decide)).1 _
    (hJ 0 2 (by decide)).1 (hJp 0 1 (by decide)) (hJp 1 2 (by decide)) (hJp 0 2 (by decide)) _
    (hF 0 1 2 (by decide) (by decide))
  obtain ⟨L₂, hL₂, hQ₂⟩ := h₂ _ (hJ 0 2 (by decide)).1 _ (hJ 2 3 (by decide)).1 _
    (hJ 0 3 (by decide)).1 (hJp 0 2 (by decide)) (hJp 2 3 (by decide)) (hJp 0 3 (by decide)) _
    (hF 0 2 3 (by decide) (by decide))
  obtain ⟨L₃, hL₃, hQ₃⟩ := h₃ _ (hJ 1 2 (by decide)).1 _ (hJ 2 3 (by decide)).1 _
    (hJ 1 3 (by decide)).1 (hJp 1 2 (by decide)) (hJp 2 3 (by decide)) (hJp 1 3 (by decide)) _
    (hF 1 2 3 (by decide) (by decide))
  set L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn :=
    fun i j l => if i = 0 ∧ j = 1 ∧ l = 2 then L₁ else if i = 0 ∧ j = 2 ∧ l = 3 then L₂
      else if i = 1 ∧ j = 2 ∧ l = 3 then L₃ else L₀ i j l with hLdef
  have hL : ∀ i j l, i < j → j < l → F i j l (L i j l) := by
    intro i j l hij hjl
    simp only [hLdef]
    split_ifs with e₁ e₂ e₃
    · obtain ⟨rfl, rfl, rfl⟩ := e₁; exact hL₁
    · obtain ⟨rfl, rfl, rfl⟩ := e₂; exact hL₂
    · obtain ⟨rfl, rfl, rfl⟩ := e₃; exact hL₃
    · exact hL₀ () i j l hij hjl
  obtain ⟨htri, hrec⟩ := hQ L hL
  exact ⟨L, fun i j l a b => hFfam i j l _ a b (hL i j l a b), ⟨hQ₁, hQ₂, hQ₃⟩, hd,
    htri 0 1 2 (by decide) (by decide), htri 0 2 3 (by decide) (by decide), hrec⟩

end FloerAnalysis.Surgery.Plus

end
