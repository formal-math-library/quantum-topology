/-
The values of the runs of a layer.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.RegionSteps

/-!
# The runs of a layer in pieces

The levels between the steps of a run together with those about the coupons cut every piece over
the run into births, deaths, crossings and coupons: its value is the run of the crossings of the
strands of the region by the layer.

## Main results

* `FurtherProofs.Orbifold.IsRunBelow.planarValue_eq`: a run below the middle.
* `FurtherProofs.Orbifold.IsRunAbove.planarValue_eq`: a run above it.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue stretchLevel stretchLevel_strictMono
  stretchLevel_left stretchLevel_right)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {k : Type w} [Field k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {hθ : TensorCat.IsRibbon θ}
  {D : SpecialOrbifoldDatum k θ} {g : ℕ} {sl : Fin g → V} {A B X Y : Boundary V}
  {E : Diagram A B} {i : Fin 2} {a b : ℝ} {W : Finset (ℝ × ℝ)} {s : ℕ → ℝ}
  {pre post : List (V × Bool)}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- There are strands in a region. -/
theorem regionOrder_ne_nil (g : ℕ) : regionOrder g ≠ [] :=
  List.ne_nil_of_mem (mem_regionOrder (.inl (.inr (0, false))))

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- Levels that step down between the ends. -/
theorem levels_mem_of_desc {n : ℕ} (h₀ : s 0 = b) (hn : a < s n)
    (hlt : ∀ m < n, s (m + 1) < s m) {m : ℕ} (hm : m ≤ n) :
    a < s m ∧ s m ≤ b ∧ (0 < m → s m < b) := by
  have hmono : ∀ {x y : ℕ}, x ≤ y → y ≤ n → s y ≤ s x := fun {x y} hxy => by
    induction y, hxy using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ y _ ih => exact fun hy => (hlt y (by omega)).le.trans (ih (by omega))
  refine ⟨hn.trans_le (hmono hm le_rfl), h₀ ▸ hmono (Nat.zero_le m) hm, fun hm0 => ?_⟩
  exact h₀ ▸ (hmono (show 1 ≤ m from hm0) hm).trans_lt (hlt 0 (by omega))

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- Levels that step up between the ends. -/
theorem levels_mem_of_asc {n : ℕ} (h₀ : s 0 = a) (hn : s n < b)
    (hlt : ∀ m < n, s m < s (m + 1)) {m : ℕ} (hm : m ≤ n) :
    a ≤ s m ∧ s m < b ∧ (0 < m → a < s m) := by
  obtain ⟨h₁, h₂, h₃⟩ := levels_mem_of_desc (s := fun m => -s m) (a := -b) (b := -a) (n := n)
    (by simp [h₀]) (neg_lt_neg hn) (fun m hm => neg_lt_neg (hlt m hm)) hm
  exact ⟨neg_le_neg_iff.1 h₂, neg_lt_neg_iff.1 h₁, fun h => neg_lt_neg_iff.1 (h₃ h)⟩

/-- **A run below the middle is the run of the crossings.** -/
theorem IsRunBelow.planarValue_eq (h : IsRunBelow D sl E i a b W s pre post) {P : Diagram X Y}
    (hP : IsPiece P E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hu : X.colWord = pre ++ ((regionOrder g).map (regionFactor D.T sl) ++ post))
    (hw : pre ++ (([(D.T, true)] ++
      ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)])) ++ post) = Y.colWord) :
    planarValue hθ P hX hY = (castIso signedObj hu).hom ≫
      blockOp signedObj pre (runOpen (fun x => (regionPair D sl i x).1) (regionOrder g)) post ≫
        (castIso signedObj hw).hom := by
  have hlev := fun {m : ℕ} (hm : m ≤ (regionOrder g).length) =>
    levels_mem_of_desc h.top h.bottom h.levels hm
  have hl := List.length_pos_iff.2 (regionOrder_ne_nil g)
  have hab : a < b := (hlev le_rfl).1.trans ((hlev le_rfl).2.2 hl)
  have hstep : ∀ n : Fin (regionOrder g).length, IsPlainLevel E (s (n + 1)) ∧
      ∃ M, IsQuietSet E W (s (n + 1)) (s n) M ∧
        ∀ L, M ⊆ L → L ⊆ Ioo a b → s (n + 1) ∈ insert a L → s n ∈ insert b L →
          HasPieceMorphism hθ E a b W L (s (n + 1)) (s n) _ _ _ := fun n =>
    exists_quietSet_regionStep D sl h.slab (hlev n.2).1.le (h.levels n n.2) (hlev n.2.le).2.1
      (fun t ht => h.coupon n n.2 t ht) (h.crossing n n.2)
  choose hplain M hM hv using hstep
  set L : Set ℝ := {z | ∃ m, 0 < m ∧ m ≤ (regionOrder g).length ∧ s m = z} ∪ ⋃ n, M n with hLdef
  have hlevL : ∀ m, 0 < m → m ≤ (regionOrder g).length → s m ∈ L := fun m h₀ h₁ =>
    Or.inl ⟨m, h₀, h₁, rfl⟩
  have hLab : L ⊆ Ioo a b := by
    rintro z (⟨m, h₀, h₁, rfl⟩ | hz)
    · exact ⟨(hlev h₁).1, (hlev h₁).2.2 h₀⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ⟨(hlev n.2).1.trans ((hM n).subset hn).1,
        ((hM n).subset hn).2.trans_le (hlev n.2.le).2.1⟩
  have hreg : ∀ z ∈ L, IsPlainLevel E z ∧ ∀ w ∈ W, z ∉ Icc w.1 w.2 := by
    rintro z (⟨m, h₀, h₁, rfl⟩ | hz)
    · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact ⟨hplain ⟨m, h₁⟩, h.clear _ h₀ h₁⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ⟨⟨fun r u hu e => (hM n).regular r u hu (by rwa [e]),
        fun c x hx e => (hM n).coupons c x hx (by rwa [e])⟩, (hM n).windows z hn⟩
  refine h.slab.planarValue_eq hab
    ((finite_runLevels s _).union (finite_iUnion fun n => (hM n).finite))
    hLab (fun z hz => (hreg z hz).2) (fun r u hu hz => (hreg _ hz).1.1 r u hu rfl)
    (fun c x hx hz => (hreg _ hz).1.2 c x hx rfl) (fun X' Y' P' h' hann hdir => ?_) hP hX hY hu hw
  have hmono := stretchLevel_strictMono hab
  have key := hasSlabMorphism_runOpen (hθ := hθ) (fun x => (regionPair D sl i x).1)
    (L := stretchLevel a b '' L) (stretch_image_subset hab hLab) (regionOrder_ne_nil g) pre post
    (s := fun m => stretchLevel a b (s m)) (Or.inl stretchLevel_left)
    (Or.inl (by simp [h.top, stretchLevel_right hab]))
    (fun m h₀ h₁ => mem_image_of_mem _ (hlevL m h₀ h₁)) (hmono h.bottom)
    (fun m hm => hmono (h.levels m hm))
    (h.birth.hasPieceMorphism hθ le_rfl h.bottom (hlev le_rfl).2.1 P' h' hann hdir)
    (fun m hm => hv ⟨m, hm⟩ L ((subset_iUnion M ⟨m, hm⟩).trans subset_union_right) hLab
      (Or.inr (hlevL _ m.succ_pos hm))
      (by
        rcases Nat.eq_zero_or_pos m with rfl | h₀
        · exact Or.inl h.top
        · exact Or.inr (hlevL m h₀ hm.le)) P' h' hann hdir)
  simpa only [h.top] using key

/-- **A run above the middle is the run of the crossings back.** -/
theorem IsRunAbove.planarValue_eq (h : IsRunAbove D sl E i a b W s pre post) {P : Diagram X Y}
    (hP : IsPiece P E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hu : X.colWord = pre ++ (([(D.T, true)] ++
      ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)])) ++ post))
    (hw : pre ++ ((regionOrder g).map (regionFactor D.T sl) ++ post) = Y.colWord) :
    planarValue hθ P hX hY = (castIso signedObj hu).hom ≫
      blockOp signedObj pre (runShut θ (fun x => (regionPair D sl i x).2) (regionOrder g)) post ≫
        (castIso signedObj hw).hom := by
  have hlev := fun {m : ℕ} (hm : m ≤ (regionOrder g).length) =>
    levels_mem_of_asc h.bottom h.top h.levels hm
  have hl := List.length_pos_iff.2 (regionOrder_ne_nil g)
  have hab : a < b := ((hlev le_rfl).2.2 hl).trans (hlev le_rfl).2.1
  have hstep : ∀ n : Fin (regionOrder g).length, IsPlainLevel E (s (n + 1)) ∧
      ∃ M, IsQuietSet E W (s n) (s (n + 1)) M ∧
        ∀ L, M ⊆ L → L ⊆ Ioo a b → s n ∈ insert a L → s (n + 1) ∈ insert b L →
          HasPieceMorphism hθ E a b W L (s n) (s (n + 1)) _ _ _ := fun n =>
    exists_quietSet_regionStep_bar D sl h.slab (hlev n.2.le).1 (h.levels n n.2) (hlev n.2).2.1.le
      (fun t ht => h.coupon n n.2 t ht) (h.crossing n n.2)
  choose hplain M hM hv using hstep
  set L : Set ℝ := {z | ∃ m, 0 < m ∧ m ≤ (regionOrder g).length ∧ s m = z} ∪ ⋃ n, M n with hLdef
  have hlevL : ∀ m, 0 < m → m ≤ (regionOrder g).length → s m ∈ L := fun m h₀ h₁ =>
    Or.inl ⟨m, h₀, h₁, rfl⟩
  have hLab : L ⊆ Ioo a b := by
    rintro z (⟨m, h₀, h₁, rfl⟩ | hz)
    · exact ⟨(hlev h₁).2.2 h₀, (hlev h₁).2.1⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ⟨(hlev n.2.le).1.trans_lt ((hM n).subset hn).1,
        ((hM n).subset hn).2.trans (hlev n.2).2.1⟩
  have hreg : ∀ z ∈ L, IsPlainLevel E z ∧ ∀ w ∈ W, z ∉ Icc w.1 w.2 := by
    rintro z (⟨m, h₀, h₁, rfl⟩ | hz)
    · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact ⟨hplain ⟨m, h₁⟩, h.clear _ h₀ h₁⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ⟨⟨fun r u hu e => (hM n).regular r u hu (by rwa [e]),
        fun c x hx e => (hM n).coupons c x hx (by rwa [e])⟩, (hM n).windows z hn⟩
  refine h.slab.planarValue_eq hab
    ((finite_runLevels s _).union (finite_iUnion fun n => (hM n).finite))
    hLab (fun z hz => (hreg z hz).2) (fun r u hu hz => (hreg _ hz).1.1 r u hu rfl)
    (fun c x hx hz => (hreg _ hz).1.2 c x hx rfl) (fun X' Y' P' h' hann hdir => ?_) hP hX hY hu hw
  have hmono := stretchLevel_strictMono hab
  have key := hasSlabMorphism_runShut (hθ := hθ) (fun x => (regionPair D sl i x).2)
    (L := stretchLevel a b '' L) (stretch_image_subset hab hLab) (regionOrder_ne_nil g) pre post
    (s := fun m => stretchLevel a b (s m)) (Or.inl (by simp [h.bottom]))
    (Or.inl (stretchLevel_right hab))
    (fun m h₀ h₁ => mem_image_of_mem _ (hlevL m h₀ h₁)) (hmono h.top)
    (fun m hm => hmono (h.levels m hm))
    (fun m hm => hv ⟨m, hm⟩ L ((subset_iUnion M ⟨m, hm⟩).trans subset_union_right) hLab
      (by
        rcases Nat.eq_zero_or_pos m with rfl | h₀
        · exact Or.inl h.bottom
        · exact Or.inr (hlevL m h₀ hm.le))
      (Or.inr (hlevL _ m.succ_pos hm)) P' h' hann hdir)
    (h.death.hasPieceMorphism hθ (hlev le_rfl).1 h.top le_rfl P' h' hann hdir)
  simpa only [h.bottom] using key

end FurtherProofs.Orbifold

end
