import Canon.Lemmas.AdditionalLemmas.PBordSegal.Constant
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.AdditionalLemmas.PBordSegal.StrictSegal
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Transport
import Canon.Lemmas.HigherCat.SegalPasting

/-!
# The n-fold Segal space of embedded bordisms

The squares of the Segal condition for smooth families of embedded bordisms are homotopy pullbacks
in every direction. So every levelwise Kan replacement of the families is an n-fold Segal space.

## Main results

* `AdditionalLemmas.PBordSegal.isHomotopyPullback_map`: the squares of the Segal condition.
* `AdditionalLemmas.PBordSegal.isNFoldSegal_of_squares`: Kan replacements in general.
* `AdditionalLemmas.PBordSegal.isNUpleSegal_of_isWeakEquivalence`,
  `AdditionalLemmas.PBordSegal.isNFoldSegal_of_isWeakEquivalence`: the Kan replacements.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord Limits Set

namespace AdditionalLemmas.PBordSegal

variable {r n d l : ℕ}

/-- There are separated intervals in any number. -/
theorem exists_isSeparated (k : ℕ) : ∃ J : IntSimplex k l, IsSeparated J :=
  ⟨{ a c _ := 2 * (c : ℕ)
     b c _ := 2 * (c : ℕ) + 1
     smooth_a _ := ExtSimplex.isSmooth_const _
     smooth_b _ := ExtSimplex.isSmooth_const _
     lt _ _ := lt_add_one _
     a_mono _ _ h _ := by
      have : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Fin.le_def.1 h)
      linarith
     b_mono _ _ h _ := by
      have : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Fin.le_def.1 h)
      linarith }, fun c c' h _ => by
    have : ((c + 1 : ℕ) : ℝ) ≤ (c' : ℕ) := Nat.cast_le.2 (Fin.lt_def.1 h)
    push_cast at this
    change 2 * ((c : ℕ) : ℝ) + 1 < 2 * ((c' : ℕ) : ℝ)
    linarith⟩

/-- A selection of different intervals keeps the gaps. -/
theorem IsSeparated.reindex {k k' : ℕ} {J : IntSimplex k l} (hJ : IsSeparated J)
    {g : Fin (k' + 1) →o Fin (k + 1)} (hg : StrictMono g) : IsSeparated (J.reindex g) :=
  fun _ _ h => hJ _ _ (hg h)

/-- Every entry of a row lies in one of its two parts. -/
theorem IsConcat.exists_eq {m p q N : ℕ} {c₁ : Fin (m + 1) →o Fin (p + 1)}
    {c₂ : Fin (m + 1) →o Fin (q + 1)} {g₁ : Fin (p + 1) →o Fin (N + 1)}
    {g₂ : Fin (q + 1) →o Fin (N + 1)} (h : IsConcat c₁ c₂ g₁ g₂) (x : Fin (N + 1)) :
    (∃ y, g₁ y = x) ∨ ∃ y, g₂ y = x := by
  obtain ⟨-, hN, -, -, hg₁, hg₂⟩ := h
  by_cases hx : (x : ℕ) ≤ p
  · exact .inl ⟨⟨x, Nat.lt_succ_of_le hx⟩, Fin.ext (hg₁ _)⟩
  · exact .inr ⟨⟨x - p, by omega⟩, Fin.ext ((hg₂ _).trans (Nat.sub_add_cancel (not_le.1 hx).le))⟩

section Product

variable {i : Fin d} {k k' : Fin d → ℕ} {σ : PBordSimplex r n d k l}

/-- A selection of intervals of a family that does not change along its intervals. -/
theorem IsProduct.reindex (h : IsProduct i σ) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)) :
    IsProduct i (σ.reindex g) := fun c x hx t hxc ht => by
  refine ⟨h (g i c) x hx.1 t hxc ht, fun j => ?_⟩
  change _ < Function.update x.2.1 i t j ∧ Function.update x.2.1 i t j < _
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact ⟨((σ.I j).a_mono _ _ ((g j).monotone (Fin.zero_le c)) _).trans_lt ht.1,
      ht.2.trans_le ((σ.I j).b_mono _ _ ((g j).monotone (Fin.le_last c)) _)⟩
  · rw [Function.update_of_ne hj]
    exact hx.2 j

/-- If a selection of intervals in the direction `i` does not change along its intervals, the family
does not change along the selected intervals. -/
theorem IsProduct.update_mem {g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)}
    (h : IsProduct i (σ.reindex g)) (hg : ∀ j, j ≠ i → g j 0 = 0 ∧ g j (Fin.last _) = Fin.last _)
    (c : Fin (k' i + 1)) {x : Total r d l} (hx : x ∈ σ.M) {t : ℝ}
    (hxc : x.2.1 i ∈ Ioo ((σ.I i).a (g i c) x.2.2) ((σ.I i).b (g i c) x.2.2))
    (ht : t ∈ Ioo ((σ.I i).a (g i c) x.2.2) ((σ.I i).b (g i c) x.2.2)) :
    (x.1, Function.update x.2.1 i t, x.2.2) ∈ σ.M := by
  refine (h c x ⟨hx, fun j => ?_⟩ t hxc ht).1
  by_cases hj : j = i
  · subst hj
    exact ⟨((σ.I j).a_mono _ _ ((g j).monotone (Fin.zero_le c)) _).trans_lt hxc.1,
      hxc.2.trans_le ((σ.I j).b_mono _ _ ((g j).monotone (Fin.le_last c)) _)⟩
  · change (σ.I j).a (g j 0) _ < _ ∧ _ < (σ.I j).b (g j (Fin.last _)) _
    rw [(hg j hj).1, (hg j hj).2]
    exact σ.subset_box x hx j

end Product

section Square

variable {K K₁ K₂ K₀ : (Fin d → SimplexCategory)ᵒᵖ} {i : Fin d}

/-- A selection of intervals of a standard family is a standard family. -/
theorem map_mem_standard (g : K ⟶ K₁) {J : ∀ j, IntSimplex (K.unop j).len 0}
    {J₁ : ∀ j, IntSimplex (K₁.unop j).len 0}
    (hJ : J₁ = fun j => (J j).reindex (g.unop j).toOrderHom) {L : SimplexCategoryᵒᵖ}
    {σ : ((PBordV r n d).obj K).obj L} (hσ : σ ∈ (standard r n i K J).obj L) :
    ((PBordV r n d).map g).app L σ ∈ (standard r n i K₁ J₁).obj L := by
  subst hJ
  refine ⟨funext fun j => ?_, IsProduct.reindex hσ.2 _⟩
  change (PBordSimplex.I σ j).reindex _ = _
  rw [hσ.1]
  rfl

/-- The selection of intervals as a map of standard families. -/
theorem exists_standard_map (r n : ℕ) (i : Fin d) (g : K ⟶ K₁)
    {J : ∀ j, IntSimplex (K.unop j).len 0} {J₁ : ∀ j, IntSimplex (K₁.unop j).len 0}
    (hJ : J₁ = fun j => (J j).reindex (g.unop j).toOrderHom) :
    ∃ f : (standard r n i K J : SSet.{0}) ⟶ (standard r n i K₁ J₁ : SSet.{0}),
      f ≫ (standard r n i K₁ J₁).ι = (standard r n i K J).ι ≫ (PBordV r n d).map g :=
  ⟨SSet.Subcomplex.lift ((standard r n i K J).ι ≫ (PBordV r n d).map g) (by
    rintro L _ ⟨σ, rfl⟩
    exact map_mem_standard g hJ σ.2), rfl⟩

variable {g₁ : K ⟶ K₁} {g₂ : K ⟶ K₂} {c₁ : K₁ ⟶ K₀} {c₂ : K₂ ⟶ K₀}
  (hi : IsConcat (c₁.unop i).toOrderHom (c₂.unop i).toOrderHom (g₁.unop i).toOrderHom
    (g₂.unop i).toOrderHom)
  (hj : ∀ j, j ≠ i → IsRepeat (c₁.unop j).toOrderHom (c₂.unop j).toOrderHom
    (g₁.unop j).toOrderHom (g₂.unop j).toOrderHom)

include hi hj

/-- A family is standard if its two parts are. -/
theorem mem_standard_of_map (w : g₁ ≫ c₁ = g₂ ≫ c₂) {J : ∀ j, IntSimplex (K.unop j).len 0}
    {L : SimplexCategoryᵒᵖ} {σ : ((PBordV r n d).obj K).obj L}
    (h₁ : ((PBordV r n d).map g₁).app L σ ∈
      (standard r n i K₁ fun j => (J j).reindex (g₁.unop j).toOrderHom).obj L)
    (h₂ : ((PBordV r n d).map g₂).app L σ ∈
      (standard r n i K₂ fun j => (J j).reindex (g₂.unop j).toOrderHom).obj L) :
    σ ∈ (standard r n i K J).obj L := by
  have hg₁ : ∀ j, j ≠ i → (g₁.unop j).toOrderHom 0 = 0 ∧
      (g₁.unop j).toOrderHom (Fin.last _) = Fin.last _ := fun j h =>
    ⟨Fin.ext ((hj j h).2.2.2.2.2.1 0), Fin.ext (by
      rw [(hj j h).2.2.2.2.2.1, Fin.val_last, Fin.val_last, (hj j h).2.1])⟩
  have hg₂ : ∀ j, j ≠ i → (g₂.unop j).toOrderHom 0 = 0 ∧
      (g₂.unop j).toOrderHom (Fin.last _) = Fin.last _ := fun j h =>
    ⟨Fin.ext ((hj j h).2.2.2.2.2.2 0), Fin.ext (by
      rw [(hj j h).2.2.2.2.2.2, Fin.val_last, Fin.val_last, (hj j h).2.2.1])⟩
  refine ⟨funext fun j => ?_, fun c x hx t hxc ht => ?_⟩
  · have e₁ := congrFun h₁.1 j
    have e₂ := congrFun h₂.1 j
    let S : IntSimplex (K.unop j).len L.unop.len := (J j).spatial fun _ => 0
    have e : (S.reindex (g₁.unop j).toOrderHom).reindex (c₁.unop j).toOrderHom =
        (S.reindex (g₂.unop j).toOrderHom).reindex (c₂.unop j).toOrderHom :=
      congrArg (fun f : K ⟶ K₀ => S.reindex (f.unop j).toOrderHom) w
    by_cases h : j = i
    · subst h
      exact (hi.existsUnique _ _ e).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
    · exact ((hj j h).existsUnique _ _ e).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hi.exists_eq c
    · exact IsProduct.update_mem h₁.2 hg₁ c hx hxc ht
    · exact IsProduct.update_mem h₂.2 hg₂ c hx hxc ht

/-- The standard families with given intervals form a strict pullback. -/
theorem isPullback_standard (w : g₁ ≫ c₁ = g₂ ≫ c₂) {J : ∀ j, IntSimplex (K.unop j).len 0}
    {J₀ : ∀ j, IntSimplex (K₀.unop j).len 0}
    {a : (standard r n i K J : SSet.{0}) ⟶
      (standard r n i K₁ fun j => (J j).reindex (g₁.unop j).toOrderHom : SSet.{0})}
    {b : (standard r n i K J : SSet.{0}) ⟶
      (standard r n i K₂ fun j => (J j).reindex (g₂.unop j).toOrderHom : SSet.{0})}
    {f : (standard r n i K₁ fun j => (J j).reindex (g₁.unop j).toOrderHom : SSet.{0}) ⟶
      (standard r n i K₀ J₀ : SSet.{0})}
    {q : (standard r n i K₂ fun j => (J j).reindex (g₂.unop j).toOrderHom : SSet.{0}) ⟶
      (standard r n i K₀ J₀ : SSet.{0})}
    (ha : a ≫ (standard r n i K₁ _).ι = (standard r n i K J).ι ≫ (PBordV r n d).map g₁)
    (hb : b ≫ (standard r n i K₂ _).ι = (standard r n i K J).ι ≫ (PBordV r n d).map g₂)
    (hf : f ≫ (standard r n i K₀ J₀).ι = (standard r n i K₁ _).ι ≫ (PBordV r n d).map c₁)
    (hq : q ≫ (standard r n i K₀ J₀).ι = (standard r n i K₂ _).ι ≫ (PBordV r n d).map c₂) :
    IsPullback a b f q := by
  have hw : a ≫ f = b ≫ q := by
    rw [← cancel_mono (standard r n i K₀ J₀).ι, Category.assoc, Category.assoc, hf, hq,
      reassoc_of% ha, reassoc_of% hb, ← Functor.map_comp, ← Functor.map_comp, w]
  have ha' : ∀ L x, ((PBordV r n d).map g₁).app L x.1 = (a.app L x).1 := fun L x =>
    congrArg (fun t => t.app L x) ha.symm
  have hb' : ∀ L x, ((PBordV r n d).map g₂).app L x.1 = (b.app L x).1 := fun L x =>
    congrArg (fun t => t.app L x) hb.symm
  have hfq : ∀ L x y, f.app L x = q.app L y →
      ((PBordV r n d).map c₁).app L x.1 = ((PBordV r n d).map c₂).app L y.1 := fun L x y h =>
    (congrArg (fun t => t.app L x) hf.symm).trans ((congrArg Subtype.val h).trans
      (congrArg (fun t => t.app L y) hq))
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app hw L, fun x y hxy => Subtype.ext ?_, fun x y hxy => ?_⟩
  · exact (existsUnique_reindex hi hj _ _ (hfq L _ _ (congrArg (fun t => t.app L y) hw))).unique
      ⟨(ha' L x).trans (congrArg Subtype.val hxy.1), (hb' L x).trans (congrArg Subtype.val hxy.2)⟩
      ⟨ha' L y, hb' L y⟩
  · obtain ⟨σ, ⟨h₁, h₂⟩, -⟩ := existsUnique_reindex hi hj x.1 y.1 (hfq L x y hxy)
    exact ⟨⟨σ, mem_standard_of_map hi hj w (mem_of_eq_of_mem h₁ x.2) (mem_of_eq_of_mem h₂ y.2)⟩,
      Subtype.ext ((ha' L _).symm.trans h₁), Subtype.ext ((hb' L _).symm.trans h₂)⟩

/-- **The squares of the Segal condition** for smooth families of embedded bordisms are homotopy
pullbacks. Here one interval is added after the last one in the direction `i`. -/
theorem isHomotopyPullback_map (r n : ℕ) (w : g₁ ≫ c₁ = g₂ ≫ c₂) (h1 : (K₂.unop i).len = 1) :
    IsHomotopyPullback ((PBordV r n d).map g₁) ((PBordV r n d).map g₂) ((PBordV r n d).map c₁)
      ((PBordV r n d).map c₂) := by
  choose J hJ using fun j => exists_isSeparated (l := 0) (K.unop j).len
  have hg₁ : ∀ j, StrictMono (g₁.unop j).toOrderHom := fun j x y h => Fin.lt_def.2 <| by
    by_cases hji : j = i
    · subst hji
      rw [hi.2.2.2.2.1, hi.2.2.2.2.1]
      exact h
    · rw [(hj j hji).2.2.2.2.2.1, (hj j hji).2.2.2.2.2.1]
      exact h
  have hg₂ : ∀ j, StrictMono (g₂.unop j).toOrderHom := fun j x y h => Fin.lt_def.2 <| by
    by_cases hji : j = i
    · subst hji
      rw [hi.2.2.2.2.2, hi.2.2.2.2.2]
      exact Nat.add_lt_add_right h _
    · rw [(hj j hji).2.2.2.2.2.2, (hj j hji).2.2.2.2.2.2]
      exact h
  have hc₂ : ∀ j, StrictMono (c₂.unop j).toOrderHom := fun j x y h => by
    by_cases hji : j = i
    · subst hji
      have := x.2
      have := y.2
      have := hi.1
      have := Fin.lt_def.1 h
      omega
    · rw [Fin.lt_def, (hj j hji).2.2.2.2.1, (hj j hji).2.2.2.2.1]
      exact h
  obtain ⟨a, ha⟩ := exists_standard_map r n i g₁ (J := J) rfl
  obtain ⟨b, hb⟩ := exists_standard_map r n i g₂ (J := J) rfl
  obtain ⟨q, hq⟩ := exists_standard_map r n i c₂
    (J := fun j => (J j).reindex (g₂.unop j).toOrderHom) rfl
  obtain ⟨f, hf⟩ := exists_standard_map r n i c₁
    (J := fun j => (J j).reindex (g₁.unop j).toOrderHom)
    (J₁ := fun j => ((J j).reindex (g₂.unop j).toOrderHom).reindex (c₂.unop j).toOrderHom)
    (funext fun j => congrArg (fun f : K ⟶ K₀ => (J j).reindex (f.unop j).toOrderHom) w.symm)
  have h₁ := fun j => (hJ j).reindex (hg₁ j)
  have h₂ := fun j => (hJ j).reindex (hg₂ j)
  have h := isHomotopyPullback_of_isSharp (isSharp_of_vertex
    (isWeakEquivalence_fibre_standard c₂ hi.1 h1 hi.2.2.2.1
      (fun j h => ⟨(hj j h).1.trans (hj j h).2.2.1.symm, (hj j h).2.2.2.2.1⟩) _ (h₂ i) q hq))
    (isPullback_standard hi hj w ha hb hf hq)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_standard i K J hJ)
    (isWeakEquivalence_standard i K₁ _ h₁) (isWeakEquivalence_standard i K₂ _ h₂)
    (isWeakEquivalence_standard i K₀ _ fun j => (h₂ j).reindex (hc₂ j)) ha hb hf hq h.w
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])).1 h

end Square

/-- The squares of the Segal condition for the families whose number of intervals varies in the
direction `i` alone. -/
theorem isHomotopyPullback_row (r n : ℕ) (i : Fin d) (k : Fin d → SimplexCategory) (m : ℕ) :
    IsHomotopyPullback
      ((row r n i k).map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
      ((row r n i k).map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
      ((row r n i k).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((row r n i k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
  refine isHomotopyPullback_map (i := i) ?_ ?_ r n
    (map_subinterval_comp_map_const (sliceFunctor i k).op m 1) ?_
  · exact isConcat_map (if_pos rfl) m 1
  · exact fun _ hj => isRepeat_map (if_neg hj) m 1
  · simp [sliceFunctor]

section Replacement

variable {S R : NUpleSimplicialSpace.{u} d} {φ : S ⟶ R} (hφ : ∀ K, IsWeakEquivalence (φ.app K))
  (hR : ∀ K, SSet.KanComplex (R.obj K))
  (hS : ∀ (i : Fin d) (k : Fin d → SimplexCategory) (m : ℕ), IsHomotopyPullback
    ((S.slice i k).map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
    ((S.slice i k).map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
    ((S.slice i k).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    ((S.slice i k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))

include hφ hR hS

/-- A levelwise Kan replacement of a space whose squares of the Segal condition are homotopy
pullbacks is an n-uple Segal space. -/
theorem isNUpleSegal_of_squares : IsNUpleSegal R := fun i k =>
  ⟨fun _ => hR _, isHomotopyPullback_subinterval_of_forall_one _ (fun _ => hR _) fun m =>
    (isHomotopyPullback_iff_of_isWeakEquivalence (hφ _) (hφ _) (hφ _) (hφ _) (φ.naturality _)
      (φ.naturality _) (φ.naturality _) (φ.naturality _) (hS i k m).w
      (map_subinterval_comp_map_const (R.slice i k) m 1)).1 (hS i k m)⟩

/-- If the space is also globular, the replacement is an n-fold Segal space. -/
theorem isNFoldSegal_of_squares (hS' : ∀ (i : Fin d) (k : Fin d → SimplexCategory),
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ S)) : IsNFoldSegal R :=
  ⟨isNUpleSegal_of_squares hφ hR hS, fun i k K => (hφ _).of_comp_left <|
    (φ.naturality ((freezeFunctor i k).op.map (toZero K).op)).subst ((hS' i k K).comp (hφ _))⟩

end Replacement

variable {R : NUpleSimplicialSpace.{0} d} {φ : PBordV r n d ⟶ R}

/-- Every levelwise Kan replacement of the smooth families of bordisms embedded in `ℝ^r × ℝ^d` is a
`d`-uple Segal space. -/
theorem isNUpleSegal_of_isWeakEquivalence (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hR : ∀ K, SSet.KanComplex (R.obj K)) : IsNUpleSegal R :=
  isNUpleSegal_of_squares hφ hR (isHomotopyPullback_row r n)

/-- **Every levelwise Kan replacement of the smooth families of bordisms** embedded in `ℝ^r × ℝ^d`
is a `d`-fold Segal space. -/
theorem isNFoldSegal_of_isWeakEquivalence (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hR : ∀ K, SSet.KanComplex (R.obj K)) : IsNFoldSegal R :=
  isNFoldSegal_of_squares hφ hR (isHomotopyPullback_row r n) isEssentiallyConstant_freeze

end AdditionalLemmas.PBordSegal
