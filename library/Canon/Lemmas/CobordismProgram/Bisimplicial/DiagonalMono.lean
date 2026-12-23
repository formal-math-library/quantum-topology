import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# The diagonal of a degreewise acyclic monomorphism of bisimplicial sets

A bisimplicial set is a simplicial object `Z` in simplicial sets.  Let `α : W ⟶ Z` be a
monomorphism and a weak homotopy equivalence in each degree.  The diagonal of `Z` is filtered by
the simplices that come from the image of `α` or from a degree below `n`; one step attaches
`Z n × Δ[n]` along the union of the boundary part and the part that is degenerate or in the
image.  The inclusion of the latter is a weak homotopy equivalence by induction on the
degeneracies, so the diagonal of `α` is one.

## Main definitions

* `CobordismProgram.Bisimplicial.diag`: the diagonal of a simplicial object in simplicial sets.

## Main results

* `CobordismProgram.Bisimplicial.isWeakEquivalence_homOfLE_of_attach`: attaching along a weak
  homotopy equivalence.
* `CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map_of_mono`: the diagonal of a degreewise
  monomorphism which is a weak homotopy equivalence in each degree is one.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismProgram.Bisimplicial

section Attach

variable {K P : SSet.{u}}

/-- A subcomplex that is covered by a smaller one and the image of a map, injective off the
preimage of the smaller one, lifts relative to the smaller one against every map against which
the inclusion of that preimage lifts. -/
theorem hasLiftingProperty_homOfLE_of_attach {A B : K.Subcomplex} (hAB : A ≤ B) (φ : P ⟶ K)
    (hφ : ∀ l (z : P.obj l), φ.app l z ∈ B.obj l)
    (hcover : ∀ l (x : K.obj l), x ∈ B.obj l → x ∈ A.obj l ∨ ∃ z, φ.app l z = x)
    (hinj : ∀ l (z z' : P.obj l), φ.app l z ∉ A.obj l → φ.app l z = φ.app l z' → z = z')
    {E T : SSet.{u}} (p : E ⟶ T) [HasLiftingProperty (A.preimage φ).ι p] :
    HasLiftingProperty (SSet.Subcomplex.homOfLE hAB) p := by
  classical
  refine ⟨fun {a b} sq ↦ ?_⟩
  let φ' : P ⟶ (B : SSet.{u}) := SSet.Subcomplex.lift φ (by rintro l - ⟨z, rfl⟩; exact hφ l z)
  have sq' : CommSq (A.fromPreimage φ ≫ a) (A.preimage φ).ι p (φ' ≫ b) := ⟨by
    rw [Category.assoc, sq.w]
    rfl⟩
  have key : ∀ l (z : P.obj l) (h : φ.app l z ∈ A.obj l),
      sq'.lift.app l z = a.app l ⟨φ.app l z, h⟩ := fun l z h ↦
    congrArg (fun g : (A.preimage φ : SSet.{u}) ⟶ E ↦ g.app l ⟨z, h⟩) sq'.fac_left
  choose c hc using fun l (x : B.obj l) (h : x.1 ∉ A.obj l) ↦ (hcover l x.1 x.2).resolve_left h
  have val : ∀ l (x : B.obj l), ∃ e : E.obj l, (∀ h : x.1 ∈ A.obj l, e = a.app l ⟨x.1, h⟩) ∧
      ∀ z, φ.app l z = x.1 → e = sq'.lift.app l z := fun l x ↦ by
    by_cases h : x.1 ∈ A.obj l
    · exact ⟨a.app l ⟨x.1, h⟩, fun _ ↦ rfl, fun z hz ↦ by
        rw [key l z (hz ▸ h)]; exact congrArg (a.app l) (Subtype.ext hz.symm)⟩
    · refine ⟨sq'.lift.app l (c l x h), fun h' ↦ absurd h' h, fun z hz ↦ ?_⟩
      exact congrArg (sq'.lift.app l) (hinj l _ _ (hc l x h ▸ h) ((hc l x h).trans hz.symm))
  choose v hvA hvP using val
  refine CommSq.HasLift.mk'
    { l := { app := fun l ↦ ↾(v l), naturality := fun l l' θ ↦ ?_ }
      fac_left := ?_
      fac_right := ?_ }
  · ext x
    change v l' ⟨K.map θ x.1, B.map θ x.2⟩ = E.map θ (v l x)
    rcases hcover l x.1 x.2 with h | ⟨z, hz⟩
    · rw [hvA l' ⟨K.map θ x.1, B.map θ x.2⟩ (A.map θ h), hvA l x h]
      exact NatTrans.naturality_apply a θ ⟨x.1, h⟩
    · rw [hvP l' _ (P.map θ z)
        ((NatTrans.naturality_apply φ θ z).trans (congrArg (K.map θ) hz)), hvP l x z hz]
      exact NatTrans.naturality_apply sq'.lift θ z
  · ext l x
    exact hvA l _ x.2
  · ext l x
    change p.app l (v l x) = b.app l x
    rcases hcover l x.1 x.2 with h | ⟨z, hz⟩
    · rw [hvA l x h]
      exact congrArg (fun g : (A : SSet.{u}) ⟶ T ↦ g.app l ⟨x.1, h⟩) sq.w
    · rw [hvP l x z hz]
      exact (congrArg (fun g : P ⟶ T ↦ g.app l z) sq'.fac_right).trans
        (congrArg (b.app l) (Subtype.ext hz))

/-- Attaching along a weak homotopy equivalence includes by a weak homotopy equivalence. -/
theorem isWeakEquivalence_homOfLE_of_attach {A B : K.Subcomplex} (hAB : A ≤ B) (φ : P ⟶ K)
    (hφ : ∀ l (z : P.obj l), φ.app l z ∈ B.obj l)
    (hcover : ∀ l (x : K.obj l), x ∈ B.obj l → x ∈ A.obj l ∨ ∃ z, φ.app l z = x)
    (hinj : ∀ l (z z' : P.obj l), φ.app l z ∉ A.obj l → φ.app l z = φ.app l z' → z = z')
    (h : IsWeakEquivalence (A.preimage φ).ι) :
    IsWeakEquivalence (SSet.Subcomplex.homOfLE hAB) :=
  isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ ↦
    have := h.hasLiftingProperty_pre i W
    hasLiftingProperty_homOfLE_of_attach hAB φ hφ hcover hinj _

/-- The first member of an increasing sequence of subcomplexes which exhausts a simplicial set
includes into it by a weak homotopy equivalence when each member does into the next. -/
theorem isWeakEquivalence_ι_of_chain (A : ℕ → K.Subcomplex) (hA : ∀ n, A n ≤ A (n + 1))
    (hcov : ∀ l (x : K.obj l), ∃ n, x ∈ (A n).obj l)
    (h : ∀ n, IsWeakEquivalence (SSet.Subcomplex.homOfLE (hA n))) :
    IsWeakEquivalence (A 0).ι := by
  refine isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ ↦ ⟨fun {a b} sq ↦ ?_⟩
  let p := (MonoidalClosed.pre i).app W
  have step : ∀ n (g : (A n : SSet.{u}) ⟶ _), g ≫ p = (A n).ι ≫ b →
      ∃ g' : (A (n + 1) : SSet.{u}) ⟶ _, g' ≫ p = (A (n + 1)).ι ≫ b ∧
        SSet.Subcomplex.homOfLE (hA n) ≫ g' = g := fun n g hg ↦ by
    have := (h n).hasLiftingProperty_pre i W
    have sq' : CommSq g (SSet.Subcomplex.homOfLE (hA n)) p ((A (n + 1)).ι ≫ b) := ⟨hg.trans rfl⟩
    exact ⟨sq'.lift, sq'.fac_right, sq'.fac_left⟩
  choose next hnext₁ hnext₂ using step
  let G : ∀ n, {g : (A n : SSet.{u}) ⟶ _ // g ≫ p = (A n).ι ≫ b} := fun n ↦
    Nat.rec ⟨a, sq.w⟩ (fun n g ↦ ⟨next n g.1 g.2, hnext₁ n g.1 g.2⟩) n
  have mono := monotone_nat_of_le_succ hA
  have hG : ∀ n m (hnm : n ≤ m) l (x : K.obj l) (hx : x ∈ (A n).obj l),
      (G m).1.app l ⟨x, mono hnm l hx⟩ = (G n).1.app l ⟨x, hx⟩ := fun n m hnm l x hx ↦ by
    induction hnm with
    | refl => rfl
    | @step m hm ih =>
      exact (congrArg (fun φ : (A m : SSet.{u}) ⟶ _ ↦ φ.app l ⟨x, mono hm l hx⟩)
        (hnext₂ m (G m).1 (G m).2)).trans ih
  choose N hN using hcov
  have hval : ∀ l (x : K.obj l) n (hx : x ∈ (A n).obj l),
      (G (N l x)).1.app l ⟨x, hN l x⟩ = (G n).1.app l ⟨x, hx⟩ := fun l x n hx ↦ by
    rw [← hG _ _ (le_max_left (N l x) n) l x (hN l x),
      ← hG _ _ (le_max_right (N l x) n) l x hx]
  refine CommSq.HasLift.mk'
    { l :=
        { app := fun l ↦ ↾fun x ↦ (G (N l x)).1.app l ⟨x, hN l x⟩
          naturality := fun l l' θ ↦ by
            ext x
            exact (hval l' _ _ ((A _).map θ (hN l x))).trans
              (NatTrans.naturality_apply (G _).1 θ ⟨x, hN l x⟩) }
      fac_left := ?_
      fac_right := ?_ }
  · ext l x
    exact hval l x.1 0 x.2
  · ext l x
    exact congrArg (fun φ : (A (N l x) : SSet.{u}) ⟶ _ ↦ φ.app l ⟨x, hN l x⟩) (G _).2

end Attach

/-- The diagonal of a bisimplicial set, read as a simplicial object in simplicial sets. -/
abbrev diag : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  Functor.uncurry ⋙ BisSet.diagonal

variable {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : W ⟶ Z)

variable (Z) in
/-- The action of a map of simplices on the first degree. -/
abbrev act {a b : SimplexCategory} {l : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    (y : (Z.obj (op b)).obj l) : (Z.obj (op a)).obj l :=
  (Z.map g.op).app l y

variable (Z) in
/-- The action turns composites into composites. -/
theorem act_comp {a b c : SimplexCategory} {l : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (y : (Z.obj (op c)).obj l) : act Z (f ≫ g) y = act Z f (act Z g y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp g.op f.op) l) y

variable (Z) in
/-- The identity acts trivially. -/
theorem act_id {a : SimplexCategory} {l : SimplexCategoryᵒᵖ} (y : (Z.obj (op a)).obj l) :
    act Z (𝟙 a) y = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id (op a)) l) y

variable (Z) in
/-- The action commutes with the faces and degeneracies inside a degree. -/
theorem map_act {a b : SimplexCategory} {l l' : SimplexCategoryᵒᵖ} (g : a ⟶ b) (f : l ⟶ l')
    (y : (Z.obj (op b)).obj l) :
    (Z.obj (op a)).map f (act Z g y) = act Z g ((Z.obj (op b)).map f y) :=
  (NatTrans.naturality_apply (Z.map g.op) f y).symm

/-- The image in one degree is closed under the action. -/
theorem mem_range_act {a b : SimplexCategory} {l : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    {y : (Z.obj (op b)).obj l} (h : y ∈ (SSet.Subcomplex.range (α.app (op b))).obj l) :
    act Z g y ∈ (SSet.Subcomplex.range (α.app (op a))).obj l := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨act W g w, ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g.op) l) w⟩

variable (Z) in
/-- A simplex is collapsed below `k` when it is acted on by a map which identifies two
consecutive vertices among the first `k + 1`. -/
def Collapsed (n k : ℕ) {l : SimplexCategoryᵒᵖ} (y : (Z.obj (op ⦋n⦌)).obj l) : Prop :=
  ∃ (i : Fin n) (m : ℕ) (g : ⦋n⦌ ⟶ ⦋m⦌) (x : (Z.obj (op ⦋m⦌)).obj l),
    (i : ℕ) < k ∧ g.toOrderHom i.castSucc = g.toOrderHom i.succ ∧ act Z g x = y

/-- The simplices of degree `n` in the image or collapsed below `k`. -/
def part (n k : ℕ) : (Z.obj (op ⦋n⦌)).Subcomplex where
  obj l := {y | y ∈ (SSet.Subcomplex.range (α.app (op ⦋n⦌))).obj l ∨ Collapsed Z n k y}
  map {l l'} f y hy := hy.imp (fun h ↦ (SSet.Subcomplex.range (α.app (op ⦋n⦌))).map f h)
    fun ⟨i, m, g, x, hi, hg, hx⟩ ↦
      ⟨i, m, g, (Z.obj (op ⦋m⦌)).map f x, hi, hg, by rw [← map_act, hx]⟩

/-- The inclusions of the image and the collapsed simplices are weak homotopy equivalences. -/
theorem isWeakEquivalence_part_ι [∀ a, Mono (α.app a)] (h : ∀ a, IsWeakEquivalence (α.app a)) :
    ∀ n k, k ≤ n → IsWeakEquivalence (part α n k).ι := by
  have hzero : ∀ n, IsWeakEquivalence (part α n 0).ι := fun n ↦ by
    have e : part α n 0 = SSet.Subcomplex.range (α.app (op ⦋n⦌)) := by
      ext l y
      exact ⟨fun hy ↦ hy.resolve_right fun ⟨_, _, _, _, hi, _⟩ ↦ Nat.not_lt_zero _ hi, Or.inl⟩
    rw [e]
    refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange _)).of_comp_left ?_
    rw [SSet.Subcomplex.toRange_ι]
    exact h _
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact hzero 0
  | succ n ih =>
    intro k
    induction k with
    | zero => exact fun _ ↦ hzero _
    | succ k ihk =>
      intro hk
      let i : Fin (n + 1) := ⟨k, hk⟩
      let s : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ i
      let δ : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ i.succ
      have hδs : δ ≫ s = 𝟙 _ := SimplexCategory.δ_comp_σ_succ
      have hret : ∀ {l} (y : (Z.obj (op ⦋n⦌)).obj l), act Z δ (act Z s y) = y := fun y ↦ by
        rw [← act_comp, hδs, act_id]
      have hpre : (part α (n + 1) k).preimage (Z.map s.op) = part α n k := by
        ext l y
        constructor
        · rintro (hy | ⟨j, m, g, x, hj, hg, hx⟩)
          · refine Or.inl ?_
            rw [← hret y]
            exact mem_range_act α δ hy
          · refine Or.inr ⟨⟨j, by omega⟩, m, δ ≫ g, x, hj, ?_, ?_⟩
            · change g.toOrderHom (i.succ.succAbove _) = g.toOrderHom (i.succ.succAbove _)
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i]; omega),
                Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i]; omega)]
              convert hg using 2 <;> exact congrArg _ (Fin.ext rfl)
            · rw [act_comp, hx]
              exact hret y
        · rintro (hy | ⟨j, m, g, x, hj, hg, hx⟩)
          · exact Or.inl (mem_range_act α s hy)
          · refine Or.inr ⟨j.castSucc, m, s ≫ g, x, hj, ?_, ?_⟩
            · change g.toOrderHom (i.predAbove _) = g.toOrderHom (i.predAbove _)
              rw [Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i]; omega),
                Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i]; omega)]
              convert hg using 2 <;> exact Fin.ext rfl
            · rw [act_comp, hx]
      have hle : part α (n + 1) k ≤ part α (n + 1) (k + 1) := fun l y hy ↦
        hy.imp id fun ⟨j, m, g, x, hj, hg, hx⟩ ↦ ⟨j, m, g, x, hj.trans k.lt_succ_self, hg, hx⟩
      have step : IsWeakEquivalence (SSet.Subcomplex.homOfLE hle) := by
        refine isWeakEquivalence_homOfLE_of_attach hle (Z.map s.op)
          (fun l y ↦ Or.inr ⟨i, n, s, y, Nat.lt_succ_self k,
            (Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm, rfl⟩) ?_
          (fun l y y' _ e ↦ by rw [← hret y, ← hret y']; exact congrArg (act Z δ) e)
          (hpre.symm ▸ ih k (Nat.lt_succ_iff.1 hk))
        rintro l z (hz | ⟨j, m, g, x, hj, hg, hx⟩)
        · exact Or.inl (Or.inl hz)
        · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | hj'
          · exact Or.inl (Or.inr ⟨j, m, g, x, hj', hg, hx⟩)
          · obtain rfl : j = i := Fin.ext hj'
            obtain ⟨g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g i hg
            exact Or.inr ⟨act Z g' x, by rw [← hx, act_comp]⟩
      exact step.of_comp_left (by
        rw [SSet.Subcomplex.homOfLE_ι]
        exact ihk (Nat.le_of_succ_le hk))

/-- A simplex acted on from a smaller degree is collapsed. -/
theorem collapsed_of_lt {n m : ℕ} {l : SimplexCategoryᵒᵖ} (hm : m < n) (g : ⦋n⦌ ⟶ ⦋m⦌)
    (x : (Z.obj (op ⦋m⦌)).obj l) : Collapsed Z n n (act Z g x) := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hg : ¬ Function.Injective g.toOrderHom := fun hi ↦ by
    have := Fintype.card_le_of_injective _ hi
    simp at this
    omega
  obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective g hg
  exact ⟨i, m, SimplexCategory.σ i ≫ θ, x, i.2,
    congrArg θ.toOrderHom
      ((Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm), rfl⟩

/-- The part of the diagonal from the image or from degrees below `n`. -/
def skel (n : ℕ) : (diag.obj Z).Subcomplex where
  obj l := {z | z ∈ (SSet.Subcomplex.range (α.app l)).obj l ∨
    ∃ (m : ℕ) (_ : m < n) (θ : l.unop ⟶ ⦋m⦌) (y : (Z.obj (op ⦋m⦌)).obj l), act Z θ y = z}
  map {l l'} f z h := by
    show (diag.obj Z).map f z ∈ (SSet.Subcomplex.range (α.app l')).obj l' ∨ _
    have e : (diag.obj Z).map f z = (Z.obj l').map f (act Z f.unop z) := rfl
    rw [e]
    refine h.imp (fun hz ↦ (SSet.Subcomplex.range (α.app l')).map f
      (mem_range_act α f.unop hz)) ?_
    rintro ⟨m, hm, θ, y, rfl⟩
    refine ⟨m, hm, f.unop ≫ θ, (Z.obj (op ⦋m⦌)).map f y, ?_⟩
    rw [← map_act, act_comp]

variable (Z) in
/-- The simplices of one degree, times the simplex, mapped to the diagonal. -/
def cellMap (n : ℕ) : Z.obj (op ⦋n⦌) ⊗ Δ[n] ⟶ diag.obj Z where
  app _ := ↾fun z ↦ act Z (SSet.stdSimplex.objEquiv z.2) z.1
  naturality l l' f := by
    ext z
    refine Eq.trans ?_ (congrArg ((Z.obj l').map f)
      (act_comp Z f.unop (SSet.stdSimplex.objEquiv z.2) z.1))
    exact (map_act Z _ f z.1).symm

/-- A surjective monotone map of finite ordinals has a monotone section through each point. -/
theorem exists_section {a n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} (hθ : Function.Surjective θ.toOrderHom)
    (p : Fin (a + 1)) :
    ∃ s : ⦋n⦌ ⟶ ⦋a⦌, s ≫ θ = 𝟙 _ ∧ s.toOrderHom (θ.toOrderHom p) = p := by
  classical
  choose c hc using hθ
  let f : Fin (n + 1) → Fin (a + 1) := fun i ↦ if i = θ.toOrderHom p then p else c i
  have hf : ∀ i, θ.toOrderHom (f i) = i := fun i ↦ by
    by_cases h : i = θ.toOrderHom p
    · simp [f, h]
    · simp [f, h, hc]
  refine ⟨SimplexCategory.Hom.mk ⟨f, fun i j hij ↦ ?_⟩, ?_, if_pos rfl⟩
  · rcases le_total (f i) (f j) with h | h
    · exact h
    · have := θ.toOrderHom.monotone h
      rw [hf, hf] at this
      rw [le_antisymm hij this]
  · ext i : 3
    exact hf i

/-- A simplex of the image of a cell which is not collapsed determines its preimage. -/
theorem eq_of_act_eq {a n : ℕ} {l : SimplexCategoryᵒᵖ} {θ θ' : ⦋a⦌ ⟶ ⦋n⦌}
    (hθ : Function.Surjective θ.toOrderHom) {y y' : (Z.obj (op ⦋n⦌)).obj l}
    (hy : y ∉ (part α n n).obj l) (e : act Z θ y = act Z θ' y') : y = y' ∧ θ = θ' := by
  have key : ∀ s : ⦋n⦌ ⟶ ⦋a⦌, s ≫ θ = 𝟙 _ → s ≫ θ' = 𝟙 _ ∧ y = y' := fun s hs ↦ by
    have hy' : act Z (s ≫ θ') y' = y := by rw [act_comp, ← e, ← act_comp, hs, act_id]
    have hinj : Function.Injective (s ≫ θ').toOrderHom := by
      by_contra hni
      cases n with
      | zero => exact hni (Function.injective_of_subsingleton (α := Fin 1) _)
      | succ n =>
        obtain ⟨i, g, hg⟩ := SimplexCategory.eq_σ_comp_of_not_injective (s ≫ θ') hni
        refine hy (Or.inr ⟨i, n + 1, s ≫ θ', y', i.2, ?_, hy'⟩)
        rw [hg]
        exact congrArg g.toOrderHom
          ((Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm)
    have : Mono (s ≫ θ') := SimplexCategory.mono_iff_injective.2 hinj
    have hid := SimplexCategory.eq_id_of_mono (s ≫ θ')
    exact ⟨hid, by rw [← hy', hid, act_id]⟩
  refine ⟨(key _ (exists_section hθ 0).choose_spec.1).2, ?_⟩
  ext p : 3
  obtain ⟨s, hs, hsp⟩ := exists_section hθ p
  have hp : (s ≫ θ').toOrderHom (θ.toOrderHom p) = θ'.toOrderHom p :=
    congrArg θ'.toOrderHom hsp
  rw [(key s hs).1] at hp
  exact hp

/-- A point of a cell lies in the previous stage exactly when its first factor is in the image or
collapsed or its second lies on the boundary. -/
theorem preimage_cellMap (n : ℕ) :
    (skel α n).preimage (cellMap Z n) = (part α n n).unionProd ∂Δ[n] := by
  ext l ⟨y, t⟩
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective t
  obtain ⟨⟨a⟩, rfl⟩ : ∃ j : SimplexCategory, l = op j := ⟨l.unop, rfl⟩
  have hval : (cellMap Z n).app (op ⦋a⦌) (y, SSet.stdSimplex.objEquiv.symm θ) = act Z θ y :=
    congrArg (act Z · y) (SSet.stdSimplex.objEquiv.{u}.apply_symm_apply θ)
  refine Iff.trans ?_ (SSet.Subcomplex.mem_unionProd_iff _ _ _).symm
  constructor
  · intro hz
    by_cases hθ : Function.Surjective θ.toOrderHom
    · refine Or.inr ?_
      obtain ⟨c, hc, -⟩ := exists_section hθ 0
      have hret : act Z c (act Z θ y) = y := by rw [← act_comp, hc, act_id]
      rcases (hval ▸ hz : act Z θ y ∈ (skel α n).obj (op ⦋a⦌)) with h | ⟨m, hm, θ', y', h⟩
      · exact Or.inl (hret ▸ mem_range_act α c h)
      · refine Or.inr ?_
        rw [← hret, ← h, ← act_comp]
        exact collapsed_of_lt hm _ _
    · exact Or.inl fun h ↦ hθ h
  · intro h
    change (cellMap Z n).app _ _ ∈ (skel α n).obj _
    rw [hval]
    rcases h with h | (h | ⟨i, m, g, x, -, hg, rfl⟩)
    · cases n with
      | zero => exact (h fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      | succ n =>
        obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ h
        exact Or.inr ⟨n, n.lt_succ_self, θ', act Z (SimplexCategory.δ i) y,
          (act_comp Z _ _ y).symm⟩
    · exact Or.inl (mem_range_act α θ h)
    · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := i.2; omega⟩
      obtain ⟨g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g i hg
      exact Or.inr ⟨n, n.lt_succ_self, θ ≫ SimplexCategory.σ i, act Z g' x, by
        rw [act_comp, act_comp]⟩

/-- **The diagonal of a degreewise acyclic monomorphism** of bisimplicial sets is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_diag_map_of_mono [∀ a, Mono (α.app a)]
    (h : ∀ a, IsWeakEquivalence (α.app a)) : IsWeakEquivalence (diag.map α) := by
  have hle : ∀ n, skel α n ≤ skel α (n + 1) := fun n l z hz ↦
    hz.imp id fun ⟨m, hm, h'⟩ ↦ ⟨m, hm.trans n.lt_succ_self, h'⟩
  have hskel : IsWeakEquivalence (skel α 0).ι := by
    refine isWeakEquivalence_ι_of_chain (skel α) hle (fun l z ↦ ⟨l.unop.len + 1,
      Or.inr ⟨l.unop.len, Nat.lt_succ_self _, 𝟙 _, z, act_id Z _⟩⟩) fun n ↦ ?_
    refine isWeakEquivalence_homOfLE_of_attach (hle n) (cellMap Z n)
      (fun l z ↦ Or.inr ⟨n, n.lt_succ_self, _, z.1, rfl⟩) ?_ ?_ ?_
    · rintro l z (hz | ⟨m, hm, θ, y, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hm' | rfl
        · exact Or.inl (Or.inr ⟨m, hm', θ, y, rfl⟩)
        · exact Or.inr ⟨(y, SSet.stdSimplex.objEquiv.{u}.symm θ),
            congrArg (act Z · y) (SSet.stdSimplex.objEquiv.{u}.apply_symm_apply θ)⟩
    · intro l z z' hz e
      obtain ⟨⟨a⟩, rfl⟩ : ∃ j : SimplexCategory, l = op j := ⟨l.unop, rfl⟩
      have hz' : z ∉ ((part α n n).unionProd ∂Δ[n]).obj _ := by
        rw [← preimage_cellMap]
        exact hz
      have hz'' := (SSet.Subcomplex.mem_unionProd_iff _ _ _).not.1 hz'
      obtain ⟨h₁, h₂⟩ := eq_of_act_eq α (of_not_not (not_or.1 hz'').1) (not_or.1 hz'').2 e
      exact Prod.ext h₁ (SSet.stdSimplex.objEquiv.injective h₂)
    · rw [preimage_cellMap]
      exact (isWeakEquivalence_part_ι α h n n le_rfl).unionProd_ι _
  have e : skel α 0 = SSet.Subcomplex.range (diag.map α) := by
    ext l z
    exact ⟨fun hz ↦ hz.resolve_right fun ⟨_, hm, _⟩ ↦ Nat.not_lt_zero _ hm, Or.inl⟩
  rw [e] at hskel
  have : ∀ l, Mono ((diag.map α).app l) := fun l ↦
    (inferInstanceAs (Mono ((α.app l).app l)))
  have : Mono (diag.map α) := NatTrans.mono_of_mono_app _
  rw [← SSet.Subcomplex.toRange_ι (diag.map α)]
  exact (isWeakEquivalence_of_isIso _).comp hskel

end CobordismProgram.Bisimplicial
