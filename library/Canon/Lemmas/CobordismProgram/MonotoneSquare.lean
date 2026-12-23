import Canon.Lemmas.HigherCat.ZeroLineSquareAdjoint
import Canon.Lemmas.HigherCat.ZeroLineSquareSegal
import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# The unit and the object `Z` with 2-morphisms in one direction

In the 2-category of the unit and the object `Z` (`Canon.Lemmas.HigherCat.ZeroLineSquare`) the
2-morphisms that are as large as possible at their source form a sub-2-category, and so do those
that are as large as possible at their target.  In the first one there is a 2-morphism from `f`
to `g` exactly when `f ≤ g`, in the second one exactly when `g ≤ f`.  Both are closed under the
product, so they are symmetric monoidal, with the same objects and 1-morphisms.  They tell right
adjoints from left adjoints: in the first the idempotent of the unit that factors through `Z`
has a 2-morphism to the identity and none from it, in the second it is the other way round.

## Main definitions

* `HigherCat.monotoneSquares up i j`: the pasting diagrams of one of the two sub-2-categories;
  `up` says whether the 2-morphisms go upwards.
* `HigherCat.monotoneSquareGamma up`: the functor from Segal's category.

## Main results

* `HigherCat.isSymmetricMonoidal_monotoneSquareGamma`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The pasting diagrams all of whose 2-morphisms have the truth value of their source, for
`up = true`, or of their target, for `up = false`. -/
def monotoneSquares (up : Bool) (i j : ℕ) : Submonoid (ZeroLineSquare i j) where
  carrier := {s | ∀ a b u v, u ≤ v → s.val a b u v = bif up then s.val a b u u else s.val a b v v}
  one_mem' a b u v _ := by cases up <;> rfl
  mul_mem' {s t} hs ht a b u v h := by
    simp only [ZeroLineSquare.mul_val, hs a b u v h, ht a b u v h]
    cases up <;> rfl

variable {up : Bool} {i j i' j' : ℕ}

/-- The product of monotone diagrams is monotone in each factor. -/
instance monotoneSquares.instMulLeftMono : MulLeftMono (monotoneSquares up i j) :=
  ⟨fun s _ _ h => ZeroLineSquare.instMulLeftMono.elim s.1 h⟩

/-- Restriction along monotone maps, on monotone diagrams. -/
def monotoneSquares.reindex (up : Bool) (ψ : Fin (i' + 1) →o Fin (i + 1))
    (φ : Fin (j' + 1) →o Fin (j + 1)) : monotoneSquares up i j →* monotoneSquares up i' j' :=
  ((ZeroLineSquare.reindex ψ φ).comp (monotoneSquares up i j).subtype).codRestrict _
    fun s _ _ _ _ h => s.2 _ _ _ _ (φ.monotone h)

/-- Restriction of monotone diagrams is monotone. -/
theorem monotoneSquares.reindex_monotone (ψ : Fin (i' + 1) →o Fin (i + 1))
    (φ : Fin (j' + 1) →o Fin (j + 1)) : Monotone (monotoneSquares.reindex up ψ φ) :=
  fun _ _ h => ZeroLineSquare.reindex_monotone ψ φ h

/-- The inclusion of monotone diagrams is monotone. -/
theorem monotoneSquares.subtype_monotone : Monotone (monotoneSquares up i j).subtype :=
  fun _ _ h => h

/-- A chain of diagrams whose entries are monotone, as a chain of monotone diagrams. -/
def monotoneSquares.restrict {m : ℕ} (c : MonoidChain (ZeroLineSquare i j) m)
    (h : ∀ P Q, c.1 P Q ∈ monotoneSquares up i j) : MonoidChain (monotoneSquares up i j) m :=
  ⟨fun P Q => ⟨c.1 P Q, h P Q⟩, fun P Q hPQ => Subtype.ext (c.2.1 P Q hPQ),
    fun P Q R h₁ h₂ => Subtype.ext (c.2.2 P Q R h₁ h₂)⟩

/-- The chains of monotone diagrams as chains of diagrams. -/
theorem monotoneSquares.mapHom_injective (m : ℕ) :
    Function.Injective (MonoidChain.mapHom (monotoneSquares up i j).subtype
      monotoneSquares.subtype_monotone m) := fun _ _ h =>
  Subtype.ext (funext fun P => funext fun Q =>
    Subtype.ext (congrArg (fun c : MonoidChain (ZeroLineSquare i j) m => c.1 P Q) h))

/-- A diagram is monotone as soon as its 2-morphisms between consecutive chains are. -/
theorem monotoneSquares.mem_of_steps {s : ZeroLineSquare i j}
    (h : ∀ a b (t : Fin j), s.val a b t.castSucc t.succ =
      bif up then s.val a b t.castSucc t.castSucc else s.val a b t.succ t.succ) :
    s ∈ monotoneSquares up i j := by
  intro a b u v huv
  induction v using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 huv
    cases up <;> rfl
  | succ t ih =>
    rcases huv.lt_or_eq with hlt | rfl
    · have hu : u ≤ t.castSucc := Fin.le_castSucc_iff.2 hlt
      have h₁ := s.and₂ a b u t.castSucc t.succ hu t.castSucc_lt_succ.le
      have h₃ := s.and₂ a b u t.castSucc t.castSucc hu le_rfl
      have ht := h a b t
      have hu' := ih hu
      cases up <;> simp only [cond_true, cond_false] at ht hu' ⊢
      · rw [← h₁, hu', ht]
        have h₄ := s.and₂ a b t.castSucc t.castSucc t.succ le_rfl t.castSucc_lt_succ.le
        rw [ht] at h₄
        exact h₄
      · rw [← h₁, hu', ht]
        rw [hu'] at h₃
        exact h₃
    · cases up <;> rfl

/-- A diagram is monotone as soon as its restrictions to single 1-morphisms and to objects
are. -/
theorem monotoneSquares.mem_of_cols {s : ZeroLineSquare i j}
    (h₀ : ∀ a u v, u ≤ v → s.val a a u v = bif up then s.val a a u u else s.val a a v v)
    (h₁ : ∀ (t : Fin i) u v, u ≤ v → s.val t.castSucc t.succ u v =
      bif up then s.val t.castSucc t.succ u u else s.val t.castSucc t.succ v v) :
    s ∈ monotoneSquares up i j := by
  have key : ∀ a b u v, a ≤ b → u ≤ v →
      s.val a b u v = bif up then s.val a b u u else s.val a b v v := by
    intro a b u v hab huv
    induction b using Fin.induction with
    | zero =>
      obtain rfl := Fin.le_zero_iff.1 hab
      exact h₀ 0 u v huv
    | succ t ih =>
      rcases hab.lt_or_eq with hlt | rfl
      · have ha : a ≤ t.castSucc := Fin.le_castSucc_iff.2 hlt
        have hs := fun u v => (s.and₁ a t.castSucc t.succ u v ha t.castSucc_lt_succ.le).symm
        have h := ih ha
        have ht := h₁ t u v huv
        rw [hs u v, hs u u, hs v v, h, ht]
        cases up <;> rfl
      · exact h₀ _ u v huv
  intro a b u v huv
  rcases le_total a b with hab | hab
  · exact key a b u v hab huv
  · rw [s.symm₁ a b u v, s.symm₁ a b u u, s.symm₁ a b v v]
    exact key b a u v hab huv

/-- The nerve in the direction of the 2-morphisms of the tuples of monotone diagrams. -/
def monotoneSquareRow (up : Bool) (m i : ℕ) : SSet.{0} where
  obj j := MonoidChain (monotoneSquares up i j.unop.len) m
  map φ := ↾(MonoidChain.mapHom (monotoneSquares.reindex up OrderHom.id φ.unop.toOrderHom)
    (monotoneSquares.reindex_monotone _ _) m)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve in the direction of the 1-morphisms of the tuples of monotone diagrams. -/
def monotoneSquareCol (up : Bool) (m j : ℕ) : SSet.{0} where
  obj i := MonoidChain (monotoneSquares up i.unop.len j) m
  map ψ := ↾(MonoidChain.mapHom (monotoneSquares.reindex up ψ.unop.toOrderHom OrderHom.id)
    (monotoneSquares.reindex_monotone _ _) m)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the nerves in the direction of the 2-morphisms. -/
def monotoneSquareRow.ι (up : Bool) (m i : ℕ) : monotoneSquareRow up m i ⟶ zeroSquareRow m i where
  app j := ↾(MonoidChain.mapHom (monotoneSquares up i j.unop.len).subtype
    monotoneSquares.subtype_monotone m)
  naturality _ _ _ := rfl

/-- The inclusion of the nerves in the direction of the 1-morphisms. -/
def monotoneSquareCol.ι (up : Bool) (m j : ℕ) : monotoneSquareCol up m j ⟶ zeroSquareCol m j where
  app i := ↾(MonoidChain.mapHom (monotoneSquares up i.unop.len j).subtype
    monotoneSquares.subtype_monotone m)
  naturality _ _ _ := rfl

/-- The nerve in the direction of the 2-morphisms is strict Segal. -/
instance monotoneSquareRow.isStrictSegal (up : Bool) (m i : ℕ) :
    (monotoneSquareRow up m i).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      refine monotoneSquares.mapHom_injective m (((zeroSquareRow.isStrictSegal m i).segal n).1 ?_)
      exact congrArg (fun p => p.map (monotoneSquareRow.ι up m i)) h
    · intro p
      obtain ⟨c, hc⟩ := ((zeroSquareRow.isStrictSegal m i).segal n).2
        (p.map (monotoneSquareRow.ι up m i))
      have hmem : ∀ P Q, (show MonoidChain (ZeroLineSquare i n) m from c).1 P Q ∈
          monotoneSquares up i n := by
        intro P Q
        refine monotoneSquares.mem_of_steps fun a b t => ?_
        have e := congrArg (fun q =>
          ((show MonoidChain (ZeroLineSquare i 1) m from q.arrow t).1 P Q)) hc
        have e₀ := congrArg (fun s => s.val a b 0 0) e
        have e₁ := congrArg (fun s => s.val a b 1 1) e
        have e₂ := congrArg (fun s => s.val a b 0 1) e
        have hp := ((show MonoidChain (monotoneSquares up i 1) m from p.arrow t).1 P Q).2 a b
          0 1 (by decide)
        refine e₂.trans (hp.trans ?_)
        cases up
        · exact e₁.symm
        · exact e₀.symm
      refine ⟨monotoneSquares.restrict c hmem, SSet.Path.ext ?_ ?_⟩
      · funext w
        exact monotoneSquares.mapHom_injective m (congrArg (fun q => q.vertex w) hc)
      · funext t
        exact monotoneSquares.mapHom_injective m (congrArg (fun q => q.arrow t) hc)

/-- The nerve in the direction of the 1-morphisms is strict Segal. -/
instance monotoneSquareCol.isStrictSegal (up : Bool) (m j : ℕ) :
    (monotoneSquareCol up m j).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      refine monotoneSquares.mapHom_injective m (((zeroSquareCol.isStrictSegal m j).segal n).1 ?_)
      exact congrArg (fun p => p.map (monotoneSquareCol.ι up m j)) h
    · intro p
      obtain ⟨c, hc⟩ := ((zeroSquareCol.isStrictSegal m j).segal n).2
        (p.map (monotoneSquareCol.ι up m j))
      have hmem : ∀ P Q, (show MonoidChain (ZeroLineSquare n j) m from c).1 P Q ∈
          monotoneSquares up n j := by
        intro P Q
        refine monotoneSquares.mem_of_cols (fun a u v huv => ?_) fun t u v huv => ?_
        · have e := congrArg (fun q =>
            ((show MonoidChain (ZeroLineSquare 0 j) m from q.vertex a).1 P Q)) hc
          have hp := ((show MonoidChain (monotoneSquares up 0 j) m from p.vertex a).1 P Q).2 0 0
            u v huv
          refine (congrArg (fun s => s.val 0 0 u v) e).trans (hp.trans ?_)
          cases up
          · exact (congrArg (fun s => s.val 0 0 v v) e).symm
          · exact (congrArg (fun s => s.val 0 0 u u) e).symm
        · have e := congrArg (fun q =>
            ((show MonoidChain (ZeroLineSquare 1 j) m from q.arrow t).1 P Q)) hc
          have hp := ((show MonoidChain (monotoneSquares up 1 j) m from p.arrow t).1 P Q).2 0 1
            u v huv
          refine (congrArg (fun s => s.val 0 1 u v) e).trans (hp.trans ?_)
          cases up
          · exact (congrArg (fun s => s.val 0 1 v v) e).symm
          · exact (congrArg (fun s => s.val 0 1 u u) e).symm
      refine ⟨monotoneSquares.restrict c hmem, SSet.Path.ext ?_ ?_⟩
      · funext w
        exact monotoneSquares.mapHom_injective m (congrArg (fun q => q.vertex w) hc)
      · funext t
        exact monotoneSquares.mapHom_injective m (congrArg (fun q => q.arrow t) hc)

/-- The 2-uple simplicial space of `m`-tuples of monotone diagrams. -/
def monotoneSquareSpace (up : Bool) (m : ℕ) : NUpleSimplicialSpace.{0} 2 where
  obj k := discrete.obj (MonoidChain (monotoneSquares up (k.unop 0).len (k.unop 1).len) m)
  map f := discrete.map (↾(MonoidChain.mapHom
    (monotoneSquares.reindex up (f.unop 0).toOrderHom (f.unop 1).toOrderHom)
    (monotoneSquares.reindex_monotone _ _) m))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two sub-2-categories of the 2-category of the unit and the object `Z`, under the product,
as functors from Segal's category. -/
def monotoneSquareGamma (up : Bool) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 where
  obj m := monotoneSquareSpace up m
  map {m k} φ :=
    { app := fun K => discrete.map (↾(MonoidChain.push
        (M := monotoneSquares up (K.unop 0).len (K.unop 1).len) φ.hom.toFun))
      naturality := by
        intro K K' f
        ext l c
        exact (MonoidChain.mapHom_push _ _ φ.hom.toFun c).symm }
  map_id m := by
    apply NatTrans.ext
    funext K
    ext l c
    exact MonoidChain.push_id c
  map_comp {m k r} φ ψ := by
    apply NatTrans.ext
    funext K
    ext l c
    exact MonoidChain.push_comp φ.hom.toFun ψ.hom.toFun ψ.hom.map_point c

/-- A monotone diagram without 1-morphisms is determined by its object. -/
theorem monotoneSquares.ext_of_zero {j : ℕ} {s t : monotoneSquares up 0 j}
    (h : s.1.val 0 0 0 0 = t.1.val 0 0 0 0) : s = t :=
  Subtype.ext (ZeroLineSquare.ext_of_zero h)

/-- The two sub-2-categories are symmetric monoidal 2-fold Segal spaces. -/
theorem isSymmetricMonoidal_monotoneSquareGamma (up : Bool) :
    IsSymmetricMonoidal (monotoneSquareGamma up) := by
  refine ⟨fun m => ⟨fun a x => ?_, fun a x => ?_⟩, fun m k =>
    (isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m)
          (c : MonoidChain (monotoneSquares up (k.unop 0).len (k.unop 1).len) m) =>
        MonoidChain.push (SegalGamma.segalMorphism m β).hom.toFun c)).2
      (MonoidChain.bijective_push_segalMorphism _ m)⟩
  · induction a using Fin.lastCases with
    | last => exact isSegalSpace_comp_discrete_of_isStrictSegal (monotoneSquareRow up m (x 0).len)
    | cast a =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact isSegalSpace_comp_discrete_of_isStrictSegal (monotoneSquareCol up m (x 1).len)
  · induction a using Fin.lastCases with
    | last => exact isEssentiallyConstant_freeze_last _ x
    | cast a =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      intro y
      have hbij : Function.Bijective (MonoidChain.mapHom
          (monotoneSquares.reindex up (i := 0) (j := 0) (i' := 0) (j' := (y 1).len) OrderHom.id
            ((toZero y) 1).toOrderHom) (monotoneSquares.reindex_monotone _ _) m) := by
        refine ⟨fun c c' h => Subtype.ext (funext fun P => funext fun Q =>
          monotoneSquares.ext_of_zero ?_), fun d => ?_⟩
        · have h' := congrArg (fun d : MonoidChain (monotoneSquares up 0 (y 1).len) m =>
            (d.1 P Q).1.val 0 0 0 0) h
          exact ((c.1 P Q).1.glob 0 _ _).symm.trans (h'.trans ((c'.1 P Q).1.glob 0 _ _))
        · exact ⟨MonoidChain.mapHom (monotoneSquares.reindex up OrderHom.id
              (OrderHom.const (Fin 1) (0 : Fin ((y 1).len + 1))))
              (monotoneSquares.reindex_monotone _ _) m d,
            Subtype.ext (funext fun P => funext fun Q => monotoneSquares.ext_of_zero rfl)⟩
      have : IsIso (↾(MonoidChain.mapHom
          (monotoneSquares.reindex up (i := 0) (j := 0) (i' := 0) (j' := (y 1).len) OrderHom.id
            ((toZero y) 1).toOrderHom) (monotoneSquares.reindex_monotone _ _) m)) :=
        (isIso_iff_bijective _).2 hbij
      show IsWeakEquivalence (discrete.map (↾(MonoidChain.mapHom
          (monotoneSquares.reindex up (i := 0) (j := 0) (i' := 0) (j' := (y 1).len) OrderHom.id
            ((toZero y) 1).toOrderHom) (monotoneSquares.reindex_monotone _ _) m)))
      exact isWeakEquivalence_of_isIso _

end HigherCat
