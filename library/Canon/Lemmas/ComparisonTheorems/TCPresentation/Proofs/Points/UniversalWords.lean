import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Unary
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Unit
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.DeligneCodes
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Places
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.UniversalCell

/-!
# Words for products are universal

In a level diagram of the Morita 3-category the products are Deligne products.  So the functor of
a spine that gives the cell of a subset over one step is universal: it is a Deligne product of the
cells of the colours in the subset.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.IsUniversalOn`: a functor is universal in given variables.
* `ComparisonTheorems.TCPresentation.Points.Word.isUniversalOn`: the words over one step are universal.
-/

universe w

noncomputable section

open CategoryTheory CategoryTheory.Limits Canon

namespace ComparisonTheorems.TCPresentation.Points

/-! ### Functors that are universal in some of their variables -/

section Variables

variable {k : Type w} [Field k] {I : Type} [DecidableEq I] {C : I → RexCat.{w, w, w + 1} k}
  {D D₁ D₂ : RexCat.{w, w, w + 1} k}

/-- The functor `F` of several variables depends only on the variables in `A`, and it is universal
as a functor of these. -/
def IsUniversalOn (A : I → Prop) (F : (∀ i, C i) ⥤ D) : Prop :=
  ∃ G : (∀ i : {i // A i}, C i.1) ⥤ D, IsUniversalMultilinear k G ∧
    F = Pi.comap (fun i => (C i : Type (w + 1))) Subtype.val ⋙ G

/-- The set of variables can be described in another way. -/
theorem IsUniversalOn.congr {A B : I → Prop} (h : ∀ i, A i ↔ B i) {F : (∀ i, C i) ⥤ D}
    (hF : IsUniversalOn A F) : IsUniversalOn B F := by
  obtain rfl : A = B := funext fun i => propext (h i)
  exact hF

/-- A functor isomorphic to one that is universal in some variables is so, if it depends only on
these. -/
theorem IsUniversalOn.of_iso {A : I → Prop} [∀ i, Nonempty (C i)] {F F' : (∀ i, C i) ⥤ D}
    (hF : IsUniversalOn A F) (e : F ≅ F') (h : DependsOn k A F') : IsUniversalOn A F' := by
  obtain ⟨G, hG, rfl⟩ := hF
  obtain ⟨G', -, rfl⟩ := h
  have := essSurj_comap_val (fun i => (C i : Type (w + 1))) A
  have := full_comap_val (fun i => (C i : Type (w + 1))) A
  obtain ⟨η, hη, -⟩ := existsUnique_whiskerLeft_eq _ e.hom
  obtain ⟨θ, hθ, -⟩ := existsUnique_whiskerLeft_eq _ e.inv
  let P := Pi.comap (fun i => (C i : Type (w + 1))) (Subtype.val : {i // A i} → I)
  refine ⟨G', hG.of_iso ⟨η, θ, ?_, ?_⟩, rfl⟩
  · refine (existsUnique_whiskerLeft_eq P (𝟙 (P ⋙ G))).unique ?_ rfl
    rw [Functor.whiskerLeft_comp, hη, hθ, e.hom_inv_id]
  · refine (existsUnique_whiskerLeft_eq P (𝟙 (P ⋙ G'))).unique ?_ rfl
    rw [Functor.whiskerLeft_comp, hη, hθ, e.inv_hom_id]

/-- The projection to a variable is universal in this variable. -/
theorem isUniversalOn_eval (i : I) [Nonempty (C i)] :
    IsUniversalOn (fun j => j = i) (Pi.eval (fun i => (C i : Type (w + 1))) i) :=
  ⟨Pi.eval (fun j : {j // j = i} => (C j.1 : Type (w + 1))) ⟨i, rfl⟩,
    isUniversalMultilinear_eval_comp (C := fun j : {j // j = i} => (C j.1 : Type (w + 1)))
      (a := ⟨i, rfl⟩) (fun j => Subtype.ext j.2) (𝟭 (C i))
        ⟨inferInstance, inferInstance, inferInstance⟩, rfl⟩

/-- The two members of a family with two members. -/
abbrev two (D₁ D₂ : RexCat.{w, w, w + 1} k) : Bool → RexCat.{w, w, w + 1} k
  | true => D₁
  | false => D₂

/-- A universal functor of two variables, applied to functors that are universal in disjoint sets of
variables, is universal in all of these. -/
theorem IsUniversalOn.prod {A₁ A₂ A : I → Prop} (hA : ∀ i, A i ↔ A₁ i ∨ A₂ i)
    (hA' : ∀ i, A₁ i → ¬ A₂ i) {F₁ : (∀ i, C i) ⥤ D₁} (h₁ : IsUniversalOn A₁ F₁)
    {F₂ : (∀ i, C i) ⥤ D₂} (h₂ : IsUniversalOn A₂ F₂) {T : D₁ ⥤ D₂ ⥤ D}
    (hT : IsUniversalMultilinear k (C := fun b => (two D₁ D₂ b : Type (w + 1)))
      (evalPair (fun b => (two D₁ D₂ b : Type (w + 1))) true false ⋙ Functor.uncurry.obj T)) :
    IsUniversalOn A (F₁.prod' F₂ ⋙ Functor.uncurry.obj T) := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  let B : Bool → I → Prop := fun b => cond b A₁ A₂
  have hB : ∀ b i, B b i → A i := fun b i h => by
    cases b
    · exact (hA i).2 (.inr h)
    · exact (hA i).2 (.inl h)
  let ι : ∀ b, {i // B b i} → {i // A i} := fun b i => ⟨i.1, hB b i.1 i.2⟩
  let G : ∀ b, (∀ i : {i // B b i}, C i.1) ⥤ two D₁ D₂ b
    | true => G₁
    | false => G₂
  have hG : ∀ b, IsUniversalMultilinear k (G b) := fun b => by
    cases b
    · exact hG₂
    · exact hG₁
  have hι : Function.Bijective fun p : Σ b, {i // B b i} => ι p.1 p.2 := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨b, i, hi⟩ ⟨b', i', hi'⟩ h
      obtain rfl : i = i' := congrArg (fun i : {i // A i} => i.1) h
      cases b <;> cases b'
      · rfl
      · exact absurd hi (hA' i hi')
      · exact absurd hi' (hA' i hi)
      · rfl
    · obtain ⟨i, hi⟩ := i
      rcases (hA i).1 hi with h | h
      · exact ⟨⟨true, i, h⟩, rfl⟩
      · exact ⟨⟨false, i, h⟩, rfl⟩
  refine ⟨_, isUniversal_iff.1 ((IsUniversal.substitution (C := fun i : {i // A i} => C i.1) ι hι
    (T := G) fun b => isUniversal_iff.2 (hG b)).comp (isUniversal_iff.2 hT)), rfl⟩

end Variables

/-! ### Universal words -/

section Words

variable {k : Type w} [Field k]

/-- The category of a code, with its objects in a larger universe, is finite. -/
theorem isFiniteAbelian_big (A : FiniteCode k) : TensorCat.IsFiniteAbelian k (big A) := by
  have : HasFiniteProducts (big A) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (down A)⟩
  let _ : Abelian (big A) := abelianOfEquivalence (down A)
  have : IsFiniteCategory k (big A) := isFiniteCategory_of_equivalence (down A)
  exact .ofOther k (big A)

/-- A Deligne product of the categories of codes is one of the categories with objects in a larger
universe. -/
theorem isDeligneTensorProduct_bigBifunctor {A B C : FiniteCode k} {T : A.Obj ⥤ B.Obj ⥤ C.Obj}
    (hT : IsDeligneProduct k T) : TensorCat.IsDeligneTensorProduct k (bigBifunctor T) := by
  have h (A : FiniteCode k) : (up A).asEquivalence.functor.Additive :=
    inferInstanceAs (up A).Additive
  have h' (A : FiniteCode k) : (up A).asEquivalence.functor.Linear k :=
    inferInstanceAs ((up A).Linear k)
  exact isDeligneTensorProduct_of_small hT (up A).asEquivalence (up B).asEquivalence
    (up C).asEquivalence (NatIso.ofComponents (fun x => Iso.refl _) fun {x y} f =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A Deligne product is a universal functor of two variables. -/
theorem isUniversalMultilinear_bigBifunctor {A B C : FiniteCode k} {T : A.Obj ⥤ B.Obj ⥤ C.Obj}
    (hT : IsDeligneProduct k T) :
    IsUniversalMultilinear k (C := fun b => (two (big A) (big B) b : Type (w + 1)))
      (evalPair (fun b => (two (big A) (big B) b : Type (w + 1))) true false ⋙
        Functor.uncurry.obj (bigBifunctor T)) := by
  have := isFiniteAbelian_big A
  have := isFiniteAbelian_big B
  exact isUniversalMultilinear_of_isDeligneTensorProduct
    (C := fun b => (two (big A) (big B) b : Type (w + 1))) (by decide) (by decide)
      (isDeligneTensorProduct_bigBifunctor hT)

variable {n r N : ℕ} {L : LevelData k n (Fin (r + 1))} (hL : L.IsMoritaLevel)
  {e : Fin N ≃ Fin n × Fin r}

namespace Word

/-- Words for the same cells are isomorphic functors. -/
def functorIso {S : Fin n → Bool} {i j : Fin (r + 1)} {h : i ≤ j} (a b : Word L e S i j h) :
    a.functor ≅ b.functor :=
  ((Functor.whiskeringLeft _ _ _).obj (LevelPoint.bigSpine L e)).preimageIso (a.iso ≪≫ b.iso.symm)

/-- A word for given cells is universal in the variables that it uses if another one is. -/
theorem isUniversalOn_of_word {S : Fin n → Bool} {i j : Fin (r + 1)} {h : i ≤ j}
    {a : Word L e S i j h} (ha : IsUniversalOn (Uses e S i j) a.functor) (b : Word L e S i j h) :
    IsUniversalOn (Uses e S i j) b.functor := by
  have (q : Fin (levelFamily L e).size) : Nonempty ((levelFamily L e).2 q) :=
    RexOp.nonempty_cat (levelFamily L e) q
  exact ha.of_iso (C := (levelFamily L e).2) (a.functorIso b) b.dependsOn

include hL in
/-- The words for the unit objects are universal. -/
theorem isUniversalOn_one {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : Fin (r + 1)}
    (h : i ≤ j) : IsUniversalOn (Uses e E i j) (one L e hE h).functor := by
  have : IsEmpty {q // Uses e E i j q} := ⟨fun q => by simpa [hE (e q.1).1] using q.2.1⟩
  have := HasFiniteBiproducts.of_hasFiniteCoproducts
    (C := big ((L.collage E).hom i j h))
  obtain ⟨h₁, h₂⟩ := hL.isUnitCollage hE i j h
  refine ⟨(Functor.const _).obj ((up _).obj ((L.one hE).cell i j h)),
    isUniversalMultilinear_of_isEmpty (x₀ := isEmptyElim) ⟨h₁, fun X => ?_⟩, rfl⟩
  obtain ⟨m, ι, π, hm⟩ := h₂ ((down _).obj X)
  exact ⟨m, ι, π, hm⟩

include hL in
/-- **The words over one step are universal** in the variables that they use. -/
theorem isUniversalOn {S : Fin n → Bool} {i j : Fin (r + 1)} {h : i ≤ j}
    (hij : Fin.val j = i + 1) (a : Word L e S i j h) :
    IsUniversalOn (Uses e S i j) a.functor := by
  obtain ⟨b, rfl, rfl⟩ : ∃ b : Fin r, b.castSucc = i ∧ b.succ = j :=
    ⟨⟨i, by omega⟩, rfl, Fin.ext hij.symm⟩
  induction S using colour_induction with
  | h₀ E hE => exact isUniversalOn_of_word (isUniversalOn_one hL hE _) a
  | h₁ t S ht ih =>
    have h₁ : ∃ c : Word L e (singleColour t) b.castSucc b.succ Fin.castSucc_lt_succ.le,
        IsUniversalOn (Uses e (singleColour t) b.castSucc b.succ) c.functor := by
      have key : ∀ p : Fin n × Fin r, ∃ c : Word L e (singleColour p.1) p.2.castSucc p.2.succ
          Fin.castSucc_lt_succ.le,
          IsUniversalOn (Uses e (singleColour p.1) p.2.castSucc p.2.succ) c.functor :=
        e.surjective.forall.2 fun q => ⟨atom L e q, by
          have : Nonempty ((levelFamily L e).2 q) := RexOp.nonempty_cat (levelFamily L e) q
          exact (isUniversalOn_eval (C := (levelFamily L e).2) q).congr fun q' =>
            (uses_singleColour_iff e q' q).symm⟩
      exact key (t, b)
    obtain ⟨c, hc⟩ := h₁
    obtain ⟨d⟩ := nonempty L e (removeColour t S) b.castSucc b.succ Fin.castSucc_lt_succ.le
    have s := isColourSum_removeColour ht
    refine isUniversalOn_of_word (a := prod L e s c d) ?_ a
    exact hc.prod (fun q => by
        have := (s (e q).1).2
        unfold Uses
        rw [this, Bool.or_eq_true]
        tauto)
      (fun q hq hq' => by simpa [hq.1, hq'.1] using (s (e q).1).1) (ih d)
      (isUniversalMultilinear_bigBifunctor (hL.isDeligneProduct s _ _ _))

end Word

end Words

end ComparisonTheorems.TCPresentation.Points
