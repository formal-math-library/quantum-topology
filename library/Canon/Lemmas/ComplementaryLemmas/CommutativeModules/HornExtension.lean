import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.NullReflection
import Canon.Lemmas.InfinityCat.KanExtension.Single

/-!
# Families on semi-inert maps over a horn

Let a family be given on the semi-inert maps over the faces of a simplex of pointed finite sets that
contain the first position, and on the null maps.  If its values at the maps over the first two
positions are related by coCartesian edges, it extends to all semi-inert maps over the simplex.

## Main definitions and results

* `ComplementaryLemmas.ModuleEdges.hornPart`: the given part.
* `ComplementaryLemmas.ModuleEdges.exists_extension`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty Limits
open InfinityCat InfinityCat.SemiInertOver

namespace ComplementaryLemmas.ModuleEdges

variable {n : ℕ} (σ : ComposableArrows FinPtd.{u} (n + 2))

/-- The chains that leave out a position other than the first, and those of null maps. -/
def hornPart : (nerve (SemiInertOver σ)).Subcomplex where
  obj _ := {x | (∃ t ≠ 0, ∀ i, lev ((x : ComposableArrows (SemiInertOver σ) _).obj i) ≠ t) ∨
    ∀ i, IsNull ((x : ComposableArrows (SemiInertOver σ) _).obj i)}
  map _ _ hx := hx.imp (fun ⟨t, h, ht⟩ => ⟨t, h, fun _ => ht _⟩) fun h _ => h _

/-- These chains, and those of maps that are null or at the first position. -/
def initialPart : (nerve (SemiInertOver σ)).Subcomplex where
  obj d := {x | x ∈ (hornPart σ).obj d ∨
    ∀ i, lev ((x : ComposableArrows (SemiInertOver σ) _).obj i) = 0 ∨
      IsNull ((x : ComposableArrows (SemiInertOver σ) _).obj i)}
  map _ _ hx := hx.imp (fun h => (hornPart σ).map _ h) fun h _ => h _

/-- The given chains are among them. -/
theorem hornPart_le_initialPart : hornPart σ ≤ initialPart σ := fun _ _ => Or.inl

variable {σ}

/-- Every semi-inert map has a universal arrow to a null map, which forgets its values. -/
theorem hasReflections_isNull : Reflective.HasReflections (IsNull (σ := σ)) := fun a _ =>
  ⟨forgetImage a, toForgetImage a, fun _ => rfl, fun hc g => existsUnique_forgetImage a hc g⟩

/-- The universal null map lies over the same position. -/
theorem lev_eq_of_isReflection {a z : SemiInertOver σ} {f : a ⟶ z}
    (hf : Reflective.IsReflection IsNull f) : lev z = lev a := by
  obtain ⟨s, -⟩ := hf.existsUnique (z' := forgetImage a) (fun _ => rfl) (toForgetImage a)
  exact le_antisymm (leOfHom s.hom.left) (leOfHom f.hom.left)

/-- The values between the first position and null maps are forced. -/
theorem innerAnodyneExtensions_initialPart :
    innerAnodyneExtensions (Subcomplex.homOfLE (hornPart_le_initialPart σ)) := by
  have hcases : ∀ {m : ℕ} (y : ComposableArrows (SemiInertOver σ) (m + 1)) (b : Fin (m + 1)),
      Reflective.IsReflected hasReflections_isNull y b → ∀ i, ∃ j,
        lev (y.obj i) = lev (y.obj (b.succ.succAbove j)) ∧
          (IsNull (y.obj (b.succ.succAbove j)) → IsNull (y.obj i)) := by
    intro m y b ⟨hb, h⟩ i
    by_cases hi : i = b.succ
    · subst hi
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b.castSucc) (y := b.succ)
        Fin.castSucc_lt_succ.ne
      refine ⟨j, ?_, fun hj' => absurd ?_ hb.1⟩
      · have e : y.obj b.succ = _ := congrArg Comma.right h
        rw [hj, e]
        exact lev_eq_of_isReflection (hasReflections_isNull.isReflection _ hb.1)
      · rwa [hj] at hj'
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, rfl, id⟩
  have hhorn : ∀ {m : ℕ} (y : ComposableArrows (SemiInertOver σ) (m + 1)) (b : Fin (m + 1)),
      Reflective.IsReflected hasReflections_isNull y b →
      (nerve _).δ b.succ y ∈ (hornPart σ).obj (op ⦋m⦌) →
        (y : (nerve (SemiInertOver σ)) _⦋m + 1⦌) ∈ (hornPart σ).obj (op ⦋m + 1⦌) := by
    intro m y b hy hf
    rcases hf with ⟨t, h, ht⟩ | h
    · refine Or.inl ⟨t, h, fun i hi => ?_⟩
      obtain ⟨j, hj, -⟩ := hcases y b hy i
      exact ht j (hj.symm.trans hi)
    · refine Or.inr fun i => ?_
      obtain ⟨j, -, hj⟩ := hcases y b hy i
      exact hj (h j)
  have hR : Reflective.IsReflectClosed hasReflections_isNull (hornPart σ) (initialPart σ) :=
    { le := hornPart_le_initialPart σ
      mem_of_forall := fun x _ h => Or.inr h
      mem_of_last := fun x hx hlast => by
        refine hx.elim id fun h => Or.inl ⟨1, one_ne_zero, fun i hi => ?_⟩
        have h₀ : lev (x.obj (Fin.last _)) = 0 := (h (Fin.last _)).resolve_right hlast
        have := (leOfHom (x.map (homOfLE (Fin.le_last i))).hom.left).trans h₀.le
        exact absurd (hi.symm.le.trans this) (by simp)
      mem_ambient_of_face := fun y b hy hf => hf.imp (hhorn y b hy) fun h i => by
        obtain ⟨j, hj, hj'⟩ := hcases y b hy i
        exact (h j).imp hj.trans hj'
      mem_of_face := hhorn }
  let e : ((Reflective.base (hornPart σ) (initialPart σ) :
      (initialPart σ : SSet.{u}).Subcomplex) : SSet.{u}) ≅ (hornPart σ : SSet.{u}) :=
    { hom := { app := fun d => ↾fun y => ⟨y.1.1, y.2⟩ }
      inv := { app := fun d => ↾fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩ } }
  refine (innerAnodyneExtensions.arrow_mk_iso_iff ?_).1 (Reflective.innerAnodyneExtensions_base hR)
  exact Arrow.isoMk e (Iso.refl _) rfl

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A family on the part of a horn extends if the edges between the first two positions are
coCartesian. -/
theorem exists_extension [InnerFibration q] (h : (hornPart σ : SSet.{u}) ⟶ C)
    (hq : h ≫ q = (hornPart σ).ι ≫ target σ)
    (hc : ∀ z : (hornPart σ : SSet.{u}) _⦋1⦌,
      (∀ i, lev ((z.1 : ComposableArrows (SemiInertOver σ) 1).obj i) ≤ 1) →
        IsCoCartesianEdge q (h.app _ z)) :
    ∃ G : nerve (SemiInertOver σ) ⟶ C, (hornPart σ).ι ≫ G = h ∧ G ≫ q = target σ := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have sq : CommSq h (Subcomplex.homOfLE (hornPart_le_initialPart σ)) q
      ((initialPart σ).ι ≫ target σ) := ⟨hq⟩
  have := innerAnodyneExtensions_initialPart (σ := σ) q (mem_innerFibrations q)
  let h' : (initialPart σ : SSet.{u}) ⟶ C := sq.lift
  let Y (a : SemiInertOver σ) : Prop := a = start σ ∨ 1 < lev a
  have hYle : ∀ {b : SemiInertOver σ}, ¬ Y b → lev b ≤ 1 := fun hb =>
    not_lt.1 fun h => hb (Or.inr h)
  -- the objects over one at the first two positions are the start
  have hbelow : ∀ {b : SemiInertOver σ} (_ : ¬ Y b) (a : KanExtension.Below Y b),
      a.left.obj = start σ := fun hb a => a.left.property.resolve_right fun h =>
    not_le.2 h ((leOfHom a.hom.hom.left).trans (hYle hb))
  have hcone : ∀ {r : ℕ} {x : ComposableArrows (SemiInertOver σ) r} (_ : ¬ Y (x.obj 0))
      (z : Join (KanExtension.Below Y (x.obj 0)) (Fin (r + 1))),
      (KanExtension.cone Y x).obj z = start σ ∨ ∃ l, (KanExtension.cone Y x).obj z = x.obj l := by
    rintro r x hx (z | z)
    · exact Or.inl (hbelow hx z)
    · exact Or.inr ⟨z, rfl⟩
  have hclosed : ∀ (r : ℕ) (x : ComposableArrows (SemiInertOver σ) r), ¬ Y (x.obj 0) →
      (x : (nerve (SemiInertOver σ)) _⦋r⦌) ∈ (initialPart σ).obj (op ⦋r⦌) →
        Subcomplex.range (nerveMap (KanExtension.cone Y x)) ≤ initialPart σ := by
    rintro r x hx hxR d _ ⟨z, rfl⟩
    have hz := fun i => hcone hx ((z : ComposableArrows _ _).obj i)
    rcases hxR with (⟨t, ht, h⟩ | h) | h
    · refine Or.inl (Or.inl ⟨t, ht, fun i hi => ?_⟩)
      change lev ((KanExtension.cone Y x).obj ((z : ComposableArrows _ _).obj i)) = t at hi
      rcases hz i with e | ⟨l, e⟩
      · rw [e] at hi
        exact ht hi.symm
      · rw [e] at hi
        exact h l hi
    · refine Or.inr fun i => ?_
      change lev ((KanExtension.cone Y x).obj ((z : ComposableArrows _ _).obj i)) = 0 ∨
        IsNull ((KanExtension.cone Y x).obj ((z : ComposableArrows _ _).obj i))
      rcases hz i with e | ⟨l, e⟩
      · rw [e]
        exact Or.inl rfl
      · rw [e]
        exact Or.inr (h l)
    · refine Or.inr fun i => ?_
      change lev ((KanExtension.cone Y x).obj ((z : ComposableArrows _ _).obj i)) = 0 ∨
        IsNull ((KanExtension.cone Y x).obj ((z : ComposableArrows _ _).obj i))
      rcases hz i with e | ⟨l, e⟩
      · rw [e]
        exact Or.inl rfl
      · rw [e]
        exact h l
  have hcolim : ∀ b : SemiInertOver σ, ¬ Y b →
      ∃ F : nerve (Join (KanExtension.Below Y b) (Fin 1)) ⟶ C,
        F ≫ q = nerveMap (KanExtension.cone Y (ComposableArrows.mk₀ b)) ≫ target σ ∧
          NerveCone.IsColimitOver q F ∧
            ∀ d x (hx : (nerveMap (KanExtension.cone Y (ComposableArrows.mk₀ b))).app d x ∈
              (initialPart σ).obj d), F.app d x = h'.app d ⟨_, hx⟩ := by
    intro b hb
    have hlev : ∀ z, lev ((KanExtension.cone Y (ComposableArrows.mk₀ b)).obj z) ≤ 1 := fun z => by
      rcases hcone (x := ComposableArrows.mk₀ b) hb z with e | ⟨l, e⟩
      · rw [e]
        exact Fin.zero_le _
      · rw [e]
        exact hYle hb
    have hF : Subcomplex.range (nerveMap (KanExtension.cone Y (ComposableArrows.mk₀ b))) ≤
        hornPart σ := by
      rintro d _ ⟨z, rfl⟩
      refine Or.inl ⟨Fin.last _, Fin.last_pos.ne', fun i hi => ?_⟩
      have := Fin.le_def.1 (hi.symm.trans_le (hlev ((z : ComposableArrows _ _).obj i)))
      simp at this
    have hinit : IsInitial (CostructuredArrow.mk (S := ObjectProperty.ι Y)
        (Y := (⟨start σ, Or.inl rfl⟩ : ObjectProperty.FullSubcategory Y))
        ((isInitialStart σ).to b)) :=
      IsInitial.ofUniqueHom (fun a => CostructuredArrow.homMk
        (ObjectProperty.homMk ((isInitialStart σ).to a.left.obj)) ((isInitialStart σ).hom_ext _ _))
        fun a f => CostructuredArrow.hom_ext _ _
          (ObjectProperty.hom_ext _ ((isInitialStart σ).hom_ext _ _))
    refine ⟨Subcomplex.lift _ hF ≫ h, ?_, ?_, fun d x hx => ?_⟩
    · exact congrArg (Subcomplex.lift _ hF ≫ ·) hq
    · exact NerveCone.isColimitOver_of_isInitial hinit fun e => hc _ fun i => hlev _
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d)
        (⟨_, hF _ ⟨x, rfl⟩⟩ : (hornPart σ : SSet.{u}).obj d) |>.symm
  obtain ⟨G, hG, hGq, -⟩ := KanExtension.exists_extension_single.{0, u} (q := q) (Y := Y)
    (initialPart σ) (fun x hx => Or.inl (Or.inl ⟨1, one_ne_zero, fun i hi => (hx i).elim
      (fun h => absurd ((congrArg lev h).symm.trans hi) zero_ne_one) fun h => h.ne' hi⟩))
    hclosed h' (target σ) sq.fac_right hcolim
  refine ⟨G, ?_, hGq⟩
  rw [← sq.fac_left]
  exact congrArg (Subcomplex.homOfLE (hornPart_le_initialPart σ) ≫ ·) hG

end ComplementaryLemmas.ModuleEdges
