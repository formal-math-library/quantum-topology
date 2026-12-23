/-
Extension from the chains in one of several classes with common coreflections.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Coreflections
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Amalgamated classes of objects

Let classes of objects cover a category, two of them meet only in objects of all of them and each
be reflective with reflections of the other objects in all of them.  Then the inclusion of the
chains in one class is inner anodyne: a chain is filtered by the number of times it changes class,
and the last change is reached by inserting reflections.  The same holds for coreflections, so
families of maps on the classes that agree extend to the whole category.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.chainsByLevels`.
* `FieldTheoryResults.DefectTriple.innerAnodyneExtensions_chainsInSome`.
* `FieldTheoryResults.DefectTriple.exists_amalgam_extension`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.KanExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E : Type u} [Category.{0} E] {ι : Type w}

/-- The chains cut into at most `k + 1` consecutive parts, each in one class, with a condition on
the classes. -/
def chainsByLevels (Z : ι → E → Prop) (C : (ℕ → ι) → Prop) (k : ℕ) : (nerve E).Subcomplex where
  obj d := {x | ∃ (lv : Fin (d.unop.len + 1) → ℕ) (c : ℕ → ι), Monotone lv ∧ (∀ j, lv j ≤ k) ∧
    C c ∧ ∀ i, Z (c (lv i)) ((x : ComposableArrows E d.unop.len).obj i)}
  map {_ _} φ _ := fun ⟨lv, c, hlv, hle, hc, h⟩ =>
    ⟨lv ∘ φ.unop.toOrderHom, c, hlv.comp φ.unop.toOrderHom.monotone, fun _ => hle _, hc,
      fun i => h (φ.unop.toOrderHom i)⟩

variable {Z : ι → E → Prop}

/-- A chain in fewer parts is one with any class for the next part. -/
theorem chainsByLevels_le_succ (k : ℕ) (a : ι) :
    chainsByLevels Z (fun _ => True) k ≤ chainsByLevels Z (fun c => c (k + 1) = a) (k + 1) := by
  classical
  rintro d x ⟨lv, c, hlv, hle, -, h⟩
  refine ⟨lv, Function.update c (k + 1) a, hlv, fun i => (hle i).trans k.le_succ,
    Function.update_self .., fun i => ?_⟩
  rw [Function.update_of_ne (Nat.lt_succ_of_le (hle i)).ne]
  exact h i

/-- Chains with different classes for the last part have fewer parts. -/
theorem mem_chainsByLevels_of_ne
    (hcommon : ∀ a a' e, a ≠ a' → Z a e → Z a' e → ∀ b, Z b e) {k : ℕ} {a a' : ι} (hne : a ≠ a')
    {d : SimplexCategoryᵒᵖ} {x : (nerve E).obj d}
    (hx : x ∈ (chainsByLevels Z (fun c => c (k + 1) = a) (k + 1)).obj d)
    (hx' : x ∈ (chainsByLevels Z (fun c => c (k + 1) = a') (k + 1)).obj d) :
    x ∈ (chainsByLevels Z (fun _ => True) k).obj d := by
  obtain ⟨lv, c, hlv, hle, hc, h⟩ := hx
  obtain ⟨lv', c', hlv', hle', hc', h'⟩ := hx'
  -- where both parts are the last, the objects are in every class
  have key : ∀ (lv lv' : Fin (d.unop.len + 1) → ℕ) (c c' : ℕ → ι), Monotone lv →
      (∀ i, lv i ≤ k + 1) → c (k + 1) ≠ c' (k + 1) →
      (∀ i, Z (c (lv i)) ((x : ComposableArrows E d.unop.len).obj i)) →
      (∀ i, Z (c' (lv' i)) ((x : ComposableArrows E d.unop.len).obj i)) →
      (∀ i, lv i = k + 1 → lv' i = k + 1) → x ∈ (chainsByLevels Z (fun _ => True) k).obj d := by
    intro lv lv' c c' hlv hle hne h h' htop
    refine ⟨fun i => min (lv i) k, c, fun i j hij => min_le_min_right k (hlv hij),
      fun i => min_le_right _ _, trivial, fun i => ?_⟩
    rcases Nat.lt_or_ge k (lv i) with hi | hi
    · have e : lv i = k + 1 := le_antisymm (hle i) hi
      exact hcommon _ _ _ hne (e ▸ h i) (htop i e ▸ h' i) _
    · exact (congrArg (fun m => Z (c m) _) (min_eq_left hi)).mpr (h i)
  by_cases htop : ∀ i, lv i = k + 1 → lv' i = k + 1
  · exact key lv lv' c c' hlv hle (hc.trans_ne (hc'.symm ▸ hne)) h h' htop
  · push Not at htop
    obtain ⟨i, hi, hi'⟩ := htop
    refine key lv' lv c' c hlv' hle' (hc'.trans_ne (hc.symm ▸ hne.symm)) h' h fun j hj => ?_
    refine le_antisymm (hle j) (hi ▸ hlv (le_of_not_gt fun hji => hi' ?_))
    exact le_antisymm (hle' i) (hj ▸ hlv' hji.le)

/-- Reflections are isomorphic. -/
theorem nonempty_iso_of_two_isReflection {Z : E → Prop} {e z z' : E} {f : e ⟶ z} {g : e ⟶ z'}
    (hf : Reflective.IsReflection Z f) (hg : Reflective.IsReflection Z g) :
    Nonempty (z ≅ z') := by
  obtain ⟨a, ha, -⟩ := hf.existsUnique hg.mem g
  obtain ⟨b, hb, -⟩ := hg.existsUnique hf.mem f
  exact ⟨⟨a, b, (hf.existsUnique hf.mem f).unique (by rw [← Category.assoc, ha, hb])
    (Category.comp_id f), (hg.existsUnique hg.mem g).unique (by rw [← Category.assoc, hb, ha])
    (Category.comp_id g)⟩⟩

/-- **One more part.** -/
theorem isReflectClosed_chainsByLevels {k : ℕ} {a : ι} (hiso : ∀ a {e e' : E}, (e ≅ e') →
      Z a e → Z a e')
    (hR : Reflective.HasReflections (Z a))
    (hall : ∀ e, ¬ Z a e → ∃ (z : E) (f : e ⟶ z),
      Reflective.IsReflection (Z a) f ∧ ∀ b, Z b z) :
    Reflective.IsReflectClosed hR (chainsByLevels Z (fun _ => True) k)
      (chainsByLevels Z (fun c => c (k + 1) = a) (k + 1)) := by
  have hchosen : ∀ e (he : ¬ Z a e) b, Z b (hR e he).choose := fun e he b => by
    obtain ⟨z, f, hf, hz⟩ := hall e he
    obtain ⟨i⟩ := nonempty_iso_of_two_isReflection hf (hR.isReflection e he)
    exact hiso b i (hz b)
  have hface : ∀ (C : (ℕ → ι) → Prop) (m : ℕ) {n : ℕ} (y : ComposableArrows E (n + 1))
      (b : Fin (n + 1)), Reflective.IsReflected hR y b →
      (nerve E).δ b.succ y ∈ (chainsByLevels Z C m).obj (op ⦋n⦌) →
      (y : (nerve E) _⦋n + 1⦌) ∈ (chainsByLevels Z C m).obj (op ⦋n + 1⦌) := by
    rintro C m n y b ⟨hb, he⟩ ⟨lv, c, hlv, hle, hc, h⟩
    refine ⟨fun i => lv (b.predAbove i), c, fun i j hij => hlv (b.predAbove_right_monotone hij),
      fun i => hle _, hc, fun (i : Fin (n + 2)) => ?_⟩
    by_cases hi : i = b.succ
    · subst hi
      rw [show y.obj b.succ = _ from congrArg Comma.right he]
      exact hchosen _ hb.1 _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      have e : b.predAbove (b.succ.succAbove j) = j := by
        rcases le_or_gt j b with hj | hj
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hj),
            Fin.predAbove_castSucc_of_le _ _ hj]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 hj),
            Fin.predAbove_succ_of_le _ _ hj.le]
      exact (congrArg (fun m => Z (c (lv m)) _) e).mpr (h j)
  refine
    { le := chainsByLevels_le_succ k a
      mem_of_forall := fun x _ h => ⟨fun _ => 0, fun _ => a, monotone_const,
        fun _ => Nat.zero_le _, trivial, h⟩
      mem_of_last := ?_
      mem_ambient_of_face := hface _ _
      mem_of_face := hface _ _ }
  rintro n x ⟨lv, c, hlv, hle, hc, h⟩ hlast
  have hlt : lv (Fin.last n) ≤ k := Nat.le_of_lt_succ ((hle _).lt_of_ne fun e =>
    hlast (hc ▸ e ▸ h (Fin.last n)))
  exact ⟨lv, c, hlv, fun i => (hlv (Fin.le_last i)).trans hlt, trivial, h⟩

/-- **The chains in one class are inner anodyne among all**, for reflections. -/
theorem innerAnodyneExtensions_chainsInSome_of_reflective (hcov : ∀ e, ∃ a, Z a e)
    (hcommon : ∀ a a' e, a ≠ a' → Z a e → Z a' e → ∀ b, Z b e)
    (hiso : ∀ a {e e' : E}, (e ≅ e') → Z a e → Z a e')
    (hrefl : ∀ a e, ¬ Z a e → ∃ (z : E) (f : e ⟶ z),
      Reflective.IsReflection (Z a) f ∧ ∀ b, Z b z) :
    innerAnodyneExtensions (chainsInSome Z).ι := by
  intro X S q hq
  have : InnerFibration q := ⟨hq⟩
  refine ⟨fun {f v} sq => ?_⟩
  let T (k : ℕ) := chainsByLevels Z (fun _ => True) k
  let At (k : ℕ) := {g : (T k : SSet.{u}) ⟶ X // g ≫ q = (T k).ι ≫ v}
  have h₀ : T 0 ≤ chainsInSome Z := fun d x ⟨lv, c, _, hle, _, h⟩ =>
    ⟨c 0, fun i => Nat.le_zero.1 (hle i) ▸ h i⟩
  have hmem : ∀ k d (x : (nerve E).obj d) (h : x ∈ (T (k + 1)).obj d),
      x ∈ (chainsByLevels Z (fun c => c (k + 1) = h.choose_spec.choose (k + 1)) (k + 1)).obj d :=
    fun k d x h => ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, rfl, h.choose_spec.choose_spec.2.2.2⟩
  have hle : ∀ k, T k ≤ T (k + 1) := fun k d x ⟨lv, c, hlv, h₁, h₂, h⟩ =>
    ⟨lv, c, hlv, fun i => (h₁ i).trans k.le_succ, h₂, h⟩
  have next : ∀ k (g : At k), ∃ g' : At (k + 1), Subcomplex.homOfLE (hle k) ≫ g'.1 = g.1 := by
    rintro k ⟨g, hg⟩
    have hl : ∀ a, ∃ l : (chainsByLevels Z (fun c => c (k + 1) = a) (k + 1) : SSet.{u}) ⟶ X,
        Subcomplex.homOfLE (chainsByLevels_le_succ k a) ≫ l = g ∧
        l ≫ q = (chainsByLevels Z (fun c => c (k + 1) = a) (k + 1)).ι ≫ v := fun a => by
      let U := chainsByLevels Z (fun c => c (k + 1) = a) (k + 1)
      have hR : Reflective.HasReflections (Z a) := fun e he => by
        obtain ⟨z, φ, hφ, -⟩ := hrefl a e he
        exact ⟨z, φ, hφ⟩
      have := (Reflective.innerAnodyneExtensions_base
        (isReflectClosed_chainsByLevels (k := k) hiso hR (hrefl a))) q hq
      let g' : (Reflective.base (T k) U : SSet.{u}) ⟶ X :=
        ({ app := fun d => ↾fun y => ⟨y.1.1, y.2⟩ } : (Reflective.base (T k) U : SSet.{u}) ⟶ T k) ≫
          g
      have sq' : CommSq g' (Reflective.base (T k) U).ι q (U.ι ≫ v) := ⟨by
        ext d ⟨y, hy⟩
        exact congrArg (fun φ => φ.app d ⟨y.1, hy⟩) hg⟩
      refine ⟨sq'.lift, ?_, sq'.fac_right⟩
      ext d x
      exact congrArg (fun φ => φ.app d ⟨⟨x.1, chainsByLevels_le_succ k a _ x.2⟩, x.2⟩) sq'.fac_left
    choose l hlg hlq using hl
    have hval : ∀ a {d} (x : (nerve E).obj d) (h : x ∈ (T (k + 1)).obj d)
        (ha : x ∈ (chainsByLevels Z (fun c => c (k + 1) = a) (k + 1)).obj d),
        (l (h.choose_spec.choose (k + 1))).app d ⟨x, hmem k d x h⟩ = (l a).app d ⟨x, ha⟩ := by
      intro a d x h ha
      suffices key : ∀ b (hxb : x ∈ (chainsByLevels Z (fun c => c (k + 1) = b) (k + 1)).obj d),
          (l b).app d ⟨x, hxb⟩ = (l a).app d ⟨x, ha⟩ from key _ _
      intro b hxb
      rcases eq_or_ne b a with rfl | hne
      · rfl
      · have hk := mem_chainsByLevels_of_ne hcommon hne hxb ha
        exact (congrArg (fun φ => φ.app d ⟨x, hk⟩) (hlg b)).trans
          (congrArg (fun φ => φ.app d ⟨x, hk⟩) (hlg a)).symm
    let g' : (T (k + 1) : SSet.{u}) ⟶ X :=
      { app := fun d => ↾fun x => (l _).app d ⟨x.1, hmem k d x.1 x.2⟩
        naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => by
          refine (hval _ _ ((T (k + 1)).map φ x.2)
            ((chainsByLevels Z _ (k + 1)).map φ (hmem k d x.1 x.2))).trans ?_
          exact NatTrans.naturality_apply (l _) φ ⟨x.1, hmem k d x.1 x.2⟩ }
    refine ⟨⟨g', ?_⟩, ?_⟩
    · ext d x
      exact congrArg (fun φ => φ.app d ⟨x.1, hmem k d x.1 x.2⟩) (hlq _)
    · ext d x
      exact congrArg (fun φ => φ.app d x) (hlg _)
  choose next hnext using next
  let seq : ∀ k, At k := fun k => k.rec
    ⟨Subcomplex.homOfLE h₀ ≫ f, by rw [Category.assoc, sq.w]; rfl⟩ next
  have mono : ∀ {k l : ℕ}, k ≤ l → T k ≤ T l := fun h d x ⟨lv, c, hlv, h₁, h₂, h'⟩ =>
    ⟨lv, c, hlv, fun i => (h₁ i).trans h, h₂, h'⟩
  have compat : ∀ {k l : ℕ} (h : k ≤ l) d (x : (nerve E).obj d) (hx : x ∈ (T k).obj d),
      (seq l).1.app d ⟨x, mono h _ hx⟩ = (seq k).1.app d ⟨x, hx⟩ := by
    intro k l h
    induction h with
    | refl => intro d x hx; rfl
    | @step l h ih =>
      intro d x hx
      exact (congrArg (fun φ => φ.app d ⟨x, mono h _ hx⟩) (hnext l (seq l))).trans (ih d x hx)
  have hfull : ∀ d (x : (nerve E).obj d), x ∈ (T d.unop.len).obj d := fun d x => by
    choose cl hcl using fun i => hcov ((x : ComposableArrows E d.unop.len).obj i)
    refine ⟨fun i => i.1, fun j => if h : j < d.unop.len + 1 then cl ⟨j, h⟩ else cl 0,
      fun i j h => h, fun i => Nat.le_of_lt_succ i.2, trivial, fun i => ?_⟩
    exact (congrArg (fun o => Z o _) (dif_pos i.2)).mpr (hcl i)
  let G : nerve E ⟶ X :=
    { app := fun d => ↾fun x => (seq d.unop.len).1.app d ⟨x, hfull d x⟩
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => by
        have h₁ := compat (le_max_left d'.unop.len d.unop.len) d' _
          (hfull d' ((nerve E).map φ x))
        have h₂ := compat (le_max_right d'.unop.len d.unop.len) d x (hfull d x)
        refine h₁.symm.trans (Eq.trans ?_ (congrArg (X.map φ) h₂))
        exact NatTrans.naturality_apply (seq _).1 φ
          (⟨x, mono (le_max_right d'.unop.len d.unop.len) _ (hfull d x)⟩ : (T _ : SSet.{u}).obj d) }
  refine ⟨⟨{ l := G, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext d ⟨x, hx⟩
    have hx₀ : x ∈ (T 0).obj d := by
      obtain ⟨a, ha⟩ := hx
      exact ⟨fun _ => 0, fun _ => a, monotone_const, fun _ => le_rfl, trivial, ha⟩
    exact compat (Nat.zero_le _) d x hx₀
  · ext d x
    exact congrArg (fun φ => φ.app d ⟨x, hfull d x⟩) (seq d.unop.len).2

/-- **The chains in one class are inner anodyne among all**, for coreflections. -/
theorem innerAnodyneExtensions_chainsInSome (hcov : ∀ e, ∃ a, Z a e)
    (hcommon : ∀ a a' e, a ≠ a' → Z a e → Z a' e → ∀ b, Z b e)
    (hiso : ∀ a {e e' : E}, (e ≅ e') → Z a e → Z a e')
    (hcoref : ∀ a e, ¬ Z a e → ∃ (z : E) (f : z ⟶ e), IsCoreflection (Z a) f ∧ ∀ b, Z b z) :
    innerAnodyneExtensions (chainsInSome Z).ι := by
  intro X S q hq
  have : InnerFibration q := ⟨hq⟩
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  refine ⟨fun {f v} sq => ?_⟩
  let R := chainsInSome fun a (o : Eᵒᵖ) => Z a o.unop
  have hPrev : R ≤ reverseSubcomplex (𝟭 Eᵒᵖ) (chainsInSome Z) := fun d x ⟨a, ha⟩ =>
    ⟨a, fun i => ha (Fin.rev i)⟩
  have := innerAnodyneExtensions_chainsInSome_of_reflective
    (E := Eᵒᵖ) (Z := fun a o => Z a o.unop) (fun o => hcov o.unop)
    (fun a a' o => hcommon a a' o.unop) (fun a _ _ i => hiso a i.unop.symm)
    (fun a o ho => by
      obtain ⟨z, φ, hφ, hz⟩ := hcoref a o.unop ho
      exact ⟨op z, φ.op, hφ.op, hz⟩) (opFunctor.map q) (mem_innerFibrations _)
  have sq' : CommSq
      (Subcomplex.homOfLE hPrev ≫ reverseRestrict (𝟭 Eᵒᵖ) (chainsInSome Z) ≫ opFunctor.map f)
      R.ι (opFunctor.map q) (dual (𝟭 Eᵒᵖ) v) := ⟨by
    ext d x
    exact congrArg opObjEquiv.symm (congrArg (fun φ => φ.app d (opObjEquiv
      ((reverseRestrict (𝟭 Eᵒᵖ) (chainsInSome Z)).app d ⟨x.1, hPrev _ x.2⟩))) sq.w)⟩
  refine ⟨⟨{ l := nerveReverseAlong (opOp E) ≫ opFunctor.map sq'.lift ≫
                opFunctorCompOpFunctorIso.hom.app X
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · ext d ⟨x, hx⟩
    have hx' : (opObjEquiv ((nerveReverseAlong (opOp E)).app d x) :) ∈ R.obj d :=
      hx.imp fun a ha i => ha (Fin.rev i)
    refine (congrArg opObjEquiv (congrArg (fun φ => φ.app d ⟨_, hx'⟩) sq'.fac_left)).trans ?_
    exact congrArg (f.app d) (Subtype.ext (reverse_reverse (𝟭 Eᵒᵖ) (opOp E) rfl d x))
  · ext d x
    refine (congrArg opObjEquiv (congrArg (fun φ => φ.app d
      (opObjEquiv ((nerveReverseAlong (opOp E)).app d x))) sq'.fac_right)).trans ?_
    exact congrArg (v.app d) (reverse_reverse (𝟭 Eᵒᵖ) (opOp E) rfl d x)

variable {K X S : SSet.{u}} {q : X ⟶ S} [InnerFibration q]

/-- **Amalgamation.**  Families of maps on the classes that agree extend to the category, with
prescribed values on part of the parameters. -/
theorem exists_amalgam_extension (hcov : ∀ e, ∃ a, Z a e)
    (hcommon : ∀ a a' e, a ≠ a' → Z a e → Z a' e → ∀ b, Z b e)
    (hiso : ∀ a {e e' : E}, (e ≅ e') → Z a e → Z a e')
    (hcoref : ∀ a e, ¬ Z a e → ∃ (z : E) (f : z ⟶ e), IsCoreflection (Z a) f ∧ ∀ b, Z b z)
    (K₀ : K.Subcomplex) (G₀ : nerve E ⊗ (K₀ : SSet.{u}) ⟶ X) (v : nerve E ⊗ K ⟶ S)
    (hG₀ : G₀ ≫ q = nerve E ◁ K₀.ι ≫ v)
    (g : ∀ a, (chainsIn (Z a) : SSet.{u}) ⊗ K ⟶ X)
    (hgq : ∀ a, g a ≫ q = (chainsIn (Z a)).ι ▷ K ≫ v)
    (hg₀ : ∀ a, (chainsIn (Z a) : SSet.{u}) ◁ K₀.ι ≫ g a = (chainsIn (Z a)).ι ▷ _ ≫ G₀)
    (hgg : ∀ a a' d (x : (nerve E).obj d) (hx : x ∈ (chainsIn (Z a)).obj d)
      (hx' : x ∈ (chainsIn (Z a')).obj d) (t : K.obj d),
      (g a).app d (⟨x, hx⟩, t) = (g a').app d (⟨x, hx'⟩, t)) :
    ∃ G : nerve E ⊗ K ⟶ X, G ≫ q = v ∧ nerve E ◁ K₀.ι ≫ G = G₀ ∧
      ∀ a, (chainsIn (Z a)).ι ▷ K ≫ G = g a := by
  have hin : ∀ {d} {x : (nerve E).obj d} (h : x ∈ (chainsInSome Z).obj d),
      x ∈ (chainsIn (Z h.choose)).obj d := fun h => ⟨(), h.choose_spec⟩
  let f : (chainsInSome Z : SSet.{u}) ⊗ K ⟶ X :=
    { app := fun d => ↾fun z => (g z.1.2.choose).app d (⟨z.1.1, hin z.1.2⟩, z.2)
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun z =>
        (hgg _ z.1.2.choose d' _ _ ((chainsIn (Z z.1.2.choose)).map φ (hin z.1.2)) _).trans
          (NatTrans.naturality_apply (g z.1.2.choose) φ
            ((⟨z.1.1, hin z.1.2⟩, z.2) :
              ((chainsIn (Z z.1.2.choose) : SSet.{u}) ⊗ K).obj d)) }
  have sqU := Subcomplex.unionProd.isPushout (chainsInSome Z) K₀
  have hw : (chainsInSome Z).ι ▷ (K₀ : SSet.{u}) ≫ G₀ =
      (chainsInSome Z : SSet.{u}) ◁ K₀.ι ≫ f := by
    ext d ⟨⟨x, hx⟩, t⟩
    exact (congrArg (fun φ => φ.app d (⟨x, hin hx⟩, t)) (hg₀ hx.choose)).symm
  have := (innerAnodyneExtensions_unionProd_ι' _ K₀
    (innerAnodyneExtensions_chainsInSome hcov hcommon hiso hcoref)) q (mem_innerFibrations q)
  have sq : CommSq (sqU.desc G₀ f hw) ((chainsInSome Z).unionProd K₀).ι q v := ⟨by
    refine sqU.hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, hG₀, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      ext d ⟨⟨x, hx⟩, t⟩
      exact congrArg (fun φ => φ.app d (⟨x, hin hx⟩, t)) (hgq hx.choose)⟩
  refine ⟨sq.lift, sq.fac_right, ?_, fun a => ?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  · have h₂ : (chainsInSome Z).ι ▷ K ≫ sq.lift = f := by
      rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, IsPushout.inr_desc]
    ext d ⟨⟨x, hx⟩, t⟩
    have hx' : x ∈ (chainsInSome Z).obj d := hx.elim fun _ h => ⟨a, h⟩
    exact (congrArg (fun φ => φ.app d (⟨x, hx'⟩, t)) h₂).trans (hgg _ _ d x _ hx t)

end FieldTheoryResults.DefectTriple

end
