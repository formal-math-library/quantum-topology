/-
Extension of maps along inclusions of chains closed under coreflections.
-/
import Canon.Lemmas.InfinityCat.KanExtension.Dual
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing

/-!
# Chains in some class and coreflections

The chains of a category that lie in one of given classes of objects form a simplicial subset of
the nerve.  If a sieve `Z` is coreflective, a map on the chains in some class extends to the
chains in a larger class `M`, provided the classes are closed under coreflection and one contains
the part of `M` in `Z`, one the part outside.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.chainsInSome`, `FieldTheoryResults.DefectTriple.chainsIn`.
* `FieldTheoryResults.DefectTriple.exists_extension_of_coreflections`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E : Type u} [Category.{0} E] {κ : Type w}

/-- The chains that lie in one of the classes. -/
def chainsInSome (P : κ → E → Prop) : (nerve E).Subcomplex where
  obj d := {x | ∃ a, ∀ i, P a ((x : ComposableArrows E d.unop.len).obj i)}
  map _ _ hx := ⟨hx.choose, fun _ => hx.choose_spec _⟩

/-- The chains that lie in a class. -/
abbrev chainsIn (M : E → Prop) : (nerve E).Subcomplex :=
  chainsInSome fun _ : Unit => M

/-- A coreflection into `Z`: the source lies in `Z`, and every arrow from `Z` to the target
factors uniquely through it. -/
def IsCoreflection (Z : E → Prop) {z e : E} (f : z ⟶ e) : Prop :=
  Z z ∧ ∀ z', Z z' → ∀ g : z' ⟶ e, ∃! k : z' ⟶ z, k ≫ f = g

/-- A coreflection into `Z`, read in the opposite category, is a reflection. -/
theorem IsCoreflection.op {Z : E → Prop} {z e : E} {f : z ⟶ e} (hf : IsCoreflection Z f) :
    Reflective.IsReflection (fun o : Eᵒᵖ => Z o.unop) f.op where
  mem := hf.1
  existsUnique {z'} hz' g := by
    obtain ⟨k, hk, hk'⟩ := hf.2 z'.unop hz' g.unop
    exact ⟨k.op, Quiver.Hom.unop_inj hk,
      fun k' h => Quiver.Hom.unop_inj (hk' k'.unop (congrArg Quiver.Hom.unop h))⟩

/-- The source of a reflection in the opposite category is isomorphic to that of any
coreflection. -/
theorem nonempty_iso_of_isReflection {Z : E → Prop} {z e : E} {f : z ⟶ e}
    (hf : IsCoreflection Z f) {z' : Eᵒᵖ} {g : op e ⟶ z'}
    (hg : Reflective.IsReflection (fun o : Eᵒᵖ => Z o.unop) g) : Nonempty (z ≅ z'.unop) := by
  obtain ⟨a, ha, -⟩ := hf.2 z'.unop hg.mem g.unop
  obtain ⟨b, hb, -⟩ := hg.existsUnique (z' := op z) hf.1 f.op
  refine ⟨⟨b.unop, a, ?_, ?_⟩⟩
  · refine (hf.2 z hf.1 f).unique ?_ (Category.id_comp f)
    rw [Category.assoc, ha]
    exact congrArg Quiver.Hom.unop hb
  · refine Quiver.Hom.op_inj ((hg.existsUnique (z' := z') hg.mem g).unique ?_ (Category.comp_id g))
    refine Quiver.Hom.unop_inj ?_
    change (a ≫ b.unop) ≫ g.unop = g.unop
    rw [Category.assoc, show b.unop ≫ g.unop = f from congrArg Quiver.Hom.unop hb, ha]

open KanExtension in
/-- **Extension along coreflections.**  A map on the chains in some of the classes `P a` extends
to the chains in `M`, if the sieve `Z` is coreflective, coreflection keeps `M` and each class,
and some class contains `M ∩ Z`, some the rest of `M`. -/
theorem exists_extension_of_coreflections (Z M : E → Prop) (P : κ → E → Prop)
    (hsieve : ∀ {e e' : E}, (e' ⟶ e) → Z e → Z e')
    (hcoref : ∀ e, ¬ Z e → ∃ (z : E) (f : z ⟶ e),
      IsCoreflection Z f ∧ (M e → M z) ∧ ∀ a, P a e → P a z)
    (hM : ∀ {e e' : E}, (e ≅ e') → M e → M e')
    (hP : ∀ a {e e' : E}, (e ≅ e') → P a e → P a e')
    (hle : ∀ a e, P a e → M e) (hin : ∃ a, ∀ e, M e → Z e → P a e)
    (hout : ∃ a, ∀ e, M e → ¬ Z e → P a e)
    {X S : SSet.{u}} {q : X ⟶ S} [InnerFibration q] (f : (chainsInSome P : SSet.{u}) ⟶ X)
    (v : nerve E ⟶ S) (hfv : f ≫ q = (chainsInSome P).ι ≫ v) :
    ∃ (h : chainsInSome P ≤ chainsIn M) (G : (chainsIn M : SSet.{u}) ⟶ X),
      Subcomplex.homOfLE h ≫ G = f ∧ G ≫ q = (chainsIn M).ι ≫ v := by
  let R := chainsInSome fun a (o : Eᵒᵖ) => P a o.unop
  let T := chainsIn fun o : Eᵒᵖ => M o.unop
  have hR : Reflective.HasReflections fun o : Eᵒᵖ => Z o.unop := fun o ho => by
    obtain ⟨z, g, hg, -⟩ := hcoref o.unop ho
    exact ⟨op z, g.op, hg.op⟩
  have hclosed : ∀ (o : Eᵒᵖ) (ho : ¬ Z o.unop), (M o.unop → M (hR o ho).choose.unop) ∧
      ∀ a, P a o.unop → P a (hR o ho).choose.unop := fun o ho => by
    obtain ⟨z, g, hg, hgM, hgP⟩ := hcoref o.unop ho
    obtain ⟨i⟩ := nonempty_iso_of_isReflection hg (hR.isReflection o ho)
    exact ⟨fun h => hM i (hgM h), fun a h => hP a i (hgP a h)⟩
  -- an inserted reflection keeps the classes
  have hface : ∀ (C : Eᵒᵖ → Prop), (∀ o (ho : ¬ Z o.unop), C o → C (hR o ho).choose) →
      ∀ {n : ℕ} (y : ComposableArrows Eᵒᵖ (n + 1)) (b : Fin (n + 1)),
        Reflective.IsReflected hR y b → (∀ j : Fin (n + 1), C (y.obj (b.succ.succAbove j))) →
          ∀ i, C (y.obj i) := by
    intro C hC n y b ⟨hb, he⟩ h i
    by_cases hi : i = b.succ
    · subst hi
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (b.castSucc_lt_succ.ne)
      have h₁ : y.obj b.succ = _ := congrArg Comma.right he
      rw [h₁]
      exact hC _ hb.1 (hj ▸ h j)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact h j
  have hc : Reflective.IsReflectClosed hR R T :=
    { le := fun d x ⟨a, ha⟩ => ⟨(), fun i => hle a _ (ha i)⟩
      mem_of_forall := fun x ⟨_, hx⟩ h => hin.imp fun a ha i => ha _ (hx i) (h i)
      mem_of_last := fun x ⟨_, hx⟩ h => hout.imp fun a ha i =>
        ha _ (hx i) fun hi => h (hsieve (x.map (homOfLE (Fin.le_last i))).unop hi)
      mem_ambient_of_face := fun y b hy ⟨_, h⟩ =>
        ⟨(), hface (fun o => M o.unop) (fun o ho => (hclosed o ho).1) y b hy h⟩
      mem_of_face := fun y b hy ⟨a, h⟩ =>
        ⟨a, hface (fun o => P a o.unop) (fun o ho => (hclosed o ho).2 a) y b hy h⟩ }
  -- read the data backwards
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have hPrev : R ≤ reverseSubcomplex (𝟭 Eᵒᵖ) (chainsInSome P) := fun d x ⟨a, ha⟩ =>
    ⟨a, fun i => ha (Fin.rev i)⟩
  have hMrev : chainsIn M ≤ reverseSubcomplex (opOp E) T := fun d x ⟨_, hx⟩ =>
    ⟨(), fun i => hx (Fin.rev i)⟩
  let f' : (R : SSet.{u}) ⟶ X.op :=
    Subcomplex.homOfLE hPrev ≫ reverseRestrict _ _ ≫ opFunctor.map f
  let v' : nerve Eᵒᵖ ⟶ S.op := dual (𝟭 Eᵒᵖ) v
  have hfv' : (Reflective.base R T).ι ≫ (T.ι ≫ v') =
      (({ app := fun d => ↾fun y => ⟨y.1.1, y.2⟩ } : (Reflective.base R T : SSet.{u}) ⟶ R) ≫
        f') ≫ opFunctor.map q := by
    ext d x
    exact congrArg opObjEquiv.symm
      (congrArg (fun φ => φ.app d (opObjEquiv ((reverseRestrict (𝟭 Eᵒᵖ) (chainsInSome P)).app d
        ⟨x.1.1, hPrev _ x.2⟩))) hfv).symm
  have := (Reflective.innerAnodyneExtensions_base hc) _ (mem_innerFibrations (opFunctor.map q))
  have sq : CommSq (({ app := fun d => ↾fun y => ⟨y.1.1, y.2⟩ } :
      (Reflective.base R T : SSet.{u}) ⟶ R) ≫ f') (Reflective.base R T).ι (opFunctor.map q)
      (T.ι ≫ v') := ⟨hfv'.symm⟩
  refine ⟨fun d x ⟨a, ha⟩ => ⟨(), fun i => hle a _ (ha i)⟩, Subcomplex.homOfLE hMrev ≫
    reverseRestrict _ _ ≫ opFunctor.map sq.lift ≫ opFunctorCompOpFunctorIso.hom.app X, ?_, ?_⟩
  · ext d ⟨x, hx⟩
    have hx' : (opObjEquiv ((nerveReverseAlong (opOp E)).app d x) :) ∈ R.obj d :=
      hx.imp fun a ha i => ha (Fin.rev i)
    refine (congrArg opObjEquiv (congrArg (fun φ => φ.app d ⟨⟨_, hc.le _ hx'⟩, hx'⟩)
      sq.fac_left)).trans ?_
    exact congrArg (f.app d) (Subtype.ext (reverse_reverse (𝟭 Eᵒᵖ) (opOp E) rfl d x))
  · ext d ⟨x, hx⟩
    refine (congrArg opObjEquiv (congrArg (fun φ => φ.app d
      ⟨opObjEquiv ((nerveReverseAlong (opOp E)).app d x), hMrev _ hx⟩) sq.fac_right)).trans ?_
    exact congrArg (v.app d) (reverse_reverse (𝟭 Eᵒᵖ) (opOp E) rfl d x)

end FieldTheoryResults.DefectTriple

end
