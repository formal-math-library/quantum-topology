import Canon.Bridge.Proofs.InfinityCat.TheoremA
import Canon.Lemmas.PointedMorita.CutSet
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion

/-!
# Cofinal functors from finite sets of cuts

A functor from the finite sets of natural numbers is cofinal if the morphisms from its values can be
extended, one number after the other.

## Main results

* `FactorizationHomology.CutSet.isCofinal_of_extension`
-/

universe u

open CategoryTheory Opposite InfinityCat

namespace FactorizationHomology.CutSet

variable {J : Type u} [Category.{0} J] (Φ : CutSet.{u} ⥤ J)

/-- The morphisms from the values of `Φ` to `y`. -/
def Extension (y : J) : Type := Σ κ : CutSet.{0}, (Φ.obj ⟨κ.cuts, κ.nonempty⟩ ⟶ y)

variable {Φ} {y : J}

/-- A morphism is below its restrictions to smaller sets. -/
instance : Preorder (Extension Φ y) where
  le x x' := ∃ h : x'.1.cuts ⊆ x.1.cuts, Φ.map ⟨h⟩ ≫ x.2 = x'.2
  le_refl x := ⟨subset_rfl, (congrArg (· ≫ x.2) (Φ.map_id _)).trans (Category.id_comp _)⟩
  le_trans x x' x'' := fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨h'.trans h, by
    rw [← e', ← e, ← Category.assoc, ← Φ.map_comp]
    rfl⟩

variable (Φ y) in
/-- The comma category of `Φ` is this ordered set. -/
def toComma : Extension Φ y ⥤ StructuredArrow (op y) Φ.op where
  obj x := StructuredArrow.mk (Y := op (⟨x.1.cuts, x.1.nonempty⟩ : CutSet.{u})) (T := Φ.op) x.2.op
  map {x x'} f := StructuredArrow.homMk (Quiver.Hom.op ⟨(leOfHom f).1⟩)
    (congrArg Quiver.Hom.op (leOfHom f).2)

instance : (toComma Φ y).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun f => ⟨homOfLE ⟨f.right.unop.down, congrArg Quiver.Hom.unop (StructuredArrow.w f)⟩,
    StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj rfl)⟩⟩
  essSurj := ⟨fun X => ⟨⟨⟨X.right.unop.cuts, X.right.unop.nonempty⟩, X.hom.unop⟩, ⟨Iso.refl _⟩⟩⟩

/-- **A criterion for cofinal functors.**  Let a morphism from a value `Φ (κ ∪ {N})` be determined
by its restrictions to `κ` and to `{N}`, and let every object `y` have a morphism from every `Φ {N}`
such that the morphisms from values `Φ κ` with `κ < N` to `y` can be extended by it.  Then `Φᵒᵖ` is
cofinal. -/
theorem isCofinal_of_extension
    (hu : ∀ {κ : CutSet.{u}} {N : ℕ} {y : J} {f g : Φ.obj (add κ.cuts N) ⟶ y},
      Φ.map (κ.left N) ≫ f = Φ.map (κ.left N) ≫ g →
        Φ.map (right κ.cuts N) ≫ f = Φ.map (right κ.cuts N) ≫ g → f = g)
    (ht : ∀ y : J, ∃ t : ∀ N, Φ.obj (add ∅ N) ⟶ y, ∀ (κ : CutSet.{u}) (N : ℕ),
      (∀ k ∈ κ.cuts, k < N) → ∀ g : Φ.obj κ ⟶ y, ∃ f : Φ.obj (add κ.cuts N) ⟶ y,
        Φ.map (κ.left N) ≫ f = g ∧ Φ.map (right κ.cuts N) ≫ f = t N) :
    InfinityCat.IsCofinal (nerveMap Φ.op) := by
  refine isCofinal_nerveMap_of_isContractible.{0, u} _ fun ⟨y⟩ =>
    isContractible_nerve_of_adjunction (toComma Φ y).asEquivalence.toAdjunction ?_
  obtain ⟨t, ht⟩ := ht y
  let S : ℕ → Set (Extension Φ y) := fun k => {x | ∀ m ∈ x.1.cuts, m ≤ k}
  let z (k : ℕ) : Extension Φ y := ⟨add ∅ k, t k⟩
  have hz {k l : ℕ} (h : k ≤ l) : z k ∈ S l := fun m hm => (Finset.mem_singleton.1 hm).trans_le h
  suffices h : Canon.IsContractibleSSet (nerve (Extension Φ y)) by
    intro Z hZ
    -- The morphism that a vertex of the internal hom stands for.
    let θ (B : SSet.{0}) (x : ((ihom B).obj Z).obj (op (SimplexCategory.mk 0))) : B ⟶ Z :=
      CartesianMonoidalCategory.lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)
    have hθ {B : SSet.{0}} (f : B ⟶ Z) :
        θ B (SSet.yonedaEquiv (MonoidalClosed.curry (SemiCartesianMonoidalCategory.fst B
          (SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0)) ≫ f))) = f := by
      dsimp only [θ]
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    have hpre {A B : SSet.{0}} (s : A ⟶ B)
        (x : ((ihom B).obj Z).obj (op (SimplexCategory.mk 0))) :
        θ A (((MonoidalClosed.pre s).app Z).app _ x) = s ≫ θ B x := by
      have e₁ : SSet.yonedaEquiv.symm (((MonoidalClosed.pre s).app Z).app _ x) =
          SSet.yonedaEquiv.symm x ≫ (MonoidalClosed.pre s).app Z :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      have e₂ : CartesianMonoidalCategory.lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ≫
          MonoidalCategoryStruct.whiskerRight s _ =
          s ≫ CartesianMonoidalCategory.lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      dsimp only [θ]
      rw [e₁, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalClosed.uncurry_eq, MonoidalCategory.whisker_exchange_assoc]
      exact (reassoc_of% e₂) _
    -- An edge of the internal hom is a homotopy.
    have hedge {B : SSet.{0}} (e : ((ihom B).obj Z).obj (op (SimplexCategory.mk 1))) :
        HigherCat.HomotopyClass.mk
            (θ B (((ihom B).obj Z).map (SimplexCategory.δ (n := 0) 1).op e)) =
          HigherCat.HomotopyClass.mk
            (θ B (((ihom B).obj Z).map (SimplexCategory.δ (n := 0) 0).op e)) := by
      have hface (i : Fin 2) :
          θ B (((ihom B).obj Z).map (SimplexCategory.δ (n := 0) i).op e) =
            CartesianMonoidalCategory.lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B ≫
              SSet.stdSimplex.map (SimplexCategory.δ (n := 0) i)) ≫
                MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e) := by
        have e₁ : SSet.yonedaEquiv.symm
            (((ihom B).obj Z).map (SimplexCategory.δ (n := 0) i).op e) =
            SSet.stdSimplex.map (SimplexCategory.δ (n := 0) i) ≫ SSet.yonedaEquiv.symm e :=
          SSet.yonedaEquiv.injective (by
            rw [Equiv.apply_symm_apply]
            rfl)
        dsimp only [θ]
        rw [e₁, MonoidalClosed.uncurry_natural_left,
          CartesianMonoidalCategory.lift_whiskerLeft_assoc]
      have hc : SSet.stdSimplex.isTerminalObj₀.from B =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have e₀ : SSet.ι₀ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e) =
          θ B (((ihom B).obj Z).map (SimplexCategory.δ (n := 0) 1).op e) := by
        rw [hface, hc]
        rfl
      have e₁ : SSet.ι₁ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e) =
          θ B (((ihom B).obj Z).map (SimplexCategory.δ (n := 0) 0).op e) := by
        rw [hface, hc]
        rfl
      refine Quot.sound ?_
      refine ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e), e₀, e₁, ?_⟩
      -- The homotopy is relative to the empty subcomplex.
      first
        | (ext n ⟨⟨x, hx⟩, t⟩; exact False.elim hx)
        | (ext n x; exact False.elim ((SemiCartesianMonoidalCategory.fst _ _).app n x).2)
        | (ext n ⟨⟨x, hx⟩, t⟩; simp at hx)
        | (refine SSet.hom_ext fun n => ?_; ext ⟨⟨x, hx⟩, t⟩; exact False.elim hx)
    constructor
    · -- A point of the nerve gives a left inverse.
      let p : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ nerve (Extension Φ y) :=
        SSet.const (ComposableArrows.mk₀ (z 0))
      have hp : p ≫ SemiCartesianMonoidalCategory.toUnit (nerve (Extension Φ y)) = 𝟙 _ :=
        Subsingleton.elim _ _
      have key (a : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z) :
          p ≫ SemiCartesianMonoidalCategory.toUnit (nerve (Extension Φ y)) ≫ a = a := by
        rw [← Category.assoc, hp, Category.id_comp]
      rintro ⟨a⟩ ⟨b⟩ hab
      have hab' : HigherCat.HomotopyClass.mk
            (p ≫ SemiCartesianMonoidalCategory.toUnit (nerve (Extension Φ y)) ≫ a) =
          HigherCat.HomotopyClass.mk
            (p ≫ SemiCartesianMonoidalCategory.toUnit (nerve (Extension Φ y)) ≫ b) := by
        first
          | (have q := congrArg (HigherCat.HomotopyClass.precomp p Z) hab
             exact q)
          | (have q := congrArg (HigherCat.HomotopyClass.precomp p) hab
             exact q)
      rw [key, key] at hab'
      exact hab'
    · -- Every component has a vertex.
      have hmk {X : SSet.{0}} (q : SSet.π₀ X) :
          ∃ x : X.obj (op (SimplexCategory.mk 0)), SSet.π₀.mk x = q := by
        first
          | exact SSet.π₀.mk_surjective q
          | exact SSet.π₀_mk_surjective q
          | (with_unfolding_all exact Quot.exists_rep q)
          | (revert q; unfold SSet.π₀; rintro ⟨x⟩; exact ⟨x, rfl⟩)
      -- What is constant along edges is constant on components.
      have hlift {X : SSet.{0}} (P : X.obj (op (SimplexCategory.mk 0)) → Prop)
          (hP : ∀ e : X.obj (op (SimplexCategory.mk 1)),
            P (X.map (SimplexCategory.δ (n := 0) 1).op e) =
              P (X.map (SimplexCategory.δ (n := 0) 0).op e))
          {a b : X.obj (op (SimplexCategory.mk 0))}
          (hab : SSet.π₀.mk a = SSet.π₀.mk b) : P a = P b := by
        have hrel {a b : X.obj (op (SimplexCategory.mk 0))} (e : SSet.Edge a b) : P a = P b :=
          (congrArg P e.src_eq).symm.trans ((hP e.edge).trans (congrArg P e.tgt_eq))
        obtain ⟨g, hg⟩ : ∃ g : SSet.π₀ X → Prop, ∀ x, g (SSet.π₀.mk x) = P x := by
          first
            | ((with_unfolding_all refine ⟨Quot.lift P ?_, fun _ => rfl⟩)
               rintro a b ⟨e⟩
               exact hrel e)
            | ((with_unfolding_all refine ⟨Quot.lift P ?_, fun _ => rfl⟩)
               intro a b t
               with_unfolding_all exact Nonempty.elim t fun e => hrel e)
            | ((with_unfolding_all refine ⟨Quot.lift P ?_, fun _ => rfl⟩)
               rintro a b ⟨e, rfl, rfl⟩
               exact hP e)
            | ((with_unfolding_all refine ⟨Quot.lift P ?_, fun _ => rfl⟩)
               rintro a b ⟨e, rfl, rfl⟩
               exact (hP e).symm)
            | exact ⟨SSet.π₀.lift P (fun _ _ e => hrel e), fun _ => rfl⟩
            | exact ⟨SSet.π₀.lift P (fun e => hrel e), fun _ => rfl⟩
            | exact ⟨SSet.π₀.desc P (fun _ _ e => hrel e), fun _ => rfl⟩
            | (unfold SSet.π₀
               exact ⟨Quot.lift P (fun _ _ ⟨e⟩ => hrel e), fun _ => rfl⟩)
        exact (hg a).symm.trans ((congrArg g hab).trans (hg b))
      rintro ⟨f⟩
      let c : ((ihom (nerve (Extension Φ y))).obj Z).obj (op (SimplexCategory.mk 0)) :=
        SSet.yonedaEquiv (MonoidalClosed.curry
          (SemiCartesianMonoidalCategory.fst (nerve (Extension Φ y))
            (SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0)) ≫ f))
      obtain ⟨q, hq⟩ := (h Z hZ).2 (SSet.π₀.mk c)
      obtain ⟨x, rfl⟩ := hmk q
      have hx : SSet.π₀.mk (((MonoidalClosed.pre
          (SSet.stdSimplex.isTerminalObj₀.from (nerve (Extension Φ y)))).app Z).app _ x) =
            SSet.π₀.mk c := by
        first
          | exact hq
          | (rw [SSet.mapπ₀_mk] at hq; exact hq)
          | (with_unfolding_all exact hq)
      have hx₁ : HigherCat.HomotopyClass.mk (θ (nerve (Extension Φ y)) (((MonoidalClosed.pre
          (SSet.stdSimplex.isTerminalObj₀.from (nerve (Extension Φ y)))).app Z).app _ x)) =
            HigherCat.HomotopyClass.mk (θ (nerve (Extension Φ y)) c) :=
        Eq.mpr (hlift (X := (ihom (nerve (Extension Φ y))).obj Z)
          (fun a => HigherCat.HomotopyClass.mk (θ (nerve (Extension Φ y)) a) =
            HigherCat.HomotopyClass.mk (θ (nerve (Extension Φ y)) c))
          (fun e => propext ⟨fun t => (hedge e).symm.trans t, fun t => (hedge e).trans t⟩) hx) rfl
      have hx' : HigherCat.HomotopyClass.mk
          (SSet.stdSimplex.isTerminalObj₀.from (nerve (Extension Φ y)) ≫ θ _ x) =
            HigherCat.HomotopyClass.mk f :=
        (congrArg (fun a : nerve (Extension Φ y) ⟶ Z => HigherCat.HomotopyClass.mk a)
          (hpre (SSet.stdSimplex.isTerminalObj₀.from (nerve (Extension Φ y))) x)).symm.trans
          (hx₁.trans (congrArg (fun a : nerve (Extension Φ y) ⟶ Z =>
            HigherCat.HomotopyClass.mk a) (hθ f)))
      let w := SSet.stdSimplex.isTerminalObj₀.{0}.from
        (MonoidalCategoryStruct.tensorUnit SSet.{0})
      have hw : SemiCartesianMonoidalCategory.toUnit (nerve (Extension Φ y)) ≫ w =
          SSet.stdSimplex.isTerminalObj₀.from (nerve (Extension Φ y)) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      refine ⟨HigherCat.HomotopyClass.mk (w ≫ θ _ x), ?_⟩
      change HigherCat.HomotopyClass.mk (SemiCartesianMonoidalCategory.toUnit
        (nerve (Extension Φ y)) ≫ w ≫ θ _ x) = HigherCat.HomotopyClass.mk f
      rw [← Category.assoc, hw]
      exact hx'
  refine Canon.isContractible_nerve_of_exhaustion (S := S)
    (fun k l h x hx m hm => (hx m hm).trans h)
    (fun x => ⟨x.1.cuts.sup id, fun m hm => Finset.le_sup (f := id) hm⟩) (p₀ := z 0) (hz le_rfl)
    fun k => ?_
  choose e he he' using fun x : S k => ht ⟨x.1.1.cuts, x.1.1.nonempty⟩ (k + 1)
    (fun m hm => Nat.lt_succ_of_le (x.2 m hm)) x.1.2
  let E (x : S k) : S (k + 1) := ⟨⟨add x.1.1.cuts (k + 1), e x⟩, fun m hm => by
    rcases Finset.mem_insert.1 hm with rfl | hm
    exacts [le_rfl, (x.2 m hm).trans k.le_succ]⟩
  have hE : Monotone E := fun x x' ⟨h, hx⟩ => ⟨Finset.insert_subset_insert _ h, hu
    (κ := ⟨x'.1.1.cuts, x'.1.1.nonempty⟩) (by
      rw [he, ← hx, ← he x, ← Category.assoc, ← Category.assoc, ← Φ.map_comp, ← Φ.map_comp]
      rfl) (by
      rw [he', ← he' x, ← Category.assoc, ← Φ.map_comp]
      rfl)⟩
  have nat {F G : S k ⥤ S (k + 1)} (h : ∀ x, F.obj x ≤ G.obj x) : Canon.HasNatTrans F G :=
    ⟨{ app := fun x => homOfLE (h x), naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩
  let c (x : S (k + 1)) : S k ⥤ S (k + 1) := (Functor.const _).obj x
  have hsub (x : S k) : (E x).1 ≤ x.1 := ⟨_, he x⟩
  have hmem (x : S k) : (E x).1 ≤ z (k + 1) := ⟨_, he' x⟩
  let x₀ : S k := ⟨z 0, hz (Nat.zero_le _)⟩
  exact .trans _ hE.functor _ (.symm _ _ (.rel _ _ (nat hsub)))
    (.trans _ (c ⟨z (k + 1), hz le_rfl⟩) _ (.rel _ _ (nat hmem)) (.trans _ (c (E x₀)) _
      (.symm _ _ (.rel _ _ (nat fun _ => hmem x₀))) (.rel _ _ (nat fun _ => hsub x₀))))

end FactorizationHomology.CutSet
