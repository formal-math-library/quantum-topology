import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Interval

/-!
# Diagrams on a part of the elements

Let `U` be a part of a diagram of sets.  A diagram of simplicial sets on the elements of `U` that is
weakly equivalent to the restriction of an injectively fibrant diagram on all elements extends to a
diagram of this kind.  Injective fibrancy can be checked on finitely many parts that cover.

## Main results

* `Supplements.exists_extension_of_isWeakEquivalence`: the extension.
* `Supplements.isInjectivelyFibrant_of_cover`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {C : Type} [SmallCategory C] {Q : C ⥤ Type}

/-- The comparison of such a copy with the functor. -/
theorem isoCopyObj_inv {D E : Type*} [Category* D] [Category* E] {G G' : D ⥤ E} (e : G ≅ G')
    {Z : ∀ d, Σ Z, (G.obj d ≅ Z)} (h : ∀ d, Z d = ⟨G'.obj d, e.app d⟩) :
    (G.isoCopyObj (fun d => (Z d).1) fun d => (Z d).2).inv = eqToHom (copyObj_eq e h) ≫ e.inv := by
  obtain rfl : Z = fun d => ⟨G'.obj d, e.app d⟩ := funext h
  refine NatTrans.ext (funext fun d => ?_)
  rw [NatTrans.comp_app, eqToHom_app]
  exact (Category.id_comp _).symm

section Extension

variable (U : Subfunctor Q) {F : U.toFunctor.Elements ⥤ SSet.{0}} {M : Q.Elements ⥤ SSet.{0}}

open Classical in
/-- A diagram on a part of the elements that includes in an injectively fibrant one by weak
equivalences extends to all elements. -/
theorem exists_extension_of_mono (hF : IsInjectivelyFibrant F) (hM : IsInjectivelyFibrant M)
    (w : F ⟶ CategoryOfElements.map U.ι ⋙ M) [Mono w] (hw : ∀ x, IsWeakEquivalence (w.app x)) :
    ∃ (N : Q.Elements ⥤ SSet.{0}) (v : N ⟶ M), IsInjectivelyFibrant N ∧
      (∀ x, IsWeakEquivalence (v.app x)) ∧ ∃ h : CategoryOfElements.map U.ι ⋙ N = F,
        Functor.whiskerLeft (CategoryOfElements.map U.ι) v = eqToHom h ≫ w := by
  let A (x : Q.Elements) : Prop := x.2 ∈ U.obj x.1
  let part (x : Q.Elements) (hx : A x) : U.toFunctor.Elements := ⟨x.1, ⟨x.2, hx⟩⟩
  have hA {x y : Q.Elements} (f : x ⟶ y) (hx : A x) : A y := by
    change y.2 ∈ _
    rw [← f.2]
    exact U.map f.1 hx
  obtain ⟨k₀, hk₀, hk₀', hk₀''⟩ := exists_deformation w hF (isInjectivelyFibrant_elements hM) hw
  let S (x : Q.Elements) : (M.obj x).Subcomplex :=
    { obj := fun m => {c | ∀ y (f : x ⟶ y) (hy : A y),
        ∃ b, (w.app (part y hy)).app m b = (M.map f).app m c}
      map := fun {m m'} θ c hc y f hy => by
        obtain ⟨b, hb⟩ := hc y f hy
        refine ⟨(F.obj (part y hy)).map θ b, ?_⟩
        rw [NatTrans.naturality_apply, hb]
        exact (NatTrans.naturality_apply (M.map f) θ c).symm }
  have hS {x y : Q.Elements} (f : x ⟶ y) : S x ≤ (S y).preimage (M.map f) :=
    fun m c hc z g hz => by
      obtain ⟨b, hb⟩ := hc z (f ≫ g) hz
      exact ⟨b, hb.trans (congrArg (fun t => t.app m c) (M.map_comp f g))⟩
  obtain ⟨h₁, h₂⟩ := isInjectivelyFibrant_subdiagram_of_deformation hA hS hM
    (R := fun x hx m c => ∃ b, (w.app (part x hx)).app m b = c) (fun x hx => k₀.app (part x hx))
    (fun {x y} f hx m c e => congrArg (fun t => t.app m (c, e))
      (k₀.naturality (X := part x hx) (Y := part y (hA f hx)) ⟨f.1, Subtype.ext f.2⟩))
    (by
      rintro x hx m _ e ⟨b, rfl⟩
      exact hk₀ (part x hx) m b e)
    (fun x hx m c e => hk₀' (part x hx) m c e) (fun x hx m c e => hk₀'' (part x hx) m c e)
    fun x m c => Iff.rfl
  have hwi (d) (m : SimplexCategoryᵒᵖ) : Function.Injective ((w.app d).app m) :=
    (mono_iff_injective _).1 inferInstance
  let τ : F ⟶ CategoryOfElements.map U.ι ⋙ subdiagram M S hS :=
    { app := fun d =>
        { app := fun m => ↾fun b => ⟨(w.app d).app m b, fun y f hy =>
            ⟨(F.map (show d ⟶ part y hy from ⟨f.1, Subtype.ext f.2⟩)).app m b,
              congrArg (fun t => t.app m b) (w.naturality
                (show d ⟶ part y hy from ⟨f.1, Subtype.ext f.2⟩))⟩⟩
          naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun b =>
            Subtype.ext (NatTrans.naturality_apply (w.app _) θ b) }
      naturality := fun d d' f => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun b => Subtype.ext (congrArg (fun t => t.app m b)
          (w.naturality f)) }
  have : IsIso τ := isIso_of_bijective τ fun d m => by
    refine ⟨fun b b' h => hwi _ m (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨b, hb⟩ := c.2 _ (𝟙 _) d.2.2
    exact ⟨b, Subtype.ext (hb.trans (congrArg (fun t => t.app m c.1) (M.map_id _)))⟩
  let Z (x : Q.Elements) : Σ Z, ((subdiagram M S hS).obj x ≅ Z) :=
    if hx : A x then ⟨F.obj (part x hx), (asIso τ).symm.app (part x hx)⟩ else ⟨_, Iso.refl _⟩
  let e : subdiagram M S hS ≅ (subdiagram M S hS).copyObj (fun x => (Z x).1) fun x => (Z x).2 :=
    Functor.isoCopyObj _ _ _
  have hZ (y : U.toFunctor.Elements) :
      Z ((CategoryOfElements.map U.ι).obj y) = ⟨F.obj y, (asIso τ).symm.app y⟩ := dif_pos y.2.2
  refine ⟨_, e.inv ≫ subdiagram.ι hS,
    HigherFusion.isInjectivelyFibrant_of_retract h₁ e.inv_hom_id,
    fun x => (isWeakEquivalence_of_isIso (e.inv.app x)).comp (h₂ x),
    copyObj_eq (G := CategoryOfElements.map U.ι ⋙ subdiagram M S hS) (asIso τ).symm
      (Z := fun y => Z _) hZ, ?_⟩
  refine (congrArg (· ≫ Functor.whiskerLeft _ (subdiagram.ι hS)) (isoCopyObj_inv
    (G := CategoryOfElements.map U.ι ⋙ subdiagram M S hS) (asIso τ).symm hZ)).trans ?_
  exact Category.assoc _ _ _

/-- A diagram on a part of the elements that is weakly equivalent to the restriction of an
injectively fibrant one extends to all elements. -/
theorem exists_extension_of_isWeakEquivalence (hF : IsInjectivelyFibrant F)
    (hM : IsInjectivelyFibrant M) (v : F ⟶ CategoryOfElements.map U.ι ⋙ M)
    (hv : ∀ x, IsWeakEquivalence (v.app x)) :
    ∃ (N : Q.Elements ⥤ SSet.{0}) (u : N ⟶ M), IsInjectivelyFibrant N ∧
      (∀ x, IsWeakEquivalence (u.app x)) ∧ ∃ h : CategoryOfElements.map U.ι ⋙ N = F,
        Functor.whiskerLeft (CategoryOfElements.map U.ι) u = eqToHom h ≫ v := by
  let K : Type := Σ (d : U.toFunctor.Elements) (m : SimplexCategoryᵒᵖ), (F.obj d).obj m
  let G : Q.Elements ⥤ SSet.{0} := (Functor.const _).obj ((Functor.const _).obj K)
  let part {x : U.toFunctor.Elements} {y : Q.Elements}
      (f : (CategoryOfElements.map U.ι).obj x ⟶ y) : U.toFunctor.Elements :=
    ⟨y.1, ⟨y.2, f.2 ▸ U.map f.1 x.2.2⟩⟩
  let arrow {x : U.toFunctor.Elements} {y : Q.Elements}
      (f : (CategoryOfElements.map U.ι).obj x ⟶ y) : x ⟶ part f := ⟨f.1, Subtype.ext f.2⟩
  let code : F ⟶ CategoryOfElements.map U.ι ⋙ hull G :=
    { app x :=
        { app m := ↾fun b y f m' θ =>
            some (⟨part f, m', (F.obj (part f)).map θ ((F.map (arrow f)).app m b)⟩ : K)
          naturality m m' φ := ConcreteCategory.hom_ext _ _ fun b => funext fun y => funext fun f =>
            funext fun m'' => funext fun θ => congrArg (fun t => some (⟨part f, m'', t⟩ : K)) <| by
              refine (congrArg _ (NatTrans.naturality_apply (F.map (arrow f)) φ b)).trans ?_
              exact ((F.obj (part f)).map_comp_apply φ θ _).symm }
      naturality x x' g := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun b =>
        funext fun y => funext fun f => funext fun m' => funext fun θ =>
          congrArg (fun t => some (⟨part f, m', (F.obj (part f)).map θ t⟩ : K))
            (congrArg (fun t => t.app m b) (F.map_comp g (arrow f))).symm }
  have hc (x : U.toFunctor.Elements) (m : SimplexCategoryᵒᵖ) :
      Function.Injective ((code.app x).app m) := fun b b' h => by
    have h' := Option.some.inj (congrFun (congrFun (congrFun (congrFun h _) (𝟙 _)) m) (𝟙 m))
    have h'' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    have key (b : (F.obj x).obj m) : (F.obj x).map (𝟙 m) ((F.map (𝟙 x)).app m b) = b :=
      ((F.obj x).map_id_apply m _).trans (congrArg (fun t => t.app m b) (F.map_id x))
    exact (key b).symm.trans (h''.trans (key b'))
  let w : F ⟶ CategoryOfElements.map U.ι ⋙ (M ⊗ hull G) :=
    { app x := lift (v.app x) (code.app x)
      naturality x y f := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · exact v.naturality f
        · exact code.naturality f }
  have hwi (x : U.toFunctor.Elements) : Mono (w.app x) := by
    have (m : SimplexCategoryᵒᵖ) : Mono ((w.app x).app m) :=
      (mono_iff_injective _).2 fun b b' h => hc x m (congrArg Prod.snd h)
    exact NatTrans.mono_of_mono_app _
  have : Mono w := NatTrans.mono_of_mono_app _
  obtain ⟨N, u, hN, hu, h, hw⟩ := exists_extension_of_mono U hF
    (hull.isInjectivelyFibrant_tensor G hM) w fun x =>
      .of_comp_right (hull.isWeakEquivalence_fst G M _) (hv x)
  exact ⟨N, u ≫ fst M (hull G), hN, fun x => (hu x).comp (hull.isWeakEquivalence_fst G M x), h,
    (congrArg (· ≫ Functor.whiskerLeft _ (fst M (hull G))) hw).trans (Category.assoc _ _ _)⟩

end Extension

section Cover

variable {W : Q.Elements ⥤ SSet.{0}} {I : Type} (V : I → Subfunctor Q)

open Classical in
/-- A diagram on elements is injectively fibrant when it is so on finitely many parts that cover. -/
theorem isInjectivelyFibrant_of_cover [Fintype I] (hV : ∀ c (q : Q.obj c), ∃ i, q ∈ (V i).obj c)
    (hW : ∀ i, IsInjectivelyFibrant (CategoryOfElements.map (V i).ι ⋙ W)) :
    IsInjectivelyFibrant W := by
  intro A B j _ hj f
  let S (J : Finset I) (x : Q.Elements) : (B.obj x).Subcomplex :=
    { obj m := {b | (∃ i ∈ J, x.2 ∈ (V i).obj x.1) ∨ ∃ a, (j.app x).app m a = b}
      map {m m'} θ b hb := hb.imp id fun ⟨a, ha⟩ => ⟨(A.obj x).map θ a, by
        rw [NatTrans.naturality_apply, ha]⟩ }
  have hS (J : Finset I) {x y : Q.Elements} (g : x ⟶ y) : S J x ≤ (S J y).preimage (B.map g) :=
    fun m b hb => hb.imp (fun ⟨i, hi, h⟩ => ⟨i, hi, g.2 ▸ (V i).map g.1 h⟩)
      fun ⟨a, ha⟩ => ⟨(A.map g).app m a, (congrArg (fun t => t.app m a) (j.naturality g)).trans
        (congrArg ((B.map g).app m) ha)⟩
  have hSw (J : Finset I) (x : Q.Elements) : IsWeakEquivalence (S J x).ι := by
    by_cases h : ∃ i ∈ J, x.2 ∈ (V i).obj x.1
    · have (m : SimplexCategoryᵒᵖ) : IsIso ((S J x).ι.app m) :=
        (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun b => ⟨⟨b, .inl h⟩, rfl⟩⟩
      have : IsIso (S J x).ι := NatIso.isIso_of_isIso_app _
      exact isWeakEquivalence_of_isIso _
    · have e : S J x = SSet.Subcomplex.range (j.app x) := by
        ext m b
        exact ⟨fun hb => hb.resolve_left h, .inr⟩
      rw [e]
      exact (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (j.app x))).of_comp_left
        ((SSet.Subcomplex.toRange_ι (j.app x)).symm ▸ hj x)
  have key (J : Finset I) : ∃ g : subdiagram B (S J) (hS J) ⟶ W,
      ∀ x m a, (g.app x).app m ⟨(j.app x).app m a, .inr ⟨a, rfl⟩⟩ = (f.app x).app m a := by
    induction J using Finset.induction_on with
    | empty =>
      let τ : A ⟶ subdiagram B (S ∅) (hS ∅) :=
        { app x :=
            { app m := ↾fun a => ⟨(j.app x).app m a, .inr ⟨a, rfl⟩⟩
              naturality m m' θ := ConcreteCategory.hom_ext _ _ fun a =>
                Subtype.ext (NatTrans.naturality_apply (j.app x) θ a) }
          naturality x y g := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun a =>
            Subtype.ext (congrArg (fun t => t.app m a) (j.naturality g)) }
      have : IsIso τ := isIso_of_bijective τ fun x m => by
        refine ⟨fun a a' h => (mono_iff_injective ((j.app x).app m)).1 inferInstance
          (congrArg Subtype.val h), fun b => ?_⟩
        obtain ⟨i, hi, -⟩ | ⟨a, ha⟩ := b.2
        · exact absurd hi (Finset.notMem_empty i)
        · exact ⟨a, Subtype.ext ha⟩
      exact ⟨inv τ ≫ f, fun x m a => congrArg (fun t => (t.app x).app m a)
        (IsIso.hom_inv_id_assoc τ f)⟩
    | insert i J _ ih =>
      obtain ⟨g, hg⟩ := ih
      have (x : (V i).toFunctor.Elements) : Mono ((Functor.whiskerLeft
          (CategoryOfElements.map (V i).ι) (subdiagram.ι (hS J))).app x) :=
        inferInstanceAs (Mono (S J _).ι)
      have : Mono (Functor.whiskerLeft (CategoryOfElements.map (V i).ι) (subdiagram.ι (hS J))) :=
        NatTrans.mono_of_mono_app _
      obtain ⟨h, hh⟩ := hW i (Functor.whiskerLeft (CategoryOfElements.map (V i).ι)
        (subdiagram.ι (hS J))) (fun x => hSw J _)
          (Functor.whiskerLeft (CategoryOfElements.map (V i).ι) g)
      let part (x : Q.Elements) (hx : x.2 ∈ (V i).obj x.1) : (V i).toFunctor.Elements :=
        ⟨x.1, ⟨x.2, hx⟩⟩
      have hh' (x : Q.Elements) (hx : x.2 ∈ (V i).obj x.1) (m : SimplexCategoryᵒᵖ)
          (b : (B.obj x).obj m) (hb : b ∈ (S J x).obj m) :
          (h.app (part x hx)).app m b = (g.app x).app m ⟨b, hb⟩ :=
        congrArg (fun t => (t.app (part x hx)).app m ⟨b, hb⟩) hh
      have hJ {x : Q.Elements} {m : SimplexCategoryᵒᵖ} {b : (B.obj x).obj m}
          (hb : b ∈ (S (insert i J) x).obj m) (hx : x.2 ∉ (V i).obj x.1) : b ∈ (S J x).obj m :=
        hb.imp (fun ⟨k, hk, h⟩ => ⟨k, (Finset.mem_insert.1 hk).resolve_left fun e => hx (e ▸ h), h⟩)
          id
      refine ⟨{ app x :=
                  { app m := ↾fun b => if hx : x.2 ∈ (V i).obj x.1 then
                      (h.app (part x hx)).app m b.1 else (g.app x).app m ⟨b.1, hJ b.2 hx⟩
                    naturality m m' θ := ConcreteCategory.hom_ext _ _ fun b => ?_ }
                naturality x y φ := NatTrans.ext <| funext fun m =>
                  ConcreteCategory.hom_ext _ _ fun b => ?_ }, fun x m a => ?_⟩
      · by_cases hx : x.2 ∈ (V i).obj x.1
        · refine (dif_pos hx).trans (Eq.trans ?_ (congrArg ((W.obj x).map θ) (dif_pos hx)).symm)
          exact NatTrans.naturality_apply (h.app (part x hx)) θ b.1
        · refine (dif_neg hx).trans (Eq.trans ?_ (congrArg ((W.obj x).map θ) (dif_neg hx)).symm)
          exact NatTrans.naturality_apply (g.app x) θ ⟨b.1, hJ b.2 hx⟩
      · by_cases hx : x.2 ∈ (V i).obj x.1
        · have hy : y.2 ∈ (V i).obj y.1 := φ.2 ▸ (V i).map φ.1 hx
          refine (dif_pos hy).trans (Eq.trans ?_ (congrArg ((W.map φ).app m) (dif_pos hx)).symm)
          exact congrArg (fun t => t.app m b.1) (h.naturality
            (show part x hx ⟶ part y hy from ⟨φ.1, Subtype.ext φ.2⟩))
        · refine Eq.trans ?_ (congrArg ((W.map φ).app m) (dif_neg hx)).symm
          have e := congrArg (fun t => t.app m ⟨b.1, hJ b.2 hx⟩) (g.naturality φ)
          by_cases hy : y.2 ∈ (V i).obj y.1
          · exact (dif_pos hy).trans ((hh' y hy m _ (hS J φ m (hJ b.2 hx))).trans e)
          · exact (dif_neg hy).trans e
      · by_cases hx : x.2 ∈ (V i).obj x.1
        · exact (dif_pos hx).trans ((hh' x hx m _ (.inr ⟨a, rfl⟩)).trans (hg x m a))
        · exact (dif_neg hx).trans (hg x m a)
  obtain ⟨g, hg⟩ := key Finset.univ
  have hB (x : Q.Elements) (m : SimplexCategoryᵒᵖ) (b : (B.obj x).obj m) :
      b ∈ (S Finset.univ x).obj m :=
    .inl ((hV x.1 x.2).imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
  refine ⟨{ app x :=
              { app m := ↾fun b => (g.app x).app m ⟨b, hB x m b⟩
                naturality m m' θ := ConcreteCategory.hom_ext _ _ fun b =>
                  NatTrans.naturality_apply (g.app x) θ ⟨b, hB x m b⟩ }
            naturality x y φ := NatTrans.ext <| funext fun m =>
              ConcreteCategory.hom_ext _ _ fun b =>
                congrArg (fun t => t.app m ⟨b, hB x m b⟩) (g.naturality φ) },
    NatTrans.ext <| funext fun x => NatTrans.ext <| funext fun m =>
      ConcreteCategory.hom_ext _ _ fun a => hg x m a⟩

end Cover

end Supplements
