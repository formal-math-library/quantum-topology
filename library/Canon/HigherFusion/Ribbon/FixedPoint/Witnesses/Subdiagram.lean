import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherFusion.Pants.CobarFibrant

/-!
# Subdiagrams between two weakly equivalent injectively fibrant diagrams

Let an injectively fibrant diagram include in another by levelwise weak equivalences.  Take the
simplices of the larger one that lie in the smaller one over a part of the category, closed under
arrows out of it.  They form an injectively fibrant diagram, weakly equivalent to both.

## Main definition

* `Supplements.subdiagram`: the subdiagram given by subcomplexes of the values.

## Main result

* `Supplements.isInjectivelyFibrant_subdiagram`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {C : Type} [SmallCategory C]

/-- The subdiagram given by subcomplexes of the values. -/
def subdiagram (V : C ⥤ SSet.{0}) (S : ∀ x, (V.obj x).Subcomplex)
    (hS : ∀ {x y : C} (f : x ⟶ y), S x ≤ (S y).preimage (V.map f)) : C ⥤ SSet.{0} where
  obj x := S x
  map f :=
    { app := fun m => ↾fun c => ⟨(V.map f).app m c.1, hS f m c.2⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun c =>
        Subtype.ext (NatTrans.naturality_apply (V.map f) θ c.1) }
  map_id x := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun c =>
    Subtype.ext (congrArg (fun t => t.app m c.1) (V.map_id x))
  map_comp f g := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun c =>
    Subtype.ext (congrArg (fun t => t.app m c.1) (V.map_comp f g))

namespace subdiagram

variable {V : C ⥤ SSet.{0}} {S : ∀ x, (V.obj x).Subcomplex}
  (hS : ∀ {x y : C} (f : x ⟶ y), S x ≤ (S y).preimage (V.map f))

/-- The inclusion of a subdiagram. -/
def ι : subdiagram V S hS ⟶ V where
  app x := (S x).ι

instance : Mono (ι hS) := by
  have (x : C) : Mono ((ι hS).app x) := inferInstanceAs (Mono (S x).ι)
  exact NatTrans.mono_of_mono_app _

end subdiagram

/-- A function on the cylinder of a diagram that is natural on a subdiagram of it extends from
there to a map into an injectively fibrant diagram, if the subdiagram includes into the cylinder by
weak equivalences. -/
theorem exists_cylinder_extension {T Z : C ⥤ SSet.{0}} (hZ : IsInjectivelyFibrant Z)
    {S : ∀ x, (T.obj x).Subcomplex} (hS : ∀ {x y : C} (f : x ⟶ y), S x ≤ (S y).preimage (T.map f))
    {E : (Δ[1] : SSet.{0}).Subcomplex} (h : ∀ x, IsWeakEquivalence ((S x).unionProd E).ι)
    (φ : ∀ x m, (T.obj x).obj m → (Δ[1] : SSet.{0}).obj m → (Z.obj x).obj m)
    (hθ : ∀ x {m m'} (θ : m ⟶ m') t e, e ∈ E.obj m ∨ t ∈ (S x).obj m →
      φ x m' ((T.obj x).map θ t) ((Δ[1] : SSet.{0}).map θ e) = (Z.obj x).map θ (φ x m t e))
    (hf : ∀ {x y} (f : x ⟶ y) m t e, e ∈ E.obj m ∨ t ∈ (S x).obj m →
      φ y m ((T.map f).app m t) e = (Z.map f).app m (φ x m t e)) :
    ∃ k : T ⋙ tensorRight Δ[1] ⟶ Z, ∀ x m t e, e ∈ E.obj m ∨ t ∈ (S x).obj m →
      (k.app x).app m (t, e) = φ x m t e := by
  have hB {x y : C} (f : x ⟶ y) : (S x).unionProd E ≤
      ((S y).unionProd E).preimage ((T ⋙ tensorRight Δ[1]).map f) := fun m c hc =>
    hc.imp id fun h => ⟨hS f m h.1, trivial⟩
  obtain ⟨k, hk⟩ := hZ (subdiagram.ι (V := T ⋙ tensorRight Δ[1]) hB) h
    { app := fun x =>
        { app := fun m => ↾fun c => φ x m c.1.1 c.1.2
          naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun c =>
            hθ x θ _ _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 c.2) }
      naturality := fun x y f => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun c =>
          hf f m _ _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 c.2) }
  exact ⟨k, fun x m t e he => congrArg (fun u => (u.app x).app m
    ⟨(t, e), (SSet.Subcomplex.mem_unionProd_iff (S x) E (t, e)).2 he⟩) hk⟩

/-- A simplex of the interval is not constant at both ends. -/
theorem not_mem_horn_one {m : SimplexCategoryᵒᵖ} {e : (Δ[1] : SSet.{0}).obj m}
    (h₀ : e ∈ (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).obj m) :
    e ∉ (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).obj m := by
  rw [SSet.mem_horn_iff] at h₀ ⊢
  intro h₁
  obtain h | h := Fin.exists_fin_two.1 ⟨SSet.stdSimplex.asOrderHom e 0, rfl⟩
  · refine h₁ (Set.eq_univ_iff_forall.2 fun i => ?_)
    fin_cases i
    · exact Or.inl ⟨0, h⟩
    · exact Or.inr rfl
  · refine h₀ (Set.eq_univ_iff_forall.2 fun i => ?_)
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl ⟨0, h⟩

section Core

variable {F M : C ⥤ SSet.{0}} (w : F ⟶ M) [Mono w] {A : C → Prop}
  (hA : ∀ {x y : C}, (x ⟶ y) → A x → A y) {S : ∀ x, (M.obj x).Subcomplex}
  (hS : ∀ {x y : C} (f : x ⟶ y), S x ≤ (S y).preimage (M.map f))

open Classical in
/-- A diagram deforms to an injectively fibrant one that it contains up to weak equivalence. -/
theorem exists_deformation (hF : IsInjectivelyFibrant F) (hM : IsInjectivelyFibrant M)
    (hw : ∀ x, IsWeakEquivalence (w.app x)) :
    ∃ k : M ⋙ tensorRight Δ[1] ⟶ M, (∀ x m b e, (k.app x).app m ((w.app x).app m b, e) =
        (w.app x).app m b) ∧
      (∀ x m c e, e ∈ (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
        (k.app x).app m (c, e) = c) ∧
      ∀ x m c e, e ∈ (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
        ∃ b, (w.app x).app m b = (k.app x).app m (c, e) := by
  obtain ⟨r, hr⟩ := hF w hw (𝟙 F)
  let p : M ⟶ M := r ≫ w
  let R : ∀ x, (M.obj x).Subcomplex := fun x => SSet.Subcomplex.range (w.app x)
  have hp (x : C) (m : SimplexCategoryᵒᵖ) (c : (M.obj x).obj m) (hc : c ∈ (R x).obj m) :
      (p.app x).app m c = c := by
    obtain ⟨b, rfl⟩ := hc
    exact congrArg ((w.app x).app m) (congrArg (fun t => (t.app x).app m b) hr)
  have hR {x y : C} (f : x ⟶ y) : R x ≤ (R y).preimage (M.map f) := by
    rintro m _ ⟨b, rfl⟩
    exact ⟨(F.map f).app m b, congrArg (fun t => t.app m b) (w.naturality f)⟩
  have hRw (x : C) : IsWeakEquivalence (R x).ι :=
    (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (w.app x))).of_comp_left
      ((SSet.Subcomplex.toRange_ι (w.app x)).symm ▸ hw x)
  let φ (x : C) (m : SimplexCategoryᵒᵖ) (c : (M.obj x).obj m) (e : (Δ[1] : SSet.{0}).obj m) :
      (M.obj x).obj m :=
    if e ∈ (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).obj m then (p.app x).app m c else c
  have hφ (x : C) (m : SimplexCategoryᵒᵖ) (c : (M.obj x).obj m) (hc : c ∈ (R x).obj m)
      (e : (Δ[1] : SSet.{0}).obj m) : φ x m c e = c := by
    dsimp only [φ]
    split_ifs
    · exact hp x m c hc
    · rfl
  obtain ⟨k, hk⟩ := exists_cylinder_extension hM (T := M) hR (E := Λ[1, 0] ⊔ Λ[1, 1])
    (fun x => (hRw x).unionProd_ι _) φ
    (fun x m m' θ c e he => by
      obtain (he | he) | hc := he
      · have he' := (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).map θ he
        refine (if_neg (not_mem_horn_one he')).trans ?_
        exact congrArg _ (if_neg (not_mem_horn_one he)).symm
      · refine (if_pos ((Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).map θ he)).trans ?_
        refine (NatTrans.naturality_apply (p.app x) θ c).trans ?_
        exact congrArg _ (if_pos he).symm
      · exact (hφ x m' _ ((R x).map θ hc) _).trans (congrArg _ (hφ x m c hc e).symm))
    (fun {x y} f m c e he => by
      obtain (he | he) | hc := he
      · exact (if_neg (not_mem_horn_one he)).trans (congrArg _ (if_neg (not_mem_horn_one he)).symm)
      · refine (if_pos he).trans (Eq.trans ?_ (congrArg _ (if_pos he).symm))
        exact congrArg (fun t => t.app m c) (p.naturality f)
      · exact (hφ y m _ (hR f m hc) _).trans (congrArg _ (hφ x m c hc e).symm))
  refine ⟨k, fun x m b e => ?_, fun x m c e he => ?_, fun x m c e he => ?_⟩
  · exact (hk x m _ e (Or.inr ⟨b, rfl⟩)).trans (hφ x m _ ⟨b, rfl⟩ e)
  · exact (hk x m c e (Or.inl (Or.inl he))).trans (if_neg (not_mem_horn_one he))
  · exact ⟨(r.app x).app m c, ((hk x m c e (Or.inl (Or.inr he))).trans (if_pos he)).symm⟩

/-- A vertex of the interval spans the horn at it. -/
theorem const_mem_horn_one (i : Fin 2) {X : SSet.{0}} {m : SimplexCategoryᵒᵖ} (c : X.obj m) :
    (SSet.const (X := X) (SSet.stdSimplex.obj₀Equiv.{0}.symm i)).app m c ∈
      (Λ[1, i] : (Δ[1] : SSet.{0}).Subcomplex).obj m := by
  rw [SSet.mem_horn_iff]
  intro h
  obtain ⟨_, h⟩ | h := (Set.eq_univ_iff_forall.1 h) (Fin.rev i)
  · have h' : i = Fin.rev i := h
    fin_cases i <;> simp at h'
  · have h' : Fin.rev i = i := h
    fin_cases i <;> simp at h'

include hA in
open Classical in
/-- Let an injectively fibrant diagram deform over `A` onto some of its simplices.  The simplices
that are among these wherever they restrict to `A` form an injectively fibrant diagram that includes
by weak equivalences. -/
theorem isInjectivelyFibrant_subdiagram_of_deformation (hM : IsInjectivelyFibrant M)
    {R : ∀ x, A x → ∀ m, (M.obj x).obj m → Prop} (k₀ : ∀ x, A x → (M.obj x ⊗ Δ[1] ⟶ M.obj x))
    (hf₀ : ∀ {x y : C} (f : x ⟶ y) (hx : A x) m c e, (k₀ y (hA f hx)).app m ((M.map f).app m c, e) =
      (M.map f).app m ((k₀ x hx).app m (c, e)))
    (hk₀ : ∀ x hx m c e, R x hx m c → (k₀ x hx).app m (c, e) = c)
    (hk₀' : ∀ x hx m c e, e ∈ (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
      (k₀ x hx).app m (c, e) = c)
    (hk₀'' : ∀ x hx m c e, e ∈ (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
      R x hx m ((k₀ x hx).app m (c, e)))
    (hSA : ∀ x m c, c ∈ (S x).obj m ↔ ∀ y (f : x ⟶ y) (hy : A y), R y hy m ((M.map f).app m c)) :
    IsInjectivelyFibrant (subdiagram M S hS) ∧ ∀ x, IsWeakEquivalence (S x).ι := by
  let T (x : C) : (M.obj x).Subcomplex :=
    { obj := fun m => {c | A x ∨ c ∈ (S x).obj m}
      map := fun θ c hc => hc.imp id fun h => (S x).map θ h }
  have hT {x y : C} (f : x ⟶ y) : T x ≤ (T y).preimage (M.map f) := fun m c hc =>
    hc.imp (hA f) fun h => hS f m h
  obtain ⟨k, hk⟩ := exists_cylinder_extension hM (T := M) hT (E := Λ[1, 0])
    (fun x => .of_anodyneExtensions
      (SSet.anodyneExtensions_unionProd_ι (T x) _ (SSet.anodyneExtensions.horn_ι 0)))
    (fun x m c e => if hx : A x then (k₀ x hx).app m (c, e) else c)
    (fun x m m' θ c e he => by
      dsimp only
      split_ifs with hx
      · exact NatTrans.naturality_apply (k₀ x hx) θ
          (show ((M ⋙ tensorRight Δ[1]).obj x).obj m from (c, e))
      · rfl)
    (fun {x y} f m c e he => by
      by_cases hx : A x
      · refine (dif_pos (hA f hx)).trans (Eq.trans ?_ (congrArg _ (dif_pos hx).symm))
        exact hf₀ f hx m c e
      · refine Eq.trans ?_ (congrArg _ (dif_neg hx).symm)
        split_ifs with hy
        · obtain he | hc | hc := he
          · exact hk₀' y hy m _ e he
          · exact absurd hc hx
          · exact hk₀ y hy m _ e ((hSA x m c).1 hc y f hy)
        · rfl)
  have hkS (x : C) (m : SimplexCategoryᵒᵖ) (c : (M.obj x).obj m) (hc : c ∈ (S x).obj m)
      (e : (Δ[1] : SSet.{0}).obj m) : (k.app x).app m (c, e) = c := by
    refine (hk x m c e (Or.inr (Or.inr hc))).trans ?_
    split_ifs with hx
    · have h := (hSA x m c).1 hc x (𝟙 x) hx
      rw [M.map_id] at h
      exact hk₀ x hx m c e h
    · rfl
  have hk₁ (x : C) (m : SimplexCategoryᵒᵖ) (c : (M.obj x).obj m) :
      (k.app x).app m (SSet.ι₁.app m c) ∈ (S x).obj m := (hSA x m _).2 fun y f hy => by
    refine (congrArg (R y hy m) (Eq.trans ?_ (congrArg (fun t => t.app m (SSet.ι₁.app m c))
      (k.naturality f)))).mp (hk₀'' y hy m ((M.map f).app m c) _ (const_mem_horn_one 1 c))
    exact ((hk y m _ _ (Or.inr (Or.inl hy))).trans (dif_pos hy)).symm
  let r : M ⟶ subdiagram M S hS :=
    { app := fun x =>
        { app := fun m => ↾fun c => ⟨(k.app x).app m (SSet.ι₁.app m c), hk₁ x m c⟩
          naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun c =>
            Subtype.ext (NatTrans.naturality_apply (SSet.ι₁ ≫ k.app x) θ c) }
      naturality := fun x y f => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun c =>
          Subtype.ext (congrArg (fun t => t.app m (SSet.ι₁.app m c)) (k.naturality f)) }
  have hr : subdiagram.ι hS ≫ r = 𝟙 _ := NatTrans.ext <| funext fun x => NatTrans.ext <|
    funext fun m => ConcreteCategory.hom_ext _ _ fun c => Subtype.ext (hkS x m c.1 c.2 _)
  refine ⟨HigherFusion.isInjectivelyFibrant_of_retract hM hr, fun x => ?_⟩
  refine isWeakEquivalence_of_homotopyInverse (S x).ι (r.app x)
    (congrArg (fun t => HomotopyClass.mk (t.app x)) hr) (HomotopyClass.mk_eq_of_homotopy ?_).symm
  exact
    { h := k.app x
      h₀ := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun c =>
        (hk x m c _ (Or.inl (const_mem_horn_one 0 c))).trans (by
          split_ifs with hx
          · exact hk₀' x hx m c _ (const_mem_horn_one 0 c)
          · rfl)
      h₁ := rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

include hA in
/-- Let `w` be the inclusion of an injectively fibrant diagram in another by weak equivalences. The
simplices that lie in the smaller one wherever they restrict to `A` form an injectively fibrant
diagram that includes by weak equivalences, too. -/
theorem isInjectivelyFibrant_subdiagram (hF : IsInjectivelyFibrant F) (hM : IsInjectivelyFibrant M)
    (hw : ∀ x, IsWeakEquivalence (w.app x))
    (hSA : ∀ x m c, c ∈ (S x).obj m ↔ ∀ y (f : x ⟶ y), A y →
      ∃ b, (w.app y).app m b = (M.map f).app m c) :
    IsInjectivelyFibrant (subdiagram M S hS) ∧ ∀ x, IsWeakEquivalence (S x).ι := by
  obtain ⟨k₀, hk₀, hk₀', hk₀''⟩ := exists_deformation w hF hM hw
  refine isInjectivelyFibrant_subdiagram_of_deformation hA hS hM
    (R := fun x _ m c => ∃ b, (w.app x).app m b = c) (fun x _ => k₀.app x)
    (fun f _ m c e => congrArg (fun t => t.app m (c, e)) (k₀.naturality f)) ?_
    (fun x _ m c e => hk₀' x m c e) (fun x _ m c e => hk₀'' x m c e) hSA
  rintro x - m _ e ⟨b, rfl⟩
  exact hk₀ x m b e

end Core

end Supplements
