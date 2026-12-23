import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismLow.Structured.Proofs.Assembly.UnionLocal
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Locality over a covering family, through the mapping cylinder

A map of diagrams factors as the start of its mapping cylinder, a monomorphism, followed by a
retraction which is a homotopy equivalence at every index.  Simplices of the cylinder are a simplex
`t` of the interval with a simplex of the target if `t` is constantly `1`, and of the source
otherwise.  So locality over a family closed under intersections, known for monomorphisms, holds
for all maps.

## Main definitions

* `CobordismLow.Local.cylinder φ`, `cylinderStart φ`, `cylinderRetract φ`.

## Main results

* `CobordismLow.Local.Sub.isLocal_restrictMap_of_family`: a map local on the members of an
  intersection-closed well-founded family is local on the subdiagrams which they cover.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLow.Local

variable {N : ℕ} {F G : Diagram N} (φ : F ⟶ G)

/-- A simplex of the interval is at the top when it is constantly `1`. -/
def IsTop {l : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj l) : Prop :=
  ∀ i, SSet.stdSimplex.asOrderHom t i = 1

/-- Faces and degeneracies of a top simplex are at the top. -/
theorem IsTop.map {l l' : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{0}).obj l} (h : IsTop t)
    (f : l ⟶ l') : IsTop ((Δ[1] : SSet.{0}).map f t) :=
  fun i ↦ h (f.unop.toOrderHom i)

/-- The join of two simplices of the interval. -/
def intervalSup {l : SimplexCategoryᵒᵖ} (t u : (Δ[1] : SSet.{0}).obj l) :
    (Δ[1] : SSet.{0}).obj l :=
  SSet.stdSimplex.objMk
    { toFun := fun i ↦ SSet.stdSimplex.asOrderHom t i ⊔ SSet.stdSimplex.asOrderHom u i
      monotone' := fun _ _ h ↦ sup_le_sup ((SSet.stdSimplex.asOrderHom t).monotone h)
        ((SSet.stdSimplex.asOrderHom u).monotone h) }

/-- Two simplices of the interval with the same values are equal. -/
theorem interval_ext {l : SimplexCategoryᵒᵖ} {t u : (Δ[1] : SSet.{0}).obj l}
    (h : ∀ i, SSet.stdSimplex.asOrderHom t i = SSet.stdSimplex.asOrderHom u i) : t = u :=
  ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The join with a top simplex is at the top. -/
theorem IsTop.sup {l : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{0}).obj l} (h : IsTop t)
    (u : (Δ[1] : SSet.{0}).obj l) : IsTop (intervalSup t u) := fun i ↦ by
  change SSet.stdSimplex.asOrderHom t i ⊔ SSet.stdSimplex.asOrderHom u i = 1
  rw [h i]
  exact max_eq_left (Fin.le_last _)

/-- The simplices of the mapping cylinder: a simplex of the interval and a simplex of the target
at the top, of the source elsewhere. -/
abbrev CylinderSimplex (F G : Diagram N) (d : Index N) (l : SimplexCategoryᵒᵖ) : Type :=
  {x : (Δ[1] : SSet.{0}).obj l × ((F.obj d).obj l ⊕ (G.obj d).obj l) // IsTop x.1 ↔ x.2.isRight}

open Classical in
/-- The simplex of the cylinder over a simplex of the interval given by a simplex of the source
or of the target, pushed to the target at the top. -/
noncomputable def cylinderSimplex {d : Index N} {l : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{0}).obj l) (x : (F.obj d).obj l ⊕ (G.obj d).obj l)
    (h : x.isRight → IsTop t) : CylinderSimplex F G d l :=
  ⟨(t, if IsTop t then Sum.inr (x.elim ((φ.app d).app l) id) else x), by
    split_ifs with ht
    · simp [ht]
    · exact ⟨fun h' ↦ absurd h' ht, fun h' ↦ absurd (h h') ht⟩⟩

/-- The value in the target of the simplices of the cylinder. -/
theorem elim_cylinderSimplex {d : Index N} {l : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{0}).obj l) (x : (F.obj d).obj l ⊕ (G.obj d).obj l)
    (h : x.isRight → IsTop t) :
    (cylinderSimplex φ t x h).1.2.elim ((φ.app d).app l) id = x.elim ((φ.app d).app l) id := by
  unfold cylinderSimplex
  split_ifs <;> rfl

/-- Away from the top the second part is kept. -/
theorem snd_cylinderSimplex {d : Index N} {l : SimplexCategoryᵒᵖ}
    {t : (Δ[1] : SSet.{0}).obj l} (ht : ¬ IsTop t) (x : (F.obj d).obj l ⊕ (G.obj d).obj l)
    (h : x.isRight → IsTop t) : (cylinderSimplex φ t x h).1.2 = x :=
  if_neg ht

/-- Two simplices of the cylinder are equal when their simplices of the interval, their values in
the target and, away from the top, their second parts agree. -/
theorem cylinderSimplex_ext {d : Index N} {l : SimplexCategoryᵒᵖ}
    {x y : CylinderSimplex F G d l} (ht : x.1.1 = y.1.1)
    (hv : x.1.2.elim ((φ.app d).app l) id = y.1.2.elim ((φ.app d).app l) id)
    (hx : ¬ IsTop x.1.1 → x.1.2 = y.1.2) : x = y := by
  refine Subtype.ext (Prod.ext ht ?_)
  by_cases h : IsTop x.1.1
  · obtain ⟨⟨t, a | a⟩, hx'⟩ := x
    · exact absurd (hx'.1 h) Bool.false_ne_true
    obtain ⟨⟨t', b | b⟩, hy'⟩ := y
    · exact absurd (hy'.1 (show IsTop t' from (show t = t' from ht) ▸ h)) Bool.false_ne_true
    exact congrArg Sum.inr hv
  · exact hx h

/-- The face or degeneracy of a simplex of the cylinder. -/
noncomputable def cylinderFace {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    (x : CylinderSimplex F G d l) : CylinderSimplex F G d l' :=
  cylinderSimplex φ ((Δ[1] : SSet.{0}).map f x.1.1)
    (x.1.2.map ((F.obj d).map f) ((G.obj d).map f))
    fun h ↦ (x.2.2 (by simpa using h)).map f

/-- The value of a face is the face of the value. -/
theorem elim_cylinderFace {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    (x : CylinderSimplex F G d l) :
    (cylinderFace φ f x).1.2.elim ((φ.app d).app l') id =
      (G.obj d).map f (x.1.2.elim ((φ.app d).app l) id) := by
  refine (elim_cylinderSimplex φ _ _ _).trans ?_
  cases x.1.2
  · exact NatTrans.naturality_apply (φ.app d) f _
  · rfl

/-- Away from the top the second part of a face is the face of the second part. -/
theorem snd_cylinderFace {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    (x : CylinderSimplex F G d l) (h : ¬ IsTop ((Δ[1] : SSet.{0}).map f x.1.1)) :
    (cylinderFace φ f x).1.2 = x.1.2.map ((F.obj d).map f) ((G.obj d).map f) :=
  snd_cylinderSimplex φ h _ _

/-- The image of a simplex of the cylinder under a map of indices. -/
noncomputable def cylinderPush {d d' : Index N} (a : d ⟶ d') {l : SimplexCategoryᵒᵖ}
    (x : CylinderSimplex F G d l) : CylinderSimplex F G d' l :=
  cylinderSimplex φ x.1.1 (x.1.2.map ((F.map a).app l) ((G.map a).app l))
    fun h ↦ x.2.2 (by simpa using h)

/-- The value of an image is the image of the value. -/
theorem elim_cylinderPush {d d' : Index N} (a : d ⟶ d') {l : SimplexCategoryᵒᵖ}
    (x : CylinderSimplex F G d l) :
    (cylinderPush φ a x).1.2.elim ((φ.app d').app l) id =
      (G.map a).app l (x.1.2.elim ((φ.app d).app l) id) := by
  refine (elim_cylinderSimplex φ _ _ _).trans ?_
  cases x.1.2
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) l) _
  · rfl

/-- Away from the top the second part of an image is the image of the second part. -/
theorem snd_cylinderPush {d d' : Index N} (a : d ⟶ d') {l : SimplexCategoryᵒᵖ}
    (x : CylinderSimplex F G d l) (h : ¬ IsTop x.1.1) :
    (cylinderPush φ a x).1.2 = x.1.2.map ((F.map a).app l) ((G.map a).app l) :=
  snd_cylinderSimplex φ h _ _

/-- The mapping cylinder of a map of diagrams. -/
noncomputable def cylinder : Diagram N where
  obj d :=
    { obj := CylinderSimplex F G d
      map := fun f ↦ ↾cylinderFace φ f
      map_id := fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine cylinderSimplex_ext φ (x := cylinderFace φ (𝟙 l) x) (y := x) ?_ ?_ fun h ↦ ?_
        · exact (Δ[1] : SSet.{0}).map_id_apply l _
        · exact (elim_cylinderFace φ (𝟙 l) x).trans ((G.obj d).map_id_apply l _)
        · refine (snd_cylinderFace φ (𝟙 l) x h).trans ?_
          cases x.1.2 <;> simp
      map_comp := fun {l l' l''} f g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine cylinderSimplex_ext φ (x := cylinderFace φ (f ≫ g) x)
          (y := cylinderFace φ g (cylinderFace φ f x)) ?_ ?_ fun h ↦ ?_
        · exact (Δ[1] : SSet.{0}).map_comp_apply f g _
        · exact ((elim_cylinderFace φ (f ≫ g) x).trans ((G.obj d).map_comp_apply f g _)).trans
            ((elim_cylinderFace φ g _).trans
              (congrArg ((G.obj d).map g) (elim_cylinderFace φ f x))).symm
        · have hg : ¬ IsTop ((Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f x.1.1)) := fun h' ↦
            h (((Δ[1] : SSet.{0}).map_comp_apply f g _).symm ▸ h' :)
          refine ((snd_cylinderFace φ (f ≫ g) x h).trans ?_).trans
            ((snd_cylinderFace φ g (cylinderFace φ f x) hg).trans (congrArg (Sum.map _ _)
              (snd_cylinderFace φ f x fun h' ↦ hg (h'.map g)))).symm
          cases x.1.2 <;> simp }
  map {d d'} a :=
    { app := fun l ↦ ↾cylinderPush φ a
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ cylinderSimplex_ext φ
        (x := cylinderPush φ a (cylinderFace φ f x)) (y := cylinderFace φ f (cylinderPush φ a x))
        rfl ((((elim_cylinderPush φ a _).trans
              (congrArg ((G.map a).app l') (elim_cylinderFace φ f x))).trans
            (NatTrans.naturality_apply (G.map a) f _)).trans
          ((elim_cylinderFace φ f _).trans
            (congrArg ((G.obj d').map f) (elim_cylinderPush φ a x))).symm)
        fun h ↦ by
          refine ((snd_cylinderPush φ a _ h).trans
            (congrArg (Sum.map _ _) (snd_cylinderFace φ f x h))).trans
            (((snd_cylinderFace φ f (cylinderPush φ a x) h).trans (congrArg (Sum.map _ _)
              (snd_cylinderPush φ a x fun h' ↦ h (h'.map f)))).trans ?_).symm
          cases x.1.2 with
          | inl y => exact congrArg Sum.inl (NatTrans.naturality_apply (F.map a) f y).symm
          | inr y => exact congrArg Sum.inr (NatTrans.naturality_apply (G.map a) f y).symm }
  map_id d := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    cylinderSimplex_ext φ (x := cylinderPush φ (𝟙 d) x) (y := x) rfl
      ((elim_cylinderPush φ (𝟙 d) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id d) l) _))
      fun h ↦ (snd_cylinderPush φ (𝟙 d) x h).trans (by cases x.1.2 <;> simp))
  map_comp {d d' d''} a b := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine cylinderSimplex_ext φ (x := cylinderPush φ (a ≫ b) x)
      (y := cylinderPush φ b (cylinderPush φ a x)) rfl ?_ fun h ↦ ?_
    · refine (elim_cylinderPush φ (a ≫ b) x).trans (((elim_cylinderPush φ b _).trans
        (congrArg ((G.map b).app l) (elim_cylinderPush φ a x))).trans ?_).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp a b) l) _).symm
    · refine ((snd_cylinderPush φ (a ≫ b) x h).trans ?_).trans
        ((snd_cylinderPush φ b (cylinderPush φ a x) h).trans
          (congrArg (Sum.map _ _) (snd_cylinderPush φ a x h))).symm
      rcases x.1.2 with y | y
      · exact congrArg Sum.inl
          (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b) l) y)
      · exact congrArg Sum.inr
          (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp a b) l) y))

/-- A simplex of the cylinder moved up by a simplex of the interval. -/
noncomputable def cylinderRaise {d : Index N} {l : SimplexCategoryᵒᵖ}
    (x : CylinderSimplex F G d l) (u : (Δ[1] : SSet.{0}).obj l) : CylinderSimplex F G d l :=
  cylinderSimplex φ (intervalSup x.1.1 u) x.1.2 fun h ↦ (x.2.2 h).sup u

/-- Moving up keeps the value in the target. -/
theorem elim_cylinderRaise {d : Index N} {l : SimplexCategoryᵒᵖ}
    (x : CylinderSimplex F G d l) (u : (Δ[1] : SSet.{0}).obj l) :
    (cylinderRaise φ x u).1.2.elim ((φ.app d).app l) id = x.1.2.elim ((φ.app d).app l) id :=
  elim_cylinderSimplex φ _ _ _

/-- Below the top moving up keeps the second part. -/
theorem snd_cylinderRaise {d : Index N} {l : SimplexCategoryᵒᵖ}
    (x : CylinderSimplex F G d l) (u : (Δ[1] : SSet.{0}).obj l)
    (h : ¬ IsTop (intervalSup x.1.1 u)) : (cylinderRaise φ x u).1.2 = x.1.2 :=
  snd_cylinderSimplex φ h _ _

/-- Moving up commutes with faces. -/
theorem cylinderRaise_face {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    (x : CylinderSimplex F G d l) (u : (Δ[1] : SSet.{0}).obj l) :
    cylinderRaise φ (cylinderFace φ f x) ((Δ[1] : SSet.{0}).map f u) =
      cylinderFace φ f (cylinderRaise φ x u) := by
  refine cylinderSimplex_ext φ rfl ?_ fun h ↦ ?_
  · exact ((elim_cylinderSimplex φ _ _ _).trans (elim_cylinderFace φ f x)).trans
      ((elim_cylinderFace φ f (cylinderRaise φ x u)).trans
        (congrArg ((G.obj d).map f) (elim_cylinderSimplex φ _ _ _))).symm
  · have h₁ : ¬ IsTop ((Δ[1] : SSet.{0}).map f x.1.1) := fun h' ↦ h (h'.sup _)
    have h₂ : ¬ IsTop (intervalSup x.1.1 u) := fun h' ↦ h (h'.map f)
    exact ((snd_cylinderSimplex φ h _ _).trans (snd_cylinderFace φ f x h₁)).trans
      ((snd_cylinderFace φ f (cylinderRaise φ x u) h).trans
        (congrArg (Sum.map _ _) (snd_cylinderSimplex φ h₂ _ _))).symm

/-- A simplex constantly `0` is not at the top. -/
theorem not_isTop_const_zero (l : SimplexCategoryᵒᵖ) :
    ¬ IsTop (SSet.stdSimplex.const 1 0 l) :=
  fun h ↦ absurd (h 0) (by decide : (0 : Fin 2) ≠ 1)

/-- The start of the mapping cylinder. -/
noncomputable def cylinderStart : F ⟶ cylinder φ where
  app d :=
    { app := fun l ↦ ↾fun a ↦ (⟨(SSet.stdSimplex.const 1 0 l, Sum.inl a),
        iff_of_false (not_isTop_const_zero l) Bool.false_ne_true⟩ : CylinderSimplex F G d l)
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun a ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        exact Eq.symm (snd_cylinderFace φ f _ (not_isTop_const_zero l')) }
  naturality d d' a := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact Eq.symm (snd_cylinderPush φ a _ (not_isTop_const_zero l)))

/-- The retraction of the mapping cylinder onto the target. -/
noncomputable def cylinderRetract : cylinder φ ⟶ G where
  app d :=
    { app := fun l ↦ ↾fun x ↦ Sum.elim ((φ.app d).app l) id x.1.2
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ elim_cylinderFace φ f x }
  naturality _ _ a := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    elim_cylinderPush φ a x)

namespace Sub

variable {φ}

/-- A simplex of the cylinder made of a simplex in one of two subdiagrams is over them. -/
theorem mem_cylinderSimplex {a : Sub F} {b : Sub G} (h : MapsInto φ a b) {d : Index N}
    {l : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{0}).obj l} {x : (F.obj d).obj l ⊕ (G.obj d).obj l}
    (hx : x.elim a.Mem b.Mem) (ht : x.isRight → IsTop t) :
    (cylinderSimplex φ t x ht).1.2.elim a.Mem b.Mem := by
  unfold cylinderSimplex
  rcases x with y | y <;> split_ifs
  exacts [h y hx, hx, hx, hx]

/-- The part of a cylinder over two subdiagrams. -/
noncomputable def cylinderSub {a : Sub F} {b : Sub G} (h : MapsInto φ a b) : Sub (cylinder φ) :=
  ofMem (fun {_ _} x ↦ Sum.elim a.Mem b.Mem x.1.2)
    (fun {d _ _} f x hx ↦ by
      obtain ⟨⟨t, y | y⟩, ht⟩ := x
      · exact mem_cylinderSimplex h (x := Sum.inl ((F.obj d).map f y)) (a.mem_map f hx)
          fun h ↦ (Bool.false_ne_true h).elim
      · exact mem_cylinderSimplex h (x := Sum.inr ((G.obj d).map f y)) (b.mem_map f hx)
          fun _ ↦ (ht.2 rfl).map f)
    fun {d d'} u l x hx ↦ by
      obtain ⟨⟨t, y | y⟩, ht⟩ := x
      · exact mem_cylinderSimplex h (x := Sum.inl ((F.map u).app l y)) (a.mem_app u hx)
          fun h ↦ (Bool.false_ne_true h).elim
      · exact mem_cylinderSimplex h (x := Sum.inr ((G.map u).app l y)) (b.mem_app u hx)
          fun _ ↦ ht.2 rfl

variable {a : Sub F} {b : Sub G} (h : MapsInto φ a b)

/-- The retraction of the part of a cylinder. -/
noncomputable def cylinderSubRetract : (cylinderSub h).toDiagram ⟶ b.toDiagram :=
  restrictMap (cylinderRetract φ) (cylinderSub h) b fun {d l} x hx ↦ by
    obtain ⟨⟨t, y | y⟩, ht⟩ := x
    · exact h y hx
    · exact hx

/-- The retraction of the part of a cylinder is a weak equivalence at every index. -/
theorem isWeakEquivalence_cylinderSubRetract (d : Index N) :
    IsWeakEquivalence ((cylinderSubRetract h).app d) := by
  let ι : (b.toDiagram.obj d) ⟶ ((cylinderSub h).toDiagram.obj d) :=
    { app := fun l ↦ ↾fun y ↦ ⟨(⟨(SSet.stdSimplex.const 1 1 l, Sum.inr y.1),
        iff_of_true (fun _ ↦ rfl) rfl⟩ : CylinderSimplex F G d l), y.2⟩
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
        refine Subtype.ext ?_
        refine cylinderSimplex_ext φ rfl ?_ fun hn ↦ absurd (fun _ ↦ rfl) hn
        exact (elim_cylinderFace φ f (⟨(SSet.stdSimplex.const 1 1 l, Sum.inr y.1),
          iff_of_true (fun _ ↦ rfl) rfl⟩ : CylinderSimplex F G d l)).symm }
  let H : (cylinderSub h).toDiagram.obj d ⊗ Δ[1] ⟶ (cylinderSub h).toDiagram.obj d :=
    { app := fun l ↦ ↾fun q ↦ ⟨cylinderRaise φ q.1.1 q.2, mem_cylinderSimplex h q.1.2 _⟩
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun q ↦
        Subtype.ext (cylinderRaise_face φ f q.1.1 q.2) }
  have hom : SSet.Homotopy (𝟙 _) ((cylinderSubRetract h).app d ≫ ι) :=
    { h := H
      h₀ := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Subtype.ext (cylinderSimplex_ext φ ?_
          (elim_cylinderRaise φ x.1 (SSet.stdSimplex.const 1 0 l))
          fun hn ↦ snd_cylinderRaise φ x.1 (SSet.stdSimplex.const 1 0 l) hn)
        refine interval_ext fun i ↦ ?_
        exact max_eq_left (Fin.zero_le _))
      h₁ := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Subtype.ext (cylinderSimplex_ext φ ?_
          (elim_cylinderRaise φ x.1 (SSet.stdSimplex.const 1 1 l))
          fun hn ↦ absurd (fun i ↦ max_eq_right (Fin.le_last _)) hn)
        refine interval_ext fun i ↦ ?_
        exact max_eq_right (Fin.le_last _))
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        exact hx.elim }
  exact isWeakEquivalence_of_homotopyInverse _ ι (HomotopyClass.mk_eq_of_homotopy hom).symm
    (congrArg HomotopyClass.mk (rfl : ι ≫ (cylinderSubRetract h).app d = 𝟙 _))

/-- The start of the part of a cylinder. -/
noncomputable def cylinderSubStart : a.toDiagram ⟶ (cylinderSub h).toDiagram :=
  restrictMap (cylinderStart φ) a (cylinderSub h) fun _ hx ↦ hx

/-- The start followed by the retraction is the restricted map. -/
theorem cylinderSubStart_retract :
    cylinderSubStart h ≫ cylinderSubRetract h = restrictMap φ a b h :=
  NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

/-- The start of a part is local exactly when the restricted map is. -/
theorem isLocal_cylinderSubStart_iff :
    IsLocal (cylinderSubStart h) ↔ IsLocal (restrictMap φ a b h) := by
  have hr : IsLocal (cylinderSubRetract h) :=
    isLocal_of_levelwise (isWeakEquivalence_cylinderSubRetract h)
  rw [← cylinderSubStart_retract h]
  exact ⟨fun hs ↦ hs.comp hr, fun hφ ↦ IsLocal.of_comp_right hr hφ⟩

/-- **Covering families.** A map which is local on each member of a monotone family, closed under
intersections and indexed by a well-founded meet semilattice, is local on subdiagrams which the
members cover. -/
theorem isLocal_restrictMap_of_family {ι : Type} [SemilatticeInf ι] [WellFoundedLT ι]
    {s : ι → Sub F} {t : ι → Sub G} (hs : Monotone s) (ht : Monotone t)
    (hsinf : ∀ K K', inter (s K) (s K') ≤ s (K ⊓ K'))
    (htinf : ∀ K K', inter (t K) (t K') ≤ t (K ⊓ K'))
    (hst : ∀ K, MapsInto φ (s K) (t K))
    (hloc : ∀ K, IsLocal (restrictMap φ (s K) (t K) (hst K)))
    {a : Sub F} {b : Sub G} (hab : MapsInto φ a b) (has : ∀ K, s K ≤ a) (hbt : ∀ K, t K ≤ b)
    (hacov : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), a.Mem z →
      ∃ K, (s K).Mem z)
    (hbcov : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (G.obj d).obj l), b.Mem z →
      ∃ K, (t K).Mem z) :
    IsLocal (restrictMap φ a b hab) := by
  rw [← isLocal_cylinderSubStart_iff]
  let W : Sub (cylinder φ) := range (a.ι ≫ cylinderStart φ)
  let S : ι → Sub (cylinder φ) := fun K ↦ cylinderSub (hst K)
  have hW : W ≤ cylinderSub hab := fun d l _ ⟨y, hy⟩ ↦ hy ▸ y.2
  have hS : Monotone S := fun K K' hK d l x hx ↦ by
    obtain ⟨⟨t', y | y⟩, h'⟩ := x
    · exact hs hK y hx
    · exact ht hK y hx
  have hinf : ∀ K K', inter (S K) (S K') ≤ S (K ⊓ K') := fun K K' d l x hx ↦ by
    obtain ⟨⟨t', y | y⟩, h'⟩ := x
    · exact hsinf K K' y hx
    · exact htinf K K' y hx
  let e : a.toDiagram ⟶ W.toDiagram := lift (a.ι ≫ cylinderStart φ) W fun y ↦ ⟨y, rfl⟩
  have : IsIso e := isIso_lift _ _ _
    (fun {d l} y y' he ↦ Subtype.ext (Sum.inl.inj
      (congrArg (fun x : CylinderSimplex F G d l ↦ x.1.2) he)))
    fun _ hz ↦ hz
  have hK : ∀ K, IsLocal (homOfLE (inter_le_right W (S K))) := fun K ↦ by
    let eK : (s K).toDiagram ⟶ (inter W (S K)).toDiagram :=
      lift ((s K).ι ≫ cylinderStart φ) _ fun y ↦ ⟨⟨⟨y.1, has K _ y.2⟩, rfl⟩, y.2⟩
    have : IsIso eK := isIso_lift _ _ _
      (fun {d l} y y' he ↦ Subtype.ext (Sum.inl.inj
        (congrArg (fun x : CylinderSimplex F G d l ↦ x.1.2) he)))
      fun z ⟨⟨y, hy⟩, hz⟩ ↦ ⟨⟨y.1, by subst hy; exact hz⟩, hy⟩
    have heK : eK ≫ homOfLE (inter_le_right W (S K)) = cylinderSubStart (hst K) :=
      NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    refine (isLocal_of_isIso eK).of_comp_left ?_
    rw [heK]
    exact (isLocal_cylinderSubStart_iff (hst K)).2 (hloc K)
  have hU := isLocal_union_iUnion W S hS hinf hK hW
    (fun K d l x hx ↦ by
      obtain ⟨⟨t', y | y⟩, h'⟩ := x
      · exact has K y hx
      · exact hbt K y hx)
    (fun {d l} x hx ↦ by
      obtain ⟨⟨t', y | y⟩, h'⟩ := x
      · obtain ⟨K, hy⟩ := hacov y hx
        exact Or.inr ⟨K, hy⟩
      · obtain ⟨K, hy⟩ := hbcov y hx
        exact Or.inr ⟨K, hy⟩)
  have he : e ≫ homOfLE hW = cylinderSubStart hab :=
    NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
  rw [← he]
  exact (isLocal_of_isIso e).comp hU

end Sub

end CobordismLow.Local
