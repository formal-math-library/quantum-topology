/-
The graded idempotent completion of a graded bicategory.
-/
import Canon.Bicategory.GradedAdditive
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.Lemmas.Bicategory.DegreeZero
import Canon.Lemmas.Bicategory.Graded

/-!
# The graded idempotent completion of a graded bicategory

Let `C` be a bicategory with a grading `G`, and `DegreeZero G` its part of degree zero.  The
bicategory `GradedCompletion G` has the objects of `C`; its 1-morphisms are the pairs `(f, e)`
of a 1-morphism `f` of `C` and an idempotent 2-morphism `e` on `f` of degree zero, which are
the 1-morphisms of the idempotent completion of `DegreeZero G`; its 2-morphisms from `(f, e)`
to `(g, e')` are all the 2-morphisms `φ : f ⟶ g` of `C` with `e ≫ φ ≫ e' = φ`.  It is graded
by the degree of `φ` in `C`.  The 2-morphisms of degree zero are the 2-morphisms of the
idempotent completion of `DegreeZero G`, which is included by `DegreeZero.toGradedCompletion`.

* `LocalIdempotentCompletion.locallyPreadditive`, `LocalIdempotentCompletion.whiskerLeft_smul`,
  `LocalIdempotentCompletion.smul_whiskerRight`: horizontal composition in an idempotent
  completion is additive, and commutes with the scalars when it does so in the bicategory.
* `GradedCompletion G`, `GradedCompletion.bicategory`, `GradedCompletion.grading`: the graded
  bicategory; `GradedCompletion.isAdditive`: it is graded additive when `G` is.
* `DegreeZero.toGradedCompletion G`: the inclusion of the idempotent completion of the part of
  degree zero, which does nothing on objects and on 1-morphisms.
-/

namespace CategoryTheory.Bicategory

open Idempotents

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- Horizontal composition in the idempotent completion of a locally preadditive bicategory is
additive in each variable. -/
instance LocalIdempotentCompletion.locallyPreadditive [LocallyPreadditive C] :
    LocallyPreadditive (LocalIdempotentCompletion C) where
  whiskerLeft_add P _ _ η θ := Karoubi.Hom.ext (by
    change hcomp₂ P.p (η.f + θ.f) = hcomp₂ P.p η.f + hcomp₂ P.p θ.f
    simp only [hcomp₂, LocallyPreadditive.whiskerLeft_add, Preadditive.comp_add])
  add_whiskerRight η θ Q := Karoubi.Hom.ext (by
    change hcomp₂ (η.f + θ.f) Q.p = hcomp₂ η.f Q.p + hcomp₂ θ.f Q.p
    simp only [hcomp₂, LocallyPreadditive.add_whiskerRight, Preadditive.add_comp])

/-- Whiskering on the left in the idempotent completion commutes with the scalars when it does
so in `C`. -/
theorem LocalIdempotentCompletion.whiskerLeft_smul {k : Type*} [Semiring k]
    [∀ a b : C, Linear k (a ⟶ b)]
    (hl : ∀ {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h), f ◁ (r • η) = r • f ◁ η)
    {a b c : LocalIdempotentCompletion C} (P : a ⟶ b) {Q R : b ⟶ c} (r : k) (φ : Q ⟶ R) :
    P ◁ (r • φ) = r • P ◁ φ :=
  Karoubi.Hom.ext (by
    change hcomp₂ P.p (r • φ.f) = r • hcomp₂ P.p φ.f
    simp only [hcomp₂, hl, Linear.comp_smul])

/-- Whiskering on the right in the idempotent completion commutes with the scalars when it
does so in `C`. -/
theorem LocalIdempotentCompletion.smul_whiskerRight {k : Type*} [Semiring k]
    [∀ a b : C, Linear k (a ⟶ b)]
    (hr : ∀ {a b c : C} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c), (r • η) ▷ h = r • η ▷ h)
    {a b c : LocalIdempotentCompletion C} {P Q : a ⟶ b} (r : k) (φ : P ⟶ Q) (R : b ⟶ c) :
    (r • φ) ▷ R = r • φ ▷ R :=
  Karoubi.Hom.ext (by
    change hcomp₂ (r • φ.f) R.p = r • hcomp₂ φ.f R.p
    simp only [hcomp₂, hr, Linear.smul_comp])

/-- An endomorphism of degree zero of a retract `f` of `p`, carried to `p` along a homogeneous
section and a homogeneous retraction, has degree zero. -/
theorem Grading.retract_comp_mem (G : Grading C) {a b : C} {f p : a ⟶ b} {i : f ⟶ p} {q : p ⟶ f}
    (hiq : i ≫ q = 𝟙 f) {s t : ℤ} (hi : i ∈ G.deg f p s) (hq : q ∈ G.deg p f t) {e : f ⟶ f}
    (he : e ∈ G.deg f f 0) : q ≫ e ≫ i ∈ G.deg p p 0 := by
  by_cases hst : s + t = 0
  · exact Grading.mem_of_eq (by omega) (G.comp_mem hq (G.comp_mem he hi))
  · have h1 : 𝟙 f ∈ G.deg f f (s + t) := hiq ▸ G.comp_mem hi hq
    have h0 : 𝟙 f = 0 := Grading.eq_zero_of_mem_of_mem hst h1 (G.id_mem f)
    have he0 : e = 0 := by rw [← Category.comp_id e, h0, Limits.comp_zero]
    rw [he0, Limits.zero_comp, Limits.comp_zero]
    exact zero_mem _

/-- The objects of the graded idempotent completion of a bicategory `C` with a grading `G`:
the objects of `C`. -/
def GradedCompletion (_G : Grading C) : Type u :=
  LocalIdempotentCompletion C

namespace GradedCompletion

variable {G : Grading C}

/-- The object of the idempotent completion of `C` that an object of `GradedCompletion G`
is. -/
def base (a : GradedCompletion G) : LocalIdempotentCompletion C :=
  a

/-- The 1-morphisms of `GradedCompletion G`: the 1-morphisms `(f, e)` of the idempotent
completion of `C` whose idempotent `e` has degree zero. -/
def Hom (a b : GradedCompletion G) : Type (max v w) :=
  {P : a.base ⟶ b.base // P.p ∈ G.deg P.X P.X 0}

/-- The category of 1-morphisms from `a` to `b`: a full subcategory of that of the idempotent
completion of `C`. -/
instance homCategory (a b : GradedCompletion G) : Category (Hom a b) where
  Hom P Q := P.1 ⟶ Q.1
  id P := 𝟙 P.1
  comp {P Q R} η θ := (η : P.1 ⟶ Q.1) ≫ (θ : Q.1 ⟶ R.1)
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc ..

/-- The idempotent of an identity 1-morphism has degree zero. -/
theorem id_p_mem (a : GradedCompletion G) :
    (𝟙 a.base : a.base ⟶ a.base).p ∈ G.deg (𝟙 a.base : a.base ⟶ a.base).X _ 0 :=
  G.id_mem _

/-- The idempotent of a composite of two 1-morphisms with idempotents of degree zero has
degree zero. -/
theorem comp_p_mem {a b c : GradedCompletion G} (P : Hom a b) (Q : Hom b c) :
    (P.1 ≫ Q.1).p ∈ G.deg (P.1 ≫ Q.1).X _ 0 := by
  have h := G.comp_mem (G.whiskerRight_mem Q.1.X P.2) (G.whiskerLeft_mem P.1.X Q.2)
  rwa [add_zero] at h

/-- The bicategory structure: the 1-morphisms are composed, and the 2-morphisms are composed
and whiskered, as in the idempotent completion of `C`. -/
instance bicategory : Bicategory (GradedCompletion G) where
  Hom := Hom
  id a := ⟨𝟙 a.base, id_p_mem a⟩
  comp P Q := ⟨P.1 ≫ Q.1, comp_p_mem P Q⟩
  homCategory := homCategory
  whiskerLeft P _ _ φ := P.1 ◁ φ
  whiskerRight φ Q := φ ▷ Q.1
  associator P Q R :=
    { hom := (α_ P.1 Q.1 R.1).hom
      inv := (α_ P.1 Q.1 R.1).inv
      hom_inv_id := Iso.hom_inv_id (α_ P.1 Q.1 R.1)
      inv_hom_id := Iso.inv_hom_id (α_ P.1 Q.1 R.1) }
  leftUnitor P :=
    { hom := (λ_ P.1).hom
      inv := (λ_ P.1).inv
      hom_inv_id := Iso.hom_inv_id (λ_ P.1)
      inv_hom_id := Iso.inv_hom_id (λ_ P.1) }
  rightUnitor P :=
    { hom := (ρ_ P.1).hom
      inv := (ρ_ P.1).inv
      hom_inv_id := Iso.hom_inv_id (ρ_ P.1)
      inv_hom_id := Iso.inv_hom_id (ρ_ P.1) }
  whiskerLeft_id P Q := whiskerLeft_id P.1 Q.1
  whiskerLeft_comp P Q R S η θ :=
    whiskerLeft_comp P.1 (g := Q.1) (h := R.1) (i := S.1) η θ
  id_whiskerLeft {_ _ P Q} η := id_whiskerLeft (f := P.1) (g := Q.1) η
  comp_whiskerLeft P Q R S η := comp_whiskerLeft P.1 Q.1 (h := R.1) (h' := S.1) η
  id_whiskerRight P Q := id_whiskerRight P.1 Q.1
  comp_whiskerRight {_ _ _ P Q R} η θ S :=
    comp_whiskerRight (f := P.1) (g := Q.1) (h := R.1) η θ S.1
  whiskerRight_id {_ _ P Q} η := whiskerRight_id (f := P.1) (g := Q.1) η
  whiskerRight_comp {_ _ _ _ P Q} η R S :=
    whiskerRight_comp (f := P.1) (f' := Q.1) η R.1 S.1
  whisker_assoc P Q R η S := whisker_assoc P.1 (g := Q.1) (g' := R.1) η S.1
  whisker_exchange {_ _ _ f g h i} η θ :=
    whisker_exchange (f := f.1) (g := g.1) (h := h.1) (i := i.1) η θ
  pentagon P Q R S := pentagon P.1 Q.1 R.1 S.1
  triangle P Q := triangle P.1 Q.1

/-- The 2-morphisms between two 1-morphisms of `GradedCompletion G` form an additive group. -/
instance instAddCommGroupHom₂ {a b : GradedCompletion G} (P Q : a ⟶ b) : AddCommGroup (P ⟶ Q) :=
  inferInstanceAs (AddCommGroup (P.1 ⟶ Q.1))

/-- The categories of 1-morphisms of `GradedCompletion G` are preadditive. -/
instance instPreadditiveHom (a b : GradedCompletion G) : Preadditive (a ⟶ b) where
  homGroup P Q := instAddCommGroupHom₂ P Q
  add_comp P Q R η η' θ := Preadditive.add_comp P.1 Q.1 R.1 η η' θ
  comp_add P Q R η θ θ' := Preadditive.comp_add P.1 Q.1 R.1 η θ θ'

/-- The categories of 1-morphisms of `GradedCompletion G` are linear over `k` when those of
`C` are. -/
instance homLinear (k : Type*) [Semiring k] [∀ a b : C, Linear k (a ⟶ b)]
    (a b : GradedCompletion G) : Linear k (a ⟶ b) where
  homModule P Q := inferInstanceAs (Module k (P.1 ⟶ Q.1))
  smul_comp P Q R r η θ := Linear.smul_comp P.1 Q.1 R.1 r η θ
  comp_smul P Q R η r θ := Linear.comp_smul P.1 Q.1 R.1 η r θ

/-- The 2-morphisms of degree `n` between two 1-morphisms of `GradedCompletion G`: those whose
underlying 2-morphism has degree `n` in `C`. -/
def degree {a b : GradedCompletion G} (P Q : a ⟶ b) (n : ℤ) : AddSubgroup (P ⟶ Q) where
  carrier := {φ | Karoubi.Hom.f φ ∈ G.deg P.1.X Q.1.X n}
  add_mem' hφ hψ := (G.deg P.1.X Q.1.X n).add_mem hφ hψ
  zero_mem' := (G.deg P.1.X Q.1.X n).zero_mem
  neg_mem' hφ := (G.deg P.1.X Q.1.X n).neg_mem hφ

/-- A 2-morphism of degree `n` of `C` between the 1-morphisms under `P` and `Q`, cut by the
idempotents of `P` and `Q`: a 2-morphism of degree `n` from `P` to `Q`. -/
def cut {a b : GradedCompletion G} (P Q : a ⟶ b) (n : ℤ) :
    G.deg P.1.X Q.1.X n →+ degree P Q n where
  toFun x := ⟨⟨P.1.p ≫ x.1 ≫ Q.1.p, by
      simp only [Category.assoc, Karoubi.idem, Karoubi.idem_assoc]⟩, by
    have h := G.comp_mem P.2 (G.comp_mem x.2 Q.2)
    rwa [add_zero, zero_add] at h⟩
  map_zero' := Subtype.ext (Karoubi.Hom.ext (by
    change P.1.p ≫ (0 : P.1.X ⟶ Q.1.X) ≫ Q.1.p = 0
    rw [Limits.zero_comp, Limits.comp_zero]))
  map_add' x y := Subtype.ext (Karoubi.Hom.ext (by
    change P.1.p ≫ (x.1 + y.1) ≫ Q.1.p = P.1.p ≫ x.1 ≫ Q.1.p + P.1.p ≫ y.1 ≫ Q.1.p
    rw [Preadditive.add_comp, Preadditive.comp_add]))

/-- The underlying 2-morphism of `C` of a 2-morphism of degree `n`. -/
def underlying {a b : GradedCompletion G} (P Q : a ⟶ b) (n : ℤ) :
    degree P Q n →+ G.deg P.1.X Q.1.X n where
  toFun φ := ⟨φ.1.f, φ.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The group of 2-morphisms between two 1-morphisms of `GradedCompletion G` is the direct sum
of its homogeneous parts. -/
theorem isInternal_degree {a b : GradedCompletion G} (P Q : a ⟶ b) :
    DirectSum.IsInternal (degree P Q) := by
  classical
  have hu : (Karoubi.inclusionHom P.1 Q.1).comp (DirectSum.coeAddMonoidHom (degree P Q)) =
      (DirectSum.coeAddMonoidHom (G.deg P.1.X Q.1.X)).comp
        (DirectSum.map (underlying P Q)) := by
    refine DirectSum.addHom_ext fun n y => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  have hc : (Karoubi.inclusionHom P.1 Q.1).comp ((DirectSum.coeAddMonoidHom (degree P Q)).comp
      (DirectSum.map (cut P Q))) =
      ((Preadditive.leftComp Q.1.X P.1.p).comp (Preadditive.rightComp P.1.X Q.1.p)).comp
        (DirectSum.coeAddMonoidHom (G.deg P.1.X Q.1.X)) := by
    refine DirectSum.addHom_ext fun n y => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    change P.1.p ≫ y.1 ≫ Q.1.p = P.1.p ≫ y.1 ≫ Q.1.p
    rfl
  refine ⟨fun x y hxy => ?_, fun φ => ?_⟩
  · have h1 := congrArg (Karoubi.inclusionHom P.1 Q.1) hxy
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, hu, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply] at h1
    exact (DirectSum.map_injective (underlying P Q)).2
      (fun n φ ψ h => Subtype.ext (Karoubi.Hom.ext (congrArg Subtype.val h)))
      ((G.isInternal P.1.X Q.1.X).injective h1)
  · obtain ⟨x, hx⟩ := (G.isInternal P.1.X Q.1.X).surjective (Karoubi.Hom.f φ)
    refine ⟨DirectSum.map (cut P Q) x, Karoubi.Hom.ext ?_⟩
    have h1 := DFunLike.congr_fun hc x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hx] at h1
    refine h1.trans ?_
    change P.1.p ≫ Karoubi.Hom.f φ ≫ Q.1.p = Karoubi.Hom.f φ
    rw [Karoubi.comp_p, Karoubi.p_comp]

variable (G) in
/-- The grading of `GradedCompletion G`: a 2-morphism from `(f, e)` to `(g, e')` has degree `n`
when it is a 2-morphism `f ⟶ g` of `C` of degree `n`. -/
@[instance_reducible]
def grading : Grading (GradedCompletion G) where
  whiskerLeft_add P Q R η θ :=
    (@LocalIdempotentCompletion.locallyPreadditive C _ _ G.toLocallyPreadditive).whiskerLeft_add
      P.1 (g := Q.1) (h := R.1) η θ
  add_whiskerRight {_ _ _ P Q} η θ R :=
    (@LocalIdempotentCompletion.locallyPreadditive C _ _ G.toLocallyPreadditive).add_whiskerRight
      (f := P.1) (g := Q.1) η θ R.1
  deg := degree
  isInternal := isInternal_degree
  id_mem P := P.2
  comp_mem hη hθ := G.comp_mem hη hθ
  whiskerLeft_mem P Q R n η hη := by
    have h := G.comp_mem (G.whiskerRight_mem Q.1.X P.2) (G.whiskerLeft_mem P.1.X hη)
    rwa [zero_add] at h
  whiskerRight_mem {_ _ _ P Q n η} R hη := by
    have h := G.comp_mem (G.whiskerRight_mem R.1.X hη) (G.whiskerLeft_mem Q.1.X R.2)
    rwa [add_zero] at h
  associator_hom_mem P Q R := by
    have h := G.comp_mem
      (G.comp_mem (G.whiskerRight_mem R.1.X (comp_p_mem P Q))
        (G.whiskerLeft_mem (P.1.X ≫ Q.1.X) R.2))
      (G.associator_hom_mem P.1.X Q.1.X R.1.X)
    rwa [add_zero, add_zero] at h
  leftUnitor_hom_mem P := by
    have h := G.comp_mem (G.leftUnitor_hom_mem P.1.X) P.2
    rwa [add_zero] at h
  rightUnitor_hom_mem P := by
    have h := G.comp_mem (G.rightUnitor_hom_mem P.1.X) P.2
    rwa [add_zero] at h

open Limits in
/-- The graded idempotent completion of a graded additive bicategory is graded additive: a
direct sum of `(f, e)` and `(g, e')` is a direct sum of `f` and `g` with the sum of the two
idempotents. -/
theorem isAdditive (h : G.IsAdditive) : (grading G).IsAdditive where
  hasZeroObject a b := by
    obtain ⟨⟨Z, -⟩⟩ := h.hasZeroObject a.base.as b.base.as
    let P : a ⟶ b := ⟨⟨Z, 0, zero_comp⟩, zero_mem _⟩
    exact ⟨⟨P, (IsZero.iff_id_eq_zero P).2 (Karoubi.Hom.ext rfl)⟩⟩
  exists_bicone {a b} P Q := by
    obtain ⟨c, ⟨hc⟩, ⟨s₁, h₁⟩, ⟨s₂, h₂⟩, ⟨s₃, h₃⟩, ⟨s₄, h₄⟩⟩ := h.exists_bicone P.1.X Q.1.X
    let ε : c.pt ⟶ c.pt := c.fst ≫ P.1.p ≫ c.inl + c.snd ≫ Q.1.p ≫ c.inr
    have hε : ε ≫ ε = ε := by
      simp only [ε, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        BinaryBicone.inl_fst_assoc, BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc,
        BinaryBicone.inr_snd_assoc, Karoubi.idem_assoc, zero_comp, comp_zero, add_zero,
        zero_add]
    have hε0 : ε ∈ G.deg c.pt c.pt 0 :=
      add_mem (Grading.retract_comp_mem _ c.inl_fst h₁ h₃ P.2)
        (Grading.retract_comp_mem _ c.inr_snd h₂ h₄ Q.2)
    let R : a ⟶ b := ⟨⟨c.pt, ε, hε⟩, hε0⟩
    let inl : P ⟶ R := ⟨P.1.p ≫ c.inl, by
      simp only [R, ε, Preadditive.comp_add, Category.assoc, BinaryBicone.inl_fst_assoc,
        BinaryBicone.inl_snd_assoc, Karoubi.idem_assoc, zero_comp, comp_zero, add_zero]⟩
    let inr : Q ⟶ R := ⟨Q.1.p ≫ c.inr, by
      simp only [R, ε, Preadditive.comp_add, Category.assoc, BinaryBicone.inr_fst_assoc,
        BinaryBicone.inr_snd_assoc, Karoubi.idem_assoc, zero_comp, comp_zero, zero_add]⟩
    let fst : R ⟶ P := ⟨c.fst ≫ P.1.p, by
      simp only [R, ε, Preadditive.add_comp, Category.assoc, BinaryBicone.inl_fst_assoc,
        BinaryBicone.inr_fst_assoc, Karoubi.idem, zero_comp, comp_zero, add_zero]⟩
    let snd : R ⟶ Q := ⟨c.snd ≫ Q.1.p, by
      simp only [R, ε, Preadditive.add_comp, Category.assoc, BinaryBicone.inl_snd_assoc,
        BinaryBicone.inr_snd_assoc, Karoubi.idem, zero_comp, comp_zero, zero_add]⟩
    refine ⟨{ pt := R, fst := fst, snd := snd, inl := inl, inr := inr
              inl_fst := Karoubi.Hom.ext ?_
              inl_snd := Karoubi.Hom.ext ?_
              inr_fst := Karoubi.Hom.ext ?_
              inr_snd := Karoubi.Hom.ext ?_ },
      ⟨isBinaryBilimitOfTotal _ (Karoubi.Hom.ext ?_)⟩, ⟨s₁, ?_⟩, ⟨s₂, ?_⟩, ⟨s₃, ?_⟩, ⟨s₄, ?_⟩⟩
    · change (P.1.p ≫ c.inl) ≫ c.fst ≫ P.1.p = P.1.p
      simp only [Category.assoc, BinaryBicone.inl_fst_assoc, Karoubi.idem]
    · change (P.1.p ≫ c.inl) ≫ c.snd ≫ Q.1.p = 0
      simp only [Category.assoc, BinaryBicone.inl_snd_assoc, zero_comp, comp_zero]
    · change (Q.1.p ≫ c.inr) ≫ c.fst ≫ P.1.p = 0
      simp only [Category.assoc, BinaryBicone.inr_fst_assoc, zero_comp, comp_zero]
    · change (Q.1.p ≫ c.inr) ≫ c.snd ≫ Q.1.p = Q.1.p
      simp only [Category.assoc, BinaryBicone.inr_snd_assoc, Karoubi.idem]
    · change (c.fst ≫ P.1.p) ≫ P.1.p ≫ c.inl + (c.snd ≫ Q.1.p) ≫ Q.1.p ≫ c.inr = ε
      simp only [ε, Category.assoc, Karoubi.idem_assoc]
    · have h' := G.comp_mem P.2 h₁
      rwa [zero_add] at h'
    · have h' := G.comp_mem Q.2 h₂
      rwa [zero_add] at h'
    · have h' := G.comp_mem h₃ P.2
      rwa [add_zero] at h'
    · have h' := G.comp_mem h₄ Q.2
      rwa [add_zero] at h'

end GradedCompletion

namespace DegreeZero

variable (G : Grading C)

/-- The object of `GradedCompletion G` that an object of the idempotent completion of the part
of degree zero is: the same object of `C`. -/
def completionObj (a : LocalIdempotentCompletion (DegreeZero G)) : GradedCompletion G :=
  LocalIdempotentCompletion.of a.as.as

variable {G} in
/-- The 1-morphism of `GradedCompletion G` that a 1-morphism `(f, e)` of the idempotent
completion of the part of degree zero is: the same 1-morphism of `C` with the same idempotent,
which has degree zero. -/
def completionMap {a b : LocalIdempotentCompletion (DegreeZero G)} (P : a ⟶ b) :
    completionObj G a ⟶ completionObj G b :=
  ⟨⟨P.X.hom, P.p.1, congrArg Subtype.val P.idem⟩, P.p.2⟩

/-- The inclusion of the idempotent completion of the part of degree zero into
`GradedCompletion G`: it does nothing on objects and on 1-morphisms, and takes a 2-morphism to
its underlying 2-morphism of `C`. -/
def toGradedCompletion :
    Pseudofunctor (LocalIdempotentCompletion (DegreeZero G)) (GradedCompletion G) where
  obj := completionObj G
  map P := completionMap P
  map₂ φ := ⟨φ.f.1, congrArg Subtype.val φ.comm⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left P Q R φ := by
    change _ = 𝟙 (completionMap P ≫ completionMap Q) ≫ _ ≫ 𝟙 (completionMap P ≫ completionMap R)
    rw [Category.id_comp, Category.comp_id]
    rfl
  map₂_whisker_right {_ _ _ P Q} φ R := by
    change _ = 𝟙 (completionMap P ≫ completionMap R) ≫ _ ≫ 𝟙 (completionMap Q ≫ completionMap R)
    rw [Category.id_comp, Category.comp_id]
    rfl
  map₂_associator P Q R := by
    change _ = 𝟙 ((completionMap P ≫ completionMap Q) ≫ completionMap R) ≫
      𝟙 (completionMap P ≫ completionMap Q) ▷ completionMap R ≫
        (α_ (completionMap P) (completionMap Q) (completionMap R)).hom ≫
          completionMap P ◁ 𝟙 (completionMap Q ≫ completionMap R) ≫
            𝟙 (completionMap P ≫ completionMap Q ≫ completionMap R)
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    rfl
  map₂_left_unitor {a _} P := by
    change _ = 𝟙 (𝟙 _ ≫ completionMap P) ≫ 𝟙 (𝟙 _) ▷ completionMap P ≫
      (λ_ (completionMap P)).hom
    rw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  map₂_right_unitor {_ b} P := by
    change _ = 𝟙 (completionMap P ≫ 𝟙 _) ≫ completionMap P ◁ 𝟙 (𝟙 _) ≫
      (ρ_ (completionMap P)).hom
    rw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

end DegreeZero

end CategoryTheory.Bicategory
