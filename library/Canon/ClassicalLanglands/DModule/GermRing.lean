import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks

/-!
# The inverse image of a presheaf of rings

For a continuous map `f : X ⟶ Y` and a presheaf of rings `P` on `Y`, a section of `f⁻¹P` on `U` is
a family of germs `x ↦ s x ∈ P_(f x)` which near every point of `U` comes from a single section of
`P`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (P : TopCat.Presheaf RingCat.{u} Y)

/-- Families of germs of `P` at the images of the points of `U`. -/
abbrev Germs (U : Opens X) : Type u := ∀ x : U, TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x.1)

/-- The germ of a section of `P`. -/
abbrev germHom {V : Opens Y} (y : Y) (hy : y ∈ V) : P.obj (op V) →+* TopCat.Presheaf.stalk (C := RingCat.{u}) P y :=
  (TopCat.Presheaf.germ (C := RingCat.{u}) P V y hy).hom

/-- On `W` the family `s` is given by the section `r`. -/
def IsGivenBy {U : Opens X} (s : Germs f P U) (W : Opens X) {V : Opens Y} (r : P.obj (op V)) :
    Prop :=
  ∃ (hU : W ≤ U) (hV : W ≤ (Opens.map f).obj V),
    ∀ (x : X) (hx : x ∈ W), s ⟨x, hU hx⟩ = germHom P (f x) (hV hx) r

variable {f P}

lemma IsGivenBy.mono {U : Opens X} {s : Germs f P U} {W W' : Opens X} {V V' : Opens Y}
    {r : P.obj (op V)} (h : IsGivenBy f P s W r) (hW : W' ≤ W) (hV : V' ≤ V)
    (hW' : W' ≤ (Opens.map f).obj V') :
    IsGivenBy f P s W' (P.map (homOfLE hV).op r) := by
  obtain ⟨hU, hV₀, he⟩ := h
  refine ⟨hW.trans hU, hW', fun x hx => (he x (hW hx)).trans ?_⟩
  exact (TopCat.Presheaf.germ_res_apply P (homOfLE hV) (f x) (hW' hx) r).symm

variable (f P)

/-- The sections of `f⁻¹P` on `U`. -/
def germSubring (U : Opens X) : Subring (Germs f P U) where
  carrier := {s | ∀ x ∈ U, ∃ (W : Opens X) (V : Opens Y) (r : P.obj (op V)),
    x ∈ W ∧ IsGivenBy f P s W r}
  one_mem' x hx := ⟨U, ⊤, 1, hx, le_rfl, fun _ _ => trivial, fun y hy => (map_one _).symm⟩
  zero_mem' x hx := ⟨U, ⊤, 0, hx, le_rfl, fun _ _ => trivial, fun y hy => (map_zero _).symm⟩
  mul_mem' {s t} hs ht x hx := by
    obtain ⟨W, V, r, hxW, hr⟩ := hs x hx
    obtain ⟨W', V', r', hxW', hr'⟩ := ht x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans hr.2.1) (inf_le_right.trans hr'.2.1)
    refine ⟨W ⊓ W', V ⊓ V', P.map (homOfLE inf_le_left).op r * P.map (homOfLE inf_le_right).op r',
      ⟨hxW, hxW'⟩, inf_le_left.trans hr.1, hle, fun y hy => ?_⟩
    rw [map_mul]
    exact congrArg₂ (· * ·) ((hr.mono inf_le_left inf_le_left hle).2.2 y hy)
      ((hr'.mono inf_le_right inf_le_right hle).2.2 y hy)
  add_mem' {s t} hs ht x hx := by
    obtain ⟨W, V, r, hxW, hr⟩ := hs x hx
    obtain ⟨W', V', r', hxW', hr'⟩ := ht x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans hr.2.1) (inf_le_right.trans hr'.2.1)
    refine ⟨W ⊓ W', V ⊓ V', P.map (homOfLE inf_le_left).op r + P.map (homOfLE inf_le_right).op r',
      ⟨hxW, hxW'⟩, inf_le_left.trans hr.1, hle, fun y hy => ?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·) ((hr.mono inf_le_left inf_le_left hle).2.2 y hy)
      ((hr'.mono inf_le_right inf_le_right hle).2.2 y hy)
  neg_mem' {s} hs x hx := by
    obtain ⟨W, V, r, hxW, hU, hV, he⟩ := hs x hx
    exact ⟨W, V, -r, hxW, hU, hV, fun y hy =>
      (congrArg Neg.neg (he y hy)).trans (map_neg _ _).symm⟩

lemma mem_germSubring_restrict {U U' : Opens X} (h : U' ≤ U) (s : germSubring f P U) :
    (fun x : U' => s.1 ⟨x.1, h x.2⟩) ∈ germSubring f P U' := fun x hx => by
  obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.2 x (h hx)
  exact ⟨W ⊓ U', V, r, ⟨hxW, hx⟩, inf_le_right, inf_le_left.trans hV, fun y hy => he y hy.1⟩

/-- Restriction of families of germs. -/
def germRestrict {U U' : Opens X} (h : U' ≤ U) : germSubring f P U →+* germSubring f P U' where
  toFun s := ⟨fun x => s.1 ⟨x.1, h x.2⟩, mem_germSubring_restrict f P h s⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of rings of locally given families of germs. -/
def germPresheaf : TopCat.Presheaf RingCat.{u} X where
  obj U := RingCat.of (germSubring f P U.unop)
  map i := RingCat.ofHom (germRestrict f P i.unop.le)

theorem germPresheaf_isSheaf : (germPresheaf f P).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  choose i hi using fun x : (iSup U : Opens X) => Opens.mem_iSup.1 x.2
  have hcomp : ∀ (x : (iSup U : Opens X)) (j : ι) (hj : x.1 ∈ U j),
      (sf (i x)).1 ⟨x.1, hi x⟩ = (sf j).1 ⟨x.1, hj⟩ := fun x j hj =>
    congrArg (fun t : germSubring f P (U (i x) ⊓ U j) => t.1 ⟨x.1, hi x, hj⟩) (hsf (i x) j)
  refine ⟨⟨fun x => (sf (i x)).1 ⟨x.1, hi x⟩, fun x hx => ?_⟩,
    fun j => Subtype.ext (funext fun x => hcomp ⟨x.1, _⟩ j x.2), fun t ht => ?_⟩
  · obtain ⟨W, V, r, hxW, hU, hV, he⟩ := (sf (i ⟨x, hx⟩)).2 x (hi ⟨x, hx⟩)
    exact ⟨W, V, r, hxW, fun y hy => le_iSup U _ (hU hy), hV,
      fun y hy => (hcomp ⟨y, _⟩ _ (hU hy)).trans (he y hy)⟩
  · exact Subtype.ext (funext fun x =>
      congrArg (fun s : germSubring f P (U (i x)) => s.1 ⟨x.1, hi x⟩) (ht (i x)))

/-- The inverse image `f⁻¹P` of a presheaf of rings, a sheaf of rings on `X`: its sections are
the families of germs of `P` at the image points which locally come from sections of `P`.
See more: standard textbooks -/
def inverseImageRing : Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  ⟨germPresheaf f P, germPresheaf_isSheaf f P⟩

lemma germ_mem_germSubring {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : P.obj (op V)) : (fun x : U => germHom P (f x.1) (h x.2) r) ∈ germSubring f P U :=
  fun _ hx => ⟨U, V, r, hx, le_rfl, h, fun _ _ => rfl⟩

variable {f P} in
/-- The family of germs of a section, on an open inside its preimage. -/
def toGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    P.obj (op V) →+* germSubring f P U where
  toFun r := ⟨fun x => germHom P (f x.1) (h x.2) r, germ_mem_germSubring f P h r⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' r r' := Subtype.ext (funext fun _ => map_mul _ r r')
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' r r' := Subtype.ext (funext fun _ => map_add _ r r')

/-- The unit `P ⟶ f_* f⁻¹P`. -/
def inverseImageRingUnit : P ⟶ (Opens.map f).op ⋙ (inverseImageRing f P).obj where
  app V := RingCat.ofHom (toGerms (f := f) (P := P) (U := (Opens.map f).obj V.unop) le_rfl)
  naturality _ _ i := RingCat.hom_ext (RingHom.ext fun r => Subtype.ext (funext fun x =>
    TopCat.Presheaf.germ_res_apply' P i (f x.1) x.2 r))

end ClassicalLanglands

end
