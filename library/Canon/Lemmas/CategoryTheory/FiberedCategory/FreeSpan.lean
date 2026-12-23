import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Arrows that are free with respect to a span

Let `r : 𝒳 ⥤ 𝒜` lie over `𝒟` by `q` and let `lf : z ⟶ u` and `la : z ⟶ a` be a span of `𝒳`.  An
arrow `φ : y ⟶ u` is free with respect to the span when it is the image of a cocartesian arrow
`c : w ⟶ y` under an arrow `α : w ⟶ z` with invertible image in `𝒜` whose composite with `la` is
cocartesian.  For `z` the pair of an algebra and a module, `lf` the projection and `la` the
action, this says that the action carries the pair of the algebra and `y` isomorphically to the
module: the module is free on `y`.

Free arrows go to free arrows along cocartesian morphisms of spans, and a morphism of spans
between free arrows is invertible at `a`, provided the cocartesian arrows of the class of the
projections are cartesian for `r`, as in Segal's condition (Lurie, *Higher algebra*, Definition
4.2.1.13 and Proposition 4.2.4.2).

## Main definitions and results

* `CategoryTheory.IsFreeSpan q r lf la φ`.
* `CategoryTheory.IsFreeSpan.transport`: free arrows go to free arrows.
* `CategoryTheory.IsFreeSpan.isIso_of_morphism`: free arrows are unique.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open CategoryTheory.Functor Category

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳]

section

variable (P : 𝒳 ⥤ 𝒟)

/-- A strongly cocartesian arrow is strongly cocartesian over its image. -/
theorem isStronglyCocartesian_map_self {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y)
    (h : P.IsStronglyCocartesian f φ) : P.IsStronglyCocartesian (P.map φ) φ := by
  subst_hom_lift P f φ
  exact h

/-- Composites of strongly cocartesian arrows, over their images. -/
theorem isStronglyCocartesian_map_comp {x y z : 𝒳} {φ : x ⟶ y} {ψ : y ⟶ z}
    (hφ : P.IsStronglyCocartesian (P.map φ) φ) (hψ : P.IsStronglyCocartesian (P.map ψ) ψ) :
    P.IsStronglyCocartesian (P.map (φ ≫ ψ)) (φ ≫ ψ) := by
  rw [P.map_comp]
  infer_instance

/-- Cancellation of strongly cocartesian arrows, over their images. -/
theorem isStronglyCocartesian_map_of_comp {x y z : 𝒳} {φ : x ⟶ y} {ψ : y ⟶ z}
    (hφ : P.IsStronglyCocartesian (P.map φ) φ)
    (h : P.IsStronglyCocartesian (P.map (φ ≫ ψ)) (φ ≫ ψ)) :
    P.IsStronglyCocartesian (P.map ψ) ψ := by
  rw [P.map_comp] at h
  exact IsStronglyCocartesian.of_comp (p := P) (f := P.map φ) (g := P.map ψ) (φ := φ) (ψ := ψ)

/-- Isomorphisms are strongly cocartesian over their images. -/
theorem isStronglyCocartesian_map_of_isIso {x y : 𝒳} (φ : x ⟶ y) [IsIso φ] :
    P.IsStronglyCocartesian (P.map φ) φ :=
  IsStronglyCocartesian.of_isIso P _ _

/-- A strongly cocartesian arrow with invertible image is invertible. -/
theorem isIso_of_isStronglyCocartesian_map {x y : 𝒳} {φ : x ⟶ y}
    (h : P.IsStronglyCocartesian (P.map φ) φ) [IsIso (P.map φ)] : IsIso φ :=
  IsStronglyCocartesian.isIso_of_base_isIso P (P.map φ) φ

end

variable (q : 𝒜 ⥤ 𝒟) (r : 𝒳 ⥤ 𝒜)

/-- An arrow `φ : y ⟶ u` is free with respect to a span `lf : z ⟶ u`, `la : z ⟶ a` if an arrow
with invertible image in `𝒜` carries a cocartesian arrow to `y` into the span, its composite with
`la` being cocartesian. -/
def IsFreeSpan {z u a y : 𝒳} (lf : z ⟶ u) (la : z ⟶ a) (φ : y ⟶ u) : Prop :=
  ∃ (w : 𝒳) (c : w ⟶ y) (α : w ⟶ z),
    (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map c) c ∧ IsIso (r.map α) ∧
      (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map (α ≫ la)) (α ≫ la) ∧ c ≫ φ = α ≫ lf

variable {q r}

/-- In a square with two cocartesian sides, if one of the other two sides has invertible image in
`𝒜` and the other in `𝒟`, then the latter has invertible image in `𝒜`. -/
theorem isIso_map_of_cocartesian_square
    (hr : ∀ {x y : 𝒳} (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map φ) φ →
      q.IsStronglyCocartesian (q.map (r.map φ)) (r.map φ))
    {y u y' u' : 𝒳} {φ : y ⟶ u} {φ' : y' ⟶ u'} {gy : y ⟶ y'} {gu : u ⟶ u'}
    (hgy : (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map gy) gy)
    (hgu : (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map gu) gu) (h : gy ≫ φ' = φ ≫ gu)
    [IsIso (r.map φ)] [IsIso (q.map (r.map φ'))] : IsIso (r.map φ') := by
  have h₁ : q.IsStronglyCocartesian (q.map (r.map φ ≫ r.map gu)) (r.map φ ≫ r.map gu) :=
    isStronglyCocartesian_map_comp q (isStronglyCocartesian_map_of_isIso q _) (hr _ hgu)
  rw [← r.map_comp, ← h, r.map_comp] at h₁
  exact isIso_of_isStronglyCocartesian_map q
    (isStronglyCocartesian_map_of_comp q (hr _ hgy) h₁)

/-- **Free arrows go to free arrows** along cocartesian morphisms of spans. -/
theorem IsFreeSpan.transport
    (hlift : ∀ (x : 𝒳) {S : 𝒟} (f : (r ⋙ q).obj x ⟶ S),
      ∃ (y : 𝒳) (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian f φ)
    (hr : ∀ {x y : 𝒳} (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map φ) φ →
      q.IsStronglyCocartesian (q.map (r.map φ)) (r.map φ))
    {z u a y z' u' a' y' : 𝒳} {lf : z ⟶ u} {la : z ⟶ a} {φ : y ⟶ u} {lf' : z' ⟶ u'}
    {la' : z' ⟶ a'} {φ' : y' ⟶ u'} (h : IsFreeSpan q r lf la φ)
    {gy : y ⟶ y'} {g : z ⟶ z'} {gu : u ⟶ u'} {ga : a ⟶ a'}
    (hgy : (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map gy) gy)
    (hg : (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map g) g)
    (hga : (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map ga) ga)
    (sqf : g ≫ lf' = lf ≫ gu) (sqa : g ≫ la' = la ≫ ga) (sq : gy ≫ φ' = φ ≫ gu)
    [IsIso ((r ⋙ q).map φ')] : IsFreeSpan q r lf' la' φ' := by
  obtain ⟨w, c, α, hc, hα, hαa, hcf⟩ := h
  let P := r ⋙ q
  let f : P.obj w ⟶ P.obj z' := P.map (α ≫ g)
  obtain ⟨w', gw, hgw⟩ := hlift w f
  have hgw' := isStronglyCocartesian_map_self P f gw hgw
  have hw' : P.obj w' = P.obj z' := IsHomLift.codomain_eq P f gw
  -- the two factorisations
  have hb : P.map (c ≫ gy) = f ≫ P.map lf' ≫ inv (P.map φ') := by
    rw [← assoc f, IsIso.eq_comp_inv, ← P.map_comp, ← P.map_comp, assoc, sq, reassoc_of% hcf,
      ← sqf, ← assoc]
  let c' : w' ⟶ y' := IsStronglyCocartesian.map P f gw hb (c ≫ gy)
  have hc'₁ : gw ≫ c' = c ≫ gy := IsStronglyCocartesian.fac P f gw hb (c ≫ gy)
  let α' : w' ⟶ z' := IsStronglyCocartesian.map P f gw (comp_id f).symm (α ≫ g)
  have hα'₁ : gw ≫ α' = α ≫ g :=
    IsStronglyCocartesian.fac P f gw (comp_id f).symm (α ≫ g)
  have hα'b : P.map α' = eqToHom hw' := by
    have := IsHomLift.fac' P (𝟙 (P.obj z')) α'
    simpa using this
  refine ⟨w', c', α', ?_, ?_, ?_, ?_⟩
  · refine isStronglyCocartesian_map_of_comp P hgw' ?_
    rw [hc'₁]
    exact isStronglyCocartesian_map_comp P hc hgy
  · have : IsIso (q.map (r.map α')) := by
      change IsIso (P.map α')
      rw [hα'b]
      infer_instance
    exact isIso_map_of_cocartesian_square (φ := α) hr hgw' hg hα'₁
  · refine isStronglyCocartesian_map_of_comp P hgw' ?_
    rw [← assoc, hα'₁, assoc, sqa, ← assoc]
    exact isStronglyCocartesian_map_comp P hαa hga
  · have e : gw ≫ c' ≫ φ' = gw ≫ α' ≫ lf' := by
      rw [reassoc_of% hc'₁, sq, reassoc_of% hcf, reassoc_of% hα'₁, sqf]
    have e' : P.map (c' ≫ φ') = P.map (α' ≫ lf') := by
      have h₁ : P.map c' = eqToHom hw' ≫ P.map lf' ≫ inv (P.map φ') := by
        have := IsHomLift.fac' P (P.map lf' ≫ inv (P.map φ')) c'
        simpa using this
      rw [P.map_comp, P.map_comp, h₁, hα'b, assoc, assoc, IsIso.inv_hom_id, comp_id]
    have : P.IsHomLift (P.map (c' ≫ φ')) (α' ≫ lf') := e'.symm ▸ IsHomLift.map P _
    exact IsStronglyCocartesian.ext P (P.map gw) gw (P.map (c' ≫ φ')) e

/-- **Free arrows are unique**: a morphism of spans between free arrows is invertible at the
ends of the actions. -/
theorem IsFreeSpan.isIso_of_morphism (T : MorphismProperty 𝒟) [T.RespectsIso]
    (hT : ∀ {x y : 𝒳} (c : x ⟶ y), T ((r ⋙ q).map c) →
      (r ⋙ q).IsStronglyCocartesian ((r ⋙ q).map c) c → r.IsStronglyCartesian (r.map c) c)
    {z u a y z' u' a' : 𝒳} {lf : z ⟶ u} {la : z ⟶ a} {φ : y ⟶ u} {lf' : z' ⟶ u'} {la' : z' ⟶ a'}
    {φ' : y ⟶ u'} (h : IsFreeSpan q r lf la φ) (h' : IsFreeSpan q r lf' la' φ')
    {g : z ⟶ z'} {gu : u ⟶ u'} {ga : a ⟶ a'} [IsIso (r.map g)] [IsIso (r.map φ)]
    [IsIso (r.map φ')] [IsIso ((r ⋙ q).map ga)] (hlf : T ((r ⋙ q).map lf))
    (hlf' : T ((r ⋙ q).map lf')) (hlf'c : r.IsStronglyCartesian (r.map lf') lf')
    (sqf : g ≫ lf' = lf ≫ gu) (sqa : g ≫ la' = la ≫ ga) (sq : φ ≫ gu = φ') : IsIso ga := by
  let P := r ⋙ q
  obtain ⟨w₁, c₁, α₁, hc₁, hα₁, ha₁, hcf₁⟩ := h
  obtain ⟨w₂, c₂, α₂, hc₂, hα₂, ha₂, hcf₂⟩ := h'
  have hcart : ∀ {w z u : 𝒳} {c : w ⟶ y} {α : w ⟶ z} {l : z ⟶ u} {f : y ⟶ u}
      [IsIso (r.map α)] [IsIso (r.map f)], c ≫ f = α ≫ l → T (P.map l) →
      P.IsStronglyCocartesian (P.map c) c → r.IsStronglyCartesian (r.map c) c := by
    intro w z u c α l f _ _ hcf hl hc
    refine hT c ?_ hc
    have : IsIso (P.map α) := inferInstanceAs (IsIso (q.map (r.map α)))
    have : IsIso (P.map f) := inferInstanceAs (IsIso (q.map (r.map f)))
    have hsq : P.map c = P.map α ≫ P.map l ≫ inv (P.map f) := by
      rw [← assoc, IsIso.eq_comp_inv, ← P.map_comp, ← P.map_comp, hcf]
    change T (P.map c)
    rw [hsq]
    exact MorphismProperty.RespectsIso.precomp T _ _ (MorphismProperty.RespectsIso.postcomp T _ _ hl)
  have h₁ : r.IsStronglyCartesian (r.map c₁) c₁ := hcart hcf₁ hlf hc₁
  have h₂ : r.IsStronglyCartesian (r.map c₂) c₂ := hcart hcf₂ hlf' hc₂
  let b : r.obj w₁ ⟶ r.obj w₂ := r.map α₁ ≫ r.map g ≫ inv (r.map α₂)
  have hb : r.map c₁ = b ≫ r.map c₂ := by
    rw [← cancel_mono (r.map φ'), assoc, ← r.map_comp, ← r.map_comp, hcf₂]
    conv_lhs => rw [← sq, reassoc_of% hcf₁, ← sqf]
    simp [b]
  let β : w₁ ⟶ w₂ := IsStronglyCartesian.map r (r.map c₂) c₂ hb c₁
  have hβ : β ≫ c₂ = c₁ := IsStronglyCartesian.fac r (r.map c₂) c₂ hb c₁
  have hβb : r.map β = b := (IsHomLift.eq_of_isHomLift r b β).symm
  have : r.IsStronglyCartesian b β := by
    have hcomp : r.IsStronglyCartesian (b ≫ r.map c₂) (β ≫ c₂) := by rwa [hβ, ← hb]
    exact IsStronglyCartesian.of_comp (p := r) (f := b) (g := r.map c₂) (φ := β) (ψ := c₂)
  have : IsIso β := IsStronglyCartesian.isIso_of_base_isIso r b β
  have key : β ≫ α₂ = α₁ ≫ g := by
    have e : r.map (β ≫ α₂) = r.map (α₁ ≫ g) := by simp [hβb, b]
    have : r.IsHomLift (r.map (α₁ ≫ g)) (β ≫ α₂) := e ▸ IsHomLift.map r _
    refine IsStronglyCartesian.ext r (r.map lf') lf' (r.map (α₁ ≫ g)) ?_
    rw [assoc, assoc, ← hcf₂, reassoc_of% hβ, sqf, ← reassoc_of% hcf₁, sq]
  have hga : P.IsStronglyCocartesian (P.map ga) ga := by
    refine isStronglyCocartesian_map_of_comp P ha₁ ?_
    rw [assoc, ← sqa, ← assoc, ← key, assoc]
    exact isStronglyCocartesian_map_comp P (isStronglyCocartesian_map_of_isIso P β) ha₂
  exact isIso_of_isStronglyCocartesian_map P hga

end CategoryTheory
