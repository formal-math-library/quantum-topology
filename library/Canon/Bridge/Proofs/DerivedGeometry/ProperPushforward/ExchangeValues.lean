import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ExchangeReduction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.InfinityCat.ExtensionSquare
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ExchangeOnGenerators
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# The exchange map on values of Ind-completions

Let a square of functors filled by an invertible transformation be extended along Ind-completions
to functors preserving filtered colimits.  Every map from a value `a` into the image of any object
comes from a value, by compactness and generation, so if in the homotopy categories every map
`F a ⟶ G c` has, uniquely up to steps, a factorisation, the exchange map of the extended square is
an equivalence (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.2.2).

## Main results

* `InfinityCat.IsIndCompletion.exists_factor_of_isCompact`: maps out of compact objects come from
  values.
* `InfinityCat.IsIndCompletion.exists_factor_value`: maps out of values come from values.
* `InfinityCat.IsExtensionOfSquare.map_compositeIso_comp`: an extension of a square, on components.
* `InfinityCat.IsIndCompletion.isExchangeEquivalence_of_factorisations`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C D : SSet.QCat.{u}}

/-- A fully faithful functor is full on homotopy categories. -/
theorem full_functor_of_isFullyFaithful {f : C ⟶ D}
    (hf : @SSet.Quasicategory.IsFullyFaithful _ _ C.property D.property f.hom) :
    (HoCat.functor f).Full where
  map_surjective {a b} m := by
    have := C.property
    have := D.property
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e, he⟩ := exists_homMk_map_eq_of_isFullyFaithful hf (x := a) (y := b) d
    exact ⟨HomotopyCategory.homMk e.toTruncated, he⟩

/-- A fully faithful functor is faithful on homotopy categories. -/
theorem faithful_functor_of_isFullyFaithful {f : C ⟶ D}
    (hf : @SSet.Quasicategory.IsFullyFaithful _ _ C.property D.property f.hom) :
    (HoCat.functor f).Faithful := by
  have := C.property
  have := D.property
  let Q : Set (D.obj _⦋0⦌) :=
    {d | ∃ (c : C.obj _⦋0⦌) (e : Edge (f.hom.app _ c) d), IsInvertibleEdge e}
  have := quasicategory_fullSubcomplex (X := D.obj) Q
  obtain ⟨g, hg, -, -, G, hG, -⟩ :=
    exists_isEquivalence_lift (C := C.obj) (A := D.obj) (isFullyFaithful_iff.2 hf)
  obtain ⟨η⟩ := AreNaturallyEquivalent.nonempty_iso_hoFunctor (X := C.obj) (Y := C.obj) hG
  have : (hoFunctor.map (𝟙 C.obj)).toFunctor.Faithful := by
    rw [hoFunctor.map_id]
    exact inferInstanceAs (Functor.id _).Faithful
  have : ((hoFunctor.map g).toFunctor ⋙ (hoFunctor.map G).toFunctor).Faithful := by
    have := Functor.Faithful.of_iso η
    rwa [Functor.map_comp] at this
  have hgF : (hoFunctor.map g).toFunctor.Faithful :=
    Functor.Faithful.of_comp (hoFunctor.map g).toFunctor (hoFunctor.map G).toFunctor
  have hιF : (hoFunctor.map (fullSubcomplex D.obj Q).ι).toFunctor.Faithful :=
    faithful_mapHomotopyCategory_ι (C := D.obj) Q
  change (hoFunctor.map f.hom).toFunctor.Faithful
  rw [← hg, Functor.map_comp]
  exact Functor.Faithful.comp (hoFunctor.map g).toFunctor
    (hoFunctor.map (fullSubcomplex D.obj Q).ι).toFunctor

namespace HoCat

variable {B B' : SSet.QCat.{u}} {p : C ⟶ B} {f : B ⟶ D} {p' : C ⟶ B'} {f' : B' ⟶ D}

/-- An invertible homotopy between composites, as an isomorphism of composite functors on homotopy
categories. -/
def compositeIso (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = (p ≫ f).hom)
    (h₁ : ι₁ ≫ h = (p' ≫ f').hom) (hh : IsInvertibleTransformation h) :
    functor p ⋙ functor f ≅ functor p' ⋙ functor f' :=
  let η : functor p ⋙ functor f ⟶ functor p' ⋙ functor f' :=
    HomotopyCategory.mkNatTrans (fun k => component h h₀ h₁ k)
      fun _ _ e => component_natural h h₀ h₁ (SSet.Edge.ofTruncated e)
  have : ∀ X, IsIso (η.app X) := fun X => by
    obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective X
    exact (TwoCells.isInvertibleTransformation_iff_isIso h h₀ h₁).1 hh k
  have : IsIso η := NatIso.isIso_of_isIso_app η
  asIso η

end HoCat

/-- **Maps out of compact objects come from values.**  For a functor that preserves filtered
colimits on an Ind-completion, every map from a compact object into the image of an object factors
through the image of a value. -/
theorem IsIndCompletion.exists_factor_of_isCompact {B IA IB : SSet.QCat.{u}} {jB : B ⟶ IB}
    {IP : IB ⟶ IA} (hjB : IsIndCompletion.{w} jB.hom) (hIP : PreservesFilteredColimits.{w} IP.hom)
    {a : IA.obj _⦋0⦌} (ha : SSet.IsCardinalCompact.{w} Cardinal.aleph0 a) (y : IB.obj _⦋0⦌)
    (γ : HomotopyCategory.mk (V := (truncation 2).obj IA.obj) a ⟶
      (HoCat.functor IP).obj (HomotopyCategory.mk y)) :
    ∃ (b : ((truncation 2).obj B.obj).HomotopyCategory)
      (l : HomotopyCategory.mk (V := (truncation 2).obj IA.obj) a ⟶
        (HoCat.functor IP).obj ((HoCat.functor jB).obj b))
      (v : (HoCat.functor jB).obj b ⟶ HomotopyCategory.mk y),
        l ≫ (HoCat.functor IP).map v = γ := by
  obtain ⟨_, _, -, -, -, hgen⟩ := id hjB
  let S : IB.obj _⦋0⦌ → Prop := fun y =>
    ∀ γ : HomotopyCategory.mk (V := (truncation 2).obj IA.obj) a ⟶
        (HoCat.functor IP).obj (HomotopyCategory.mk y),
      ∃ (b : ((truncation 2).obj B.obj).HomotopyCategory)
        (l : HomotopyCategory.mk (V := (truncation 2).obj IA.obj) a ⟶
          (HoCat.functor IP).obj ((HoCat.functor jB).obj b))
        (v : (HoCat.functor jB).obj b ⟶ HomotopyCategory.mk y),
          l ≫ (HoCat.functor IP).map v = γ
  refine hgen S (fun c γ => ⟨HomotopyCategory.mk c, γ, 𝟙 _, ?_⟩)
    (fun K hK p c hfil hc hk γ => ?_) y γ
  · exact (congrArg (γ ≫ ·) ((HoCat.functor IP).map_id _)).trans (Category.comp_id _)
  · have := IA.property
    let c' := (coconeSpaceMap IP.hom p).app _ c
    have hc' : SSet.IsColimitCocone c' := (mapsToColimit_iff IP.hom c).1 (hIP K hK p c hfil hc)
    have e' : coconeApex c' = IP.hom.app _ (coconeApex c) := coconeApex_coconeSpaceMap IP.hom p c
    obtain ⟨k₀⟩ := IsCardinalFiltered.nonempty_vertex le_rfl hfil
    obtain ⟨k, α, hα⟩ := ha.exists_coconeLeg_factor hfil hc' k₀
      (γ ≫ eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj IA.obj)) e'.symm))
    have hleg : edgeClass (coconeLeg c' k) ≫
        eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj IA.obj)) e') =
          (HoCat.functor IP).map (edgeClass (coconeLeg c k)) := by
      refine Eq.trans (Category.id_comp _).symm ?_
      refine TwoCells.eqToHom_homMk_eqToHom _ ((coconeLeg c k).map IP.hom).toTruncated ?_ rfl
        (congrArg (HomotopyCategory.mk (V := (truncation 2).obj IA.obj)) e')
      change (coconeLeg c' k).edge = IP.hom.app _ (coconeLeg c k).edge
      rw [coconeLeg_edge_eq_component, coconeLeg_edge_eq_component, coconeCylinder_coconeSpaceMap]
      rfl
    obtain ⟨b, l, v, hv⟩ := hk k α
    refine ⟨b, l, v ≫ edgeClass (coconeLeg c k), ?_⟩
    have hγ : α ≫ (HoCat.functor IP).map (edgeClass (coconeLeg c k)) = γ := by
      rw [← hleg]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα).trans
        ((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id _))))
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans hγ)

/-- **Maps out of values come from values.**  For functors preserving filtered colimits between
Ind-completions, every map from a value into the image of an object factors through the image of
a value. -/
theorem IsIndCompletion.exists_factor_value {A B IA IB : SSet.QCat.{u}} {jA : A ⟶ IA}
    {jB : B ⟶ IB} {P : B ⟶ A} {IP : IB ⟶ IA} (hjA : IsIndCompletion.{w} jA.hom)
    (hjB : IsIndCompletion.{w} jB.hom) (hIP : PreservesFilteredColimits.{w} IP.hom)
    (eP : HoCat.functor jB ⋙ HoCat.functor IP ≅ HoCat.functor P ⋙ HoCat.functor jA)
    (a : A.obj _⦋0⦌) (y : IB.obj _⦋0⦌)
    (γ : (HoCat.functor jA).obj (HomotopyCategory.mk a) ⟶
      (HoCat.functor IP).obj (HomotopyCategory.mk y)) :
    ∃ (b : ((truncation 2).obj B.obj).HomotopyCategory)
      (l : HomotopyCategory.mk a ⟶ (HoCat.functor P).obj b)
      (v : (HoCat.functor jB).obj b ⟶ HomotopyCategory.mk y),
        (HoCat.functor jA).map l ≫ eP.inv.app b ≫ (HoCat.functor IP).map v = γ := by
  obtain ⟨_, _, -, hff, hcpt, -⟩ := id hjA
  have := full_functor_of_isFullyFaithful (f := jA) hff
  obtain ⟨b, l, v, rfl⟩ := hjB.exists_factor_of_isCompact hIP (hcpt a) y γ
  refine ⟨b, (HoCat.functor jA).preimage (l ≫ eP.hom.app b), v, ?_⟩
  rw [Functor.map_preimage]
  exact (Category.assoc _ _ _).trans (congrArg (l ≫ ·) (eP.hom_inv_id_app_assoc b _))

section Square

variable {A B C D IA IB IC ID : SSet.QCat.{u}} {P : B ⟶ A} {F : A ⟶ D} {F' : B ⟶ C} {G : C ⟶ D}
  {jA : A ⟶ IA} {jB : B ⟶ IB} {jC : C ⟶ IC} {jD : D ⟶ ID} {IP : IB ⟶ IA} {IF : IA ⟶ ID}
  {IF' : IB ⟶ IC} {IG : IC ⟶ ID} {θa θc θb θd : _} {β : B.obj ⊗ Δ[1] ⟶ D.obj}
  {α : IB.obj ⊗ Δ[1] ⟶ ID.obj}

/-- The components of the transformations of a square and of its extension are compatible with the
identifications of the extensions. -/
theorem IsExtensionOfSquare.map_compositeIso_comp
    (h : IsExtensionOfSquare jB.hom jA.hom jC.hom jD.hom P.hom F.hom F'.hom G.hom IP.hom IF.hom
      IF'.hom IG.hom θa θb θc θd β α)
    (hβ : IsInvertibleTransformation β) (hα : IsInvertibleTransformation α)
    (b : ((truncation 2).obj B.obj).HomotopyCategory) :
    (HoCat.functor IF).map ((HoCat.compositeIso (p := jB) (f := IP) (p' := P) (f' := jA) θa
        h.1.1 h.1.2.1 h.1.2.2).hom.app b) ≫
      (HoCat.compositeIso (p := jA) (f := IF) (p' := F) (f' := jD) θb h.2.1.1 h.2.1.2.1
        h.2.1.2.2).hom.app ((HoCat.functor P).obj b) ≫
        (HoCat.functor jD).map ((HoCat.compositeIso (p := P) (f := F) (p' := F') (f' := G) β
          h.2.2.2.2.1.1 h.2.2.2.2.1.2 hβ).hom.app b) =
    (HoCat.compositeIso (p := IP) (f := IF) (p' := IF') (f' := IG) α h.2.2.2.2.2.1.1
        h.2.2.2.2.2.1.2 hα).hom.app ((HoCat.functor jB).obj b) ≫
      (HoCat.functor IG).map ((HoCat.compositeIso (p := jB) (f := IF') (p' := F') (f' := jC) θc
        h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2).hom.app b) ≫
        (HoCat.compositeIso (p := jC) (f := IG) (p' := G) (f' := jD) θd h.2.2.2.1.1 h.2.2.2.1.2.1
          h.2.2.2.1.2.2).hom.app ((HoCat.functor F').obj b) := by
  obtain ⟨⟨a₀', a₁', aθ⟩, ⟨b₀', b₁', bθ⟩, ⟨c₀', c₁', cθ⟩, ⟨d₀', d₁', dθ⟩, ⟨β₀, β₁⟩, ⟨α₀, α₁⟩,
    σ, σ', τ, τ', σ₂, σ₀, σ'₂, σ'₀, τ₂, τ₀, τ'₂, τ'₀, hστ⟩ := h
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective b
  have x₀ : ι₀ ≫ (B.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ = (jB ≫ IP ≫ IF).hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, σ₂, ← Category.assoc,
      a₀']
    exact Category.assoc _ _ _
  have x₁ : ι₁ ≫ (B.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ = ((P ≫ F) ≫ jD).hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, σ₀, ι₁_comp_assoc,
      b₁', ← Category.assoc]
    rfl
  have y₀ : ι₀ ≫ (B.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ τ = (jB ≫ IP ≫ IF).hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, τ₂, ι₀_comp_assoc, α₀]
    rfl
  have y₁ : ι₁ ≫ (B.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ τ = (F' ≫ jC ≫ IG).hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, τ₀, ← Category.assoc,
      c₁']
    exact Category.assoc _ _ _
  have z₀ : ι₀ ≫ (B.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ' = (jB ≫ IP ≫ IF).hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, σ'₂, x₀]
  have z₁ : ι₁ ≫ (B.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ' = ((F' ≫ G) ≫ jD).hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, σ'₀,
      ← Category.assoc, β₁]
    rfl
  have p₀ : ι₀ ≫ θa ≫ IF.hom = (jB ≫ IP ≫ IF).hom := by
    rw [← Category.assoc, a₀']; exact Category.assoc _ _ _
  have p₁ : ι₁ ≫ θa ≫ IF.hom = (P ≫ jA ≫ IF).hom := by
    rw [← Category.assoc, a₁']; exact Category.assoc _ _ _
  have q₀ : ι₀ ≫ (P.hom ▷ Δ[1]) ≫ θb = (P ≫ jA ≫ IF).hom := by rw [ι₀_comp_assoc, b₀']; rfl
  have q₁ : ι₁ ≫ (P.hom ▷ Δ[1]) ≫ θb = ((P ≫ F) ≫ jD).hom := by
    rw [ι₁_comp_assoc, b₁', ← Category.assoc]; rfl
  have r₀ : ι₀ ≫ β ≫ jD.hom = ((P ≫ F) ≫ jD).hom := by rw [← Category.assoc, β₀]; rfl
  have r₁ : ι₁ ≫ β ≫ jD.hom = ((F' ≫ G) ≫ jD).hom := by rw [← Category.assoc, β₁]; rfl
  have s₀ : ι₀ ≫ (jB.hom ▷ Δ[1]) ≫ α = (jB ≫ IP ≫ IF).hom := by rw [ι₀_comp_assoc, α₀]; rfl
  have s₁ : ι₁ ≫ (jB.hom ▷ Δ[1]) ≫ α = (jB ≫ IF' ≫ IG).hom := by rw [ι₁_comp_assoc, α₁]; rfl
  have t₀ : ι₀ ≫ θc ≫ IG.hom = (jB ≫ IF' ≫ IG).hom := by
    rw [← Category.assoc, c₀']; exact Category.assoc _ _ _
  have t₁ : ι₁ ≫ θc ≫ IG.hom = (F' ≫ jC ≫ IG).hom := by
    rw [← Category.assoc, c₁']; exact Category.assoc _ _ _
  have v₀ : ι₀ ≫ (F'.hom ▷ Δ[1]) ≫ θd = (F' ≫ jC ≫ IG).hom := by rw [ι₀_comp_assoc, d₀']; rfl
  have v₁ : ι₁ ≫ (F'.hom ▷ Δ[1]) ≫ θd = ((F' ≫ G) ≫ jD).hom := by
    rw [ι₁_comp_assoc, d₁', ← Category.assoc]; rfl
  have k₁ := HoCat.component_trans (a₀ := p₀) (a₁ := p₁) (b₀ := q₀) (b₁ := q₁) (c₀ := x₀)
    (c₁ := x₁) σ₂ σ₀ rfl k
  have k₂ := HoCat.component_trans (a₀ := x₀) (a₁ := x₁) (b₀ := r₀) (b₁ := r₁) (c₀ := z₀)
    (c₁ := z₁) σ'₂ σ'₀ rfl k
  have k₃ := HoCat.component_trans (a₀ := s₀) (a₁ := s₁) (b₀ := t₀) (b₁ := t₁) (c₀ := y₀)
    (c₁ := y₁) τ₂ τ₀ rfl k
  have k₄ := HoCat.component_trans (a₀ := y₀) (a₁ := y₁) (b₀ := v₀) (b₁ := v₁) (c₀ := z₀)
    (c₁ := z₁) τ'₂ τ'₀ hστ.symm k
  have left := (congrArg (· ≫ _) k₁).trans k₂
  have right := (congrArg (· ≫ _) k₃).trans k₄
  have key := (Category.assoc _ _ _).symm.trans
    (left.trans (right.symm.trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact congrArg (fun d => HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_comp_map θa IF.hom k).symm)
    · exact congrArg (fun d => HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_whiskerRight θb P.hom k).symm)
    · exact congrArg (fun d => HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_comp_map β jD.hom k).symm)
  · refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact congrArg (fun d => HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_whiskerRight α jB.hom k))
    · exact congrArg (fun d => HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_comp_map θc IG.hom k))
    · exact congrArg (fun d => HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_whiskerRight θd F'.hom k))

end Square

section Criterion

variable {A B C D IA IB IC ID : SSet.QCat.{w + 1}} {P : B ⟶ A} {F : A ⟶ D} {F' : B ⟶ C}
  {G : C ⟶ D} {jA : A ⟶ IA} {jB : B ⟶ IB} {jC : C ⟶ IC} {jD : D ⟶ ID} {IP : IB ⟶ IA}
  {IF : IA ⟶ ID} {IF' : IB ⟶ IC} {IG : IC ⟶ ID} {R : ID ⟶ IA} {R' : IC ⟶ IB}
  {α : IB.obj ⊗ Δ[1] ⟶ ID.obj}

open ProperPushforward in
/-- **The exchange map of a square extended to Ind-completions is an equivalence** when the square
is filled by an invertible transformation and every map `F a ⟶ G c` of homotopy categories has,
uniquely up to steps, a factorisation. -/
theorem IsIndCompletion.isExchangeEquivalence_of_factorisations (α₀ : ι₀ ≫ α = (IP ≫ IF).hom)
    (α₁ : ι₁ ≫ α = (IF' ≫ IG).hom) (hα : IsInvertibleTransformation α)
    (adj : InfinityCat.Adjunction IF R) (adj' : InfinityCat.Adjunction IF' R')
    (hjA : IsIndCompletion.{w} jA.hom) (hjB : IsIndCompletion.{w} jB.hom)
    (hjC : IsIndCompletion.{w} jC.hom) (hjD : IsIndCompletion.{w} jD.hom)
    (hst : SSet.IsStableCategory IA.obj) (hco : SSet.IsCocomplete.{w} IA.obj) (a₀ : A.obj _⦋0⦌)
    (hIP : PreservesFilteredColimits.{w} IP.hom) (hIG : PreservesFilteredColimits.{w} IG.hom)
    (hR : PreservesFilteredColimits.{w} R.hom) (hR' : PreservesFilteredColimits.{w} R'.hom)
    (eP : HoCat.functor jB ⋙ HoCat.functor IP ≅ HoCat.functor P ⋙ HoCat.functor jA)
    (eF : HoCat.functor jA ⋙ HoCat.functor IF ≅ HoCat.functor F ⋙ HoCat.functor jD)
    (eF' : HoCat.functor jB ⋙ HoCat.functor IF' ≅ HoCat.functor F' ⋙ HoCat.functor jC)
    (eG : HoCat.functor jC ⋙ HoCat.functor IG ≅ HoCat.functor G ⋙ HoCat.functor jD)
    (e : HoCat.functor P ⋙ HoCat.functor F ≅ HoCat.functor F' ⋙ HoCat.functor G)
    (he : ∀ b, (HoCat.functor IF).map (eP.hom.app b) ≫ eF.hom.app ((HoCat.functor P).obj b) ≫
        (HoCat.functor jD).map (e.hom.app b) =
      (HoCat.compositeIso (p := IP) (f := IF) (p' := IF') (f' := IG) α α₀ α₁ hα).hom.app
        ((HoCat.functor jB).obj b) ≫ (HoCat.functor IG).map (eF'.hom.app b) ≫
          eG.hom.app ((HoCat.functor F').obj b))
    (hfac : ∀ a c, (∀ v : (HoCat.functor F).obj a ⟶ (HoCat.functor G).obj c,
        ∃ x : Factorisation ⊤ (HoCat.functor P) (HoCat.functor F') a c, x.value e = v) ∧
      ∀ x y : Factorisation ⊤ (HoCat.functor P) (HoCat.functor F') a c,
        x.value e = y.value e → Relation.EqvGen Factorisation.Step x y) :
    IsExchangeEquivalence adj' adj IP IG α := by
  have := full_functor_of_isFullyFaithful (f := jD) hjD.2.2.2.1
  have := faithful_functor_of_isFullyFaithful (f := jD) hjD.2.2.2.1
  have := full_functor_of_isFullyFaithful (f := jC) hjC.2.2.2.1
  refine hjA.isExchangeEquivalence_of_bijective adj' adj IP IG α₀ α₁ hst hco a₀ hjC hR' hIP hIG hR
    fun c a => ?_
  have hb := bijective_comp_exchangeRight e (HoCat.compositeIso (p := IP) (f := IF) (p' := IF')
    (f' := IG) α α₀ α₁ hα) adj.homotopyCategoryAdjunction adj'.homotopyCategoryAdjunction eP eF' eF
    eG he (a := HomotopyCategory.mk a) (c := HomotopyCategory.mk c) (hfac _ _).1 (hfac _ _).2
    (fun v => hjA.exists_factor_value hjB hIP eP a _ v)
  simp only [exchangeRight, Adjunction.homEquiv_unit, Functor.map_comp] at hb
  exact hb

end Criterion

end InfinityCat

end
