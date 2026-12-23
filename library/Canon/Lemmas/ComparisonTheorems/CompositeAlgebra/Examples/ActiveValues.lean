/-
Active morphisms under a diagram when the objects are ordered by their pushforwards.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.PosetNerve
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ActiveDiagrams
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeMaps

/-!
# Active morphisms and values in a partially ordered set

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a map whose fibre over the corolla is the nerve of a partially ordered
set, and suppose that every object of `C` has a value there such that an object has an active
morphism to an object over the corolla exactly when its value is at most that object, and then one.
The active morphisms from a diagram to objects over the corolla then form the set of the upper
bounds of the values of the diagram.

## Main results

* `ComparisonTheorems.CompositeAlgebra.HasActiveValues`
* `ComparisonTheorems.CompositeAlgebra.HasActiveValues.isEquivalence_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C D L L' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {P : Type u} [PartialOrder P]
  {value : C _⦋0⦌ → P}

/-- The values `value` of the objects of `C` in a partially ordered set determine the active
morphisms to objects over the corolla: there is one from `x` to `z` if `value x ≤ value z`,
naturally in families of objects, and it is unique. -/
structure HasActiveValues (p : C ⟶ NDelta.{u} n) (value : C _⦋0⦌ → P) : Prop where
  underlying : IsPosetNerve (deltaUnderlying n p : SSet.{u}) (fun z => value z.1) Set.univ
  mono : ∀ e : C _⦋1⦌, NDelta.IsActiveEdge (p.app _ e) → value (C.δ 1 e) ≤ value (C.δ 0 e)
  ext : ∀ {Y : SSet.{u}} {G G' : Y ⊗ Δ[1] ⟶ C}, (∀ e, NDelta.IsActiveEdge (p.app _ (G.app _ e))) →
    (∀ e, NDelta.IsActiveEdge (p.app _ (G'.app _ e))) → ι₀ ≫ G = ι₀ ≫ G' → ι₁ ≫ G = ι₁ ≫ G' →
      ι₁ ≫ G ≫ p = const (NDelta.corolla n) → G = G'
  exists_cylinder : ∀ {Y : SSet.{u}} {f : Y ⟶ C}, (∀ e, NDelta.IsActiveEdge (p.app _ (f.app _ e))) →
    ∀ g : Y ⟶ (deltaUnderlying n p : SSet.{u}), (∀ y, value (f.app _ y) ≤ value (g.app _ y).1) →
      ∃ G : Y ⊗ Δ[1] ⟶ C, ι₀ ≫ G = f ∧ ι₁ ≫ G = g ≫ (deltaUnderlying n p).ι ∧
        ∀ e, NDelta.IsActiveEdge (p.app _ (G.app _ e))

namespace HasActiveValues

/-- The active morphisms from a diagram to objects over the corolla form the set of the upper bounds
of the values of the diagram. -/
theorem isPosetNerve (hp : HasActiveValues p value) (F : L ⟶ (activeMorphisms p : SSet.{u})) :
    IsPosetNerve (activeCocones p F : SSet.{u})
      (fun s => value ((altSlice.forget F).app _ s.1).1)
      {z | ∀ l, value (F.app _ l).1 ≤ z} := by
  let E := activeMorphisms p
  let U := activeCocones p F
  let w : (U : SSet.{u}) ⟶ deltaUnderlying n p :=
    Subcomplex.lift (U.ι ≫ altSlice.forget F ≫ E.ι) (by
      rintro m _ ⟨x, rfl⟩
      exact x.2)
  have hw : w ≫ (deltaUnderlying n p).ι = U.ι ≫ altSlice.forget F ≫ E.ι := Subcomplex.lift_ι _ _
  refine ⟨fun z l => ?_, fun e => ?_, fun {X f g} hfg => ?_, fun X φ hadm hφ => ?_⟩
  · obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq U.ι
    have hv : U.ι ≫ altSlice.forget F = v := by
      rw [← hG, altSlice.lift_forget']
    let k : (L ⊗ (U : SSet.{u}) : SSet.{u}) _⦋0⦌ := (l, z)
    have he := hp.mono _ (isActiveEdge_of_mem (p := p)
      (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ G)))
    have e1 : ((E : SSet.{u}).δ 1 (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫
        G))) = F.app _ l :=
      (δ_one_component G k).trans (congrArg (fun φ => φ.app _ k) h₀)
    have e0 : ((E : SSet.{u}).δ 0 (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫
        G))) = (altSlice.forget F).app _ z.1 :=
      (δ_zero_component G k).trans ((congrArg (fun φ => φ.app _ k) h₁).trans
        (congrArg (fun φ => φ.app _ z) hv).symm)
    exact ((congrArg (fun x => value x.1) e1).symm.le.trans he).trans
      (congrArg (fun x => value x.1) e0).le
  · have := hp.underlying.mono (w.app _ e)
    rw [← δ_naturality_apply, ← δ_naturality_apply] at this
    exact this
  · have hfg' : f ≫ w = g ≫ w := hp.underlying.ext hfg
    obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq (f ≫ U.ι)
    obtain ⟨G', v', h₀', h₁', hG'⟩ := altSlice.exists_lift_eq (g ≫ U.ι)
    have hv : ∀ (f : X ⟶ (U : SSet.{u})) (v : X ⟶ (E : SSet.{u})),
        f ≫ U.ι ≫ altSlice.forget F = v → v ≫ E.ι = (f ≫ w) ≫ (deltaUnderlying n p).ι := by
      rintro f _ rfl
      simp only [Category.assoc, hw]
    have hfv : v ≫ E.ι = (f ≫ w) ≫ (deltaUnderlying n p).ι := hv f v (by
      rw [← Category.assoc, ← hG, altSlice.lift_forget'])
    have hgv : v' ≫ E.ι = (f ≫ w) ≫ (deltaUnderlying n p).ι := (hv g v' (by
      rw [← Category.assoc, ← hG', altSlice.lift_forget'])).trans (by rw [hfg'])
    obtain rfl : v = v' := (cancel_mono E.ι).1 (hfv.trans hgv.symm)
    obtain rfl : G = G' := by
      rw [← cancel_mono E.ι]
      refine hp.ext (fun e => isActiveEdge_of_mem (p := p) (G.app _ e))
        (fun e => isActiveEdge_of_mem (p := p) (G'.app _ e)) ?_ ?_ ?_
      · rw [← Category.assoc, h₀, ← Category.assoc, h₀']
      · rw [← Category.assoc, h₁, ← Category.assoc, h₁']
      · rw [Category.assoc, ← Category.assoc ι₁, h₁, Category.assoc, ← Category.assoc v, hfv,
          deltaUnderlying_comp, comp_const]
    exact (cancel_mono U.ι).1 (hG.symm.trans hG')
  · obtain ⟨g, hg⟩ := hp.underlying.exists_map X φ (fun _ => trivial) hφ
    obtain ⟨G, h₀, h₁, hG⟩ := hp.exists_cylinder (f := fst L X ≫ F ≫ E.ι)
      (fun e => isActiveEdge_of_mem (p := p) (F.app _ e.1)) (snd L X ≫ g)
      fun y => (hadm _ _).trans_eq (hg _).symm
    let v : X ⟶ (E : SSet.{u}) := toActivePart (g ≫ (deltaUnderlying n p).ι) fun e =>
      (congrArg (fun φ : X ⟶ NDelta.{u} n => NDelta.IsActiveEdge (φ.app _ e))
        (deltaUnderlying_comp g)).mpr fun _ => ⟨rfl, rfl⟩
    let f := altSlice.lift (p := F) (toActivePart G hG) v
      (by rw [← cancel_mono E.ι, Category.assoc, toActivePart_ι, h₀, Category.assoc])
      (by
        rw [← cancel_mono E.ι, Category.assoc, toActivePart_ι, h₁, Category.assoc, Category.assoc]
        exact congrArg (snd L X ≫ ·) (toActivePart_ι _ _).symm)
    have hf : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m),
        ((altSlice.forget F).app _ (f.app _ x)).1 = (g.app _ x).1 := fun x =>
      congrArg (fun φ : X ⟶ (E : SSet.{u}) => (φ.app _ x).1) (altSlice.lift_forget' _ _ _ _)
    refine ⟨Subcomplex.lift f ?_, fun x => (congrArg value (hf x)).trans (hg x)⟩
    rintro m _ ⟨x, rfl⟩
    exact (congrArg (· ∈ (deltaUnderlying n p).obj m) (hf x)).mpr (g.app _ x).2

/-- Restriction along a map `j` of shapes is an equivalence from the active morphisms under a
diagram `F` to those under `j ≫ F`, into objects over the corolla, exactly when every upper bound of
the values of `j ≫ F` is one of the values of `F`. -/
theorem isEquivalence_iff (hp : HasActiveValues p value) (j : L' ⟶ L)
    (F : L ⟶ (activeMorphisms p : SSet.{u}))
    {R : (activeCocones p F : SSet.{u}) ⟶ activeCocones p (j ≫ F)}
    (hR : R ≫ (activeCocones p (j ≫ F)).ι = (activeCocones p F).ι ≫ altSlice.restrict j F) :
    IsEquivalence R ↔ ∀ z, (∀ l, value (F.app _ (j.app _ l)).1 ≤ z) →
      ∀ l, value (F.app _ l).1 ≤ z :=
  (hp.isPosetNerve F).isEquivalence_iff (hp.isPosetNerve (j ≫ F)) fun z =>
    congrArg (fun s => value ((altSlice.forget (j ≫ F)).app (op ⦋0⦌) s).1)
      (ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) z)

/-- Restriction of the active morphisms under a cone to those under its base, into objects over the
corolla, is an equivalence exactly when the value of the cone point is the least upper bound of the
values of the base. -/
theorem isEquivalence_coneBase_iff (hp : HasActiveValues p value) {K : SSet.{u}}
    (F : cone K ⟶ (activeMorphisms p : SSet.{u}))
    {R : (activeCocones p F : SSet.{u}) ⟶ activeCocones p (coneBase K ≫ F)}
    (hR : R ≫ (activeCocones p (coneBase K ≫ F)).ι =
      (activeCocones p F).ι ≫ altSlice.restrict (coneBase K) F) :
    IsEquivalence R ↔ IsLUB (Set.range fun k => value (F.app _ ((coneBase K).app _ k)).1)
      (value (F.app _ (coneVertex K)).1) := by
  have hle : ∀ k, value (F.app _ ((coneBase K).app _ k)).1 ≤ value (F.app _ (coneVertex K)).1 :=
    fun k => by
      let H : K ⊗ Δ[1] ⟶ (activeMorphisms p : SSet.{u}) := pushout.inl _ _ ≫ F
      have h := hp.mono _ (isActiveEdge_of_mem (p := p)
        (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ H)))
      have e₁ := δ_one_component H k
      have e₀ : (activeMorphisms p : SSet.{u}).δ 0
          (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ H)) =
            F.app _ (coneVertex K) := by
        rw [δ_zero_component, ι₁_inl_assoc, const_comp, SSet.const_app_vertex]
      exact ((congrArg (fun x => value x.1) e₁).symm.le.trans h).trans
        (congrArg (fun x => value x.1) e₀).le
  rw [hp.isEquivalence_iff (coneBase K) F hR]
  constructor
  · intro h
    exact ⟨Set.forall_mem_range.2 hle, fun z hz => h z (Set.forall_mem_range.1 hz) _⟩
  · intro h z hz l
    have hz' := h.2 (Set.forall_mem_range.2 hz)
    obtain ⟨k, rfl⟩ | rfl := eq_coneBase_or_eq_coneVertex l
    · exact hz k
    · exact hz'

/-- For every increasing family of elements and every upper bound there is a cone of active
morphisms over the corolla with these values. -/
theorem exists_cone (hp : HasActiveValues p value) {K : SSet.{u}} {φ : K _⦋0⦌ → P} {m : P}
    (hφ : ∀ e : K _⦋1⦌, φ (K.δ 1 e) ≤ φ (K.δ 0 e)) (hm : ∀ k, φ k ≤ m) :
    ∃ F : cone K ⟶ (activeMorphisms p : SSet.{u}),
      (∀ k, value (F.app _ ((coneBase K).app _ k)).1 = φ k) ∧
        value (F.app _ (coneVertex K)).1 = m := by
  obtain ⟨h, hh⟩ := hp.underlying.exists_map (K ⊗ Δ[1])
    (fun w => if w.2 0 = 0 then φ w.1 else m) (fun _ => trivial) fun e => by
      change (if e.2 0 = 0 then φ (K.δ 1 e.1) else m) ≤ if e.2 1 = 0 then φ (K.δ 0 e.1) else m
      have h : e.2 0 ≤ e.2 1 := stdSimplex.monotone_apply e.2 (Fin.zero_le 1)
      split_ifs with h₀ h₁ h₁
      · exact hφ e.1
      · exact hm _
      · exact absurd (le_antisymm (h.trans h₁.le) (Fin.zero_le _)) h₀
      · exact le_rfl
  obtain ⟨x, hx⟩ := hp.underlying.exists_map Δ[0] (fun _ => m) (fun _ => trivial) fun _ => le_rfl
  have hx' : ι₁ ≫ h = const (x.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
    hp.underlying.ext fun k => (hh _).trans ((if_neg Fin.zero_ne_one.symm).trans
      ((hx _).symm.trans (congrArg (fun y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌ => value y.1)
        (SSet.const_app_vertex _ k).symm)))
  refine ⟨toActivePart (coneDesc h _ hx' ≫ (deltaUnderlying n p).ι) fun e =>
    (congrArg (fun ψ : cone K ⟶ NDelta.{u} n => NDelta.IsActiveEdge (ψ.app _ e))
      (deltaUnderlying_comp (coneDesc h _ hx'))).mpr fun _ => ⟨rfl, rfl⟩, fun k => ?_, ?_⟩
  · exact (congrArg (fun ψ : K ⟶ (deltaUnderlying n p : SSet.{u}) => value (ψ.app _ k).1)
      (coneBase_coneDesc h _ hx')).trans ((hh _).trans (if_pos rfl))
  · exact (congrArg (fun y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌ => value y.1)
      (coneDesc_coneVertex h _ hx')).trans (hx _)

/-- The values may be read through an isomorphism of partially ordered sets. -/
theorem comp_orderIso {P' : Type u} [PartialOrder P'] (hp : HasActiveValues p value) (e : P ≃o P') :
    HasActiveValues p fun x => e (value x) where
  underlying := by
    have := hp.underlying.comp_orderIso e
    rwa [Set.image_univ, e.surjective.range_eq] at this
  mono d hd := e.monotone (hp.mono d hd)
  ext hG hG' h₀ h₁ hc := hp.ext hG hG' h₀ h₁ hc
  exists_cylinder hf g h := hp.exists_cylinder hf g fun y => e.le_iff_le.1 (h y)

/-- Values determine the active morphisms in an isomorphic simplicial set over the base as well. -/
theorem of_iso (hp : HasActiveValues p value) (t : D ≅ C) {r : D ⟶ NDelta.{u} n}
    (hr : t.hom ≫ p = r) : HasActiveValues r fun x => value (t.hom.app _ x) := by
  subst hr
  let a : (deltaUnderlying n (t.hom ≫ p) : SSet.{u}) ⟶ deltaUnderlying n p :=
    Subcomplex.lift ((deltaUnderlying n (t.hom ≫ p)).ι ≫ t.hom) (by
      rintro m _ ⟨x, rfl⟩
      exact x.2)
  let b : (deltaUnderlying n p : SSet.{u}) ⟶ deltaUnderlying n (t.hom ≫ p) :=
    Subcomplex.lift ((deltaUnderlying n p).ι ≫ t.inv) (by
      rintro m _ ⟨x, rfl⟩
      have h : t.hom.app m (t.inv.app m x.1) = x.1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app t.inv_hom_id m) x.1
      exact (congrArg (· ∈ (deltaUnderlying n p).obj m) h).mpr x.2)
  have ha : a ≫ (deltaUnderlying n p).ι = (deltaUnderlying n (t.hom ≫ p)).ι ≫ t.hom :=
    Subcomplex.lift_ι _ _
  have hi : b ≫ (deltaUnderlying n (t.hom ≫ p)).ι = (deltaUnderlying n p).ι ≫ t.inv :=
    Subcomplex.lift_ι _ _
  let i : (deltaUnderlying n (t.hom ≫ p) : SSet.{u}) ≅ deltaUnderlying n p := by
    refine ⟨a, b, (cancel_mono (deltaUnderlying n (t.hom ≫ p)).ι).1 ?_,
      (cancel_mono (deltaUnderlying n p).ι).1 ?_⟩
    · rw [Category.assoc, hi, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, ha, ← Category.assoc, hi, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  refine ⟨hp.underlying.of_iso i, fun e he => ?_, fun {Y G G'} hG hG' h₀ h₁ hc => ?_,
    fun {Y f} hf g hfg => ?_⟩
  · rw [δ_naturality_apply, δ_naturality_apply]
    exact hp.mono _ he
  · refine (cancel_mono t.hom).1 (hp.ext hG hG' ?_ ?_ ?_)
    · rw [← Category.assoc, h₀, Category.assoc]
    · rw [← Category.assoc, h₁, Category.assoc]
    · rw [Category.assoc, hc]
  · obtain ⟨G, h₀, h₁, hG⟩ := hp.exists_cylinder (f := f ≫ t.hom) hf (g ≫ i.hom) hfg
    have hG' : (G ≫ t.inv) ≫ t.hom ≫ p = G ≫ p := by
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    refine ⟨G ≫ t.inv, ?_, ?_, fun e => ?_⟩
    · rw [← Category.assoc, h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [← Category.assoc, h₁, Category.assoc, ← hi, Category.assoc, Iso.hom_inv_id_assoc]
    · exact (congrArg (fun φ : Y ⊗ Δ[1] ⟶ NDelta.{u} n => NDelta.IsActiveEdge (φ.app _ e))
        hG').mpr (hG e)

end HasActiveValues

end ComparisonTheorems.CompositeAlgebra
